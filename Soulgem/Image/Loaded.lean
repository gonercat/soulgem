import Soulgem.Image.Compiled

namespace Soulgem.C.Fin
open Lean Elab Command Meta
open X86 X86.Ops

def FILE : String := "bin/soulgem"

partial def natOf (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then (List.range (hi - lo)).foldr (fun i n => n * 256 + (b.get! (lo + i)).toNat) 0
  else let m := (lo + hi) / 2; natOf b lo m + natOf b m hi <<< (8 * (m - lo))

partial def cellsOf (a : Array Nat) (lo hi : Nat) : Expr :=
  if hi ≤ lo + LEAF then mkApp2 (mkConst ``Soulgem.X86.Cells.one) (mkRawNatLit lo) (mkRawNatLit ((a.extract lo hi).foldr (fun x n => n * 2 ^ 32 + x) 0))
  else let m := lo + (hi - lo) / LEAF / 2 * LEAF + if hi - lo < 2 * LEAF then LEAF else 0
    mkApp3 (mkConst ``Soulgem.X86.Cells.two) (mkRawNatLit m) (cellsOf a lo m) (cellsOf a m hi)

def GROUP : Nat := 128

def L0 : List Level := .cons .zero .nil
def L1 : List Level := .cons (.succ .zero) .nil
def name (n : String) : Name := `Soulgem.C.Fin ++ .mkSimple n
def listE (t : Name) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons L0) (mkConst t) a b) (mkApp (mkConst ``List.nil L0) (mkConst t))

elab "load_image" : command => liftCoreM do
  let add (n : String) (t v : Expr) : CoreM Unit := addDecl <| .defnDecl { name := name n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
  let img ← IO.FS.readBinFile FILE
  let mut off := #[]
  let mut at' := 120
  while at' < img.size do
    off := off.push at'
    let long := ((X86.decodeK (natOf img at' (min (at' + 15) img.size)) 15).map (·.len)).getD 0
    if long = 0 then throwError "byte {at'}: no instruction"
    at' := at' + long
  off := off.push at'
  add "places" (mkConst ``Soulgem.X86.Cells) (cellsOf off 0 off.size)
  add "len" (mkConst ``Nat) (mkRawNatLit img.size)
  let all ← IO.mkRef #[]
  let piece (n : String) (lo hi : Nat) : CoreM Unit := do
    add ("N_" ++ n) (mkConst ``Nat) (mkRawNatLit (natOf img lo hi))
    add n (mkConst ``Soulgem.X86.Piece) (mkApp3 (mkConst ``Soulgem.X86.Piece.mk) (mkRawNatLit lo) (mkConst (name ("N_" ++ n))) (mkRawNatLit (hi - lo)))
    all.modify (·.push (lo, mkApp2 (mkConst ``bytesOf) (mkConst (name ("N_" ++ n))) (mkRawNatLit (hi - lo))))
  let last := off.size - 1
  let leaves := (last - BASE + LEAF - 1) / LEAF
  let C (n : String) := mkConst (name n)
  piece "head" 0 off[FRONT]!
  piece "frontP" off[FRONT]! off[BASE]!
  for k in [0:leaves] do piece s!"b{k}" off[BASE + LEAF * k]! off[min last (BASE + LEAF * (k + 1))]!
  let groups := (leaves + GROUP - 1) / GROUP
  for g in [0:groups] do
    let ks := (List.range leaves).drop (GROUP * g) |>.take GROUP
    add s!"s{g}" (mkApp (mkConst ``List L0) (mkConst ``Sheet)) (listE ``Sheet (ks.map fun k => mkApp3 (mkConst ``Sheet.mk) (mkRawNatLit (BASE + LEAF * k)) (C s!"c{k}") (C s!"b{k}")))
  add "sheets" (mkApp (mkConst ``List L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet)))
    ((List.range groups).foldr (fun g r => mkApp3 (mkConst ``List.cons L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet)) (C s!"s{g}") r)
      (mkApp (mkConst ``List.nil L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet))))
  let bytes := ((← all.get).qsort (·.1 < ·.1)).map (·.2)
  add "image" (mkConst ``Bytes) (bytes.pop.foldr (fun a b => mkApp3 (mkConst ``List.append L0) (mkConst ``UInt8) a b) bytes.back!)
  logInfo m!"{img.size} bytes, {leaves} lists, {groups} groups"

set_option maxRecDepth 100000 in
load_image

noncomputable def off : Nat → Nat := places.get
noncomputable def pieces : List Piece := .cons head <| .cons frontP <| sheets.flatten.map (·.p)

elab "by_kernel " n:ident " : " t:term : command => do
  let ty ← liftTermElabM do let e ← Term.elabType t; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let some (α, _, r) := ty.eq? | throwError "not an equation"
  let t0 ← IO.monoMsNow
  liftCoreM <| addDecl <| .thmDecl
    { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl L1) α r }
  logInfo m!"checked {n.getId}: {(← IO.monoMsNow) - t0} ms"

/-- `check_groups i n` checks the groups `i`, `i + n`, ... of the code's lists. -/
elab "check_groups " i:num n:num : command => do
  let t0 ← IO.monoMsNow
  let mut k := i.getNat
  while (← getEnv).contains (name s!"s{k}") do
    let s := mkConst (name s!"s{k}")
    let one (nm : String) (ty : Expr) : CommandElabM Expr := do
      let some (α, _, r) := ty.eq? | throwError "not an equation"
      liftCoreM <| addDecl <| .thmDecl { name := name nm, levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl L1) α r }
      return mkConst (name nm)
    let st ← `(term| (($(mkIdent (name s!"s{k}")):ident).map fun x => dec x.l.length x.p.N x.p.n) = ($(mkIdent (name s!"s{k}")):ident).map fun x => expects off x.a (x.l.map some))
    let ss ← `(term| (($(mkIdent (name s!"s{k}")):ident).all fun x => Nat.beq (off x.a) x.p.at' && (each (steps len off) x.a (x.l.map some)).all id) = true)
    let ty (t : TSyntax `term) := liftTermElabM do let e ← Term.elabType t; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
    let b ← one s!"gb{k}" (← ty st)
    let c ← one s!"gs{k}" (← ty ss)
    liftCoreM <| addDecl <| .thmDecl { name := name s!"g{k}", levelParams := [], type := mkApp3 (mkConst ``Sheets) (mkConst ``off) (mkConst ``len) s, value := mkAppN (mkConst ``Sheets.mk) #[mkConst ``off, mkConst ``len, s, b, c] }
    k := k + n.getNat
  logInfo m!"checked groups to {k}: {(← IO.monoMsNow) - t0} ms"

theorem sheets_nil : ∀ s ∈ ([] : List (List Sheet)), Sheets off len s := nofun
theorem sheets_cons {s : List Sheet} {l : List (List Sheet)} (h : Sheets off len s) (h' : ∀ s ∈ l, Sheets off len s) : ∀ x ∈ s :: l, Sheets off len x := List.forall_mem_cons.mpr ⟨h, h'⟩

end Soulgem.C.Fin
