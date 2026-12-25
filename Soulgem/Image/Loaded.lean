import Soulgem.Image.Compiled

namespace Soulgem.C.Fin
open Lean Elab Command Meta
open X86 X86.Ops

def DIR : String := "Soulgem/Image/tables/"
def FILE : String := "bin/soulgem"

partial def natOf (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then (List.range (hi - lo)).foldr (fun i n => n * 256 + (b.get! (lo + i)).toNat) 0
  else let m := (lo + hi) / 2; natOf b lo m + natOf b m hi <<< (8 * (m - lo))

partial def treeOf (a : Array (Nat × Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi ≤ lo then mkConst ``Soulgem.X86.Blocks.none
  else if hi = lo + 1 then
    let (o, d, n) := a[lo]!
    mkApp3 (mkConst ``Soulgem.X86.Blocks.block) (mkRawNatLit o) (mkRawNatLit d) (mkRawNatLit n)
  else let m := (lo + hi) / 2
    mkApp3 (mkConst ``Soulgem.X86.Blocks.node) (mkRawNatLit a[m]!.1) (treeOf a lo m) (treeOf a m hi)

partial def cellsOf (a : Array Nat) (lo hi : Nat) : Expr :=
  if hi ≤ lo + LEAF then mkApp2 (mkConst ``Soulgem.X86.Cells.one) (mkRawNatLit lo) (mkRawNatLit ((a.extract lo hi).foldr (fun x n => n * 2 ^ 32 + x) 0))
  else let m := lo + (hi - lo) / LEAF / 2 * LEAF + if hi - lo < 2 * LEAF then LEAF else 0
    mkApp3 (mkConst ``Soulgem.X86.Cells.two) (mkRawNatLit m) (cellsOf a lo m) (cellsOf a m hi)

/-- Bytes per literal of unproved code; some checkers refuse literals of 20,000 bytes and more. -/
def PART : Nat := 12000

def GROUP : Nat := 128

def L0 : List Level := .cons .zero .nil
def L1 : List Level := .cons (.succ .zero) .nil
def name (n : String) : Name := `Soulgem.C.Fin ++ .mkSimple n
def listE (t : Name) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons L0) (mkConst t) a b) (mkApp (mkConst ``List.nil L0) (mkConst t))

elab "load_image" : command => liftCoreM do
  let add (n : String) (t v : Expr) : CoreM Unit := addDecl <| .defnDecl { name := name n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
  let img ← IO.FS.readBinFile FILE
  let ints (f : String) := do return ((← IO.FS.lines (DIR ++ f)).filter (· ≠ "")).map fun l => (l.splitOn " ").map (·.toNat!)
  let off := (← ints "offs.txt").map (·[0]!)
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
  let marks := [("head", 0), ("frontP", off[FRONT]!), ("printP", off[PRINT]!), ("afterP", off[EXIT]!)]
  let blocks (p : String) := do return (← ints (p ++ ".blocks")).map fun l => (l[0]!, l[1]!, l[2]!)
  let parts ← ["loader", "search", "layout"].mapM fun p => do return (p, (← blocks p)[0]!.1)
  let ends := fun (l : List (String × Nat)) (e : Nat) => (l.zip ((l.drop 1).map (·.2) ++ [e]))
  for ((n, a), b) in ends marks off[BASE]! do piece n a b
  piece "gap" off[last]! parts.head!.2
  for k in [0:leaves] do piece s!"b{k}" off[BASE + LEAF * k]! off[min last (BASE + LEAF * (k + 1))]!
  let groups := (leaves + GROUP - 1) / GROUP
  for g in [0:groups] do
    let ks := (List.range leaves).drop (GROUP * g) |>.take GROUP
    add s!"s{g}" (mkApp (mkConst ``List L0) (mkConst ``Sheet)) (listE ``Sheet (ks.map fun k => mkApp3 (mkConst ``Sheet.mk) (mkRawNatLit (BASE + LEAF * k)) (C s!"c{k}") (C s!"b{k}")))
  add "sheets" (mkApp (mkConst ``List L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet)))
    ((List.range groups).foldr (fun g r => mkApp3 (mkConst ``List.cons L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet)) (C s!"s{g}") r)
      (mkApp (mkConst ``List.nil L0) (mkApp (mkConst ``List L0) (mkConst ``Sheet))))
  for ((p, a), b) in ends parts img.size do
    let bl ← blocks p
    let mut cuts := #[(a, 0)]
    for i in [0:bl.size] do if bl[i]!.1 + PART ≥ cuts.back!.1 + 2 * PART then cuts := cuts.push (bl[i]!.1, i)
    let cut := cuts.push (b, bl.size)
    for j in [0:cuts.size] do
      piece s!"{p}P{j}" cut[j]!.1 cut[j + 1]!.1
      add s!"{p}B{j}" (mkConst ``Soulgem.X86.Blocks) (treeOf bl cut[j]!.2 cut[j + 1]!.2)
    let tree := (List.range (cuts.size - 1)).foldr (fun j r => mkApp3 (mkConst ``Soulgem.X86.Blocks.node) (mkRawNatLit cut[j + 1]!.1) (C s!"{p}B{j}") r) (C s!"{p}B{cuts.size - 1}")
    add (p ++ "B") (mkConst ``Soulgem.X86.Blocks) tree
    add (p ++ "C") (mkApp (mkConst ``List L0) (mkConst ``Chunk)) (listE ``Chunk ((List.range cuts.size).map fun j => mkApp3 (mkConst ``Chunk.mk) (mkRawNatLit cut[j]!.1) (C s!"{p}B{j}") (C s!"{p}P{j}")))
    add (p ++ "E") (toTypeExpr (List Nat)) (toExpr ((← ints (p ++ ".entries")).toList.map (·[0]!)))
  let bytes := ((← all.get).qsort (·.1 < ·.1)).map (·.2)
  add "image" (mkConst ``Bytes) (bytes.pop.foldr (fun a b => mkApp3 (mkConst ``List.append L0) (mkConst ``UInt8) a b) bytes.back!)
  logInfo m!"{img.size} bytes, {leaves} lists, {groups} groups"

load_image

noncomputable def off : Nat → Nat := places.get
noncomputable def pieces : List Piece := .cons head <| .cons frontP <| .cons printP <| .cons afterP <| (sheets.flatten.map (·.p)) ++ .cons gap (loaderC.map (·.p) ++ searchC.map (·.p) ++ layoutC.map (·.p))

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

theorem all_nil {α : Type} {p : α → Bool} : ([] : List α).all p = true := rfl
theorem all_cons {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) (h' : l.all p = true) : (a :: l).all p = true := by rw [List.all_cons, h, h']; rfl

/-- One theorem per chunk: the kernel keeps what it evaluated until the theorem ends. -/
elab "check_iso " p:str : command => do
  let t0 ← IO.monoMsNow
  let C (n : String) := mkConst (name (p.getString ++ n))
  let id (n : String) := mkIdent (name (p.getString ++ n))
  let P ← liftTermElabM do instantiateMVars (← Term.elabTermEnsuringType (← `(fun x : Chunk => walkAll $(id "B") $(id "E") x.b x.p.N x.p.n x.p.at')) none)
  let some l := (← getConstInfo (name (p.getString ++ "C"))).value? | throwError "no list"
  let some (_, cs) := l.listLit? | throwError "not a list"
  let T := mkConst ``Bool.true
  let eq (b : Expr) := mkApp3 (mkConst ``Eq L1) (mkConst ``Bool) b T
  let mut r := mkApp2 (mkConst ``all_nil) (mkConst ``Chunk) P
  let mut rest := mkApp (mkConst ``List.nil L0) (mkConst ``Chunk)
  let mut j := cs.length
  for c in cs.reverse do
    j := j - 1
    let n := name s!"{p.getString}_iso{j}"
    liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := eq (P.beta #[c]), value := mkApp2 (mkConst ``Eq.refl L1) (mkConst ``Bool) T }
    r := mkAppN (mkConst ``all_cons) #[mkConst ``Chunk, P, c, rest, mkConst n, r]
    rest := mkApp3 (mkConst ``List.cons L0) (mkConst ``Chunk) c rest
  liftCoreM <| addDecl <| .thmDecl { name := name (p.getString ++ "_iso"), levelParams := [], type := eq (mkApp3 (mkConst ``List.all L0) (mkConst ``Chunk) (C "C") P), value := r }
  logInfo m!"checked {p.getString}, {cs.length} chunks: {(← IO.monoMsNow) - t0} ms"

theorem sheets_nil : ∀ s ∈ ([] : List (List Sheet)), Sheets off len s := nofun
theorem sheets_cons {s : List Sheet} {l : List (List Sheet)} (h : Sheets off len s) (h' : ∀ s ∈ l, Sheets off len s) : ∀ x ∈ s :: l, Sheets off len x := List.forall_mem_cons.mpr ⟨h, h'⟩

end Soulgem.C.Fin
