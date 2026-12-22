module

public import Sgcheck.U.ArenaStrict

@[expose] public section

/-! Kernel clauses (v4.36.0) that every replay order of `leanchecker --from-export` reaches. -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK

structure RawInd where
  name : Name
  lps : List Name
  np : Nat
  type : Expr
  all : List Name
  ctors : List Name
  isUnsafe : Bool
  line : Nat

structure RawCtor where
  name : Name
  type : Expr
  isUnsafe : Bool
  line : Nat

/-- `decodeFile`'s fold past refused `inductive` records, with every `inductive` line and its line number. -/
def readLenient (path : System.FilePath) : IO (Option (Dec × Array (Nat × JV))) := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : Dec := {}
  let mut inds : Array (Nat × JV) := #[]
  let mut rest : ByteArray := .empty
  let mut eof := false
  while !eof do
    let chunk ← h.read chunkBytes
    eof := chunk.isEmpty
    let buf := rest ++ chunk
    let mut st := 0
    while st < buf.size do
      let j := (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat
      if j ≥ buf.size && !eof then break
      let l := buf.extract st j
      st := j + 1
      let s1 := { s with line := s.line + 1 }
      let .ok v := JV.parse l | return none
      let isInd := (v.getObjVal? "inductive").toOption.isSome && s.header
      if isInd then inds := inds.push (s1.line, v)
      match (Rd.record v).run s1 with
      | .ok ((), s') => s := s'
      | .error _ => if isInd then s := s1 else return none
    rest := if st < buf.size then buf.extract st buf.size else .empty
  return if s.header then some (s, inds) else none

def readInd (line : Nat) (t : JV) : DM RawInd := do
  return { name := ← Rd.name t "name", lps := ← Rd.names t "levelParams", np := ← Rd.nat t "numParams",
           type := ← Rd.expr t "type", all := ← Rd.names t "all", ctors := ← Rd.names t "ctors",
           isUnsafe := ← Rd.bool t "isUnsafe", line }

def readCtor (line : Nat) (c : JV) : DM RawCtor := do
  return { name := ← Rd.name c "name", type := ← Rd.expr c "type", isUnsafe := ← Rd.bool c "isUnsafe", line }

def rawRecords (d : Dec) (inds : Array (Nat × JV)) : Option (Array RawInd × Array RawCtor) :=
  let rd : DM (Array RawInd × Array RawCtor) := inds.foldlM (init := (#[], #[])) fun (is, cs) (line, v) => do
    let some r := (v.getObjVal? "inductive").toOption | throw "no record"
    let ts ← (← Rd.arr r "types").mapM (readInd line)
    return (is ++ ts, cs ++ (← (← Rd.arr r "ctors").mapM (readCtor line)))
  (rd.run' d).toOption

/-- The replay builds `t`'s declaration from `t`'s own record and adds it (Replay.lean 109-125, 179-185). -/
def ownBlock (is : Array RawInd) (t : RawInd) : Bool :=
  t.all == [t.name] && !t.isUnsafe && is.all fun u => u.name == t.name || !u.all.contains t.name

def dupLps (is : Array RawInd) (t : RawInd) : Bool := ownBlock is t && !decide t.lps.Nodup

def paramArity (is : Array RawInd) (t : RawInd) : Bool := ownBlock is t && Rd.piArity t.type < t.np

def notSortHead (axs : Std.HashSet Name) (vals : Vals) : Expr → Bool
  | .forallE _ _ b _ => notSortHead axs vals b
  | .bvar _ | .lam .. | .lit _ => true
  | .const c _ => axs.contains c || (vals.get? c).any fun (_, v) => (v matches .lam ..)
  | _ => false

def notSort (axs : Std.HashSet Name) (vals : Vals) (is : Array RawInd) (t : RawInd) : Bool :=
  ownBlock is t && notSortHead axs vals t.type

/-- inductive.cpp 444-483, `is_valid_ind_app`. -/
def ctorHead (cs : Array RawCtor) (t : RawInd) : Bool :=
  !t.isUnsafe && t.all.contains t.name &&
    t.ctors.any fun c => (cs.find? (·.name == c)).any fun r => !(Rd.piTail r.type).getAppFn.isConstOf t.name

def orphanCtor (is : Array RawInd) (c : RawCtor) : Bool :=
  !c.isUnsafe && ![`Quot.mk, `Quot.lift, `Quot.ind].contains c.name && is.all fun t => !t.ctors.contains c.name

def domHeads : Nat → Expr → List Name
  | 0, _ => []
  | f + 1, .forallE _ a b _ => domHeads f a ++ domHeads f b
  | _, e => match e.getAppFn with
    | .const c _ => [c]
    | _ => []

def domFuel : Nat := 10000

def members (is : Array RawInd) (L : List Name) : List RawInd := is.toList.filter (L.contains ·.name)

def sealedBlock (is : Array RawInd) (L : List Name) : Bool :=
  !L.isEmpty && L.all (fun n => is.any fun u => u.name == n && u.all == L && !u.isUnsafe) &&
    is.all fun u => u.all == L || L.all fun n => !u.all.contains n

def blockNames (is : Array RawInd) (L : List Name) : List Name := L ++ (members is L).flatMap (·.ctors)

def blockRefs (is : Array RawInd) (cs : Array RawCtor) (L : List Name) : List Name :=
  (members is L).flatMap fun t => domHeads domFuel t.type ++
    t.ctors.flatMap fun c => ((cs.find? (·.name == c)).map (domHeads domFuel ·.type)).getD []

def refersTo (is : Array RawInd) (cs : Array RawCtor) (L L' : List Name) : Bool :=
  L != L' && (blockRefs is cs L).any (blockNames is L').contains

/-- Sealed blocks each naming the next: the first one added names an undeclared constant. -/
def cycleOk (is : Array RawInd) (cs : Array RawCtor) (cyc : List (List Name)) : Bool :=
  cyc.length ≥ 2 && cyc.all (sealedBlock is) && (cyc.zip (cyc.rotateLeft 1)).all fun (L, L') => refersTo is cs L L'

def findCycle (is : Array RawInd) (cs : Array RawCtor) : Option (List (List Name)) := Id.run do
  let bs : Array (List Name) := is.foldl (init := #[]) fun a t =>
    if a.contains t.all || !sealedBlock is t.all then a else a.push t.all
  let succ : Array (List Nat) := bs.map fun L => (List.range bs.size).filter fun j => refersTo is cs L bs[j]!
  let mut out : Array Nat := succ.map (·.length)
  let mut alive : Array Bool := bs.map fun _ => true
  let mut queue : List Nat := (List.range bs.size).filter (out[·]! == 0)
  for _ in [0:bs.size] do
    let i :: q := queue | break
    queue := q
    alive := alive.set! i false
    for j in [0:bs.size] do
      if alive[j]! && succ[j]!.contains i then
        out := out.set! j (out[j]! - 1)
        if out[j]! == 0 then queue := queue ++ [j]
  let some s := (List.range bs.size).find? (alive[·]!) | return none
  let mut path : Array Nat := #[s]
  let mut cur := s
  for _ in [0:bs.size] do
    let some nxt := succ[cur]!.find? (alive[·]!) | return none
    if let some k := path.idxOf? nxt then return some ((path.extract k path.size).toList.map (bs[·]!))
    path := path.push nxt
    cur := nxt
  return none

def axsOf (d : Dec) : Std.HashSet Name := d.out.foldl (init := {}) fun s k => match k.decl with
  | .axiomDecl v => s.insert v.name
  | _ => s

def shapeSite? (d : Dec) (is : Array RawInd) (cs : Array RawCtor) : Option (Nat × List Name × KernelClause) :=
  let axs := axsOf d
  let vals := valsOf d
  let onT (p : RawInd → Bool) (c : KernelClause) : Option (Nat × List Name × KernelClause) :=
    is.toList.findSome? fun t => if p t then some (t.line, [t.name], c) else none
  (onT (dupLps is) .dupLevels).orElse fun _ =>
  (onT (paramArity is) .paramArity).orElse fun _ =>
  (onT (notSort axs vals is) .notSort).orElse fun _ =>
  (onT (ctorHead cs) .ctorHead).orElse fun _ =>
  (cs.toList.findSome? fun c => if orphanCtor is c then some (c.line, [c.name], .orphanCtor) else none).orElse
    fun _ => (findCycle is cs).bind fun cyc =>
      if cycleOk is cs cyc then
        some ((((cyc.head?.bind (·.head?)).bind fun n => is.find? (·.name == n)).map (·.line)).getD 0, cyc.flatten,
          .blockCycle)
      else none

def shapeReject? (path : System.FilePath) : IO (Option RejectReason) := do
  let some (d, inds) ← readLenient path | return none
  let some (is, cs) := rawRecords d inds | return none
  return (shapeSite? d is cs).map fun (n, ns, c) => .kernelSim n ns c d.profile

def safeVal : Declaration → Option ConstantVal
  | .axiomDecl v => if v.isUnsafe then none else some v.toConstantVal
  | .defnDecl v => if v.safety == .safe then some v.toConstantVal else none
  | .thmDecl v => some v.toConstantVal
  | .opaqueDecl v => if v.isUnsafe then none else some v.toConstantVal
  | _ => none

/-- A Π-typed stated type fails `ensure_sort` (environment.cpp 126-131, type_checker.cpp 62-71). -/
def underApplied (tys : Tys) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => (tys.get? c).any fun (_, T) => e.getAppNumArgs < Rd.piArity T
  | _ => false

def typeNotType? (d : Dec) : Option (Nat × List Name) :=
  let tys := tysOf d
  (List.range d.out.size).findSome? fun n => d.out[n]?.bind fun k =>
    if (safeVal k.decl).any (underApplied tys ·.type) then some (n, declNamesK k) else none

def dropPis : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ _ b _ => dropPis n b
  | _, _ => none

def notPropCertain (tys : Tys) (σ : LSubst) (t : Expr) : Bool :=
  match t with
  | .sort _ => true
  | _ => match t.getAppFn with
    | .const c lc => (tys.get? c).any fun (ps, T) =>
      ps.length == lc.length && match dropPis t.getAppNumArgs T with
        | some (.forallE ..) => true
        | some (.sort l) => !maybeZero (substL (ps.zip (lc.map (substL σ))) l)
        | _ => false
    | _ => false

/-- `infer_proj` on a struct of type `S ls ..` throws (type_checker.cpp 247-292, `is_prop` 379-385). -/
def projMustFault (tys : Tys) (ind : Std.HashMap Name StructInfo) (S : Name) (i : Nat) (ls : List Level) : Bool :=
  (ind.get? S).any fun s =>
    let σ := s.lps.zip ls
    s.lps.length == ls.length && (match sortRes s.sty with
      | some .zero => true
      | some (.param p) => σ.lookup p == some .zero
      | _ => false) && go σ s.np 0 s.cty
where
  go (σ : LSubst) (np : Nat) : Nat → Expr → Bool
    | j, .forallE _ t b _ =>
      if j < np then go σ np (j + 1) b
      else if j == np + i then notPropCertain tys σ t
      else (looseBVar b 0 && notPropCertain tys σ t) || go σ np (j + 1) b
    | _, _ => false

def checkedExprs : Declaration → List Expr
  | .axiomDecl v => if v.isUnsafe then [] else [v.type]
  | .defnDecl v => if v.safety == .safe then [v.type, v.value] else []
  | .thmDecl v => [v.type, v.value]
  | .opaqueDecl v => if v.isUnsafe then [] else [v.type, v.value]
  | _ => []

/-- The types `add_inductive` checks. -/
def blockTypes : Declaration → List Expr
  | .inductDecl _ _ ts false => ts.flatMap fun t => t.type :: t.ctors.map (·.type)
  | _ => []

/-- `get_params` strips Π binders of the first type without whnf; `check_no_nested_aux` refuses the names it lists. -/
def blockClause? (d : Dec) : Option (Nat × List Name × KernelClause) :=
  let reserved : Expr → Bool
    | .const c _ | .proj c _ _ => (`_nested).isPrefixOf c
    | _ => false
  (List.range d.out.size).findSome? fun i => d.out[i]?.bind fun k => match k.decl with
    | .inductDecl _ np (t :: _) false =>
      if Rd.piArity t.type < np then some (i, declNamesK k, .paramArity)
      else if (blockTypes k.decl).any (·.find? reserved |>.isSome) then some (i, declNamesK k, .nestedPrefix)
      else none
    | _ => none

def projFaultBudget : Nat := 50000000

/-- The first entry whose checked expressions or inductive types project out of a type stated without `hasProjections`. -/
def projNoFlag? (d : Dec) : Option (Nat × List Name) :=
  let off : Std.HashSet Name := d.iflags.foldl (init := {}) fun s (n, f) => if f.hasProjections then s else s.insert n
  if off.isEmpty then none else
  (List.range d.out.size).findSome? fun i => d.out[i]?.bind fun k =>
    if (checkedExprs k.decl ++ blockTypes k.decl).any (fun e => (e.find? fun x => match x with
        | .proj S _ _ => off.contains S
        | _ => false).isSome) then some (i, declNamesK k) else none

/-- A projection of a bound variable of type `S ls ..`, in a checked expression, where `projMustFault` holds. -/
def projScan? (d : Dec) (tys : Tys) (ind : Std.HashMap Name StructInfo) : Option (Nat × Name × Nat × List Level) :=
  Id.run do
    let mut work : Array (Nat × Expr × List (Option Expr)) :=
      (List.range d.out.size).foldl (init := #[]) fun w n =>
        ((d.out[n]?.map (checkedExprs ·.decl)).getD []).foldl (fun w e => w.push (n, e, [])) w
    for _ in [0:projFaultBudget] do
      let some (n, e, ctx) := work.back? | return none
      work := work.pop
      match e with
      | .app f a => work := (work.push (n, f, ctx)).push (n, a, ctx)
      | .lam _ t b _ | .forallE _ t b _ => work := (work.push (n, t, ctx)).push (n, b, some t :: ctx)
      | .letE _ t v b _ => work := ((work.push (n, t, ctx)).push (n, v, ctx)).push (n, b, none :: ctx)
      | .mdata _ x => work := work.push (n, x, ctx)
      | .proj S i x =>
        work := work.push (n, x, ctx)
        if let .bvar k := x then
          if let some (some ty) := ctx[k]? then
            if let .const S' ls := ty.getAppFn then
              if S' == S && projMustFault tys ind S i ls then return some (n, S, i, ls)
      | _ => pure ()
    return none

def projFault? (d : Dec) : Option (Nat × List Name) :=
  (projScan? d (tysOf d) (structsOf d)).bind fun r =>
    if projMustFault (tysOf d) (structsOf d) r.2.1 r.2.2.1 r.2.2.2 then d.out[r.1]?.map fun k => (r.1, declNamesK k)
    else none

theorem projFault?_witness {d : Dec} {n : Nat} {ns : List Name} (h : projFault? d = some (n, ns)) :
    ∃ k S i ls, d.out[n]? = some k ∧ projMustFault (tysOf d) (structsOf d) S i ls = true := by
  unfold projFault? at h
  obtain ⟨⟨n', S, i, ls⟩, -, hif⟩ := Option.bind_eq_some_iff.1 h
  split at hif
  · rename_i hm
    obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.1 hif
    cases he
    exact ⟨k, S, i, ls, hk, hm⟩
  · cases hif

theorem findSome_if {α β : Type} {xs : List α} {p : α → Bool} {f : α → β} {w : β}
    (h : xs.findSome? (fun x => if p x then some (f x) else none) = some w) : ∃ x ∈ xs, p x = true ∧ f x = w := by
  obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
  by_cases hp : p x
  · simp only [hp, ↓reduceIte, Option.some.injEq] at hf; exact ⟨x, hx, hp, hf⟩
  · simp only [hp] at hf; cases hf

theorem typeNotType?_witness {d : Dec} {n : Nat} {ns : List Name} (h : typeNotType? d = some (n, ns)) :
    ∃ k v, d.out[n]? = some k ∧ safeVal k.decl = some v ∧ underApplied (tysOf d) v.type = true := by
  unfold typeNotType? at h
  obtain ⟨n', -, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k, hk, hif⟩ := Option.bind_eq_some_iff.1 hf
  split at hif
  · rename_i hany
    cases hif
    obtain ⟨v, hv, hu⟩ := (Option.any_eq_true _ _).1 hany
    exact ⟨k, v, hk, hv, hu⟩
  · cases hif

def ShapeHit (d : Dec) (is : Array RawInd) (cs : Array RawCtor) : Prop :=
  (∃ t ∈ is.toList, dupLps is t = true ∨ paramArity is t = true ∨ notSort (axsOf d) (valsOf d) is t = true ∨
      ctorHead cs t = true) ∨
    (∃ c ∈ cs.toList, orphanCtor is c = true) ∨ ∃ cyc, cycleOk is cs cyc = true

theorem orElse_some {α : Type} {a : Option α} {b : Unit → Option α} {w : α} (h : a.orElse b = some w) :
    a = some w ∨ b () = some w := by
  cases a with
  | some x => exact .inl h
  | none => exact .inr h

theorem shapeSite?_witness {d : Dec} {is : Array RawInd} {cs : Array RawCtor} {w : Nat × List Name × KernelClause}
    (h : shapeSite? d is cs = some w) : ShapeHit d is cs := by
  unfold shapeSite? at h
  dsimp only at h
  rcases orElse_some h with h | h
  · obtain ⟨t, ht, hp, -⟩ := findSome_if h; exact .inl ⟨t, ht, .inl hp⟩
  rcases orElse_some h with h | h
  · obtain ⟨t, ht, hp, -⟩ := findSome_if h; exact .inl ⟨t, ht, .inr (.inl hp)⟩
  rcases orElse_some h with h | h
  · obtain ⟨t, ht, hp, -⟩ := findSome_if h; exact .inl ⟨t, ht, .inr (.inr (.inl hp))⟩
  rcases orElse_some h with h | h
  · obtain ⟨t, ht, hp, -⟩ := findSome_if h; exact .inl ⟨t, ht, .inr (.inr (.inr hp))⟩
  rcases orElse_some h with h | h
  · obtain ⟨c, hc, hp, -⟩ := findSome_if h; exact .inr (.inl ⟨c, hc, hp⟩)
  obtain ⟨cyc, -, hif⟩ := Option.bind_eq_some_iff.1 h
  split at hif
  · rename_i hok; exact .inr (.inr ⟨cyc, hok⟩)
  · cases hif

end Sgcheck.U.Sweep
