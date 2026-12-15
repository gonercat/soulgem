import Lean.Declaration
import Lean.Data.NameMap
import Std.Data.HashMap

/-!
# P's structural functions

P is a Lean definition whose meaning should be what its binary computes, so it avoids opaque functions where it can:
`Expr.eqv`/`Expr.equal` and `Level.beq` are opaque externs (src/Lean/Expr.lean:803-818,
src/Lean/Level.lean:255 at 4.36) and `Expr.foldConsts` is an opaque `implemented_by` (src/Lean/Util/FoldConsts.lean:52).
This module holds the structural replacements. One opaque value
remains on P's path: `Name.hash` (the opaque `mixHash` over `String.hash`) orders `NameSet`, and so the order in which
the vendored Replay visits names. `Expr.hash` (also `mixHash`) only picks a
bucket in `constNamesV`'s visited set, where `skelEq` decides. It sits below `Policy/ReplayModel.lean` so that the vendored Replay
and the model can use them too: the vendored comparisons call `ciEq`, and the model's used-constant sets come from
`usedConsts`.
-/

namespace Soulgem.Policy

open Lean

/-! ## Structural equality on R's parse -/

/-- Levels as R's parse builds them: zero, succ, max, imax, param (Parse.lean:128-145). A metavariable level is never
parsed; two compare equal when they are the same metavariable, so that `levelEq` is reflexive (`levelEq_refl`, which
`exprEqP`'s pointer shortcut needs). -/
def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a.name == b.name
  | _, _ => false

def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

theorem levelEq_refl : ∀ l, levelEq l l = true
  | .zero => rfl
  | .succ a => by simp [levelEq, levelEq_refl a]
  | .max a b => by simp [levelEq, levelEq_refl a, levelEq_refl b]
  | .imax a b => by simp [levelEq, levelEq_refl a, levelEq_refl b]
  | .param _ => by simp [levelEq]
  | .mvar _ => by simp [levelEq]

theorem levelsEq_refl : ∀ ls, levelsEq ls ls = true
  | [] => rfl
  | l :: ls => by simp [levelsEq, levelEq_refl l, levelsEq_refl ls]

/-- Alpha-equivalence, the equality Replay itself compares declarations with (`ConstantInfo`'s `==`, whose `Expr`
instance is `Expr.eqv`, "binder annotations are ignored": src/Lean/Expr.lean:803-811, used at Replay.lean
`checkPostponedConstructors`/`checkPostponedRecursors`): every field but binder names, binder info and `mdata`
payloads, which neither the kernel's verdicts nor Spec_K's `VExpr` read (the kernel steps under `mdata`, TrK erases
it). Binder names must be left out: the two official 4.36 exports (the Arena's Init and Mathlib fc4f59e5) give some
members of `B_K` different binder names (`Bool.and (a b)` against `(x y)`, hygienic suffixes with different
hashes), so literal equality refuses Mathlib. `nondep`, literals and projections are compared.

R's parse builds no free variable or metavariable and `.mdata {}` only (Parse.lean:254), so on every expression it
builds this agrees with a relation that took two `mdata` nodes as equal only when both payloads were
empty and every variable as unequal. The present cases make the relation reflexive (`exprEq_refl`), which the
pointer shortcut of `exprEqP` needs: without it `accounted` compares each declaration Replay sent as given with
itself by a tree walk. -/
def exprEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a.name == b.name
  | .mvar a, .mvar b => a.name == b.name
  | .sort u, .sort v => levelEq u v
  | .const n us, .const m vs => n == m && levelsEq us vs
  | .app f a, .app g b => exprEq f g && exprEq a b
  | .lam _ t b _, .lam _ s c _ => exprEq t s && exprEq b c
  | .forallE _ t b _, .forallE _ s c _ => exprEq t s && exprEq b c
  | .letE _ t v b nd, .letE _ s w c nd' => nd == nd' && exprEq t s && exprEq v w && exprEq b c
  | .lit (.natVal n), .lit (.natVal m) => n == m
  | .lit (.strVal x), .lit (.strVal y) => x == y
  | .mdata _ e, .mdata _ e' => exprEq e e'
  | .proj s i e, .proj s' j e' => s == s' && i == j && exprEq e e'
  | _, _ => false

theorem exprEq_refl : ∀ e, exprEq e e = true
  | .bvar _ | .fvar _ | .mvar _ => by simp [exprEq]
  | .sort u => by simp [exprEq, levelEq_refl]
  | .const _ us => by simp [exprEq, levelsEq_refl]
  | .app f a => by simp [exprEq, exprEq_refl f, exprEq_refl a]
  | .lam _ t b _ => by simp [exprEq, exprEq_refl t, exprEq_refl b]
  | .forallE _ t b _ => by simp [exprEq, exprEq_refl t, exprEq_refl b]
  | .letE _ t v b _ => by simp [exprEq, exprEq_refl t, exprEq_refl v, exprEq_refl b]
  | .lit (.natVal _) | .lit (.strVal _) => by simp [exprEq]
  | .mdata _ e => by simp [exprEq, exprEq_refl e]
  | .proj _ _ e => by simp [exprEq, exprEq_refl e]

/-- `exprEq` with core's pointer shortcut at every child pair (`withPtrEq`, as `skelEqF`): the result carries its
equation, so the value is `exprEq`'s by construction. -/
def exprEqF : (a b : Expr) → {r : Bool // r = exprEq a b}
  | .app f a, .app g b =>
      ⟨withPtrEq f g (fun _ => (exprEqF f g).1) (fun h => by subst h; rw [(exprEqF f f).2, exprEq_refl]) &&
        withPtrEq a b (fun _ => (exprEqF a b).1) (fun h => by subst h; rw [(exprEqF a a).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF f g).2, (exprEqF a b).2]⟩
  | .lam _ t b _, .lam _ s c _ =>
      ⟨withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF b c).2]⟩
  | .forallE _ t b _, .forallE _ s c _ =>
      ⟨withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF b c).2]⟩
  | .letE _ t v b nd, .letE _ s w c nd' =>
      ⟨nd == nd' &&
        withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq v w (fun _ => (exprEqF v w).1) (fun h => by subst h; rw [(exprEqF v v).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF v w).2, (exprEqF b c).2]⟩
  | .mdata _ e, .mdata _ e' =>
      ⟨withPtrEq e e' (fun _ => (exprEqF e e').1) (fun h => by subst h; rw [(exprEqF e e).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF e e').2]⟩
  | .proj s i e, .proj s' j e' =>
      ⟨s == s' && i == j &&
        withPtrEq e e' (fun _ => (exprEqF e e').1) (fun h => by subst h; rw [(exprEqF e e).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF e e').2]⟩
  | a, b => ⟨exprEq a b, rfl⟩

/-- `exprEq a b`, with the pointer shortcut at the root too: what P's comparisons call. -/
def exprEqP (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => (exprEqF a b).1) (fun h => by subst h; rw [(exprEqF a a).2, exprEq_refl])

theorem exprEqP_eq (a b : Expr) : exprEqP a b = exprEq a b := by
  simp only [exprEqP, withPtrEq, (exprEqF a b).2]

def cvalEq (a b : ConstantVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && exprEqP a.type b.type

def rulesEq : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | r :: rs, q :: qs => r.ctor == q.ctor && r.nfields == q.nfields && exprEqP r.rhs q.rhs && rulesEq rs qs
  | _, _ => false

/-- P's equality: every field of the `ConstantInfo` R's parser builds, expressions by `exprEq` (alpha-equivalence; see `exprEq` for why they are left out), computed as `exprEqP`
(`exprEqP_eq`). -/
def ciEq : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => cvalEq a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.hints == b.hints &&
        a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.isUnsafe == b.isUnsafe &&
        a.all == b.all
  | .quotInfo a, .quotInfo b => cvalEq a.toConstantVal b.toConstantVal && a.kind == b.kind
  | .inductInfo a, .inductInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
        a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx &&
        a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.all == b.all && a.numParams == b.numParams &&
        a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
        rulesEq a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

/-! ## Used constants, structurally -/

/-- Equality up to what the constant walk reads: the shape, `.const` names and a projection's structure name.
Binder names and info, levels, literals, indices and `mdata` payloads are not compared, and every leaf without a
constant is equal to a leaf of its own kind. Two `skelEqS`-equal terms contain the same constants at the same
positions, so `constNamesV` may skip one once it has walked the other. -/
def skelEqS : Expr → Expr → Bool
  | .const n _, .const m _ => n == m
  | .app f a, .app g b => skelEqS f g && skelEqS a b
  | .lam _ t b _, .lam _ s c _ => skelEqS t s && skelEqS b c
  | .forallE _ t b _, .forallE _ s c _ => skelEqS t s && skelEqS b c
  | .letE _ t v b _, .letE _ s w c _ => skelEqS t s && skelEqS v w && skelEqS b c
  | .mdata _ e, .mdata _ e' => skelEqS e e'
  | .proj s _ e, .proj s' _ e' => s == s' && skelEqS e e'
  | .bvar _, .bvar _ | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ | .lit _, .lit _ => true
  | _, _ => false

theorem skelEqS_refl : ∀ e, skelEqS e e = true
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => rfl
  | .const n _ => by simp [skelEqS]
  | .app f a => by simp [skelEqS, skelEqS_refl f, skelEqS_refl a]
  | .lam _ t b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl b]
  | .forallE _ t b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl b]
  | .letE _ t v b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl v, skelEqS_refl b]
  | .mdata _ e => by simp [skelEqS, skelEqS_refl e]
  | .proj s _ e => by simp [skelEqS, skelEqS_refl e]

/-- `skelEqS` with core's pointer shortcut at every node (`withPtrEq`, Init/Util.lean:162 at 4.36: logically `k ()`;
the compiler returns `true` without running `k` when both arguments are one object, which the obligation
`a = b → k () = true`, here `skelEqS_refl`, makes the same value). The result carries its equation, so the value is
`skelEqS` by construction. -/
def skelEqF : (a b : Expr) → {r : Bool // r = skelEqS a b}
  | .app f a, .app g b =>
      ⟨withPtrEq f g (fun _ => (skelEqF f g).1) (fun h => by subst h; rw [(skelEqF f f).2, skelEqS_refl]) &&
        withPtrEq a b (fun _ => (skelEqF a b).1) (fun h => by subst h; rw [(skelEqF a a).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF f g).2, (skelEqF a b).2]⟩
  | .lam _ t b _, .lam _ s c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF b c).2]⟩
  | .forallE _ t b _, .forallE _ s c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF b c).2]⟩
  | .letE _ t v b _, .letE _ s w c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq v w (fun _ => (skelEqF v w).1) (fun h => by subst h; rw [(skelEqF v v).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF v w).2, (skelEqF b c).2]⟩
  | .mdata _ e, .mdata _ e' =>
      ⟨withPtrEq e e' (fun _ => (skelEqF e e').1) (fun h => by subst h; rw [(skelEqF e e).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF e e').2]⟩
  | .proj s _ e, .proj s' _ e' =>
      ⟨s == s' &&
        withPtrEq e e' (fun _ => (skelEqF e e').1) (fun h => by subst h; rw [(skelEqF e e).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF e e').2]⟩
  | a, b => ⟨skelEqS a b, rfl⟩

/-- `skelEqS a b`, with the pointer shortcut at the root too. -/
def skelEq (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => (skelEqF a b).1) (fun h => by subst h; rw [(skelEqF a a).2, skelEqS_refl])

/-- The compound subterms a walk has entered, bucketed by `Expr.hash`. The hash only picks a bucket: `has` answers
`true` only through `skelEq`, so any hash gives the same answers up to misses, and a miss only walks again. -/
abbrev Visited := Std.HashMap UInt64 (List Expr)

def Visited.has (v : Visited) (e : Expr) : Bool := (v.getD e.hash []).any (skelEq e ·)

def Visited.add (v : Visited) (e : Expr) : Visited := v.insert e.hash (e :: v.getD e.hash [])

/-- The constants occurring in `e`, inserted into `acc`: what `Expr.foldConsts` visits (src/Lean/Util/FoldConsts.lean
`FoldConstsImpl.fold`, :24-45: `.const` names and a projection's structure name, under every binder domain and body,
`let` type, value and body, `mdata` and `proj` bodies).

It walks the term's DAG, not its tree, as `foldConsts` does with its pointer cache: a compound subterm `skelEq` to
one already entered is skipped. The value is the tree walk's: a skipped subterm's constants are those of a subterm entered earlier,
which is not one of its ancestors (an ancestor is larger, `skelEq` keeps the shape) and so was walked to the end, and
inserting a name already in a `NameSet` returns the set unchanged (`TreeSet.insert` is `insertIfNew`,
Std/Data/TreeSet/Basic.lean:98-108 at 4.36). The used-constants differential (Policy/Main.lean) compares the
result with `getUsedConstantsAsSet` on every constant of E on every run. -/
def constNamesV : Expr → NameSet → Visited → NameSet × Visited
  | .const n _, acc, v => (acc.insert n, v)
  | e@(.app f a), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV f acc (v.add e); constNamesV a acc v
  | e@(.lam _ t b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e); constNamesV b acc v
  | e@(.forallE _ t b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e); constNamesV b acc v
  | e@(.letE _ t x b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e)
        let (acc, v) := constNamesV x acc v
        constNamesV b acc v
  | e@(.mdata _ b), acc, v => if v.has e then (acc, v) else constNamesV b acc (v.add e)
  | e@(.proj s _ b), acc, v => if v.has e then (acc, v) else constNamesV b (acc.insert s) (v.add e)
  | _, acc, v => (acc, v)

def constNames (e : Expr) (acc : NameSet) : NameSet := (constNamesV e acc {}).1

/-- `ConstantInfo.getUsedConstantsAsSet` (src/Lean/Util/FoldConsts.lean:67-74 at 4.36), structurally: the type's
constants, then the value's (`value? (allowOpaque := true)`: definitions, theorems, opaques), else an inductive's
constructors, a constructor's own name, a recursor's `all`. A `NameSet` is a size-bounded search tree ordered by
`Name.quickCmp` (`Std.TreeSet`, Lean/Data/NameMap/Basic.lean:50 at 4.36), so equal sets iterate in the same order: the `policy` binary compares this with the opaque original on every
constant of E (`used-constants differential`). -/
def usedConsts (c : ConstantInfo) : NameSet :=
  let ty := constNames c.type {}
  match c with
  | .defnInfo v => constNames v.value ty
  | .thmInfo v => constNames v.value ty
  | .opaqueInfo v => constNames v.value ty
  | .inductInfo v => v.ctors.foldl (·.insert ·) ty
  | .ctorInfo v => ty.insert v.name
  | .recInfo v => v.all.foldl (·.insert ·) ty
  | _ => ty

end Soulgem.Policy
