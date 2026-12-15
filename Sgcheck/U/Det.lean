import Lean4Lean.Theory.Typing.Basic
import Lean4Lean.Theory.Typing.Lemmas
import Sgcheck.U.Store

/-! # Determinacy of a rule's variables: the definitions

`detB` is the check `ruleSlot` runs once per ι rule; `Det` is what it establishes (`detB_sound`, Inst.lean) and what
`CxOK.iota` carries. Theorems are in Inst.lean. -/

namespace Sgcheck.U
open Lean Lean4Lean

/-- The domain of the `qs.length`-th Π of `T` after instantiating the earlier ones by `qs`. -/
def domAt : VExpr → List VExpr → Option VExpr
  | .forallE A _, [] => some A
  | .forallE _ B, q :: qs => domAt (B.inst q) qs
  | _, _ => none

/-- `e` sits in `t` under application nodes only, on either side. -/
inductive Sub (e : VExpr) : VExpr → Prop
  | refl : Sub e e
  | fn {f a : VExpr} : Sub e f → Sub e (.app f a)
  | arg {f a : VExpr} : Sub e a → Sub e (.app f a)

/-- `x` is an argument of a spine inside `t` whose head `h` is a closed term of type `T` (a constant, in the rules
`detB` accepts), and `D` is `T`'s domain there. The head is a typed closed term, not a constant name, so an
occurrence survives level instantiation (`Occ.instL`) and the store's level normalization (`Occ.normLvE`). -/
def Occ (env : VEnv) (U : Nat) (t x D : VExpr) : Prop :=
  ∃ h T qs rest, env.HasType U [] h T ∧ Sub ((qs ++ x :: rest).foldl .app h) t ∧ domAt T qs = some D

theorem Occ.mono {env env' : VEnv} {U : Nat} {t x D : VExpr} (henv : env ≤ env') (h : Occ env U t x D) :
    Occ env' U t x D :=
  let ⟨h0, T, qs, rest, hh, hs, hd⟩ := h
  ⟨h0, T, qs, rest, VEnv.HasType.mono henv hh, hs, hd⟩

/-- A telescope's binder types after its outermost variable is replaced by `a`. -/
def instTel (a : VExpr) (Cs : List VExpr) : List VExpr := Cs.mapIdx fun j C => C.inst a j

/-- Every variable of the telescope `Cs` (outermost first) has an occurrence in the body `b` whose domain is its
binder type, lifted to the body's context. -/
def Det (env : VEnv) (U : Nat) (Cs : List VExpr) (b : VExpr) : Prop :=
  ∀ i (h : i < Cs.length), Occ env U b (.bvar (Cs.length - 1 - i)) ((Cs[i]).liftN (Cs.length - i))

/-- Determinacy is monotone in the environment (`CxOK.iota` across `addConst`/`addDefEq`). -/
theorem Det.mono {env env' : VEnv} {U : Nat} {Cs : List VExpr} {b : VExpr} (henv : env ≤ env') (h : Det env U Cs b) :
    Det env' U Cs b := fun i hi => (h i hi).mono henv

/-- The checker's β sequence: each argument replaces the telescope's outermost variable. -/
def seqB : List VExpr → VExpr → List VExpr → VExpr
  | C :: Cs, b, a :: as => seqB (instTel a Cs) (b.inst a Cs.length) as
  | _, b, _ => b

/-- The `i`-th binder type of `Cs` after the arguments before it are substituted. -/
def domTel : List VExpr → List VExpr → Nat → VExpr
  | C :: _, _, 0 => C
  | _ :: Cs, a :: as, i + 1 => domTel (instTel a Cs) as i
  | _, _, _ => default

/-- The variables `#(n-1), …, #0`. -/
def varsL : Nat → List VExpr
  | 0 => []
  | n + 1 => .bvar n :: varsL n

/-- A λ telescope over binder types `Cs` (outermost first). -/
def lamTel : List VExpr → VExpr → VExpr
  | [], b => b
  | C :: Cs, b => .lam C (lamTel Cs b)

/-- A Π telescope over binder types `Cs` (outermost first). -/
def forallTel : List VExpr → VExpr → VExpr
  | [], B => B
  | C :: Cs, B => .forallE C (forallTel Cs B)

/-- `e` as its head and arguments. -/
def appSpine : VExpr → List VExpr → VExpr × List VExpr
  | .app f a, acc => appSpine f (a :: acc)
  | e, acc => (e, acc)

/-- A term's outer λ telescope (binder types, outermost first) and body. -/
def lamSplit : VExpr → List VExpr × VExpr
  | .lam A b => (A :: (lamSplit b).1, (lamSplit b).2)
  | e => ([], e)

/-- `t`'s own spine has `x` as an argument of a constant head with well-formed levels at `uv`, and the constant's
type has domain `D` there. -/
def hitB (env : VEnv) (uv : Nat) (x D t : VExpr) : Bool :=
  match appSpine t [] with
  | (.const c ls, args) => match env.constants c with
    | some ci => decide (∀ l ∈ ls, l.WF uv) && ls.length == ci.uvars &&
        (List.range args.length).any fun j =>
          decide (args[j]? = some x) && decide (domAt (ci.type.instL ls) (args.take j) = some D)
    | none => false
  | _ => false

/-- `hitB` at some application subterm of `t` (through application nodes only, as `Sub`). -/
def occB (env : VEnv) (uv : Nat) (x D : VExpr) : VExpr → Bool
  | .app f a => hitB env uv x D (.app f a) || occB env uv x D f || occB env uv x D a
  | t => hitB env uv x D t

/-- Every variable of the rule's λ telescope has an occurrence `occB` finds: the check that makes a rule usable by
ι. A rule failing it is never offered. -/
def detB (env : VEnv) (df : VDefEq) : Bool :=
  let Cs := (lamSplit df.lhs).1
  (List.range Cs.length).all fun i =>
    occB env df.uvars (.bvar (Cs.length - 1 - i)) ((Cs[i]?.getD default).liftN (Cs.length - i)) (lamSplit df.lhs).2

end Sgcheck.U
