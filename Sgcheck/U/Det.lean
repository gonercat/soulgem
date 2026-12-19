module

public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.Typing.Lemmas
public import Sgcheck.U.Store
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Determinacy of a rule's variables: the definitions -/

namespace Sgcheck.U
open Lean Lean4Lean

/-- The domain of the `qs.length`-th Π of `T` after instantiating the earlier ones by `qs`. -/
def domAt : VExpr → List VExpr → Option VExpr
  | .forallE A _, [] => some A
  | .forallE _ B, q :: qs => domAt (B.inst q) qs
  | _, _ => none

inductive Sub (e : VExpr) : VExpr → Prop
  | refl : Sub e e
  | fn {f a : VExpr} : Sub e f → Sub e (.app f a)
  | arg {f a : VExpr} : Sub e a → Sub e (.app f a)

def Occ (env : VEnv) (U : Nat) (t x D : VExpr) : Prop :=
  ∃ h T qs rest, env.HasType U [] h T ∧ Sub ((qs ++ x :: rest).foldl .app h) t ∧ domAt T qs = some D

theorem Occ.mono {env env' : VEnv} {U : Nat} {t x D : VExpr} (henv : env ≤ env') (h : Occ env U t x D) :
    Occ env' U t x D :=
  let ⟨h0, T, qs, rest, hh, hs, hd⟩ := h
  ⟨h0, T, qs, rest, VEnv.HasType.mono henv hh, hs, hd⟩

def instTel (a : VExpr) (Cs : List VExpr) : List VExpr := Cs.mapIdx fun j C => C.inst a j

def Det (env : VEnv) (U : Nat) (Cs : List VExpr) (b : VExpr) : Prop :=
  ∀ i (h : i < Cs.length), Occ env U b (.bvar (Cs.length - 1 - i)) ((Cs[i]).liftN (Cs.length - i))

theorem Det.mono {env env' : VEnv} {U : Nat} {Cs : List VExpr} {b : VExpr} (henv : env ≤ env') (h : Det env U Cs b) :
    Det env' U Cs b := fun i hi => (h i hi).mono henv

def seqB : List VExpr → VExpr → List VExpr → VExpr
  | _C :: Cs, b, a :: as => seqB (instTel a Cs) (b.inst a Cs.length) as
  | _, b, _ => b

def domTel : List VExpr → List VExpr → Nat → VExpr
  | C :: _, _, 0 => C
  | _ :: Cs, a :: as, i + 1 => domTel (instTel a Cs) as i
  | _, _, _ => default

def varsL : Nat → List VExpr
  | 0 => []
  | n + 1 => .bvar n :: varsL n

def lamTel : List VExpr → VExpr → VExpr
  | [], b => b
  | C :: Cs, b => .lam C (lamTel Cs b)

def forallTel : List VExpr → VExpr → VExpr
  | [], B => B
  | C :: Cs, B => .forallE C (forallTel Cs B)

def appSpine : VExpr → List VExpr → VExpr × List VExpr
  | .app f a, acc => appSpine f (a :: acc)
  | e, acc => (e, acc)

def lamSplit : VExpr → List VExpr × VExpr
  | .lam A b => (A :: (lamSplit b).1, (lamSplit b).2)
  | e => ([], e)

def hitB (env : VEnv) (uv : Nat) (x D t : VExpr) : Bool :=
  match appSpine t [] with
  | (.const c ls, args) => match env.constants c with
    | some ci => decide (∀ l ∈ ls, l.WF uv) && ls.length == ci.uvars &&
        (List.range args.length).any fun j =>
          decide (args[j]? = some x) && (decide (domAt (ci.type.instL ls) (args.take j) = some D) ||
            decide (domAt (normLvE (ci.type.instL ls)) (args.take j) = some D))
    | none => false
  | _ => false

def occB (env : VEnv) (uv : Nat) (x D : VExpr) : VExpr → Bool
  | .app f a => hitB env uv x D (.app f a) || occB env uv x D f || occB env uv x D a
  | t => hitB env uv x D t

def detB (env : VEnv) (df : VDefEq) : Bool :=
  let Cs := (lamSplit df.lhs).1
  (List.range Cs.length).all fun i =>
    occB env df.uvars (.bvar (Cs.length - 1 - i)) ((Cs[i]?.getD default).liftN (Cs.length - i)) (lamSplit df.lhs).2

end Sgcheck.U
