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

/-! ## `detB` with each spine's argument domains computed once -/

def domHd : VExpr → Option VExpr
  | .forallE A _ => some A
  | _ => none

def stepT : VExpr → VExpr → VExpr
  | .forallE _ B, q => B.inst q
  | _, _ => .bvar 0

def hitsAt : List VExpr → VExpr → VExpr → List (VExpr × Option VExpr × Option VExpr)
  | [], _, _ => []
  | q :: qs, T, T' => (q, domHd T, domHd T') :: hitsAt qs (stepT T q) (stepT T' q)

def hitL (env : VEnv) (uv : Nat) (t : VExpr) : List (VExpr × Option VExpr × Option VExpr) :=
  match appSpine t [] with
  | (.const c ls, args) => match env.constants c with
    | some ci => if decide (∀ l ∈ ls, l.WF uv) && ls.length == ci.uvars then
        hitsAt args (ci.type.instL ls) (normLvE (ci.type.instL ls)) else []
    | none => []
  | _ => []

def occL (env : VEnv) (uv : Nat) : VExpr → List (VExpr × Option VExpr × Option VExpr)
  | .app f a => hitL env uv (.app f a) ++ occL env uv f ++ occL env uv a
  | t => hitL env uv t

mutual
/-- `occL` with `hitL` read at each maximal spine only (a partial spine's list is a prefix of it). -/
def occS (env : VEnv) (uv : Nat) : VExpr → List (VExpr × Option VExpr × Option VExpr)
  | .app f a => hitL env uv (.app f a) ++ occP env uv f ++ occS env uv a
  | t => hitL env uv t

def occP (env : VEnv) (uv : Nat) : VExpr → List (VExpr × Option VExpr × Option VExpr)
  | .app f a => occP env uv f ++ occS env uv a
  | t => hitL env uv t
end

def hitM (x D : VExpr) (p : VExpr × Option VExpr × Option VExpr) : Bool :=
  decide (p.1 = x) && (decide (p.2.1 = some D) || decide (p.2.2 = some D))

def detBFast (env : VEnv) (df : VDefEq) : Bool :=
  let Cs := (lamSplit df.lhs).1
  let occs := occS env df.uvars (lamSplit df.lhs).2
  (List.range Cs.length).all fun i =>
    occs.any (hitM (.bvar (Cs.length - 1 - i)) ((Cs[i]?.getD default).liftN (Cs.length - i)))

theorem domAt_nil (T : VExpr) : domAt T [] = domHd T := by cases T <;> rfl

theorem domAt_cons (T q : VExpr) (qs : List VExpr) : domAt T (q :: qs) = domAt (stepT T q) qs := by
  cases T <;> (try rfl) <;> cases qs <;> rfl

theorem any_range_hitsAt (x D : VExpr) : ∀ (args : List VExpr) (T T' : VExpr),
    ((List.range args.length).any fun j => decide (args[j]? = some x) &&
      (decide (domAt T (args.take j) = some D) || decide (domAt T' (args.take j) = some D))) =
    (hitsAt args T T').any (hitM x D)
  | [], _, _ => rfl
  | q :: qs, T, T' => by
    rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map, hitsAt, List.any_cons,
      ← any_range_hitsAt x D qs (stepT T q) (stepT T' q)]
    simp only [Function.comp_def, List.getElem?_cons_succ, List.take_succ_cons, domAt_cons, List.getElem?_cons_zero,
      List.take_zero, domAt_nil, hitM, Option.some.injEq]

theorem hitB_eq (env : VEnv) (uv : Nat) (x D t : VExpr) : hitB env uv x D t = (hitL env uv t).any (hitM x D) := by
  unfold hitB hitL
  split
  · split
    · split <;> simp_all [any_range_hitsAt]
    · rfl
  · rfl

theorem occB_eq (env : VEnv) (uv : Nat) (x D : VExpr) : ∀ t, occB env uv x D t = (occL env uv t).any (hitM x D)
  | .app f a => by
    rw [occB, occL, List.any_append, List.any_append, hitB_eq, occB_eq env uv x D f, occB_eq env uv x D a]
  | .bvar _ | .sort _ | .const .. | .lam .. | .forallE .. => by
    rw [occB, occL, hitB_eq] <;> exact fun _ _ h => VExpr.noConfusion h

theorem appSpine_acc : ∀ (t : VExpr) (acc : List VExpr),
    appSpine t acc = ((appSpine t []).1, (appSpine t []).2 ++ acc)
  | .app f a, acc => by
    rw [appSpine, appSpine, appSpine_acc f (a :: acc), appSpine_acc f [a]]
    simp
  | .bvar _, _ | .sort _, _ | .const .., _ | .lam .., _ | .forallE .., _ => rfl

theorem hitsAt_any_append (p : VExpr × Option VExpr × Option VExpr → Bool) :
    ∀ (l m : List VExpr) (T T' : VExpr), (hitsAt l T T').any p = true → (hitsAt (l ++ m) T T').any p = true
  | [], _, _, _, h => by simp [hitsAt] at h
  | q :: qs, m, T, T', h => by
    simp only [List.cons_append, hitsAt, List.any_cons, Bool.or_eq_true] at h ⊢
    exact h.imp id (hitsAt_any_append p qs m _ _)

theorem hitL_app_mono {env : VEnv} {uv : Nat} {f a : VExpr} {p : VExpr × Option VExpr × Option VExpr → Bool}
    (h : (hitL env uv f).any p = true) : (hitL env uv (.app f a)).any p = true := by
  have e : appSpine (.app f a) [] = ((appSpine f []).1, (appSpine f []).2 ++ [a]) := appSpine_acc f [a]
  unfold hitL at h ⊢
  rw [e]
  rcases hs : appSpine f [] with ⟨hd, args⟩
  rw [hs] at h
  cases hd with
  | const c ls =>
    simp only at h ⊢
    cases hc : env.constants c with
    | none => rw [hc] at h; simp at h
    | some ci =>
      by_cases hk : (decide (∀ l ∈ ls, l.WF uv) && ls.length == ci.uvars) = true
      · simp only [hc, hk, ↓reduceIte] at h ⊢
        exact hitsAt_any_append p _ _ _ _ h
      · simp [hc, hk] at h
  | _ => simp at h

theorem occL_any (env : VEnv) (uv : Nat) (p : VExpr × Option VExpr × Option VExpr → Bool) : ∀ t,
    (occL env uv t).any p = (occS env uv t).any p ∧
      (occL env uv t).any p = ((hitL env uv t).any p || (occP env uv t).any p)
  | .app f a => by
    obtain ⟨-, hf⟩ := occL_any env uv p f
    obtain ⟨ha, -⟩ := occL_any env uv p a
    rw [occL, occS, occP, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, hf, ha]
    cases hH : (hitL env uv (.app f a)).any p
    · cases hHf : (hitL env uv f).any p
      · simp
      · exact absurd (hitL_app_mono (a := a) hHf) (by simp [hH])
    · simp
  | .bvar _ | .sort _ | .const .. | .lam .. | .forallE .. => by
    refine ⟨?_, ?_⟩ <;> simp only [occL.eq_def, occS.eq_def, occP.eq_def, Bool.or_self]

@[csimp] theorem detB_eq_detBFast : @detB = @detBFast := by
  funext env df
  simp only [detB, detBFast, occB_eq, (occL_any env _ _ _).1]

end Sgcheck.U
