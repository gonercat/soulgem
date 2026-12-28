module

public import Soulgem.Rules.LeanRules

/-! Composition of substitutions. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

theorem shift_zero {t : Term} {k : Nat} : t.shift 0 k = t := by
  induction t generalizing k with
  | var i => simp [shift]
  | _ => simp_all [shift]

theorem subst_congr {t : Term} {σ τ : Nat → Term} (h : ∀ i, σ i = τ i) : t.subst σ = t.subst τ := by
  rw [show σ = τ from funext h]

theorem shift_eq_subst {t : Term} {m k : Nat} : t.shift m k = t.subst fun i => if i < k then var i else var (i + m) := by
  induction t generalizing k with
  | var i => rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [shift, subst, ihf, iha]
  | proj _ _ s ih => simp only [shift, subst, ih]
  | lam A b ihA ihb | pi A b ihA ihb | letE A e b ihA ihe ihb =>
    simp only [shift, subst, *]
    congr 1
    refine subst_congr fun i => ?_
    cases i with
    | zero => rfl
    | succ i =>
      simp only [up, Nat.add_lt_add_iff_right]
      split <;> simp only [shift, Nat.not_lt_zero, ite_false]
      congr 1; omega

theorem shift_subst {t : Term} {m k : Nat} {τ : Nat → Term} :
    (t.shift m k).subst τ = t.subst fun i => if i < k then τ i else τ (i + m) := by
  induction t generalizing k τ with
  | var i => simp only [shift, subst]; split <;> rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [shift, subst, ihf, iha]
  | proj _ _ s ih => simp only [shift, subst, ih]
  | lam A b ihA ihb | pi A b ihA ihb | letE A e b ihA ihe ihb =>
    simp only [shift, subst, *]
    congr 1
    refine subst_congr fun i => ?_
    cases i with
    | zero => rfl
    | succ i =>
      simp only [up, Nat.add_lt_add_iff_right]
      split
      · rfl
      · rw [show i + 1 + m = i + m + 1 by omega]

theorem shift0_subst {t : Term} {m : Nat} {τ : Nat → Term} : (t.shift m 0).subst τ = t.subst fun i => τ (i + m) := by
  rw [shift_subst]; simp only [Nat.not_lt_zero, ite_false]

theorem subst_shift {t : Term} {m k : Nat} {σ : Nat → Term} : (t.subst σ).shift m k = t.subst fun i => (σ i).shift m k := by
  induction t generalizing k σ with
  | var i => rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [shift, subst, ihf, iha]
  | proj _ _ s ih => simp only [shift, subst, ih]
  | lam A b ihA ihb | pi A b ihA ihb | letE A e b ihA ihe ihb =>
    simp only [shift, subst, *]
    congr 1
    refine subst_congr fun i => ?_
    cases i with
    | zero => simp [up, shift]
    | succ i =>
      simp only [up]
      rw [shift_eq_subst (k := k + 1), shift0_subst, shift_eq_subst (t := (σ i).shift m k), shift_subst]
      refine subst_congr fun j => ?_
      simp only [Nat.add_lt_add_iff_right, Nat.not_lt_zero, ite_false]
      split
      · rfl
      · congr 1; omega

theorem subst_subst {t : Term} {σ τ : Nat → Term} : (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t generalizing σ τ with
  | var i => rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | proj _ _ s ih => simp only [subst, ih]
  | lam A b ihA ihb | pi A b ihA ihb | letE A e b ihA ihe ihb =>
    simp only [subst, *]
    congr 1
    refine subst_congr fun i => ?_
    cases i with
    | zero => rfl
    | succ i => simp only [up, shift0_subst, subst_shift]

theorem subst_var {t : Term} : t.subst var = t := by
  rw [show var = fun i => if i < 0 then var i else var (i + 0) by funext i; simp, ← shift_eq_subst, shift_zero]

theorem instL_shift {t : Term} {m k : Nat} {ls : List Level} : (t.shift m k).instL ls = (t.instL ls).shift m k := by
  induction t generalizing k with
  | var i => simp only [shift, instL]; split <;> rfl
  | _ => simp_all only [shift, instL]

theorem instL_subst {t : Term} {σ : Nat → Term} {ls : List Level} :
    (t.subst σ).instL ls = (t.instL ls).subst fun i => (σ i).instL ls := by
  induction t generalizing σ with
  | var i => rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [instL, subst, ihf, iha]
  | proj _ _ s ih => simp only [instL, subst, ih]
  | lam A b ihA ihb | pi A b ihA ihb | letE A e b ihA ihe ihb =>
    simp only [instL, subst, *]
    congr 1
    refine subst_congr fun i => ?_
    cases i with
    | zero => rfl
    | succ i => simp only [up, instL_shift]

theorem subst_apps {f : Term} {as : List Term} {σ : Nat → Term} : (f.apps as).subst σ = (f.subst σ).apps (as.map (·.subst σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem instL_apps {f : Term} {as : List Term} {ls : List Level} : (f.apps as).instL ls = (f.instL ls).apps (as.map (·.instL ls)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem shift_apps {f : Term} {as : List Term} {m k : Nat} : (f.apps as).shift m k = (f.shift m k).apps (as.map (·.shift m k)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem subst_agree {t : Term} : ∀ {σ τ : Nat → Term}, (∀ i, t.hasVar i → σ i = τ i) → t.subst σ = t.subst τ := by
  have up {b : Term} {σ τ : Nat → Term} (h : ∀ i, b.hasVar (i + 1) → σ i = τ i) : ∀ i, b.hasVar i → Term.up σ i = Term.up τ i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact congrArg (·.shift 1 0) (h i hi)
  induction t with
  | var i => exact fun h => h i (by simp [hasVar])
  | sort | const | lit => exact fun _ => rfl
  | app a b ia ib =>
    intro σ τ h; simp only [hasVar, Bool.or_eq_true] at h
    simp only [subst, ia fun i hi => h i (.inl hi), ib fun i hi => h i (.inr hi)]
  | lam a b ia ib | pi a b ia ib =>
    intro σ τ h; simp only [hasVar, Bool.or_eq_true] at h
    simp only [subst, ia fun i hi => h i (.inl hi), ib (up fun i hi => h i (.inr hi))]
  | letE a e b ia ie ib =>
    intro σ τ h; simp only [hasVar, Bool.or_eq_true] at h
    simp only [subst, ia fun i hi => h i (.inl (.inl hi)), ie fun i hi => h i (.inl (.inr hi)), ib (up fun i hi => h i (.inr hi))]
  | proj _ _ s ih => intro σ τ h; simp only [subst, ih h]

theorem spine_apps {f : Term} {as : List Term} : (f.apps as).spine = (f.spine.1, f.spine.2 ++ as) := by
  induction as generalizing f with
  | nil => simp [apps]
  | cons a as ih => exact ih.trans (by simp [spine])

theorem eqUp_refl {t : Term} : t.EqUpToLevels t := by
  induction t with
  | var | lit => rfl
  | sort => exact fun _ => rfl
  | const => exact ⟨rfl, fun _ => rfl⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact ⟨h1, h2⟩
  | letE _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | proj _ _ _ h1 => exact ⟨rfl, rfl, h1⟩

theorem shift_shift {t : Term} {m n k c : Nat} (hc : k ≤ c) (hc' : c ≤ k + m) :
    (t.shift m k).shift n c = t.shift (m + n) k := by
  induction t generalizing k c with
  | var i => simp only [shift]; split <;> simp only [shift] <;> split <;> first | rfl | (congr 1; omega) | omega
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [shift, ihf hc hc', iha hc hc']
  | lam A b ihA ihb | pi A b ihA ihb => simp only [shift, ihA hc hc', ihb (Nat.succ_le_succ hc) (by omega : c + 1 ≤ k + 1 + m)]
  | letE A e b ihA ihe ihb =>
    simp only [shift, ihA hc hc', ihe hc hc', ihb (Nat.succ_le_succ hc) (by omega : c + 1 ≤ k + 1 + m)]
  | proj _ _ s ih => simp only [shift, ih hc hc']

def push {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i + 1 => ρ i

/-- `σ` under `n` binders. -/
def upn : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | n + 1, σ => up (upn n σ)

theorem upn_zero {σ : Nat → Term} : upn 0 σ = σ := rfl
theorem upn_add_one {n : Nat} {σ : Nat → Term} : upn (n + 1) σ = up (upn n σ) := rfl

theorem up_upn {n : Nat} {σ : Nat → Term} : upn n (up σ) = upn (n + 1) σ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upn, ih]

theorem upn_succ {k : Nat} {σ : Nat → Term} : upn k (up σ) = up (upn k σ) := up_upn

theorem upn_lt {k i : Nat} : ∀ {σ : Nat → Term}, i < k → upn k σ i = .var i := by
  induction k generalizing i with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro σ h
    cases i with
    | zero => rfl
    | succ i => simp only [upn, up, ih (Nat.lt_of_succ_lt_succ h), Term.shift, Nat.not_lt_zero, ite_false]

theorem upn_ge {k i : Nat} {σ : Nat → Term} : upn k σ (i + k) = (σ i).shift k 0 := by
  induction k with
  | zero => simp only [upn, shift_zero, Nat.add_zero]
  | succ k ih =>
    show (upn k σ (i + k)).shift 1 0 = _
    rw [ih, shift_shift (Nat.le_refl _) (Nat.zero_le _)]

theorem upn_eq {n : Nat} {σ : Nat → Term} {i : Nat} : upn n σ i = if i < n then var i else (σ (i - n)).shift n 0 := by
  split
  · next h => exact upn_lt h
  · next h => obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩; rw [upn_ge, Nat.add_sub_cancel]

theorem apps_append {f : Term} {as bs : List Term} : f.apps (as ++ bs) = (f.apps as).apps bs := List.foldl_append
theorem apps_concat {f a : Term} {as : List Term} : f.apps (as ++ [a]) = app (f.apps as) a := apps_append
theorem pis_append {Δ Δ' : Tele} {b : Term} : pis (Δ ++ Δ') b = pis Δ (pis Δ' b) := List.foldr_append
theorem lams_append {Δ Δ' : Tele} {b : Term} : lams (Δ ++ Δ') b = lams Δ (lams Δ' b) := List.foldr_append

theorem subst_pis {Δ : Tele} {b : Term} {σ : Nat → Term} :
    (pis Δ b).subst σ = pis (Δ.mapIdx fun i A => A.subst (upn i σ)) (b.subst (upn Δ.length σ)) := by
  induction Δ generalizing σ with
  | nil => rfl
  | cons A Δ ih =>
    have := ih (σ := up σ)
    simp only [up_upn] at this
    simp only [List.mapIdx_cons]
    exact congrArg (pi _) this

theorem instL_pis {b : Term} {ls : List Level} : ∀ {Δ : Tele}, (pis Δ b).instL ls = pis (Δ.map (·.instL ls)) (b.instL ls)
  | [] => rfl
  | A :: _ => congrArg (pi (A.instL ls)) instL_pis

theorem instL_lams {b : Term} {ls : List Level} : ∀ {Δ : Tele}, (lams Δ b).instL ls = lams (Δ.map (·.instL ls)) (b.instL ls)
  | [] => rfl
  | A :: _ => congrArg (lam (A.instL ls)) instL_lams

theorem params_inst {n : Nat} {ls : List Level} (h : ls.length = n) : (Level.params n).map (·.inst ls) = ls := by
  subst h
  refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
  simp [Level.params, Level.inst, h2]

theorem vars_instL {n m : Nat} {L : List Level} : (vars n m).map (·.instL L) = vars n m := by simp [vars, Term.instL]

/-- The arguments `Ds` for the innermost variables. -/
def argSub (Ds : List Term) (i : Nat) : Term := Ds.reverse[i]?.getD (.var (i - Ds.length))

theorem instAt_eq {ls : List Level} {Ds : List Term} {p : Nat} {t : Term} : instAt ls Ds p t = (t.instL ls).subst (upn p (argSub Ds)) := by
  rw [instAt]
  congr 1; funext i
  rw [upn_eq]
  split
  · rfl
  · rw [argSub]
    cases h : Ds.reverse[i - p]? with
    | some => rfl
    | none =>
      have := List.getElem?_eq_none_iff.1 h
      rw [List.length_reverse] at this
      show Term.var _ = Term.shift _ _ (.var _)
      simp only [Term.shift, Nat.not_lt_zero, ite_false]
      congr 1; omega

end LeanRules.Term

namespace Inj

open LeanRules LeanRules.Term

export LeanRules.Term (shift_zero subst_congr shift_eq_subst shift_subst shift0_subst subst_shift subst_subst subst_var instL_shift instL_subst subst_apps instL_apps shift_apps shift_shift upn upn_succ upn_lt upn_ge upn_eq params_inst vars_instL pis_append)

theorem inst_eq {b a : Term} : b.inst a = b.subst fun | 0 => a | i + 1 => var i := by
  rw [inst, instMany]; refine subst_congr fun i => ?_
  cases i <;> simp

theorem shift_up {t : Term} {σ : Nat → Term} : (t.shift 1 0).subst (up σ) = (t.subst σ).shift 1 0 := by
  rw [shift0_subst, subst_shift]; rfl

theorem shift_inst {t a : Term} : (t.shift 1 0).inst a = t := by
  rw [inst_eq, shift0_subst]; exact subst_var

theorem up_var : up var = var := by funext i; cases i <;> rfl

theorem inst_up {b a : Term} {σ : Nat → Term} : (b.subst (up σ)).inst a = b.subst fun | 0 => a | i + 1 => σ i := by
  rw [inst_eq, subst_subst]
  refine subst_congr fun i => ?_
  cases i with
  | zero => rfl
  | succ i => simp only [up, shift0_subst]; exact subst_var

theorem list_subst {α : Term} {xs : List Term} {σ : Nat → Term} :
    (Literal.list α xs).subst σ = Literal.list (α.subst σ) (xs.map (·.subst σ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Literal.list, List.foldr, List.map_cons, apps, List.foldl, subst] at ih ⊢; rw [ih]

end Inj

namespace LeanRules.Term
open Inj

theorem inst_subst {b a : Term} {σ : Nat → Term} : (b.inst a).subst σ = (b.subst (up σ)).inst (a.subst σ) := by
  rw [inst_eq, inst_eq, subst_subst, subst_subst]
  refine subst_congr fun i => ?_
  cases i with
  | zero => rfl
  | succ i => simp only [up, shift0_subst]; exact subst_var.symm

theorem expand_subst {l : Literal} {σ : Nat → Term} : l.expand.subst σ = l.expand := by
  match l with
  | .nat 0 | .nat (n + 1) => rfl
  | .str s => simp only [Literal.expand, subst, list_subst, List.map_map]; rfl
  | .bytes bs => simp only [Literal.expand, subst, subst_apps, list_subst, List.map_map, List.map_cons, List.map_nil]; rfl

end LeanRules.Term
