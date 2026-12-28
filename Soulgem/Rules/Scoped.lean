module

public import Soulgem.Rules.Leaves

/-! Free variables, and one induction over the rules for what the parts of a typed term satisfy. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

/-- The free variables of a term are below `k`. -/
def Below (k : Nat) : Term → Prop
  | .var i => i < k
  | .sort _ | .const .. | .lit _ => True
  | .app a b => Below k a ∧ Below k b
  | .lam a b | .pi a b => Below k a ∧ Below (k + 1) b
  | .letE A e b => Below k A ∧ Below k e ∧ Below (k + 1) b
  | .proj _ _ s => Below k s

theorem below_iff {t : Term} : ∀ {k : Nat}, Below k t ↔ ∀ i, t.hasVar i = true → i < k := by
  have up {b : Term} {k : Nat} : (∀ i, b.hasVar i = true → i < k + 1) ↔ ∀ i, b.hasVar (i + 1) = true → i < k :=
    ⟨fun h i hi => Nat.lt_of_succ_lt_succ (h _ hi), fun h i hi => by cases i with | zero => omega | succ i => exact Nat.succ_lt_succ (h i hi)⟩
  induction t <;> simp_all [Below, hasVar, or_imp, forall_and, and_assoc]

/-- A term is the same after two substitutions that agree on its variables. -/
theorem Below.congr {t : Term} {k : Nat} {σ τ : Nat → Term} (h : Below k t) (h' : ∀ i, i < k → σ i = τ i) : t.subst σ = t.subst τ :=
  subst_agree fun i hi => h' i (below_iff.1 h i hi)

theorem Below.id {t : Term} {k : Nat} {σ : Nat → Term} (h : Below k t) (h' : ∀ i, i < k → σ i = .var i) : t.subst σ = t := (h.congr h').trans subst_var

theorem Below.closed {t : Term} (h : Below 0 t) (σ : Nat → Term) : t.subst σ = t := h.id nofun

theorem hasVar_closed {t : Term} (h : t.Below 0) {i : Nat} : t.hasVar i = false :=
  Bool.eq_false_iff.2 fun hi => Nat.not_lt_zero _ (below_iff.1 h i hi)

theorem below_shift {t : Term} {m k j : Nat} (h : j ≤ k) : Below (k + m) (t.shift m j) ↔ Below k t := by
  simp only [below_iff, hasVar_shift, forall_exists_index, and_imp]
  exact ⟨fun h1 i hi => by have := h1 _ i hi rfl; split at this <;> omega, fun h1 _ i hi e => by have := h1 i hi; split at e <;> omega⟩

theorem below_subst_iff {t : Term} {k : Nat} {σ : Nat → Term} : Below k (t.subst σ) ↔ ∀ i, t.hasVar i = true → Below k (σ i) := by
  simp only [below_iff, hasVar_subst, forall_exists_index, and_imp]
  exact ⟨fun h i hi j => h j i hi, fun h i j hj => h j hj i⟩

theorem below_subst {t : Term} {k m : Nat} {σ : Nat → Term} (h : Below k t) (h' : ∀ i, i < k → Below m (σ i)) : Below m (t.subst σ) :=
  below_subst_iff.2 fun i hi => h' i (below_iff.1 h i hi)

theorem below_of_subst {t : Term} {k m : Nat} {σ : Nat → Term} (h : Below m (t.subst σ)) (h' : ∀ i, k ≤ i → ¬ Below m (σ i)) : Below k t :=
  below_iff.2 fun i hi => Nat.lt_of_not_le fun hk => h' i hk (below_subst_iff.1 h i hi)

theorem below_inst {b a : Term} {k : Nat} (h : Below (k + 1) b) (ha : Below k a) : Below k (b.inst a) := by
  rw [Inj.inst_eq]; refine below_subst h fun i hi => ?_
  cases i with
  | zero => exact ha
  | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem below_of_inst {b a : Term} {k : Nat} (h : Below k (b.inst a)) : Below (k + 1) b := by
  rw [Inj.inst_eq] at h; refine below_of_subst h fun i hi => ?_
  cases i with
  | zero => exact absurd hi (Nat.not_succ_le_zero _)
  | succ i => exact Nat.not_lt.2 (Nat.le_of_succ_le_succ hi)

theorem below_instL {t : Term} {ls : List Level} {k : Nat} : Below k (t.instL ls) ↔ Below k t := by simp only [below_iff, hasVar_instL]

theorem Below.mono {t : Term} {k m : Nat} (h : Below k t) (hk : k ≤ m) : Below m t := by
  have := below_subst (σ := .var) h fun i hi => (Nat.lt_of_lt_of_le hi hk : i < m)
  rwa [subst_var] at this

theorem below_apps {k : Nat} {as : List Term} : ∀ {f : Term}, Below k (f.apps as) ↔ Below k f ∧ ∀ a ∈ as, Below k a := by
  induction as with
  | nil => simp [apps]
  | cons a as ih => exact ih.trans (by simp [Below, and_assoc])

theorem below_pis {Δ : Tele} {A : Term} : ∀ {k : Nat}, Below k (pis Δ A) ↔ (∀ (i : Nat) (C : Term), Δ[i]? = some C → Below (k + i) C) ∧ Below (k + Δ.length) A := by
  induction Δ with
  | nil => simp [pis]
  | cons B Δ ih =>
    refine fun {k} => (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, List.length_cons, Nat.add_right_comm k 1, Nat.add_assoc]
    refine and_congr_left fun _ => ⟨fun h i C hC => ?_, fun h => ⟨h 0 B rfl, fun i C hC => Nat.add_right_comm k 1 i ▸ h (i + 1) C hC⟩⟩
    grind

/-- The parts of `t` satisfy `Q` and, given `b`, its variables are below `k`. -/
abbrev In (Q : Leaf) (b : Prop) (k : Nat) (t : Term) : Prop := t.All Q ∧ (b → Below k t)

theorem and_pair {b p q r s : Prop} : (p ∧ q) ∧ (b → r ∧ s) ↔ (p ∧ (b → r)) ∧ q ∧ (b → s) :=
  ⟨fun h => ⟨⟨h.1.1, fun x => (h.2 x).1⟩, h.1.2, fun x => (h.2 x).2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun x => ⟨h.1.2 x, h.2.2 x⟩⟩⟩

section
variable {Q : Leaf} {b : Prop} {k : Nat} {t a : Term}

theorem In.inst (h : In Q b (k + 1) t) (ha : In Q b k a) : In Q b k (t.inst a) := ⟨h.1.inst ha.1, fun x => below_inst (h.2 x) (ha.2 x)⟩

theorem In.of_inst (h : In Q b k (t.inst a)) : In Q b (k + 1) t := ⟨h.1.of_inst, fun x => below_of_inst (h.2 x)⟩

end

end LeanRules.Term

namespace Inj
export LeanRules.Term (Below Below.congr Below.id Below.closed below_shift below_subst below_of_subst below_inst below_of_inst below_instL)
end Inj

namespace Needs

open LeanRules

/-- Every type in the context is typed. -/
inductive CtxOK (E : Env) (n : Nat) : Ctx → Prop
  | nil : CtxOK E n []
  | cons {Γ A} : CtxOK E n Γ → IsType E n Γ A → CtxOK E n (A :: Γ)

end Needs
