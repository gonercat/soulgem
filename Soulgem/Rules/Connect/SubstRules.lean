module

public import Soulgem.Rules.Connect.TermSub
public import Soulgem.Rules.Map

/-! Weakening and substitution are admissible in the rules, and a whole telescope can be instantiated at once. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term

/-- What an environment declares has no free variables. -/
structure ClosedEnv (E : Env) : Prop where
  const : ∀ c ∈ E.consts, c.type.Below 0
  eqn : ∀ q ∈ E.eqns, q.lhs.Below 0 ∧ q.rhs.Below 0
  proj : ∀ p ∈ E.projections, p.type.Below 0
  prf : ∀ p ∈ E.proofProjections, p.type.Below 0

variable {E : Env} {n : Nat}

theorem ClosedEnv.sig (hE : ClosedEnv E) (m : Nat) : Inj.ClosedEnv (TE.sg (fun _ => 0) m E) where
  const c h _ _ := (below_instL.2 (hE.const c h)).closed _
  eqn q h _ _ := ⟨(below_instL.2 ((hE.eqn q h).1)).closed _, (below_instL.2 ((hE.eqn q h).2)).closed _⟩
  proj p h _ _ := (below_instL.2 (hE.proj p h)).closed _
  prf p h _ _ := (below_instL.2 (hE.prf p h)).closed _

theorem maps_shift1 {Γ : Ctx} {B : Term} : Maps E n Γ (B :: Γ) fun i => .var (i + 1) := fun i C hC => by
  rw [show (C.shift (i + 1) 0).subst (fun i => .var (i + 1)) = C.shift (i + 2) 0 by rw [shift0_subst, shift_eq_subst]; exact subst_congr fun i => by simp only [Nat.not_lt_zero, ite_false]; rfl]
  exact .var (Γ := B :: Γ) (i := i + 1) hC

variable (hE : ClosedEnv E)
include hE

theorem hasType_shift {Γ : Ctx} {e A B : Term} (h : HasType E n Γ e A) : HasType E n (B :: Γ) (e.shift 1 0) (A.shift 1 0) := by
  rw [shift_eq_subst, shift_eq_subst]; exact hasType_subst hE.sig maps_shift1 h

theorem Maps.up {Γ Δ : Ctx} {σ : Nat → Term} (A : Term) (h : Maps E n Γ Δ σ) : Maps E n (A :: Γ) (A.subst σ :: Δ) (Term.up σ) := by
  intro i B hB
  cases i with
  | zero => cases hB; rw [shift1_subst]; exact .var rfl
  | succ i =>
    have := hasType_shift hE (B := A.subst σ) (h i B hB)
    rw [show (B.shift (i + 1 + 1) 0).subst (Term.up σ) = ((B.shift (i + 1) 0).subst σ).shift 1 0 from ?_]
    · exact this
    · rw [shift0_subst, shift0_subst, subst_shift]; exact subst_congr fun j => rfl

theorem hasType_inst {Γ : Ctx} {b B a A : Term} (hb : HasType E n (A :: Γ) b B) (ha : HasType E n Γ a A) :
    HasType E n Γ (b.inst a) (B.inst a) := by
  rw [inst_eq, inst_eq]
  refine hasType_subst hE.sig (fun i C hC => ?_) hb
  cases i with
  | zero => cases hC; rw [shift1_inst1]; exact ha
  | succ i =>
    rw [show (C.shift (i + 1 + 1) 0).subst (inst1 a) = C.shift (i + 1) 0 from ?_]
    · exact .var hC
    · rw [shift0_subst, shift_eq_subst]; exact subst_congr fun j => by simp only [Nat.not_lt_zero, ite_false]; rfl

omit hE in
theorem maps_nil {Δ : Ctx} {σ : Nat → Term} : Maps E n [] Δ σ := fun i A h => by cases i <;> cases h

/-- What holds in the empty context holds in every context. -/
theorem hasType_nil {Γ : Ctx} {e A : Term} (he : e.Below 0) (hA : A.Below 0) (h : HasType E n [] e A) : HasType E n Γ e A := by
  have := hasType_subst hE.sig (Δ := Γ) (σ := .var) maps_nil h
  rwa [he.closed, hA.closed] at this

theorem defEq_nil {Γ : Ctx} {e e' : Term} (he : e.Below 0) (hA : e'.Below 0) (h : DefEq E n [] e e') : DefEq E n Γ e e' := by
  have := defEq_subst hE.sig (Δ := Γ) (σ := .var) maps_nil h
  rwa [he.closed, hA.closed] at this

end OwnTheory
