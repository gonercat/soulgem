module

public import Soulgem.Rules.Connect.SubstRules

/-! Contexts, and what a typed term says of its parts. No fact about an environment but that it is closed. -/

@[expose] public section

set_option autoImplicit false

namespace Needs

open LeanRules LeanRules.Term OwnTheory

variable {E : Env} {n : Nat} {Γ : Ctx}

theorem pi_inv' {e T A B : Term} : HasType E n Γ e T → e = .pi A B → IsType E n Γ A ∧ IsType E n (A :: Γ) B
  | .pi hA hB, h => by cases h; exact ⟨⟨_, hA⟩, _, hB⟩
  | .conv h _, e => pi_inv' h e

/-- `T` is `T₀`, or converts to it. -/
def Is (E : Env) (n : Nat) (Γ : Ctx) (T₀ T : Term) : Prop := T₀ = T ∨ DefEq E n Γ T₀ T

theorem Is.step {T₀ A T : Term} (h : Is E n Γ T₀ A) (h' : DefEq E n Γ A T) : Is E n Γ T₀ T :=
  .inr (h.elim (fun e => e ▸ h') fun e => .trans e h')

theorem const_ty {e T : Term} {a : Lean.Name} {ls : List Level} : HasType E n Γ e T → e = .const a ls →
    ∃ c ∈ E.consts, c.name = a ∧ Is E n Γ (c.type.instL ls) T
  | .const h _ _, e => by cases e; exact ⟨_, h, rfl, .inl rfl⟩
  | .conv h h', e => have ⟨c, h1, h2, h3⟩ := const_ty h e; ⟨c, h1, h2, h3.step h'⟩

theorem app_ty {e T f a : Term} : HasType E n Γ e T → e = .app f a →
    ∃ A B, HasType E n Γ f (.pi A B) ∧ HasType E n Γ a A ∧ Is E n Γ (B.inst a) T
  | .app hf ha, e => by cases e; exact ⟨_, _, hf, ha, .inl rfl⟩
  | .conv h h', e => have ⟨A, B, h1, h2, h3⟩ := app_ty h e; ⟨A, B, h1, h2, h3.step h'⟩

theorem pi_ty {e T A B : Term} : HasType E n Γ e T → e = .pi A B →
    ∃ l l', HasType E n Γ A (.sort l) ∧ HasType E n (A :: Γ) B (.sort l') ∧ Is E n Γ (.sort (.imax l l')) T
  | .pi hA hB, e => by cases e; exact ⟨_, _, hA, hB, .inl rfl⟩
  | .conv h h', e => have ⟨l, l', h1, h2, h3⟩ := pi_ty h e; ⟨l, l', h1, h2, h3.step h'⟩

/-- `T` is the type of the projection `i` of `S` at the levels `ls`, as a function of the parameters and the structure. -/
def Pj (E : Env) (n : Nat) (S : Lean.Name) (i : Nat) (ls : List Level) (T : Term) : Prop :=
  (∃ p ∈ E.projections, p.typeName = S ∧ p.index = i ∧ p.type.instL ls = T) ∨
    ∃ p ∈ E.proofProjections, p.typeName = S ∧ p.index = i ∧ p.type.instL ls = T ∧ (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) ∧ HasType E n [] (p.type.instL ls) (p.family.instL ls)

theorem Pj.typed {S : Lean.Name} {i : Nat} {ls : List Level} {T s : Term} {Ps : List Term} (h : Pj E n S i ls T) (hs : HasType E n Γ s (apps (.const S ls) Ps)) :
    HasType E n Γ (.proj S i s) (apps T (Ps ++ [s])) := by
  rcases h with ⟨p, hp, rfl, rfl, rfl⟩ | ⟨p, hp, rfl, rfl, rfl, h0, h1⟩
  · exact .proj hp hs
  · exact .proofProj hp h0 h1 hs

theorem proj_ty {e T s : Term} {S : Lean.Name} {i : Nat} : HasType E n Γ e T → e = .proj S i s →
    ∃ ls P Ps, Pj E n S i ls P ∧ HasType E n Γ s (apps (.const S ls) Ps) ∧ Is E n Γ (apps P (Ps ++ [s])) T
  | .proj hp hs, e => by cases e; exact ⟨_, _, _, .inl ⟨_, hp, rfl, rfl, rfl⟩, hs, .inl rfl⟩
  | .proofProj hp h0 h1 hs, e => by cases e; exact ⟨_, _, _, .inr ⟨_, hp, rfl, rfl, rfl, h0, h1⟩, hs, .inl rfl⟩
  | .conv h h', e => have ⟨ls, P, Ps, h1, h2, h3⟩ := proj_ty h e; ⟨ls, P, Ps, h1, h2, h3.step h'⟩

theorem defEq_shift' (hE : ClosedEnv E) {e e' B : Term} (h : DefEq E n Γ e e') : DefEq E n (B :: Γ) (e.shift 1 0) (e'.shift 1 0) := by
  have := defEq_subst hE.sig (maps_shift1 (B := B)) h
  rw [shift_eq_subst, shift_eq_subst]; exact this

theorem retype_ctx' (hE : ClosedEnv E) {A A' b B : Term} (e : DefEq E n Γ A A') (h : HasType E n (A' :: Γ) b B) : HasType E n (A :: Γ) b B := by
  have := hasType_subst hE.sig (Δ := A :: Γ) (σ := .var) (fun i C hC => ?_) h
  · rwa [subst_var, subst_var] at this
  · rw [subst_var]
    cases i with
    | zero => cases hC; exact .conv (.var rfl) (defEq_shift' hE e)
    | succ i => exact .var hC

end Needs
