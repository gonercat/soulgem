module

public import Soulgem.Rules.Judge

/-! Substitution in the rules, within a budget and without one. -/

@[expose] public section

set_option autoImplicit false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj

def headName : Term → Option Name
  | .const c _ => some c
  | .app f _ => headName f
  | .lam _ b => headName b
  | .proj _ _ s => headName s
  | _ => none

/-- The constant that has the height of an equation. -/
def eqnName (q : Eqn) : Name := ((headName q.lhs).or (headName q.rhs)).getD .anonymous

/-- The heights `H`, plus two: a type of a type may be two universes above the term. -/
def hts (H : Name → Nat) : Hts := ⟨fun c => H c + 2, fun q k => k = H (eqnName q) + 2, fun p k => k = H (.str p.typeName "rec") + 2⟩

/-- The signature of an environment at the heights `H` and the budget `M`. -/
def sg (H : Name → Nat) (M : Nat) (E : Env) : Sig := ⟨E.consts, E.eqns, E.projections, E.proofProjections, hts H, M⟩

section
variable {E : Env} {n : Nat}

section
variable (hE : Inj.ClosedEnv (sg (fun _ => 0) 0 E)) {P : Ctx → Ctx → (Nat → Term) → Prop}
  (hP : ∀ {Γ Δ σ}, P Γ Δ σ → ∀ i A, Δ[i]? = some A → HasType E n Γ (σ i) ((A.shift (i + 1) 0).subst σ)) (hup : ∀ {Γ Δ σ} (A : Term), P Γ Δ σ → P (A.subst σ :: Γ) (A :: Δ) (up σ))
include hE hP hup
mutual
theorem mapT {Δ : Ctx} {e A : Term} : HasType E n Δ e A → ∀ {Γ σ}, P Γ Δ σ → HasType E n Γ (e.subst σ) (A.subst σ)
  | .var h, _, _, hs => hP hs _ _ h
  | .sort h, _, _, _ => .sort h
  | .const h h1 h2, _, _, _ => by rw [hE.const _ h]; exact .const h h1 h2
  | .app h h1, _, _, hs => by rw [inst_subst]; exact .app (mapT h hs) (mapT h1 hs)
  | .lam h h1, _, _, hs => .lam (mapT h hs) (mapT h1 (hup _ hs))
  | .pi h h1, _, _, hs => .pi (mapT h hs) (mapT h1 (hup _ hs))
  | .letE h0 h h1, _, _, hs => .letE (mapT h0 hs) (mapT h hs) (by have := mapT h1 hs; rwa [inst_subst] at this)
  | .proj (p := p) (ls := ls) (Ps := Ps) h h1, _, _, hs => by
    have h2 := mapT h1 hs
    rw [subst_apps] at h2
    exact (at_subst hE h (ls := ls) (Ps := Ps)) ▸ HasType.proj h h2
  | .proofProj (p := p) (ls := ls) (Ps := Ps) h h0 h1 h2, _, _, hs => by
    have h3 := mapT h2 hs
    rw [subst_apps] at h3
    exact (at_substP (hE.prf _ h) (ls := ls) (Ps := Ps)) ▸ HasType.proofProj h h0 h1 h3
  | .lit h, _, _, hs => .lit (by have := mapT h hs; rwa [expand_subst] at this)
  | .conv h h1, _, _, hs => .conv (mapT h hs) (mapD h1 hs)
theorem mapD {Δ : Ctx} {e e' : Term} : DefEq E n Δ e e' → ∀ {Γ σ}, P Γ Δ σ → DefEq E n Γ (e.subst σ) (e'.subst σ)
  | .refl h, _, _, hs => .refl (mapT h hs)
  | .symm h, _, _, hs => .symm (mapD h hs)
  | .trans h h1, _, _, hs => .trans (mapD h hs) (mapD h1 hs)
  | .sort h h1 h2, _, _, _ => .sort h h1 h2
  | .const h h1 h2, _, _, hs => .const (mapT h hs) (mapT h1 hs) h2
  | .app h h1 h2 h3 h4 h5, _, _, hs => .app (mapT h hs) (mapT h1 hs) (mapD h2 hs) (mapT h3 hs) (mapT h4 hs) (mapD h5 hs)
  | .lam h h1 h2, _, _, hs => .lam (mapT h hs) (mapD h1 hs) (mapD h2 (hup _ hs))
  | .pi h h1 h2 h3, _, _, hs => .pi (mapT h hs) (mapD h1 hs) (mapT h2 (hup _ hs)) (mapD h3 (hup _ hs))
  | .proj h h1 h2, _, _, hs => .proj (mapT h hs) (mapT h1 hs) (mapD h2 hs)
  | .beta h h1, _, _, hs => by rw [inst_subst]; exact .beta (mapT h (hup _ hs)) (mapT h1 hs)
  | .eta h, _, _, hs => by simp only [subst, shift_up, up]; exact .eta (mapT h hs)
  | .proofIrrel h h1 h2, _, _, hs => .proofIrrel (mapT h hs) (mapT h1 hs) (mapT h2 hs)
  | .zeta h0 h h1, _, _, hs => by have := mapT h1 hs; rw [inst_subst] at this ⊢; exact .zeta (mapT h0 hs) (mapT h hs) this
  | .lit h, _, _, hs => by have := mapT h hs; rw [expand_subst] at this ⊢; exact .lit this
  | .eqn h h1 h2, _, _, _ => by rw [(hE.eqn _ h _ _).1, (hE.eqn _ h _ _).2]; exact .eqn h h1 h2
end
end
end
end TE

namespace OwnTheory
open LeanRules LeanRules.Term Inj

/-- What an environment declares has no free variables. -/
structure ClosedEnv (E : Env) : Prop where
  const : ∀ c ∈ E.consts, c.type.Below 0
  eqn : ∀ q ∈ E.eqns, q.lhs.Below 0 ∧ q.rhs.Below 0
  proj : ∀ p ∈ E.projections, p.type.Below 0
  prf : ∀ p ∈ E.proofProjections, p.type.Below 0

variable {E : Env} {n : Nat}

theorem ClosedEnv.sig (hE : ClosedEnv E) : Inj.ClosedEnv (TE.sg (fun _ => 0) 0 E) where
  const c h _ _ := (below_instL.2 (hE.const c h)).closed _
  eqn q h _ _ := ⟨(below_instL.2 ((hE.eqn q h).1)).closed _, (below_instL.2 ((hE.eqn q h).2)).closed _⟩
  proj p h _ _ := (below_instL.2 (hE.proj p h)).closed _
  prf p h _ _ := (below_instL.2 (hE.prf p h)).closed _

/-- `σ` sends the variables of `Γ` to terms of their types over `Δ`. -/
def Maps (E : Env) (n : Nat) (Γ Δ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i A, Γ[i]? = some A → HasType E n Δ (σ i) ((A.shift (i + 1) 0).subst σ)

section
variable (hE : Inj.ClosedEnv (TE.sg (fun _ => 0) 0 E)) {Γ Δ : Ctx} {σ : Nat → Term} {A B a b e e' : Term}
include hE

theorem hasType_shift (h : HasType E n Γ e A) : HasType E n (B :: Γ) (e.shift 1 0) (A.shift 1 0) := by
  rw [shift_eq_subst, shift_eq_subst]
  exact TE.mapT hE (P := Ren) (fun hs i A hA => by obtain ⟨j, A', h1, h2, h3⟩ := hs i A hA; rw [h1, ← h3]; exact .var h2) (fun _ hs => hs.up) h
    fun i C hC => ⟨i + 1, C, rfl, hC, by rw [← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]⟩

theorem Maps.up (A : Term) (hs : Maps E n Γ Δ σ) : Maps E n (A :: Γ) (A.subst σ :: Δ) (Term.up σ) := fun i C hC => by
  cases i with
  | zero => cases hC; rw [shift_up]; exact .var (i := 0) (A := A.subst _) rfl
  | succ i => rw [subst_up_shift]; exact hasType_shift hE (hs i C hC)

theorem hasType_subst (hσ : Maps E n Γ Δ σ) (h : HasType E n Γ e A) : HasType E n Δ (e.subst σ) (A.subst σ) := TE.mapT hE id (fun _ h => Maps.up hE _ h) h hσ

theorem defEq_subst (hσ : Maps E n Γ Δ σ) (h : DefEq E n Γ e e') : DefEq E n Δ (e.subst σ) (e'.subst σ) := TE.mapD hE id (fun _ h => Maps.up hE _ h) h hσ

omit hE in
theorem maps_shift1 : Maps E n Γ (B :: Γ) fun i => .var (i + 1) := fun i C hC => by
  rw [show (fun i => var (i + 1)) = fun i => if i < 0 then .var i else .var (i + 1) from rfl, ← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]
  exact .var (Γ := B :: Γ) (i := i + 1) hC

theorem defEq_shift (h : DefEq E n Γ e e') : DefEq E n (B :: Γ) (e.shift 1 0) (e'.shift 1 0) := by
  rw [shift_eq_subst, shift_eq_subst]; exact defEq_subst hE maps_shift1 h

theorem hasType_inst (h : HasType E n (A :: Γ) b B) (ha : HasType E n Γ a A) : HasType E n Γ (b.inst a) (B.inst a) := by
  rw [inst_eq, inst_eq]
  refine hasType_subst hE (fun i C hC => ?_) h
  have e : (C.shift (i + 1) 0).subst (push a .var) = C.shift i 0 := by rw [shift0_subst, shift_eq_subst]; exact subst_congr fun j => by simp [push]
  rw [e]
  cases i with
  | zero => cases hC; rw [shift_zero]; exact ha
  | succ i => exact .var hC

theorem retype_ctx (hA : DefEq E n Γ B A) (h : HasType E n (A :: Γ) e a) : HasType E n (B :: Γ) e a := by
  have := hasType_subst hE (Δ := B :: Γ) (σ := .var) (fun i C hC => ?_) h
  · rwa [subst_var, subst_var] at this
  · rw [subst_var]
    cases i with
    | zero => cases hC; exact .conv (.var (i := 0) (A := B) rfl) (defEq_shift hE hA)
    | succ i => exact .var (Γ := B :: Γ) (i := i + 1) hC

omit hE in
theorem maps_nil : Maps E n [] Δ σ := fun i A h => by cases i <;> cases h
end

end OwnTheory
