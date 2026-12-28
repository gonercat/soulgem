module

public import Soulgem.Rules.Connect.Follows
public import Soulgem.Rules.Connect.Lead
public import Soulgem.Rules.Connect.Bare

/-! Whether a field of a constructor is recursive, and into which family, follows from its type. The family variables get two readings in one
context, as the types of two new blocks: a term without them reads alike in both, unless its type ends in one of them. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

variable {Y : LeanRules.Env} {n : Nat} {Γ Θ : Ctx} {N N' : Name → Prop} {σ σ' : Nat → Term} {P F : Nat → Prop}

/-- `U` is a function type, or none, into a declared type with a name in `N`. -/
def Ends (Y : LeanRules.Env) (n : Nat) (Θ : Ctx) (N : Name → Prop) (U : Term) : Prop :=
  ∃ γ c ls is, N c ∧ DefEq Y n Θ U (pis γ (apps (.const c ls) is))

theorem Ends.sub (K : ClosedEnv Y) {Θ' : Ctx} {τ : Nat → Term} (hτ : Maps Y n Θ Θ' τ) {U : Term} (h : Ends Y n Θ N U) : Ends Y n Θ' N (U.subst τ) := by
  obtain ⟨γ, c, ls, is, h1, h2⟩ := h
  have := defEq_subst K.sig hτ h2
  rw [subst_pis, subst_apps] at this
  exact ⟨_, c, ls, _, h1, this⟩

theorem Ends.shift (K : ClosedEnv Y) {A U : Term} (h : Ends Y n Θ N U) : Ends Y n (A :: Θ) N (U.shift 1 0) := by
  rw [shift_eq_subst]; exact h.sub K (maps_shift1 (B := A))

section
variable (hY : Env.WF o Y) (tyN : ∀ c, N c → IsTyCon Y c) (tyN' : ∀ c, N' c → IsTyCon Y c)
include hY

section
include tyN

theorem ends_sort (hΘ : CtxOK Y n Θ) {l : Level} : ¬ Ends Y n Θ N (.sort l) := by
  rintro ⟨γ, c, ls, is, h1, h2⟩
  cases γ with
  | nil => exact (hY.tycon_ne hΘ (tyN c h1)).1 l (.symm h2)
  | cons => exact hY.pi_sort hΘ (.symm h2)

theorem ends_pi (hΘ : CtxOK Y n Θ) {A B : Term} (h : Ends Y n Θ N (.pi A B)) : Ends Y n (A :: Θ) N B := by
  obtain ⟨γ, c, ls, is, h1, h2⟩ := h
  cases γ with
  | nil => exact absurd (DefEq.symm h2) ((hY.tycon_ne hΘ (tyN c h1)).2 _ _)
  | cons _ γ => exact ⟨γ, c, ls, is, h1, (hY.pi hΘ h2).2⟩

end

theorem pis_head {c c' : Name} {ls ls' : List Level} {is is' : List Term} (hc : IsTyCon Y c) (hc' : IsTyCon Y c') : ∀ {γ γ' : Tele} {Θ : Ctx}, CtxOK Y n Θ →
    IsType Y n Θ (pis γ (apps (.const c ls) is)) → DefEq Y n Θ (pis γ (apps (.const c ls) is)) (pis γ' (apps (.const c' ls') is')) → c = c'
  | [], [], _, hΘ, ht, h => (hY.tycon hΘ hc hc' h ht).1
  | [], _ :: _, _, hΘ, _, h => absurd h ((hY.tycon_ne hΘ hc).2 _ _)
  | _ :: _, [], _, hΘ, _, h => absurd (DefEq.symm h) ((hY.tycon_ne hΘ hc').2 _ _)
  | A :: γ, _ :: γ', _, hΘ, ⟨_, ht⟩, h =>
    have ⟨h1, h2⟩ := pi_inv' ht rfl
    pis_head hc hc' (γ := γ) (γ' := γ') (hΘ.cons h1) h2 (hY.pi hΘ h).2

theorem eq_type (hΘ : CtxOK Y n Θ) {A B : Term} (hA : IsType Y n Θ A) (h : DefEq Y n Θ A B) : IsType Y n Θ B := by
  obtain ⟨l, hA⟩ := hA
  obtain ⟨T, h1, h2, -⟩ := hY.common hΘ h
  exact ⟨l, .conv h2 (hY.uniq hΘ h1 hA)⟩

include tyN tyN' in
theorem ends_apart (hd : ∀ c, N c → ¬ N' c) (hΘ : CtxOK Y n Θ) {A B : Term} (hA : IsType Y n Θ A) (h : Ends Y n Θ N A) (h' : Ends Y n Θ N' B) (e : DefEq Y n Θ A B) : False := by
  obtain ⟨γ, c, ls, is, h1, h2⟩ := h
  obtain ⟨γ', c', ls', is', h3, h4⟩ := h'
  grind [pis_head, eq_type, DefEq.trans, DefEq.symm]
end

/-- Two readings of `Γ` in one context. They agree at the variables in `P`. `F` are the family variables, and the types of the others end in a name of `N` and of `N'`. -/
structure Two (Y : LeanRules.Env) (n : Nat) (N N' : Name → Prop) (Γ Θ : Ctx) (σ σ' : Nat → Term) (P F : Nat → Prop) : Prop where
  ctx : CtxOK Y n Θ
  left : Maps Y n Γ Θ σ
  right : Maps Y n Γ Θ σ'
  same : ∀ v, P v → σ v = σ' v
  ends : ∀ v A, Γ[v]? = some A → ¬ P v → ¬ F v → Ends Y n Θ N ((A.shift (v + 1) 0).subst σ) ∧ Ends Y n Θ N' ((A.shift (v + 1) 0).subst σ')

theorem maps_cons {A t : Term} (h : Maps Y n Γ Θ σ) (ht : HasType Y n Θ t (A.subst σ)) : Maps Y n (A :: Γ) Θ (push t σ) := fun i C hC => by
  cases i with
  | zero =>
    cases hC
    refine (congrArg (HasType Y n Θ t) ?_).mpr ht
    rw [shift_eq_subst, subst_subst]; exact subst_congr fun i => rfl
  | succ i =>
    refine (congrArg (HasType Y n Θ (σ i)) ?_).mp (h i C hC)
    rw [shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]; exact subst_congr fun j => rfl

theorem maps_shift (K : ClosedEnv Y) {B : Term} (h : Maps Y n Γ Θ σ) : Maps Y n Γ (B :: Θ) fun i => (σ i).shift 1 0 := fun i C hC => by
  have := hasType_shift K.sig (B := B) (h i C hC)
  rwa [shift_eq_subst (t := Term.subst _ _), subst_subst, show (fun j => ((σ j).subst _)) = fun j => (σ j).shift 1 0 from funext fun j => (shift_eq_subst ..).symm] at this

theorem maps_inst {A a : Term} (ha : HasType Y n Θ a A) : Maps Y n (A :: Θ) Θ (push a .var) := fun i C hC => by
  cases i with
  | zero => cases hC; rw [shift1_push, subst_var]; exact ha
  | succ i =>
    refine (congrArg (HasType Y n Θ (.var i)) ?_).mpr (.var hC)
    rw [shift0_subst, shift_eq_subst]; exact subst_congr fun j => by simp only [Nat.not_lt_zero, ite_false]; rfl

def under (Q : Prop) (P : Nat → Prop) : Nat → Prop
  | 0 => Q
  | v + 1 => P v

/-- A variable whose type reads alike. -/
theorem Two.push (K : ClosedEnv Y) (T : Two Y n N N' Γ Θ σ σ' P F) {A : Term} (hA : IsType Y n Γ A) (e : DefEq Y n Θ (A.subst σ) (A.subst σ')) :
    Two Y n N N' (A :: Γ) (A.subst σ :: Θ) (Term.up σ) (Term.up σ') (under True P) (under False F) where
  ctx := T.ctx.cons (hA.imp fun _ h => hasType_subst K.sig T.left h)
  left := T.left.up K.sig A
  right := by
    rw [up_eq]
    refine maps_cons (maps_shift K T.right) ?_
    rw [← subst_shift]
    exact .conv (.var rfl) (defEq_shift K.sig e)
  same v h := by
    cases v with
    | zero => rfl
    | succ v => simp only [Term.up, T.same v h]
  ends v B hB h h' := by
    cases v with
    | zero => exact absurd trivial h
    | succ v =>
      obtain ⟨h1, h2⟩ := T.ends v B hB h h'
      rw [up_eq, up_eq, shift_push, shift_push, ← subst_shift, ← subst_shift]
      exact ⟨h1.shift K, h2.shift K⟩

/-- A variable whose type ends in a family gets two variables. -/
theorem Two.split (K : ClosedEnv Y) (T : Two Y n N N' Γ Θ σ σ' P F) {A : Term} (hA : IsType Y n Γ A) (h : Ends Y n Θ N (A.subst σ)) (h' : Ends Y n Θ N' (A.subst σ')) :
    Two Y n N N' (A :: Γ) ((A.subst σ').shift 1 0 :: A.subst σ :: Θ) (Term.push (.var 1) fun i => ((σ i).shift 1 0).shift 1 0) (Term.push (.var 0) fun i => ((σ' i).shift 1 0).shift 1 0)
      (under False P) (under False F) := by
  have e {σ : Nat → Term} {A : Term} : A.subst (fun i => ((σ i).shift 1 0).shift 1 0) = ((A.subst σ).shift 1 0).shift 1 0 := by simp only [subst_shift]
  have h1 : CtxOK Y n (A.subst σ :: Θ) := T.ctx.cons (hA.imp fun _ h => hasType_subst K.sig T.left h)
  constructor
  · exact h1.cons (hA.imp fun _ h => hasType_shift K.sig (hasType_subst K.sig T.right h))
  · refine maps_cons (maps_shift K (maps_shift K T.left)) ?_
    rw [e]; exact hasType_shift K.sig (.var rfl)
  · refine maps_cons (maps_shift K (maps_shift K T.right)) ?_
    rw [e]; exact .var rfl
  · intro v hv
    cases v with
    | zero => exact hv.elim
    | succ v => simp only [Term.push, T.same v hv]
  · intro v B hB hp hf
    cases v with
    | zero =>
      cases hB
      have e1 {t : Term} {σ : Nat → Term} : (A.shift (0 + 1) 0).subst (Term.push t σ) = A.subst σ := by
        rw [shift_eq_subst, subst_subst]; exact subst_congr fun i => rfl
      grind [Ends.shift]
    | succ v =>
      obtain ⟨h1, h2⟩ := T.ends v B hB hp hf
      rw [shift_push, shift_push, e, e]
      exact ⟨(h1.shift K).shift K, (h2.shift K).shift K⟩

theorem hasVar_inst' {b e : Term} {v : Nat} (h : b.hasVar (v + 1) = true) : (b.inst e).hasVar v = true := by
  rw [inst_eq]; exact hasVar_subst.2 ⟨_, h, by simp [Term.push, hasVar]⟩

theorem struct_ends {Θ : Ctx} {σ : Nat → Term} {c : Name} {ls : List Level} {Ps : List Term} {s : Term} (hY : Env.WF o Y) (tyN : ∀ c, N c → IsTyCon Y c) (hΘ : CtxOK Y n Θ)
    (hc : IsTyCon Y c ∧ ¬ N c) (hs : HasType Y n Θ s ((apps (.const c ls) Ps).subst σ)) (h : Ends Y n Θ N ((apps (.const c ls) Ps).subst σ)) : False := by
  obtain ⟨γ, c', ls', is, h2, h3⟩ := h
  have ht := hY.isType hΘ hs
  rw [subst_apps] at h3 ht
  exact hc.2 (pis_head hY hc.1 (tyN c' h2) (γ := []) hΘ ht h3 ▸ h2)

section
variable (hY : Env.WF o Y) (tyN : ∀ c, N c → IsTyCon Y c) (tyN' : ∀ c, N' c → IsTyCon Y c) (hd : ∀ c, N c → ¬ N' c)
  (hp : ∀ p ∈ Y.projections, IsTyCon Y p.typeName ∧ ¬ N p.typeName) (hp' : ∀ p ∈ Y.proofProjections, IsTyCon Y p.typeName ∧ ¬ N p.typeName)
include hY tyN tyN' hd hp hp'

/-- **A typed term without family variables** reads only shared variables, or its type ends in a family. -/
theorem Two.reads {Γ : Ctx} {t A : Term} : HasType Y n Γ t A → ∀ {Θ : Ctx} {σ σ' : Nat → Term} {P F : Nat → Prop}, Two Y n N N' Γ Θ σ σ' P F → (∀ v, t.hasVar v = true → ¬ F v) →
    (∀ v, t.hasVar v = true → P v) ∨ Ends Y n Θ N (A.subst σ) ∧ Ends Y n Θ N' (A.subst σ')
  | .var (i := i) h, _, _, _, P, _, T, hF => by
    grind [hasVar, ends]
  | .sort _, _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .const .., _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .lit _, _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .app (B := C) hf ha, Θ, σ, σ', P, F, T, hF => by
    have hL := hasType_subst hY.closed.sig T.left hf
    have hR := hasType_subst hY.closed.sig T.right hf
    rcases Two.reads hf T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, h2⟩
    · rw [← LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)] at hR
      have e := hY.uniq T.ctx hL hR
      have ht := (pi_inv' (hY.isType T.ctx hL).choose_spec rfl).1
      rcases Two.reads ha T fun v h => hF v (by simp [hasVar, h]) with h2 | ⟨h2, h3⟩
      · grind [hasVar]
      · exact (ends_apart hY tyN tyN' hd T.ctx ht h2 h3 (hY.pi T.ctx e).1).elim
    · refine .inr ⟨?_, ?_⟩ <;> rw [inst_subst, inst_eq]
      · exact (ends_pi hY tyN T.ctx h1).sub hY.closed (maps_inst (hasType_subst hY.closed.sig T.left ha))
      · exact (ends_pi hY tyN' T.ctx h2).sub hY.closed (maps_inst (hasType_subst hY.closed.sig T.right ha))
  | .lam (B := B) hA hb, Θ, σ, σ', P, F, T, hF => by
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have T' := T.push hY.closed ⟨_, hA⟩ (e ▸ .refl (hasType_subst hY.closed.sig T.left hA))
      rcases Two.reads hb T' (fun v h => by
        cases v with
        | zero => exact id
        | succ v => exact hF v (by simp [hasVar, h])) with h2 | ⟨h2, h3⟩
      · refine .inl fun v h => ?_
        simp only [hasVar, Bool.or_eq_true] at h
        exact h.elim (h1 v) (h2 (v + 1))
      · have hB := hY.isType (T.ctx.cons ⟨_, hasType_subst hY.closed.sig T.left hA⟩) (hasType_subst hY.closed.sig T'.left hb)
        have hB' := hY.isType (T.ctx.cons ⟨_, hasType_subst hY.closed.sig T.left hA⟩) (hasType_subst hY.closed.sig T'.right hb)
        have bind {N : Name → Prop} {A B : Term} {l : Level} (hA : HasType Y n Θ A (.sort l)) (hB : IsType Y n (A :: Θ) B) (h : Ends Y n (A :: Θ) N B) : Ends Y n Θ N (.pi A B) := by
          obtain ⟨γ, c, ls, is, h4, h5⟩ := h
          exact ⟨A :: γ, c, ls, is, h4, .pi hA (.refl hA) hB.choose_spec h5⟩
        refine .inr ⟨bind (hasType_subst hY.closed.sig T.left hA) hB h2, ?_⟩
        rw [Term.subst, ← e]
        exact bind (hasType_subst hY.closed.sig T.left hA) hB' h3
    · exact (ends_sort hY tyN T.ctx h1).elim
  | .pi hA hB, Θ, σ, σ', P, F, T, hF => by
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have T' := T.push hY.closed ⟨_, hA⟩ (e ▸ .refl (hasType_subst hY.closed.sig T.left hA))
      rcases Two.reads hB T' (fun v h => by
        cases v with
        | zero => exact id
        | succ v => exact hF v (by simp [hasVar, h])) with h2 | ⟨h2, -⟩
      · refine .inl fun v h => ?_
        simp only [hasVar, Bool.or_eq_true] at h
        exact h.elim (h1 v) (h2 (v + 1))
      · exact (ends_sort hY tyN T'.ctx h2).elim
    · exact (ends_sort hY tyN T.ctx h1).elim
  | .letE (b := b) hA he hb, Θ, σ, σ', P, F, T, hF => by
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have hs := hasType_subst hY.closed.sig T.left hA
      rcases Two.reads he T fun v h => hF v (by simp [hasVar, h]) with h2 | ⟨h2, h3⟩
      · refine (Two.reads hb T fun v h => hF v ?_).imp (fun h3 v h => ?_) id
        · rcases hasVar_inst h with h | h <;> simp [hasVar, h]
        grind [hasVar, hasVar_inst']
      · exact (ends_apart hY tyN tyN' hd T.ctx ⟨_, hs⟩ h2 h3 (e ▸ .refl hs)).elim
    · exact (ends_sort hY tyN T.ctx h1).elim
  | .proj (p := p) hpr hs, _, _, _, _, _, T, hF => (Two.reads hs T hF).imp_right fun h => (struct_ends hY tyN T.ctx (hp p hpr) (hasType_subst hY.closed.sig T.left hs) h.1).elim
  | .proofProj (p := p) hpr _ _ hs, _, _, _, _, _, T, hF => (Two.reads hs T hF).imp_right fun h => (struct_ends hY tyN T.ctx (hp' p hpr) (hasType_subst hY.closed.sig T.left hs) h.1).elim
  | .conv h e, Θ, σ, σ', P, F, T, hF => by
    refine (Two.reads h T hF).imp id fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
    · obtain ⟨γ, c, ls, is, h3, h4⟩ := h1
      exact ⟨γ, c, ls, is, h3, .trans (.symm (defEq_subst hY.closed.sig T.left e)) h4⟩
    · obtain ⟨γ, c, ls, is, h3, h4⟩ := h2
      exact ⟨γ, c, ls, is, h3, .trans (.symm (defEq_subst hY.closed.sig T.right e)) h4⟩

end

end Soulgem.Conn
