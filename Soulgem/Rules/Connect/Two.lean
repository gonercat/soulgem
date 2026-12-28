module

public import Soulgem.Rules.Connect.WholeOk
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
  | nil => exact (_root_.Main.defEq_tycon_ne hY hΘ (tyN c h1)).1 l (.symm h2)
  | cons => exact _root_.Main.defEq_pi_sort hY hΘ (.symm h2)

theorem ends_pi (hΘ : CtxOK Y n Θ) {A B : Term} (h : Ends Y n Θ N (.pi A B)) : Ends Y n (A :: Θ) N B := by
  obtain ⟨γ, c, ls, is, h1, h2⟩ := h
  cases γ with
  | nil => exact absurd (DefEq.symm h2) ((_root_.Main.defEq_tycon_ne hY hΘ (tyN c h1)).2 _ _)
  | cons _ γ => exact ⟨γ, c, ls, is, h1, (_root_.Main.defEq_pi hY hΘ h2).2⟩

end

theorem pis_head {c c' : Name} {ls ls' : List Level} {is is' : List Term} (hc : IsTyCon Y c) (hc' : IsTyCon Y c') : ∀ {γ γ' : Tele} {Θ : Ctx}, CtxOK Y n Θ →
    IsType Y n Θ (pis γ (apps (.const c ls) is)) → DefEq Y n Θ (pis γ (apps (.const c ls) is)) (pis γ' (apps (.const c' ls') is')) → c = c'
  | [], [], _, hΘ, ht, h => (_root_.Main.defEq_tycon hY hΘ hc hc' h ht).1
  | [], _ :: _, _, hΘ, _, h => absurd h ((_root_.Main.defEq_tycon_ne hY hΘ hc).2 _ _)
  | _ :: _, [], _, hΘ, _, h => absurd (DefEq.symm h) ((_root_.Main.defEq_tycon_ne hY hΘ hc').2 _ _)
  | A :: γ, _ :: γ', _, hΘ, ⟨_, ht⟩, h =>
    have ⟨h1, h2⟩ := pi_inv' ht rfl
    pis_head hc hc' (γ := γ) (γ' := γ') (hΘ.cons h1) h2 (_root_.Main.defEq_pi hY hΘ h).2

theorem eq_type (hΘ : CtxOK Y n Θ) {A B : Term} (hA : IsType Y n Θ A) (h : DefEq Y n Θ A B) : IsType Y n Θ B := by
  obtain ⟨K, R, I⟩ := whole _ hY
  obtain ⟨l, hA⟩ := hA
  obtain ⟨T, h1, h2⟩ := common K R I hΘ h
  exact ⟨l, .conv h2 (K.uniq hΘ h1 hA)⟩

include tyN tyN' in
theorem ends_apart (hd : ∀ c, N c → ¬ N' c) (hΘ : CtxOK Y n Θ) {A B : Term} (hA : IsType Y n Θ A) (h : Ends Y n Θ N A) (h' : Ends Y n Θ N' B) (e : DefEq Y n Θ A B) : False := by
  obtain ⟨γ, c, ls, is, h1, h2⟩ := h
  obtain ⟨γ', c', ls', is', h3, h4⟩ := h'
  have := pis_head hY (tyN c h1) (tyN' c' h3) hΘ (eq_type hY hΘ hA h2) (.trans (.symm h2) (.trans e h4))
  exact hd c h1 (this ▸ h3)
end

/-- Two readings of `Γ` in one context. They agree at the variables in `P`. `F` are the family variables, and the types of the others end in a name of `N` and of `N'`. -/
structure Two (Y : LeanRules.Env) (n : Nat) (N N' : Name → Prop) (Γ Θ : Ctx) (σ σ' : Nat → Term) (P F : Nat → Prop) : Prop where
  ctx : CtxOK Y n Θ
  left : Maps Y n Γ Θ σ
  right : Maps Y n Γ Θ σ'
  same : ∀ v, P v → σ v = σ' v
  ends : ∀ v A, Γ[v]? = some A → ¬ P v → ¬ F v → Ends Y n Θ N ((A.shift (v + 1) 0).subst σ) ∧ Ends Y n Θ N' ((A.shift (v + 1) 0).subst σ')

theorem maps_cons {A t : Term} (h : Maps Y n Γ Θ σ) (ht : HasType Y n Θ t (A.subst σ)) : Maps Y n (A :: Γ) Θ (Laws.cons t σ) := fun i C hC => by
  cases i with
  | zero =>
    cases hC
    refine (congrArg (HasType Y n Θ t) ?_).mpr ht
    rw [shift_eq_subst, subst_subst]; exact subst_congr fun i => rfl
  | succ i =>
    refine (congrArg (HasType Y n Θ (σ i)) ?_).mp (h i C hC)
    rw [shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]; exact subst_congr fun j => rfl

theorem maps_shift (K : ClosedEnv Y) {B : Term} (h : Maps Y n Γ Θ σ) : Maps Y n Γ (B :: Θ) fun i => (σ i).shift 1 0 := fun i C hC => by
  have := hasType_shift K (B := B) (h i C hC)
  rwa [shift_eq_subst (t := Term.subst _ _), subst_subst, show (fun j => ((σ j).subst _)) = fun j => (σ j).shift 1 0 from funext fun j => (shift_eq_subst ..).symm] at this

theorem maps_inst {A a : Term} (ha : HasType Y n Θ a A) : Maps Y n (A :: Θ) Θ (inst1 a) := fun i C hC => by
  cases i with
  | zero => cases hC; rw [shift1_inst1]; exact ha
  | succ i =>
    refine (congrArg (HasType Y n Θ (.var i)) ?_).mpr (.var hC)
    rw [shift0_subst, shift_eq_subst]; exact subst_congr fun j => by simp only [Nat.not_lt_zero, ite_false]; rfl

theorem up_eq : Term.up σ = Laws.cons (.var 0) fun i => (σ i).shift 1 0 := by funext i; cases i <;> rfl

theorem shift_subst {A : Term} {v : Nat} {t : Term} : (A.shift (v + 1 + 1) 0).subst (Laws.cons t σ) = (A.shift (v + 1) 0).subst σ := by
  rw [shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]; exact subst_congr fun j => rfl

theorem subst_shifted {A : Term} : A.subst (fun i => (σ i).shift 1 0) = (A.subst σ).shift 1 0 := by
  rw [shift_eq_subst, subst_subst]; exact subst_congr fun j => shift_eq_subst ..

def under (Q : Prop) (P : Nat → Prop) : Nat → Prop
  | 0 => Q
  | v + 1 => P v

/-- A variable whose type reads alike. -/
theorem Two.push (K : ClosedEnv Y) (T : Two Y n N N' Γ Θ σ σ' P F) {A : Term} (hA : IsType Y n Γ A) (e : DefEq Y n Θ (A.subst σ) (A.subst σ')) :
    Two Y n N N' (A :: Γ) (A.subst σ :: Θ) (Term.up σ) (Term.up σ') (under True P) (under False F) where
  ctx := T.ctx.cons (hA.imp fun _ h => hasType_subst K.sig T.left h)
  left := T.left.up K A
  right := by
    rw [up_eq]
    refine maps_cons (maps_shift K T.right) ?_
    rw [subst_shifted]
    exact .conv (.var rfl) (defEq_shift' K e)
  same v h := by
    cases v with
    | zero => rfl
    | succ v => simp only [Term.up, T.same v h]
  ends v B hB h h' := by
    cases v with
    | zero => exact absurd trivial h
    | succ v =>
      obtain ⟨h1, h2⟩ := T.ends v B hB h h'
      rw [up_eq, up_eq, shift_subst, shift_subst, subst_shifted, subst_shifted]
      exact ⟨h1.shift K, h2.shift K⟩

/-- A variable whose type ends in a family gets two variables. -/
theorem Two.split (K : ClosedEnv Y) (T : Two Y n N N' Γ Θ σ σ' P F) {A : Term} (hA : IsType Y n Γ A) (h : Ends Y n Θ N (A.subst σ)) (h' : Ends Y n Θ N' (A.subst σ')) :
    Two Y n N N' (A :: Γ) ((A.subst σ').shift 1 0 :: A.subst σ :: Θ) (Laws.cons (.var 1) fun i => ((σ i).shift 1 0).shift 1 0) (Laws.cons (.var 0) fun i => ((σ' i).shift 1 0).shift 1 0)
      (under False P) (under False F) := by
  have e {σ : Nat → Term} {A : Term} : A.subst (fun i => ((σ i).shift 1 0).shift 1 0) = ((A.subst σ).shift 1 0).shift 1 0 := (subst_shifted (σ := fun i => (σ i).shift 1 0)).trans (congrArg (·.shift 1 0) subst_shifted)
  have h1 : CtxOK Y n (A.subst σ :: Θ) := T.ctx.cons (hA.imp fun _ h => hasType_subst K.sig T.left h)
  constructor
  · exact h1.cons (hA.imp fun _ h => hasType_shift K (hasType_subst K.sig T.right h))
  · refine maps_cons (maps_shift K (maps_shift K T.left)) ?_
    rw [e]; exact hasType_shift K (.var rfl)
  · refine maps_cons (maps_shift K (maps_shift K T.right)) ?_
    rw [e]; exact .var rfl
  · intro v hv
    cases v with
    | zero => exact hv.elim
    | succ v => simp only [Laws.cons, T.same v hv]
  · intro v B hB hp hf
    cases v with
    | zero =>
      cases hB
      have e1 {t : Term} {σ : Nat → Term} : (A.shift (0 + 1) 0).subst (Laws.cons t σ) = A.subst σ := by
        rw [shift_eq_subst, subst_subst]; exact subst_congr fun i => rfl
      rw [e1, e1, e, e]
      exact ⟨(h.shift K).shift K, (h'.shift K).shift K⟩
    | succ v =>
      obtain ⟨h1, h2⟩ := T.ends v B hB hp hf
      rw [shift_subst, shift_subst, e, e]
      exact ⟨(h1.shift K).shift K, (h2.shift K).shift K⟩

theorem hasVar_subst' {t : Term} : ∀ {σ : Nat → Term} {i j : Nat}, t.hasVar i = true → (σ i).hasVar j = true → (t.subst σ).hasVar j = true := by
  have shift1 {t : Term} {j : Nat} (h : t.hasVar j = true) (ih : ∀ {σ : Nat → Term} {i j : Nat}, t.hasVar i = true → (σ i).hasVar j = true → (t.subst σ).hasVar j = true) :
      (t.shift 1 0).hasVar (j + 1) = true := by
    rw [shift_eq_subst]; exact ih h (by simp [hasVar])
  have shift1 {t : Term} : ∀ {k j : Nat}, k ≤ j → t.hasVar j = true → (t.shift 1 k).hasVar (j + 1) = true := by
    clear shift1
    induction t with
    | var v => intro k j hk h; simp only [hasVar, beq_iff_eq] at h; subst h; simp [Term.shift, hasVar, Nat.not_lt.2 hk]
    | sort | const | lit => intro k j hk h; cases h
    | app a b h1 h2 => intro k j hk h; simp only [hasVar, Term.shift, Bool.or_eq_true] at h ⊢; exact h.imp (h1 hk) (h2 hk)
    | lam a b h1 h2 | pi a b h1 h2 => intro k j hk h; simp only [hasVar, Term.shift, Bool.or_eq_true] at h ⊢; exact h.imp (h1 hk) (h2 (Nat.succ_le_succ hk))
    | letE a b c h1 h2 h3 => intro k j hk h; simp only [hasVar, Term.shift, Bool.or_eq_true] at h ⊢; exact h.imp (Or.imp (h1 hk) (h2 hk)) (h3 (Nat.succ_le_succ hk))
    | proj _ _ a h1 => intro k j hk h; exact h1 hk h
  have up {σ : Nat → Term} {i j : Nat} (h : (σ i).hasVar j = true) : (Term.up σ (i + 1)).hasVar (j + 1) = true := shift1 (Nat.zero_le _) h
  induction t with
  | var v => intro σ i j h h'; simp only [hasVar, beq_iff_eq] at h; subst h; exact h'
  | sort | const | lit => intro σ i j h; cases h
  | app a b h1 h2 => intro σ i j h h'; simp only [hasVar, Term.subst, Bool.or_eq_true] at h ⊢; exact h.imp (h1 · h') (h2 · h')
  | lam a b h1 h2 | pi a b h1 h2 => intro σ i j h h'; simp only [hasVar, Term.subst, Bool.or_eq_true] at h ⊢; exact h.imp (h1 · h') (h2 · (up h'))
  | letE a b c h1 h2 h3 => intro σ i j h h'; simp only [hasVar, Term.subst, Bool.or_eq_true] at h ⊢; exact h.imp (Or.imp (h1 · h') (h2 · h')) (h3 · (up h'))
  | proj _ _ a h1 => intro σ i j h h'; exact h1 (σ := σ) h h'

theorem hasVar_inst' {b e : Term} {v : Nat} (h : b.hasVar (v + 1) = true) : (b.inst e).hasVar v = true := by
  rw [inst_eq]; exact hasVar_subst' h (by simp [inst1, hasVar])

section
variable (hY : Env.WF o Y) (tyN : ∀ c, N c → IsTyCon Y c) (tyN' : ∀ c, N' c → IsTyCon Y c) (hd : ∀ c, N c → ¬ N' c)
  (hp : ∀ p ∈ Y.projections, IsTyCon Y p.typeName ∧ ¬ N p.typeName) (hp' : ∀ p ∈ Y.proofProjections, IsTyCon Y p.typeName ∧ ¬ N p.typeName)
include hY tyN tyN' hd hp hp'

/-- **A typed term without family variables** reads only shared variables, or its type ends in a family. -/
theorem Two.reads {Γ : Ctx} {t A : Term} : HasType Y n Γ t A → ∀ {Θ : Ctx} {σ σ' : Nat → Term} {P F : Nat → Prop}, Two Y n N N' Γ Θ σ σ' P F → (∀ v, t.hasVar v = true → ¬ F v) →
    (∀ v, t.hasVar v = true → P v) ∨ Ends Y n Θ N (A.subst σ) ∧ Ends Y n Θ N' (A.subst σ')
  | .var (i := i) h, _, _, _, P, _, T, hF => by
    by_cases hi : P i
    · refine .inl fun v hv => ?_
      simp only [hasVar, beq_iff_eq] at hv; exact hv ▸ hi
    · exact .inr (T.ends i _ h hi (hF i (by simp [hasVar])))
  | .sort _, _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .const .., _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .lit _, _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | .app (B := C) hf ha, Θ, σ, σ', P, F, T, hF => by
    obtain ⟨K, R, I⟩ := whole _ hY
    have hL := hasType_subst K.closed.sig T.left hf
    have hR := hasType_subst K.closed.sig T.right hf
    rcases Two.reads hf T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, h2⟩
    · rw [← LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)] at hR
      have e := K.uniq T.ctx hL hR
      have ht := (pi_inv' (R T.ctx hL).choose_spec rfl).1
      rcases Two.reads ha T fun v h => hF v (by simp [hasVar, h]) with h2 | ⟨h2, h3⟩
      · refine .inl fun v h => ?_
        simp only [hasVar, Bool.or_eq_true] at h
        exact h.elim (h1 v) (h2 v)
      · exact (ends_apart hY tyN tyN' hd T.ctx ht h2 h3 (_root_.Main.defEq_pi hY T.ctx e).1).elim
    · refine .inr ⟨?_, ?_⟩ <;> rw [inst_subst, inst_eq]
      · exact (ends_pi hY tyN T.ctx h1).sub K.closed (maps_inst (hasType_subst K.closed.sig T.left ha))
      · exact (ends_pi hY tyN' T.ctx h2).sub K.closed (maps_inst (hasType_subst K.closed.sig T.right ha))
  | .lam (B := B) hA hb, Θ, σ, σ', P, F, T, hF => by
    obtain ⟨K, R, I⟩ := whole _ hY
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have T' := T.push K.closed ⟨_, hA⟩ (e ▸ .refl (hasType_subst K.closed.sig T.left hA))
      rcases Two.reads hb T' (fun v h => by
        cases v with
        | zero => exact id
        | succ v => exact hF v (by simp [hasVar, h])) with h2 | ⟨h2, h3⟩
      · refine .inl fun v h => ?_
        simp only [hasVar, Bool.or_eq_true] at h
        exact h.elim (h1 v) (h2 (v + 1))
      · have hB := R (T.ctx.cons ⟨_, hasType_subst K.closed.sig T.left hA⟩) (hasType_subst K.closed.sig T'.left hb)
        have hB' := R (T.ctx.cons ⟨_, hasType_subst K.closed.sig T.left hA⟩) (hasType_subst K.closed.sig T'.right hb)
        have bind {N : Name → Prop} {A B : Term} {l : Level} (hA : HasType Y n Θ A (.sort l)) (hB : IsType Y n (A :: Θ) B) (h : Ends Y n (A :: Θ) N B) : Ends Y n Θ N (.pi A B) := by
          obtain ⟨γ, c, ls, is, h4, h5⟩ := h
          exact ⟨A :: γ, c, ls, is, h4, .pi hA (.refl hA) hB.choose_spec h5⟩
        refine .inr ⟨bind (hasType_subst K.closed.sig T.left hA) hB h2, ?_⟩
        rw [Term.subst, ← e]
        exact bind (hasType_subst K.closed.sig T.left hA) hB' h3
    · exact (ends_sort hY tyN T.ctx h1).elim
  | .pi hA hB, Θ, σ, σ', P, F, T, hF => by
    obtain ⟨K, R, I⟩ := whole _ hY
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have T' := T.push K.closed ⟨_, hA⟩ (e ▸ .refl (hasType_subst K.closed.sig T.left hA))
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
    obtain ⟨K, R, I⟩ := whole _ hY
    rcases Two.reads hA T fun v h => hF v (by simp [hasVar, h]) with h1 | ⟨h1, -⟩
    · have e := LeanRules.Term.subst_agree fun i hi => T.same i (h1 i hi)
      have hs := hasType_subst K.closed.sig T.left hA
      rcases Two.reads he T fun v h => hF v (by simp [hasVar, h]) with h2 | ⟨h2, h3⟩
      · refine (Two.reads hb T fun v h => hF v ?_).imp (fun h3 v h => ?_) id
        · rcases hasVar_inst h with h | h <;> simp [hasVar, h]
        · simp only [hasVar, Bool.or_eq_true] at h
          rcases h with (h | h) | h
          · exact h1 v h
          · exact h2 v h
          · exact h3 v (hasVar_inst' h)
      · exact (ends_apart hY tyN tyN' hd T.ctx ⟨_, hs⟩ h2 h3 (e ▸ .refl hs)).elim
    · exact (ends_sort hY tyN T.ctx h1).elim
  | .proj (p := p) (ls := ls) hpr hs, Θ, σ, σ', P, F, T, hF => by
    obtain ⟨K, R, I⟩ := whole _ hY
    rcases Two.reads hs T fun v h => hF v (by simpa [hasVar] using h) with h1 | ⟨h1, -⟩
    · exact .inl fun v h => h1 v (by simpa [hasVar] using h)
    · obtain ⟨γ, c, ls', is, h2, h3⟩ := h1
      have ht := R T.ctx (hasType_subst K.closed.sig T.left hs)
      rw [subst_apps] at h3 ht
      exact (hp p hpr).2.elim (pis_head hY (hp p hpr).1 (tyN c h2) (γ := []) T.ctx ht h3 ▸ h2)
  | .proofProj (p := p) (ls := ls) hpr _ _ hs, Θ, σ, σ', P, F, T, hF => by
    obtain ⟨K, R, I⟩ := whole _ hY
    rcases Two.reads hs T fun v h => hF v (by simpa [hasVar] using h) with h1 | ⟨h1, -⟩
    · exact .inl fun v h => h1 v (by simpa [hasVar] using h)
    · obtain ⟨γ, c, ls', is, h2, h3⟩ := h1
      have ht := R T.ctx (hasType_subst K.closed.sig T.left hs)
      rw [subst_apps] at h3 ht
      exact (hp' p hpr).2.elim (pis_head hY (hp' p hpr).1 (tyN c h2) (γ := []) T.ctx ht h3 ▸ h2)
  | .conv h e, Θ, σ, σ', P, F, T, hF => by
    have K := (whole _ hY).1.closed
    refine (Two.reads h T hF).imp id fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
    · obtain ⟨γ, c, ls, is, h3, h4⟩ := h1
      exact ⟨γ, c, ls, is, h3, .trans (.symm (defEq_subst K.sig T.left e)) h4⟩
    · obtain ⟨γ, c, ls, is, h3, h4⟩ := h2
      exact ⟨γ, c, ls, is, h3, .trans (.symm (defEq_subst K.sig T.right e)) h4⟩

end

end Soulgem.Conn
