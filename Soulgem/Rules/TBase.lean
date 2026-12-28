module

public import Soulgem.Rules.Inject
public import Soulgem.Rules.Map
public import Soulgem.Rules.BlockV
public import Soulgem.Rules.TLevels

/-! Heights of constants, equations and projections; contexts at instances of the level parameters; inversion of applications. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits key eval_of equiv_of)

/-! ### Heights -/

/-- The constant at the head of a term, under abstractions and projections. -/
theorem fits_up {k m : Nat} {ls : List Level} : Fits (k + 2) (m + 2) ls ↔ Fits k m ls := by
  have e : m + 2 + 1 - (k + 2) = m + 1 - k := by omega
  simp only [Fits, e, Nat.add_le_add_iff_right]

variable {E : Sig} {n : Nat}

/-! ### Levels -/

theorem scoped_params {u : Nat} : ∀ l ∈ Level.params u, l.Scoped u := Level.params_scoped

theorem eqv_succ {l l' : Level} (h : LevelsEquiv [l] [l']) : LevelsEquiv [.succ l] [.succ l'] := equiv_of fun v => congrArg (· + 1) (eval_of h v)

theorem scoped_mono {l : Level} {m : Nat} (h : l.Scoped m) (hm : m ≤ n) : l.Scoped n := by
  induction l with
  | zero => trivial
  | param i => exact Nat.lt_of_lt_of_le h hm
  | succ _ i => exact i h
  | max _ _ i j | imax _ _ i j => exact ⟨i h.1, j h.2⟩

section
variable (hE : ClosedEnv E) (hL : EnvLev E) {m : Nat} {ls ls' : List Level} (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) (hs' : ∀ l ∈ ls', l.Scoped n) (hq : LevelsEquiv ls ls')
  {k : Nat} (hf : Fits k E.M ls)
include hE hL hl hs hs' hq hf

theorem lvCtx {Γ : Ctx} (h : CtxOK (E.at k) m Γ) : LvCtx E n (Γ.map (·.instL ls)) Γ ls ls' := by
  induction Γ with
  | nil => exact .nil
  | cons A Γ ih => exact (ih h.2).up hE hL hl hs hs' hq hf h.1.choose_spec

/-- A derivation within `k`, at levels that fit `k` into the budget. -/
theorem _root_.Inj.J.lv {Γ : Ctx} (hΓ : CtxOK (E.at k) m Γ) {e e' A : Term} (h : J (E.at k) m Γ e e' A) : J E n (Γ.map (·.instL ls)) (e.instL ls) (e'.instL ls') (A.instL ls) := by
  have h1 := lvCtx hE hL hl hs hs' hq hf hΓ
  exact h.instL hE hL hl hs hs' hq hf h1.ctx h1.var
end

section
variable (hE : ClosedEnv E) (hL : EnvLev E) {m k : Nat} (hm : m ≤ n) (hk : k ≤ E.M)
include hE hL hm hk

/-- More level parameters and a larger budget. -/
theorem _root_.Inj.J.lift {Γ : Ctx} (hΓ : CtxOK (E.at k) m Γ) {e e' A : Term} (h : J (E.at k) m Γ e e' A) : J E n Γ e e' A := by
  have := h.lv (n := n) hE hL (ls := Level.params m) params_length (fun l h => scoped_mono (Level.params_scoped l h) hm) (fun l h => scoped_mono (Level.params_scoped l h) hm) .rfl (params_fit hk) hΓ
  simpa only [instL_params, List.map_id'] using this

theorem _root_.Inj.IsTel.lift {Δ : Tele} : ∀ {Γ : Ctx}, CtxOK (E.at k) m Γ → IsTel (E.at k) m Γ Δ → IsTel E n Γ Δ := by
  induction Δ with
  | nil => exact fun _ h => h
  | cons A Δ ih => exact fun hΓ h => ⟨h.1.imp fun _ h => h.lift hE hL hm hk hΓ, ih ⟨h.1, hΓ⟩ h.2⟩
end

/-! ### Typed constants and equations, unique types -/

/-- The type of a constant is typed within the height of the constant. -/
def ConstTyped (E : Sig) (c : Const) : Prop := ∃ l, J (E.at (E.H.c c.name)) c.univs [] c.type c.type (.sort l)

/-- Equal types: equal and typed within the budget, or sorts of equal level. -/
def TyEq (E : Sig) (n : Nat) (Γ : Ctx) (A A' : Term) : Prop :=
  (∃ l, J E n Γ A A' (.sort l)) ∨ ∃ l l', A = .sort l ∧ A' = .sort l' ∧ l.Scoped n ∧ l'.Scoped n ∧ LevelsEquiv [l] [l']

theorem TyEq.symm {Γ : Ctx} {A A' : Term} (h : TyEq E n Γ A A') : TyEq E n Γ A' A := by
  rcases h with ⟨_, h⟩ | ⟨_, _, rfl, rfl, h, h', hq⟩
  · exact .inl ⟨_, .symmS h⟩
  · exact .inr ⟨_, _, rfl, rfl, h', h, hq.symm⟩

theorem _root_.Inj.J.convT {Γ : Ctx} {e e' A A' : Term} (h : J E n Γ e e' A) (h' : TyEq E n Γ A A') : J E n Γ e e' A' := by
  rcases h' with ⟨_, h'⟩ | ⟨_, _, rfl, rfl, _, h1, hq⟩
  · exact .conv h h'
  · exact .sortc h h1 hq

theorem TyEq.srt {Γ : Ctx} {l l' : Level} (h : l.Scoped n) (h' : l'.Scoped n) (hq : LevelsEquiv [l] [l']) : TyEq E n Γ (.sort l) (.sort l') := .inr ⟨_, _, rfl, rfl, h, h', hq⟩

/-- Equal types are typed when one of them is. -/
theorem TyEq.eq (hE : ClosedEnv E) {Γ : Ctx} (hΓ : CtxOK E n Γ) {A A' : Term} (h : TyEq E n Γ A A') (hA : ∃ l, J E n Γ A A (.sort l)) : ∃ l, J E n Γ A A' (.sort l) := by
  rcases h with h | ⟨_, _, rfl, rfl, h, h', hq⟩
  · exact h
  · obtain ⟨_, h1⟩ := hA; exact ⟨_, .sort h h' hq (h1.sort_inv hE hΓ).2⟩

/-- A signature with unique types and injective function types, within its budget. -/
structure Good (E : Sig) : Prop where
  ok : SigOK E
  typed : ∀ c ∈ E.consts, ConstTyped E c
  uniq : ∀ {n Γ e A B}, CtxOK E n Γ → J E n Γ e e A → J E n Γ e e B → TyEq E n Γ A B
  pi_inj : ∀ {n Γ A B A' B' T}, CtxOK E n Γ → J E n Γ (.pi A B) (.pi A' B') T → ∃ l, J E n Γ A A' (.sort l)
  pi_sort : ∀ {n Γ A B l T}, CtxOK E n Γ → ¬ J E n Γ (.pi A B) (.sort l) T
  levels : ∀ {n Γ t t' A}, CtxOK E n Γ → J E n Γ t t A → t.EqUpToLevels t' → LScoped n t' → J E n Γ t t' A

theorem Good.uq (hG : Good E) {Γ : Ctx} (hΓ : CtxOK E n Γ) {e A B : Term} (h : J E n Γ e e A) (h' : J E n Γ e e B) (hA : ∃ l, J E n Γ A A (.sort l)) : ∃ l, J E n Γ A B (.sort l) :=
  (hG.uniq hΓ h h').eq hG.ok.closed hΓ hA

theorem _root_.Inj.J.of_nil (hE : ClosedEnv E) {e e' A : Term} (h : J E n [] e e' A) {Γ : Ctx} : J E n Γ e e' A := h.anywhere hE

/-- A constant at scoped levels. -/
theorem _root_.Inj.J.cst (hE : SigOK E) {c : Const} (hc : c ∈ E.consts) (hT : ConstTyped E c) {ls : List Level} (hl : ls.length = c.univs) (hs : ∀ l ∈ ls, l.Scoped n)
    (hf : Fits (E.H.c c.name) E.M ls) {Γ : Ctx} : J E n Γ (.const c.name ls) (.const c.name ls) (c.type.instL ls) := by
  obtain ⟨l, h⟩ := hT
  exact .const hc hl hs hs .rfl hf ((h.lv hE.closed hE.lev hl hs hs .rfl hf (Γ := []) trivial).of_nil hE.closed)

theorem ConstTyped.mono {E' : Sig} (hs : E.Le E') {c : Const} (h : ConstTyped E c) : ConstTyped E' c := h.imp fun _ h => hs.ht ▸ h.mono (hs.at (Nat.le_refl _))

end TE
