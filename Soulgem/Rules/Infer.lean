module

public import Soulgem.Rules.Old
import all Init.Prelude

/-! A checker for simple typings, without conversion. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (depth Within Fits FitsD)

namespace Q

def scopedB (n : Nat) : Level → Bool
  | .zero => true
  | .succ l => scopedB n l
  | .max a b | .imax a b => scopedB n a && scopedB n b
  | .param i => i < n

theorem scopedB_ok {n : Nat} {l : Level} (h : scopedB n l) : l.Scoped n := by
  induction l with
  | zero => trivial
  | succ _ i => exact i h
  | max _ _ i j | imax _ _ i j => simp only [scopedB, Bool.and_eq_true] at h; exact ⟨i h.1, j h.2⟩
  | param i => simpa [scopedB, Level.Scoped] using h

/-- Known constants, heights and a budget. -/
structure Ks where
  ks : List Const
  h : Name → Nat
  M : Nat

/-- A sort can be a codomain only within the budget. -/
def okS (K : Ks) (n : Nat) : Term → Bool
  | .sort l => scopedB n l && decide (depth l ≤ K.M)
  | _ => true

/-- A type of `t` found without conversion, for terms without `let`, projections and literals. -/
def infer (K : Ks) (n : Nat) : Ctx → Term → Option Term
  | Γ, .var i => Γ[i]?.map (·.shift (i + 1) 0)
  | _, .sort l => if scopedB n l && decide (depth l ≤ K.M) then some (.sort (.succ l)) else none
  | _, .const c ls => (K.ks.find? fun k => k.name == c && ls.length == k.univs && ls.all (scopedB n) && decide (FitsD (K.h k.name) K.M ls)).map (·.type.instL ls)
  | Γ, .app f a => match infer K n Γ f, infer K n Γ a with
    | some (.pi A B), some A' => if A = A' then some (B.inst a) else none
    | _, _ => none
  | Γ, .lam A b => match infer K n Γ A, infer K n (A :: Γ) b with
    | some (.sort _), some B => if okS K n B then some (.pi A B) else none
    | _, _ => none
  | Γ, .pi A B => match infer K n Γ A, infer K n (A :: Γ) B with
    | some (.sort l), some (.sort l') => some (.sort (.imax l l'))
    | _, _ => none
  | _, _ => none

def isType (K : Ks) (n : Nat) (Γ : Ctx) (A : Term) : Bool := match infer K n Γ A with | some (.sort _) => true | _ => false

def isTel (K : Ks) (n : Nat) : Ctx → Tele → Bool
  | _, [] => true
  | Γ, A :: Δ => isType K n Γ A && isTel K n (A :: Γ) Δ

def isArgs (K : Ks) (n : Nat) (Γ : Ctx) : Tele → (Nat → Term) → List Term → Bool
  | A :: Δ, σ, a :: as => infer K n Γ a = some (A.subst σ) && isArgs K n Γ Δ (push a σ) as
  | [], _, [] => true
  | _, _, _ => false

/-- What the checker needs from `E`. -/
structure Known (E : Sig) (K : Ks) : Prop where
  closed : ClosedEnv E
  lev : EnvLev E
  ht : ∀ c ∈ K.ks, E.H.c c.name + K.M ≤ K.h c.name + E.M
  bud : K.M ≤ E.M
  mem : ∀ c ∈ K.ks, c ∈ E.consts ∧ ∃ l, J (E.at (E.H.c c.name)) c.univs [] c.type c.type (.sort l)

/-- Constants of `E` with typed types. -/
structure Knows (E : Sig) (ks : List Const) : Prop where
  sig : SigOK E
  mem : ∀ c ∈ ks, c ∈ E.consts ∧ ∃ l, J (E.at (E.H.c c.name)) c.univs [] c.type c.type (.sort l)

section
variable {E : Sig} {ks : List Const} {K : Ks} {n : Nat}

/-- Heights and budget 2 are enough when all heights fit the budget. -/
theorem Knows.at2 (h : Knows E ks) {k : Nat} (h2 : 2 ≤ k) (hk : ∀ c ∈ ks, E.H.c c.name ≤ k) : Known (E.at k) ⟨ks, fun _ => 2, 2⟩ :=
  ⟨h.sig.closed.at, h.sig.at.lev, fun c hc => by have := hk c hc; show E.H.c c.name + 2 ≤ 2 + k; omega, h2, h.mem⟩

section
variable (hK : Known E K)
include hK

theorem infer_ok {t : Term} : ∀ {Γ : Ctx} {A : Term}, CtxOK E n Γ → infer K n Γ t = some A → J E n Γ t t A := by
  have hE := hK.closed
  induction t with
  | var i =>
    intro Γ A hΓ h
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, rfl⟩ := h
    obtain ⟨_, h⟩ := hΓ.get hE hA
    exact .var hA h
  | sort l =>
    intro Γ A _ h
    simp only [infer] at h
    split at h
    · rename_i h1; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact .sort (scopedB_ok h1.1) (scopedB_ok h1.1) (fun _ => rfl) ((Within.of_depth h1.2).mono hK.bud)
    · cases h
  | const c ls =>
    intro Γ A hΓ h
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have h1 := List.find?_some hk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨⟨rfl, hl⟩, hs⟩, hf⟩ := h1
    have hm := List.mem_of_find?_eq_some hk
    have hf : Fits (E.H.c k.name) E.M ls := FitsD.fits (by
      have h0 := hK.ht k hm; have hb := hK.bud
      have ⟨h1, h2⟩ : FitsD (K.h k.name) K.M ls := of_decide_eq_true hf
      exact ⟨by omega, fun l hl => by have := h2 l hl; omega⟩)
    obtain ⟨h2, _, h3⟩ := hK.mem k (List.mem_of_find?_eq_some hk)
    have hs' := fun l hl => scopedB_ok (hs l hl)
    have h4 := (h3.instL (n := n) hE hK.lev hl hs' hs' .rfl hf (Θ := []) trivial nofun).anywhere hE (Γ := Γ)
    exact .const h2 hl hs' hs' .rfl hf h4
  | app f a i1 i2 =>
    intro Γ A hΓ h
    simp only [infer] at h
    split at h
    · rename_i h1 h2
      split at h
      · subst_vars; cases h
        have h3 := i1 hΓ h1
        obtain ⟨⟨_, h4⟩ | ⟨_, h4⟩, _⟩ := h3.regular hE hΓ
        case inr => cases h4
        obtain ⟨_, _, h5, h6⟩ := h4.pi_inv hE hΓ
        exact .app h5 h6 h3 (i2 hΓ h2)
      · cases h
    · cases h
  | lam A b i1 i2 =>
    intro Γ C hΓ h
    simp only [infer] at h
    split at h
    · rename_i B h1 h2
      split at h
      case isFalse => cases h
      rename_i hB
      cases h
      have h3 := i1 hΓ h1
      have hΓ' : CtxOK E n (A :: Γ) := ⟨⟨_, h3⟩, hΓ⟩
      have h4 := i2 hΓ' h2
      have h5 : ∃ l, J E n (A :: Γ) B B (.sort l) := by
        rcases (h4.regular hE hΓ').1 with h5 | ⟨l, rfl⟩
        · exact h5
        · simp only [okS, Bool.and_eq_true, decide_eq_true_eq] at hB
          exact ⟨_, .sort (scopedB_ok hB.1) (scopedB_ok hB.1) (fun _ => rfl) ((Within.of_depth hB.2).mono hK.bud)⟩
      obtain ⟨_, h5⟩ := h5
      exact .lam h3 h3 h5 h4
    · cases h
  | pi A b i1 i2 =>
    intro Γ C hΓ h
    simp only [infer] at h
    split at h
    · rename_i h1 h2
      cases h
      have h3 := i1 hΓ h1
      exact .pi h3 h3 (i2 ⟨⟨_, h3⟩, hΓ⟩ h2)
    · cases h
  | letE | proj | lit => intro _ _ _ h; cases h

theorem isType_ok {Γ : Ctx} {A : Term} (hΓ : CtxOK E n Γ) (h : isType K n Γ A) : ∃ l, J E n Γ A A (.sort l) := by
  unfold isType at h
  split at h
  · exact ⟨_, infer_ok hK hΓ ‹_›⟩
  · cases h

theorem isTel_ok {Δ : Tele} : ∀ {Γ : Ctx}, CtxOK E n Γ → isTel K n Γ Δ → IsTel E n Γ Δ := by
  induction Δ with
  | nil => exact fun _ _ => trivial
  | cons A Δ ih =>
    intro Γ hΓ h
    simp only [isTel, Bool.and_eq_true] at h
    have h1 := isType_ok hK hΓ h.1
    exact ⟨h1, ih ⟨h1, hΓ⟩ h.2⟩

theorem isArgs_ok {Γ : Ctx} (hΓ : CtxOK E n Γ) {Δ : Tele} : ∀ {σ : Nat → Term} {as : List Term}, isArgs K n Γ Δ σ as → Args E n Γ σ Δ as as := by
  induction Δ with
  | nil => intro σ as h; cases as with | nil => trivial | cons => cases h
  | cons A Δ ih =>
    intro σ as h
    cases as with
    | nil => cases h
    | cons a as =>
      simp only [isArgs, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨infer_ok hK hΓ h.1, ih h.2⟩

end

variable (hK : Knows E ks)
include hK

theorem Knows.new2 {cs : List Const} (hk : ∀ c ∈ cs, 2 ≤ E.H.c c.name ∧ ∀ d ∈ ks, E.H.c d.name ≤ E.H.c c.name) (h : ∀ c ∈ cs, isType ⟨ks, fun _ => 2, 2⟩ c.univs [] c.type)
    (h1 : ∀ c ∈ cs, ¬ E.Has c.name) (h2 : ∀ c ∈ cs, ∀ d ∈ cs, c.name = d.name → c = d) : New E cs :=
  ⟨h1, h2, fun c hc => isType_ok (hK.at2 (hk c hc).1 (hk c hc).2) trivial (h c hc)⟩

theorem Knows.add {cs : List Const} (h : New E cs) : Knows (E.add cs) (cs ++ ks) := by
  refine ⟨hK.sig.add h, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨l, h1⟩ := h.ty c hc
    exact ⟨List.mem_append_right _ hc, l, h1.mono (Sig.le_add.at (Nat.le_refl _))⟩
  · obtain ⟨h1, l, h2⟩ := hK.mem c hc
    exact ⟨List.mem_append_left _ h1, l, h2.mono (Sig.le_add.at (Nat.le_refl _))⟩
end
end Q
end Inj
