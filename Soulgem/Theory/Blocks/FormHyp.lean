module

public import Soulgem.Theory.Blocks.Classes

/-! The hypothesis of a field, from the raw form that the skeleton lists. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ₁ ζ : Sigs} {ι : IndSig} {ℓ₁ ℓ n m : Nat}

inductive FormTyped (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Form ζ ℓ ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ℓ 0 n} : FormTyped E Γ .const
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A φ u} : E[Γ] ⊢ A : .sort u → FormTyped E (Γ.snoc A) φ → FormTyped E Γ (.pi A φ)
  | recur {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k is} : (∀ i, ∃ T, E[Γ] ⊢ is i : T) → FormTyped E Γ (.recur k is)

theorem HypEq.formTyped {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {a : IndArgs ζ ℓ n ι} {t φ₁ φ₂} (h : HypEq (typing E) E Γ a t φ₁ φ₂) :
    ∀ {Γ' : Ctx ζ ℓ 0 n}, (E[Γ'] ⊢ Subst.id ⊣ Γ) → FormTyped E Γ' φ₁ := by
  induction h with
  | const => exact fun _ => .const
  | recur _ hi => exact fun hσ => .recur fun i => ⟨_, by simpa using Defeq.substitution hσ (Defeq.left (hi i))⟩
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ u v w ht h₁ h₂ hb _ ih =>
    intro Γ' hσ
    have hs : E[Γ'.snoc A] ⊢ Subst.id ⊣ Γ.snoc A := by
      have := hσ.lift (t := A) ⟨u, Defeq.left h₁⟩
      rwa [Subst.lift_id, Expr.subst_id] at this
    have h₁ : E[Γ'] ⊢ A ≡ A₁ : .sort u := by simpa using Defeq.substitution hσ h₁
    exact .pi h₁.right (ih fun v => h₁.snocConv (hs v))

def RForm.LevelsIn (ps : List Name) : RForm → Prop
  | .const => True
  | .pi x φ => x.2.levelsIn ps ∧ φ.LevelsIn ps
  | .recur _ is => ∀ t ∈ is, t.levelsIn ps

inductive RHyp (ps : List Name) (ls : List RawLevel) (c : Tree → Tree → Tree) (G : Nat × Nat → List Tree → Tree → Tree)
    (S : Set (Nat × Tree)) : (Nat × Tree → Option Tree) → RForm → Tree → Tree → Prop
  | recur {z k is x} : RHyp ps ls c G S z (.recur k is) x (G k (is.map (·.fill ps ls z ([]) 0)) x)
  | pi {z φ x b} {y a : Nat × Tree} : a.2 = y.2.fill ps ls z ([]) 0 →
    a ∉ b.atoms → a ∉ x.atoms → a ∉ S → (∀ w t, z w = some t → a ∉ t.atoms) →
    RHyp ps ls c G S (fun w => if w = y then some (.atom a.1 a.2) else z w) φ (.app x (.atom a.1 a.2)) (b.inst (.atom a.1 a.2)) →
    RHyp ps ls c G S z (.pi y φ) x (c a.2 b)

def Carries (I₂ : Interp ζ ℓ) (pre : Sigs.Prefix ζ₁ ζ) (us : Param ℓ₁ → Level ℓ) (τ : Subst ζ ℓ n m) (z : Nat × Tree → Option Tree)
    (v₁ : Val ζ₁ ℓ₁ n) (v₂ : Val ζ ℓ m) : Prop :=
  ∀ w a, v₁ w = some a → ∃ t, z w = some t ∧ go I₂ v₂ ([]) t = some (carry pre us τ a)

theorem go_new {I : Interp ζ ℓ} {v : Val ζ ℓ n} {t : Tree} {y : Nat × Tree} (hy : y ∉ t.atoms) {e} (h : go I v ([]) t = some e) :
    go I (pushVal y.1 y.2 v) ([]) t = some e.wk := by
  rw [go_congr _ t _ _ ([]) (pushVal_eq v hy)]
  exact (go_wk _ t v ([])).trans (by rw [h]; rfl)

theorem Carries.push {I₂ : Interp ζ ℓ} {pre : Sigs.Prefix ζ₁ ζ} {us : Param ℓ₁ → Level ℓ} {τ : Subst ζ ℓ n m} {z : Nat × Tree → Option Tree}
    {v₁ : Val ζ₁ ℓ₁ n} {v₂ : Val ζ ℓ m} (h : Carries I₂ pre us τ z v₁ v₂) (y a : Nat × Tree) (ha : ∀ w t, z w = some t → a ∉ t.atoms) :
    Carries I₂ pre us τ.lift (fun w => if w = y then some (.atom a.1 a.2) else z w) (pushVal y.1 y.2 v₁) (pushVal a.1 a.2 v₂) := by
  intro w e hw
  by_cases hy : w = y
  · subst hy
    rw [pushVal_self] at hw
    cases hw
    refine ⟨_, ite_eq_left rfl, ?_⟩
    simp only [go, pushVal_self]
    simp [carry, instL_var', Expr.subst]
  · have h1 : pushVal y.1 y.2 v₁ w = (v₁ w).map Expr.wk := by rw [pushVal]; exact ite_eq_right hy
    rw [h1] at hw
    obtain ⟨e', h2, rfl⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨t, h3, h4⟩ := h w e' h2
    exact ⟨t, (ite_eq_right hy).trans h3, by rw [carry_wk]; exact go_new (ha w t h3) h4⟩

theorem ReadsForm.hyp {E : Env ζ} {pre : Sigs.Prefix ζ₁ ζ} {ps : List Name} {ls : List RawLevel} {us : Param ι.nlevels → Level ℓ}
    {I₁ : Interp ζ₁ ι.nlevels} {I₂ : Interp ζ ℓ} (T : Transport pre ps ls us I₁ I₂) {c : Tree → Tree → Tree}
    {G : Nat × Nat → List Tree → Tree → Tree} {G' : ι.Cls → List Tree → Tree → Tree}
    (hG : ∀ k, G (clsNo k) = G' k) {S : Set (Nat × Tree)} {v₁ : Val ζ₁ ι.nlevels n} {φ φ'} (h : ReadsForm I₁ v₁ φ φ') (hl : φ.LevelsIn ps) :
    ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 m} {v₂ : Val ζ ℓ m} {τ : Subst ζ ℓ n m} {z x H}, RHyp ps ls c G S z φ x H → Carries I₂ pre us τ z v₁ v₂ →
      FormTyped E Γ (((φ'.map pre).instL us).subst τ) → Hyp E I₂ c G' S Γ v₂ x H (((φ'.map pre).instL us).subst τ) := by
  have read {n m : Nat} {v₁ : Val ζ₁ ι.nlevels n} {v₂ : Val ζ ℓ m} {τ : Subst ζ ℓ n m} {z} (hc : Carries I₂ pre us τ z v₁ v₂) {t e}
      (ht : t.levelsIn ps) (he : go I₁ v₁ ([]) t = some e) : go I₂ v₂ ([]) (t.fill ps ls z ([]) 0) = some (carry pre us τ e) :=
    go_fill T t ht (fun x _ a hx => by
      obtain ⟨t', h1, h2⟩ := hc x a hx
      rw [h1]; exact h2) (fun i hi => by omega) (fun i a _ h => by simp at h) he
  induction h with
  | const => intro _ _ _ _ _ _ _ h; cases h
  | @pi n v y φ A φ' h1 _ ih =>
    intro m Γ v₂ τ z x H h hc ht
    cases h with
    | pi ha h2 h3 h4 h5 h6 =>
      cases ht with
      | pi h7 h8 =>
        exact .pi _ ⟨_, _, by rw [ha]; exact read hc hl.1 h1, h7⟩ h2 h3 h4 (ih hl.2 h6 (hc.push _ _ h5) h8)
  | @recur n v k is is' h1 =>
    intro m Γ v₂ τ z x H h hc ht
    cases h with
    | recur =>
      cases ht with
      | recur h2 =>
        rw [hG k]
        refine .recur k (List.forall₂_iff_get.mpr ⟨by have := h1.length_eq; simpa using this, fun i h3 h4 => ?_⟩)
        have h5 : i < is.length := by simpa using h3
        unfold ReadsArgs at h1
        have h6 := h1.get h5 (by simpa using h4)
        simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map] at h6 ⊢
        obtain ⟨X, h7⟩ := h2 ⟨i, by simpa using h4⟩
        exact ⟨_, X, read hc (hl _ (List.getElem_mem h5)) h6, h7⟩

end Soulgem
