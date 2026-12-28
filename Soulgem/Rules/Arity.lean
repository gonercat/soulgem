module

public import Soulgem.Rules.Tel2

/-! A type constructor applied to a wrong number of arguments has no elements. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- A value without tokens of types has only the empty element. -/
theorem R_noTy {O : Ops} {a x : D} {c : Lab} (h : ∀ t, a t → head t = 0) : R O a x c = bot := by
  rw [R_unfold]
  refine D.ext fun t => ⟨?_, False.elim⟩
  rintro (⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩) <;> exact absurd (h _ h1) (by simp [head])

theorem Lam_fn {g : D → Lab → D} : ∀ t, Lam g t → ∃ bs d u, t = .fn bs d u := fun t h => by cases t <;> first | exact ⟨_, _, _, rfl⟩ | exact h.elim

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat}

theorem Lams_append {Δ Δ' : Tele} {f : Bdy} : Lams S I L v (Δ ++ Δ') f = Lams S I L v Δ (Lams S I L v Δ' f) := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => funext ρ σ; simp only [List.cons_append, Lams, ih]

variable (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E)
include hS hI hE

/-- An element of `Δ → Sort l` applied to a list of another length than `Δ` is a function. -/
theorem appD_fn {Δ : Tele} {l : Level} {f : Bdy} {ρ : Nat → D} {σ : Nat → Term} {g : Term} {as : List (D × Term)} (hΔ : IsTel E n [] Δ)
    (hl : l.Scoped n) (hw : Within l E.M) (hf : Body S I L v (Δ.reverse ++ []) f) (hg : S.Eq g g ((pis Δ (.sort l)).subst σ)) (hc : ∀ a ∈ as, Coh a.1) (hn : as.length ≠ Δ.length) :
    ∀ t, appD S (R S.ops (val S I L v (pis Δ (.sort l)) ρ σ) (Lams S I L v Δ f ρ σ) (S.cls ((pis Δ (.sort l)).subst σ) g)) as t → ∃ bs d u, t = .fn bs d u := by
  have hs {Γ : Ctx} : J E n Γ (.sort l) (.sort l) (.sort l.succ) := .sort hl hl .rfl hw
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · generalize h1 : Δ.drop as.length = Δ'
    cases Δ' with
    | nil => have := List.drop_eq_nil_iff.1 h1; omega
    | cons A Δ' =>
    have h2 : Δ = Δ.take as.length ++ A :: Δ' := by rw [← h1, List.take_append_drop]
    generalize hD : Δ.take as.length = Δ₁ at h2
    have h3 : as.length = Δ₁.length := by rw [← hD, List.length_take]; omega
    subst h2
    rw [IsTel.append] at hΔ
    obtain ⟨hΔ, ⟨a, hA⟩, hΔ'⟩ := hΔ
    obtain ⟨b, hB⟩ := hΔ'.pis (C := .sort l) hs
    have hf' := Body.lams hS hI hE (Γ := Δ₁.reverse ++ []) (Δ := A :: Δ') ⟨⟨a, hA⟩, hΔ'⟩ (by simpa using hf)
    rw [pis_append, show pis (A :: Δ') (.sort l) = .pi A (pis Δ' (.sort l)) from rfl] at hg ⊢
    rw [Lams_append]
    obtain ⟨h4, h5⟩ := appD_R hS hI hE hΔ (.pi hA hA hB) hf' (EnvOK.nil (ρ := ρ) (σ := σ)) hg h3 hc
    by_cases h6 : Good S Δ₁ σ as
    · obtain ⟨h7, _, h8⟩ := h5 h6
      rw [h8]
      simp only [val]
      rw [R_piC cont_under (sound hS hI hE hA h7).coh]
      exact Lam_fn
    · rw [h4 h6]; exact fun _ h => h.elim
  · obtain ⟨as₁, a, as₂, rfl, h1⟩ : ∃ as₁ a as₂, as = as₁ ++ a :: as₂ ∧ as₁.length = Δ.length := by
      refine ⟨as.take Δ.length, _, _, (?_ : as = _ ++ as[Δ.length] :: as.drop (Δ.length + 1)), by rw [List.length_take]; omega⟩
      rw [← List.drop_eq_getElem_cons, List.take_append_drop]
    rw [appD_append]
    obtain ⟨h4, h5⟩ := appD_R hS hI hE hΔ hs hf (EnvOK.nil (ρ := ρ) (σ := σ)) hg h1 fun a ha => hc a (List.mem_append_left _ ha)
    by_cases h6 : Good S Δ σ as₁
    · rw [(h5 h6).2.2]
      simp only [val, R_srtC, appD]
      rw [show (fun t => ∃ A, S.Eq a.2 a.2 A ∧ app (lev S.ops.θ (l.eval v) _) a.1 (S.cls A a.2) t) = bot from D.ext fun t => ⟨fun ⟨_, _, _, _, h7⟩ => h7.2.1 rfl, False.elim⟩, appD_bot]
      exact fun _ h => h.elim
    · rw [h4 h6, appD_bot]; exact fun _ h => h.elim
end
end Inj
