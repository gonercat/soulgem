module

public import Soulgem.Rules.Tel2
public import Soulgem.Rules.Args

/-! Environments given by lists of arguments. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat}

theorem val_shift0 {t : Term} {m : Nat} {ρ : Nat → D} {σ : Nat → Term} : val S I L v (t.shift m 0) ρ σ = val S I L v t (fun i => ρ (i + m)) fun i => σ (i + m) := by
  rw [shift_eq_subst]; simp only [Nat.not_lt_zero, ite_false]
  exact val_ren (ξ := (· + m))

theorem vars_zip {ρ : Nat → D} {σ : Nat → Term} {xs : List D} {us : List Term} (h : xs.length = us.length) :
    (vars us.length 0).map (fun a => (val S I L v a (pushes ρ xs) (pushes σ us), a.subst (pushes σ us))) = xs.zip us := by
  conv => rhs; rw [← range_pushes (σ := ρ) (as := xs), ← range_pushes (σ := σ) (as := us), h, List.zip_map']
  simp only [vars, List.map_map]; rfl

theorem ret_append {Δ Δ' : Tele} {bs : List (D × Term)} : ∀ {ρ : Nat → D} {σ : Nat → Term} {as : List (D × Term)}, as.length = Δ.length →
    ret S I L v (Δ ++ Δ') ρ σ (as ++ bs) = ret S I L v Δ' (ret S I L v Δ ρ σ as).1 (ret S I L v Δ ρ σ as).2 bs := by
  induction Δ with
  | nil => intro ρ σ as h; cases as with | nil => rfl | cons => cases h
  | cons A Δ ih => intro ρ σ as h; cases as with | nil => cases h | cons a as => exact ih (Nat.succ.inj h)

theorem ret_snd {Δ : Tele} : ∀ {ρ : Nat → D} {σ : Nat → Term} {as : List (D × Term)}, as.length = Δ.length → (ret S I L v Δ ρ σ as).2 = pushes σ (as.map (·.2)) := by
  induction Δ with
  | nil => intro ρ σ as h; cases as with | nil => rfl | cons => cases h
  | cons A Δ ih => intro ρ σ as h; cases as with | nil => cases h | cons a as => exact ih (Nat.succ.inj h)

theorem ret_fst {Δ : Tele} : ∀ {ρ : Nat → D} {σ : Nat → Term} {as : List (D × Term)}, as.length = Δ.length → ∃ xs : List D, xs.length = Δ.length ∧ (ret S I L v Δ ρ σ as).1 = pushes ρ xs := by
  induction Δ with
  | nil => intro ρ σ as h; cases as with | nil => exact ⟨[], rfl, rfl⟩ | cons => cases h
  | cons A Δ ih =>
    intro ρ σ as h
    cases as with
    | nil => cases h
    | cons a as => obtain ⟨xs, h1, h2⟩ := ih (Nat.succ.inj h); exact ⟨_ :: xs, congrArg (· + 1) h1, h2⟩

theorem good_append {Δ Δ' : Tele} {bs : List (D × Term)} : ∀ {σ : Nat → Term} {as : List (D × Term)}, as.length = Δ.length →
    (Good S (Δ ++ Δ') σ (as ++ bs) ↔ Good S Δ σ as ∧ Good S Δ' (pushes σ (as.map (·.2))) bs) := by
  induction Δ with
  | nil => intro σ as h; cases as with | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ | cons => cases h
  | cons A Δ ih => intro σ as h; cases as with | nil => cases h | cons a as => exact (and_congr_right fun _ => ih (Nat.succ.inj h)).trans and_assoc.symm

/-- Arguments that are kept by the retractions onto their types. -/
theorem ret_fix {Δ : Tele} : ∀ {ρ : Nat → D} {σ : Nat → Term} {xs : List D} {us : List Term}, xs.length = Δ.length → us.length = Δ.length →
    (∀ (j : Nat) (A : Term) (x : D) (u : Term), Δ[j]? = some A → xs[j]? = some x → us[j]? = some u →
      R S.ops (val S I L v A (pushes ρ (xs.take j)) (pushes σ (us.take j))) x (S.cls (A.subst (pushes σ (us.take j))) u) = x) →
    ret S I L v Δ ρ σ (xs.zip us) = (pushes ρ xs, pushes σ us) := by
  induction Δ with
  | nil => intro ρ σ xs us h h' _; obtain rfl := List.eq_nil_of_length_eq_zero h; obtain rfl := List.eq_nil_of_length_eq_zero h'; rfl
  | cons A Δ ih =>
    intro ρ σ xs us h h' h1
    cases xs with
    | nil => cases h
    | cons x xs =>
    cases us with
    | nil => cases h'
    | cons u us =>
      have h2 := h1 0 A x u rfl rfl rfl
      simp only [List.take_zero, pushes] at h2
      simp only [List.zip_cons_cons, ret, h2]
      exact ih (Nat.succ.inj h) (Nat.succ.inj h') fun j B y w hB hy hw => h1 (j + 1) B y w hB (by simpa using hy) (by simpa using hw)

theorem Good.of {Δ : Tele} : ∀ {σ : Nat → Term} {xs : List D} {us : List Term}, us.length = Δ.length →
    (∀ (j : Nat) (A u : Term), Δ[j]? = some A → us[j]? = some u → S.Eq u u (A.subst (pushes σ (us.take j)))) → Good S Δ σ (xs.zip us) := by
  induction Δ with
  | nil => intro σ xs us h _; obtain rfl := List.eq_nil_of_length_eq_zero h; cases xs <;> trivial
  | cons A Δ ih =>
    intro σ xs us h h1
    cases us with
    | nil => cases h
    | cons u us =>
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨h1 0 A u rfl rfl, ih (Nat.succ.inj h) fun j B w hB hw => h1 (j + 1) B w hB (by simpa using hw)⟩

/-- The environment of the outer variables. -/
theorem SubE.drop {Δ Γ : Ctx} {σ σ' : Nat → Term} (h : SubE S (Δ ++ Γ) σ σ') : SubE S Γ (fun i => σ (i + Δ.length)) fun i => σ' (i + Δ.length) := by
  have hi {i : Nat} {A : Term} (hA : Γ[i]? = some A) : (Δ ++ Γ)[i + Δ.length]? = some A := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hA
  have he {i : Nat} {A : Term} {σ : Nat → Term} : (A.shift (i + Δ.length + 1) 0).subst σ = (A.shift (i + 1) 0).subst fun i => σ (i + Δ.length) := by
    rw [shift0_subst, shift0_subst]; exact subst_congr fun k => congrArg σ (by omega)
  exact ⟨fun i A hA => he ▸ h.left _ A (hi hA), fun i A hA => he ▸ h.right _ A (hi hA), fun i A hA => he ▸ h.eq _ A (hi hA)⟩

theorem EnvOK.drop {Δ Γ : Ctx} {ρ : Nat → D} {σ σ' : Nat → Term} (h : EnvOK S I L v (Δ ++ Γ) ρ σ σ') :
    EnvOK S I L v Γ (fun i => ρ (i + Δ.length)) (fun i => σ (i + Δ.length)) fun i => σ' (i + Δ.length) := by
  have hi {i : Nat} {A : Term} (hA : Γ[i]? = some A) : (Δ ++ Γ)[i + Δ.length]? = some A := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hA
  have he {i : Nat} {A : Term} {σ : Nat → Term} : (A.shift (i + Δ.length + 1) 0).subst σ = (A.shift (i + 1) 0).subst fun i => σ (i + Δ.length) := by
    rw [shift0_subst, shift0_subst]; exact subst_congr fun k => congrArg σ (by omega)
  have hv {i : Nat} {A : Term} {σ : Nat → Term} : val S I L v (A.shift (i + Δ.length + 1) 0) ρ σ = val S I L v (A.shift (i + 1) 0) (fun i => ρ (i + Δ.length)) fun i => σ (i + Δ.length) := by
    rw [val_shift0, val_shift0]; congr 1 <;> funext k <;> congr 1 <;> omega
  exact ⟨h.1.drop, fun i A hA => h.coh _ A (hi hA), fun i A hA => by rw [← hv, ← he]; exact h.ok _ A (hi hA), fun i A hA => by rw [← hv, ← hv]; exact h.ty _ A (hi hA),
    fun i A hA => by rw [← he, ← he]; exact h.lab _ A (hi hA)⟩

theorem TelEq.get : ∀ {Δ Δ' : Tele} {Γ : Ctx} {i : Nat} {A A' : Term}, TelEq E n Γ Δ Δ' → Δ[i]? = some A → Δ'[i]? = some A' → ∃ l, J E n ((Δ.take i).reverse ++ Γ) A A' (.sort l)
  | _ :: _, _ :: _, _, 0, _, _, ⟨⟨l, _, h⟩, _⟩, rfl, rfl => ⟨l, h⟩
  | B :: Δ, _ :: _, Γ, i + 1, _, _, ⟨_, h'⟩, hA, hA' => by
    have := h'.get (i := i) hA hA'
    rwa [List.take_succ_cons, rev_cons]

/-- The entry `j` of a telescope, in the environment of the whole. -/
theorem SubE.entry {Δ : Tele} {Γ : Ctx} {σ σ' : Nat → Term} (h : SubE S (Δ.reverse ++ Γ) σ σ') {j : Nat} (hj : j ≤ Δ.length) :
    SubE S ((Δ.take j).reverse ++ Γ) (fun i => σ (i + (Δ.length - j))) fun i => σ' (i + (Δ.length - j)) := by
  have h1 : Δ.reverse ++ Γ = (Δ.drop j).reverse ++ ((Δ.take j).reverse ++ Γ) := by
    rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop]
  have := (h1 ▸ h).drop
  simpa using this

section
variable {Δ : Tele} {Γ : Ctx} {ρ : Nat → D} {σ σ' : Nat → Term} {xs : List D} {us : List Term} (hx : xs.length = Δ.length) (hu : us.length = Δ.length)

omit hx in
include hu in
theorem SubE.arg (h : SubE S (Δ.reverse ++ Γ) (pushes σ us) σ') {j : Nat} {A u : Term} (hA : Δ[j]? = some A) (h2 : us[j]? = some u) :
    S.Eq u u (A.subst (pushes σ (us.take j))) := by
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  have h3 := h.left (us.length - 1 - j) A (by rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), show Δ.length - 1 - (us.length - 1 - j) = j by omega]; exact hA)
  rw [pushes_at h2, shift0_subst, show us.length - 1 - j + 1 = us.length - j by omega] at h3
  rwa [show (fun i => pushes σ us (i + (us.length - j))) = pushes σ (us.take j) from funext fun i => pushes_drop (by omega)] at h3

variable (h : EnvOK S I L v (Δ.reverse ++ Γ) (pushes ρ xs) (pushes σ us) σ')
include hx hu h

theorem EnvOK.arg {j : Nat} {A u : Term} {x : D} (hA : Δ[j]? = some A) (h1 : xs[j]? = some x) (h2 : us[j]? = some u) :
    Coh x ∧ R S.ops (val S I L v A (pushes ρ (xs.take j)) (pushes σ (us.take j))) x (S.cls (A.subst (pushes σ (us.take j))) u) = x := by
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  have hi : (Δ.reverse ++ Γ)[us.length - 1 - j]? = some A := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), show Δ.length - 1 - (us.length - 1 - j) = j by omega]; exact hA
  have h4 := h.coh _ A hi
  have h3 := h.ok _ A hi
  have e1 : pushes ρ xs (us.length - 1 - j) = x := by rw [hu, ← hx]; exact pushes_at h1
  rw [e1] at h4 h3
  rw [pushes_at h2, val_shift0, shift0_subst, show us.length - 1 - j + 1 = us.length - j by omega] at h3
  rw [show (fun i => pushes σ us (i + (us.length - j))) = pushes σ (us.take j) from funext fun i => pushes_drop (by omega),
    show (fun i => pushes ρ xs (i + (us.length - j))) = pushes ρ (xs.take j) from funext fun i => by rw [hu, ← hx]; exact pushes_drop (by omega)] at h3
  exact ⟨h4, h3⟩

theorem EnvOK.ret_fix : ret S I L v Δ ρ σ (xs.zip us) = (pushes ρ xs, pushes σ us) :=
  Inj.ret_fix hx hu fun j A x u hA h1 h2 => (h.arg hx hu hA h1 h2).2

theorem EnvOK.cohs : ∀ a ∈ xs.zip us, Coh a.1 := fun a ha => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hj
  have hj' := (List.getElem?_eq_some_iff.1 h1).1
  exact (h.arg hx hu (List.getElem?_eq_getElem (hx ▸ hj')) h1 h2).1
end
end
end Inj
