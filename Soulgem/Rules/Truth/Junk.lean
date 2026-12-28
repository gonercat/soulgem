module

public import Soulgem.Rules.Truth.Tele

/-! Changing the values of variables to the empty set, at places or under arguments, changes the value of a typed term only
in the same way. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Model

universe u

namespace Model
variable {M : Model.{u}}

/-- `x` is `y` with results replaced by the empty set. -/
inductive Junk : M.V → M.V → Prop
  | refl (x) : Junk x x
  | empty (y) : Junk empty y
  | lam {A f f'} : Top A → (∀ x ∈ A, Top (f x)) → (∀ x ∈ A, Top (f' x)) → (∀ x ∈ A, Junk (f x) (f' x)) →
    Junk (Lam A f) (Lam A f')

theorem Junk.top {x y : M.V} (h : Junk x y) (hy : Top y) : Top x := by
  cases h with
  | refl => exact hy
  | empty => exact .empty
  | lam hA hf _ _ => exact Lam_top hA hf

theorem Junk.ap {f f' : M.V} (h : Junk f f') (x : M.V) : Junk (ap f x) (ap f' x) := by
  cases h with
  | refl => exact .refl _
  | empty => rw [ap_empty]; exact .empty _
  | @lam A _ _ hA hf hf' h =>
    by_cases hx : x ∈ A
    · rw [ap_Lam hA hf hx, ap_Lam hA hf' hx]; exact h x hx
    · rw [ap_Lam_out hA hf hx]; exact .empty _

theorem Junk.eq_of_rel {x y : M.V} (h : Junk x y) (hr : Rel x y) : x = y := by
  induction h with
  | refl => rfl
  | empty => exact ((hr []).1 rfl).symm
  | lam hA hf hf' _ ih =>
    refine Lam_congr rfl fun a ha => ih a ha fun xs => ?_
    have := hr (a :: xs)
    simp only [aps, List.foldl_cons, ap_Lam hA hf ha, ap_Lam hA hf' ha] at this
    exact this

theorem Junk.ne {x y : M.V} (h : Junk x y) (hx : x ≠ Model.empty) : y ≠ Model.empty := by
  induction h with
  | refl => exact hx
  | empty => exact (hx rfl).elim
  | @lam A f f' hA hf hf' _ ih =>
    intro e
    refine hx (Lam_empty hA fun a ha => Classical.byContradiction fun hn => ih a ha hn ?_)
    rw [← ap_Lam hA hf' ha, e, ap_empty]

theorem Lam_not_Ty {A : M.V} {f : M.V → M.V} (hA : Top A) (hf : ∀ x ∈ A, Top (f x)) : ¬ Ty (Lam A f) := by
  intro h
  have h1 : Raw.empty ∈ᵣ Lam A f := by rw [h.2.1]; exact (mem_code_raw (El_top h.1)).2 (.inl rfl)
  exact Raw.empty_not_pair (Lam_trace hA hf _ h1)

theorem Junk.eq_of_ty {x y : M.V} (h : Junk x y) (hy : Ty y) (hx : x ≠ Model.empty) : x = y := by
  cases h with
  | refl => rfl
  | empty => exact (hx rfl).elim
  | lam hA _ hf' _ => exact (Lam_not_Ty hA hf' hy).elim

theorem Junk.eq_of_ty' {x y : M.V} (h : Junk x y) (hx : Ty x) : x = y := by
  cases h with
  | refl => rfl
  | empty => exact (hx.ne rfl).elim
  | lam hA hf _ _ => exact (Lam_not_Ty hA hf hx).elim

theorem field_Lam {A : M.V} {f : M.V → M.V} (hA : Top A) (hf : ∀ x ∈ A, Top (f x)) {i : Nat} : field i (Lam A f) = empty := by
  rw [field, Raw.El_no_single (Lam_top hA hf) (Lam_trace hA hf)]; exact Raw.ap_empty
theorem Junk.field {x y : M.V} (h : Junk x y) {i : Nat} : Junk (field i x) (field i y) := by
  cases h with
  | refl => exact .refl _
  | empty => rw [field_empty]; exact .empty _
  | lam hA hf _ _ => rw [field_Lam hA hf]; exact .empty _
end Model

section
variable [Bd] {E : Env} {n m : Nat} {𝓘 : Itps.{u}} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v)
include h hv

theorem hasType_junk {Γ : Ctx} {e T : Term} : HTb Bd.H m E n Γ e T →
    Ev fun M => ∀ ρ ρ' : Nat → M.V, Sat (𝓘 M) v Γ ρ → (∀ i, Junk (ρ' i) (ρ i)) → Junk (val (𝓘 M) v e ρ') (val (𝓘 M) v e ρ)
  | .var _ => .of_all fun M ρ ρ' _ hj => hj _
  | .sort _ _ | .const _ _ _ _ | .lit _ => .of_all fun M ρ ρ' _ _ => .refl _
  | .app (f := f) (a := a) hf ha => (((hasType_junk hf).and (hasType_junk ha)).and ((hasType_sound h v hv hf).and (hasType_sound h v hv ha))).mono
      fun M hM ρ ρ' hρ hj => by
        have h1 := hM.1.1 ρ ρ' hρ hj
        have h2 := hM.1.2 ρ ρ' hρ hj
        have h3 := (hM.2.1 ρ hρ).2
        have h4 := hM.2.2 ρ hρ
        simp only [val]
        by_cases e : ap (val (𝓘 M) v f ρ') (val (𝓘 M) v a ρ') = empty
        · rw [e]; exact .empty _
        have h5 := h1.ap (val (𝓘 M) v a ρ')
        rw [← h2.eq_of_rel (h4.1.2.2 _ (ap_dom h3 (h5.ne e)) _ h4.2)]
        exact h5
  | .lam (A := A) (b := b) (l := l) hA hl hb => (((hasType_junk hA).and (hasType_junk hb)).and
      (((hasType_sound h v hv hA).and (hasType_sound h v hv hb)).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM ρ ρ' hρ hj => by
        have h1 := hM.1.1 ρ ρ' hρ hj
        have h2 := U_Ty hM.2.2 (hM.2.1.1 ρ hρ).2
        by_cases e : val (𝓘 M) v A ρ' = empty
        · simp only [val, e]
          rw [Lam_empty .empty fun x hx => (not_mem_empty hx).elim]; exact .empty _
        have h3 := h1.eq_of_ty h2 e
        simp only [val, h3]
        have h4 := fun x hx => hM.2.1.2 _ (hρ.cons h2 (x := x) hx)
        have h5 : ∀ x ∈ val (𝓘 M) v A ρ, Junk (val (𝓘 M) v b (cons x ρ')) (val (𝓘 M) v b (cons x ρ)) :=
          fun x hx => hM.1.2 _ _ (hρ.cons h2 hx) fun i => by
            cases i with
            | zero => exact .refl _
            | succ i => exact hj i
        have h6 := fun x hx => Top.of_mem (h4 x hx).2 (h4 x hx).1.1
        exact .lam h2.1 (fun x hx => (h5 x hx).top (h6 x hx)) h6 h5
  | .pi (A := A) (B := B) (l := l) hA hl hB _ => (((hasType_junk hA).and (hasType_junk hB)).and
      ((hasType_sound h v hv hA).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM ρ ρ' hρ hj => by
        have h1 := hM.1.1 ρ ρ' hρ hj
        have h2 := U_Ty hM.2.2 (hM.2.1 ρ hρ).2
        simp only [val]
        by_cases e : Ty (val (𝓘 M) v A ρ') ∧ ∀ x ∈ val (𝓘 M) v A ρ', Ty (val (𝓘 M) v B (cons x ρ'))
        · have h3 := h1.eq_of_ty' e.1
          rw [h3] at e ⊢
          rw [Pi_congr rfl fun x hx => (hM.1.2 _ _ (hρ.cons h2 hx) fun i => by
            cases i with
            | zero => exact .refl _
            | succ i => exact hj i).eq_of_ty' (e.2 x hx)]
          exact .refl _
        · rw [Pi, ite_eq_right e]; exact .empty _
  | .letE _ _ hb => (hasType_junk hb).mono fun M hM ρ ρ' hρ hj => by
      have := hM ρ ρ' hρ hj; rw [val_inst, val_inst] at this; exact this
  | .proj _ _ _ hs => (hasType_junk hs).mono fun M hM ρ ρ' hρ hj => by
      have := hM ρ ρ' hρ hj
      exact this.field
  | .proofProj _ _ _ _ _ hs => (hasType_junk hs).mono fun M hM ρ ρ' hρ hj => by
      have := hM ρ ρ' hρ hj
      exact this.field
  | .conv he _ => hasType_junk he
end
end OwnTheory

