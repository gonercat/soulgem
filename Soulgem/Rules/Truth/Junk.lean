module

public import Soulgem.Rules.Truth.Tele

/-! Changing the values of variables to the empty set, at places or under arguments, changes the value of a typed term only
in the same way. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Model
open Inj TE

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
  cases h <;> grind [Lam_not_Ty]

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
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {Γ : Ctx}

/-- The value of `e` changes only by empty results when the variables do. -/
def JunkMono (v : Nat → Nat) (M : Model.{u}) (I : Itp M) (Γ : Ctx) (e : Term) : Prop :=
  ∀ ρ ρ' : Nat → M.V, Sat I v Γ ρ → (∀ i, Junk (ρ' i) (ρ i)) → Junk (val I v e ρ') (val I v e ρ)

theorem Junk.cons {ρ ρ' : Nat → M.V} (h : ∀ i, Junk (ρ' i) (ρ i)) {x y : M.V} (hx : Junk y x) : ∀ i, Junk (push y ρ' i) (push x ρ i)
  | 0 => hx
  | i + 1 => h i

theorem JunkMono.app {f a A B : Term} (hf : JunkMono v M I Γ f) (ha : JunkMono v M I Γ a)
    (h : ∀ ρ, Sat I v Γ ρ → val I v f ρ ∈ val I v (.pi A B) ρ ∧ Ty (val I v A ρ) ∧ val I v a ρ ∈ val I v A ρ) : JunkMono v M I Γ (.app f a) := fun ρ ρ' hρ hj => by
  obtain ⟨h3, h4, h5⟩ := h ρ hρ
  simp only [val]
  by_cases e : ap (val I v f ρ') (val I v a ρ') = empty
  · rw [e]; exact .empty _
  have h6 := (hf ρ ρ' hρ hj).ap (val I v a ρ')
  rw [← (ha ρ ρ' hρ hj).eq_of_rel (h4.2.2 _ (ap_dom h3 (h6.ne e)) _ h5)]
  exact h6

theorem JunkMono.lam {A A₁ b : Term} (hA : JunkMono v M I Γ A₁) (h : ∀ ρ, Sat I v Γ ρ → Ty (val I v A ρ) ∧ val I v A ρ = val I v A₁ ρ)
    (hb : ∀ ρ ρ', Sat I v Γ ρ → (∀ i, Junk (ρ' i) (ρ i)) → ∀ x ∈ val I v A ρ, Junk (val I v b (push x ρ')) (val I v b (push x ρ)) ∧ Top (val I v b (push x ρ))) : JunkMono v M I Γ (.lam A₁ b) := fun ρ ρ' hρ hj => by
  obtain ⟨hT, he⟩ := h ρ hρ
  have h5 := hA ρ ρ' hρ hj
  simp only [val]
  by_cases e : val I v A₁ ρ' = empty
  · rw [e, Lam_empty .empty fun x hx => (not_mem_empty hx).elim]; exact .empty _
  rw [h5.eq_of_ty (he ▸ hT) e, ← he]
  have hb := hb ρ ρ' hρ hj
  exact .lam hT.1 (fun x hx => (hb x hx).1.top (hb x hx).2) (fun x hx => (hb x hx).2) fun x hx => (hb x hx).1

theorem JunkMono.pi {A A₁ B : Term} (hA : JunkMono v M I Γ A₁) (hB : JunkMono v M I (A :: Γ) B)
    (h : ∀ ρ, Sat I v Γ ρ → Ty (val I v A ρ) ∧ val I v A ρ = val I v A₁ ρ) : JunkMono v M I Γ (.pi A₁ B) := fun ρ ρ' hρ hj => by
  obtain ⟨hT, he⟩ := h ρ hρ
  simp only [val]
  by_cases e : Ty (val I v A₁ ρ') ∧ ∀ x ∈ val I v A₁ ρ', Ty (val I v B (push x ρ'))
  · have h1 := ((hA ρ ρ' hρ hj).eq_of_ty' e.1).trans he.symm
    rw [h1] at e ⊢
    rw [Pi_congr rfl fun x hx => (hB _ _ (hρ.cons hT hx) (Junk.cons hj (.refl x))).eq_of_ty' (e.2 x hx), he]
    exact .refl _
  · rw [Pi, ite_eq_right e]; exact .empty _
end

section
variable [Bd] {E : Env} {n m : Nat} {𝓘 : Itps.{u}} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v) (hK : Keys Bd.base E) (hE : Inj.ClosedEnv (bdS m E))
include h hv hK hE

/-- Both sides of an equation change only by empty results when the variables do. -/
theorem junk {Γ : Ctx} {e e' A : Term} (h' : J (bdS m E) n Γ e e' A) : Ev fun M => JunkMono v M (𝓘 M) Γ e ∧ JunkMono v M (𝓘 M) Γ e' := by
  have ok {Γ : Ctx} {e e' A : Term} (h' : J (bdS m E) n Γ e e' A) := sound h v hv hK h'
  have ty {Γ : Ctx} {A B : Term} {l : Level} (h' : J (bdS m E) n Γ A B (.sort l)) : Ev fun M => ∀ ρ, Sat (𝓘 M) v Γ ρ → Ty (val (𝓘 M) v A ρ) ∧ val (𝓘 M) v A ρ = val (𝓘 M) v B ρ :=
    ((sound_type h v hv hK h').and (ok h')).mono fun M hM ρ hρ => ⟨hM.1 ρ hρ, (hM.2 ρ hρ).2.2⟩
  have closed {Γ : Ctx} {t : Term} (ht : ∀ σ, t.subst σ = t) (M : Model.{u}) : JunkMono v M (𝓘 M) Γ t := fun ρ ρ' _ _ => by
    rw [← ht fun _ => .sort .zero, val_subst, val_subst]; exact .refl _
  have top {M : Model.{u}} {x A : M.V} (h : Ty A) (hx : x ∈ A) : Top x := .of_mem hx h.1
  induction h' with
  | var => exact .of_all fun M => ⟨fun _ _ _ hj => hj _, fun _ _ _ hj => hj _⟩
  | sort | const => exact .of_all fun M => ⟨fun _ _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩
  | app _ _ hf ha _ _ i1 i2 =>
    exact ((i1.and i2).and ((ok hf).and (ok ha))).mono fun M hM => ⟨hM.1.1.1.app hM.1.2.1 fun ρ hρ => ⟨(hM.2.1 ρ hρ).2.1, (hM.2.2 ρ hρ).1, (hM.2.2 ρ hρ).2.1⟩,
      hM.1.1.2.app hM.1.2.2 fun ρ hρ => ⟨(hM.2.1 ρ hρ).2.2 ▸ (hM.2.1 ρ hρ).2.1, (hM.2.2 ρ hρ).1, (hM.2.2 ρ hρ).2.2 ▸ (hM.2.2 ρ hρ).2.1⟩⟩
  | lam _ hA _ hb _ i1 _ i2 =>
    exact ((i1.and i2).and ((ty hA).and (ok hb))).mono fun M hM =>
      by
        have hs := fun ρ hρ x hx => (Sat.cons (x := x) hρ (hM.2.1 ρ hρ).1 hx)
        exact ⟨hM.1.1.1.lam (fun ρ hρ => ⟨(hM.2.1 ρ hρ).1, rfl⟩) fun ρ ρ' hρ hj x hx => ⟨hM.1.2.1 _ _ (hs ρ hρ x hx) (Junk.cons hj (.refl x)), top (hM.2.2 _ (hs ρ hρ x hx)).1 (hM.2.2 _ (hs ρ hρ x hx)).2.1⟩,
          hM.1.1.2.lam hM.2.1 fun ρ ρ' hρ hj x hx => ⟨hM.1.2.2 _ _ (hs ρ hρ x hx) (Junk.cons hj (.refl x)), top (hM.2.2 _ (hs ρ hρ x hx)).1 ((hM.2.2 _ (hs ρ hρ x hx)).2.2 ▸ (hM.2.2 _ (hs ρ hρ x hx)).2.1)⟩⟩
  | pi _ hA _ _ i1 i2 =>
    exact ((i1.and i2).and (ty hA)).mono fun M hM => ⟨hM.1.1.1.pi hM.1.2.1 fun ρ hρ => ⟨(hM.2 ρ hρ).1, rfl⟩, hM.1.1.2.pi hM.1.2.2 hM.2⟩
  | proj _ _ _ _ _ _ _ i | projP _ _ _ _ _ _ _ i => exact i.mono fun M hM => ⟨fun ρ ρ' hρ hj => (hM.1 ρ ρ' hρ hj).field, fun ρ ρ' hρ hj => (hM.2 ρ ρ' hρ hj).field⟩
  | symm _ _ _ i | symmS _ i => exact i.mono fun _ h => h.symm
  | trans _ _ i i' => exact (i.and i').mono fun _ h => ⟨h.1.1, h.2.2⟩
  | conv _ _ i | sortc _ _ _ i => exact i
  | beta hA _ hb ha i1 _ i2 i3 =>
    exact (((i1.and i2).and i3).and (((ty hA).and (ok hb)).and (ok ha))).mono fun M ⟨⟨⟨j1, j2⟩, j3⟩, ⟨h1, h2⟩, h3⟩ =>
      ⟨(j1.1.lam h1 fun ρ ρ' hρ hj x hx => have hs := hρ.cons (h1 ρ hρ).1 hx; ⟨j2.1 _ _ hs (Junk.cons hj (.refl x)), top (h2 _ hs).1 (h2 _ hs).2.1⟩).app j3.1 fun ρ hρ => ⟨Lam_mem_Pi (h1 ρ hρ).1 (fun x hx => (h2 _ (hρ.cons (h1 ρ hρ).1 hx)).1) fun x hx => (h2 _ (hρ.cons (h1 ρ hρ).1 hx)).2.1,
          (h3 ρ hρ).1, (h3 ρ hρ).2.1⟩,
        fun ρ ρ' hρ hj => by rw [val_inst, val_inst]; exact j2.1 _ _ (hρ.cons (h3 ρ hρ).1 (h3 ρ hρ).2.1) (Junk.cons hj (j3.1 ρ ρ' hρ hj))⟩
  | eta hA _ he i1 _ i2 =>
    exact ((i1.and i2).and ((ty hA).and (ok he))).mono fun M ⟨⟨j1, j2⟩, h1, h2⟩ =>
      ⟨j1.1.lam h1 fun ρ ρ' hρ hj x hx => by simp only [val, val_shift0]; exact ⟨(j2.1 ρ ρ' hρ hj).ap x, (Pi_trace (h2 ρ hρ).2.1).2.ap⟩, j2.1⟩
  | proofIrrel _ _ _ _ i i' => exact (i.and i').mono fun _ h => ⟨h.1.1, h.2.1⟩
  | zeta _ _ _ _ _ i => exact i.mono fun M hM => ⟨fun ρ ρ' hρ hj => by have := hM.1 ρ ρ' hρ hj; rw [val_inst, val_inst] at this; exact this, hM.1⟩
  | lit _ i => exact i.mono fun _ h => ⟨fun _ _ _ _ => .refl _, h.1⟩
  | eqn hq => exact .of_all fun M => ⟨closed (fun σ => (hE.eqn _ hq _ σ).1) M, closed (fun σ => (hE.eqn _ hq _ σ).2) M⟩
end

end OwnTheory
