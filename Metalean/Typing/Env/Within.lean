/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Injectivity/Fundamental.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/SetSemantics/Consistency.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Order.Eventually
public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Within

import Metalean.Typing.Map
import Metalean.Typing.Defs
import Metalean.Syntax.Inductive.Naturality
import Metalean.Typing.Inductive.Transport

public section

/-! A well-formed environment has every derivation within some `k`, and within every larger one. -/

namespace Metalean

open Filter

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {A : Nat → Prop} {ℓ n : Nat}

inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

open ClassicalEnv in
/-- `t` converts to the type of one of Lean's three axioms. -/
inductive StandardAxiom (E : Env ζ) (t : Expr ζ ℓ 0) : Prop
  | quotSound {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot} (us : Fin 1 → Level ℓ) {u} :
    (E.get ηeq).block = Eq.block → E[.nil] ⊢ t ≡ (quotSoundType ηeq ηquot ((E.get ηquot).quotLevel (.param 0))){us} : .sort u → StandardAxiom E t
  | propext {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)} (us : Fin 0 → Level ℓ) {u} :
    (E.get ηeq).block = Eq.block → (E.get ηiff).block = Iff.block →
    E[.nil] ⊢ t ≡ (propextType ηeq ηiff){us} : .sort u → StandardAxiom E t
  | choice {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))} (us : Fin 1 → Level ℓ) {u} :
    (E.get η).block = Nonempty.block r → E[.nil] ⊢ t ≡ (classicalChoiceType η){us} : .sort u → StandardAxiom E t

/-- Each axiom is standard or at a position in `A`. -/
inductive StandardEnv (A : Nat → Prop) : {ζ : Sigs} → Env ζ → Prop
  | nil : StandardEnv A .nil
  | other {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} :
    StandardEnv A E → ¬ IsAxiom entry → StandardEnv A (E.snoc entry)
  | assumed {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {t : Expr ζ ℓ 0} :
    StandardEnv A E → A ζ.length → StandardEnv A (E.snoc (.axiom t))
  | standard {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {t : Expr ζ ℓ 0} :
    StandardEnv A E → StandardAxiom E t → StandardEnv A (E.snoc (.axiom t))

section

variable (pre : E₁.Prefix E₂)
  (hG : ∀ {sig : Sig} (η : Head ζ₁ sig) ls, ∀ᶠ k in atTop, Good E₂ A k (η.map pre.sigs) ls)

include hG

private theorem eventually_eqHead (η : Head ζ₁ .init_quot) (l : Level 0) :
    ∀ᶠ k in atTop, Good E₂ A k (E₂.get (η.map pre.sigs)).eqHead fun _ => l := by
  rw [Env.get_map pre, Entry.eqHead_map]
  exact hG _ _

private theorem Defeq.eventually_closed {Γ : Ctx ζ₁ 0 0 n} {e₁ e₂ t : Expr ζ₁ 0 n} :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t → ∀ᶠ k in atTop,
      Within E₂ A k (Γ.map pre.sigs) (e₁.map pre.sigs) (e₂.map pre.sigs) (t.map pre.sigs) := by
  intro h
  have wk : ∀ {n}, (Subst.wk : Subst ζ₁ 0 n (n + 1)).map pre.sigs = Subst.wk := fun {_} => rfl
  induction h with
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
      ← Entry.constType_map, ← Entry.defValue_map, ← Entry.eqHead_map, ← Env.get_map pre, wk,
      -IndArgs.block_map, ← IndArgs.block_map (pre := pre), pre.quotLevel, pre.argsLevel, pre.fieldLevel,
      ← eventually_all,] at *
  | var _ ih => exact ih.mono fun _ => .var
  | symm _ ih => exact ih.mono fun _ => .symm
  | trans _ _ ih₁ ih₂ => filter_upwards [ih₁, ih₂] with k h₁ h₂ using .trans h₁ h₂
  | sortDF => exact (eventually_ge_atTop _).mono fun _ => .sortDF
  | constDF _ ih => filter_upwards [ih, hG _ _] with k h hη using .constDF h hη
  | @indDF _ _ _ a₁ a₂ _ _ _ hη hl _ _ ihp ihi =>
    filter_upwards [ihp, ihi, hG a₁.head a₁.levels] with k hp hi hg
      using .indDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) (congrArg (Head.map pre.sigs) hη) hl hp hi hg
  | @ctorDF _ _ _ a₁ _ _ _ _ _ hη hl _ _ _ _ ihp ihf iht ihres =>
    filter_upwards [ihp, ihf, iht, ihres, hG a₁.head a₁.levels] with k hp hf ht hres hg
      using .ctorDF (congrArg (Head.map pre.sigs) hη) hl hp hf ht hres hg
  | @projDF _ _ _ a₁ a₂ _ _ _ _ _ h hw hη hl _ _ _ ihp ihm iht =>
    filter_upwards [ihp, ihm, iht, hG a₁.head a₁.levels] with k hp hm ht hg
      using .projDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) h (pre.projAllowed hw)
        (congrArg (Head.map pre.sigs) hη) hl hp hm ht hg
  | @projCtor _ _ _ a _ _ _ _ h hw _ _ _ _ _ ihp ihf iht ihl ihr =>
    filter_upwards [ihp, ihf, iht, ihl, ihr, hG a.head a.levels] with k hp hf ht hl hr hg
      using .projCtor (a := a.map pre.sigs) h (pre.projAllowed hw) hp hf ht hl hr hg
  | @recrDF _ _ _ F₁ _ _ _ _ _ _ hη hl _ hu hr _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    filter_upwards [ihp, ihm, ihc, ihi, ihmaj, ihres, hG F₁.args.head F₁.args.levels]
      with k hp hm hc hi hmaj hres hg
    refine .recrDF (congrArg (Head.map pre.sigs) hη) hl hp hu (pre.allowed hr) hm hc (fun i => ?_) hmaj hres hg
    have h := hi i
    simp only [Eliminator.map_args, ← IndArgs.grp_map (pre := pre)] at h ⊢
    exact h
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    filter_upwards [iht, iht', ihf, iha, ihres] with k h₁ h₂ h₃ h₄ h₅ using .appDF h₁ h₂ h₃ h₄ h₅
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    filter_upwards [iht, iht₁', iht₂', ihe₁, ihe₂] with k h₁ h₂ h₃ h₄ h₅ using .lamDF h₁ h₂ h₃ h₄ h₅
  | forallEDF _ _ _ iht iht₁' iht₂' =>
    filter_upwards [iht, iht₁', iht₂'] with k h₁ h₂ h₃ using .forallEDF h₁ h₂ h₃
  | defeqDF _ _ iht ihe => filter_upwards [iht, ihe] with k h₁ h₂ using .defeqDF h₁ h₂
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    filter_upwards [iht, iht', ihe', ihe, ihres, ihinst] with k h₁ h₂ h₃ h₄ h₅ h₆ using .beta h₁ h₂ h₃ h₄ h₅ h₆
  | zeta _ _ _ _ iht ihv ihr ihinst =>
    filter_upwards [iht, ihv, ihr, ihinst] with k h₁ h₂ h₃ h₄ using .zeta h₁ h₂ h₃ h₄
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    filter_upwards [iht, iht', ihtwk, ihewk, ihe] with k h₁ h₂ h₃ h₄ h₅ using .eta h₁ h₂ h₃ h₄ h₅
  | @etaStruct _ _ _ a _ _ _ _ hs _ _ _ ihp ihmaj ihr =>
    filter_upwards [ihp, ihmaj, ihr, hG a.head a.levels] with k hp hm hr hg using .etaStruct hs hp hm hr hg
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    filter_upwards [ihp, ih₁, ih₂] with k h₁ h₂ h₃ using .proofIrrel h₁ h₂ h₃
  | @iota _ _ _ F _ _ _ _ hl _ _ _ _ _ _ _ ihp ihm ihc ihf iht ih₁ ih₂ =>
    filter_upwards [ihp, ihm, ihc, ihf, iht, ih₁, ih₂, hG F.args.head F.args.levels]
      with k hp hm hc hf ht h₁ h₂ hg using .iota (pre.large hl) hp hm hc hf ht h₁ h₂ hg
  | quotDF _ _ ihα ihr => filter_upwards [ihα, ihr] with k h₁ h₂ using .quotDF h₁ h₂
  | quotMkDF _ _ _ ihα ihr iha => filter_upwards [ihα, ihr, iha] with k h₁ h₂ h₃ using .quotMkDF h₁ h₂ h₃
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    filter_upwards [ihα, ihr, ihβ, ihf, ihh, iha, eventually_eqHead pre hG _ _] with k h₁ h₂ h₃ h₄ h₅ h₆ hg
      using .quotLiftDF h₁ h₂ h₃ h₄ h₅ h₆ hg
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    filter_upwards [ihα, ihr, ihβ, ihf, iha, ihres] with k h₁ h₂ h₃ h₄ h₅ h₆ using .quotIndDF h₁ h₂ h₃ h₄ h₅ h₆
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    filter_upwards [ihα, ihr, ihβ, ihf, ihh, iha, ih₁, ih₂, eventually_eqHead pre hG _ _] with k h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hg
      using .quotIota h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hg
  | delta _ _ iht ihv => filter_upwards [iht, ihv, hG _ _] with k h₁ h₂ hg using .delta h₁ h₂ hg

theorem Defeq.eventually_within {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n} (ls : Param ℓ → Level 0)
    (h : E₁[Γ] ⊢ e₁ ≡ e₂ : t) : ∀ᶠ k in atTop,
      Within E₂ A k (Γ.map pre.sigs){ls} (e₁.map pre.sigs){ls} (e₂.map pre.sigs){ls} (t.map pre.sigs){ls} := by
  simpa [← Ctx.map_instL, ← Expr.map_instL,] using (h.instLevel ls).eventually_closed pre hG

variable {ι : IndSig} {I : Inductive ζ₁ ι}

theorem InductiveWF.eventually_within (ls : Param ι.nlevels → Level 0) (h : InductiveWF E₁ I) :
    ∀ᶠ k in atTop, BlockIn E₂ k (Good E₂ A k) (I.map pre.sigs) ls := by
  filter_upwards [BlockWF.transport (J₂ := fun k {_} Γ a b t => Within E₂ A k Γ{ls} a{ls} b{ls} t{ls}) pre (fun h => h.eventually_within pre hG ls) h,
    eventually_all.mpr fun g => hG (I.inst g).head (I.inst g).levels{ls}] with k h₁ h₂ using ⟨h₁, h₂⟩

theorem StandardAxiom.eventually_within {t : Expr ζ₁ ℓ 0} (ls : Param ℓ → Level 0) (p : Nat)
    (h : StandardAxiom E₁ t) :
    ∀ᶠ k in atTop, EntryIn E₂ k (Good E₂ A k) A p (.axiom (t.map pre.sigs)) ls := by
  cases h with
  | @quotSound ηeq ηquot us _ heq ht =>
    filter_upwards [ht.eventually_within pre hG ls,
      hG ηeq fun _ => (E₂.get (ηquot.map pre.sigs)).quotLevel (us{ls} 0)] with k h hg
    refine .standard (.quotSound (ηquot := ηquot.map pre.sigs) us{ls}
      (by rw [Env.get_map pre, Entry.block_map, heq, Eq.block_map]) hg) (by simpa [pre.quotLevel] using h)
  | @propext ηeq ηiff us _ heq hiff ht =>
    filter_upwards [ht.eventually_within pre hG ls, hG ηeq fun _ => .one, hG ηiff us{ls}] with k h h₁ h₂
    refine .standard (.propext us{ls} (by rw [Env.get_map pre, Entry.block_map, heq, Eq.block_map])
      (by rw [Env.get_map pre, Entry.block_map, hiff, Iff.block_map]) h₁ h₂)
      (by simpa using h)
  | @choice r η us _ hb ht =>
    filter_upwards [ht.eventually_within pre hG ls, hG η us{ls}] with k h hg
    refine .standard (.choice us{ls} (by rw [Env.get_map pre, Entry.block_map, hb, Nonempty.block_map]) hg)
      (by simpa using h)

end

theorem EnvWF.eventually_good (hE : EnvWF E₁) (hA : StandardEnv A E₁) (pre : E₁.Prefix E) :
    ∀ {sig : Sig} (η : Head ζ₁ sig) ls, ∀ᶠ k in atTop, Good E A k (η.map pre.sigs) ls := by
  induction hE with
  | nil => exact fun η => nomatch η.valid
  | @snoc ζ sig E₁ entry hE he ih =>
    let p : E₁.Prefix E := (Env.Prefix.step .refl).trans pre
    have hA' : StandardEnv A E₁ ∧ (∀ {ℓ} {t : Expr ζ ℓ 0} (h : sig = .const .axiom ℓ), h ▸ entry = .axiom t →
        A ζ.length ∨ StandardAxiom E₁ t) := by
      generalize hs : E₁.snoc entry = E' at hA
      cases hA with
      | other hA hn =>
        obtain ⟨rfl, rfl⟩ := Env.snoc_inj hs
        exact ⟨hA, by rintro _ _ rfl rfl; exact (hn (.intro _)).elim⟩
      | assumed hA h =>
        obtain ⟨rfl, rfl⟩ := Env.snoc_inj hs
        exact ⟨hA, fun _ _ => .inl h⟩
      | standard hA h =>
        obtain ⟨rfl, rfl⟩ := Env.snoc_inj hs
        exact ⟨hA, by rintro _ _ ⟨⟩ ⟨⟩; exact .inr h⟩
    have hG : ∀ {sig : Sig} (η : Head ζ sig) ls, ∀ᶠ k in atTop, Good E A k (η.map p.sigs) ls := ih hA'.1 p
    intro s η ls
    cases η using Head.casesSnoc with
    | there η => exact hG η ls
    | here =>
      have hk : ∀ᶠ k in atTop, EntryIn E k (Good E A k) A ζ.length (entry.map p.sigs) ls := by
        cases he with
        | «axiom» =>
          rcases hA'.2 rfl rfl with h | h
          · exact .of_forall fun _ => .assumed h
          · exact h.eventually_within p hG ls _
        | «opaque» h => exact (h.eventually_within p hG ls).mono fun _ => .opaque _
        | «def» _ h => exact (h.eventually_within p hG ls).mono fun _ => .def
        | quot => exact .of_forall fun _ => .quot
        | «inductive» h => exact (h.eventually_within p hG ls).mono fun _ => .inductive
      have ⟨n, h⟩ := eventually_atTop.mp hk
      refine eventually_atTop.mpr ⟨n + 1, fun k hk => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h := h (k + n) (by omega)
      change EntryIn E (k + n) (Good E A (k + n)) A _ (E.get (Head.here.map pre.sigs)) ls
      rw [Env.get_map pre, Env.get_here, Entry.map_map]
      exact h

/-- Every derivation at closed levels is within some `k`. -/
theorem EnvWF.eventually_within (hE : EnvWF E) (hA : StandardEnv A E) {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : ∀ᶠ k in atTop, Within E A k Γ e₁ e₂ t := by
  simpa [show (Env.Prefix.refl : E.Prefix E).sigs = .refl from rfl] using! h.eventually_closed .refl (hE.eventually_good hA .refl)

end Metalean
