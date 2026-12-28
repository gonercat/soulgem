module

public import Soulgem.Rules.Connect.FlagRun
public import Soulgem.Rules.TAdds

/-! Terms that differ in the spelling of levels and, at some places, by equality within a budget. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open LeanRules LeanRules.Term OwnTheory Laws Needs
open Inj (J Sig SubEq TyD)

variable {X X' : Sig} {n : Nat} {Con : TyD → Prop}

/-- Equal terms of some type. -/
def Eqv (X : Sig) (n : Nat) (Γ : Ctx) (t u : Term) : Prop := ∃ T, J X n Γ t u T

/-- `u` is `t` up to the spelling of levels and equality at subterms. The context is that of `t`. -/
inductive Near (X : Sig) (n : Nat) : Ctx → Term → Term → Prop
  | conv {Γ t u} : Eqv X n Γ t u → Near X n Γ t u
  | lev {Γ t u} : t.EqUpToLevels u → u.LScoped n → Near X n Γ t u
  | app {Γ f f' a a'} : Near X n Γ f f' → Near X n Γ a a' → Near X n Γ (.app f a) (.app f' a')
  | lam {Γ A A' b b'} : Near X n Γ A A' → Near X n (A :: Γ) b b' → Near X n Γ (.lam A b) (.lam A' b')
  | pi {Γ A A' b b'} : Near X n Γ A A' → Near X n (A :: Γ) b b' → Near X n Γ (.pi A b) (.pi A' b')

theorem Near.refl {Γ : Ctx} {t : Term} (h : t.LScoped n) : Near X n Γ t t := .lev LeanRules.Term.eqUp_refl h

section
variable (R : TE.Ready X Con)
include R

/-- An equation at a type of its left side. -/
theorem Eqv.at_ {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {t u T : Term} (h : Eqv X n Γ t u) (ht : J X n Γ t t T) : J X n Γ t u T :=
  have ⟨_, h⟩ := h; h.convT (h.uniq R hΓ ht)

theorem Eqv.symm {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {t u : Term} (h : Eqv X n Γ t u) : Eqv X n Γ u t :=
  have ⟨_, h⟩ := h; ⟨_, h.symm' (h.regular R.cl hΓ).1⟩

theorem Eqv.trans {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {t u v : Term} (h : Eqv X n Γ t u) (h' : Eqv X n Γ u v) : Eqv X n Γ t v :=
  have ⟨_, h⟩ := h; ⟨_, .trans h (h'.at_ R hΓ (h.regular R.cl hΓ).2.2)⟩

/-- Equal terms have the same types. -/
theorem Eqv.typed {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {t u T : Term} (h : Eqv X n Γ t u) (ht : J X n Γ t t T) : J X n Γ u u T :=
  ((h.at_ R hΓ ht).regular R.cl hΓ).2.2

/-- **A typed term equals every term near it.** -/
theorem Near.eq {Γ : Ctx} {t u : Term} (h : Near X n Γ t u) : Inj.CtxOK X n Γ → ∀ {T}, J X n Γ t t T → J X n Γ t u T := by
  induction h with
  | conv h => exact fun hΓ _ ht => h.at_ R hΓ ht
  | lev h h' => exact fun hΓ _ ht => (ht.gen R hΓ).levels R hΓ h (h')
  | app _ _ h1 h2 =>
    intro hΓ T ht
    obtain ⟨A, B, hf, ha⟩ := ht.app_inv R.cl hΓ
    exact Eqv.at_ R hΓ ⟨_, (h1 hΓ hf).ap R.cl hΓ (h2 hΓ ha)⟩ ht
  | lam _ _ h1 h2 =>
    intro hΓ T ht
    cases ht.gen R hΓ with
    | lam _ hA hC hb _ e => exact (J.lam hA (h1 hΓ hA) hC (h2 ⟨⟨_, hA⟩, hΓ⟩ hb)).convT e
  | pi _ _ h1 h2 =>
    intro hΓ T ht
    obtain ⟨l, l', hA, hb⟩ := ht.pi_inv R.cl hΓ
    exact Eqv.at_ R hΓ ⟨_, .pi hA (h1 hΓ hA) (h2 ⟨⟨_, hA⟩, hΓ⟩ hb)⟩ ht
end

theorem near_pis {t t' : Term} : ∀ {Δ Δ' : Tele} {Γ : Ctx}, Δ.length = Δ'.length → (∀ (i : Nat) A A', Δ[i]? = some A → Δ'[i]? = some A' → Near X n ((Δ.take i).reverse ++ Γ) A A') →
    Near X n (Δ.reverse ++ Γ) t t' → Near X n Γ (pis Δ t) (pis Δ' t')
  | [], [], _, _, _, h => h
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | A :: Δ, A' :: Δ', Γ, h, h1, h2 => .pi (h1 0 A A' rfl rfl) (near_pis (Δ := Δ) (Δ' := Δ') (Nat.succ.inj h) (fun i B B' hB hB' => by simpa using h1 (i + 1) B B' hB hB') (by simpa using h2))

theorem near_lams {t t' : Term} : ∀ {Δ Δ' : Tele} {Γ : Ctx}, Δ.length = Δ'.length → (∀ (i : Nat) A A', Δ[i]? = some A → Δ'[i]? = some A' → Near X n ((Δ.take i).reverse ++ Γ) A A') →
    Near X n (Δ.reverse ++ Γ) t t' → Near X n Γ (lams Δ t) (lams Δ' t')
  | [], [], _, _, _, h => h
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | A :: Δ, A' :: Δ', Γ, h, h1, h2 => .lam (h1 0 A A' rfl rfl) (near_lams (Δ := Δ) (Δ' := Δ') (Nat.succ.inj h) (fun i B B' hB hB' => by simpa using h1 (i + 1) B B' hB hB') (by simpa using h2))

theorem near_apps {Γ : Ctx} : ∀ {as as' : List Term} {f f' : Term}, Near X n Γ f f' → Pts (Near X n Γ) as as' → Near X n Γ (apps f as) (apps f' as')
  | [], [], _, _, h, _ => h
  | [], _ :: _, _, _, _, h => by cases h.1
  | _ :: _, [], _, _, _, h => by cases h.1
  | _ :: as, _ :: as', _, _, h, h1 => near_apps (as := as) (as' := as') (.app h (h1.2 0 _ _ rfl rfl)) h1.tail

/-! ### Terms below more binders -/

theorem ren_insert {Δ : Tele} {Ξ Γ : Ctx} : Inj.Ren ((Tele.shift Δ Ξ.length 0).reverse ++ (Ξ ++ Γ)) (Δ.reverse ++ Γ)
    fun i => if i < Δ.length then Term.var i else Term.var (i + Ξ.length) := by
  intro i A hA
  by_cases hi : i < Δ.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse hi] at hA
    refine ⟨i, A.shift Ξ.length (Δ.length - 1 - i), by simp only [hi, ite_true], ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa [Tele.shift] using hi), List.getElem?_reverse (by simpa [Tele.shift] using hi)]
      simp [Tele.shift, hA]
    · rw [shift_eq_subst, shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]
      refine subst_congr fun v => ?_
      simp only [Nat.not_lt_zero, ite_false, Term.subst]
      by_cases hv : v < Δ.length - 1 - i
      · simp only [hv, show v + (i + 1) < Δ.length by omega, ite_true, Term.subst]
      · simp only [hv, show ¬ v + (i + 1) < Δ.length by omega, ite_false, Term.subst]; congr 1; omega
  · rw [List.getElem?_append_right (by simpa using hi), List.length_reverse] at hA
    refine ⟨i + Ξ.length, A, by simp only [hi, ite_false], ?_, ?_⟩
    · rw [List.getElem?_append_right (by simp [Tele.shift]; omega), List.getElem?_append_right (by simp [Tele.shift]; omega)]
      simp only [Tele.shift, List.length_reverse, List.length_mapIdx]
      rw [← hA]; congr 1; omega
    · rw [shift_eq_subst, shift_eq_subst, subst_subst]
      refine subst_congr fun v => ?_
      simp only [Nat.not_lt_zero, ite_false, Term.subst, show ¬ v + (i + 1) < Δ.length by omega]; congr 1; omega

theorem Eqv.insert (K : Inj.ClosedEnv X) {Δ : Tele} {Ξ Γ : Ctx} {t u : Term} (h : Eqv X n (Δ.reverse ++ Γ) t u) :
    Eqv X n ((Tele.shift Δ Ξ.length 0).reverse ++ (Ξ ++ Γ)) (t.shift Ξ.length Δ.length) (u.shift Ξ.length Δ.length) := by
  obtain ⟨_, h⟩ := h
  rw [LeanRules.Term.shift_eq_subst, LeanRules.Term.shift_eq_subst]
  exact ⟨_, h.ren K ren_insert⟩

end Soulgem.Conn
