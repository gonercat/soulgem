module

public import Soulgem.Rules.Lev

/-! Functions of several arguments given by a telescope, and their application. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Name → List Level → D} {L : Literal → D} {v : Nat → Nat}

abbrev Bdy := (Nat → D) → (Nat → Term) → D

/-- The entries of a telescope are types. -/
def IsTel (E : Sig) (n : Nat) : Ctx → Tele → Prop
  | _, [] => True
  | Γ, A :: Δ => (∃ l, J E n Γ A A (.sort l)) ∧ IsTel E n (A :: Γ) Δ

variable (S I L v) in
/-- A value that depends on the values of the variables of `Γ` in the way terms do. -/
structure Body (Γ : Ctx) (f : Bdy) : Prop where
  eq : ∀ {ρ σ σ'}, EnvOK S I L v Γ ρ σ σ' → f ρ σ = f ρ σ'
  cont : ∀ {ρ : D → Nat → D} {σ}, (∀ i, Cont fun X => ρ X i) → Cont fun X => f (ρ X) σ
  coh : ∀ {ρ σ}, EnvOK S I L v Γ ρ σ σ → Coh (f ρ σ)

variable (S I L v) in
/-- The function of the variables of `Δ` with the value `f`. -/
def Lams : Tele → Bdy → Bdy
  | [], f => f
  | A :: Δ, f => fun ρ σ => Lam fun z d t => ∃ u, S.At (A.subst σ) d u ∧ Lams Δ f (push (R S.ops (val S I L v A ρ σ) z d) ρ) (push u σ) t

theorem val_lams {Δ : Tele} {t : Term} : val S I L v (lams Δ t) = Lams S I L v Δ (val S I L v t) := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => funext ρ σ; show val S I L v (.lam A (lams Δ t)) ρ σ = _; simp only [val, ih]; rfl

theorem Body.under_cont {Γ : Ctx} {A : Term} {f : Bdy} (hf : Body S I L v Γ f) {X₀ : D} {ρ : Nat → D} {σ : Nat → Term} (d : Lab) :
    Cont fun X s => ∃ u, S.At (A.subst σ) d u ∧ f (push (R S.ops X₀ X d) ρ) (push u σ) s :=
  cont_exists fun u => cont_and cont_const (hf.cont (push_cont (cont_R cont_const cont_id) fun _ => cont_const))

variable (hS : Closed E S)
include hS

theorem Body.rep {Γ : Ctx} {A : Term} {l : Level} {f : Bdy} (hf : Body S I L v (A :: Γ) f) (hA : J E n Γ A A (.sort l)) (iA : V S I L v Γ A A (.sort l))
    {ρ : Nat → D} {σ : Nat → Term} (h : EnvOK S I L v Γ ρ σ σ) {d : Lab} {u : Term} (hu : S.At (A.subst σ) d u) {x : D} (hc : Coh x) (hx : R S.ops (val S I L v A ρ σ) x d = x) :
    (fun s => ∃ u, S.At (A.subst σ) d u ∧ f (push x ρ) (push u σ) s) = f (push x ρ) (push u σ) :=
  rep_eq (f := fun u => f (push x ρ) (push u σ)) hu fun u' hu' hh => hf.eq (V.under hS hA iA h hu'.1 hu.1 hh hc (hu'.2 ▸ hx))

theorem Body.lam {Γ : Ctx} {A : Term} {l : Level} {f : Bdy} (hf : Body S I L v (A :: Γ) f) (hA : J E n Γ A A (.sort l)) (iA : V S I L v Γ A A (.sort l)) :
    Body S I L v Γ (Lams S I L v [A] f) where
  eq := fun h => by
    have eA := iA h
    simp only [Lams]
    refine Lam_congr fun z d hz => D.ext fun t => exists_congr fun u => ?_
    rw [← at_iff (A := A) (hS.sub hA h.1), ← eA.eq]
    refine and_congr_right fun hu => ?_
    rw [hf.eq (V.at hS hA iA h hu hz)]
  cont := fun hρ => by
    simp only [Lams]
    exact cont_Lam fun Y d => cont_exists fun u => cont_and cont_const (hf.cont (push_cont (cont_R (val_cont hρ) cont_const) hρ))
  coh := fun {ρ σ} h => by
    simp only [Lams]
    refine coh_Lam (fun h => (hf.under_cont _).mono h) fun z d hz => ?_
    by_cases hd : ∃ u, S.At (A.subst σ) d u
    · obtain ⟨u, hu⟩ := hd
      have hx := coh_R (O := S.ops) (c := d) (iA h).coh hz
      have := hf.rep hS hA iA h hu hx (R_idem (iA h).coh hz)
      rw [this]
      exact hf.coh (V.at hS hA iA h hu hz)
    · rw [no_rep hd]; exact coh_bot

variable (hI : IOK E S I L v) (hE : ClosedEnv E)
include hI hE

omit hI hE hS in
theorem rev_cons {A : Term} {Δ : Tele} {Γ : Ctx} : (A :: Δ).reverse ++ Γ = Δ.reverse ++ (A :: Γ) := by simp

theorem Body.val {Γ : Ctx} {t T : Term} (h : J E n Γ t t T) : Body S I L v Γ (val S I L v t) :=
  ⟨fun h1 => (sound hS hI hE h h1).eq, val_cont, fun h1 => (sound hS hI hE h h1).coh⟩

theorem Body.lams {Δ : Tele} {f : Bdy} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → Body S I L v (Δ.reverse ++ Γ) f → Body S I L v Γ (Lams S I L v Δ f) := by
  induction Δ with
  | nil => exact fun _ h => h
  | cons A Δ ih =>
    intro Γ ⟨⟨_, hA⟩, hΔ⟩ hf
    exact (ih hΔ (rev_cons ▸ hf)).lam hS hA (sound hS hI hE hA)

omit hI hE in
/-- An element of a function type, kept from a function, at an argument. -/
theorem app_R {Γ : Ctx} {A B g a : Term} {l l' : Level} {f : Bdy} {ρ : Nat → D} {σ : Nat → Term} {x : D} (hA : J E n Γ A A (.sort l)) (hB : J E n (A :: Γ) B B (.sort l'))
    (iA : V S I L v Γ A A (.sort l)) (iB : V S I L v (A :: Γ) B B (.sort l')) (iP : V S I L v Γ (.pi A B) (.pi A B) (.sort (.imax l l')))
    (h : EnvOK S I L v Γ ρ σ σ) (hf : Body S I L v (A :: Γ) f) (hg : S.Eq g g ((pi A B).subst σ)) (ha : S.Eq a a (A.subst σ)) (hx : Coh x) :
    let x' := R S.ops (val S I L v A ρ σ) x (S.cls (A.subst σ) a)
    (fun t => ∃ A₀, S.Eq a a A₀ ∧ app (R S.ops (val S I L v (.pi A B) ρ σ) (Lams S I L v [A] f ρ σ) (S.cls ((pi A B).subst σ) g)) x (S.cls A₀ a) t) =
      R S.ops (val S I L v B (push x' ρ) (push a σ)) (f (push x' ρ) (push a σ)) (S.cls (B.subst (push a σ)) (.app g a)) := by
  intro x'
  have hAc := (iA h).coh
  have hF := (hf.lam hS hA iA).coh h
  have hx' : Coh x' := coh_R hAc hx
  have hxx : R S.ops (val S I L v A ρ σ) x' (S.cls (A.subst σ) a) = x' := R_idem hAc hx
  rw [app_label hAc (R_idem (iP h).coh hF) ha]
  have h3 : app (R S.ops (val S I L v (.pi A B) ρ σ) (Lams S I L v [A] f ρ σ) (S.cls ((pi A B).subst σ) g)) x (S.cls (A.subst σ) a) = R S.ops
      (fun t => ∃ u, S.At (A.subst σ) (S.cls (A.subst σ) a) u ∧ val S I L v B (push (R S.ops (val S I L v A ρ σ) x' (S.cls (A.subst σ) a)) ρ) (push u σ) t)
      (app (Lams S I L v [A] f ρ σ) x' (S.cls (A.subst σ) a)) (S.ops.ap (S.Pair (A.subst σ) (B.subst (up σ))) (S.cls ((pi A B).subst σ) g) (S.cls (A.subst σ) a)) := by
    simp only [val]
    rw [R_piC cont_under hAc]
    exact app_Lam hx (cont_R ((cont_under _).comp (cont_R cont_const cont_id)) (cont_app cont_const (cont_R cont_const cont_id)))
  have h4 : app (Lams S I L v [A] f ρ σ) x' (S.cls (A.subst σ) a) = f (push x' ρ) (push a σ) := by
    simp only [Lams]
    refine Eq.trans (app_Lam hx' (hf.under_cont _)) ?_
    rw [hxx]
    exact hf.rep hS hA iA h ⟨ha, rfl⟩ hx' hxx
  rw [h3, h4, hxx, V.rep hS hA iA iB h ⟨ha, rfl⟩ hx' hxx]
  have h5 := Sys.ap_cls (hS.pair hA hA hB h.1) hg ha
  have h6 : (B.subst (up σ)).inst a = B.subst (push a σ) := by rw [Inj.inst_up]; exact subst_congr fun i => by cases i <;> rfl
  rw [h6] at h5
  exact congrArg _ h5

omit hI hE hS in
theorem app_R_bot {Γ : Ctx} {A B a : Term} {l : Level} {c : Lab} {F : D} {ρ : Nat → D} {σ : Nat → Term} {x : D}
    (iA : V S I L v Γ A A (.sort l)) (h : EnvOK S I L v Γ ρ σ σ) (ha : ¬ S.Eq a a (A.subst σ)) :
    (fun t => ∃ A₀, S.Eq a a A₀ ∧ app (R S.ops (val S I L v (.pi A B) ρ σ) F c) x (S.cls A₀ a) t) = bot := by
  refine D.ext fun t => ⟨fun ⟨A₀, h1, bs, h2, h3⟩ => ?_, False.elim⟩
  simp only [val] at h3
  rw [R_piC cont_under (iA h).coh] at h3
  have h4 := h3.2
  dsimp only at h4
  have h5 : ¬ ∃ u, S.At (A.subst σ) (S.cls A₀ a) u := fun ⟨u, hu⟩ => ha (have := Sys.At.of h1 hu; S.trans this (S.symm this))
  rw [no_rep h5, R_bot] at h4
  exact h4.elim

/-! ### Several arguments -/

omit hS hI hE

variable (S I L v) in
/-- The environment of the arguments `as` for `Δ`, each kept by the retraction onto its type. -/
def ret : Tele → (Nat → D) → (Nat → Term) → List (D × Term) → (Nat → D) × (Nat → Term)
  | A :: Δ, ρ, σ, (x, a) :: as => ret Δ (push (R S.ops (val S I L v A ρ σ) x (S.cls (A.subst σ) a)) ρ) (push a σ) as
  | _, ρ, σ, _ => (ρ, σ)

variable (S) in
/-- The closing terms of the arguments have the types of `Δ`. -/
def Good : Tele → (Nat → Term) → List (D × Term) → Prop
  | A :: Δ, σ, (_, a) :: as => S.Eq a a (A.subst σ) ∧ Good Δ (push a σ) as
  | _, _, _ => True

theorem IsTel.pis {Δ : Tele} {C C' : Term} {l : Level} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → J E n (Δ.reverse ++ Γ) C C' (.sort l) → ∃ l', J E n Γ (pis Δ C) (pis Δ C') (.sort l') := by
  induction Δ with
  | nil => exact fun _ h => ⟨_, h⟩
  | cons A Δ ih =>
    intro Γ ⟨⟨_, hA⟩, hΔ⟩ hC
    obtain ⟨_, h⟩ := ih hΔ (rev_cons ▸ hC)
    exact ⟨_, .pi hA hA h⟩

include hS hI hE

/-- Application of an element of an iterated function type that is kept from the function `f` of `Δ`. -/
theorem appD_R {Δ : Tele} {C : Term} {l : Level} {f : Bdy} : ∀ {Γ : Ctx} {ρ : Nat → D} {σ : Nat → Term} {g : Term} {as : List (D × Term)}, IsTel E n Γ Δ →
    J E n (Δ.reverse ++ Γ) C C (.sort l) → Body S I L v (Δ.reverse ++ Γ) f → EnvOK S I L v Γ ρ σ σ → S.Eq g g ((pis Δ C).subst σ) →
    as.length = Δ.length → (∀ a ∈ as, Coh a.1) →
    let F := R S.ops (val S I L v (pis Δ C) ρ σ) (Lams S I L v Δ f ρ σ) (S.cls ((pis Δ C).subst σ) g)
    let e := ret S I L v Δ ρ σ as
    (¬ Good S Δ σ as → appD S F as = bot) ∧
    (Good S Δ σ as → EnvOK S I L v (Δ.reverse ++ Γ) e.1 e.2 e.2 ∧ S.Eq (apps g (as.map (·.2))) (apps g (as.map (·.2))) (C.subst e.2) ∧
      appD S F as = R S.ops (val S I L v C e.1 e.2) (f e.1 e.2) (S.cls (C.subst e.2) (apps g (as.map (·.2))))) := by
  induction Δ with
  | nil =>
    intro Γ ρ σ g as _ hC hf h hg hl _
    cases as with
    | nil => exact ⟨fun h => (h trivial).elim, fun _ => ⟨h, hg, rfl⟩⟩
    | cons => cases hl
  | cons A Δ ih =>
    intro Γ ρ σ g as ⟨⟨_, hA⟩, hΔ⟩ hC hf h hg hl hc
    cases as with
    | nil => cases hl
    | cons a as =>
      obtain ⟨x, a⟩ := a
      rw [rev_cons] at hC hf ⊢
      obtain ⟨_, hB⟩ := hΔ.pis hC
      have iA := sound hS hI hE hA; have iB := sound hS hI hE hB
      have hx : Coh x := hc _ (.head _)
      by_cases ha : S.Eq a a (A.subst σ)
      · have h1 := app_R hS hA hB iA iB (sound hS hI hE (.pi hA hA hB)) h (Body.lams hS hI hE hΔ hf) hg ha hx
        have hx' := coh_R (O := S.ops) (c := S.cls (A.subst σ) a) (iA h).coh hx
        have h2 := V.under hS hA iA h ha ha ha hx' (R_idem (iA h).coh hx)
        have h6 : (Term.subst (up σ) (pis Δ C)).inst a = (pis Δ C).subst (push a σ) := by rw [Inj.inst_up]; exact subst_congr fun i => by cases i <;> rfl
        have h3 : S.Eq (.app g a) (.app g a) ((pis Δ C).subst (push a σ)) := h6 ▸ (S.app (A := A.subst σ) (B := (pis Δ C).subst (up σ)) hg ha).1
        have h4 := ih hΔ hC hf h2 h3 (Nat.succ.inj hl) fun b hb => hc b (.tail _ hb)
        refine ⟨fun hn => ?_, fun hg => ?_⟩
        · refine Eq.trans (congrArg (fun F => appD S F as) h1) (h4.1 fun hg => hn ⟨ha, hg⟩)
        · obtain ⟨h5, h7, h8⟩ := h4.2 hg.2
          exact ⟨h5, h7, (congrArg (fun F => appD S F as) h1).trans h8⟩
      · refine ⟨fun _ => ?_, fun hg => (ha hg.1).elim⟩
        exact (congrArg (fun F => appD S F as) (app_R_bot iA h ha)).trans appD_bot
end
end Inj
