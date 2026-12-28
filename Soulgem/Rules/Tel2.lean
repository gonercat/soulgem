module

public import Soulgem.Rules.Ext

/-! Pairwise equal telescopes, and joint continuity in the values of constants and variables. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat}

/-- Telescopes with equal entries. -/
def TelEq (E : Sig) (n : Nat) : Ctx → Tele → Tele → Prop
  | _, [], [] => True
  | Γ, A :: Δ, A' :: Δ' => (∃ l, J E n Γ A A (.sort l) ∧ J E n Γ A A' (.sort l)) ∧ TelEq E n (A :: Γ) Δ Δ'
  | _, _, _ => False

theorem TelEq.tel : ∀ {Δ Δ' : Tele} {Γ : Ctx}, TelEq E n Γ Δ Δ' → IsTel E n Γ Δ
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, _, ⟨⟨l, h, _⟩, h'⟩ => ⟨⟨l, h⟩, h'.tel⟩

theorem TelEq.take : ∀ {Δ Δ' : Tele} {Γ : Ctx} (i : Nat), TelEq E n Γ Δ Δ' → TelEq E n Γ (Δ.take i) (Δ'.take i)
  | [], [], _, i, _ => by simp [TelEq]
  | _ :: _, _ :: _, _, 0, _ => trivial
  | _ :: _, _ :: _, _, i + 1, ⟨h, h'⟩ => ⟨h, h'.take i⟩

theorem IsTel.get : ∀ {Δ : Tele} {Γ : Ctx} {i : Nat} {A : Term}, IsTel E n Γ Δ → Δ[i]? = some A → ∃ l, J E n ((Δ.take i).reverse ++ Γ) A A (.sort l)
  | _ :: _, _, 0, _, ⟨h, _⟩, rfl => h
  | B :: Δ, Γ, i + 1, _, ⟨_, h'⟩, hA => by
    have := h'.get (i := i) hA
    rwa [List.take_succ_cons, rev_cons]

theorem IsTel.append {Δ Δ' : Tele} : ∀ {Γ : Ctx}, IsTel E n Γ (Δ ++ Δ') ↔ IsTel E n Γ Δ ∧ IsTel E n (Δ.reverse ++ Γ) Δ' := by
  induction Δ with
  | nil => exact fun {Γ} => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons A Δ ih => intro Γ; rw [rev_cons]; exact (and_congr_right fun _ => ih).trans and_assoc.symm

theorem IsTel.mono {E' : Sig} (hE : E.Le E') : ∀ {Δ : Tele} {Γ : Ctx}, IsTel E n Γ Δ → IsTel E' n Γ Δ
  | [], _, _ => trivial
  | _ :: _, _, ⟨⟨l, h⟩, h'⟩ => ⟨⟨l, h.mono hE⟩, h'.mono hE⟩

/-! ### Levels in a telescope -/

abbrev Tele.instL (Δ : Tele) (ls : List Level) : Tele := Δ.map (·.instL ls)

theorem pis_instL {Δ : Tele} {C : Term} {ls : List Level} : (pis Δ C).instL ls = pis (Tele.instL Δ ls) (C.instL ls) := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => show Term.pi _ (Term.instL ls (pis Δ C)) = _; rw [ih]; rfl

theorem lams_instL {Δ : Tele} {C : Term} {ls : List Level} : (lams Δ C).instL ls = lams (Tele.instL Δ ls) (C.instL ls) := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => show Term.lam _ (Term.instL ls (lams Δ C)) = _; rw [ih]; rfl

/-- A context at two lists of levels, with its variables. -/
structure LvCtx (E : Sig) (n : Nat) (Θ Γ : Ctx) (ls ls' : List Level) : Prop where
  ctx : CtxOK E n Θ
  var : LvlCtx E n Θ Γ ls ls'

section
variable {m : Nat} (hE : ClosedEnv E) (hL : EnvLev E) {ls ls' : List Level} (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) (hs' : ∀ l ∈ ls', l.Scoped n) (hq : LevelsEquiv ls ls')
  {k : Nat} (hf : Fits k E.M ls)
include hE hL hl hs hs' hq hf

theorem LvCtx.up {Θ Γ : Ctx} (h : LvCtx E n Θ Γ ls ls') {A : Term} {l : Level} (hA : J (E.at k) m Γ A A (.sort l)) : LvCtx E n (A.instL ls :: Θ) (A :: Γ) ls ls' :=
  have h1 := hA.instL hE hL hl hs hs .rfl hf h.ctx fun i A hA => ⟨(h.var i A hA).1, (h.var i A hA).1⟩
  ⟨⟨⟨_, h1⟩, h.ctx⟩, h.var.up hE h1 (hA.instL hE hL hl hs hs' hq hf h.ctx h.var)⟩

theorem IsTel.instL {Δ : Tele} : ∀ {Θ Γ : Ctx}, IsTel (E.at k) m Γ Δ → LvCtx E n Θ Γ ls ls' → TelEq E n Θ (Tele.instL Δ ls) (Tele.instL Δ ls') ∧
    LvCtx E n ((Tele.instL Δ ls).reverse ++ Θ) (Δ.reverse ++ Γ) ls ls' := by
  induction Δ with
  | nil => exact fun _ h => ⟨trivial, h⟩
  | cons A Δ ih =>
    intro Θ Γ ⟨⟨_, hA⟩, hΔ⟩ h
    have h1 := ih hΔ (h.up hE hL hl hs hs' hq hf hA)
    refine ⟨⟨⟨_, hA.instL hE hL hl hs hs .rfl hf h.ctx fun i A hA => ⟨(h.var i A hA).1, (h.var i A hA).1⟩, hA.instL hE hL hl hs hs' hq hf h.ctx h.var⟩, h1.1⟩, ?_⟩
    rw [rev_cons]; simp only [Tele.instL, List.map_cons] at h1 ⊢; rw [rev_cons]; exact h1.2
end

theorem LvCtx.nil {ls ls' : List Level} : LvCtx E n [] [] ls ls' := ⟨trivial, nofun⟩

/-! ### Closing terms for a telescope -/

variable (S) in
/-- Equal closing terms of the types of `Δ`. -/
def Good2 : Tele → (Nat → Term) → (Nat → Term) → List Term → List Term → Prop
  | A :: Δ, σ, σ', a :: as, b :: bs => S.Eq a b (A.subst σ) ∧ Good2 Δ (push a σ) (push b σ') as bs
  | [], _, _, [], [] => True
  | _, _, _, _, _ => False

variable (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E)
include hS hI hE

theorem ret_ok2 {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx} {ρ : Nat → D} {σ σ' : Nat → Term} {xs : List D} {as bs : List Term}, TelEq E n Γ Δ Δ' → EnvOK S I L v Γ ρ σ σ' →
    xs.length = Δ.length → (∀ x ∈ xs, Coh x) → Good2 S Δ σ σ' as bs →
    let e := ret S I L v Δ ρ σ (xs.zip as)
    let e' := ret S I L v Δ' ρ σ' (xs.zip bs)
    e.1 = e'.1 ∧ EnvOK S I L v (Δ.reverse ++ Γ) e.1 e.2 e'.2 := by
  induction Δ with
  | nil =>
    intro Δ' Γ ρ σ σ' xs as bs h h1 h2 _ h4
    cases Δ' with
    | cons => exact h.elim
    | nil => cases xs with
      | nil => exact ⟨rfl, h1⟩
      | cons => cases h2
  | cons A Δ ih =>
    intro Δ' Γ ρ σ σ' xs as bs h h1 h2 h3 h4
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' =>
    cases xs with
    | nil => cases h2
    | cons x xs =>
    cases as with
    | nil => exact h4.elim
    | cons a as =>
    cases bs with
    | nil => exact h4.elim
    | cons b bs =>
      obtain ⟨⟨l, hA, hAA⟩, hΔ⟩ := h
      obtain ⟨hab, h4⟩ := h4
      have iA := sound hS hI hE hA h1; have iAA := sound hS hI hE hAA h1
      have hx := h3 x (.head _)
      have ha := S.trans hab (S.symm hab); have hb := S.trans (S.symm hab) hab
      have e1 : R S.ops (val S I L v A ρ σ) x (S.cls (A.subst σ) a) = R S.ops (val S I L v A' ρ σ') x (S.cls (A'.subst σ') b) := by
        rw [iAA.eq, Sys.cls_eq hab, Sys.cls_conv (hS.sub hAA h1.1)]
      have h5 := V.under hS hA (sound hS hI hE hA) h1 ha hb hab (coh_R (c := S.cls (A.subst σ) a) iA.coh hx) (R_idem iA.coh hx)
      have := ih hΔ h5 (Nat.succ.inj h2) (fun y hy => h3 y (.tail _ hy)) h4
      simp only [List.zip_cons_cons, ret]
      rw [← e1, rev_cons]; exact this

/-- Functions of equal telescopes. -/
theorem Lams_eq {Δ : Tele} {f f' : Bdy} : ∀ {Δ' : Tele} {Γ : Ctx} {ρ : Nat → D} {σ σ' : Nat → Term}, TelEq E n Γ Δ Δ' → EnvOK S I L v Γ ρ σ σ' →
    (∀ {ρ σ σ'}, EnvOK S I L v (Δ.reverse ++ Γ) ρ σ σ' → f ρ σ = f' ρ σ') → Lams S I L v Δ f ρ σ = Lams S I L v Δ' f' ρ σ' := by
  induction Δ with
  | nil =>
    intro Δ' Γ ρ σ σ' h h1 hf
    cases Δ' with
    | nil => exact hf h1
    | cons => exact h.elim
  | cons A Δ ih =>
    intro Δ' Γ ρ σ σ' h h1 hf
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' =>
      obtain ⟨⟨l, hA, hAA⟩, hΔ⟩ := h
      have iAA := sound hS hI hE hAA h1
      simp only [Lams]
      refine Lam_congr fun z d hz => D.ext fun t => exists_congr fun u => ?_
      rw [← at_iff (A := A) (hS.sub hAA h1.1), ← iAA.eq]
      refine and_congr_right fun hu => ?_
      rw [ih hΔ (V.at hS hA (sound hS hI hE hA) h1 hu hz) (by rw [← rev_cons]; exact hf)]
end

/-! ### Joint continuity -/

section
variable {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

/-- `f` is finitary in the values of constants and variables. -/
def ContB (f : Itp → Bdy) : Prop := ∀ ⦃J : D → Itp⦄ ⦃ρ : D → Nat → D⦄ ⦃σ : Nat → Term⦄, (∀ c ls, Cont fun X => J X c ls) → (∀ i, Cont fun X => ρ X i) → Cont fun X => f (J X) (ρ X) σ

theorem contB_val {t : Term} : ContB fun J => val S J (litV S J v) v t := fun _ _ _ hJ hρ => val_cont_all hJ (cont_litV hJ) hρ

theorem ContB.lams {Δ : Tele} {f : Itp → Bdy} (hf : ContB f) : ContB fun J => Lams S J (litV S J v) v Δ (f J) := by
  induction Δ with
  | nil => exact hf
  | cons A Δ ih =>
    intro J ρ σ hJ hρ
    simp only [Lams]
    exact cont_Lam fun Y d => cont_exists fun u => cont_and cont_const (ih hJ (push_cont (cont_R (contB_val hJ hρ) cont_const) hρ))

theorem ContB.itp {f : Itp → Bdy} (hf : ContB f) {ρ : Nat → D} {σ : Nat → Term} : ContI fun J => f J ρ σ := fun _ hJ => hf hJ fun _ => cont_const

theorem ContB.env {f : Itp → Bdy} (hf : ContB f) {J : Itp} {ρ : D → Nat → D} {σ : Nat → Term} (hρ : ∀ i, Cont fun X => ρ X i) : Cont fun X => f J (ρ X) σ :=
  hf (J := fun _ => J) (fun _ _ => cont_const) hρ

theorem ret_cont {Δ : Tele} {as : List Term} : ∀ {J : D → Itp} {ρ : D → Nat → D} {σ : Nat → Term} {xs : D → List D} {k : Nat},
    (∀ c ls, Cont fun X => J X c ls) → (∀ i, Cont fun X => ρ X i) → (∀ X, (xs X).length = k) → (∀ i : Nat, Cont fun X => ((xs X)[i]?).getD (bot : D)) →
    (∀ i, Cont fun X => (ret S (J X) (litV S (J X) v) v Δ (ρ X) σ ((xs X).zip as)).1 i) ∧
      ∃ σ', ∀ X, (ret S (J X) (litV S (J X) v) v Δ (ρ X) σ ((xs X).zip as)).2 = σ' := by
  induction Δ generalizing as with
  | nil => exact fun _ hρ _ _ => ⟨hρ, _, fun _ => rfl⟩
  | cons A Δ ih =>
    intro J ρ σ xs k hJ hρ hk hx
    cases as with
    | nil => simp only [List.zip_nil_right, ret]; exact ⟨hρ, _, fun _ => rfl⟩
    | cons a as =>
      cases k with
      | zero =>
        have (X : D) : xs X = [] := List.eq_nil_of_length_eq_zero (hk X)
        simp only [this, List.zip_nil_left, ret]; exact ⟨hρ, _, fun _ => rfl⟩
      | succ k =>
        have h1 (X : D) : xs X = ((xs X)[0]?).getD bot :: (xs X).tail := by
          have := hk X; cases h : xs X with
          | nil => rw [h] at this; cases this
          | cons => rfl
        have h2 := ih (as := as) (J := J) (ρ := fun X => push (R S.ops (val S (J X) (litV S (J X) v) v A (ρ X) σ) (((xs X)[0]?).getD bot) (S.cls (A.subst σ) a)) (ρ X))
          (σ := push a σ) (xs := fun X => (xs X).tail) (k := k) hJ (push_cont (cont_R (contB_val hJ hρ) (hx 0)) hρ) (fun X => by simp [hk X]) fun i => by
            simp only [List.getElem?_tail]; exact hx (i + 1)
        have h3 (X : D) : ret S (J X) (litV S (J X) v) v (A :: Δ) (ρ X) σ ((xs X).zip (a :: as)) =
            ret S (J X) (litV S (J X) v) v Δ (push (R S.ops (val S (J X) (litV S (J X) v) v A (ρ X) σ) (((xs X)[0]?).getD bot) (S.cls (A.subst σ) a)) (ρ X)) (push a σ) ((xs X).tail.zip as) := by
          conv => lhs; rw [h1 X, List.zip_cons_cons, ret]
        simp only [h3]; exact h2
end
end Inj
