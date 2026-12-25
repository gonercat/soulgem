/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Injectivity/Applications.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Elimination.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Injectivity.Recursion

import Metalean.Syntax.Inductive.Naturality

@[expose] public section

/-! Recursors: equal eliminators have related approximations, by induction on the approximation of the evaluator.
The induction hypotheses of a constructor are recursors at the approximation before. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {r : Evaluation ζ ℓ n} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

/-! ### Applications -/

theorem eval_apps_le (hr : r ≤ evalStep E Δ r) (f : Expr ζ ℓ m) (xs : Subst ζ ℓ k m) :
    r _ (f.apps xs) σ ρ ≤ apps (r _ f σ ρ) (xs.comp σ) (fun i => r _ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih =>
    rw [Expr.apps_last, apps_last]
    refine le_trans (hr _ _ σ ρ) ?_
    have hm : ωScottContinuous (fun z =>
        app z ((xs (Fin.last k)).subst σ) (r _ (xs (Fin.last k)) σ ρ)) := by scott
    exact hm.monotone (ih (Fin.init xs))

theorem Approximates.apps (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {Ξ : Ctx ζ ℓ m (m + k)} {Φ : Ctx ζ ℓ (m + k) (m + k + p)}
    {a₁ a₂ : Expr ζ ℓ m} {B : Expr ζ ℓ (m + k + p)}
    {xs₁ xs₂ : Subst ζ ℓ k m} {ys₁ ys₂ : Subst ζ ℓ p m}
    (hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok)
    (ha : Judgment E Δ Γ a₁ a₂ ((Ξ ++ Φ).pi B))
    (hs : E[Γ] ⊢ Fin.append (Fin.append Subst.id xs₁) ys₁ ≡
      Fin.append (Fin.append Subst.id xs₂) ys₂ ⊣ Γ ++ (Ξ ++ Φ))
    (hx : ∀ i, Approximates E Δ r Γ (xs₁ i) (xs₂ i))
    (hy : ∀ i, Approximates E Δ r Γ (ys₁ i) (ys₂ i)) :
    Approximates E Δ r Γ ((a₁.apps xs₁).apps ys₁) ((a₂.apps xs₂).apps ys₂) := by
  constructor
  intro j ψ σ ρ τ zs w
  have happ {q : Nat} {ts : Subst ζ ℓ q n} {d₁ d₂ : V ζ ℓ n} {vs₁ vs₂ : Val ζ ℓ n q}
      (hd : d₁ ≤ d₂) (hv : vs₁ ≤ vs₂) :
      Metalean.apps d₁ ts vs₁ ≤ Metalean.apps d₂ ts vs₂ := by
    have h₁ : ωScottContinuous fun d => Metalean.apps d ts := by scott
    have h₂ : ωScottContinuous (Metalean.apps d₂ ts) := by scott
    exact le_trans (h₁.monotone hd vs₁) (h₂.monotone hv)
  have hbound {a b : Expr ζ ℓ m} {xs us : Subst ζ ℓ k m} {ys vs : Subst ζ ℓ p m}
      (hb : Judgment E Δ Γ b b ((Ξ ++ Φ).pi B))
      (hsub : E[Δ] ⊢ Fin.append (Fin.append τ (us.comp τ)) (vs.comp τ) ≡
        Fin.append (Fin.append (ψ.comp σ) (xs.comp (ψ.comp σ))) (ys.comp (ψ.comp σ))
          ⊣ Γ ++ (Ξ ++ Φ))
      (ha : r j (a.subst ψ) σ ρ ≤ eval E Δ b τ zs)
      (hx : ∀ i, r j ((xs i).subst ψ) σ ρ ≤ eval E Δ (us i) τ zs)
      (hy : ∀ i, r j ((ys i).subst ψ) σ ρ ≤ eval E Δ (vs i) τ zs) :
      r j (((a.apps xs).apps ys).subst ψ) σ ρ ≤ eval E Δ ((b.apps us).apps vs) τ zs := by
    let ts := xs.comp (ψ.comp σ)
    let ss := ys.comp (ψ.comp σ)
    have hs₁ := (Spine.nil (σ := τ) (z := eval E Δ b τ zs) (ψ.comp σ)).append
      Ξ (us.comp τ) ts (fun i => eval E Δ (us i) τ zs)
    rw [Tele.nil_append] at hs₁
    have hs₂ := hs₁.append Φ (vs.comp τ) ss (fun i => eval E Δ (vs i) τ zs)
    have hnames := (hs₂.agree hw hsub (hb.fixed w.right)).1
    have hl₁ := eval_apps_le (σ := σ) (ρ := ρ) hr (a.subst ψ) (xs.comp ψ)
    have hl₂ := eval_apps_le (σ := σ) (ρ := ρ) hr ((a.subst ψ).apps (xs.comp ψ)) (ys.comp ψ)
    rw [Subst.comp_assoc] at hl₁ hl₂
    rw [Expr.subst_apps, Expr.subst_apps, eval_apps, eval_apps, hnames]
    exact le_trans hl₂ (happ (le_trans hl₁ (happ ha hx)) hy)
  have ⟨ha₁, ha₂⟩ := (ha.approximates he).le ψ σ ρ w
  exact ⟨hbound ha.right (by simpa using (SubstEq.comp w.left.source hs w.eq).symm hw)
      ha₁ (fun i => ((hx i).le ψ σ ρ w).1) (fun i => ((hy i).le ψ σ ρ w).1),
    hbound ha.left (by simpa using SubstEq.comp w.left.source hs w.symm.eq)
      ha₂ (fun i => ((hx i).le ψ σ ρ w).2) (fun i => ((hy i).le ψ σ ρ w).2)⟩

/-! ### Lists as families -/

theorem Expr.appList_ofFn (f : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ m) : f.appList (List.ofFn xs) = f.apps xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ_last, Expr.apps_last, ← ih]
    exact List.foldl_append

theorem Expr.arrows_ofFn (ts : Subst ζ ℓ k m) (B : Expr ζ ℓ m) :
    Expr.arrows (List.ofFn ts) B = (Ctx.ofTypes ts).pi (B.wkN k) := by
  induction k generalizing B with
  | zero => simp [Expr.arrows, Ctx.ofTypes, Ctx.pi, Expr.wkN]
  | succ k ih =>
    rw [List.ofFn_succ_last]
    refine (List.foldr_append ..).trans ((ih fun i => ts i.castSucc) _ |>.trans ?_)
    have e : (Expr.forallE (ts (Fin.last k)) B.wk).wkN k =
        .forallE ((ts (Fin.last k)).wkN k) (B.wkN (k + 1)) := by
      simp only [Expr.wkN_eq_subst, Expr.subst, ← Expr.subst_wk, Expr.subst_subst]
      congr 2
      funext v
      simp [Subst.comp]
      rfl
    change Ctx.pi ((Expr.forallE (ts (Fin.last k)) B.wk).wkN k) _ = _
    rw [e]
    rfl

/-- Three lists related entry by entry. -/
inductive ListRel (P : Expr ζ ℓ m → Expr ζ ℓ m → Expr ζ ℓ m → Prop) :
    List (Expr ζ ℓ m) → List (Expr ζ ℓ m) → List (Expr ζ ℓ m) → Prop
  | nil : ListRel P [] [] []
  | cons {A e₁ e₂ As es₁ es₂} : P A e₁ e₂ → ListRel P As es₁ es₂ → ListRel P (A :: As) (e₁ :: es₁) (e₂ :: es₂)

theorem ListRel.family {P : Expr ζ ℓ m → Expr ζ ℓ m → Expr ζ ℓ m → Prop} {As es₁ es₂}
    (h : ListRel P As es₁ es₂) : ∀ {k} {ts : Subst ζ ℓ k m}, As = List.ofFn ts →
      ∃ ys₁ ys₂ : Subst ζ ℓ k m, es₁ = List.ofFn ys₁ ∧ es₂ = List.ofFn ys₂ ∧ ∀ i, P (ts i) (ys₁ i) (ys₂ i) := by
  induction h with
  | nil =>
    intro k ts e
    obtain rfl := List.ofFn_eq_nil_iff.mp e.symm
    exact ⟨Fin.elim0, Fin.elim0, by simp, by simp, fun i => i.elim0⟩
  | @cons A e₁ e₂ As es₁ es₂ h _ ih =>
    intro k ts e
    cases k with
    | zero => simp at e
    | succ k =>
      rw [List.ofFn_succ, List.cons.injEq] at e
      have ⟨ys₁, ys₂, h₁, h₂, h₃⟩ := ih e.2
      refine ⟨Fin.vecCons e₁ ys₁, Fin.vecCons e₂ ys₂, by simp [h₁], by simp [h₂], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa [← e.1] using h
      | succ i => simpa using h₃ i

/-! ### Eliminators -/

/-- Two eliminators whose parts agree in the model. -/
structure EliminatorJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m) (F₁ F₂ : Eliminator ζ ℓ m ι) :
    Prop where
  args : IndArgsJudgment E Δ Γ F₁.args F₂.args
  level : F₁.level = F₂.level
  allowed : (F₁.args.block E).RecAllowed F₁.level
  motives : ∀ k, Judgment E Δ Γ (F₁.motive k) (F₂.motive k) (F₁.motiveType E k)
  minors : ∀ g s c, Judgment E Δ Γ (F₁.minor g s c) (F₂.minor g s c) (F₁.minorType E g s c)

variable {F₁ F₂ : Eliminator ζ ℓ m ι}

namespace EliminatorJudgment

theorem eq (h : EliminatorJudgment E Δ Γ F₁ F₂) : EliminatorEq E Γ F₁ F₂ :=
  ⟨⟨h.args.eq, h.level, fun k => (h.motives k).eq⟩, h.allowed, fun g s c => (h.minors g s c).eq⟩

theorem subst {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p}
    (hτ : ∀ {a b t}, Judgment E Δ Γ a b t → Judgment E Δ Θ (a.subst τ) (b.subst τ) (t.subst τ))
    (h : EliminatorJudgment E Δ Γ F₁ F₂) : EliminatorJudgment E Δ Θ (F₁.subst τ) (F₂.subst τ) :=
  ⟨⟨h.args.head, h.args.levels, fun p => by simpa using! hτ (h.args.params p)⟩, h.level, h.allowed,
    fun k => by simpa using hτ (h.motives k), fun g s c => by simpa using hτ (h.minors g s c)⟩

theorem wk (h : EliminatorJudgment E Δ Γ F₁ F₂) (A : Expr ζ ℓ m) :
    EliminatorJudgment E Δ (Γ.snoc A) (F₁.subst Subst.wk) (F₂.subst Subst.wk) :=
  h.subst fun h => by simpa only [Expr.subst_wk] using! h.wkN (Ξ := .snoc .nil A)

theorem wkN (h : EliminatorJudgment E Δ Γ F₁ F₂) (Ξ : Ctx ζ ℓ m (m + k)) :
    EliminatorJudgment E Δ (Γ ++ Ξ) (F₁.subst (Subst.wkN k)) (F₂.subst (Subst.wkN k)) :=
  h.subst fun h => by simpa [Expr.wkN_eq_subst, -Expr.subst_vars] using! h.wkN (Ξ := Ξ)

end EliminatorJudgment

/-- The blocks of all classes hold in the model. -/
abbrev Blocks (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ m ι) : Prop :=
  ∀ g, Block E Δ ((a.grp E g).block E)

theorem Blocks.subst {a : IndArgs ζ ℓ m ι} (j : Blocks E Δ a) (τ : Subst ζ ℓ m p) : Blocks E Δ (a.subst τ) :=
  fun g => by rw [← IndArgs.grp_subst]; exact j g

theorem IndArgsJudgment.grp {a₁ a₂ : IndArgs ζ ℓ m ι} (h : IndArgsJudgment E Δ Γ a₁ a₂) (hE : EnvWF E)
    (j : Block E Δ (a₁.block E)) (hΓ : E[Γ] ⊢ ok) : ∀ g, IndArgsJudgment E Δ Γ (a₁.grp E g) (a₂.grp E g)
  | none => h
  | some g => by
    have hq := h.eq.grp hE (some g)
    refine ⟨hq.head, hq.levels, fun p => ?_⟩
    have hp := ((j.rule.insts g).params p a₁.levels).substitution_congr (j.ctx a₁.levels) (Judgment.base hE j h hΓ)
    simp only [paramType_instL, paramType_subst] at hp
    simpa [IndArgs.grp, IndArgs.block, ← h.head, ← h.levels, Subst.comp] using! hp

/-- Recursors at equal arguments have related approximations. -/
def PreservesElimination (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 m} {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι} {k : ι.Cls}
    {is₁ is₂ : Subst ζ ℓ (ι.ar k) m} {maj₁ maj₂ : Expr ζ ℓ m}, E[Γ] ⊢ ok → Blocks E Δ F₁.args →
    EliminatorJudgment E Δ Γ F₁ F₂ →
    (∀ i, Judgment E Δ Γ (is₁ i) (is₂ i) (((F₁.args.grp E k.1).block E).indexType (F₁.args.grp E k.1).levels k.2
      (F₁.args.grp E k.1).params is₁ i)) →
    Judgment E Δ Γ maj₁ maj₂ ((F₁.args.grp E k.1).ind k.2 is₁) →
    Approximates E Δ r Γ (F₁.apply k is₁ maj₁) (F₂.apply k is₂ maj₂)

theorem Judgment.convType {a b A B : Expr ζ ℓ m} (h : RelType (fun Γ => Judgment E Δ Γ) Γ A B)
    (hab : Judgment E Δ Γ a b A) : Judgment E Δ Γ a b B := by
  induction h with
  | single h =>
    obtain ⟨_, h⟩ := h
    exact h.conv hab
  | tail _ h ih =>
    obtain ⟨_, h⟩ := h
    exact h.conv ih

theorem Judgment.wk_app {A x₁ x₂ : Expr ζ ℓ m} {b : Expr ζ ℓ (m + 1)} {u v : Level ℓ} (hΓ : E[Γ] ⊢ ok)
    (hA : Judgment E Δ Γ A A (.sort u)) (hb : Judgment E Δ (Γ.snoc A) b b (.sort v))
    (hx : Judgment E Δ Γ x₁ x₂ (.forallE A b)) :
    Judgment E Δ (Γ.snoc A) (.app x₁.wk (.var (Fin.last m))) (.app x₂.wk (.var (Fin.last m))) b := by
  have hΓ' : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨_, hA.eq⟩
  have wk {a c t : Expr ζ ℓ m} (h : Judgment E Δ Γ a c t) : Judgment E Δ (Γ.snoc A) a.wk c.wk t.wk := by
    simpa using! h.wkN (Ξ := .snoc .nil A)
  have hv : Judgment E Δ (Γ.snoc A) (.var (Fin.last m)) (.var (Fin.last m)) A.wk := by
    have ⟨_, hv⟩ := hΓ'.get (Fin.last _)
    simpa using Judgment.var hv
  have hb' : Judgment E Δ ((Γ.snoc A).snoc A.wk) (b.wkFrom m) (b.wkFrom m) (.sort v) := by
    have h := hb.substitution (Θ := (Γ.snoc A).snoc A.wk) (ψ := Subst.wk.lift) hΓ' fun i => by
      have h := Judgment.liftN (k := 1) (Θ := Γ.snoc A) (ψ := Subst.wk) (ξ := Subst.wk)
        (Ξ := .snoc .nil A) (.snoc .nil ⟨u, trivial, hA.eq⟩)
        (fun i => by
          have ⟨_, hi⟩ := hΓ.get i
          simpa [Subst.wk, Expr.subst_wk] using wk (Judgment.var (Δ := Δ) hi)) i
      simpa [Ctx.substN, Subst.liftN, Expr.subst_wk] using! h
    have e : (Subst.wkFrom m : Subst ζ ℓ (m + 1) (m + 2)) = Subst.wk.lift := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.wkFrom, Ren.wkFrom]
      | cast v =>
        have h : (Ren.wkFrom (m + 1) v.castSucc : Var (m + 2)) = v.castSucc.castSucc :=
          Ren.wkFrom_of_lt _ (Nat.lt_succ_of_lt v.isLt)
        simp [Subst.wkFrom, Ren.wkFrom, Expr.wk, Expr.wkFrom, Subst.wk, Expr.rename]
        exact fun hc => absurd v.isLt (by omega)
    rw [Expr.wkFrom_eq_subst, e]
    exact h
  have h := Judgment.application (wk hA) hb' (by simpa [Expr.wk] using wk hx) hv
    (by rw [Expr.inst_wkFrom_last]; exact hb.eq)
  rwa [Expr.inst_wkFrom_last] at h

theorem HypEq.approx (h : PreservesElimination E Δ r) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {a : IndArgs ζ ℓ m ι} {t φ₁ φ₂} (hφ : HypEq (fun Γ => Judgment E Δ Γ) E Γ a t φ₁ φ₂) :
    ∀ {F₁ F₂ : Eliminator ζ ℓ m ι} {x₁ x₂}, F₁.args = a → EliminatorJudgment E Δ Γ F₁ F₂ → Blocks E Δ F₁.args →
      E[Γ] ⊢ ok → Judgment E Δ Γ x₁ x₂ t →
      OptRel (Approximates E Δ r Γ) (φ₁.ihTerm F₁.recs x₁) (φ₂.ihTerm F₂.recs x₂) := by
  induction hφ with
  | const => exact fun _ _ _ _ _ => .none
  | @pi m Γ a t A A₁ A₂ b φ₁ φ₂ _ _ _ ht h₁ h₂ hb _ ih =>
    intro F₁ F₂ x₁ x₂ ha hF j hΓ hx
    have h := ih (F₁ := F₁.subst Subst.wk) (F₂ := F₂.subst Subst.wk) (by simp [← ha]) (hF.wk A) (j.subst _)
      (.snoc hΓ ⟨_, h₁.eq.left⟩) (.wk_app hΓ h₁.left hb (ht.conv hx))
    simp only [Eliminator.recs_wk] at h
    simp only [Form.ihTerm]
    cases h₃ : φ₁.ihTerm (fun {m} σ => F₁.recs (Subst.wk.comp σ)) (.app x₁.wk (.var (Fin.last m))) <;>
      cases h₄ : φ₂.ihTerm (fun {m} σ => F₂.recs (Subst.wk.comp σ)) (.app x₂.wk (.var (Fin.last m))) <;>
      rw [h₃, h₄] at h
    · exact .none
    · cases h
    · cases h
    · cases h with | some h =>
      exact .some (.lambda hr he h₁ h₂ h)
  | @recur m Γ a t k is₁ is₂ ht hi =>
    intro F₁ F₂ x₁ x₂ ha hF j hΓ hx
    subst ha
    refine .some ?_
    have hx' : Judgment E Δ Γ x₁ x₂ ((F₁.args.grp E k.1).ind k.2 is₁) := by
      exact .convType ht hx
    simpa [Eliminator.recs] using h hΓ j hF hi hx'

/-! ### Case bodies -/

theorem ListRel.filterMap {α : Type _} {Q : Expr ζ ℓ m → Expr ζ ℓ m → Prop} {A : α → Option (Expr ζ ℓ m)}
    {e₁ e₂ : α → Option (Expr ζ ℓ m)}
    (h : ∀ a, (A a = none ∧ e₁ a = none ∧ e₂ a = none) ∨
      ∃ B b₁ b₂, A a = some B ∧ e₁ a = some b₁ ∧ e₂ a = some b₂ ∧ E[Γ] ⊢ b₁ ≡ b₂ : B)
    (hq : ∀ a, OptRel Q (e₁ a) (e₂ a)) (l : List α) :
    ListRel (fun A b₁ b₂ => E[Γ] ⊢ b₁ ≡ b₂ : A ∧ Q b₁ b₂) (l.filterMap A) (l.filterMap e₁) (l.filterMap e₂) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have hq := hq a
    simp only [List.filterMap_cons]
    obtain ⟨h₁, h₂, h₃⟩ | ⟨B, b₁, b₂, h₁, h₂, h₃, h⟩ := h a
    · rw [h₁, h₂, h₃]
      exact ih
    · rw [h₂, h₃] at hq
      rw [h₁, h₂, h₃]
      cases hq with | some hq =>
      exact .cons ⟨h, hq⟩ ih

section

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Blocks E Δ F₁.args)
include hE hΓ j

theorem Judgment.grpBase {a₂ : IndArgs ζ ℓ m ι} (h : IndArgsJudgment E Δ Γ F₁.args a₂) (g : ι.Grp) (v) :
    Judgment E Δ Γ (F₁.args.grpBase E g v) (a₂.grpBase E g v)
      (((((F₁.args.block E).ambCtx g ++ ((F₁.args.block E).group E g).fams){F₁.args.levels}).get v).subst
        (F₁.args.grpBase E g)) := by
  cases g with
  | none => exact .base hE (j none) h hΓ v
  | some g =>
    revert v
    rw [Ctx.instL_append]
    refine Judgment.extendFamily (Judgment.base hE (j none) h hΓ) fun s => ?_
    have hf := Judgment.former hE (j (some g)) (h.grp hE (j none) hΓ (some g)) hΓ s
    have e : ((((F₁.args.block E).group E (some g)).fams){F₁.args.levels}.proj s).subst
        (Fin.append (F₁.args.base E) fun j => (F₁.args.grp E (some g)).former E (j.castLE s.isLt.le)) =
        (((F₁.args.grp E (some g)).block E).indexTele (F₁.args.grp E (some g)).levels s
          (F₁.args.grp E (some g)).params).pi (.sort ((F₁.args.grp E (some g)).block E).level{(F₁.args.grp E (some g)).levels}) := by
      simp [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele, group, Group.inst, IndArgs.grp, Expr.subst]
      rfl
    exact e ▸ hf

variable {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
  {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) m}
  (hf : ∀ f, Judgment E Δ Γ (fs₁ f) (fs₂ f) ((F₁.args.grp E g).fieldType E s c fs₁ f))
include hf

theorem Judgment.hypEq (h : IndArgsJudgment E Δ Γ F₁.args F₂.args) (f) :
    HypEq (fun Γ => Judgment E Δ Γ) E Γ F₁.args ((F₁.args.grp E g).fieldType E s c fs₁ f) (F₁.form E g s c fs₁ f)
      (F₂.form E g s c fs₂ f) := by
  refine (j none).rule.hypEq (modelTransfers hE _) rfl h.head h.levels ((j none).ctx _)
    ⟨j, fun g => (h.left.grp hE (j none) hΓ g).params, .base hE (j none) h.left hΓ⟩ hΓ f
    ((j none).groupTele _ g s c f.val f.isLt.le) ?_
  rw [Ctx.instL_append]
  refine Judgment.extendFamily (Judgment.grpBase hE hΓ j h g) fun i => ?_
  have h := hf (i.castLE f.isLt.le)
  rw [← F₁.args.type_group] at h
  simpa [Group.tele] using! h

theorem Approximates.iotaRhs (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (h : PreservesElimination E Δ r) (hF : EliminatorJudgment E Δ Γ F₁ F₂) :
    Approximates E Δ r Γ (F₁.iotaRhs E g s c fs₁) (F₂.iotaRhs E g s c fs₂) := by
  have hφ := Judgment.hypEq (F₂ := F₂) hE hΓ j hf hF.args
  have hl : ListRel (fun A b₁ b₂ => E[Γ] ⊢ b₁ ≡ b₂ : A ∧ Approximates E Δ r Γ b₁ b₂)
      (F₁.ihTypes E g s c fs₁) (F₁.ihTerms E g s c fs₁) (F₂.ihTerms E g s c fs₂) :=
    .filterMap (fun f => (hF.args.eq.hypEq hE hΓ (fun f => (hf f).eq) f).terms hE rfl hF.eq hΓ (hf f).eq)
      (fun f => (hφ f).approx h hr he rfl hF j hΓ (hf f)) _
  let Ξ := (F₁.args.grp E g).fieldTele E s c
  let G := F₁.subst (Subst.wkN ((ι.sigOf g).nfields s c))
  let bv : Subst ζ ℓ ((ι.sigOf g).nfields s c) (m + (ι.sigOf g).nfields s c) := Expr.boundVars m _ 0
  obtain ⟨q, ts, hts⟩ : ∃ q, ∃ ts : Subst ζ ℓ q (m + (ι.sigOf g).nfields s c),
    G.ihTypes E g s c bv = List.ofFn ts := ⟨_, _, List.ofFn_getElem.symm⟩
  let Φ := Ctx.ofTypes ts
  have hm := hF.minors g s c
  have em : F₁.minorType E g s c = (Ξ ++ Φ).pi ((G.iotaType E g s c bv).wkN _) := by
    simp only [Eliminator.minorType]
    rw [show (F₁.subst (Subst.wkN _)).ihTypes E g s c (Expr.boundVars m _ 0) = _ from hts, Expr.arrows_ofFn]
    simp [Ctx.pi, Tele.foldr_append, Ξ, Φ, G, bv]
  rw [em] at hm
  have hsub : bv.comp (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs₁) = fs₁ := by
    funext i
    simp [bv, Subst.comp, Expr.boundVars, Expr.subst]
  have es : F₁.ihTypes E g s c fs₁ = List.ofFn fun i => (ts i).subst (Fin.append Subst.id fs₁) := by
    have := G.ihTypes_subst (E := E) (fs := bv) (Fin.append Subst.id fs₁)
    rw [hts, List.map_ofFn, hsub] at this
    simpa [G, Function.comp_def] using this.symm
  have ⟨ys₁, ys₂, h₁, h₂, h₃⟩ := hl.family es
  have hq := hF.args.eq.grp hE g
  have hTele : TeleWF E (fun _ => True) Γ Ξ := (hq.fieldTele hE s c).left
  have hΓ' := hTele.appendCtxWF hΓ
  have hty := (hF.eq.toMotivesEq.subst (SubstWF.wkN hΓ Ξ)).ihTypes hE hΓ' (g := g) (s := s) (c := c)
    (fs₁ := bv) (fs₂ := bv) (by
      have hv := IndArgsEq.fieldVars hE ⟨rfl, rfl, fun p => (hq.params p).left⟩ s c hΓ
      rwa [IndArgs.grp_subst] at hv)
  have ht i : E[Γ ++ Ξ] ⊢ ts i typ := by
    have hmem : ts i ∈ G.ihTypes E g s c bv := hts ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    have aux {As Bs : List (Expr ζ ℓ (m + (ι.sigOf g).nfields s c))}
        (h : List.Forall₂ (fun A B => E[Γ ++ Ξ] ⊢ A ≡ B typ) As Bs) : ∀ A ∈ As, E[Γ ++ Ξ] ⊢ A typ := by
      induction h with
      | nil => simp
      | cons h _ ih => simpa using ⟨h.left, ih⟩
    exact aux hty _ hmem
  have hΦ : TeleWF E (fun _ => True) (Γ ++ Ξ) Φ := .ofTypes fun i => (ht i).imp fun _ h => ⟨trivial, h⟩
  have hs : E[Γ] ⊢ Fin.append (Fin.append Subst.id fs₁) ys₁ ≡ Fin.append (Fin.append Subst.id fs₂) ys₂ ⊣
      Γ ++ (Ξ ++ Φ) := by
    rw [← Tele.append_assoc]
    refine SubstEq.extendFamily (SubstEq.extendFamily (SubstWF.id hΓ) fun i => ?_) fun i => ?_
    · simpa [Ξ, IndArgs.fieldTele, IndArgs.fieldType, Subst.liftN_comp_append] using! (hf i).eq
    · simpa [Φ, Ctx.ofTypes] using (h₃ i).1
  rw [Eliminator.iotaRhs, Eliminator.iotaRhs, h₁, h₂, Expr.appList_ofFn, Expr.appList_ofFn]
  exact .apps hr he ((hTele.append hΦ).appendCtxWF hΓ) hm hs (fun f => (hf f).approximates he) fun i => (h₃ i).2

end

section

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Blocks E Δ F₁.args)
include hE hΓ j

theorem Judgment.fieldVars (h : IndArgsJudgment E Δ Γ F₁.args F₁.args) (g : ι.Grp) (s c) (f) :
    Judgment E Δ (Γ ++ (F₁.args.grp E g).fieldTele E s c) (Expr.boundVars m ((ι.sigOf g).nfields s c) 0 f)
      (Expr.boundVars m _ 0 f) (((F₁.subst (Subst.wkN _)).args.grp E g).fieldType E s c (Expr.boundVars m _ 0) f) := by
  have hq := h.eq.grp hE g
  have ⟨_, hv⟩ := ((hq.fieldTele hE s c).left.appendCtxWF hΓ).get (f.natAdd m)
  have hv := Judgment.var (Δ := Δ) hv
  rw [IndArgs.get_fieldTele, IndArgs.grp_subst] at hv
  exact hv

theorem Approximates.caseBody (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (h : PreservesElimination E Δ r) (hF : EliminatorJudgment E Δ Γ F₁ F₂) (g : ι.Grp) (s c) :
    Approximates E Δ r Γ (caseBody E F₁ g s c) (caseBody E F₂ g s c) := by
  have hq := hF.args.grp hE (j none) hΓ g
  have hw := (hq.eq.fieldTele hE s c).left.appendCtxWF hΓ
  have hb := Approximates.iotaRhs (F₁ := F₁.subst (Subst.wkN _)) (F₂ := F₂.subst (Subst.wkN _)) hE hw (j.subst _)
    (Judgment.fieldVars hE hΓ j hF.args.left g s c) hr he h (hF.wkN _)
  have ht := (j g).tele (F₁.args.grp E g).levels s c _ le_rfl
  rw [Ctx.instL_append] at ht
  have et (a : IndArgs ζ ℓ m (ι.sigOf g)) : Ctx.substN (a.base E) _
      ((a.block E).types.tele s c _ le_rfl){a.levels} = a.fieldTele E s c := by
    simp [IndArgs.fieldTele, Group.tele, Ctx.ofEntries_substN]
  have hl := ht.approximates_lam (b₁ := (F₁.subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars m _ 0))
    (b₂ := (F₂.subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars m _ 0)) hr he (Judgment.base hE (j g) hq hΓ)
    (by rw [et]; exact hb)
  have e₂ := et (F₂.args.grp E g)
  simp only [IndArgs.block, ← hq.head, ← hq.levels] at e₂
  rw [et, e₂] at hl
  exact hl

end

end Metalean
