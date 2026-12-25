module

public import Soulgem.Theory.Typing.Rules

import Metalean.Meta.Typing

/-! Quotients: reduction, and the types of the four constants. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {ℓ n k : Nat}

theorem beta_sub {E : Env ζ} {A : Expr ζ ℓ k} {b : Expr ζ ℓ (k + 1)} {f a : Expr ζ ℓ n}
    {σ : Subst ζ ℓ k n} (h : E ⊢ f ⤳* (Expr.lam A b).subst σ) :
    E ⊢ .app f a ⤳* b.subst (σ.extend a) := by
  have h1 := WHRedS.frame (.app a) h
  have h2 : E ⊢ .app ((Expr.lam A b).subst σ) a ⤳ (b.subst σ.lift).inst a := .beta
  rw [Expr.inst_subst_lift] at h2
  exact h1.tail h2

theorem closed_start (E : Env ζ) (t : Expr ζ ℓ 0) :
    E ⊢ t.wkClosed (n := n) ⤳* t.subst (nofun : Subst ζ ℓ 0 n) := by
  rw [Expr.subst_closed]; exact .refl

section
variable (E : Env ζ) (η : Head ζ .init_quot) (l l' : Level ℓ)

abbrev qQuot : Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam (Quot.relType (.var 0)) (.quot η l (.var 0) (.var 1)))

abbrev qMk : Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam (Quot.relType (.var 0)) (.lam (.var 0)
    (.quotMk η l (.var 0) (.var 1) (.var 2))))

abbrev qLift : Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam (Quot.relType (.var 0)) (.lam (.sort l') (.lam (.forallE (.var 0) (.var 2))
    (.lam (Quot.compatType (E.get η).eqHead l' (.var 0) (.var 1) (.var 2) (.var 3))
      (.lam (.quot η l (.var 0) (.var 1))
        (.quotLift η l l' (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))))))

abbrev qInd : Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam (Quot.relType (.var 0)) (.lam (Quot.motiveType η l (.var 0) (.var 1))
    (.lam (Quot.minorType η l (.var 0) (.var 1) (.var 2)) (.lam (.quot η l (.var 0) (.var 1))
      (.quotInd η l (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))))

variable {η l l'} {α r β f h a : Expr ζ ℓ n}

theorem qQuot_inst (σ : Param 1 → Level ℓ) : (qQuot η (.param (0 : Param 1))){σ} = qQuot η (σ 0) := by simp

theorem qMk_inst (σ : Param 1 → Level ℓ) : (qMk η (.param (0 : Param 1))){σ} = qMk η (σ 0) := by simp

theorem qLift_inst (σ : Param 2 → Level ℓ) :
    (qLift E η (.param (0 : Param 2)) (.param (1 : Param 2))){σ} = qLift E η (σ 0) (σ 1) := by
  simp

theorem qInd_inst (σ : Param 1 → Level ℓ) : (qInd η (.param (0 : Param 1))){σ} = qInd η (σ 0) := by simp

theorem qQuot_beta : E ⊢ .app (.app (qQuot η l).wkClosed α) r ⤳* .quot η l α r := by
  simpa [Subst.extend, Fin.snoc] using
    beta_sub (a := r) (beta_sub (a := α) (closed_start E (qQuot η l)))

theorem qMk_beta : E ⊢ .app (.app (.app (qMk η l).wkClosed α) r) a ⤳* .quotMk η l α r a := by
  simpa [Subst.extend, Fin.snoc] using
    beta_sub (a := a) (beta_sub (a := r) (beta_sub (a := α) (closed_start E (qMk η l))))

theorem qLift_beta : E ⊢ .app (.app (.app (.app (.app (.app (qLift E η l l').wkClosed α) r) β) f) h) a
    ⤳* .quotLift η l l' α r β f h a := by
  simpa [Subst.extend, Fin.snoc, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl] using
    beta_sub (a := a) (beta_sub (a := h) (beta_sub (a := f) (beta_sub (a := β) (beta_sub (a := r)
      (beta_sub (a := α) (closed_start E (qLift E η l l')))))))

theorem qInd_beta : E ⊢ .app (.app (.app (.app (.app (qInd η l).wkClosed α) r) β) f) a
    ⤳* .quotInd η l α r β f a := by
  simpa [Subst.extend, Fin.snoc, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl] using
    beta_sub (a := a) (beta_sub (a := f) (beta_sub (a := β) (beta_sub (a := r)
      (beta_sub (a := α) (closed_start E (qInd η l))))))

end

theorem World.quot_head (w : World B) {q : Name} (hq : Φ.decl q = some .quot)
    (hp : (w.place q).isSome) : ∃ η : Head w.ζ .init_quot, ∀ c ∈ quotNames, ∀ ls : List RawLevel,
      w.tr (.const c ls) =
        ((quotTerm w.env η c).bind (atLevels (ls.map (·.eval w.lv)))).map (·.wkClosed) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e, η, h1, h2, h3, h4, h5⟩ := w.builds.get hi
  rw [hq] at h1; cases h1
  simp only [trEntry, Option.map_eq_some_iff] at h2
  obtain ⟨_, _, h2⟩ := h2
  cases h2
  refine ⟨η, fun c hc ls => ?_⟩
  have hh := Φ.home_of_declares hq (c := c) hc
  simp [World.tr, go, interp, trConst, hh, hi, h3, headTerm]

section
variable (E : Env ζ) (η : Head ζ .init_quot)

theorem quotTerm_quot : quotTerm E η `Quot = some ⟨1, qQuot η (.param 0)⟩ := by simp [quotTerm]
theorem quotTerm_mk : quotTerm E η `Quot.mk = some ⟨1, qMk η (.param 0)⟩ := by simp [quotTerm]
theorem quotTerm_lift : quotTerm E η `Quot.lift = some ⟨2, qLift E η (.param 0) (.param 1)⟩ := by
  simp [quotTerm]
theorem quotTerm_ind : quotTerm E η `Quot.ind = some ⟨1, qInd η (.param 0)⟩ := by simp [quotTerm]

end

theorem atLevels_some {ls : List (Level ℓ)} {x : Σ nl, Expr ζ nl 0} {e}
    (h : atLevels ls x = some e) : ∃ σ : Param x.1 → Level ℓ, e = x.2{σ} := by
  unfold atLevels at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem quot_const {w : World B} {η : Head w.ζ .init_quot} {c : Name} {ls : List RawLevel} {x L}
    (h : w.tr (.const c ls) = ((quotTerm w.env η c).bind (atLevels (ls.map (·.eval w.lv)))).map (·.wkClosed))
    (hx : quotTerm w.env η c = some x) (hL : w.tr (.const c ls) = some L) :
    ∃ σ : Param x.1 → Level w.ℓ, L = (x.2{σ}).wkClosed := by
  rw [hL, hx, Option.bind_some] at h
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp h.symm
  obtain ⟨σ, rfl⟩ := atLevels_some h1
  exact ⟨σ, rfl⟩

theorem quotMk_sim {w : World B} {η : Head w.ζ .init_quot} {ls : List RawLevel} {α r a : Tree} {m'}
    (h : ∀ ls : List RawLevel, w.tr (.const `Quot.mk ls) =
      ((quotTerm w.env η `Quot.mk).bind (atLevels (ls.map (·.eval w.lv)))).map (·.wkClosed))
    (hm : w.tr (.apps (.const `Quot.mk ls) [α, r, a]) = some m') :
    ∃ l α' r' a', w.tr a = some a' ∧ (w.env ⊢ m' ⤳* .quotMk η l α' r' a') := by
  simp only [World.tr, Tree.apps, List.foldl, go, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hm
  obtain ⟨_, ⟨_, ⟨M, hM, α', e1, rfl⟩, r', e2, rfl⟩, a', e3, rfl⟩ := hm
  obtain ⟨σ, rfl⟩ := quot_const (h ls) (quotTerm_mk _ _) (Option.map_eq_some_iff.mpr hM)
  rw [qMk_inst]
  exact ⟨σ 0, α', r', a', e3, qMk_beta w.env⟩

theorem quot_lift_red {q : Name} (hq : Φ.decl q = some .quot) (ls ls' : List RawLevel)
    (α r β f h α' r' a : Tree) :
    Red B (.apps (.const `Quot.lift ls) [α, r, β, f, h, .apps (.const `Quot.mk ls') [α', r', a]])
      (.app f a) := by
  refine red_of_sim (.of_sub ?_ ?_) fun w hs e he => ?_
  · simp only [Tree.apps, List.foldl, Tree.consts]; intro x; simp only [Set.mem_union]; tauto
  · simp only [Tree.apps, List.foldl, Tree.atoms]; intro x; simp only [Set.mem_union]; tauto
  have hp : (w.place q).isSome := hs.1 q (by
    simp [Tree.apps, Tree.consts, Φ.home_of_declares hq (c := `Quot.lift) (by simp [RawDecl.declares, quotNames])])
  obtain ⟨η, hη⟩ := w.quot_head hq hp
  rw [Tree.apps] at he
  simp only [World.tr, List.foldl, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨L, hL, α₁, _, rfl⟩, r₁, _, rfl⟩, β₁, _, rfl⟩, f₁, hf, rfl⟩,
    h₁, _, rfl⟩, m₁, hm, rfl⟩ := he
  obtain ⟨l, α₂, r₂, a₂, ha, h2⟩ := quotMk_sim (hη `Quot.mk (by simp [quotNames])) hm
  obtain ⟨σ, rfl⟩ := quot_const (hη `Quot.lift (by simp [quotNames]) ls) (quotTerm_lift _ _) (Option.map_eq_some_iff.mpr hL)
  rw [qLift_inst w.env]
  have h6 := qLift_beta w.env (η := η) (l := σ 0) (l' := σ 1) (α := α₁) (r := r₁) (β := β₁)
    (f := f₁) (h := h₁) (a := m₁)
  simp only [World.tr] at ha
  exact ⟨.app f₁ a₂, .app f₁ a₂, by simp only [World.tr, go, hf, ha]; rfl,
    (h6.trans (WHRedS.frame (.quotLift η (σ 0) (σ 1) α₁ r₁ β₁ f₁ h₁) h2)).tail .quotIota,
    fun _ h => h⟩

theorem quot_ind_red {q : Name} (hq : Φ.decl q = some .quot) (ls ls' : List RawLevel)
    (α r β f α' r' a : Tree) :
    Red B (.apps (.const `Quot.ind ls) [α, r, β, f, .apps (.const `Quot.mk ls') [α', r', a]])
      (.app f a) := by
  refine red_of_sim (.of_sub ?_ ?_) fun w hs e he => ?_
  · simp only [Tree.apps, List.foldl, Tree.consts]; intro x; simp only [Set.mem_union]; tauto
  · simp only [Tree.apps, List.foldl, Tree.atoms]; intro x; simp only [Set.mem_union]; tauto
  have hp : (w.place q).isSome := hs.1 q (by
    simp [Tree.apps, Tree.consts, Φ.home_of_declares hq (c := `Quot.ind) (by simp [RawDecl.declares, quotNames])])
  obtain ⟨η, hη⟩ := w.quot_head hq hp
  rw [Tree.apps] at he
  simp only [World.tr, List.foldl, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨L, hL, α₁, _, rfl⟩, r₁, _, rfl⟩, β₁, _, rfl⟩, f₁, hf, rfl⟩,
    m₁, hm, rfl⟩ := he
  obtain ⟨l, α₂, r₂, a₂, ha, h2⟩ := quotMk_sim (hη `Quot.mk (by simp [quotNames])) hm
  obtain ⟨σ, rfl⟩ := quot_const (hη `Quot.ind (by simp [quotNames]) ls) (quotTerm_ind _ _) (Option.map_eq_some_iff.mpr hL)
  rw [qInd_inst]
  have h6 := qInd_beta w.env (η := η) (l := σ 0) (α := α₁) (r := r₁) (β := β₁) (f := f₁) (a := m₁)
  simp only [World.tr] at ha
  exact ⟨.app f₁ a₂, .app f₁ a₂, by simp only [World.tr, go, hf, ha]; rfl,
    (h6.trans (WHRedS.frame (.quotInd η (σ 0) α₁ r₁ β₁ f₁) h2)).tail .quotIndIota,
    fun _ h => h⟩

section
variable {E : Env ζ} {η : Head ζ .init_quot} {l l' : Level ℓ} {Γ : Ctx ζ ℓ 0 n}
  {α r β f h a : Expr ζ ℓ n}

theorem qQuot_ty : E[.nil] ⊢ qQuot η l :
    .forallE (.sort l) (.forallE (Quot.relType (.var 0)) (.sort ((E.get η).quotLevel l))) := by
  typing

theorem qMk_ty : E[.nil] ⊢ qMk η l : .forallE (.sort l) (.forallE (Quot.relType (.var 0))
    (.forallE (.var 0) (.quot η l (.var 0) (.var 1)))) := by
  typing

theorem lam_ty {A : Expr ζ ℓ n} {b C : Expr ζ ℓ (n + 1)} (hA : E[Γ] ⊢ A typ)
    (hb : E[Γ.snoc A] ⊢ b : C) : E[Γ] ⊢ .lam A b : .forallE A C := by
  obtain ⟨_, hA⟩ := hA
  obtain ⟨_, hC⟩ := hb.regular
  exact .lamDF hA hC hC hb hb

theorem closed_ty {t T : Expr ζ ℓ 0} (h : E[.nil] ⊢ t : T) :
    E[Γ] ⊢ t.wkClosed : T.subst (nofun : Subst ζ ℓ 0 n) := by
  rw [Expr.subst_closed]; exact h.wkClosed

theorem relType_subst {m : Nat} (α : Expr ζ ℓ n) (σ : Subst ζ ℓ n m) :
    (Quot.relType α).subst σ = Quot.relType (α.subst σ) := by
  simp only [Quot.relType, Expr.subst, Expr.wk_subst_lift, Expr.prop]

theorem app_sub {A : Expr ζ ℓ k} {C : Expr ζ ℓ (k + 1)} {σ : Subst ζ ℓ k n}
    (hf : E[Γ] ⊢ f : (Expr.forallE A C).subst σ) (ha : E[Γ] ⊢ a : A.subst σ) :
    E[Γ] ⊢ .app f a : C.subst (σ.extend a) := by
  have h := Defeq.app (t' := C.subst σ.lift) hf ha
  rwa [Expr.inst_subst_lift] at h

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem quot_app (hα : E[Γ] ⊢ α : .sort l) (hr : E[Γ] ⊢ r : Quot.relType α) :
    E[Γ] ⊢ .quot η l α r ≡ .app (.app (qQuot η l).wkClosed α) r : .sort ((E.get η).quotLevel l) := by
  have h := app_sub (app_sub (closed_ty (Γ := Γ) (qQuot_ty (E := E) (η := η) (l := l))) hα)
    (a := r) (by rw [relType_subst]; simpa [Subst.extend, Fin.snoc] using hr)
  exact ((qQuot_beta E).defeq hE hΓ (by simpa only [Expr.subst] using h)).symm

theorem quotMk_app (hα : E[Γ] ⊢ α : .sort l) (hr : E[Γ] ⊢ r : Quot.relType α)
    (ha : E[Γ] ⊢ a : α) :
    E[Γ] ⊢ .quotMk η l α r a ≡ .app (.app (.app (qMk η l).wkClosed α) r) a : .quot η l α r := by
  have h := app_sub (app_sub (app_sub (closed_ty (Γ := Γ) (qMk_ty (E := E) (η := η) (l := l))) hα)
    (a := r) (by rw [relType_subst]; simpa [Subst.extend, Fin.snoc] using hr))
    (a := a) (by simpa [Subst.extend, Fin.snoc] using ha)
  exact ((qMk_beta E).defeq hE hΓ (by simpa [Subst.extend, Fin.snoc] using h)).symm

end

section
variable {E : Env ζ} {η : Head ζ .init_quot} {l l' : Level ℓ} (hE : EnvWF E)
include hE

theorem qMk_raw : E[.nil] ⊢ qMk η l : .forallE (.sort l) (.forallE (Quot.relType (.var 0))
    (.forallE (.var 0) (.app (.app (qQuot η l).wkClosed (.var 0)) (.var 1)))) := by
  have c1 : E[#t[.sort l]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have t1 : E[#t[.sort l]] ⊢ Quot.relType (.var 0) typ := ⟨.imax l (.imax l .one), by typing⟩
  have c2 := c1.snoc t1
  have t2 : E[#t[.sort l, Quot.relType (.var 0)]] ⊢ .var 0 : .sort l := by typing
  have c3 := c2.snoc ⟨_, t2⟩
  have e := quot_app (η := η) (l := l) (α := .var 0) (r := .var 1) hE c3 (by typing) (by typing)
  obtain ⟨_, t1⟩ := t1
  exact (TypeEq.forallE_cod .sortDF (.forallE_cod t1 (.forallE_cod t2 (.ofDefEq e)))).conv qMk_ty

theorem qInd_raw : E[.nil] ⊢ qInd η l : .forallE (.sort l) (.forallE (Quot.relType (.var 0))
    (.forallE (.forallE (.app (.app (qQuot η l).wkClosed (.var 0)) (.var 1)) .prop)
      (.forallE (.forallE (.var 0) (.app (.var 2)
          (.app (.app (.app (qMk η l).wkClosed (.var 0)) (.var 1)) (.var 3))))
        (.forallE (.app (.app (qQuot η l).wkClosed (.var 0)) (.var 1))
          (.app (.var 2) (.var 4)))))) := by
  have c1 : E[#t[.sort l]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have t1 : E[#t[.sort l]] ⊢ Quot.relType (.var 0) : .sort (.imax l (.imax l .one)) := by typing
  have c2 := c1.snoc ⟨_, t1⟩
  have q2 := quot_app (η := η) (l := l) (α := .var 0) (r := .var 1) hE c2 (by typing) (by typing)
  have m2 := TypeEq.forallE_congr (.ofDefEq q2) (IsType.typeEq (t := .prop) ⟨_, .sortDF⟩)
  have c3 := c2.snoc m2.left
  have t3 : E[#t[.sort l, Quot.relType (.var 0), .forallE (.quot η l (.var 0) (.var 1)) .prop]] ⊢
    .var 0 : .sort l := by typing
  have c4 := c3.snoc ⟨_, t3⟩
  have k4 := quotMk_app (η := η) (l := l) (α := .var 0) (r := .var 1) (a := .var 3) hE c4
    (by typing) (by typing) (by typing)
  have m3 := TypeEq.forallE_cod t3 (.ofDefEq (Defeq.app (f := .var 2) (f₂ := .var 2)
    (t' := .prop) (by typing) k4))
  have c4' := c3.snoc m3.left
  have q4 := quot_app (η := η) (l := l) (α := .var 0) (r := .var 1) hE c4' (by typing) (by typing)
  have c5 := c4'.snoc ⟨_, q4.left⟩
  have m4 := TypeEq.forallE_congr (.ofDefEq q4) (IsType.typeEq (t := .app (.var 2) (.var 4))
    ⟨.zero, by typing⟩)
  have h5 : E[#t[.sort l, Quot.relType (.var 0), .forallE (.quot η l (.var 0) (.var 1)) .prop,
      .forallE (.var 0) (.app (.var 2) (.quotMk η l (.var 0) (.var 1) (.var 3))),
      .quot η l (.var 0) (.var 1)]] ⊢
      .quotInd η l (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : .app (.var 2) (.var 4) :=
    .quotIndDF (by typing) (by typing) (by typing) (by typing) (by typing) (by typing)
  have h0 := lam_ty (Γ := .nil) ⟨_, .sortDF⟩ (lam_ty ⟨_, t1⟩ (lam_ty m2.left (lam_ty m3.left
    (lam_ty ⟨_, q4.left⟩ h5))))
  exact (TypeEq.forallE_cod .sortDF (.forallE_cod t1 (.forallE_congr m2 (.forallE_congr m3 m4)))).conv
    h0

end

end Soulgem
