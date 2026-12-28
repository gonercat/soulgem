module

public import Soulgem.Rules.Connect.BlocksNear
public import Soulgem.Rules.Connect.OwnReads

/-! The forms of the first block, containers written out: a recursive field is `∀ γ, F is` at the closed families. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps)
open Inj (J SubEq upn IsTel)

/-- The form of a field of the first block, `k` binders below the `m` variables for types. -/
def formS (ps : List Name) (m : Nat) : Nat → DForm → Option (Tele × (Nat × Nat) × List Term)
  | _, .const => none
  | k, .pi A φ => (formS ps m (k + 1) φ).map fun (γ, x) => (lower m k (tm ps A) :: γ, x)
  | k, .recur j is => some ([], j, is.map fun t => lower m k (tm ps t))

variable {Φ : Table} {D : Set Name} {ps : List Name} {X X' : Inj.Sig} {n : Nat} {Con : Inj.TyD → Prop}

/-- The `m` innermost entries of `Δ` are types, each closed by `σ`; the others stay. -/
structure Closes (at_ : Nat × Nat → Term) (Δ : Cxt) (m : Nat) (σ : Nat → Term) : Prop where
  type : ∀ i k, Δ.role i = some (.type k) → i < m ∧ σ i = at_ k
  low : ∀ i, i < m → ∃ k, Δ.role i = some (.type k)
  rest : ∀ i, m ≤ i → σ i = .var (i - m)

/-- `Δ` is `Δ₀` with `e` more entries, none of them a type. -/
structure Ext (Δ₀ : Cxt) (e : Nat) (Δ : Cxt) : Prop where
  old : ∀ i, Δ.role (e + i) = Δ₀.role i
  new : ∀ i k, i < e → Δ.role i ≠ some (.type k)

theorem Ext.zero {Δ : Cxt} : Ext Δ 0 Δ := ⟨fun i => by rw [Nat.zero_add], fun _ _ h => by cases h⟩

theorem Ext.snoc {Δ₀ Δ : Cxt} {e : Nat} (h : Ext Δ₀ e Δ) {A : Tree} {ρ : RRole} (hρ : ∀ k, ρ ≠ .type k) : Ext Δ₀ (e + 1) (Δ ++ [(A, ρ)]) where
  old i := by rw [show e + 1 + i = e + i + 1 by omega, role_snoc]; exact h.old i
  new i k hi := by
    rw [role_snoc]
    cases i with
    | zero => exact fun h => hρ k (Option.some.inj h)
    | succ i => exact h.new i k (by omega)

theorem apps_args (hE : Inj.ClosedEnv X) {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) : ∀ {as : List Term} {f T : Term}, J X n Γ (apps f as) (apps f as) T →
    (∃ T, J X n Γ f f T) ∧ ∀ a ∈ as, ∃ T, J X n Γ a a T
  | [], _, _, h => ⟨⟨_, h⟩, nofun⟩
  | a :: as, f, _, h => by
    obtain ⟨⟨_, h1⟩, h2⟩ := apps_args hE hΓ (as := as) (f := .app f a) h
    obtain ⟨_, _, h3, h4⟩ := h1.app_inv hE hΓ
    exact ⟨⟨_, h3⟩, fun b hb => (List.mem_cons.1 hb).elim (fun e => ⟨_, e ▸ h4⟩) (h2 b)⟩

theorem eqv_sub (le : X.Le X') (R : TE.Ready X' Con) {Γ Δ : Ctx} {τ : Nat → Term} (hτ : SubEq X' n Γ Δ τ τ) {t u : Term} (h : Eqv X n Δ t u) : Eqv X' n Γ (t.subst τ) (u.subst τ) :=
  have ⟨_, h⟩ := h; ⟨_, (h.mono le).subst R.cl hτ⟩

/-! ### Arguments and types below one context -/

section
variable {Γ : Ctx}

theorem tel_take {Δ : Tele} : ∀ {Γ : Ctx}, Inj.CtxOK X n Γ → IsTel X n Γ Δ → ∀ i, Inj.CtxOK X n ((Δ.take i).reverse ++ Γ) := by
  induction Δ with
  | nil => intro Γ h _ i; simpa using h
  | cons A Δ ih =>
    intro Γ h h' i
    cases i with
    | zero => simpa using h
    | succ i => simpa using ih (Γ := A :: Γ) ⟨h'.1, h⟩ h'.2 i

/-- Arguments of one function are arguments of every function with the same parameters. -/
theorem apps_retype (R : TE.Ready X Con) (hΓ : Inj.CtxOK X n Γ) {Q Q' : Term} : ∀ {P : Tele} {as : List Term} {ρ : Nat → Term} {f f' T : Term}, as.length = P.length →
    J X n Γ f f ((pis P Q).subst ρ) → J X n Γ f' f' ((pis P Q').subst ρ) → J X n Γ (apps f as) (apps f as) T →
    J X n Γ (apps f' as) (apps f' as) (Q'.subst (Inj.pushes ρ as))
  | [], [], _, _, _, _, _, _, h, _ => h
  | A :: P, a :: as, ρ, f, f', T, hl, hf, hf', h => by
    obtain ⟨⟨_, h1⟩, -⟩ := apps_args R.cl hΓ (as := as) (f := .app f a) h
    obtain ⟨A', B', h2, h3⟩ := h1.app_inv R.cl hΓ
    have h4 : J X n Γ a a (A.subst ρ) := by
      rcases h2.uniq R hΓ hf with ⟨_, e⟩ | ⟨_, _, e, -⟩
      · obtain ⟨_, e⟩ := (R.inj.pi hΓ e).1; exact .conv h3 e
      · cases e
    have h5 := J.ap R.cl hΓ (B := (pis P Q).subst (up ρ)) hf h4
    have h6 := J.ap R.cl hΓ (B := (pis P Q').subst (up ρ)) hf' h4
    rw [Inj.up_inst] at h5 h6
    exact apps_retype R hΓ (P := P) (as := as) (f := .app f a) (f' := .app f' a) (by simpa using hl) h5 h6 h

/-- Types that all stand below one context, each closed by a typed term. -/
theorem sub_types (hP : Inj.CtxOK X n Γ) {As : List Term} {Ξ : Ctx} {σ τ : Nat → Term} (h : SubEq X n Γ Ξ σ σ) (h1 : ∀ i, τ (i + As.length) = σ i)
    (h2 : ∀ (j : Nat) A, As[j]? = some A → J X n Γ (τ (As.length - 1 - j)) (τ (As.length - 1 - j)) (A.subst σ)) :
    SubEq X n Γ ((As.mapIdx fun j A => A.shift j 0).reverse ++ Ξ) τ τ := by
  have key : ∀ i A, ((As.mapIdx fun j A => A.shift j 0).reverse ++ Ξ)[i]? = some A → J X n Γ (τ i) (τ i) ((A.shift (i + 1) 0).subst τ) := by
    intro i A hA
    by_cases hi : i < As.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi)] at hA
      simp only [List.length_mapIdx, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
      obtain ⟨Y, hY, rfl⟩ := hA
      have h3 := h2 _ Y hY
      rw [show As.length - 1 - (As.length - 1 - i) = i by omega] at h3
      refine (congrArg (J X n Γ (τ i) (τ i)) ?_).mp h3
      rw [Term.shift0_subst, Term.shift0_subst]
      refine Term.subst_congr fun v => ?_
      rw [show v + (As.length - 1 - i) + (i + 1) = v + As.length by omega, h1]
    · rw [List.getElem?_append_right (by simpa using hi)] at hA
      simp only [List.length_reverse, List.length_mapIdx] at hA
      have h3 := h.left _ A hA
      rw [← h1, show i - As.length + As.length = i by omega] at h3
      refine (congrArg (J X n Γ (τ i) (τ i)) ?_).mp h3
      rw [Term.shift0_subst, Term.shift0_subst]
      refine Term.subst_congr fun v => ?_
      rw [← h1]; congr 1; omega
  exact ⟨hP, key, key, key⟩
end

section
variable (le : X.Le X') (R : TE.Ready X' Con) {at_ : Nat × Nat → Term} {Δ₀ : Cxt} {m : Nat} {σ : Nat → Term} (hσ : Closes at_ Δ₀ m σ)
include hσ

theorem Closes.lower {e : Nat} {Δ : Cxt} (h : Ext Δ₀ e Δ) {P : RRole → Prop} (hP : ∀ k, ¬ P (.type k)) {t : Tree} (ht : Δ.Only P t) :
    (tm ps t).subst (upn e σ) = Conn.lower m e (tm ps t) := by
  rw [Conn.lower]
  refine tm_agree fun i hi => ?_
  obtain ⟨ρ, h1, h2⟩ := ht i hi
  by_cases h3 : i < e
  · simp [upn_eq, h3]
  · have h4 : ¬ i - e < m := fun h4 => by
      obtain ⟨k, h5⟩ := hσ.low _ h4
      rw [← h.old, show e + (i - e) = i by omega, h1] at h5
      cases h5; exact hP _ h2
    rw [upn_eq, ite_eq_right h3, hσ.rest _ (Nat.le_of_not_lt h4), ite_eq_right h3]
    simp only [Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega

include le R

/-- **A field that meets its form, containers written out.** -/
theorem form_open {P : Ctx} {F : Nat → Nat → Option Tree} {o : Nat → List Tree → Prop} (hF : ∀ g s C, F g s = some C → ∃ n us, C = .const n us)
    (ho : ∀ g s C Ds, F g s = some C → o g Ds → ∃ Js, at_ (g + 1, s) = apps (tm ps C) Js ∧ Pts (Eqv X' ps.length P) (Ds.map fun t => (tm ps t).subst σ) Js) :
    ∀ {φ : DForm} {e : Nat} {Δ : Cxt} {t : Tree} {Ψ : Ctx} {γ k is}, Ext Δ₀ e Δ → Ψ.length = e →
      SubEq X' ps.length (Ψ ++ P) (ctxOf ps (Δ.map Prod.fst)) (upn e σ) (upn e σ) →
      φ.Holds (within Φ X) D ps (selfLevels ps) F o e Δ t → formS ps m e φ = some (γ, k, is) →
      Eqv X' ps.length (Ψ ++ P) ((tm ps t).subst (upn e σ)) (pis γ (apps ((at_ k).shift (e + γ.length) 0) is))
  | .const, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | .pi A φ, e, Δ, t, Ψ, γ, k, is, hx, hl, hm, ⟨b, h1, h2, h3⟩, h => by
    simp only [formS, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨γ', x⟩, h4, rfl, rfl⟩ := h
    have e1 := hσ.lower (ps := ps) hx (fun _ h => h) h2
    have h5 := eqv_sub le R hm h1.eq
    obtain ⟨l, -, h6, -⟩ := h1.sort
    have h7 : J X' ps.length (Ψ ++ P) _ _ _ := (h6.mono le).subst R.cl hm
    simp only [tm, Term.subst, e1] at h5 h7
    obtain ⟨l1, l2, h8, h9⟩ := h7.pi_inv R.cl hm.ctx
    have hm' := hm.up R.cl (A := tm ps A) (e1.symm ▸ h8) (e1.symm ▸ h8)
    rw [e1] at hm'
    obtain ⟨_, h10⟩ := form_open hF ho (φ := φ) (Ψ := lower m e (tm ps A) :: Ψ) (hx.snoc (A := A) (ρ := .plain) (fun _ => nofun)) (by simp [hl])
      (by simpa [ctxOf, upn] using hm') h3 h4
    have h11 := Eqv.at_ R (Γ := lower m e (tm ps A) :: (Ψ ++ P)) ⟨⟨_, h8⟩, hm.ctx⟩ ⟨_, h10⟩ h9
    refine Eqv.trans R hm.ctx h5 ⟨.sort (.imax l1 l2), ?_⟩
    have h12 := J.pi h8 h8 h11
    rw [show e + 1 + γ'.length = e + (γ'.length + 1) by omega] at h12
    exact h12
  | .recur k' is', e, Δ, t, Ψ, γ, k, is, hx, hl, hm, ⟨h1, h2⟩, h => by
    cases h
    have e1 : is'.map (fun t => (tm ps t).subst (upn e σ)) = is'.map fun t => lower m e (tm ps t) :=
      List.map_congr_left fun a ha => hσ.lower (ps := ps) hx (fun _ h => h) (h1 a ha)
    rcases h2 with ⟨i, h3, h4⟩ | ⟨g, s', C, Ds, rfl, h3, h4, h5⟩
    · have h6 := eqv_sub le R hm h4.eq
      simp only [tm_apps, tm, subst_apps, Term.subst, List.map_map] at h6
      refine (congrArg (Eqv _ _ _ _) ?_).mp h6
      have h7 : ¬ i < e := fun h => hx.new i k' h h3
      have h8 := hσ.type (i - e) k' (by rw [← hx.old, show e + (i - e) = i by omega]; exact h3)
      rw [upn_eq, ite_eq_right h7, h8.2, ← e1]; rfl
    · obtain ⟨Js, h6, h7⟩ := ho g s' C Ds h3 h4
      obtain ⟨n, us, rfl⟩ := hF g s' C h3
      obtain ⟨_, h8⟩ := eqv_sub le R hm h5.eq
      have e2 : (tm ps ((Tree.const n us).apps (Ds.map (·.lift e 0) ++ is'))).subst (upn e σ) =
          apps (tm ps (.const n us)) ((Ds.map fun t => (tm ps t).subst σ).map (·.shift e 0) ++ is'.map fun t => lower m e (tm ps t)) := by
        rw [tm_apps, subst_apps, ← e1, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
        congr 2
        refine List.map_congr_left fun a _ => ?_
        simp only [Function.comp_apply, tm_lift, Term.shift_eq_subst, Term.subst_subst]
        refine Term.subst_congr fun j => ?_
        simp only [Nat.not_lt_zero, ite_false, Term.subst, upn_eq, show ¬ j + e < e by omega, Nat.add_sub_cancel, Term.shift_eq_subst]
      rw [e2] at h8
      have h9 := (h8.regular R.cl hm.ctx).2.2
      obtain ⟨⟨_, h10⟩, h11⟩ := apps_args R.cl hm.ctx h9
      refine Eqv.trans R hm.ctx ⟨_, h8⟩ ?_
      rw [h6, shift_apps]
      simp only [pis, List.foldr, List.length_nil, Nat.add_zero]
      rw [← apps_append]
      refine ⟨_, Near.eq R (near_apps (.conv ⟨_, h10⟩) (.append ?_ (.refl fun a ha => ?_))) hm.ctx h9⟩
      · refine h7.map fun a a' ⟨_, h⟩ => ?_
        have h13 := h.subst R.cl (SubEq.wk R.cl hm.ctx)
        rw [← TE.shift_wk, ← TE.shift_wk, hl] at h13
        exact .conv ⟨_, h13⟩
      · obtain ⟨_, h12⟩ := h11 a (List.mem_append_right _ ha)
        exact .conv ⟨_, h12⟩

end

end Soulgem.Conn
