module

public import Soulgem.Rules.TRecA

/-! The projections of an element of a family, and the arguments of its constructors, at the parameters of the host. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits blockKey)

theorem _root_.Inj.TelEq.mono {E E' : Sig} (hs : E.Le E') {n : Nat} {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, TelEq E n Γ Δ Δ' → TelEq E' n Γ Δ Δ' := by
  induction Δ with
  | nil => intro Δ' _ h; cases Δ' with | nil => trivial | cons => exact h.elim
  | cons A Δ ih => intro Δ' _ h; cases Δ' with | nil => exact h.elim | cons => exact ⟨h.1.imp fun _ h => ⟨h.1.mono hs, h.2.mono hs⟩, ih h.2⟩

theorem _root_.Inj.TelEq.lift {E : Sig} (hE : SigOK E) {m n : Nat} (hm : m ≤ n) {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, CtxOK E m Γ → TelEq E m Γ Δ Δ' → TelEq E n Γ Δ Δ' := by
  have up {Γ : Ctx} {e e' A : Term} (hΓ : CtxOK E m Γ) (h : J E m Γ e e' A) : J E n Γ e e' A := J.lift (E := E) (k := E.M) hE.closed hE.lev hm (Nat.le_refl _) hΓ h
  induction Δ with
  | nil => intro Δ' _ _ h; cases Δ' with | nil => trivial | cons => exact h.elim
  | cons A Δ ih => intro Δ' Γ hΓ h; cases Δ' with
    | nil => exact h.elim
    | cons => exact ⟨h.1.imp fun _ h => ⟨up hΓ h.1, up hΓ h.2⟩, ih (Γ := A :: Γ) ⟨h.1.imp fun _ h => h.1, hΓ⟩ h.2⟩

section
variable {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con)
include hB

theorem le_F₁ : (F₀ (bsg H E B) B).Le (bsg H (.induct B :: E) B) := le_addEq.trans (same_F hB.bj).1
theorem le_E₃ : (E₃ (bsg H E B) B).Le (bsg H (.induct B :: E) B) := le_addPj.trans (le_F₁ hB)
theorem le_E₂ : (E₂ (bsg H E B) B).Le (bsg H (.induct B :: E) B) := le_axs.trans (le_E₃ hB)
theorem le_E₁ : (E₁ (bsg H E B) B).Le (bsg H (.induct B :: E) B) := le_axs.trans (le_E₂ hB)

variable {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : Host H E B f ls Ds B₀ g)
include h

theorem Host.par_ok : IsTel ((E₁ (bsg H E B) B).at (H g.name + 2)) B₀.univs [] B₀.params := by
  obtain ⟨_, h1⟩ := hB.g₁.typed _ h.con
  have hc := hB.r₁.cl.at (M := H g.name + 2)
  cases hp : B₀.params with
  | nil => trivial
  | cons A Δ =>
    have h1' : J ((E₁ (bsg H E B) B).at (H g.name + 2)) B₀.univs [] (pis B₀.params (B₀.famType g)) (pis B₀.params (B₀.famType g)) _ := h1
    rw [hp] at h1'
    exact (pis_inv hc (Γ := []) trivial h1' nofun).1

theorem Host.dlen : Ds.length = B₀.params.length := by simpa using h.args.length.1

variable {Ω : Sig} (hΩ : SigOK Ω) (hle : (E₁ (bsg H E B) B).Le Ω) {n : Nat} (hn : B.univs ≤ n) {Γ : Ctx} {ρ : Nat → Term} (hρ : SubEq Ω n Γ B.params.reverse ρ ρ)
include hΩ hle hn hρ

/-- The parameters of the host in a context over the parameters of the block. -/
theorem Host.par {σ : Nat → Term} : Args Ω n Γ σ (B₀.params.map (·.instL ls)) (Ds.map (·.subst ρ)) (Ds.map (·.subst ρ)) := by
  have h1 := (Args.lift (E := Ω) (k := Ω.M) hΩ hn (Nat.le_refl _) ((params_ctx hB.bj hB.g₁).mono hle) (h.args.mono hle)).subst hΩ.closed hρ
  refine h1.closedW (k := 0) (fun i A hA => ?_) nofun
  rw [List.getElem?_map] at hA
  obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.1 hA
  exact below_instL.2 ((h.par_ok hB).belowL hB.r₁.cl.at i A' hA').1

/-- The fields of the family are the fields of the host's constructor. -/
theorem Host.fields_iff {i : Nat} {c c₀ : Ctor} (hc : f.ctors[i]? = some c) (hc₀ : g.ctors[i]? = some c₀) {as : List Term} :
    Args Ω n Γ ρ (B.types c) as as ↔ Args Ω n Γ (pushes ρ (Ds.map (·.subst ρ))) ((B₀.types c₀).map (·.instL ls)) as as := by
  have h1 := Args.telEq hΩ.closed hρ (TelEq.lift hΩ hn ((params_ctx hB.bj hB.g₁).mono hle) ((h.ctor i c c₀ hc hc₀).2.mono hle)) (as := as)
  rw [h1]
  have e : cmp (pushes .var Ds) ρ = pushes ρ (Ds.map (·.subst ρ)) := pushes_cmp
  exact ⟨fun h => e ▸ h.telS', fun h => Args.telS (e ▸ h)⟩

omit hle in
/-- The projections of an element. -/
theorem Host.recArgs (hle' : (bsg H (.induct B :: E) B).Le Ω) (hp : g.hasProj) {i : Nat} {c c₀ : Ctor} (hc : f.ctors[i]? = some c) (hc₀ : g.ctors[i]? = some c₀) {s : Term}
    (hs : J Ω n Γ s s ((f.at B f.name).subst ρ)) : Args Ω n Γ ρ (B.types c) (prjs f.name s c.fields.length) (prjs f.name s c.fields.length) := by
  have hle := (le_E₁ hB).trans hle'
  have hcl := hΩ.closed
  obtain ⟨E', t', Con', hB₀, h0⟩ := h.blk hB
  have hc₀m := List.mem_of_getElem? hc₀
  let k := H (blockKey B₀) + 2
  have hs₀ : (F₀ (bsg H E' B₀) B₀).Le (Ω.at k) := ((le_F₁ hB₀).trans (h0 k)).trans (hle'.at (M := k) (M' := k) (Nat.le_refl _))
  have hF := (full₀ hB₀.bj hB₀.g₁ hB₀.n₁ h.mem hp hc₀m).mono hs₀ hΩ.at
  have hS := hF.toStruct
  have hkl := hcl.at (M := k)
  have hΓ₀ : CtxOK (Ω.at k) B₀.univs (g.at B₀ g.name :: B₀.params.reverse) := ⟨⟨_, hS.ty⟩, hS.pctx⟩
  have hw := SubEq.wk hkl (Δ := [g.at B₀ g.name]) (Γ := B₀.params.reverse) hΓ₀
  have hv := (SubEq.id hkl hΓ₀).left 0 _ rfl
  rw [LeanRules.Term.subst_var, shift_wk] at hv
  have h1 := prjs_args hS (Nat.le_refl _) hF.below hw hv
  rw [List.take_of_length_le (by rw [types_length]; exact Nat.le_refl _)] at h1
  have hsc : ∀ l ∈ ls, l.Scoped n := fun l hl => Level.Scoped.mono (h.sc l hl) hn
  have hft := h.cfit.mono hle'.bud
  have h2 := h1.instL (E := Ω) (n := n) hΩ h.len hsc hft (lvCtx hΩ.closed hΩ.lev h.len hsc hsc .rfl hft hΓ₀)
  have hD := h.par hB hΩ hle hn hρ (σ := .var)
  have hl := h.dlen hB
  have hs' : J Ω n Γ s s (((g.at B₀ g.name).instL ls).subst (pushes .var (Ds.map (·.subst ρ)))) := by
    have e : ((g.at B₀ g.name).instL ls).subst (pushes .var (Ds.map (·.subst ρ))) = (f.at B f.name).subst ρ := by
      have := lst_pushes (as := Ds.map (·.subst ρ)) (σ := .var)
      rw [List.length_map, hl] at this
      rw [hS.own |> own_at, instL_apps, subst_apps, lst_instL, lst_subst, show cmp .var (pushes .var (Ds.map (·.subst ρ))) = pushes .var (Ds.map (·.subst ρ)) from rfl, this, h.hat, subst_apps, h.name]
      simp only [Term.instL, Term.subst]
      rw [show (Level.params B₀.univs).map (·.inst ls) = ls from h.len ▸ params_inst rfl]
    rw [e]; exact hs
  have hΓ : CtxOK Ω n Γ := hρ.ctx
  have h3 : SubEq Ω n Γ ((g.at B₀ g.name :: B₀.params.reverse).map (·.instL ls)) (push s (pushes .var (Ds.map (·.subst ρ)))) (push s (pushes .var (Ds.map (·.subst ρ)))) := by
    have h4 : SubEq Ω n Γ [] .var .var := ⟨hΓ, nofun, nofun, nofun⟩
    have h5 := h4.pushes hD
    have h6 := h5.pushes (Δ := [(g.at B₀ g.name).instL ls]) (.one hs')
    simp only [List.map_cons, List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil] at h6
    exact h6
  have h7 := h2.subst hcl h3
  have e1 : cmp (fun i => (wk [g.at B₀ g.name].length i).instL ls) (push s (pushes .var (Ds.map (·.subst ρ)))) = pushes .var (Ds.map (·.subst ρ)) := rfl
  have e2 : (((prjs g.name (.var 0) c₀.fields.length).map (·.instL ls)).map (·.subst (push s (pushes .var (Ds.map (·.subst ρ)))))) = prjs f.name s c.fields.length := by
    have hcn : c.fields.length = c₀.fields.length := by
      have := (h.ctor i c c₀ hc hc₀).2.length
      simpa [types_length, telS_length] using this
    rw [hcn, ← h.name]; simp only [prjs, List.map_map]; rfl
  rw [e1, e2] at h7
  refine (h.fields_iff hB hΩ hle hn hρ hc hc₀).2 ?_
  -- the fields do not see beyond the parameters
  have ht := (struct₁ hB₀.bj hB₀.g₁ h.mem hp hc₀m).tele
  refine h7.closedW (k := B₀.params.length) (fun i A hA => ?_) fun i hi => pushes_base (by simpa [hl] using hi)
  rw [List.getElem?_map] at hA
  obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.1 hA
  have := (ht.belowL hB₀.r₁.cl i A' hA').1
  rw [List.length_reverse] at this
  exact below_instL.2 this
end
end TE
