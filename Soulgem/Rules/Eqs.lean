module

public import Soulgem.Rules.CtVal

/-! The equations of projections and of eta hold for the values. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E E' : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {I : Itp} {L : Literal → D}

theorem IOK.mono (h : IOK E' S I L v) (hE : E.Le E') : IOK E S I L v :=
  ⟨fun c hc ls ls' hl => h.const_eq c (hE.consts _ hc) ls ls' (hl.le hE), fun c hc ls hl => h.const_coh c (hE.consts _ hc) ls (hl.le hE), fun c hc ls hl => h.const_ty c (hE.consts _ hc) ls (hl.le hE), h.lit,
    fun q hq ls h1 h2 h3 => h.eqn q (hE.eqns _ hq) ls h1 h2 (hE.ht ▸ h3.mono hE.bud), fun p hp ls as x s ρ σ h1 h2 h3 => h.proj p (hE.projections _ hp) ls as x s ρ σ h1 h2 (hE.ht ▸ h3.mono hE.bud)⟩

/-- The values of an equation's sides are equal. -/
def EqnC (E : Sig) (S : Sys E₀ n) (v : Nat → Nat) (I : Itp) (L : Literal → D) (q : Eqn) : Prop := ∀ ls, ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → FitsIn (E.H.q q) E.M ls → ∀ ρ σ, val S I L v (q.lhs.instL ls) ρ σ = val S I L v (q.rhs.instL ls) ρ σ

/-- Functions are equal when they agree on typed arguments. -/
theorem EqnC.lams (hS : Closed E S) (hI : IOK E S I L v) (hE : SigOK E) {q : Eqn} {Θ : Tele} {l r : Term} (h1 : q.lhs = lams Θ l) (h2 : q.rhs = lams Θ r) {k : Nat} (hk : ∀ j, E.H.q q j → j = k) (hΘ : IsTel (E.at k) q.univs [] Θ)
    (h : ∀ ls, ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → Fits k E.M ls → LvCtx E n (Tele.instL Θ ls).reverse Θ.reverse ls ls → ∀ ρ σ, EnvOK S I L v (Tele.instL Θ ls).reverse ρ σ σ →
      val S I L v (l.instL ls) ρ σ = val S I L v (r.instL ls) ρ σ) : EqnC E S v I L q := by
  intro ls hl hs ⟨j, hj, hf⟩ ρ σ
  obtain rfl := hk j hj
  have h3 := hΘ.instL hE.closed hE.lev hl hs hs .rfl hf .nil
  rw [h1, h2, lams_instL, lams_instL, val_lams, val_lams]
  have h4 := h3.2
  simp only [List.append_nil] at h4
  -- equal closing terms on both sides
  have key : ∀ {Δ : Tele} {Γ : Ctx} {f g : Bdy} {ρ : Nat → D} {σ : Nat → Term}, IsTel E n Γ Δ → EnvOK S I L v Γ ρ σ σ →
      (∀ {ρ σ}, EnvOK S I L v (Δ.reverse ++ Γ) ρ σ σ → f ρ σ = g ρ σ) → Lams S I L v Δ f ρ σ = Lams S I L v Δ g ρ σ := by
    intro Δ
    induction Δ with
    | nil => exact fun _ h h' => h' h
    | cons A Δ ih =>
      intro Γ f g ρ σ ⟨⟨_, hA⟩, hΔ⟩ hρ hf
      simp only [Lams]
      refine Lam_congr fun z d hz => D.ext fun t => exists_congr fun u => and_congr_right fun hu => ?_
      rw [ih hΔ (V.at hS hA (sound hS hI hE.closed hA) hρ hu hz) (by rw [← rev_cons]; exact hf)]
  exact key h3.1.tel .nil fun h5 => h ls hl hs hf h4 _ _ (by simpa using h5)
end

section
variable {E₀ E E₁ E₂ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {C : CtD}

/-- A constructor with its value, over a signature `E₂` that has it. -/
structure CtS (E E₁ E₂ : Sig) (S : Sys E₀ n) (v : Nat → Nat) (K : Itp) (C : CtD) : Prop where
  ct : CtOK E C
  ty : TyS E E₁ S C.T
  prj : PrjEq E₁ C
  mem : (C.dc S v).const ∈ E₂.consts
  sig : SigOK E₂
  le : E.Le E₂
  le₁ : E₂.Le E₁
  ok : IOK E₂ S K (litV S K v) v
  tval : TyVal S v K C.T
  cval : DVal S v K (C.dc S v)
  bud : E₂.M = E.M

variable {K : Itp} (h : CtS E E₁ E₂ S v K C) {ls : List Level} (hl : LvOK E n C.const ls)
include h hl

/-- The value of a constructor at typed arguments. -/
theorem CtS.val {Γ : Ctx} {τ : Nat → Term} {bs : List Term} (hA : Args E₂ n Γ τ (Tele.instL C.tele ls) bs bs) {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S K (litV S K v) v Γ ρ σ σ) :
    Inj.val S K (litV S K v) v (apps (.const C.name ls) bs) ρ σ = C.body S v ls (pushes (fun _ => bot) (bs.map fun b => Inj.val S K (litV S K v) v b ρ σ)) (pushes .var (bs.map (·.subst σ))) := by
  have hS : Closed E₂ S := h.ty.cl.mono h.le₁
  have hI := h.ok.mono h.le
  have h0 := (h.ct.tel.mono (h.le.at (Nat.le_refl _))).instL h.sig.closed h.sig.lev hl.1 hl.2 hl.2 .rfl (hl.3.mono h.le.bud) .nil
  obtain ⟨h1, h2, h3, h4⟩ := hA.good₀ hS h.ok h.sig.closed h0.1.tel hρ
  have hd := h.ct.dcok h.ty.sig h.ty.cl' (v := v) (fun _ => True)
  obtain ⟨h5, h6⟩ := h.cval.app hd trivial h.sig hS h.ok h.mem h.le hl h2 (by show _ = C.tele.length; simpa using h1) h3
  have h4' : ret S K (litV S K v) v (Tele.instL (C.dc S v).tele ls) (fun _ => bot) .var (bs.map fun b => (Inj.val S K (litV S K v) v b ρ σ, b.subst σ)) = _ := h4
  rw [h4'] at h5 h6
  rw [val_apps]
  refine Eq.trans h6 ?_
  have h7 := h.ct.body_ret h.ty h.prj (h.le₁.consts _ h.mem) hl hI h.tval (xs := bs.map fun b => Inj.val S K (litV S K v) v b ρ σ) (us := bs.map (·.subst σ))
    (by simpa using h1) (by simpa using h1) (by exact h5)
  rw [List.map_map]
  exact h7

/-- A field below the level of a structure that is a proposition has the empty value. -/
theorem CtS.fld_bot (h0 : (C.T.level.inst ls).eval v = 0) {Fs : Tele} (hF : C.T.fields = some Fs) {ρ : Nat → D} {σ : Nat → Term}
    (hρ : EnvOK S K (litV S K v) v (Tele.instL C.tele ls).reverse ρ σ σ) {i : Nat} (hi : i < Fs.length) : ρ (Fs.length - 1 - i) = bot := by
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  have hA := List.getElem?_eq_getElem hi
  obtain ⟨l, h1, h2⟩ := h.ty.fld_ty (h.ct.tlv hl) (h.ct.tlv hl) .rfl hF (h.ct.tfit hl (by simp [hF])) (v := v) hA
  have hd : (Tele.instL C.tele ls).reverse = (Tele.instL (Fs.drop i) ls).reverse ++ ((Tele.instL (Fs.take i) ls).reverse ++ (Tele.instL C.T.params ls).reverse) := by
    rw [← List.append_assoc, ← List.reverse_append, ← List.reverse_append, CtD.tele, hf]
    simp only [Tele.instL, ← List.map_append, List.take_append_drop]
  have h3 := (hd ▸ hρ).drop
  have h4 := (sound h.ty.cl' (h.ok.mono h.le) h.ty.sig.closed h1 h3).ret
  simp only [Inj.val, R_srtC, h2 h0] at h4
  have h5 := hρ.ok (Fs.length - 1 - i) (Fs[i].instL ls) (by
    rw [List.getElem?_reverse (by simp [CtD.tele, hf]; omega)]
    simp only [Tele.instL, CtD.tele, hf, List.length_map, List.length_append, List.getElem?_map]
    rw [List.getElem?_append_right (by omega), show C.T.params.length + Fs.length - 1 - (Fs.length - 1 - i) - C.T.params.length = i by omega, hA]; rfl)
  rw [val_shift0] at h5
  have e : (Tele.instL (Fs.drop i) ls).reverse.length = Fs.length - 1 - i + 1 := by simp; omega
  rw [e] at h4
  rw [← h5]
  exact R_prop (lev_ok h4)

/-- The equation of a projection. -/
theorem CtS.prj_eq {Fs : Tele} (hF : C.T.fields = some Fs) {i : Nat} (hi : i < Fs.length) {ρ : Nat → D} {σ : Nat → Term}
    (hρ : EnvOK S K (litV S K v) v (Tele.instL C.tele ls).reverse ρ σ σ) (hA : Args E₂ n (Tele.instL C.tele ls).reverse (fun i => .var (i + C.tele.length)) (Tele.instL C.tele ls) (vars C.tele.length 0) (vars C.tele.length 0)) :
    Inj.val S K (litV S K v) v (.proj C.T.name i (apps (.const C.name ls) (vars C.tele.length 0))) ρ σ = ρ (Fs.length - 1 - i) := by
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  show fldC i _ = _
  rw [h.val hl hA hρ]
  by_cases h0 : (C.T.level.inst ls).eval v = 0
  · rw [h.fld_bot hl h0 hF hρ hi]
    have : C.T.kind v E₀.M ls = .prop := by unfold TyD.kind; rw [ite_eq_left h0]
    simp only [CtD.body, this]; rfl
  · have hk : C.T.kind v E₀.M ls = .struct := by unfold TyD.kind; rw [ite_eq_right h0]; exact ite_eq_left ⟨by simp [hF], h.ty.bud ▸ (h.ct.tfit hl (by simp [hF]))⟩
    simp only [CtD.body, hk]
    rw [fldC_vals (by rw [hf]; exact hi), hf]
    have hj : Fs.length - 1 - i < C.tele.length := by simp only [CtD.tele, hf, List.length_append]; omega
    rw [pushes_get, ← List.map_reverse, List.getElem?_map, vars_rev hj]; rfl

/-- The equation of eta. -/
theorem CtS.eta_eq {Fs : Tele} (hF : C.T.fields = some Fs) {ρ : Nat → D} {σ : Nat → Term} {xs : List D} {us : List Term} (hx : xs.length = C.T.params.length) (hu : us.length = C.T.params.length)
    (e1 : (fun i => ρ (i + 1)) = pushes (fun _ => bot) xs) (e2 : (fun i => σ (i + 1)) = pushes .var us)
    (hρ : EnvOK S K (litV S K v) v (C.T.over ls :: (Tele.instL C.T.params ls).reverse) ρ σ σ)
    (hA : Args E₂ n (C.T.over ls :: (Tele.instL C.T.params ls).reverse) (fun i => .var (i + (C.T.params.length + 1))) (Tele.instL C.tele ls) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) Fs.length) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) Fs.length)) :
    Inj.val S K (litV S K v) v (apps (.const C.name ls) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) Fs.length)) ρ σ = ρ 0 := by
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  have hI := h.ok.mono h.le
  have hd : EnvOK S K (litV S K v) v (Tele.instL C.T.params ls).reverse (fun i => ρ (i + 1)) (fun i => σ (i + 1)) fun i => σ (i + 1) := EnvOK.drop (Δ := [_]) hρ
  have hv := h.ty.over_val (h.ct.tlv hl) hF hI h.tval hx hu (by rw [← e1, ← e2]; exact hd)
  rw [← e1, ← e2] at hv
  have h1 := hρ.ok 0 _ rfl
  rw [val_shift0, hv, shift0_subst] at h1
  have h2 := hρ.coh 0 _ rfl
  rw [h.val hl hA hρ]
  by_cases h0 : (C.T.level.inst ls).eval v = 0
  · have hk : C.T.kind v E₀.M ls = .prop := by unfold TyD.kind; rw [ite_eq_left h0]
    rw [← h1]
    simp only [CtD.body, TyD.code, hk]; exact R_propC.symm
  · have hk : C.T.kind v E₀.M ls = .struct := by unfold TyD.kind; rw [ite_eq_right h0]; exact ite_eq_left ⟨by simp [hF], h.ty.bud ▸ (h.ct.tfit hl (by simp [hF]))⟩
    obtain ⟨h3, h4⟩ := (h.ty.code_struct (h.ct.tlv hl) hF (h.ct.tfit hl (by simp [hF])) hI hd h0 h2).1 h1
    simp only [CtD.body, hk]
    have hfl {i : Nat} (hi : i < Fs.length) : pushes (fun _ => bot) ((vars C.T.params.length 1 ++ prjs C.T.name (.var 0) Fs.length).map fun b => Inj.val S K (litV S K v) v b ρ σ) (C.fields.length - 1 - i) = fldC i (ρ 0) := by
      rw [List.map_append, pushes_append]
      have e : (prjs C.T.name (.var 0) Fs.length).map (fun b => Inj.val S K (litV S K v) v b ρ σ) = flds' (ρ 0) Fs.length := by simp only [prjs, flds', List.map_map]; rfl
      rw [e, hf, show Fs.length - 1 - i = (flds' (ρ 0) Fs.length).length - 1 - i by simp [flds']]
      exact pushes_at (by simp only [flds', List.getElem?_map, List.getElem?_range hi]; rfl)
    refine D.ext fun t => ⟨?_, fun ht => ?_⟩
    · rintro ⟨i, u, rfl, hi, h5⟩
      rw [hfl (hf ▸ hi)] at h5; exact h5
    · obtain ⟨i, u, rfl⟩ := h3 t ht
      by_cases hi : i < Fs.length
      · exact ⟨i, u, rfl, hf ▸ hi, by rw [hfl hi]; exact ht⟩
      · have h5 := h4 i
        have h6 : scodB S v K C.T ls Fs i (fun i => ρ (i + 1)) (fun i => σ (i + 1)) (ρ 0) (S.cls ((C.T.over ls).subst fun i => σ (i + 1)) (σ 0)) = bot :=
          D.ext fun t => ⟨fun ⟨_, _, A, h, _⟩ => (by rw [List.getElem?_eq_none (by omega)] at h; cases h), False.elim⟩
        have h7 : fldC i (ρ 0) = bot := by
          rw [← h5]; exact (congrArg (R S.ops · _ _) h6).trans R_bot
        exact (congrFun h7 u ▸ ht : (bot : D) u).elim
end
end Inj
