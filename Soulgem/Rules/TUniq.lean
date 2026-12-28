module

public import Soulgem.Rules.TBase

/-! Unique types from injectivity. `Gen` types a term by its shape; its types are determined up to equality. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits eval_of equiv_of)

variable {E : Sig} {n : Nat}

theorem eqUp_instL {ls ls' : List Level} (hq : LevelsEquiv ls ls') {t : Term} : (t.instL ls).EqUpToLevels (t.instL ls') := by
  induction t with
  | var | lit => rfl
  | sort l => exact LevelsEquiv.inst (us := [l]) .rfl hq
  | const c us => exact ⟨rfl, LevelsEquiv.inst .rfl hq⟩
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact ⟨i1, i2⟩
  | letE _ _ _ i1 i2 i3 => exact ⟨i1, i2, i3⟩
  | proj _ _ _ i1 => exact ⟨rfl, rfl, i1⟩

/-- Typing by the shape of the term. -/
inductive Gen (E : Sig) (n : Nat) : Ctx → Term → Term → Prop
  | var {Γ i A T} : Γ[i]? = some A → TyEq E n Γ (A.shift (i + 1) 0) T → J E n Γ (.var i) (.var i) T → Gen E n Γ (.var i) T
  | sort {Γ l T} : l.Scoped n → Within l E.M → TyEq E n Γ (.sort (.succ l)) T → Gen E n Γ (.sort l) T
  | const {Γ c k ls T} : c ∈ E.consts → c.name = k → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → Fits (E.H.c c.name) E.M ls → TyEq E n Γ (c.type.instL ls) T → Gen E n Γ (.const k ls) T
  | app {Γ f a A C T} : Gen E n Γ f (.pi A C) → J E n Γ f f (.pi A C) → Gen E n Γ a A → J E n Γ a a A → TyEq E n Γ (C.inst a) T → Gen E n Γ (.app f a) T
  | lam {Γ A b C l l' T} : Gen E n Γ A (.sort l) → J E n Γ A A (.sort l) → J E n (A :: Γ) C C (.sort l') → J E n (A :: Γ) b b C → Gen E n (A :: Γ) b C →
      TyEq E n Γ (.pi A C) T → Gen E n Γ (.lam A b) T
  | pi {Γ A C l l' T} : Gen E n Γ A (.sort l) → J E n Γ A A (.sort l) → Gen E n (A :: Γ) C (.sort l') → J E n (A :: Γ) C C (.sort l') → TyEq E n Γ (.sort (.imax l l')) T → Gen E n Γ (.pi A C) T
  | letE {Γ A e b l T} : Gen E n Γ A (.sort l) → J E n Γ A A (.sort l) → Gen E n Γ e A → J E n Γ e e A → Gen E n Γ (b.inst e) T → Gen E n Γ (.letE A e b) T
  | proj {Γ p S i s ls Ps l T} : p ∈ E.projections → p.typeName = S → p.index = i → ls.length = p.univs → FitsIn (E.H.p p) E.M ls → Gen E n Γ s (apps (.const p.typeName ls) Ps) →
      J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l) → J E n Γ s s (apps (.const p.typeName ls) Ps) →
      TyEq E n Γ (Projection.at p ls Ps s) T → Gen E n Γ (.proj S i s) T
  | projP {Γ p S i s ls Ps T} : PUse E p ls → J E n [] (p.type.instL ls) (p.type.instL ls) (p.family.instL ls) →
      p.typeName = S → p.index = i → Gen E n Γ s (apps (.const p.typeName ls) Ps) →
      J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort .zero) → J E n Γ s s (apps (.const p.typeName ls) Ps) →
      J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p.pj ls Ps) (Projection.over p.pj ls Ps) (.sort .zero) →
      TyEq E n Γ (Projection.at p.pj ls Ps s) T → Gen E n Γ (.proj S i s) T
  | lit {Γ l T} : Gen E n Γ l.expand T → J E n Γ l.expand l.expand T → Gen E n Γ (.lit l) T

/-- What unique types follow from. -/
structure Ready (E : Sig) (Con : TyD → Prop) : Prop where
  typed : TypedSig E
  inj : Inject E Con
  con : ∀ p ∈ E.projections, ∃ T, Con T ∧ T.name = p.typeName ∧ T.const ∈ E.consts
  prf : ∀ p ∈ E.prf, PrfOK E p
  conP : ∀ p ∈ E.prf, ∃ T, Con T ∧ T.name = p.typeName ∧ T.const ∈ E.consts ∧ T.level.AlwaysProp
  prjP : ∀ p ∈ E.prf, ∀ q ∈ E.prf, p.typeName = q.typeName → p.index = q.index → p = q
  disj : ∀ p ∈ E.projections, ∀ q ∈ E.prf, p.typeName = q.typeName → p.index = q.index → False

variable {Con : TyD → Prop} (hR : Ready E Con)
include hR

theorem Ready.cl : ClosedEnv E := hR.typed.sig.closed

/-- A projection of equal structures has equal types. -/
theorem Ready.proj_cong {p : Projection} (hp : p ∈ E.projections) {Γ : Ctx} (hΓ : CtxOK E n Γ) {ls ls' : List Level} {Ps Ps' : List Term} {u u' : Term} {l : Level}
    (hl : ls.length = p.univs) (hf : FitsIn (E.H.p p) E.M ls) (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls') Ps') (.sort l)) (hu : J E n Γ u u' (apps (.const p.typeName ls) Ps)) :
    ∃ l', J E n Γ (Projection.at p ls Ps u) (Projection.at p ls' Ps' u') (.sort l') := by
  have hE := hR.cl
  obtain ⟨c, hc, D, w, a, e1, e2, e3, h1⟩ := hR.typed.fam p hp
  obtain ⟨k, hk, hf⟩ := hf
  obtain ⟨hq, ha⟩ := hR.inj.struct hR.typed hR.con hΓ hp hc e1 e3 (by rw [e1]; exact h)
  have hs := all_apps.1 h.levels.1
  have hs' := all_apps.1 h.levels.2.1
  have h2 := (J.lv (n := n) hE hR.typed.sig.lev hl hs.1 hs'.1 hq hf (Γ := []) trivial (h1 k hk)).anywhere hE (Γ := Γ)
  rw [pis_instL] at h2
  have hk := ha.length.1
  have e4 : Tele.instL (D ++ [apps (.const c.name (Level.params p.univs)) (vars D.length 0)]) ls = Tele.instL D ls ++ [apps (.const c.name ls) (vars D.length 0)] := by
    simp only [Tele.instL, List.map_append, List.map_cons, List.map_nil, instL_apps, vars_instL, Term.instL, params_inst hl]
  have h7 : Args E n Γ .var (Tele.instL (D ++ [apps (.const c.name (Level.params p.univs)) (vars D.length 0)]) ls) (Ps ++ [u]) (Ps' ++ [u']) := by
    rw [e4]
    refine ha.append (.one ?_)
    have : D.length = Ps.length := by simpa using hk.symm
    rw [subst_apps, this, vars_pushes, e1]; exact hu
  exact ⟨_, apps_ty hE hΓ (B := .sort _) (by rw [subst_var]; exact h2) h7⟩

/-- The premise of the rule for a projection. -/
theorem Ready.proj_over {p : Projection} (hp : p ∈ E.projections) {Γ : Ctx} (hΓ : CtxOK E n Γ) {ls : List Level} {Ps : List Term} {l : Level}
    (hl : ls.length = p.univs) (hf : FitsIn (E.H.p p) E.M ls) (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l)) :
    ∃ l', J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p ls Ps) (Projection.over p ls Ps) (.sort l') := by
  have hE := hR.cl
  have w := h.weaken hE (B := apps (.const p.typeName ls) Ps)
  have hΓ' : CtxOK E n (apps (.const p.typeName ls) Ps :: Γ) := ⟨⟨_, h⟩, hΓ⟩
  have hsh : (apps (.const p.typeName ls) Ps).shift 1 0 = apps (.const p.typeName ls) (Ps.map (·.shift 1 0)) := by rw [shift_wk1, subst_apps]; simp only [← shift_wk1]; rfl
  have v : J E n (apps (.const p.typeName ls) Ps :: Γ) (.var 0) (.var 0) ((apps (.const p.typeName ls) Ps).shift 1 0) := .var (i := 0) rfl w
  rw [hsh] at v w
  exact hR.proj_cong hp hΓ' hl hf w v

omit hR in
theorem apps_ne_sort {as : List Term} : ∀ {f : Term} {l : Level}, (∀ l, f ≠ .sort l) → apps f as ≠ .sort l := by
  induction as with
  | nil => exact fun h => h _
  | cons a as ih => exact fun _ => ih nofun

theorem TyEq.ren {Γ Δ : Ctx} {A A' : Term} {σ : Nat → Term} (h : TyEq E n Δ A A') (hs : Ren Γ Δ σ) : TyEq E n Γ (A.subst σ) (A'.subst σ) := by
  rcases h with ⟨_, h⟩ | ⟨_, _, rfl, rfl, h⟩
  · exact .inl ⟨_, h.ren hR.cl hs⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩

theorem Gen.ren {Δ : Ctx} {e A : Term} (h : Gen E n Δ e A) : ∀ {Γ : Ctx} {σ : Nat → Term}, Ren Γ Δ σ → Gen E n Γ (e.subst σ) (A.subst σ) := by
  have hE := hR.cl
  induction h with
  | var h h1 h0 =>
    intro Γ σ hs
    obtain ⟨j, A', h2, h3, h4⟩ := hs _ _ h
    have := h1.ren hR hs
    have h0 := h0.ren hE hs
    rw [← h4] at this
    simp only [Term.subst, h2] at h0 ⊢; exact .var h3 this h0
  | sort h h' h1 => exact fun hs => .sort h h' (h1.ren hR hs)
  | const h h2 h3 h4 h5 h1 => intro Γ σ hs; have := h1.ren hR hs; rw [hE.const _ h] at this; exact .const h h2 h3 h4 h5 this
  | app _ h _ h2 h1 i1 i2 => intro Γ σ hs; have := h1.ren hR hs; rw [inst_subst] at this; exact .app (i1 hs) (h.ren hE hs) (i2 hs) (h2.ren hE hs) this
  | lam _ h h2 h3 _ h1 i0 ih => exact fun hs => .lam (i0 hs) (h.ren hE hs) (h2.ren hE hs.up) (h3.ren hE hs.up) (ih hs.up) (h1.ren hR hs)
  | pi _ h _ h2 h1 i1 i2 => exact fun hs => .pi (i1 hs) (h.ren hE hs) (i2 hs.up) (h2.ren hE hs.up) (h1.ren hR hs)
  | letE _ h _ h' _ i1 i2 ih => intro Γ σ hs; have := ih hs; rw [inst_subst] at this; exact .letE (i1 hs) (h.ren hE hs) (i2 hs) (h'.ren hE hs) this
  | proj h h2 h3 h7 h8 _ h5 h6 h1 ih =>
    intro Γ σ hs
    have a := ih hs; have b := h5.ren hE hs; have c := h6.ren hE hs; have d := h1.ren hR hs
    rw [at_subst hE h] at d
    rw [subst_apps] at a b c
    exact .proj h h2 h3 h7 h8 a b c d
  | projP h h0 e1 e2 _ h5 h6 ho h1 ih =>
    intro Γ σ hs
    have a := ih hs; have b := h5.ren hE hs; have c := h6.ren hE hs; have d := h1.ren hR hs
    have o := ho.ren hE hs.up
    rw [at_substP (hE.prf _ h.mem)] at d
    rw [over_upP (hE.prf _ h.mem)] at o
    rw [subst_apps] at a b c o
    exact .projP h h0 e1 e2 a b c o d
  | lit _ h ih => intro Γ σ hs; have := ih hs; have h := h.ren hE hs; rw [expand_subst] at this h; exact .lit this h

/-- A typed substitution of terms that are typed by their shape. -/
structure GenSub (E : Sig) (n : Nat) (Γ Δ : Ctx) (σ : Nat → Term) : Prop where
  sub : SubEq E n Γ Δ σ σ
  gen : ∀ i A, Δ[i]? = some A → Gen E n Γ (σ i) ((A.shift (i + 1) 0).subst σ)

theorem Gen.weaken {Γ : Ctx} {e A C : Term} (h : Gen E n Γ e A) : Gen E n (C :: Γ) (e.shift 1 0) (A.shift 1 0) := by
  simp only [shift_eq_subst (m := 1)]
  refine h.ren hR fun i C hC => ⟨i + 1, C, rfl, hC, ?_⟩
  rw [← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]

theorem GenSub.up {Γ Δ : Ctx} {σ : Nat → Term} (h : GenSub E n Γ Δ σ) {A C : Term} {l : Level} (h1 : J E n Γ C (A.subst σ) (.sort l)) :
    GenSub E n (C :: Γ) (A :: Δ) (Term.up σ) := by
  have hE := hR.cl
  have hC := (h1.regular hE h.sub.ctx).2.1
  have h0 : J E n (C :: Γ) (.var 0) (.var 0) (C.shift 1 0) := .var (i := 0) (A := C) rfl (hC.weaken hE)
  have h2 : ∀ i D, (A :: Δ)[i]? = some D → J E n (C :: Γ) (Term.up σ i) (Term.up σ i) ((D.shift (i + 1) 0).subst (Term.up σ)) := fun i D hD => by
    cases i with
    | zero => cases hD; rw [shift_up]; exact .conv h0 (h1.weaken hE)
    | succ i => rw [subst_up_shift]; exact (h.sub.left i D hD).weaken hE
  refine ⟨⟨(show CtxOK E n (C :: Γ) from ⟨⟨_, hC⟩, h.sub.ctx⟩), h2, h2, h2⟩, fun i D hD => ?_⟩
  cases i with
  | zero => cases hD; rw [shift_up]; exact .var (i := 0) (A := C) rfl (.inl ⟨_, h1.weaken hE⟩) (.conv h0 (h1.weaken hE))
  | succ i => rw [subst_up_shift]; exact (h.gen i D hD).weaken hR

theorem Ready.trans_type {Γ : Ctx} (hΓ : CtxOK E n Γ) {A A' A'' : Term} {l l' : Level} (h : J E n Γ A A' (.sort l)) (h' : J E n Γ A' A'' (.sort l')) : J E n Γ A A'' (.sort l) :=
  .trans h (.sortc h' h.levels.2.2 (hR.inj.level hΓ h' (.symmS h)))

theorem TyEq.trans {Γ : Ctx} (hΓ : CtxOK E n Γ) {A A' A'' : Term} (h : TyEq E n Γ A A') (h' : TyEq E n Γ A' A'') : TyEq E n Γ A A'' := by
  have hE := hR.cl
  rcases h with ⟨_, h⟩ | ⟨l, l', rfl, rfl, s, s', hq⟩ <;> rcases h' with ⟨_, h'⟩ | ⟨k, k', e, rfl, r, r', hr⟩
  · exact .inl ⟨_, hR.trans_type hΓ h h'⟩
  · subst e
    obtain ⟨h1, h2⟩ := (h.regular hE hΓ).2.2.sort_inv hE hΓ
    exact .inl ⟨_, hR.trans_type hΓ h (.sort r r' hr h2)⟩
  · obtain ⟨h1, h2⟩ := (h'.regular hE hΓ).2.1.sort_inv hE hΓ
    exact .inl ⟨_, hR.trans_type hΓ (.symmS (.sort s' s hq.symm h2)) h'⟩
  · cases e; exact .inr ⟨_, _, rfl, rfl, s, r', hq.trans hr⟩

theorem Gen.conv {Γ : Ctx} {e A : Term} (h : Gen E n Γ e A) : ∀ {C : Term}, CtxOK E n Γ → TyEq E n Γ A C → Gen E n Γ e C := by
  induction h with
  | var h h1 h2 => exact fun hΓ h' => .var h (h1.trans hR hΓ h') (h2.convT h')
  | sort h h2 h1 => exact fun hΓ h' => .sort h h2 (h1.trans hR hΓ h')
  | const h h2 h3 h4 h5 h1 => exact fun hΓ h' => .const h h2 h3 h4 h5 (h1.trans hR hΓ h')
  | app h h2 h3 h4 h1 => exact fun hΓ h' => .app h h2 h3 h4 (h1.trans hR hΓ h')
  | lam h h2 h3 h4 h5 h1 => exact fun hΓ h' => .lam h h2 h3 h4 h5 (h1.trans hR hΓ h')
  | pi h h2 h3 h4 h1 => exact fun hΓ h' => .pi h h2 h3 h4 (h1.trans hR hΓ h')
  | letE h h1 h2 h3 _ _ _ ih => exact fun hΓ h' => .letE h h1 h2 h3 (ih hΓ h')
  | proj h h2 h3 h7 h8 h4 h5 h6 h1 => exact fun hΓ h' => .proj h h2 h3 h7 h8 h4 h5 h6 (h1.trans hR hΓ h')
  | projP h h0 e1 e2 h4 h5 h6 ho h1 => exact fun hΓ h' => .projP h h0 e1 e2 h4 h5 h6 ho (h1.trans hR hΓ h')
  | lit _ h ih => exact fun hΓ h' => .lit (ih hΓ h') (h.convT h')

theorem gen_of {Δ : Ctx} {e e' A : Term} (h : J E n Δ e e' A) : ∀ {Γ : Ctx} {σ : Nat → Term}, GenSub E n Γ Δ σ →
    Gen E n Γ (e.subst σ) (A.subst σ) ∧ Gen E n Γ (e'.subst σ) (A.subst σ) := by
  have hE := hR.cl
  have sn {Γ Δ : Ctx} {σ : Nat → Term} (h : GenSub E n Γ Δ σ) {A a : Term} (h1 : J E n Γ a a (A.subst σ)) (h2 : Gen E n Γ a (A.subst σ)) :
      GenSub E n Γ (A :: Δ) (push a σ) := by
    refine ⟨h.sub.snoc h1 h1 h1, fun i C hC => ?_⟩
    have e : (C.shift (i + 1) 0).subst (push a σ) = (C.shift i 0).subst σ := by rw [shift0_subst, shift0_subst]; rfl
    rw [e]
    cases i with
    | zero => cases hC; rw [shift_zero]; exact h2
    | succ i => exact h.gen i C hC
  induction h with
  | var h _ _ => exact fun hs => ⟨hs.gen _ _ h, hs.gen _ _ h⟩
  | sort h h' hq hd =>
    exact fun _ => ⟨.sort h hd (.srt (l := .succ _) (l' := .succ _) h h .rfl), .sort h' (hd.equiv hq) (.srt (l := .succ _) (l' := .succ _) h' h (eqv_succ hq.symm))⟩
  | @const Γ₀ c ls ls' l hc hl h h' hq hf h3 _ =>
    intro Γ σ hs
    have a := h3.subst hE hs.sub
    rw [hE.const _ hc, hE.const _ hc] at a
    rw [hE.const _ hc]
    exact ⟨.const hc rfl hl h hf (.inl ⟨_, .trans a (.symmS a)⟩), .const hc rfl (hq.len.symm.trans hl) h' (hf.equiv hq) (.inl ⟨_, .symmS a⟩)⟩
  | app hA hB hf ha _ _ i3 i4 =>
    intro Γ σ hs
    have h1 := hA.subst hE hs.sub
    have h2 := hB.subst hE (hs.sub.up hE h1 h1)
    have h3 := ha.subst hE hs.sub
    have h4 := h3.regular hE hs.sub.ctx
    have h5 := h2.inst_congr hE hs.sub.ctx (.symm h1 h3)
    have h6 := (hf.subst hE hs.sub).regular hE hs.sub.ctx
    rw [inst_subst]
    exact ⟨.app (i3 hs).1 h6.2.1 (i4 hs).1 h4.2.1 (.inl ⟨_, h2.inst hE hs.sub.ctx h4.2.1⟩), .app (i3 hs).2 h6.2.2 (i4 hs).2 h4.2.2 (.inl ⟨_, h5⟩)⟩
  | lam hA hAA hC hb _ i1 _ i3 =>
    intro Γ σ hs
    have h1 := hA.subst hE hs.sub
    have h2 := hAA.subst hE hs.sub
    have h3 := J.symmS h2
    have s1 := hs.up hR h1
    have s2 := hs.up hR h3
    have h4 := (h2.regular hE hs.sub.ctx).2.2
    exact ⟨.lam (i1 hs).1 h1 (hC.subst hE s1.sub) ((hb.subst hE s1.sub).regular hE s1.sub.ctx).2.1 (i3 s1).1 (.inl ⟨_, .pi h1 h1 (hC.subst hE s1.sub)⟩),
      .lam (i1 hs).2 h4 (hC.subst hE s2.sub) ((hb.subst hE s2.sub).regular hE s2.sub.ctx).2.2 (i3 s2).2 (.inl ⟨_, .pi h4 h3 (hC.subst hE s2.sub)⟩)⟩
  | @pi Γ₀ A A' C C' l l' hA hAA hC _ i1 i2 =>
    intro Γ σ hs
    have h1 := hA.subst hE hs.sub
    have h2 := hAA.subst hE hs.sub
    have s1 := hs.up hR h1
    have s2 := hs.up hR (J.symmS h2)
    have hr : TyEq E n Γ (.sort (.imax l l')) (.sort (.imax l l')) := .srt ⟨hA.levels.2.2, hC.levels.2.2⟩ ⟨hA.levels.2.2, hC.levels.2.2⟩ .rfl
    exact ⟨.pi (i1 hs).1 h1 (i2 s1).1 ((hC.subst hE s1.sub).regular hE s1.sub.ctx).2.1 hr, .pi (i1 hs).2 (h2.regular hE hs.sub.ctx).2.2 (i2 s2).2 ((hC.subst hE s2.sub).regular hE s2.sub.ctx).2.2 hr⟩
  | @proj Γ₀ p s s' us Ps l l' hp hl hf h1 h2 h3 _ i2 _ =>
    intro Γ σ hs
    have a1 := h1.subst hE hs.sub
    have a2 := h2.subst hE hs.sub
    have a4 := a2.regular hE hs.sub.ctx
    have g := i2 hs
    rw [at_subst hE hp]
    rw [subst_apps] at a1 a2 g
    have a7 := a4.2.1; have a8 := a4.2.2
    rw [subst_apps] at a7 a8
    obtain ⟨_, a5⟩ := hR.proj_cong hp hs.sub.ctx hl hf a1 (.symm a1 a2)
    exact ⟨.proj hp rfl rfl hl hf g.1 a1 a7 (.inl ⟨_, (a5.regular hE hs.sub.ctx).2.2⟩), .proj hp rfl rfl hl hf g.2 a1 a8 (.inl ⟨_, a5⟩)⟩
  | @projP Γ₀ p s s' us Ps hp h0 h1 h2 h3 _ _ i2 _ =>
    intro Γ σ hs
    have a1 := h1.subst hE hs.sub
    have a2 := h2.subst hE hs.sub
    have a3 := h3.subst hE (hs.sub.up hE a1 a1)
    have a4 := a2.regular hE hs.sub.ctx
    have a5 := a3.inst_congr hE hs.sub.ctx (.symm a1 a2)
    have g := i2 hs
    rw [over_upP (hE.prf _ hp.mem)] at a3
    rw [over_upP (hE.prf _ hp.mem), over_instP (hE.prf _ hp.mem), over_instP (hE.prf _ hp.mem)] at a5
    rw [at_substP (hE.prf _ hp.mem)]
    rw [subst_apps] at a1 a2 a3 g
    have a7 := a4.2.1; have a8 := a4.2.2
    rw [subst_apps] at a7 a8
    exact ⟨.projP hp h0 rfl rfl g.1 a1 a7 a3 (.inl ⟨_, (a5.regular hE hs.sub.ctx).2.2⟩), .projP hp h0 rfl rfl g.2 a1 a8 a3 (.inl ⟨_, a5⟩)⟩
  | symm _ _ _ i2 => exact fun hs => (i2 hs).symm
  | symmS _ i2 => exact fun hs => (i2 hs).symm
  | trans _ _ i1 i2 => exact fun hs => ⟨(i1 hs).1, (i2 hs).2⟩
  | conv _ h i1 _ => exact fun hs => ⟨(i1 hs).1.conv hR hs.sub.ctx (.inl ⟨_, h.subst hE hs.sub⟩), (i1 hs).2.conv hR hs.sub.ctx (.inl ⟨_, h.subst hE hs.sub⟩)⟩
  | sortc h h1 hq i1 =>
    exact fun hs => ⟨(i1 hs).1.conv hR hs.sub.ctx (.srt h.levels.2.2 h1 hq), (i1 hs).2.conv hR hs.sub.ctx (.srt h.levels.2.2 h1 hq)⟩
  | beta hA hC hb ha i1 _ i3 i4 =>
    intro Γ σ hs
    have h1 := hA.subst hE hs.sub
    have h3 := ha.subst hE hs.sub
    have s1 := hs.up hR h1
    have g := (i3 (sn hs h3 (i4 hs).1)).1
    have h2 := hC.subst hE s1.sub
    have h4 := hb.subst hE s1.sub
    rw [← up_inst, ← up_inst] at g
    rw [inst_subst, inst_subst]
    exact ⟨.app (.lam (i1 hs).1 h1 h2 h4 (i3 s1).1 (.inl ⟨_, .pi h1 h1 h2⟩)) (.lam h1 h1 h2 h4) (i4 hs).1 h3 (.inl ⟨_, h2.inst hE hs.sub.ctx h3⟩), g⟩
  | @eta Γ₀ e A C l l' hA hC he i1 _ i3 =>
    intro Γ σ hs
    have h1 := hA.subst hE hs.sub
    have s1 := hs.up hR h1
    have h2 := hC.subst hE s1.sub
    have g := (i3 hs).1
    have e1 : ((C.subst (Term.up σ)).shift 1 1).inst (.var 0) = C.subst (Term.up σ) := by
      rw [shift_eq_subst, inst_eq, subst_subst]
      refine (subst_congr fun i => ?_).trans subst_var
      cases i <;> rfl
    have v0 : J E n (A.subst σ :: Γ) (.var 0) (.var 0) ((A.subst σ).shift 1 0) := .var (i := 0) (A := A.subst σ) rfl (h1.weaken hE)
    have he' := (he.subst hE hs.sub).weaken hE (B := A.subst σ)
    have g2 : Gen E n (A.subst σ :: Γ) (.app ((e.subst σ).shift 1 0) (.var 0)) (C.subst (Term.up σ)) :=
      .app (C := (C.subst (Term.up σ)).shift 1 1) (g.weaken hR) he' (.var (i := 0) (A := A.subst σ) rfl (.inl ⟨_, h1.weaken hE⟩) v0) v0 (.inl ⟨_, by rw [e1]; exact h2⟩)
    have b2 : J E n (A.subst σ :: Γ) (.app ((e.subst σ).shift 1 0) (.var 0)) (.app ((e.subst σ).shift 1 0) (.var 0)) (C.subst (Term.up σ)) := by
      have := he'.ap hE s1.sub.ctx (B := (C.subst (Term.up σ)).shift 1 1) v0
      rwa [e1] at this
    simp only [Term.subst, shift_up, Term.up]
    exact ⟨.lam (i1 hs).1 h1 h2 b2 g2 (.inl ⟨_, .pi h1 h1 h2⟩), g⟩
  | proofIrrel _ _ _ _ i2 i3 => exact fun hs => ⟨(i2 hs).1, (i3 hs).1⟩
  | zeta hA he _ i0 i1 i2 =>
    intro Γ σ hs
    have g := (i2 hs).1
    refine ⟨.letE (i0 hs).1 (hA.subst hE hs.sub) (i1 hs).1 (he.subst hE hs.sub) ?_, g⟩
    rw [inst_subst] at g; exact g
  | lit h i => intro Γ σ hs; have g := (i hs).1; have h := h.subst hE hs.sub; refine ⟨.lit ?_ (by rwa [expand_subst] at h), g⟩; rw [expand_subst] at g; exact g
  | eqn _ _ _ _ _ _ i1 i2 => exact fun hs => ⟨(i1 hs).1, (i2 hs).1⟩

theorem _root_.Inj.J.gen {Γ : Ctx} (hΓ : CtxOK E n Γ) {e e' A : Term} (h : J E n Γ e e' A) : Gen E n Γ e A := by
  have := (gen_of hR h (σ := .var) ⟨SubEq.id hR.cl hΓ, fun i A hA => by
    obtain ⟨l, h⟩ := hΓ.get hR.cl hA; rw [subst_var]; exact .var hA (.inl ⟨l, h⟩) (.var hA h)⟩).1
  rwa [subst_var, subst_var] at this

/-- A typed term equals the terms that differ from it in the form of levels. -/
theorem Gen.levels {Γ : Ctx} {e A : Term} (h : Gen E n Γ e A) : ∀ {e' : Term}, CtxOK E n Γ → e.EqUpToLevels e' → LScoped n e' → J E n Γ e e' A := by
  have hE := hR.cl
  induction h with
  | var _ _ h => intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
                 cases he; exact h
  | sort h h2 h1 => intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
                    exact (J.sort h hl he h2).convT h1
  | const hc e h2 h3 h4 h1 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    subst e
    obtain ⟨rfl, hq⟩ := he
    obtain ⟨_, b⟩ := hR.typed.const _ hc
    exact (J.const hc h2 h3 hl hq h4 ((J.lv (n := n) hE hR.typed.sig.lev h2 h3 hl hq h4 (Γ := []) trivial b).anywhere hE)).convT h1
  | app _ hf _ ha h1 i1 i2 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    exact ((i1 hΓ he.1 hl.1).ap hE hΓ (i2 hΓ he.2 hl.2)).convT h1
  | lam _ hA hC hb _ h1 i1 i2 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    exact (J.lam hA (i1 hΓ he.1 hl.1) hC (i2 ⟨⟨_, hA⟩, hΓ⟩ he.2 hl.2)).convT h1
  | pi _ hA _ hC h1 i1 i2 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    exact (J.pi hA (i1 hΓ he.1 hl.1) (i2 ⟨⟨_, hA⟩, hΓ⟩ he.2 hl.2)).convT h1
  | letE _ hA _ he₀ _ i1 i2 i3 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    have a := i1 hΓ he.1 hl.1
    have b := i2 hΓ he.2.1 hl.2.1
    have c := i3 hΓ (he.2.2.inst he.2.1) (All.inst hl.2.2 hl.2.1)
    have r := c.regular hE hΓ
    have d := J.zeta (a.regular hE hΓ).2.2 (.conv (b.regular hE hΓ).2.2 a) r.2.2
    exact .trans (.zeta hA he₀ r.2.1) (.trans c (d.symm' r.1))
  | proj hp e1 e2 h2 h3 _ h5 h6 h1 i1 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    subst e1 e2
    obtain ⟨rfl, rfl, he⟩ := he
    have a := i1 hΓ he hl.2
    obtain ⟨_, o⟩ := hR.proj_over hp hΓ h2 h3 h5
    exact (J.proj hp h2 h3 h5 a o).convT h1
  | projP hp h0 e1 e2 _ h5 h6 ho h1 i1 =>
    intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
    subst e1 e2
    obtain ⟨rfl, rfl, he⟩ := he
    exact (J.projP hp h0 h5 (i1 hΓ he hl.2) ho).convT h1
  | lit _ h => intro e' hΓ he hl; cases e' <;> first | (cases he; done) | skip
               cases he; exact .trans (.lit h) ((J.lit h).symm' (h.regular hE hΓ).1)

/-- A projection of equal proofs has equal types. The premise is the family at one list of levels, over all parameters. -/
theorem Ready.projP_cong {p : ProofProjection} {ls : List Level} (hp : PUse E p ls) {Γ : Ctx} (hΓ : CtxOK E n Γ) {ls' : List Level} {Ps Ps' : List Term} {u u' : Term} {l : Level}
    (h0 : J E n [] (p.type.instL ls) (p.type.instL ls) (p.family.instL ls))
    (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls') Ps') (.sort l)) (hu : J E n Γ u u' (apps (.const p.typeName ls) Ps)) :
    J E n Γ (Projection.at p.pj ls Ps u) (Projection.at p.pj ls' Ps' u') (.sort .zero) := by
  have hE := hR.cl
  obtain ⟨T, t1, t2, t3, _⟩ := hR.conP p hp.mem
  obtain ⟨c, hc, e1, eu, Θ, w, e3, e5⟩ := hp.con
  obtain rfl := hR.typed.names c hc _ t3 (e1.trans t2.symm)
  obtain ⟨hq, ha⟩ := hR.inj.tycon hΓ t1 (by rw [t2]; exact h)
  have hl := hp.len
  have e4 : pis T.tele (.sort T.level) = pis Θ (.sort w) := e3
  obtain ⟨rfl, _⟩ := pis_sort_inj e4
  have h0 : J E n [] (p.type.instL ls) (p.type.instL ls) (pis (Tele.instL T.tele ls ++ [apps (.const p.typeName ls) (vars (Tele.instL T.tele ls).length 0)]) (.sort .zero)) := by
    have e6 := pis_instL (Δ := T.tele ++ [apps (.const p.typeName (Level.params p.univs)) (vars T.tele.length 0)]) (C := .sort .zero) (ls := ls)
    rw [← e5] at e6
    have ev : (vars T.tele.length 0).map (·.instL ls) = vars (Tele.instL T.tele ls).length 0 := by rw [Tele.instL, List.length_map]; simp only [vars, List.map_map]; rfl
    simp only [Tele.instL, List.map_append, List.map_cons, List.map_nil, instL_apps, instL, params_inst hl] at e6 ev ⊢
    rw [e6, ev] at h0; exact h0
  have hs' := (all_apps.1 h.levels.2.1).1
  have hq' : (p.type.instL ls).EqUpToLevels (p.type.instL ls') := eqUp_instL hq
  have h2 := ((h0.gen hR (Γ := []) trivial).levels hR trivial hq' (hp.lev.1.instL (hq.len ▸ hl) hs')).anywhere hE (Γ := Γ)
  have hk := ha.length.1
  have h7 : Args E n Γ .var (Tele.instL T.tele ls ++ [apps (.const p.typeName ls) (vars (Tele.instL T.tele ls).length 0)]) (Ps ++ [u]) (Ps' ++ [u']) := by
    refine ha.append (.one ?_)
    have : (Tele.instL T.tele ls).length = Ps.length := hk.symm
    rw [subst_apps, this, vars_pushes]; exact hu
  exact apps_ty hE hΓ (B := .sort _) (by rw [subst_var]; exact h2) h7

theorem Gen.uniq {Γ : Ctx} {e A : Term} (h : Gen E n Γ e A) : ∀ {C : Term}, CtxOK E n Γ → Gen E n Γ e C → TyEq E n Γ A C := by
  have hE := hR.cl
  have join {Γ : Ctx} {A C A' C' : Term} (hΓ : CtxOK E n Γ) (h1 : TyEq E n Γ A A') (h2 : TyEq E n Γ C C') (h : TyEq E n Γ A C) : TyEq E n Γ A' C' :=
    h1.symm.trans hR hΓ (h.trans hR hΓ h2)
  induction h with
  | var h h1 => intro C hΓ h'; cases h' with | var h' h2 => cases h.symm.trans h'; exact h1.symm.trans hR hΓ h2
  | sort _ _ h1 => intro C hΓ h'; cases h' with | sort _ _ h2 => exact h1.symm.trans hR hΓ h2
  | const hc e _ _ _ h1 =>
    intro C hΓ h'
    cases h' with | const hc' e' _ _ _ h2 =>
      obtain rfl := hR.typed.names _ hc _ hc' (e.trans e'.symm)
      exact h1.symm.trans hR hΓ h2
  | app _ _ _ ha h1 ih =>
    intro C hΓ h'
    cases h' with | app hf' _ _ ha' h2 =>
      rcases ih hΓ hf' with ⟨_, h3⟩ | ⟨_, _, h3, _⟩
      · obtain ⟨_, _, h4⟩ := hR.inj.pi hΓ h3
        exact join hΓ h1 h2 (.inl ⟨_, h4.inst hE hΓ ha⟩)
      · cases h3
  | @lam Γ A b C l l' T _ hA hC _ _ h1 _ ih =>
    intro D hΓ h'
    cases h' with | lam _ hA' hC' _ hb' h2 =>
      have hΓ' : CtxOK E n (_ :: Γ) := ⟨⟨_, hA⟩, hΓ⟩
      refine join hΓ h1 h2 (.inl ?_)
      rcases ih hΓ' hb' with ⟨_, h3⟩ | ⟨l, l', rfl, rfl, s, s', hq⟩
      · exact ⟨_, .pi hA hA h3⟩
      · exact ⟨_, .pi hA hA (.sort s s' hq (hC.sort_inv hE hΓ').2)⟩
  | @pi Γ A C l l' T _ hA _ hC h1 =>
    intro D hΓ h'
    cases h' with | pi _ hA' _ hC' h2 =>
      have e1 := hR.inj.level hΓ hA hA'
      have e2 := hR.inj.level (show CtxOK E n (_ :: Γ) from ⟨⟨_, hA⟩, hΓ⟩) hC hC'
      refine join hΓ h1 h2 (.srt ⟨hA.levels.2.2, hC.levels.2.2⟩ ⟨hA'.levels.2.2, hC'.levels.2.2⟩ (equiv_of fun v => ?_))
      simp only [Level.eval, eval_of e1 v, eval_of e2 v]
  | letE _ _ _ _ _ _ _ ih => intro C hΓ h'; cases h' with | letE _ _ _ _ h' => exact ih hΓ h'
  | proj hp e1 e2 hl hf _ h5 h6 h1 ih =>
    intro B hΓ h'
    cases h' with
    | projP hp' _ e1' e2' => exact (hR.disj _ hp _ hp'.mem (e1.trans e1'.symm) (e2.trans e2'.symm)).elim
    | proj hp' e1' e2' _ _ h4' h5' h6' h2 =>
      obtain rfl := hR.typed.prj _ hp _ hp' (e1.trans e1'.symm) (e2.trans e2'.symm)
      rcases ih hΓ h4' with ⟨_, h3⟩ | ⟨_, _, h3, _⟩
      · exact join hΓ h1 h2 (.inl (hR.proj_cong hp hΓ hl hf h3 h6))
      · exact (apps_ne_sort (f := .const _ _) (by intro _ h; cases h) h3).elim
  | projP hp h0 e1 e2 _ h5 h6 ho h1 ih =>
    intro B hΓ h'
    cases h' with
    | proj hp' e1' e2' => exact (hR.disj _ hp' _ hp.mem (e1'.trans e1.symm) (e2'.trans e2.symm)).elim
    | projP hp' _ e1' e2' h4' _ _ _ h2 =>
      obtain rfl := hR.prjP _ hp.mem _ hp'.mem (e1.trans e1'.symm) (e2.trans e2'.symm)
      rcases ih hΓ h4' with ⟨_, h3⟩ | ⟨_, _, h3, _⟩
      · exact join hΓ h1 h2 (.inl ⟨_, hR.projP_cong hp hΓ h0 h3 h6⟩)
      · exact (apps_ne_sort (f := .const _ _) (by intro _ h; cases h) h3).elim
  | lit _ _ ih => intro C hΓ h'; cases h' with | lit h' => exact ih hΓ h'

/-- Two types of a term are equal within the budget, or sorts of equal level. -/
theorem _root_.Inj.J.uniq {Γ : Ctx} (hΓ : CtxOK E n Γ) {e e' e'' A A' : Term} (h : J E n Γ e e' A) (h' : J E n Γ e e'' A') : TyEq E n Γ A A' :=
  (h.gen hR hΓ).uniq hR hΓ (h'.gen hR hΓ)

/-- A structure type has as many levels as its projections. -/
theorem Ready.head_len {p : Projection} (hp : p ∈ E.projections) {Γ : Ctx} (hΓ : CtxOK E n Γ) {ls : List Level} {Ps : List Term} {l : Level}
    (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l)) : ls.length = p.univs := by
  obtain ⟨_, h1⟩ := apps_head hR.cl hΓ h
  obtain ⟨c, hc, _, _, _, e1, e2, _⟩ := hR.typed.fam p hp
  cases h1.gen hR hΓ with | const hc' e h2 _ _ _ =>
    obtain rfl := hR.typed.names _ hc _ hc' (e1.trans e.symm)
    exact h2.trans e2

/-- Unique types and injectivity. -/
theorem Ready.good : Good E where
  ok := hR.typed.sig
  typed := hR.typed.const
  uniq hΓ h h' := h.uniq hR hΓ h'
  pi_inj hΓ h := (hR.inj.pi hΓ h).1
  pi_sort hΓ := hR.inj.pi_sort hΓ
  levels hΓ h he hl := (h.gen hR hΓ).levels hR hΓ he hl

end TE
