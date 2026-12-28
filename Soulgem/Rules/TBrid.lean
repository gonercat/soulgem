module

public import Soulgem.Rules.TUniq
public import Soulgem.Rules.TWhole

/-! The rules within a budget `m` and typed equality within `m + 2`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Large depth key Within Fits eval_of equiv_of)

/-- The height of a declaration is that of the constants that its projections and equations speak about. -/
structure Keys (H : Name → Nat) (E : Env) : Prop where
  proj : ∀ d ∈ E, ∀ p ∈ d.projections, H (key d) = H (.str p.typeName "rec")
  eqn : ∀ d ∈ E, ∀ q ∈ d.eqns, H (key d) = H (eqnName q)
  prf : ∀ d ∈ E, ∀ p ∈ d.proofProjections, H (key d) = H (.str p.typeName "rec")

section
variable {E : Sig} {n : Nat} {Con : TyD → Prop} (hR : Ready E Con)
include hR

/-- A projection to a proof may be used where its structure is typed. -/
theorem Ready.prf_use {p : ProofProjection} (hp : p ∈ E.prf) {Γ : Ctx} (hΓ : CtxOK E n Γ) {ls : List Level} {Ps : List Term} {l : Level} (hf : FitsIn (E.H.p p.pj) E.M ls)
    (h0 : ∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l)) :
    PUse E p ls ∧ J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort .zero) := by
  have hP := hR.prf p hp
  obtain ⟨T, t1, t2, t3, t4⟩ := hR.conP p hp
  obtain ⟨c, hc, e1, e2, _⟩ := hP.con
  obtain rfl := hR.typed.names c hc _ t3 (e1.trans t2.symm)
  obtain ⟨_, h1⟩ := apps_head hR.cl hΓ h
  cases h1.gen hR hΓ with | const hc' e h2 h3 h4 _ =>
    obtain rfl := hR.typed.names _ hc _ hc' (e1.trans e.symm)
    have h5 := J.cst (Γ := Γ) hR.typed.sig hc (hR.typed.const _ hc) h2 h3 h4
    have e3 : T.const.type.instL ls = (pis (T.tele.map (·.instL ls)) (.sort (T.level.inst ls))).subst .var := by rw [subst_var]; exact LeanRules.Term.instL_pis
    rw [e3, e1] at h5
    have ha := (hR.inj.tycon (T := T) hΓ t1 (by rw [t2]; exact h)).2.length.1
    have h6 := apps_ty hR.cl hΓ h5 (hR.good.args_of hΓ h5 h (.inl ha))
    refine ⟨⟨hP, h2.trans e2, hf, h0⟩, .sortc h6 trivial (equiv_of fun v => ?_)⟩
    rw [Level.eval_inst]; exact t4 _

/-- The type of the projection of a variable is a proposition. -/
theorem Ready.projP_over {p : ProofProjection} {ls : List Level} (hp : PUse E p ls) {Γ : Ctx} (hΓ : CtxOK E n Γ) {Ps : List Term}
    (h0 : J E n [] (p.type.instL ls) (p.type.instL ls) (p.family.instL ls)) (h : J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort .zero)) :
    J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p.pj ls Ps) (Projection.over p.pj ls Ps) (.sort .zero) := by
  have w := h.weaken hR.cl (B := apps (.const p.typeName ls) Ps)
  have hsh : (apps (.const p.typeName ls) Ps).shift 1 0 = apps (.const p.typeName ls) (Ps.map (·.shift 1 0)) := by rw [shift_wk1, subst_apps]; simp only [← shift_wk1]; rfl
  have v : J E n (apps (.const p.typeName ls) Ps :: Γ) (.var 0) (.var 0) ((apps (.const p.typeName ls) Ps).shift 1 0) := .var (i := 0) rfl w
  rw [hsh] at v w
  have hΓ' : CtxOK E n (apps (.const p.typeName ls) Ps :: Γ) := ⟨⟨_, h⟩, hΓ⟩
  exact hR.projP_cong hp hΓ' h0 w v
end

section
variable {H H₀ : Name → Nat} {m : Nat} {E : Env} {n : Nat}

/-- `e` and `e'` are equal at the type `A`, and `A` is typed. -/
def TT (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) (Γ : Ctx) (e e' A : Term) : Prop := J (sg H m E) n Γ e e' A ∧ ∃ l, J (sg H m E) n Γ A A (.sort l)

/-- The heights in `K` type `E`, and on what `E` declares they are `H₀`. -/
structure Uniform (K : (Name → Nat) → Prop) (H₀ : Name → Nat) (E : Env) : Prop where
  ready : ∀ H, K H → ∀ M, ∃ Con, Ready (sg H M E) Con
  typed : ∀ H, K H → TypedEnv H E
  const : ∀ H, K H → ∀ c ∈ E.consts, H c.name = H₀ c.name
  proj : ∀ H, K H → ∀ p ∈ E.projections, H (.str p.typeName "rec") = H₀ (.str p.typeName "rec")
  prf : ∀ H, K H → ∀ p ∈ E.proofProjections, H (.str p.typeName "rec") = H₀ (.str p.typeName "rec")
  eqn : ∀ H, K H → ∀ q ∈ E.eqns, H (eqnName q) = H₀ (eqnName q)

section
variable {Con : TyD → Prop} (hR : Ready (sg H m E) Con)
include hR

/-- An equation at another type of its left side. -/
theorem TT.at_ {Γ : Ctx} (hΓ : CtxOK (sg H m E) n Γ) {e e' T A : Term} (h : J (sg H m E) n Γ e e' T) (a : TT H m E n Γ e e A) : TT H m E n Γ e e' A :=
  ⟨h.convT (h.uniq hR hΓ a.1), a.2⟩

/-- The constant `c` at levels that fit. -/
theorem cst_ty {Γ : Ctx} {c : Const} (h : c ∈ E.consts) {ls ls' : List Level} (h1 : ls.length = c.univs) (h2 : ∀ l ∈ ls, l.Scoped n) (h2' : ∀ l ∈ ls', l.Scoped n)
    (hq : LevelsEquiv ls ls') (h3 : Fits (H c.name + 2) m ls)  :
    J (sg H m E) n Γ (.const c.name ls) (.const c.name ls') (c.type.instL ls) ∧ ∃ l, J (sg H m E) n Γ (c.type.instL ls) (c.type.instL ls') (.sort l) := by
  obtain ⟨_, a⟩ := hR.typed.const c h
  have b := (J.lv (n := n) hR.cl hR.typed.sig.lev h1 h2 h2' hq h3 (Γ := []) trivial a).anywhere hR.cl (Γ := Γ)
  exact ⟨.const h h1 h2 h2' hq h3 b, _, b⟩
end

variable {K : (Name → Nat) → Prop} (F : Uniform K H₀ E)
include F

/-- A bound that is large enough serves every choice of heights. -/
theorem Uniform.step {Γ : Ctx} {P : Nat → Prop} {Q : Nat → (Name → Nat) → Prop} (h : Large P)
    (k : ∀ m, P m → ∀ H, K H → ∀ Con, Ready (sg H m E) Con → CtxOK (sg H m E) n Γ → Q m H) : Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → Q m H :=
  h.mono fun m h H hH hΓ => have ⟨_, hR⟩ := F.ready H hH m; k m h H hH _ hR hΓ

mutual
theorem to_ty {Γ : Ctx} {e A : Term} : HasType E n Γ e A → Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → TT H m E n Γ e e A
  | .var h => .of_all fun m H hH hΓ => have ⟨_, hR⟩ := F.ready H hH m; let ⟨_, h1⟩ := hΓ.get hR.cl h; ⟨.var h h1, _, h1⟩
  | .sort (l := l) h => (Large.ge (depth l + 1)).mono fun m hm H hH hΓ => ⟨.sort h h .rfl (.of_depth (Nat.le_of_succ_le hm)), _, .sort (l := .succ _) (l' := .succ _) h h .rfl (.of_depth hm)⟩
  | .const (c := c) (ls := ls) h h1 h2 => F.step (Large.fits (H₀ c.name + 2) ls) fun m hf H hH _ hR hΓ => cst_ty hR (Γ := Γ) h h1 h2 h2 .rfl (F.const H hH c h ▸ hf)
  | .app h h1 => F.step ((to_ty h).and (to_ty h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, a'⟩ := h H hH hΓ
    have b := (h1 H hH hΓ).1
    obtain ⟨_, _, c, d⟩ := a'.pi_inv hR.cl hΓ
    exact ⟨.app c d a b, _, d.inst hR.cl hΓ b⟩
  | .lam h h1 => F.step ((to_ty h).and (to_ty h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    have a := (h H hH hΓ).1
    obtain ⟨b, _, c⟩ := h1 H hH ⟨⟨_, a⟩, hΓ⟩
    exact ⟨.lam a a c b, _, .pi a a c⟩
  | .pi h h1 => F.step ((to_ty h).and (to_ty h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, a'⟩ := h H hH hΓ
    have hΓ' : CtxOK (sg H m E) n (_ :: Γ) := ⟨⟨_, a⟩, hΓ⟩
    obtain ⟨b, _, b'⟩ := h1 H hH hΓ'
    obtain ⟨s, k⟩ := a'.sort_inv hR.cl hΓ
    obtain ⟨s', k'⟩ := b'.sort_inv hR.cl hΓ'
    exact ⟨.pi a a b, _, .sort (l := .imax _ _) (l' := .imax _ _) ⟨s, s'⟩ ⟨s, s'⟩ .rfl (k.imax k')⟩
  | .letE h0 h h1 => F.step (((to_ty h0).and (to_ty h)).and (to_ty h1)) fun m ⟨⟨h0, h⟩, h1⟩ H hH _ hR hΓ => by
    let ⟨a, b⟩ := h1 H hH hΓ
    exact ⟨((J.zeta (h0 H hH hΓ).1 (h H hH hΓ).1 a).regular hR.cl hΓ).2.1, b⟩
  | .proj (p := p) (ls := ls) (Ps := Ps) hp h1 => F.step ((Large.fits (H₀ (.str p.typeName "rec") + 2) ls).and (to_ty h1)) fun m ⟨hf, h1⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, b⟩ := h1 H hH hΓ
    have hf : FitsIn ((sg H m E).H.p p) (m) ls := ⟨_, rfl, F.proj H hH p hp ▸ hf⟩
    have hl := hR.head_len hp hΓ b
    obtain ⟨_, c⟩ := hR.proj_over hp hΓ hl hf b
    obtain ⟨_, c'⟩ := hR.proj_cong hp hΓ hl hf b a
    exact ⟨.proj hp hl hf b a c, _, c'⟩
  | .proofProj (p := p) (ls := ls) hp h0 h1 h2 => F.step (((Large.fits (H₀ (.str p.typeName "rec") + 2) ls).and (to_ty h1)).and (to_ty h2)) fun m ⟨⟨hf, h1⟩, h2⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, b⟩ := h2 H hH hΓ
    have f := (h1 H hH trivial).1
    obtain ⟨u, b0⟩ := hR.prf_use hp hΓ ⟨_, rfl, F.prf H hH p hp ▸ hf⟩ h0 b
    exact ⟨.projP u f b0 a (hR.projP_over u hΓ f b0), _, hR.projP_cong u hΓ f b0 a⟩
  | .lit h => F.step (to_ty h) fun m h H hH _ hR hΓ => let ⟨a, b⟩ := h H hH hΓ; ⟨((J.lit a).regular hR.cl hΓ).2.1, b⟩
  | .conv h h1 => F.step ((to_ty h).and (to_eq h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, b⟩ := h H hH hΓ
    obtain ⟨_, c, _⟩ := h1 H hH hΓ
    have c := c.convT (c.uniq hR hΓ b)
    exact ⟨.conv a c, _, (c.regular hR.cl hΓ).2.2⟩

theorem to_eq {Γ : Ctx} {e e' : Term} : DefEq E n Γ e e' → Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → ∃ A, TT H m E n Γ e e' A
  | .refl h => (to_ty h).mono fun _ h H hH hΓ => ⟨_, h H hH hΓ⟩
  | .symm h => (to_eq h).mono fun _ h H hH hΓ => have ⟨_, a, _, b⟩ := h H hH hΓ; ⟨_, .symm b a, _, b⟩
  | .trans h h1 => F.step ((to_eq h).and (to_eq h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    obtain ⟨_, a, b⟩ := h H hH hΓ
    obtain ⟨_, c, _⟩ := h1 H hH hΓ
    exact ⟨_, .trans a (c.convT (c.uniq hR hΓ (a.regular hR.cl hΓ).2.2)), b⟩
  | .sort (l := l) h h' hq => (Large.ge (depth l + 1)).mono fun m hm H hH hΓ =>
    ⟨_, .sort h h' hq (.of_depth (Nat.le_of_succ_le hm)), _, .sort (l := .succ _) (l' := .succ _) h h .rfl (.of_depth hm)⟩
  | .const h h1 hq => F.step ((to_ty h).and (to_ty h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    have a := h H hH hΓ
    have g := a.1.gen hR hΓ
    have s := (h1 H hH hΓ).1.levels.1
    cases g with | const hc e hl hs hf _ => subst e; exact ⟨_, .at_ hR hΓ (cst_ty hR hc hl hs s hq hf).1 a⟩
  | .app h h1 h2 h3 h4 h5 => F.step ((((to_ty h).and (to_eq h2)).and (to_ty h3)).and (to_eq h5)) fun m ⟨⟨⟨h, h2⟩, h3⟩, h5⟩ H hH _ hR hΓ => by
    have a := h H hH hΓ; have b := h3 H hH hΓ
    obtain ⟨_, c, _⟩ := h2 H hH hΓ
    obtain ⟨_, d, _⟩ := h5 H hH hΓ
    obtain ⟨_, _, p, q⟩ := a.2.choose_spec.pi_inv hR.cl hΓ
    exact ⟨_, .app p q (TT.at_ hR hΓ c a).1 (TT.at_ hR hΓ d b).1, _, q.inst hR.cl hΓ b.1⟩
  | .lam h h1 h2 => F.step (((to_ty h).and (to_eq h1)).and (to_eq h2)) fun m ⟨⟨h, h1⟩, h2⟩ H hH _ hR hΓ => by
    have a := h H hH hΓ
    obtain ⟨_, b, _⟩ := h1 H hH hΓ
    obtain ⟨_, c, _, d⟩ := h2 H hH ⟨⟨_, a.1⟩, hΓ⟩
    exact ⟨_, .lam a.1 (TT.at_ hR hΓ b a).1 d c, _, .pi a.1 a.1 d⟩
  | .pi h h1 h2 h3 => F.step ((((to_ty h).and (to_eq h1)).and (to_ty h2)).and (to_eq h3)) fun m ⟨⟨⟨h, h1⟩, h2⟩, h3⟩ H hH _ hR hΓ => by
    have a := h H hH hΓ
    have hΓ' : CtxOK (sg H m E) n (_ :: Γ) := ⟨⟨_, a.1⟩, hΓ⟩
    have b := h2 H hH hΓ'
    obtain ⟨_, c, _⟩ := h1 H hH hΓ
    obtain ⟨_, d, _⟩ := h3 H hH hΓ'
    obtain ⟨s, k⟩ := a.2.choose_spec.sort_inv hR.cl hΓ
    obtain ⟨s', k'⟩ := b.2.choose_spec.sort_inv hR.cl hΓ'
    exact ⟨_, .pi a.1 (TT.at_ hR hΓ c a).1 (TT.at_ hR hΓ' d b).1, _, .sort (l := .imax _ _) (l' := .imax _ _) ⟨s, s'⟩ ⟨s, s'⟩ .rfl (k.imax k')⟩
  | .proj h h1 h2 => F.step ((to_ty h).and (to_eq h2)) fun m ⟨h, h2⟩ H hH _ hR hΓ => by
    have a := h H hH hΓ
    obtain ⟨_, b, _⟩ := h2 H hH hΓ
    have g := a.1.gen hR hΓ
    cases g with
    | proj hp e1 e2 hl hf _ h5 h6 h7 =>
      subst e1 e2
      obtain ⟨_, o⟩ := hR.proj_over hp hΓ hl hf h5
      exact ⟨_, .at_ hR hΓ (.proj hp hl hf h5 (b.convT (b.uniq hR hΓ h6)) o) a⟩
    | projP u f e1 e2 _ h5 h6 o h7 =>
      subst e1 e2
      exact ⟨_, .at_ hR hΓ (.projP u f h5 (b.convT (b.uniq hR hΓ h6)) o) a⟩
  | .beta h h1 => F.step ((to_ty h).and (to_ty h1)) fun m ⟨h, h1⟩ H hH _ hR hΓ => by
    obtain ⟨a, _, a'⟩ := h1 H hH hΓ
    obtain ⟨b, _, b'⟩ := h H hH ⟨⟨_, a'⟩, hΓ⟩
    exact ⟨_, .beta a' b' b a, _, b'.inst hR.cl hΓ a⟩
  | .eta h => F.step (to_ty h) fun m h H hH _ hR hΓ => by
    obtain ⟨a, _, a'⟩ := h H hH hΓ
    obtain ⟨_, _, p, q⟩ := a'.pi_inv hR.cl hΓ
    exact ⟨_, .eta p q a, _, a'⟩
  | .proofIrrel h h1 h2 => (((to_ty h).and (to_ty h1)).and (to_ty h2)).mono fun m ⟨⟨h, h1⟩, h2⟩ H hH hΓ =>
    have a := h1 H hH hΓ; ⟨_, .proofIrrel (h H hH hΓ).1 a.1 (h2 H hH hΓ).1, a.2⟩
  | .zeta h0 h h1 => (((to_ty h0).and (to_ty h)).and (to_ty h1)).mono fun m ⟨⟨h0, h⟩, h1⟩ H hH hΓ =>
    have a := h1 H hH hΓ; ⟨_, .zeta (h0 H hH hΓ).1 (h H hH hΓ).1 a.1, a.2⟩
  | .lit h => (to_ty h).mono fun m h H hH hΓ => have a := h H hH hΓ; ⟨_, .lit a.1, a.2⟩
  | .eqn (q := q) (ls := ls) hq h1 h2 => F.step (Large.fits (H₀ (eqnName q) + 2) ls) fun m hf H hH _ hR hΓ => by
    have hf : Fits (H (eqnName q) + 2) m ls := F.eqn H hH q hq ▸ hf
    obtain ⟨_, _, t, a, b⟩ := ((F.typed H hH).eqn q hq).typed ((F.typed H hH).at _).closed
    have lv {e A : Term} (h : J (sg H (H (eqnName q) + 2) E) q.univs [] e e A) : J (sg H m E) n Γ (e.instL ls) (e.instL ls) (A.instL ls) :=
      (J.lv (E := sg H (m) E) (k := H (eqnName q) + 2) (n := n) hR.cl hR.typed.sig.lev h1 h2 h2 .rfl hf (Γ := []) trivial h).anywhere hR.cl
    exact ⟨_, .eqn hq h1 h2 ⟨_, rfl, hf⟩ (lv a) (lv b), _, lv t⟩
end

/-- A typed term equals itself within every large budget. -/
theorem _root_.LeanRules.HasType.toJ {Γ : Ctx} {e A : Term} (h : HasType E n Γ e A) : Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → J (sg H m E) n Γ e e A :=
  (to_ty F h).mono fun _ h H hH hΓ => (h H hH hΓ).1

/-- Convertible terms are equal at every type of the left one. -/
theorem _root_.LeanRules.DefEq.toJ {Γ : Ctx} {e e' : Term} (h : DefEq E n Γ e e') : Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → ∀ T, J (sg H m E) n Γ e e T → J (sg H m E) n Γ e e' T :=
  F.step (to_eq F h) fun _ h H hH _ hR hΓ T h' => have ⟨_, a, _⟩ := h H hH hΓ; a.convT (a.uniq hR hΓ h')

theorem _root_.LeanRules.IsTele.toJ {Δ : Tele} : ∀ {Γ : Ctx}, IsTele E n Γ Δ → Large fun m => ∀ H, K H → CtxOK (sg H m E) n Γ → IsTel (sg H m E) n Γ Δ := by
  induction Δ with
  | nil => exact fun _ => .of_all fun _ _ _ _ => trivial
  | cons A Δ ih => exact fun ⟨⟨_, h⟩, h'⟩ => (h.toJ F |>.and (ih h')).mono fun _ h H hH hΓ => have h1 := h.1 H hH hΓ; ⟨⟨_, h1⟩, h.2 H hH ⟨⟨_, h1⟩, hΓ⟩⟩
end
end TE
