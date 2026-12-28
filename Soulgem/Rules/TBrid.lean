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
open OwnTheory (HTb DEb key Within Fits eval_of equiv_of)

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
    have e3 : T.const.type.instL ls = (pis (T.tele.map (·.instL ls)) (.sort (T.level.inst ls))).subst .var := by rw [subst_var]; exact Inj.pis_instL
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
variable {H : Name → Nat} {m : Nat} {E : Env} {n : Nat}

/-- `e` is typed, and so is its type. -/
def TT (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) (Γ : Ctx) (e A : Term) : Prop := J (sg H (m + 2) E) n Γ e e A ∧ ∃ l, J (sg H (m + 2) E) n Γ A A (.sort l)

/-- Equal as soon as one side is typed. The conversion rule for functions relates bodies that need no type. -/
def PE (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) (Γ : Ctx) (e e' : Term) : Prop :=
  ∀ T, J (sg H (m + 2) E) n Γ e e T ∨ J (sg H (m + 2) E) n Γ e' e' T → J (sg H (m + 2) E) n Γ e e' T

/-- Terms that conversion can reach without a type. -/
def Und (n : Nat) : Term → Prop
  | .sort l => l.Scoped n
  | .lam _ b => Und n b
  | _ => False

def TU (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) (Γ : Ctx) (e : Term) : Prop := (∃ A, TT H m E n Γ e A) ∨ Und n e

variable (hT : TypedEnv H E) (hK : Keys H E) {Con : TyD → Prop} (hR : Ready (sg H (m + 2) E) Con)
include hT hK hR

theorem PE.of {Γ : Ctx} (hΓ : CtxOK (sg H (m + 2) E) n Γ) {e e' T : Term} (h : J (sg H (m + 2) E) n Γ e e' T) : PE H m E n Γ e e' := by
  intro T' h'
  rcases h' with h' | h'
  · exact h.convT (h.uniq hR hΓ h')
  · exact h.convT ((h.symm' (h.regular hR.cl hΓ).1).uniq hR hΓ h')

/-- The constant `c` at levels that fit. -/
theorem cst_ty {Γ : Ctx} {c : Const} (h : c ∈ E.consts) {ls ls' : List Level} (h1 : ls.length = c.univs) (h2 : ∀ l ∈ ls, l.Scoped n) (h2' : ∀ l ∈ ls', l.Scoped n)
    (hq : LevelsEquiv ls ls') (h3 : Fits (H c.name + 2) (m + 2) ls)  :
    J (sg H (m + 2) E) n Γ (.const c.name ls) (.const c.name ls') (c.type.instL ls) ∧ ∃ l, J (sg H (m + 2) E) n Γ (c.type.instL ls) (c.type.instL ls') (.sort l) := by
  obtain ⟨_, a⟩ := hR.typed.const c h
  have b := (J.lv (n := n) hR.cl hR.typed.sig.lev h1 h2 h2' hq h3 (Γ := []) trivial a).anywhere hR.cl (Γ := Γ)
  exact ⟨.const h h1 h2 h2' hq h3 b, _, b⟩

mutual
theorem to_ty {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → CtxOK (sg H (m + 2) E) n Γ → TT H m E n Γ e A
  | .var h, hΓ => let ⟨_, h1⟩ := hΓ.get hR.cl h; ⟨.var h h1, _, h1⟩
  | .sort h h1, _ => ⟨.sort h h .rfl (h1.mono (Nat.le_succ _)), _, .sort (l := .succ _) (l' := .succ _) h h .rfl h1.succ⟩
  | .const h h1 h2 h3, hΓ => by
    exact cst_ty hT hK hR (Γ := Γ) h h1 h2 h2 .rfl (fits_up.2 h3)
  | .app h h1, hΓ => by
    obtain ⟨a, _, a'⟩ := to_ty h hΓ
    have b := (to_ty h1 hΓ).1
    obtain ⟨_, _, c, d⟩ := a'.pi_inv hR.cl hΓ
    exact ⟨.app c d a b, _, d.inst hR.cl hΓ b⟩
  | .lam h _ h1, hΓ => by
    have a := (to_ty h hΓ).1
    obtain ⟨b, _, c⟩ := to_ty h1 ⟨⟨_, a⟩, hΓ⟩
    exact ⟨.lam a a c b, _, .pi a a c⟩
  | .pi h hl h1 hl', hΓ => by
    have a := (to_ty h hΓ).1
    have b := (to_ty h1 ⟨⟨_, a⟩, hΓ⟩).1
    have s : Level.Scoped n (.imax _ _) := ⟨a.levels.2.2, b.levels.2.2⟩
    exact ⟨.pi a a b, _, .sort s s .rfl ((hl.imax hl').mono (Nat.le_succ _))⟩
  | .letE h0 h h1, hΓ => let ⟨a, b⟩ := to_ty h1 hΓ; ⟨((J.zeta (to_ty h0 hΓ).1 (to_ty h hΓ).1 a).regular hR.cl hΓ).2.1, b⟩
  | .proj (d := d) (p := p) (ls := ls) (Ps := Ps) hd h hf h1, hΓ => by
    obtain ⟨a, _, b⟩ := to_ty h1 hΓ
    have hp : p ∈ (sg H (m + 2) E).projections := List.mem_flatMap.2 ⟨_, hd, h⟩
    have hf : FitsIn ((sg H (m + 2) E).H.p p) (m + 2) ls := ⟨_, rfl, fits_up.2 (hK.proj d hd p h ▸ hf)⟩
    have hl := hR.head_len hp hΓ b
    obtain ⟨_, c⟩ := hR.proj_over hp hΓ hl hf b
    obtain ⟨_, c'⟩ := hR.proj_cong hp hΓ hl hf b a
    exact ⟨.proj hp hl hf b a c, _, c'⟩
  | .proofProj (d := d) (p := p) hd h h0 hf h1 h2, hΓ => by
    obtain ⟨a, _, b⟩ := to_ty h2 hΓ
    have f := (to_ty h1 trivial).1
    obtain ⟨u, b0⟩ := hR.prf_use (List.mem_flatMap.2 ⟨_, hd, h⟩) hΓ ⟨_, rfl, fits_up.2 (hK.prf d hd p h ▸ hf)⟩ h0 b
    exact ⟨.projP u f b0 a (hR.projP_over u hΓ f b0), _, hR.projP_cong u hΓ f b0 a⟩
  | .lit h, hΓ => let ⟨a, b⟩ := to_ty h hΓ; ⟨((J.lit a).regular hR.cl hΓ).2.1, b⟩
  | .conv h h1, hΓ => by
    obtain ⟨a, _, b⟩ := to_ty h hΓ
    have c := (to_eq h1 hΓ).1 _ (.inl b)
    exact ⟨.conv a c, _, (c.regular hR.cl hΓ).2.2⟩

theorem to_eq {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → CtxOK (sg H (m + 2) E) n Γ → PE H m E n Γ e e' ∧ TU H m E n Γ e ∧ TU H m E n Γ e'
  | .refl h, hΓ => by have a := to_ty h hΓ; exact ⟨.of hT hK hR hΓ a.1, .inl ⟨_, a⟩, .inl ⟨_, a⟩⟩
  | .symm h, hΓ => by
    obtain ⟨a, b, c⟩ := to_eq h hΓ
    refine ⟨fun T h => ?_, c, b⟩
    have d := a T h.symm
    exact d.symm' (d.regular hR.cl hΓ).1
  | .trans h h1, hΓ => by
    obtain ⟨a, b, _⟩ := to_eq h hΓ
    obtain ⟨c, _, d⟩ := to_eq h1 hΓ
    refine ⟨fun T h => ?_, b, d⟩
    rcases h with h | h
    · have e := a T (.inl h); exact .trans e (c T (.inl (e.regular hR.cl hΓ).2.2))
    · have e := c T (.inr h); exact .trans (a T (.inr (e.regular hR.cl hΓ).2.1)) e
  | .sort h h' hq, hΓ => by
    refine ⟨fun T h1 => ?_, .inr h, .inr h'⟩
    have s := h1.elim (fun h => (h.sort_inv hR.cl hΓ).2) fun h => (h.sort_inv hR.cl hΓ).2.equiv hq.symm
    exact PE.of hT hK hR hΓ (.sort h h' hq s) T h1
  | .const h h1 hq, hΓ => by
    have a := to_ty h hΓ; have b := to_ty h1 hΓ
    refine ⟨?_, .inl ⟨_, a⟩, .inl ⟨_, b⟩⟩
    have g := a.1.gen hR hΓ
    have s := b.1.levels.1
    cases g with | const hc e hl hs hf _ =>
      subst e
      exact .of hT hK hR hΓ (cst_ty hT hK hR hc hl hs s hq hf).1
  | .app h h1 h2 h3 h4 h5, hΓ => by
    obtain ⟨a, _, a'⟩ := to_ty h hΓ
    have b := (to_eq h2 hΓ).1 _ (.inl a)
    have c := (to_eq h5 hΓ).1 _ (.inl (to_ty h3 hΓ).1)
    obtain ⟨_, _, p, q⟩ := a'.pi_inv hR.cl hΓ
    have d := J.app p q b c
    have r := d.regular hR.cl hΓ
    have t := q.inst hR.cl hΓ (to_ty h3 hΓ).1
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, r.2.1, _, t⟩, .inl ⟨_, r.2.2, _, t⟩⟩
  | .lam h _ h1 h2, hΓ => by
    have a := (to_ty h hΓ).1
    have b := (to_eq h1 hΓ).1 _ (.inl a)
    have a' := (b.regular hR.cl hΓ).2.2
    have hΓ' : CtxOK (sg H (m + 2) E) n (_ :: Γ) := ⟨⟨_, a⟩, hΓ⟩
    obtain ⟨c, d, d'⟩ := to_eq h2 hΓ'
    refine ⟨fun T h => ?_, ?_, ?_⟩
    · rcases h with h | h
      · have g := h.gen hR hΓ
        cases g with | lam _ _ p q _ r => exact (J.lam a b p (c _ (.inl q))).convT r
      · have g := h.gen hR hΓ
        cases g with | lam _ _ p q _ r =>
          have q' := J.ctx hR.cl hΓ (.symmS b) q
          have p' := J.ctx hR.cl hΓ (.symmS b) p
          exact ((J.lam a b p' (c _ (.inr q'))).conv (.pi a b p')).convT r
    · rcases d with ⟨_, d, _, e⟩ | d
      · exact .inl ⟨_, .lam a a e d, _, .pi a a e⟩
      · exact .inr d
    · rcases d' with ⟨_, d, _, e⟩ | d
      · have d := J.ctx hR.cl hΓ b d; have e := J.ctx hR.cl hΓ b e
        exact .inl ⟨_, .lam a' a' e d, _, .pi a' a' e⟩
      · exact .inr d
  | .pi h _ h1 h2 h3, hΓ => by
    obtain ⟨a, _, a'⟩ := to_ty h hΓ
    have b := (to_eq h1 hΓ).1 _ (.inl a)
    have hΓ' : CtxOK (sg H (m + 2) E) n (_ :: Γ) := ⟨⟨_, a⟩, hΓ⟩
    obtain ⟨c, _, c'⟩ := to_ty h2 hΓ'
    have d := J.pi a b ((to_eq h3 hΓ').1 _ (.inl c))
    have r := d.regular hR.cl hΓ
    obtain ⟨s, k⟩ := a'.sort_inv hR.cl hΓ
    obtain ⟨s', k'⟩ := c'.sort_inv hR.cl hΓ'
    have t := J.sort (E := sg H (m + 2) E) (Γ := Γ) (l := .imax _ _) (l' := .imax _ _) ⟨s, s'⟩ ⟨s, s'⟩ .rfl (k.imax k')
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, r.2.1, _, t⟩, .inl ⟨_, r.2.2, _, t⟩⟩
  | .proj h h1 h2, hΓ => by
    have a := to_ty h hΓ; have b := to_ty h1 hΓ
    refine ⟨?_, .inl ⟨_, a⟩, .inl ⟨_, b⟩⟩
    have g := a.1.gen hR hΓ
    cases g with
    | proj hp e1 e2 hl hf _ h5 h6 h7 =>
      subst e1 e2
      obtain ⟨_, o⟩ := hR.proj_over hp hΓ hl hf h5
      exact .of hT hK hR hΓ (.proj hp hl hf h5 ((to_eq h2 hΓ).1 _ (.inl h6)) o)
    | projP u f e1 e2 _ h5 h6 o h7 =>
      subst e1 e2
      exact .of hT hK hR hΓ (.projP u f h5 ((to_eq h2 hΓ).1 _ (.inl h6)) o)
  | .beta h h1, hΓ => by
    obtain ⟨a, _, a'⟩ := to_ty h1 hΓ
    obtain ⟨b, _, b'⟩ := to_ty h ⟨⟨_, a'⟩, hΓ⟩
    have d := J.beta a' b' b a
    have r := d.regular hR.cl hΓ
    have t := b'.inst hR.cl hΓ a
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, r.2.1, _, t⟩, .inl ⟨_, r.2.2, _, t⟩⟩
  | .eta h, hΓ => by
    obtain ⟨a, _, a'⟩ := to_ty h hΓ
    obtain ⟨_, _, p, q⟩ := a'.pi_inv hR.cl hΓ
    have d := J.eta p q a
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, (d.regular hR.cl hΓ).2.1, _, a'⟩, .inl ⟨_, a, _, a'⟩⟩
  | .proofIrrel h h1 h2, hΓ => by
    have a := to_ty h1 hΓ; have b := to_ty h2 hΓ
    exact ⟨.of hT hK hR hΓ (.proofIrrel (to_ty h hΓ).1 a.1 b.1), .inl ⟨_, a⟩, .inl ⟨_, b⟩⟩
  | .zeta h0 h h1, hΓ => by
    have a := to_ty h1 hΓ
    have d := J.zeta (to_ty h0 hΓ).1 (to_ty h hΓ).1 a.1
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, (d.regular hR.cl hΓ).2.1, a.2⟩, .inl ⟨_, a⟩⟩
  | .lit h, hΓ => by
    have a := to_ty h hΓ
    have d := J.lit a.1
    exact ⟨.of hT hK hR hΓ d, .inl ⟨_, (d.regular hR.cl hΓ).2.1, a.2⟩, .inl ⟨_, a⟩⟩
  | .eqn (d := d) (q := q) (ls := ls) hd h h1 h2 h3, hΓ => by
    have hq : q ∈ (sg H (m + 2) E).eqns := List.mem_flatMap.2 ⟨_, hd, h⟩
    have hf : Fits (H (eqnName q) + 2) (m + 2) ls := fits_up.2 (hK.eqn d hd q h ▸ h3)
    obtain ⟨_, _, t, a, b⟩ := (hT.eqn q hq).typed (hT.at _).closed
    have lv {e A : Term} (h : J (sg H (H (eqnName q) + 2) E) q.univs [] e e A) : J (sg H (m + 2) E) n Γ (e.instL ls) (e.instL ls) (A.instL ls) :=
      (J.lv (E := sg H (m + 2) E) (k := H (eqnName q) + 2) (n := n) hR.cl hR.typed.sig.lev h1 h2 h2 .rfl hf (Γ := []) trivial h).anywhere hR.cl
    have t := lv t; have a := lv a; have b := lv b
    exact ⟨.of hT hK hR hΓ (.eqn hq h1 h2 ⟨_, rfl, hf⟩ a b), .inl ⟨_, a, _, t⟩, .inl ⟨_, b, _, t⟩⟩
end

/-- Typing within `m` is typed equality within `m + 2`. -/
theorem _root_.OwnTheory.HTb.toJ {Γ : Ctx} (hΓ : CtxOK (sg H (m + 2) E) n Γ) {e A : Term} (h : HTb H m E n Γ e A) : J (sg H (m + 2) E) n Γ e e A := (to_ty hT hK hR h hΓ).1

/-- Convertible terms are equal when one is typed. -/
theorem _root_.OwnTheory.DEb.toJ {Γ : Ctx} (hΓ : CtxOK (sg H (m + 2) E) n Γ) {e e' T : Term} (h : DEb H m E n Γ e e') (h' : J (sg H (m + 2) E) n Γ e e T) : J (sg H (m + 2) E) n Γ e e' T :=
  (to_eq hT hK hR h hΓ).1 T (.inl h')

end
end TE
