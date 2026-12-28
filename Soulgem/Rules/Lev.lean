module

public import Soulgem.Rules.Sound

/-! Equal levels for the parameters give equal terms, and a value depends only on the constants of the term. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem _root_.LeanRules.LevelsEquiv.len {ls ls' : List Level} (h : LevelsEquiv ls ls') : ls.length = ls'.length := by
  have := congrArg List.length (h fun _ => 0); simpa using this

theorem _root_.LeanRules.LevelsEquiv.get {ls ls' : List Level} (h : LevelsEquiv ls ls') (i : Nat) (v : Nat → Nat) : (ls[i]?.getD (.param i)).eval v = (ls'[i]?.getD (.param i)).eval v := by
  have h1 := congrArg (·[i]?) (h v)
  simp only [List.getElem?_map] at h1
  cases h2 : ls[i]? <;> cases h3 : ls'[i]? <;> simp_all

theorem _root_.LeanRules.LevelsEquiv.rfl {ls : List Level} : LevelsEquiv ls ls := fun _ => Eq.refl _
theorem _root_.LeanRules.LevelsEquiv.symm {ls ls' : List Level} (h : LevelsEquiv ls ls') : LevelsEquiv ls' ls := fun v => (h v).symm
theorem _root_.LeanRules.LevelsEquiv.trans {ls ls' ls'' : List Level} (h : LevelsEquiv ls ls') (h' : LevelsEquiv ls' ls'') : LevelsEquiv ls ls'' := fun v => (h v).trans (h' v)

theorem _root_.LeanRules.LevelsEquiv.inst {us us' ls ls' : List Level} (h : LevelsEquiv us us') (h' : LevelsEquiv ls ls') :
    LevelsEquiv (us.map (·.inst ls)) (us'.map (·.inst ls')) := fun v => by
  have e {us ls : List Level} : (us.map (·.inst ls)).map (·.eval v) = us.map (·.eval fun i => (ls[i]?.getD (.param i)).eval v) := by
    rw [List.map_map]; exact List.map_congr_left fun l _ => Level.eval_inst
  rw [e, e, funext fun i => LevelsEquiv.get h' i v]; exact h _

section
variable {k M : Nat} {ls : List Level} (hf : Fits k M ls)
include hf

theorem inst_room {b : Nat} {v : Nat → Nat} (hv : ∀ i, v i ≤ b + 1) {m : Nat} (hl : ls.length = m) (i : Nat) :
    (if i < m then (ls[i]?.getD (.param i)).eval v else 0) ≤ b + (M - k) + 1 := by
  split
  · have h1 : i < ls.length := by omega
    have := hf.2 _ (List.getElem_mem h1) b v hv
    have := hf.1
    rw [List.getElem?_eq_getElem h1, Option.getD_some]; omega
  · exact Nat.zero_le _

theorem _root_.OwnTheory.Within.inst {l : Level} {m j : Nat} (h : l.Scoped m) (hl : ls.length = m) (hj : j ≤ k + 1) (hd : Within l (k + 1 - j)) :
    Within (l.inst ls) (M + 1 - j) := fun b v hv => by
  rw [Level.eval_inst, Level.eval_congr h (w := fun i => if i < m then (ls[i]?.getD (.param i)).eval v else 0) fun i hi => by simp only [hi, ite_true]]
  have := hd (b + (M - k)) _ (inst_room hf hv hl)
  have := hf.1
  omega

theorem _root_.OwnTheory.Fits.inst {j m : Nat} {us : List Level} (h : ∀ l ∈ us, l.Scoped m) (hl : ls.length = m) (hj : Fits j k us) :
    Fits j M (us.map (·.inst ls)) := by
  refine ⟨Nat.le_trans hj.1 hf.1, fun l' h' => ?_⟩
  obtain ⟨l, h1, rfl⟩ := List.mem_map.1 h'
  exact (hj.2 l h1).inst hf (h l h1) hl (Nat.le_succ_of_le hj.1)
end

/-- The levels in the constants of an environment are declared. -/
structure EnvLev (E : Sig) : Prop where
  const : ∀ c ∈ E.consts, LScoped c.univs c.type
  eqn : ∀ q ∈ E.eqns, LScoped q.univs q.lhs ∧ LScoped q.univs q.rhs
  proj : ∀ p ∈ E.projections, LScoped p.univs p.type

section
variable {E : Sig} {n m : Nat}

/-- The variables have their types at both lists of levels. -/
def LvlCtx (E : Sig) (n : Nat) (Θ Γ : Ctx) (ls ls' : List Level) : Prop :=
  ∀ i A, Γ[i]? = some A → J E n Θ (.var i) (.var i) ((A.shift (i + 1) 0).instL ls) ∧ J E n Θ (.var i) (.var i) ((A.shift (i + 1) 0).instL ls')

variable (hE : ClosedEnv E) (hL : EnvLev E)
include hE

theorem LvlCtx.up {Θ Γ : Ctx} {ls ls' : List Level} (h : LvlCtx E n Θ Γ ls ls') {A : Term} {l l' : Level} (hA : J E n Θ (A.instL ls) (A.instL ls) (.sort l))
    (hA' : J E n Θ (A.instL ls) (A.instL ls') (.sort l')) : LvlCtx E n (A.instL ls :: Θ) (A :: Γ) ls ls' := by
  intro i B hB
  cases i with
  | zero =>
    cases hB
    have h1 : J E n (A.instL ls :: Θ) (.var 0) (.var 0) ((A.instL ls).shift 1 0) := .var (i := 0) (A := A.instL ls) rfl (hA.weaken hE)
    rw [instL_shift, instL_shift]
    exact ⟨h1, .conv h1 (hA'.weaken hE)⟩
  | succ i =>
    have e {ls : List Level} : (B.shift (i + 1 + 1) 0).instL ls = ((B.shift (i + 1) 0).instL ls).shift 1 0 := by
      rw [← instL_shift, shift_shift (Nat.le_refl _) (Nat.zero_le _)]
    rw [e, e]
    exact ⟨(h i B hB).1.weaken hE, (h i B hB).2.weaken hE⟩

include hL

/-- Typed equality at equal levels. -/
theorem J.instL₀ {Γ : Ctx} {e e' A : Term} (h : J E m Γ e e' A) : ∀ {ls ls' : List Level}, ls.length = m → (∀ l ∈ ls, l.Scoped n) → (∀ l ∈ ls', l.Scoped n) →
    LevelsEquiv ls ls' → ∀ {M}, Fits E.M M ls → ∀ {Θ : Ctx}, CtxOK (E.at M) n Θ → LvlCtx (E.at M) n Θ Γ ls ls' → J (E.at M) n Θ (e.instL ls) (e'.instL ls') (A.instL ls) := by
  have sc {us ls : List Level} (h : ∀ l ∈ us, l.Scoped m) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) : ∀ l ∈ us.map (·.inst ls), l.Scoped n := fun l hl' => by
    obtain ⟨l', h1, rfl⟩ := List.mem_map.1 hl'; exact Level.inst_scoped (h _ h1) hl hs
  have dg {Θ Γ : Ctx} {M : Nat} {ls ls' : List Level} (hx : LvlCtx (E.at M) n Θ Γ ls ls') : LvlCtx (E.at M) n Θ Γ ls ls := fun i A hA => ⟨(hx i A hA).1, (hx i A hA).1⟩
  have sw {Θ Γ : Ctx} {M : Nat} {ls ls' : List Level} (hx : LvlCtx (E.at M) n Θ Γ ls ls') : LvlCtx (E.at M) n Θ Γ ls' ls := fun i A hA => ⟨(hx i A hA).2, (hx i A hA).1⟩
  induction h with
  | var hA _ _ => exact fun _ _ _ _ _ _ _ _ hc => (hc _ _ hA).1
  | sort h h' he hw =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hc
    exact .sort (Level.inst_scoped h hl hs) (Level.inst_scoped h' (hq.len ▸ hl) hs') (he.inst hq) (hw.inst hf (j := 1) h hl (Nat.le_add_left _ _))
  | @const Γ c us us' l hc hl h1 h2 h3 hw _ ih =>
    intro ls ls' hl' hs hs' hq M hf Θ hΘ hx
    have h4 := ih hl' hs hs' hq hf hΘ hx
    rw [instL_instL (hl ▸ hL.const _ hc), instL_instL (h3.len ▸ hl ▸ hL.const _ hc)] at h4
    rw [instL_instL (hl ▸ hL.const _ hc)]
    exact .const hc (by rw [List.length_map, hl]) (sc h1 hl' hs) (sc h2 (hq.len ▸ hl') hs') (h3.inst hq) (hf.inst h1 hl' hw) h4
  | app hA hB _ _ i1 i2 i3 i4 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    rw [instL_inst]
    exact .app h1 (i2 hl hs hs .rfl hf ⟨⟨_, h1⟩, hΘ⟩ ((dg hx).up hE.at h1 h1)) (i3 hl hs hs' hq hf hΘ hx) (i4 hl hs hs' hq hf hΘ hx)
  | lam hA hAA hB _ i0 i1 i2 i3 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i0 hl hs hs .rfl hf hΘ (dg hx)
    have h2 : CtxOK (E.at M) n (_ :: Θ) := ⟨⟨_, h1⟩, hΘ⟩
    exact .lam h1 (i1 hl hs hs' hq hf hΘ hx) (i2 hl hs hs .rfl hf h2 ((dg hx).up hE.at h1 h1)) (i3 hl hs hs' hq hf h2 (hx.up hE.at h1 (i0 hl hs hs' hq hf hΘ hx)))
  | pi hA hAA hB i0 i1 i2 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i0 hl hs hs .rfl hf hΘ (dg hx)
    have h2 : CtxOK (E.at M) n (_ :: Θ) := ⟨⟨_, h1⟩, hΘ⟩
    exact .pi h1 (i1 hl hs hs' hq hf hΘ hx) (i2 hl hs hs' hq hf h2 (hx.up hE.at h1 (i0 hl hs hs' hq hf hΘ hx)))
  | @proj Γ p s s' us Ps l l' hp hu hw hp0 _ _ i1 i2 i3 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    have h2 := i2 hl hs hs' hq hf hΘ hx
    have h0 : CtxOK (E.at M) n (_ :: Θ) := ⟨⟨_, h1⟩, hΘ⟩
    have h3 := i3 hl hs hs .rfl hf h0 ((dg hx).up hE.at h1 h1)
    have e1 {Ps : List Term} {u : Term} : (Projection.at p us Ps u).instL ls = Projection.at p (us.map (·.inst ls)) (Ps.map (·.instL ls)) (u.instL ls) := by
      simp only [Projection.at, instL_apps, List.map_append, List.map_cons, List.map_nil, instL_instL (hu ▸ hL.proj _ hp)]
    have e2 : (Projection.over p us Ps).instL ls = Projection.over p (us.map (·.inst ls)) (Ps.map (·.instL ls)) := by
      rw [Projection.over, e1, List.map_map, Projection.over, List.map_map]
      congr 1; exact List.map_congr_left fun P _ => instL_shift
    rw [e2] at h3; rw [e1]
    simp only [instL_apps, Term.instL] at h1 h2 h3
    exact .proj hp (by rw [List.length_map, hu]) (hw.imp fun _ h => ⟨h.1, hf.inst (all_apps.1 hp0.levels.1).1 hl h.2⟩) h1 h2 h3
  | @projP Γ p s s' us Ps hp _ hp0 _ _ i0 i1 i2 i3 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h4 := i0 hl hs hs .rfl hf (Θ := []) trivial nofun
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    have h2 := i2 hl hs hs' hq hf hΘ hx
    have h0 : CtxOK (E.at M) n (_ :: Θ) := ⟨⟨_, h1⟩, hΘ⟩
    have h3 := i3 hl hs hs .rfl hf h0 ((dg hx).up hE.at h1 h1)
    have hcl : LScoped us.length p.type := by rw [hp.len]; exact hp.lev.1
    have hfl : LScoped us.length p.family := by rw [hp.len]; exact hp.lev.2.1
    have e1 {Ps : List Term} {u : Term} : (Projection.at p.pj us Ps u).instL ls = Projection.at p.pj (us.map (·.inst ls)) (Ps.map (·.instL ls)) (u.instL ls) := by
      simp only [Projection.at, instL_apps, List.map_append, List.map_cons, List.map_nil, instL_instL hcl]
    have e2 : (Projection.over p.pj us Ps).instL ls = Projection.over p.pj (us.map (·.inst ls)) (Ps.map (·.instL ls)) := by
      rw [Projection.over, e1, List.map_map, Projection.over, List.map_map]
      congr 1; exact List.map_congr_left fun P _ => instL_shift
    rw [e2] at h3; rw [e1]
    rw [instL_instL hcl, instL_instL hfl] at h4
    simp only [instL_apps, Term.instL] at h1 h2 h3
    refine .projP ⟨hp.toPrfOK.at, by rw [List.length_map, hp.len], hp.fits.imp fun _ h => ⟨h.1, hf.inst (all_apps.1 hp0.levels.1).1 hl h.2⟩, fun l hl v => ?_⟩ h4 h1 h2 h3
    rw [← Level.inst_inst (by rw [hp.len]; exact hp.lev.2.2 l hl), Level.eval_inst]; exact hp.zero l hl _
  | symm hA _ i1 i2 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have hl' := hq.len ▸ hl
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    exact .trans (.trans (.symm h1 (i2 hl hs hs .rfl hf hΘ (dg hx))) (i2 hl hs hs' hq hf hΘ hx))
      (.conv (.symm (i1 hl' hs' hs' .rfl (hf.equiv hq) hΘ (dg (sw hx))) (i2 hl' hs' hs' .rfl (hf.equiv hq) hΘ (dg (sw hx)))) (i1 hl' hs' hs hq.symm (hf.equiv hq) hΘ (sw hx)))
  | symmS h0 i =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have hl' := hq.len ▸ hl
    exact .trans (.trans (.symmS (i hl hs hs .rfl hf hΘ (dg hx))) (i hl hs hs' hq hf hΘ hx))
      (.sortc (.symmS (i hl' hs' hs' .rfl (hf.equiv hq) hΘ (dg (sw hx)))) (Level.inst_scoped h0.levels.2.2 hl hs) (.inst (us := [_]) (us' := [_]) .rfl hq.symm))
  | sortc _ h1 hq1 i => exact fun hl hs hs' hq _ hf Θ hΘ hx => .sortc (i hl hs hs' hq hf hΘ hx) (Level.inst_scoped h1 hl hs) (.inst (us := [_]) (us' := [_]) hq1 .rfl)
  | trans _ _ i1 i2 => exact fun hl hs hs' hq _ hf Θ hΘ hx => .trans (i1 hl hs hs .rfl hf hΘ (dg hx)) (i2 hl hs hs' hq hf hΘ hx)
  | conv _ _ i1 i2 => exact fun hl hs hs' hq _ hf Θ hΘ hx => .conv (i1 hl hs hs' hq hf hΘ hx) (i2 hl hs hs .rfl hf hΘ (dg hx))
  | beta hA hB hb ha i1 i2 i3 i4 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    have h2 : CtxOK (E.at M) n (_ :: Θ) := ⟨⟨_, h1⟩, hΘ⟩
    have h3 := i4 hl hs hs .rfl hf hΘ (dg hx)
    have h4 := i4 hl hs hs' hq hf hΘ hx
    have hx' := (dg hx).up hE.at h1 h1
    rw [instL_inst, instL_inst]
    refine .trans (.beta h1 (i2 hl hs hs .rfl hf h2 hx') (i3 hl hs hs .rfl hf h2 hx') h3) ?_
    have h5 := (i3 hl hs hs' hq hf h2 (hx.up hE.at h1 (i1 hl hs hs' hq hf hΘ hx))).subst_eq hE.at
      ((SubEq.id hE.at hΘ).snoc (by rw [subst_var]; exact h3) (by rw [subst_var]; exact (h4.regular hE.at hΘ).2.2) (by rw [subst_var]; exact h4))
    simp only [← inst_push] at h5
    exact h5
  | eta hA hB he i1 i2 i3 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx)
    refine .trans ?_ (i3 hl hs hs' hq hf hΘ hx)
    simp only [Term.instL, instL_shift]
    exact .eta h1 (i2 hl hs hs .rfl hf ⟨⟨_, h1⟩, hΘ⟩ ((dg hx).up hE.at h1 h1)) (i3 hl hs hs .rfl hf hΘ (dg hx))
  | proofIrrel _ _ _ i1 i2 i3 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    exact .trans (.proofIrrel (i1 hl hs hs .rfl hf hΘ (dg hx)) (i2 hl hs hs .rfl hf hΘ (dg hx)) (i3 hl hs hs .rfl hf hΘ (dg hx))) (i3 hl hs hs' hq hf hΘ hx)
  | zeta _ _ _ i0 i1 i2 =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    refine .trans ?_ (i2 hl hs hs' hq hf hΘ hx)
    have h1 := i2 hl hs hs .rfl hf hΘ (dg hx)
    rw [instL_inst] at h1 ⊢
    exact .zeta (i0 hl hs hs .rfl hf hΘ (dg hx)) (i1 hl hs hs .rfl hf hΘ (dg hx)) h1
  | lit _ ih =>
    intro ls ls' hl hs hs' hq M hf Θ hΘ hx
    refine .trans ?_ (ih hl hs hs' hq hf hΘ hx)
    have h1 := ih hl hs hs .rfl hf hΘ (dg hx)
    rw [expand_instL] at h1 ⊢
    exact .lit h1
  | @eqn Γ q us A hq hu h0 hw _ _ i1 i2 =>
    intro ls ls' hl hs hs' hq' M hf Θ hΘ hx
    refine .trans ?_ (i2 hl hs hs' hq' hf hΘ hx)
    have h1 := i1 hl hs hs .rfl hf hΘ (dg hx); have h2 := i2 hl hs hs .rfl hf hΘ (dg hx)
    rw [instL_instL (hu ▸ (hL.eqn _ hq).1)] at h1 ⊢
    rw [instL_instL (hu ▸ (hL.eqn _ hq).2)] at h2 ⊢
    exact .eqn hq (by rw [List.length_map, hu]) (sc h0 hl hs) (hw.imp fun _ h => ⟨h.1, hf.inst h0 hl h.2⟩) h1 h2
/-- A derivation within `k`, at levels that fit `k` into the budget. -/
theorem J.instL {k : Nat} {Γ : Ctx} {e e' A : Term} (h : J (E.at k) m Γ e e' A) {ls ls' : List Level} (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n)
    (hs' : ∀ l ∈ ls', l.Scoped n) (hq : LevelsEquiv ls ls') (hf : Fits k E.M ls) {Θ : Ctx} (hΘ : CtxOK E n Θ) (hx : LvlCtx E n Θ Γ ls ls') :
    J E n Θ (e.instL ls) (e'.instL ls') (A.instL ls) := J.instL₀ (E := E.at k) (M := E.M) hE.at ⟨hL.1, hL.2, hL.3⟩ h hl hs hs' hq hf hΘ hx
end

/-! ### Constants in a term -/

/-- The constants of a term and the types of its projections satisfy `P`, and its literals `Q`. -/
abbrev Used (P : Name → Prop) (Q : Literal → Prop) : Leaf := { const := fun c _ => P c, proj := fun T _ => P T, lit := Q }

def litNat (P : Name → Prop) : Literal → Prop
  | .nat 0 => P `Nat.zero
  | .nat (_ + 1) => P `Nat.zero ∧ P `Nat.succ
  | _ => True

/-- The constants of the constructor form of a literal satisfy `P`. -/
def litUses (P : Name → Prop) : Literal → Prop
  | .nat n => litNat P (.nat n)
  | l => l.expand.All (Used P (litNat P))

abbrev Uses (P : Name → Prop) (t : Term) : Prop := t.All (Used P (litUses P))

section
variable {P : Name → Prop} {Q : Literal → Prop}

theorem uses_expand {l : Literal} (h : Uses P l.expand) : Uses P (.lit l) := by
  match l with
  | .nat 0 => exact h
  | .nat (n + 1) =>
    cases n with
    | zero => exact ⟨h.2, h.1⟩
    | succ n => exact h.2
  | .str s =>
    have h1 : (Literal.str s).expand.All (Used P (litNat P)) := h.mono (hl := (fun l h => by cases l <;> first | exact h | trivial))
    exact h1
  | .bytes s =>
    have h1 : (Literal.bytes s).expand.All (Used P (litNat P)) := h.mono (hl := (fun l h => by cases l <;> first | exact h | trivial))
    exact h1

theorem Uses.mono {P' : Name → Prop} (hh : ∀ c, P c → P' c) {t : Term} (h : Uses P t) : Uses P' t := All.mono h (fun _ h => h) (fun c _ => hh c) (fun T _ => hh T) (hl := fun l hl => by
  cases l with
  | nat n => cases n <;> first | exact hh _ hl | exact ⟨hh _ hl.1, hh _ hl.2⟩
  | str | bytes => exact All.mono hl (hc := fun c _ => hh c) (hp := fun T _ => hh T) (hl := fun l hl => by
      cases l with
      | nat n => cases n <;> first | exact hh _ hl | exact ⟨hh _ hl.1, hh _ hl.2⟩
      | str | bytes => trivial))

/-- The constants of a signature. -/
def Sig.Has (E : Sig) (c : Name) : Prop := ∃ d ∈ E.consts, d.name = c

/-- A typed term uses declared constants. -/
theorem J.uses {E : Sig} {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : Uses E.Has e ∧ Uses E.Has e' ∧ Uses E.Has A :=
  h.all (Q := Used E.Has (litUses E.Has)) { sort := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩, const := fun h _ _ _ _ _ => ⟨⟨_, h, rfl⟩, _, h, rfl⟩, imax := fun _ _ => trivial, equiv := fun _ _ _ => trivial, proj := id, lit := uses_expand }

theorem val_congr {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {I I' : Name → List Level → D} {L L' : Literal → D} {v : Nat → Nat}
    (hI : ∀ c, P c → I c = I' c) (hL : ∀ l, Q l → L l = L' l) {t : Term} (h : t.All (Used P Q)) : ∀ {ρ σ}, val S I L v t ρ σ = val S I' L' v t ρ σ := by
  induction t with
  | var | sort => exact rfl
  | const c ls => exact congrFun (hI c h) ls
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => intro ρ σ; simp only [val, i1 h.1, i2 h.2]
  | letE _ _ _ i1 i2 i3 => intro ρ σ; simp only [val, i2 h.2.1, i3 h.2.2]
  | proj _ _ _ i1 => intro ρ σ; simp only [val, i1 h.2]
  | lit l => exact hL l h
end

/-! ### Free variables -/

/-- `E'` has what `E` has, at the same heights, and at least its budget. -/
structure Sig.Le (E E' : Sig) : Prop where
  consts : ∀ c ∈ E.consts, c ∈ E'.consts
  eqns : ∀ q ∈ E.eqns, q ∈ E'.eqns
  projections : ∀ p ∈ E.projections, p ∈ E'.projections
  prf : ∀ p ∈ E.prf, p ∈ E'.prf
  ht : E.H = E'.H
  bud : E.M ≤ E'.M

theorem Sig.Le.const {E E' : Sig} (h : E.Le E') : ∀ c ∈ E.consts, c ∈ E'.consts := h.consts
theorem Sig.Le.eqn {E E' : Sig} (h : E.Le E') : ∀ q ∈ E.eqns, q ∈ E'.eqns := h.eqns
theorem Sig.Le.proj {E E' : Sig} (h : E.Le E') : ∀ p ∈ E.projections, p ∈ E'.projections := h.projections
theorem Sig.Le.at {E E' : Sig} (h : E.Le E') {M M' : Nat} (hM : M ≤ M') : (E.at M).Le (E'.at M') := ⟨h.consts, h.eqns, h.projections, h.prf, h.ht, hM⟩
theorem Sig.at_le {E : Sig} {M : Nat} (h : E.M ≤ M) : E.Le (E.at M) := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, h⟩

theorem LvOK.mono {E E' : Sig} (hE : E.Le E') {n : Nat} {c : Const} {ls : List Level} (h : LvOK E n c ls) : LvOK E' n c ls := ⟨h.len, h.sc, hE.ht ▸ h.fit.mono hE.bud⟩
theorem FitsIn.mono {h : Nat → Prop} {M M' : Nat} {ls : List Level} (hM : M ≤ M') (h1 : FitsIn h M ls) : FitsIn h M' ls := h1.imp fun _ h => ⟨h.1, h.2.mono hM⟩

theorem PUse.mono {E E' : Sig} (hE : E.Le E') {p : ProofProjection} {ls : List Level} (h : PUse E p ls) : PUse E' p ls :=
  ⟨⟨hE.prf _ h.mem, h.lev, h.con.imp fun _ h => ⟨hE.consts _ h.1, h.2⟩⟩, h.len, hE.ht ▸ h.fits.mono hE.bud, h.zero⟩

theorem J.mono {E E' : Sig} (hE : E.Le E') {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : J E' n Γ e e' A := by
  induction h with
  | var h _ ih => exact .var h ih
  | sort h h' h2 h3 => exact .sort h h' h2 (h3.mono hE.bud)
  | const hc hl h1 h2 h3 hf _ ih => exact .const (hE.consts _ hc) hl h1 h2 h3 (hE.ht ▸ hf.mono hE.bud) ih
  | app _ _ _ _ i1 i2 i3 i4 => exact .app i1 i2 i3 i4
  | lam _ _ _ _ i1 i2 i3 i4 => exact .lam i1 i2 i3 i4
  | pi _ _ _ i1 i2 i3 => exact .pi i1 i2 i3
  | proj hp hl hf _ _ _ i1 i2 i3 => exact .proj (hE.projections _ hp) hl (hE.ht ▸ hf.mono hE.bud) i1 i2 i3
  | projP hp _ _ _ _ i0 i1 i2 i3 => exact .projP (hp.mono hE) i0 i1 i2 i3
  | symm _ _ i1 i2 => exact .symm i1 i2
  | symmS _ i => exact .symmS i
  | trans _ _ i1 i2 => exact .trans i1 i2
  | conv _ _ i1 i2 => exact .conv i1 i2
  | sortc _ h hq i => exact .sortc i h hq
  | beta _ _ _ _ i1 i2 i3 i4 => exact .beta i1 i2 i3 i4
  | eta _ _ _ i1 i2 i3 => exact .eta i1 i2 i3
  | proofIrrel _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3
  | zeta _ _ _ i0 i1 i2 => exact .zeta i0 i1 i2
  | lit _ ih => exact .lit ih
  | eqn hq hl hs hf _ _ i1 i2 => exact .eqn (hE.eqns _ hq) hl hs (hE.ht ▸ hf.mono hE.bud) i1 i2

theorem Closed.mono {E₀ E E' : Sig} {n : Nat} {S : Sys E₀ n} (h : Closed E' S) (hE : E.Le E') : Closed E S where
  sub h1 := h.sub (h1.mono hE)
  pair h1 h2 h3 := h.pair (h1.mono hE) (h2.mono hE) (h3.mono hE)
  beta h1 h2 h3 := h.beta (h1.mono hE) (h2.mono hE) (h3.mono hE)
  srt := h.srt
  arg hc ht hl := h.arg (hE.consts _ hc) ht (hl.mono hE)
  prj hp hl hf h1 h2 := h.prj (hE.projections _ hp) hl (hE.ht ▸ hf.mono hE.bud) (h1.mono hE) (h2.mono hE)
end Inj
