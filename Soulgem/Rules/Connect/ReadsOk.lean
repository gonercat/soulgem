module

public import Soulgem.Rules.Connect.RecBNear
public import Soulgem.Rules.Connect.BlockNames

/-! **The record is read by the block of the rules**: every stored type and rule equals what the rules compute. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0 Respell RecLevels Heads size size_inst width ext1_one)
open Inj (J)

/-! ### The numbering of the levels of a recursor -/

theorem level_inst_inst {L L' : List Level} (h : L'.length ≤ L.length) : ∀ {l : Level}, (l.inst L).inst L' = l.inst (L.map (·.inst L'))
  | .zero => rfl
  | .succ a => congrArg Level.succ (level_inst_inst h (l := a))
  | .max a b | .imax a b => by simp only [Level.inst, level_inst_inst h (l := a), level_inst_inst h (l := b)]
  | .param i => by
    simp only [Level.inst, List.getElem?_map]
    cases h1 : L[i]? with
    | some l => rfl
    | none =>
      have := List.getElem?_eq_none_iff.1 h1
      simp [Level.inst, List.getElem?_eq_none (Nat.le_trans h this)]

theorem instL_twice {L L' : List Level} (h : L'.length ≤ L.length) : ∀ {t : Term}, (t.instL L).instL L' = t.instL (L.map (·.inst L'))
  | .var _ | .lit _ => rfl
  | .sort _ => congrArg Term.sort (level_inst_inst h)
  | .const c ls => by
    simp only [Term.instL, List.map_map]
    exact congrArg _ (List.map_congr_left fun l _ => level_inst_inst h)
  | .app a b | .lam a b | .pi a b => by simp only [Term.instL, instL_twice h (t := a), instL_twice h (t := b)]
  | .letE a b c => by simp only [Term.instL, instL_twice h (t := a), instL_twice h (t := b), instL_twice h (t := c)]
  | .proj _ _ a => by simp only [Term.instL, instL_twice h (t := a)]

section
variable {X : Inj.Sig} {Con : Inj.TyD → Prop} (R : TE.Ready X Con)
include R

/-- Terms near each other are equal after the renumbering too. -/
theorem first_eq {B : Block} {t t' T : Term} (h : Near X B.recUnivs ([]) t t') (ht : J X B.recUnivs ([]) (B.motiveFirst t) (B.motiveFirst t) T) :
    Eqv X B.recUnivs ([]) (B.motiveFirst t) (B.motiveFirst t') := by
  obtain ⟨T₀, h0⟩ : ∃ T₀, J X B.recUnivs ([]) t t T₀ := by
    rw [TE.motiveFirst_eq] at ht
    split at ht
    · next hl =>
      have hu : B.recUnivs = B.univs + 1 := by simp [Block.recUnivs, hl]
      have hU : ∀ l ∈ (Level.param B.univs) :: Level.params B.univs, ∃ i, i < B.recUnivs ∧ l = .param i := by
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨_, by omega, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
          have := List.mem_range.1 hi
          exact ⟨i, by omega, rfl⟩
      have hs : ∀ l ∈ (Level.param B.univs) :: Level.params B.univs, l.Scoped B.recUnivs := fun l hl => by
        obtain ⟨i, hi, rfl⟩ := hU l hl; exact hi
      have h1 := J.lv (E := X) (k := X.M) (Γ := []) R.cl R.typed.sig.lev (ls := (Level.param B.univs) :: Level.params B.univs) (by simp [Level.params, hu]) hs hs .rfl
        (TE.fits_param (Nat.le_refl _) fun l hl => (hU l hl).imp fun _ h => h.2) trivial ht
      rw [instL_twice (by simp [TE.mfl, Level.params]), TE.mf_levels, Port.instL_id] at h1
      exact ⟨_, h1⟩
    · exact ⟨_, ht⟩
  exact ⟨_, (Near.eq R h trivial h0).first R.typed.sig⟩

/-- A function applied, one step. -/
theorem beta_eqv {n : Nat} {Γ : Ctx} (hΓ : Inj.CtxOK X n Γ) {A b a T : Term} (h : J X n Γ (.app (.lam A b) a) (.app (.lam A b) a) T) : J X n Γ (.app (.lam A b) a) (b.inst a) T := by
  obtain ⟨_, _, hf, ha⟩ := h.app_inv R.cl hΓ
  cases hf.gen R hΓ with
  | lam _ hA hC hb _ e =>
    rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩
    · have ⟨⟨_, e⟩, _⟩ := R.inj.pi hΓ e
      exact Eqv.at_ R hΓ ⟨_, .beta hA hC hb (.conv ha (.symmS e))⟩ h
    · cases e

end

/-- Every definition of `V` unfolds where its name is typed. -/
def Unfolds (V : LeanRules.Env) (X : Inj.Sig) : Prop := ∀ {c : Name} {k : Nat} {A v : Term}, .def c k A v ∈ V → ∀ {n : Nat} {Γ : Ctx} {ls : List Level} {T : Term}, Inj.CtxOK X n Γ →
  J X n Γ (.const c ls) (.const c ls) T → J X n Γ (.const c ls) (v.instL ls) T

theorem unfolds {Ht : Name → Nat} {M : Nat} {V : LeanRules.Env} (steps : TE.Steps Ht V) (typed : TE.TypedEnv Ht V) : Unfolds V (TE.sg Ht M V) := by
  intro c k A v hd n Γ ls T hΓ h
  have R := Inj.ready (M := M) steps typed
  have hc : (⟨c, k, A⟩ : LeanRules.Const) ∈ V.consts := List.mem_flatMap.2 ⟨_, hd, .head _⟩
  obtain ⟨l, -⟩ := Soulgem.Rules.head_const R hΓ hc (as := []) h
  have hq : (⟨k, .const c (Level.params k), v⟩ : LeanRules.Eqn) ∈ V.eqns := List.mem_flatMap.2 ⟨_, hd, .head _⟩
  obtain ⟨U, e, -⟩ := Soulgem.Rules.eqn_step R hΓ hq (k := Ht c + 2) rfl (typed.eqn _ hq) (Θ := []) (l := .const c (Level.params k)) (r := v) rfl rfl (fun _ _ => Term.noConfusion) l.len l.sc l.fit
    (as := []) trivial
  have e2 : Inj.pushes Term.var ([] : List Term) = Term.var := rfl
  rw [e2, subst_var, subst_var, Term.instL, Inj.params_inst l.len] at e
  exact Eqv.at_ R hΓ ⟨_, e⟩ h

/-- **A typed term equals its respelling.** -/
theorem respell_eq {V : LeanRules.Env} {X : Inj.Sig} {Con : Inj.TyD → Prop} (R : TE.Ready X Con) (U : Unfolds V X) {n : Nat} : ∀ (N : Nat) {Γ : Ctx} {t u T : Term}, size t < N →
    Inj.CtxOK X n Γ → Respell V n t u → J X n Γ t t T → J X n Γ t u T
  | 0, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, Γ, t, u, T, hN, hΓ, h, ht => by
    have ih {Γ : Ctx} {t u T : Term} (h : size t < N) := @respell_eq V X Con R U n N Γ t u T h
    match t, u, h, hN, ht with
    | _, _, .refl, hN, ht => exact ht
    | _, _, .sort e hs, hN, ht => exact (ht.gen R hΓ).levels R hΓ e hs
    | _, _, .const e hs, hN, ht => exact (ht.gen R hΓ).levels R hΓ ⟨rfl, e⟩ hs
    | _, _, .app hf ha, hN, ht =>
      simp only [size, width] at hN
      obtain ⟨A, B, tf, ta⟩ := ht.app_inv R.cl hΓ
      exact Eqv.at_ R hΓ ⟨_, (ih (by simp only [size]; omega) hΓ hf tf).ap R.cl hΓ (ih (by simp only [size]; omega) hΓ ha ta)⟩ ht
    | _, _, .lam hA hb, hN, ht =>
      simp only [size, width, ext1_one] at hN
      cases ht.gen R hΓ with
      | lam _ tA tC tb _ e => exact (J.lam tA (ih (by simp only [size]; omega) hΓ hA tA) tC (ih (by simp only [size]; omega) ⟨⟨_, tA⟩, hΓ⟩ hb tb)).convT e
    | _, _, .pi hA hb, hN, ht =>
      simp only [size, width, ext1_one] at hN
      obtain ⟨_, _, tA, tb⟩ := ht.pi_inv R.cl hΓ
      exact Eqv.at_ R hΓ ⟨_, .pi tA (ih (by simp only [size]; omega) hΓ hA tA) (ih (by simp only [size]; omega) ⟨⟨_, tA⟩, hΓ⟩ hb tb)⟩ ht
    | _, _, .letE hA he hb, hN, ht =>
      simp only [size, width] at hN
      have hl := ht.levels.1
      cases ht.gen R hΓ with
      | letE _ tA _ te tb =>
        have tb := tb.levels R hΓ LeanRules.Term.eqUp_refl (Term.All.inst hl.2.2 hl.2.1)
        have a := ih (by simp only [size]; omega) hΓ hA tA
        have b := ih (by simp only [size]; omega) hΓ he te
        have c := ih (by rw [size_inst]; simp only [size]; omega) hΓ (hb.inst he) tb
        have r := c.regular R.cl hΓ
        have d := J.zeta (a.regular R.cl hΓ).2.2 (.conv (b.regular R.cl hΓ).2.2 a) r.2.2
        exact .trans (.zeta tA te r.2.1) (.trans c (d.symm' r.1))
    | _, _, .proj hs, hN, ht =>
      simp only [size, width] at hN
      cases ht.gen R hΓ with
      | proj hp e1 e2 h2 h3 _ h5 h6 h1 =>
        subst e1 e2
        obtain ⟨_, o⟩ := R.proj_over hp hΓ h2 h3 h5
        exact (J.proj hp h2 h3 h5 (ih (by simp only [size]; omega) hΓ hs h6) o).convT h1
      | projP u f e1 e2 _ h5 h6 _ h7 =>
        subst e1 e2
        exact (J.projP u f h5 (ih (by simp only [size]; omega) hΓ hs h6) (R.projP_over u hΓ f h5)).convT h7
    | _, _, .one (X := Y) hc hX, hN, ht =>
      simp only [size, width] at hN
      obtain ⟨A, B, tf, ta⟩ := ht.app_inv R.cl hΓ
      have e1 := Eqv.at_ R hΓ ⟨_, (U hc hΓ tf).ap R.cl hΓ ta⟩ ht
      have e2 : J X n Γ _ Y T := beta_eqv R hΓ (e1.regular R.cl hΓ).2.2
      exact .trans e1 (.trans e2 (ih (by simp only [size]; omega) hΓ hX (e2.regular R.cl hΓ).2.2))
    | _, _, .two (X := Y) (d := d) hc hX, hN, ht =>
      simp only [size, width] at hN
      obtain ⟨A, B, tg, td⟩ := ht.app_inv R.cl hΓ
      obtain ⟨A', B', tf, ta⟩ := tg.app_inv R.cl hΓ
      have e1 := Eqv.at_ R hΓ ⟨_, (U hc hΓ tf).ap R.cl hΓ ta⟩ tg
      have e2 : J X n Γ _ _ _ := .trans e1 (beta_eqv R hΓ (e1.regular R.cl hΓ).2.2)
      have e3 := Eqv.at_ R hΓ ⟨_, e2.ap R.cl hΓ td⟩ ht
      have e4 := beta_eqv R hΓ (e3.regular R.cl hΓ).2.2
      have e5 : (((Term.var 1).subst (Term.up (inst1 Y))).inst d) = Y := by rw [inst_eq]; exact _root_.LeanRules.Term.shift1_inst1
      have e6 : J X n Γ _ Y T := e5 ▸ e4
      exact .trans e3 (.trans e6 (ih (by simp only [size]; omega) hΓ hX (e6.regular R.cl hΓ).2.2))

/-- A typed term has the same types when it is respelled. -/
theorem respell_typed {o : Bool} {E : LeanRules.Env} (hE : Env.WF o E) {n : Nat} {Γ : Ctx} {t u T : Term} (h : Respell E n t u) (hΓ : CtxOK E n Γ) (ht : HasType E n Γ t T) :
    HasType E n Γ u T ∧ DefEq E n Γ t u := by
  obtain ⟨H, hS, hT, hK⟩ := _root_.Main.data hE
  obtain ⟨m, hm⟩ := _root_.Main.eqv_large hS hT hΓ (.refl ht) ht
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  have R := Inj.ready (M := m + 2) hS hT
  have h3 := respell_eq R (unfolds hS hT) _ (Nat.lt_succ_self _) h1 h h2
  have cl := (hT.at (m + 2)).closed
  exact ⟨(_root_.Main.back cl hK (h3.regular R.cl h1).2.2).1, (_root_.Main.back cl hK h3).2⟩

/-! ### Stored terms -/

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

section
variable (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (rules Φ E) D c r S F Ms Gs)
include T hd hc H

/-- **The comparison with a stored term**: levels by value, and annotations that the environment defines. -/
theorem sim_respell {ps : List Name} {t u : Tree} (h : Soulgem.Sim (Annot Φ) t u) : u.levelsIn ps → Cnt (.induct (blockOf Φ r S F) :: E) ps.length (tm ps t) →
    Respell (.induct (blockOf Φ r S F) :: E) ps.length (tm ps t) (tm ps u) := by
  have defs {a : Name} {qs : List Name} {A v : Tree} {ls : List Level} (h1 : Φ.decl a = some (.def qs A v)) (h2 : Cnt (.induct (blockOf Φ r S F) :: E) ps.length (.const a ls)) :
      ∃ T', LeanRules.Decl.def a qs.length T' (tm qs v) ∈ (.induct (blockOf Φ r S F) :: E : LeanRules.Env) := by
    obtain ⟨⟨d, h3, rfl, -⟩, -⟩ := h2
    have hh : Φ.home d.name = d.name := Φ.home_of_declares h1 (.head _)
    obtain ⟨x, h4, h5⟩ := List.mem_flatMap.1 h3
    rcases List.mem_cons.1 h4 with rfl | h4
    · have h6 := Φ.home_of_declares hd (block_names H ▸ List.mem_map_of_mem h5 : d.name ∈ r.names)
      rw [hh] at h6
      rw [h6, hd] at h1; cases h1
    · have h6 := T.only d (List.mem_flatMap.2 ⟨x, h4, h5⟩)
      rw [hh] at h6
      obtain ⟨A', h7⟩ := T.defs _ h6 qs A v h1
      exact ⟨A', .tail _ h7⟩
  induction h with
  | refl => exact fun _ _ => .refl
  | app _ _ h1 h2 =>
    intro h h'; simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact .app (h1 h.1 h'.1) (h2 h.2 h'.2)
  | lam _ _ h1 h2 =>
    intro h h'; simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact .lam (h1 h.1 h'.1) (h2 h.2 h'.2)
  | pi _ _ h1 h2 =>
    intro h h'; simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact .pi (h1 h.1 h'.1) (h2 h.2 h'.2)
  | letE _ hs _ h1 h2 =>
    intro h h'; simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact .letE (h1 h.1.1 h'.1) (eqL_respell (spelt_eqL hs) (Port.tm_lscoped h.1.2)) (h2 h.2 h'.2.2)
  | proj _ h1 => exact fun h h' => .proj (h1 h h'.2)
  | sort e => exact fun h _ => .sort (fun v => by simp only [List.map_cons, List.map_nil, lv_at, e]) (Port.lv_scoped h)
  | @const a ls ls' e =>
    intro h _
    have h1 := eqL_respell (E := .induct (blockOf Φ r S F) :: E) (spelt_eqL (ps := ps) (Spelt.const (c := a) e)) (Port.tm_lscoped h)
    exact h1
  | @ann1 a ls t u ha _ h1 =>
    intro h h'
    cases ha with
    | one h2 => obtain ⟨_, h3⟩ := defs h2 h'.1; exact .one h3 (h1 h h'.2)
  | @ann2 a ls t u d ha _ h1 =>
    intro h h'
    cases ha with
    | two h2 => obtain ⟨_, h3⟩ := defs h2 h'.1.1; exact .two h3 (h1 h h'.1.2)

variable {X : Inj.Sig} {Con : Inj.TyD → Prop} (R : TE.Ready X Con) (U : Unfolds (.induct (blockOf Φ r S F) :: E) X)
  (cnt : ∀ {n : Nat} {e T : Term}, J X n ([]) e e T → Cnt (.induct (blockOf Φ r S F) :: E) n e)
include R U cnt

/-- A stored term equals a typed term that equals the generated one. -/
theorem agree_gen {ps : List Name} {t u : Tree} {x A : Term} (hx : J X ps.length ([]) x x A) (e : Eqv X ps.length ([]) x (tm ps t)) (h : Soulgem.Sim (Annot Φ) t u) (h1 : u.levelsIn ps) :
    Eqv X ps.length ([]) x (tm ps u) := by
  have e := e.at_ R (Γ := []) trivial hx
  have h3 := (e.regular R.cl (Γ := []) trivial).2.2
  exact ⟨_, .trans e (respell_eq R U _ (Nat.lt_succ_self _) (Γ := []) trivial (sim_respell T hd hc H h h1 (cnt h3)) h3)⟩

end

end Soulgem.Conn
