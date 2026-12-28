module

public import Soulgem.Rules.Steps

/-! Projections of a proposition with one constructor, to its fields that are proofs. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx LevelsEquiv Tele vars)
open OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var
open Inj
open TE (Ready prs prs_lst)

section
variable {E : Sig} {n : Nat} {Con : TyD → Prop} (R : Ready E Con)
include R

/-- Equal functions stay equal on arguments. -/
theorem head_eq {Γ : Ctx} (hΓ : CtxOK E n Γ) {as : List Term} : ∀ {f g F T : Term}, J E n Γ f g F → J E n Γ (apps f as) (apps f as) T → J E n Γ (apps f as) (apps g as) T := by
  induction as with
  | nil => exact fun h h' => at_type R hΓ h h'
  | cons a as ih =>
    intro f g F T h h'
    obtain ⟨_, h1⟩ := apps_head R.cl hΓ (f := .app f a) h'
    obtain ⟨_, _, h2, h3⟩ := h1.app_inv R.cl hΓ
    exact ih (J.ap R.cl hΓ (at_type R hΓ h h2) h3) h'

/-- A function of several arguments on typed arguments. -/
theorem betas {Δ : Tele} {b : Term} : ∀ {Γ : Ctx} {as : List Term} {σ : Nat → Term} {T : Term}, CtxOK E n Γ → as.length = Δ.length →
    J E n Γ (apps ((lams Δ b).subst σ) as) (apps ((lams Δ b).subst σ) as) T → J E n Γ (apps ((lams Δ b).subst σ) as) (b.subst (pushes σ as)) T := by
  induction Δ with
  | nil => intro Γ as σ T _ hl h; obtain rfl := List.length_eq_zero_iff.1 hl; exact h
  | cons A Δ ih =>
    intro Γ as σ T hΓ hl h
    cases as with
    | nil => cases hl
    | cons a as =>
      obtain ⟨_, h1⟩ := apps_head R.cl hΓ (f := .app _ a) h
      cases h1.gen R hΓ with | app hg hf _ ha _ =>
        cases hf.gen R hΓ with | lam _ hA hC hb _ e =>
          rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩
          · obtain ⟨⟨_, e⟩, -⟩ := R.inj.pi hΓ e
            have h2 := head_eq R hΓ (.beta hA hC hb (.conv ha (.symmS e))) h
            have e3 : ((lams Δ b).subst (Term.up σ)).inst a = (lams Δ b).subst (push a σ) := up_inst
            have h2 : J E n Γ _ (apps (((lams Δ b).subst (Term.up σ)).inst a) as) T := h2
            rw [e3] at h2
            exact .trans h2 (ih hΓ (Nat.succ.inj hl) (self_right R hΓ h2))
          · cases e

/-- What stands for a variable of a typed term is typed, below some binders. -/
theorem var_typed {t : Term} : ∀ {Γ : Ctx} {σ : Nat → Term} {T : Term} {v : Nat}, CtxOK E n Γ → t.hasVar v → J E n Γ (t.subst σ) (t.subst σ) T →
    ∃ Δ U, CtxOK E n (Δ ++ Γ) ∧ J E n (Δ ++ Γ) ((σ v).shift Δ.length 0) ((σ v).shift Δ.length 0) U := by
  have below {Γ : Ctx} {A : Term} {σ : Nat → Term} {v : Nat} : (∃ Δ U, CtxOK E n (Δ ++ A :: Γ) ∧ J E n (Δ ++ A :: Γ) ((Term.up σ (v + 1)).shift Δ.length 0) ((Term.up σ (v + 1)).shift Δ.length 0) U) →
      ∃ Δ U, CtxOK E n (Δ ++ Γ) ∧ J E n (Δ ++ Γ) ((σ v).shift Δ.length 0) ((σ v).shift Δ.length 0) U := fun ⟨Δ, U, h1, h2⟩ => by
    refine ⟨Δ ++ [A], U, by simpa using h1, ?_⟩
    have e : (Term.up σ (v + 1)).shift Δ.length 0 = (σ v).shift (Δ ++ [A]).length 0 := by
      show ((σ v).shift 1 0).shift _ 0 = _
      rw [Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _), List.length_append, Nat.add_comm]; rfl
    rw [e] at h2; simpa using h2
  induction t with
  | var i =>
    intro Γ σ T v hΓ hv h
    obtain rfl : v = i := by simpa [hasVar] using hv
    exact ⟨[], T, hΓ, by rw [List.length_nil, shift_zero]; exact h⟩
  | sort | const | lit => intro _ _ _ _ _ hv; cases hv
  | app a b ia ib =>
    intro Γ σ T v hΓ hv h
    obtain ⟨_, _, h1, h2⟩ := h.app_inv R.cl hΓ
    rcases Bool.or_eq_true _ _ ▸ hv with hv | hv
    · exact ia hΓ hv h1
    · exact ib hΓ hv h2
  | lam a b ia ib =>
    intro Γ σ T v hΓ hv h
    cases h.gen R hΓ with | lam _ h1 _ h2 _ _ =>
      rcases Bool.or_eq_true _ _ ▸ hv with hv | hv
      · exact ia hΓ hv h1
      · exact below (ib ⟨⟨_, h1⟩, hΓ⟩ hv h2)
  | pi a b ia ib =>
    intro Γ σ T v hΓ hv h
    cases h.gen R hΓ with | pi _ h1 _ h2 _ =>
      rcases Bool.or_eq_true _ _ ▸ hv with hv | hv
      · exact ia hΓ hv h1
      · exact below (ib ⟨⟨_, h1⟩, hΓ⟩ hv h2)
  | letE a e b ia ie ib =>
    intro Γ σ T v hΓ hv h
    have g := h.gen R hΓ
    cases g with | letE _ h1 _ h2 h3 =>
      simp only [hasVar, Bool.or_eq_true] at hv
      rcases hv with (hv | hv) | hv
      · exact ia hΓ hv h1
      · exact ie hΓ hv h2
      · rw [show (b.subst (Term.up σ)).inst (e.subst σ) = b.subst (push (e.subst σ) σ) from up_inst] at h3
        have h4 := gen_self R hΓ h3 (by have := h.levels.1.2.2; have l := h.levels.1.2.1; rw [← up_inst]; exact All.inst this l)
        exact ib (v := v + 1) hΓ hv h4
  | proj S i s ih =>
    intro Γ σ T v hΓ hv h
    cases h.gen R hΓ with
    | proj _ _ _ _ _ _ _ h1 _ => exact ih hΓ hv h1
    | projP _ _ _ _ _ _ h1 _ _ => exact ih hΓ hv h1

/-- A type over a telescope at equal arguments. -/
theorem fld_cong {Δ : Tele} {A : Term} {l : Level} (hΔ : IsTel E n [] Δ) (hA : J E n Δ.reverse A A (.sort l)) (hs : ∃ k, J E n Δ.reverse (.sort l) (.sort l) (.sort k)) {Γ : Ctx} (hΓ : CtxOK E n Γ) {as bs : List Term} (a : Args E n Γ .var Δ as bs) :
    J E n Γ (A.subst (pushes .var as)) (A.subst (pushes .var bs)) (.sort l) := by
  have hE := R.cl
  have hA' : J E n (Δ.reverse ++ []) A A (.sort l) := by rwa [List.append_nil]
  have hc : CtxOK E n (Δ.reverse ++ []) := hΔ.ctx (Γ := []) trivial
  have hs : ∃ k, J E n (Δ.reverse ++ []) (.sort l) (.sort l) (.sort k) := by rwa [List.append_nil]
  have F := (lams_ty (Γ := []) hΔ hs hA').anywhere hE (Γ := Γ)
  have e : (pis Δ (.sort l)).subst .var = pis Δ (.sort l) := subst_var
  have h := apps_ty hE hΓ (e.symm ▸ F) a
  rw [← subst_var (t := lams Δ A)] at h
  have hl := a.length
  exact .trans (swap R hΓ (betas R hΓ hl.1 (self_left R hΓ h))) (.trans h (betas R hΓ hl.2 (self_right R hΓ h)))
end


section
variable {H : Lean.Name → Nat} {V : LeanRules.Env} {M n : Nat} {Γ : Ctx} (hS : TE.Steps H V) (hT : TE.TypedEnv H V)
  {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) {c : LeanRules.Ctor} (hc : f.ctors = [c]) (hi : f.indices = []) (hH : H f.name = H (blockKey B))
include hS hT hB hf hc hi hH

/-- The parameters and the first fields, at the levels `ls`. -/
def fldTel (B : LeanRules.Block) (c : LeanRules.Ctor) (ls : List Level) (i : Nat) : Tele := Tele.instL (B.params ++ (B.types c).take i) ls

/-- What the block gives for the type of the field `i`. -/
theorem fld_at {ls : List Level} (l : LvOK (TE.sg H M V) n (tyD H B f).const ls) :
    J (TE.sg H M V) n (Tele.instL B.params ls).reverse (apps (.const f.name ls) (vars B.params.length 0)) (apps (.const f.name ls) (vars B.params.length 0)) (.sort (B.level.inst ls)) ∧
    ∀ (i : Nat) (a : LeanRules.Field), c.fields[i]? = some a → ∃ A, (B.types c)[i]? = some A ∧ IsTel (TE.sg H M V) n [] (fldTel B c ls i) ∧
      J (TE.sg H M V) n (fldTel B c ls i).reverse (A.instL ls) (A.instL ls) (.sort (a.level.inst ls)) ∧
      ∃ k, J (TE.sg H M V) n (fldTel B c ls i).reverse (.sort (a.level.inst ls)) (.sort (a.level.inst ls)) (.sort k) := by
  have R := ready (M := M) hS hT
  have L := R.typed.sig.lev
  obtain ⟨E, hE', hle, -⟩ := decl_at hS hB
  obtain ⟨t, Con, hb⟩ := hE'.blk
  have hcc : c ∈ f.ctors := hc ▸ .head _
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
  have F : (TE.E₁ (TE.bsg H E B) B).Le ((TE.sg H M V).at ((TE.sg H M V).H.c f.name)) :=
    (TE.le_E₁ hb).trans ((hle M).at (Nat.le_of_eq (congrArg (· + 2) hH.symm)))
  have g₁ := hb.g₁
  have cF := TE.ctorF hb.bj g₁ hj hcc
  have pT := (hb.bj.params.mono hb.bj.up₁).mono F
  have pc := TE.params_ctx hb.bj g₁
  have hp : IsTel (TE.E₁ (TE.bsg H E B) B) B.univs [] (B.params ++ B.types c) := IsTel.append.2 ⟨hb.bj.params.mono hb.bj.up₁, by rw [List.append_nil]; exact cF.tele⟩
  have hct : ∀ {Δ : Tele}, IsTel ((TE.sg H M V).at ((TE.sg H M V).H.c f.name)) B.univs [] Δ → CtxOK ((TE.sg H M V).at ((TE.sg H M V).H.c f.name)) B.univs Δ.reverse := fun h => by
    have := h.ctx (Γ := []) trivial; rwa [List.append_nil] at this
  constructor
  · have h := (TE.fam_ty hb.bj g₁ (List.mem_append_left _ hf)).mono F
    have := J.lv (n := n) R.cl L l.len l.sc l.sc .rfl l.fit (hct pT) h
    rw [List.map_reverse, TE.own_at (hb.bj.own f hf), instL_apps, Term.instL, params_inst (n := B.univs) l.len] at this
    rw [show lst .var B.params.length = vars B.params.length 0 from rfl, vars_instL, LeanRules.Block.famType, hi] at this
    exact this
  · intro i a ha
    obtain ⟨A, hA, h⟩ := cF.lev i a ha
    have tl : IsTel (TE.E₁ (TE.bsg H E B) B) B.univs [] (B.params ++ (B.types c).take i) := by
      rw [← List.take_append_drop i (B.types c), ← List.append_assoc] at hp
      exact (IsTel.append.1 hp).1
    have tl := tl.mono F
    refine ⟨A, hA, (tl.instL R.cl L l.len l.sc l.sc .rfl l.fit .nil).1.tel, ?_⟩
    have := J.lv (n := n) R.cl L l.len l.sc l.sc .rfl l.fit (hct tl) (e := A) (e' := A) (A := .sort a.level) (by
      have h := h.mono F
      rw [List.reverse_append]; exact h)
    rw [List.map_reverse] at this
    obtain ⟨k, h2⟩ := TE.srt_ty (Γ := (B.params ++ (B.types c).take i).reverse) h.levels.2.2 ((hb.bj.ctors j f hj c hcc).univ a (List.mem_of_getElem? ha)).2
    have h3 := J.lv (n := n) R.cl L l.len l.sc l.sc .rfl l.fit (hct tl) ((h2.mono (TE.le_axs (cs := B.typeConsts))).mono F)
    rw [List.map_reverse] at h3
    exact ⟨this, _, h3⟩
end

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env}

/-- The projection `i` of the type `f` to a proof. -/
def prfOf (B : LeanRules.Block) (f : LeanRules.Family) (c : LeanRules.Ctor) (i : Nat) (A : Term) : LeanRules.ProofProjection :=
  ⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (TE.fam f c i A), pis (B.params ++ [f.at B f.name]) (.sort .zero), LeanRules.Block.proofLevels c i⟩

theorem prf_in {B : LeanRules.Block} {f : LeanRules.Family} (hf : f ∈ B.own) (hp : ¬ f.hasProj) (hi : f.indices = []) {c : LeanRules.Ctor} (hc : f.ctors = [c]) {i : Nat} {A : Term}
    (hA : (B.types c)[i]? = some A) : prfOf B f c i A ∈ B.proofProjections := by
  refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
  rw [hc, hi]
  simp only [hp, List.length_singleton, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, if_false, List.flatMap_singleton]
  refine List.mem_iff_getElem?.2 ⟨i, ?_⟩
  simp only [List.getElem?_mapIdx, hA, Option.map_some, prfOf, TE.fam, prs_lst, wk]
end

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env}

theorem own_uniq (hS : TE.Steps H V) {B B' : LeanRules.Block} (hB : .induct B ∈ V) (hB' : .induct B' ∈ V) {f f' : LeanRules.Family} (hf : f ∈ B.own) (hf' : f' ∈ B'.own)
    (e : f.name = f'.name) : B = B' ∧ f = f' := by
  have mem {B : LeanRules.Block} {f : LeanRules.Family} (hf : f ∈ B.own) : f.name ∈ (LeanRules.Decl.consts (.induct B)).map (·.name) :=
    List.mem_map.2 ⟨⟨f.name, B.univs, pis B.params (B.famType f)⟩, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)), rfl⟩
  have mem' {B : LeanRules.Block} {E : LeanRules.Env} (hB : .induct B ∈ E) {f : LeanRules.Family} (hf : f ∈ B.own) : f.name ∈ (LeanRules.Env.consts E).map (·.name) :=
    have ⟨c, h, e⟩ := List.mem_map.1 (mem hf); List.mem_map.2 ⟨c, List.mem_flatMap.2 ⟨_, hB, h⟩, e⟩
  induction hS with
  | nil => cases hB
  | @cons E d _ _ _ hN ih =>
    have hN : ((LeanRules.Decl.consts d ++ LeanRules.Env.consts E).map (·.name)).Nodup := hN
    rw [List.map_append] at hN
    obtain ⟨n1, -, n2⟩ := List.nodup_append.1 hN
    rcases List.mem_cons.1 hB with h | h <;> rcases List.mem_cons.1 hB' with h' | h'
    · subst h; cases h'
      refine ⟨rfl, ?_⟩
      have n3 : (B.own.map (·.name)).Nodup := by
        simp only [LeanRules.Decl.consts, List.map_append, LeanRules.Block.typeConsts, List.map_map, List.append_assoc] at n1
        exact (List.nodup_append.1 n1).1
      exact List.inj_on_of_nodup_map n3 hf hf' e
    · subst h; exact absurd e (n2 _ (mem hf) _ (mem' h' hf'))
    · subst h'; exact absurd e.symm (n2 _ (mem hf') _ (mem' h hf))
    · exact ih h h'

theorem proj_flag (hS : TE.Steps H V) {p : LeanRules.Projection} (hp : p ∈ V.projections) {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own)
    (e : p.typeName = f.name) : f.hasProj := by
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
  cases d with
  | induct B' =>
    obtain ⟨f', hf', h, _, _, _, _, _, rfl⟩ := TE.pj_mem hp
    obtain ⟨-, rfl⟩ := own_uniq hS hd hB hf' hf e
    exact h
  | _ => cases hp
end

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env}

theorem proofs_ok (hS : TE.Steps H V) {B : LeanRules.Block} (h : .proofProjs B ∈ V) : B.level.AlwaysProp ∧ .induct B ∈ V := by
  induction hS with
  | nil => cases h
  | cons _ _ hd _ ih =>
    cases h with
    | head => exact ⟨hd.1, .tail _ hd.2.1⟩
    | tail _ h => exact ⟨(ih h).1, .tail _ (ih h).2⟩

/-- The type of a projection to a proof. -/
theorem prf_src (hS : TE.Steps H V) {p : LeanRules.ProofProjection} (hp : p ∈ V.proofProjections) : ∃ B f c, .proofProjs B ∈ V ∧ .induct B ∈ V ∧ B.level.AlwaysProp ∧
    f ∈ B.own ∧ ¬ f.hasProj ∧ f.indices = [] ∧ f.ctors = [c] ∧ p.typeName = f.name := by
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
  cases d with
  | proofProjs B =>
    obtain ⟨f, hf, h1, h2, c, h3, _, _, _, rfl⟩ := TE.prf_mem hp
    exact ⟨B, f, c, hd, (proofs_ok hS hd).2, (proofs_ok hS hd).1, hf, h1, h2, h3, rfl⟩
  | _ => cases hp
end

theorem mem_proofLevels {c : LeanRules.Ctor} {i : Nat} {l : Level} : l ∈ LeanRules.Block.proofLevels c i ↔
    ∃ (p : Nat) (a : LeanRules.Field), c.fields[p]? = some a ∧ a.level = l ∧ (p = i ∨ p < i ∧ ∃ (q : Nat) (b : LeanRules.Field), c.fields[q]? = some b ∧ p < q ∧ b.type.hasVar (q - 1 - p)) := by
  simp only [LeanRules.Block.proofLevels, List.mem_filterMap, List.any_eq_true, Prod.exists, List.mk_mem_zipIdx_iff_getElem?, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem pushes_low {k i : Nat} (h : i < k) {σ : Nat → Term} : pushes σ (vars k 1) i = .var (i + 1) := by
  have e := congrFun (pushes_lst (k := k) (τ := wk 1)) i
  rw [← TE.vars_eq] at e
  exact (pushes_base (by simpa [vars] using h)).trans e

theorem vars_shift {k : Nat} : (vars k 0).map (·.shift 1 0) = vars k 1 := by
  simp only [vars, List.map_map]; rfl

theorem fam_instL {f : LeanRules.Family} {c : LeanRules.Ctor} {i : Nat} {A : Term} {ls : List Level} :
    (TE.fam f c i A).instL ls = (A.instL ls).subst fun v => if v < i then .proj f.name (i - 1 - v) (.var 0) else .var (v - i + 1) := by
  rw [TE.fam, LeanRules.Term.instL_subst, prs_lst]
  refine LeanRules.Term.subst_congr fun v => ?_
  by_cases h : v < i
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

theorem at_pushes {as : List Term} {σ : Nat → Term} {v : Nat} (h : v < as.length) : as[as.length - 1 - v]? = some (pushes σ as v) := by
  rw [Inj.pushes_get, List.getElem?_reverse h, List.getElem?_eq_getElem (by omega)]; rfl

theorem apps_eqUp {as : List Term} : ∀ {f g : Term}, f.EqUpToLevels g → (apps f as).EqUpToLevels (apps g as) := by
  induction as with
  | nil => exact fun h => h
  | cons a as ih => exact fun h => ih ⟨h, LeanRules.Term.eqUp_refl⟩

/-- The arguments of a typed application are typed. -/
theorem arg_typed {E : Sig} {n : Nat} {Con : TyD → Prop} (R : Ready E Con) {Γ : Ctx} (hΓ : CtxOK E n Γ) {as : List Term} {a : Term} (ha : a ∈ as) :
    ∀ {f T : Term}, J E n Γ (apps f as) (apps f as) T → ∃ U, J E n Γ a a U := by
  induction as with
  | nil => cases ha
  | cons b as ih =>
    intro f T h
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨_, h1⟩ := apps_head R.cl hΓ (f := .app f a) h
      obtain ⟨_, _, _, h2⟩ := h1.app_inv R.cl hΓ
      exact ⟨_, h2⟩
    · exact ih ha (f := .app f b) h

section
variable {H : Lean.Name → Nat} {V : LeanRules.Env} {M n : Nat} {Γ : Ctx} (hS : TE.Steps H V) (hT : TE.TypedEnv H V)
  {B : LeanRules.Block} (hB : .induct B ∈ V) {f : LeanRules.Family} (hf : f ∈ B.own) {c : LeanRules.Ctor} (hc : f.ctors = [c]) (hi : f.indices = []) (hH : H f.name = H (blockKey B))
  (hno : ¬ f.hasProj) (h0 : B.level.AlwaysProp) (hP : .proofProjs B ∈ V)
include hS hT hB hf hc hi hH hno h0 hP

theorem prf_mem' {i : Nat} {A : Term} (hA : (B.types c)[i]? = some A) : prfOf B f c i A ∈ (TE.sg H M V).prf :=
  List.mem_flatMap.2 ⟨_, hP, prf_in hf hno hi hc hA⟩

theorem tyD_mem : (tyD H B f).const ∈ (TE.sg H M V).consts :=
  List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_left _ (by rw [tyD_const]; exact List.mem_map_of_mem hf))⟩

/-- The type of a projection of `s` is the type of the field at the projections before it. -/
theorem at_fld (hΓ : CtxOK (TE.sg H M V) n Γ) {i : Nat} {A : Term} {ls : List Level} {ps : List Term} (hp : ps.length = B.params.length) {s T : Term}
    (t : J (TE.sg H M V) n Γ (Projection.at (prfOf B f c i A).pj ls ps s) (Projection.at (prfOf B f c i A).pj ls ps s) T) :
    J (TE.sg H M V) n Γ (Projection.at (prfOf B f c i A).pj ls ps s) ((A.instL ls).subst (pushes .var (ps ++ prjs f.name s i))) T := by
  have R := ready (M := M) hS hT
  have e : Projection.at (prfOf B f c i A).pj ls ps s = apps ((lams (Tele.instL (B.params ++ [f.at B f.name]) ls) ((TE.fam f c i A).instL ls)).subst .var) (ps ++ [s]) := by
    rw [LeanRules.Term.subst_var, ← lams_instL]; rfl
  have e2 : ((TE.fam f c i A).instL ls).subst (pushes .var (ps ++ [s])) = (A.instL ls).subst (pushes .var (ps ++ prjs f.name s i)) := by
    rw [fam_instL, LeanRules.Term.subst_subst, pushes_append, pushes_append, show prjs f.name s i = prs f.name s i from rfl, prs_lst]
    refine LeanRules.Term.subst_congr fun v => ?_
    by_cases h : v < i
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  rw [e] at t ⊢
  rw [← e2]
  exact betas R hΓ (by simp [Tele.instL, hp]) t

/-- A projection to a proof, at the type of its field. -/
theorem prf_ty (hΓ : CtxOK (TE.sg H M V) n Γ) {i : Nat} {A : Term} {ls : List Level} (u : PUse (TE.sg H M V) (prfOf B f c i A) ls)
    (f0 : J (TE.sg H M V) n [] ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).family.instL ls)) {ps : List Term} (hp : ps.length = B.params.length) {s : Term}
    (h : J (TE.sg H M V) n Γ (apps (.const f.name ls) ps) (apps (.const f.name ls) ps) (.sort .zero)) (hs : J (TE.sg H M V) n Γ s s (apps (.const f.name ls) ps)) :
    J (TE.sg H M V) n Γ (.proj f.name i s) (.proj f.name i s) ((A.instL ls).subst (pushes .var (ps ++ prjs f.name s i))) ∧
    J (TE.sg H M V) n Γ (Projection.at (prfOf B f c i A).pj ls ps s) ((A.instL ls).subst (pushes .var (ps ++ prjs f.name s i))) (.sort .zero) := by
  have R := ready (M := M) hS hT
  have e := at_fld hS hT hB hf hc hi hH hno h0 hP hΓ hp (R.projP_cong u hΓ f0 h hs)
  exact ⟨.conv (.projP u f0 h hs (R.projP_over u hΓ f0 h)) e, e⟩

theorem former_zero (hΓ : CtxOK (TE.sg H M V) n Γ) {ls : List Level} {ps : List Term} {s : Term} (hp : ps.length = B.params.length) (hs : J (TE.sg H M V) n Γ s s (apps (.const f.name ls) ps)) :
    J (TE.sg H M V) n Γ (apps (.const f.name ls) ps) (apps (.const f.name ls) ps) (.sort .zero) := by
  obtain ⟨_, t⟩ := (hs.regular (ready (M := M) hS hT).cl hΓ).1.ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion
  exact .sortc (former_sort hS hT hΓ hB hf (by simp [hi, hp]) t) trivial (level_zero fun v => by rw [Level.eval_inst]; exact h0 _)

/-- The first projections of an element fit the constructor when their fields are proofs. -/
theorem prfs_args {ls : List Level} (l : LvOK (TE.sg H M V) n (tyD H B f).const ls) : ∀ {i : Nat}, i ≤ c.fields.length →
    (∀ (j : Nat) (a : LeanRules.Field), j < i → c.fields[j]? = some a → (a.level.inst ls).AlwaysProp) → ∀ {Γ : Ctx} {ps : List Term} {s : Term}, CtxOK (TE.sg H M V) n Γ → ps.length = B.params.length →
    J (TE.sg H M V) n Γ s s (apps (.const f.name ls) ps) → Args (TE.sg H M V) n Γ .var (fldTel B c ls i) (ps ++ prjs f.name s i) (ps ++ prjs f.name s i) := by
  have R := ready (M := M) hS hT
  have hE := R.cl
  obtain ⟨ty, fl⟩ := fld_at hS hT hB hf hc hi hH l
  have hm := tyD_mem (M := M) hS hT hB hf hc hi hH hno h0 hP
  have sort0 {Γ : Ctx} {ps : List Term} {s : Term} (hΓ : CtxOK (TE.sg H M V) n Γ) := former_zero hS hT hB hf hc hi hH hno h0 hP hΓ (ls := ls) (ps := ps) (s := s)
  intro i
  induction i with
  | zero =>
    intro _ _ Γ ps s hΓ hp hs
    have := (const_args R hΓ (c := (tyD H B f).const) hm rfl (by simp [TyD.tele, tyD, hi, hp]) (sort0 hΓ hp hs)).2.2
    simpa [fldTel, prjs, TyD.tele, tyD, hi] using this
  | succ i ih =>
    intro hi' hz Γ ps s hΓ hp hs
    have ih := @ih (Nat.le_of_succ_le hi') fun j a hj => hz j a (Nat.lt_succ_of_lt hj)
    obtain ⟨a, ha⟩ : ∃ a, c.fields[i]? = some a := ⟨_, List.getElem?_eq_getElem hi'⟩
    obtain ⟨A, hA, tl, hty, hso⟩ := fl i a ha
    have za := hz i a (Nat.lt_succ_self _) ha
    have ptl : IsTel (TE.sg H M V) n [] (Tele.instL B.params ls) := by
      rw [fldTel, Tele.instL, List.map_append] at tl; exact (IsTel.append.1 tl).1
    have pc : CtxOK (TE.sg H M V) n (Tele.instL B.params ls).reverse := by have := ptl.ctx (Γ := []) trivial; rwa [List.append_nil] at this
    have hΓ₀ : CtxOK (TE.sg H M V) n (apps (.const f.name ls) (vars B.params.length 0) :: (Tele.instL B.params ls).reverse) := ⟨⟨_, ty⟩, pc⟩
    have es : (apps (.const f.name ls) (vars B.params.length 0)).shift 1 0 = apps (.const f.name ls) (vars B.params.length 1) := by rw [shift_apps, vars_shift]; rfl
    have v0 : J (TE.sg H M V) n (apps (.const f.name ls) (vars B.params.length 0) :: (Tele.instL B.params ls).reverse) (.var 0) (.var 0) (apps (.const f.name ls) (vars B.params.length 1)) := by
      have := J.var (Γ := apps (.const f.name ls) (vars B.params.length 0) :: (Tele.instL B.params ls).reverse) (i := 0) rfl (ty.weaken hE)
      rwa [es] at this
    have k := (fld_cong R tl hty hso hΓ₀ (ih hΓ₀ (by simp [vars]) v0)).sortc (l' := .zero) trivial (level_zero za)
    have hb := (hty.free hE).1
    have hlen : (fldTel B c ls i).reverse.length = B.params.length + i := by
      simp [fldTel, Tele.instL, TE.types_length]; omega
    have e : (A.instL ls).subst (pushes .var (vars B.params.length 1 ++ prjs f.name (.var 0) i)) = (TE.fam f c i A).instL ls := by
      rw [fam_instL, pushes_append, show prjs f.name (.var 0) i = prs f.name (.var 0) i from rfl, prs_lst]
      refine Inj.Below.congr hb fun v hv => ?_
      rw [hlen] at hv
      by_cases h : v < i
      · simp only [h, ite_true]
      · simp only [h, ite_false]; exact pushes_low (by omega)
    rw [e] at k
    have o : (f.at B f.name).instL ls = apps (.const f.name ls) (vars B.params.length 0) := by
      obtain ⟨E, hE', -, -⟩ := decl_at hS hB
      obtain ⟨t, Con, hb⟩ := hE'.blk
      rw [TE.own_at (hb.bj.own f hf), instL_apps, Term.instL, params_inst (n := B.univs) l.len, show lst .var B.params.length = vars B.params.length 0 from rfl, vars_instL]
    have eT : Tele.instL (B.params ++ [f.at B f.name]) ls = Tele.instL B.params ls ++ [apps (.const f.name ls) (vars B.params.length 0)] := by
      simp only [Tele.instL, List.map_append, List.map_cons, List.map_nil, o]
    have f0 : J (TE.sg H M V) n [] ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).family.instL ls) := by
      show J _ _ _ ((lams _ _).instL ls) ((lams _ _).instL ls) ((pis _ _).instL ls)
      rw [lams_instL, pis_instL, eT]
      refine lams_ty (Γ := []) (IsTel.append.2 ⟨ptl, ⟨_, by rw [List.append_nil]; exact ty⟩, trivial⟩) (TE.srt_ty (l := .zero) trivial fun _ _ _ => Nat.zero_le _) ?_
      rw [List.reverse_append, List.append_nil]; exact k
    have u : PUse (TE.sg H M V) (prfOf B f c i A) ls := ⟨R.prf _ (prf_mem' hS hT hB hf hc hi hH hno h0 hP hA), l.len, ⟨_, rfl, by
      obtain ⟨E, hE', -, -⟩ := decl_at hS hB
      obtain ⟨t, Con, hb⟩ := hE'.blk
      have := l.fit
      show Fits (TE.pjH H f.name) M ls
      rw [Inj.ph_key hb.lvl hf, ← hH]; exact this⟩, fun l' hl => by
        obtain ⟨p, a', h1, rfl, h2⟩ := mem_proofLevels.1 hl
        exact hz p a' (by omega) h1⟩
    have r := (prf_ty hS hT hB hf hc hi hH hno h0 hP hΓ u f0 hp (sort0 hΓ hp hs) hs).1
    have e1 : fldTel B c ls (i + 1) = fldTel B c ls i ++ [A.instL ls] := by simp [fldTel, Tele.instL, List.take_add_one, hA]
    have e2 : prjs f.name s (i + 1) = prjs f.name s i ++ [.proj f.name i s] := by simp [prjs, List.range_succ]
    rw [e1, e2, ← List.append_assoc]
    exact (ih hΓ hp hs).append (Args.one r)

/-- What a typed projection comes from. -/
theorem prf_inv (hΓ : CtxOK (TE.sg H M V) n Γ) {i : Nat} (hl : i < c.fields.length) {s T : Term} (t : J (TE.sg H M V) n Γ (.proj f.name i s) (.proj f.name i s) T) :
    ∃ A ls Ps, (B.types c)[i]? = some A ∧ PUse (TE.sg H M V) (prfOf B f c i A) ls ∧
      J (TE.sg H M V) n [] ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).type.instL ls) ((prfOf B f c i A).family.instL ls) ∧
      J (TE.sg H M V) n Γ (apps (.const f.name ls) Ps) (apps (.const f.name ls) Ps) (.sort .zero) ∧ J (TE.sg H M V) n Γ s s (apps (.const f.name ls) Ps) := by
  have R := ready (M := M) hS hT
  obtain ⟨A, hA⟩ : ∃ A, (B.types c)[i]? = some A := ⟨_, List.getElem?_eq_getElem (by rwa [TE.types_length])⟩
  cases t.gen R hΓ with
  | proj hp e1 _ _ _ _ _ _ _ => exact absurd (proj_flag hS hp hB hf e1) hno
  | projP u f0 e1 e2 _ h1 h2 _ _ =>
    obtain rfl := R.prjP _ u.mem _ (prf_mem' hS hT hB hf hc hi hH hno h0 hP hA) e1 e2
    exact ⟨A, _, _, hA, u, f0, h1, h2⟩

theorem lv_at (hΓ : CtxOK (TE.sg H M V) n Γ) {ls ls' : List Level} {as bs : List Term} {s : Term} (h : J (TE.sg H M V) n Γ s s (apps (.const f.name ls) as))
    (h' : J (TE.sg H M V) n Γ s s (apps (.const f.name ls') bs)) : LevelsEquiv ls ls' := by
  have R := ready (M := M) hS hT
  obtain ⟨_, t⟩ := (h.regular R.cl hΓ).1.ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion
  exact (former_eq R hΓ (T := tyD H B f) (.inl ⟨B, hB, f, hf, rfl⟩) h h' t).1

/-- The level of a field is zero where its projection is typed. -/
theorem prf_zero (hΓ : CtxOK (TE.sg H M V) n Γ) {ls : List Level} {ps : List Term} {s : Term} (hs : J (TE.sg H M V) n Γ s s (apps (.const f.name ls) ps)) {i : Nat} (hl : i < c.fields.length) {T : Term}
    (t : J (TE.sg H M V) n Γ (.proj f.name i s) (.proj f.name i s) T) : ∀ l ∈ LeanRules.Block.proofLevels c i, (l.inst ls).AlwaysProp := fun l hl' v => by
  obtain ⟨A, ls', Ps, -, u, -, -, h⟩ := prf_inv hS hT hB hf hc hi hH hno h0 hP hΓ hl t
  have q := lv_at hS hT hB hf hc hi hH hno h0 hP hΓ hs h
  have := u.zero l hl' v
  rw [Level.eval_inst] at this ⊢
  rw [← this]; exact congrArg (Level.eval · l) (funext fun i => LevelsEquiv.get q i v)

theorem inst_ty (hΓ : CtxOK (TE.sg H M V) n Γ) {ls : List Level} {ps : List Term} {s : Term} (hs : J (TE.sg H M V) n Γ s s (apps (.const f.name ls) ps)) :
    LvOK (TE.sg H M V) n (tyD H B f).const ls := by
  have R := ready (M := M) hS hT
  obtain ⟨_, t⟩ := (hs.regular R.cl hΓ).1.ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion
  exact (head_const R hΓ (c := (tyD H B f).const) (tyD_mem (M := M) hS hT hB hf hc hi hH hno h0 hP) t).1

theorem tele_split {i : Nat} {A : Term} (hA : (B.types c)[i]? = some A) {ls : List Level} :
    Tele.instL (ctD H B f c).tele ls = fldTel B c ls i ++ (A.instL ls :: Tele.instL ((B.types c).drop (i + 1)) ls) := by
  have e : B.types c = (B.types c).take i ++ A :: (B.types c).drop (i + 1) := by
    have hm := (List.getElem?_eq_some_iff.1 hA).1
    rw [List.getElem?_eq_getElem hm] at hA; cases hA
    exact (List.take_append_drop i _).symm.trans (congrArg _ (List.drop_eq_getElem_cons hm))
  show Tele.instL (B.params ++ B.types c) ls = _
  conv => lhs; rw [e]
  simp [Tele.instL, fldTel]

/-- The type of a projection to a proof is the domain of the constructor at the projections before it. -/
theorem prf_field (hΓ : CtxOK (TE.sg H M V) n Γ) {ls : List Level} {ps : List Term} (hp : ps.length = B.params.length) {x : Term} (hx : J (TE.sg H M V) n Γ x x (apps (.const f.name ls) ps)) {i : Nat} {D G : Term}
    (t : J (TE.sg H M V) n Γ (apps (.const c.name ls) (ps ++ prjs f.name x i)) (apps (.const c.name ls) (ps ++ prjs f.name x i)) (.pi D G)) (hD : J (TE.sg H M V) n Γ D D (.sort .zero) ∨ ∃ T, J (TE.sg H M V) n Γ (.proj f.name i x) (.proj f.name i x) T) :
    J (TE.sg H M V) n Γ (.proj f.name i x) (.proj f.name i x) D := by
  have R := ready (M := M) hS hT
  have hE := R.cl
  have l := inst_ty hS hT hB hf hc hi hH hno h0 hP hΓ hx
  have hci := ctor_in (M := M) hS hT hB hf (hc ▸ .head _ : c ∈ f.ctors)
  have k := (head_const R hΓ (c := (ctD H B f c).const) hci.mem t).2
  have k : J (TE.sg H M V) n Γ (.const c.name ls) (.const c.name ls) ((pis (Tele.instL (ctD H B f c).tele ls) ((ctD H B f c).res.instL ls)).subst .var) := by
    rw [LeanRules.Term.subst_var, ← pis_instL]; exact k
  have hz (j : Nat) (a : LeanRules.Field) (hj : j < i) (ha : c.fields[j]? = some a) : (a.level.inst ls).AlwaysProp := by
    have hm : Term.proj f.name j x ∈ ps ++ prjs f.name x i := List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    obtain ⟨_, tj⟩ := arg_typed R hΓ hm t
    exact prf_zero hS hT hB hf hc hi hH hno h0 hP hΓ hx (List.getElem?_eq_some_iff.1 ha).1 tj _ (mem_proofLevels.2 ⟨j, a, ha, rfl, .inl rfl⟩)
  by_cases hi' : i < c.fields.length
  · obtain ⟨a, ha⟩ : ∃ a, c.fields[i]? = some a := ⟨_, List.getElem?_eq_getElem hi'⟩
    obtain ⟨A, hA, tl, hty, hso⟩ := (fld_at hS hT hB hf hc hi hH l).2 i a ha
    have a1 := prfs_args hS hT hB hf hc hi hH hno h0 hP l (Nat.le_of_lt hi') hz hΓ hp hx
    rw [tele_split hS hT hB hf hc hi hH hno h0 hP hA, show pis (fldTel B c ls i ++ (A.instL ls :: Tele.instL ((B.types c).drop (i + 1)) ls)) ((ctD H B f c).res.instL ls) =
      pis (fldTel B c ls i) (.pi (A.instL ls) (pis (Tele.instL ((B.types c).drop (i + 1)) ls) ((ctD H B f c).res.instL ls))) from List.foldr_append] at k
    have b1 : J (TE.sg H M V) n Γ _ _ (.pi _ _) := apps_ty hE hΓ k a1
    obtain ⟨_, p⟩ := (b1.uniq R hΓ t).eq hE hΓ ((b1.regular hE hΓ).1.ty fun _ => Term.noConfusion)
    obtain ⟨⟨_, p⟩, -⟩ := R.inj.pi hΓ p
    have za : (a.level.inst ls).AlwaysProp := hD.elim (fun hD v => (eval_of (R.inj.level hΓ p (fld_cong R tl hty hso hΓ a1)) v).symm.trans (eval_of (R.inj.level hΓ (swap R hΓ p) hD) v)) fun ⟨_, h⟩ =>
      prf_zero hS hT hB hf hc hi hH hno h0 hP hΓ hx hi' h _ (mem_proofLevels.2 ⟨i, a, ha, rfl, .inl rfl⟩)
    have hz' (j : Nat) (a' : LeanRules.Field) (hj : j < i + 1) (ha' : c.fields[j]? = some a') : (a'.level.inst ls).AlwaysProp := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hz j a' hj ha'
      · cases ha.symm.trans ha'
        exact za
    have a2 := prfs_args hS hT hB hf hc hi hH hno h0 hP l hi' hz' hΓ hp hx
    have g := args_get a2 (j := B.params.length + i) (A := A.instL ls) (a := .proj f.name i x) (b := .proj f.name i x)
      (by simp [fldTel, Tele.instL, List.getElem?_append_right, hA]) (by rw [List.getElem?_append_right (by omega)]; simp [← hp, prjs]) (by rw [List.getElem?_append_right (by omega)]; simp [← hp, prjs])
    rw [show (ps ++ prjs f.name x (i + 1)).take (B.params.length + i) = ps ++ prjs f.name x i by rw [← hp, List.take_length_add_append, prjs_take (Nat.le_succ _)]] at g
    exact g.conv p
  · have a1 := prfs_args hS hT hB hf hc hi hH hno h0 hP l (Nat.le_refl _) (fun j a hj ha => hz j a (by omega) ha) hΓ hp hx
    have e : fldTel B c ls c.fields.length = Tele.instL (ctD H B f c).tele ls := by
      rw [fldTel, List.take_of_length_le (Nat.le_of_eq TE.types_length)]; rfl
    rw [e] at a1
    have b := apps_ty hE hΓ k a1
    rw [res_levels l.len, subst_apps] at b
    have e : prjs f.name x i = prjs f.name x c.fields.length ++ (prjs f.name x i).drop c.fields.length := by
      rw [← prjs_take (nm := f.name) (u := x) (Nat.le_of_not_lt hi'), List.take_append_drop]
    rw [e, ← List.append_assoc, apps_append] at t
    obtain ⟨_, _, t⟩ := head_pi R hΓ t
    obtain ⟨_, p⟩ := (b.uniq R hΓ t).eq hE hΓ ((b.regular hE hΓ).1.ty fun _ => TE.apps_ne_sort fun _ => Term.noConfusion)
    exact (R.inj.tycon_pi hΓ (T := tyD H B f) (.inl ⟨B, hB, f, hf, rfl⟩) p).elim

theorem idx_nil : c.indices = [] := by
  obtain ⟨E, hE', -, -⟩ := decl_at hS hB
  obtain ⟨t, Con, hb⟩ := hE'.blk
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
  have := (TE.ctorF hb.bj hb.g₁ hj (hc ▸ .head _ : c ∈ f.ctors)).args.length.1
  exact List.eq_nil_of_length_eq_zero (this.trans (by rw [hi]; rfl))

/-- A projection to a proof, of a constructor, is its field. -/
theorem prf_step (hΓ : CtxOK (TE.sg H M V) n Γ) {lc : List Level} {ps fs : List Term} (hp : ps.length = B.params.length) (hl : fs.length = c.fields.length) : ∀ {i : Nat} {b T : Term}, fs[i]? = some b →
    J (TE.sg H M V) n Γ (.proj f.name i (apps (.const c.name lc) (ps ++ fs))) (.proj f.name i (apps (.const c.name lc) (ps ++ fs))) T → J (TE.sg H M V) n Γ (.proj f.name i (apps (.const c.name lc) (ps ++ fs))) b T := by
  have R := ready (M := M) hS hT
  have hE := R.cl
  have hci := ctor_in (M := M) hS hT hB hf (hc ▸ .head _ : c ∈ f.ctors)
  generalize es : apps (.const c.name lc) (ps ++ fs) = s
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro b T hb t
  have hil : i < c.fields.length := hl ▸ (List.getElem?_eq_some_iff.1 hb).1
  obtain ⟨A, ls, Ps, hA, u, f0, h1, h2⟩ := prf_inv hS hT hB hf hc hi hH hno h0 hP hΓ hil t
  have h2' := h2
  rw [← es] at h2'
  obtain ⟨lk, k, a⟩ := const_args R hΓ (c := (ctD H B f c).const) hci.mem rfl (by simp [CtD.tele, ctD, tyD, TE.types_length, hp, hl]) h2'
  have hsS : J (TE.sg H M V) n Γ s s (apps (.const f.name lc) ps) := by
    have := apps_ty hE hΓ k a
    rw [res_levels lk.len, subst_apps, show (ctD H B f c).idx = [] from idx_nil hS hT hB hf hc hi hH hno h0 hP, List.map_nil, List.append_nil,
      vars_map (f := fun t : Term => t.subst (pushes .var (ps ++ fs))) (σ := .var) (k := (ctD H B f c).T.params.length) (m := (ctD H B f c).fields.length) (as := ps) (bs := fs) (fun i => by rfl) hp (hl.trans TE.types_length.symm)] at this
    rw [← es]; exact this
  have l := inst_ty hS hT hB hf hc hi hH hno h0 hP hΓ hsS
  obtain ⟨_, e0⟩ := (h2.uniq R hΓ hsS).eq hE hΓ ⟨_, h1⟩
  have y := R.projP_cong u hΓ f0 (at_type R hΓ e0 h1) h2
  have z := at_fld hS hT hB hf hc hi hH hno h0 hP hΓ hp (self_right R hΓ y)
  obtain ⟨r, hr⟩ : ∃ r, c.fields[i]? = some r := ⟨_, List.getElem?_eq_getElem hil⟩
  obtain ⟨A', hA', tl, hty, hso⟩ := (fld_at hS hT hB hf hc hi hH l).2 i r hr
  cases hA.symm.trans hA'
  let τ := (fs.take i).mapIdx fun j x => if (A.instL lc).hasVar (i - 1 - j) then Term.proj f.name j s else x
  have hτ : τ.length = i := by simp [τ]; omega
  have e3 : (A.instL lc).subst (pushes .var (ps ++ prjs f.name s i)) = (A.instL lc).subst (pushes .var (ps ++ τ)) := by
    refine subst_agree fun v hv => ?_
    rw [pushes_append, pushes_append]
    by_cases hvi : v < i
    · have g1 := at_pushes (as := prjs f.name s i) (σ := pushes .var ps) (v := v) (by simpa [prjs] using hvi)
      have g2 := at_pushes (as := τ) (σ := pushes .var ps) (v := v) (by omega)
      rw [hτ] at g2
      have e4 : i - 1 - (i - 1 - v) = v := by omega
      simp only [τ, List.getElem?_mapIdx, List.getElem?_take_of_lt (show i - 1 - v < i by omega), List.getElem?_eq_getElem (show i - 1 - v < fs.length by omega), Option.map_some, e4, hv, if_true] at g2
      simp only [prjs, List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (show i - 1 - v < i by omega), Option.map_some] at g1
      exact Option.some.inj (g1.symm.trans g2)
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + i := ⟨v - i, by omega⟩
      have g1 := pushes_add (as := prjs f.name s i) (σ := pushes .var ps) (i := w)
      have g2 := pushes_add (as := τ) (σ := pushes .var ps) (i := w)
      rw [show (prjs f.name s i).length = i by simp [prjs]] at g1
      rw [hτ] at g2
      exact g1.trans g2.symm
  have hlt : (ps ++ fs.take i).length = (fldTel B c lc i).length := by simp [fldTel, Tele.instL, TE.types_length, hp]; omega
  have a1 : Args (TE.sg H M V) n Γ .var (fldTel B c lc i) (ps ++ fs.take i) (ps ++ fs.take i) := by
    have a2 := a
    rw [tele_split hS hT hB hf hc hi hH hno h0 hP hA, ← List.take_append_drop i fs, ← List.append_assoc] at a2
    exact (args_split hlt hlt a2).1
  have typed {x : Term} (hx : x ∈ ps ++ fs) : ∃ U, J (TE.sg H M V) n Γ x x U := arg_typed R hΓ hx h2'
  have a2 := args_eqs R hΓ a1 (bs := ps ++ τ) (((eqs_args a1).split rfl).1.append (⟨by simp [τ], fun j x y hx hy => by
    have hj : j < i := by have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
    rw [List.getElem?_take_of_lt hj] at hx
    have hm : x ∈ ps ++ fs := List.mem_append_right _ (List.mem_of_getElem? hx)
    simp only [τ, List.getElem?_mapIdx, List.getElem?_take_of_lt hj, hx, Option.map_some, Option.some.injEq] at hy
    subst hy
    split
    · next hv =>
      obtain ⟨Δ, U, hΔ, tv⟩ := var_typed R hΓ hv (self_right R hΓ z)
      have e5 : pushes .var (ps ++ prjs f.name s i) (i - 1 - j) = .proj f.name j s := by
        have g1 := at_pushes (as := prjs f.name s i) (σ := pushes .var ps) (v := i - 1 - j) (by simp [prjs]; omega)
        rw [← pushes_append] at g1
        simp only [prjs, List.length_map, List.length_range, show i - 1 - (i - 1 - j) = j by omega, List.getElem?_map, List.getElem?_range hj, Option.map_some] at g1
        exact (Option.some.inj g1).symm
      rw [e5] at tv
      obtain ⟨A₂, ls₂, Ps₂, hA₂, u₂, f₂, -, h₂⟩ := prf_inv hS hT hB hf hc hi hH hno h0 hP hΔ (Nat.lt_trans hj hil) (s := s.shift Δ.length 0) tv
      have w := hsS.subst hE (SubEq.wk hE hΔ)
      rw [← TE.shift_wk, subst_apps] at w
      have q := lv_at hS hT hB hf hc hi hH hno h0 hP hΔ w h₂
      have z0 := former_zero hS hT hB hf hc hi hH hno h0 hP hΓ hp hsS
      have hls := h₂.levels.2.2
      have z1 := (z0.gen R hΓ).levels R hΓ (e' := apps (.const f.name ls₂) ps) (apps_eqUp ⟨rfl, q⟩) (all_apps.2 ⟨(all_apps.1 hls).1, (all_apps.1 z0.levels.1).2⟩)
      have tj := (prf_ty hS hT hB hf hc hi hH hno h0 hP hΓ u₂ f₂ hp (self_right R hΓ z1) (hsS.conv z1)).1
      exact ⟨_, swap R hΓ (ih j hj hx tj)⟩
    · exact typed hm⟩))
  have zq := fld_cong R tl hty hso hΓ a2
  rw [← e3] at zq
  have g := args_get a (j := B.params.length + i) (A := A.instL lc) (a := b) (b := b)
    (by simp [CtD.tele, ctD, tyD, Tele.instL, List.getElem?_append_right, hA]) (by rw [List.getElem?_append_right (by omega)]; simp [← hp, hb]) (by rw [List.getElem?_append_right (by omega)]; simp [← hp, hb])
  rw [show (ps ++ fs).take (B.params.length + i) = ps ++ fs.take i by rw [← hp, List.take_length_add_append]] at g
  have p1 : J (TE.sg H M V) n Γ (.proj f.name i s) (.proj f.name i s) _ := .conv (.conv (.projP u f0 h1 h2 (R.projP_over u hΓ f0 h1)) y) z
  exact at_type R hΓ (.proofIrrel (self_right R hΓ z) p1 (g.conv zq)) t
end

end Soulgem.Rules

#print axioms Soulgem.Rules.prf_field
#print axioms Soulgem.Rules.prf_step
