module

public import Soulgem.Rules.FileOf

/-! The rules within a budget of universes, as a judgement. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx LevelsEquiv Projection Tele)
open OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var
open Inj

/-- Heights of the constants of a file. `top c` is a budget in which `c` can be used at all levels at which the file uses it, `floor` one for the sorts of the file. -/
structure Heights where
  at_ : Lean.Name → Nat
  top : Lean.Name → Nat
  floor : Nat
  le : ∀ c, at_ c + 2 ≤ top c
  two : 2 ≤ floor

instance : CoeFun Heights fun _ => Lean.Name → Nat := ⟨Heights.at_⟩
instance : Coe Heights (Lean.Name → Nat) := ⟨Heights.at_⟩

/-- An environment typed within the heights `H` with declarations of the file `Φ`, a budget with room for them, a context, levels for the parameters and terms for the open variables. -/
structure Site (Φ : Table) (H : Heights) where
  V : LeanRules.Env
  steps : TE.Steps H V
  typed : TE.TypedEnv H V
  file : FileOf Φ H V
  M : Nat
  floor : H.floor ≤ M
  top : ∀ k ∈ V.consts, H.top k.name ≤ M
  n : Nat
  Γ : Ctx
  ctx : CtxOK (TE.sg H M V) n Γ
  lv : Lean.Name → Level
  lvs : ∀ u, (lv u).Scoped n
  val : Nat × Tree → Term

theorem Site.two {Φ : Table} {H : Heights} (w : Site Φ H) : 2 ≤ w.M := Nat.le_trans H.two w.floor

abbrev Site.E {Φ : Table} {H : Heights} (w : Site Φ H) : Sig := TE.sg H w.M w.V

theorem Site.ready {Φ : Table} {H : Heights} (w : Site Φ H) : TE.Ready w.E (TyIn H w.V) := Inj.ready w.steps w.typed

def Site.tm {Φ : Table} {H : Heights} (w : Site Φ H) (t : Tree) : Term := tr w.n w.lv w.val 0 t

section Rules
variable {E : Sig} {n : Nat} {Γ : Ctx}

variable (E n Γ) in
/-- `T` is a type within the budget. -/
def IsTy (T : Term) : Prop := ∃ l, J E n Γ T T (.sort l)

variable (E n Γ) in
/-- `x` has the type `T`, and `T` is a type within the budget. -/
def In (x T : Term) : Prop := J E n Γ x x T ∧ IsTy E n Γ T

/-- One universe more. -/
abbrev up (E : Sig) : Sig := E.at (E.M + 1)

theorem J.up {e e' A : Term} (h : J E n Γ e e' A) : J (up E) n Γ e e' A := h.mono (Sig.at_le (Nat.le_succ _))

theorem ctx_up (h : CtxOK E n Γ) : CtxOK (up E) n Γ := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih => exact ⟨h.1.imp fun _ h => Rules.J.up h, ih h.2⟩

end Rules

noncomputable def own (Φ : Table) (H : Heights) : Judge Φ where
  W := Site Φ H
  Tm _ := Term
  tm w := w.tm
  Has w := In w.E w.n w.Γ
  Eqv w x y := ∃ A, J w.E w.n w.Γ x y A
  Ty w := IsTy w.E w.n w.Γ
  Declared w c := ∃ d ∈ w.V.consts, Φ.home d.name = c ∧ H d.name + 2 ≤ w.M
  push w k P h := { w with Γ := w.tm P :: w.Γ, ctx := ⟨h, w.ctx⟩, val := put1 k P w.val }
  wk x := x.shift 1 0
  fn {w _ P _} C := .pi (w.tm P) C
  Room w l := Within (.succ (lev w.lv l)) w.E.M
  up w := { w with M := w.M + 1, floor := Nat.le_succ_of_le w.floor, top := fun k hk => Nat.le_succ_of_le (w.top k hk), ctx := ctx_up w.ctx }
  lift x := x
  base w := { w with Γ := [], ctx := trivial, val := fun _ => .var 0 }
  emb x := x

theorem level_zero {l : Level} (h : ∀ v, l.eval v = 0) : LevelsEquiv [l] [.zero] := equiv_of h

section Rules
variable {E : Sig} {n : Nat} {Γ : Ctx} {A A' C C' P T U a b f g x y : Term} {l l' : Level}
variable {Con : TyD → Prop} (R : TE.Ready E Con) (hΓ : CtxOK E n Γ)
include R hΓ

theorem self_left (h : J E n Γ x y T) : J E n Γ x x T := (h.regular R.cl hΓ).2.1
theorem self_right (h : J E n Γ x y T) : J E n Γ y y T := (h.regular R.cl hΓ).2.2
theorem swap (h : J E n Γ x y T) : J E n Γ y x T := h.symm' (h.regular R.cl hΓ).1

theorem at_type (h : J E n Γ x y U) (h' : J E n Γ x x T) : J E n Γ x y T := h.convT (h.uniq R hΓ h')

theorem at_type' (h : J E n Γ x y U) (h' : J E n Γ y y T) : J E n Γ x y T :=
  h.convT ((swap R hΓ h).uniq R hΓ h')

theorem of_typed (h : (∃ T, In E n Γ x T) ∨ IsTy E n Γ x) : ∃ T, J E n Γ x x T :=
  h.elim (fun ⟨T, h⟩ => ⟨T, h.1⟩) fun ⟨_, h⟩ => ⟨_, h⟩

theorem typed_of (h : J E n Γ x y T) : (∃ T, In E n Γ x T) ∨ IsTy E n Γ x := by
  obtain ⟨h1, h2, _⟩ := h.regular R.cl hΓ
  rcases h1 with h1 | ⟨l, rfl⟩
  · exact .inl ⟨T, h2, h1⟩
  · exact .inr ⟨l, h2⟩

theorem in_pi (h : J E n Γ x x (.pi A C)) : IsTy E n Γ (.pi A C) ∧ (∃ l, J E n Γ A A (.sort l)) ∧ ∃ l, J E n (A :: Γ) C C (.sort l) := by
  rcases (h.regular R.cl hΓ).1 with ⟨l, h1⟩ | ⟨_, h1⟩
  · obtain ⟨_, _, h2, h3⟩ := h1.pi_inv R.cl hΓ; exact ⟨⟨l, h1⟩, ⟨_, h2⟩, _, h3⟩
  · cases h1

/-- A type is no proof, and a function type is not the type of a type. -/
theorem ty_type (h : J E n Γ x x (.sort l)) (h' : J E n Γ x x T) : ∃ k, J E n Γ T (.sort l) (.sort k) ∨ T = .sort k ∧ LevelsEquiv [k] [l] := by
  rcases h'.uniq R hΓ h with ⟨k, h⟩ | ⟨k, k', rfl, e, _, _, hq⟩
  · exact ⟨k, .inl h⟩
  · cases e; exact ⟨k, .inr ⟨rfl, hq⟩⟩

omit hΓ in
/-- In `Sort l`, no level is a proposition's. -/
theorem sort_not_prop (hΓ : CtxOK E n Γ) (h : J E n Γ (.sort l) (.sort l) (.sort .zero)) : False := by
  have h1 := h.sort_inv R.cl hΓ
  have := eval_of (R.inj.level hΓ (.sort h1.1 h1.1 (fun _ => rfl) h1.2) h) fun _ => 0
  simp [Level.eval] at this

/-- A body of a type in which the function type is a proposition. -/
theorem cod_prop (hA : J E n Γ A A (.sort l)) (hC : J E n (A :: Γ) C C (.sort l')) (h : J E n Γ (.pi A C) (.pi A C) (.sort .zero)) :
    J E n (A :: Γ) C C (.sort .zero) := by
  have h1 := R.inj.level hΓ (.pi hA hA hC) h
  refine .sortc hC trivial (level_zero fun v => ?_)
  have := eval_of h1 v
  simp only [Level.eval] at this
  split at this
  · assumption
  · exact Nat.le_zero.mp (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq this))

omit hΓ in
theorem var_app (hΓ' : CtxOK E n (P :: Γ)) (h : J E n Γ x y (.pi P C)) : J E n (P :: Γ) (.app (x.shift 1 0) (.var 0)) (.app (y.shift 1 0) (.var 0)) C := by
  have h1 := h.weaken R.cl (B := P)
  obtain ⟨_, ⟨_, hA⟩, _, hC⟩ := in_pi R hΓ' ((h1.regular R.cl hΓ').2.1 : J E n (P :: Γ) _ _ (.pi _ _))
  obtain ⟨l, h2⟩ := hΓ'.1
  have h3 := J.app hA hC h1 (.var (i := 0) rfl (h2.weaken R.cl))
  have : (C.shift 1 1).inst (.var 0) = C := by
    rw [inst_eq, shift_eq_subst, subst_subst]
    exact (subst_congr fun i => by cases i <;> rfl).trans subst_var
  rwa [this] at h3

end Rules

/-- A term typed by its shape is typed. -/
theorem gen_self {E : Sig} {n : Nat} {Γ : Ctx} {Con : TyD → Prop} (R : TE.Ready E Con) (hΓ : CtxOK E n Γ) {e A : Term}
    (h : TE.Gen E n Γ e A) (hl : LScoped n e) : J E n Γ e e A := h.levels R hΓ LeanRules.Term.eqUp_refl hl

section
variable {Φ : Table} {H : Heights} (w : Site Φ H) {Γ : Ctx} (hΓ : CtxOK w.E w.n Γ)
include hΓ

/-- The type of a projection of a structure that is a proposition is a proposition. -/
theorem Site.proj_prop {p : Projection} (hp : p ∈ w.V.projections) {ls : List Level} {Ps : List Term} {u : Term} {l : Level}
    (hl : ls.length = p.univs) (hf : FitsIn (w.E.H.p p) w.E.M ls)
    (h : J w.E w.n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l)) (h0 : LevelsEquiv [l] [.zero])
    (hu : J w.E w.n Γ u u (apps (.const p.typeName ls) Ps)) :
    J w.E w.n Γ (Projection.at p ls Ps u) (Projection.at p ls Ps u) (.sort .zero) := by
  have R := w.ready
  have hE := R.cl
  obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.1 hp
  cases d with
  | induct B =>
    obtain ⟨f, C, l0, h1⟩ := w.typed.proj B hd p hpd
    have hc : (⟨f.name, B.univs, pis B.params (.sort B.level)⟩ : LeanRules.Const) ∈ w.V.consts := by
      have := List.mem_map_of_mem (f := fun f : LeanRules.Family => (⟨f.name, B.univs, pis B.params (B.famType f)⟩ : LeanRules.Const)) h1.own.1
      simp only [LeanRules.Block.famType, h1.own.2.2] at this
      exact List.mem_flatMap.2 ⟨_, hd, List.mem_append_left _ (List.mem_append_left _ this)⟩
    have h2 : J (TE.sg H (TE.pjH H p.typeName) w.V) p.univs [] p.type p.type (pis (B.params ++ [f.at B f.name]) (.sort l0)) := by
      rw [h1.type, h1.univs]
      exact lams_ty (B := .sort l0) (Γ := []) h1.tele (TE.srt_ty h1.typed.levels.2.2 h1.level.2) (by simpa using h1.typed)
    obtain ⟨k, hk, hf⟩ := hf
    obtain rfl : k = TE.pjH H p.typeName := hk
    rw [h1.name] at h hu
    obtain ⟨-, ha⟩ := R.inj.struct R.typed R.con hΓ hp hc h1.name.symm rfl h
    have hs := all_apps.1 h.levels.1
    have h3 := (J.lv (n := w.n) hE R.typed.sig.lev hl hs.1 hs.1 .rfl hf (Γ := []) trivial h2).anywhere hE (Γ := Γ)
    rw [instL_pis] at h3
    have e3 : f.at B f.name = apps (.const f.name (Level.params B.univs)) (LeanRules.vars B.params.length 0) := TE.own_at h1.own.2.1
    have e4 : Tele.instL (B.params ++ [f.at B f.name]) ls = Tele.instL B.params ls ++ [apps (.const f.name ls) (LeanRules.vars B.params.length 0)] := by
      simp only [Tele.instL, List.map_append, List.map_cons, List.map_nil, e3, instL_apps, vars_instL, Term.instL, params_inst (hl.trans h1.univs)]
    have hk := ha.length.1
    have h8 : Args w.E w.n Γ .var (Tele.instL (B.params ++ [f.at B f.name]) ls) (Ps ++ [u]) (Ps ++ [u]) := by
      rw [e4]
      refine ha.append (.one ?_)
      have : B.params.length = Ps.length := by simpa using hk.symm
      rw [subst_apps, this, vars_pushes]; exact hu
    have a := apps_ty hE hΓ (B := .sort _) (by rw [subst_var]; exact h3) h8
    obtain ⟨_, t⟩ := apps_head hE hΓ h
    cases t.gen R hΓ with | const hc' e hl' hs' hf' _ =>
      obtain rfl := R.typed.names _ hc' _ hc e
      have t := J.cst R.typed.sig hc (R.typed.const _ hc) hl' hs' hf' (Γ := Γ)
      rw [instL_pis] at t
      obtain ⟨_, t0⟩ := R.typed.const _ hc
      have t1 := (J.lv (n := w.n) hE R.typed.sig.lev hl' hs' hs' .rfl hf' (Γ := []) trivial t0).anywhere hE (Γ := Γ)
      rw [instL_pis] at t1
      obtain ⟨t2, t3, t4⟩ := IsTel.of_pis hE hΓ t1
      have b := apps_ty hE hΓ (B := .sort _) (by rw [subst_var]; exact t) ha
      have q := R.inj.level hΓ b h
      refine J.sortc a trivial (level_zero fun v => ?_)
      have z := (eval_of q v).trans (eval_of h0 v)
      rw [Level.eval_inst] at z ⊢
      exact Nat.le_zero.1 (Nat.le_trans (h1.level.1 _) (Nat.le_of_eq z))
  | _ => cases hpd
end

end Soulgem.Rules
