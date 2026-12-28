module

public import Soulgem.Rules.TMain

/-! What an accepted environment gives, in the terms of the rules. Each fact holds within a budget for typed equality, and comes back. -/

@[expose] public section

set_option autoImplicit false

namespace Main

open LeanRules LeanRules.Term
open Inj OwnTheory

variable {E : Env} {n : Nat}

/-- A typed term, what it equals and its type refer to what the environment has. -/
theorem refs {H : Lean.Name → Nat} {M : Nat} {Γ : Ctx} {e e' A : Term} (h : J (TE.sg H M E) n Γ e e' A) : e.Cnt E n ∧ e'.Cnt E n ∧ A.Cnt E n :=
  h.all (Q := cntLeaf E n) {
    sort := fun h h' _ _ => ⟨h, h', h⟩
    const := fun hc hl h h' hq _ => ⟨⟨⟨_, hc, rfl, hl⟩, h⟩, ⟨_, hc, rfl, hq.len.symm.trans hl⟩, h'⟩
    imax := fun h h' => ⟨h, h'⟩
    equiv := fun _ h _ => h }

theorem tele_back {H : Lean.Name → Nat} {m : Nat} (hE : ClosedEnv (TE.sg H m E)) {Δ : Tele} : ∀ {Γ : Ctx}, IsTel (TE.sg H m E) n Γ Δ → IsTele E n Γ Δ := by
  induction Δ with
  | nil => exact fun _ => trivial
  | cons A Δ ih => exact fun h => ⟨h.1.imp fun _ h => (h.back hE).1, ih h.2⟩

end Main

namespace LeanRules.Env.WF

open LeanRules.Term
open Inj Main

variable {o : Bool} {E : Env} (hE : Env.WF o E)
include hE

/-- The types of constants, both sides of equations and the types of projections have no free variables. -/
theorem closed : OwnTheory.ClosedEnv E := by
  obtain ⟨H, hS, hT, _⟩ := data hE
  refine ⟨fun c hc => ?_, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨_, h⟩ := hT.const c hc; exact (h.free (hT.at _).closed).1
  · obtain ⟨_, _, _, h1, h2⟩ := (hT.eqn q hq).typed (hT.at _).closed
    exact ⟨(h1.free (hT.at _).closed).1, (h2.free (hT.at _).closed).1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := proj_type hS hT hp; exact (h.free (hT.at _).closed).1
  · obtain ⟨B, -, hB, hp⟩ := Inj.prf_block hS hT hp
    obtain ⟨_, _, _, hb, _⟩ := hS.mem hB
    exact TE.prf_closed hT hB hb.bj.own hp

section
variable {n : Nat} {Γ : Ctx} (hΓ : Needs.CtxOK E n Γ)
include hΓ

theorem unique {e e' A A' : Term} (h : HasType E n Γ e A) (h' : HasType E n Γ e' A') (e0 : DefEq E n Γ e e') : DefEq E n Γ A A' :=
  have ⟨_, h1, h2, _⟩ := hE.common hΓ e0
  .trans (hE.uniq hΓ h h1) (hE.uniq hΓ h2 h')

theorem domain {g D C D' C' : Term} (h : HasType E n Γ g (.pi D C)) (h' : HasType E n Γ g (.pi D' C')) : DefEq E n Γ D D' :=
  (hE.pi hΓ (hE.uniq hΓ h h')).1

/-- A typed term and its type refer to what the environment has. -/
theorem cnt {t T : Term} (h : HasType E n Γ t T) : t.Cnt E n ∧ T.Cnt E n := by
  obtain ⟨H, _, _, F⟩ := data hE
  obtain ⟨m, hm⟩ := eqv_large F hΓ (.refl h) h
  exact (refs (hm m (Nat.le_refl _)).2).2

/-- A typed term keeps its types, and stays equal, when its levels are spelled differently. -/
theorem levels {t u T : Term} (h : HasType E n Γ t T) (e : t.EqUpToLevels u) (hu : u.LScoped n) : HasType E n Γ u T ∧ DefEq E n Γ t u := by
  obtain ⟨H, hS, hT, F⟩ := data hE
  obtain ⟨m, hm⟩ := eqv_large F hΓ (.refl h) h
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  have R := ready (M := m) hS hT
  exact (((h2.gen R h1).levels R h1 e hu).back R.cl).2

section
variable {m : Nat} {us : List Level} (hn : us.length = n) (hs : ∀ u ∈ us, u.Scoped m)
include hn hs

/-- Typing at an instance of the level parameters. -/
theorem instL {t T : Term} (h : HasType E n Γ t T) : HasType E m (Γ.map (·.instL us)) (t.instL us) (T.instL us) := by
  obtain ⟨H, _, hT, F⟩ := data hE
  obtain ⟨k, hk⟩ := eqv_large F hΓ (.refl h) h
  obtain ⟨M, hM⟩ := OwnTheory.Large.fits k us
  obtain ⟨h1, h2⟩ := hk k (Nat.le_refl _)
  exact ((J.lv (E := TE.sg H M E) (hT.at M).closed (hT.at M).lev hn hs hs .rfl (hM M (Nat.le_refl _)) h1 h2).back (hT.at M).closed).1

theorem eq_instL {t u : Term} (h : DefEq E n Γ t u) : DefEq E m (Γ.map (·.instL us)) (t.instL us) (u.instL us) := by
  obtain ⟨H, k, hT, -, h1, _, h2, -⟩ := in_budget hE hΓ h
  obtain ⟨M, hM⟩ := OwnTheory.Large.fits k us
  exact ((J.lv (E := TE.sg H M E) (hT.at M).closed (hT.at M).lev hn hs hs .rfl (hM M (Nat.le_refl _)) h1 h2).back (hT.at M).closed).2.2
end

end

/-! ### What the declarations of an accepted environment say -/

/-- The type of a constant is a type. -/
theorem const_typed {c : Const} (hc : c ∈ E.consts) : IsType E c.univs [] c.type := by
  have h := hE.isType .nil (HasType.const (Γ := []) hc (ls := Level.params c.univs) (by simp [Level.params]) Level.params_scoped)
  rwa [instL_params] at h

/-- The type of a constant stays equal when its levels are replaced by equal ones. -/
theorem const_levels {c : Const} (hc : c ∈ E.consts) {n : Nat} {ls ls' : List Level} (h1 : ls.length = c.univs) (h2 : ∀ l ∈ ls, l.Scoped n) (h3 : ∀ l ∈ ls', l.Scoped n)
    (h : LevelsEquiv ls ls') : DefEq E n [] (c.type.instL ls) (c.type.instL ls') :=
  have a := HasType.const (Γ := []) hc h1 h2
  have b := HasType.const (Γ := []) hc (h.len.symm.trans h1) h3
  hE.unique .nil a b (.const a b h)

/-- Both sides of an equation have one type. -/
theorem eqn_typed {q : Eqn} (hq : q ∈ E.eqns) : ∃ T, HasType E q.univs [] q.lhs T ∧ HasType E q.univs [] q.rhs T ∧ IsType E q.univs [] T := by
  have h := hE.common .nil (DefEq.eqn (Γ := []) hq (ls := Level.params q.univs) (by simp [Level.params]) Level.params_scoped)
  rwa [instL_params, instL_params] at h

/-- The type of a projection is a typed family over the parameters and the structure, at a level not above that of the block. -/
theorem proj_typed {B : Block} (hB : .induct B ∈ E) {p : Projection} (hp : p ∈ B.projections) : ∃ Θ C l, p.type = lams Θ C ∧ Θ.length = B.params.length + 1 ∧
    IsTele E B.univs [] Θ ∧ HasType E B.univs Θ.reverse C (.sort l) ∧ l.LE B.level := by
  obtain ⟨H, _, hT, _⟩ := data hE
  obtain ⟨f, C, l, h⟩ := hT.proj B hB p hp
  exact ⟨_, C, l, h.type, by simp, tele_back (hT.at _).closed h.tele, (h.typed.back (hT.at _).closed).1, h.level.1⟩

/-- The type of a constant refers only to what the environment has. -/
theorem const_cnt {c : Const} (hc : c ∈ E.consts) : c.type.Cnt E c.univs := have ⟨_, h⟩ := hE.const_typed hc; (hE.cnt .nil h).1

/-- Both sides of an equation refer only to what the environment has. -/
theorem eqn_cnt {q : Eqn} (hq : q ∈ E.eqns) : q.lhs.Cnt E q.univs ∧ q.rhs.Cnt E q.univs := have ⟨_, h, h', _⟩ := hE.eqn_typed hq; ⟨(hE.cnt .nil h).1, (hE.cnt .nil h').1⟩

/-- The type of a projection refers only to what the environment has. -/
theorem proj_cnt {p : Projection} (hp : p ∈ E.projections) : p.type.Cnt E p.univs := by
  obtain ⟨H, hS, hT, _⟩ := data hE
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := proj_type hS hT hp; exact (refs h).1

end LeanRules.Env.WF
