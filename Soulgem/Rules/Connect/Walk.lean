module

public import Soulgem.Rules.Connect.SameRecs
public import Soulgem.Rules.Connect.Generated
public import Soulgem.Rules.Connect.Flags

/-! What a nested family of a block has from its container, over variables for the declared types. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open LeanRules LeanRules.Term

end Soulgem.Conn

namespace Own

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

variable {E : Env} {n : Nat}

/-- The parameters and one variable for each type that the block declares. -/
def ownCtx (B : Block) : Ctx := (B.params ++ B.own.mapIdx fun j f => (B.famType f).shift j 0).reverse

/-- Nested family `j`: type `g` of `B₀` at the levels `ls` and the arguments `Ds`, which stand below the parameters and the declared types. -/
structure InstWalk (E : Env) (B : Block) (j : Nat) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : Prop where
  block : .induct B₀ ∈ E ∧ g ∈ B₀.own ∧ g.name = f.name ∧ Ds.length = B₀.params.length
  clean : ∀ D ∈ Ds, ¬ D.Mentions B.names ∧ ¬ D.LitMentions B.names
  reads : ∃ D ∈ Ds, ∃ i < B.own.length, D.hasVar i
  reached : B.reached B₀ j f
  together : B.together B₀ f
  levels : ls.length = B₀.univs
  plain : g.outer = none
  indices : (pis f.indices (.sort .zero)).EqUpToLevels (((pis g.indices (.sort .zero)).instL ls).instMany (Ds.map (·.instMany B.ownTypes)))
  ctors : f.ctors.map (·.name) = g.ctors.map (·.name) ∧ ∀ (i : Nat) (c c' : Ctor), f.ctors[i]? = some c → g.ctors[i]? = some c' →
    (B.ctorType f c).EqUpToLevels (((B₀.ctorType g c').instL ls).instMany (Ds.map (·.instMany B.ownTypes)))

/-! ### Constants for the declared types -/

theorem vars_cons {k m : Nat} : vars (k + 1) m = .var (k + m) :: vars k m := by simp [vars, List.range_succ]

/-- A function at the variables of its own binders. -/
theorem hasType_vars_apps (K : ClosedEnv E) {R : Term} : ∀ {Θ : Tele} {Γ : Ctx} {f : Term}, HasType E n Γ f (pis Θ R) →
    HasType E n (Θ.reverse ++ Γ) (apps (f.shift Θ.length 0) (vars Θ.length 0)) R
  | [], Γ, f, h => by simpa [Term.shift_zero, vars, apps, pis] using h
  | A :: Θ, Γ, f, h => by
    have h1 := HasType.app (hasType_shift (B := A) K.sig (show HasType E n Γ f (.pi A (pis Θ R)) from h)) (.var (i := 0) (A := A) rfl)
    have e : ((pis Θ R).shift 1 1).inst (.var 0) = pis Θ R := by
      rw [inst_eq, shift_eq_subst, subst_subst]
      refine (subst_congr fun i => ?_).trans subst_var
      grind [subst, push]
    rw [e] at h1
    have h2 := hasType_vars_apps K h1
    have e2 : apps ((f.shift 1 0).app (.var 0) |>.shift Θ.length 0) (vars Θ.length 0) = apps (f.shift (A :: Θ).length 0) (vars (A :: Θ).length 0) := by
      rw [List.length_cons, vars_cons]
      simp only [apps, List.foldl_cons, Term.shift]
      congr 1
      simp only [shift_eq_subst, subst_subst]
      simp only [Nat.not_lt_zero, ite_false, Term.subst, Nat.add_right_comm _ 1, Nat.add_assoc, Nat.zero_add, Nat.add_zero]
    grind

variable {B : Block}

/-- A type at its own parameters, at the levels `ls` and the arguments `Ds`. -/
theorem own_at {B₀ : Block} {g : Family} {ls : List Level} {Ds : List Term} (ho : g.outer = none) (h : ls.length = B₀.univs) (h' : Ds.length = B₀.params.length) :
    ((g.at B₀ g.name).instL ls).instMany Ds = apps (.const g.name ls) Ds := by
  rw [Family.at, ho]
  simp only [instMany, instL_apps, subst_apps, Term.instL, Term.subst, ← h, Inj.params_inst rfl]
  congr 1
  refine List.ext_getElem (by simp [vars, h']) fun i h1 h2 => ?_
  grind [vars, instL, subst]

theorem InstWalk.inst {j f ls Ds B₀ g} (ho : f.outer = some (ls, Ds.map (·.instMany B.ownTypes))) (H : InstWalk E B j f ls Ds B₀ g) :
    B.Instance B₀ ls (Ds.map (·.instMany B.ownTypes)) f g where
  type := by
    rw [own_at H.plain H.levels (by simpa using H.block.2.2.2), Family.at, ho, H.block.2.2.1]; exact LeanRules.Term.eqUp_refl
  indices := H.indices
  ctors := H.ctors

/-- An argument of the container mentions the block. -/
theorem InstWalk.mentions (own : ∀ f ∈ B.own, f.outer = none) {j f ls Ds B₀ g} (H : InstWalk E B j f ls Ds B₀ g) : ∃ D ∈ Ds.map (·.instMany B.ownTypes), D.Mentions B.names := by
  obtain ⟨D, hD, i, hi, hv⟩ := H.reads
  refine ⟨_, List.mem_map_of_mem hD, mentions_subst.2 (.inr ⟨_, hv, ?_⟩)⟩
  have hj : B.own.length - 1 - i < B.own.length := by omega
  have e : B.ownTypes.reverse[i]? = some ((B.own[B.own.length - 1 - i]).at B (B.own[B.own.length - 1 - i]).name) := by
    rw [List.getElem?_reverse (by simpa [ownTypes] using hi)]; simp [ownTypes, hj]
  rw [e, Option.getD_some]
  simp only [Family.at, own _ (List.getElem_mem hj), shift_apps]
  exact mentions_apps.2 (.inl (List.mem_map_of_mem (f := (·.name)) (List.getElem_mem hj)))

end Own
