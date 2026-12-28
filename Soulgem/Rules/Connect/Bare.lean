module

public import Soulgem.Rules.Connect.Tele

/-! A block with new names, the indices of a given one, and no constructors. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

def depth : Name → Nat
  | .anonymous => 0
  | .str p _ | .num p _ => depth p + 1

def deep : Nat → Name
  | 0 => .anonymous
  | n + 1 => .num (deep n) 0

theorem depth_deep : ∀ n, depth (deep n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (depth_deep n)

def bareName (M j : Nat) : Name := .num (deep M) j

def bare (B : Block) (M : Nat) : Block where
  univs := B.univs
  params := B.params
  level := B.level
  own := B.fams.mapIdx fun j f => { name := bareName M j, indices := f.indices, ctors := [] }
  largeElim := false

variable {E : LeanRules.Env} {B : Block} {M : Nat}

theorem bare_fams : (bare B M).fams = B.fams.mapIdx fun j f => { name := bareName M j, indices := f.indices, ctors := [] } := List.append_nil _

theorem bare_length : (bare B M).fams.length = B.fams.length := by simp [bare_fams]

theorem bare_get {j : Nat} {f : Family} (h : B.fams[j]? = some f) : (bare B M).fams[j]? = some { name := bareName M j, indices := f.indices, ctors := [] } := by
  rw [bare_fams, List.getElem?_mapIdx, h]; rfl

theorem bare_names : (LeanRules.Decl.induct (bare B M)).consts.map (·.name) =
    (List.range B.fams.length).map (bareName M) ++ (List.range B.fams.length).map fun j => .str (bareName M j) "rec" := by
  have e1 : (bare B M).typeConsts.map (·.name) = (List.range B.fams.length).map (bareName M) := by
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < B.fams.length <;> simp [Block.typeConsts, bare, List.getElem?_range, hj]
  have e2 : (bare B M).ctorConsts = [] := by
    refine List.flatMap_eq_nil_iff.2 fun f hf => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hf; rfl
  have e3 : (bare B M).recConsts.map (·.name) = (List.range B.fams.length).map fun j => .str (bareName M j) "rec" := by
    refine List.ext_getElem? fun j => ?_
    grind [bare, recName, recConsts, bare_fams]
  rw [LeanRules.Decl.consts, e2, List.append_nil, List.map_append, e1, e3]

theorem bare_depth {a : Name} (h : a ∈ (LeanRules.Decl.induct (bare B M)).consts.map (·.name)) : M < depth a ∧ depth a ≤ M + 2 := by
  grind [bare_names, bareName, depth, depth_deep]

/-- The block may follow an environment whose names are shallow, and in which its indices are typed. -/
theorem bare_wf (hE : Env.WF o E) (hM : ∀ c ∈ E.consts, depth c.name ≤ M) (hl : B.level.Scoped B.univs) (hp : IsTele E B.univs [] B.params) (hn : B.own ≠ [])
    (hi : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices) : Env.WF o (.induct (bare B M) :: E) := by
  have fam {f : Family} (h : f ∈ (bare B M).fams) : ∃ j, ∃ g ∈ B.fams, f = { name := bareName M j, indices := g.indices, ctors := [] } := by
    grind [bare_fams]
  have own {f : Family} (h : f ∈ (bare B M).own) := fam (List.mem_append_left _ h)
  refine .cons hE ⟨hl, hp, ?_, ?_, ?_, ?_, nofun, ?_, ?_, nofun⟩ ?_
  · simp_all [bare, fams]
  · intro f hf
    obtain ⟨_, g, hg, rfl⟩ := fam hf; exact hi g hg
  · intro j f hf c hc
    obtain ⟨_, _, _, rfl⟩ := fam (List.mem_of_getElem? hf); cases hc
  · grind
  · intro f hf h
    obtain ⟨_, _, _, rfl⟩ := own hf; cases h
  · intro f hf h
    obtain ⟨_, _, _, rfl⟩ := own hf; cases h
  · have hwf : (E.consts.map (·.name)).Nodup := by
      cases hE with
      | nil => exact .nil
      | cons _ _ h => exact h
    have inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
      List.pairwise_map.2 (h.imp fun h e => h (hf _ _ e))
    rw [Env.consts, List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨?_, hwf, fun a ha b hb e => ?_⟩
    · rw [bare_names, List.nodup_append]
      grind [bareName]
    · subst e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have := hM c hc; have := (bare_depth ha).1; omega

theorem deep_enough (l : List LeanRules.Const) : ∃ M, ∀ c ∈ l, depth c.name ≤ M := by
  induction l with
  | nil => exact ⟨0, nofun⟩
  | cons c l ih =>
    obtain ⟨M, h⟩ := ih
    exact ⟨max (depth c.name) M, by grind⟩

end Soulgem.Conn
