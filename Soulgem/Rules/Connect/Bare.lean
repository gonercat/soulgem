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
    by_cases hj : j < B.fams.length
    · have : (bare B M).recName j = .str (bareName M j) "rec" := by
        have h : (bare B M).own[j]? = some { name := bareName M j, indices := B.fams[j].indices, ctors := [] } := by
          simp [bare, List.getElem?_eq_getElem hj]
        simp only [Block.recName, h]
      simp [Block.recConsts, bare_fams, List.getElem?_range, hj, this]
    · simp [Block.recConsts, bare_fams, List.getElem?_range, hj]
  rw [LeanRules.Decl.consts, e2, List.append_nil, List.map_append, e1, e3]

theorem bare_depth {a : Name} (h : a ∈ (LeanRules.Decl.induct (bare B M)).consts.map (·.name)) : M < depth a ∧ depth a ≤ M + 2 := by
  rw [bare_names, List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp only [bareName, depth, depth_deep] <;> omega

/-- The block may follow an environment whose names are shallow, and in which its indices are typed. -/
theorem bare_wf (hE : Env.WF o E) (hM : ∀ c ∈ E.consts, depth c.name ≤ M) (hl : B.level.Scoped B.univs) (hp : IsTele E B.univs [] B.params) (hn : B.own ≠ [])
    (hi : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices) : Env.WF o (.induct (bare B M) :: E) := by
  have fam {f : Family} (h : f ∈ (bare B M).fams) : ∃ j, ∃ g ∈ B.fams, f = { name := bareName M j, indices := g.indices, ctors := [] } := by
    rw [bare_fams] at h
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 h; exact ⟨j, _, List.getElem_mem hj, rfl⟩
  have own {f : Family} (h : f ∈ (bare B M).own) := fam (List.mem_append_left _ h)
  refine .cons hE ⟨hl, hp, ?_, ?_, ?_, ?_, nofun, ?_, ?_, nofun⟩ ?_
  · intro h
    have := congrArg List.length h
    simp only [bare, List.length_mapIdx, Block.fams, List.length_append, List.length_nil] at this
    exact hn (List.eq_nil_of_length_eq_zero (by omega))
  · intro f hf
    obtain ⟨_, g, hg, rfl⟩ := fam hf; exact hi g hg
  · intro j f hf c hc
    obtain ⟨_, _, _, rfl⟩ := fam (List.mem_of_getElem? hf); cases hc
  · intro f hf
    obtain ⟨_, _, _, rfl⟩ := own hf; rfl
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
      refine ⟨inj (fun a b h => by simpa [bareName] using h) List.nodup_range, inj (fun a b h => by simpa [bareName] using h) List.nodup_range, fun a ha b hb e => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      cases e
    · subst e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have := hM c hc; have := (bare_depth ha).1; omega

theorem deep_enough (l : List LeanRules.Const) : ∃ M, ∀ c ∈ l, depth c.name ≤ M := by
  induction l with
  | nil => exact ⟨0, nofun⟩
  | cons c l ih =>
    obtain ⟨M, h⟩ := ih
    exact ⟨max (depth c.name) M, fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (h d hd) (Nat.le_max_right ..)⟩

end Soulgem.Conn
