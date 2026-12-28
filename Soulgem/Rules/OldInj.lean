module

public import Soulgem.Rules.Terms

/-! Two facts for the older rules: projections of proofs, and levels at positive values. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits)

/-- Parameters with the value 0 replaced by the level 0. -/
def posLevels (n : Nat) (v : Nat → Nat) : List Level := (List.range n).map fun i => if v i = 0 then .zero else .param i

theorem posLevels_eval {n : Nat} {v : Nat → Nat} {l : Level} (hl : l.Scoped n) : (l.inst (posLevels n v)).eval (fun i => if v i = 0 then 1 else v i) = l.eval v := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [Level.inst, Level.eval, ih hl]
  | max a b i j | imax a b i j => simp only [Level.inst, Level.eval, i hl.1, j hl.2]
  | param i =>
    have hi : i < n := hl
    simp only [Level.inst, posLevels, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Level.eval]
    by_cases h : v i = 0 <;> simp [h, Level.eval]

theorem posLevels_length {n : Nat} {v : Nat → Nat} : (posLevels n v).length = n := by simp [posLevels]
theorem posVal_pos {v : Nat → Nat} : ∀ i, 0 < (fun i => if v i = 0 then 1 else v i) i := fun i => by show 0 < ite _ _ _; split <;> omega

theorem posLevels_scoped {n : Nat} {v : Nat → Nat} : ∀ l ∈ posLevels n v, l.Scoped n := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  split
  · trivial
  · exact List.mem_range.1 hi

theorem posLevels_fit {M n : Nat} {v : Nat → Nat} : Fits M M (posLevels n v) := ⟨Nat.le_refl _, fun l hl b w hw => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  have := hw i
  split
  · exact Nat.zero_le _
  · show w i ≤ _; omega⟩

theorem CtxOK.instL {E : Sig} (hE : SigOK E) {n : Nat} {ls : List Level} (hl : ls.length = n) (hs : ∀ l ∈ ls, l.Scoped n) (hf : Fits E.M E.M ls) : ∀ {Γ : Ctx}, CtxOK E n Γ →
    CtxOK E n (Γ.map (·.instL ls)) ∧ LvlCtx E n (Γ.map (·.instL ls)) Γ ls ls
  | [], _ => ⟨trivial, nofun⟩
  | A :: Γ, h => by
    obtain ⟨⟨l, h1⟩, h2⟩ := h
    obtain ⟨i1, i2⟩ := CtxOK.instL hE hl hs hf h2
    have h3 : CtxOK E n ((A :: Γ).map (·.instL ls)) := ⟨⟨_, h1.instL hE.closed hE.lev hl hs hs .rfl hf i1 i2⟩, i1⟩
    refine ⟨h3, fun i B hB => ?_⟩
    have hB' : ((A :: Γ).map (·.instL ls))[i]? = some (B.instL ls) := by rw [List.getElem?_map, hB]; rfl
    obtain ⟨_, h4⟩ := h3.get hE.closed hB'
    have h5 := J.var hB' h4
    exact ⟨instL_shift ▸ h5, instL_shift ▸ h5⟩

/-- Levels that agree at positive values of the parameters, for all equal types, are equivalent: the model is needed at positive values only. -/
theorem level_of_pos {E : Sig} (hE : SigOK E) {n : Nat}
    (h : ∀ {Γ A A' A'' l l'}, CtxOK E n Γ → J E n Γ A A' (.sort l) → J E n Γ A A'' (.sort l') → ∀ v, (∀ i, 0 < v i) → l.eval v = l'.eval v)
    {Γ : Ctx} {A A' A'' : Term} {l l' : Level} (hΓ : CtxOK E n Γ) (h1 : J E n Γ A A' (.sort l)) (h2 : J E n Γ A A'' (.sort l')) : LevelsEquiv [l] [l'] := by
  intro v
  have hl : (posLevels n v).length = n := by simp [posLevels]
  obtain ⟨c1, c2⟩ := CtxOK.instL hE hl (posLevels_scoped (v := v)) posLevels_fit hΓ
  have := h c1 (h1.instL hE.closed hE.lev hl posLevels_scoped posLevels_scoped .rfl posLevels_fit c1 c2) (h2.instL hE.closed hE.lev hl posLevels_scoped posLevels_scoped .rfl posLevels_fit c1 c2)
    _ (posVal_pos (v := v))
  rw [posLevels_eval h1.levels.2.2, posLevels_eval h2.levels.2.2] at this
  exact congrArg (fun x => [x]) this
end Inj

