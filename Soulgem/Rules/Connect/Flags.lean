module

public import Soulgem.Rules.LeanRules
public import Soulgem.Rules.THost

/-! Flags and levels of a block: the clauses of `Block.OK` that they need, from tests on single fields, families and containers. -/

@[expose] public section

set_option autoImplicit false

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term

/-! ### Names behind variables -/

variable {E : Env} {B : Block}

/-- A type of the block that mentions the block is a field that reads one of its families. -/
theorem mentions_close {p j : Nat} {t : Term} {f : Family} (hf : B.fams[j]? = some f) (h : t.hasVar (p + (B.fams.length - 1 - j)) = true)
    (h1 : (f.at B f.name).Mentions B.names) : (B.close p t).Mentions B.names := by
  have hj : j < B.fams.length := (List.getElem?_eq_some_iff.mp hf).1
  refine mentions_subst.2 (.inr ⟨_, h, ?_⟩)
  have e : B.fams.length - 1 - (p + (B.fams.length - 1 - j) - p) = j := by omega
  simp only [e, hf, ite_eq_right (show ¬ p + (B.fams.length - 1 - j) < p by omega), ite_eq_left (show p + (B.fams.length - 1 - j) < p + B.fams.length by omega)]
  exact mentions_shift.mpr h1

/-! ### Recursion -/

/-- A field of a declared type mentions the block. -/
def OwnReads (B : Block) : Prop := ∃ f ∈ B.own, ∃ c ∈ f.ctors, ∃ A ∈ B.types c, A.Mentions B.names

/-- What `Block.OK` asks of the first nested family. -/
def FirstReached (B : Block) : Prop := ∀ f, B.nested[0]? = some f →
  ∃ ls Ds B₀, f.outer = some (ls, Ds) ∧ (∃ D ∈ Ds, D.Mentions B.names) ∧ B.reached B₀ B.own.length f = true

/-- **A block with a nested family is recursive through a field of a declared type.** -/
theorem ownReads_of_nested (h : FirstReached B) (hn : B.nested ≠ []) : OwnReads B := by
  obtain ⟨f, fs, e⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨ls, Ds, B₀, h1, h2, h3⟩ := h f (by rw [e]; rfl)
  simp only [Block.reached, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h3
  obtain ⟨f', k, h4, ⟨h5, -⟩, g, h6, h7⟩ := h3
  have h6 : g ∈ B.own := by simpa [Block.fams] using h6
  simp only [Block.occursIn, List.any_eq_true, Prod.exists] at h7
  obtain ⟨c, hc, a, p, h8, h9⟩ := h7
  refine ⟨g, h6, c, hc, B.close p a.type, ?_, mentions_close (List.mem_zipIdx_iff_getElem?.mp h4) h9 ?_⟩
  · grind [Block.types]
  · rw [Family.at, h5, h1]
    exact mentions_apps.2 (.inr h2)

theorem recursive_iff (h : FirstReached B) : B.Recursive ↔ OwnReads B := by
  refine ⟨fun ⟨f, hf, h1⟩ => ?_, fun ⟨f, hf, h1⟩ => ⟨f, List.mem_append_left _ hf, h1⟩⟩
  by_cases hn : B.nested = []
  · exact ⟨f, by simpa [Block.fams, hn] using hf, h1⟩
  · exact ownReads_of_nested h hn

/-! ### The tests and the clauses -/

/-- Every field of every family satisfies `P`. -/
def AllFields (B : Block) (P : Field → Prop) : Prop := ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, P a

/-- What is tested of the flags of a block; `i`: it may have fields that are no proofs although it is a proposition. -/
structure FlagsOK (o : Bool) (B : Block) (i : Bool) : Prop where
  proofs : i = false → B.level.AlwaysProp → AllFields B (·.level.AlwaysProp)
  proj : ∀ f ∈ B.own, f.hasProj = true → i = false ∧ f.ctors.length = 1 ∧ f.indices = []
  eta : ∀ f ∈ B.own, f.hasEta = true → f.hasProj = true ∧ ¬ OwnReads B
  large : B.largeElim = true → (B.level.NeverProp ∨ B.own.length = 1 ∧ ∀ f ∈ B.own, f.ctors = [] ∨ f.hasEta = true ∨ B.KLike f) ∨ o = true ∧ B.OlderLargeElim

variable {o i : Bool} (F : FlagsOK o B i)
include F

theorem FlagsOK.predicative (hi : i = false) : ¬ B.Impredicative := fun ⟨h, f, hf, c, hc, a, ha, h1⟩ => h1 (F.proofs hi h f hf c hc a ha)

theorem FlagsOK.canProj : ∀ f ∈ B.own, f.hasProj → B.CanProj f := fun f hf h =>
  have ⟨h1, h2, h3⟩ := F.proj f hf h
  ⟨h2, h3, F.predicative h1⟩

theorem FlagsOK.canEta (h : FirstReached B) : ∀ f ∈ B.own, f.hasEta → B.CanEta f := fun f hf h1 =>
  (F.eta f hf h1).imp_right (mt (recursive_iff h).mp)

theorem FlagsOK.canLargeElim : B.largeElim → B.CanLargeElim ∨ o = true ∧ B.OlderLargeElim := fun h => (F.large h).imp_left (·.imp id fun ⟨h1, h2⟩ => by
  obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp h1
  exact ⟨f, hf, h2 f (by simp [hf])⟩)

end Port
