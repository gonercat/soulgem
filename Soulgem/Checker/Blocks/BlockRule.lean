module

public import Soulgem.Checker.Blocks.Delivered
public import Soulgem.Checker.Blocks.SelfNames
public import Soulgem.Checker.Blocks.BlkNeed

/-! The rule by which a kernel accepts a block. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

/-- What every world gives for a block that it has: its record is well formed. -/
structure Judge.Earlier (B : Judge Φ) : Prop where
  levels : ∀ (w : World B) a b, B.Declared w.at_ a → Φ.decl a = some (.block b) → b.LevelsOK
  record : ∀ (w : World B) a b, B.Declared w.at_ a → Φ.decl a = some (.block b) → RecordOK b

/-- A block is accepted if each world with everything before the block shows it. -/
structure Kernel.Blocks (K : Kernel Φ) : Prop where
  relevels : ∀ c, Relevels (⟨K.B, K.At c⟩ : Worlds Φ)
  earlier : K.B.Earlier
  accept : ∀ {c r}, Φ.decl c = some (.block r) →
    (∀ w : World K.B, w.Declares (ext Φ c none) → ¬ K.B.Declared w.at_ c → ∃ S F Ms Gs, Delivered (Worlds.says ⟨K.B, K.At c⟩) (Needs K.B c \ {c}) c r S F Ms Gs) → K.Ok c none

end Soulgem
