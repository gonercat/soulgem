module

public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Theory.Blocks.Transfer
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Blocks.RawTerms
public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Theory.Blocks.Krfl

/-! A record is checked when it spells a skeleton that is good. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {pl : Place}

theorem Tree.cut_consts : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) →
    f.consts Φ ⊆ t.consts Φ ∧ r.consts Φ ⊆ t.consts Φ
  | 0, _, _, _, h => by cases h; exact ⟨fun _ h => h.elim, fun _ h => h⟩
  | k + 1, t, f, r, h => by
    cases t with
    | pi A b =>
      obtain ⟨⟨g, u⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨h3, h4⟩ := Tree.cut_consts h1
      exact ⟨Set.union_subset_union_right _ h3, fun _ h => .inr (h4 h)⟩
    | _ => cases h

end Soulgem
