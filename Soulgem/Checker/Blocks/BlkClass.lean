module

public import Soulgem.Checker.Blocks.BlkLink
public import Soulgem.Checker.Blocks.BlkCells
public import Soulgem.Theory.Blocks.GenTerms

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {M : Mem} {b : Nat → Nat} {T : Nat → Option Tree} {q : Nat} {r : RawBlock}

def groupCount (b : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => b (q + 3)
  | g + 1 => b (b (q + 7) + 16 * g + 3)
def groupTypes (b : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => b (q + 4)
  | g + 1 => b (b (q + 7) + 16 * g + 4)

structure Linked (Φ : Table) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop where
  own : ∃ h, Φ.decl (nameOf M h) = some (.block r) ∧ LinkOk b Φ M h (b (q + 3)) (b (q + 4))
  inst : ∀ g < b (q + 6), ∃ h ls, T (b (b (q + 7) + 16 * g)) = some (.const (nameOf M h) ls) ∧
    LinkOk b Φ M h (b (b (q + 7) + 16 * g + 3)) (b (b (q + 7) + 16 * g + 4))

variable (h : Linked Φ M T b q r)
include h

theorem Linked.record {g : Nat} (hg : g ≤ b (q + 6)) : RowsOf M ((skelAt T b q).record Φ r g) (groupCount b q g)
    (typeRow b (groupTypes b q g)) (ctorCount b (groupTypes b q g)) (ctorRow b (groupTypes b q g)) := by
  cases g with
  | zero =>
    obtain ⟨n, h1, -, r', h2, h3⟩ := h.own
    cases h1.symm.trans h2
    exact h3
  | succ g =>
    obtain ⟨n, ls, h1, -, r', h2, h3⟩ := h.inst g hg
    have e : (skelAt T b q).insts[g]? = some (instAt T b (b (q + 7) + 16 * g)) := by
      rw [skelAt, List.getElem?_map, List.getElem?_range hg]; rfl
    have e' : (instAt T b (b (q + 7) + 16 * g)).head = nameOf M n := by rw [instAt, h1]
    rw [DSkel.record, e]
    show RowsOf M (recordOf Φ r _) _ _ _ _
    rw [e', recordOf, h2]
    exact h3

theorem Linked.classes : (skelAt T b q).classes Φ r = (List.range (b (q + 6) + 1)).flatMap fun g => (List.range (groupCount b q g)).map (g, ·) := by
  rw [DSkel.classes, show (skelAt T b q).insts.length = b (q + 6) by simp [skelAt]]
  exact flatMap_eq fun g hg => by rw [(h.record (Nat.lt_succ_iff.mp (List.mem_range.mp hg))).length]

theorem Linked.mem_classes {k : Nat × Nat} (hk : k ∈ (skelAt T b q).classes Φ r) : k.1 ≤ b (q + 6) ∧ k.2 < groupCount b q k.1 := by
  rw [h.classes] at hk
  obtain ⟨g, h1, h2⟩ := List.mem_flatMap.mp hk
  obtain ⟨s, h3, rfl⟩ := List.mem_map.mp h2
  exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp h1), List.mem_range.mp h3⟩

theorem Linked.typeAt {k : Nat × Nat} (hk : k ∈ (skelAt T b q).classes Φ r) :
    (skelAt T b q).typeAt Φ r k = typeOf M (typeRow b (groupTypes b q k.1) k.2) := by
  obtain ⟨h1, h2⟩ := h.mem_classes hk
  rw [DSkel.typeAt, List.getD_eq_getElem?_getD, (h.record h1).type_get h2]; rfl

theorem Linked.ctorsAt {k : Nat × Nat} (hk : k ∈ (skelAt T b q).classes Φ r) : (skelAt T b q).ctorsAt Φ r k =
    (List.range (ctorCount b (groupTypes b q k.1) k.2)).map fun c => ctorOf M (ctorRow b (groupTypes b q k.1) k.2 c) := by
  obtain ⟨h1, h2⟩ := h.mem_classes hk
  rw [DSkel.ctorsAt, h.typeAt hk, (h.record h1).ctorsOf h2]

end Soulgem.R.Blk
