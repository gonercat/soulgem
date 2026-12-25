module

public import Soulgem.Theory.Typing.Raw

/-! The term that a literal stands for is closed. -/

@[expose] public section

namespace Soulgem

namespace Tree

def Plain (t : Tree) : Prop := t.levelsIn [] ∧ t.lits = ∅ ∧ t.atoms = ∅

theorem plain_app {f a : Tree} : Plain (.app f a) ↔ Plain f ∧ Plain a := by
  simp only [Plain, levelsIn, lits, atoms, Bool.and_eq_true, Set.union_empty_iff]
  tauto

theorem plain_const {c : Name} {ls : List RawLevel} (h : ls.all (·.levelsIn [])) :
    Plain (.const c ls) := ⟨h, rfl, rfl⟩

theorem plain_nat (n : Nat) : Plain (natTree n) := by
  induction n with
  | zero => exact plain_const rfl
  | succ n ih => exact plain_app.mpr ⟨plain_const rfl, ih⟩

theorem plain_list {A : Tree} (hA : Plain A) {l : List Tree} (h : ∀ a ∈ l, Plain a) :
    Plain (list A l) := by
  induction l with
  | nil => exact plain_app.mpr ⟨plain_const rfl, hA⟩
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact plain_app.mpr ⟨plain_app.mpr ⟨plain_app.mpr ⟨plain_const rfl, hA⟩, h.1⟩, ih h.2⟩

theorem plain_bytes (bs : List UInt8) : Plain (bytesTree bs) := by
  refine plain_app.mpr ⟨plain_const rfl, plain_app.mpr
    ⟨plain_app.mpr ⟨plain_const rfl, plain_const rfl⟩, plain_list (plain_const rfl) ?_⟩⟩
  intro t ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
  exact plain_app.mpr ⟨plain_const rfl, plain_nat b.toNat⟩

theorem plain_chars (cs : List Char) : Plain (list char (cs.map charTree)) := by
  refine plain_list (plain_const rfl) fun t ht => ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
  exact plain_app.mpr ⟨plain_const rfl, plain_nat c.toNat⟩

theorem plain_str (cs : List Char) : Plain (strTree cs) := by
  have hb := plain_bytes (utf8Of cs)
  exact plain_app.mpr ⟨plain_app.mpr ⟨plain_const rfl, hb⟩, plain_app.mpr
    ⟨plain_app.mpr ⟨plain_app.mpr ⟨plain_const rfl, hb⟩, plain_chars _⟩,
      plain_app.mpr ⟨plain_app.mpr ⟨plain_const rfl, plain_const rfl⟩, hb⟩⟩⟩

end Tree

theorem Table.plain_expand (Φ : Table) (l : Literal) : (Φ.expand l).Plain := by
  cases l with
  | nat n => exact Tree.plain_nat n
  | bytes b => exact Tree.plain_bytes b
  | str s => exact Tree.plain_str _

end Soulgem
