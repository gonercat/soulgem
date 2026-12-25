module

public import Soulgem.Theory.Native.NatOps
public import Soulgem.Theory.Typing.Literals

/-! Literals as their expansions, and lists of a file. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {S : Set Name}

theorem lit_value (hB : B.Lawful) {l : Literal} {A : Tree}
    (h : NTy B S [] (Φ.expand l) A) : NTy B S [] (.lit l) A ∧ Cv B S [] (.lit l) (Φ.expand l) := by
  obtain ⟨h1, h2, h3⟩ := Φ.plain_expand l
  constructor <;> intro w hw <;> obtain ⟨a', A', e1, e2, e3⟩ := h w hw <;>
    have e := (w.tr_lit hB l h1 h2 h3).trans e1
  · exact ⟨a', A', e, e2, e3⟩
  · exact ⟨A', a', a', e, e1, e3⟩

theorem Nums.nat_tree (h : Nums B S) (k : Nat) : Cv B S [] (natTree k) (Tree.num k) :=
    fun w hw => by
  obtain ⟨a', A', h1, _, h2⟩ := h.num k w hw
  exact ⟨A', a', a', (h.tr_num w k).symm.trans h1, h1, h2⟩

structure ListTy (B : Blocks Φ) (S : Set Name) (A : Tree) : Prop where
  closed : A.atoms = ∅
  nil : NTy B S [] (Tree.nil A) (listOf A)
  cons : NTy B S [A, listOf A] (Tree.cons A (.atom 0 A) (.atom 1 (listOf A))) (listOf A)

theorem ListTy.list {A : Tree} (h : ListTy B S A) {l : List Tree} (hl : ∀ a ∈ l, NTy B S [] a A) :
    NTy B S [] (Tree.list A l) (listOf A) := by
  induction l with
  | nil => exact h.nil
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hl
    row [sub_closed h.closed, Tree.list] using h.cons.inst (Us := []) [a, Tree.list A l]
      (by simpa [Tree.sub, at_, sub_closed h.closed] using ⟨hl.1, ih hl.2⟩)

end Soulgem
