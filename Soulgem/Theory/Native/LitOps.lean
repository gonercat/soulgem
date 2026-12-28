module

public import Soulgem.Theory.Native.NatOps
public import Soulgem.Theory.Typing.Literals

/-! Literals as their expansions, and lists of a file. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {S : Set Name}

theorem lit_value (hL : LitExpand B) {l : Literal} {A : Tree}
    (h : NTy B S [] (Φ.expand l) A) : NTy B S [] (.lit l) A ∧ Cv B S [] (.lit l) (Φ.expand l) := by
  have e : Cv B S [] (.lit l) (Φ.expand l) := fun w hw => hL w l (.inr (.inl ⟨_, h w hw⟩))
  exact ⟨e.ty h, e⟩

theorem Nums.nat_tree (h : Nums B S) (k : Nat) : Cv B S [] (natTree k) (Tree.num k) := fun w hw =>
  Judge.Lawful.symm (h.facts.lit w (.nat k) (.inl (.inl ⟨_, h.num k w hw⟩)))

structure ListTy (B : Judge Φ) (S : Set Name) (A : Tree) : Prop where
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
