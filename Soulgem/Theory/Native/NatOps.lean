module

public import Soulgem.Theory.Typing.Cert

/-! The native operations on numbers, the numbers of a file, their order, and the two tests. Soulgem/Theory/Native/Rows.lean has the operations. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {S : Set Name}

namespace Tree

abbrev z : Tree := .atom 2 nat
abbrev bl : Bool → Tree
  | true => .const `Bool.true []
  | false => .const `Bool.false []
@[simp] theorem bl_sub (v : Bool) (s : Nat × Tree → Tree) : (bl v).sub s = bl v := by cases v <;> rfl
abbrev op₂ (c : Name) (a b : Tree) : Tree := app₂ (.const c []) a b
abbrev lt (a b : Tree) : Tree := op₂ `Nat.le (succ a) b
abbrev app₃ (f a b c : Tree) : Tree := .app (app₂ f a b) c

end Tree

def Num₂ (B : Blocks Φ) (S : Set Name) (op : Tree) (f : Nat → Nat → Nat) : Prop :=
  ∀ m n, Cv B S [] (app₂ op (num m) (num n)) (num (f m n))

def Bool₂ (B : Blocks Φ) (S : Set Name) (op : Tree) (f : Nat → Nat → Bool) : Prop :=
  ∀ m n, Cv B S [] (app₂ op (num m) (num n)) (bl (f m n))

macro "rws" : tactic =>
  `(tactic| repeat' first | exact .refl _ | exact .of (by assumption) | apply Rw.app)

macro "row " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " using " t:term : tactic =>
  `(tactic| simpa [Tree.sub, at_, $ls,*] using $t)

structure Nums (B : Blocks Φ) (S : Set Name) : Prop where
  lawful : B.Lawful
  zero : Typed B Tree.zero nat
  succ : Typed B (.const `Nat.succ []) (.pi nat nat)
  decl : ∀ w : World B, w.Declares S → w.Declares {Φ.home `Nat.zero, Φ.home `Nat.succ}

structure LeCert (B : Blocks Φ) (S : Set Name) : Prop where
  le_refl : NTy B S [nat] (.app (.const `Nat.le.refl []) x) (op₂ `Nat.le x x)
  le_step : NTy B S [nat, nat, op₂ `Nat.le x y]
    (app₃ (.const `Nat.le.step []) x y (.atom 2 (op₂ `Nat.le x y))) (op₂ `Nat.le x (Tree.succ y))

namespace Nums

variable (h : Nums B S)
include h

theorem num (k : Nat) : NTy B S [] (num k) nat :=
  .of_typed (nat_typed h.lawful h.zero h.succ k) (by simp [Covers, Tree.atoms])
    fun w hw c hc => h.decl w hw c (RecCert.num_consts Φ k hc)

theorem tr_num (w : World B) (k : Nat) : w.tr (Tree.num k) = w.tr (natTree k) := by
  have lits : ∀ k, (natTree k).levelsIn [] ∧ (natTree k).lits = ∅ ∧ (natTree k).atoms = ∅ := by
    intro k; induction k <;> simp_all [natTree, Tree.levelsIn, Tree.lits, Tree.atoms]
  exact w.tr_lit h.lawful (.nat k) (lits k).1 (lits k).2.1 (lits k).2.2

theorem zero_num : Cv B S [] Tree.zero (Tree.num 0) := fun w hw => by
  obtain ⟨a', A', h1, _, h2⟩ := h.num 0 w hw
  exact ⟨A', a', a', (h.tr_num w 0).symm.trans h1, h1, h2⟩

theorem succ_num (k : Nat) : Cv B S [] (Tree.succ (Tree.num k)) (Tree.num (k + 1)) := fun w hw => by
  obtain ⟨a', A', h1, _, h2⟩ := h.num (k + 1) w hw
  refine ⟨A', a', a', Eq.trans ?_ h1, h1, h2⟩
  have e1 := h.tr_num w (k + 1)
  have e2 := h.tr_num w k
  simp only [World.tr, natTree] at e1 e2
  simp only [World.tr, go] at e1 e2 ⊢
  rw [e1, e2]

theorem le_proof (l : LeCert B S) {a b : Nat} (hab : a ≤ b) :
    ∃ q, NTy B S [] q (op₂ `Nat.le (Tree.num a) (Tree.num b)) := by
  induction hab with
  | refl => exact ⟨_, by row [] using l.le_refl.inst [Tree.num a] (by simpa [Tree.sub] using h.num a)⟩
  | @step b _ ih =>
    obtain ⟨q, hq⟩ := ih
    have := h.succ_num b
    have h1 := l.le_step.inst (Us := []) [Tree.num a, Tree.num b, q]
      (by simpa [Tree.sub, at_] using ⟨h.num a, h.num b, hq⟩)
    exact ⟨_, NTy.rw (by row [] using h1) (by rws)⟩

end Nums

structure CmpCert (B : Blocks Φ) (S : Set Name) (op : Tree) (zz zs sz : Bool) : Prop where
  closed : op.atoms = ∅
  zz : Cv B S [] (app₂ op Tree.zero Tree.zero) (bl zz)
  zs : Cv B S [nat] (app₂ op Tree.zero (succ x)) (bl zs)
  sz : Cv B S [nat] (app₂ op (succ x) Tree.zero) (bl sz)
  ss : Cv B S [nat, nat] (app₂ op (succ x) (succ y)) (app₂ op x y)

theorem CmpCert.value {op : Tree} {zz zs sz : Bool} (h : CmpCert B S op zz zs sz) (hc : Nums B S)
    {f : Nat → Nat → Bool} (h0 : f 0 0 = zz) (h1 : ∀ n, f 0 (n + 1) = zs) (h2 : ∀ n, f (n + 1) 0 = sz)
    (h3 : ∀ m n, f (m + 1) (n + 1) = f m n) : Bool₂ B S op f := by
  have z0 := hc.zero_num
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => rw [h0]; exact (h.zz.symm.rw (.app (.app (.refl _) (.of z0)) (.of z0))).symm
    | succ n =>
      have e : Cv B S [] (app₂ op Tree.zero (succ (num n))) (bl zs) := by
        row [sub_closed h.closed] using
          h.zs.inst (Us := []) [num n] (by simpa [Tree.sub] using hc.num n)
      rw [h1]
      exact (e.symm.rw (.app (.app (.refl _) (.of z0)) (.of (hc.succ_num n)))).symm
  | succ m ih =>
    intro n
    cases n with
    | zero =>
      have e : Cv B S [] (app₂ op (succ (num m)) Tree.zero) (bl sz) := by
        row [sub_closed h.closed] using
          h.sz.inst (Us := []) [num m] (by simpa [Tree.sub] using hc.num m)
      rw [h2]
      exact (e.symm.rw (.app (.app (.refl _) (.of (hc.succ_num m))) (.of z0))).symm
    | succ n =>
      have e : Cv B S [] (app₂ op (succ (num m)) (succ (num n))) (app₂ op (num m) (num n)) := by
        row [sub_closed h.closed] using h.ss.inst (Us := []) [num m, num n]
          (by simpa [Tree.sub, at_] using ⟨hc.num m, hc.num n⟩)
      rw [h3]
      exact ((e.symm.rw (.app (.app (.refl _) (.of (hc.succ_num m))) (.of (hc.succ_num n)))).symm).trans
        (ih n)

end Soulgem
