import Soulgem.Compiler.Isa
import Soulgem.Checker.Evaluate.R

/-! List functions and equality by recursors alone: Lean's kernel evaluates them faster. -/

universe u v
section
variable {α : Type u} {β : Type v}

def List.anyKC (l : List α) (p : α → Bool) : Bool := List.any l p
def List.allKC (l : List α) (p : α → Bool) : Bool := List.all l p
def List.filterKC (p : α → Bool) (l : List α) : List α := List.filter p l
def List.filterMapKC (f : α → Option β) (l : List α) : List β := List.filterMap f l
def List.mapKC (f : α → β) (l : List α) : List β := List.map f l
def List.appKC (l r : List α) : List α := List.append l r
def List.findKC (f : α → Option β) (l : List α) : Option β := List.findSome? f l

@[implemented_by List.anyKC] def List.anyK (l : List α) (p : α → Bool) : Bool := l.rec false fun a _ r => (p a).rec r true
@[implemented_by List.allKC] def List.allK (l : List α) (p : α → Bool) : Bool := l.rec true fun a _ r => (p a).rec false r
@[implemented_by List.filterKC] def List.filterK (p : α → Bool) (l : List α) : List α := l.rec [] fun a _ r => (p a).rec r (a :: r)
@[implemented_by List.filterMapKC] def List.filterMapK (f : α → Option β) (l : List α) : List β := l.rec [] fun a _ r => (f a).rec r (· :: r)
@[implemented_by List.mapKC] def List.mapK (f : α → β) (l : List α) : List β := l.rec [] fun a _ r => f a :: r
@[implemented_by List.appKC] def List.appK (l r : List α) : List α := l.rec r fun a _ r => a :: r
@[implemented_by List.findKC] def List.findK (f : α → Option β) (l : List α) : Option β := l.rec none fun a _ r => (f a).rec r some

theorem List.anyK_eq (l : List α) (p : α → Bool) : l.anyK p = l.any p := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.any_cons, ← h]; show Bool.rec (motive := fun _ => Bool) (l.anyK p) true (p a) = _; cases p a <;> rfl
theorem List.allK_eq (l : List α) (p : α → Bool) : l.allK p = l.all p := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.all_cons, ← h]; show Bool.rec (motive := fun _ => Bool) false (l.allK p) (p a) = _; cases p a <;> rfl
theorem List.filterK_eq (p : α → Bool) (l : List α) : l.filterK p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.filter_cons, ← h]; show Bool.rec (motive := fun _ => List α) (l.filterK p) (a :: l.filterK p) (p a) = _; cases p a <;> rfl
theorem List.filterMapK_eq (f : α → Option β) (l : List α) : l.filterMapK f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.filterMap_cons, ← h]; show Option.rec (motive := fun _ => List β) (l.filterMapK f) (· :: l.filterMapK f) (f a) = _; cases f a <;> rfl
theorem List.mapK_eq (f : α → β) (l : List α) : l.mapK f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.map_cons, ← h]; rfl
theorem List.appK_eq (l r : List α) : l.appK r = l ++ r := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.cons_append, ← h]; rfl
theorem List.findK_eq (f : α → Option β) (l : List α) : l.findK f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.findSome?_cons, ← h]; show Option.rec (motive := fun _ => Option β) (l.findK f) some (f a) = _; cases f a <;> rfl

theorem List.anyK_eq_true {l : List α} {p : α → Bool} : l.anyK p = true ↔ ∃ x, x ∈ l ∧ p x = true := by rw [anyK_eq]; exact any_eq_true
theorem List.allK_eq_true {l : List α} {p : α → Bool} : l.allK p = true ↔ ∀ x, x ∈ l → p x = true := by rw [allK_eq]; exact all_eq_true
theorem List.mem_filterK {l : List α} {p : α → Bool} {a : α} : a ∈ l.filterK p ↔ a ∈ l ∧ p a = true := by rw [filterK_eq]; exact mem_filter
theorem List.mem_filterMapK {l : List α} {f : α → Option β} {b : β} : b ∈ l.filterMapK f ↔ ∃ a, a ∈ l ∧ f a = some b := by
  rw [filterMapK_eq]; exact mem_filterMap
theorem List.exists_of_findK {l : List α} {f : α → Option β} {b : β} (h : l.findK f = some b) : ∃ a, a ∈ l ∧ f a = some b := by
  rw [findK_eq] at h; exact exists_of_findSome?_eq_some h
theorem List.mem_mapK {l : List α} {f : α → β} {b : β} : b ∈ l.mapK f ↔ ∃ a, a ∈ l ∧ f a = b := by rw [mapK_eq]; exact mem_map
theorem List.mem_appK {l r : List α} {a : α} : a ∈ l.appK r ↔ a ∈ l ∨ a ∈ r := by rw [appK_eq]; exact mem_append
end

namespace Soulgem.C
open R (Exp)

def decBy {α : Type} (f : α → α → Bool) (h : ∀ a b, f a b = true ↔ a = b) (a b : α) : Decidable (a = b) :=
  Bool.casesOn (motive := fun x => f a b = x → Decidable (a = b)) (f a b) (fun e => .isFalse fun e' => Bool.false_ne_true (e.symm.trans ((h a b).mpr e')))
    (fun e => .isTrue ((h a b).mp e)) rfl

def view (e : Exp) : Nat × Nat × Exp × Exp :=
  let z := R.Exp.lit 0
  R.Exp.casesOn e (fun n => (0, n, z, z)) (fun n => (1, n, z, z)) (fun c a => (2, c.ctorIdx, a, z)) (fun a b => (3, 0, a, b)) (fun a b => (4, 0, a, b))
    (fun k a => (5, k, a, z)) (fun k a => (6, k, a, z)) (fun k a => (7, k, a, z)) (fun a => (8, 0, a, z)) (fun a => (9, 0, a, z))
    (fun a b => (10, 0, a, b)) (fun a b => (11, 0, a, b)) (fun a b => (12, 0, a, b)) (fun a b => (13, 0, a, b)) (fun a b => (14, 0, a, b))
    (fun a b => (15, 0, a, b)) (fun a => (16, 0, a, z)) (fun k a => (17, k, a, z))

def eq0 (t n : Nat) (b : Exp) : Bool := Nat.beq t (view b).1 && Nat.beq n (view b).2.1
def eq1 (t n : Nat) (f : Exp → Bool) (b : Exp) : Bool := eq0 t n b && f (view b).2.2.1
def eq2 (t : Nat) (f g : Exp → Bool) (b : Exp) : Bool := eq1 t 0 f b && g (view b).2.2.2

deriving instance BEq for Exp
def eqB (a b : Exp) : Bool := a == b

@[implemented_by eqB] def eqE (a : Exp) : Exp → Bool :=
  R.Exp.rec (motive := fun _ => Exp → Bool) (eq0 0) (eq0 1) (fun c _ => eq1 2 c.ctorIdx) (fun _ _ => eq2 3) (fun _ _ => eq2 4)
    (fun k _ => eq1 5 k) (fun k _ => eq1 6 k) (fun k _ => eq1 7 k) (fun _ => eq1 8 0) (fun _ => eq1 9 0)
    (fun _ _ => eq2 10) (fun _ _ => eq2 11) (fun _ _ => eq2 12) (fun _ _ => eq2 13) (fun _ _ => eq2 14)
    (fun _ _ => eq2 15) (fun _ => eq1 16 0) (fun k _ => eq1 17 k) a

theorem idx_inj {a b : R.Col} (h : a.ctorIdx = b.ctorIdx) : a = b := by cases a <;> cases b <;> first | rfl | cases h

theorem eq0_t {t n : Nat} {b : Exp} (h : eq0 t n b = true) : n = (view b).2.1 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2
theorem eq1_t {t n : Nat} {f : Exp → Bool} {b : Exp} (h : eq1 t n f b = true) : n = (view b).2.1 ∧ f (view b).2.2.1 = true :=
  ⟨eq0_t (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
theorem eq2_t {t : Nat} {f g : Exp → Bool} {b : Exp} (h : eq2 t f g b = true) : f (view b).2.2.1 = true ∧ g (view b).2.2.2 = true :=
  ⟨(eq1_t (Bool.and_eq_true_iff.mp h).1).2, (Bool.and_eq_true_iff.mp h).2⟩

theorem eqE_eq (a b : Exp) : eqE a b = true ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | lit n | var n => cases b <;> first | exact absurd h Bool.false_ne_true | (cases eq0_t h; rfl)
    | load c a ih => cases b <;> first | exact absurd h Bool.false_ne_true | (obtain ⟨h1, h2⟩ := eq1_t h; cases idx_inj h1; cases ih _ h2; rfl)
    | shl k a ih | shr k a ih | low k a ih | text k a ih =>
      cases b <;> first | exact absurd h Bool.false_ne_true | (obtain ⟨h1, h2⟩ := eq1_t h; cases h1; cases ih _ h2; rfl)
    | ctz a ih | drop a ih | pop a ih => cases b <;> first | exact absurd h Bool.false_ne_true | (cases ih _ (eq1_t h).2; rfl)
    | add a b i j | sub a b i j | xor a b i j | mul a b i j | shrv a b i j | shlv a b i j | and a b i j | or a b i j =>
      cases b <;> first | exact absurd h Bool.false_ne_true | (obtain ⟨h1, h2⟩ := eq2_t h; cases i _ h1; cases j _ h2; rfl)
  · rintro rfl
    have B (n : Nat) : Nat.beq n n = true := Nat.beq_refl n
    induction a with
    | lit | var => simp [eqE, eq0, view]
    | load _ _ i | shl _ _ i | shr _ _ i | low _ _ i | text _ _ i =>
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨B _, B _⟩, i⟩
    | ctz _ i | drop _ i | pop _ i => exact Bool.and_eq_true_iff.mpr ⟨rfl, i⟩
    | add _ _ i j | sub _ _ i j | xor _ _ i j | mul _ _ i j | shrv _ _ i j | shlv _ _ i j | and _ _ i j | or _ _ i j =>
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨B _, B _⟩, i⟩, j⟩

def same (v v' : Nat) (e e' : Exp) : Bool := Nat.beq v v' && eqE e e'
theorem of_same {v v' : Nat} {e e' : Exp} (h : same v v' e e' = true) : v = v' ∧ e = e' :=
  have ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  ⟨Nat.eq_of_beq_eq_true a, (eqE_eq _ _).mp b⟩

def onlyIf {α : Type} (b : Bool) (x : α) : Option α := Bool.casesOn b none (some x)
theorem of_onlyIf {α : Type} {b : Bool} {x y : α} (h : onlyIf b x = some y) : b = true ∧ x = y := by cases b <;> cases h <;> exact ⟨rfl, rfl⟩

def _root_.Soulgem.R.Exp.overC (v : Nat → Bool) (c : R.Col → Bool) : Exp → Bool
  | .lit _ => true
  | .var x => v x
  | .load d a => c d && a.overC v c
  | .text _ a => c .tx && a.overC v c
  | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a => a.overC v c
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => a.overC v c && b.overC v c

@[implemented_by R.Exp.overC] def _root_.Soulgem.R.Exp.over (v : Nat → Bool) (c : R.Col → Bool) (e : Exp) : Bool :=
  R.Exp.rec (motive := fun _ => Bool) (fun _ => true) v (fun d _ r => c d && r) (fun _ _ r s => r && s) (fun _ _ r s => r && s)
    (fun _ _ r => r) (fun _ _ r => r) (fun _ _ r => r) (fun _ r => r) (fun _ r => r)
    (fun _ _ r s => r && s) (fun _ _ r s => r && s) (fun _ _ r s => r && s) (fun _ _ r s => r && s) (fun _ _ r s => r && s)
    (fun _ _ r s => r && s) (fun _ r => r) (fun _ _ r => c .tx && r) e

instance : DecidableEq Exp := decBy eqE eqE_eq

def eqC : R.Cnd → R.Cnd → Bool
  | .eq a b, .eq c d | .lt a b, .lt c d => eqE a c && eqE b d
  | .and a b, .and c d | .or a b, .or c d => eqC a c && eqC b d
  | .not a, .not b => eqC a b
  | _, _ => false

theorem eqC_eq : ∀ {a b : R.Cnd}, eqC a b = true → a = b := by
  intro a
  induction a with
  | eq a b | lt a b =>
    intro b h; cases b <;> first | cases h | (obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h; rw [(eqE_eq _ _).mp h1, (eqE_eq _ _).mp h2])
  | and a b i j | or a b i j =>
    intro b h; cases b <;> first | cases h | (obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h; rw [i h1, j h2])
  | not a i => intro b h; cases b <;> first | cases h | rw [i h]

end Soulgem.C
