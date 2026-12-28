module

public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Judge.Cert
public import Soulgem.Judge.Worlds

/-! Variables are numbered by their depth. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def atomAt (σ : List (Nat × Tree)) (i : Nat) : Tree := match σ[i]? with
  | some x => .atom x.1 x.2
  | none => .sort .zero

def Tree.within (ps : List Name) (ls : List RawLevel) (σ : List (Nat × Tree)) (t : Tree) : Tree :=
  (t.instL ps ls).close (atomAt σ) 0

def binders (ps : List Name) (ls : List RawLevel) : List (Nat × Tree) → List Tree → List (Nat × Tree)
  | σ, [] => σ
  | σ, A :: As => binders ps ls ((σ.length, A.within ps ls σ) :: σ) As

def SortIn (Y : Worlds Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g : Tree) (l : RawLevel) : Prop :=
  (g.levelsIn ps = true ∧ l.levelsIn ps = true) ∧ ∀ w : World Y.judge, Y.At w →
    w.Sat (g.within ps ls (binders ps ls ([]) Γ)) → w.HasType (g.within ps ls (binders ps ls ([]) Γ)) (.sort (l.subst ps ls))

def EqIn (Y : Worlds Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g h : Tree) : Prop :=
  ∀ w : World Y.judge, Y.At w → w.Good (g.within ps ls (binders ps ls ([]) Γ)) → w.Good (h.within ps ls (binders ps ls ([]) Γ)) →
    w.DefEq (g.within ps ls (binders ps ls ([]) Γ)) (h.within ps ls (binders ps ls ([]) Γ))

def TypedIn (Y : Worlds Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g : Tree) : Prop :=
  g.levelsIn ps = true ∧ ∀ w : World Y.judge, Y.At w → w.Sat (g.within ps ls (binders ps ls ([]) Γ)) → w.IsTyped (g.within ps ls (binders ps ls ([]) Γ))

/-- Judgements on terms with level names, levels put for these names, below binders, outermost first. -/
structure Judgements (Φ : Table) where
  sort : List Name → List RawLevel → List Tree → Tree → RawLevel → Prop
  eq : List Name → List RawLevel → List Tree → Tree → Tree → Prop
  typed : List Name → List RawLevel → List Tree → Tree → Prop

abbrev Worlds.says (Y : Worlds Φ) : Judgements Φ := ⟨SortIn Y, EqIn Y, TypedIn Y⟩

def Deep (σ : List (Nat × Tree)) : Prop := ∀ (i : Nat) x, σ[i]? = some x → x.1 = σ.length - 1 - i

theorem Deep.nil : Deep ([]) := fun i x h => by simp at h

theorem Deep.cons {σ : List (Nat × Tree)} (h : Deep σ) (A : Tree) : Deep ((σ.length, A) :: σ) := by
  intro i x hx
  cases i with
  | zero => cases hx; simp
  | succ i => have := h i x (by simpa using hx); simp only [List.length_cons]; omega

theorem binders_append {ps : List Name} {ls : List RawLevel} : ∀ (Γ Δ : List Tree) (σ : List (Nat × Tree)),
    binders ps ls σ (Γ ++ Δ) = binders ps ls (binders ps ls σ Γ) Δ
  | [], _, _ => rfl
  | _ :: Γ, Δ, _ => binders_append Γ Δ _

end Soulgem
