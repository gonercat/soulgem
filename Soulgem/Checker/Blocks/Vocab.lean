module

public import Soulgem.Checker.Blocks.BlockTerm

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

def SortIn (B : Blocks Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g : Tree) (l : RawLevel) : Prop :=
  Typed B (g.within ps ls (binders ps ls ([]) Γ)) (.sort (l.subst ps ls))

def EqIn (B : Blocks Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g h : Tree) : Prop :=
  EqF B (g.within ps ls (binders ps ls ([]) Γ)) (h.within ps ls (binders ps ls ([]) Γ))

def TypedIn (B : Blocks Φ) (ps : List Name) (ls : List RawLevel) (Γ : List Tree) (g : Tree) : Prop :=
  ∀ w : World B, w.Sat (g.within ps ls (binders ps ls ([]) Γ)) → w.IsTyped (g.within ps ls (binders ps ls ([]) Γ))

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
