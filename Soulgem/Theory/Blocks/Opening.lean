module

public import Soulgem.Checker.Blocks.PutTerms
public import Soulgem.Theory.Blocks.GenTerms
public import Soulgem.Theory.Blocks.RecOf

/-! Terms with bound variables opened by atoms that carry their depth as number. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def IsBinder (c : Tree → Tree → Tree) : Prop := c = .pi ∨ c = .lam

theorem Tree.cut_foldr {k : Nat} : ∀ {t f r : Tree}, t.cut k = some (f, r) →
    ∃ ds : List Tree, ds.length = k ∧ t = ds.foldr .pi r ∧ ∀ c g, t.atEnd c k g = ds.foldr c (g r) := by
  induction k with
  | zero =>
    intro t f r h
    cases h
    exact ⟨[], rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro t f r h
    cases t with
    | pi A b =>
      simp only [Tree.cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      obtain ⟨ds, h3, h4, h5⟩ := ih (f := x.1) (r := x.2) h1
      exact ⟨A :: ds, by simp [h3], by simp [← h4], fun c g => by simp [Tree.atEnd, h5]⟩
    | _ => cases h

theorem Tree.foldr_cut (ds : List Tree) (r : Tree) : (ds.foldr Tree.pi r).cut ds.length = some (ds.foldr .pi (.sort .zero), r) := by
  induction ds with
  | nil => rfl
  | cons A ds ih => simp [Tree.cut, ih]

end Soulgem
