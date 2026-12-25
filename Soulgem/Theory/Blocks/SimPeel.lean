module

public import Soulgem.Theory.Blocks.Sim
public import Soulgem.Theory.Blocks.RuleTerm

/-! Terms up to annotations have the same binders and the same spines. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop}

theorem Spelt.atoms {t u : Tree} (h : Spelt t u) : u.atoms = t.atoms := by
  induction h with
  | refl | sort | const => rfl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.atoms, h1, h2]
  | proj _ ih => exact ih
  | letE _ _ _ h1 h2 h3 => simp only [Tree.atoms, h1, h2, h3]

theorem Spelt.instAt (a : Tree) {t u : Tree} (h : Spelt t u) : ∀ k, Spelt (Tree.instAt a k t) (Tree.instAt a k u) := by
  induction h with
  | refl => exact fun _ => .refl _
  | app _ _ h1 h2 => exact fun k => .app (h1 k) (h2 k)
  | lam _ _ h1 h2 => exact fun k => .lam (h1 k) (h2 _)
  | pi _ _ h1 h2 => exact fun k => .pi (h1 k) (h2 _)
  | sort h => exact fun _ => .sort h
  | const h => exact fun _ => .const h
  | proj _ ih => exact fun k => .proj (ih k)
  | letE _ _ _ h1 h2 h3 => exact fun k => .letE (h1 k) (h2 k) (h3 _)

theorem Sim.atoms {t u : Tree} (h : Sim A t u) : u.atoms ⊆ t.atoms := by
  induction h with
  | refl => exact subset_rfl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact Set.union_subset_union h1 h2
  | sort | const => exact subset_rfl
  | proj _ ih => exact ih
  | letE _ hv _ h1 h2 => exact Set.union_subset_union (Set.union_subset_union h1 (hv.atoms ▸ subset_rfl)) h2
  | ann1 _ _ ih => exact fun x hx => .inr (ih hx)
  | ann2 _ _ ih => exact fun x hx => .inl (.inr (ih hx))

theorem Sim.instAt (a : Tree) {t u : Tree} (h : Sim A t u) : ∀ k, Sim A (Tree.instAt a k t) (Tree.instAt a k u) := by
  induction h with
  | refl => exact fun _ => .refl _
  | app _ _ h1 h2 => exact fun k => .app (h1 k) (h2 k)
  | lam _ _ h1 h2 => exact fun k => .lam (h1 k) (h2 _)
  | pi _ _ h1 h2 => exact fun k => .pi (h1 k) (h2 _)
  | sort h => exact fun _ => .sort h
  | const h => exact fun _ => .const h
  | proj _ ih => exact fun k => .proj (ih k)
  | letE _ hv _ h1 h2 => exact fun k => .letE (h1 k) (hv.instAt a k) (h2 _)
  | ann1 h _ ih => exact fun k => .ann1 h (ih k)
  | ann2 h _ ih => exact fun k => .ann2 h (ih k)

theorem Sim.pi_inv {a b u : Tree} (h : Sim A (.pi a b) u) : ∃ a' b', u = .pi a' b' ∧ Sim A a a' ∧ Sim A b b' := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | pi h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem Sim.peel {t t' u : Tree} {xs ds} (h : Peel .pi t xs ds t') (hs : Sim A t u) : ∃ ds' u', Peel .pi u xs ds' u' ∧ Sim A t' u' := by
  induction h with
  | nil => exact ⟨_, u, .nil, hs⟩
  | cons x _ hx ih =>
    obtain ⟨ds', u', h1, h2⟩ := ih
    obtain ⟨a', b', rfl, _, h3⟩ := h2.pi_inv
    exact ⟨_, _, h1.cons x fun h => hx (h3.atoms h), h3.instAt _ 0⟩

def Tree.headName : Tree → Option Name
  | const c _ => some c
  | app f _ => f.headName
  | _ => none

theorem Tree.headName_apps (f : Tree) (as : List Tree) : (f.apps as).headName = f.headName := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem Sim.apps_inv {J : Name} (hJ : ∀ k, ¬ A J k) {lj : List RawLevel} {as : List Tree} : ∀ {u : Tree},
    Sim A ((Tree.const J lj).apps as) u → ∃ lj' as', u = (Tree.const J lj').apps as' ∧
      (∀ {ℓ : Nat} (lv : Name → Level ℓ), lj.map (·.eval lv) = lj'.map (·.eval lv)) ∧ List.Forall₂ (Sim A) as as' := by
  induction as using List.reverseRecOn with
  | nil =>
    intro u h
    cases h with
    | refl => exact ⟨lj, [], rfl, fun _ => rfl, .nil⟩
    | const h => exact ⟨_, [], rfl, h, .nil⟩
  | append_singleton as a ih =>
    intro u h
    rw [Tree.apps_concat] at h
    have hn := Tree.headName_apps (.const J lj) as
    change Sim A (.app ((Tree.const J lj).apps as) a) u at h
    generalize hf : (Tree.const J lj).apps as = f at h hn ih
    cases h with
    | refl => exact ⟨lj, as ++ [a], by rw [Tree.apps_concat, hf]; rfl, fun _ => rfl, List.forall₂_same.mpr fun _ _ => .refl _⟩
    | app h1 h2 =>
      obtain ⟨lj', as', rfl, h3, h4⟩ := ih h1
      exact ⟨lj', as' ++ [_], by rw [Tree.apps_concat]; rfl, h3, List.Forall₂.append h4 (.cons h2 .nil)⟩
    | ann1 h1 => cases hn; exact (hJ _ h1).elim
    | ann2 h1 => cases hn; exact (hJ _ h1).elim

theorem Sim.atomsOf_inv {xs : List (Nat × Tree)} {as : List Tree} (h : List.Forall₂ (Sim A) (atomsOf xs) as) : as = atomsOf xs := by
  have h1 : ∀ t ∈ atomsOf xs, ∃ k T, t = .atom k T := by
    intro t ht
    simp only [atomsOf, List.mem_reverse, List.mem_map] at ht
    obtain ⟨x, _, rfl⟩ := ht
    exact ⟨_, _, rfl⟩
  generalize atomsOf xs = bs at h h1
  induction h with
  | nil => rfl
  | cons h2 _ ih =>
    obtain ⟨k, T, rfl⟩ := h1 _ (.head _)
    cases h2
    rw [ih fun t ht => h1 t (.tail _ ht)]

end Soulgem
