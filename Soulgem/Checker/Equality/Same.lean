module

public import Soulgem.Checker.Equality.World1

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

namespace Tree

theorem close_apps (ρ : Nat → Tree) (d : Nat) (as : List Tree) (f : Tree) :
    (f.apps as).close ρ d = (f.close ρ d).apps (as.map (·.close ρ d)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

end Tree

namespace R

variable {m : Mem} {G : Ghost} {w : World B} {W : Named B} {N v : Nat} {t s : Tree}

theorem entry_close {ρ σ : Nat → Tree} (h1 : ∀ i, (ρ i).Closed) (h2 : ∀ i, (σ i).Closed)
    (h : ∀ i, t.reads i → Entry N w (ρ i) (σ i)) (ht : (t.close ρ 0).Below N) (hs : (t.close σ 0).Below N) :
    Entry N w (t.close ρ 0) (t.close σ 0) :=
  ⟨ht, hs, fun _ hw => same_close (fun i hi => (h i hi).later (Nat.le_refl N) hw) h1 h2 ht hs⟩

theorem getD_lt {α : Type _} {as : List α} {i : Nat} {d : α} (h : i < as.length) : as.getD i d = as[i] := by
  simp [List.getD, h]

theorem entry_apps {f g : Tree} {as bs : List Tree} (hf : Entry N w f g) (cf : f.Closed) (cg : g.Closed)
    (hl : as.length = bs.length) (ca : ∀ a ∈ as, a.Closed) (cb : ∀ a ∈ bs, a.Closed)
    (h : ∀ i (h1 : i < as.length) (h2 : i < bs.length), Entry N w as[i] bs[i])
    (ht : (f.apps as).Below N) (hs : (g.apps bs).Below N) : Entry N w (f.apps as) (g.apps bs) := by
  have eq : ∀ {f : Tree} {as : List Tree}, f.apps as =
      ((Tree.bvar 0).apps ((List.range as.length).map fun i => .bvar (i + 1))).close
        (Tree.push f fun i => as.getD i (.sort .zero)) 0 := by
    intro f as
    rw [Tree.close_apps, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [Tree.close, Tree.push, h1]
  have cl : ∀ {f : Tree} {as : List Tree}, f.Closed → (∀ a ∈ as, a.Closed) →
      ∀ i, (Tree.push f (fun i => as.getD i (.sort .zero)) i).Closed := by
    intro f as hf h i
    cases i with
    | zero => exact hf
    | succ i =>
      by_cases hi : i < as.length
      · simp only [Tree.push, getD_lt hi]; exact h _ (List.getElem_mem hi)
      · simp only [Tree.push, List.getD, List.getElem?_eq_none (Nat.not_lt.mp hi)]; exact fun _ h => h
  rw [eq] at ht ⊢; rw [eq (f := g), ← hl] at hs ⊢
  refine entry_close (cl cf ca) (cl cg cb) (fun i hi => ?_) ht hs
  cases i with
  | zero => exact hf
  | succ i =>
    have : i < as.length := by
      rcases Tree.reads_apps _ _ hi with hi | ⟨a, ha, hi⟩
      · exact absurd (show 0 = i + 1 from hi) (by omega)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have : j + 1 = i + 1 := hi
        have := List.mem_range.mp hj; omega
    simp only [Tree.push, getD_lt this, getD_lt (hl ▸ this : i < bs.length)]
    exact h i this _

theorem entry_refl (ht : t.Below N) : Entry N w t t := .of_eq ht ht (.refl t)

theorem below_apps {f : Tree} {as : List Tree} (h : (f.apps as).Below N) :
    f.Below N ∧ ∀ a ∈ as, a.Below N :=
  ⟨fun k A hk => h k A (Tree.mem_apps _ _ (.inl hk)), fun a ha k A hk => h k A (Tree.mem_apps _ _ (.inr ⟨a, ha, hk⟩))⟩

theorem Fill.entry (h1 : Fill m G W v t) : ∀ {s}, Fill m G W v s → t.Below N → s.Below N →
    Entry N W.toWorld t s := by
  induction h1 with
  | blank k1 p1 _ =>
    intro s h2 b1 b2
    cases h2 with
    | blank _ p2 _ => exact .of_proofs b1 b2 p1 p2
    | clo _ k2 => omega
    | _ => omega
  | leaf k1 k2 e1 _ =>
    intro s h2 b1 b2
    cases h2 with
    | leaf _ _ e2 _ => cases e1.symm.trans e2; exact entry_refl b1
    | clo _ k2 => omega
    | _ => omega
  | var k1 e1 _ _ _ =>
    intro s h2 b1 b2
    cases h2 with
    | var _ e2 _ _ => cases e1.symm.trans e2; exact entry_refl b1
    | clo _ k2 => omega
    | _ => omega
  | clo ρ k1 e1 e2 c1 _ ih =>
    intro s h2 b1 b2
    cases h2 with
    | clo σ _ e3 e4 c2 f2 =>
      cases e1.symm.trans e3; cases e2.symm.trans e4
      refine entry_close c1 c2 (fun i hi => ?_) b1 b2
      have hi' := (Tree.reads_instL _ _ _ i).mp hi
      exact ih i hi' (f2 i hi') (fun k A hk => b1 k A (Tree.close_sub _ 0 i (by simpa using hi) hk))
        fun k A hk => b2 k A (Tree.close_sub _ 0 i (by simpa using hi) hk)
    | _ => omega
  | capp as k1 e1 l1 f1 ih =>
    intro s h2 b1 b2
    cases h2 with
    | capp bs _ e2 l2 f2 =>
      cases e1.symm.trans e2
      refine entry_apps (entry_refl (below_apps b1).1) (fun _ h => h) (fun _ h => h) (l1.trans l2.symm) (fun a ha => ?_)
        (fun a ha => ?_) (fun i h1 h2 => ih i h1 (f2 i h2) ((below_apps b1).2 _ (List.getElem_mem h1))
          ((below_apps b2).2 _ (List.getElem_mem h2))) b1 b2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f1 i hi).closed
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f2 i hi).closed
    | clo _ k2 => omega
    | _ => omega
  | happ as k1 g1 l1 f1 ih1 ih2 =>
    intro s h2 b1 b2
    cases h2 with
    | happ bs _ g2 l2 f2 =>
      refine entry_apps (ih1 g2 (below_apps b1).1 (below_apps b2).1) g1.closed g2.closed (l1.trans l2.symm)
        (fun a ha => ?_) (fun a ha => ?_) (fun i h1 h2 => ih2 i h1 (f2 i h2) ((below_apps b1).2 _ (List.getElem_mem h1))
          ((below_apps b2).2 _ (List.getElem_mem h2))) b1 b2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f1 i hi).closed
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f2 i hi).closed
    | clo _ k2 => omega
    | _ => omega
  | @proj v S s k1 e1 g1 ih =>
    intro s h2 b1 b2
    cases h2 with
    | @proj _ _ s' _ e2 g2 =>
      cases e1.symm.trans e2
      exact entry_close (t := .proj S (rd m .vb v) (.bvar 0)) (ρ := fun _ => s) (σ := fun _ => s') (fun _ => g1.closed)
        (fun _ => g2.closed) (fun _ _ => ih g2 b1 b2) b1 b2
    | clo _ k2 => omega
    | _ => omega

theorem Fill.tyEq (h1 : Fill m G W v t) (h2 : Fill m G W v s) (s1 : W.Sat t) (s2 : W.Sat s) : W.TyEq t s := by
  intro t' s' e1 e2 ⟨l, hl⟩ ⟨l', hl'⟩
  obtain ⟨n, h3⟩ := t.atoms_bound
  obtain ⟨k, h4⟩ := s.atoms_bound
  have h := (h1.entry h2 (N := n + k) (fun j A h => Nat.lt_of_lt_of_le (h3 j A h) (Nat.le_add_right _ _))
    fun j A h => Nat.lt_of_lt_of_le (h4 j A h) (Nat.le_add_left _ _)).2.2 _ .refl s1 s2 ⟨t', _, e1, hl⟩ ⟨s', _, e2, hl'⟩
  exact TypeEq.ofDefEq (h.types e1 e2 hl hl')

end R

end Soulgem
