module

public import Soulgem.Theory.Blocks.GenTerms

@[expose] public section

namespace Soulgem

theorem flatMap_at {α β : Type _} {f : α → List β} : ∀ {L : List α} {o : Nat → Nat},
    (∀ (p : Nat) x, L[p]? = some x → o (p + 1) = o p + (f x).length) →
      (∀ (p : Nat) x, L[p]? = some x → ∃ k, o p = o 0 + k ∧ ∀ c < (f x).length, (L.flatMap f)[k + c]? = (f x)[c]?) ∧
        o L.length = o 0 + (L.flatMap f).length := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨fun p x h => by simp at h, by simp⟩
  | cons a L ih =>
    intro o h
    have h1 := h 0 a rfl
    obtain ⟨h2, h3⟩ := ih (o := fun p => o (p + 1)) fun p x hp => h (p + 1) x hp
    simp only [Nat.zero_add] at h1 h2 h3
    refine ⟨fun p x hp => ?_, by simp only [List.length_cons, h3, h1, List.flatMap_cons, List.length_append]; omega⟩
    cases p with
    | zero =>
      cases (Option.some.inj hp)
      exact ⟨0, rfl, fun c hc => by rw [Nat.zero_add, List.flatMap_cons, List.getElem?_append_left hc]⟩
    | succ p =>
      obtain ⟨k, h4, h5⟩ := h2 p x hp
      refine ⟨(f a).length + k, by omega, fun c hc => ?_⟩
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), show (f a).length + k + c - (f a).length = k + c by omega]
      exact h5 c hc

theorem nodup_idx {α : Type _} [BEq α] [LawfulBEq α] {L : List α} (h : L.Nodup) {i : Nat} {x : α} (hx : L[i]? = some x) : L.idxOf x = i := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact h.idxOf_getElem i h1

theorem nodup_pairs {α : Type _} {n : α → Nat} {L : List α} (h : L.Nodup) : (L.flatMap fun a => (List.range (n a)).map (a, ·)).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun x y hn e => hn (Prod.mk.inj e).2) List.nodup_range, ih h2, ?_⟩
    rintro x hx y hy rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a', h3, h4⟩ := List.mem_flatMap.mp hy
    obtain ⟨j, -, h5⟩ := List.mem_map.mp h4
    cases h5
    exact h1 h3

namespace DSkel

variable {S : DSkel} {Φ : Table} {b : RawBlock}

structure Counts (S : DSkel) (Φ : Table) (b : RawBlock) (nt : Nat → Nat) (nc : Nat → Nat → Nat) (off mo : Nat → Nat) : Prop where
  types : ∀ g ≤ S.insts.length, (S.record Φ b g).types.length = nt g
  ctors : ∀ g ≤ S.insts.length, ∀ s < nt g, (S.ctorsAt Φ b (g, s)).length = nc g s
  zero : off 0 = 0 ∧ mo 0 = 0
  offs : ∀ g ≤ S.insts.length, off (g + 1) = off g + nt g
  mos : ∀ g ≤ S.insts.length, ∀ s < nt g, mo (off g + s + 1) = mo (off g + s) + nc g s

theorem classes_nodup : (S.classes Φ b).Nodup := nodup_pairs List.nodup_range
theorem minors_nodup : (S.minors Φ b).Nodup := nodup_pairs classes_nodup

theorem mem_classes {g s : Nat} : (g, s) ∈ S.classes Φ b ↔ g ≤ S.insts.length ∧ s < (S.record Φ b g).types.length := by
  simp only [classes, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _, h2, h3, h4⟩ => by subst h3 h4; exact ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨g, by omega, s, h2, rfl, rfl⟩⟩

namespace Counts

variable {nt : Nat → Nat} {nc : Nat → Nat → Nat} {off mo : Nat → Nat} (h : S.Counts Φ b nt nc off mo)
include h

theorem mem {g s : Nat} : (g, s) ∈ S.classes Φ b ↔ g ≤ S.insts.length ∧ s < nt g := by
  rw [mem_classes]
  exact and_congr_right fun h1 => by rw [h.types g h1]

theorem sums : (∀ (p : Nat) x, (List.range (S.insts.length + 1))[p]? = some x → ∃ k, off p = off 0 + k ∧
    ∀ c < ((List.range (S.record Φ b x).types.length).map (x, ·)).length,
      (S.classes Φ b)[k + c]? = ((List.range (S.record Φ b x).types.length).map (x, ·))[c]?) ∧
    off (List.range (S.insts.length + 1)).length = off 0 + (S.classes Φ b).length := flatMap_at fun p x hp => by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  simp only [List.getElem_range, List.length_map, List.length_range] at h1 ⊢
  rw [h.types p (by omega)]; exact h.offs p (by omega)

theorem class_at {g s : Nat} (hg : g ≤ S.insts.length) (hs : s < nt g) : (S.classes Φ b)[off g + s]? = some (g, s) := by
  obtain ⟨k, h1, h2⟩ := h.sums.1 g g (List.getElem?_range (by omega))
  rw [h.types g hg] at h2
  rw [h1, h.zero.1, Nat.zero_add, h2 s (by simpa using hs)]
  simp [hs]

theorem class_idx {g s : Nat} (hg : g ≤ S.insts.length) (hs : s < nt g) : (S.classes Φ b).idxOf (g, s) = off g + s :=
  nodup_idx classes_nodup (h.class_at hg hs)

theorem classes_length : (S.classes Φ b).length = off (S.insts.length + 1) := by
  have := h.sums.2
  rw [List.length_range, h.zero.1] at this
  omega

theorem msums : (∀ (p : Nat) k, (S.classes Φ b)[p]? = some k → ∃ j, mo p = mo 0 + j ∧
    ∀ c < ((List.range (S.ctorsAt Φ b k).length).map (k, ·)).length,
      (S.minors Φ b)[j + c]? = ((List.range (S.ctorsAt Φ b k).length).map (k, ·))[c]?) ∧
    mo (S.classes Φ b).length = mo 0 + (S.minors Φ b).length := flatMap_at fun p x hp => by
  obtain ⟨g, s⟩ := x
  obtain ⟨h1, h2⟩ := h.mem.mp (List.mem_of_getElem? hp)
  obtain rfl : p = off g + s := (nodup_idx classes_nodup hp).symm.trans (h.class_idx h1 h2)
  rw [List.length_map, List.length_range, h.ctors g h1 s h2]
  exact h.mos g h1 s h2

theorem minor_at {g s c : Nat} (hg : g ≤ S.insts.length) (hs : s < nt g) (hc : c < nc g s) :
    (S.minors Φ b)[mo (off g + s) + c]? = some ((g, s), c) := by
  obtain ⟨j, h1, h2⟩ := h.msums.1 _ _ (h.class_at hg hs)
  rw [h.ctors g hg s hs] at h2
  rw [h1, h.zero.2, Nat.zero_add, h2 c (by simpa using hc)]
  simp [hc]

theorem minor_idx {g s c : Nat} (hg : g ≤ S.insts.length) (hs : s < nt g) (hc : c < nc g s) :
    (S.minors Φ b).idxOf ((g, s), c) = mo (off g + s) + c := nodup_idx minors_nodup (h.minor_at hg hs hc)

theorem minors_length : (S.minors Φ b).length = mo (off (S.insts.length + 1)) := by
  have := h.msums.2
  rw [h.zero.2, h.classes_length] at this
  omega

end Counts

end DSkel

end Soulgem
