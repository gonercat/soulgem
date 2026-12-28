module

public import Soulgem.Theory.Blocks.Conds

/-! Stored types of a group, opened: their indices and fields, and the result of a constructor. The motives. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel}

namespace Tree

theorem cut_instL {k : Nat} : ∀ {t f r : Tree}, t.cut k = some (f, r) → (t.instL ps ls).cut k = some (f.instL ps ls, r.instL ps ls) := by
  induction k with
  | zero => intro t f r h; cases h; rfl
  | succ k ih =>
    intro t f r h
    cases t with
    | pi A b =>
      simp only [cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      simp only [instL, cut, ih (f := x.1) (r := x.2) h1, Option.map_some]
    | _ => cases h

theorem cut_put (W : Nat → Tree) {k : Nat} : ∀ {t f r : Tree} {d : Nat}, t.cut k = some (f, r) → (t.put W d).cut k = some (f.put W d, r.put W (d + k)) := by
  induction k with
  | zero => intro t f r d h; cases h; rfl
  | succ k ih =>
    intro t f r d h
    cases t with
    | pi A b =>
      simp only [cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      simp only [put, cut, ih (f := x.1) (r := x.2) h1, Option.map_some]
      rw [Nat.add_right_comm, Nat.add_assoc]
    | _ => cases h

theorem instL_applied (as : List Tree) : ∀ f : Tree, (f.apps as).instL ps ls = (f.instL ps ls).apps (as.map (·.instL ps ls)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem put_apps (W : Nat → Tree) (d : Nat) (as : List Tree) : ∀ f : Tree, (f.apps as).put W d = (f.put W d).apps (as.map (·.put W d)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

theorem argR_apps (f : Tree) (as : List Tree) : ∀ {j : Nat} {a}, as.reverse[j]? = some a → (f.apps as).argR j = a := by
  induction as using List.reverseRecOn with
  | nil => intro j a h; simp at h
  | append_singleton as x ih =>
    intro j a h
    rw [apps, List.foldl_append]
    cases j with
    | zero => simpa [argR] using h
    | succ j => exact ih (by simpa using h)

theorem lastArgs_apps (f : Tree) (xs as : List Tree) : (f.apps (xs ++ as)).lastArgs as.length = as := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < as.length
  · simp only [lastArgs, List.getElem?_map, List.getElem?_range h, Option.map_some]
    rw [argR_apps (a := as[i])]
    · exact (List.getElem?_eq_getElem h).symm
    · rw [List.reverse_append, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega),
        show as.length - 1 - (as.length - 1 - i) = i by omega]
      exact List.getElem?_eq_getElem h
  · rw [List.getElem?_eq_none (by simp [lastArgs]; omega), List.getElem?_eq_none (by omega)]

end Tree

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem groupAt_block {D : Nat} (g : Nat) : (S.groupAt Φ b ls D g).block = S.record Φ b g := by
  cases g with
  | zero => rfl
  | succ g => rw [groupAt, record]; cases S.insts[g]? <;> rfl

end DSkel

end Soulgem
