module

public import Soulgem.Theory.Blocks.MinorOpen

/-! The numbers a generated term reads. Below `D` binders, `bvar i` has the number `D - 1 - i`. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {P : Nat → Prop}

namespace Tree

def Num (P : Nat → Prop) (D : Nat) (t : Tree) : Prop := ∀ i, t.reads i → i < D ∧ P (D - 1 - i)

theorem put_reads {W : Nat → Tree} {t : Tree} : ∀ {d j : Nat}, (t.put W d).reads j →
    (j < d ∧ t.reads j) ∨ (d ≤ j ∧ ∃ i, t.reads (d + i) ∧ (W i).reads (j - d)) := by
  induction t with
  | atom | sort | const | lit => intro d j h; exact h.elim
  | bvar i =>
    intro d j h
    by_cases hi : i < d
    · simp only [put, ite_eq_left hi, reads] at h
      subst h; exact .inl ⟨hi, rfl⟩
    · simp only [put, ite_eq_right hi] at h
      rcases lift_reads h with h1 | ⟨h1, h2⟩
      · omega
      · exact .inr ⟨by omega, i - d, by simp only [reads]; omega, h2⟩
  | app a b h1 h2 =>
    rintro d j (h | h)
    · rcases h1 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨h.1, .inl h.2⟩
      · exact .inr ⟨h, i, .inl h3, h4⟩
    · rcases h2 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨h.1, .inr h.2⟩
      · exact .inr ⟨h, i, .inr h3, h4⟩
  | lam a b h1 h2 | pi a b h1 h2 =>
    rintro d j (h | h)
    · rcases h1 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨h.1, .inl h.2⟩
      · exact .inr ⟨h, i, .inl h3, h4⟩
    · rcases h2 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨by omega, .inr h.2⟩
      · exact .inr ⟨by omega, i, .inr (by rwa [Nat.add_right_comm] at h3), by rwa [Nat.add_sub_add_right] at h4⟩
  | letE a v b h1 h2 h5 =>
    rintro d j (h | h | h)
    · rcases h1 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨h.1, .inl h.2⟩
      · exact .inr ⟨h, i, .inl h3, h4⟩
    · rcases h2 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨h.1, .inr (.inl h.2)⟩
      · exact .inr ⟨h, i, .inr (.inl h3), h4⟩
    · rcases h5 h with h | ⟨h, i, h3, h4⟩
      · exact .inl ⟨by omega, .inr (.inr h.2)⟩
      · exact .inr ⟨by omega, i, .inr (.inr (by rwa [Nat.add_right_comm] at h3)), by rwa [Nat.add_sub_add_right] at h4⟩
  | proj S i a ih => intro d j h; exact ih h

theorem instL_reads {ps : List Name} {ls : List RawLevel} (t : Tree) (i : Nat) : (t.instL ps ls).reads i ↔ t.reads i := by
  induction t generalizing i <;> simp_all [instL, reads]

theorem Num.closed {t : Tree} (h : Num P 0 t) : t.Closed := fun i hi => absurd (h i hi).1 (by omega)

theorem Num.binder {c} (hc : IsBinder c) {D : Nat} {A b : Tree} (hA : A.Num P D) (hb : b.Num P (D + 1)) : (c A b).Num P D := by
  intro i hi
  have hi : A.reads i ∨ b.reads (i + 1) := by rcases hc with rfl | rfl <;> exact hi
  rcases hi with h | h
  · exact hA i h
  · have := hb _ h
    exact ⟨by omega, by rw [show D - 1 - i = D + 1 - 1 - (i + 1) by omega]; exact this.2⟩

theorem Num.app {D : Nat} {f a : Tree} (hf : f.Num P D) (ha : a.Num P D) : (Tree.app f a).Num P D := fun i hi => hi.elim (hf i) (ha i)

theorem Num.apps {D : Nat} {as : List Tree} : ∀ {f : Tree}, f.Num P D → (∀ a ∈ as, a.Num P D) → (f.apps as).Num P D := by
  induction as with
  | nil => exact fun h _ => h
  | cons a as ih => exact fun {f} hf ha => ih (f := .app f a) (hf.app (ha a (by simp))) fun x hx => ha x (by simp [hx])

theorem Num.foldr {c} (hc : IsBinder c) {ds : List Tree} : ∀ {D : Nat} {r : Tree}, (∀ (i : Nat) (h : i < ds.length), ds[i].Num P (D + i)) →
    r.Num P (D + ds.length) → (ds.foldr c r).Num P D := by
  induction ds with
  | nil => exact fun _ h => h
  | cons A ds ih =>
    intro D r h hr
    refine .binder hc (h 0 (by simp)) (ih (fun i hi => ?_) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hr))
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem Num.unfoldr {ds : List Tree} : ∀ {D : Nat} {r : Tree}, (∀ n, D ≤ n → P n) → (ds.foldr Tree.pi r).Num P D →
    (∀ (i : Nat) (h : i < ds.length), ds[i].Num P (D + i)) ∧ r.Num P (D + ds.length) := by
  induction ds with
  | nil => exact fun _ h => ⟨fun i h => absurd h (by simp), h⟩
  | cons A ds ih =>
    intro D r hP h
    have hb : (ds.foldr Tree.pi r).Num P (D + 1) := by
      rintro (_ | i) hi
      · exact ⟨by omega, hP _ (by omega)⟩
      · have := h i (.inr hi)
        exact ⟨by omega, by rw [show D + 1 - 1 - (i + 1) = D - 1 - i by omega]; exact this.2⟩
    have h1 := ih (fun n hn => hP n (by omega)) hb
    refine ⟨fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h1.2⟩
    cases i with
    | zero => exact fun i hi => h i (.inl hi)
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using h1.1 i (by simpa using hi)

theorem Num.atEnd {c} (hc : IsBinder c) {k D : Nat} {t f r : Tree} (h : t.cut k = some (f, r)) (hP : ∀ n, D ≤ n → P n) (ht : t.Num P D)
    {g : Tree → Tree} (hg : r.Num P (D + k) → (g r).Num P (D + k)) : (t.atEnd c k g).Num P D := by
  obtain ⟨ds, rfl, rfl, h2⟩ := cut_foldr h
  have h3 := Num.unfoldr hP ht
  rw [h2]
  exact .foldr hc h3.1 (hg h3.2)

theorem Num.put {W : Nat → Tree} {D e : Nat} {t : Tree} {R : Nat → Prop} (hP : ∀ n, D ≤ n → P n) (ht : ∀ i, t.reads i → i < e ∨ R (i - e))
    (hW : ∀ i, R i → (W i).Num P D) : (t.put W e).Num P (D + e) := by
  intro j hj
  rcases put_reads hj with ⟨h1, -⟩ | ⟨h1, i, h2, h3⟩
  · exact ⟨by omega, hP _ (by omega)⟩
  · have h4 : R i := by
      rcases ht _ h2 with h | h
      · omega
      · rwa [Nat.add_sub_cancel_left] at h
    have := hW i h4 _ h3
    exact ⟨by omega, by rw [show D + e - 1 - j = D - 1 - (j - e) by omega]; exact this.2⟩

theorem Num.varsAt {D a k : Nat} (h : a + k ≤ D) (hP : ∀ i < k, P (a + i)) : ∀ t ∈ varsAt D a k, t.Num P D := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have hi := List.mem_range.mp hi
  rintro j rfl
  exact ⟨by omega, by rw [show D - 1 - (D - 1 - (a + i)) = a + i by omega]; exact hP i hi⟩

theorem Num.lift {D s : Nat} {t : Tree} (h : t.Num P D) : (t.lift s 0).Num P (D + s) := by
  intro j hj
  rcases lift_reads hj with h1 | ⟨h1, h2⟩
  · omega
  · have := h _ h2
    exact ⟨by omega, by rw [show D + s - 1 - j = D - 1 - (j - s) by omega]; exact this.2⟩

theorem Num.argsAt {D i : Nat} {ts : List Tree} (h : ∀ t ∈ ts, t.Num P D) (hi : i < ts.length) : (argsAt ts i).Num P D := by
  unfold Soulgem.argsAt
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  exact h _ (List.mem_reverse.mp (List.getElem_mem _))

theorem Num.opn {D : Nat} {t : Tree} (h : t.Num P D) (ht : t.atoms = ∅) {y} (hy : y ∈ (t.opn (nv 0 D)).atoms) : y.1 < D ∧ P y.1 := by
  rcases close_atoms _ _ hy with h1 | ⟨i, h1, h2⟩
  · rw [ht] at h1; exact h1.elim
  · have h3 := h i (by simpa using h1)
    have h4 : ∀ {D i : Nat}, i < D → (nv 0 D)[i]? = some (D - 1 - i, .sort .zero) := by
      intro D
      induction D with
      | zero => intro i h; omega
      | succ D ih =>
        rintro (_ | i) h
        · simp [nv]
        · rw [nv, List.getElem?_cons_succ, ih (by omega)]; congr 2; omega
    rw [atomAt, h4 h3.1] at h2
    rcases h2 with rfl | h2
    · exact ⟨by simp; omega, h3.2⟩
    · exact h2.elim

end Tree

end Soulgem
