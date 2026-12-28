module

public import Soulgem.Theory.Typing.Raw

/-! Closing a raw term over an environment. -/

@[expose] public section

namespace Soulgem.Tree

theorem consts_instL_eq (Φ : Table) (ps ls) (t : Tree) : (t.instL ps ls).consts Φ = t.consts Φ := by
  induction t <;> simp_all [instL, consts]

theorem atoms_instL_eq (ps ls) (t : Tree) : (t.instL ps ls).atoms = t.atoms := by
  induction t <;> simp_all [instL, atoms]

theorem consts_instL (Φ : Table) (ps ls) (t : Tree) (_ : t.atoms = ∅) :
    (t.instL ps ls).consts Φ = t.consts Φ := consts_instL_eq Φ ps ls t

theorem atoms_instL (ps ls) (t : Tree) (h : t.atoms = ∅) : (t.instL ps ls).atoms = ∅ :=
  (atoms_instL_eq ps ls t).trans h

theorem atoms_trans {t : Tree} {x : Nat × Tree} (h : x ∈ t.atoms) : x.2.atoms ⊆ t.atoms := by
  induction t with
  | atom k A ih =>
    rcases h with rfl | h
    · exact Set.subset_union_right
    · exact (ih h).trans Set.subset_union_right
  | bvar | sort | const | lit => cases h
  | app f a hf ha =>
    rcases h with h | h
    · exact (hf h).trans Set.subset_union_left
    · exact (ha h).trans Set.subset_union_right
  | lam A b hA hb | pi A b hA hb =>
    rcases h with h | h
    · exact (hA h).trans Set.subset_union_left
    · exact (hb h).trans Set.subset_union_right
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · exact (hA h).trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact (hv h).trans (Set.subset_union_right.trans Set.subset_union_left)
    · exact (hb h).trans Set.subset_union_right
  | proj S i e he => exact he h

theorem sizeOf_atom {t : Tree} {x : Nat × Tree} (h : x ∈ t.atoms) : sizeOf x.2 < sizeOf t := by
  induction t with
  | atom k A ih =>
    rcases h with rfl | h
    · simp; omega
    · have := ih h; simp; omega
  | bvar | sort | const | lit => cases h
  | app f a hf ha =>
    rcases h with h | h
    · have := hf h; simp; omega
    · have := ha h; simp; omega
  | lam A b hA hb | pi A b hA hb =>
    rcases h with h | h
    · have := hA h; simp; omega
    · have := hb h; simp; omega
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · have := hA h; simp; omega
    · have := hv h; simp; omega
    · have := hb h; simp; omega
  | proj S i e he => have := he h; simp; omega

theorem not_mem_own (k : Nat) (A : Tree) : (k, A) ∉ A.atoms :=
  fun h => Nat.lt_irrefl _ (sizeOf_atom (x := (k, A)) h)

theorem consts_eq_names (Φ : Table) (t : Tree) (h : t.lits = ∅) :
    t.consts Φ = {c | ∃ a ∈ t.names, Φ.home a = c} := by
  induction t with
  | bvar | sort => ext; simp [consts, names]
  | lit => simp [lits] at h
  | atom k A ih => simp_all [consts, names, lits]
  | const c ls => ext x; simp [consts, names, eq_comm]
  | app f a hf ha | lam A b hf ha | pi A b hf ha =>
    simp only [lits, Set.union_empty_iff] at h
    ext x
    simp only [consts, names, hf h.1, ha h.2, Set.mem, or_and_right,
      exists_or]
  | letE A v b hA hv hb =>
    simp only [lits, Set.union_empty_iff] at h
    ext x
    simp only [consts, names, hA h.1.1, hv h.1.2, hb h.2, Set.mem,
      or_and_right, exists_or]
  | proj S i e he =>
    ext x
    simp only [consts, names, he h, Set.mem,
      or_and_right, exists_or, exists_eq_left', eq_comm]

def reads : Tree → Nat → Prop
  | atom _ _, _ | sort _, _ | const _ _, _ | lit _, _ => False
  | bvar i, j => i = j
  | app f a, j => f.reads j ∨ a.reads j
  | lam A b, j | pi A b, j => A.reads j ∨ b.reads (j + 1)
  | letE A v b, j => A.reads j ∨ v.reads j ∨ b.reads (j + 1)
  | proj _ _ e, j => e.reads j

def close (ρ : Nat → Tree) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | d, bvar i => if i < d then bvar i else ρ (i - d)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | d, app f a => app (close ρ d f) (close ρ d a)
  | d, lam A b => lam (close ρ d A) (close ρ (d + 1) b)
  | d, pi A b => pi (close ρ d A) (close ρ (d + 1) b)
  | d, letE A v b => letE (close ρ d A) (close ρ d v) (close ρ (d + 1) b)
  | d, proj S i e => proj S i (close ρ d e)
  | _, lit l => lit l

def Closed (t : Tree) : Prop := ∀ j, ¬ t.reads j

def push (a : Tree) (ρ : Nat → Tree) : Nat → Tree
  | 0 => a
  | j + 1 => ρ j

theorem reads_instL (ps ls) (t : Tree) (j : Nat) : (t.instL ps ls).reads j ↔ t.reads j := by
  induction t generalizing j <;> simp_all [instL, reads]

/-- `Φ k` acts below `k` binders and commutes with the constructors. -/
structure Hom (Φ : Nat → Tree → Tree) : Prop where
  sort : ∀ k l, Φ k (.sort l) = .sort l := by intros; rfl
  const : ∀ k c us, Φ k (.const c us) = .const c us := by intros; rfl
  lit : ∀ k l, Φ k (.lit l) = .lit l := by intros; rfl
  app : ∀ k f a, Φ k (.app f a) = .app (Φ k f) (Φ k a) := by intros; rfl
  lam : ∀ k A b, Φ k (.lam A b) = .lam (Φ k A) (Φ (k + 1) b) := by intros; rfl
  pi : ∀ k A b, Φ k (.pi A b) = .pi (Φ k A) (Φ (k + 1) b) := by intros; rfl
  letE : ∀ k A v b, Φ k (.letE A v b) = .letE (Φ k A) (Φ k v) (Φ (k + 1) b) := by intros; rfl
  proj : ∀ k S i e, Φ k (.proj S i e) = .proj S i (Φ k e) := by intros; rfl

theorem hom_eq {Φ Ψ : Nat → Tree → Tree} (t : Tree) (hb : ∀ k i, (k ≤ i → t.reads (i - k)) → Φ k (.bvar i) = Ψ k (.bvar i))
    (ha : ∀ k x, x ∈ t.atoms → Φ k (.atom x.1 x.2) = Ψ k (.atom x.1 x.2) := by intros; rfl) (h : Hom Φ := by exact {}) (h' : Hom Ψ := by exact {}) : Φ 0 t = Ψ 0 t := by
  suffices ∀ k, (∀ n i, (k + n ≤ i → t.reads (i - n)) → Φ (k + n) (.bvar i) = Ψ (k + n) (.bvar i)) → Φ k t = Ψ k t from this 0 fun n i hi => by
    rw [Nat.zero_add] at hi ⊢; exact hb n i hi
  clear hb
  have up {b : Tree} {p : Nat → Prop} {k : Nat} (hp : ∀ i, b.reads (i + 1) → p i) (hb : ∀ n i, (k + n ≤ i → p (i - n)) → Φ (k + n) (.bvar i) = Ψ (k + n) (.bvar i)) :
      ∀ n i, (k + 1 + n ≤ i → b.reads (i - n)) → Φ (k + 1 + n) (.bvar i) = Ψ (k + 1 + n) (.bvar i) := fun n i hi => by
    have := hb (n + 1) i fun h => hp _ (by rw [show i - (n + 1) + 1 = i - n by omega]; exact hi (by omega))
    rwa [show k + (n + 1) = k + 1 + n by omega] at this
  induction t with
  | bvar i => exact fun k hb => hb 0 i fun _ => rfl
  | atom a A => exact fun k _ => ha k (a, A) (.inl rfl)
  | sort => exact fun _ _ => (h.sort ..).trans (h'.sort ..).symm
  | const => exact fun _ _ => (h.const ..).trans (h'.const ..).symm
  | lit => exact fun _ _ => (h.lit ..).trans (h'.lit ..).symm
  | app f a h1 h2 =>
    intro k hb
    rw [h.app, h'.app, h1 (fun k x hx => ha k x (.inl hx)) k fun n i hi => hb n i fun h => .inl (hi h),
      h2 (fun k x hx => ha k x (.inr hx)) k fun n i hi => hb n i fun h => .inr (hi h)]
  | lam A b h1 h2 =>
    intro k hb
    rw [h.lam, h'.lam, h1 (fun k x hx => ha k x (.inl hx)) k fun n i hi => hb n i fun h => .inl (hi h),
      h2 (fun k x hx => ha k x (.inr hx)) (k + 1) (up (fun _ => .inr) hb)]
  | pi A b h1 h2 =>
    intro k hb
    rw [h.pi, h'.pi, h1 (fun k x hx => ha k x (.inl hx)) k fun n i hi => hb n i fun h => .inl (hi h),
      h2 (fun k x hx => ha k x (.inr hx)) (k + 1) (up (fun _ => .inr) hb)]
  | letE A v b h1 h2 h3 =>
    intro k hb
    rw [h.letE, h'.letE, h1 (fun k x hx => ha k x (.inl (.inl hx))) k fun n i hi => hb n i fun h => .inl (hi h),
      h2 (fun k x hx => ha k x (.inl (.inr hx))) k fun n i hi => hb n i fun h => .inr (.inl (hi h)),
      h3 (fun k x hx => ha k x (.inr hx)) (k + 1) (up (fun _ h => .inr (.inr h)) hb)]
  | proj S i e h1 => exact fun k hb => by rw [h.proj, h'.proj, h1 ha k hb]

/-- `F k t` collects over the subterms of `t`, below `k` binders; `L` leaves the variables out. -/
structure Part {α : Type} (F : Nat → Tree → Set α) (L : Tree → Set α) : Prop where
  bvar : ∀ i, L (.bvar i) = ∅ := by intros; rfl
  sort : ∀ k l, F k (.sort l) = L (.sort l) := by intros; rfl
  const : ∀ k c us, F k (.const c us) = L (.const c us) := by intros; rfl
  lit : ∀ k l, F k (.lit l) = L (.lit l) := by intros; rfl
  app : ∀ k f a, F k (.app f a) = F k f ∪ F k a ∧ L (.app f a) = L f ∪ L a := by intros; exact ⟨rfl, rfl⟩
  lam : ∀ k A b, F k (.lam A b) = F k A ∪ F (k + 1) b ∧ L (.lam A b) = L A ∪ L b := by intros; exact ⟨rfl, rfl⟩
  pi : ∀ k A b, F k (.pi A b) = F k A ∪ F (k + 1) b ∧ L (.pi A b) = L A ∪ L b := by intros; exact ⟨rfl, rfl⟩
  letE : ∀ k A v b, F k (.letE A v b) = F k A ∪ F k v ∪ F (k + 1) b ∧ L (.letE A v b) = L A ∪ L v ∪ L b := by intros; exact ⟨rfl, rfl⟩
  proj : ∀ S i, ∃ X, ∀ k e, F k (.proj S i e) = X ∪ F k e ∧ L (.proj S i e) = X ∪ L e

theorem Part.mem {α : Type} {F : Nat → Tree → Set α} {L : Tree → Set α} (hF : Part F L) {Φ : Nat → Tree → Tree} (G : Nat → Set α) {x : α} (t : Tree)
    (low : ∀ k i, i < k → x ∉ F k (Φ k (.bvar i))) (hb : ∀ k v, x ∈ F k (Φ k (.bvar (k + v))) ↔ x ∈ G v)
    (ha : ∀ k a A, F k (Φ k (.atom a A)) = L (.atom a A) := by intros; rfl) (h : Hom Φ := by exact {}) :
    x ∈ F 0 (Φ 0 t) ↔ x ∈ L t ∨ ∃ v, t.reads v ∧ x ∈ G v := by
  suffices ∀ k, x ∈ F k (Φ k t) ↔ x ∈ L t ∨ ∃ v, t.reads (k + v) ∧ x ∈ G v by simpa only [Nat.zero_add] using this 0
  induction t with
  | bvar i =>
    intro k
    rw [hF.bvar]
    by_cases hi : i < k
    · exact ⟨fun h => absurd h (low k i hi), fun h => h.elim (fun h => h.elim) fun ⟨v, h1, _⟩ => by simp only [reads] at h1; omega⟩
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hi)
      exact (hb k v).trans ⟨fun h => .inr ⟨v, rfl, h⟩, fun h => h.elim (fun h => h.elim) fun ⟨w, h1, h2⟩ => by
        obtain rfl : v = w := by simp only [reads] at h1; omega
        exact h2⟩
  | atom => simp [ha, reads]
  | sort => simp [h.sort, hF.sort, reads]
  | const => simp [h.const, hF.const, reads]
  | lit => simp [h.lit, hF.lit, reads]
  | app f a h1 h2 =>
    intro k
    simp only [h.app, (hF.app ..).1, (hF.app 0 ..).2, reads, Set.mem, h1, h2, or_and_right, exists_or, or_or_or_comm]
  | lam f a h1 h2 =>
    intro k
    simp only [h.lam, (hF.lam ..).1, (hF.lam 0 ..).2, reads, Set.mem, h1, h2, or_and_right, exists_or, Nat.add_right_comm, or_or_or_comm]
  | pi f a h1 h2 =>
    intro k
    simp only [h.pi, (hF.pi ..).1, (hF.pi 0 ..).2, reads, Set.mem, h1, h2, or_and_right, exists_or, Nat.add_right_comm, or_or_or_comm]
  | letE A v b h1 h2 h3 =>
    intro k
    simp only [h.letE, (hF.letE ..).1, (hF.letE 0 ..).2, reads, Set.mem, h1, h2, h3, or_and_right, exists_or, Nat.add_right_comm]
    rw [or_or_or_comm (a := x ∈ L A), or_or_or_comm (a := _ ∨ _), or_assoc (a := ∃ _, _)]
  | proj S i e h1 =>
    intro k
    obtain ⟨X, hX⟩ := hF.proj S i
    simp only [h.proj, (hX ..).1, (hX 0 _).2, reads, Set.mem, h1, or_assoc]


theorem atoms_part : Part (fun _ => atoms) atoms where proj _ _ := ⟨∅, fun _ _ => by simp [atoms]⟩
theorem names_part : Part (fun _ => names) names where proj S _ := ⟨{S}, fun _ _ => ⟨rfl, rfl⟩⟩
theorem consts_part (Φ : Table) : Part (fun _ => consts Φ) (consts Φ) where proj S _ := ⟨{Φ.home S}, fun _ _ => ⟨rfl, rfl⟩⟩

theorem reads_part : Part (fun k t => {j | t.reads (k + j)}) (fun _ => ∅) where
  app _ _ _ := ⟨rfl, by simp⟩
  lam _ _ _ := ⟨by ext; simp [reads, Nat.add_right_comm], by simp⟩
  pi _ _ _ := ⟨by ext; simp [reads, Nat.add_right_comm], by simp⟩
  letE _ _ _ _ := ⟨by ext; simp [reads, Nat.add_right_comm, or_assoc], by simp⟩
  proj _ _ := ⟨∅, fun _ _ => by simp [reads]⟩

theorem levels_part (ps : List Name) : Part (fun _ t => Set.ofPred fun _ : Unit => t.levelsIn ps = false) (fun t => Set.ofPred fun _ => t.levelsIn ps = false) where
  app _ _ _ := by constructor <;> ext <;> simp only [levelsIn, Set.mem, Bool.and_eq_false_iff]
  lam _ _ _ := by constructor <;> ext <;> simp only [levelsIn, Set.mem, Bool.and_eq_false_iff]
  pi _ _ _ := by constructor <;> ext <;> simp only [levelsIn, Set.mem, Bool.and_eq_false_iff]
  letE _ _ _ _ := by constructor <;> ext <;> simp only [levelsIn, Set.mem, Bool.and_eq_false_iff]
  bvar _ := by ext; simp [levelsIn]
  proj _ _ := ⟨∅, fun _ _ => by simp [levelsIn]⟩

section
variable {α : Type} {F : Tree → Set α} (hF : Part (fun _ => F) F) {x : α}
include hF

theorem Part.close {ρ : Nat → Tree} (t : Tree) (d : Nat) : x ∈ F (t.close ρ d) ↔ x ∈ F t ∨ ∃ j, t.reads (d + j) ∧ x ∈ F (ρ j) := by
  refine (hF.mem (Φ := fun k t => t.close ρ (d + k)) (fun v => {x | ∃ j, v = d + j ∧ x ∈ F (ρ j)}) t (fun k i h => ?_) fun k v => ?_).trans (or_congr_right ?_)
  · simp only [Tree.close, ite_eq_left (show i < d + k by omega), hF.bvar]; exact id
  · simp only [Tree.close]
    split
    · rw [hF.bvar]; exact ⟨fun h => h.elim, fun ⟨j, h, _⟩ => by omega⟩
    · exact ⟨fun h => ⟨v - d, by omega, by rwa [show v - d = k + v - (d + k) by omega]⟩, fun ⟨j, h1, h2⟩ => by rwa [show k + v - (d + k) = j by omega]⟩
  · exact ⟨fun ⟨_, h, j, e, h'⟩ => ⟨j, e ▸ h, h'⟩, fun ⟨j, h, h'⟩ => ⟨_, h, j, rfl, h'⟩⟩

theorem Part.instAt {a : Tree} (t : Tree) (d : Nat) (h : x ∈ F (Tree.instAt a d t)) : x ∈ F t ∨ x ∈ F a := by
  refine ((hF.mem (Φ := fun k t => Tree.instAt a (d + k) t) (fun v => {x | v = d ∧ x ∈ F a}) t (fun k i h => ?_) fun k v => ?_).mp h).imp_right fun ⟨_, _, _, h⟩ => h
  · simp only [Tree.instAt, ite_eq_right (show ¬ i = d + k by omega), ite_eq_right (show ¬ d + k < i by omega), hF.bvar]; exact id
  · simp only [Tree.instAt]
    split
    · exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    · split <;> (rw [hF.bvar]; exact ⟨fun h => h.elim, fun h => by have := h.1; omega⟩)

end

theorem reads_close {ρ : Nat → Tree} (hρ : ∀ j, (ρ j).Closed) (t : Tree) (d j : Nat) (h : (t.close ρ d).reads j) : j < d := by
  have := (reads_part.mem (Φ := fun k t => t.close ρ (d + k)) (fun v => {j | j < d ∧ j = v}) (x := j) t
    (fun k i h => by simp only [Tree.close, ite_eq_left (show i < d + k by omega)]; show ¬ i = k + j; omega)
    fun k v => by
      simp only [Tree.close, Set.mem]
      split
      · simp only [reads]; omega
      · exact ⟨fun h => absurd h (hρ _ _), by omega⟩).mp (by simpa only [Set.mem, Nat.zero_add, Nat.add_zero] using h)
  exact (this.resolve_left fun h => h).choose_spec.2.1

section
variable {W W' ρ : Nat → Tree} {t : Tree}

theorem instAt_of_reads (a t : Tree) (d : Nat) (h : ∀ j, t.reads j → j < d) : instAt a d t = t :=
  hom_eq (Φ := fun k => instAt a (d + k)) (Ψ := fun _ t => t) t fun k i hi => by
    have : i < d + k := by by_cases h' : k ≤ i <;> [have := h _ (hi h'); skip] <;> omega
    simp only [instAt, ite_eq_right (show ¬ i = d + k by omega), ite_eq_right (show ¬ d + k < i by omega)]

theorem close_closed (ρ : Nat → Tree) (t : Tree) (d : Nat) (h : ∀ j, t.reads j → j < d) : close ρ d t = t :=
  hom_eq (Φ := fun k => close ρ (d + k)) (Ψ := fun _ t => t) t fun k i hi => by
    simp only [close]; split
    · rfl
    · have := h _ (hi (by omega)); omega

theorem inst_close (hρ : ∀ j, (ρ j).Closed) (a t : Tree) : (close ρ 1 t).inst a = close (push a ρ) 0 t :=
  hom_eq (Φ := fun k t => instAt a k (close ρ (k + 1) t)) (Ψ := close (push a ρ)) t fun k i _ => by
    simp only [close]
    by_cases h1 : i < k
    · simp [h1, Nat.lt_succ_of_lt h1, instAt, Nat.ne_of_lt h1, Nat.not_lt.mpr (Nat.le_of_lt h1)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      cases j with
      | zero => simp [instAt, push]
      | succ j =>
        simp only [show ¬ k + (j + 1) < k + 1 by omega, h1, ite_false, Nat.add_sub_cancel_left, push, show k + (j + 1) - (k + 1) = j by omega]
        exact instAt_of_reads a _ k fun j h => absurd h (hρ _ _)
end

theorem consts_instAt (Φ : Table) (a B : Tree) (k : Nat) : (instAt a k B).consts Φ ⊆ B.consts Φ ∪ a.consts Φ := fun _ => (consts_part Φ).instAt B k
theorem atoms_instAt (a B : Tree) (k : Nat) : (instAt a k B).atoms ⊆ B.atoms ∪ a.atoms := fun _ => atoms_part.instAt B k

theorem consts_close_iff {Φ : Table} {ρ : Nat → Tree} (t : Tree) (d : Nat) (c) : c ∈ (t.close ρ d).consts Φ ↔ c ∈ t.consts Φ ∨ ∃ j, t.reads (d + j) ∧ c ∈ (ρ j).consts Φ :=
  (consts_part Φ).close t d
theorem atoms_close_iff {ρ : Nat → Tree} (t : Tree) (d : Nat) (x) : x ∈ (t.close ρ d).atoms ↔ x ∈ t.atoms ∨ ∃ j, t.reads (d + j) ∧ x ∈ (ρ j).atoms :=
  atoms_part.close t d
theorem close_sub {ρ : Nat → Tree} (t : Tree) (d j : Nat) (h : t.reads (d + j)) : (ρ j).atoms ⊆ (t.close ρ d).atoms := fun _ hx => (atoms_close_iff t d _).mpr (.inr ⟨j, h, hx⟩)

theorem apps_append (f : Tree) (as bs : List Tree) : f.apps (as ++ bs) = (f.apps as).apps bs := List.foldl_append

theorem consts_head {Φ : Table} (as : List Tree) (h : Tree) : h.consts Φ ⊆ (h.apps as).consts Φ := by
  induction as generalizing h with
  | nil => exact subset_rfl
  | cons a as ih => exact Set.subset_union_left.trans (ih (.app h a))

theorem reads_apps {j} (as : List Tree) (h : Tree) (hx : (h.apps as).reads j) :
    h.reads j ∨ ∃ a ∈ as, a.reads j := by
  induction as generalizing h with
  | nil => exact .inl hx
  | cons a as ih =>
    rcases ih _ hx with (h | h) | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr ⟨a, by simp, h⟩
    · exact .inr ⟨b, by simp [hb], h⟩

theorem atoms_bound (t : Tree) : ∃ n, ∀ k A, (k, A) ∈ t.atoms → k < n := by
  induction t with
  | atom k A h =>
    obtain ⟨n, h⟩ := h
    refine ⟨max (k + 1) n, fun j C hj => ?_⟩
    rcases hj with hj | hj
    · cases hj; omega
    · have := h j C hj; omega
  | bvar | sort | const | lit => exact ⟨0, fun _ _ h => h.elim⟩
  | app f a hf ha =>
    obtain ⟨⟨n, h1⟩, m, h2⟩ := And.intro hf ha
    exact ⟨max n m, fun j C hj => hj.elim (fun h => by have := h1 j C h; omega)
      fun h => by have := h2 j C h; omega⟩
  | lam A b hf ha | pi A b hf ha =>
    obtain ⟨⟨n, h1⟩, m, h2⟩ := And.intro hf ha
    exact ⟨max n m, fun j C hj => hj.elim (fun h => by have := h1 j C h; omega)
      fun h => by have := h2 j C h; omega⟩
  | letE A v b hA hv hb =>
    obtain ⟨⟨n, h1⟩, ⟨m, h2⟩, r, h3⟩ := And.intro hA (And.intro hv hb)
    exact ⟨max n (max m r), fun j C hj => hj.elim (fun hj => hj.elim
      (fun h => by have := h1 j C h; omega) fun h => by have := h2 j C h; omega)
      fun h => by have := h3 j C h; omega⟩
  | proj S i e he => exact he

theorem exists_fresh (A s t : Tree) : ∃ k, (k, A) ∉ s.atoms ∧ (k, A) ∉ t.atoms := by
  obtain ⟨n, h1⟩ := s.atoms_bound
  obtain ⟨m, h2⟩ := t.atoms_bound
  exact ⟨max n m, fun h => by have := h1 _ _ h; omega, fun h => by have := h2 _ _ h; omega⟩

def Below (N : Nat) (t : Tree) : Prop := ∀ k A, (k, A) ∈ t.atoms → k < N

theorem Below.inst {N : Nat} {a t : Tree} (ha : a.Below N) (ht : t.Below N) : (t.inst a).Below N :=
  fun k A h => (atoms_instAt a t 0 h).elim (ht k A) (ha k A)

theorem consts_apps (Φ : Table) (as : List Tree) (t : Tree) :
    (t.apps as).consts Φ = t.consts Φ ∪ {c | ∃ a ∈ as, c ∈ a.consts Φ} := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    ext c; simp [Tree.consts, or_assoc]

theorem atoms_apps (as : List Tree) (t : Tree) :
    (t.apps as).atoms = t.atoms ∪ {c | ∃ a ∈ as, c ∈ a.atoms} := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    ext c; simp [Tree.atoms, or_assoc]

end Soulgem.Tree

namespace Soulgem

theorem lit_consts (Φ : Table) (l : Literal) (h : (Φ.expand l).lits = ∅) :
    (Tree.lit l).consts Φ = (Φ.expand l).consts Φ :=
  (Tree.consts_eq_names Φ _ h).symm

namespace Tree

def sub (s : Nat × Tree → Tree) : Tree → Tree
  | atom k A => s (k, A)
  | bvar i => bvar i
  | sort l => sort l
  | const c ls => const c ls
  | lit l => lit l
  | app f a => app (f.sub s) (a.sub s)
  | lam A b => lam (A.sub s) (b.sub s)
  | pi A b => pi (A.sub s) (b.sub s)
  | letE A v b => letE (A.sub s) (v.sub s) (b.sub s)
  | proj S i e => proj S i (e.sub s)

end Tree

namespace Tree

theorem sub_congr {s s' : Nat × Tree → Tree} (t : Tree) (h : ∀ x ∈ t.atoms, s x = s' x) : t.sub s = t.sub s' :=
  hom_eq (Φ := fun _ => sub s) (Ψ := fun _ => sub s') t (fun _ _ _ => rfl) fun _ x => h x

theorem sub_closed {s : Nat × Tree → Tree} {t : Tree} (h : t.atoms = ∅) : t.sub s = t :=
  hom_eq (Φ := fun _ => sub s) (Ψ := fun _ t => t) t (fun _ _ _ => rfl) fun _ x hx => by rw [h] at hx; exact hx.elim

abbrev nat : Tree := .const `Nat []
abbrev zero : Tree := .const `Nat.zero []
abbrev succ (t : Tree) : Tree := .app (.const `Nat.succ []) t
abbrev num (k : Nat) : Tree := .lit (.nat k)
abbrev app₂ (f a b : Tree) : Tree := .app (.app f a) b
abbrev x : Tree := .atom 0 nat
abbrev y : Tree := .atom 1 nat

end Tree

open Tree

namespace RecCert

theorem num_consts (Φ : Table) (k : Nat) :
    (num k).consts Φ ⊆ {Φ.home `Nat.zero, Φ.home `Nat.succ} := by
  have h : (natTree k).lits = ∅ := by induction k <;> simp_all [natTree, Tree.lits]
  rw [lit_consts Φ (.nat k) h]
  change (natTree k).consts Φ ⊆ _
  clear h
  induction k with
  | zero => simp [natTree, Tree.consts]
  | succ k ih => simp [natTree, Tree.consts, ih]

end RecCert

end Soulgem
