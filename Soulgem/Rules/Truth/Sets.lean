module

/-! Sets with finitely many universes, and the trace encoding of functions. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open Classical

/-- A structure of sets with `N + 1` nested Grothendieck universes `W 0 ∈ ... ∈ W N`, each closed
under countable families. -/
structure PreModel.{u} where
  V : Type u
  mem : V → V → Prop
  N : Nat
  W : Nat → V
  ext : ∀ {x y}, (∀ z, mem z x ↔ mem z y) → x = y
  inhab : ∃ x, mem x (W 0)
  tower : ∀ {n}, n < N → mem (W n) (W (n + 1))
  trans : ∀ {n x y}, n ≤ N → mem x y → mem y (W n) → mem x (W n)
  power : ∀ {n a}, n ≤ N → mem a (W n) → ∃ p, mem p (W n) ∧ ∀ x, mem x p ↔ ∀ z, mem z x → mem z a
  repl : ∀ {n a} (f : V → V) (C : V → Prop), n ≤ N → mem a (W n) →
    (∀ x, mem x a → mem (f x) (W n)) → (∀ y, C y → ∃ x, mem x a ∧ mem y (f x)) →
    ∃ b, mem b (W n) ∧ ∀ y, mem y b ↔ C y
  count : ∀ {n} (f : Nat → V), n ≤ N → (∀ k, mem (f k) (W n)) →
    ∃ b, mem b (W n) ∧ ∀ y, mem y b ↔ ∃ k, y = f k

/-- The sets in the largest universe are well founded. -/
structure Model.{u} extends PreModel.{u} where
  found : ∀ {x}, mem x (W N) → Acc mem x

namespace Raw

variable {M : Model}

scoped instance rawMem : Membership M.V M.V := ⟨fun y x => M.mem x y⟩

def Small (n : Nat) (C : M.V → Prop) : Prop := ∃ b, b ∈ M.W n ∧ ∀ y, y ∈ b ↔ C y

noncomputable scoped instance : Inhabited M.V := ⟨M.W 0⟩

/-- The set with the elements `C`, if there is one. -/
noncomputable def coll (C : M.V → Prop) : M.V := if h : ∃ b : M.V, ∀ y, y ∈ b ↔ C y then h.choose else default

theorem ext' {x y : M.V} (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := M.ext h

theorem Small.mem {n} {C : M.V → Prop} (h : Small n C) {y} : y ∈ coll C ↔ C y := by
  have h' : ∃ b : M.V, ∀ y, y ∈ b ↔ C y := h.elim fun b hb => ⟨b, hb.2⟩
  simp only [coll, h', dite_true]
  exact h'.choose_spec y

theorem Small.coll_mem {n} {C : M.V → Prop} (h : Small n C) : coll C ∈ M.W n := by
  obtain ⟨b, hb, he⟩ := h
  have : coll C = b := ext' fun z => by rw [Small.mem ⟨b, hb, he⟩, he]
  exact this ▸ hb

theorem coll_eq {x : M.V} : coll (· ∈ x) = x := by
  have h' : ∃ b : M.V, ∀ y, y ∈ b ↔ y ∈ x := ⟨x, fun _ => .rfl⟩
  apply ext'; intro z
  simp only [coll, h', dite_true]
  exact h'.choose_spec z

theorem mem_W_iff {n} {x : M.V} : x ∈ M.W n ↔ Small n (· ∈ x) :=
  ⟨fun h => ⟨x, h, fun _ => .rfl⟩, fun h => coll_eq (x := x) ▸ h.coll_mem⟩

variable {n : Nat} (hn : n ≤ M.N)
include hn

theorem mem_trans {x y : M.V} (h : x ∈ y) (h' : y ∈ M.W n) : x ∈ M.W n := M.trans hn h h'

theorem W_mono {m : Nat} (hm : m ≤ n) {x : M.V} (h : x ∈ M.W m) : x ∈ M.W n := by
  induction n with
  | zero => cases Nat.le_zero.1 hm; exact h
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · exact M.trans hn (ih (by omega) (by omega)) (M.tower (by omega))
    · cases Nat.le_antisymm hm h1; exact h

theorem Small.mono {m} (hm : m ≤ n) {C : M.V → Prop} (h : Small m C) : Small n C :=
  h.elim fun b hb => ⟨b, W_mono hn hm hb.1, hb.2⟩

theorem W_inhab : ∃ x : M.V, x ∈ M.W n := M.inhab.elim fun x h => ⟨x, W_mono hn (Nat.zero_le _) h⟩

theorem small_two {x y : M.V} (hx : x ∈ M.W n) (hy : y ∈ M.W n) : Small n fun z : M.V => z = x ∨ z = y := by
  obtain ⟨b, hb, h⟩ := M.count (n := n) (fun k => if k = 0 then x else y) hn
    (fun k => by by_cases h : k = 0 <;> simp only [h, ite_true, ite_false] <;> assumption)
  refine ⟨b, hb, fun z => (h z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨k, rfl⟩; split <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem small_one {x : M.V} (hx : x ∈ M.W n) : Small n fun z : M.V => z = x :=
  (small_two hn hx hx).imp fun _ h => ⟨h.1, fun y => (h.2 y).trans (or_self_iff)⟩

/-- Replacement, union and separation together. -/
theorem small_bUnion {A : M.V} (hA : A ∈ M.W n) {F : M.V → M.V → Prop} {C : M.V → Prop}
    (hF : ∀ x ∈ A, Small n (F x)) (hC : ∀ y, C y → ∃ x ∈ A, F x y) : Small n C :=
  M.repl (fun x => coll (F x)) C hn hA (fun x hx => (hF x hx).coll_mem)
    fun y hy => (hC y hy).elim fun x hx => ⟨x, hx.1, (hF x hx.1).mem.2 hx.2⟩

theorem Small.sub {C D : M.V → Prop} (h : Small n C) (hD : ∀ y, D y → C y) : Small n D := by
  obtain ⟨x, hx⟩ := W_inhab hn
  obtain ⟨a, ha, h1⟩ := small_one hn hx
  exact small_bUnion hn ha (F := fun _ => C) (fun _ _ => h) fun y hy => ⟨x, (h1 x).2 rfl, hD y hy⟩

theorem small_empty : Small n fun _ : M.V => False :=
  (W_inhab hn).elim fun _ h => (mem_W_iff.1 h).sub hn (fun _ => False.elim)

theorem Small.or {C D : M.V → Prop} (h : Small n C) (h' : Small n D) : Small n fun y => C y ∨ D y := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨d, hd, h2⟩ := h'
  obtain ⟨a, ha, h3⟩ := small_two hn hc hd
  refine small_bUnion hn ha (F := fun x y => y ∈ x) (fun x hx => mem_W_iff.1 (mem_trans hn hx ha)) ?_
  rintro y (hy | hy)
  · exact ⟨c, (h3 _).2 (.inl rfl), (h1 _).2 hy⟩
  · exact ⟨d, (h3 _).2 (.inr rfl), (h2 _).2 hy⟩

theorem small_nat {f : Nat → M.V} (hf : ∀ k, f k ∈ M.W n) : Small n fun y : M.V => ∃ k, y = f k :=
  M.count f hn hf

theorem small_iUnion {F : Nat → M.V → Prop} (hF : ∀ k, Small n (F k)) :
    Small n fun y => ∃ k, F k y := by
  obtain ⟨a, ha, h⟩ := small_nat hn (f := fun k => coll (F k)) fun k => (hF k).coll_mem
  refine small_bUnion hn ha (F := fun x y => y ∈ x) (fun x hx => mem_W_iff.1 (mem_trans hn hx ha)) ?_
  rintro y ⟨k, hk⟩
  exact ⟨_, (h _).2 ⟨k, rfl⟩, (hF k).mem.2 hk⟩

theorem small_power {A : M.V} (hA : A ∈ M.W n) : Small n fun x : M.V => ∀ z ∈ x, z ∈ A := M.power hn hA

omit hn

/-! ### Pairs

`pair x y` is `{∅, {∅, {{x}, {x, y}}}}`: it contains `∅`, so a set of pairs is no pair. -/

noncomputable def empty : M.V := coll fun _ => False
noncomputable def two (x y : M.V) : M.V := coll fun z => z = x ∨ z = y

theorem not_mem_empty {x : M.V} : ¬ x ∈ (empty : M.V) := (small_empty (Nat.zero_le _)).mem.1

theorem eq_empty {x : M.V} (h : ∀ z, ¬ z ∈ x) : x = empty :=
  ext' fun z => ⟨fun hz => (h z hz).elim, fun hz => (not_mem_empty hz).elim⟩

theorem empty_mem (hn : n ≤ M.N) : (empty : M.V) ∈ M.W n := (small_empty hn).coll_mem

theorem two_mem {x y : M.V} (hn : n ≤ M.N) (hx : x ∈ M.W n) (hy : y ∈ M.W n) : two x y ∈ M.W n :=
  (small_two hn hx hy).coll_mem

theorem mem_two {x y z : M.V} (hx : x ∈ M.W M.N) (hy : y ∈ M.W M.N) :
    z ∈ two x y ↔ z = x ∨ z = y := (small_two (Nat.le_refl _) hx hy).mem

noncomputable def kpair (x y : M.V) : M.V := two (two x x) (two x y)
noncomputable def pair (x y : M.V) : M.V := two empty (two empty (kpair x y))

theorem kpair_mem {x y : M.V} (hn : n ≤ M.N) (hx : x ∈ M.W n) (hy : y ∈ M.W n) : kpair x y ∈ M.W n :=
  two_mem hn (two_mem hn hx hx) (two_mem hn hx hy)

theorem pair_mem {x y : M.V} (hn : n ≤ M.N) (hx : x ∈ M.W n) (hy : y ∈ M.W n) : pair x y ∈ M.W n :=
  two_mem hn (empty_mem hn) (two_mem hn (empty_mem hn) (kpair_mem hn hx hy))

/-- An element of the largest universe. -/
def Top (x : M.V) : Prop := x ∈ M.W M.N

theorem Top.of_mem {x y : M.V} (h : x ∈ y) (hy : Top y) : Top x := mem_trans (Nat.le_refl _) h hy
theorem Top.empty : Top (empty : M.V) := empty_mem (Nat.le_refl _)
theorem Top.two {x y : M.V} (hx : Top x) (hy : Top y) : Top (two x y) := two_mem (Nat.le_refl _) hx hy
theorem Top.pair {x y : M.V} (hx : Top x) (hy : Top y) : Top (pair x y) := pair_mem (Nat.le_refl _) hx hy

theorem two_inj {x y y' : M.V} (hx : Top x) (hy : Top y) (hy' : Top y') (h : two x y = two x y') :
    y = y' := by
  have h1 := (h ▸ (mem_two hx hy).2 (.inr rfl) : y ∈ two x y')
  have h2 := (h ▸ (mem_two hx hy').2 (.inr rfl) : y' ∈ two x y)
  rcases (mem_two hx hy').1 h1 with h1 | h1
  · rcases (mem_two hx hy).1 h2 with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

theorem kpair_inj {x y x' y' : M.V} (hx : Top x) (hy : Top y) (hx' : Top x') (hy' : Top y')
    (h : kpair x y = kpair x' y') : x = x' ∧ y = y' := by
  have hxx := hx.two hx
  have hxy := hx.two hy
  have e : x = x' := by
    have h1 : two x x ∈ kpair x' y' := h ▸ (mem_two hxx hxy).2 (.inl rfl)
    have : x' ∈ two x x := by
      rcases (mem_two (hx'.two hx') (hx'.two hy')).1 h1 with h1 | h1 <;> rw [h1]
      · exact (mem_two hx' hx').2 (.inl rfl)
      · exact (mem_two hx' hy').2 (.inl rfl)
    rcases (mem_two hx hx).1 this with h | h <;> exact h.symm
  subst e
  exact ⟨rfl, two_inj hx hy hy' (two_inj hxx hxy (hx.two hy') h)⟩

theorem pair_inj {x y x' y' : M.V} (hx : Top x) (hy : Top y) (hx' : Top x') (hy' : Top y')
    (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  have t : Top (kpair x y) := kpair_mem (Nat.le_refl _) hx hy
  have t' : Top (kpair x' y') := kpair_mem (Nat.le_refl _) hx' hy'
  exact kpair_inj hx hy hx' hy' <| two_inj Top.empty t t' <|
    two_inj Top.empty (Top.empty.two t) (Top.empty.two t') h

theorem empty_mem_pair {x y : M.V} (hx : Top x) (hy : Top y) : empty ∈ pair x y :=
  (mem_two Top.empty (Top.empty.two (kpair_mem (Nat.le_refl _) hx hy))).2 (.inl rfl)

def IsPair (p : M.V) : Prop := ∃ x y, Top x ∧ Top y ∧ p = pair x y

/-- A set of pairs. Functions and data are sets of pairs. -/
def Trace (t : M.V) : Prop := ∀ z ∈ t, IsPair z

theorem not_trace_pair {x y : M.V} (hx : Top x) (hy : Top y) : ¬ Trace (pair x y) := by
  intro h
  have t : Top (two empty (kpair x y)) := Top.empty.two (kpair_mem (Nat.le_refl _) hx hy)
  obtain ⟨a, b, ha, hb, h⟩ := h empty ((mem_two Top.empty t).2 (.inl rfl))
  exact not_mem_empty (h.symm ▸ empty_mem_pair ha hb)

theorem Trace.not_pair {t : M.V} (h : Trace t) : ¬ IsPair t := by
  rintro ⟨x, y, hx, hy, rfl⟩; exact not_trace_pair hx hy h

theorem trace_empty : Trace (empty : M.V) := fun _ h => (not_mem_empty h).elim

/-! ### Functions as sets of pairs, `Lam A f = {(x, y) | x ∈ A, y ∈ f x}` -/

noncomputable def Lam (A : M.V) (f : M.V → M.V) : M.V := coll fun z => ∃ x ∈ A, ∃ y ∈ f x, z = pair x y
noncomputable def ap (f x : M.V) : M.V :=
  if Top f ∧ Top x then coll fun y => Top y ∧ pair x y ∈ f else empty

theorem small_Lam {A : M.V} {f : M.V → M.V} (hn : n ≤ M.N) (hA : A ∈ M.W n) (hf : ∀ x ∈ A, f x ∈ M.W n) :
    Small n fun z => ∃ x ∈ A, ∃ y ∈ f x, z = pair x y :=
  small_bUnion hn hA (F := fun x z => ∃ y ∈ f x, z = pair x y)
    (fun x hx => small_bUnion hn (hf x hx) (F := fun y z => z = pair x y)
      (fun _ hy => small_one hn (pair_mem hn (mem_trans hn hx hA) (mem_trans hn hy (hf x hx))))
      fun _ h => h)
    fun _ h => h

theorem Lam_congr {A A' : M.V} {f g : M.V → M.V} (hA : A = A') (h : ∀ x ∈ A, f x = g x) :
    Lam A f = Lam A' g := by
  subst hA
  refine congrArg coll (funext fun z => propext ⟨?_, ?_⟩)
  · rintro ⟨x, hx, h'⟩; exact ⟨x, hx, h x hx ▸ h'⟩
  · rintro ⟨x, hx, h'⟩; exact ⟨x, hx, (h x hx).symm ▸ h'⟩

section
variable {A : M.V} {f : M.V → M.V} (hA : Top A) (hf : ∀ x ∈ A, Top (f x))
include hA hf

theorem mem_Lam {z : M.V} : z ∈ Lam A f ↔ ∃ x ∈ A, ∃ y ∈ f x, z = pair x y :=
  (small_Lam (Nat.le_refl _) hA hf).mem

theorem Lam_top : Top (Lam A f) := (small_Lam (Nat.le_refl _) hA hf).coll_mem

theorem Lam_trace : Trace (Lam A f) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := (mem_Lam hA hf).1 hz
  exact ⟨x, y, .of_mem hx hA, .of_mem hy (hf x hx), rfl⟩

theorem pair_mem_Lam {x y : M.V} (hx : Top x) (hy : Top y) : pair x y ∈ Lam A f ↔ x ∈ A ∧ y ∈ f x := by
  rw [mem_Lam hA hf]
  constructor
  · rintro ⟨x', hx', y', hy', h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj hx hy (.of_mem hx' hA) (.of_mem hy' (hf x' hx')) h
    exact ⟨hx', hy'⟩
  · exact fun h => ⟨x, h.1, y, h.2, rfl⟩

end

theorem mem_of_pair {x y : M.V} (hn : n ≤ M.N) (hx : Top x) (hy : Top y) (h : pair x y ∈ M.W n) :
    x ∈ M.W n ∧ y ∈ M.W n := by
  have k : Top (kpair x y) := kpair_mem (Nat.le_refl _) hx hy
  have h1 := mem_trans hn ((mem_two Top.empty (Top.empty.two k)).2 (.inr rfl)) h
  have h2 := mem_trans hn ((mem_two Top.empty k).2 (.inr rfl)) h1
  have h3 := mem_trans hn ((mem_two (hx.two hx) (hx.two hy)).2 (.inr rfl)) h2
  exact ⟨mem_trans hn ((mem_two hx hy).2 (.inl rfl)) h3, mem_trans hn ((mem_two hx hy).2 (.inr rfl)) h3⟩

theorem small_ap {f x : M.V} (hn : n ≤ M.N) (hf : f ∈ M.W n) (hx : Top x) :
    Small n fun y => Top y ∧ pair x y ∈ f := by
  refine small_bUnion hn hf (F := fun z y => z ∈ f ∧ Top y ∧ z = pair x y) (fun z hz => ?_)
    fun y hy => ⟨_, hy.2, hy.2, hy.1, rfl⟩
  by_cases h : ∃ y, Top y ∧ z = pair x y
  · obtain ⟨y, hy, rfl⟩ := h
    refine (small_one hn (mem_of_pair hn hx hy (mem_trans hn hz hf)).2).sub hn ?_
    rintro y' ⟨_, hy', h⟩
    exact (pair_inj hx hy hx hy' h).2.symm
  · exact (small_empty hn).sub hn fun y hy => h ⟨y, hy.2⟩

theorem mem_ap {f x y : M.V} (hf : Top f) (hx : Top x) : y ∈ ap f x ↔ Top y ∧ pair x y ∈ f :=
  by rw [ap, ite_eq_left ⟨hf, hx⟩]; exact (small_ap (Nat.le_refl _) hf hx).mem

theorem ap_mem {f x : M.V} (hn : n ≤ M.N) (hf : f ∈ M.W n) : ap f x ∈ M.W n := by
  rw [ap]; split
  · exact (small_ap hn hf ‹Top f ∧ Top x›.2).coll_mem
  · exact empty_mem hn

theorem Top.ap {f x : M.V} (hf : Top f) : Top (ap f x) := ap_mem (Nat.le_refl _) hf

theorem ap_of_no_pair {f x : M.V} (h : ∀ z ∈ f, ¬ IsPair z) : ap f x = empty := by
  by_cases t : Top f ∧ Top x
  · exact eq_empty fun y hy => have hy := (mem_ap t.1 t.2).1 hy; h _ hy.2 ⟨x, y, t.2, hy.1, rfl⟩
  · rw [ap, ite_eq_right t]

theorem ap_empty {x : M.V} : ap empty x = empty := ap_of_no_pair fun _ h => (not_mem_empty h).elim

section
variable {A : M.V} {f : M.V → M.V} (hA : Top A) (hf : ∀ x ∈ A, Top (f x))
include hA hf

theorem ap_Lam {x : M.V} (hx : x ∈ A) : ap (Lam A f) x = f x := by
  have tx : Top x := .of_mem hx hA
  refine ext' fun y => (mem_ap (Lam_top hA hf) tx).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact ((pair_mem_Lam hA hf tx h.1).1 h.2).2
  · exact ⟨.of_mem h (hf x hx), (pair_mem_Lam hA hf tx (.of_mem h (hf x hx))).2 ⟨hx, h⟩⟩

theorem ap_Lam_out {x : M.V} (tx : Top x) (hx : ¬ x ∈ A) : ap (Lam A f) x = empty :=
  eq_empty fun _ h => have h := (mem_ap (Lam_top hA hf) tx).1 h
    hx ((pair_mem_Lam hA hf tx h.1).1 h.2).1
end

/-! ### Numerals and data -/

noncomputable def num : Nat → M.V
  | 0 => empty
  | k + 1 => two (num k) (num k)

theorem num_mem (hn : n ≤ M.N) : (k : Nat) → (num k : M.V) ∈ M.W n
  | 0 => empty_mem hn
  | k + 1 => two_mem hn (num_mem hn k) (num_mem hn k)

theorem num_top (k : Nat) : Top (num k : M.V) := num_mem (Nat.le_refl _) k

theorem num_inj : {j k : Nat} → (num j : M.V) = num k → j = k
  | 0, 0, _ => rfl
  | 0, k + 1, h => by
    have : num k ∈ (num (k + 1) : M.V) := (mem_two (num_top k) (num_top k)).2 (.inl rfl)
    exact (not_mem_empty (h.symm ▸ this : num k ∈ (num 0 : M.V))).elim
  | j + 1, 0, h => by
    have : num j ∈ (num (j + 1) : M.V) := (mem_two (num_top j) (num_top j)).2 (.inl rfl)
    exact (not_mem_empty (h ▸ this : num j ∈ (num 0 : M.V))).elim
  | j + 1, k + 1, h => by
    have h1 : num j ∈ (num (k + 1) : M.V) := h ▸ (mem_two (num_top j) (num_top j)).2 (.inl rfl)
    exact congrArg _ (num_inj (((mem_two (num_top k) (num_top k)).1 h1).elim id id))

/-- Constructor number `k` applied to the fields `vs`. -/
def IsData (k : Nat) (vs : List M.V) (z : M.V) : Prop :=
  (∃ y ∈ (num k : M.V), z = pair (num 0) y) ∨ ∃ i x, vs[i]? = some x ∧ ∃ y ∈ x, z = pair (num (i + 1)) y

noncomputable def data (k : Nat) (vs : List M.V) : M.V := coll (IsData k vs)

theorem small_data (hn : n ≤ M.N) {k : Nat} {vs : List M.V} (h : ∀ x ∈ vs, x ∈ M.W n) :
    Small n (IsData k vs) := by
  refine Small.or hn (small_bUnion hn (num_mem hn k) (F := fun y z => z = pair (num 0) y)
    (fun y hy => small_one hn (pair_mem hn (num_mem hn 0) (mem_trans hn hy (num_mem hn k)))) fun _ h => h) ?_
  refine small_iUnion hn fun i => ?_
  by_cases hi : ∃ x, vs[i]? = some x
  · obtain ⟨x, hx⟩ := hi
    have hW := h x (List.mem_of_getElem? hx)
    refine small_bUnion hn hW (F := fun y z => z = pair (num (i + 1)) y)
      (fun y hy => small_one hn (pair_mem hn (num_mem hn _) (mem_trans hn hy hW))) ?_
    rintro z ⟨x', hx', y, hy, rfl⟩
    cases hx.symm.trans hx'
    exact ⟨y, hy, rfl⟩
  · exact (small_empty hn).sub hn fun z ⟨x, hx, _⟩ => hi ⟨x, hx⟩

theorem data_mem (hn : n ≤ M.N) {k : Nat} {vs : List M.V} (h : ∀ x ∈ vs, x ∈ M.W n) :
    data k vs ∈ M.W n := (small_data hn h).coll_mem

section
variable {k : Nat} {vs : List M.V} (h : ∀ x ∈ vs, Top x)
include h

theorem mem_data {z : M.V} : z ∈ data k vs ↔ IsData k vs z := (small_data (Nat.le_refl _) h).mem

theorem data_top : Top (data k vs) := data_mem (Nat.le_refl _) h

theorem ap_data_zero : ap (data k vs) (num 0) = num k := by
  refine ext' fun y => (mem_ap (data_top h) (num_top 0)).trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨ty, hy⟩
    rcases (mem_data h).1 hy with ⟨y', hy', e⟩ | ⟨i, x, hx, y', hy', e⟩
    · exact (pair_inj (num_top 0) ty (num_top 0) (.of_mem hy' (num_top k)) e).2 ▸ hy'
    · have := num_inj (pair_inj (num_top 0) ty (num_top _) (.of_mem hy' (h x (List.mem_of_getElem? hx))) e).1
      omega
  · exact ⟨.of_mem hy (num_top k), (mem_data h).2 (.inl ⟨y, hy, rfl⟩)⟩

theorem ap_data_succ {i : Nat} {x : M.V} (hx : vs[i]? = some x) : ap (data k vs) (num (i + 1)) = x := by
  have hW := h x (List.mem_of_getElem? hx)
  refine ext' fun y => (mem_ap (data_top h) (num_top _)).trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨ty, hy⟩
    rcases (mem_data h).1 hy with ⟨y', hy', e⟩ | ⟨j, x', hx', y', hy', e⟩
    · have := num_inj (pair_inj (num_top _) ty (num_top 0) (.of_mem hy' (num_top k)) e).1
      omega
    · obtain ⟨e1, rfl⟩ := pair_inj (num_top _) ty (num_top _) (.of_mem hy' (h x' (List.mem_of_getElem? hx'))) e
      cases num_inj e1
      cases hx.symm.trans hx'
      exact hy'
  · exact ⟨.of_mem hy hW, (mem_data h).2 (.inr ⟨i, x, hx, y, hy, rfl⟩)⟩
end

theorem data_inj {k k' : Nat} {vs vs' : List M.V} (h : ∀ x ∈ vs, Top x) (h' : ∀ x ∈ vs', Top x)
    (e : data k vs = data k' vs') : k = k' ∧ (vs.length = vs'.length → vs = vs') := by
  refine ⟨num_inj ((ap_data_zero h).symm.trans (e ▸ ap_data_zero h')), fun hl => ?_⟩
  refine List.ext_getElem hl fun i h1 h2 => ?_
  exact (ap_data_succ h (List.getElem?_eq_getElem h1)).symm.trans
    (e ▸ ap_data_succ h' (List.getElem?_eq_getElem h2))

/-! ### Closed sets of traces -/

structure Closed (S : M.V) : Prop where
  num : ∀ k, num k ∈ S
  trans : ∀ x ∈ S, ∀ y ∈ x, y ∈ S
  pair : ∀ x ∈ S, ∀ y ∈ S, Raw.pair x y ∈ S

theorem Closed.of_pair {S x y : M.V} (h : Closed S) (hx : Top x) (hy : Top y) (hp : Raw.pair x y ∈ S) :
    x ∈ S ∧ y ∈ S := by
  have k : Top (kpair x y) := kpair_mem (Nat.le_refl _) hx hy
  have h1 := h.trans _ hp _ ((mem_two Top.empty (Top.empty.two k)).2 (.inr rfl))
  have h2 := h.trans _ h1 _ ((mem_two Top.empty k).2 (.inr rfl))
  have h3 := h.trans _ h2 _ ((mem_two (hx.two hx) (hx.two hy)).2 (.inr rfl))
  exact ⟨h.trans _ h3 _ ((mem_two hx hy).2 (.inl rfl)), h.trans _ h3 _ ((mem_two hx hy).2 (.inr rfl))⟩

theorem exists_closed {n : Nat} (hn : n ≤ M.N) {D : M.V → Prop} (hD : Small n D) :
    ∃ S ∈ M.W n, Closed S ∧ ∀ x, D x → x ∈ S := by
  let step (S : M.V) : M.V := coll fun z =>
    (z ∈ S ∨ ∃ x ∈ S, z ∈ x) ∨ ∃ x ∈ S, ∃ y ∈ S, z = pair x y
  have hs {S : M.V} (hS : S ∈ M.W n) : Small n fun z =>
      (z ∈ S ∨ ∃ x ∈ S, z ∈ x) ∨ ∃ x ∈ S, ∃ y ∈ S, z = pair x y :=
    ((mem_W_iff.1 hS).or hn (small_bUnion hn hS (F := fun x z => z ∈ x)
      (fun x hx => mem_W_iff.1 (mem_trans hn hx hS)) fun _ h => h)).or hn
      (small_Lam (f := fun _ => S) hn hS fun _ _ => hS)
  have h0 := hD.or hn (small_nat hn (num_mem hn))
  let T (k : Nat) : M.V := k.rec (coll fun z => D z ∨ ∃ k, z = num k) fun _ S => step S
  have hT (k : Nat) : T k ∈ M.W n := by
    induction k with
    | zero => exact h0.coll_mem
    | succ k ih => exact (hs ih).coll_mem
  have hU := small_iUnion hn fun k => mem_W_iff.1 (hT k)
  have up {k m : Nat} (hkm : k ≤ m) {x : M.V} (hx : x ∈ T k) : x ∈ T m := by
    induction hkm with
    | refl => exact hx
    | step _ ih => exact (hs (hT _)).mem.2 (.inl (.inl ih))
  refine ⟨_, hU.coll_mem, ⟨fun k => hU.mem.2 ⟨0, h0.mem.2 (.inr ⟨k, rfl⟩)⟩, fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩, fun x hx => hU.mem.2 ⟨0, h0.mem.2 (.inl hx)⟩⟩
  · obtain ⟨k, hk⟩ := hU.mem.1 hx
    exact hU.mem.2 ⟨k + 1, (hs (hT k)).mem.2 (.inl (.inr ⟨x, hk, hy⟩))⟩
  · obtain ⟨k, hk⟩ := hU.mem.1 hx
    obtain ⟨m, hm⟩ := hU.mem.1 hy
    exact hU.mem.2 ⟨Nat.max k m + 1, (hs (hT _)).mem.2 (.inr ⟨x, up (Nat.le_max_left ..) hk, y,
      up (Nat.le_max_right ..) hm, rfl⟩)⟩

theorem Closed.single {S x : M.V} (h : Closed S) (hx : Top x) (hxS : x ∈ S) : two x x ∈ S := by
  have k : Top (kpair x x) := kpair_mem (Nat.le_refl _) hx hx
  have h1 := h.trans _ (h.pair _ hxS _ hxS) _ ((mem_two Top.empty (Top.empty.two k)).2 (.inr rfl))
  exact h.trans _ (h.trans _ h1 _ ((mem_two Top.empty k).2 (.inr rfl))) _ ((mem_two (hx.two hx) (hx.two hx)).2 (.inl rfl))

end Raw
end OwnTheory
