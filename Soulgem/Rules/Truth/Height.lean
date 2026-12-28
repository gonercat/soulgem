module

public import Soulgem.Rules.Truth.SetModel

/-! One more universe: a model in `Type u` with `N + 1` universes gives one in `Type (u + 1)` with `N + 2`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

universe u

/-- `w` is a Grothendieck universe closed under countable families, for all functions and predicates of Lean. -/
structure IsUniv {V : Type u} (mem : V → V → Prop) (w : V) : Prop where
  trans : ∀ {x y}, mem x y → mem y w → mem x w
  power : ∀ {a}, mem a w → ∃ p, mem p w ∧ ∀ x, mem x p ↔ ∀ z, mem z x → mem z a
  repl : ∀ {a} (f : V → V) (C : V → Prop), mem a w → (∀ x, mem x a → mem (f x) w) →
    (∀ y, C y → ∃ x, mem x a ∧ mem y (f x)) → ∃ b, mem b w ∧ ∀ y, mem y b ↔ C y
  count : ∀ f : Nat → V, (∀ k, mem (f k) w) → ∃ b, mem b w ∧ ∀ y, mem y b ↔ ∃ k, y = f k

namespace ZSet

/-! ### All sets over `Type u` together are closed -/

theorem exists_range {ι : Type u} (g : ι → ZSet.{u}) : ∃ b : ZSet.{u}, ∀ y, Mem y b ↔ ∃ i, y = g i := by
  have h i : ∃ x : PSet.{u}, g i = Quotient.mk _ x := Quotient.inductionOn (g i) fun x => ⟨x, rfl⟩
  refine ⟨Quotient.mk _ (.mk ι fun i => (h i).choose), fun y => ?_⟩
  induction y using Quotient.inductionOn with | _ y => ?_
  exact ⟨fun ⟨i, e⟩ => ⟨i, (Quotient.sound e).trans (h i).choose_spec.symm⟩,
    fun ⟨i, e⟩ => ⟨i, Quotient.exact (e.trans (h i).choose_spec)⟩⟩

theorem exists_index (a : ZSet.{u}) : ∃ (ι : Type u) (g : ι → ZSet.{u}), ∀ y, Mem y a ↔ ∃ i, y = g i := by
  induction a using Quotient.inductionOn with | _ a => ?_
  obtain ⟨α, f⟩ := a
  refine ⟨α, fun i => Quotient.mk _ (f i), fun y => ?_⟩
  induction y using Quotient.inductionOn with | _ y => ?_
  exact ⟨fun ⟨i, e⟩ => ⟨i, Quotient.sound e⟩, fun ⟨i, e⟩ => ⟨i, Quotient.exact e⟩⟩

theorem all_power (a : ZSet.{u}) : ∃ p : ZSet.{u}, ∀ x, Mem x p ↔ ∀ z, Mem z x → Mem z a := by
  obtain ⟨ι, g, h⟩ := exists_index a
  have h1 (s : ι → Prop) := exists_range fun i : {i // s i} => g i.1
  obtain ⟨p, hp⟩ := exists_range fun s : ι → Prop => (h1 s).choose
  refine ⟨p, fun x => (hp x).trans ⟨?_, fun hx => ⟨fun i => Mem (g i) x, ext fun z => ?_⟩⟩⟩
  · rintro ⟨s, rfl⟩ z hz
    obtain ⟨i, rfl⟩ := ((h1 s).choose_spec z).1 hz
    exact (h _).2 ⟨i.1, rfl⟩
  · refine Iff.trans ?_ ((h1 _).choose_spec z).symm
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (h z).1 (hx z hz); exact ⟨⟨i, hz⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2

theorem all_repl (a : ZSet.{u}) (f : ZSet.{u} → ZSet.{u}) (C : ZSet.{u} → Prop) (hC : ∀ y, C y → ∃ x, Mem x a ∧ Mem y (f x)) :
    ∃ b : ZSet.{u}, ∀ y, Mem y b ↔ C y := by
  obtain ⟨ι, g, h⟩ := exists_index a
  have h1 (i : ι) := exists_index (f (g i))
  obtain ⟨b, hb⟩ := exists_range fun s : (i : ι) × {k : (h1 i).choose // C ((h1 i).choose_spec.choose k)} =>
    (h1 s.1).choose_spec.choose s.2.1
  refine ⟨b, fun y => (hb y).trans ⟨fun ⟨s, e⟩ => e ▸ s.2.2, fun hy => ?_⟩⟩
  obtain ⟨x, hx, hxy⟩ := hC y hy
  obtain ⟨i, rfl⟩ := (h x).1 hx
  obtain ⟨k, rfl⟩ := ((h1 i).choose_spec.choose_spec y).1 hxy
  exact ⟨⟨i, k, hy⟩, rfl⟩

theorem not_all (x : ZSet.{u}) : ¬ ∀ z, Mem z x := fun h => by
  have key : ∀ y : ZSet.{u}, Acc Mem y → ¬ Mem y y := fun y hy => by
    induction hy with
    | intro y _ ih => exact fun h => ih y h h
  exact key x (found x) (h x)

/-! ### A point on top of all sets -/

/-- The sets over `Type u`, and one more set that contains them all. -/
def MemT : Option ZSet.{u} → Option ZSet.{u} → Prop
  | some x, some y => Mem x y
  | some _, none => True
  | none, _ => False

theorem memT_some {z : Option ZSet.{u}} {y : ZSet.{u}} : MemT z (some y) ↔ ∃ x, z = some x ∧ Mem x y := by
  cases z with
  | none => exact ⟨False.elim, nofun⟩
  | some z => exact ⟨fun h => ⟨z, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

theorem memT_none {z : Option ZSet.{u}} : MemT z none ↔ ∃ x, z = some x := by
  cases z with
  | none => exact ⟨False.elim, nofun⟩
  | some z => exact ⟨fun _ => ⟨z, rfl⟩, fun _ => trivial⟩

theorem memT_ext {x y : Option ZSet.{u}} (h : ∀ z, MemT z x ↔ MemT z y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (not_all y fun z => (h (some z)).1 trivial).elim
  | some x =>
    cases y with
    | none => exact (not_all x fun z => (h (some z)).2 trivial).elim
    | some y => exact congrArg some (ext fun z => h (some z))

theorem memT_acc : (x : Option ZSet.{u}) → Acc MemT x := by
  have h : ∀ x : ZSet.{u}, Acc MemT (some x) := fun x => by
    induction found x with
    | intro x _ ih => exact .intro _ fun z hz => by obtain ⟨y, rfl, hy⟩ := memT_some.1 hz; exact ih y hy
  intro x
  cases x with
  | some x => exact h x
  | none => exact .intro _ fun z hz => by obtain ⟨y, rfl⟩ := memT_none.1 hz; exact h y

theorem sub_some {x : Option ZSet.{u}} {a : ZSet.{u}} (h : ∀ z, MemT z x → MemT z (some a)) : ∃ y, x = some y := by
  cases x with
  | some x => exact ⟨x, rfl⟩
  | none => exact (not_all a fun z => h (some z) trivial).elim

theorem isUniv_top : IsUniv MemT.{u} none where
  trans {x y} h h' := by obtain ⟨y, rfl⟩ := memT_none.1 h'; obtain ⟨x, rfl, _⟩ := memT_some.1 h; trivial
  power {a} ha := by
    obtain ⟨a, rfl⟩ := memT_none.1 ha
    obtain ⟨p, hp⟩ := all_power a
    refine ⟨some p, trivial, fun x => ⟨fun h z hz => ?_, fun h => ?_⟩⟩
    · obtain ⟨x, rfl, hx⟩ := memT_some.1 h
      obtain ⟨z, rfl, hz⟩ := memT_some.1 hz
      exact (hp x).1 hx z hz
    · obtain ⟨x, rfl⟩ := sub_some h
      exact (hp x).2 fun z hz => h (some z) hz
  repl {a} f C ha hf hC := by
    obtain ⟨a, rfl⟩ := memT_none.1 ha
    obtain ⟨b, hb⟩ := all_repl a (fun x => (f (some x)).getD x) (fun y => C (some y)) fun y hy => by
      obtain ⟨x, hx, h⟩ := hC _ hy
      obtain ⟨x, rfl, hx'⟩ := memT_some.1 hx
      obtain ⟨w, hw⟩ := memT_none.1 (hf _ hx)
      rw [hw] at h
      exact ⟨x, hx', by rw [hw]; exact h⟩
    refine ⟨some b, trivial, fun y => ?_⟩
    cases y with
    | some y => exact hb y
    | none => exact ⟨False.elim, fun h => by obtain ⟨_, _, h⟩ := hC _ h; exact h⟩
  count f hf := by
    have h k := memT_none.1 (hf k)
    obtain ⟨b, hb⟩ := exists_range fun k : ULift.{u} Nat => (h k.down).choose
    refine ⟨some b, trivial, fun y => memT_some.trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨k, rfl⟩ := (hb x).1 hx
      exact ⟨k.down, (h k.down).choose_spec.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, (h k).choose_spec, (hb _).2 ⟨⟨k⟩, rfl⟩⟩

/-- A universe of sets stays one below the new point. -/
theorem isUniv_some {w : ZSet.{u}} (h : IsUniv Mem w) : IsUniv MemT (some w) where
  trans {x y} hx hy := by
    obtain ⟨y, rfl, hy⟩ := memT_some.1 hy
    obtain ⟨x, rfl, hx⟩ := memT_some.1 hx
    exact h.trans hx hy
  power {a} ha := by
    obtain ⟨a, rfl, ha⟩ := memT_some.1 ha
    obtain ⟨p, hpw, hp⟩ := h.power ha
    refine ⟨some p, hpw, fun x => ⟨fun h z hz => ?_, fun h => ?_⟩⟩
    · obtain ⟨x, rfl, hx⟩ := memT_some.1 h
      obtain ⟨z, rfl, hz⟩ := memT_some.1 hz
      exact (hp x).1 hx z hz
    · obtain ⟨x, rfl⟩ := sub_some h
      exact (hp x).2 fun z hz => h (some z) hz
  repl {a} f C ha hf hC := by
    obtain ⟨a, rfl, ha⟩ := memT_some.1 ha
    obtain ⟨b, hbw, hb⟩ := h.repl (fun x => (f (some x)).getD x) (fun y => C (some y)) ha
      (fun x hx => by obtain ⟨w, hw, h⟩ := memT_some.1 (hf (some x) hx); rw [hw]; exact h)
      fun y hy => by
        obtain ⟨x, hx, h⟩ := hC _ hy
        obtain ⟨x, rfl, hx'⟩ := memT_some.1 hx
        obtain ⟨w, hw, _⟩ := memT_some.1 (hf _ hx)
        rw [hw] at h
        exact ⟨x, hx', by rw [hw]; exact h⟩
    refine ⟨some b, hbw, fun y => ?_⟩
    cases y with
    | some y => exact hb y
    | none => exact ⟨False.elim, fun h => by obtain ⟨_, _, h⟩ := hC _ h; exact h⟩
  count f hf := by
    have h1 k := memT_some.1 (hf k)
    obtain ⟨b, hbw, hb⟩ := h.count (fun k => (h1 k).choose) fun k => (h1 k).choose_spec.2
    refine ⟨some b, hbw, fun y => memT_some.trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨k, rfl⟩ := (hb x).1 hx
      exact ⟨k, (h1 k).choose_spec.1.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, (h1 k).choose_spec.1, (hb _).2 ⟨k, rfl⟩⟩

end ZSet

/-- `k` nested universes among the sets over `Type u`. -/
structure Chain (k : Nat) where
  W : Nat → ZSet.{u}
  inhab : 0 < k → ∃ x, ZSet.Mem x (W 0)
  tower : ∀ {n}, n + 1 < k → ZSet.Mem (W n) (W (n + 1))
  univ : ∀ {n}, n < k → IsUniv ZSet.Mem (W n)

open ZSet in
/-- The point on top is one more universe, and it needs one more level of Lean. -/
def Chain.model {k : Nat} (c : Chain.{u} k) : Model.{u + 1} :=
  have hW {n : Nat} (_ : n ≤ k) : IsUniv MemT (if n < k then some (c.W n) else none) := by
    split
    · exact isUniv_some (c.univ ‹_›)
    · exact isUniv_top
  { V := Option ZSet.{u}
    mem := MemT
    N := k
    W := fun n => if n < k then some (c.W n) else none
    ext := memT_ext
    inhab := by
      by_cases h : 0 < k
      · obtain ⟨x, hx⟩ := c.inhab h
        exact ⟨some x, by rw [ite_eq_left h]; exact hx⟩
      · exact ⟨some (Quotient.mk _ (.mk PEmpty nofun)), by rw [ite_eq_right h]; trivial⟩
    tower := fun {n} hn => by
      rw [ite_eq_left hn]
      split
      · exact c.tower ‹_›
      · trivial
    trans := fun hn => (hW hn).trans
    power := fun hn => (hW hn).power
    repl := fun f C hn => (hW hn).repl f C
    count := fun f hn => (hW hn).count f
    found := fun _ => memT_acc _ }

/-! ### The sets of a model as sets over its type -/

namespace Collapse
variable (M : Model.{u})

/-- Membership below well-founded sets. -/
def Below (y x : M.V) : Prop := M.mem y x ∧ Acc M.mem x

theorem below_wf : WellFounded (Below M) := ⟨fun x => by
  have h : ∀ x, Acc M.mem x → Acc (Below M) x := fun x hx => by
    induction hx with
    | intro x _ ih => exact .intro _ fun y hy => ih y hy.1
  exact .intro _ fun y hy => h y (hy.2.inv hy.1)⟩

noncomputable def pset : M.V → PSet.{u} :=
  (below_wf M).fix fun x ih => .mk {y // Below M y x} fun y => ih y.1 y.2

theorem pset_eq (x : M.V) : pset M x = .mk {y // Below M y x} fun y => pset M y.1 := (below_wf M).fix_eq _ x

noncomputable def col (x : M.V) : ZSet.{u} := Quotient.mk _ (pset M x)

variable {M}

theorem mem_col {x : M.V} (h : Acc M.mem x) {z : ZSet.{u}} : ZSet.Mem z (col M x) ↔ ∃ y, M.mem y x ∧ z = col M y := by
  rw [col, pset_eq]
  induction z using Quotient.inductionOn with | _ z => ?_
  exact ⟨fun ⟨a, e⟩ => ⟨a.1, a.2.1, Quotient.sound e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy, h⟩, Quotient.exact e⟩⟩

theorem col_inj {x : M.V} (h : Acc M.mem x) : ∀ {y : M.V}, Acc M.mem y → col M x = col M y → x = y := by
  induction h with
  | intro x hx ih =>
    intro y hy e
    have hx' : Acc M.mem x := .intro _ hx
    refine M.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨z', h', e'⟩ := (mem_col hy).1 (e ▸ (mem_col hx').2 ⟨z, hz, rfl⟩)
      exact ih z hz (hy.inv h') e' ▸ h'
    · obtain ⟨z', h', e'⟩ := (mem_col hx').1 (e ▸ (mem_col hy).2 ⟨z, hz, rfl⟩)
      exact ih z' h' (hy.inv hz) e'.symm ▸ h'

section
variable {n : Nat} (hn : n ≤ M.N)
include hn

theorem acc_of_mem {x : M.V} (h : M.mem x (M.W n)) : Acc M.mem x := M.found (Raw.W_mono (Nat.le_refl _) hn h)

theorem acc_W : Acc M.mem (M.W n) := .intro _ fun _ => acc_of_mem hn

theorem mem_col_W {z : ZSet.{u}} : ZSet.Mem z (col M (M.W n)) ↔ ∃ y, M.mem y (M.W n) ∧ z = col M y := mem_col (acc_W hn)

omit hn in
theorem col_mem {x y : M.V} (hy : Acc M.mem y) (h : M.mem x y) : ZSet.Mem (col M x) (col M y) := (mem_col hy).2 ⟨x, h, rfl⟩

theorem isUniv_col : IsUniv ZSet.Mem (col M (M.W n)) where
  trans {x y} hx hy := by
    obtain ⟨y, hy', rfl⟩ := (mem_col_W hn).1 hy
    obtain ⟨x, hx', rfl⟩ := (mem_col (acc_of_mem hn hy')).1 hx
    exact (mem_col_W hn).2 ⟨x, M.trans hn hx' hy', rfl⟩
  power {a} ha := by
    replace ⟨a, ha, e⟩ := (mem_col_W hn).1 ha
    subst e
    obtain ⟨p, hp, h⟩ := M.power hn ha
    have ha' := acc_of_mem hn ha
    refine ⟨col M p, (mem_col_W hn).2 ⟨p, hp, rfl⟩, fun x => (mem_col (acc_of_mem hn hp)).trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩ z hz
      obtain ⟨z, hz', rfl⟩ := (mem_col (acc_of_mem hn (M.trans hn hx hp))).1 hz
      exact (mem_col ha').2 ⟨z, (h x).1 hx z hz', rfl⟩
    · obtain ⟨b, hb, h1⟩ := (Raw.mem_W_iff.1 ha).sub hn (D := fun y => M.mem y a ∧ ZSet.Mem (col M y) x) fun _ h => h.1
      refine ⟨b, (h b).2 fun z hz => ((h1 z).1 hz).1, ZSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_col ha').1 (hx z hz)
        exact (mem_col (acc_of_mem hn hb)).2 ⟨y, (h1 y).2 ⟨hy, hz⟩, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_col (acc_of_mem hn hb)).1 hz
        exact ((h1 y).1 hy).2
  repl {a} f C ha hf hC := by
    replace ⟨a, ha, e⟩ := (mem_col_W hn).1 ha
    subst e
    have ha' := acc_of_mem hn ha
    have h1 (x : M.V) : ∃ y, M.mem x a → M.mem y (M.W n) ∧ f (col M x) = col M y := by
      by_cases hx : M.mem x a
      · obtain ⟨y, hy⟩ := (mem_col_W hn).1 (hf _ ((mem_col ha').2 ⟨x, hx, rfl⟩))
        exact ⟨y, fun _ => hy⟩
      · exact ⟨x, fun h => (hx h).elim⟩
    have hC' {y : ZSet.{u}} (hy : C y) : ∃ x, M.mem x a ∧ ∃ z, M.mem z (h1 x).choose ∧ y = col M z := by
      obtain ⟨x, hx, hxy⟩ := hC y hy
      obtain ⟨x, hx', rfl⟩ := (mem_col ha').1 hx
      have h2 := (h1 x).choose_spec hx'
      rw [h2.2] at hxy
      exact ⟨x, hx', (mem_col (acc_of_mem hn h2.1)).1 hxy⟩
    obtain ⟨b, hb, h⟩ := M.repl (fun x => (h1 x).choose) (fun y => C (col M y) ∧ M.mem y (M.W n)) hn ha
      (fun x hx => ((h1 x).choose_spec hx).1) fun y hy => by
        obtain ⟨x, hx, z, hz, e⟩ := hC' hy.1
        have hz' := M.trans hn hz ((h1 x).choose_spec hx).1
        exact ⟨x, hx, col_inj (acc_of_mem hn hy.2) (acc_of_mem hn hz') e ▸ hz⟩
    refine ⟨col M b, (mem_col_W hn).2 ⟨b, hb, rfl⟩, fun y => (mem_col (acc_of_mem hn hb)).trans ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩; exact ((h y).1 hy).1
    · obtain ⟨x, hx, z, hz, rfl⟩ := hC' hy
      exact ⟨z, (h z).2 ⟨hy, M.trans hn hz ((h1 x).choose_spec hx).1⟩, rfl⟩
  count f hf := by
    have h1 k := (mem_col_W hn).1 (hf k)
    obtain ⟨b, hb, h⟩ := M.count (fun k => (h1 k).choose) hn fun k => (h1 k).choose_spec.1
    refine ⟨col M b, (mem_col_W hn).2 ⟨b, hb, rfl⟩, fun y => (mem_col (acc_of_mem hn hb)).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := (h y).1 hy
      exact ⟨k, (h1 k).choose_spec.2.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, (h _).2 ⟨k, rfl⟩, (h1 k).choose_spec.2⟩
end
end Collapse

open Collapse in
noncomputable def Model.chain (M : Model.{u}) : Chain.{u} (M.N + 1) where
  W n := col M (M.W n)
  inhab _ := M.inhab.elim fun _ hx => ⟨_, col_mem (acc_W (Nat.zero_le _)) hx⟩
  tower hn := col_mem (acc_W (Nat.le_of_lt_succ hn)) (M.tower (Nat.lt_of_succ_lt_succ hn))
  univ hn := isUniv_col (Nat.le_of_lt_succ hn)

/-- `Type u` holds a model of height at least `n`, that is with the universes `W 0, …, W n`. -/
def HasHeight (n : Nat) : Prop := ∃ M : Model.{u}, n ≤ M.N

theorem hasHeight_zero : HasHeight.{u + 1} 0 := ⟨(⟨fun _ => Quotient.mk _ (.mk PEmpty nofun), nofun, nofun, nofun⟩ : Chain.{u} 0).model, Nat.zero_le _⟩

/-- The generic step. -/
theorem HasHeight.succ {n : Nat} : HasHeight.{u} n → HasHeight.{u + 1} (n + 1)
  | ⟨M, h⟩ => ⟨M.chain.model, Nat.succ_le_succ h⟩

end OwnTheory
