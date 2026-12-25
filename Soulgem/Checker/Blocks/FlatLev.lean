module

public import Soulgem.Theory.Blocks.Unnest

/-! Levels are stored without repetition: equal levels are the same entry. Cells of an entry: 0 kind (0 zero, 1
parameter, 2 successor, 3 `max`, 4 `imax`), 1 2 parts, 3 larger part, 4 5 base and offset, 6 is positive, 7 has a
parameter. -/

@[expose] public section

namespace Soulgem

namespace LevTab

variable (nm : Nat → Name) (b : Nat → Nat) (z : Nat)

abbrev at_ (i k : Nat) : Nat := b (z + 8 * i + k)

def lev (i : Nat) : RawLevel :=
  let p := if h : at_ b z i 1 < i then lev (at_ b z i 1) else .zero
  let q := if h : at_ b z i 2 < i then lev (at_ b z i 2) else .zero
  match at_ b z i 0 with
  | 0 => .zero
  | 1 => .param (nm (at_ b z i 1))
  | 2 => .succ p
  | 3 => .max p q
  | _ => .imax p q
termination_by i

def key (i : Nat) : Nat := ((at_ b z i 3 * 8 + at_ b z i 0) * 2 ^ 32 + at_ b z i 1) * 2 ^ 32 + at_ b z i 2

structure Node (i : Nat) : Prop where
  kind : at_ b z i 0 < 5
  first : 1 < at_ b z i 0 → at_ b z i 1 < i
  second : 2 < at_ b z i 0 → at_ b z i 2 < i
  none : at_ b z i 0 < 3 → at_ b z i 2 = 0
  zero : at_ b z i 0 = 0 → at_ b z i 1 = 0
  low : at_ b z i 0 < 2 → at_ b z i 3 = 0
  high : 1 < at_ b z i 0 → at_ b z i 1 ≤ at_ b z i 3 ∧ at_ b z i 2 ≤ at_ b z i 3 ∧ (at_ b z i 3 = at_ b z i 1 ∨ at_ b z i 3 = at_ b z i 2)

structure Attr (i : Nat) : Prop where
  base : (at_ b z i 4, at_ b z i 5) = if at_ b z i 0 = 2 then (at_ b z (at_ b z i 1) 4, at_ b z (at_ b z i 1) 5 + 1) else (i, 0)
  positive : at_ b z i 6 ≠ 0 ↔ at_ b z i 0 = 2 ∨ at_ b z i 0 = 3 ∧ (at_ b z (at_ b z i 1) 6 ≠ 0 ∨ at_ b z (at_ b z i 2) 6 ≠ 0) ∨
    at_ b z i 0 = 4 ∧ at_ b z (at_ b z i 2) 6 ≠ 0
  param : at_ b z i 7 ≠ 0 ↔ at_ b z i 0 = 1 ∨ at_ b z i 0 = 2 ∧ at_ b z (at_ b z i 1) 7 ≠ 0 ∨
    2 < at_ b z i 0 ∧ (at_ b z (at_ b z i 1) 7 ≠ 0 ∨ at_ b z (at_ b z i 2) 7 ≠ 0)

structure Ok (n : Nat) : Prop where
  pos : 0 < n
  zero : at_ b z 0 0 = 0
  node : ∀ i < n, Node b z i
  attr : ∀ i < n, Attr b z i
  sorted : ∀ i, i + 1 < n → key b z i < key b z (i + 1)

variable {nm b z} {n i j : Nat}

theorem lev_zero (h : at_ b z i 0 = 0) : lev nm b z i = .zero := by rw [lev, h]; rfl
theorem lev_param (h : at_ b z i 0 = 1) : lev nm b z i = .param (nm (at_ b z i 1)) := by rw [lev, h]; rfl
theorem lev_succ (h : at_ b z i 0 = 2) (h1 : at_ b z i 1 < i) : lev nm b z i = .succ (lev nm b z (at_ b z i 1)) := by rw [lev, h]; simp only [h1, dite_true]
theorem lev_max (h : at_ b z i 0 = 3) (h1 : at_ b z i 1 < i) (h2 : at_ b z i 2 < i) :
    lev nm b z i = .max (lev nm b z (at_ b z i 1)) (lev nm b z (at_ b z i 2)) := by rw [lev, h]; simp only [h1, h2, dite_true]
theorem lev_imax (h : at_ b z i 0 = 4) (h1 : at_ b z i 1 < i) (h2 : at_ b z i 2 < i) :
    lev nm b z i = .imax (lev nm b z (at_ b z i 1)) (lev nm b z (at_ b z i 2)) := by rw [lev, h]; simp only [h1, h2, dite_true]

theorem Ok.cases (T : Ok b z n) (hi : i < n) :
    (at_ b z i 0 = 0 ∧ lev nm b z i = .zero) ∨ (at_ b z i 0 = 1 ∧ lev nm b z i = .param (nm (at_ b z i 1))) ∨
    (at_ b z i 0 = 2 ∧ at_ b z i 1 < i ∧ lev nm b z i = .succ (lev nm b z (at_ b z i 1))) ∨
    (at_ b z i 0 = 3 ∧ (at_ b z i 1 < i ∧ at_ b z i 2 < i) ∧ lev nm b z i = .max (lev nm b z (at_ b z i 1)) (lev nm b z (at_ b z i 2))) ∨
    (at_ b z i 0 = 4 ∧ (at_ b z i 1 < i ∧ at_ b z i 2 < i) ∧ lev nm b z i = .imax (lev nm b z (at_ b z i 1)) (lev nm b z (at_ b z i 2))) := by
  have N := T.node i hi
  have h0 := N.kind
  by_cases k0 : at_ b z i 0 = 0
  · exact .inl ⟨k0, lev_zero k0⟩
  by_cases k1 : at_ b z i 0 = 1
  · exact .inr (.inl ⟨k1, lev_param k1⟩)
  have p := N.first (by omega)
  by_cases k2 : at_ b z i 0 = 2
  · exact .inr (.inr (.inl ⟨k2, p, lev_succ k2 p⟩))
  have q := N.second (by omega)
  by_cases k3 : at_ b z i 0 = 3
  · exact .inr (.inr (.inr (.inl ⟨k3, ⟨p, q⟩, lev_max k3 p q⟩)))
  · have k4 : at_ b z i 0 = 4 := by omega
    exact .inr (.inr (.inr (.inr ⟨k4, ⟨p, q⟩, lev_imax k4 p q⟩)))

theorem Ok.key_lt (T : Ok b z n) (hj : j < n) (h : i < j) : key b z i < key b z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Nat.lt_trans (ih (by omega) h) (T.sorted j hj)
    · exact T.sorted i hj

theorem Ok.same_cells (T : Ok b z n) (hi : i < n) (hj : j < n) (h0 : at_ b z i 0 = at_ b z j 0) (h1 : at_ b z i 1 = at_ b z j 1) (h2 : at_ b z i 2 = at_ b z j 2) : i = j := by
  have h3 : at_ b z i 3 = at_ b z j 3 := by
    have Ni := T.node i hi; have Nj := T.node j hj
    by_cases hk : at_ b z i 0 < 2
    · rw [Ni.low hk, Nj.low (h0 ▸ hk)]
    · have a := Ni.high (by omega); have c := Nj.high (by omega); omega
  have h : key b z i = key b z j := by simp only [key, h0, h1, h2, h3]
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · have := T.key_lt hj h'; omega
  · exact h'
  · have := T.key_lt hi h'; omega

theorem Ok.inj (T : Ok b z n) (hn : Function.Injective nm) : ∀ {i j : Nat}, i < n → j < n → lev nm b z i = lev nm b z j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j hi hj h
    have Ni := T.node i hi; have Nj := T.node j hj
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩ <;>
      rcases T.cases (nm := nm) hj with ⟨a', e'⟩ | ⟨a', e'⟩ | ⟨a', p', e'⟩ | ⟨a', ⟨p', q'⟩, e'⟩ | ⟨a', ⟨p', q'⟩, e'⟩ <;>
      rw [e, e'] at h <;> first | (cases h; done) | skip
    · exact T.same_cells hi hj (a.trans a'.symm) ((Ni.zero a).trans (Nj.zero a').symm) ((Ni.none (by omega)).trans (Nj.none (by omega)).symm)
    · exact T.same_cells hi hj (a.trans a'.symm) (hn (by injection h)) ((Ni.none (by omega)).trans (Nj.none (by omega)).symm)
    · exact T.same_cells hi hj (a.trans a'.symm) (ih _ p (by omega) (by omega) (by injection h)) ((Ni.none (by omega)).trans (Nj.none (by omega)).symm)
    all_goals
      injection h with h1 h2
      exact T.same_cells hi hj (a.trans a'.symm) (ih _ p (by omega) (by omega) h1) (ih _ q (by omega) (by omega) h2)

theorem Ok.eq_iff (T : Ok b z n) (hn : Function.Injective nm) (hi : i < n) (hj : j < n) : lev nm b z i = lev nm b z j ↔ i = j := ⟨T.inj hn hi hj, fun h => h ▸ rfl⟩

theorem Ok.lev0 (T : Ok b z n) : lev nm b z 0 = .zero := lev_zero T.zero

theorem Ok.zero_iff (T : Ok b z n) (hn : Function.Injective nm) (hi : i < n) : lev nm b z i = .zero ↔ i = 0 := by
  rw [← T.lev0 (nm := nm)]; exact T.eq_iff hn hi T.pos

theorem Ok.base (T : Ok b z n) : ∀ {i : Nat}, i < n → at_ b z i 4 < n ∧ (lev nm b z i).base = (lev nm b z (at_ b z i 4), at_ b z i 5) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have A := (T.attr i hi).base
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, -, e⟩ | ⟨a, -, e⟩
    all_goals simp only [a, Prod.mk.injEq, ite_true, reduceIte, show ¬ (0 = 2) by decide, show ¬ (1 = 2) by decide, show ¬ (3 = 2) by decide, show ¬ (4 = 2) by decide] at A
    all_goals rw [A.1, A.2]
    · exact ⟨hi, by rw [e]; rfl⟩
    · exact ⟨hi, by rw [e]; rfl⟩
    · obtain ⟨h1, h2⟩ := ih _ p (by omega)
      exact ⟨h1, by rw [e, RawLevel.base, h2]⟩
    · exact ⟨hi, by rw [e]; rfl⟩
    · exact ⟨hi, by rw [e]; rfl⟩

theorem Ok.positive (T : Ok b z n) : ∀ {i : Nat}, i < n → ((lev nm b z i).positive = true ↔ at_ b z i 6 ≠ 0) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [(T.attr i hi).positive]
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩ <;> rw [e, a]
    · simp [RawLevel.positive]
    · simp [RawLevel.positive]
    · simp [RawLevel.positive]
    · simp [RawLevel.positive, ih _ p (by omega), ih _ q (by omega)]
    · simp [RawLevel.positive, ih _ q (by omega)]

theorem Ok.hasParam (T : Ok b z n) : ∀ {i : Nat}, i < n → ((lev nm b z i).hasParam = true ↔ at_ b z i 7 ≠ 0) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [(T.attr i hi).param]
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩ <;> rw [e, a]
    · simp [RawLevel.hasParam]
    · simp [RawLevel.hasParam]
    · simp [RawLevel.hasParam, ih _ p (by omega)]
    · simp [RawLevel.hasParam, ih _ p (by omega), ih _ q (by omega)]
    · simp [RawLevel.hasParam, ih _ p (by omega), ih _ q (by omega)]

variable (b z)

def PartOf (t u : Nat) : Prop := at_ b z t 0 = 3 ∧ (at_ b z t 1 = u ∨ at_ b z t 2 = u)

def MaxIs (r s t : Nat) : Prop :=
  t = 0 ∧ r = s ∨ t ≠ 0 ∧ ((s = 0 ∨ PartOf b z t s) ∧ r = t ∨ ¬ (s = 0 ∨ PartOf b z t s) ∧ (PartOf b z s t ∧ r = s ∨ ¬ PartOf b z s t ∧
    (at_ b z s 4 = at_ b z t 4 ∧ (at_ b z t 5 < at_ b z s 5 ∧ r = s ∨ ¬ at_ b z t 5 < at_ b z s 5 ∧ r = t) ∨
      at_ b z s 4 ≠ at_ b z t 4 ∧ at_ b z r 0 = 3 ∧ at_ b z r 1 = s ∧ at_ b z r 2 = t)))

def IMaxIs (o r s t : Nat) : Prop :=
  at_ b z t 6 ≠ 0 ∧ MaxIs b z r s t ∨ at_ b z t 6 = 0 ∧ ((t = 0 ∨ s = 0 ∨ s = o ∨ s = t) ∧ r = t ∨
    ¬ (t = 0 ∨ s = 0 ∨ s = o ∨ s = t) ∧ at_ b z r 0 = 4 ∧ at_ b z r 1 = s ∧ at_ b z r 2 = t)

variable {b z}

theorem Ok.hasPart (T : Ok b z n) (hn : Function.Injective nm) {t u : Nat} (ht : t < n) (hu : u < n) :
    ((lev nm b z t).hasPart (lev nm b z u) = true ↔ PartOf b z t u) := by
  unfold PartOf
  rcases T.cases (nm := nm) ht with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩ <;> rw [e, a]
  all_goals simp [RawLevel.hasPart]
  rw [T.eq_iff hn (by omega) hu, T.eq_iff hn (by omega) hu]

theorem Ok.mkMax (T : Ok b z n) (hn : Function.Injective nm) {r s t : Nat} (hr : r < n) (hs : s < n) (ht : t < n) (h : MaxIs b z r s t) :
    lev nm b z r = (lev nm b z s).mkMax (lev nm b z t) := by
  obtain ⟨c1, c2⟩ := T.base (nm := nm) hs
  obtain ⟨d1, d2⟩ := T.base (nm := nm) ht
  unfold RawLevel.mkMax
  have g1 := T.zero_iff hn ht
  have g2 := or_congr (T.zero_iff hn hs) (T.hasPart hn ht hs)
  have g3 := T.hasPart hn hs ht
  have g4 : (lev nm b z s).base.1 = (lev nm b z t).base.1 ↔ at_ b z s 4 = at_ b z t 4 := by rw [c2, d2]; exact T.eq_iff hn c1 d1
  have g5 : (lev nm b z s).base.2 > (lev nm b z t).base.2 ↔ at_ b z t 5 < at_ b z s 5 := by rw [c2, d2]
  rcases h with ⟨h1, h'⟩ | ⟨h1, ⟨h2, h'⟩ | ⟨h2, ⟨h3, h'⟩ | ⟨h3, ⟨h4, ⟨h5, h'⟩ | ⟨h5, h'⟩⟩ | ⟨h4, h5, h6, h7⟩⟩⟩⟩
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_left (g1.mpr h1)])
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_right (mt g1.mp h1), ite_eq_left (g2.mpr h2)])
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_right (mt g1.mp h1), ite_eq_right (mt g2.mp h2), ite_eq_left (g3.mpr h3)])
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_right (mt g1.mp h1), ite_eq_right (mt g2.mp h2), ite_eq_right (mt g3.mp h3), ite_eq_left (g4.mpr h4), ite_eq_left (g5.mpr h5)])
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_right (mt g1.mp h1), ite_eq_right (mt g2.mp h2), ite_eq_right (mt g3.mp h3), ite_eq_left (g4.mpr h4), ite_eq_right (mt g5.mp h5)])
  · rw [ite_eq_right (mt g1.mp h1), ite_eq_right (mt g2.mp h2), ite_eq_right (mt g3.mp h3), ite_eq_right (mt g4.mp h4)]
    have N := T.node r hr
    rw [lev_max h5 (N.first (by omega)) (N.second (by omega)), h6, h7]

theorem Ok.mkIMax (T : Ok b z n) (hn : Function.Injective nm) {o r s t : Nat} (ho : o < n) (hr : r < n) (hs : s < n) (ht : t < n)
    (h1 : at_ b z o 0 = 2 ∧ at_ b z o 1 = 0) (h : IMaxIs b z o r s t) : lev nm b z r = (lev nm b z s).mkIMax (lev nm b z t) := by
  have e1 : lev nm b z o = .succ .zero := by
    rw [lev_succ h1.1 ((T.node o ho).first (by omega)), h1.2, T.lev0]
  unfold RawLevel.mkIMax
  have g1 := T.positive (nm := nm) ht
  have g2 := or_congr (T.zero_iff hn ht) (or_congr (T.zero_iff hn hs) (or_congr (T.eq_iff hn hs ho) (T.eq_iff hn hs ht)))
  rw [e1] at g2
  rcases h with ⟨h2, h3⟩ | ⟨h2, ⟨h3, h'⟩ | ⟨h3, h5, h6, h7⟩⟩
  · rw [ite_eq_left (g1.mpr h2)]; exact T.mkMax hn hr hs ht h3
  · exact (congrArg (lev nm b z) h').trans (by rw [ite_eq_right (mt g1.mp (fun h => h h2)), ite_eq_left (g2.mpr h3)])
  · rw [ite_eq_right (mt g1.mp (fun h => h h2)), ite_eq_right (mt g2.mp h3)]
    have N := T.node r hr
    rw [lev_imax h5 (N.first (by omega)) (N.second (by omega)), h6, h7]

def PutStep (b : Nat → Nat) (z n o p c : Nat) (A B : Nat → Nat) (i : Nat) : Prop :=
  let r := b (p + i); let x := at_ b z i 1; let y := at_ b z i 2
  r < n → if at_ b z i 7 = 0 ∨ c = 0 then r = i else
    if at_ b z i 0 = 1 then ∃ k < c, A k = x ∧ B k = r else
    b (p + x) < n ∧ if at_ b z i 0 = 2 then at_ b z r 0 = 2 ∧ at_ b z r 1 = b (p + x) else
    b (p + y) < n ∧ if at_ b z i 0 = 3 then MaxIs b z r (b (p + x)) (b (p + y)) else IMaxIs b z o r (b (p + x)) (b (p + y))

theorem subst_param {ps : List Name} {ls : List RawLevel} (hl : ls.length = ps.length) (hp : ps.Nodup) {k : Nat} {a : Name} {l : RawLevel} (h1 : ps[k]? = some a) (h2 : ls[k]? = some l) :
    (RawLevel.param a).subst ps ls = l := by
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  simp only [RawLevel.subst, hp.idxOf_getElem k h3, List.getD_eq_getElem?_getD, h2, Option.getD_some]

theorem Ok.put (T : Ok b z n) (hn : Function.Injective nm) {o p c : Nat} {A B : Nat → Nat} {ps : List Name} {ls : List RawLevel} (ho : o < n)
    (h1 : at_ b z o 0 = 2 ∧ at_ b z o 1 = 0) (hp : ps.length = c) (hl : ls.length = c) (nd : ps.Nodup) (hA : ∀ k < c, ps[k]? = some (nm (A k)))
    (hB : ∀ k < c, ls[k]? = some (lev nm b z (B k))) (H : ∀ i < n, PutStep b z n o p c A B i) :
    ∀ {i : Nat}, i < n → b (p + i) < n → lev nm b z (b (p + i)) = (lev nm b z i).put ps ls := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hr
    have S := H i hi hr
    have hc : ls ≠ [] ↔ c ≠ 0 := by rw [← hl, Ne, ← List.length_eq_zero_iff]
    by_cases h0 : at_ b z i 7 = 0 ∨ c = 0
    · rw [ite_eq_left h0] at S
      unfold RawLevel.put
      rw [ite_eq_right (by rw [T.hasParam hi, hc]; omega), S]
    rw [ite_eq_right h0] at S
    unfold RawLevel.put
    rw [ite_eq_left (by rw [T.hasParam hi, hc]; omega)]
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩
    · have := (T.attr i hi).param.mp (by omega); omega
    · rw [ite_eq_left a] at S
      obtain ⟨k, hk, s1, s2⟩ := S
      rw [e]
      exact (subst_param (hl.trans hp.symm) nd (s1 ▸ hA k hk) (s2 ▸ hB k hk)).symm
    · rw [ite_eq_right (by omega)] at S
      obtain ⟨s1, s2⟩ := S
      rw [ite_eq_left a] at s2
      rw [e, lev_succ s2.1 ((T.node _ hr).first (by omega)), s2.2, ih _ p (by omega) s1]
    · rw [ite_eq_right (by omega)] at S
      obtain ⟨s1, s2⟩ := S
      rw [ite_eq_right (by omega)] at s2
      obtain ⟨s2, s3⟩ := s2
      rw [ite_eq_left a] at s3
      rw [e]; dsimp only
      rw [← ih _ p (by omega) s1, ← ih _ q (by omega) s2]
      exact T.mkMax hn hr s1 s2 s3
    · rw [ite_eq_right (by omega)] at S
      obtain ⟨s1, s2⟩ := S
      rw [ite_eq_right (by omega)] at s2
      obtain ⟨s2, s3⟩ := s2
      rw [ite_eq_right (by omega)] at s3
      rw [e]; dsimp only
      rw [← ih _ p (by omega) s1, ← ih _ q (by omega) s2]
      exact T.mkIMax hn ho hr s1 s2 h1 s3

end LevTab

end Soulgem
