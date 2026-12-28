module

public import Soulgem.Checker.Numbers.StrLit
public import Soulgem.Checker.Numbers.Mac
public import Soulgem.Checker.Blocks.FlatLevP

/-! Terms that differ at one place, and the values of the levels of the table. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem

def Tree.partAt : Tree → Nat → Option (Tree × Nat)
  | .app f a, t => some (if t = 0 then f else a, 0)
  | .lam A c, t | .pi A c, t => some (if t = 0 then (A, 0) else (c, 1))
  | .letE A v c, t => some (if t = 0 then (A, 0) else if t = 1 then (v, 0) else (c, 1))
  | .proj _ _ e, _ => some (e, 0)
  | _, _ => none

def Tree.walk : List Nat → Tree → Nat → Option (Tree × Nat)
  | [], u, d => some (u, d)
  | t :: ts, u, d => (u.partAt t).bind fun x => walk ts x.1 (d + x.2)

theorem Tree.walk_snoc {t : Nat} : ∀ {ts : List Nat} {u : Tree} {d : Nat}, walk (ts ++ [t]) u d = (walk ts u d).bind fun x => (x.1.partAt t).map fun y => (y.1, x.2 + y.2)
  | [], u, d => by simp only [List.nil_append, walk, Option.bind_some]; cases u.partAt t <;> rfl
  | s :: ts, u, d => by
    simp only [List.cons_append, walk]
    cases u.partAt s with
    | none => rfl
    | some x => exact walk_snoc

theorem Tree.partAt_reads {u p : Tree} {t d i : Nat} (h : u.partAt t = some (p, d)) (hr : p.reads (i + d)) : u.reads i := by
  cases u <;> simp only [partAt, Option.some.injEq, reduceCtorEq] at h
  case app => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case lam => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case pi => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case letE =>
    split at h
    · cases h; exact .inl hr
    · split at h <;> cases h; exacts [.inr (.inl hr), .inr (.inr hr)]
  case proj => cases h; exact hr

theorem Tree.walk_reads : ∀ {ts : List Nat} {u p : Tree} {d d' i : Nat}, walk ts u d = some (p, d') → p.reads (i + d') → u.reads (i + d)
  | [], _, _, _, _, _, h, hr => by cases h; exact hr
  | _ :: _, _, _, d, _, i, h, hr => by
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact partAt_reads h1 (by have := walk_reads h2 hr; rwa [← Nat.add_assoc] at this)

def Tree.kindOf : Tree → Nat
  | .app .. => 0
  | .lam .. => 1
  | .pi .. => 2
  | .bvar _ => 48
  | .sort _ => 49
  | .const .. => 50
  | .letE .. => 51
  | .proj .. => 52
  | .lit (.nat _) => 53
  | .lit (.str _) => 54
  | .lit (.bytes _) => 55
  | .atom .. => 99

/-- The terms differ at one place: a level by `R`; where they differ in shape, `S` holds there. -/
inductive Tree.Apart (R : RawLevel → RawLevel → Prop) (S : Tree → Tree → Prop) : Tree → Tree → Prop
  | part {t u t' u' : Tree} {i d d' : Nat} : t.partAt i = some (t', d) → u.partAt i = some (u', d') → Apart R S t' u' → Apart R S t u
  | kind {t u : Tree} : t.kindOf ≠ u.kindOf → S t u → Apart R S t u
  | bvar {i j : Nat} : i ≠ j → Apart R S (.bvar i) (.bvar j)
  | const {c c' : Name} {us us' : List RawLevel} : c ≠ c' → Apart R S (.const c us) (.const c' us')
  | level {c c' : Name} {us us' : List RawLevel} {k : Nat} {u v : RawLevel} : us[k]? = some u → us'[k]? = some v → R u v → Apart R S (.const c us) (.const c' us')
  | sort {u v : RawLevel} : R u v → Apart R S (.sort u) (.sort v)
  | nat {n k : Nat} : n ≠ k → Apart R S (.lit (.nat n)) (.lit (.nat k))
  | str {s t : String} : s ≠ t → Apart R S (.lit (.str s)) (.lit (.str t))
  | proj {c c' : Name} {i i' : Nat} {e e' : Tree} : c ≠ c' ∨ i ≠ i' → Apart R S (.proj c i e) (.proj c' i' e')

namespace Tree.Apart

variable {R : RawLevel → RawLevel → Prop} {S : Tree → Tree → Prop} {t u t' u' : Tree}

theorem ne (h : t.Apart R S u) (hR : ∀ a b, R a b → a ≠ b) : t ≠ u := by
  induction h with
  | part h1 h2 _ ih => rintro rfl; rw [h1] at h2; cases h2; exact ih rfl
  | kind h _ => exact fun e => h (congrArg _ e)
  | bvar h | nat h | str h => intro e; cases e; exact h rfl
  | const h => intro e; cases e; exact h rfl
  | level h1 h2 h => intro e; cases e; rw [h1] at h2; cases h2; exact hR _ _ h rfl
  | sort h => intro e; cases e; exact hR _ _ h rfl
  | proj h => intro e; cases e; exact h.elim (· rfl) (· rfl)

theorem walk : ∀ {ts : List Nat} {t u : Tree} {d d' x y : Nat}, Tree.walk ts t d = some (t', x) → Tree.walk ts u d' = some (u', y) → t'.Apart R S u' → t.Apart R S u
  | [], _, _, _, _, _, _, h, h', a => by cases h; cases h'; exact a
  | _ :: _, _, _, _, _, _, _, h, h', a => by
    obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h3, h4⟩ := Option.bind_eq_some_iff.mp h'
    exact .part h1 h3 (walk h2 h4 a)

end Tree.Apart

structure Tree.Clear (t u : Tree) : Prop where
  left : ∀ k A, t ≠ .atom k A
  right : ∀ k A, u ≠ .atom k A

/-- The terms differ by more than the spelling of levels. -/
abbrev Tree.Other : Tree → Tree → Prop := Tree.Apart (fun u v => ¬ LevelEq u v) Tree.Clear

/-- `U` is no type with a name in `ns` at `j` or fewer arguments, or one of these differs from `Ds i`, or a level from that in `ls`, by more than the spelling of levels. -/
def Tree.NotSelfAt (ns : Name → Prop) (ls : List RawLevel) (Ds : Nat → Tree) (j : Nat) (U : Tree) : Prop :=
  ∀ c us bs, U = (Tree.const c us).apps bs → bs.length ≤ j → ns c → (∃ (i : Nat) (a : Tree), bs[i]? = some a ∧ a.Other (Ds i)) ∨ (Tree.const c us).Other (.const c ls)

namespace LevTab

/-- The number at `W + i` is a value of level `i` of the table, if those of its parts are. -/
def Valued (b : Nat → Nat) (z W i : Nat) : Prop :=
  let k := at_ b z i 0; let w := b (W + i); let p := b (W + at_ b z i 1); let q := b (W + at_ b z i 2)
  k = 0 ∧ w = 0 ∨ k = 1 ∨ k = 2 ∧ w = p + 1 ∨ k = 4 ∧ q = 0 ∧ w = 0 ∨ (k = 3 ∨ k = 4 ∧ q ≠ 0) ∧ w = Nat.max p q

open Classical in
theorem Ok.values {nm : Nat → Name} {b : Nat → Nat} {z n W : Nat} (T : Ok b z n) (hn : Function.Injective nm) (h : ∀ i < n, Valued b z W i) :
    ∃ ν : Name → Nat, ∀ i < n, (lev nm b z i).at ν = b (W + i) := by
  refine ⟨fun c => if h : ∃ i < n, at_ b z i 0 = 1 ∧ lev nm b z i = .param c then b (W + h.choose) else 0, fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have v := h i hi
    simp only [Valued] at v
    rcases T.cases (nm := nm) hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, p, e⟩ | ⟨a, ⟨p, q⟩, e⟩ | ⟨a, ⟨p, q⟩, e⟩ <;> rw [e]
    · simp only [RawLevel.at]; omega
    · have x : ∃ j < n, at_ b z j 0 = 1 ∧ lev nm b z j = .param (nm (at_ b z i 1)) := ⟨i, hi, a, e⟩
      simp only [RawLevel.at, dite_eq_left x]
      rw [T.inj hn x.choose_spec.1 hi (x.choose_spec.2.2.trans e.symm)]
    · simp only [RawLevel.at, ih _ p (Nat.lt_trans p hi)]; omega
    · simp only [RawLevel.at, ih _ p (Nat.lt_trans p hi), ih _ q (Nat.lt_trans q hi)]
      rcases v with v | v | v | v | v <;> first | omega | exact v.2.symm
    · simp only [RawLevel.at, ih _ p (Nat.lt_trans p hi), ih _ q (Nat.lt_trans q hi)]
      rcases v with v | v | v | v | v
      · omega
      · omega
      · omega
      · rw [ite_eq_left v.2.1]; exact v.2.2.symm
      · rw [ite_eq_right (by omega)]; exact v.2.symm

theorem Ok.apart {nm : Nat → Name} {b : Nat → Nat} {z n W i j : Nat} (T : Ok b z n) (hn : Function.Injective nm) (h : ∀ i < n, Valued b z W i) (hi : i < n) (hj : j < n)
    (e : b (W + i) ≠ b (W + j)) : ¬ LevelEq (lev nm b z i) (lev nm b z j) := fun k => by
  obtain ⟨ν, hν⟩ := T.values hn h
  exact e (by rw [← hν i hi, ← hν j hj]; exact k ν)

end LevTab

namespace R.Blk

variable {Φ : Table} {m : Mem} {G : Ghost}

/-- The number that a node stands for. -/
def numAt (m : Mem) (w : Nat) : Nat := if w % 2 ^ 27 = 0 then idxOf w else digits (fun i => rd m .ld (idxOf w + i)) (w % 2 ^ 27)

theorem digits_ne {f g : Nat → Nat} (hf : ∀ i, f i < 2 ^ 32) (hg : ∀ i, g i < 2 ^ 32) : ∀ {n k : Nat}, k < n → f k ≠ g k → digits f n ≠ digits g n
  | n + 1, k, hk, h => fun e => by
    simp only [digits] at e
    have h1 := digits_lt hf n; have h2 := digits_lt hg n
    have e1 : f n = g n := by
      rcases Nat.lt_trichotomy (f n) (g n) with c | c | c
      · have := Nat.mul_le_mul_right ((2 ^ 32) ^ n) c; rw [Nat.succ_mul] at this; omega
      · exact c
      · have := Nat.mul_le_mul_right ((2 ^ 32) ^ n) c; rw [Nat.succ_mul] at this; omega
    have e2 : digits f n = digits g n := by rw [e1] at e; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact digits_ne hf hg hk h e2
    · exact h e1

theorem num_less {w w' : Nat} (h : w % 2 ^ 27 < w' % 2 ^ 27) (h1 : 1 < w' % 2 ^ 27 ∧ rd m .ld (idxOf w' + (w' % 2 ^ 27 - 1)) ≠ 0 ∨ w' % 2 ^ 27 = 1 ∧ idxOf w ≠ rd m .ld (idxOf w')) :
    numAt m w ≠ numAt m w' := by
  have lt : ∀ a i, rd m .ld (a + i) < 2 ^ 32 := fun a i => rd_lt m .ld _
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨n, hn⟩ : ∃ n, w' % 2 ^ 27 = n + 1 := ⟨w' % 2 ^ 27 - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel] at h2
    have big : (2 ^ 32) ^ n ≤ numAt m w' := by
      rw [numAt, ite_eq_right (by omega), hn, digits]
      have := Nat.mul_le_mul_right ((2 ^ 32) ^ n) (Nat.pos_of_ne_zero h2)
      simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.one_mul] at this; omega
    have pw : 2 ^ 32 ≤ (2 ^ 32) ^ n := by
      have := Nat.pow_le_pow_right (n := 2 ^ 32) (by decide) (show 1 ≤ n by omega); rwa [Nat.pow_one] at this
    have small : numAt m w < (2 ^ 32) ^ n := by
      rw [numAt]; split
      · have : idxOf w < 2 ^ 31 := Nat.mod_lt _ (by decide)
        omega
      · exact Nat.lt_of_lt_of_le (digits_lt (lt _) _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · rw [numAt, ite_eq_left (by omega), numAt, ite_eq_right (by omega), h1]
    simpa [digits] using h2

theorem node_num {B : Judge Φ} {t : Nat} {u : Tree} (h : NodeOk m G t u) (h1 : rd m .nd t / 2 ^ 58 = 53) : u = .lit (.nat (numAt m (rd m .nd t))) := by
  cases h <;> first | rfl | omega

theorem blob_ne {a a' n n' k : Nat} {s s' : String} (h : textTree m a n = .lit (.str s)) (h' : textTree m a' n' = .lit (.str s'))
    (hk : n ≠ n' ∨ k < n ∧ rd m .nb (a + k) % 2 ^ 8 ≠ rd m .nb (a' + k) % 2 ^ 8) : s ≠ s' := by
  have key : ∀ {a n : Nat} {s : String}, textTree m a n = .lit (.str s) → s.toUTF8.data.toList = blob m a n := fun {a n s} h => by
    unfold textTree at h
    split at h
    · next h1 => cases h; exact text_bytes h1
    · cases h
  rintro rfl
  have e := (key h).symm.trans (key h')
  have len := congrArg List.length e
  simp only [blob, List.length_map, List.length_range] at len
  subst len
  obtain ⟨k1, k2⟩ := hk.resolve_left (· rfl)
  have := congrArg (·[k]?) e
  simp only [blob, List.getElem?_map, List.getElem?_range k1, Option.map_some, Option.some.injEq] at this
  exact k2 (by simpa using congrArg UInt8.toNat this)

end R.Blk

end Soulgem
