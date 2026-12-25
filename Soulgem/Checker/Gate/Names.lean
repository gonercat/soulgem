module

public import Soulgem.Checker.Gate.Loop

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### Arrays and locals

Array 64 has the strings of the names. For the name with number `i`: 60 its prefix, 61 its kind (0 a
string, 1 a number), 62 where the string starts, 63 the length of the string or the number.
From the search: 68 the names in increasing order, 65 the place of a name in it, 67 the constant with
that name. 66 has the name of each constant. Local 100 is the number of names, 107 of constants. -/

def bytesLess : Stmt :=
  .set 104 (.peek 62 (v 102)) ;; .set 105 (.peek 62 (v 103)) ;; .set 106 (.lit 0) ;;
  .loop (.peek 63 (v 102)) (.and (.lt (v 106) (.peek 63 (v 102)))
      (.eq (.peek 64 (.add (v 104) (v 106))) (.peek 64 (.add (v 105) (v 106))))) (inc 106) ;;
  need (.and (.lt (v 106) (.peek 63 (v 102)))
    (.lt (.peek 64 (.add (v 104) (v 106))) (.peek 64 (.add (v 105) (v 106)))))

def byField (a : Nat) (s : Stmt) : Stmt :=
  .ite (.lt (.peek a (v 102)) (.peek a (v 103))) .skip
    (need (.eq (.peek a (v 102)) (.peek a (v 103))) ;; s)

def less : Stmt :=
  byField 60 (byField 61 (byField 63 (need (.eq (.peek 61 (v 102)) (.lit 0)) ;; bytesLess)))

def places : Stmt :=
  forAll 101 (v 100) (.set 102 (.peek 65 (.add (v 101) (.lit 1))) ;; need (.lt (v 102) (v 100)) ;;
    need (.eq (.peek 68 (v 102)) (.add (v 101) (.lit 1))))

def ordered : Stmt :=
  .set 101 (.lit 0) ;; .set 103 (.peek 68 (.lit 0)) ;;
  .loop (v 100) (.lt (.add (v 101) (.lit 1)) (v 100)) (inc 101 ;; .set 102 (v 103) ;;
    .set 103 (.peek 68 (v 101)) ;; less)

def constants : Stmt :=
  forAll 101 (v 107) (.set 102 (.peek 66 (v 101)) ;; need (.not (.lt (v 100) (v 102))) ;;
    need (.eq (.peek 67 (v 102)) (v 101)))

def twice : Stmt := places ;; ordered ;; constants

def run (f : Word → Word) (a : Word) (n : Nat) : List Nat :=
  (List.range n).map fun i => (f (a + .ofNat 32 i)).toNat

def key (z : Scr) (i : Word) : List Nat :=
  (z 60 i).toNat :: (z 61 i).toNat :: (z 63 i).toNat ::
    if z 61 i = 0 then run (z 64) (z 62 i) (z 63 i).toNat else []

theorem run_lt {f : Word → Word} {a b : Word} {n k : Nat} (hk : k < n)
    (he : ∀ i < k, f (a + .ofNat 32 i) = f (b + .ofNat 32 i))
    (hl : f (a + .ofNat 32 k) < f (b + .ofNat 32 k)) : run f a n < run f b n := by
  have split (a : Word) : run f a n = run f a k ++ (f (a + .ofNat 32 k)).toNat ::
      (List.range (n - k - 1)).map fun i => (f (a + .ofNat 32 (k + 1 + i))).toNat := by
    unfold run
    rw [show n = k + (1 + (n - k - 1)) by omega, List.range_add, List.map_append, List.range_add]
    simp [Function.comp_def, Nat.add_assoc]
  have same : run f a k = run f b k := by
    unfold run
    exact List.map_congr_left fun i hi => by rw [he i (List.mem_range.mp hi)]
  rw [split a, split b, same]
  generalize run f b k = p
  induction p with
  | nil => exact List.cons_lt_cons_iff.mpr (.inl hl)
  | cons x p ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih⟩)

section
variable {m : Mem} {z : Scr} {l : Loc}

theorem wp_byField {a : Nat} {s : Stmt} {Q : Post} :
    (byField a s).wp T Q m z l ↔ (z a (l 102) < z a (l 103) → Q m z l) ∧
      (z a (l 102) = z a (l 103) → s.wp T Q m z l) := by
  simp only [byField, wp_ite, wp_skip, wp_seq, wp_test, Cnd.holds, Exp.eval, v]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun e => h2 (by rw [e]; simp) e⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩

theorem bytesLess_ok {Q : Post} (hn : z 63 (l 102) = z 63 (l 103))
    (hQ : ∀ l', (∀ x, x < 104 ∨ 106 < x → l' x = l x) →
      run (z 64) (z 62 (l 102)) (z 63 (l 102)).toNat <
        run (z 64) (z 62 (l 103)) (z 63 (l 103)).toNat → Q m z l') : bytesLess.wp T Q m z l := by
  simp only [bytesLess, wp_seq, wp_set]
  refine wp_loop (I := fun k m' z' l' => m' = m ∧ z' = z ∧ (∀ x, x < 104 ∨ 106 < x → l' x = l x) ∧
      l' 104 = z 62 (l 102) ∧ l' 105 = z 62 (l 103) ∧ (l' 106).toNat + k = (z 63 (l 102)).toNat ∧
      ∀ i < (l' 106).toNat, z 64 (z 62 (l 102) + .ofNat 32 i) = z 64 (z 62 (l 103) + .ofNat 32 i))
    ?_ ?_ ?_
  · refine ⟨by trivial, by trivial, fun x hx => ?_, ?_⟩
    · simp only [updL]; repeat' split
      all_goals first | omega | rfl
    · simp [updL, v, Exp.eval]
  · rintro k _ _ l' ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ hc
    simp only [Cnd.holds, Exp.eval, v, h1 102 (.inl (by omega)), h2, h3] at hc
    simp only [inc, wp_set, Exp.eval, v]
    have hs : (l' 106 + 1).toNat = (l' 106).toNat + 1 := by
      have := hc.1; bv_omega
    refine ⟨by trivial, by trivial, fun x hx => ?_, by simp [updL, h2], by simp [updL, h3], ?_, fun i hi => ?_⟩
    · rw [updL, ite_eq_right (by omega)]; exact h1 x hx
    · simp only [updL, ite_true, hs]; omega
    · simp only [updL, ite_true, hs] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h5 i hi
      · simpa using hc.2
  · rintro k _ _ l' ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ hc
    rw [wp_test]
    simp only [Cnd.holds, Exp.eval, v, h1 102 (.inl (by omega)), h2, h3]
    intro hq
    refine hQ l' h1 ?_
    rw [← hn]
    exact run_lt hq.1 h5 (by simpa using hq.2)

theorem less_ok {Q : Post} (hQ : ∀ l', (∀ x, x < 104 ∨ 106 < x → l' x = l x) →
    key z (l 102) < key z (l 103) → Q m z l') : less.wp T Q m z l := by
  simp only [less, wp_byField, wp_seq, wp_test, Cnd.holds, Exp.eval, v]
  have q := hQ l fun _ _ => rfl
  refine ⟨fun h => q (List.cons_lt_cons_iff.mpr (.inl h)), fun h1 => ⟨fun h => q ?_, fun h2 =>
    ⟨fun h => q ?_, fun h3 h4 => bytesLess_ok h3 fun l' hl h => hQ l' hl ?_⟩⟩⟩
  · exact List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h1, List.cons_lt_cons_iff.mpr (.inl h)⟩)
  · refine List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h1, ?_⟩)
    exact List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h2, List.cons_lt_cons_iff.mpr (.inl h)⟩)
  · refine List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h1, ?_⟩)
    refine List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h2, ?_⟩)
    refine List.cons_lt_cons_iff.mpr (.inr ⟨congrArg _ h3, ?_⟩)
    rwa [ite_eq_left h4, ite_eq_left (h2 ▸ h4)]

def Kept (m : Mem) (z : Scr) (l : Loc) (m' : Mem) (z' : Scr) (l' : Loc) : Prop :=
  m' = m ∧ z' = z ∧ l' 100 = l 100 ∧ l' 107 = l 107

theorem kept {S : List Nat} {m' z' l'} {P : Prop} (h : Tested S m z l P m' z' l') (h0 : 100 ∉ S)
    (h7 : 107 ∉ S) : Kept m z l m' z' l' ∧ P := ⟨⟨h.1, h.2.1, h.2.2.1 _ h0, h.2.2.1 _ h7⟩, h.2.2.2⟩

theorem places_ok : places.wp T (fun m' z' l' => Kept m z l m' z' l' ∧
    ∀ i : Word, 0 < i → i ≤ l 100 → z 65 i < l 100 ∧ z 68 (z 65 i) = i) m z l := by
  refine wp_mono (fun _ _ _ h => ?_) (wp_forAll [101, 102]
    (fun i => z 65 (i + 1) < l 100 ∧ z 68 (z 65 (i + 1)) = i + 1) (by simp)
    (fun _ h => h 100 (by simp)) fun l' h hc => ?_)
  · obtain ⟨h1, h2⟩ := kept h (by simp) (by simp)
    refine ⟨h1, fun i a b => ?_⟩
    simpa only [BitVec.sub_add_cancel] using h2 (i - 1) (by simp only [Exp.eval, v]; bv_omega)
  · have e := h 100 (by simp)
    simp only [wp_seq, wp_set, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff,
      ite_false, e]
    exact fun h5 h6 => ⟨⟨rfl, rfl, h.set (by simp) _, h5, h6⟩, trivial⟩

theorem ordered_ok : ordered.wp T (fun m' z' l' => Kept m z l m' z' l' ∧
    ∀ i : Nat, i + 1 < (l 100).toNat → key z (z 68 (.ofNat 32 i)) < key z (z 68 (.ofNat 32 (i + 1))))
    m z l := by
  simp only [ordered, wp_seq, wp_set]
  refine wp_loop (I := fun k m' z' l' => Kept m z l m' z' l' ∧ (l' 101).toNat + k = (l 100).toNat ∧
      l' 103 = z 68 (l' 101) ∧
      ∀ i : Nat, i < (l' 101).toNat → key z (z 68 (.ofNat 32 i)) < key z (z 68 (.ofNat 32 (i + 1))))
    ?_ ?_ ?_
  · exact ⟨⟨rfl, rfl, by simp [updL], by simp [updL]⟩, by simp [updL, v, Exp.eval],
      by simp [updL, Exp.eval], fun i h => by simp [updL, Exp.eval] at h⟩
  · rintro k _ _ l' ⟨⟨rfl, rfl, h1, h2⟩, h3, h4, h5⟩ hc
    simp only [Cnd.holds, Exp.eval, v, h1] at hc
    simp only [inc, wp_seq, wp_set, Exp.eval, v]
    refine less_ok fun l'' e3 e4 => ?_
    simp only [updL, ite_true, Nat.reduceEqDiff, ite_false] at e3 e4
    have e101 := e3 101 (.inl (by omega))
    simp only [Nat.reduceEqDiff, ite_false, ite_true] at e101
    have hs : (l' 101 + 1).toNat = (l' 101).toNat + 1 := by bv_omega
    refine ⟨⟨rfl, rfl, ?_, ?_⟩, by rw [e101, hs]; omega, ?_, fun i hi => ?_⟩
    · simpa [h1] using e3 100 (.inl (by omega))
    · simpa [h2] using e3 107 (.inr (by omega))
    · rw [e101]; simpa using e3 103 (.inl (by omega))
    · rw [e101, hs] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h5 i hi
      · rw [h4] at e4
        rw [show BitVec.ofNat 32 ((l' 101).toNat + 1) = l' 101 + 1 by bv_omega]
        simpa using e4
  · rintro k _ _ l' ⟨h1, h3, h4, h5⟩ hc
    refine ⟨h1, fun i h => h5 i ?_⟩
    simp only [Cnd.holds, Exp.eval, v, h1.2.2.1] at hc
    rcases hc with hc | hc
    · omega
    · have := (l 100).isLt; bv_omega

theorem constants_ok : constants.wp T (fun m' z' l' => Kept m z l m' z' l' ∧
    ∀ j : Word, j < l 107 → z 66 j ≤ l 100 ∧ z 67 (z 66 j) = j) m z l := by
  refine wp_mono (fun _ _ _ h => kept h (by simp) (by simp)) (wp_forAll [101, 102]
    (fun j => z 66 j ≤ l 100 ∧ z 67 (z 66 j) = j) (by simp) (fun _ h => h 107 (by simp)) fun l' h hc => ?_)
  have e := h 100 (by simp)
  simp only [wp_seq, wp_set, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff,
    ite_false, e]
  exact fun h5 h6 => ⟨⟨rfl, rfl, h.set (by simp) _, by bv_omega, h6⟩, trivial⟩

structure Names (spell : String → List Nat) (z : Scr) (n : Nat) (N : Nat → Lean.Name) : Prop where
  zero : N 0 = .anonymous
  name : ∀ i : Word, 0 < i → i.toNat ≤ n → z 60 i < i ∧
    ((∃ s, z 61 i = 0 ∧ run (z 64) (z 62 i) (z 63 i).toNat = spell s ∧
      N i.toNat = .str (N (z 60 i).toNat) s) ∨
    z 61 i = 1 ∧ N i.toNat = .num (N (z 60 i).toNat) (z 63 i).toNat)

theorem key_injective {n : Word} (h1 : ∀ i : Word, 0 < i → i ≤ n → z 65 i < n ∧ z 68 (z 65 i) = i)
    (h2 : ∀ i : Nat, i + 1 < n.toNat →
      key z (z 68 (.ofNat 32 i)) < key z (z 68 (.ofNat 32 (i + 1))))
    {a b : Word} (ha : 0 < a) (ha' : a ≤ n) (hb : 0 < b) (hb' : b ≤ n) (h : key z a = key z b) :
    a = b := by
  have up : ∀ d i : Nat, i + d + 1 < n.toNat →
      key z (z 68 (.ofNat 32 i)) < key z (z 68 (.ofNat 32 (i + d + 1))) := by
    intro d
    induction d with
    | zero => exact fun i hi => h2 i hi
    | succ d ih => exact fun i hi => List.lt_trans (ih i (by omega)) (h2 (i + d + 1) hi)
  have ⟨a1, a2⟩ := h1 a ha ha'
  have ⟨b1, b2⟩ := h1 b hb hb'
  have at' (w : Word) : BitVec.ofNat 32 w.toNat = w := by simp
  rcases Nat.lt_trichotomy (z 65 a).toNat (z 65 b).toNat with hl | he | hl
  · have := up ((z 65 b).toNat - (z 65 a).toNat - 1) (z 65 a).toNat (by bv_omega)
    rw [show (z 65 a).toNat + ((z 65 b).toNat - (z 65 a).toNat - 1) + 1 = (z 65 b).toNat by omega,
      at', at', a2, b2, h] at this
    exact absurd this (List.lt_irrefl _)
  · rw [← a2, ← b2, BitVec.eq_of_toNat_eq he]
  · have := up ((z 65 a).toNat - (z 65 b).toNat - 1) (z 65 b).toNat (by bv_omega)
    rw [show (z 65 b).toNat + ((z 65 a).toNat - (z 65 b).toNat - 1) + 1 = (z 65 a).toNat by omega,
      at', at', a2, b2, h] at this
    exact absurd this (List.lt_irrefl _)

theorem Names.injective {spell : String → List Nat} {n : Nat} {N : Nat → Lean.Name}
    (hN : Names spell z n N) (hk : ∀ a b : Word, 0 < a → a.toNat ≤ n → 0 < b → b.toNat ≤ n →
      key z a = key z b → a = b) :
    ∀ a b : Word, a.toNat ≤ n → b.toNat ≤ n → N a.toNat = N b.toNat → a = b := by
  intro a
  induction h : a.toNat using Nat.strongRecOn generalizing a with
  | ind k ih =>
    subst h
    intro b ha hb e
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · rw [ha0, hb0]
      · subst ha0
        obtain ⟨_, ⟨s, _, _, h⟩ | ⟨_, h⟩⟩ := hN.name b (by bv_omega) hb <;>
          rw [h] at e <;> simp [hN.zero] at e
    · by_cases hb0 : b = 0
      · subst hb0
        obtain ⟨_, ⟨s, _, _, h⟩ | ⟨_, h⟩⟩ := hN.name a (by bv_omega) ha <;>
          rw [h] at e <;> simp [hN.zero] at e
      · obtain ⟨pa, ha1⟩ := hN.name a (by bv_omega) ha
        obtain ⟨pb, hb1⟩ := hN.name b (by bv_omega) hb
        have same (h : N (z 60 a).toNat = N (z 60 b).toNat) : z 60 a = z 60 b :=
          ih _ (by bv_omega) _ rfl _ (by bv_omega) (by bv_omega) h
        refine hk a b (by bv_omega) ha (by bv_omega) hb ?_
        rcases ha1 with ⟨s, a1, a2, a3⟩ | ⟨a1, a3⟩ <;> rcases hb1 with ⟨t, b1, b2, b3⟩ | ⟨b1, b3⟩ <;>
          rw [a3, b3] at e
        · injection e with e1 e2
          subst e2
          have hr := a2.trans b2.symm
          have hl : (z 63 a).toNat = (z 63 b).toNat := by simpa [run] using congrArg List.length hr
          unfold key
          rw [a1, b1, same e1, hr, hl]
        · cases e
        · cases e
        · injection e with e1 e2
          simp [key, a1, b1, same e1, e2]

theorem twice_ok {spell : String → List Nat} {N : Nat → Lean.Name}
    (hN : Names spell z (l 100).toNat N) : twice.wp T (fun m' z' l' => Kept m z l m' z' l' ∧
      (∀ a b : Word, a ≤ l 100 → b ≤ l 100 → N a.toNat = N b.toNat → a = b) ∧
      ((List.range (l 107).toNat).map fun j => N (z 66 (.ofNat 32 j)).toNat).Nodup ∧
      ∀ j < l 107, z 66 j ≤ l 100 ∧ z 67 (z 66 j) = j) m z l := by
  simp only [twice, wp_seq]
  refine wp_mono (fun m1 z1 l1 ⟨⟨e1, e2, e3, e4⟩, h1⟩ => ?_) places_ok
  subst e1 e2
  refine wp_mono (fun m1 z1 l2 ⟨⟨e1, e2, e5, e6⟩, h2⟩ => ?_) ordered_ok
  subst e1 e2
  refine wp_mono (fun m1 z1 l3 ⟨⟨e1, e2, e7, e8⟩, h3⟩ => ?_) constants_ok
  subst e1 e2
  rw [e3] at h2
  rw [e6, e4, e5, e3] at h3
  have inj := hN.injective fun a b ha ha' hb hb' => key_injective h1 h2 ha ha' hb hb'
  refine ⟨⟨rfl, rfl, by rw [e7, e5, e3], by rw [e8, e6, e4]⟩, inj, ?_, h3⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {i j} hi hj hne e => hne ?_) List.nodup_range
  have hi := List.mem_range.mp hi
  have hj := List.mem_range.mp hj
  have hw := (l 107).isLt
  have ⟨i1, i2⟩ := h3 (.ofNat 32 i) (by bv_omega)
  have ⟨j1, j2⟩ := h3 (.ofNat 32 j) (by bv_omega)
  have := i2.symm.trans ((congrArg (z1 67) (inj _ _ i1 j1 e)).trans j2)
  bv_omega

end

end Soulgem.GateW
