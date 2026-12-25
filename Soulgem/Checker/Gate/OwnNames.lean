module

public import Soulgem.Checker.Gate.Flag
public import Soulgem.Checker.Gate.Join
/-! Array 128 gives the file's number for each of Lean's own names. If the file has all, only their spelling is tested;
else every name is tested against each, and an own name that is absent gets a number above the last. The entry after the
last says which. -/

@[expose] public section

namespace Soulgem.GateW

open RO

def ownNames : List Name :=
  [.anonymous, `False, `Nat, `Nat.zero, `Nat.succ, `Eq, `Eq.refl, `Iff, `Iff.intro, `Nonempty, `Nonempty.intro, `Quot,
    `Quot.mk, `Quot.lift, `Quot.ind, `propext, `Classical, `Classical.choice, `Quot.sound, `u, `v, `u_1, `Eq.rec, `Iff.rec,
    `Nonempty.rec, `Nat.rec, `False.rec]

def same : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => s.toList == t.toList && same p q
  | .num p i, .num q k => i == k && same p q
  | _, _ => false

theorem eq_of_same : ∀ {a b : Name}, same a b → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p s, .str q t, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [String.toList_inj.mp h.1, eq_of_same h.2]
  | .num p i, .num q k, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eq_of_same h.2]
  | .anonymous, .str .., h | .anonymous, .num .., h | .str .., .anonymous, h | .str .., .num .., h
  | .num .., .anonymous, h | .num .., .str .., h => by simp [same] at h

def own (c : Name) : Bool := ownNames.any (same c)

def place (c : Name) : Nat := ownNames.findIdx (same c)

def ownAt (c : Name) : Exp := .peek 128 (.lit (.ofNat 32 (place c)))

def is (e : Exp) (k : Nat) : Cnd := .eq e (.lit (.ofNat 32 k))

def isName (c : Name) (e : Exp) : Cnd := .eq e (ownAt c)

def isRun (e : Exp) (k : Nat) : List Nat → Cnd
  | [] => is (.lit 0) 0
  | b :: bs => .and (is (.peek 64 (.add e (.lit (.ofNat 32 k)))) b) (isRun e (k + 1) bs)

/-- Name 102 has the text of `c`, with 103 to 106 its prefix, kind, length and start; then 102 has the number of `c`. -/
def spell : Name → Stmt
  | .str p s => .ite (.and (isName p (v 103)) (.and (is (v 104) 0) (.and (is (v 105) s.toList.length)
      (isRun (v 106) 0 (s.toList.map (·.toNat))))))
    (RO.need (isName (.str p s) (v 102))) (RO.need (.not (isName (.str p s) (v 102))))
  | _ => .skip

def allThere : Exp := .peek 128 (.lit (.ofNat 32 ownNames.length))

def spelled : Stmt :=
  RO.need (.and (isName .anonymous (.lit 0)) (.not (is (.peek 61 (.lit 0)) 0))) ;;
  .ite (is allThere 0) (.set 108 (.add (v 100) (.lit 1))) (.set 108 (.lit (.ofNat 32 ownNames.length))) ;;
  forAll 101 (v 108) (.ite (is allThere 0) (.set 102 (v 101))
      (.set 102 (.peek 128 (v 101)) ;; RO.need (.not (.lt (v 100) (v 102)))) ;;
    .set 103 (.peek 60 (v 102)) ;; .set 104 (.peek 61 (v 102)) ;; .set 105 (.peek 63 (v 102)) ;;
    .set 106 (.peek 62 (v 102)) ;; each ownNames spell)

structure Named (sp : String → List Nat) (z : Scr) (n : Nat) (N : Nat → Name) : Prop where
  names : Names sp z n N
  spelling : Spelling sp
  below : ∀ a, (z 73 a).toNat ≤ n

structure Coded (z : Scr) (n : Nat) (N : Nat → Name) : Prop where
  name : ∀ c ∈ ownNames, ∀ w : Word, w.toNat ≤ n → (w = z 128 (.ofNat 32 (place c)) ↔ N w.toNat = c)

section
variable {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name} {sp : String → List Nat}

theorem is_holds {e : Exp} {k : Nat} (hk : k < 2 ^ 32) :
    (is e k).holds m z l ↔ (e.eval m z l).toNat = k := by
  simp only [is, Cnd.holds, Exp.eval, BitVec.toNat_inj.symm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem isRun_holds {e : Exp} (bs : List Nat) (hb : ∀ b ∈ bs, b < 2 ^ 32) (k : Nat) :
    (isRun e k bs).holds m z l ↔ (List.range bs.length).map (fun i =>
      (z 64 (e.eval m z l + .ofNat 32 (k + i))).toNat) = bs := by
  induction bs generalizing k with
  | nil => simp [isRun, is, Cnd.holds]
  | cons b bs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hb
    simp only [isRun, Cnd.holds, is_holds hb.1, ih hb.2 (k + 1), List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.cons.injEq, Exp.eval, Nat.add_zero]
    refine and_congr_right fun _ => ?_
    rw [show (fun i => (z 64 (e.eval m z l + .ofNat 32 (k + 1 + i))).toNat) = _ from
      funext fun i => by rw [Nat.add_right_comm, Nat.add_assoc k i 1]]
    rfl

theorem isName_holds (hC : Coded z n N) {c : Name} (hc : own c) {e : Exp} (he : (e.eval m z l).toNat ≤ n) :
    (isName c e).holds m z l ↔ N (e.eval m z l).toNat = c := by
  simp only [isName, ownAt, Cnd.holds, Exp.eval]
  obtain ⟨c', h1, h2⟩ := List.any_eq_true.mp hc
  exact hC.name c (eq_of_same h2 ▸ h1) _ he

def letters : Name → Bool
  | .str _ s => s.toList.all (fun c => c.isAlphanum || c == '_') && decide (s.toList.length < 2 ^ 32)
  | .anonymous => true
  | .num _ _ => false

def SpelledAt (z : Scr) (w : Word) (c : Name) : Prop := ∀ p s, c = .str p s →
  (w = z 128 (.ofNat 32 (place c)) ↔ z 60 w = z 128 (.ofNat 32 (place p)) ∧ z 61 w = 0 ∧
    run (z 64) (z 62 w) (z 63 w).toNat = s.toList.map (·.toNat))

theorem spell_ok {c : Name} (hc : letters c) {w : Word} (h2 : l 102 = w) (h3 : l 103 = z 60 w) (h4 : l 104 = z 61 w)
    (h5 : l 105 = z 63 w) (h6 : l 106 = z 62 w) :
    (spell c).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ l' = l ∧ SpelledAt z w c) m z l := by
  cases c with
  | anonymous => exact (wp_skip).mpr ⟨rfl, rfl, rfl, nofun⟩
  | num p i => cases hc
  | str p s =>
    simp only [letters, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hb : ∀ b ∈ s.toList.map (·.toNat), b < 2 ^ 32 := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro c _
      exact c.val.toNat_lt
    have key : (Cnd.and (isName p (v 103)) (.and (is (v 104) 0) (.and (is (v 105) s.toList.length)
        (isRun (v 106) 0 (s.toList.map (·.toNat)))))).holds m z l ↔
        z 60 w = z 128 (.ofNat 32 (place p)) ∧ z 61 w = 0 ∧
          run (z 64) (z 62 w) (z 63 w).toNat = s.toList.map (·.toNat) := by
      have zero (x : Word) : x.toNat = 0 ↔ x = 0 := by constructor <;> intro h <;> bv_omega
      simp only [Cnd.holds, is_holds hc.2, is_holds (show 0 < 2 ^ 32 by decide), isRun_holds _ hb, isName, ownAt,
        Exp.eval, v, h3, h4, h5, h6, Nat.zero_add, List.length_map, zero]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨e, h⟩ => by rw [run, e]; exact h, fun h => ?_⟩
      have e := congrArg List.length h
      simp only [run, List.length_map, List.length_range] at e
      exact ⟨e, by rw [run, e] at h; exact h⟩
    have own : (isName (.str p s) (v 102)).holds m z l ↔ w = z 128 (.ofNat 32 (place (.str p s))) := by
      simp only [isName, ownAt, Cnd.holds, Exp.eval, v, h2]
    simp only [spell, wp_ite, wp_test, key, own]
    constructor
    · exact fun h h' => ⟨by trivial, by trivial, by trivial, fun p s e => by cases e; exact iff_of_true h' h⟩
    · intro h h'
      simp only [Cnd.holds, own] at h'
      exact ⟨by trivial, by trivial, by trivial, fun p s e => by cases e; exact iff_of_false h' h⟩

theorem prefix_own : ∀ c ∈ ownNames, ∀ p s, c = .str p s → p ∈ ownNames := by
  simp only [ownNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' refine And.intro ?_ ?_
  all_goals (intro p s e; cases e <;> simp)

def tested (z : Scr) (i : Word) : Word := if z 128 (.ofNat 32 ownNames.length) = 0 then i else z 128 i

theorem spelled_loop {b : Word} (h108 : l 108 = b) : (forAll 101 (v 108) (.ite (is allThere 0) (.set 102 (v 101))
      (.set 102 (.peek 128 (v 101)) ;; RO.need (.not (.lt (v 100) (v 102)))) ;;
    .set 103 (.peek 60 (v 102)) ;; .set 104 (.peek 61 (v 102)) ;; .set 105 (.peek 63 (v 102)) ;;
    .set 106 (.peek 62 (v 102)) ;; each ownNames spell)).wp T (Tested [101, 102, 103, 104, 105, 106] m z l
      (∀ i < b, (z 128 (.ofNat 32 ownNames.length) ≠ 0 → tested z i ≤ l 100) ∧ ∀ c ∈ ownNames, SpelledAt z (tested z i) c))
      m z l := by
  have good : ∀ c ∈ ownNames, letters c := by decide +kernel
  have := wp_forAll (m := m) (z := z) (l := l) (x := 101) (n := v 108) (s := .ite (is allThere 0) (.set 102 (v 101))
      (.set 102 (.peek 128 (v 101)) ;; RO.need (.not (.lt (v 100) (v 102)))) ;;
    .set 103 (.peek 60 (v 102)) ;; .set 104 (.peek 61 (v 102)) ;; .set 105 (.peek 63 (v 102)) ;;
    .set 106 (.peek 62 (v 102)) ;; each ownNames spell) [101, 102, 103, 104, 105, 106]
    (fun i => (z 128 (.ofNat 32 ownNames.length) ≠ 0 → tested z i ≤ l 100) ∧ ∀ c ∈ ownNames, SpelledAt z (tested z i) c)
    (by simp) (fun _ h => h 108 (by simp)) fun l' h hc => ?_
  · simpa only [Exp.eval, v, h108] using this
  have body (l2 : Loc) (h2 : Same [101, 102, 103, 104, 105, 106] l l2) (h1 : l2 101 = l' 101)
      (hw : l2 102 = tested z (l' 101)) (hle : z 128 (.ofNat 32 ownNames.length) ≠ 0 → tested z (l' 101) ≤ l 100) :
      (Stmt.set 103 (.peek 60 (v 102)) ;; .set 104 (.peek 61 (v 102)) ;; .set 105 (.peek 63 (v 102)) ;;
        .set 106 (.peek 62 (v 102)) ;; each ownNames spell).wp T (fun m' z' l'' => Tested [101, 102, 103, 104, 105, 106] m z l
          ((z 128 (.ofNat 32 ownNames.length) ≠ 0 → tested z (l' 101) ≤ l 100) ∧
            ∀ c ∈ ownNames, SpelledAt z (tested z (l' 101)) c) m' z' l'' ∧ l'' 101 = l' 101) m z l2 := by
    simp only [wp_seq, wp_set, Exp.eval, v]
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, ⟨h1, h2, _⟩, h3⟩ => ⟨⟨e1, e2, h1, hle, h3⟩, h2⟩) (wp_each
      (fun l1 => Same [101, 102, 103, 104, 105, 106] l l1 ∧ l1 101 = l' 101 ∧ l1 102 = tested z (l' 101) ∧
        l1 103 = z 60 (tested z (l' 101)) ∧ l1 104 = z 61 (tested z (l' 101)) ∧ l1 105 = z 63 (tested z (l' 101)) ∧
        l1 106 = z 62 (tested z (l' 101))) (SpelledAt z (tested z (l' 101))) (fun c hc l1 h1 => ?_) ?_)
    · refine wp_mono (fun _ _ _ ⟨e1, e2, e3, h⟩ => ⟨e1, e2, e3 ▸ h1, h⟩) (spell_ok (good c hc) h1.2.2.1 h1.2.2.2.1
        h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2)
    · refine ⟨(((h2.set (by simp) _).set (by simp) _).set (by simp) _).set (by simp) _, ?_⟩
      simp [updL, hw, h1]
  have h0 := h 100 (by simp)
  rw [wp_seq, wp_ite]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e : z 128 (.ofNat 32 ownNames.length) = 0 := e
    rw [wp_set]
    exact body _ (h.set (by simp) _) (by simp [updL]) ((if_pos e).symm) fun h => absurd e h
  · have e : z 128 (.ofNat 32 ownNames.length) ≠ 0 := e
    rw [wp_seq, wp_set, wp_test]
    intro hn
    have e1 : updL l' 102 ((Exp.peek 128 (v 101)).eval m z l') 102 = tested z (l' 101) :=
      (if_neg e).symm
    refine body _ (h.set (by simp) _) (by simp [updL]) e1 fun _ => ?_
    simp only [Cnd.holds, Exp.eval, v] at hn e1
    rw [e1] at hn
    simp only [updL, Nat.reduceEqDiff, ite_false, h0] at hn
    exact BitVec.not_lt.mp hn

theorem spelled_ok (hN : Names sp z (l 100).toNat N) (hs : Spelling sp) (h100 : (l 100).toNat < 2 ^ 32 - 1)
    (inj : ∀ a b : Word, a ≤ l 100 → b ≤ l 100 → N a.toNat = N b.toNat → a = b) :
    spelled.wp T (fun m' z' l' => Kept m z l m' z' l' ∧ Coded z (l 100).toNat N) m z l := by
  have good : ∀ c ∈ ownNames, letters c := by decide +kernel
  simp only [spelled, wp_seq, wp_test, isName, ownAt, Cnd.holds]
  intro ⟨h0, h01⟩
  have h0 : z 128 (.ofNat 32 (place .anonymous)) = 0 := (show (0 : Word) = _ from h0).symm
  have h01 : ¬ z 61 0 = 0 := h01
  have right {p : Name} {s : String} {w : Word} (hc : .str p s ∈ ownNames) (hw : w.toNat ≤ (l 100).toNat)
      (hp : ∀ w : Word, w.toNat ≤ (l 100).toNat → w = z 128 (.ofNat 32 (place p)) → N w.toNat = p)
      (h : z 60 w = z 128 (.ofNat 32 (place p)) ∧ z 61 w = 0 ∧
        run (z 64) (z 62 w) (z 63 w).toNat = s.toList.map (·.toNat)) : N w.toNat = .str p s := by
    have hw0 : w ≠ 0 := fun e => h01 (e ▸ h.2.1)
    obtain ⟨h4, h5⟩ := hN.name w (by bv_omega) hw
    have gs := good _ hc
    simp only [letters, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at gs
    rcases h5 with ⟨t, _, e1, e⟩ | ⟨k1, _⟩
    · rw [e, hp _ (by bv_omega) h.1, hs.injective t s (by rw [← e1, h.2.2, hs.plain s gs.1])]
    · exact absurd (k1.symm.trans h.2.1) (by decide)
  have zero {w : Word} (hw : w.toNat ≤ (l 100).toNat) : N w.toNat = .anonymous → w = 0 := fun h =>
    inj w 0 (BitVec.le_def.mpr hw) (by bv_omega) (h.trans hN.zero.symm)
  rw [wp_ite]
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [wp_set]
  · have e : z 128 (.ofNat 32 ownNames.length) = 0 := e
    refine wp_mono (fun m1 z1 l1 ⟨a1, a2, a3, h2⟩ => ⟨⟨a1, a2, ?_, ?_⟩, ⟨fun c hc => ?_⟩⟩) (spelled_loop (b := l 100 + 1) (by simp [updL, Exp.eval, v]))
    · rw [a3 100 (by simp)]; simp [updL]
    · rw [a3 107 (by simp)]; simp [updL]
    simp only [tested, e, ite_true, Exp.eval, v] at h2
    induction c with
    | num p i => exact absurd (good _ hc) (by simp [letters])
    | anonymous =>
      intro w hw
      rw [h0]
      exact ⟨fun h => h ▸ hN.zero, zero hw⟩
    | str p s ih =>
      intro w hw
      have h3 := (h2 w (by rw [BitVec.lt_def, BitVec.toNat_add]; show _ < ((l 100).toNat + 1) % 2 ^ 32; omega)).2 _ hc p s rfl
      have ih := ih (prefix_own _ hc p s rfl)
      refine ⟨fun h => right hc hw (fun w hw => (ih w hw).mp) (h3.mp h), fun h => h3.mpr ?_⟩
      have hw0 : w ≠ 0 := fun e => by rw [e] at h; exact absurd (hN.zero.symm.trans h) nofun
      obtain ⟨h4, h5⟩ := hN.name w (by bv_omega) hw
      have gs := good _ hc
      simp only [letters, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at gs
      rcases h5 with ⟨t, k0, r, e⟩ | ⟨_, e⟩ <;> rw [e] at h
      · injection h with a b
        subst b
        exact ⟨(ih _ (by bv_omega)).mpr a, k0, r.trans (hs.plain t gs.1)⟩
      · cases h
  · have e : z 128 (.ofNat 32 ownNames.length) ≠ 0 := e
    refine wp_mono (fun m1 z1 l1 ⟨a1, a2, a3, h2⟩ => ⟨⟨a1, a2, ?_, ?_⟩, ⟨fun c hc => ?_⟩⟩) (spelled_loop (b := .ofNat 32 ownNames.length) (by simp [updL, Exp.eval]))
    · rw [a3 100 (by simp)]; simp [updL]
    · rw [a3 107 (by simp)]; simp [updL]
    simp only [tested, e, ite_false, Exp.eval, not_false_eq_true, true_imp_iff, ne_eq, updL, Nat.reduceEqDiff] at h2
    have there : (z 128 (.ofNat 32 (place c))).toNat ≤ (l 100).toNat ∧ N (z 128 (.ofNat 32 (place c))).toNat = c := by
      have at' {c : Name} (hc : c ∈ ownNames) : BitVec.ofNat 32 (place c) < .ofNat 32 ownNames.length := by
        have : ∀ c ∈ ownNames, BitVec.ofNat 32 (place c) < .ofNat 32 ownNames.length := by decide +kernel
        exact this c hc
      induction c with
      | num p i => exact absurd (good _ hc) (by simp [letters])
      | anonymous => rw [h0]; exact ⟨Nat.zero_le _, hN.zero⟩
      | str p s ih =>
        have h3 := h2 _ (at' hc)
        have hw := BitVec.le_def.mp h3.1
        refine ⟨hw, right hc hw (fun w hw h => ?_) ((h3.2 _ hc p s rfl).mp rfl)⟩
        rw [h]; exact (ih (prefix_own _ hc p s rfl)).2
    exact fun w hw => ⟨fun h => h ▸ there.2, fun h => inj _ _ (BitVec.le_def.mpr hw) (BitVec.le_def.mpr there.1)
      (h.trans there.2.symm)⟩

end

end Soulgem.GateW
