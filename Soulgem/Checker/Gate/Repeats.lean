module

public import Soulgem.Checker.Gate.Rest
public import Soulgem.Theory.Gate.Filled

@[expose] public section

namespace Soulgem.GateW

open RO

def sameList (a k : Nat) : Stmt :=
  RO.need (.eq (.peek k (v 101)) (.peek k (v 103))) ;;
  forAll 104 (.peek k (v 101)) (RO.need (.eq (.peek 73 (.add (.peek a (v 101)) (v 104)))
    (.peek 73 (.add (.peek a (v 103)) (v 104)))))

def sameCell (a : Nat) : Stmt := RO.need (.eq (.peek a (v 101)) (.peek a (v 103)))

/-- Bits 3, 4 and 7; bit 4 is `isK`. -/
def sameFlags : Cnd :=
  .or (.eq (.and (.peek 91 (v 103)) (.lit 4)) (.lit 0))
    (.and (.eq (.and (.peek 91 (v 101)) (.lit 152)) (.and (.peek 91 (v 103)) (.lit 152)))
      (.or (.eq (.and (.peek 91 (v 103)) (.lit 16)) (.lit 0)) (.eq (.peek 72 (v 103)) (.lit 1))))

def sameParams : Stmt :=
  .ite (.eq (.and (.peek 91 (v 103)) (.lit 4)) (.lit 0)) .skip
    (.ite (.eq (.and (.peek 91 (v 103)) (.lit 128)) (.lit 0)) (.set 105 (.lit 0)) (.set 105 (.lit 1)) ;;
      RO.need (.and (.and (.not (.lt (.peek 86 (v 101)) (v 105))) (.eq (.sub (.peek 86 (v 101)) (v 105)) (.peek 86 (v 103))))
        (.or (.eq (v 105) (.lit 1)) (.eq (.peek 108 (v 101)) (.lit 0)))) ;;
      forAll 104 (.peek 86 (v 103)) (RO.need (.eq (.peek 73 (.add (.add (.peek 87 (v 101)) (v 105)) (v 104)))
        (.peek 73 (.add (.peek 87 (v 103)) (v 104))))))

def repeatOk : Stmt :=
  .ite (.eq (.peek 104 (v 101)) (.lit 2)) (.set 103 (.peek 77 (v 101)) ;; sameCell 89 ;;
    RO.need (.and (.eq (.peek 76 (v 101)) (.peek 76 (v 103))) sameFlags) ;; sameList 87 86) .skip ;;
  .ite (.eq (.peek 104 (v 101)) (.lit 3)) (.set 103 (.peek 77 (v 101)) ;; sameCell 89 ;;
    RO.need (.and (.eq (.peek 79 (v 101)) (.peek 66 (v 103))) (.eq (.peek 90 (v 101)) (.peek 78 (v 101)))) ;;
    sameList 87 86) .skip ;;
  .ite (.eq (.peek 104 (v 101)) (.lit 4)) (.set 103 (.peek 77 (.peek 67 (.peek 60 (.peek 66 (v 101))))) ;; sameCell 89 ;;
    RO.need (.or (.eq (.and (.peek 91 (v 103)) (.lit 4)) (.lit 0))
      (.eq (.mul (.lit 8) (.and (.peek 91 (v 101)) (.lit 2))) (.and (.peek 91 (v 103)) (.lit 16)))) ;;
    sameList 71 72) .skip ;;
  .ite (.eq (.peek 104 (v 101)) (.lit 4)) (.set 103 (.peek 77 (.peek 67 (.peek 60 (.peek 66 (v 101))))) ;; sameParams) .skip

def repeats : Stmt := forAll 101 (v 107) repeatOk

def SameList (z : Scr) (a k : Nat) (j h : Word) : Prop :=
  z k j = z k h ∧ ∀ i < z k j, z 73 (z a j + i) = z 73 (z a h + i)

def SameFlags (z : Scr) (j h : Word) : Prop :=
  z 91 h &&& 4 = 0 ∨ z 91 j &&& 152 = z 91 h &&& 152 ∧ (z 91 h &&& 16 = 0 ∨ z 72 h = 1)

def ParamsFrom (z : Scr) (j h o : Word) : Prop :=
  ((¬ z 86 j < o ∧ z 86 j - o = z 86 h) ∧ (o = 1 ∨ z 108 j = 0)) ∧ ∀ i < z 86 h, z 73 (z 87 j + o + i) = z 73 (z 87 h + i)

def SameParams (z : Scr) (j h : Word) : Prop :=
  z 91 h &&& 4 = 0 ∨ ParamsFrom z j h (if z 91 h &&& 128 = 0 then 0 else 1)

structure RepeatAt (z : Scr) (j : Word) : Prop where
  type : z 104 j = 2 → z 89 j = z 89 (z 77 j) ∧ (z 76 j = z 76 (z 77 j) ∧ SameFlags z j (z 77 j)) ∧
    SameList z 87 86 j (z 77 j)
  ctor : z 104 j = 3 → z 89 j = z 89 (z 77 j) ∧ (z 79 j = z 66 (z 77 j) ∧ z 90 j = z 78 j) ∧
    SameList z 87 86 j (z 77 j)
  recr : z 104 j = 4 → z 89 j = z 89 (z 77 (z 67 (z 60 (z 66 j)))) ∧
    (z 91 (z 77 (z 67 (z 60 (z 66 j)))) &&& 4 = 0 ∨
      8 * (z 91 j &&& 2) = z 91 (z 77 (z 67 (z 60 (z 66 j)))) &&& 16) ∧
    SameList z 71 72 j (z 77 (z 67 (z 60 (z 66 j))))
  params : z 104 j = 4 → SameParams z j (z 77 (z 67 (z 60 (z 66 j))))

section
variable {m : Mem} {z : Scr} {l : Loc}

theorem sameList_ok {a k : Nat} {l' : Loc} (hl : Same [103, 104] l l') :
    (sameList a k).wp T (Tested [103, 104] m z l (SameList z a k (l 101) (l' 103))) m z l' := by
  have h1 := hl 101 (by simp)
  simp only [sameList, wp_seq, wp_test, Cnd.holds, Exp.eval, v, h1]
  intro e
  refine wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, hl.trans h.2.2.1 (by simp), e, ?_⟩) (wp_forAll [104]
    (fun i => z 73 (z a (l 101) + i) = z 73 (z a (l' 103) + i)) (by simp)
    (fun _ h => by simp only [Exp.eval, h 101 (by simp)]) fun l2 h hc => ?_)
  · have := h.2.2.2
    simpa only [Exp.eval, h1] using this
  · rw [wp_test]
    simp only [Cnd.holds, Exp.eval, h 101 (by simp), h 103 (by simp), h1]
    exact fun h' => ⟨⟨rfl, rfl, h, h'⟩, trivial⟩

theorem sameParams_ok {l' : Loc} (hl : Same [103, 104, 105] l l') :
    sameParams.wp T (Tested [103, 104, 105] m z l (SameParams z (l 101) (l' 103))) m z l' := by
  have h1 := hl 101 (by simp)
  have body (o : Word) : (RO.need (.and (.and (.not (.lt (.peek 86 (v 101)) (v 105))) (.eq (.sub (.peek 86 (v 101)) (v 105)) (.peek 86 (v 103))))
        (.or (.eq (v 105) (.lit 1)) (.eq (.peek 108 (v 101)) (.lit 0)))) ;;
      forAll 104 (.peek 86 (v 103)) (RO.need (.eq (.peek 73 (.add (.add (.peek 87 (v 101)) (v 105)) (v 104)))
        (.peek 73 (.add (.peek 87 (v 103)) (v 104)))))).wp T
      (Tested [103, 104, 105] m z l (ParamsFrom z (l 101) (l' 103) o)) m z (updL l' 105 o) := by
    simp only [wp_seq, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff, ite_false, h1]
    intro e
    refine wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, (hl.set (x := 105) (by simp) o).trans h.2.2.1 (by simp), e, ?_⟩) (wp_forAll [104]
      (fun i => z 73 (z 87 (l 101) + o + i) = z 73 (z 87 (l' 103) + i)) (by simp)
      (fun _ h => by simp only [Exp.eval, h 103 (by simp)]) fun l2 h hc => ?_)
    · have := h.2.2.2
      simpa only [Exp.eval, updL, ite_true, Nat.reduceEqDiff, ite_false] using this
    · rw [wp_test]
      simp only [Cnd.holds, Exp.eval, h 101 (by simp), h 103 (by simp), h 105 (by simp), updL, ite_true, Nat.reduceEqDiff, ite_false, h1]
      exact fun h' => ⟨⟨rfl, rfl, h, h'⟩, trivial⟩
  rw [sameParams, wp_ite, wp_skip]
  refine ⟨fun c => ⟨rfl, rfl, hl, .inl c⟩, fun c => ?_⟩
  rw [wp_seq, wp_ite, wp_set, wp_set]
  refine ⟨fun d => ?_, fun d => ?_⟩
  · exact wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, .inr (by rw [if_pos (show z 91 (l' 103) &&& 128 = 0 from d)]; exact h.2.2.2)⟩) (body 0)
  · exact wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, .inr (by rw [if_neg (show ¬ z 91 (l' 103) &&& 128 = 0 from d)]; exact h.2.2.2)⟩) (body 1)

theorem repeats_ok : repeats.wp T (Tested [101, 103, 104, 105] m z l (∀ j < l 107, RepeatAt z j)) m z l := by
  refine wp_forAll [101, 103, 104, 105] (fun j => RepeatAt z j) (by simp) (fun _ h => h 107 (by simp)) fun l1 h hc => ?_
  have part {c : Cnd} {s : Stmt} {l2 : Loc} {P : Prop} (h2 : Same [103, 104] l1 l2)
      (hs : s.wp T (Tested [103, 104] m z l1 P) m z l2) :
      (Stmt.ite c s .skip).wp T (Tested [103, 104] m z l1 (c.holds m z l2 → P)) m z l2 := by
    rw [wp_ite, wp_skip]
    exact ⟨fun _ => wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩) hs,
      fun hc => ⟨rfl, rfl, h2, fun h => absurd h hc⟩⟩
  have list {a k : Nat} {l2 : Loc} {e : Word} {P : Prop} (h2 : Same [103, 104] l1 l2) (hP : P) :
      (sameList a k).wp T (Tested [103, 104] m z l1 (P ∧ SameList z a k (l1 101) e)) m z (updL l2 103 e) := by
    have := sameList_ok (m := m) (z := z) (a := a) (k := k) (h2.set (x := 103) (by simp) e)
    refine wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, hP, ?_⟩) this
    simpa [updL] using h.2.2.2
  have done {P Q : Prop} {R : Prop} : ∀ m' z' l', Tested [103, 104] m z l1 ((P ∧ Q) ∧ R) m' z' l' →
      Tested [103, 104] m z l1 (P ∧ Q ∧ R) m' z' l' := fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, and_assoc.mp h.2.2.2⟩
  simp only [repeatOk, wp_seq]
  have p2 := part (c := .eq (.peek 104 (v 101)) (.lit 2))
    (s := .set 103 (.peek 77 (v 101)) ;; sameCell 89 ;;
      RO.need (.and (.eq (.peek 76 (v 101)) (.peek 76 (v 103))) sameFlags) ;; sameList 87 86)
    (P := z 89 (l1 101) = z 89 (z 77 (l1 101)) ∧ (z 76 (l1 101) = z 76 (z 77 (l1 101)) ∧ SameFlags z (l1 101) (z 77 (l1 101))) ∧
      SameList z 87 86 (l1 101) (z 77 (l1 101))) (fun _ _ => rfl) (by
    simp only [sameFlags, sameCell, wp_seq, wp_set, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff, ite_false]
    exact fun h1 h2 => wp_mono done (list (fun _ _ => rfl) (And.intro h1 h2)))
  refine wp_mono (fun m' z' l2 ⟨b1, b2, b3, b4⟩ => ?_) p2
  subst b1 b2
  have e1 := b3 101 (by simp)
  have p3 := part (c := .eq (.peek 104 (v 101)) (.lit 3)) (s := .set 103 (.peek 77 (v 101)) ;; sameCell 89 ;;
      RO.need (.and (.eq (.peek 79 (v 101)) (.peek 66 (v 103))) (.eq (.peek 90 (v 101)) (.peek 78 (v 101)))) ;;
      sameList 87 86)
    (P := z' 89 (l1 101) = z' 89 (z' 77 (l1 101)) ∧
      (z' 79 (l1 101) = z' 66 (z' 77 (l1 101)) ∧ z' 90 (l1 101) = z' 78 (l1 101)) ∧
      SameList z' 87 86 (l1 101) (z' 77 (l1 101))) b3 (by
    simp only [sameCell, wp_seq, wp_set, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff, ite_false, e1]
    exact fun h1 h2 => wp_mono done (list b3 (And.intro h1 h2)))
  refine wp_mono (fun m1 z1 l3 ⟨c1, c2, c3, c4⟩ => ?_) p3
  subst c1 c2
  have e2 := c3 101 (by simp)
  have p4 := part (c := .eq (.peek 104 (v 101)) (.lit 4))
    (s := .set 103 (.peek 77 (.peek 67 (.peek 60 (.peek 66 (v 101))))) ;; sameCell 89 ;;
      RO.need (.or (.eq (.and (.peek 91 (v 103)) (.lit 4)) (.lit 0))
        (.eq (.mul (.lit 8) (.and (.peek 91 (v 101)) (.lit 2))) (.and (.peek 91 (v 103)) (.lit 16)))) ;;
      sameList 71 72)
    (P := z1 89 (l1 101) = z1 89 (z1 77 (z1 67 (z1 60 (z1 66 (l1 101))))) ∧
      (z1 91 (z1 77 (z1 67 (z1 60 (z1 66 (l1 101))))) &&& 4 = 0 ∨
        8 * (z1 91 (l1 101) &&& 2) = z1 91 (z1 77 (z1 67 (z1 60 (z1 66 (l1 101))))) &&& 16) ∧
      SameList z1 71 72 (l1 101) (z1 77 (z1 67 (z1 60 (z1 66 (l1 101)))))) c3 (by
    simp only [sameCell, wp_seq, wp_set, wp_test, Cnd.holds, Exp.eval, v, updL, ite_true, Nat.reduceEqDiff, ite_false, e2]
    exact fun h1 h2 => wp_mono done (list c3 (And.intro h1 h2)))
  refine wp_mono (fun m2 z2 l4 ⟨d1, d2, d3, d4⟩ => ?_) p4
  subst d1 d2
  have e3 := d3 101 (by simp)
  simp only [wp_ite, wp_skip, wp_seq, wp_set, Cnd.holds, Exp.eval, v, e3]
  simp only [Cnd.holds, Exp.eval, v, e1, e2] at b4 c4 d4
  have d3' : Same [103, 104, 105] l1 l4 := fun x hx => d3 x (by simp at hx ⊢; omega)
  refine ⟨fun hk => ?_, fun hk => ⟨⟨rfl, rfl, h.trans d3' (by simp), b4, c4, d4, fun h' => absurd h' hk⟩, by simp [e3]⟩⟩
  refine wp_mono (fun m3 z3 l5 ⟨g1, g2, g3, g4⟩ => ?_) (sameParams_ok (l := l1) (d3'.set (x := 103) (by simp) _))
  subst g1 g2
  exact ⟨⟨rfl, rfl, h.trans g3 (by simp), b4, c4, d4, fun _ => by simpa [updL] using g4⟩, g3 101 (by simp)⟩

end

theorem SameList.names {z : Scr} {N : Nat → Name} {a k : Nat} {j h : Word} (e : SameList z a k j h) :
    namesAt z N (z a j) (z k j) = namesAt z N (z a h) (z k h) := by
  rw [← e.1]
  exact List.map_congr_left fun i hi => by
    rw [e.2 (.ofNat 32 i) (by have := List.mem_range.mp hi; bv_omega)]

theorem isK_of_bits {t : IndType} {r : Recursor} {a b : Word} (ha : a.toNat = bits t.bools)
    (hb : b.toNat = bits [r.isUnsafe, r.k]) (h : a &&& 4 = 0 ∨ 8 * (b &&& 2) = a &&& 16) {i k p e l : Bool}
    (hf : t.flags = .v320 i k p e l) : r.k = k := by
  have ha : a = .ofNat 32 (bits t.bools) := by rw [← ha]; simp
  have hb : b = .ofNat 32 (bits [r.isUnsafe, r.k]) := by rw [← hb]; simp
  subst ha hb
  revert h
  simp only [IndType.bools, hf]
  cases t.isUnsafe <;> cases t.isRec <;> cases r.isUnsafe <;> cases r.k <;> cases i <;> cases k <;> cases p <;>
    cases e <;> cases l <;> decide

theorem bits_word {b : Word} {l : List Bool} (h : b.toNat = bits l) : b = .ofNat 32 (bits l) := by rw [← h]; simp

theorem flag_bits : ∀ x y i k p e l : Bool, let w : Word := .ofNat 32 (bits [x, y, true, i, k, p, e, l])
    w &&& 4 ≠ 0 ∧ (w &&& 16 = 0 ↔ k = false) ∧ (w &&& 128 = 0 ↔ l = false) ∧
      w.getLsbD 3 = i ∧ w.getLsbD 4 = k ∧ w.getLsbD 7 = l := by decide +kernel

theorem flags_of_bits {t h : IndType} {a b : Word} {c : Prop} (ha : a.toNat = bits t.bools) (hb : b.toNat = bits h.bools)
    (e : b &&& 4 = 0 ∨ a &&& 152 = b &&& 152 ∧ (b &&& 16 = 0 ∨ c)) {i k p e' l : Bool} (hh : h.flags = .v320 i k p e' l) :
    (k = true → c) ∧ ∀ i' k' p' e'' l', t.flags = .v320 i' k' p' e'' l' → i' = i ∧ k' = k ∧ l' = l := by
  have bit (n : Nat) (hn : (152 : Word).getLsbD n = true) (x y : Word) (h : x &&& 152 = y &&& 152) : x.getLsbD n = y.getLsbD n := by
    have := congrArg (·.getLsbD n) h
    simpa only [BitVec.getLsbD_and, hn, Bool.and_true] using this
  have hb := bits_word hb
  simp only [IndType.bools, hh] at hb
  have gb := flag_bits h.isUnsafe h.isRec i k p e' l
  rw [← hb] at gb
  obtain ⟨g1, g2, -, gb⟩ := gb
  obtain ⟨e1, e2⟩ := e.resolve_left g1
  refine ⟨fun hk => e2.resolve_left fun h => absurd (hk.symm.trans (g2.mp h)) (by decide), fun i' k' p' e'' l' ht => ?_⟩
  have ha := bits_word ha
  simp only [IndType.bools, ht] at ha
  have ga := (flag_bits t.isUnsafe t.isRec i' k' p' e'' l').2.2.2
  rw [← ha] at ga
  exact ⟨ga.1.symm.trans ((bit 3 (by decide) _ _ e1).trans gb.1), ga.2.1.symm.trans ((bit 4 (by decide) _ _ e1).trans gb.2.1),
    ga.2.2.symm.trans ((bit 7 (by decide) _ _ e1).trans gb.2.2)⟩

theorem large_bit {h : IndType} {b : Word} (hb : b.toNat = bits h.bools) {i k p e l : Bool} (hh : h.flags = .v320 i k p e l) :
    b &&& 4 ≠ 0 ∧ (b &&& 128 = 0 ↔ l = false) := by
  have hb := bits_word hb
  simp only [IndType.bools, hh] at hb
  have g := flag_bits h.isUnsafe h.isRec i k p e l
  rw [← hb] at g
  exact ⟨g.1, g.2.2.1⟩

theorem ParamsFrom.names {z : Scr} {N : Nat → Name} {j h : Word} : (ParamsFrom z j h 0 → namesAt z N (z 87 j) (z 86 j) =
      namesAt z N (z 87 h) (z 86 h)) ∧
    (ParamsFrom z j h 1 → namesAt z N (z 87 j) (z 86 j) = N (z 73 (z 87 j)).toNat :: namesAt z N (z 87 h) (z 86 h)) := by
  have at' {o : Word} (e : ParamsFrom z j h o) (i : Nat) (hi : i ∈ List.range (z 86 h).toNat) :
      z 73 (z 87 j + o + .ofNat 32 i) = z 73 (z 87 h + .ofNat 32 i) := e.2 _ (by have := List.mem_range.mp hi; bv_omega)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have hn : z 86 j = z 86 h := by have := e.1.1.2; bv_omega
    rw [hn]
    refine List.map_congr_left fun i hi => ?_
    have := at' e i hi
    rw [show z 87 j + 0 = z 87 j by bv_omega] at this
    rw [this]
  · have hn : (z 86 j).toNat = (z 86 h).toNat + 1 := by have := e.1.1; bv_omega
    simp only [namesAt, hn, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun i hi => ?_⟩
    simp only [Function.comp]
    rw [← at' e i hi, show z 87 j + 1 + .ofNat 32 i = z 87 j + .ofNat 32 (i + 1) by bv_omega]

section
variable {f : File} {m : Mem} {z : Scr} {n nc : Word} {nd : Nat} {N : Nat → Name} {I : Nat → Bool × Info}
  {spell : String → List Nat} (hN : Names spell z n.toNat N)
  (hr : Read m z n.toNat nc.toNat nd N I f)
  (inj : ∀ a b : Word, a ≤ n → b ≤ n → N a.toNat = N b.toNat → a = b)
  (back : ∀ j < nc, z 66 j ≤ n ∧ z 67 (z 66 j) = j)
  (hb : ∀ j < nc, (z 104 j = 2 → TypeOk z nc j) ∧ (z 104 j = 3 → CtorOk z nc j) ∧ NameOk z nc j)
  (hR : ∀ j < nc, RepeatAt z j)

include hN hr inj back hb hR in
theorem repeats_records : Repeats f.records := by
  have same {j k : Word} (hj : j < nc) (hk : k < nc) (e : N (z 66 j).toNat = N (z 66 k).toNat) : j = k := by
    have ⟨a1, a2⟩ := back j hj
    have ⟨b1, b2⟩ := back k hk
    exact a2.symm.trans ((congrArg (z 67) (inj _ _ a1 b1 e)).trans b2)
  have type {t : IndType} (h : .type t ∈ f.records) : ∃ j < nc, z 104 j = 2 ∧ t.name = N (z 66 j).toNat ∧
      TypeAt m z n.toNat N j t ∧ TypeOk z nc j := by
    obtain ⟨j, hj, e, h2, hn⟩ := record_const hr.consts hr.infos h
    exact ⟨j, hj, h2, hn, hr.type j (BitVec.lt_def.mp hj) t e, (hb j hj).1 h2⟩
  have first {h : IndType} {j k : Word} (hj : j < nc) (hk : k < nc) (hh : TypeAt m z n.toNat N j h) (h0 : TypeOk z nc j)
      (h2 : z 104 k = 2) (hd : h.all.head? = some (N (z 66 j).toNat)) (hm : N (z 66 k).toNat ∈ h.all) : z 77 k = j := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := h0
    have hp : 0 < z 72 j := by bv_omega
    have hself : z 77 j = j := by
      rw [hh.all, head_namesAt hp] at hd
      have := a7 0 hp
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, a6] at this
      rw [this] at hd
      exact same a1 hj (Option.some.inj hd)
    rw [hh.all] at hm
    obtain ⟨i, hi, e⟩ := mem_namesAt.mp hm
    obtain ⟨c1, c2, _, c4, _⟩ := a8 hself i hi
    rw [← same hk c1 (by rw [c2]; exact e)] at c4
    exact c4
  refine ⟨fun h t hh ht hd hm => ?_, fun t c i ht hc hi => ?_, fun h r hh hr' hd hm => ?_⟩
  · obtain ⟨j, hj, _, n1, a1, b1⟩ := type hh
    obtain ⟨k, hk, h2, n2, a2, _⟩ := type ht
    have e := first hj hk a1 b1 h2 (by rw [hd, n1]) (n2 ▸ hm)
    obtain ⟨r1, ⟨r2, r4⟩, r3⟩ := (hR k hk).type h2
    rw [e] at r1 r2 r3 r4
    refine ⟨?_, by rw [← a2.nparams, r1, a1.nparams], by rw [← a2.nnested, r2, a1.nnested], fun i k' p e' l hf => ?_⟩
    rotate_left
    · obtain ⟨c1, c2⟩ := flags_of_bits a2.bools a1.bools r4 hf
      exact ⟨fun hk => by rw [a1.all, namesAt_length, c1 hk]; rfl, c2⟩
    rw [show t.params = _ from a2.const.params, r3.names]
    exact a1.const.params.symm
  · obtain ⟨j, hj, _, n1, a1, _, _, _, _, _, _, _, _, b1⟩ := type ht
    obtain ⟨k, hk, e, h3, n2⟩ := record_const hr.consts hr.infos hc
    have a2 := hr.ctor k (BitVec.lt_def.mp hk) c e
    rw [a1.ctors, namesAt, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨i', hi', hi⟩ := hi
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi'
    simp only [List.getElem_range, List.length_range] at hlt hi
    obtain ⟨c1, c2, _, c4, c5⟩ := b1 (.ofNat 32 i) (by have := (z 75 j).isLt; bv_omega)
    have ek : k = z 67 (z 73 (z 74 j + .ofNat 32 i)) := same hk c1 (by rw [c2, hi]; exact n2.symm)
    rw [← ek] at c4 c5
    obtain ⟨r1, ⟨r2, r3⟩, r4⟩ := (hR k hk).ctor h3
    rw [c4] at r1 r2 r4
    refine ⟨by rw [a2.induct.2, r2]; exact n1.symm, ?_, ?_, by rw [← a2.nparams, r1, a1.nparams]⟩
    · rw [← a2.cidx, r3, c5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (z 75 j).isLt)]
    · rw [show c.params = _ from a2.const.params, r4.names]
      exact a1.const.params.symm
  · obtain ⟨j, hj, _, n1, a1, b1⟩ := type hh
    obtain ⟨k, hk, e, h4, n2⟩ := record_const hr.consts hr.infos hr'
    have a2 := hr.recr k (BitVec.lt_def.mp hk) r e
    obtain ⟨b0, _⟩ := (hb k hk).2.2 h4
    obtain ⟨T, s, hT, hs'⟩ : ∃ T s, T ∈ h.all ∧ r.name = T.str s := by
      rcases List.mem_append.mp hm with h' | h'
      · obtain ⟨T, hT, e⟩ := List.mem_map.mp h'
        exact ⟨T, _, hT, e.symm⟩
      · obtain ⟨i, _, e⟩ := List.mem_map.mp h'
        exact ⟨_, _, by rw [List.headD_eq_head?_getD, hd]; exact List.mem_of_head? hd, e.symm⟩
    have h60 : z 60 (z 66 k) ≤ n ∧ N (z 60 (z 66 k)).toNat = T := by
      obtain ⟨p1, ⟨s', _, _, p4⟩ | ⟨_, p4⟩⟩ := hN.name _ b0 (BitVec.le_def.mp (back k hk).1) <;>
        rw [← n2, show Info.name (.recursor r) = _ from hs'] at p4
      rotate_left; · cases p4
      injection p4 with p4 p5
      exact ⟨by have := (back k hk).1; bv_omega, p4.symm⟩
    obtain ⟨_, _, a3, _, _, _, _, a8, _⟩ := id b1
    obtain ⟨g1, g2, g3⟩ : z 67 (z 60 (z 66 k)) < nc ∧ z 66 (z 67 (z 60 (z 66 k))) = z 60 (z 66 k) ∧
        z 104 (z 67 (z 60 (z 66 k))) = 2 := by
      have ⟨⟨⟨g1, g2⟩, g3, _⟩, _⟩ := ((hb k hk).2.2 h4).2.1
      exact ⟨g1, g2, g3⟩
    have e1 := first hj g1 a1 b1 g3 (by rw [hd, n1]) (by rw [g2, h60.2]; exact hT)
    obtain ⟨r1, r2, r3⟩ := (hR k hk).recr h4
    rw [e1] at r1 r2 r3
    have r4 := (hR k hk).params h4
    rw [e1] at r4
    refine ⟨by rw [a2.all, r3.names, a1.all], by rw [← a2.nparams, r1, a1.nparams], fun i k' p e l hf => ⟨isK_of_bits a1.bools a2.bools r2 hf, ?_⟩⟩
    obtain ⟨g4, g5⟩ := large_bit a1.bools hf
    have r4 := r4.resolve_left g4
    have p1 : r.params = _ := a2.const.params
    have p2 : h.params = _ := a1.const.params
    cases l with
    | false =>
      rw [if_pos (g5.mpr rfl)] at r4
      have r0 := a2.rules.1
      rw [r4.1.2.resolve_left (by decide)] at r0
      exact ⟨by rw [p1, p2]; exact ParamsFrom.names.1 r4, List.length_eq_zero_iff.mp r0⟩
    | true => rw [if_neg fun h => absurd (g5.mp h) (by decide)] at r4; exact ⟨_, by rw [p1, p2]; exact ParamsFrom.names.2 r4⟩

end

end Soulgem.GateW
