module

public import Soulgem.Checker.Gate.Names
/-! Inductive blocks, in the read-only language: every type, constructor and recursor belongs to one block. The search gives the block of each type and
constructor and its place in it. -/

@[expose] public section

namespace Soulgem.GateW

open RO

/-! Arrays, by constant: 104 kind (1 plain, 2 type, 3 constructor, 4 recursor, 5 quotient); for a type, 72 names from 71 on in
array 73, 75 constructors from 74 on, 76 nested recursors. From the search: 77 first type of the block, 78 place there. -/

def listed (a n : Nat) (κ : Word) : Stmt :=
  forAll 104 (.peek n (v 101)) (.set 106 (.peek 73 (.add (.peek a (v 101)) (v 104))) ;;
    .set 105 (.peek 67 (v 106)) ;; need (.lt (v 105) (v 107)) ;;
    need (.eq (.peek 66 (v 105)) (v 106)) ;; need (.eq (.peek 104 (v 105)) (.lit κ)) ;;
    need (.eq (.peek 77 (v 105)) (v 101)) ;; need (.eq (.peek 78 (v 105)) (v 104)))

def typeOk : Stmt :=
  .set 103 (.peek 77 (v 101)) ;; need (.lt (v 103) (v 107)) ;; need (.eq (.peek 104 (v 103)) (.lit 2)) ;;
  need (.eq (.peek 72 (v 103)) (.peek 72 (v 101))) ;; need (.lt (.peek 78 (v 101)) (.peek 72 (v 101))) ;;
  need (.eq (.peek 73 (.add (.peek 71 (v 103)) (.peek 78 (v 101)))) (.peek 66 (v 101))) ;;
  need (.eq (.peek 73 (.peek 71 (v 103))) (.peek 66 (v 103))) ;;
  forAll 104 (.peek 72 (v 101)) (need (.eq (.peek 73 (.add (.peek 71 (v 101)) (v 104)))
    (.peek 73 (.add (.peek 71 (v 103)) (v 104))))) ;;
  .ite (.eq (v 103) (v 101)) (listed 71 72 2) .skip ;;
  listed 74 75 3

def ctorOk : Stmt :=
  .set 103 (.peek 77 (v 101)) ;; need (.lt (v 103) (v 107)) ;; need (.eq (.peek 104 (v 103)) (.lit 2)) ;;
  need (.lt (.peek 78 (v 101)) (.peek 75 (v 103))) ;;
  need (.eq (.peek 73 (.add (.peek 74 (v 103)) (.peek 78 (v 101)))) (.peek 66 (v 101)))

def byte (i : Word) : Exp := .peek 64 (.add (v 109) (.lit i))

def isDigit (e : Exp) : Cnd := .and (.not (.lt e (.lit 48))) (.lt e (.lit 58))

def generated : Cnd :=
  .and (.and (.and (.lt (v 103) (v 107)) (.eq (.peek 66 (v 103)) (v 108)))
    (.and (.eq (.peek 104 (v 103)) (.lit 2)) (.eq (.peek 61 (v 102)) (.lit 0))))
  (.and (.and (.eq (byte 0) (.lit 114)) (.and (.eq (byte 1) (.lit 101)) (.eq (byte 2) (.lit 99))))
    (.or (.eq (v 110) (.lit 3)) (.and (.lt (.lit 4) (v 110))
      (.and (.eq (byte 3) (.lit 95)) (isDigit (byte 4))))))

def nested : Stmt :=
  need (.eq (.peek 73 (.peek 71 (v 103))) (v 108)) ;; need (.lt (.lit 0) (.peek 72 (v 103))) ;;
  need (.lt (v 110) (.lit 14)) ;;
  need (.lt (.lit 48) (byte 4)) ;; .set 111 (.sub (byte 4) (.lit 48)) ;; .set 104 (.lit 5) ;;
  .loop (v 110) (.lt (v 104) (v 110)) (.set 105 (.peek 64 (.add (v 109) (v 104))) ;;
    need (isDigit (v 105)) ;;
    .set 111 (.add (.mul (.lit 10) (v 111)) (.sub (v 105) (.lit 48))) ;; inc 104) ;;
  need (.not (.lt (.peek 76 (v 103)) (v 111)))

def nameOk : Stmt :=
  .set 102 (.peek 66 (v 101)) ;;
  .ite (.eq (.peek 104 (v 101)) (.lit 4)) (need (.lt (.lit 0) (v 102)) ;; .set 108 (.peek 60 (v 102)) ;;
    .set 103 (.peek 67 (v 108)) ;; .set 109 (.peek 62 (v 102)) ;; .set 110 (.peek 63 (v 102)) ;;
    need generated ;; .ite (.eq (v 110) (.lit 3)) .skip nested) .skip

def blocks : Stmt :=
  forAll 101 (v 107) (.ite (.eq (.peek 104 (v 101)) (.lit 2)) typeOk .skip ;;
    .ite (.eq (.peek 104 (v 101)) (.lit 3)) ctorOk .skip ;;
    nameOk)

section
variable {m : Mem} {z : Scr} {l : Loc}

def ListedAt (z : Scr) (nc j a κ i : Word) : Prop := z 67 (z 73 (a + i)) < nc ∧
  z 66 (z 67 (z 73 (a + i))) = z 73 (a + i) ∧ z 104 (z 67 (z 73 (a + i))) = κ ∧
  z 77 (z 67 (z 73 (a + i))) = j ∧ z 78 (z 67 (z 73 (a + i))) = i

def Listed (z : Scr) (nc j a n κ : Word) : Prop := ∀ i < n, ListedAt z nc j a κ i

def TypeOk (z : Scr) (nc j : Word) : Prop :=
  z 77 j < nc ∧ z 104 (z 77 j) = 2 ∧ z 72 (z 77 j) = z 72 j ∧ z 78 j < z 72 j ∧
  z 73 (z 71 (z 77 j) + z 78 j) = z 66 j ∧ z 73 (z 71 (z 77 j)) = z 66 (z 77 j) ∧
  (∀ i < z 72 j, z 73 (z 71 j + i) = z 73 (z 71 (z 77 j) + i)) ∧
  (z 77 j = j → Listed z nc j (z 71 j) (z 72 j) 2) ∧ Listed z nc j (z 74 j) (z 75 j) 3

def CtorOk (z : Scr) (nc j : Word) : Prop :=
  z 77 j < nc ∧ z 104 (z 77 j) = 2 ∧ z 78 j < z 75 (z 77 j) ∧
  z 73 (z 74 (z 77 j) + z 78 j) = z 66 j

def Generated (z : Scr) (nc i : Word) : Prop :=
  ((z 67 (z 60 i) < nc ∧ z 66 (z 67 (z 60 i)) = z 60 i) ∧ z 104 (z 67 (z 60 i)) = 2 ∧ z 61 i = 0) ∧
  (z 64 (z 62 i + 0) = 114 ∧ z 64 (z 62 i + 1) = 101 ∧ z 64 (z 62 i + 2) = 99) ∧
  (z 63 i = 3 ∨ 4 < z 63 i ∧ z 64 (z 62 i + 3) = 95 ∧
    ¬ z 64 (z 62 i + 4) < 48 ∧ z 64 (z 62 i + 4) < 58)

def Nested (z : Scr) (i : Word) : Prop :=
  z 73 (z 71 (z 67 (z 60 i))) = z 60 i ∧ 0 < z 72 (z 67 (z 60 i)) ∧
  ∃ x : Nat, 0 < x ∧ x ≤ (z 76 (z 67 (z 60 i))).toNat ∧
    (run (z 64) (z 62 i) (z 63 i).toNat).drop 4 = (Nat.toDigits 10 x).map (·.toNat)

def NameOk (z : Scr) (nc j : Word) : Prop :=
  z 104 j = 4 → 0 < z 66 j ∧ Generated z nc (z 66 j) ∧ (z 63 (z 66 j) ≠ 3 → Nested z (z 66 j))

abbrev S : List Nat := [102, 103, 104, 105, 106, 108, 109, 110, 111]

macro "wsimp" : tactic => `(tactic| simp only [wp_seq, wp_set, wp_test, wp_ite, wp_skip, Cnd.holds,
  Exp.eval, v, updL, ite_true, Nat.reduceEqDiff, ite_false])

theorem listed_ok {a n : Nat} {κ : Word} {l' : Loc} (hl : Same S l l') :
    (listed a n κ).wp T (Tested S m z l (Listed z (l 107) (l 101) (z a (l 101)) (z n (l 101)) κ)) m z l' := by
  have h1 := hl 101 (by simp)
  have h7 := hl 107 (by simp)
  refine wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, hl.trans h.2.2.1 (by simp), ?mono⟩) (wp_forAll [104, 105, 106]
    (ListedAt z (l 107) (l 101) (z a (l 101)) κ) (by simp) (fun _ h => by simp only [Exp.eval, v, h 101 (by simp)]) fun l'' h hc => ?body)
  case body =>
    have e1 := (h 101 (by simp)).trans h1
    have e7 := (h 107 (by simp)).trans h7
    wsimp
    rw [e1, e7]
    exact fun a1 a2 a3 a4 a5 => ⟨⟨rfl, rfl, (h.set (by simp) _).set (by simp) _, a1, a2, a3, a4, a5⟩, trivial⟩
  case mono =>
    have h := h.2.2.2
    simp only [Exp.eval, v, h1] at h
    exact h

theorem typeOk_ok {l' : Loc} (hl : Same S l l') :
    typeOk.wp T (Tested S m z l (TypeOk z (l 107) (l 101))) m z l' := by
  have h1 := hl 101 (by simp)
  have h7 := hl 107 (by simp)
  unfold typeOk
  wsimp
  rw [h1, h7]
  intro a1 a2 a3 a4 a5 a6
  have hl1 : Same S l (updL l' 103 (z 77 (l 101))) := hl.set (by simp) _
  have e1 := hl1 101 (by simp)
  have e3 : updL l' 103 (z 77 (l 101)) 103 = z 77 (l 101) := by simp [updL]
  refine wp_mono (fun m z l2 ⟨b1, b2, b3, b4⟩ => ?mono) (wp_forAll [104] (fun i =>
    z 73 (z 71 (l 101) + i) = z 73 (z 71 (z 77 (l 101)) + i)) (by simp)
    (fun _ h => by simp only [Exp.eval, v, h 101 (by simp)]) fun l2 h hc => ?body)
  case mono =>
    subst b1 b2
    have hl2 := hl1.trans b3 (by simp)
    have c1 := hl2 101 (by simp)
    have c3 := (b3 103 (by simp)).trans e3
    simp only [Exp.eval, e1] at b4
    simp only [wp_ite, wp_skip, Cnd.holds, Exp.eval, c1, c3]
    constructor
    · intro hh
      refine wp_mono (fun m z l3 ⟨d1, d2, d3, d4⟩ => ?_) (listed_ok hl2)
      subst d1 d2
      refine wp_mono (fun _ _ l4 ⟨f1, f2, f3, f4⟩ => ?_) (listed_ok d3)
      exact ⟨f1, f2, f3, a1, a2, a3, a4, a5, a6, b4, fun _ => d4, f4⟩
    · intro hh
      refine wp_mono (fun _ _ l4 ⟨f1, f2, f3, f4⟩ => ?_) (listed_ok hl2)
      exact ⟨f1, f2, f3, a1, a2, a3, a4, a5, a6, b4, fun h => absurd h hh, f4⟩
  case body =>
    wsimp
    rw [h 101 (by simp), h 103 (by simp), e1, e3]
    exact fun h' => ⟨⟨rfl, rfl, h, h'⟩, trivial⟩

theorem ctorOk_ok {l' : Loc} (hl : Same S l l') :
    ctorOk.wp T (Tested S m z l (CtorOk z (l 107) (l 101))) m z l' := by
  unfold ctorOk
  wsimp
  rw [hl 101 (by simp), hl 107 (by simp)]
  exact fun a1 a2 a3 a4 => ⟨rfl, rfl, hl.set (by simp) _, a1, a2, a3, a4⟩

theorem digitChar_toNat (d : Nat) (h : d < 10) : (Nat.digitChar d).toNat = d + 48 := by
  have e : Nat.digitChar d = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][d] := by
    match d, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => simp
  rw [e]
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

theorem digit_step {x : Nat} {b : Word} (hx : 0 < x) (h : ¬ b < 48) (h' : b < 58) :
    Nat.toDigits 10 (10 * x + (b.toNat - 48)) = Nat.toDigits 10 x ++ [Nat.digitChar (b.toNat - 48)] ∧
      (Nat.digitChar (b.toNat - 48)).toNat = b.toNat := by
  have hd : b.toNat - 48 < 10 := by bv_omega
  constructor
  · rw [Nat.toDigits_of_base_le (by omega) (by omega)]
    rw [show (10 * x + (b.toNat - 48)) / 10 = x by omega,
      show (10 * x + (b.toNat - 48)) % 10 = b.toNat - 48 by omega]
  · rw [digitChar_toNat _ hd]; bv_omega

theorem run_drop (f : Word → Word) (a : Word) {n k : Nat} :
    (run f a n).drop k = (List.range (n - k)).map fun i => (f (a + .ofNat 32 (k + i))).toNat := by
  refine List.ext_getElem (by simp [run]) fun i h1 h2 => ?_
  simp [run]

def tail (z : Scr) (i : Word) (k : Nat) : List Nat :=
  (List.range k).map fun e => (z 64 (z 62 i + .ofNat 32 (4 + e))).toNat

theorem nested_ok {l' : Loc} {i : Word} (hl : Same S l l') (h3 : l' 103 = z 67 (z 60 i))
    (h8 : l' 108 = z 60 i) (h9 : l' 109 = z 62 i) (h10 : l' 110 = z 63 i) (hg : 4 < z 63 i)
    (hd : z 64 (z 62 i + 4) < 58) : nested.wp T (Tested S m z l (Nested z i)) m z l' := by
  unfold nested byte isDigit
  wsimp
  rw [h3, h8, h9, h10]
  intro a1 a2 a3 a4
  refine wp_loop (I := fun k m' z' l2 => m' = m ∧ z' = z ∧ Same [104, 105, 111] l' l2 ∧
    5 ≤ (l2 104).toNat ∧ (l2 104).toNat ≤ (z 63 i).toNat ∧ (z 63 i).toNat ≤ (l2 104).toNat + k ∧
    0 < (l2 111).toNat ∧ (l2 111).toNat < 10 ^ ((l2 104).toNat - 4) ∧
    (Nat.toDigits 10 (l2 111).toNat).map (·.toNat) = tail z i ((l2 104).toNat - 4)) ?_ ?_ ?_
  · have hb : (z 64 (z 62 i + 4) - 48).toNat = (z 64 (z 62 i + 4)).toNat - 48 := by bv_omega
    refine ⟨rfl, rfl, (Same.set (fun _ _ => rfl) (by simp) _).set (by simp) _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Exp.eval, updL, ite_true, Nat.reduceEqDiff, ite_false]
    · decide
    · bv_omega
    · rw [h10]; bv_omega
    · bv_omega
    · show _ < 10 ^ 1
      bv_omega
    · show _ = tail z i 1
      rw [hb]
      have hlt : (z 64 (z 62 i + 4)).toNat - 48 < 10 := by bv_omega
      rw [Nat.toDigits_of_lt_base hlt]
      simp only [tail, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, digitChar_toNat _ hlt]
      show [_] = [(z 64 (z 62 i + 4)).toNat]
      rw [Nat.sub_add_cancel (by bv_omega)]
  · rintro k m z l2 ⟨rfl, rfl, b1, b2, b3, b4, b5, b6, b7⟩ hc
    simp only [Cnd.holds, Exp.eval, v, b1 110 (by simp), h10] at hc
    unfold inc
    wsimp
    rw [b1 109 (by simp), h9]
    rintro ⟨c1, c2⟩
    have hp : (10 : Nat) ^ ((l2 104).toNat - 4) ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) (by bv_omega)
    have hs : (l2 104 + 1).toNat - 4 = (l2 104).toNat - 4 + 1 := by bv_omega
    have hx : (10 * l2 111 + (z 64 (z 62 i + l2 104) - 48)).toNat =
        10 * (l2 111).toNat + ((z 64 (z 62 i + l2 104)).toNat - 48) := by bv_omega
    have ⟨d1, d2⟩ := digit_step b5 c1 c2
    refine ⟨by trivial, by trivial, ((b1.set (by simp) _).set (by simp) _).set (by simp) _, by bv_omega, by bv_omega,
      by bv_omega, by omega, ?_, ?_⟩
    · rw [hs, hx, Nat.pow_succ]; bv_omega
    · rw [hs, hx, d1, List.map_append, b7]
      simp only [tail, List.range_succ, List.map_append, List.map_cons, List.map_nil, d2]
      rw [show BitVec.ofNat 32 (4 + ((l2 104).toNat - 4)) = l2 104 by bv_omega]
  · rintro k m z l2 ⟨rfl, rfl, b1, b2, b3, b4, b5, b6, b7⟩ hc
    simp only [Cnd.holds, Exp.eval, v, b1 110 (by simp), h10] at hc
    wsimp
    rw [b1 103 (by simp), h3]
    refine fun c => ⟨rfl, rfl, hl.trans b1 (by simp), a1, a2, _, b5, by bv_omega, ?_⟩
    rw [b7, tail, run_drop, show (l2 104).toNat = (z 63 i).toNat by rcases hc with hc | hc <;> bv_omega]

theorem nameOk_ok {l' : Loc} (hl : Same S l l') :
    nameOk.wp T (Tested S m z l (NameOk z (l 107) (l 101))) m z l' := by
  unfold nameOk generated isDigit byte
  wsimp
  rw [hl 101 (by simp), hl 107 (by simp)]
  have hl1 (a b c d e : Word) : Same S l (updL (updL (updL (updL (updL l' 102 a) 108 b) 103 c) 109 d) 110 e) :=
    ((((hl.set (by simp) _).set (by simp) _).set (by simp) _).set (by simp) _).set (by simp) _
  refine ⟨fun a2 a1 a3 => ⟨fun a4 => ?_, fun a4 => ?_⟩, fun a2 => ?_⟩
  · exact ⟨rfl, rfl, hl1 _ _ _ _ _, fun _ => ⟨a1, a3, fun h => absurd a4 h⟩⟩
  · have h5 := a3.2.2.resolve_left a4
    refine wp_mono (fun _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun _ => ⟨a1, a3, fun _ => h4⟩⟩)
      (nested_ok (hl1 _ _ _ _ _) ?_ ?_ ?_ ?_ h5.1 h5.2.2.2) <;> simp [updL]
  · exact ⟨rfl, rfl, hl.set (by simp) _, fun h => absurd h a2⟩

theorem blocks_ok : blocks.wp T (fun m' z' l' => Kept m z l m' z' l' ∧ ∀ j < l 107,
    (z 104 j = 2 → TypeOk z (l 107) j) ∧ (z 104 j = 3 → CtorOk z (l 107) j) ∧
    NameOk z (l 107) j) m z l := by
  refine wp_mono (fun _ _ _ h => kept h (by simp) (by simp)) (wp_forAll (101 :: S) (fun j =>
    (z 104 j = 2 → TypeOk z (l 107) j) ∧ (z 104 j = 3 → CtorOk z (l 107) j) ∧
    NameOk z (l 107) j) (by simp) (fun _ h => h 107 (by simp)) fun l1 h hc => ?_)
  have e7 := h 107 (by simp)
  have part {c : Cnd} {s : Stmt} {l2 : Loc} {P : Prop} (h2 : Same S l1 l2)
      (hs : s.wp T (Tested S m z l1 P) m z l2) :
      (Stmt.ite c s .skip).wp T (Tested S m z l1 (c.holds m z l2 → P)) m z l2 := by
    rw [wp_ite, wp_skip]
    exact ⟨fun _ => wp_mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩) hs,
      fun hc => ⟨rfl, rfl, h2, fun h => absurd h hc⟩⟩
  rw [wp_seq]
  refine wp_mono (fun m z l2 ⟨b1, b2, b3, b4⟩ => ?_) (part (fun _ _ => rfl) (typeOk_ok (fun _ _ => rfl)))
  subst b1 b2
  rw [wp_seq]
  refine wp_mono (fun m z l3 ⟨b1, b2, b5, b6⟩ => ?_) (part b3 (ctorOk_ok b3))
  subst b1 b2
  refine wp_mono (fun m z l4 ⟨c1, c2, c3, c4⟩ => ?_) (nameOk_ok b5)
  subst c1 c2
  simp only [Cnd.holds, Exp.eval, v, e7, b3 101 (by simp)] at b4 b6 c4
  exact ⟨⟨rfl, rfl, h.trans c3 (by simp), b4, b6, c4⟩, c3 101 (by simp)⟩

end

end Soulgem.GateW
