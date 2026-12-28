module

public import Soulgem.Theory.Native.NatClaims

/-! Fills the columns and counters of native operations and literals; ids go above all names. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)

variable {Φ : Table} {C : Fixed Φ} {P : Fn → Stmt} {n : Nat} {M m m' : Mem} {l : Loc} {pn : Nat → Name} {I : Nat → Nat} {r : Nat}

def setNames : List Name := opNames ++ [`ByteArray.size, `ByteArray.getAsNat!] ++ fixedNames ++ [`String, `ByteArray, `UInt8, `UInt8.ofNat, `List.nil,
  `List.cons, `Array.mk, `ByteArray.mk, `String.ofList, `Char, `Char.ofNat]

def savedE (j : Nat) : Exp := L .na #(2 ^ 31 + j)

def saveP : Nat → List Nat → Stmt
  | _, [] => .skip
  | j, e :: es => .ite (L .gl #144 ≺ hintE #e) (.store .na #(2 ^ 31 + j) #0) (.store .na #(2 ^ 31 + j) (hintE #e)) ;; saveP (j + 1) es

/-- Local 7: `2 ^ 31` if a name so far is outside; 11: greatest row; 10: 0 if a name has no row. -/
def usesP : List Nat → Stmt
  | [] => .skip
  | j :: js => 8 ≔ L .ci (savedE j) ;; .ite (.not (savedE j ≐ #0) ⋏ .not (&8 ≐ #0) ⋏ &8 ≺ #(2 ^ 30))
      (when (&11 ≺ &8) (11 ≔ &8) ;; when (.not (L .co &8 ≐ #0)) (7 ≔ #(2 ^ 31))) (10 ≔ #0) ;; usesP js

def litP (k : Nat) (js : List Nat) (c : Cnd) : Stmt :=
  10 ≔ #1 ;; 11 ≔ #0 ;; 7 ≔ #0 ;; usesP js ;; when (.not (&10 ≐ #0) ⋏ c) (.store .gl #(100 + k) (&7 ⊞ &11 ⊞ #1))

/-- Local 20: the duties that failed; an operation comes with those that it rests on. -/
def passed (rests : Nat) : Cnd := .and &20 #rests ≐ #0

def opsP : List (Nat × Nat) → Stmt
  | [] => .skip
  | (j, rests) :: js => when (.not (savedE j ≐ #0) ⋏ passed rests) (.store .na (savedE j) #(j + 1)) ;; opsP js

def idsP : List (Nat × Nat) → Stmt
  | [] => .skip
  | (k, j) :: ks => .store .gl #k (savedE j) ;; idsP ks

def ctorPlaces : List (Nat × Nat) := [(60, 16), (61, 17), (62, 18), (63, 19)]
def litPlaces : List (Nat × Nat) := [(70, 20), (71, 21), (72, 22), (73, 23), (74, 24), (75, 25), (76, 26), (77, 14), (78, 15)]
def idPlaces : List (Nat × Nat) := ctorPlaces ++ litPlaces
def natPlaces : List Nat := [16, 17]
def bytePlaces : List Nat := natPlaces ++ [27, 26, 24, 25, 22, 23]
def strPlaces : List Nat := natPlaces ++ [24, 25, 28, 29, 30]

def setP (ops : List (Nat × Nat)) (texts : Nat) : Stmt :=
  opsP ops ;; when (passed texts) (.store .gl #79 #1 ;; idsP litPlaces ;; litP 1 strPlaces (#0 ≐ #0) ;; litP 2 bytePlaces (#0 ≐ #0))

theorem uses_ok {Q : Mem → Loc → Prop} : ∀ {js : List Nat} {done : List Nat} {l : Loc}, (∀ j ∈ js, rd m .na (2 ^ 31 + j) = I j ∧ j < 2 ^ 30) →
    (l 11 < 2 ^ 30 ∧ (l 7 = 0 ∨ l 7 = 2 ^ 31) ∧ (l 10 ≠ 0 → ∀ j ∈ done, I j ≠ 0 ∧ rd m .ci (I j) ≠ 0 ∧ rd m .ci (I j) ≤ l 11 ∧ (rd m .co (rd m .ci (I j)) ≠ 0 → l 7 = 2 ^ 31))) →
    (∀ l', (l' 11 < 2 ^ 30 ∧ (l' 7 = 0 ∨ l' 7 = 2 ^ 31) ∧ (l' 10 ≠ 0 → ∀ j ∈ done ++ js, I j ≠ 0 ∧ rd m .ci (I j) ≠ 0 ∧ rd m .ci (I j) ≤ l' 11 ∧
      (rd m .co (rd m .ci (I j)) ≠ 0 → l' 7 = 2 ^ 31))) → (∀ x, 12 ≤ x → l' x = l x) → Q m l') → wp P (fun _ => True) n (usesP js) Q m l
  | [], done, l, _, h, hQ => wp_skip (hQ l (by rwa [List.append_nil]) fun _ _ => rfl)
  | j :: js, done, l, hs, ⟨h1, h2, h3⟩, hQ => by
    obtain ⟨s1, s2⟩ := hs j (.head _)
    have e : (L .ci (savedE j)).eval m l = rd m .ci (I j) := by
      show rd m .ci (rd m .na (2 ^ 31 + j)) = _; rw [s1]
    have next : ∀ l₁ : Loc, (l₁ 11 < 2 ^ 30 ∧ (l₁ 7 = 0 ∨ l₁ 7 = 2 ^ 31) ∧ (l₁ 10 ≠ 0 → ∀ j' ∈ done ++ [j], I j' ≠ 0 ∧ rd m .ci (I j') ≠ 0 ∧ rd m .ci (I j') ≤ l₁ 11 ∧
        (rd m .co (rd m .ci (I j')) ≠ 0 → l₁ 7 = 2 ^ 31))) → (∀ x, 12 ≤ x → l₁ x = l x) → wp P (fun _ => True) n (usesP js) Q m l₁ := fun l₁ h hx =>
      uses_ok (fun j hj => hs j (.tail _ hj)) h fun l' h' hx' => hQ l' (by simpa [List.append_assoc] using h') fun x h => (hx' x h).trans (hx x h)
    refine wp_seq (wp_set (wp_seq (wp_ite (fun ⟨c0, c1, c2⟩ => ?_) fun _ => ?_)))
    · have c0 : I j ≠ 0 := s1 ▸ c0
      have c1 : ¬ (R.set l 8 ((L .ci (savedE j)).eval m l)) 8 = 0 := c1
      have c2 : (R.set l 8 ((L .ci (savedE j)).eval m l)) 8 < 2 ^ 30 := c2
      rw [e] at c1 c2 ⊢
      generalize hr : rd m .ci (I j) = r at c1 c2 ⊢
      have d1 : r ≠ 0 := c1
      have c2 : r < 2 ^ 30 := c2
      have last : ∀ l₁ : Loc, l₁ 8 = r → l₁ 11 < 2 ^ 30 → r ≤ l₁ 11 → l 11 ≤ l₁ 11 → l₁ 7 = l 7 → l₁ 10 = l 10 → (∀ x, 12 ≤ x → l₁ x = l x) →
          wp P (fun _ => True) n (when (.not (L .co &8 ≐ #0)) (7 ≔ #(2 ^ 31))) (fun m l => wp P (fun _ => True) n (usesP js) Q m l) m l₁ := by
        intro l₁ a8 a11 b11 d11 a7 a10 ax
        refine wp_ite (fun o => wp_set (next _ ⟨a11, .inr rfl, fun h j' hj => ?_⟩ fun x hx => (ite_eq_right (by omega)).trans (ax x hx))) fun o =>
          wp_skip (next _ ⟨a11, a7 ▸ h2, fun h j' hj => ?_⟩ ax)
        · rcases List.mem_append.mp hj with hj | hj
          · obtain ⟨q0, q1, q2, -⟩ := h3 (a10 ▸ h) j' hj
            exact ⟨q0, q1, Nat.le_trans q2 d11, fun _ => rfl⟩
          · obtain rfl := List.mem_singleton.mp hj
            rw [hr]; exact ⟨c0, d1, b11, fun _ => rfl⟩
        · have o : ¬ ¬ rd m .co (l₁ 8) = 0 := o
          rw [a8] at o
          rcases List.mem_append.mp hj with hj | hj
          · obtain ⟨q0, q1, q2, q3⟩ := h3 (a10 ▸ h) j' hj
            exact ⟨q0, q1, Nat.le_trans q2 d11, fun h => a7.trans (q3 h)⟩
          · obtain rfl := List.mem_singleton.mp hj
            rw [hr]; exact ⟨c0, d1, b11, fun h => absurd h o⟩
      refine wp_seq (wp_ite (fun g => wp_set (last _ rfl c2 (Nat.le_refl _) (Nat.le_of_lt g) rfl rfl fun x hx => ?_)) fun g => wp_skip (last _ rfl h1 (Nat.le_of_not_lt g) (Nat.le_refl _) rfl rfl fun x hx => ?_))
      · simp only [set, show ¬ x = 11 by omega, show ¬ x = 8 by omega, ite_false]
      · simp only [set, show ¬ x = 8 by omega, ite_false]
    · refine wp_set (next _ ⟨h1, h2, fun h => absurd rfl h⟩ fun x hx => ?_)
      simp only [set, show ¬ x = 10 by omega, show ¬ x = 8 by omega, ite_false]

def setName (j : Nat) : Name := setNames.getD j .anonymous

structure Known (C : Fixed Φ) (I : Nat → Nat) (M : Mem) : Prop where
  small : lastName M < 2 ^ 31
  saved : ∀ j < 31, rd M .na (2 ^ 31 + j) = I j ∧ (I j ≠ 0 → I j ≤ lastName M ∧ nameOf M (I j) = setName j)
  home : ∀ a ≤ lastName M, rd M .ci a ≠ 0 → Φ.home (nameOf M a) ∈ Φ.safe ∧ C.rank (Φ.home (nameOf M a)) ≤ rd M .ci a ∧
    (C.out (Φ.home (nameOf M a)) = true ↔ rd M .co (rd M .ci a) ≠ 0)

structure Sets (M m : Mem) : Prop where
  col : ∀ c, c ≠ .na → c ≠ .gl → ∀ i, rd m c i = rd M c i
  high : ∀ i, 2 ^ 31 ≤ i → i < 2 ^ 32 → rd m .na i = rd M .na i
  gl : ∀ i < 2 ^ 32, i ∉ claimGls → rd m .gl i = rd M .gl i

def OpClaim (C : Fixed Φ) (j : Nat) : Prop := ∀ h : j < opNames.length, Computes C.B opNames[j] j

structure Cells (C : Fixed Φ) (I : Nat → Nat) (M m : Mem) : Prop extends Sets M m where
  op : ∀ a ≤ lastName M, rd m .na a = 0 ∨ ∃ j < 16, rd m .na a = j + 1 ∧ a = I j ∧ a ≠ 0 ∧ OpClaim C j
  ids : ∀ k j, (k, j) ∈ idPlaces → rd m .gl k = 0 ∨ rd m .gl k = I j
  lit : ∀ k < 3, LitClaim C m k

def Only (k : Nat) (m m' : Mem) : Prop := ∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ k → rd m' c i = rd m c i

theorem LitClaim.congr {k : Nat} (h : LitClaim C m k) (e : litRow m' k = litRow m k) : LitClaim C m' k := by
  unfold LitClaim at *; rw [e]; exact h

theorem setName_op : ∀ o (h : o < opNames.length), setName o = opNames[o]
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl

theorem idPlaces_range : ∀ p ∈ idPlaces, 60 ≤ p.1 ∧ p.1 < 79 ∧ p.1 ∈ claimGls ∧ p.2 < 31 := by decide

section
variable (K : Known C I M)
include K

theorem Known.lt {j : Nat} (h : j < 31) : I j < 2 ^ 31 := by
  by_cases h0 : I j = 0
  · omega
  · exact Nat.lt_of_le_of_lt ((K.saved j h).2 h0).1 K.small

theorem Cells.saved (h : Cells C I M m) {j : Nat} (hj : j < 31) : rd m .na (2 ^ 31 + j) = I j :=
  (h.high _ (by omega) (by omega)).trans (K.saved j hj).1

theorem Cells.setOp (h : Cells C I M m) {j : Nat} (hj : j < 16) (h0 : I j ≠ 0) (hc : OpClaim C j) : Cells C I M (wr m .na (I j) (j + 1)) := by
  have lt := K.lt (show j < 31 by omega)
  have ks := K.small
  exact {
    col := fun c h1 h2 i => (rd_wr_col h1 ..).trans (h.col c h1 h2 i)
    high := fun i h1 h2 => (rd_wr_ne _ _ _ (by omega)).trans (h.high i h1 h2)
    gl := fun i h1 h2 => (rd_wr_col (by decide) ..).trans (h.gl i h1 h2)
    op := fun a ha => by
      by_cases e : a = I j
      · subst e; exact .inr ⟨j, hj, (rd_wr_same ..).trans (Nat.mod_eq_of_lt (show j + 1 < 2 ^ 32 by omega)), rfl, h0, hc⟩
      · rw [rd_wr_ne _ _ _ (by omega)]; exact h.op a ha
    ids := fun k i hk => by rw [rd_wr_col (by decide)]; exact h.ids k i hk
    lit := fun k hk => (h.lit k hk).congr (rd_wr_col (by decide) ..) }

omit K in
theorem Cells.setGl (h : Cells C I M m) {k v : Nat} (hk : k ∈ claimGls)
    (h1 : ∀ j, (k, j) ∈ idPlaces → v % 2 ^ 64 = I j) (h2 : ∀ i < 3, k = 100 + i → LitClaim C (wr m .gl k v) i) : Cells C I M (wr m .gl k v) := by
  have kb : k < 103 := (by decide : ∀ k ∈ claimGls, k < 103) k hk
  have same {i : Nat} (hi : i < 2 ^ 32) (h : i ≠ k) : rd (wr m .gl k v) .gl i = rd m .gl i := rd_wr_ne _ _ _ (by omega)
  exact {
    col := fun c h1 h2 i => (rd_wr_col h2 ..).trans (h.col c h1 h2 i)
    high := fun i h1 h2 => (rd_wr_col (by decide) ..).trans (h.high i h1 h2)
    gl := fun i h1 h2 => (same h1 fun e => h2 (e ▸ hk)).trans (h.gl i h1 h2)
    op := fun a ha => by rw [rd_wr_col (by decide)]; exact h.op a ha
    ids := fun k' i hp => by
      by_cases e : k' = k
      · subst e; exact .inr ((rd_wr_same ..).trans (h1 i hp))
      · rw [same (by have := (idPlaces_range _ hp).2.1; dsimp only at this; omega) e]; exact h.ids k' i hp
    lit := fun i hi => by
      by_cases e : k = 100 + i
      · exact h2 i hi e
      · exact (h.lit i hi).congr (same (by omega) fun h => e h.symm) }

theorem opsP_ok {Q : Mem → Loc → Prop} : ∀ (ops : List (Nat × Nat)) {m : Mem}, (∀ p ∈ ops, p.1 < 16 ∧ (l 20 &&& p.2 = 0 → OpClaim C p.1)) → Cells C I M m →
    (∀ m', Cells C I M m' → (∀ i, rd m' .gl i = rd m .gl i) → Q m' l) → wp P (fun _ => True) n (opsP ops) Q m l
  | [], _, _, h, hQ => wp_skip (hQ _ h fun _ => rfl)
  | (j, rests) :: ops, m, hj, h, hQ => by
    obtain ⟨hj0, hc⟩ := hj _ (.head _)
    dsimp only at hj0 hc
    have e : (savedE j).eval m l = I j := h.saved K (by omega)
    refine wp_seq (wp_ite (fun ⟨h0, h1⟩ => wp_store ?_) fun _ => wp_skip (opsP_ok ops (fun p h => hj p (.tail _ h)) h hQ))
    rw [e]
    exact opsP_ok ops (fun p h => hj p (.tail _ h)) (h.setOp K hj0 (e ▸ h0) (hc h1)) fun m' a b => hQ m' a fun i => (b i).trans (rd_wr_col (by decide) ..)

theorem idsP_ok {Q : Mem → Loc → Prop} : ∀ (ks : List (Nat × Nat)) {m : Mem}, (∀ p ∈ ks, p ∈ idPlaces) → Cells C I M m →
    (∀ m', Cells C I M m' → (∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ∉ ks.map (·.1) → rd m' c i = rd m c i) → Q m' l) → wp P (fun _ => True) n (idsP ks) Q m l
  | [], _, _, h, hQ => wp_skip (hQ _ h fun _ _ _ => rfl)
  | (k, j) :: ks, m, hk, h, hQ => by
    have hp := hk _ (.head _)
    obtain ⟨-, k1, k2, k3⟩ := idPlaces_range _ hp
    dsimp only at k1 k2 k3
    have e : (savedE j).eval m l = I j := h.saved K k3
    refine wp_seq (wp_store ?_)
    rw [e]
    change wp P _ n (idsP ks) Q (wr m .gl k (I j)) l
    have one : ∀ p ∈ idPlaces, ∀ q ∈ idPlaces, p.1 = q.1 → p.2 = q.2 := by decide
    refine idsP_ok ks (fun p h => hk p (.tail _ h)) (h.setGl k2 (fun j' h' => ?_) fun i _ h' => by omega) fun m' a b => hQ m' a fun c i h' =>
      (b c i (h'.imp_right fun h q => h (.tail _ q))).trans ?_
    case refine_2 =>
      by_cases e : c = Col.gl
      · subst e
        have : i % 2 ^ 32 ≠ k := fun q => (h'.resolve_left fun h => h rfl) (q ▸ .head _)
        exact rd_wr_ne _ _ _ (by omega)
      · exact rd_wr_col e ..
    rw [show j' = j from one _ h' _ hp rfl]
    have := K.lt k3; omega

theorem litP_ok {Q : Mem → Loc → Prop} {k : Nat} {js : List Nat} {c : Cnd} (hk : k < 3) (hj : ∀ j ∈ js, j < 31) (hs : litUses k = js.map setName)
    (h : Cells C I M m) (hc : ∀ l', (∀ x, 12 ≤ x → l' x = l x) → c.holds m l' → ∀ t : Literal, t.kind = k → LitTyped C.B t)
    (hQ : ∀ m' l', Cells C I M m' → Only (100 + k) m m' → (∀ x, 12 ≤ x → l' x = l x) → Q m' l') :
    wp P (fun _ => True) n (litP k js c) Q m l := by
  have cell {j : Nat} (h' : j ∈ js) : rd m .na (2 ^ 31 + j) = I j ∧ j < 2 ^ 30 := ⟨h.saved K (hj j h'), by have := hj j h'; omega⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (uses_ok (I := I) (done := []) (fun j => cell) ⟨by show 0 < 2 ^ 30; decide, .inl rfl, fun _ j h => by cases h⟩
    fun l' ⟨a1, a2, a3⟩ hx => ?_)))))))
  have hx : ∀ x, 12 ≤ x → l' x = l x := fun x h => (hx x h).trans (by simp only [set, show ¬ x = 7 by omega, show ¬ x = 11 by omega, show ¬ x = 10 by omega, ite_false])
  refine wp_ite (fun ⟨g1, g2⟩ => wp_store ?_) fun _ => wp_skip (hQ _ _ h (fun _ _ _ => rfl) hx)
  have g1 : l' 10 ≠ 0 := g1
  replace a3 := a3 g1
  have ev : (Exp.add (.add (.var 7) (.var 11)) (.lit 1)).eval m l' = l' 7 + l' 11 + 1 := by
    show ((l' 7 + l' 11) % 2 ^ 64 + 1) % 2 ^ 64 = _
    rcases a2 with e | e <;> rw [e] <;> omega
  have ei : (Exp.lit (100 + k)).eval m l' = 100 + k := rfl
  rw [ei, show Exp.eval m l' (&7 ⊞ &11 ⊞ #1) = _ from ev]
  have only : Only (100 + k) m (wr m .gl (100 + k) (l' 7 + l' 11 + 1)) := fun d i h' => by
    by_cases e : d = Col.gl
    · subst e
      have := h'.resolve_left fun h => h rfl
      exact rd_wr_ne _ _ _ (by omega)
    · exact rd_wr_col e ..
  refine hQ _ _ ?_ only hx
  refine h.setGl ?_ (fun j h' => ?_) fun i hi e => ?_
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have := (idPlaces_range _ h').2.1; dsimp only at this; omega
  · obtain rfl : i = k := by omega
    intro _
    have er : litRow (wr m .gl (100 + i) (l' 7 + l' 11 + 1)) i = l' 7 + l' 11 + 1 := by
      refine (rd_wr_same ..).trans (Nat.mod_eq_of_lt ?_)
      show _ < 2 ^ 64; rcases a2 with e | e <;> rw [e] <;> omega
    have em : (l' 7 + l' 11 + 1) % 2 ^ 31 = l' 11 + 1 := by rcases a2 with e | e <;> rw [e] <;> omega
    rw [er, em]
    refine ⟨fun a ha => ?_, hc l' hx g2⟩
    rw [hs] at ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp ha
    obtain ⟨u0, u1, u2, u3⟩ := a3 j hj'
    obtain ⟨s1, s2⟩ := (K.saved j (hj j hj')).2 u0
    rw [h.col .ci (by decide) (by decide)] at u1 u2 u3
    rw [h.col .co (by decide) (by decide)] at u3
    obtain ⟨t1, t2, t3⟩ := K.home _ s1 u1
    rw [s2] at t1 t2 t3
    exact ⟨t1, by omega, fun o => by have := u3 (t3.mp o); omega⟩

theorem Cells.id (h : Cells C I M m) {k j : Nat} (h' : (k, j) ∈ idPlaces) (h0 : rd m .gl k ≠ 0) : rd m .gl k ≤ lastName m ∧ nameOf m (rd m .gl k) = setName j := by
  have e := (h.ids k j h').resolve_left h0
  obtain ⟨s1, s2⟩ := (K.saved j (idPlaces_range _ h').2.2.2).2 (e ▸ h0)
  rw [e, show lastName m = lastName M from h.gl 144 (by decide) (by decide), sameName (h.col .nm (by decide) (by decide)) (h.col .nb (by decide) (by decide))]
  exact ⟨s1, s2⟩

theorem Cells.fixed (h : Cells C I M m) : ∀ i (_ : i < 4), rd m .gl (60 + i) ≠ 0 →
    rd m .gl (60 + i) ≤ lastName m ∧ nameOf m (rd m .gl (60 + i)) = fixedNames[i]
  | 0, _ => h.id K (j := 16) (by decide)
  | 1, _ => h.id K (j := 17) (by decide)
  | 2, _ => h.id K (j := 18) (by decide)
  | 3, _ => h.id K (j := 19) (by decide)

theorem Cells.claims (h : Cells C I M m) (hL : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → LitLaw C.B ∧ rd m .gl 79 = 1) : Claims C m := by
  have hl : lastName m = lastName M := h.gl 144 (by decide) (by decide)
  have hn : ∀ i, nameOf m i = nameOf M i := sameName (h.col .nm (by decide) (by decide)) (h.col .nb (by decide) (by decide))
  have id {k j : Nat} := h.id K (k := k) (j := j)
  exact {
    op := fun a ha o hv ho => by
      rcases h.op a (hl ▸ ha) with e | ⟨j, hj, e, rfl, h0, hc⟩
      · omega
      · obtain rfl : o = j := by omega
        rw [hn, ((K.saved o (by omega)).2 h0).2, setName_op o ho]
        exact hc ho
    fixed := h.fixed K
    lit := h.lit
    names := fun i hi h0 => by
      have : rd m .gl (70 + i) ≤ lastName m ∧ nameOf m (rd m .gl (70 + i)) = litName i := match i, hi with
        | 0, _ => id (j := 20) (by decide) h0
        | 1, _ => id (j := 21) (by decide) h0
        | 2, _ => id (j := 22) (by decide) h0
        | 3, _ => id (j := 23) (by decide) h0
        | 4, _ => id (j := 24) (by decide) h0
        | 5, _ => id (j := 25) (by decide) h0
        | 6, _ => id (j := 26) (by decide) h0
        | 7, _ => id (j := 14) (by decide) h0
        | 8, _ => id (j := 15) (by decide) h0
      exact ⟨(hL i hi h0).1, this.1, this.2, (hL i hi h0).2⟩ }

omit K in
theorem Sets.single (h : Sets M m) (o : Single M) : Single m := by
  obtain ⟨a, b, c⟩ := o
  refine ⟨a.imp_right fun ⟨i, e⟩ => ⟨i, (h.col .lx (by decide) (by decide) i).trans e⟩, (h.col .li (by decide) (by decide) 1).trans b, ?_⟩
  rw [h.col .li (by decide) (by decide), Levels.lev_eq fun i _ => h.col .ln (by decide) (by decide) i]; exact c

theorem setP_ok (hB : C.B.Facts) {K' : List Name → Prop} (hC : Certs C.B K') (h : Cells C I M m) (o : Single M) (hz : ∀ i < 9, rd m .gl (70 + i) = 0)
    {ops : List (Nat × Nat)} {texts : Nat} (hops : ∀ p ∈ ops, p.1 < 16 ∧ (l 20 &&& p.2 = 0 → ∀ h : p.1 < opNames.length, Rests K' opNames[p.1]))
    (ht : l 20 &&& texts = 0 → Texts K') :
    wp P (fun _ => True) n (setP ops texts) (fun m' _ => Sets M m' ∧ Claims C m' ∧ One m') m l := by
  refine wp_seq (opsP_ok K ops (fun p hp => ⟨(hops p hp).1, fun x h => computes hB hC _ h ((hops p hp).2 x h)⟩) h fun m₀ a0 b0 => wp_ite (fun hT => ?_) fun _ => wp_skip ?_)
  · have N := hC.names hB (ht hT)
    have lits := N.litTyped hB
    refine wp_seq (wp_store ?_)
    have e : (Exp.lit 1).eval m₀ l = 1 := rfl
    rw [e]
    have h1 : Cells C I M (wr m₀ .gl 79 1) := a0.setGl (by decide) (fun j h' => by have := (idPlaces_range _ h').2.1; dsimp only at this; omega) fun i _ e => by omega
    have g : rd (wr m₀ .gl 79 1) .gl 79 = 1 := rd_wr_same ..
    exact wp_seq (idsP_ok K litPlaces (fun _ h => List.mem_append_right _ h) h1 fun m₂ a2 b2 =>
      wp_seq (litP_ok K (by decide) (by decide) rfl a2 (fun _ _ _ t _ => lits t) fun m₃ l₃ a3 b3 _ =>
        litP_ok K (by decide) (by decide) rfl a3 (fun _ _ _ t _ => lits t) fun m₄ l₄ a4 b4 _ =>
          ⟨a4.toSets, a4.claims K fun _ _ _ => ⟨.of_certs N hB, (b4 .gl 79 (.inr (by decide))).trans ((b3 .gl 79 (.inr (by decide))).trans ((b2 .gl 79 (.inr (by decide))).trans g))⟩,
            fun _ _ _ _ => a4.toSets.single o⟩))
  · exact ⟨a0.toSets, a0.claims K fun i hi h0 => absurd ((b0 _).trans (hz i hi)) h0, fun _ _ _ _ => a0.toSets.single o⟩

end

end Soulgem.R
