module

public import Soulgem.Checker.Numbers.CmpOk
public import Soulgem.Checker.Numbers.NatArith
public import Soulgem.Checker.Numbers.Lits
public import Soulgem.Checker.Numbers.Search

/-! The native operations on numbers. The arguments may be anything. A quotient is found by a search and
checked. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m₁ m₂ : Mem} {G G₁ G₂ : Ghost}

def lit (x n : Nat) : Stmt := .call x .intern [#litH, #n, #0, #0, #0]
def mac (x p q r : Nat) : Stmt := .call x .mac [&p, &q, &r]
def cmp (p q : Nat) : Stmt := .call 11 .ncmp [&p, &q]

/-- 0 1 the numbers, 2 the operation; 3 a quotient or an order, 8 the number 0, 9 10 numbers, 11 an answer. -/
def natopP : Stmt :=
  need (isNumC 0 ⋏ isNumC 1) ;; .ite (&2 ≺ #5) few (lit 8 0 ;;
  .ite (&2 ≐ #5) (mac 0 0 1 8) (
  .ite (&2 ≺ #8) divmod (
  .ite (&2 ≐ #8) (.ite (small 2) (cmp 1 8 ;; when (&11 ≐ #0) (lit 0 1)) pow) (
  .ite (&2 ≐ #9) (.ite (small 1) .skip (lit 9 2 ;; .call 9 .natop [&9, &1, #8] ;; mac 0 9 0 8)) (
  .ite (&2 ≐ #10) shr gcd)))))
where
  small (k : Nat) : Cnd := L .vb &0 ≐ #0 ⋏ L .va &0 ≺ #k
  few : Stmt := .ite (L .vb &0 ≐ #0 ⋏ L .vb &1 ≐ #0) (18 ≔ &2 ;; 12 ≔ L .va &0 ;; 13 ≔ L .va &1 ;; 14 ≔ #0 ;; colsP.col ;;
    .ite (&14 ≐ #0) (.call 0 .intern [#litH, .low 32 &15, #0, #0, #0]) long) long
  long : Stmt := .call 0 .recipe [&0, &1, &0, &2, #0]
  /-- 10 is a bound on the bits of number 0. -/
  shr : Stmt := .ite (L .vb &1 ≐ #0) (.call 0 .recipe [&0, &1, &8, #10, #0]) (need (L .vb &0 ≺ #(2 ^ 26)) ;; .call 10 .intern [#litH, .shl 5 (L .vb &0) ⊞ #32, #0, #0, #0] ;; cmp 1 10 ;;
    need (.not (&11 ≐ #1)) ;; 0 ≔ &8)
  divmod : Stmt := cmp 1 8 ;;
    .ite (&11 ≐ #0) (when (&2 ≐ #6) (0 ≔ &8)) (
    both ;; .call 3 .qsearch [&0, &1] ;; .call 3 .dgnum [#0, &3] ;;
    mac 9 1 3 8 ;; cmp 9 0 ;; need (.not (&11 ≐ #2)) ;; .call 10 .natop [&0, &9, #1] ;;
    cmp 10 1 ;; need (&11 ≐ #1) ;; .ite (&2 ≐ #6) (0 ≔ &3) (0 ≔ &10))
  pow : Stmt := need (L .vb &1 ≐ #0) ;; 9 ≔ L .va &1 ;; lit 10 1 ;; 11 ≔ #0 ;; .loop (.not (.shrv &9 &11 ≐ #0)) (11 ≔ &11 ⊞ #1) ;;
    .loop (.not (&11 ≐ #0)) (11 ≔ &11 ⊟ #1 ;; mac 10 10 10 8 ;;
      when (.not (.low 1 (.shrv &9 &11) ≐ #0)) (mac 10 0 10 8)) ;; 0 ≔ &10
  gcd : Stmt := 9 ≔ &0 ;; 10 ≔ &1 ;; .loop (.not (L .vb &9 ≐ #0 ⋏ L .va &9 ≐ #0))
    (.call 11 .natop [&10, &9, #7] ;; 10 ≔ &9 ;; 9 ≔ &11) ;; 0 ≔ &10

def natfn (op x y : Nat) : Nat :=
  if op < 5 then opv op x y else if op = 5 then x * y else if op = 6 then x / y else if op = 7 then x % y
  else if op = 8 then x ^ y else if op = 9 then x <<< y else if op = 10 then x >>> y else Nat.gcd x y

/-- Any arguments: if the run ends, the first two are numbers and the result is the operation's value. -/
def NatSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G (as : List Nat), Inv m G B →
  Runs P n .natop as m fun m' r => ∃ x y, IsNum m G (args as 0) x ∧ IsNum m G (args as 1) y ∧
    NumPost B m G (natfn (args as 2) x y) m' r

section
variable {Q : Mem → Loc → Prop} {l : Loc} {x p q r a b c : Nat} (S : ∀ F, Step m G B m₁ G₁ F)
include S

theorem wp_mac (hm : ∀ j < n, MacSpec B (prog X) j) (h1 : IsNum m₁ G₁ (l p) a) (h2 : IsNum m₁ G₁ (l q) b)
    (h3 : IsNum m₁ G₁ (l r) c) (hQ : ∀ m₂ G₂ v, (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ →
      IsNum m₂ G₂ v (a * b + c) → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (mac x p q r) Q m₁ l :=
  call_of (R := NumPost B m₁ G₁ (a * b + c)) (fun j hj => hm j hj _ _ _ _ _ _ _ _ (S 0).inv h1 h2 h3)
    fun m₂ v ⟨G₂, S₂, h⟩ => hQ m₂ G₂ v (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

theorem wp_cmp (hc : ∀ j < n, CmpSpec B (prog X) j) (h1 : IsNum m₁ G₁ (l p) a) (h2 : IsNum m₁ G₁ (l q) b)
    (hQ : ∀ m₂ G₂ v, (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → Cmp v a b → Q m₂ (set l 11 v)) :
    wp (prog X) (fun _ => True) n (cmp p q) Q m₁ l :=
  call_of (R := fun m₂ v => ∃ G₂, (∀ F, Step m₁ G₁ B m₂ G₂ F) ∧ Cmp v a b)
    (fun j hj => hc j hj _ _ _ _ _ _ (S 0).inv h1 h2)
    fun m₂ v ⟨G₂, S₂, h⟩ => hQ m₂ G₂ v (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

theorem wp_const (hi : ∀ j < n, InternSpec B (prog X) j) {k : Nat} (hk : k < 2 ^ 32)
    (hQ : ∀ m₂ G₂ v, (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → IsNum m₂ G₂ v k → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (lit x k) Q m₁ l :=
  call_of (fun j hj => mksmall (hi j hj) (S 0).inv hk) fun m₂ v ⟨G₂, S₂, h⟩ =>
    hQ m₂ G₂ v (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

theorem wp_dgnum (hd : X .dgnum = numP .dg) (hp : X .place = placeP) (hi : ∀ j < n, InternSpec B (prog X) j) {es : List Exp}
    (hQ : ∀ m₂ G₂ v k, (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → IsNum m₂ G₂ v k → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (.call x .dgnum es) Q m₁ l :=
  wp_call fun j hj => by
    rw [show prog X .dgnum = numP .dg from hd]
    exact wp_mono (num_ok (by decide) rfl hp (fun i h => hi i (Nat.lt_trans h hj)) (S 0).inv) fun m₂ l₂ ⟨G₂, S₂, h⟩ =>
      hQ m₂ G₂ _ _ (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

theorem wp_nat (ho : ∀ j < n, NatSpec B (prog X) j) {op : Exp} {o : Nat} {es : List Exp}
    (h1 : IsNum m₁ G₁ (l p) a) (h2 : IsNum m₁ G₁ (l q) b) (he : op.eval m₁ l = o)
    (hQ : ∀ m₂ G₂ v, (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → IsNum m₂ G₂ v (natfn o a b) → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (.call x .natop (&p :: &q :: op :: es)) Q m₁ l :=
  call_of (fun j hj => ho j hj _ _ _ (S 0).inv) fun m₂ v ⟨a', b', h1', h2', G₂, S₂, h⟩ => by
    obtain rfl := h1.only h1'
    obtain rfl := h2.only h2'
    subst he
    exact hQ m₂ G₂ v (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

end

variable {l : Loc} {x y : Nat}

theorem divmod_ok (hp : X .place = placeP) (hg : ∀ j < n, DigSpec B (prog X) j) (hq : X .qsearch = qsearchP) (hd : X .dgnum = numP .dg) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hm : ∀ j < n, MacSpec B (prog X) j) (hc : ∀ j < n, CmpSpec B (prog X) j) (ho : ∀ j < n, NatSpec B (prog X) j)
    (S : ∀ F, Step m G B m₁ G₁ F) (hx : IsNum m₁ G₁ (l 0) x) (hy : IsNum m₁ G₁ (l 1) y) (h8 : IsNum m₁ G₁ (l 8) 0) :
    wp (prog X) (fun _ => True) n natopP.divmod (fun m' l' => NumPost B m G (if l 2 = 6 then x / y else x % y) m' (l' 0)) m₁ l := by
  refine wp_seq (wp_cmp S hc hy h8 fun m₂ G₂ v S₂ K₂ h => ?_)
  have hx₂ := hx.grow K₂; have hy₂ := hy.grow K₂; have h8₂ := h8.grow K₂
  refine wp_ite (fun h0 => ?_) fun h0 => ?_
  · have h0 : v = 0 := h0
    obtain rfl : y = 0 := by subst h0; exact (h.resolve_right (by omega)).2
    refine wp_when (fun h6 => wp_set ?_) fun h6 => ?_ <;> evloc at h6
    · evloc [h6, Nat.div_zero]; exact ⟨G₂, S₂, h8₂⟩
    · simp only [set, Nat.reduceEqDiff, ite_false, h6, Nat.mod_zero]; exact ⟨G₂, S₂, hx₂⟩
  · refine wp_seq (wp_both hp hg S₂ (by loc; exact hx₂) (by loc; exact hy₂) fun m₂ G₂ l' S₂ K₂ f => ?_)
    replace hx₂ := hx₂.grow K₂; replace hy₂ := hy₂.grow K₂; replace h8₂ := h8₂.grow K₂
    have f0 : l' 0 = l 0 := f 0 (by decide)
    have f1 : l' 1 = l 1 := f 1 (by decide)
    have f8 : l' 8 = l 8 := f 8 (by decide)
    have f2 : l' 2 = l 2 := f 2 (by decide)
    rw [← f0] at hx₂; rw [← f1] at hy₂; rw [← f8] at h8₂; rw [← f2]
    refine wp_seq (wp_room (by rw [show prog X .qsearch = qsearchP from hq]; exact qsearch_only) S₂ fun m₃ k S₃ K₃ => ?_)
    refine wp_seq (wp_dgnum S₃ hd hp hi fun m₂ G₂ s q S₂ K₂ hq₂ => ?_)
    replace K₂ := K₃.trans K₂
    replace hx₂ := hx₂.grow K₂; replace hy₂ := hy₂.grow K₂; replace h8₂ := h8₂.grow K₂
    refine wp_seq (wp_mac S₂ hm (a := y) (b := q) (c := 0) (by loc; exact hy₂) (by loc; exact hq₂) (by loc; exact h8₂) fun m₃ G₃ p S₃ K₃ hp => ?_)
    refine wp_seq (wp_cmp S₃ hc (a := y * q + 0) (b := x) (by loc; exact hp) (by loc; exact hx₂.grow K₃) fun m₄ G₄ v' S₄ K₄ h' => wp_seq (wp_need fun h2 => ?_))
    have le : y * q + 0 ≤ x := by
      have h2 : ¬ v' = 2 := h2
      rcases h' with h | h | h <;> omega
    refine wp_seq (wp_nat S₄ ho (a := x) (b := y * q + 0) (o := 1) (by loc; exact (hx₂.grow K₃).grow K₄) (by loc; exact hp.grow K₄) rfl
      fun m₅ G₅ r S₅ K₅ hr => ?_)
    have K := (K₃.trans K₄).trans K₅
    refine wp_seq (wp_cmp S₅ hc (a := natfn 1 x (y * q + 0)) (b := y) (by loc; exact hr) (by loc; exact hy₂.grow K) fun m₆ G₆ v'' S₆ K₆ h'' =>
      wp_seq (wp_need fun h3 => ?_))
    have lt : x - (y * q + 0) < y := by
      have h3 : v'' = 1 := h3
      have e : natfn 1 x (y * q + 0) = x - (y * q + 0) := rfl
      rw [e] at h''
      rcases h'' with h | h | h <;> omega
    obtain ⟨d1, d2⟩ := div_mod_of (q := q) (r := x - (y * q + 0)) (a := x) (b := y) (by rw [Nat.mul_comm q y]; omega) lt
    refine wp_ite (fun h6 => wp_set ?_) fun h6 => wp_set ?_ <;>
      evloc at h6 ⊢
    · rw [ite_eq_left h6, d1]; exact ⟨G₆, S₆, (hq₂.grow K).grow K₆⟩
    · rw [ite_eq_right h6, d2]; exact ⟨G₆, S₆, hr.grow K₆⟩

theorem IsNum.lt (hI : Inv m G B) {v x : Nat} (h : IsNum m G v x) (h2 : rd m .vb v < 2 ^ 31) : x < 2 ^ (32 * rd m .vb v + 32) := by
  rw [(h.value hI h2).1, num]
  split
  · next h0 => rw [h0]; exact rd_lt m .va _
  · exact Nat.lt_of_lt_of_le (digits_lt (fun _ => rd_lt m .av _) _) (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))

theorem IsNum.small (hI : Inv m G B) {v x : Nat} (h : IsNum m G v x) (h0 : rd m .vb v = 0) : x = rd m .va v := by
  have h1 := (h.value hI (by omega)).1
  rwa [num, ite_eq_left h0] at h1

theorem small_lt (hI : Inv m G B) {l : Loc} {x k : Nat} (h : IsNum m G (l 0) x) (hs : (natopP.small k).holds m l) : x < k := by
  obtain ⟨h0, h1⟩ := hs
  rw [h.small hI h0]; exact h1

theorem few_ok (hi : ∀ j < n, InternSpec B (prog X) j) (hm : ∀ j < n, RecipeSpec B (prog X) j) (hI : Inv m G B)
    (hx : IsNum m G (l 0) x) (hy : IsNum m G (l 1) y) (h2 : l 2 < 5) :
    wp (prog X) (fun _ => True) n natopP.few (fun m' l' => NumPost B m G (opv (l 2) x y) m' (l' 0)) m l := by
  have long : ∀ l' : Loc, (∀ j < 12, l' j = l j) →
      wp (prog X) (fun _ => True) n natopP.long (fun m' l' => NumPost B m G (opv (l 2) x y) m' (l' 0)) m l' := fun l' f => by
    refine call_of (fun j hj => hm j hj m G (l' 0) (l' 1) (l' 0) x y x (l' 2) 0 hI ?_ ?_ ?_ ?_ (absurd rfl)) fun m₂ r ⟨G₂, S, h⟩ => ?_
    · rw [f 0 (by decide)]; exact hx
    · rw [f 1 (by decide)]; exact hy
    · rw [f 0 (by decide)]; exact hx
    · rw [f 2 (by decide)]; omega
    · have h := h rfl
      rw [f 2 (by decide), opval, ite_eq_right (by omega), ite_eq_right (by omega)] at h
      exact ⟨G₂, S, by simpa only [set, ite_true] using h⟩
  refine wp_ite (fun ⟨c1, c2⟩ => ?_) fun _ => long l fun _ _ => rfl
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  refine wp_col (d := rd m .va (l 0)) (e := rd m .va (l 1)) rfl rfl (rd_lt m .va _) (rd_lt m .va _) (Nat.zero_le 1) fun l₁ f₁ s₀ => ?_
  have s₁ : Cols (l 2) 1 _ _ _ (l₁ 14) := (Cols.start (l 2)).next (by decide) (by decide) (rd_lt m .va (l 0)) (rd_lt m .va (l 1)) s₀
  refine wp_ite (fun c3 => ?_) fun _ => long l₁ fun j hj => ?_
  · have c3 : l₁ 14 = 0 := c3
    rw [c3] at s₁
    have := s₁.done
    simp only [set, Nat.reduceEqDiff, ite_true, ite_false, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at this
    replace this : l₁ 15 % 2 ^ 32 = opv (l 2) (rd m .va (l 0)) (rd m .va (l 1)) := this
    rw [hx.small hI c1, hy.small hI c2, ← this]
    exact call_of (fun j hj => mksmall (hi j hj) hI (Nat.mod_lt _ (by decide))) fun m₂ r h => h
  · rw [f₁ j (by omega) (by omega)]; simp only [set]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem shr_ok (hi : ∀ j < n, InternSpec B (prog X) j) (hc : ∀ j < n, CmpSpec B (prog X) j) (hm : ∀ j < n, RecipeSpec B (prog X) j)
    (S : ∀ F, Step m G B m₁ G₁ F) (hx : IsNum m₁ G₁ (l 0) x) (hy : IsNum m₁ G₁ (l 1) y) (h8 : IsNum m₁ G₁ (l 8) 0) :
    wp (prog X) (fun _ => True) n natopP.shr (fun m' l' => NumPost B m G (x >>> y) m' (l' 0)) m₁ l := by
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · refine call_of (fun j hj => hm j hj m₁ G₁ (l 0) (l 1) (l 8) x y 0 10 0 (S 0).inv hx hy h8 (by decide) (absurd rfl))
      fun m₂ r ⟨G₂, S₂, h⟩ => ⟨G₂, fun F => (S F).trans (S₂ F) (Nat.le_refl _), ?_⟩
    have h : IsNum m₂ G₂ r (x >>> y) := h rfl
    simpa only [set, ite_true] using h
  refine wp_seq (wp_need fun hv => ?_)
  have hv : rd m₁ .vb (l 0) < 2 ^ 26 := hv
  have lt := hx.lt (S 0).inv (by omega)
  have e : (.shl 5 (L .vb &0) ⊞ #32 : Exp).eval m₁ l = 32 * rd m₁ .vb (l 0) + 32 := by simp only [Exp.eval]; omega
  refine wp_seq (call_of (R := NumPost B m₁ G₁ (32 * rd m₁ .vb (l 0) + 32)) (fun j hj => by
    rw [← e]; exact mksmall (hi j hj) (S 0).inv (by show Exp.eval m₁ l _ < _; rw [e]; omega)) fun m₂ v ⟨G₂, S₂', h⟩ => ?_)
  have S₂ : ∀ F, Step m G B m₂ G₂ F := fun F => (S F).trans (S₂' F) (Nat.le_refl _)
  have K₂ := (S₂' 0).grow
  refine wp_seq (wp_cmp S₂ hc (a := y) (b := 32 * rd m₁ .vb (l 0) + 32) (by loc; exact hy.grow K₂) (by loc; exact h) fun m₃ G₃ v' S₃ K₃ h' => ?_)
  have K := K₂.trans K₃
  refine wp_seq (wp_need fun h1 => wp_set ?_)
  · have h1 : ¬ v' = 1 := h1
    have le : 32 * rd m₁ .vb (l 0) + 32 ≤ y := by rcases h' with h | h | h <;> omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))]
    exact ⟨G₃, S₃, by loc; exact h8.grow K⟩

theorem half (k i : Nat) : k / 2 ^ i = 2 * (k / 2 ^ (i + 1)) + k / 2 ^ i % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem pow_ok (hi : ∀ j < n, InternSpec B (prog X) j) (hm : ∀ j < n, MacSpec B (prog X) j)
    (S : ∀ F, Step m G B m₁ G₁ F) (hx : IsNum m₁ G₁ (l 0) x) (hy : IsNum m₁ G₁ (l 1) y) (h8 : IsNum m₁ G₁ (l 8) 0) :
    wp (prog X) (fun _ => True) n natopP.pow (fun m' l' => NumPost B m G (x ^ y) m' (l' 0)) m₁ l := by
  refine wp_seq (wp_need fun h0 => wp_seq (wp_set (wp_seq (wp_const S hi (by decide) fun m₂ G₂ v S₂ K₂ hv => wp_seq (wp_set (wp_seq ?_))))))
  have e : y = rd m₁ .va (l 1) := by
    exact hy.small (S 0).inv h0
  have hy' : y < 2 ^ 32 := e ▸ rd_lt m₁ .va _
  refine wp_loop (fun m' l' => m' = m₂ ∧ l' 0 = l 0 ∧ l' 8 = l 8 ∧ l' 9 = y ∧ l' 10 = v ∧ l' 11 ≤ 32)
    ⟨rfl, rfl, rfl, e.symm, rfl, Nat.zero_le _⟩ ?_ ?_
  · rintro k - m' l' ⟨rfl, a0, a8, a9, a10, a11⟩ hc
    have hc : ¬ l' 9 / 2 ^ (l' 11 % 64) = 0 := hc
    have lt : l' 11 < 32 := by
      by_contra h
      obtain h : l' 11 = 32 := by omega
      rw [a9, h] at hc; exact hc (Nat.div_eq_of_lt hy')
    exact wp_set ⟨rfl, a0, a8, a9, a10, by evloc; omega⟩
  rintro m' l' ⟨rfl, a0, a8, a9, a10, a11⟩ hc
  have hc : l' 9 / 2 ^ (l' 11 % 64) = 0 := Classical.not_not.mp hc
  rw [a9, Nat.mod_eq_of_lt (by omega)] at hc
  refine wp_seq ?_
  refine wp_loop (fun m' l' => ∃ G', (∀ F, Step m G B m' G' F) ∧ IsNum m' G' (l' 0) x ∧ IsNum m' G' (l' 8) 0 ∧ l' 9 = y ∧
    ∃ i ≤ 32, l' 11 = i ∧ IsNum m' G' (l' 10) (x ^ (y / 2 ^ i))) ?_ ?_ ?_
  · exact ⟨G₂, S₂, a0 ▸ hx.grow K₂, a8 ▸ h8.grow K₂, a9, l' 11, a11, rfl, by rw [hc, a10, Nat.pow_zero]; exact hv⟩
  · rintro k hk m' l' ⟨G', S', h0, h8, h9, i, hi32, h11, h10⟩ hc
    evloc [h11] at hc
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
    have hm : ∀ j < k, MacSpec B (prog X) j := fun j hj => hm j (by omega)
    refine wp_seq (wp_set (wp_seq (wp_mac S' hm (a := x ^ (y / 2 ^ (i + 1))) (b := x ^ (y / 2 ^ (i + 1))) (c := 0)
      (by loc; exact h10) (by loc; exact h10) (by loc; exact h8) fun m₃ G₃ r S₃ K₃ hr => ?_)))
    have ei : (l' 11 + 2 ^ 64 - 1) % 2 ^ 64 = i := by omega
    have sq (e : Nat) : x ^ e * x ^ e + 0 = x ^ (2 * e) := by
      rw [Nat.two_mul, Nat.pow_add, Nat.add_zero]
    rw [sq] at hr
    have hb := half y i
    refine wp_when (fun h1 => ?_) fun h1 => ?_ <;>
      evloc [ei, h9, Nat.pow_one, Nat.mod_eq_of_lt (by omega : i < 64)] at h1
    · refine wp_mac S₃ hm (a := x) (b := x ^ (2 * (y / 2 ^ (i + 1)))) (c := 0) (by loc; exact h0.grow K₃) (by loc; exact hr)
        (by loc; exact h8.grow K₃) fun m₄ G₄ r' S₄ K₄ hr' => ?_
      refine ⟨G₄, S₄, ?_, ?_, ?_, i, by omega, ?_, ?_⟩ <;> evloc
      · exact (h0.grow K₃).grow K₄
      · exact (h8.grow K₃).grow K₄
      · exact h9
      · exact ei
      · rw [hb, show y / 2 ^ i % 2 = 1 by omega, Nat.pow_succ, Nat.mul_comm _ x]; exact hr'
    · refine ⟨G₃, S₃, ?_, ?_, ?_, i, by omega, ?_, ?_⟩ <;> evloc
      · exact h0.grow K₃
      · exact h8.grow K₃
      · exact h9
      · exact ei
      · rw [hb, show y / 2 ^ i % 2 = 0 by omega]; exact hr
  · rintro m' l' ⟨G', S', h0, h8, h9, i, hi32, h11, h10⟩ hc
    evloc [h11, Classical.not_not] at hc
    subst hc
    rw [Nat.pow_zero, Nat.div_one] at h10
    exact wp_set ⟨G', S', by simpa only [Exp.eval, set, ite_true] using h10⟩

theorem gcd_ok (ho : ∀ j < n, NatSpec B (prog X) j)
    (S : ∀ F, Step m G B m₁ G₁ F) (hx : IsNum m₁ G₁ (l 0) x) (hy : IsNum m₁ G₁ (l 1) y) :
    wp (prog X) (fun _ => True) n natopP.gcd (fun m' l' => NumPost B m G (Nat.gcd x y) m' (l' 0)) m₁ l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  refine wp_loop (fun m' l' => ∃ G' a b, (∀ F, Step m G B m' G' F) ∧ IsNum m' G' (l' 9) a ∧ IsNum m' G' (l' 10) b ∧
    Nat.gcd a b = Nat.gcd x y) ⟨G₁, x, y, S, by loc; exact hx, by loc; exact hy, rfl⟩ ?_ ?_
  · rintro k hk m' l' ⟨G', a, b, S', h9, h10, e⟩ -
    refine wp_seq (wp_nat S' (fun j hj => ho j (by omega)) (o := 7) h10 h9 rfl fun m₂ G₂ v S₂ K₂ hv => wp_seq (wp_set (wp_set ?_)))
    exact ⟨G₂, b % a, a, S₂, by loc; exact hv, by loc; exact h9.grow K₂, by rw [← e, ← Nat.gcd_rec]⟩
  · rintro m' l' ⟨G', a, b, S', h9, h10, e⟩ hc
    obtain ⟨h1, h2⟩ := Classical.not_not.mp hc
    obtain rfl : a = 0 := by
      rw [h9.small (S' 0).inv h1]; exact h2
    rw [Nat.gcd_zero_left] at e
    exact wp_set ⟨G', S', by loc; exact e ▸ h10⟩

theorem natop_step (hX : X .natop = natopP) (hp : X .place = placeP) (hq : X .qsearch = qsearchP) (hd : X .dgnum = numP .dg)
    (hi : ∀ j < n, InternSpec B (prog X) j) (hm : ∀ j < n, MacSpec B (prog X) j)
    (hg : ∀ j < n, DigSpec B (prog X) j ∧ RecipeSpec B (prog X) j)
    (hc : ∀ j < n, CmpSpec B (prog X) j) (ho : ∀ j < n, NatSpec B (prog X) j) : NatSpec B (prog X) n := by
  intro m G as hI
  show wp (prog X) _ n (X .natop) _ _ _
  rw [hX]
  generalize args as = l
  refine wp_seq (wp_need fun ⟨h0, h1⟩ => ?_)
  obtain ⟨x, hx⟩ := isNumC.num hI h0; obtain ⟨y, hy⟩ := isNumC.num hI h1
  suffices wp (prog X) (fun _ => True) n _ (fun m' l' => NumPost B m G (natfn (l 2) x y) m' (l' 0)) m l from
    wp_mono this fun m' l' h => ⟨x, y, hx, hy, h⟩
  refine wp_ite (fun h5 => ?_) fun h5 => ?_
  · have h5 : l 2 < 5 := h5
    simp only [natfn, h5, ite_true]; exact few_ok hi (fun j hj => (hg j hj).2) hI hx hy h5
  have h5 : ¬ l 2 < 5 := h5
  refine wp_seq (wp_const (fun F => .refl hI F) hi (by decide) fun m₁ G₁ z S K h8 => ?_)
  have hx := hx.grow K; have hy := hy.grow K
  have l2 : set l 8 z 2 = l 2 := rfl
  refine wp_ite (fun h => ?_) fun h => wp_ite (fun h' => ?_) fun h' => wp_ite (fun h'' => ?_) fun h'' =>
    wp_ite (fun h3 => ?_) fun h3 => wp_ite (fun h4 => ?_) fun h4 => ?_ <;> 
      (simp only [Cnd.holds, Exp.eval, l2] at h; try simp only [Cnd.holds, Exp.eval, l2] at h'; try simp only [Cnd.holds, Exp.eval, l2] at h''; try simp only [Cnd.holds, Exp.eval, l2] at h3; try simp only [Cnd.holds, Exp.eval, l2] at h4)
  · have e : natfn (l 2) x y = x * y := by simp [natfn, h]
    rw [e]
    exact wp_mac S hm (by loc; exact hx) (by loc; exact hy) (by loc; exact h8) fun m₂ G₂ v S₂ _ hv => ⟨G₂, S₂, by loc; exact hv⟩
  · have e : natfn (l 2) x y = if l 2 = 6 then x / y else x % y := by
      simp only [natfn, h5, h, ite_false]; split
      · rfl
      · rw [ite_eq_left (by omega)]
    rw [e]; exact divmod_ok hp (fun j hj => (hg j hj).1) hq hd hi hm hc ho S (by loc; exact hx) (by loc; exact hy) (by loc; exact h8)
  · have e : natfn (l 2) x y = x ^ y := by simp [natfn, h'']
    rw [e]
    refine wp_ite (fun h01 => ?_) fun _ => pow_ok hi hm S (by loc; exact hx) (by loc; exact hy) (by loc; exact h8)
    have x2 := small_lt (S 0).inv (by loc; exact hx) h01
    refine wp_seq (wp_cmp S hc (a := y) (b := 0) (by loc; exact hy) (by loc; exact h8) fun m₂ G₂ v S₂ K₂ hv => ?_)
    refine wp_when (fun h0 => wp_const S₂ hi (by decide) fun m₃ G₃ r S₃ K₃ hr => ?_) fun h0 => ?_
    · have h0 : v = 0 := h0
      obtain rfl : y = 0 := by subst h0; exact (hv.resolve_right (by omega)).2
      rw [Nat.pow_zero]; exact ⟨G₃, S₃, by loc; exact hr⟩
    · have h0 : ¬ v = 0 := h0
      have hy0 : 0 < y := by rcases hv with h | h | h <;> omega
      have ex : x ^ y = x := by
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
        · exact Nat.zero_pow hy0
        · exact Nat.one_pow y
      rw [ex]; exact ⟨G₂, S₂, by loc; exact hx.grow K₂⟩
  · have e : natfn (l 2) x y = x <<< y := by simp [natfn, h3]
    rw [e]
    refine wp_ite (fun h01 => wp_skip ?_) fun _ => wp_seq (wp_const S hi (by decide) fun m₂ G₂ v S₂ K₂ hv => ?_)
    · have x1 := small_lt (S 0).inv (by loc; exact hx) h01
      obtain rfl : x = 0 := by omega
      rw [Nat.zero_shiftLeft]; exact ⟨G₁, S, by loc; exact hx⟩
    refine wp_seq (wp_nat S₂ ho (a := 2) (b := y) (o := 8) (by loc; exact hv) (by loc; exact hy.grow K₂) rfl fun m₃ G₃ p S₃ K₃ hp => ?_)
    have hp : IsNum m₃ G₃ p (2 ^ y) := hp
    rw [shiftLeft_of rfl (Nat.add_zero _), Nat.mul_comm]
    exact wp_mac S₃ hm (by loc; exact hp) (by loc; exact (hx.grow K₂).grow K₃) (by loc; exact (h8.grow K₂).grow K₃) fun m₄ G₄ r S₄ _ hr => ⟨G₄, S₄, by loc; exact hr⟩
  · have e : natfn (l 2) x y = x >>> y := by simp [natfn, h4]
    rw [e]; exact shr_ok hi hc (fun j hj => (hg j hj).2) S (by loc; exact hx) (by loc; exact hy) (by loc; exact h8)
  · have e : natfn (l 2) x y = Nat.gcd x y := by
      simp only [natfn, h5, h, h'', ite_false]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]; exact gcd_ok ho S (by loc; exact hx) (by loc; exact hy)

/-- The programs of the operations are in place. -/
structure NatFns (X : Fn → Stmt) : Prop extends LongFns X where
  mac : X .mac = macP
  ncmp : X .ncmp = ncmpP
  natop : X .natop = natopP
  dgnum : X .dgnum = numP .dg
  qsearch : X .qsearch = qsearchP

/-- The native operations, whatever is passed. -/
theorem natop_ok (h : NatFns X) (hi : ∀ j ≤ n, InternSpec B (prog X) j) : NatSpec B (prog X) n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hi' : ∀ j < n, InternSpec B (prog X) j := fun j hj => hi j (Nat.le_of_lt hj)
    exact natop_step h.natop h.place h.qsearch h.dgnum hi' (fun j hj => mac_ok h.mac h.toLongFns fun k hk => hi' k (by omega))
      (fun j hj => digs_ok h.toLongFns fun k hk => hi' k (by omega))
      (fun j hj => ncmp_ok h.ncmp h.toLongFns fun k hk => hi' k (by omega)) fun j hj => ih j hj fun k hk => hi' k (by omega)

end Soulgem.R
