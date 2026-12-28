module

public import Soulgem.Theory.Native.NativeProg
public import Soulgem.Theory.Native.NamesOk
public import Soulgem.Theory.Native.ShutOk

/-! Every item of a list that passes holds in the worlds of its names. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] [Forms C.B] [KinHost C.B] {P : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}
  {S : Set Name} {l : Loc} {Q : Mem → Loc → Prop}

structure Item where
  names : List Name
  type : Option Tree
  term : Tree

def Item.Holds (B : Judge Φ) (i : Item) : Prop := match i.type with
  | none => Brings B (Φ.homes i.names) (i.term.consts Φ)
  | some A => Shut B (Φ.homes i.names) i.term A ∧ i.term.Closed ∧ A.Closed

def Away (B : Judge Φ) (h : Name) : Prop := ∀ w : World B, ¬ B.Declared w.at_ h

def Item.Passed (B : Judge Φ) (i : Item) : Prop := i.Holds B ∨ ∃ c ∈ i.names, Away B (Φ.home c)

theorem Item.Passed.holds {B : Judge Φ} [B.Lawful] {i : Item} (h : i.Passed B) (hc : i.term.Closed ∧ ∀ A, i.type = some A → A.Closed) : i.Holds B := by
  rcases h with h | ⟨c, h1, hA⟩
  · exact h
  have no : ∀ w : World B, ¬ w.Declares (Φ.homes i.names) := fun w hw => by
    exact hA w (hw _ ⟨c, h1, rfl⟩)
  unfold Item.Holds
  split
  · exact fun w hw => absurd hw (no w)
  · next A hA => exact ⟨fun w hw => absurd hw (no w), hc.1, hc.2 A hA⟩

/-- Cells `p` to `p + 4` say item `i`; without names of its own it has those of the item `j` before. -/
structure ItemAt (B : Judge Φ) (m : Mem) (G : Ghost) (q p : Nat) (j : Option Item) (i : Item) : Prop where
  lt : p + 5 ≤ q
  type : match i.type with
    | none => rd m .st p = 0
    | some A => rd m .st p ≠ 0 ∧ (rd m .st p - 1 ≠ absent → G.term (rd m .st p - 1) = some A)
  term : rd m .st (p + 1) ≠ absent → G.term (rd m .st (p + 1)) = some i.term
  names : (rd m .st (p + 3) = 0 → ∃ j', j = some j' ∧ i.names = j'.names) ∧ (rd m .st (p + 3) ≠ 0 →
    rd m .st (p + 2) + rd m .st (p + 3) ≤ q ∧
    ∀ k < rd m .st (p + 3), (rd m .st (rd m .st (p + 2) + k) ≠ absent → ∃ c us, c ∈ i.names ∧
      G.term (rd m .st (rd m .st (p + 2) + k)) = some (.const c us)) ∧
      (rd m .st (rd m .st (p + 2) + k) = absent → ∃ c ∈ i.names, Away B (Φ.home c)))

structure StackRest (B : Judge Φ) [Tabs B] (q : Nat) (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop where
  inv : Inv m' G' B
  grow : Grow m G m' G'
  vsp : vsp m' = vsp m
  st : ∀ i < q, rd m' .st i = rd m .st i

section
variable {B : Judge Φ} [B.Lawful] [Tabs B]

theorem StackRest.refl {q : Nat} (h : Inv m G B) : StackRest B q m G m G := ⟨h, .refl m G, rfl, fun _ _ => rfl⟩

theorem StackRest.trans {q q' : Nat} {G'' : Ghost} (h : StackRest B q m G m' G') (h' : StackRest B q' m' G' m'' G'') (hq : q ≤ q') : StackRest B q m G m'' G'' :=
  ⟨h'.inv, h.grow.trans h'.grow, h'.vsp.trans h.vsp, fun i hi => (h'.st i (Nat.lt_of_lt_of_le hi hq)).trans (h.st i hi)⟩

theorem StackAbove.rest {q : Nat} (h : StackAbove q m m') (hI : Inv m G B) : StackRest B q m G m' G := by
  have x := hI.quiet (fun c _ h1 _ j => h.1 c h1 j) (fun j _ _ => h.1 _ (by decide) j) (by rw [h.vsp]; exact hI.vsp)
  exact ⟨x.1, x.2, h.vsp, h.2⟩

theorem Step.rest {q F : Nat} (h : Step m G B m' G' F) (hq : q ≤ R.vsp m) : StackRest B q m G m' G' :=
  ⟨h.inv, h.grow, h.vsp, fun i hi => h.st i (Nat.lt_of_lt_of_le hi hq)⟩

theorem StackRest.outlives {q : Nat} (h : StackRest B q m G m' G') : Outlives B q m G m' G' :=
  ⟨h.inv, h.grow.ghost.term, h.grow.ghost.name, h.grow.ghost.leaf, h.vsp, h.st⟩

theorem Outlives.names {q c : Nat} (h : Outlives B (q + c) m G m' G') (hL : Names B S m G q c) : Names B S m' G' q c :=
  ⟨by rw [h.vsp]; exact hL.1, fun j hj => by
    obtain ⟨x, h1, h2⟩ := hL.2 j hj
    exact ⟨x, by rw [h.st _ (by omega)]; exact h.name h1, h2⟩⟩

theorem ItemAt.rest {q p : Nat} {j i} (h : ItemAt B m G q p j i) (L : Outlives B q m G m' G') : ItemAt B m' G' q p j i := by
  have st := L.st
  have lt := h.lt
  have gt : G'.term = G.term := L.term
  have e : ∀ k < 5, rd m' .st (p + k) = rd m .st (p + k) := fun k hk => st _ (by omega)
  refine ⟨h.lt, ?_, by rw [e 1 (by decide), gt]; exact h.term, ?_⟩
  · have := h.type; rw [show rd m' .st p = rd m .st p from e 0 (by decide), gt]; exact this
  · rw [e 3 (by decide), e 2 (by decide)]
    refine ⟨h.names.1, fun h0 => ⟨(h.names.2 h0).1, fun k hk => ?_⟩⟩
    have := (h.names.2 h0).1
    rw [st _ (by omega), gt]; exact (h.names.2 h0).2 k hk

end

def LocsEq (ys : List Nat) (l l' : Loc) : Prop := ∀ y ∈ ys, l' y = l y

theorem LocsEq.refl (ys : List Nat) (l : Loc) : LocsEq ys l l := fun _ _ => rfl

theorem LocsEq.trans {ys zs : List Nat} {l l' l'' : Loc} (h : LocsEq ys l l') (h' : LocsEq zs l' l'') (hs : ∀ y ∈ ys, y ∈ zs) : LocsEq ys l l'' :=
  fun y hy => (h' y (hs y hy)).trans (h y hy)

theorem LocsEq.set {ys : List Nat} {l l' : Loc} {x v : Nat} (h : LocsEq ys l l') (hx : x ∉ ys) : LocsEq ys l (R.set l' x v) := fun y hy => by
  simp only [R.set]; split
  · next e => exact absurd (e ▸ hy) hx
  · exact h y hy

theorem LocsEq.sub {ys zs : List Nat} {l l' : Loc} (h : LocsEq ys l l') (hs : ∀ y ∈ zs, y ∈ ys) : LocsEq zs l l' := fun y hy => h y (hs y hy)

omit [Forms C.B] [KinHost C.B] in
theorem Brings.homes {c : Name} {cs : List Name} (h : c ∈ cs) : Brings C.B (Φ.homes cs) {Φ.home c} := by
  rintro w hw _ rfl; exact hw _ ⟨c, h, rfl⟩

/-- Every bit of `a` is one of `b`. -/
def BitsIn (a b : Nat) : Prop := ∀ k, a.testBit k = true → b.testBit k = true

theorem BitsIn.refl (a : Nat) : BitsIn a a := fun _ h => h

theorem BitsIn.trans {a b c : Nat} (h : BitsIn a b) (h' : BitsIn b c) : BitsIn a c := fun k x => h' k (h k x)

theorem BitsIn.or (a b : Nat) : BitsIn a (a ||| b) := fun k h => by rw [Nat.testBit_or, h, Bool.true_or]

theorem BitsIn.off {a b k : Nat} (h : BitsIn a b) (hb : b.testBit k = false) : a.testBit k = false := by
  cases e : a.testBit k with
  | false => rfl
  | true => rw [h k e] at hb; cases hb

theorem bit_or (a b : Nat) : (a ||| 2 ^ b).testBit b = true := by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]

theorem BitsIn.and {a b r : Nat} (h : BitsIn a b) (hb : b &&& r = 0) : a &&& r = 0 := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  have := congrArg (·.testBit k) hb
  simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
  cases e : a.testBit k with
  | false => rfl
  | true => rwa [h k e] at this

theorem and_off {a r k : Nat} (h : a &&& r = 0) (hr : r.testBit k = true) : a.testBit k = false := by
  have := congrArg (·.testBit k) h
  simpa only [Nat.testBit_and, Nat.zero_testBit, hr, Bool.and_true] using this

structure GroupAt (B : Judge Φ) (m : Mem) (G : Ghost) (q : Nat) (cs : List Name) (flag c : Nat) : Prop where
  here : flag = 0 → Names B (Φ.homes cs) m G q c
  away : flag ≠ 0 → ∃ c ∈ cs, Away B (Φ.home c)

omit [Tabs C.B] [Forms C.B] [KinHost C.B] in
theorem look_ok {a c : Nat} (l9 : l 9 = a) (l10 : l 10 = c) (ha : a + c < 2 ^ 64)
    (hQ : ∀ l', LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 16, 17, 18] l l' → (l' 15 = 0 → ∀ k < c, rd m .st (a + k) ≠ absent) →
      (l' 15 ≠ 0 → ∃ k < c, rd m .st (a + k) = absent) → Q m l') : wp P (fun _ => True) n lookP Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' v => m' = m ∧ LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 16, 17, 18] l v ∧ v 12 ≤ c ∧
    (v 15 = 0 → ∀ k < v 12, rd m .st (a + k) ≠ absent) ∧ (v 15 ≠ 0 → ∃ k < c, rd m .st (a + k) = absent)) ?_ ?_ ?_))))
  · exact ⟨rfl, ((LocsEq.refl _ l).set (by decide)).set (by decide), Nat.zero_le _, fun _ k hk => absurd hk (Nat.not_lt_zero k), fun h => absurd rfl h⟩
  · rintro k - m v ⟨rfl, K, h1, h2, h3⟩ h
    have h : v 12 < v 10 := h
    have e9 := (K 9 (by decide)).trans l9
    have e10 := (K 10 (by decide)).trans l10
    have e : (L .st (&9 ⊞ &12)).eval m v = rd m .st (a + v 12) := by simp only [Exp.eval, e9]; rw [Nat.mod_eq_of_lt (by omega)]
    refine wp_seq (wp_when (fun g => wp_set (wp_set ⟨rfl, (K.set (by decide)).set (by decide), ?_, fun h => absurd h Nat.one_ne_zero, fun _ => ⟨v 12, by omega, e.symm.trans g⟩⟩))
      fun g => wp_set ⟨rfl, K.set (by decide), ?_, fun h15 k hk => ?_, h3⟩)
    · show (v 12 + 1) % 2 ^ 64 ≤ c; omega
    · show (v 12 + 1) % 2 ^ 64 ≤ c; omega
    · have hk : k < (v 12 + 1) % 2 ^ 64 := hk
      by_cases h' : k = v 12
      · subst h'; exact fun h => g (e.trans h)
      · exact h2 h15 k (by omega)
  · rintro m v ⟨rfl, K, h1, h2, h3⟩ h
    have h : ¬ v 12 < v 10 := h
    have e10 := (K 10 (by decide)).trans l10
    exact hQ v K (fun h15 k hk => h2 h15 k (by omega)) h3

theorem names_ok (hall : ∀ k < n, NallSpec C.B P k) (R : ∀ {m G}, Inv m G C.B → Stated nm C m G) (hI : Inv m G C.B) {q : Nat}
    (l1 : l 1 = q) (hq : q < 2 ^ 31) (hv : q ≤ vsp m) {cs : List Name} (hn : l 9 + l 10 ≤ q)
    (hc : ∀ k < l 10, ∃ c us, c ∈ cs ∧ G.term (rd m .st (l 9 + k)) = some (.const c us))
    (hQ : ∀ m' l', StackRest C.B q m G m' G → LocsEq [0, 1, 2, 3, 5, 6, 8, 15, 16, 17, 18] l l' → Names C.B (Φ.homes cs) m' G q (l' 4) → Q m' l') :
    wp P (fun _ => True) n namesP Q m l := by
  let ys := [0, 1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 18]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' v => StackAbove q m m' ∧ LocsEq ys l v ∧ v 12 ≤ l 10 ∧
    Names C.B (Φ.homes cs) m' G q (v 4)) ?_ ?_ ?_)))))
  · exact ⟨.refl _ _, ((LocsEq.refl ys l).set (by decide)).set (by decide), Nat.zero_le _, hv, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rintro k hk m' v ⟨a, K, -, hN⟩ h12
    have h12 : v 12 < v 10 := h12
    have e1 := K 1 (by decide)
    have e9 := K 9 (by decide)
    have e10 := K 10 (by decide)
    obtain ⟨c, us, h1, h2⟩ := hc (v 12) (by omega)
    have hI' := a.inv hI
    refine wp_seq (call_of (R := fun m'' r => StackAbove (q + v 4) m' m'' ∧ v 4 ≤ r ∧ Names C.B (Φ.homes cs) m'' G q r) (fun j hj => ?_) ?_)
    · have := hall j (by omega) m' G (rd m' .st (l 9 + v 12)) (.const c us) q (v 4) 1 (Φ.homes cs) hI' ⟨(R hI').binder⟩
        (by rw [a.2 _ (by omega)]; exact h2) hN fun _ => by rw [show (Tree.const c us).consts Φ = {Φ.home c} from rfl]; exact .homes h1
      simp only [List.map_cons, List.map_nil, Exp.eval, e1, e9, l1, Nat.mod_eq_of_lt (show l 9 + v 12 < 2 ^ 64 by omega)]
      simpa only [ite_true] using this
    · rintro m'' r ⟨a', h3, h4⟩
      refine wp_set ⟨a.trans a' (by omega), (K.set (by decide)).set (by decide), ?_, h4⟩
      simp only [Exp.eval, set, ite_true, Nat.reduceEqDiff, ite_false]; omega
  rintro m₁ v₁ ⟨a₁, K₁, -, hN₁⟩ -
  refine wp_loop (fun m' v => StackAbove q m m' ∧ LocsEq ys l v ∧ Names C.B (Φ.homes cs) m' G q (v 4)) ⟨a₁, K₁, hN₁⟩ ?_ ?_
  · rintro k hk m' v ⟨a, K, hN⟩ -
    have hb := hN.1
    have := (a.inv hI).vsp
    refine wp_seq (wp_set ?_)
    generalize Exp.eval m' v (L .st &11 ⊟ #1) = b
    have k1 : set v 12 b 1 = q := by simp only [set, Nat.reduceEqDiff, ite_false]; exact (K 1 (by decide)).trans l1
    have k4 : set v 12 b 4 = v 4 := by simp only [set, Nat.reduceEqDiff, ite_false]
    have k12 : Exp.eval m' (set v 12 b) &12 = b := by simp only [Exp.eval, set, ite_true]
    refine wp_seq (wp_findKin k1 k4 k12 (by omega) (by decide) (by decide) fun i u hk => wp_seq (wp_need fun h => ?_))
    have h12 : i < v 4 := by simpa only [Cnd.holds, Exp.eval, set, ite_true, Nat.reduceEqDiff, ite_false] using h
    have K' : LocsEq ys l (set (set (set v 12 b) 13 u) 14 i) := ((K.set (by decide)).set (by decide)).set (by decide)
    have e1 : set (set (set v 12 b) 13 u) 14 i 1 = q := (K' 1 (by decide)).trans l1
    obtain ⟨y, h1, h2⟩ := hN.2 i h12
    obtain ⟨x, h0⟩ := KinHost.name (a.inv hI).tabs (hk h12).1
    refine wp_seq (wp_names (q₀ := q) (fun j hj => hall j (by omega)) R (a.inv hI) (fun m' v' w => ⟨?_, ?_⟩) (by decide) (x := x) ?_
      ((hk h12).brings (a.inv hI) h0 h1 h2) ?_ ?_)
    · simpa only [Exp.eval, set, Nat.reduceEqDiff, ite_false] using e1
    · simpa only [Exp.eval, set, Nat.reduceEqDiff, ite_false] using e1
    · simpa only [Exp.eval, set, ite_true, Nat.reduceEqDiff, ite_false] using h0
    · simpa only [set, Nat.reduceEqDiff, ite_false] using hN
    intro m'' v' w a' _ h4
    simp only [set, Nat.reduceEqDiff, ite_false] at a'
    exact wp_set ⟨a.trans a' (Nat.le_add_right _ _), ((K'.set (by decide)).set (by decide)).set (by decide), h4⟩
  · rintro m' v ⟨a, K, hN⟩ -
    exact hQ m' v (a.rest hI) (K.sub (by decide)) hN

theorem item_ok (hall : ∀ k < n, NallSpec C.B P k) (hsh : ∀ k < n, ShutSpec C P k) (R : ∀ {m G}, Inv m G C.B → Stated nm C m G)
    (hI : Inv m G C.B) {q p : Nat} (l1 : l 1 = q) (l8 : l 8 = p) (hq : q < 2 ^ 31) (ho : l 3 < 2 ^ 32) {j : Option Item} {i : Item}
    (hi : ItemAt C.B m G q p j i) (hL : q ≤ vsp m) (hN : ∀ j', j = some j' → GroupAt C.B m G q j'.names (l 15) (l 4))
    {g b : Nat} (l18 : l 18 = g) (hb : b < 64) (hz : rd m .st (p + 3) = 0 → l 17 = 2 ^ b) (hp : rd m .st (p + 3) ≠ 0 → rd m .st (p + 2) = g + b)
    (hQ : ∀ m' G' l', Outlives C.B q m G m' G' → LocsEq [0, 1, 2, 3, 5, 8, 16, 18] l l' → l' 17 = 2 ^ b →
      GroupAt C.B m' G' q i.names (l' 15) (l' 4) → BitsIn (l 6) (l' 6) → ((l' 6).testBit b = false → i.Passed C.B) → Q m' l') :
    wp P (fun _ => True) n itemP Q m l := by
  have lt := hi.lt
  have ad {k : Nat} (hk : k < 5) : (p + k) % 2 ^ 64 = p + k := Nat.mod_eq_of_lt (by omega)
  have fin : ∀ m' G' v v', Outlives C.B q m G m' G' → LocsEq [0, 1, 2, 3, 5, 6, 8, 16, 18] l v → v 17 = 2 ^ b → GroupAt C.B m' G' q i.names (v 15) (v 4) →
      LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 15, 16, 17, 18] v v' → wp P (fun _ => True) n (fails 17) Q m' v' := fun m' G' v v' L K h17 g K' =>
    have e : set v' 6 (Exp.eval m' v' (.or &6 &17)) 6 = l 6 ||| 2 ^ b := by
      show v' 6 ||| v' 17 = _; rw [K' 6 (by decide), K' 17 (by decide), h17, K 6 (by decide)]
    wp_set (hQ m' G' _ L (((K.sub (by decide)).trans K' (by decide)).set (by decide)) ((K' 17 (by decide)).trans h17)
      (by simp only [set, Nat.reduceEqDiff, ite_false, K' 15 (by decide), K' 4 (by decide)]; exact g) (by rw [e]; exact BitsIn.or _ _) fun h => by rw [e, bit_or] at h; cases h)
  have tail : ∀ m₁ l₁, Outlives C.B q m G m₁ G → LocsEq [0, 1, 2, 3, 5, 6, 8, 16, 18] l l₁ → l₁ 17 = 2 ^ b → Names C.B (Φ.homes i.names) m₁ G q (l₁ 4) → l₁ 15 = 0 →
      ¬ (L .st (&8 ⊞ #1) ≐ #absent ⋎ L .st &8 ≐ #(absent + 1)).holds m₁ l₁ → wp P (fun _ => True) n itemQ Q m₁ l₁ := by
    intro m₁ l₁ L K h17 hL₁ h15 hp
    have hi := hi.rest L
    have e1 := (K 1 (by decide)).trans l1
    have e3 := K 3 (by decide)
    have e6 := K 6 (by decide)
    have e8 := (K 8 (by decide)).trans l8
    simp only [Cnd.holds, Exp.eval, e8, ad (show 1 < 5 by decide), not_or] at hp
    have b : Binders m₁ G := ⟨(R L.inv).binder⟩
    have nall : ∀ {t tt}, G.term t = some tt → ∀ k < n, Runs P k .nall [t, q, l₁ 4, 0] m₁ fun m' r => m' = m₁ ∧
        (r ≠ 0 → Brings C.B (Φ.homes i.names) (tt.consts Φ)) := fun ht k hk => by
      have := hall k hk m₁ G _ _ q (l₁ 4) 0 _ L.inv b ht hL₁ fun h => absurd h (by decide)
      exact wp_mono this fun _ _ h => by simpa using h.2
    refine wp_seq (call_of (fun k hk => by
      simpa only [List.map_cons, List.map_nil, Exp.eval, e1, e8, ad (show 1 < 5 by decide)] using nall (hi.term hp.1) k hk) ?_)
    rintro m₂ r ⟨rfl, h1⟩
    have g₁ : GroupAt C.B m₂ G q i.names (l₁ 15) (l₁ 4) := ⟨fun _ => hL₁, fun h => absurd h15 h⟩
    refine wp_ite (fun _ => fin _ G l₁ _ L K h17 g₁ ((LocsEq.refl _ _).set (by decide))) fun h2 => wp_seq (wp_set (wp_when (fun h3 => ?_) fun h3 => ?_))
    all_goals
      have h1 := h1 h2
      simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, e8] at h3
    · have hT := hi.type
      cases hA : i.type with
      | none => simp only [hA] at hT; exact absurd hT h3
      | some A =>
      simp only [hA] at hT
      have hT := And.intro hT.1 (hT.2 fun e => hp.2 (by have := hT.1; omega))
      have h5 : rd m₂ .st p < 2 ^ 32 := rd_lt m₂ .st p
      have e : (rd m₂ .st p + 2 ^ 64 - 1) % 2 ^ 64 = rd m₂ .st p - 1 := by have := hT.1; omega
      refine wp_seq (call_of (fun k hk => by
        simpa only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, e1, e8, e] using nall hT.2 k hk) ?_)
      rintro m₃ r' ⟨rfl, h6⟩
      refine wp_ite (fun _ => fin _ G l₁ _ L K h17 g₁ ((((LocsEq.refl _ _).set (by decide)).set (by decide)).set (by decide))) fun h7 => ?_
      have h6 := h6 h7
      refine wp_seq (call_of (R := fun m' r => ∃ G', Outlives C.B (vsp m₃) m₃ G m' G' ∧ (r ≠ 0 → Sound C.B i.term A ∧ i.term.Closed ∧ A.Closed)) (fun k hk => by
        simpa only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, e3, e8, e, ad (show 1 < 5 by decide)]
          using hsh k hk m₃ G _ _ (l 3) A i.term L.inv hT.2 (hi.term hp.1) ho) ?_)
      rintro m₄ y ⟨G₄, S₄, h8⟩
      have L₄ : Outlives C.B (q + l₁ 4) m₃ G m₄ G₄ := S₄.mono hL₁.1
      have K₄ (u v w y) : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 15, 16, 17, 18] l₁ (set (set (set (set l₁ 7 u) 9 v) 7 w) 7 y) :=
        ((((LocsEq.refl _ _).set (by decide)).set (by decide)).set (by decide)).set (by decide)
      have g₄ : GroupAt C.B m₄ G₄ q i.names (l₁ 15) (l₁ 4) := ⟨fun _ => L₄.names hL₁, fun h => absurd h15 h⟩
      have L₄ := L.trans L₄ (by omega)
      refine wp_when (fun _ => fin _ G₄ l₁ _ L₄ K h17 g₄ (K₄ _ _ _ _)) fun h9 => ?_
      · refine hQ _ G₄ _ L₄ ((K.sub (by decide)).trans (K₄ _ _ _ _) (by decide)) h17 g₄ (by rw [K₄ _ _ _ _ 6 (by decide), K 6 (by decide)]; exact .refl _) fun _ => .inl ?_
        have h8 := h8 h9
        simp only [Item.Holds, hA]
        exact ⟨fun w hw => h8.1 w (h6 w hw) (h1 w hw), h8.2⟩
    · have hT := hi.type
      cases hA : i.type with
      | some A => simp only [hA] at hT; exact absurd hT.1 h3
      | none =>
        exact hQ _ G _ L (((K.sub (by decide)).set (by decide)).set (by decide)) h17 g₁ (by simp only [set, Nat.reduceEqDiff, ite_false, K 6 (by decide)]; exact .refl _)
          fun _ => .inl (by simp only [Item.Holds, hA]; exact h1)
  have last : ∀ m₁ l₁, Outlives C.B q m G m₁ G → LocsEq [0, 1, 2, 3, 5, 6, 8, 16, 18] l l₁ → l₁ 17 = 2 ^ b → GroupAt C.B m₁ G q i.names (l₁ 15) (l₁ 4) →
      wp P (fun _ => True) n (when (&15 ≐ #0) (.ite (L .st (&8 ⊞ #1) ≐ #absent ⋎ L .st &8 ≐ #(absent + 1)) (fails 17) itemQ)) Q m₁ l₁ := fun m₁ l₁ L K h17 g =>
    wp_when (fun h15 => wp_ite (fun _ => fin _ G l₁ l₁ L K h17 g (.refl _ _))
      fun hp => tail m₁ l₁ L K h17 (g.here h15) h15 hp) fun h15 =>
        hQ m₁ G l₁ L (K.sub (by decide)) h17 g (by rw [K 6 (by decide)]; exact .refl _) fun _ => .inr (g.away h15)
  have K0 : LocsEq [0, 1, 2, 3, 5, 6, 8, 15, 16, 17, 18] l (set l 10 (Exp.eval m l (L .st (&8 ⊞ #3)))) := (LocsEq.refl _ l).set (by decide)
  have e0 : Exp.eval m l (L .st (&8 ⊞ #3)) = rd m .st (p + 3) := by simp only [Exp.eval, l8, ad (show 3 < 5 by decide)]
  rw [e0] at K0
  refine wp_seq (wp_set (wp_seq (wp_when (fun h => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))) fun h => ?_)))
  all_goals
    rw [e0] at h ⊢
    simp only [Cnd.holds, Exp.eval, set, ite_true] at h
  · obtain ⟨h1, h2⟩ := hi.names.2 h
    have e9 : Exp.eval m (set l 10 (rd m .st (p + 3))) (L .st (&8 ⊞ #2)) = rd m .st (p + 2) := by
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, l8, ad (show 2 < 5 by decide)]
    rw [e9]
    have K1 := (K0.set (x := 9) (v := rd m .st (p + 2)) (by decide))
    generalize hl₂ : set (set l 10 (rd m .st (p + 3))) 9 (rd m .st (p + 2)) = l₂ at K1 ⊢
    have b9 : l₂ 9 = rd m .st (p + 2) := by subst hl₂; rfl
    have b10 : l₂ 10 = rd m .st (p + 3) := by subst hl₂; rfl
    have K1 : LocsEq [0, 1, 2, 3, 5, 6, 8, 15, 16, 18] l l₂ := K1.sub (by decide)
    have e17 : Exp.eval m l₂ (.shlv #1 (&9 ⊟ &18)) = 2 ^ b := by
      have h18 : l₂ 18 = g := (K1 18 (by decide)).trans l18
      have hg := hp h
      simp only [Exp.eval, b9, h18, hg, Nat.one_mul]
      rw [show (g + b + 2 ^ 64 - g) % 2 ^ 64 % 64 = b by omega]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hb)
    rw [e17]
    have K1 := K1.set (x := 17) (v := 2 ^ b) (by decide)
    have b17 : set l₂ 17 (2 ^ b) 17 = 2 ^ b := rfl
    have b9 : set l₂ 17 (2 ^ b) 9 = rd m .st (p + 2) := b9
    have b10 : set l₂ 17 (2 ^ b) 10 = rd m .st (p + 3) := b10
    generalize set l₂ 17 (2 ^ b) = l₂ at *
    have K2 := K1.set (x := 11) (v := Exp.eval m l₂ (L .st (&8 ⊞ #4))) (by decide)
    refine wp_seq (look_ok (a := rd m .st (p + 2)) (c := rd m .st (p + 3)) b9 b10 (by omega) fun l₃ K3 h3 h4 => wp_when (fun h15 => ?_) fun h15 => ?_)
    · have K23 := (K2.sub (zs := [0, 1, 2, 3, 5, 6, 8, 16, 18]) (by decide)).trans K3 (by decide)
      refine names_ok (cs := i.names) hall R hI ((K23 1 (by decide)).trans l1) hq hL (by rw [K3 9 (by decide), K3 10 (by decide)]; show l₂ 9 + l₂ 10 ≤ q; omega)
        (fun k hk => ?_) fun m' l' L K N => ?_
      · have hk : k < rd m .st (p + 3) := by rw [K3 10 (by decide)] at hk; exact lt_of_lt_of_eq hk b10
        rw [show l₃ 9 = rd m .st (p + 2) from (K3 9 (by decide)).trans b9]
        exact (h2 k hk).1 (h3 h15 k hk)
      · exact last m' l' L.outlives (K23.trans K (by decide)) ((K 17 (by decide)).trans ((K3 17 (by decide)).trans b17)) ⟨fun _ => N, fun h => absurd ((K 15 (by decide)).trans h15) h⟩
    · obtain ⟨k, hk, e⟩ := h4 h15
      exact last m l₃ (StackRest.refl hI).outlives ((K2.sub (by decide)).trans K3 (by decide)) ((K3 17 (by decide)).trans b17) ⟨fun h => absurd h h15, fun _ => (h2 k hk).2 e⟩
  · obtain ⟨j', h1, h2⟩ := hi.names.1 (Classical.not_not.mp h)
    exact last m _ (StackRest.refl hI).outlives (K0.sub (by decide)) (hz (Classical.not_not.mp h)) (by rw [h2]; exact hN j' h1)

theorem items_ok (hall : ∀ k < n, NallSpec C.B P k) (hsh : ∀ k < n, ShutSpec C P k) (R : ∀ {m G}, Inv m G C.B → Stated nm C m G)
    (hI : Inv m G C.B) {q h : Nat} (l1 : l 1 = q) (l0 : l 0 = h) (hq : q < 2 ^ 31) (ho : l 3 < 2 ^ 32) {is : List Item}
    (hi : ∀ k (hk : k < is.length), ItemAt C.B m G q (h + 5 * k) (if k = 0 then none else is[k - 1]?) is[k]) (hL : q ≤ vsp m)
    {g : Nat} {b : Nat → Nat} (l18 : l 18 = g) (hb : ∀ k (hk : k < is.length), b k < 64 ∧ (rd m .st (h + 5 * k + 3) = 0 → k ≠ 0 ∧ b k = b (k - 1)) ∧
      (rd m .st (h + 5 * k + 3) ≠ 0 → rd m .st (h + 5 * k + 2) = g + b k))
    (hQ : ∀ m' G' l', Outlives C.B q m G m' G' → LocsEq [0, 1, 2, 3, 16, 18] l l' →
      (∀ k (hk : k < is.length), (l' 6).testBit (b k) = false → is[k].Passed C.B) → Q m' l') :
    wp P (fun _ => True) n (itemsP is.length) Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' v => ∃ G', Outlives C.B q m G m' G' ∧ LocsEq [0, 1, 2, 3, 16, 18] l v ∧
    v 5 ≤ is.length ∧ (∀ j', (if v 5 = 0 then none else is[v 5 - 1]?) = some j' → GroupAt C.B m' G' q j'.names (v 15) (v 4)) ∧
    (v 5 ≠ 0 → v 17 = 2 ^ b (v 5 - 1)) ∧ ∀ k (hk : k < is.length), k < v 5 → (v 6).testBit (b k) = false → is[k].Passed C.B) ?_ ?_ ?_))))))
  · exact ⟨G, (StackRest.refl hI).outlives, (((LocsEq.refl _ l).set (by decide)).set (by decide)).set (by decide), Nat.zero_le _,
      fun _ h => by simp [set, Exp.eval] at h, fun h => absurd rfl h, fun k _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · rintro k hk m' v ⟨G', L, K, -, hN, h17, hH⟩ h5
    have h5 : v 5 < is.length := h5
    obtain ⟨b1, b2, b3⟩ := hb _ h5
    have hi := (hi (v 5) h5).rest L
    have lt := hi.lt
    have e8 : Exp.eval m' v (&0 ⊞ .mul &5 #5) = h + 5 * v 5 := by
      have := K 0 (by decide)
      simp only [Exp.eval]; omega
    refine wp_seq (wp_set (wp_seq ?_))
    rw [e8]
    have K8 : LocsEq [0, 1, 2, 3, 16, 18] l (set v 8 (h + 5 * v 5)) := K.set (by decide)
    refine item_ok (p := h + 5 * v 5) (fun j hj => hall j (by omega)) (fun j hj => hsh j (by omega)) R L.inv ((K8 1 (by decide)).trans l1) rfl hq
      (by rw [K8 3 (by decide)]; exact ho) hi (by rw [L.vsp]; exact hL) hN ((K8 18 (by decide)).trans l18) b1
      (by rw [L.st _ (by omega)]; exact fun h => (h17 (b2 h).1).trans (congrArg _ (b2 h).2.symm))
      (by rw [L.st _ (by omega), L.st _ (by omega)]; exact b3) fun m'' G'' l'' L' K' h17' hN' hk6 hH' => wp_set ?_
    have e5 : l'' 5 = v 5 := K' 5 (by decide)
    have e : Exp.eval m'' l'' (&5 ⊞ #1) = v 5 + 1 := by simp only [Exp.eval, e5]; omega
    rw [e]
    refine ⟨G'', L.trans L' (Nat.le_refl _), (K8.trans K' (by decide)).set (by decide), h5, fun j' hj => ?_, fun _ => h17', fun k hk hk' h6 => ?_⟩
    · simp only [set, ite_true, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, List.getElem?_eq_getElem h5, Option.some.injEq] at hj
      subst hj; exact hN'
    · have hk' : k < v 5 + 1 := hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact hH k hk hk' (hk6.off h6)
      · exact hH' h6
  · rintro m' v ⟨G', L, K, -, -, -, hH⟩ h5
    have h5 : ¬ v 5 < is.length := h5
    exact hQ m' G' v L K fun k hk => hH k hk (by omega)

end Soulgem.R
