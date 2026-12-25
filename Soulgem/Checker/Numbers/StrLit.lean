module

public import Soulgem.Checker.Evaluate.SpineOk
public import Soulgem.Checker.Numbers.Num

/-! String and byte array literals. Both types are structures, so a literal is taken apart by projection:
the field of a string is a byte array literal, that of a byte array is an array of numerals. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table}

/-- `n` cells of the names' bytes from `a` on. -/
def blob (m : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => .ofNat (rd m .nb (a + i))

/-- The literal of a string node; bytes that are no text give a tree that is not closed. -/
def textTree (m : Mem) (a n : Nat) : Tree :=
  match String.fromUTF8? ⟨(blob m a n).toArray⟩ with
  | some s => .lit (.str s)
  | none => .bvar 0

abbrev u8 : Tree := .const `UInt8 []
def byteTree (b : UInt8) : Tree := .app (.const `UInt8.ofNat []) (.lit (.nat b.toNat))
def listTree : List UInt8 → Tree
  | [] => .app (.const `List.nil [.zero]) u8
  | b :: bs => .app (.app (.app (.const `List.cons [.zero]) u8) (byteTree b)) (listTree bs)

/-- What the file's definitions make of literals. -/
structure LitLaw (B : Blocks Φ) : Prop where
  str : ∀ s : String, Red B (.proj `String 0 (.lit (.str s))) (.lit (.bytes s.toUTF8.data.toList))
  data : ∀ bs, Red B (.proj `ByteArray 0 (.lit (.bytes bs))) (.app (.app (.const `Array.mk [.zero]) u8) (listTree bs))
  size : ∀ bs, Red B (.app (.const `ByteArray.size []) (.lit (.bytes bs))) (.lit (.nat bs.length))
  get : ∀ bs i, Red B (.app (.app (.const `ByteArray.getAsNat! []) (.lit (.bytes bs))) (.lit (.nat i)))
    (.lit (.nat (bs.getD i 0).toNat))

/-- The constants whose name ids are in counters 70 to 78, and whether they have level zero; the list of
level zero is in counter 79. -/
def litNames : List (Name × Bool) := [(`String, false), (`ByteArray, false), (`UInt8, false), (`UInt8.ofNat, false),
  (`List.nil, true), (`List.cons, true), (`Array.mk, true), (`ByteArray.size, false), (`ByteArray.getAsNat!, false)]

def litName (i : Nat) : Name := (litNames.getD i (.anonymous, false)).1
def litLevel (i : Nat) : Bool := (litNames.getD i (.anonymous, false)).2

/-- Texts are read off the cells, and a counter that is not 0 has its name, once the file has been found to
define literals as the kernel does. -/
structure LitTab (B : Blocks Φ) (m : Mem) (G : Ghost) : Prop where
  str : ∀ a n, G.leaf 3 a n = some (textTree m a n)
  bytes : ∀ a n, G.leaf 4 a n = some (.lit (.bytes (blob m a n)))
  names : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → LitLaw B ∧ rd m .gl (70 + i) < 2 ^ 32 ∧ rd m .gl 79 < 2 ^ 32 ∧
    G.con (rd m .gl (70 + i)) (if litLevel i then rd m .gl 79 else 0) = some (litName i, if litLevel i then [.zero] else [])

theorem blob_congr {m m' : Mem} (h : ∀ i, rd m' .nb i = rd m .nb i) (a n : Nat) : blob m' a n = blob m a n := by
  simp only [blob, h]

/-- One owner's table. -/
@[reducible] def litTab (B : Blocks Φ) : Tabs B where
  holds m G := LitTab B m G
  keep _ _ g _ s q _ h := by
    have e := blob_congr (q.1 .nb (by decide))
    refine ⟨fun a n => ?_, fun a n => ?_, fun i hi hn => ?_⟩
    · rw [g.ghost.leaf (h.str a n), textTree, textTree, e]
    · rw [g.ghost.leaf (h.bytes a n), e]
    · rw [q.2.1 _ (by omega) (by omega)] at hn ⊢
      rw [q.2.1 79 (by omega) (by omega), s.2.1]; exact h.names i hi hn
  drop _ _ D h := by
    have e := blob_congr (D.same .nb (by decide) (by decide))
    refine ⟨fun a n => ?_, fun a n => ?_, fun i hi hn => ?_⟩
    · rw [D.ghost, textTree, e]; exact h.str a n
    · rw [D.ghost, e]; exact h.bytes a n
    · rw [D.gl _ (by omega) (by omega) (by omega)] at hn ⊢
      rw [D.gl 79 (by omega) (by omega) (by omega), D.ghost]; exact h.names i hi hn

abbrev kindC (v k : Nat) : Cnd := .shr 28 (L .vh &v) ≐ #k

/-- Constant `i` of the list on the `c` cells from local 3 on. -/
def conS (x i c : Nat) : Stmt :=
  need (.not (C (70 + i) ≐ #0)) ;; .call x .mkcapp [C (70 + i), if litLevel i then C 79 else #0, &3, #c]

/-- 2 the literal; 3 base of the stack, 4 5 cells and bytes left, 6 the type of bytes, 7 the list so far, 8 a byte. -/
def dataP : Stmt :=
  4 ≔ L .va &2 ;; 5 ≔ L .vb &2 ;; 3 ≔ C 3 ;; need (&3 ≺ #(2 ^ 30)) ;; .store .gl #3 (&3 ⊞ #3) ;;
  conS 6 2 0 ;; .store .st &3 &6 ;; conS 7 4 1 ;;
  .loop (#0 ≺ &5) (
    5 ≔ &5 ⊟ #1 ;; .call 8 .intern [#litH, L .nb (&4 ⊞ &5), #0, #0, #0] ;; .store .st &3 &8 ;; conS 8 3 1 ;;
    .store .st &3 &6 ;; .store .st (&3 ⊞ #1) &8 ;; .store .st (&3 ⊞ #2) &7 ;; conS 7 5 3) ;;
  .store .st &3 &6 ;; .store .st (&3 ⊞ #1) &7 ;; conS 0 6 2 ;; .store .gl #3 &3

/-- 0 name of the structure, 1 field, 2 value of the structure. -/
def litfieldP : Stmt :=
  .ite (&1 ≐ #0 ⋏ .not (&0 ≐ #0))
    (.ite (kindC 2 3 ⋏ &0 ≐ C 70) (.call 0 .intern [#(4 * 2 ^ 28), L .va &2, L .vb &2, #0, #0])
      (.ite (kindC 2 4 ⋏ &0 ≐ C 71) dataP (0 ≔ #0)))
    (0 ≔ #0)

/-- 0 name, 1 levels, 2 cells of the arguments, 3 count, 4 top; 5 6 the arguments' values, 7 a byte. -/
def litcallP : Stmt :=
  .ite (&1 ≐ #0 ⋏ .not (&0 ≐ #0))
    (.ite (&3 ≐ #1 ⋏ &0 ≐ C 77)
      (.call 5 .whnf [L .st &2, &4] ;;
        .ite (kindC 5 4) (.call 0 .intern [#litH, L .vb &5, #0, #0, #0]) (0 ≔ #0))
      (.ite (&3 ≐ #2 ⋏ &0 ≐ C 78)
        (.call 5 .whnf [L .st &2, &4] ;; .call 6 .whnf [L .st (&2 ⊞ #1), &4] ;;
          .ite (kindC 5 4 ⋏ kindC 6 2 ⋏ L .vb &6 ≐ #0)
            (.ite (L .va &6 ≺ L .vb &5) (7 ≔ L .nb (L .va &5 ⊞ L .va &6)) (7 ≔ #0) ;;
              .call 0 .intern [#litH, &7, #0, #0, #0]) (0 ≔ #0))
        (0 ≔ #0)))
    (0 ≔ #0)

variable {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m₁ : Mem} {G G' G₁ : Ghost}

/-! ### Values of one tree -/

/-- `v` is a value of `t`. -/
def Stands (m : Mem) (G : Ghost) (B : Blocks Φ) (v : Nat) (t : Tree) : Prop := Ok (B := B) m G (fun _ s => s = t) v

omit [Tabs B] in
theorem Stands.fwd (K : Grow m G m' G') (W : Vals m G) {v t} (h : Stands m G B v t) : Stands m' G' B v t :=
  Ok.fwd K W h fun _ _ h => h

omit [Tabs B] in
theorem Stands.of_fill {v t} (hv : Is m v) (h : ∀ w : Named B, Fill m G w v t) : Stands m G B v t :=
  ⟨hv, fun w s hs _ => ⟨t, h w, by rw [hs]; exact World.Red.refl t⟩⟩

omit [Tabs B] in
/-- A constant applied to values. -/
theorem Stands.con {f : Tree} {vs : List Nat} {ts : List Tree} {r : Nat}
    (h : Ok (B := B) m G (Ap m G (fun _ g => g = f) vs) r) (hs : List.Forall₂ (Stands m G B) vs ts) :
    Stands m G B r (f.apps ts) := by
  refine h.red fun w s e hg => ?_
  subst e
  have : ∀ {vs ts}, List.Forall₂ (Stands m G B) vs ts → (∀ t ∈ ts, w.Good t) →
      ∃ us, List.Forall₂ (Arg m G w) vs us ∧ List.Forall₂ w.Red ts us := fun h => by
    induction h with
    | nil => exact fun _ => ⟨[], .nil, .nil⟩
    | cons h _ ih =>
      intro hg
      obtain ⟨u, h1, h2⟩ := h.2 w _ rfl (hg _ (.head _))
      obtain ⟨us, h3, h4⟩ := ih fun t ht => hg t (.tail _ ht)
      exact ⟨u :: us, .cons ⟨h1.closed, .inr h1⟩ h3, .cons h2 h4⟩
  obtain ⟨us, h1, h2⟩ := this hs hg.args
  exact ⟨_, ⟨f, us, rfl, h1, rfl⟩, red_apps (World.Red.refl f) h2⟩

omit [Tabs B] in
theorem Stands.num {v k : Nat} (h : IsNum m G v k) : Stands m G B v (.lit (.nat k)) := .of_fill h.is fun _ => h.fill

/-! ### The list of bytes -/

variable {l : Loc} {Q : Mem → Loc → Prop}

theorem up_put (U : ∀ F, Up m G B m' G' F 3) {a v : Nat} (h : vsp m ≤ a) (ha : a < 2 ^ 32) :
    (∀ F, Up m G B (wr m' .st a v) G' F 3) ∧ Grow m' G' (wr m' .st a v) G' := by
  have q : ∀ c, c ≠ .st → ∀ i, rd (wr m' .st a v) c i = rd m' c i := fun c hc i => by
    rw [rd_wr, ite_eq_right (fun h' => hc h'.1)]
  have u := U 0
  have h1 := u.inv.quiet (m' := wr m' .st a v) (fun c _ h _ => q c h) (fun i _ _ => q _ (by decide) i)
    (by rw [show R.vsp (wr m' .st a v) = R.vsp m' from q _ (by decide) 3]; exact u.inv.vsp)
  exact ⟨fun F => ⟨h1.1, u.grow.trans h1.2, fun i hi => (q _ (by decide) i).trans ((U F).cx i hi),
    fun i hi => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)]; exact u.st i hi,
    (q _ (by decide) 3).trans u.vsp, (q _ (by decide) 4).trans u.epoch⟩, h1.2⟩

theorem wp_con (hk : ∀ j < n, ConSpec B (prog X) j .mkcapp False) (hT : ∀ {m G}, Inv m G B → LitTab B m G)
    (U : ∀ F, Up m G B m' G' F 3) {x i c : Nat} (hi : i < 9) (hc : c ≤ 3) (l3 : l 3 = vsp m) {ts : List Tree}
    (hs : List.Forall₂ (Stands m' G' B) (vec m' (vsp m) c) ts)
    (hQ : ∀ m₁ G₁ r, (∀ F, Up m G B m₁ G₁ F 3) → Grow m' G' m₁ G₁ → LitLaw B →
      Stands m₁ G₁ B r ((Tree.const (litName i) (if litLevel i then [.zero] else [])).apps ts) → Q m₁ (set l x r)) :
    wp (prog X) (fun _ => True) n (conS x i c) Q m' l := by
  refine wp_seq (wp_need fun h => ?_)
  have hI := (U 0).inv
  obtain ⟨law, h1, h2, h3⟩ := (hT hI).names i hi h
  have hv := hI.vsp
  have ev := (U 0).vsp
  refine call_of (R := fun m₁ r => ∃ G₁, (∀ F, StepBut B m' G' (vsp m) c m₁ G₁ F) ∧
    Ok (B := B) m₁ G₁ (Ap m₁ G₁ (fun _ f => f = .const (litName i) (if litLevel i then [.zero] else [])) (vec m' (vsp m) c)) r)
    (fun j hj => ?_) ?_
  · have e : (if litLevel i then C 79 else #0 : Exp).eval m' l = if litLevel i then rd m' .gl 79 else 0 := by split <;> rfl
    simp only [List.map_cons, List.map_nil, e]
    refine wp_mono (hk j hj m' G' _ _ (l 3) c _ _ hI h3 h1 (by split <;> omega) (by rw [l3]; omega) (.inl (by rw [l3]; omega))
      fun k hk => .inl ?_) ?_
    · obtain ⟨len, g⟩ := List.forall₂_iff_get.mp hs
      have := (g k (by simpa [length_vec] using hk) (by rw [← len]; simpa [length_vec] using hk)).1
      rw [l3]; simpa only [List.get_eq_getElem, vec_get] using this
    · rintro m₁ l₁ ⟨G₁, S, h⟩
      rw [l3] at h S
      exact ⟨G₁, S, (h.resolve_left fun h => h.2.1).2⟩
  · rintro m₁ r ⟨G₁, S, o⟩
    have K := (S 0).grow
    exact hQ m₁ G₁ r (fun F => (U F).but (S F) (Nat.le_refl _)) K law (.con o (hs.imp fun _ _ h => h.fwd K hI.vals))

theorem rd_put {a v : Nat} (hv : v < 2 ^ 32) (ha : a < 2 ^ 32) (j : Nat) :
    rd (wr m' .st a v) .st j = if j % 2 ^ 32 = a then v else rd m' .st j := by
  rw [rd_wr, Nat.mod_eq_of_lt ha]
  simp only [true_and]
  split
  · exact Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega)
  · rfl

theorem Stands.lt (hI : Inv m G B) {v t} (h : Stands m G B v t) : v < 2 ^ 32 := by
  have := hI.is_lt h.1; omega

/-- The bytes of a literal do not change. -/
theorem LitTab.blob (h : LitTab B m G) (h' : LitTab B m' G') (K : Grow m G m' G') (a n : Nat) :
    blob m' a n = blob m a n := by
  have := (h'.bytes a n).symm.trans (K.ghost.leaf (h.bytes a n))
  simpa using this

/-- NumTwo stores above the old height. -/
theorem up_put2 (U : ∀ F, Up m G B m' G' F 3) {p v v' : Nat} (hp : p = vsp m) (h30 : p < 2 ^ 30) {t t' : Tree}
    (h : Stands m' G' B v t) (h' : Stands m' G' B v' t') :
    (∀ F, Up m G B (wr (wr m' .st p v) .st (p + 1) v') G' F 3) ∧ Grow m' G' (wr (wr m' .st p v) .st (p + 1) v') G' ∧
      List.Forall₂ (Stands (wr (wr m' .st p v) .st (p + 1) v') G' B) (vec (wr (wr m' .st p v) .st (p + 1) v') p 2) [t, t'] := by
  obtain ⟨U₁, K₁⟩ := up_put U (a := p) (v := v) (by omega) (by omega)
  obtain ⟨U₂, K₂⟩ := up_put U₁ (a := p + 1) (v := v') (by omega) (by omega)
  have K := K₁.trans K₂
  have I := (U 0).inv
  refine ⟨U₂, K, .cons ?_ (.cons ?_ .nil)⟩
  · show Stands _ _ _ (rd _ .st (p + 0)) _
    rw [rd_put (h'.lt I) (by omega), ite_eq_right (by omega), rd_put (h.lt I) (by omega), ite_eq_left (by omega)]; exact h.fwd K I.vals
  · show Stands _ _ _ (rd _ .st (p + 1)) _
    rw [rd_put (h'.lt I) (by omega), ite_eq_left (by omega)]; exact h'.fwd K I.vals

theorem data_ok (hi : ∀ j < n, InternSpec B (prog X) j) (hk : ∀ j < n, ConSpec B (prog X) j .mkcapp False)
    (hT : ∀ {m G}, Inv m G B → LitTab B m G) (hI : Inv m G B) :
    wp (prog X) (fun _ => True) n dataP (fun m' l' => ∃ G', (∀ F, Step m G B m' G' F) ∧ LitLaw B ∧
      Stands m' G' B (l' 0) (.app (.app (.const `Array.mk [.zero]) u8) (listTree (blob m (rd m .va (l 2)) (rd m .vb (l 2)))))) m l := by
  generalize ha : rd m .va (l 2) = a
  generalize hb : rd m .vb (l 2) = b
  have hb' : b < 2 ^ 32 := hb ▸ rd_lt m .vb _
  have ha' : a < 2 ^ 32 := ha ▸ rd_lt m .va _
  have T₀ := hT hI
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h3 => wp_seq (wp_store ?_))))))))
  have h3 : vsp m < 2 ^ 30 := h3
  have e3 : (vsp m + 3) % 2 ^ 64 = vsp m + 3 := by omega
  evloc [ha, hb, e3]
  have U₀ : ∀ F, Up m G B (wr m .gl 3 (vsp m + 3)) G F 3 := fun F => up_start hI (by omega)
  refine wp_seq (wp_con hk hT U₀ (i := 2) (c := 0) (ts := []) (by decide) (by decide) rfl .nil fun m₁ G₁ u U₁ _ _ hu => ?_)
  have hu : Stands m₁ G₁ B u u8 := hu
  refine wp_seq (wp_store ?_)
  obtain ⟨U₂, K₂⟩ := up_put U₁ (a := vsp m) (v := u) (Nat.le_refl _) (by omega)
  have hu₂ := hu.fwd K₂ (U₁ 0).inv.vals
  refine wp_seq (wp_con hk hT U₂ (i := 4) (c := 1) (ts := [u8]) (by decide) (by decide) rfl ?_ fun m₃ G₃ r U₃ K₃ _ hr => ?_)
  · refine .cons ?_ .nil
    show Stands _ _ _ (rd (wr m₁ .st (vsp m) u) .st (vsp m + 0)) _
    rw [rd_put (hu.lt (U₁ 0).inv) (by omega), ite_eq_left (by omega)]; exact hu₂
  have hr : Stands m₃ G₃ B r (listTree []) := hr
  have hu₃ := hu₂.fwd K₃ (U₂ 0).inv.vals
  refine wp_seq (wp_loop (fun m' l' => ∃ G' i, i ≤ b ∧ (∀ F, Up m G B m' G' F 3) ∧ l' 3 = vsp m ∧ l' 4 = a ∧ l' 5 = i ∧
    Stands m' G' B (l' 6) u8 ∧ Stands m' G' B (l' 7) (listTree ((blob m a b).drop i))) ?_ ?_ ?_)
  · refine ⟨G₃, b, Nat.le_refl _, U₃, rfl, rfl, rfl, hu₃, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [R.blob])]; exact hr
  · rintro k hkn m₄ l₄ ⟨G₄, i, hib, U₄, a3, a4, a5, h6, h7⟩ hc
    have hc : 0 < l₄ 5 := hc
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hi' : ∀ j < k, InternSpec B (prog X) j := fun j hj => hi j (by omega)
    have hk' : ∀ j < k, ConSpec B (prog X) j .mkcapp False := fun j hj => hk j (by omega)
    have I₄ := (U₄ 0).inv
    have T₄ := hT I₄
    have eb := T₀.blob T₄ (U₄ 0).grow a b
    refine wp_seq (wp_set (wp_seq ?_))
    have e5 : (l₄ 5 + 2 ^ 64 - 1) % 2 ^ 64 = i := by omega
    have e45 : (l₄ 4 + i) % 2 ^ 64 = a + i := by omega
    evloc [e5]
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₄ G₄ B m' G' F) ∧ IsNum m' G' r (rd m₄ .nb (a + i))) (fun j hj => ?_) ?_
    · evloc [e45]
      refine wp_mono (mksmall (hi' j hj) I₄
        (Nat.lt_of_lt_of_le (rd_lt m₄ .nb _) (by decide))) fun m' l' h => h
    rintro m₅ x ⟨G₅, S₅, hx⟩
    have U₅ : ∀ F, Up m G B m₅ G₅ F 3 := fun F => (U₄ F).step (S₅ F)
    have K₅ := (S₅ 0).grow
    have h6 := h6.fwd K₅ I₄.vals
    have h7 := h7.fwd K₅ I₄.vals
    refine wp_seq (wp_store ?_)
    evloc [a3]
    obtain ⟨U₆, K₆⟩ := up_put U₅ (a := vsp m) (v := x) (Nat.le_refl _) (by omega)
    have hx : Stands _ _ B x _ := Stands.num (hx.grow K₆)
    have h6 := h6.fwd K₆ (U₅ 0).inv.vals
    have h7 := h7.fwd K₆ (U₅ 0).inv.vals
    refine wp_seq (wp_con hk' hT U₆ (i := 3) (c := 1) (by decide) (by decide) a3 (.cons (b := .lit (.nat (rd m₄ .nb (a + i)))) ?_ .nil)
      fun m₇ G₇ y U₇ K₇ _ hy => ?_)
    · show Stands _ _ _ (rd (wr m₅ .st (vsp m) x) .st (vsp m + 0)) _
      rw [rd_put (hx.lt (U₆ 0).inv) (by omega), ite_eq_left (by omega)]; exact hx
    have hy : Stands m₇ G₇ B y (byteTree ((blob m a b)[i]'(by simp [R.blob]; omega))) := by
      have e : (blob m a b)[i]'(by simp [R.blob]; omega) = .ofNat (rd m₄ .nb (a + i)) := by
        have : (blob m₄ a b)[i]'(by simp [R.blob]; omega) = .ofNat (rd m₄ .nb (a + i)) := by simp [R.blob]
        rw [← this]; simp only [eb]
      rw [e, byteTree, show (UInt8.ofNat (rd m₄ .nb (a + i))).toNat = rd m₄ .nb (a + i) from
        Nat.mod_eq_of_lt (rd_lt m₄ .nb _)]
      exact hy
    have h6 := h6.fwd K₇ (U₆ 0).inv.vals
    have h7 := h7.fwd K₇ (U₆ 0).inv.vals
    have I₇ := (U₇ 0).inv
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store ?_)))))
    have p1 : (vsp m + 1) % 2 ^ 64 = vsp m + 1 := by omega
    have p2 : (vsp m + 2) % 2 ^ 64 = vsp m + 2 := by omega
    evloc [a3, p1, p2]
    obtain ⟨U₈, K₈, g⟩ := up_put2 U₇ rfl h3 h6 hy
    obtain ⟨U₉, K₉⟩ := up_put U₈ (a := vsp m + 2) (v := l₄ 7) (by omega) (by omega)
    have h6 := (h6.fwd K₈ I₇.vals).fwd K₉ (U₈ 0).inv.vals
    have h7 := (h7.fwd K₈ I₇.vals).fwd K₉ (U₈ 0).inv.vals
    have g3 : List.Forall₂ (Stands (wr (wr (wr m₇ .st (vsp m) (l₄ 6)) .st (vsp m + 1) y) .st (vsp m + 2) (l₄ 7)) G₇ B) (vec (wr (wr (wr m₇ .st (vsp m) (l₄ 6)) .st (vsp m + 1) y) .st (vsp m + 2) (l₄ 7)) (vsp m) 3)
        [u8, byteTree ((blob m a b)[i]'(by simp [R.blob]; omega)), listTree ((blob m a b).drop (i + 1))] := by
      have l7 := h7.lt (U₉ 0).inv
      cases g with | cons g0 g => cases g with | cons g1 g =>
      refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · show Stands _ _ _ (rd _ .st (vsp m + 0)) _
        rw [rd_put l7 (by omega), ite_eq_right (by omega)]; exact Stands.fwd K₉ (U₈ 0).inv.vals g0
      · show Stands _ _ _ (rd _ .st (vsp m + 1)) _
        rw [rd_put l7 (by omega), ite_eq_right (by omega)]; exact Stands.fwd K₉ (U₈ 0).inv.vals g1
      · show Stands _ _ _ (rd _ .st (vsp m + 2)) _
        rw [rd_put l7 (by omega), ite_eq_left (by omega)]; exact h7
    refine wp_con hk' hT U₉ (i := 5) (c := 3) (by decide) (by decide) a3 g3 fun m' G' r U' K' _ hr => ?_
    refine ⟨G', i, by omega, U', a3, a4, rfl, h6.fwd K' (U₉ 0).inv.vals, ?_⟩
    rw [List.drop_eq_getElem_cons (by simp [R.blob]; omega)]
    exact hr
  · rintro m₄ l₄ ⟨G₄, i, hib, U₄, a3, a4, a5, h6, h7⟩ hc
    have hc : ¬ 0 < l₄ 5 := hc
    obtain rfl : i = 0 := by omega
    have I₄ := (U₄ 0).inv
    refine wp_seq (wp_store (wp_seq (wp_store ?_)))
    have p1 : (vsp m + 1) % 2 ^ 64 = vsp m + 1 := by omega
    evloc [a3, p1]
    obtain ⟨U₅, K₅, g⟩ := up_put2 U₄ rfl h3 h6 h7
    refine wp_seq (wp_con hk hT U₅ (i := 6) (c := 2) (by decide) (by decide) a3 g fun m₆ G₆ r U₆ K₆ law hr => wp_store ?_)
    evloc [a3]
    exact ⟨G₆, fun F => ((U₆ F).end hI).1, law, hr.fwd ((U₆ 0).end hI).2 (U₆ 0).inv.vals⟩

/-! ### The two procedures -/

theorem text_bytes {l : List UInt8} {s : String} (h : String.fromUTF8? ⟨l.toArray⟩ = some s) : s.toUTF8.data.toList = l := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-- A literal of value `v`. -/
theorem fill_text (hT : LitTab B m G) {w : Named B} {v : Nat} {t : Tree} (h : Fill m G w v t) (hk : kind m v = 3) :
    ∃ s : String, t = .lit (.str s) ∧ s.toUTF8.data.toList = blob m (rd m .va v) (rd m .vb v) := by
  cases h with
  | leaf _ _ h3 h4 =>
    rw [hk, hT.str, textTree] at h3
    split at h3
    · next s hs => cases h3; exact ⟨s, rfl, text_bytes hs⟩
    · cases h3; exact absurd rfl (h4 0)
  | _ => omega

theorem fill_bytes (hT : LitTab B m G) {w : Named B} {v : Nat} {t : Tree} (h : Fill m G w v t) (hk : kind m v = 4) :
    t = .lit (.bytes (blob m (rd m .va v) (rd m .vb v))) := by
  cases h with
  | leaf _ _ h3 _ => rw [hk, hT.bytes] at h3; cases h3; rfl
  | _ => omega

/-- Field `i` of value `s` of the structure with name `a`. -/
def LitfieldSpec (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a i s, Inv m G B → Is m s →
  Runs P n .litfield [a, i, s] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G'
    (fun w t => ∃ S e, G'.name a = some S ∧ Fill m' G' w s e ∧ t = .proj S i e) r)

theorem litfield_ok (hX : prog X .litfield = litfieldP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hk : ∀ j < n, ConSpec B (prog X) j .mkcapp False) (hT : ∀ {m G}, Inv m G B → LitTab B m G) :
    LitfieldSpec (B := B) (prog X) n := by
  intro m G a i s hI hs
  unfold Runs; rw [hX]
  have T := hT hI
  have none : ∀ {l}, wp (prog X) (fun _ => True) n (0 ≔ #0) (fun m' l' => ∃ G', (∀ F, Step m G B m' G' F) ∧ (l' 0 ≠ 0 →
      Ok (B := B) m' G' (fun w t => ∃ S e, G'.name a = some S ∧ Fill m' G' w s e ∧ t = .proj S i e) (l' 0))) m l :=
    fun {l} => wp_set ⟨G, fun F => .refl hI F, fun h => absurd rfl h⟩
  have named : ∀ k < 2, a ≠ 0 → a = rd m .gl (70 + k) → LitLaw B ∧ G.name a = some (litName k) := fun k hk h0 ha => by
    obtain ⟨law, -, -, h⟩ := T.names k (by omega) (ha ▸ h0)
    rw [← ha] at h
    exact ⟨law, hI.con _ _ _ _ h⟩
  refine wp_ite (fun ⟨h1, h0⟩ => ?_) fun _ => none
  have h1 : i = 0 := h1
  have h0 : a ≠ 0 := h0
  subst h1
  refine wp_ite (fun ⟨h3, ha⟩ => ?_) fun _ => wp_ite (fun ⟨h4, ha⟩ => ?_) fun _ => none
  · have h3 : kind m s = 3 := h3
    obtain ⟨law, nm⟩ := named 0 (by decide) h0 ha
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ Is m' r ∧ kind m' r = 4 ∧
      rd m' .va r = rd m .va s ∧ rd m' .vb r = rd m .vb s) (fun j hj => ?_) ?_
    · refine wp_mono (hi j hj m G (4 * 2 ^ 28) (rd m .va s) (rd m .vb s) 0 0 hI (by decide) (by decide) (by decide)
        (rd_lt m .va s) (rd_lt m .vb s) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) fun m₂ v K e1 e2 e3 e4 _ _ => ?_) ?_
      · have e1 : kind m₂ v = 4 := e1
        refine .leaf (by omega) (by omega) (t := .lit (.bytes (blob m (rd m .va s) (rd m .vb s)))) ?_ fun _ h => h
        rw [e1, e3, e4]; exact T.bytes _ _
      · rintro m₂ l₂ ⟨G₂, S₂, h4, h5, -, h6, h7, -⟩
        exact ⟨G₂, S₂, h4, h5, h6, h7⟩
    rintro m₂ r ⟨G₂, S₂, hr, k4, ea, eb⟩
    refine ⟨G₂, S₂, fun _ => ⟨hr, ?_⟩⟩
    rintro w _ ⟨S, e, hS, he, rfl⟩ -
    have K := (S₂ 0).grow
    have T₂ := hT (S₂ 0).inv
    obtain rfl : `String = S := Option.some.inj ((K.ghost.name nm).symm.trans hS)
    obtain ⟨u, rfl, hu⟩ := fill_text T₂ he ((K.kind hs).trans h3)
    have f : Fill m₂ G₂ w r (.lit (.bytes (blob m₂ (rd m₂ .va r) (rd m₂ .vb r)))) :=
      .leaf (by rw [k4]; decide) (by rw [k4]; decide) (by rw [k4]; exact T₂.bytes _ _) fun _ h => h
    refine ⟨_, f, ?_⟩
    rw [ea, eb, ← K.va hs, ← K.vb hs, ← hu]
    exact (law.str u).at w.toWorld
  · have h4 : kind m s = 4 := h4
    obtain ⟨law, nm⟩ := named 1 (by decide) h0 ha
    refine wp_mono (data_ok hi hk hT hI) ?_
    rintro m₂ l₂ ⟨G₂, S₂, law, hr⟩
    refine ⟨G₂, S₂, fun _ => hr.red ?_⟩
    rintro w _ ⟨S, e, hS, he, rfl⟩ -
    have K := (S₂ 0).grow
    have T₂ := hT (S₂ 0).inv
    obtain rfl : `ByteArray = S := Option.some.inj ((K.ghost.name nm).symm.trans hS)
    obtain rfl := fill_bytes T₂ he ((K.kind hs).trans h4)
    rw [K.va hs, K.vb hs, T.blob T₂ K]
    exact ⟨_, rfl, (law.data _).at w.toWorld⟩

/-- What the operations on byte arrays use of reduction. -/
def FormOf (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G v sp, Inv m G B → Is m v → sp ≤ 2 ^ 31 →
  Runs P n .whnf [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Ok (B := B) m' G' (Of m' G' v) r

def LitcallSpec (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a l p c sp nm us, Inv m G B → G.con a l = some (nm, us) → l < 2 ^ 32 →
  p + c ≤ vsp m → (∀ j < c, Is m (rd m .st (p + j))) → sp ≤ 2 ^ 31 →
  Runs P n .litcall [a, l, p, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    (r ≠ 0 → Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) r)

theorem Ok.of_fwd {v r : Nat} (hv : Is m v) (K : Grow m G m' G') (W : Vals m G) (h : Ok (B := B) m G (Of m G v) r) :
    Ok (B := B) m' G' (Of m' G' v) r := h.fwd K W fun _ _ hs => Fill.back K W hs hv

theorem fill_small (hI : Inv m G B) {w : Named B} {v : Nat} {t : Tree} (h : Fill m G w v t) (hk : kind m v = 2)
    (h0 : rd m .vb v = 0) : t = .lit (.nat (rd m .va v)) := by
  cases h with
  | leaf _ _ h3 _ => rw [hk] at h3; cases hI.nums _ _ _ h3 with
    | own _ h4 => rw [h4, num, ite_eq_left h0]
    | made h4 => omega
  | _ => omega

/-- A number below 2^32 made at the end. -/
theorem wp_small (hi : ∀ j < n, InternSpec B (prog X) j) (hI : Inv m G B) {l : Loc} {e : Exp} {k : Nat} (he : e.eval m l = k)
    (hk : k < 2 ^ 32) {Q : Mem → Loc → Prop} (hQ : ∀ m' G' r, (∀ F, Step m G B m' G' F) → IsNum m' G' r k → Q m' (set l 0 r)) :
    wp (prog X) (fun _ => True) n (.call 0 .intern [#litH, e, #0, #0, #0]) Q m l := by
  refine call_of (R := fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ IsNum m' G' r k) (fun j hj => ?_)
    fun m' r ⟨G', S, h⟩ => hQ m' G' r S h
  evloc [he]
  refine wp_mono (mksmall (hi j hj) hI hk) fun m' l' h => h

theorem litcall_ok (hX : prog X .litcall = litcallP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hw : ∀ j < n, FormOf (B := B) (prog X) j) (hT : ∀ {m G}, Inv m G B → LitTab B m G) :
    LitcallSpec (B := B) (prog X) n := by
  intro m G a lv p c sp nm us hI hc hl hp hcell hsp
  unfold Runs; rw [hX]
  have none : ∀ {l m' G'}, Step m G B m' G' sp → wp (prog X) (fun _ => True) n (0 ≔ #0) (fun m' l' => ∃ G', Step m G B m' G' sp ∧
      (l' 0 ≠ 0 → Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) (l' 0))) m' l :=
    fun {l m' G'} S => wp_set ⟨G', S, fun h => absurd rfl h⟩
  have S₀ := Step.refl hI sp
  have hv := hI.vsp
  have whnf1 : ∀ {m₁ G₁ l x e j}, Step m G B m₁ G₁ sp → j < c → e.eval m₁ l = rd m .st (p + j) → l 4 = sp →
      ∀ Q : Mem → Loc → Prop, (∀ m₂ G₂ r, Step m₁ G₁ B m₂ G₂ sp → Ok (B := B) m₂ G₂ (Of m₂ G₂ (rd m .st (p + j))) r → Q m₂ (set l x r)) →
      wp (prog X) (fun _ => True) n (.call x .whnf [e, &4]) Q m₁ l := fun {m₁ G₁ l x e j} S hj he h4 Q hQ => by
    refine call_of (R := fun m₂ r => ∃ G₂, Step m₁ G₁ B m₂ G₂ sp ∧ Ok (B := B) m₂ G₂ (Of m₂ G₂ (rd m .st (p + j))) r) (fun k hk => ?_)
      fun m₂ r ⟨G₂, S₂, o⟩ => hQ m₂ G₂ r S₂ o
    evloc [he, h4]
    exact hw k hk m₁ G₁ _ sp S.inv (S.grow.is (hcell j hj)) hsp
  have named : ∀ k, k < 9 → litLevel k = false → lv = 0 → a ≠ 0 → a = rd m .gl (70 + k) → LitLaw B ∧ nm = litName k ∧ us = [] :=
    fun k hk hb h1 h0 ha => by
      obtain ⟨law, -, -, h⟩ := (hT hI).names k hk (ha ▸ h0)
      rw [hb, ← ha, ← h1] at h
      cases hc.symm.trans h
      exact ⟨law, rfl, rfl⟩
  refine wp_ite (fun ⟨h1, h0⟩ => ?_) fun _ => none S₀
  have h1 : lv = 0 := h1
  have h0 : a ≠ 0 := h0
  refine wp_ite (fun ⟨h3, ha⟩ => ?_) fun _ => wp_ite (fun ⟨h3, ha⟩ => ?_) fun _ => none S₀
  · obtain rfl : c = 1 := h3
    obtain ⟨law, rfl, rfl⟩ := named 7 (by decide) rfl h1 h0 ha
    refine wp_seq (whnf1 (j := 0) S₀ (by decide) rfl rfl _ fun m₁ G₁ x S₁ o₁ => wp_ite (fun k4 => ?_) fun _ => none S₁)
    have k4 : kind m₁ x = 4 := k4
    refine wp_small (k := rd m₁ .vb x) hi S₁.inv rfl (rd_lt m₁ .vb _) fun m₂ G₂ r S₂ hr => ⟨G₂, S₁.trans (S₂ sp) (Nat.le_refl _), fun _ => ⟨hr.is, ?_⟩⟩
    have hr : IsNum m₂ G₂ r (rd m₁ .vb x) := hr
    have T₂ := hT (S₂ sp).inv
    have K₂ := (S₂ sp).grow
    have o₂ := o₁.of_fwd (S₁.grow.is (hcell 0 (by decide))) K₂ S₁.inv.vals
    rintro w _ ⟨_, _, rfl, h5, rfl⟩ hg
    rcases h5 with _ | ⟨h5, _ | _⟩
    obtain ⟨u, h7, h8⟩ := o₂.2 w _ (h5.2.resolve_left (Nat.pos_iff_ne_zero.mp (hcell 0 (by decide)).1)) (World.Good.app hg).2
    obtain rfl := fill_bytes T₂ h7 ((K₂.kind o₁.1).trans k4)
    refine ⟨_, hr.fill, (World.Red.app (World.Red.refl _) h8).trans ?_⟩
    have := (law.size (blob m₂ (rd m₂ .va x) (rd m₂ .vb x))).at w.toWorld
    have e : (blob m₂ (rd m₂ .va x) (rd m₂ .vb x)).length = rd m₁ .vb x := by simp [blob, K₂.vb o₁.1]
    rwa [e] at this
  · obtain rfl : c = 2 := h3
    obtain ⟨law, rfl, rfl⟩ := named 8 (by decide) rfl h1 h0 ha
    refine wp_seq (whnf1 (j := 0) S₀ (by decide) rfl rfl _ fun m₁ G₁ x S₁ o₁ => ?_)
    refine wp_seq (whnf1 (j := 1) S₁ (by decide) ?_ rfl _ fun m₂ G₂ y S₂ o₂ => ?_)
    · evloc
      rw [Nat.mod_eq_of_lt (by omega)]; exact S₁.st _ (by omega)
    have S := S₁.trans S₂ (Nat.le_refl _)
    have hx := S₂.grow.is o₁.1
    refine wp_ite (fun ⟨k4, k2, hb⟩ => ?_) fun _ => none S
    have k4 : kind m₂ x = 4 := k4
    have k2 : kind m₂ y = 2 := k2
    have hb : rd m₂ .vb y = 0 := hb
    have o₁ := o₁.of_fwd (S₁.grow.is (hcell 0 (by decide))) S₂.grow S₁.inv.vals
    refine wp_seq (wp_mono (Q' := fun m₃ l₃ => m₃ = m₂ ∧
      l₃ 7 = ((blob m₂ (rd m₂ .va x) (rd m₂ .vb x)).getD (rd m₂ .va y) 0).toNat) ?_ ?_)
    · refine wp_ite (fun h => wp_set ⟨rfl, ?_⟩) fun h => wp_set ⟨rfl, ?_⟩
      · have h : rd m₂ .va y < rd m₂ .vb x := h
        have e1 := rd_lt m₂ .va x
        have e2 := rd_lt m₂ .va y
        rw [List.getD_eq_getElem?_getD, blob, List.getElem?_map, List.getElem?_range h]
        show rd m₂ .nb ((rd m₂ .va x + rd m₂ .va y) % 2 ^ 64) = _
        rw [Nat.mod_eq_of_lt (by simp only [Col.size] at e1 e2; omega)]
        exact (Nat.mod_eq_of_lt (rd_lt m₂ .nb _)).symm
      · have h : ¬ rd m₂ .va y < rd m₂ .vb x := h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [blob]; omega)]; rfl
    rintro m₃ l₃ ⟨rfl, e7⟩
    refine wp_small (l := l₃) (e := &7) hi S₂.inv e7 (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) fun m₄ G₄ r S₄ hr =>
      ⟨G₄, S.trans (S₄ sp) (Nat.le_refl _), fun _ => ⟨hr.is, ?_⟩⟩
    have K₄ := (S₄ sp).grow
    have T₂ := hT S₂.inv
    rintro w _ ⟨_, _, rfl, h5, rfl⟩ hg
    rcases h5 with _ | ⟨h5, _ | ⟨h6, _ | _⟩⟩
    have back : ∀ j < 2, ∀ {t}, Arg m₄ G₄ w (rd m .st (p + j)) t → Fill m₃ G₂ w (rd m .st (p + j)) t := fun j hj t h =>
      (h.2.resolve_left (Nat.pos_iff_ne_zero.mp (hcell j hj).1)).back K₄ S₂.inv.vals (S.grow.is (hcell j hj))
    obtain ⟨u, a1, a2⟩ := o₁.2 w _ (back 0 (by decide) h5) (World.Good.app (World.Good.app hg).1).2
    obtain ⟨u', b1, b2⟩ := o₂.2 w _ (back 1 (by decide) h6) (World.Good.app hg).2
    obtain rfl := fill_bytes T₂ a1 k4
    obtain rfl := fill_small S₂.inv b1 k2 hb
    exact ⟨_, hr.fill, (World.Red.app (World.Red.app (World.Red.refl _) a2) b2).trans ((law.get _ _).at w.toWorld)⟩

end Soulgem.R
