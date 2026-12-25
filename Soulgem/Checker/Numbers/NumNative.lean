module

public import Soulgem.Checker.Numbers.Conlit

/-! What the checker takes from the file's definitions of the native operations, and the two procedures that
use it: an operation on two numbers, and a number as a constructor. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {X : Fn → Stmt} {n : Nat} {m m' m₁ : Mem} {G G' G₁ : Ghost}

/-- Operations 0 to 11 as in `natfn`, 12 equality, from 13 on the order. -/
def natres (o x y : Nat) : Tree :=
  if o < 12 then .lit (.nat (natfn o x y))
  else .const (if x = y ∨ o ≠ 12 ∧ x < y then `Bool.true else `Bool.false) []

/-- Constant `c` computes operation `o`. -/
def Computes (B : Blocks Φ) (c : Name) (o : Nat) : Prop := ∀ (w : World B) x y,
  w.Red (.app (.app (.const c []) (.lit (.nat x))) (.lit (.nat y))) (natres o x y)

/-- The constants whose name ids are in counters 60 to 63. -/
def fixedNames : List Name := [`Nat.zero, `Nat.succ, `Bool.false, `Bool.true]

/-- Column `na` has the operation of a name plus one; the loader fills it once the definition has been found
to compute it; 15 and 16 are the operations of `litcall`. A counter or a cell that is 0 claims nothing. -/
structure Native (B : Blocks Φ) (m : Mem) (G : Ghost) : Prop where
  op : ∀ a c o, G.name a = some c → rd m .na a = o + 1 → o < 14 → Computes B c o
  names : ∀ i (h : i < 4), rd m .gl (60 + i) ≠ 0 →
    rd m .gl (60 + i) < 2 ^ 32 ∧ G.con (rd m .gl (60 + i)) 0 = some (fixedNames[i], [])

/-- One owner's table. -/
@[reducible] def natives (B : Blocks Φ) : Tabs B where
  holds m G := Native B m G
  keep _ _ _ _ s q _ h := by
    refine ⟨fun a c o hc ha hl => h.op a c o (s.1 ▸ hc) (by rwa [q.1 .na (by decide)] at ha) hl, fun i hi hn => ?_⟩
    rw [q.2.1 _ (by omega) (by omega)] at hn ⊢
    rw [s.2.1]; exact h.names i hi hn
  drop _ _ D h := by
    have e : ∀ a, rd _ .na a = rd _ .na a := D.same .na (by decide) (by decide)
    refine ⟨fun a c o hc ha hl => h.op a c o (by rw [D.ghost] at hc; exact hc) (e a ▸ ha) hl, fun i hi hn => ?_⟩
    rw [D.gl _ (by omega) (by omega) (by omega)] at hn ⊢
    rw [D.ghost]; exact h.names i hi hn

variable [Tabs B]

/-- 0 name, 1 2 values in normal form; 3 operation, 4 answer, 5 name of the result. -/
def natcallP : Stmt :=
  3 ≔ L .na &0 ;;
  .ite ((.not (&3 ≐ #0) ⋏ &3 ≺ #15) ⋏ (isNumC 1 ⋏ isNumC 2)) (3 ≔ &3 ⊟ #1 ;;
    .ite (&3 ≺ #12) (.call 0 .natop [&1, &2, &3]) (
    .call 4 .ncmp [&1, &2] ;; .ite (&4 ≐ #0 ⋎ (.not (&3 ≐ #12) ⋏ &4 ≐ #1)) (5 ≔ C 63) (5 ≔ C 62) ;;
    .ite (&5 ≐ #0) (0 ≔ #0) (.call 0 .mkcapp [&5, #0, #0, #0]))) (0 ≔ #0)

/-- 0 value; 1 name, 2 number of arguments, 3 the argument. A number is `Nat.zero` or `Nat.succ` of a number. -/
def natconP : Stmt :=
  .ite (isNumC 0) (
    .ite (L .vb &0 ≐ #0 ⋏ L .va &0 ≐ #0) (1 ≔ C 60 ;; 2 ≔ #0 ;; 3 ≔ #0)
      (lit 3 1 ;; .call 3 .natop [&0, &3, #1] ;; .call 4 .ncmp [&3, &0] ;; need (&4 ≐ #1) ;; 1 ≔ C 61 ;; 2 ≔ #1) ;;
    .ite (&1 ≐ #0) (0 ≔ #0) (
      when (L .pr (L .ci &1) ≐ #0) (.call 4 .marks [&1]) ;;
      need (.not (L .pr (L .ci &1) ≐ #0) ⋏ .low 1 (L .pr (L .ci &1)) ≐ #0) ;;
      5 ≔ C 3 ;; .store .st &5 &3 ;;
      .call 0 .intern [#(8 * 2 ^ 28) ⊞ .shl 16 &2, &1, #0, &5, &2])) (0 ≔ #0)

omit [Tabs B] in
theorem IsNum.tree {w : Named B} {v x : Nat} {t : Tree} (h : IsNum m G v x) (ht : Fill m G w v t) : t = .lit (.nat x) := by
  have k := h.kind
  cases ht with
  | leaf _ _ h4 => rw [k] at h4; exact Option.some.inj (h4.symm.trans h.leaf)
  | _ => omega

/-- Applications of name `a` to fillings of two values. -/
def NumTwo (m : Mem) (G : Ghost) (c : Name) (v₁ v₂ : Nat) (w : Named B) (s : Tree) : Prop :=
  ∃ t₁ t₂, Fill m G w v₁ t₁ ∧ Fill m G w v₂ t₂ ∧ s = .app (.app (.const c []) t₁) t₂

theorem wp_set_to {P : Fn → Stmt} {I : Mem → Prop} {n : Nat} {Q : Mem → Loc → Prop} {m : Mem} {l : Loc} {x v : Nat}
    {e : Exp} (he : e.eval m l = v) (h : Q m (set l x v)) : wp P I n (.set x e) Q m l :=
  wp_set (he ▸ h)

theorem natcall_ok (h : NatFns X) (hX : X .natcall = natcallP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hk : ∀ j < n, ConSpec B (prog X) j .mkcapp False) (hT : ∀ {m G}, Inv m G B → Native B m G)
    {a c us v₁ v₂} (hI : Inv m G B) (hc : G.con a 0 = some (c, us)) :
    Runs (prog X) n .natcall [a, v₁, v₂] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
      (r = 0 ∨ r ≠ 0 ∧ Ok (B := B) m' G' (NumTwo m' G' c v₁ v₂) r) := by
  show wp (prog X) _ n (X .natcall) _ _ _
  rw [hX]
  have S₀ : ∀ F, Step m G B m G F := fun F => .refl hI F
  refine wp_seq (wp_set (wp_ite (fun ⟨⟨h0, h14⟩, h1, h2⟩ => ?_) fun _ => wp_set ⟨G, S₀, .inl rfl⟩))
  obtain ⟨x, hx⟩ := isNumC.num hI h1
  obtain ⟨y, hy⟩ := isNumC.num hI h2
  have hx : IsNum m G v₁ x := hx
  have hy : IsNum m G v₂ y := hy
  have h0 : rd m .na a ≠ 0 := h0
  have ho : rd m .na a < 2 ^ 32 := rd_lt m .na a
  obtain ⟨o, eo⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h14 : rd m .na a < 15 := h14
  have law := (hT hI).op a c o (hI.con _ _ _ _ hc) eo (by omega)
  have e3 : (rd m .na a + 2 ^ 64 - 1) % 2 ^ 64 = o := by omega
  have fin : ∀ {m' G' r}, Grow m G m' G' → Is m' r → (∀ w : Named B, Fill m' G' w r (natres o x y)) →
      Ok (B := B) m' G' (NumTwo m' G' c v₁ v₂) r := fun K hr hf => ⟨hr, fun w s ⟨t₁, t₂, f₁, f₂, e⟩ _ => by
    rw [e, (hx.grow K).tree f₁, (hy.grow K).tree f₂]; exact ⟨_, hf w, law w.toWorld x y⟩⟩
  refine wp_seq (wp_set_to (v := o) (by evloc; exact e3)
    (wp_ite (fun h12 => ?_) fun h12 => ?_)) <;> evloc at h12
  · refine wp_nat S₀ (fun j hj => natop_ok h fun k hk => hi k (by omega)) (p := 1) (q := 2) (o := o) hx hy rfl
      fun m₂ G₂ v S₂ K hv => ⟨G₂, S₂, .inr ⟨Nat.pos_iff_ne_zero.mp hv.is.1, fin K hv.is fun w => ?_⟩⟩
    rw [natres, ite_eq_left h12]; exact hv.fill
  · refine wp_seq (call_of (R := fun m₂ r => ∃ G₂, (∀ F, Step m G B m₂ G₂ F) ∧ Cmp r x y)
      (fun j hj => ncmp_ok h.ncmp h.toLongFns (fun k hk => hi k (by omega)) _ _ _ _ _ _ hI hx hy) fun m₂ r ⟨G₂, S₂, hr⟩ => ?_)
    have K₂ := (S₂ 0).grow
    let b := x = y ∨ o ≠ 12 ∧ x < y
    have N := hT (S₂ 0).inv
    refine wp_seq (wp_mono (Q' := fun m₃ l₃ => m₃ = m₂ ∧ (l₃ 5 ≠ 0 → l₃ 5 < 2 ^ 32 ∧
      G₂.con (l₃ 5) 0 = some (if x = y ∨ o ≠ 12 ∧ x < y then `Bool.true else `Bool.false, []))) ?_ ?_)
    · refine wp_ite (fun hb => wp_set ⟨rfl, fun h5 => ?_⟩) fun hb => wp_set ⟨rfl, fun h5 => ?_⟩ <;>
        evloc at hb h5 ⊢
      · rw [ite_eq_left (by rcases hr with h | h | h <;> omega)]; exact N.names 3 (by decide) h5
      · rw [ite_eq_right (by rcases hr with h | h | h <;> omega)]; exact N.names 2 (by decide) h5
    · rintro m₃ l₃ ⟨rfl, h5⟩
      refine wp_ite (fun _ => wp_set ⟨G₂, S₂, .inl rfl⟩) fun h0 => ?_
      have h0 : l₃ 5 ≠ 0 := h0
      obtain ⟨hl, h5⟩ := h5 h0
      refine call_of (fun j hj => hk j hj m₃ G₂ (l₃ 5) 0 0 0 _ [] (S₂ 0).inv h5 hl (by decide) (by decide)
        (.inl (Nat.zero_le _)) fun j hj => absurd hj (Nat.not_lt_zero j)) fun m₄ r ⟨G₄, S₄, h4⟩ => ?_
      replace S₄ := fun F => (S₄ F).step (.inl rfl)
      rcases h4 with ⟨-, h4, -⟩ | ⟨h4, h6⟩
      · exact h4.elim
      refine ⟨G₄, fun F => (S₂ F).trans (S₄ F) (Nat.le_refl _), .inr ⟨h4, h6.1, fun w s ⟨t₁, t₂, f₁, f₂, e⟩ hg => ?_⟩⟩
      have K := K₂.trans (S₄ 0).grow
      have red := law w.toWorld x y
      rw [e, (hx.grow K).tree f₁, (hy.grow K).tree f₂] at hg ⊢
      rw [natres, ite_eq_right h12] at red
      obtain ⟨u, h7, h8⟩ := h6.2 w _ ⟨_, [], rfl, .nil, rfl⟩ (red.good hg)
      exact ⟨u, h7, red.trans h8⟩

omit [Tabs B] in
theorem red_lit_zero (hB : B.Lawful) : Red B (.lit (.nat 0)) (.const `Nat.zero []) :=
  ⟨⟨by simp [Tree.atoms], fun w h => by rw [nat_consts] at h; exact h⟩,
    fun w _ a' _ ha hty => ⟨a', (tr_nat hB w 0).symm.trans ha, hty⟩⟩

omit [Tabs B] in
theorem tr_succ (hB : B.Lawful) (w : World B) (k : Nat) :
    w.tr (.lit (.nat (k + 1))) = w.tr (.app (.const `Nat.succ []) (.lit (.nat k))) := by
  have e1 := tr_nat hB w (k + 1)
  have e2 := tr_nat hB w k
  simp only [World.tr, natTree] at e1 e2 ⊢
  simp only [go] at e1 e2 ⊢
  rw [e1, e2]

omit [Tabs B] in
theorem red_lit_succ (hB : B.Lawful) (k : Nat) :
    Red B (.lit (.nat (k + 1))) (.app (.const `Nat.succ []) (.lit (.nat k))) := by
  have e : (Tree.app (.const `Nat.succ []) (.lit (.nat k))).consts Φ = (natTree (k + 1)).consts Φ := by
    show _ ∪ (Tree.lit (.nat k)).consts Φ = _
    rw [nat_consts]; rfl
  exact ⟨⟨by simp [Tree.atoms], fun w h => by rw [nat_consts, ← e] at h; exact h⟩,
    fun w _ a' _ ha hty => ⟨a', (tr_succ hB w k).symm.trans ha, hty⟩⟩

theorem num_st_step (hI : Inv m G B) (v : Nat) : ∀ F, Step m G B (wr m .st (vsp m) v) G F := by
  have e : ∀ c, c ≠ .st → ∀ i, rd (wr m .st (vsp m) v) c i = rd m c i := fun c h i => rd_wr_col h _ _ _ _
  obtain ⟨h1, h2⟩ := hI.quiet (m' := wr m .st (vsp m) v) (fun c _ h _ => e c h) (fun i _ _ => e _ (by decide) i)
    (by rw [show vsp (wr m .st (vsp m) v) = vsp m from e _ (by decide) 3]; exact hI.vsp)
  refine fun F => ⟨h1, h2, fun i _ => e _ (by decide) i, fun i hi => rd_wr_ne _ _ _ ?_, e _ (by decide) 3, e _ (by decide) 4⟩
  have := hI.vsp; omega

theorem natcon_ok (hB : B.Lawful) (h : NatFns X) (hX : X .natcon = natconP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hk : ∀ j < n, MarksSpec B (prog X) j) (hT : ∀ {m G}, Inv m G B → Native B m G) {v : Nat} (hI : Inv m G B) :
    Runs (prog X) n .natcon [v] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
      (r = 0 ∨ r ≠ 0 ∧ Ok (B := B) m' G' (fun w t => Fill m' G' w v t) r) := by
  show wp (prog X) _ n (X .natcon) _ _ _
  rw [hX]
  have S₀ : ∀ F, Step m G B m G F := fun F => .refl hI F
  refine wp_ite (fun h0 => ?_) fun _ => wp_set ⟨G, S₀, .inl rfl⟩
  obtain ⟨x, hx⟩ := isNumC.num hI h0
  have hx : IsNum m G v x := hx
  refine wp_seq (wp_mono (Q' := fun m₁ l₁ => ∃ G₁, (∀ F, Step m G B m₁ G₁ F) ∧ (l₁ 1 ≠ 0 → l₁ 1 < 2 ^ 32 ∧
    (l₁ 2 = 0 ∧ x = 0 ∧ G₁.con (l₁ 1) 0 = some (`Nat.zero, []) ∨
      l₁ 2 = 1 ∧ G₁.con (l₁ 1) 0 = some (`Nat.succ, []) ∧ ∃ k, x = k + 1 ∧ IsNum m₁ G₁ (l₁ 3) k))) ?_ ?_)
  · refine wp_ite (fun ⟨z1, z2⟩ => wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨G, S₀, fun h1 => ?_⟩))))) fun _ => ?_
    · have N := (hT hI).names 0 (by decide) h1
      refine ⟨N.1, .inl ⟨rfl, ?_, N.2⟩⟩
      rw [hx.small hI z1]; exact z2
    · refine wp_seq (wp_const S₀ hi (by decide) fun m₁ G₁ o S₁ K₁ ho => ?_)
      refine wp_seq (wp_nat S₁ (fun j hj => natop_ok h fun k hk => hi k (by omega)) (p := 0) (q := 3) (o := 1)
        (by loc; exact hx.grow K₁) (by loc; exact ho) rfl fun m₂ G₂ u S₂ K₂ hu => ?_)
      have hu : IsNum m₂ G₂ u (x - 1) := hu
      refine wp_seq (call_of (R := fun m₃ r => ∃ G₃, (∀ F, Step m₂ G₂ B m₃ G₃ F) ∧ Cmp r (x - 1) x)
        (fun j hj => ncmp_ok h.ncmp h.toLongFns (fun k hk => hi k (by omega)) _ _ _ _ _ _ (S₂ 0).inv (by loc; exact hu) (by loc; exact (hx.grow K₁).grow K₂))
        fun m₃ r ⟨G₃, S₃, hr⟩ => wp_seq (wp_need fun h4 => wp_seq (wp_set (wp_set ?_))))
      have h4 : r = 1 := h4
      have S : ∀ F, Step m G B m₃ G₃ F := fun F => (S₂ F).trans (S₃ F) (Nat.le_refl _)
      refine ⟨G₃, S, fun h1 => ?_⟩
      have N := (hT (S 0).inv).names 1 (by decide) h1
      exact ⟨N.1, .inr ⟨rfl, N.2, x - 1, by rcases hr with h | h | h <;> omega, by loc; exact hu.grow (S₃ 0).grow⟩⟩
  rintro m₁ l₁ ⟨G₁, S₁, h1⟩
  refine wp_ite (fun _ => wp_set ⟨G₁, S₁, .inl rfl⟩) fun h0 => ?_
  obtain ⟨hl, h1⟩ := h1 h0
  obtain ⟨nm, hc⟩ : ∃ nm, G₁.con (l₁ 1) 0 = some (nm, []) := by rcases h1 with h | h; exacts [⟨_, h.2.2⟩, ⟨_, h.2.1⟩]
  have h2 : l₁ 2 ≤ 1 := by rcases h1 with h | h <;> omega
  refine wp_seq (wp_mono (Q' := fun m₂ l₂ => ∃ G₂, (∀ F, Step m₁ G₁ B m₂ G₂ F) ∧ l₂ 1 = l₁ 1 ∧ l₂ 2 = l₁ 2 ∧ l₂ 3 = l₁ 3) ?_ ?_)
  · refine wp_when (fun _ => call_of (fun j hj => hk j hj m₁ G₁ _ (S₁ 0).inv ?_) fun m₂ r ⟨G₂, S₂, _⟩ => ⟨G₂, S₂, rfl, rfl, rfl⟩)
      fun _ => ⟨G₁, fun F => .refl (S₁ 0).inv F, rfl, rfl, rfl⟩
    show (G₁.name (l₁ 1)).isSome
    rw [(S₁ 0).inv.con _ _ _ _ hc]; rfl
  rintro m₂ l₂ ⟨G₂, S₂, e1, e2, e3⟩
  refine wp_seq (wp_need fun ⟨p0, p1⟩ => wp_seq (wp_set (wp_seq (wp_store ?_))))
  have p0 : rd m₂ .pr (rd m₂ .ci (l₂ 1)) ≠ 0 := p0
  have p1 : rd m₂ .pr (rd m₂ .ci (l₂ 1)) % 2 ^ 1 = 0 := p1
  rw [e1] at p0 p1
  have S₃ := num_st_step (S₂ 0).inv (l₂ 3)
  have S : ∀ F, Step m G B (wr m₂ .st (vsp m₂) (l₂ 3)) G₂ F := fun F =>
    ((S₁ F).trans (S₂ F) (Nat.le_refl _)).trans (S₃ F) (Nat.le_refl _)
  have hv := (S₂ 0).inv.vsp
  have K := (S₂ 0).grow.trans (S₃ 0).grow
  show wp (prog X) _ n (.call 0 .intern _) _ (wr m₂ .st (vsp m₂) (l₂ 3)) _
  generalize hm : wr m₂ .st (vsp m₂) (l₂ 3) = m₃ at *
  have st : rd m₃ .st (vsp m₂) = l₁ 3 % 2 ^ 32 := by rw [← hm, rd_wr_same, e3]; rfl
  have hc₃ := K.ghost.con hc
  have pr : rd m₃ .pr (rd m₃ .ci (l₁ 1)) = rd m₂ .pr (rd m₂ .ci (l₁ 1)) := by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide)]
  have arg : l₁ 2 = 1 → ∃ k, x = k + 1 ∧ nm = `Nat.succ ∧ IsNum m₃ G₂ (rd m₃ .st (vsp m₂)) k := fun h => by
    rcases h1 with h1 | ⟨-, h3, k, e, hk'⟩
    · omega
    · rw [hc] at h3; cases h3
      refine ⟨k, e, rfl, ?_⟩
      have := (S₁ 0).inv.is_lt hk'.is
      rw [st, Nat.mod_eq_of_lt (by omega)]; exact hk'.grow K
  have hd : (8 * 2 ^ 28 + l₁ 2 * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 = 8 * 2 ^ 28 + l₁ 2 * 2 ^ 16 := by omega
  refine call_of (R := fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ (r = 0 ∨ r ≠ 0 ∧ Ok (B := B) m' G' (fun w t => Fill m' G' w v t) r))
    (fun j hj => ?_) fun m' r h => h
  evloc [e1, e2, hd]
  refine wp_mono (hi j hj m₃ G₂ _ (l₁ 1) 0 (vsp m₂) (l₁ 2) (S 0).inv (by omega) (by omega) (by omega) hl (by decide) hv
    (fun j hj => ?_) fun m' u K' b1 b2 b3 b4 _ _ => ?_) ?_
  · obtain rfl : j = 0 := by omega
    obtain ⟨k, -, -, hk'⟩ := arg (by omega)
    exact hk'.is
  · refine .capp (by omega) (by rw [b3, b4]; exact hc₃) ?_ fun j hj hj' => ?_
    · rw [b3, K'.fixed .ci (by simp), K'.marks (by rwa [pr]), pr]; exact p0
    · obtain rfl : j = 0 := by omega
      have h3 := hj'.2
      rw [b3, K'.fixed .ci (by simp), K'.marks (by rwa [pr]), pr, Nat.testBit_zero] at h3
      simp only [decide_eq_true_eq] at h3; omega
  · rintro m₄ l₄ ⟨G₄, S₄, b1, b2, b3, b4, b5, b6, -⟩
    have K₄ := (S₄ 0).grow
    have T : ∀ F, Step m G B m₄ G₄ F := fun F => (S F).trans (S₄ F) (Nat.le_refl _)
    have con₄ : G₄.con (rd m₄ .va (l₄ 0)) (rd m₄ .vb (l₄ 0)) = some (nm, []) := by rw [b4, b5]; exact K₄.ghost.con hc₃
    refine ⟨G₄, T, .inr ⟨Nat.pos_iff_ne_zero.mp b1.1, b1, fun w s hs _ => ?_⟩⟩
    rw [(hx.grow (T 0).grow).tree hs]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2
    · obtain ⟨rfl, h3⟩ : x = 0 ∧ nm = `Nat.zero := by
        rcases h1 with ⟨-, h, h'⟩ | ⟨h, -⟩
        · rw [hc] at h'; cases h'; exact ⟨h, rfl⟩
        · omega
      exact ⟨_, .capp [] (by omega) con₄ (by rw [b3, h2]; rfl) (fun j hj => absurd hj (Nat.not_lt_zero j)),
        h3 ▸ (red_lit_zero hB).at w.toWorld⟩
    · obtain ⟨k, rfl, h3, hk'⟩ := arg h2
      refine ⟨_, .capp [.lit (.nat k)] (by omega) con₄ (by rw [b3, h2]; rfl) (fun j hj => ?_),
        h3 ▸ (red_lit_succ hB k).at w.toWorld⟩
      obtain rfl : j = 0 := by simpa using hj
      rw [b6 0 (by omega)]; exact (hk'.grow K₄).fill

end Soulgem.R
