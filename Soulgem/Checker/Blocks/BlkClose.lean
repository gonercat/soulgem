module

public import Soulgem.Checker.Blocks.BlkGroup

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat}

theorem formAt_const {T : Nat → Option Tree} {r f : Nat} (h : b (f + 4) = 0) : formAt T b r f = (List.range (b f)).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) .const := by
  unfold formAt; simp only [h]

theorem pi_node (N : Naming) [CmpHost N B] (hI : Inv m G B) {t : Nat} {x : Tree} (hx : G.term t = some x) (h : rd m .nd t / 2 ^ 62 = 2) :
    ∃ A c, x = .pi A c ∧ G.term (rd m .nd t / 2 ^ 31 % 2 ^ 31) = some A ∧ G.term (rd m .nd t % 2 ^ 31) = some c := by
  obtain ⟨A, c, rfl⟩ : ∃ f a, x = .pi f a := by
    cases (hI.terms _ _ hx).node <;> first | exact ⟨_, _, rfl⟩ | omega
  have h1 : G.term (fnOf (rd m .nd t)) = some A := CmpHost.dom N hI.tabs (.inr hx)
  have h2 : G.term (argOf (rd m .nd t)) = some c := by cases (hI.terms _ _ hx).node; assumption
  exact ⟨A, c, rfl, h1, h2⟩

theorem closerAt_low {T : Nat → Option Tree} {q r k i : Nat} (h : b (r + (k - 1 - i)) < 2 ^ 17) :
    closerAt T b q r k i = .bvar (i + (b (q + 1) + b (q + 3)) - k) := by
  unfold closerAt
  generalize b (r + (k - 1 - i)) = c at *
  match c with
  | 0 => rfl
  | 1 => rfl
  | c + 2 => simp only [classOf]; rw [show (c + 2) / 2 ^ 16 - 1 = 0 by omega]

theorem closerAt_type {T : Nat → Option Tree} {q r k i : Nat} (h : 2 ^ 17 ≤ b (r + (k - 1 - i))) :
    closerAt T b q r k i = tmAt T (b (b (b (q + 7) + 16 * (b (r + (k - 1 - i)) / 2 ^ 16 - 2) + 6) + b (r + (k - 1 - i)) % 2 ^ 16)) := by
  unfold closerAt
  generalize b (r + (k - 1 - i)) = c at *
  match c with
  | c + 2 => simp only [classOf]; rw [show (c + 2) / 2 ^ 16 - 1 = ((c + 2) / 2 ^ 16 - 2) + 1 by omega]

theorem wp_close (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {K k r q J e : Nat} (h0 : l 0 = K) (h2 : l 2 = k) (h3 : l 3 = r) (h4 : l 4 = q) (h5 : l 5 = J) (h6 : l 6 = b (q + 1) + b (q + 3)) (h7 : l 7 = e)
    (he : k = b (q + 1) + b (q + 3) + e) (hz : 0 < b (q + 1) + b (q + 3)) (hk : k < 2 ^ 32) (hK : K < 2 ^ 32) (hr : r < 2 ^ 32) (hq : q < 2 ^ 32) (hJ : J < 2 ^ 40)
    {Q : Mem → Loc → Prop} (hQ : ∀ l', (∀ y < 8, l' y = l y) → (∀ i < b (K + 1),
      Spelt (((tmAt G.term (b (b (K + 2) + i))).put (closerAt G.term b q r k) 0).instL ps us) ((tmAt G.term (b (b (J + 2) + i))).instL ps us)) → Q m l') :
    wp P (fun _ => True) n closeP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have ad : ∀ x i, x < 2 ^ 41 → i < 16 → (x + i) % 2 ^ 64 = x + i := fun x i _ _ => by omega
  refine wp_seq (wp_upto (k := b (q + 1) + b (q + 3)) (fun j l' => (∀ y < 8, l' y = l y) ∧ ∀ j' < j, b (r + j') < 2 ^ 17)
    ⟨fun y hy => by simp [set, show y ≠ 8 by omega], by simp⟩ (by omega) ?_ ?_ ?_)
  · rintro j l' ⟨V, _⟩ _; simp [Exp.eval, V, h6]
  · rintro k' _ j hj l' ⟨V, h⟩ i₁
    refine wp_need fun h' => ⟨rfl, i₁, fun y hy => by rw [← V y hy]; simp [set, show y ≠ 8 by omega], fun j' hj' => ?_⟩
    simp only [Cnd.holds, Exp.eval, V 3 (by decide), h3, i₁, hb, show (r + j) % 2 ^ 64 = r + j by omega] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h'' | rfl
    · exact h j' h''
    · exact h'
  rintro l₁ ⟨V₁, low⟩ -
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hf => wp_seq (wp_set (wp_seq ?_)))))))
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨E, hE⟩ : ∃ E, E = b (K + 8) := ⟨_, rfl⟩
  have E32 := b32 (K + 8)
  rw [← hE] at E32
  have e9 : (at' (&0) 8).eval m l₁ = E := by simp only [Exp.eval, V₁ 0 (by decide), h0, hb, ad K 8 (by omega) (by decide), hE]
  have e10 : (Exp.shl 3 (&9)).eval m (set l₁ 9 E) = 8 * E := by simp only [Exp.eval, set, ite_true]; omega
  rw [e9, e10] at f0 f1 f2 f3 f4 f5 ⊢
  simp only [Cnd.holds, Exp.eval, me, set, Nat.reduceEqDiff, ite_true, ite_false, V₁ 7 (by decide), h7, h9, ad (8 * E) _ (by omega) (by decide : 1 < 16),
    ad (8 * E) _ (by omega) (by decide : 2 < 16), ad (8 * E) _ (by omega) (by decide : 3 < 16), ad (8 * E) _ (by omega) (by decide : 4 < 16),
    ad (8 * E) _ (by omega) (by decide : 7 < 16)] at f0 f1 f2 f3 f4 f5
  obtain ⟨f, F, -, -⟩ := (CmpHost.rows (N := N) hI.tabs).frm E f0
  have ek : f.k = e := by rw [← F.k]; exact f1
  have esh : f.sh = 0 := by rw [← F.sh]; exact f2
  have emv : f.mv = 0 := by rw [← F.mv]; exact f5
  have ei : f.ps = ps ∧ f.us = us := by have := F.inst; rw [show fcell m E 3 = I from f3, hi] at this; cases this; exact ⟨rfl, rfl⟩
  have ei₀ : f.ps₀ = ps ∧ f.us₀ = us := by have := F.inst₀; rw [show fcell m E 4 = I from f4, hi] at this; cases this; exact ⟨rfl, rfl⟩
  have fw : G.term (rd m .we (8 * E)) = some f.w := F.w
  refine wp_upto (k := e) (fun j l' => (∀ y < 8, l' y = l y) ∧ l' 9 = E ∧ ∃ x, G.term (l' 11) = some x ∧ (∀ i, x.argR i = f.w.argR (j + i)) ∧
      ∀ j' < j, f.w.argR j' = closerAt G.term b q r k j') ⟨fun y hy => ?_, ?_, f.w, ?_, fun i => by rw [Nat.zero_add], by simp⟩ (by omega) ?_ ?_ ?_
  · rw [← V₁ y hy]; simp [set, show y ≠ 8 ∧ y ≠ 9 ∧ y ≠ 10 ∧ y ≠ 11 by omega]
  · simp [set]
  · simpa [set, Exp.eval] using fw
  · rintro j l' ⟨V, _⟩ _; simp [Exp.eval, V, h7]
  · rintro k' _ j hj l' ⟨V, y9, x, hx, hw, hc⟩ i₁
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hg => wp_set ?_)))))
    obtain ⟨g1, g2, g3⟩ := hg
    have c1 : (r + (k - 1 - j)) % 2 ^ 64 = r + (k - 1 - j) := by omega
    have c2 : ((k + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - j) % 2 ^ 64 = k - 1 - j := by omega
    simp only [Cnd.holds, Exp.eval, argE, set, V 2 (by decide), V 3 (by decide), V 4 (by decide), h2, h3, h4, i₁, hb, c2, c1, Nat.reduceEqDiff, ite_true, ite_false,
      ad q 7 (by omega) (by decide)] at g1 g2 g3
    obtain ⟨c, hcd⟩ : ∃ c, c = b (r + (k - 1 - j)) := ⟨_, rfl⟩
    have c32 := b32 (r + (k - 1 - j))
    have q7 := b32 (q + 7)
    rw [← hcd] at g2 g3 c32
    have c3 : (b (q + 7) + (c / 2 ^ 16 + 2 ^ 64 - 2) % 2 ^ 64 * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 = b (q + 7) + 16 * (c / 2 ^ 16 - 2) := by omega
    have q8 := b32 (b (q + 7) + 16 * (c / 2 ^ 16 - 2) + 6)
    have c4 : (b (q + 7) + 16 * (c / 2 ^ 16 - 2) + 6) % 2 ^ 64 = b (q + 7) + 16 * (c / 2 ^ 16 - 2) + 6 := by omega
    have c5 : (b (b (q + 7) + 16 * (c / 2 ^ 16 - 2) + 6) + c % 2 ^ 16) % 2 ^ 64 = b (b (q + 7) + 16 * (c / 2 ^ 16 - 2) + 6) + c % 2 ^ 16 := by omega
    rw [c3, c4, c5] at g3
    obtain ⟨x, a, rfl⟩ : ∃ f a, x = .app f a := by
      cases (hI.terms _ _ hx).node <;> first | exact ⟨_, _, rfl⟩ | omega
    obtain ⟨hx1, ha⟩ : G.term (fnOf (rd m .nd (l' 11))) = some x ∧ G.term (argOf (rd m .nd (l' 11))) = some a := by
      cases (hI.terms _ _ hx).node with | app _ h1 h2 => exact ⟨h1, h2⟩
    have t1 : a = f.w.argR j := by have := hw 0; rwa [Nat.add_zero] at this
    have t2 : closerAt G.term b q r k j = a := by
      have h' : 2 ^ 17 ≤ b (r + (k - 1 - j)) := by rw [← hcd]; exact Nat.not_lt.mp g2
      rw [closerAt_type h', ← hcd, ← g3]
      have : G.term (rd m .nd (l' 11) % 2 ^ 31) = some a := ha
      rw [tmAt, this]; rfl
    clear g1 g2 g3 c3 c4 c5 f0 f1 f2 f3 f4 f5
    refine ⟨rfl, by simp [set, i₁], fun y hy => ?_, by simp [set, y9], x, ?_, fun i => ?_, fun j' hj' => ?_⟩
    · rw [← V y hy]; simp [set, show y ≠ 8 ∧ y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 by omega]
    · simp only [set, Exp.eval, fnE, Nat.reduceEqDiff, ite_true, ite_false]; exact hx1
    · rw [show j + 1 + i = j + (i + 1) by omega, ← hw (i + 1)]; rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h'' | rfl
      · exact hc j' h''
      · rw [t2, ← t1]
  rintro l₂ ⟨V₂, y9, -, -, -, hcl⟩ -
  have put : f.at_ = fun i => (closerAt G.term b q r k i).instL ps us := funext fun i => by
    simp only [Frm.at_, Frm.place, Frm.cut, Frm.gap, emv, ek, esh, ei₀.1, ei₀.2, Nat.zero_div, Nat.not_lt_zero, ite_false, Nat.sub_zero, Nat.add_zero]
    split
    · next h => rw [Tree.lift_zero, hcl i h]
    · next h =>
      rw [closerAt_low (low _ (by omega))]
      simp only [Tree.instL]; congr 1; omega
  refine wp_upto (k := b (K + 1)) (fun j l' => (∀ y < 8, l' y = l y) ∧ l' 9 = E ∧ ∀ i < j,
      Spelt (((tmAt G.term (b (b (K + 2) + i))).put (closerAt G.term b q r k) 0).instL ps us) ((tmAt G.term (b (b (J + 2) + i))).instL ps us))
    ⟨fun y hy => by rw [← V₂ y hy]; simp [set, show y ≠ 8 by omega], by simp [set, y9], by simp⟩ (by have := b32 (K + 1); omega) ?_ ?_
    fun l' h' _ => hQ l' h'.1 h'.2.2
  · rintro j l' ⟨V, _⟩ _; simp [Exp.eval, V, h0, ad K 1 (by omega), hb]
  · rintro k' _ j hj l' ⟨V, y9, h⟩ i₁
    have hj' : j < 2 ^ 32 := by have := b32 (K + 1); omega
    refine wp_seq (wp_set (wp_need fun hg => ⟨rfl, by simp [set, i₁], fun y hy => ?_, by simp [set, y9], fun i hi' => ?_⟩))
    · rw [← V y hy]; simp [set, show y ≠ 8 ∧ y ≠ 12 by omega]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h'' | rfl
    · exact h i h''
    obtain ⟨g1, g2, g3⟩ := hg
    have k2 := b32 (K + 2); have j2 := b32 (J + 2)
    simp only [Cnd.holds, Exp.eval, cell, set, V 0 (by decide), V 5 (by decide), h0, h5, y9, i₁, hb, Nat.reduceEqDiff, ite_true, ite_false,
      ad K 2 (by omega) (by decide), ad K 7 (by omega) (by decide), ad J 2 (by omega) (by decide)] at g1 g2 g3
    rw [show (b (K + 2) + i) % 2 ^ 64 = b (K + 2) + i by omega, show (b (J + 2) + i) % 2 ^ 64 = b (J + 2) + i by omega] at g2
    obtain ⟨-, g, t, f', e1, e2, e3, e4, -⟩ := (CmpHost.rows (N := N) hI.tabs).row _ g1
    generalize b ((b (K + 7) + i) % 2 ^ 64) = p at *
    have a1 := b32 (b (K + 2) + i); have a2 := b32 (b (J + 2) + i)
    rw [show rd m .xg p / 2 ^ 32 = b (b (K + 2) + i) by omega] at e1
    rw [show rd m .xg p % 2 ^ 32 = b (b (J + 2) + i) by omega] at e2
    generalize rd m .xe p = w at *
    rw [show w / 2 ^ 32 = E by omega] at e3
    rw [show w % 4 = 1 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = 0 by omega, F.inj e3 |>.symm] at e4
    have := e4.rel
    simp only [Frm.gen, ite_true, put, ei, ei₀, EqUpTo] at this
    rw [Tree.put_instL]
    simpa [tmAt, e1, e2] using this

end Soulgem.R.Blk
