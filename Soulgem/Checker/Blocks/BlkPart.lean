module

public import Soulgem.Checker.Blocks.BlkWalk
public import Soulgem.Checker.Blocks.BlkSays

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc}

def Off (m : Mem) (l : Loc) (ys : List Nat) (e : Exp) (v : Nat) : Prop := ∀ l' : Loc, (∀ y, y ∉ ys → l' y = l y) → e.eval m l' = v

theorem wp_upto {i k : Nat} {ek : Exp} {s : Stmt} (J : Nat → Loc → Prop) (h0 : J 0 (set l i 0)) (hk : k < 2 ^ 62)
    (he : ∀ j l', J j l' → l' i = j → ek.eval m l' = k)
    (hs : ∀ k' ≤ n, ∀ j < k, ∀ l', J j l' → l' i = j → wp P (fun _ => True) k' s (fun m' l'' => m' = m ∧ l'' i = j ∧ J (j + 1) (set l'' i (j + 1))) m l')
    {Q : Mem → Loc → Prop} (hQ : ∀ l', J k l' → l' i = k → Q m l') : wp P (fun _ => True) n (upto i ek s) Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ ∃ j ≤ k, l' i = j ∧ J j l') ⟨rfl, 0, Nat.zero_le _, by simp [set, Exp.eval], h0⟩ ?_ ?_))
  · rintro k' hk' _ l' ⟨rfl, j, hj, hi, hJ⟩ h
    have hjk : j < k := by simpa [Cnd.holds, he j l' hJ hi, Exp.eval, hi] using h
    refine wp_seq (wp_mono (hs k' hk' j hjk l' hJ hi) ?_)
    rintro _ l₂ ⟨rfl, h2, h3⟩
    have e : (j + 1) % 2 ^ 64 = j + 1 := by omega
    refine wp_set ⟨rfl, j + 1, hjk, ?_, ?_⟩
    · simp only [set, ite_true, Exp.eval, h2, e]
    · simp only [Exp.eval, h2, e]; exact h3
  · rintro _ l' ⟨rfl, j, hj, hi, hJ⟩ h
    obtain rfl : j = k := by
      have : ¬ j < k := by simpa [Cnd.holds, he j l' hJ hi, Exp.eval, hi] using h
      omega
    exact hQ _ hJ hi

theorem argsOf_apps (xs : List Tree) : ∀ x : Tree, argsOf xs.length (x.apps xs) = xs := by
  induction xs using List.reverseRecOn with
  | nil => intro x; cases x <;> rfl
  | append_singleton xs a ih =>
    intro x
    rw [List.length_append, List.length_singleton, Tree.apps, List.foldl_append]
    change argsOf xs.length (x.apps xs) ++ [a] = _
    rw [ih]

theorem wp_peel (N : Naming) [CmpHost N B] (hI : Inv m G B) {t j n' i k d kd r : Nat} {ek ed ekd er rows : Exp} {u : Tree}
    (hu : G.term (l t) = some u) (hd : [t, j, n', i].Nodup) (h1 : Off m l ([t, j, n', i]) ek k) (h2 : Off m l ([t, j, n', i]) ed d)
    (h3 : Off m l ([t, j, n', i]) ekd kd) (h4 : Off m l ([t, j, n', i]) er r) (hk : k < 2 ^ 62) (hkd : kd ≤ d) (hd32 : d < 2 ^ 32)
    (hr : r + kd < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ l' x xs, (∀ y, y ∉ [t, j, n', i] → l' y = l y) → G.term (l' t) = some x → u = x.apps xs → xs.length = k →
      (∀ a ∈ xs, ∀ p < kd, 2 ≤ rd m .bs (r + p) → ¬ a.reads (d - 1 - p)) → Q m l') :
    wp P (fun _ => True) n (argsP t j n' i ek ed ekd er rows) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := hd
  let J : Nat → Loc → Prop := fun c l' => (∀ y, y ∉ [t, j, n', i] → l' y = l y) ∧ ∃ x xs, G.term (l' t) = some x ∧ u = x.apps xs ∧
    xs.length = c ∧ ∀ a ∈ xs, ∀ p < kd, 2 ≤ rd m .bs (r + p) → ¬ a.reads (d - 1 - p)
  have key : ∀ l' v y, (∀ z, z ∉ [t, j, n', i] → l' z = l z) → y ∈ [t, j, n', i] → ∀ z, z ∉ [t, j, n', i] → set l' y v z = l z := by
    intro l' v y h hy z hz
    have e : z ≠ y := by rintro rfl; exact hz hy
    simp only [set, e, ite_false]; exact h z hz
  refine wp_upto J ⟨key l 0 j (fun _ _ => rfl) (by simp), u, [], by simp [set, a1, hu], rfl, rfl, by simp⟩ hk
    (fun _ l' hJ _ => h1 l' hJ.1) ?_ fun l' ⟨b1, x, xs, b2, b3, b4, b5⟩ _ => hQ l' x xs b1 b2 b3 b4 b5
  rintro k' _ c hc l' ⟨b1, x, xs, b2, b3, b4, b5⟩ hj
  refine wp_seq (wp_set (wp_seq (wp_need fun h => ?_)))
  simp only [Cnd.holds, Exp.eval, set, ite_true] at h
  obtain ⟨f, a, rfl⟩ : ∃ f a, x = .app f a := by
    cases (hI.terms _ _ b2).node <;> first | exact ⟨_, _, rfl⟩ | omega
  obtain ⟨hf, ha⟩ : G.term (fnOf (rd m .nd (l' t))) = some f ∧ G.term (argOf (rd m .nd (l' t))) = some a := by
    cases (hI.terms _ _ b2).node with | app _ h1 h2 => exact ⟨h1, h2⟩
  have k1 := key l' (rd m .nd (l' t)) n' b1 (by simp)
  have k2 := fun v => key _ v i k1 (by simp)
  refine wp_seq (wp_only N hI (t := argOf (rd m .nd (l' t))) (d := d) (k := kd) (r := r) ha ?_ (fun v => h2 _ (k2 v)) (fun v => h3 _ (k2 v))
    (fun v => h4 _ (k2 v)) hkd hd32 hr (by decide) fun v hv => ?_)
  · intro v; simp [Exp.eval, argE, argOf, set, a6]
  refine wp_set ⟨rfl, ?_, key _ _ j (key _ _ t (k2 v) (by simp)) (by simp), f, a :: xs, ?_, by rw [b3]; rfl, by simp [b4], ?_⟩
  · simp [set, Ne.symm a1, a4, a5, hj]
  · simp only [set, a1, ite_false, ite_true, fnE, Exp.eval, a6]
    simpa [fnOf] using hf
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact b5 y hy

theorem wp_lift (N : Naming) [CmpHost N B] (hI : Inv m G B) {s d : Nat} {ep eg et ed es : Exp} (hg : eg.eval m l < 2 ^ 32)
    (ht : et.eval m l < 2 ^ 32) (hs : es.eval m l = s) (hd : ed.eval m l = d) {Q : Mem → Loc → Prop}
    (hQ : ∀ g t, G.term (eg.eval m l) = some g → G.term (et.eval m l) = some t → t = g.lift s d → Q m l) : wp P (fun _ => True) n (liftP ep eg et ed es) Q m l := by
  refine wp_need fun ⟨h1, h4, h5, h2, h3⟩ => ?_
  simp only [Cnd.holds, Exp.eval, cell, hs, hd] at h1 h2 h3 h4 h5
  obtain ⟨c1, gg, tt', f, e1, e2, e3, e4, -⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
  generalize ep.eval m l = p at *
  rw [show rd m .xg p / 2 ^ 32 = eg.eval m l by omega] at e1
  rw [show rd m .xg p % 2 ^ 32 = et.eval m l by omega] at e2
  generalize rd m .xe p = w at *
  rw [show w % 4 = 3 by omega, show w / 4 % 2 ^ 15 = s + 1 by omega, show w / 2 ^ 17 % 2 ^ 15 = d by omega] at e4
  exact hQ _ _ e1 e2 (Frm.Says.raw e4 (by decide)).symm

theorem wp_class {x q g s k : Nat} {eq eg es ek : Exp} {b : Nat → Nat} (hb : ∀ i, rd m .bs i = b i) (h1 : Off m l ([x]) eq q) (h2 : Off m l ([x]) eg g)
    (h3 : Off m l ([x]) es s) (h4 : Off m l ([x]) ek k) (hg : g < 2 ^ 40) (hq : q < 2 ^ 32) (hs : s < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ a, ClassOk b q (g, s) → k = b (typeCell b q (g, s) + 1) → Q m (set l x a)) :
    wp P (fun _ => True) n (classP x eq eg es ek) Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have o0 : ∀ y, y ∉ [x] → l y = l y := fun _ _ => rfl
  have o1 : ∀ v y, y ∉ [x] → set l x v y = l y := fun v y hy => by simp at hy; simp [set, hy]
  have a3 := b32 (q + 3); have a4 := b32 (q + 4); have a6 := b32 (q + 6); have a7 := b32 (q + 7)
  refine wp_ite (fun h => wp_need fun h' => ?_) fun h => wp_seq (wp_set (wp_need fun h' => ?_))
  · simp only [Cnd.holds, Exp.eval, h2 l o0] at h
    subst h
    simp only [Cnd.holds, Exp.eval, h1 l o0, h3 l o0, h4 l o0, hb] at h'
    rw [show (q + 3) % 2 ^ 64 = q + 3 by omega, show (q + 4) % 2 ^ 64 = q + 4 by omega,
      show ((b (q + 4) + s * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 + 1) % 2 ^ 64 = b (q + 4) + 16 * s + 1 by omega] at h'
    have := hQ (l x) h'.1 h'.2
    rwa [show set l x (l x) = l from funext fun y => by simp only [set]; split <;> simp_all] at this
  · simp only [Cnd.holds, Exp.eval, h2 l o0] at h
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp only [Cnd.holds, Exp.eval, h1 l o0, h2 l o0, h1 _ (o1 _), h2 _ (o1 _), h3 _ (o1 _), h4 _ (o1 _), hb, set, ite_true] at h'
    have e0 : (g.succ + 2 ^ 64 - 1) % 2 ^ 64 = g := by omega
    rw [e0, show (q + 7) % 2 ^ 64 = q + 7 by omega, show (q + 6) % 2 ^ 64 = q + 6 by omega,
      show (b (q + 7) + g * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 = b (q + 7) + 16 * g by omega] at h'
    have a5 := b32 (b (q + 7) + 16 * g + 4)
    rw [show (b (q + 7) + 16 * g + 3) % 2 ^ 64 = b (q + 7) + 16 * g + 3 by omega,
      show (b (q + 7) + 16 * g + 4) % 2 ^ 64 = b (q + 7) + 16 * g + 4 by omega,
      show ((b (b (q + 7) + 16 * g + 4) + s * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 + 1) % 2 ^ 64 = b (b (q + 7) + 16 * g + 4) + 16 * s + 1 by omega] at h'
    exact hQ _ ⟨h'.1, h'.2.1⟩ h'.2.2

end Soulgem.R.Blk
