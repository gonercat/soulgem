module

public import Soulgem.Checker.Blocks.RecWalk
public import Soulgem.Checker.Gate.Cells

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop}

def RowIs (Φ : Table) (m : Mem) (G : Ghost) (e d : Nat) (a a' : Tree) : Prop := ∃ f, FrmAt m G e f ∧ f.Row (Ann Φ) 0 0 d a a'

theorem app_of (hI : Inv m G B) {t : Nat} {e : Tree} (h : G.term t = some e) (hw : rd m .nd t < 2 ^ 62) :
    ∃ f a, e = .app f a ∧ G.term (fnOf (rd m .nd t)) = some f ∧ G.term (argOf (rd m .nd t)) = some a := by
  cases (hI.terms _ _ h).node with
  | app _ a1 a2 => exact ⟨_, _, rfl, a1, a2⟩
  | _ => omega

theorem var_of (hI : Inv m G B) {t : Nat} {e : Tree} (h : G.term t = some e) (hw : rd m .nd t / 2 ^ 58 = 48) : e = .bvar (idxOf (rd m .nd t)) := by
  cases (hI.terms _ _ h).node with
  | bvar _ => rfl
  | _ => omega

/-- What is left after the `N` arguments is in the locals `x + 2` and `x + 1`. -/
def args2P (x : Nat) (g t e d N : Exp) : Stmt :=
  x + 1 ≔ t ;; x + 2 ≔ g ;; x ≔ #0 ;; .loop (&x ≺ N) (
    need (L .nd &(x + 1) ≺ #(2 ^ 62) ⋏ L .nd &(x + 2) ≺ #(2 ^ 62)) ;; nextRow (argE (L .nd &(x + 2))) (argE (L .nd &(x + 1))) e d ;;
    x + 1 ≔ fnE (L .nd &(x + 1)) ;; x + 2 ≔ fnE (L .nd &(x + 2)) ;; x ≔ &x ⊞ #1)

theorem Shows.args2 (N : Naming) [CmpHost N B] (hI : Inv m G B) {x n ev dv : Nat} {eg et ee ed eN : Exp} {Tg T : Tree} (hk : k ≤ x) (hx : x + 3 ≤ 99)
    (hT : G.term (et.eval m l) = some T) (hg : ∀ l', Below (x + 1) l l' → G.term (eg.eval m l') = some Tg)
    (he : ∀ l', Below x l l' → ee.eval m l' = ev) (e32 : ev < 2 ^ 32) (hd : ∀ l', Below x l l' → ed.eval m l' = dv)
    (hN : ∀ l', Below x l l' → eN.eval m l' = n) (hn : n < 2 ^ 63)
    (h : ∀ l' as as' g t, Below x l l' → G.term (l' (x + 2)) = some g → G.term (l' (x + 1)) = some t → as.length = n →
      Tg = g.apps as → T = t.apps as' → List.Forall₂ (RowIs Φ m G ev dv) as as' → Shows P m (x + 3) s l' F) :
    Shows P m k (args2P x eg et ee ed eN ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ l' x ≤ n ∧
    ∃ as as' g t, G.term (l' (x + 2)) = some g ∧ G.term (l' (x + 1)) = some t ∧ as.length = l' x ∧
      Tg = g.apps as ∧ T = t.apps as' ∧ List.Forall₂ (RowIs Φ m G ev dv) as as') ?_ ?_ ?_)))))))
  · have g0 := hg _ (Below.set (l := l) (x := x + 1) (v := et.eval m l) (Nat.le_refl _))
    refine ⟨rfl, Below.trans (.set (by omega)) (Below.trans (.set (by omega)) (.set (Nat.le_refl _))), ?_, [], [], Tg, T, ?_, ?_, ?_, rfl, rfl, .nil⟩
    · simp [R.set, Exp.eval]
    · simpa [R.set] using g0
    · simpa [R.set] using hT
    · simp [R.set, Exp.eval]
  · rintro n' - m₁ l' ⟨rfl, h1, h2, as, as', g, t, h3, h4, h5, h7, h8, h9⟩ hc
    have hc : l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_seq (wp_need fun ⟨c1, c2⟩ => ?_)
    obtain ⟨f, a, rfl, a2, a3⟩ := app_of hI h4 c1
    obtain ⟨f', a', rfl, a5, a6⟩ := app_of hI h3 c2
    refine wp_seq (wp_mono (Shows.nextRow (k := x + 3) N hI hx (gv := argOf (rd _ .nd (l' (x + 2)))) (tv := argOf (rd _ .nd (l' (x + 1))))
      rfl rfl (he l' h1) (hd l' h1) (Nat.lt_trans (hI.terms _ _ a6).id (by decide)) (Nat.lt_trans (hI.terms _ _ a3).id (by decide)) e32 n') ?_)
    rintro _ l2 ⟨rfl, L2, gg, tt, fr, r1, r2, r3, r4⟩
    rw [a6] at r1; rw [a3] at r2; cases r1; cases r2
    have q0 := L2 x (by omega); have q1 := L2 (x + 1) (by omega); have q2 := L2 (x + 2) (by omega)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, (h1.trans (L2.mono (by omega))).trans (Below.trans (.set (by omega))
      (Below.trans (.set (by omega)) (.set (Nat.le_refl _)))), ?_, a' :: as, a :: as', f', f, ?_, ?_, ?_, h7, h8, .cons ⟨fr, r3, r4⟩ h9⟩)))) <;>
      simp only [R.set, Exp.eval, fnE, ite_true, show x ≠ x + 1 by omega, show x + 1 ≠ x by omega, show x ≠ x + 2 by omega, show x + 2 ≠ x by omega,
        show x + 1 ≠ x + 2 by omega, show x + 2 ≠ x + 1 by omega, ite_false, q0, q1, q2, Nat.mod_eq_of_lt (show l' x + 1 < 2 ^ 64 by omega)]
    · omega
    · exact a5
    · exact a2
    · simp [h5]
  · rintro _ l' ⟨rfl, h1, h2, as, as', g, t, h3, h4, h5, h7, h8, h9⟩ hc
    have hc : ¬ l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_mono (h l' as as' g t h1 h3 h4 (by omega) h7 h8 h9 fu) ?_
    rintro m' l'' ⟨rfl, h6, h7⟩
    exact ⟨rfl, (h1.mono hk).trans (h6.mono (by omega)), h7⟩

def piCell (D i : Exp) : Exp := L .bs (D ⊞ .shl 2 i)

def formP (x cd : Nat) (D t e N : Exp) : Stmt :=
  x + 1 ≔ t ;; x ≔ #0 ;; .loop (&x ≺ N) (
    need (.shr 62 (L .nd &(x + 1)) ≐ #cd ⋏ .shr 62 (L .nd (piCell D &x)) ≐ #2 ⋏ piCell D &x ≺ #(2 ^ 31) ⋏ keptE (piCell D &x)) ;;
    nextRow (fnE (L .nd (piCell D &x))) (fnE (L .nd &(x + 1))) e (&x) ;;
    x + 1 ≔ argE (L .nd &(x + 1)) ;; x ≔ &x ⊞ #1)

theorem Shows.form (N : Naming) [CmpHost N B] (hI : Inv m G B) {x cd n ev dv : Nat} {eD et ee eN : Exp} {T : Tree} (hk : k ≤ x) (hx : x + 2 ≤ 99)
    (hcd : cd = 1 ∨ cd = 2) (hT : G.term (et.eval m l) = some T) (hD : ∀ l', Below x l l' → eD.eval m l' = dv)
    (he : ∀ l', Below x l l' → ee.eval m l' = ev) (e32 : ev < 2 ^ 32) (hN : ∀ l', Below x l l' → eN.eval m l' = n) (hn : n < 2 ^ 61)
    (h : ∀ l' ds' t, Below x l l' → G.term (l' (x + 1)) = some t → ds'.length = n → T = chain (bndOf cd) ds' t →
      Rows2 Φ m G ev ((List.range n).map fun j => piDom (tmAt G.term (rd m .bs (dv + 4 * j)))) ds' → Shows P m (x + 2) s l' F) :
    Shows P m k (formP x cd eD et ee eN ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ l' x ≤ n ∧
    ∃ ds' t, G.term (l' (x + 1)) = some t ∧ ds'.length = l' x ∧ T = chain (bndOf cd) ds' t ∧
      ∀ (j : Nat) a', ds'[j]? = some a' → RowIs Φ m G ev j (piDom (tmAt G.term (rd m .bs (dv + 4 * j)))) a') ?_ ?_ ?_)))))
  · refine ⟨rfl, Below.trans (.set (by omega)) (.set (Nat.le_refl _)), ?_, [], T, ?_, ?_, rfl, nofun⟩ <;> simp [R.set, Exp.eval, hT]
  · rintro n' - m₁ l' ⟨rfl, h1, h2, ds', t, h4, h6, h8, h9⟩ hc
    have hc : l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    have hv : (piCell eD &x).eval m₁ l' = rd m₁ .bs (dv + 4 * l' x) := by
      simp only [piCell, Exp.eval, hD l' h1]; exact GateR.rd_congr _ (by omega)
    refine wp_seq (wp_need fun ⟨c1, c2, c3, c4⟩ => ?_)
    obtain ⟨A, b, rfl, a2, a3⟩ := binder_of N hI h4 hcd c1
    have c2 : rd m₁ .nd ((piCell eD &x).eval m₁ l') / 2 ^ 62 = 2 := c2
    have c3 : (piCell eD &x).eval m₁ l' < 2 ^ 31 := c3
    have c4 := keptE_ok c4
    rw [hv] at c2 c3 c4
    obtain ⟨p, p1⟩ := CmpHost.used N hI.tabs c3 c4 fun h => by rw [h] at c2; omega
    obtain ⟨gA, gb, rfl, p2, -⟩ := binder_of N hI p1 (.inr rfl) c2
    refine wp_seq (wp_mono (Shows.nextRow (k := x + 2) N hI hx (gv := fnOf (rd _ .nd (rd _ .bs (dv + 4 * l' x)))) (tv := fnOf (rd _ .nd (l' (x + 1)))) (dv := l' x)
      (by simp only [fnE, Exp.eval, hv]; rfl) rfl (he l' h1) rfl
      (Nat.lt_trans (hI.terms _ _ p2).id (by decide)) (Nat.lt_trans (hI.terms _ _ a2).id (by decide)) e32 n') ?_)
    rintro _ l2 ⟨rfl, L2, gg, tt, f, r1, r2, r3, r4⟩
    rw [a2] at r2; rw [p2] at r1; cases r1; cases r2
    have q0 := L2 x (by omega); have q1 := L2 (x + 1) (by omega)
    refine wp_seq (wp_set (wp_set ⟨rfl, (h1.trans (L2.mono (by omega))).trans (Below.trans (.set (by omega)) (.set (Nat.le_refl _))),
      ?_, ds' ++ [A], b, ?_, ?_, ?_, ?_⟩)) <;>
      try simp only [R.set, Exp.eval, argE, ite_true, show x ≠ x + 1 by omega, show x + 1 ≠ x by omega, ite_false, q0, q1,
        Nat.mod_eq_of_lt (show l' x + 1 < 2 ^ 64 by omega)]
    · omega
    · exact a3
    · simp [h6]
    · rw [h8]; exact chain_snoc
    · intro j a' e2
      rcases getElem?_snoc e2 with e2 | ⟨e2, rfl⟩
      · exact h9 j a' e2
      · obtain rfl : j = l' x := by omega
        rw [tmAt, p1]
        exact ⟨f, r3, r4⟩
  · rintro _ l' ⟨rfl, h1, h2, ds', t, h4, h6, h8, h9⟩ hc
    have hc : ¬ l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_mono (h l' ds' t h1 h4 (by omega) h8 (fun j a a' e1 e2 => ?_) fu) ?_
    · have r := h9 j a' e2
      rw [List.getElem?_map] at e1
      obtain ⟨i, e4, rfl⟩ := Option.map_eq_some_iff.mp e1
      obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp e4
      rwa [List.getElem_range]
    rintro m' l'' ⟨rfl, h6, h7⟩
    exact ⟨rfl, (h1.mono hk).trans (h6.mono (by omega)), h7⟩

end Soulgem.R.Blk
