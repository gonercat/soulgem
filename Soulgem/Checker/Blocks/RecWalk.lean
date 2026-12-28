module

public import Soulgem.Checker.Blocks.RecForm
public import Soulgem.Checker.Blocks.BlkHere

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop}

def Rows2 (Φ : Table) (m : Mem) (G : Ghost) (e : Nat) (ds ds' : List Tree) : Prop :=
  ∀ (j : Nat) a a', ds[j]? = some a → ds'[j]? = some a' → ∃ f, FrmAt m G e f ∧ f.Row (Ann Φ) 0 0 j a a'

def nextRow (g t e d : Exp) : Stmt :=
  need (d ≺ #(2 ^ 15) ⋏ L .bs (&99) ≺ C 160 ⋏ L .xg (L .bs (&99)) ≐ cell g t ⋏ L .xe (L .bs (&99)) ≐ .shl 32 e ⊞ .shl 17 d) ;; 99 ≔ &99 ⊞ #1

theorem Shows.nextRow (N : Naming) [CmpHost N B] (hI : Inv m G B) (hk : k ≤ 99) {g t e d : Exp} {gv tv ev dv : Nat} (hg : g.eval m l = gv) (ht : t.eval m l = tv)
    (he : e.eval m l = ev) (hd : d.eval m l = dv) (g32 : gv < 2 ^ 32) (t32 : tv < 2 ^ 32) (e32 : ev < 2 ^ 32) :
    Shows P m k (nextRow g t e d) l (∃ gg tt f, G.term gv = some gg ∧ G.term tv = some tt ∧ FrmAt m G ev f ∧ f.Row (Ann Φ) 0 0 dv gg tt) := by
  refine fun n => wp_seq (wp_need fun ⟨h0, h1, h2, h3⟩ => wp_set ⟨rfl, .set hk, ?_⟩)
  simp only [Cnd.holds, Exp.eval, cell, hg, ht, he, hd] at h0 h1 h2 h3
  obtain ⟨-, gg, tt, f, e1, e2, e3, e4⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
  generalize rd m .bs (l 99) = p at *
  generalize rd m .xg p = a at *
  generalize rd m .xe p = w at *
  rw [show a / 2 ^ 32 = gv by omega] at e1
  rw [show a % 2 ^ 32 = tv by omega] at e2
  rw [show w / 2 ^ 32 = ev by omega] at e3
  rw [show w % 4 = 0 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = dv by omega] at e4
  exact ⟨gg, tt, f, e1, e2, e3, e4⟩

theorem binder_of (N : Naming) [CmpHost N B] (hI : Inv m G B) {t cd : Nat} {e : Tree} (h : G.term t = some e) (hc : cd = 1 ∨ cd = 2)
    (hw : rd m .nd t / 2 ^ 62 = cd) : ∃ A b, e = bndOf cd A b ∧ G.term (fnOf (rd m .nd t)) = some A ∧ G.term (argOf (rd m .nd t)) = some b := by
  have q := (hI.terms _ _ h).node
  cases q with
  | lam a1 a2 => obtain rfl : cd = 1 := by omega
                 exact ⟨_, _, rfl, CmpHost.dom N hI.tabs (.inl h), a2⟩
  | pi a1 a2 => obtain rfl : cd = 2 := by omega
                exact ⟨_, _, rfl, CmpHost.dom N hI.tabs (.inr h), a2⟩
  | _ => omega

theorem chain_snoc {c : Tree → Tree → Tree} {ds : List Tree} {A e : Tree} : chain c ds (c A e) = chain c (ds ++ [A]) e := by simp [chain]

theorem getElem?_snoc {α : Type} {ds : List α} {A a : α} {j : Nat} (h : (ds ++ [A])[j]? = some a) : ds[j]? = some a ∨ j = ds.length ∧ a = A := by
  rcases Nat.lt_or_ge j ds.length with h1 | h1
  · rw [List.getElem?_append_left h1] at h; exact .inl h
  · rw [List.getElem?_append_right h1, List.getElem?_singleton] at h
    split at h
    · cases h; exact .inr ⟨by omega, rfl⟩
    · cases h

/-- Leaves the two bodies in the locals `x + 2` and `x + 1`. -/
def tele2P (x cd : Nat) (g t e N : Exp) : Stmt :=
  x + 1 ≔ t ;; x + 2 ≔ g ;; x ≔ #0 ;; .loop (&x ≺ N) (
    need (.shr 62 (L .nd &(x + 1)) ≐ #cd ⋏ .shr 62 (L .nd &(x + 2)) ≐ #2) ;; nextRow (fnE (L .nd &(x + 2))) (fnE (L .nd &(x + 1))) e (&x) ;;
    x + 1 ≔ argE (L .nd &(x + 1)) ;; x + 2 ≔ argE (L .nd &(x + 2)) ;; x ≔ &x ⊞ #1)

theorem Shows.tele2 (N : Naming) [CmpHost N B] (hI : Inv m G B) {x cd n ev : Nat} {eg et ee eN : Exp} {Tg T : Tree} (hk : k ≤ x) (hx : x + 3 ≤ 99)
    (hcd : cd = 1 ∨ cd = 2) (hT : G.term (et.eval m l) = some T) (hg : ∀ l', Below (x + 1) l l' → G.term (eg.eval m l') = some Tg)
    (he : ∀ l', Below x l l' → ee.eval m l' = ev) (e32 : ev < 2 ^ 32) (hN : ∀ l', Below x l l' → eN.eval m l' = n) (hn : n < 2 ^ 63)
    (h : ∀ l' ds ds' g t, Below x l l' → G.term (l' (x + 2)) = some g → G.term (l' (x + 1)) = some t → ds.length = n → ds'.length = n →
      Tg = chain .pi ds g → T = chain (bndOf cd) ds' t → Rows2 Φ m G ev ds ds' → Shows P m (x + 3) s l' F) :
    Shows P m k (tele2P x cd eg et ee eN ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ l' x ≤ n ∧
    ∃ ds ds' g t, G.term (l' (x + 2)) = some g ∧ G.term (l' (x + 1)) = some t ∧ ds.length = l' x ∧ ds'.length = l' x ∧
      Tg = chain .pi ds g ∧ T = chain (bndOf cd) ds' t ∧ Rows2 Φ m G ev ds ds') ?_ ?_ ?_)))))))
  · have g0 := hg _ (Below.set (l := l) (x := x + 1) (v := et.eval m l) (Nat.le_refl _))
    refine ⟨rfl, Below.trans (.set (by omega)) (Below.trans (.set (by omega)) (.set (Nat.le_refl _))), ?_, [], [], Tg, T, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · simp [R.set, Exp.eval]
    · simpa [R.set] using g0
    · simpa [R.set] using hT
    · simp [R.set, Exp.eval]
    · simp [R.set, Exp.eval]
    · intro j a a' h; simp at h
  · rintro n' - m₁ l' ⟨rfl, h1, h2, ds, ds', g, t, h3, h4, h5, h6, h7, h8, h9⟩ hc
    have hc : l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_seq (wp_need fun ⟨c1, c2⟩ => ?_)
    obtain ⟨A, b, rfl, a2, a3⟩ := binder_of N hI h4 hcd c1
    obtain ⟨A', b', rfl, a5, a6⟩ := binder_of N hI h3 (.inr rfl) c2
    refine wp_seq (wp_mono (Shows.nextRow (k := x + 3) N hI hx (gv := fnOf (rd _ .nd (l' (x + 2)))) (tv := fnOf (rd _ .nd (l' (x + 1)))) (dv := l' x)
      rfl rfl (he l' h1) rfl
      (Nat.lt_trans (hI.terms _ _ a5).id (by decide)) (Nat.lt_trans (hI.terms _ _ a2).id (by decide)) e32 n') ?_)
    rintro _ l2 ⟨rfl, L2, gg, tt, f, r1, r2, r3, r4⟩
    rw [a5] at r1; rw [a2] at r2; cases r1; cases r2
    have q0 := L2 x (by omega); have q1 := L2 (x + 1) (by omega); have q2 := L2 (x + 2) (by omega)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, (h1.trans (L2.mono (by omega))).trans (Below.trans (.set (by omega))
      (Below.trans (.set (by omega)) (.set (Nat.le_refl _)))), ?_, ds ++ [A'], ds' ++ [A], b', b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))) <;>
      try simp only [R.set, Exp.eval, argE, ite_true, show x ≠ x + 1 by omega, show x + 1 ≠ x by omega, show x ≠ x + 2 by omega, show x + 2 ≠ x by omega,
        show x + 1 ≠ x + 2 by omega, show x + 2 ≠ x + 1 by omega, ite_false, q0, q1, q2, Nat.mod_eq_of_lt (show l' x + 1 < 2 ^ 64 by omega)]
    · omega
    · exact a6
    · exact a3
    · simp [h5]
    · simp [h6]
    · rw [h7]; exact chain_snoc
    · rw [h8]; exact chain_snoc
    · intro j a a' e1 e2
      rcases getElem?_snoc e1 with e1 | ⟨e1, rfl⟩ <;> rcases getElem?_snoc e2 with e2 | ⟨e2, rfl⟩
      · exact h9 j a a' e1 e2
      · have := (List.getElem?_eq_some_iff.mp e1).1; omega
      · have := (List.getElem?_eq_some_iff.mp e2).1; omega
      · obtain rfl : j = l' x := by omega
        exact ⟨f, r3, r4⟩
  · rintro _ l' ⟨rfl, h1, h2, ds, ds', g, t, h3, h4, h5, h6, h7, h8, h9⟩ hc
    have hc : ¬ l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_mono (h l' ds ds' g t h1 h3 h4 (by omega) (by omega) h7 h8 h9 fu) ?_
    rintro m' l'' ⟨rfl, h6, h7⟩
    exact ⟨rfl, (h1.mono hk).trans (h6.mono (by omega)), h7⟩

/-- Leaves the body in the local `x + 1`. -/
def varArgsP (x : Nat) (t b N : Exp) : Stmt :=
  x + 1 ≔ t ;; x ≔ #0 ;; .loop (&x ≺ N) (
    need (L .nd &(x + 1) ≺ #(2 ^ 62) ⋏ .shr 58 (L .nd (argE (L .nd &(x + 1)))) ≐ #48 ⋏ idxE (L .nd (argE (L .nd &(x + 1)))) ≐ b ⊞ &x) ;;
    x + 1 ≔ fnE (L .nd &(x + 1)) ;; x ≔ &x ⊞ #1)

def downTo (b n : Nat) : List Tree := (List.range n).map fun i => .bvar (b + (n - 1 - i))

theorem downTo_succ {b n : Nat} : downTo b (n + 1) = .bvar (b + n) :: downTo b n := by
  simp only [downTo, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 2; omega

theorem downTo_varsAt {D a n : Nat} (h : a + n ≤ D) : downTo (D - (a + n)) n = varsAt D a n :=
  List.map_congr_left fun i hi => by have := List.mem_range.mp hi; congr 1; omega

theorem Shows.varArgs (hI : Inv m G B) {x n b : Nat} {et eb eN : Exp} {T : Tree} (hk : k ≤ x) (hT : G.term (et.eval m l) = some T)
    (hb : ∀ l', Below x l l' → eb.eval m l' = b) (hN : ∀ l', Below x l l' → eN.eval m l' = n) (hn : b + n < 2 ^ 63)
    (h : ∀ l' e, Below x l l' → G.term (l' (x + 1)) = some e → T = e.apps (downTo b n) → Shows P m (x + 2) s l' F) :
    Shows P m k (varArgsP x et eb eN ;; s) l F := by
  refine fun fu => wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ l' x ≤ n ∧
    ∃ e, G.term (l' (x + 1)) = some e ∧ T = e.apps (downTo b (l' x))) ?_ ?_ ?_)))))
  · refine ⟨rfl, Below.trans (.set (by omega)) (.set (Nat.le_refl _)), ?_, T, ?_, ?_⟩ <;> simp [R.set, Exp.eval, downTo, Tree.apps, hT]
  · rintro n' - m₁ l' ⟨rfl, h1, h2, e, h3, h4⟩ hc
    have hc : l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    refine wp_seq (wp_need fun ⟨c1, c2, c3⟩ => ?_)
    have c1 : rd _ .nd (l' (x + 1)) < 2 ^ 62 := c1
    obtain ⟨f, a, rfl, a1, a2⟩ : ∃ f a, e = .app f a ∧ G.term (fnOf (rd _ .nd (l' (x + 1)))) = some f ∧ G.term (argOf (rd _ .nd (l' (x + 1)))) = some a := by
      cases (hI.terms _ _ h3).node with
      | app _ a1 a2 => exact ⟨_, _, rfl, a1, a2⟩
      | _ => omega
    have c2 : rd _ .nd (argOf (rd _ .nd (l' (x + 1)))) / 2 ^ 58 = 48 := c2
    have c3 : idxOf (rd _ .nd (argOf (rd _ .nd (l' (x + 1))))) = (eb.eval _ l' + l' x) % 2 ^ 64 := c3
    rw [hb l' h1, Nat.mod_eq_of_lt (by omega)] at c3
    obtain rfl : a = .bvar (b + l' x) := by
      rw [← c3]
      generalize hw : argOf (rd _ .nd (l' (x + 1))) = w at a2 c2
      cases (hI.terms _ _ a2).node with
      | bvar _ => rfl
      | _ => omega
    refine wp_seq (wp_set (wp_set ⟨rfl, h1.trans (Below.trans (.set (by omega)) (.set (Nat.le_refl _))), ?_, f, ?_, ?_⟩)) <;>
      simp only [R.set, Exp.eval, fnE, ite_true, show x ≠ x + 1 by omega, show x + 1 ≠ x by omega, ite_false,
        Nat.mod_eq_of_lt (show l' x + 1 < 2 ^ 64 by omega)]
    · omega
    · exact a1
    · rw [h4, downTo_succ]; rfl
  · rintro _ l' ⟨rfl, h1, h2, e, h3, h4⟩ hc
    have hc : ¬ l' x < eN.eval _ l' := hc
    rw [hN l' h1] at hc
    obtain h5 : l' x = n := by omega
    refine wp_mono (h l' e h1 h3 (h5 ▸ h4) fu) ?_
    rintro m' l'' ⟨rfl, h6, h7⟩
    exact ⟨rfl, (h1.mono hk).trans (h6.mono (by omega)), h7⟩

end Soulgem.R.Blk
