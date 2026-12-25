module

public import Soulgem.Checker.Blocks.CmpState

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {N : Naming} {B : Blocks Φ} {m m' : Mem} {G G' : Ghost} {P : Fn → Stmt} {n : Nat} {l l' : Loc}
  {Q : Mem → Loc → Prop} {g t e d s x : Nat} {gg tt : Tree} {f : Frm}

macro "ev" : tactic => `(tactic| simp only [Exp.eval, Cnd.holds, set, cell, idxE, fnE, argE, listE, wideE, rangeE, keyE,
  Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, not_true, not_false_iff] at *)

structure NodeAt (N : Naming) (m : Mem) (G : Ghost) (l : Loc) (g t e d s x : Nat) (gg tt : Tree) (f : Frm) : Prop where
  left : G.term g = some gg
  right : G.term t = some tt
  frame : FrmAt m G e f
  l0 : l 0 = g
  l1 : l 1 = t
  l2 : l 2 = e
  l3 : l 3 = d
  l4 : l 4 = s
  l5 : l 5 = x
  l10 : l 10 = rd m .nd g
  l11 : l 11 = rd m .nd t
  l12 : l 12 = 8 * e
  he : e < 2 ^ 28
  hd : d < 2 ^ 15 - 1
  hs : s < 2 ^ 15
  hx : x < 4

def Alike (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (l : Loc) (d s x : Nat) (gg tt : Tree) (f : Frm) (m' : Mem) (l' : Loc) : Prop :=
  (∃ G', Went B m G m' G') ∧ (∀ i < 6, l' i = l i) ∧ f.Row (Ann Φ) x s d gg tt

theorem key_eval {e d s x : Nat} (he : e < 2 ^ 28) (hd : d < 2 ^ 15) (hs : s < 2 ^ 15) (hx : x < 4) :
    ((((e * 2 ^ 32 % 2 ^ 64 + d * 2 ^ 17 % 2 ^ 64) % 2 ^ 64 + s * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 + x) % 2 ^ 64) =
      e * 2 ^ 32 + d * 2 ^ 17 + s * 4 + x := by omega

theorem prem (h : CmpOk N m G Φ) {p a b d' s' x' : Exp} {g' t' : Nat} {gg' tt' : Tree} (hp : (premE p a b d' s' x').holds m l)
    (h2 : l 2 = e) (hf : FrmAt m G e f) (he : e < 2 ^ 28) (ha : a.eval m l = g') (hb : b.eval m l = t')
    (hg : G.term g' = some gg') (ht : G.term t' = some tt') (hg' : g' < 2 ^ 31) (ht' : t' < 2 ^ 31)
    (hd : d'.eval m l < 2 ^ 15) (hs : s'.eval m l < 2 ^ 15) (hx : x'.eval m l < 4) :
    f.Row (Ann Φ) (x'.eval m l) (s'.eval m l) (d'.eval m l) gg' tt' := by
  unfold premE at hp
  generalize hd1 : d'.eval m l = d₁ at *
  generalize hs1 : s'.eval m l = s₁ at *
  generalize hx1 : x'.eval m l = x₁ at *
  simp only [Cnd.holds, Exp.eval, cell, keyE, ha, hb, h2, hd1, hs1, hx1] at hp
  obtain ⟨h1, h3, h4⟩ := hp
  rw [key_eval he hd hs hx] at h4
  rw [show (g' * 2 ^ 32 % 2 ^ 64 + t') % 2 ^ 64 = g' * 2 ^ 32 + t' by omega] at h3
  obtain ⟨-, g₂, t₂, f₂, k1, k2, k3, k4⟩ := h.row _ h1
  rw [h3] at k1 k2; rw [h4] at k3 k4
  rw [show (g' * 2 ^ 32 + t') / 2 ^ 32 = g' by omega, hg] at k1
  rw [show (g' * 2 ^ 32 + t') % 2 ^ 32 = t' by omega, ht] at k2
  rw [show (e * 2 ^ 32 + d₁ * 2 ^ 17 + s₁ * 4 + x₁) / 2 ^ 32 = e by omega] at k3
  rw [show (e * 2 ^ 32 + d₁ * 2 ^ 17 + s₁ * 4 + x₁) % 4 = x₁ by omega,
    show (e * 2 ^ 32 + d₁ * 2 ^ 17 + s₁ * 4 + x₁) / 4 % 2 ^ 15 = s₁ by omega,
    show (e * 2 ^ 32 + d₁ * 2 ^ 17 + s₁ * 4 + x₁) / 2 ^ 17 % 2 ^ 15 = d₁ by omega] at k4
  cases k1; cases k2; cases k3.inj hf
  exact k4

theorem term_lt (h : Core m G B) {t tt} (ht : G.term t = some tt) : t < 2 ^ 31 := (h.terms t tt ht).id

variable [Tabs B] [CmpHost N B]

section
variable (hI : Inv m G B)
include hI

theorem node_app {t tt} (ht : G.term t = some tt) (h : rd m .nd t < 2 ^ 62) : ∃ f a, tt = .app f a ∧
    G.term (fnOf (rd m .nd t)) = some f ∧ G.term (argOf (rd m .nd t)) = some a := by
  cases (hI.terms t tt ht).node with
  | app _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

include N in
theorem node_lam {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 62 = 1) : ∃ A b, tt = .lam A b ∧
    G.term (fnOf (rd m .nd t)) = some A ∧ G.term (argOf (rd m .nd t)) = some b := by
  cases (hI.terms t tt ht).node with
  | lam _ h2 => exact ⟨_, _, rfl, CmpHost.dom N hI.tabs (.inl ht), h2⟩
  | _ => omega

include N in
theorem node_pi {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 62 = 2) : ∃ A b, tt = .pi A b ∧
    G.term (fnOf (rd m .nd t)) = some A ∧ G.term (argOf (rd m .nd t)) = some b := by
  cases (hI.terms t tt ht).node with
  | pi _ h2 => exact ⟨_, _, rfl, CmpHost.dom N hI.tabs (.inr ht), h2⟩
  | _ => omega

theorem node_bvar {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 58 = 48) : tt = .bvar (idxOf (rd m .nd t)) := by
  cases (hI.terms t tt ht).node with
  | bvar => rfl
  | _ => omega

theorem node_sort {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 58 = 49) : ∃ l, tt = .sort l := by
  cases (hI.terms t tt ht).node with
  | sort => exact ⟨_, rfl⟩
  | _ => omega

theorem node_const {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 58 = 50) : ∃ c us, tt = .const c us ∧
    G.name (idxOf (rd m .nd t)) = some c ∧ G.list (rd m .nd t % 2 ^ 27) = some us := by
  cases (hI.terms t tt ht).node with
  | const _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

include N in
theorem node_letE {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 58 = 51) : ∃ A v b, tt = .letE A v b ∧
    G.term (part m t 0) = some A ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
  cases (hI.terms t tt ht).node with
  | letE _ h1 h2 => exact ⟨_, _, _, rfl, CmpHost.letE N hI.tabs ht, h1, h2⟩
  | _ => omega

theorem node_proj {t tt} (ht : G.term t = some tt) (h : rd m .nd t / 2 ^ 58 = 52) : ∃ S e, tt = .proj S (pcell m t 1) e ∧
    G.name (pcell m t 0) = some S ∧ G.term (pcell m t 2) = some e := by
  cases (hI.terms t tt ht).node with
  | proj _ h1 h2 h3 => exact ⟨_, _, by rw [h2], h1, h3⟩
  | _ => omega

end

theorem _root_.Soulgem.Frm.Names.var {i : Nat} (h : tt = .bvar i) : f.Names s gg tt := h ▸ fun _ _ => rfl

theorem _root_.Soulgem.Tree.argR_levels {ps : List Name} : ∀ (i : Nat) {t : Tree}, t.levelsIn ps → (t.argR i).levelsIn ps
  | 0, .app _ _, h => (Bool.and_eq_true_iff.mp h).2
  | i + 1, .app f _, h => argR_levels i (t := f) (Bool.and_eq_true_iff.mp h).1
  | 0, .atom _ _, _ | 0, .bvar _, _ | 0, .sort _, _ | 0, .const _ _, _ | 0, .lam _ _, _ | 0, .pi _ _, _ | 0, .letE _ _ _, _
  | 0, .proj _ _ _, _ | 0, .lit _, _ | _ + 1, .atom _ _, _ | _ + 1, .bvar _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .lam _ _, _ | _ + 1, .pi _ _, _ | _ + 1, .letE _ _ _, _ | _ + 1, .proj _ _ _, _ | _ + 1, .lit _, _ => rfl

theorem cmpVar_ok (hI : Inv m G B) (A : NodeAt N m G l g t e d s x gg tt f) (h : rd m .nd g / 2 ^ 58 = 48) :
    wp P (fun _ => True) n cmpVar (Alike B m G l d s x gg tt f) m l := by
  have hC := CmpHost.rows (N := N) hI.tabs
  have eg := node_bvar hI A.left h
  have nw := A.l11
  have hd := A.hd; have hs := A.hs
  have tb : ∀ i, rd m .nd t / 2 ^ 58 = 48 → idxOf (rd m .nd t) = i → tt = .bvar i :=
    fun i h1 h2 => h2 ▸ node_bvar hI A.right h1
  have hi : idxOf (rd m .nd g) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have ei : rd m .nd g / 2 ^ 27 % 2 ^ 31 = idxOf (rd m .nd g) := rfl
  have et : rd m .nd t / 2 ^ 27 % 2 ^ 31 = idxOf (rd m .nd t) := rfl
  have W : ∃ G', Went B m G m G' := ⟨G, .refl hI⟩
  generalize idxOf (rd m .nd g) = i at *
  subst eg
  have k1 : ∀ y < 6, (if y = 13 then i else l y) = l y := fun y hy => if_neg (by omega)
  refine wp_seq (wp_set (wp_ite (fun h1 => wp_need fun h2 => ?_) fun h1 => wp_ite (fun h2 => wp_need fun h3 => ?_)
    fun h2 => wp_seq (wp_set (wp_ite (fun h5 => wp_need fun h4 => ?_) fun h5 => wp_seq (wp_set (wp_ite (fun h3 => wp_need fun h4 => ?_) fun h3 => ?_))))))
  all_goals ev; rw [A.l10, ei] at *
  · rw [nw, et] at h2; rw [A.l3] at h1
    exact ⟨W, k1, fun f' _ => .of_eq (by rw [tb i h2.1 h2.2, Frm.gen_bvar, ite_eq_left h1]; rfl), .var (tb _ h2.1 rfl)⟩
  · rw [nw, et, A.l4] at h3; rw [A.l3] at h1; rw [A.l4] at h2
    refine ⟨W, k1, fun f' _ => .of_eq ?_, .var (tb _ h3.1 rfl)⟩
    rw [tb (i + (s - 1)) h3.1 (by omega), Frm.gen_bvar, ite_eq_right h1, ite_eq_right h2]; rfl
  · rw [A.l3] at h1 h5 h4; rw [nw, et, A.l12] at h4; rw [A.l4] at h2; rw [A.l12] at h5
    have a7 := rd_lt m .we (8 * e + 7); simp only [Col.size] at a7
    have he := A.he; have mv := A.frame.mv; simp only [fcell] at mv
    rw [show (8 * e + 7) % 2 ^ 64 = 8 * e + 7 by omega] at h5 h4
    refine ⟨W, fun y hy => ?_, fun f' lk => .of_eq ?_, .var (tb _ h4.1 rfl)⟩
    · simp only [set, show y ≠ 13 by omega, ite_false]
    · have h2 : s = 0 := by simpa using h2
      have c1 : f'.cut = rd m .we (8 * e + 7) / 2 ^ 16 := by rw [Frm.cut, lk.mv, ← mv]
      have c2 : f'.gap = rd m .we (8 * e + 7) % 2 ^ 16 := by rw [Frm.gap, lk.mv, ← mv]
      rw [tb (i - d + f'.gap + d) h4.1 (by omega), Frm.gen_bvar, ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; rfl
  · rw [A.l3] at h1 h3 h4 h5; rw [nw, et, A.l12] at h4; rw [A.l4] at h2; rw [A.l12] at h3 h5
    have a7 := rd_lt m .we (8 * e + 7); simp only [Col.size] at a7
    have mv := A.frame.mv; simp only [fcell] at mv
    have a1 := rd_lt m .we (8 * e + 1); have a2 := rd_lt m .we (8 * e + 2)
    simp only [Col.size] at a1 a2
    have he := A.he
    rw [show (8 * e + 1) % 2 ^ 64 = 8 * e + 1 by omega] at h3 h4
    rw [show (8 * e + 7) % 2 ^ 64 = 8 * e + 7 by omega] at h3 h4 h5
    rw [show (8 * e + 2) % 2 ^ 64 = 8 * e + 2 by omega] at h4
    have k := A.frame.k; have sh := A.frame.sh
    simp only [fcell] at k sh
    refine ⟨W, fun y hy => ?_, fun f' lk => .of_eq ?_, .var (tb _ h4.1 rfl)⟩
    · simp only [set, show y ≠ 13 by omega, ite_false]
    · have h2 : s = 0 := by simpa using h2
      have c1 : f'.cut = rd m .we (8 * e + 7) / 2 ^ 16 := by rw [Frm.cut, lk.mv, ← mv]
      rw [tb (i - d - f'.cut - f.k + f.sh + d) h4.1 (by omega), Frm.gen_bvar, ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), lk.k, lk.sh,
        ite_eq_right (by omega)]; rfl
  · rw [A.l3] at h1 h3 h5 ⊢; rw [A.l4] at h2; rw [A.l12] at h3 h5 ⊢
    have a7 := rd_lt m .we (8 * e + 7); simp only [Col.size] at a7
    have mv := A.frame.mv; have sh := A.frame.sh; simp only [fcell] at mv sh
    have a2 := rd_lt m .we (8 * e + 2); simp only [Col.size] at a2
    have h2 : s = 0 := by simpa using h2
    have he := A.he
    rw [show (8 * e + 1) % 2 ^ 64 = 8 * e + 1 by omega] at h3
    have k := A.frame.k; simp only [fcell] at k
    rw [show (8 * e + 7) % 2 ^ 64 = 8 * e + 7 by omega] at h3 h5 ⊢
    generalize hc : rd m .we (8 * e + 7) / 2 ^ 16 = c at *
    rw [show (i + 2 ^ 64 - d) % 2 ^ 64 = i - d by omega] at h3 h5 ⊢
    rw [show (i - d + 2 ^ 64 - c) % 2 ^ 64 = i - d - c by omega] at h3 ⊢
    have hw : 8 * e % 2 ^ 32 = 8 * e := by omega
    have h5' : ¬ i - d < c := h5
    have hj : i - d - c < f.k := by omega
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h4 => wp_seq (wp_loop
      (fun m' l' => m' = m ∧ (∀ y < 13, l' y = l y) ∧ l' 13 < 2 ^ 32 ∧ l' 15 = rd m .nd (l' 14) ∧ l' 15 < 2 ^ 62 ∧
        ∃ u, G.term (l' 14) = some u ∧ u.argR (l' 13) = f.w.argR (i - d - c)) ?_ ?_ ?_))))))
    · ev
      rw [A.l12] at h4 ⊢
      refine ⟨fun y hy => ?_, by omega, h4, f.w, A.frame.w, rfl⟩
      simp only [show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, ite_false]
    · rintro k' - _ l₁ ⟨rfl, j1, j2, j3, j4, u, j5, j6⟩ h5
      refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h6 => wp_set ?_)))))
      ev
      obtain ⟨u₁, a, rfl, q1, -⟩ := node_app hI j5 (j3 ▸ j4)
      rw [show (l₁ 13 + 2 ^ 64 - 1) % 2 ^ 64 = l₁ 13 - 1 by omega]
      refine ⟨fun y hy => ?_, by omega, h6, u₁, by rw [j3]; exact q1, ?_⟩
      · simp only [show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, ite_false]; exact j1 y hy
      · rw [← j6]; obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h5
        rw [hj]; rfl
    · rintro m₁ l₁ ⟨rfl, j1, j2, j3, j4, u, j5, j6⟩ h5
      refine wp_need fun ⟨h7, h6⟩ => ?_
      have h0 : l₁ 13 = 0 := by simpa [Cnd.holds, Exp.eval] using h5
      obtain ⟨u₁, a, rfl, -, q2⟩ := node_app hI j5 (j3 ▸ j4)
      rw [h0] at j6
      have e5 : (&5 : Exp).eval m₁ l₁ = x := (j1 5 (by decide)).trans A.l5
      have e2 : rd m₁ .we ((l₁ 12 + 2) % 2 ^ 64) = f.sh := by
        rw [j1 12 (by decide), A.l12, show (8 * e + 2) % 2 ^ 64 = 8 * e + 2 by omega]; exact sh
      simp only [Cnd.holds, Exp.eval, e2, j1 3 (by decide), A.l3] at h7
      have e3 : (&3 ⊞ L .we (&12 ⊞ #2) ⊞ #1 : Exp).eval m₁ l₁ = d + f.sh + 1 := by
        simp only [Exp.eval, e2]; rw [j1 3 (by decide), A.l3]; omega
      have p := prem hC h6 ((j1 2 (by decide)).trans A.l2) A.frame A.he (g' := argOf (rd m₁ .nd (l₁ 14)))
        (by simp only [argE, Exp.eval, j3]; rfl) ((j1 1 (by decide)).trans A.l1) q2 A.right (term_lt hI.toCore q2)
        (term_lt hI.toCore A.right) (by show 0 < _; decide) (by rw [e3]; omega) (by rw [e5]; exact A.hx)
      rw [e5, e3] at p
      refine ⟨W, fun y hy => j1 y (by omega), fun f' lk => ?_, fun hw _ => p.2 hw ?_⟩
      have c1 : f'.cut = c := by rw [Frm.cut, lk.mv, ← mv, hc]
      rw [Frm.gen_bvar, ite_eq_right h1, ite_eq_left h2, c1, ite_eq_right h5', lk.k, lk.w, lk.sh, ite_eq_left hj, ← j6]
      exact p.1 f' lk
      rw [Frm.lps, ite_eq_right (by omega)]
      exact (show a = _ from j6) ▸ Tree.argR_levels _ hw

end Soulgem.R.Blk
