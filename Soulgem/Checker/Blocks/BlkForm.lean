module

public import Soulgem.Checker.Blocks.BlkMeet

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

def pisP : Stmt :=
  5 ≔ #0 ;; 6 ≔ &1 ;; 7 ≔ &2 ;;
  .loop (&5 ≺ L .bs &0) (
    8 ≔ L .bs (&0 ⊞ #1) ⊞ .shl 2 (&5) ;; meetP 7 (&6) (L .bs &8) (L .bs (&8 ⊞ #1)) ;;
    9 ≔ L .nd (L .bs &8) ;; need (.shr 62 (&9) ≐ #2) ;; onlyP 10 (fnE (&9)) (&7) (&3) (&4) (L .bs (&8 ⊞ #3)) 1 ;;
    .call 7 .bstep [#1, &7, fnE (&9), L .bs (&8 ⊞ #2), #noBound] ;; 6 ≔ argE (&9) ;; 5 ≔ &5 ⊞ #1)

section
variable (T : Nat → Option Tree) (b : Nat → Nat) (f : Nat)

def domsAt (j : Nat) : List Tree := (List.range j).map fun i => piDom (piAt T b f i)
def restAt (t : Tree) : Nat → Tree
  | 0 => t
  | j + 1 => piCod (piAt T b f j)

def OnlyAt (k r c d : Nat) (t : Tree) : Prop := ∀ j < k, c ≤ b (r + j) → ¬ t.reads (d - 1 - j)

end

theorem domsAt_length {T : Nat → Option Tree} {f j : Nat} : (domsAt T b f j).length = j := by simp [domsAt]

theorem domsAt_succ {T : Nat → Option Tree} {f j : Nat} : domsAt T b f (j + 1) = domsAt T b f j ++ [piDom (piAt T b f j)] := by
  simp [domsAt, List.range_succ]

def PiOk (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat)
    (Γ : List Tree) (k r f : Nat) (t : Tree) (j : Nat) (m : Mem) (G : Ghost) : Prop :=
  (piAt T b f j = .pi (piDom (piAt T b f j)) (piCod (piAt T b f j)) ∧ OnlyAt b k r 1 (Γ.length + j) (piDom (piAt T b f j))) ∧
  Meets B ps us I (Γ ++ domsAt T b f j) (restAt T b f t j) (piAt T b f j) (lvAt T (b (b (f + 1) + 4 * j + 1))) m G ∧
  SortedAt B ps us I (Γ ++ domsAt T b f j) (piDom (piAt T b f j)) (lvAt T (b (b (f + 1) + 4 * j + 2))) m G

theorem PiOk.stays (T : Nat → Option Tree) (Γ : List Tree) (k r f : Nat) (t : Tree) (j : Nat) : Stays B (PiOk B ps us I T b Γ k r f t j) :=
  Stays.and (Stays.pure _) (Stays.and (Meets.stays _ _ _ _) (SortedAt.stays _ _ _))

structure FormArgs (f t d k r : Nat) (l₀ l : Loc) : Prop where
  h0 : l 0 = f
  h1 : l 1 = t
  h2 : l 2 = d
  h3 : l 3 = k
  h4 : l 4 = r
  hi : ∀ y, 10 < y → l y = l₀ y

theorem wp_pis (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hb : Spares P S [.bs] []) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G)
    {f t k r : Nat} (hl : FormArgs f t Γ.length k r l l) (hk : k ≤ Γ.length) (hf : f + 16 < 2 ^ 40) (hr : r + k < 2 ^ 40)
    (hp : b (f + 1) + 4 * b f + 4 < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', Ends B ps us I b m G (Γ ++ domsAt G.term b f (b f)).reverse
      (fun m G' => ∀ j < b f, PiOk B ps us I G.term b Γ k r f (tmAt G.term t) j m G') m' → FormArgs f t Γ.length k r l l' →
      tmAt G.term (l' 6) = restAt G.term b f (tmAt G.term t) (b f) → l' 7 = Γ.length + b f → Q m' l') :
    wp P (fun _ => True) n pisP Q m l := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hl
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_rounds (i := 5) (N := b f) (As := fun j => (Γ ++ domsAt G.term b f j).reverse)
    (V := fun l' => FormArgs f t Γ.length k r l l' ∧ tmAt G.term (l' 6) = restAt G.term b f (tmAt G.term t) (l' 5) ∧ l' 7 = Γ.length + l' 5)
    (C := fun j m' G' => PiOk B ps us I G.term b Γ k r f (tmAt G.term t) j m' G')
    (fun j => PiOk.stays _ _ _ _ _ _ _) (by simpa [domsAt] using h) (by simp [set, Exp.eval]) ?_ ?_ ?_ ?_))))))
  · exact ⟨⟨by simp [set, h0], by simp [set, h1], by simp [set, h2], by simp [set, h3], by simp [set, h4], fun y hy => by
        have : y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 7 ∧ y ≠ 8 ∧ y ≠ 9 ∧ y ≠ 10 := by omega
        simp [set, this]⟩,
      by simp [set, Exp.eval, h1, restAt], by simp [set, Exp.eval, h2]⟩
  · rintro m' G' l' j h5 ⟨⟨a0, _, _, _, _, _⟩, _, _⟩ e _
    simp [Cnd.holds, Exp.eval, e, a0, h5.bs]
  · rintro k' hk' m₁ G₁ l₁ j hj h5 T₁ ⟨⟨a0, a1, a2, a3, a4, ahi⟩, a6, a7⟩ a5
    rw [a5] at a6 a7
    have hlen : (Γ ++ domsAt G.term b f j).length = Γ.length + j := by rw [List.length_append, domsAt_length]
    have b0 : (f + 1) % 2 ^ 64 = f + 1 := by omega
    have b1 : (b (f + 1) + j * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = b (f + 1) + 4 * j := by omega
    refine wp_seq (wp_set (wp_seq ?_))
    simp only [Exp.eval, a0, a5, h5.bs, b0, b1]
    have b2 : (b (f + 1) + 4 * j + 1) % 2 ^ 64 = b (f + 1) + 4 * j + 1 := by omega
    have b3 : (b (f + 1) + 4 * j + 2) % 2 ^ 64 = b (f + 1) + 4 * j + 2 := by omega
    refine wp_meet T (fun i hi => C i (by omega)) hO hP hb hbS h5 (by simp [set, a7, hlen]) fun m₂ hs E => ?_
    simp only [Exp.eval, set, h5.bs, ite_true, b2, T₁, show (6 : Nat) ≠ 8 by decide, ite_false, a6] at hs E
    obtain ⟨G₂, S₂, h6, h7⟩ := E
    have T₂ : G₂.term = G.term := S₂.step.grow.ghost.term.trans T₁
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hs
    have e1 : piAt G.term b f j = p := by simp [piAt, tmAt, hp']
    refine wp_seq (wp_set (wp_seq (wp_need fun h8 => wp_seq ?_)))
    simp only [Cnd.holds, Exp.eval, set, ite_true, h6.bs, show (8 : Nat) ≠ 9 by decide, ite_false] at h8
    have hn := (h6.inv.terms _ _ (T₂ ▸ hp')).node
    obtain ⟨A, D, rfl⟩ : ∃ A D, p = .pi A D := by cases hn <;> first | exact ⟨_, _, rfl⟩ | omega
    have hA : G₂.term (fnOf (rd m₂ .nd (b (b (f + 1) + 4 * j)))) = some A := CmpHost.dom N h6.inv.tabs (.inr (T₂ ▸ hp'))
    have hD : G₂.term (argOf (rd m₂ .nd (b (b (f + 1) + 4 * j)))) = some D := by cases hn with | pi _ h => exact h
    have hlt : Γ.length + j < 2 ^ 24 := by
      obtain ⟨_, _, c, _⟩ := h5.ctx
      have := c.lt
      simp only [List.length_reverse, hlen, border] at this; omega
    refine wp_only N h6.inv (t := fnOf (rd m₂ .nd (b (b (f + 1) + 4 * j)))) (d := Γ.length + j) (k := k) (r := r) hA ?_ ?_ ?_ ?_ (by omega) (by omega) hr
      (by decide) fun a hu => ?_
    · intro a; simp [Exp.eval, fnE, fnOf, set, h6.bs]
    · intro a; simp [Exp.eval, set, a7]
    · intro a; simp [Exp.eval, set, a3]
    · intro a; simp [Exp.eval, set, a4]
    simp only [h6.bs] at hu
    refine wp_seq (wp_bstep T (fun i hi => C i (by omega)) hO hP hb hbS h6 (by simp only [Exp.eval, set, show (7 : Nat) ≠ 8 by decide, show (7 : Nat) ≠ 9 by decide, show (7 : Nat) ≠ 10 by decide, ite_false, a7, List.length_reverse, hlen]) fun m₃ As' fs hd' E => ?_)
    have c2 : (Exp.load .bs (&8 ⊞ #2)).eval m₂ (set (set (set l₁ 8 (b (f + 1) + 4 * j)) 9 (rd m₂ .nd (b (b (f + 1) + 4 * j)))) 10 a) =
        b (b (f + 1) + 4 * j + 2) := by
      simp only [Exp.eval, set, h6.bs, ite_true, show (8 : Nat) ≠ 9 by decide, show (8 : Nat) ≠ 10 by decide, ite_false, b3]
    have c3 : (fnE (&9)).eval m₂ (set (set (set l₁ 8 (b (f + 1) + 4 * j)) 9 (rd m₂ .nd (b (b (f + 1) + 4 * j)))) 10 a) =
        fnOf (rd m₂ .nd (b (b (f + 1) + 4 * j))) := by simp [Exp.eval, fnE, fnOf, set]
    simp only [Exp.eval, set, h6.bs, ite_true, show (8 : Nat) ≠ 10 by decide, show (9 : Nat) ≠ 10 by decide, show (8 : Nat) ≠ 9 by decide, ite_false] at hd' c2 c3
    simp only [c2, c3, T₂] at hd'
    rw [T₂] at hA hD
    obtain ⟨v, gs, rfl, rfl, t2, t3⟩ : ∃ v gs, As' = A :: (Γ ++ domsAt G.term b f j).reverse ∧ fs = .sort (Γ ++ domsAt G.term b f j).reverse A v :: gs ∧
        Lies A (Γ ++ domsAt G.term b f j).reverse.length ∧ G.term (b (b (f + 1) + 4 * j + 2)) = some (.sort v) := by
      cases hd' with
      | bind t1 t2 t3 => rw [hA] at t1; cases t1; exact ⟨_, _, rfl, rfl, t2, t3⟩
      | bound t1 t2 t3 _ => rw [hA] at t1; cases t1; exact ⟨_, _, rfl, rfl, t2, t3⟩
      | eq _ _ _ _ _ h => omega
    obtain ⟨G₃, S₃, h9, h10⟩ := E
    have h11 := h10 _ List.mem_cons_self
    have b4 : (j + 1) % 2 ^ 64 = j + 1 := by omega
    have e2 : lvAt G.term (b (b (f + 1) + 4 * j + 2)) = v := by simp [lvAt, t3]
    refine wp_seq (wp_set (wp_set ⟨⟨G₃, S₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _), ?_, ?_⟩, ?_, ?_⟩))
    · rw [domsAt_succ, e1, ← List.append_assoc, List.reverse_append]
      exact h9
    · refine ⟨⟨by rw [e1]; rfl, by rw [e1]; exact hu⟩, ?_, ?_⟩
      · rw [e1]
        have := Meets.stays _ _ _ _ h6.inv S₃ h7
        rwa [show tmAt G.term (b (b (f + 1) + 4 * j)) = .pi A D from e1] at this
      · rw [e1, e2]
        have g : SortedAt B ps us I (Γ ++ domsAt G.term b f j) A v m₃ G₃ :=
          ⟨by rwa [List.length_reverse] at t2, fun o => by simpa [Found1.Holds] using h11.1 o, h11.2 _ (by simp [Found1.terms])⟩
        exact g
    · refine ⟨⟨by simp [set, a0], by simp [set, a1], by simp [set, a2], by simp [set, a3], by simp [set, a4], fun y hy => by
        have : y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 7 ∧ y ≠ 8 ∧ y ≠ 9 ∧ y ≠ 10 := by omega
        simp [set, this, ahi y hy]⟩, ?_, ?_⟩
      · simp only [set, Exp.eval, ite_true, show (6 : Nat) ≠ 5 by decide, show (5 : Nat) ≠ 6 by decide, show (5 : Nat) ≠ 7 by decide,
          show (5 : Nat) ≠ 8 by decide, show (5 : Nat) ≠ 9 by decide, show (5 : Nat) ≠ 10 by decide, ite_false, a5, b4]
        have e3 : rd m₂ .nd (b (b (f + 1) + 4 * j)) % 2 ^ 31 = argOf (rd m₂ .nd (b (b (f + 1) + 4 * j))) := rfl
        simp only [argE, Exp.eval, set, h6.bs, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 10 by decide, ite_false, ite_true, e3, tmAt, hD, restAt, e1, piCod,
          Option.getD_some]
      · simp only [set, Exp.eval, ite_true, show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, show (5 : Nat) ≠ 6 by decide,
          show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide, show (5 : Nat) ≠ 9 by decide, show (5 : Nat) ≠ 10 by decide, ite_false, a5, b4]
        simp [domsAt_length]; omega
    · simp only [set, Exp.eval, ite_true, show (5 : Nat) ≠ 6 by decide, show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide,
        show (5 : Nat) ≠ 9 by decide, show (5 : Nat) ≠ 10 by decide, ite_false, a5, b4]
  · rintro m' l' E ⟨h5, h6, h7⟩ h8
    rw [h8] at h6 h7
    exact hQ _ _ E h5 h6 h7

end Soulgem.R.Blk
