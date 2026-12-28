module

public import Soulgem.Checker.Evaluate.Spec

/-! Forgets all values but the blank; what the loader and reader left, levels and names stay. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem Drop.core (hI : Core m G B) (D : Drop m G m' G') (hs : ser m' < 2 ^ 32) (hn : nav m' ≤ TOP) :
    Core m' G' B := by
  obtain ⟨rfl, d1, d2, d3, d4, q, -, g5, g⟩ := D
  have h1 : ∀ k x, (G.fresh (R.ser m')).hist k = some x → k = R.ser m' ∧ x = (fun _ => 0, 1) := by
    intro k x h
    simp only [Ghost.fresh] at h
    split at h
    · next e => cases h; exact ⟨e, rfl⟩
    · cases h
  have one : ∀ v, Is m' v → v = 1 := fun v hv => by have := hv.1; have := hv.2; omega
  have k : ∀ v, kind m' v = kind m v := fun v => by rw [kind, kind, q _ (by decide) (by decide)]
  have c : ∀ v, cnt m' v = cnt m v := fun v => by rw [cnt, cnt, q _ (by decide) (by decide)]
  have k1 := (k 1).trans hI.blank.2.1
  have c1 := (c 1).trans hI.blank.2.2
  exact {
    lits := by rw [g 6 (by decide) (by decide) (by decide), g 7 (by decide) (by decide) (by decide)]; exact hI.lits
    nums := fun a n t h => by
      simp only [Ghost.fresh] at h
      split at h
      · cases h
      · next h0 =>
        obtain rfl : n = 0 := by simpa using h0
        refine .own (by decide) ?_ fun h => absurd rfl h
        cases hI.nums a 0 t h with
        | own _ h _ => exact h
        | made h _ _ => exact absurd h (by decide)
    digs := fun v hv h => by obtain rfl := one v hv; rw [k1] at h; cases h
    vals := fun v hv => by
      obtain rfl := one v hv
      exact ⟨fun j hj => absurd (c1 ▸ hj) (Nat.not_lt_zero _), fun h => by omega, .blank rfl k1⟩
    zero := (k 0).trans hI.zero
    blank := ⟨by omega, k1, c1⟩
    terms := fun t tt ht => by
      obtain ⟨a1, a2, a3, a5, a4⟩ := hI.terms t tt ht
      have e := q .nd (by decide) (by decide) t
      have em := q .mk (by decide) (by decide) t
      have p : ∀ i, part m' t i = part m t i := fun i => by
        unfold part; rw [e]; split <;> exact q _ (by decide) (by decide) _
      refine ⟨a1, ?_, by rw [em]; exact a3, by unfold rng; rw [em]; exact a5, by rw [em]; exact a4⟩
      cases a2 with
      | app h1 h2 h3 => exact .app (e ▸ h1) (e ▸ h2) (e ▸ h3)
      | lam h1 h2 h3 => exact .lam (e ▸ h1) (e ▸ h2) (e ▸ h3)
      | pi h1 h2 h3 => exact .pi (e ▸ h1) (e ▸ h2) (e ▸ h3)
      | bvar h1 => exact e ▸ .bvar (e ▸ h1)
      | const h1 h2 h3 => exact .const (e ▸ h1) (e ▸ h2) (e ▸ h3)
      | letE h1 h2 h3 h4 => exact .letE (e ▸ h1) (p 1 ▸ h2) (p 2 ▸ h3) (p 0 ▸ h4)
      | sort h1 => exact .sort (e ▸ h1)
      | proj h1 h2 h3 h4 =>
        have p : ∀ i, pcell m' t i = pcell m t i := fun i => by
          unfold pcell; rw [e]; split <;> exact q _ (by decide) (by decide) _
        exact .proj (e ▸ h1) (p 0 ▸ h2) ((p 1).trans h3) (p 2 ▸ h4)
      | nat h1 =>
        have := NodeOk.nat (G := G.fresh (ser m')) (e ▸ h1)
        simpa only [e, q .ld (by decide) (by decide)] using this
      | str h1 h2 => exact .str (e ▸ h1) (by simpa [Ghost.fresh, e] using h2)
      | bytes h1 h2 => exact .bytes (e ▸ h1) (by simpa [Ghost.fresh, e] using h2)
    hist := fun j x h => by
      obtain ⟨rfl, rfl⟩ := h1 j x h
      obtain ⟨E, h2⟩ := hI.epoch
      exact ⟨by omega, Nat.le_refl _, (hI.hist _ _ h2).2.2⟩
    ser := hs
    epoch := ⟨fun _ => 0, by simp only [Ghost.fresh, d2, ite_true]⟩
    scopes := fun i => by
      obtain ⟨h2, -⟩ := hI.scopes i
      unfold ScopeOk
      rw [q .sp (by decide) (by decide)]
      exact ⟨by omega, fun E I h => by have := (h1 _ _ h).1; omega⟩
    cores := fun v hv hk => by obtain rfl := one v hv; omega
    kept := fun i => by
      obtain ⟨h2, -⟩ := hI.kept i
      unfold KeptOk
      rw [q .fk (by decide) (by decide)]
      exact ⟨by omega, fun _ _ _ _ h => by have := (h1 _ _ h).1; omega⟩
    sets := by
      have h2 := hI.sets.1
      unfold SetsOk
      simp only [q .xk (by decide) (by decide)]
      exact ⟨fun i => by have := h2 i; omega, fun i _ h => by have := h2 i; omega⟩
    con := hI.con
    cons := hI.cons
    proofs := fun a nm ha h j hj => by
      rw [q .ci (by decide) (by decide), q .pr (by decide) (by decide)] at h
      refine hI.proofs a nm ha h j ?_
      simpa only [marked, q .ci (by decide) (by decide), q .pr (by decide) (by decide)] using hj
    nav := hn
    nv := by have := hI.nv; have := hI.blank.1; rw [d3]; omega
    vsp := by omega }

def Stmt.onlyCol (c : Col) : Stmt → Bool := all fun
  | .store c' _ _ => decide (c' = c)
  | .call .. => false
  | _ => true

theorem wp_only {P : Fn → Stmt} {n : Nat} {c : Col} {s : Stmt} (h : s.onlyCol c) {m : Mem} {l : Loc} {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ c', c' ≠ c → ∀ i, rd m' c' i = rd m c' i) → Q m' l') :
    wp P (fun _ => True) n s Q m l :=
  wp_mono (wp_all (J := fun m' _ => ∀ c', c' ≠ c → ∀ i, rd m' c' i = rd m c' i) (fun _ j => j)
    (fun h j c' hc i => (rd_wr_col (by cases of_decide_eq_true h; exact hc) ..).trans (j c' hc i))
    (fun _ _ _ _ _ _ _ _ h _ => (Bool.false_ne_true h).elim) (fun _ _ => trivial) h
    fun _ _ _ => rfl) hQ

theorem wp_resize {P : Fn → Stmt} {I : Mem → Prop} {l : Loc} {Q : Mem → Loc → Prop}
    (h : ∀ l' : Loc, l' 1 ≤ 2 ^ 27 → (rd m .gl 5 < 2 ^ 31 → rd m .gl 5 ≤ l' 0) → wp P I n resizeP.grow Q m l') : wp P I n resizeP Q m l := by
  have a : ∀ x : Nat, x < 2 ^ 31 → x ≤ ((x + x) % 2 ^ 64 + 1) % 2 ^ 64 ∧
      x ≤ ((((x + x) % 2 ^ 64 + 1) % 2 ^ 64 + ((x + x) % 2 ^ 64 + 1) % 2 ^ 64) % 2 ^ 64 + 1) % 2 ^ 64 := by omega
  have go : ∀ l₁ : Loc, l₁ 0 = ((rd m .gl 5 + rd m .gl 5) % 2 ^ 64 + 1) % 2 ^ 64 → l₁ 1 ≤ 2 ^ 27 →
      wp P I n (2 ≔ &0 ⊞ &0 ⊞ #1 ;; .ite (&0 ≐ #(2 ^ 21 - 1) ⋏ &2 ≺ &1) (0 ≔ &2) .skip ;; resizeP.grow) Q m l₁ := fun l₁ e0 e1 =>
    wp_seq (wp_set (wp_seq (wp_ite (fun _ => wp_set (h _ e1 fun k => by
      show _ ≤ ((l₁ 0 + l₁ 0) % 2 ^ 64 + 1) % 2 ^ 64; rw [e0]; exact (a _ k).2)) fun _ => wp_skip (h _ e1 fun k => by
      show _ ≤ l₁ 0; rw [e0]; exact (a _ k).1))))
  exact wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_ite (fun _ => wp_skip (go _ rfl (Nat.le_refl _))) fun _ => wp_set (go _ rfl (Nat.div_le_self ..)))))))

theorem reset_drop {P : Fn → Stmt} {l : Loc} (G : Ghost) (hs : ser m < 2 ^ 32) :
    wp P (fun _ => True) n resetP (fun m' _ => Drop m G m' (G.fresh (ser m')) ∧ ser m' < 2 ^ 32 ∧ nav m' ≤ TOP) m l := by
  have go : ∀ m₀ : Mem, (∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd m₀ c i = rd m c i) → (rd m₀ .gl 5 = rd m .gl 5 ∨ rd m₀ .gl 5 = 2 ^ 16 - 1) →
      wp P (fun _ => True) n (resetP.clear ;; resetP.anew) (fun m' _ => Drop m G m' (G.fresh (ser m')) ∧ ser m' < 2 ^ 32 ∧ nav m' ≤ TOP) m₀ l := fun m₀ h₀ h5 => by
    refine wp_seq (wp_only (c := .sl) (s := resetP.clear) (by decide) fun m₁ l h' => ?_)
    have h : ∀ c, c ≠ .sl → ∀ i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd m₁ c i = rd m c i := fun c hc i hi => (h' c hc i).trans (h₀ c i hi)
    refine wp_seq (wp_set (wp_seq (wp_need fun h1 => ?_)))
    evloc [h .gl (by decide) 2 (.inr (by decide))] at h1
    repeat step
    locals
    have e2 : rd m₁ .gl 2 = ser m := h _ (by decide) 2 (.inr (by decide))
    rw [e2, show (ser m + 1) % 2 ^ 64 = ser m + 1 by omega] at *
    generalize hm : wr _ .gl 8 _ = m'
    have g : rd m' .gl 0 = 2 ∧ rd m' .gl 1 = 0 ∧ rd m' .gl 2 = ser m + 1 ∧ rd m' .gl 3 = 0 ∧
        rd m' .gl 4 = ser m + 1 ∧ rd m' .gl 8 = 0 := by
      have : (ser m + 1) % 2 ^ 64 = ser m + 1 := by omega
      subst hm; simp [rd_wr, Col.size, Nat.mod_eq_of_lt (show ser m + 1 < 18446744073709551616 by omega)]
    obtain ⟨g0, g1, g2, g3, g4, g8⟩ := g
    have D : Drop m G m' (G.fresh (ser m')) := {
      ghost := rfl
      next := by rw [ser, ser, g2]; exact Nat.lt_succ_self _
      start := g4.trans g2.symm
      two := g0
      empty := g3
      same := fun c h1 h2 i => by subst hm; simp only [rd_wr, h2, false_and, ite_false]; exact h c h1 i (.inl h2)
      owed := g8
      slots := by
        have h9 := h' .gl (by decide) 5
        subst hm
        have : ∀ j ∈ [0, 1, 2, 3, 4, 8], ¬ 5 % 2 ^ 32 = j % 2 ^ 32 := by decide
        simp only [rd_wr, true_and, this 0 (by decide), this 1 (by decide), this 2 (by decide), this 3 (by decide), this 4 (by decide), this 8 (by decide), ite_false]
        rwa [h9]
      gl := fun i h1 h2 h8 => by
        subst hm
        have : ∀ j < 5, ¬ i % 2 ^ 32 = j % 2 ^ 32 := fun j hj => by omega
        have h8 : ¬ i % 2 ^ 32 = 8 % 2 ^ 32 := by omega
        simp only [rd_wr, true_and, h8, this 0 (by decide), this 1 (by decide), this 2 (by decide), this 3 (by decide),
          this 4 (by decide), ite_false]
        exact h _ (by decide) i (.inr (by omega)) }
    exact ⟨D, by rw [ser, g2]; exact h1, by rw [nav, g1]; decide⟩
  refine wp_seq (wp_ite (fun _ => wp_store (go _ (fun c i h => ?_) (.inr ?_))) fun _ => wp_skip (go _ (fun _ _ _ => rfl) (.inl rfl)))
  · rcases h with h | h
    · exact rd_wr_col h ..
    · exact (rd_wr ..).trans (if_neg fun e => h e.2)
  · exact rd_wr_same ..

theorem reset_ok (as : List Nat) (hI : Inv m G B) :
    Runs (prog X) n .reset as m fun m' _ => ∃ G', Drop m G m' G' ∧ Inv m' G' B :=
  wp_mono (reset_drop G hI.ser) fun _ _ ⟨D, h1, h2⟩ =>
    have c := D.core hI.toCore h1 h2
    ⟨_, D, c, Tabs.drop hI.toCore c D hI.tabs⟩

end Soulgem.R
