module

public import Soulgem.Checker.Levels.Make

@[expose] public section

namespace Soulgem.R.Levels

variable {n : Nat} {m : Mem}

abbrev flev (m : Mem) (c : Nat) : Lv := tr (rd m .rl) c

def FileOk (m : Mem) (k : Nat) : Prop := ∀ c < k, c ≠ 0 →
  (kd (rd m .rl c) ≠ 1 → fa (rd m .rl c) < c) ∧ (2 ≤ kd (rd m .rl c) → fb (rd m .rl c) < c)

abbrev iname (m : Mem) (I j : Nat) : Nat := rd m .dw (rd m .ip I + j)
abbrev icount (m : Mem) (I : Nat) : Nat := rd m .dw (rd m .ip I)
abbrev ilev (m : Mem) (I j : Nat) : Nat := rd m .li (rd m .il I + j)

def InstOk (m : Mem) (I : Nat) : Prop := ∀ j, 0 < j → j ≤ icount m I → ilev m I j < count m

def Env (m : Mem) (I : Nat) (ν μ : Nat → Nat) : Prop := ∀ j, 0 < j → j ≤ icount m I →
  (∀ i, 0 < i → i < j → iname m I i ≠ iname m I j) → μ (iname m I j) = (lev m (ilev m I j)).val ν

def Has (m : Mem) (I i : Nat) : Prop := ∃ j, 0 < j ∧ j ≤ icount m I ∧ iname m I j = i

theorem linst_ok {k : Nat} : ∀ {n : Nat} {m : Mem} {c I : Nat}, LInv m → FileOk m k → InstOk m I → c < k →
    Runs n .linst [c, I] m fun m' r => LStep m m' ∧ r < count m' ∧
      (∀ i, (flev m c).Occ i → Has m I i) ∧ ∀ ν μ, Env m I ν μ → (lev m' r).val ν = (flev m c).val μ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m c I hI hF hS hc
  have keep : ∀ {m'}, LStep m m' → FileOk m' k ∧ InstOk m' I ∧ (∀ c, flev m' c = flev m c) ∧
      (∀ i, Has m' I i ↔ Has m I i) ∧ ∀ ν μ, Env m I ν μ → Env m' I ν μ := by
    intro m' S
    have o : ∀ c i, c ∈ [Col.rl, .dw, .ip, .il, .li] → rd m' c i = rd m c i := fun c i h => by
      refine S.other c i ?_ ?_ <;> simp at h <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Col.isLev]
    have o1 : ∀ i, rd m' .rl i = rd m .rl i := fun i => o _ _ (by simp)
    have o2 : ∀ i, rd m' .dw i = rd m .dw i := fun i => o _ _ (by simp)
    have o3 : rd m' .ip I = rd m .ip I := o _ _ (by simp)
    have o4 : rd m' .il I = rd m .il I := o _ _ (by simp)
    have o5 : ∀ i, rd m' .li i = rd m .li i := fun i => o _ _ (by simp)
    refine ⟨?_, ?_, fun c => tr_congr fun i _ => o1 i, fun i => ?_, ?_⟩
    · intro c h h'; simp only [o1]; exact hF c h h'
    · intro j h h'; simp only [ilev, icount, o2, o3, o4, o5] at h' ⊢
      exact Nat.lt_of_lt_of_le (hS j h h') S.count
    · simp only [Has, icount, iname, o2, o3]
    · intro ν μ h j h1 h2 h3
      simp only [iname, icount, ilev, o2, o3, o4, o5] at h2 h3 ⊢
      rw [S.lev _ (hS j h1 h2)]; exact h j h1 h2 h3
  have hk4 : kd (rd m .rl c) ≤ 3 := by
    have := rd_lt m .rl c; simp only [Col.size] at this; simp only [kd]; omega
  refine wp_when (fun h0 => wp_seq (wp_set ?_)) fun h0 => ?_
  rotate_left
  · locals
    have : c = 0 := by omega
    subst this
    exact ⟨.refl hI, hI.pos.1, fun i h => by rw [show flev m 0 = .zero from tr_zero _] at h; exact h.elim, fun ν μ _ => by rw [lev, flev, tr_zero, tr_zero]; rfl⟩
  locals
  obtain ⟨a1, a2⟩ := hF c hc h0
  have e : flev m c = mkNode (kd (rd m .rl c)) (fa (rd m .rl c)) (flev m (fa (rd m .rl c)))
      (flev m (fb (rd m .rl c))) := by
    rw [flev, tr_eq _ h0]
    unfold mkNode
    by_cases k1 : kd (rd m .rl c) = 1
    · simp [k1]
    · rw [ite_eq_left (a1 k1)]
      by_cases k2 : 2 ≤ kd (rd m .rl c)
      · rw [ite_eq_left (a2 k2)]
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  refine wp_ite (fun h1 => ?_) fun h1 => ?_
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_must fun h2 => wp_seq (wp_loop
      (fun m' l => m' = m ∧ l 1 = I ∧ l 2 = rd m .rl c ∧ l 4 = rd m .ip I ∧ l 6 = icount m I ∧ 0 < l 5 ∧
        l 5 ≤ icount m I ∧ ∀ i, 0 < i → i < l 5 → iname m I i ≠ fa (rd m .rl c)) ?_ ?_ ?_))))))))
    all_goals locals
    · exact ⟨trivial, trivial, trivial, trivial, trivial, by decide, h2, fun i h h' => by omega⟩
    · rintro j - m l ⟨rfl, h3, h4, h5, h6, h7, h8, h9⟩ hx
      refine wp_seq (wp_must fun hy => wp_set ?_)
      locals
      have hz : icount m I < 2 ^ 32 := rd_lt m .dw _
      have hp : rd m .ip I < 2 ^ 32 := rd_lt m .ip _
      rw [h6] at hy
      have e1 : (l 5 + 1) % 2 ^ 64 = l 5 + 1 := by omega
      rw [e1]
      refine ⟨trivial, h3, h4, h5, h6, by omega, by omega, fun i h h' => ?_⟩
      by_cases hi : i = l 5
      · subst hi; rw [h4, h5, Nat.mod_eq_of_lt (by omega)] at hx; exact hx
      · exact h9 i h (by omega)
    · rintro m l ⟨rfl, h3, h4, h5, h6, h7, h8, h9⟩ hx
      refine wp_set ?_
      locals
      have hz : icount m I < 2 ^ 32 := rd_lt m .dw _
      have hp : rd m .ip I < 2 ^ 32 := rd_lt m .ip _
      have hq : rd m .il I < 2 ^ 32 := rd_lt m .il _
      rw [h4, h5, Nat.mod_eq_of_lt (by omega)] at hx
      have hx : iname m I (l 5) = fa (rd m .rl c) := Decidable.not_not.mp hx
      rw [h3, Nat.mod_eq_of_lt (by omega)]
      refine ⟨.refl hI, hS _ h7 h8, fun i hi => ?_, fun ν μ hE => ?_⟩
      · rw [e, show kd (rd m .rl c) = 1 from h1, ← hx] at hi
        exact ⟨_, h7, h8, hi⟩
      have := hE _ h7 h8 fun i h h' => hx ▸ h9 i h h'
      rw [e, show kd (rd m .rl c) = 1 from h1, ← hx]
      exact this.symm
  · have h1 : kd (rd m .rl c) ≠ 1 := h1
    refine wp_seq (call_of (S := fun m' r => LStep m m' ∧ r < count m' ∧
      (∀ i, (flev m (fa (rd m .rl c))).Occ i → Has m I i) ∧ ∀ ν μ, Env m I ν μ → (lev m' r).val ν = (flev m (fa (rd m .rl c))).val μ)
      (fun j hj => ih j hj hI hF hS (Nat.lt_trans (a1 h1) hc)) ?_)
    rintro m₁ r₁ ⟨S₁, l₁, o₁, v₁⟩
    refine wp_ite (fun h2 => ?_) fun h2 => ?_
    · have h2 : kd (rd m .rl c) = 0 := h2
      refine call_of (fun j _ => lnode_ok (n := j) S₁.inv (k := 0) (a := r₁) (b := 0) (by decide) (by simp)
        (fun _ => l₁) (by simp) (fun _ => rfl)) ?_
      rintro m₂ r₂ ⟨S₂, l₂, v₂⟩
      refine ⟨S₁.trans S₂, l₂, fun i hi => o₁ i ?_, fun ν μ hE => ?_⟩
      · rw [e, show kd (rd m .rl c) = 0 from h2] at hi; exact hi
      locals
      rw [v₂ ν, e, show kd (rd m .rl c) = 0 from h2]
      exact congrArg (· + 1) (v₁ ν μ hE)
    · have h2 : 2 ≤ kd (rd m .rl c) := by
        have h2 : kd (rd m .rl c) ≠ 0 := h2
        omega
      obtain ⟨F₁, I₁, T₁, H₁, E₁⟩ := keep S₁
      refine wp_seq (call_of (S := fun m' r => LStep m₁ m' ∧ r < count m' ∧
        (∀ i, (flev m₁ (fb (rd m .rl c))).Occ i → Has m₁ I i) ∧ ∀ ν μ, Env m₁ I ν μ → (lev m' r).val ν = (flev m₁ (fb (rd m .rl c))).val μ)
        (fun j hj => ih j hj S₁.inv F₁ I₁ (Nat.lt_trans (a2 h2) hc)) ?_)
      rintro m₂ r₂ ⟨S₂, l₂, o₂, v₂⟩
      refine call_of (fun j _ => lnode_ok (n := j) S₂.inv (k := kd (rd m .rl c)) (a := r₁) (b := r₂) hk4
        (fun h => absurd h h1) (fun _ => Nat.lt_of_lt_of_le l₁ S₂.count) (fun _ => l₂) (fun h => by omega)) ?_
      rintro m₃ r₃ ⟨S₃, l₃, v₃⟩
      have h0 : kd (rd m .rl c) ≠ 0 := by omega
      refine ⟨S₁.trans (S₂.trans S₃), l₃, fun i hi => ?_, fun ν μ hE => ?_⟩
      · rw [T₁] at o₂
        rw [e] at hi
        have : (flev m (fa (rd m .rl c))).Occ i ∨ (flev m (fb (rd m .rl c))).Occ i := by
          unfold mkNode at hi; rw [ite_eq_right h0, ite_eq_right h1] at hi; split at hi <;> exact hi
        exact this.elim (o₁ i) fun h => (H₁ i).mp (o₂ i h)
      locals
      have w₁ := v₁ ν μ hE
      have w₂ := v₂ ν μ (E₁ ν μ hE)
      rw [T₁] at w₂
      rw [v₃ ν, e, S₂.lev _ l₁]
      have h1 : kd (rd m .rl c) ≠ 1 := h1
      by_cases k2 : kd (rd m .rl c) = 2 <;>
        simp only [mkNode, h0, h1, k2, ite_false, ite_true, Nat.reduceEqDiff, Lv.val, w₁, w₂]

theorem start_ok (h : count m = 1)
    (h0 : ∀ c ∈ [Col.ln, .la, .lh, .lo, .lm], ∀ i, rd m c i = 0) : LInv m where
  pos := by omega
  good c hc := by
    have : c = 0 := by omega
    subst this
    refine ⟨fun h => absurd rfl h, fun i hi => ?_, fun _ => h0 _ (by simp) _, ?_⟩
    · rw [lev, tr_zero] at hi; exact hi.elim
    · rw [h0 _ (by simp), lev, tr_zero]; rfl
  slot i := by rw [h0 _ (by simp)]; omega
  memo i hi := absurd (h0 _ (by simp) i) hi

end Soulgem.R.Levels
