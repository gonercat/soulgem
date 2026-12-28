module

public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat}

theorem scope_ok : ScopeSpec B (prog X) n := by
  intro m G k v E I hI hk hv
  refine wp_seq (wp_set (wp_ite (fun ⟨h1, h2⟩ => wp_set ?_) fun _ => ?_))
  · evloc at *
    generalize Exp.eval _ _ (hashRow _) = i at *
    refine ⟨G, .refl hI, ?_⟩
    have := (hI.scopes i).2 E I (h1 ▸ hk)
    rwa [h2] at this
  · refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, _⟩ => ?_)))
    repeat step
    evloc at *
    have hs := hI.ser
    have e : (R.ser m + 1) % 2 ^ 64 = R.ser m + 1 := by omega
    rw [e] at *
    generalize Exp.eval _ _ (hashRow _) = i at *
    obtain ⟨h0, h3, h4⟩ := hI.hist _ _ hk
    generalize hm : wr _ .ss i _ = m'
    have q : ∀ c, c ∉ [Col.gl, .sp, .sv, .ss] → ∀ i, rd m' c i = rd m c i := by
      subst hm; intro c hc j; simp only [List.mem_cons, not_or] at hc; simp [rd_wr, hc]
    have g : ∀ i < 2 ^ 32, i ≠ 2 → rd m' .gl i = rd m .gl i := by
      subst hm; intro i h1 h2; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
      rw [ite_eq_right (by omega)]
    have g2 : ser m' = ser m + 1 := by
      have hs : rd m .gl 2 < 2 ^ 32 := hs
      show rd m' .gl 2 = rd m .gl 2 + 1
      subst hm; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and, ite_true, Col.size]
      exact Nat.mod_eq_of_lt (by omega)
    have t : ∀ {j x}, G.hist j = some x → G.add (ser m + 1) 1 (fun _ => pushN v E) I j = some x :=
      fun h => Ghost.add_old h (by have := (hI.hist _ _ h).2.1; omega)
    have t' : G.add (ser m + 1) 1 (fun _ => pushN v E) I (ser m + 1) = some (pushN v E, I) :=
      Ghost.add_new (i := 0) (by decide)
    have S := table_step hI (m' := m') t (fun c hc => q c (by cols)) g
      (fun j x h => ?_) (by omega) (fun j => ?_) (fun j _ => .inl (q _ (by decide) j))
      (fun j => .inl fun c hc => q c (by cols) j) (fun j _ _ => q _ (by decide) j)
    · exact ⟨_, fun F => ⟨S.1, S.2, fun _ _ => q _ (by decide) _, fun _ _ => q _ (by decide) _,
        g 3 (by decide) (by decide), g 4 (by decide) (by decide)⟩, t'⟩
    · unfold Ghost.add at h
      split at h
      · cases h; exact .inr ⟨by omega, by omega, h4⟩
      · exact .inl h
    · by_cases hj : j % 2 ^ 32 = i % 2 ^ 32
      · refine .inr ?_
        have : rd m' .sp j = k ∧ rd m' .sv j = v ∧ rd m' .ss j = ser m + 1 := by
          have hk : k < 2 ^ 32 := by omega
          subst hm
          refine ⟨?_, ?_, ?_⟩
          · rw [rd_wr_col (by decide), rd_wr_col (by decide), rd_wr, ite_eq_left ⟨rfl, hj⟩]; exact Nat.mod_eq_of_lt hk
          · rw [rd_wr_col (by decide), rd_wr, ite_eq_left ⟨rfl, hj⟩]; exact Nat.mod_eq_of_lt hv
          · rw [rd_wr, ite_eq_left ⟨rfl, hj⟩]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
        obtain ⟨a, b, c⟩ := this
        unfold ScopeOk; rw [a, b, c]
        refine ⟨by omega, fun E' I' hx => ?_⟩
        cases (t hk).symm.trans hx; exact t'
      · refine .inl fun c hc => ?_
        subst hm; simp only [rd_wr, hj, and_false, ite_false]
        rw [ite_eq_right]; rintro ⟨rfl, -⟩; simp at hc

end Soulgem.R
