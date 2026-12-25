import Soulgem.Checker.Evaluate.R

/-! `Ev P s m l r`: the statement can end with `r`, for some fuel. -/

namespace Soulgem.C

open R (Exp Cnd Stmt Fn Mem Loc Col Out)

variable {P : Fn → Stmt}

theorem step_mono {f g : Stmt → Mem → Loc → Out} (h : ∀ s m l, f s m l ≠ .none → g s m l = f s m l) (s : Stmt) :
    ∀ m l, s.step P f m l ≠ .none → s.step P g m l = s.step P f m l := by
  induction s with
  | skip | refuse | set | store => intros; rfl
  | seq s t ihs iht =>
    intro m l hn
    simp only [Stmt.step] at hn ⊢
    cases e : s.step P f m l with
    | none => simp [e] at hn
    | stop m' => rw [ihs m l (by simp [e]), e]
    | go m' l' => rw [ihs m l (by simp [e]), e]; simp only [e] at hn; exact iht _ _ hn
  | ite c s t ihs iht =>
    intro m l hn
    simp only [Stmt.step] at hn ⊢
    split at hn
    · next h => simp only [h, ite_true]; exact ihs _ _ hn
    · next h => simp only [h, ite_false]; exact iht _ _ hn
  | loop c s ihs =>
    intro m l hn
    simp only [Stmt.step] at hn ⊢
    split at hn
    · next hc =>
      simp only [hc, ite_true]
      cases e : s.step P f m l with
      | none => simp [e] at hn
      | stop m' => rw [ihs m l (by simp [e]), e]
      | go m' l' => rw [ihs m l (by simp [e]), e]; simp only [e] at hn; exact h _ _ _ hn
    · next hc => simp only [hc, ite_false]
  | call x g' as =>
    intro m l hn
    simp only [Stmt.step] at hn ⊢
    cases e : f (P g') m (R.args (as.map (·.eval m l))) with
    | none => simp [e] at hn
    | _ => rw [h _ _ _ (by simp [e]), e]

theorem exec_succ (k : Nat) : ∀ s m l, Stmt.exec P k s m l ≠ .none → Stmt.exec P (k + 1) s m l = Stmt.exec P k s m l := by
  induction k with
  | zero => intro s m l h; simp [Stmt.exec] at h
  | succ k ih => intro s m l h; exact step_mono ih s m l h

theorem exec_le {k k' : Nat} (hk : k ≤ k') {s m l} (h : Stmt.exec P k s m l ≠ .none) :
    Stmt.exec P k' s m l = Stmt.exec P k s m l := by
  induction hk with
  | refl => rfl
  | step _ ih => rw [← ih]; exact exec_succ _ _ _ _ (by rw [ih]; exact h)

def Ev (P : Fn → Stmt) (s : Stmt) (m : Mem) (l : Loc) (r : Out) : Prop := r ≠ .none ∧ ∃ k, s.exec P k m l = r

variable {s t : Stmt} {m m' : Mem} {l l' : Loc} {r : Out} {c : Cnd}

theorem Ev.skip : Ev P .skip m l (.go m l) := ⟨nofun, 1, rfl⟩
theorem Ev.refuse : Ev P .refuse m l (.stop m) := ⟨nofun, 1, rfl⟩
theorem Ev.set {x e} : Ev P (.set x e) m l (.go m (R.set l x (e.eval m l))) := ⟨nofun, 1, rfl⟩
theorem Ev.store {c i e} : Ev P (.store c i e) m l (.go (R.wr m c (i.eval m l) (e.eval m l)) l) := ⟨nofun, 1, rfl⟩

theorem exec_ne {k : Nat} (h : Stmt.exec P k s m l = r) (hr : r ≠ .none) : ∃ j, k = j + 1 := by
  cases k with
  | zero => exact absurd h.symm hr
  | succ j => exact ⟨j, rfl⟩

theorem Ev.seq (h : Ev P s m l (.go m' l')) (h' : Ev P t m' l' r) : Ev P (.seq s t) m l r := by
  obtain ⟨-, k, h⟩ := h; obtain ⟨hr, k', h'⟩ := h'
  have h1 := exec_le (Nat.le_max_left k k') (by rw [h]; nofun)
  have h2 := exec_le (Nat.le_max_right k k') (by rw [h']; exact hr)
  rw [h] at h1; rw [h'] at h2
  refine ⟨hr, max k k' + 1, ?_⟩
  have h1' := exec_succ _ _ _ _ (by rw [h1]; nofun); have h2' := exec_succ _ _ _ _ (by rw [h2]; exact hr)
  rw [h1] at h1'; rw [h2] at h2'
  simp only [Stmt.exec, Stmt.step] at h1' h2' ⊢
  rw [h1']; exact h2'

theorem Ev.seq_stop (h : Ev P s m l (.stop m')) : Ev P (.seq s t) m l (.stop m') := by
  obtain ⟨-, k, h⟩ := h
  obtain ⟨k, rfl⟩ := exec_ne h nofun
  exact ⟨nofun, k + 1, by simp only [Stmt.exec, Stmt.step] at h ⊢; rw [h]⟩

theorem Ev.yes (hc : c.holds m l) (h : Ev P s m l r) : Ev P (.ite c s t) m l r := by
  obtain ⟨hr, k, h⟩ := h
  obtain ⟨k, rfl⟩ := exec_ne h hr
  exact ⟨hr, k + 1, by simp only [Stmt.exec, Stmt.step, hc, ite_true] at h ⊢; exact h⟩

theorem Ev.no (hc : ¬ c.holds m l) (h : Ev P t m l r) : Ev P (.ite c s t) m l r := by
  obtain ⟨hr, k, h⟩ := h
  obtain ⟨k, rfl⟩ := exec_ne h hr
  exact ⟨hr, k + 1, by simp only [Stmt.exec, Stmt.step, hc, ite_false] at h ⊢; exact h⟩

theorem Ev.loop_end (hc : ¬ c.holds m l) : Ev P (.loop c s) m l (.go m l) :=
  ⟨nofun, 1, by simp only [Stmt.exec, Stmt.step, hc, ite_false]⟩

theorem Ev.loop_go (hc : c.holds m l) (h : Ev P s m l (.go m' l')) (h' : Ev P (.loop c s) m' l' r) :
    Ev P (.loop c s) m l r := by
  obtain ⟨-, k, h⟩ := h; obtain ⟨hr, k', h'⟩ := h'
  have h1 := exec_le (Nat.le_succ_of_le (Nat.le_max_left k k')) (by rw [h]; nofun)
  have h2 := exec_le (Nat.le_max_right k k') (by rw [h']; exact hr)
  rw [h] at h1; rw [h'] at h2
  refine ⟨hr, max k k' + 1, ?_⟩
  simp only [Stmt.exec, Stmt.step, hc, ite_true] at h1 h2 ⊢
  rw [h1]; exact h2

theorem Ev.loop_stop (hc : c.holds m l) (h : Ev P s m l (.stop m')) : Ev P (.loop c s) m l (.stop m') := by
  obtain ⟨-, k, h⟩ := h
  obtain ⟨k, rfl⟩ := exec_ne h nofun
  exact ⟨nofun, k + 1, by simp only [Stmt.exec, Stmt.step, hc, ite_true] at h ⊢; rw [h]⟩

theorem Ev.call {x f as} (h : Ev P (P f) m (R.args (as.map (·.eval m l))) (.go m' l')) :
    Ev P (.call x f as) m l (.go m' (R.set l x (l' 0))) := by
  obtain ⟨-, k, h⟩ := h
  exact ⟨nofun, k + 1, by simp only [Stmt.exec, Stmt.step]; rw [h]⟩

theorem Ev.call_stop {x f as} (h : Ev P (P f) m (R.args (as.map (·.eval m l))) (.stop m')) :
    Ev P (.call x f as) m l (.stop m') := by
  obtain ⟨-, k, h⟩ := h
  exact ⟨nofun, k + 1, by simp only [Stmt.exec, Stmt.step]; rw [h]⟩

end Soulgem.C
