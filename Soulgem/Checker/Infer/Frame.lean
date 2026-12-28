module

public import Soulgem.Checker.Evaluate.R

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

deriving instance DecidableEq for Exp, Cnd, Stmt

def Stmt.spares (cs : List Col) (gs : List Nat) : Stmt → Bool := all fun
  | store .gl (.lit i) _ => i < 2 ^ 32 && !gs.contains i
  | store .gl _ _ => gs.isEmpty
  | store c _ _ => !cs.contains c
  | _ => true

def Apart (cs : List Col) (gs : List Nat) (m m' : Mem) : Prop :=
  (∀ c ∈ cs, c ≠ .gl → ∀ i, rd m' c i = rd m c i) ∧ ∀ i ∈ gs, i < 2 ^ 32 → rd m' .gl i = rd m .gl i

variable {cs : List Col} {gs : List Nat} {m m' m'' : Mem} {P : Fn → Stmt}

theorem Apart.refl (m : Mem) : Apart cs gs m m := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Apart.trans (h : Apart cs gs m m') (h' : Apart cs gs m' m'') : Apart cs gs m m'' :=
  ⟨fun c hc hg i => (h'.1 c hc hg i).trans (h.1 c hc hg i), fun i hi hl => (h'.2 i hi hl).trans (h.2 i hi hl)⟩

theorem apart_wr {c : Col} {i v : Nat} (h1 : c ≠ .gl → c ∉ cs) (h2 : c = .gl → ∀ j ∈ gs, j < 2 ^ 32 → j ≠ i % 2 ^ 32) :
    Apart cs gs m (wr m c i v) := by
  refine ⟨fun c' hc hg j => ?_, fun j hj hl => ?_⟩
  · by_cases e : c' = c
    · subst e; exact absurd hc (h1 hg)
    · exact rd_wr_col e m i v j
  · by_cases e : c = .gl
    · subst e; exact rd_wr_ne m _ v (by rw [Nat.mod_eq_of_lt hl]; exact h2 rfl j hj hl)
    · exact rd_wr_col (Ne.symm e) m i v j

def Spares (P : Fn → Stmt) (S : List Fn) (cs : List Col) (gs : List Nat) : Prop :=
  ∀ f ∈ S, (P f).spares cs gs = true ∧ ∀ g ∈ (P f).calls, g ∈ S

instance (S : List Fn) : Decidable (Spares P S cs gs) := by unfold Spares; infer_instance

theorem wp_spares {S : List Fn} (hS : Spares P S cs gs) {n : Nat} {s : Stmt} (h1 : s.spares cs gs = true) (h2 : ∀ g ∈ s.calls, g ∈ S) {l : Loc} :
    wp P (Apart cs gs m) n s (fun m' _ => Apart cs gs m m') m l := by
  refine wp_calls hS (fun {c i e _ _} h j => j.trans (apart_wr (fun hg hc => ?_) fun hg k hk _ e => ?_)) id h1 h2 (.refl m)
  · cases c <;> simp_all
  · subst hg
    cases i with
    | lit k' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rw [Exp.eval, Nat.mod_eq_of_lt h.1] at e; exact h.2 (e ▸ hk)
    | _ => simp only [List.isEmpty_iff] at h; subst h; cases hk

theorem spares_exec {S : List Fn} (hS : Spares P S cs gs) (n : Nat) (s : Stmt)
    (h1 : s.spares cs gs = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    ∀ m' ∈ (s.exec P n m l).mem, Apart cs gs m m' := wp_mem.1 (wp_spares hS h1 h2)

theorem spares_fn {S : List Fn} (hS : Spares P S cs gs) {f : Fn} (hf : f ∈ S) {n : Nat} {l : Loc} :
    ∀ m' ∈ ((P f).exec P n m l).mem, Apart cs gs m m' :=
  spares_exec hS n _ (hS f hf).1 (hS f hf).2 m l

def Stmt.plain : Stmt → Bool := all fun
  | store .. | call .. => false
  | _ => true

theorem plain_exec (n : Nat) (s : Stmt) (h : s.plain = true) (m : Mem) (l : Loc) : ∀ m' ∈ (s.exec P n m l).mem, m' = m :=
  wp_mem.1 (wp_all (J := fun m' _ => m' = m) (fun _ j => j) (fun h _ => (Bool.false_ne_true h).elim)
    (fun _ _ _ _ _ _ _ _ h _ => (Bool.false_ne_true h).elim) (fun _ j => j) h rfl)

def Stmt.noEnd : Stmt → Bool := all fun
  | refuse | call .. => false
  | _ => true

theorem wp_noEnd {I : Mem → Prop} {Q : Mem → Loc → Prop} {n : Nat} {s : Stmt} {l : Loc} (hs : s.noEnd = true) (h : wp P (fun _ => True) n s Q m l) :
    wp P I n s Q m l :=
  wp_mono (wp_and (wp_all (J := fun _ _ => True) (fun _ j => j) (fun _ j => j) (fun _ _ _ _ _ _ _ _ h _ => (Bool.false_ne_true h).elim)
    (fun h _ => (Bool.false_ne_true h).elim) hs trivial) h) fun _ _ q => q.2

theorem noEnd_exec {n : Nat} {s : Stmt} {l : Loc} (h : s.noEnd = true) : s.exec P n m l ≠ .stop m' := fun e => by
  have := wp_noEnd (P := P) (I := fun _ => False) (n := n) (m := m) (l := l) h wp_top
  unfold wp at this; rwa [e] at this

/-- When the statement refuses, only parts that pass `q` have run. -/
def Stmt.ends (q : Stmt → Bool) (s : Stmt) : Bool := q s || s.noEnd || match s with
  | seq s t => q s && t.ends q || s.ends q && t.noEnd
  | ite _ s t => s.ends q && t.ends q
  | _ => false

theorem ends_stop {q : Stmt → Bool} {S : List Fn} {R : Mem → Mem → Prop} (ht : ∀ {m m' m''}, R m m' → R m' m'' → R m m'')
    (hq : ∀ n s, q s = true → (∀ g ∈ s.calls, g ∈ S) → ∀ m l, ∀ m' ∈ (s.exec P n m l).mem, R m m') {n : Nat} {s : Stmt} {l : Loc}
    (h : s.ends q = true) (hc : ∀ g ∈ s.calls, g ∈ S) (e : s.exec P n m l = .stop m') : R m m' := by
  cases n with
  | zero => cases e
  | succ n =>
    induction s generalizing m l <;> simp only [Stmt.ends, Bool.or_eq_true, Bool.and_eq_true] at h <;> rcases h with (h | h) | h <;>
      first | exact hq _ _ h hc _ _ _ (by rw [e]; rfl) | exact absurd e (noEnd_exec h) | exact (Bool.false_ne_true h).elim | skip
    case ite.inr hs ht' =>
      simp only [Stmt.calls, List.mem_append] at hc
      simp only [Stmt.exec, Stmt.step] at e hs ht'
      split at e
      · exact hs h.1 (fun g hg => hc g (.inl hg)) e
      · exact ht' h.2 (fun g hg => hc g (.inr hg)) e
    case seq.inr s t hs ht' =>
      simp only [Stmt.calls, List.mem_append] at hc
      have a := fun h => hq (n + 1) s h (fun g hg => hc g (.inl hg)) m l
      have b := fun h m₁ l₁ => noEnd_exec (P := P) (n := n + 1) (m := m₁) (m' := m') (l := l₁) (s := t) h
      simp only [Stmt.exec, Stmt.step] at e hs ht' a b
      cases e' : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ =>
        rw [e'] at e a
        exact h.elim (fun h => ht (a h.1 m₁ rfl) (ht' h.2 (fun g hg => hc g (.inr hg)) e)) fun h => absurd e (b h.2 _ _)
      | stop m₁ =>
        rw [e'] at e a; cases e
        exact h.elim (fun h => a h.1 _ rfl) fun h => hs h.1 (fun g hg => hc g (.inl hg)) e'
      | none => rw [e'] at e; cases e

end Soulgem.R
