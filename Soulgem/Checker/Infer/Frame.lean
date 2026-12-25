module

public import Soulgem.Checker.Evaluate.R

@[expose] public section

namespace Soulgem.R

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

def Out.mem : Out → Option Mem
  | .go m _ | .stop m => some m
  | .none => .none

theorem spares_exec {S : List Fn} (hS : Spares P S cs gs) (n : Nat) (s : Stmt)
    (h1 : s.spares cs gs = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    ∀ m' ∈ (s.exec P n m l).mem, Apart cs gs m m' := by
  have h := wp_spares hS h1 h2 (n := n) (m := m) (l := l)
  unfold wp at h
  split at h <;> next e => rw [e]; rintro _ ⟨⟩ <;> exact h

theorem spares_fn {S : List Fn} (hS : Spares P S cs gs) {f : Fn} (hf : f ∈ S) {n : Nat} {l : Loc} :
    ∀ m' ∈ ((P f).exec P n m l).mem, Apart cs gs m m' :=
  spares_exec hS n _ (hS f hf).1 (hS f hf).2 m l

def reach (P : Fn → Stmt) (n : Nat) (S : List Fn) : List Fn := go n S S where
  go : Nat → List Fn → List Fn → List Fn
    | 0, S, _ => S
    | n + 1, S, new =>
      let next := (new.flatMap fun f => (P f).calls).eraseDups.filter (!S.contains ·)
      go n (S ++ next) next

end Soulgem.R
