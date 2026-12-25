module

public import Soulgem.Theory.Typing.Rules

/-! Closing a raw term over an environment. -/

@[expose] public section

namespace Soulgem.Tree

def reads : Tree → Nat → Prop
  | atom _ _, _ | sort _, _ | const _ _, _ | lit _, _ => False
  | bvar i, j => i = j
  | app f a, j => f.reads j ∨ a.reads j
  | lam A b, j | pi A b, j => A.reads j ∨ b.reads (j + 1)
  | letE A v b, j => A.reads j ∨ v.reads j ∨ b.reads (j + 1)
  | proj _ _ e, j => e.reads j

def close (ρ : Nat → Tree) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | d, bvar i => if i < d then bvar i else ρ (i - d)
  | _, sort l => sort l
  | _, const c ls => const c ls
  | d, app f a => app (close ρ d f) (close ρ d a)
  | d, lam A b => lam (close ρ d A) (close ρ (d + 1) b)
  | d, pi A b => pi (close ρ d A) (close ρ (d + 1) b)
  | d, letE A v b => letE (close ρ d A) (close ρ d v) (close ρ (d + 1) b)
  | d, proj S i e => proj S i (close ρ d e)
  | _, lit l => lit l

def Closed (t : Tree) : Prop := ∀ j, ¬ t.reads j

def push (a : Tree) (ρ : Nat → Tree) : Nat → Tree
  | 0 => a
  | j + 1 => ρ j

theorem reads_instL (ps ls) (t : Tree) (j : Nat) : (t.instL ps ls).reads j ↔ t.reads j := by
  induction t generalizing j <;> simp_all [instL, reads]

theorem close_congr {ρ σ : Nat → Tree} (t : Tree) (d : Nat)
    (h : ∀ j, t.reads (d + j) → ρ j = σ j) : close ρ d t = close σ d t := by
  induction t generalizing d with
  | bvar i =>
    simp only [close]
    split
    · rfl
    · exact h _ (by simp only [reads]; omega)
  | atom | sort | const | lit => rfl
  | app f a hf ha => simp only [close, hf d fun j h' => h j (.inl h'), ha d fun j h' => h j (.inr h')]
  | lam A b hA hb | pi A b hA hb =>
    simp only [close, hA d fun j h' => h j (.inl h'),
      hb (d + 1) fun j h' => h j (.inr (by rwa [Nat.add_right_comm] at h'))]
  | letE A v b hA hv hb =>
    simp only [close, hA d fun j h' => h j (.inl h'), hv d fun j h' => h j (.inr (.inl h')),
      hb (d + 1) fun j h' => h j (.inr (.inr (by rwa [Nat.add_right_comm] at h')))]
  | proj S i e he => simp only [close, he d h]

theorem reads_close {ρ : Nat → Tree} (hρ : ∀ j, (ρ j).Closed) (t : Tree) (d j : Nat)
    (h : (close ρ d t).reads j) : j < d := by
  induction t generalizing d j with
  | bvar i =>
    simp only [close] at h
    split at h
    · simp only [reads] at h; omega
    · exact absurd h (hρ _ _)
  | atom | sort | const | lit => exact h.elim
  | app f a hf ha => exact h.elim (hf d j) (ha d j)
  | lam A b hA hb | pi A b hA hb =>
    exact h.elim (hA d j) fun h => by have := hb (d + 1) (j + 1) h; omega
  | letE A v b hA hv hb =>
    exact h.elim (hA d j) fun h => h.elim (hv d j) fun h => by have := hb (d + 1) (j + 1) h; omega
  | proj S i e he => exact he d j h

theorem under {b : Tree} {d : Nat} {p : Nat → Prop} (h : ∀ j, p j → j < d)
    (hb : ∀ j, b.reads (j + 1) → p j) : ∀ j, b.reads j → j < d + 1 := by
  rintro (_ | j) h'
  · omega
  · exact Nat.succ_lt_succ (h j (hb j h'))

theorem instAt_of_reads (a t : Tree) (d : Nat) (h : ∀ j, t.reads j → j < d) : instAt a d t = t := by
  induction t generalizing d with
  | bvar i => have := h i rfl; simp [instAt, Nat.ne_of_lt this, Nat.not_lt.mpr (Nat.le_of_lt this)]
  | atom | sort | const | lit => rfl
  | app f x hf hx => simp only [instAt, hf d fun j h' => h j (.inl h'), hx d fun j h' => h j (.inr h')]
  | lam A b hA hb | pi A b hA hb =>
    simp only [instAt, hA d fun j h' => h j (.inl h'), hb (d + 1) (under h fun j => .inr)]
  | letE A v b hA hv hb =>
    simp only [instAt, hA d fun j h' => h j (.inl h'), hv d fun j h' => h j (.inr (.inl h')),
      hb (d + 1) (under h fun j h' => .inr (.inr h'))]
  | proj S i e he => simp only [instAt, he d h]

theorem close_closed (ρ : Nat → Tree) (t : Tree) (d : Nat) (h : ∀ j, t.reads j → j < d) :
    close ρ d t = t := by
  induction t generalizing d with
  | bvar i => simp [close, h i rfl]
  | atom | sort | const | lit => rfl
  | app f x hf hx => simp only [close, hf d fun j h' => h j (.inl h'), hx d fun j h' => h j (.inr h')]
  | lam A b hA hb | pi A b hA hb =>
    simp only [close, hA d fun j h' => h j (.inl h'), hb (d + 1) (under h fun j => .inr)]
  | letE A v b hA hv hb =>
    simp only [close, hA d fun j h' => h j (.inl h'), hv d fun j h' => h j (.inr (.inl h')),
      hb (d + 1) (under h fun j h' => .inr (.inr h'))]
  | proj S i e he => simp only [close, he d h]

theorem inst_close {ρ : Nat → Tree} (hρ : ∀ j, (ρ j).Closed) (a t : Tree) :
    (close ρ 1 t).inst a = close (push a ρ) 0 t := by
  suffices ∀ d, instAt a d (close ρ (d + 1) t) = close (fun j => push a ρ j) d t from this 0
  induction t with
  | bvar i =>
    intro d
    simp only [close]
    by_cases h1 : i < d
    · simp [h1, Nat.lt_succ_of_lt h1, instAt, Nat.ne_of_lt h1, Nat.not_lt.mpr (Nat.le_of_lt h1)]
    · by_cases h2 : i = d
      · subst h2; simp [instAt, push]
      · have e : i - d = (i - (d + 1)) + 1 := by omega
        simp only [show ¬ i < d + 1 by omega, h1, ite_false, e, push]
        exact instAt_of_reads a _ d fun j h => absurd h (hρ _ _)
  | atom | sort | const | lit => intro d; rfl
  | app f x hf hx => intro d; simp only [close, instAt, hf, hx]
  | lam A b hA hb | pi A b hA hb => intro d; simp only [close, instAt, hA, hb]
  | letE A v b hA hv hb => intro d; simp only [close, instAt, hA, hv, hb]
  | proj S i e he => intro d; simp only [close, instAt, he]

theorem atoms_close {ρ : Nat → Tree} (t : Tree) (d : Nat) (x) (h : x ∈ (close ρ d t).atoms) :
    x ∈ t.atoms ∨ ∃ j, x ∈ (ρ j).atoms := by
  induction t generalizing d with
  | bvar i =>
    simp only [close] at h
    split at h
    · exact .inl h
    · exact .inr ⟨_, h⟩
  | atom | sort | const | lit => exact .inl h
  | app f a hf ha => exact h.elim (fun h => (hf d h).imp .inl id) (fun h => (ha d h).imp .inr id)
  | lam A b hA hb | pi A b hA hb =>
    exact h.elim (fun h => (hA d h).imp .inl id) (fun h => (hb _ h).imp .inr id)
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · exact (hA d h).imp (.inl ∘ .inl) id
    · exact (hv d h).imp (.inl ∘ .inr) id
    · exact (hb _ h).imp .inr id
  | proj S i e he => exact he d h

theorem mem_atoms_apps {x} (as : List Tree) (h : Tree) (hx : x ∈ (h.apps as).atoms) :
    x ∈ h.atoms ∨ ∃ a ∈ as, x ∈ a.atoms := by
  induction as generalizing h with
  | nil => exact .inl hx
  | cons a as ih =>
    rcases ih _ hx with (h | h) | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr ⟨a, by simp, h⟩
    · exact .inr ⟨b, by simp [hb], h⟩

theorem reads_apps {j} (as : List Tree) (h : Tree) (hx : (h.apps as).reads j) :
    h.reads j ∨ ∃ a ∈ as, a.reads j := by
  induction as generalizing h with
  | nil => exact .inl hx
  | cons a as ih =>
    rcases ih _ hx with (h | h) | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr ⟨a, by simp, h⟩
    · exact .inr ⟨b, by simp [hb], h⟩

theorem atoms_bound (t : Tree) : ∃ n, ∀ k A, (k, A) ∈ t.atoms → k < n := by
  induction t with
  | atom k A h =>
    obtain ⟨n, h⟩ := h
    refine ⟨max (k + 1) n, fun j C hj => ?_⟩
    rcases hj with hj | hj
    · cases hj; omega
    · have := h j C hj; omega
  | bvar | sort | const | lit => exact ⟨0, fun _ _ h => h.elim⟩
  | app f a hf ha =>
    obtain ⟨⟨n, h1⟩, m, h2⟩ := And.intro hf ha
    exact ⟨max n m, fun j C hj => hj.elim (fun h => by have := h1 j C h; omega)
      fun h => by have := h2 j C h; omega⟩
  | lam A b hf ha | pi A b hf ha =>
    obtain ⟨⟨n, h1⟩, m, h2⟩ := And.intro hf ha
    exact ⟨max n m, fun j C hj => hj.elim (fun h => by have := h1 j C h; omega)
      fun h => by have := h2 j C h; omega⟩
  | letE A v b hA hv hb =>
    obtain ⟨⟨n, h1⟩, ⟨m, h2⟩, r, h3⟩ := And.intro hA (And.intro hv hb)
    exact ⟨max n (max m r), fun j C hj => hj.elim (fun hj => hj.elim
      (fun h => by have := h1 j C h; omega) fun h => by have := h2 j C h; omega)
      fun h => by have := h3 j C h; omega⟩
  | proj S i e he => exact he

theorem exists_fresh (A s t : Tree) : ∃ k, (k, A) ∉ s.atoms ∧ (k, A) ∉ t.atoms := by
  obtain ⟨n, h1⟩ := s.atoms_bound
  obtain ⟨m, h2⟩ := t.atoms_bound
  exact ⟨max n m, fun h => by have := h1 _ _ h; omega, fun h => by have := h2 _ _ h; omega⟩

end Soulgem.Tree
