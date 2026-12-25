module

public import Soulgem.Theory.Typing.Rules

/-! Terms put in the place of open variables, and numbers as terms. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {ℓ n : Nat}

namespace Tree

def sub (s : Nat × Tree → Tree) : Tree → Tree
  | atom k A => s (k, A)
  | bvar i => bvar i
  | sort l => sort l
  | const c ls => const c ls
  | lit l => lit l
  | app f a => app (f.sub s) (a.sub s)
  | lam A b => lam (A.sub s) (b.sub s)
  | pi A b => pi (A.sub s) (b.sub s)
  | letE A v b => letE (A.sub s) (v.sub s) (b.sub s)
  | proj S i e => proj S i (e.sub s)

theorem atoms_sub {s : Nat × Tree → Tree} {t : Tree} {y : Nat × Tree} (h : y ∈ (t.sub s).atoms) :
    ∃ x ∈ t.atoms, y ∈ (s x).atoms := by
  induction t with
  | atom k A => exact ⟨(k, A), .inl rfl, h⟩
  | bvar | sort | const | lit => cases h
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    rcases h with h | h
    · obtain ⟨x, h1, h2⟩ := hf h; exact ⟨x, .inl h1, h2⟩
    · obtain ⟨x, h1, h2⟩ := ha h; exact ⟨x, .inr h1, h2⟩
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · obtain ⟨x, h1, h2⟩ := hA h; exact ⟨x, .inl (.inl h1), h2⟩
    · obtain ⟨x, h1, h2⟩ := hv h; exact ⟨x, .inl (.inr h1), h2⟩
    · obtain ⟨x, h1, h2⟩ := hb h; exact ⟨x, .inr h1, h2⟩
  | proj S i e he => exact he h

end Tree

theorem go_sub (I : Interp ζ ℓ) (t : Tree) (s : Nat × Tree → Tree) (val v : Val ζ ℓ n)
    (bv : List (Expr ζ ℓ n)) (h : ∀ x ∈ t.atoms, ∃ e, go I val [] (s x) = some e ∧ v x = some e) :
    go I val bv (t.sub s) = go I v bv t := by
  have up : ∀ {n} {val v : Val ζ ℓ n} {x}, (∃ e, go I val [] (s x) = some e ∧ v x = some e) →
      ∃ e, go I val.up [] (s x) = some e ∧ v.up x = some e := by
    rintro n val v x ⟨e, h1, h2⟩
    exact ⟨e.wk, by simpa [h1] using go_wk I (s x) val [], by simp [Val.up, h2]⟩
  induction t generalizing n with
  | atom k A =>
    obtain ⟨e, h1, h2⟩ := h (k, A) (.inl rfl)
    exact (go_append I _ val [] bv e h1).trans h2.symm
  | bvar | sort | const | lit => rfl
  | app f a hf ha =>
    simp only [Tree.sub, go, hf _ _ _ fun x hx => h x (.inl hx), ha _ _ _ fun x hx => h x (.inr hx)]
  | lam A b hA hb | pi A b hA hb =>
    simp only [Tree.sub, go, hA _ _ _ fun x hx => h x (.inl hx),
      hb _ _ _ fun x hx => up (h x (.inr hx))]
  | letE A u b hA hu hb =>
    simp only [Tree.sub, go, hA _ _ _ fun x hx => h x (.inl (.inl hx)),
      hu _ _ _ fun x hx => h x (.inl (.inr hx)), hb _ _ _ fun x hx => up (h x (.inr hx))]
  | proj S i e he => simp only [Tree.sub, go, he _ _ _ h]

def World.at (w : World B) (s : Nat × Tree → Tree) : World B :=
  { w with val := fun x => w.tr (s x) }

namespace Tree

theorem sub_closed {s : Nat × Tree → Tree} {t : Tree} (h : t.atoms = ∅) : t.sub s = t := by
  induction t with
  | atom k A => simp [atoms] at h
  | bvar | sort | const | lit => rfl
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    simp only [atoms, Set.union_empty_iff] at h
    simp [sub, hf h.1, ha h.2]
  | letE A v b hA hv hb =>
    simp only [atoms, Set.union_empty_iff] at h
    simp [sub, hA h.1.1, hv h.1.2, hb h.2]
  | proj S i e he => simp [sub, he h]

abbrev nat : Tree := .const `Nat []
abbrev zero : Tree := .const `Nat.zero []
abbrev succ (t : Tree) : Tree := .app (.const `Nat.succ []) t
abbrev num (k : Nat) : Tree := .lit (.nat k)
abbrev app₂ (f a b : Tree) : Tree := .app (.app f a) b
abbrev x : Tree := .atom 0 nat
abbrev y : Tree := .atom 1 nat

end Tree

open Tree

namespace RecCert

theorem num_consts (Φ : Table) (k : Nat) :
    (num k).consts Φ ⊆ {Φ.home `Nat.zero, Φ.home `Nat.succ} := by
  have h : (natTree k).lits = ∅ := by induction k <;> simp_all [natTree, Tree.lits]
  rw [lit_consts Φ (.nat k) h]
  change (natTree k).consts Φ ⊆ _
  clear h
  induction k with
  | zero => simp [natTree, Tree.consts]
  | succ k ih => simp [natTree, Tree.consts, Set.insert_subset_iff, ih]

end RecCert

end Soulgem
