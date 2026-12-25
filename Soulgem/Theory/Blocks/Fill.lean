module

public import Soulgem.Theory.Typing.Laws

/-! Simultaneous substitution in raw terms, for level parameters, open variables and bound variables. -/

@[expose] public section

namespace Soulgem

open Metalean

/-- `f` replaces open variables, `σ` bound ones from `k`, `ls` level parameters; terms closed. -/
def Tree.fill (ps : List Name) (ls : List RawLevel) (f : Nat × Tree → Option Tree) (σ : List Tree) : Nat → Tree → Tree
  | k, bvar i => if i < k then bvar i else (σ[i - k]?).getD (bvar i)
  | _, atom j A => (f (j, A)).getD (atom j A)
  | _, sort l => sort (l.subst ps ls)
  | _, const c us => const c (us.map (·.subst ps ls))
  | _, lit l => lit l
  | k, app a b => app (a.fill ps ls f σ k) (b.fill ps ls f σ k)
  | k, lam A b => lam (A.fill ps ls f σ k) (b.fill ps ls f σ (k + 1))
  | k, pi A b => pi (A.fill ps ls f σ k) (b.fill ps ls f σ (k + 1))
  | k, letE A v b => letE (A.fill ps ls f σ k) (v.fill ps ls f σ k) (b.fill ps ls f σ (k + 1))
  | k, proj S i e => proj S i (e.fill ps ls f σ k)

variable {ζ₁ ζ₂ : Sigs} {ℓ₁ ℓ₂ n m : Nat}

def carry (pre : Sigs.Prefix ζ₁ ζ₂) (s : Param ℓ₁ → Level ℓ₂) (τ : Subst ζ₂ ℓ₂ n m) (e : Expr ζ₁ ℓ₁ n) : Expr ζ₂ ℓ₂ m :=
  ((e.map pre){s}).subst τ

theorem carry_wk (pre : Sigs.Prefix ζ₁ ζ₂) (s : Param ℓ₁ → Level ℓ₂) (τ : Subst ζ₂ ℓ₂ n m) (e : Expr ζ₁ ℓ₁ n) :
    carry pre s τ.lift e.wk = (carry pre s τ e).wk := by
  simp [carry]

theorem go_fill {pre : Sigs.Prefix ζ₁ ζ₂} {ps : List Name} {ls : List RawLevel} {s : Param ℓ₁ → Level ℓ₂}
    {I₁ : Interp ζ₁ ℓ₁} {I₂ : Interp ζ₂ ℓ₂} (T : Transport pre ps ls s I₁ I₂) {f : Nat × Tree → Option Tree}
    {σ : List Tree} (t : Tree) (hl : t.levelsIn ps) {n m k : Nat} {v₁ : Val ζ₁ ℓ₁ n} {v₂ : Val ζ₂ ℓ₂ m}
    {bv₁ : List (Expr ζ₁ ℓ₁ n)} {bv₂ : List (Expr ζ₂ ℓ₂ m)} {τ : Subst ζ₂ ℓ₂ n m} {e : Expr ζ₁ ℓ₁ n}
    (ha : ∀ x ∈ t.atoms, ∀ a, v₁ x = some a → go I₂ v₂ [] ((f x).getD (.atom x.1 x.2)) = some (carry pre s τ a))
    (h₁ : ∀ i < k, ∀ a, bv₁[i]? = some a → bv₂[i]? = some (carry pre s τ a))
    (h₂ : ∀ i a, k ≤ i → bv₁[i]? = some a → ∃ t', σ[i - k]? = some t' ∧ go I₂ v₂ [] t' = some (carry pre s τ a))
    (h : go I₁ v₁ bv₁ t = some e) : go I₂ v₂ bv₂ (t.fill ps ls f σ k) = some (carry pre s τ e) := by
  have up {n m k : Nat} {v₁ : Val ζ₁ ℓ₁ n} {v₂ : Val ζ₂ ℓ₂ m} {bv₁ : List (Expr ζ₁ ℓ₁ n)} {bv₂ : List (Expr ζ₂ ℓ₂ m)}
      {τ : Subst ζ₂ ℓ₂ n m} {S : Set (Nat × Tree)}
      (ha : ∀ x ∈ S, ∀ a, v₁ x = some a → go I₂ v₂ [] ((f x).getD (.atom x.1 x.2)) = some (carry pre s τ a))
      (h₁ : ∀ i < k, ∀ a, bv₁[i]? = some a → bv₂[i]? = some (carry pre s τ a))
      (h₂ : ∀ i a, k ≤ i → bv₁[i]? = some a → ∃ t', σ[i - k]? = some t' ∧ go I₂ v₂ [] t' = some (carry pre s τ a)) :
      (∀ x ∈ S, ∀ a, v₁.up x = some a → go I₂ v₂.up [] ((f x).getD (.atom x.1 x.2)) = some (carry pre s τ.lift a)) ∧
      (∀ i < k + 1, ∀ a, (upBv bv₁)[i]? = some a → (upBv bv₂)[i]? = some (carry pre s τ.lift a)) ∧
      ∀ i a, k + 1 ≤ i → (upBv bv₁)[i]? = some a → ∃ t', σ[i - (k + 1)]? = some t' ∧
        go I₂ v₂.up [] t' = some (carry pre s τ.lift a) := by
    refine ⟨fun x hx a h => ?_, fun i hi a h => ?_, fun i a hi h => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have := go_wk I₂ ((f x).getD (.atom x.1 x.2)) v₂ []
      rw [ha x hx b hb] at this
      rw [carry_wk]; exact this
    · cases i with
      | zero =>
        simp only [upBv, List.getElem?_cons_zero, Option.some.injEq] at h ⊢
        subst h
        simp [carry, Expr.subst]
      | succ i =>
        simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h ⊢
        obtain ⟨b, hb, rfl⟩ := h
        exact ⟨_, h₁ i (by omega) b hb, (carry_wk ..).symm⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [upBv, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      obtain ⟨t', e1, e2⟩ := h₂ i b (by omega) hb
      refine ⟨t', by rwa [Nat.add_sub_add_right], ?_⟩
      have := go_wk I₂ t' v₂ []
      rw [e2] at this
      rw [carry_wk]; exact this
  induction t generalizing n m k with
  | atom j A =>
    have := ha (j, A) (.inl rfl) e h
    simpa [Tree.fill] using go_append I₂ _ v₂ [] bv₂ _ this
  | bvar i =>
    simp only [go] at h
    simp only [Tree.fill]
    split
    · next hi => exact h₁ i hi e h
    · next hi =>
      obtain ⟨t', e1, e2⟩ := h₂ i e (by omega) h
      rw [e1]
      simpa using go_append I₂ t' v₂ [] bv₂ _ e2
  | sort l =>
    simp only [go, Option.some.injEq] at h
    subst h
    simp only [Tree.levelsIn] at hl
    simp [Tree.fill, go, T.lv l hl, carry, Expr.subst]
  | const c us =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, rfl⟩ := h
    simp only [Tree.levelsIn, List.all_eq_true] at hl
    have hu : (us.map (·.subst ps ls)).map (·.eval I₂.lv) = (us.map (·.eval I₁.lv)).map fun u => u{s} := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun u hu => T.lv u (hl u hu)
    simp only [Tree.fill, go]
    rw [hu, T.const c _ _ h1]
    simp [carry, wkClosed_subst]
  | lit l =>
    simp only [go, Option.map_eq_some_iff] at h
    obtain ⟨e', h1, rfl⟩ := h
    simp [Tree.fill, go, T.lit l _ h1, carry, wkClosed_subst]
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h3, b', h4, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    simp [Tree.fill, go, iha hl.1 (fun x hx => ha x (.inl hx)) h₁ h₂ h3, ihb hl.2 (fun x hx => ha x (.inr hx)) h₁ h₂ h4,
      carry, Expr.subst]
  | lam A b hA hb | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, b', h4, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    obtain ⟨u1, u2, u3⟩ := up (fun x (hx : x ∈ b.atoms) => ha x (.inr hx)) h₁ h₂
    simp [Tree.fill, go, hA hl.1 (fun x hx => ha x (.inl hx)) h₁ h₂ h3, hb hl.2 u1 u2 u3 h4, carry, Expr.subst]
  | letE A v b hA hv hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', h3, v', h4, b', h5, rfl⟩ := h
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    obtain ⟨u1, u2, u3⟩ := up (fun x (hx : x ∈ b.atoms) => ha x (.inr hx)) h₁ h₂
    simp [Tree.fill, go, hA hl.1.1 (fun x hx => ha x (.inl (.inl hx))) h₁ h₂ h3,
      hv hl.1.2 (fun x hx => ha x (.inl (.inr hx))) h₁ h₂ h4, hb hl.2 u1 u2 u3 h5, carry, Expr.subst]
  | proj S i a iha =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h3, a', h4, rfl⟩ := h
    simp only [Tree.levelsIn] at hl
    simp [Tree.fill, go, T.proj S h3, iha hl ha h₁ h₂ h4, carry, Expr.subst]
    rfl

end Soulgem
