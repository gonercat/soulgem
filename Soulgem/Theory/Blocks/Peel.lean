module

public import Soulgem.Theory.Blocks.Match
public import Soulgem.Theory.Blocks.Groups

/-! Opening binders of raw terms, and telescopes. Lists have the last element first. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n m K : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} {v' : Val ζ ℓ m}

inductive Peel (c : Tree → Tree → Tree) (t : Tree) : List (Nat × Tree) → List Tree → Tree → Prop
  | nil : Peel c t ([]) ([]) t
  | cons {xs : List (Nat × Tree)} {ds : List Tree} {A b : Tree} (x : Nat × Tree) :
    Peel c t xs ds (c A b) → x ∉ b.atoms → Peel c t (x :: xs) (A :: ds) (b.inst (.atom x.1 x.2))

theorem tele_le {Δ : Ctx ζ ℓ n m} : n ≤ m := by
  induction Δ with
  | nil => exact le_rfl
  | snoc _ _ ih => omega

theorem tele_nil (Δ : Ctx ζ ℓ n n) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ _ => have := tele_le (Δ := Δ); omega

theorem Peel.opens (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {c : Tree → Tree → Tree} {s s' t t' : Tree} {xs ds}
    (hs : Peel c s xs ds s') (ht : Peel .pi t xs ds t') (hv : Pushed v xs v') {Δ : Ctx ζ ℓ n m} {T : Expr ζ ℓ m}
    (h : Matches E I Γ v t (Δ.pi T)) :
    E[Γ ++ Δ] ⊢ ok ∧ Opens E I Γ v c s Δ v' s' ∧ Matches E I (Γ ++ Δ) v' t' T := by
  induction hs generalizing m t' with
  | nil =>
    cases hv
    cases ht
    obtain rfl := tele_nil Δ
    exact ⟨hΓ, .nil, h⟩
  | @cons xs ds A b x _ hx ih =>
    cases hv with
    | @cons _ m v' _ hv =>
    cases ht with
    | @cons _ _ _ b₂ _ ht hx₂ =>
    cases Δ with
    | nil => have := hv.length; omega
    | snoc Δ A' =>
      obtain ⟨h1, h2, h3⟩ := ih ht hv (Δ := Δ) (T := .forallE A' T) h
      have h4 := h3.pi_dom hE h1
      obtain ⟨_, h5⟩ := h3.right
      obtain ⟨_, _, h6, _⟩ := h5.forallE_ty_inv
      exact ⟨h1.snoc ⟨_, h6⟩, h2.snoc x.1 x.2 h4 hx, h3.pi_open hE h1 hx₂⟩

theorem Tree.cut_atoms_sub : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) → f.atoms ⊆ t.atoms
  | 0, t, f, r, h => by cases h; exact Set.empty_subset _
  | k + 1, .pi A b, f, r, h => by
    obtain ⟨⟨f', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact Set.union_subset_union subset_rfl (cut_atoms_sub h1)

theorem Tree.cut_instAt (a : Tree) : ∀ (k j : Nat) (t f r : Tree), t.cut k = some (f, r) →
    (Tree.instAt a j t).cut k = some (Tree.instAt a j f, Tree.instAt a (j + k) r)
  | 0, j, t, f, r, h => by cases h; rfl
  | k + 1, j, .pi A b, f, r, h => by
    obtain ⟨⟨f', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    have := cut_instAt a k (j + 1) b _ _ h1
    rw [show j + 1 + k = j + (k + 1) by omega] at this
    exact Option.map_eq_some_iff.mpr ⟨_, this, rfl⟩

theorem Peel.cut {t t' : Tree} {xs ds} (h : Peel .pi t xs ds t') : ∀ {k : Nat} {f r : Tree},
    t.cut (xs.length + k) = some (f, r) → ∃ f' r', Peel .pi f xs ds f' ∧ t'.cut k = some (f', r') := by
  induction h with
  | nil => intro k f r h; exact ⟨f, r, .nil, by simpa using h⟩
  | @cons xs ds A b x _ hx ih =>
    intro k f r h
    obtain ⟨f', r', h1, h2⟩ := ih (k := k + 1) (by rw [← h]; congr 1; simp only [List.length_cons]; omega)
    obtain ⟨⟨g, e⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    exact ⟨g.inst (.atom x.1 x.2), _, h1.cons x fun h => hx (Tree.cut_atoms_sub h3 h), Tree.cut_instAt _ k 0 b g e h3⟩

theorem Peel.cut_all {t t' : Tree} {xs ds} (h : Peel .pi t xs ds t') {f r : Tree} (hc : t.cut xs.length = some (f, r)) :
    Peel .pi f xs ds (.sort .zero) := by
  obtain ⟨f', r', h1, h2⟩ := h.cut (k := 0) hc
  cases h2
  exact h1

theorem Peel.cut_matches (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t t' : Tree} {xs ds} (ht : Peel .pi t xs ds t')
    (hv : Pushed v xs v') {Δ : Ctx ζ ℓ n m} {T : Expr ζ ℓ m} (h : Matches E I Γ v t (Δ.pi T)) {f r : Tree}
    (hc : t.cut xs.length = some (f, r)) : Matches E I Γ v f (Δ.pi .prop) := by
  have hf := ht.cut_all hc
  obtain ⟨h1, h2, _⟩ := hf.opens hE hΓ ht hv h
  obtain ⟨_, h3⟩ := Ctx.pi_isType (Γ := Γ) (Δ := Δ) h1 (.sortDF (l := .zero))
  exact h2.pi hE hΓ (Matches.sort (v := v') .zero) h3

theorem Matches.wk {t : Tree} {e : Expr ζ ℓ n} (h : Matches E I Γ v t e) {x : Nat × Tree} (hx : x ∉ t.atoms)
    (X : Expr ζ ℓ n) : Matches E I (Γ.snoc X) (pushVal x.1 x.2 v) t e.wk := by
  obtain ⟨e', T, h1, h2⟩ := h
  refine ⟨e'.wk, T.wk, ?_, h2.wk X⟩
  rw [go_congr _ t _ _ ([]) (pushVal_eq v hx)]
  exact (go_wk _ t v ([])).trans (by rw [h1]; rfl)

theorem Matches.wkN {t : Tree} {e : Expr ζ ℓ n} (h : Matches E I Γ v t e) {xs : List (Nat × Tree)}
    (hx : ∀ x ∈ xs, x ∉ t.atoms) : ∀ {k : Nat} {v' : Val ζ ℓ (n + k)} (Δ : Ctx ζ ℓ n (n + k)), Pushed v xs v' →
    Matches E I (Γ ++ Δ) v' t (e.wkN k) := by
  induction xs with
  | nil =>
    intro k v' Δ hv
    obtain rfl : k = 0 := by have := hv.length; simpa using this
    cases hv
    obtain rfl := tele_nil Δ
    exact h
  | cons x xs ih =>
    intro k v' Δ hv
    cases k with
    | zero => have := hv.length; simp at this
    | succ k =>
      cases hv with
      | cons _ hv =>
      cases Δ with
      | snoc Δ X =>
        exact (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) Δ hv).wk (hx x List.mem_cons_self) X

theorem Peel.opens_types {c : Tree → Tree → Tree} {t t' : Tree} : ∀ {K : Nat} {xs ds} {v' : Val ζ ℓ (n + K)}
    (_ : Peel c t xs ds t') (_ : Pushed v xs v') (f : Fin K → Expr ζ ℓ n)
    (_ : ∀ i : Fin K, ∃ d, ds[K - 1 - i.val]? = some d ∧ Matches E I Γ v d (f i))
    (_ : ∀ d ∈ ds, ∀ x ∈ xs, x ∉ d.atoms), Opens E I Γ v c t (Ctx.ofTypes f) v' t'
  | 0, xs, ds, v', ht, hv, f, _, _ => by
    cases hv with
    | nil => cases ht; exact .nil
    | cons _ hv => have := hv.length; simp at this; omega
  | K + 1, xs, ds, v', ht, hv, f, hf, hx => by
    cases ht with
    | nil => have := hv.length; simp at this
    | @cons xs ds A b x ht h1 =>
    cases hv with
    | cons _ hv =>
    have ih := ht.opens_types hv (fun i => f i.castSucc) (fun i => by
      obtain ⟨d, h2, h3⟩ := hf i.castSucc
      refine ⟨d, ?_, h3⟩
      rw [show K + 1 - 1 - i.castSucc.val = (K - 1 - i.val) + 1 by simp; omega] at h2
      simpa using h2) fun d hd y hy => hx d (List.mem_cons_of_mem _ hd) y (List.mem_cons_of_mem _ hy)
    obtain ⟨d, h2, h3⟩ := hf (Fin.last K)
    simp at h2
    subst h2
    have h4 := h3.wkN (fun y hy => hx _ List.mem_cons_self y (List.mem_cons_of_mem _ hy)) (Ctx.ofTypes fun i => f i.castSucc) hv
    exact ih.snoc x.1 x.2 h4 h1

end Soulgem
