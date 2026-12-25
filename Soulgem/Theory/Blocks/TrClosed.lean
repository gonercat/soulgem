module

public import Soulgem.Checker.Evaluate.Spine

/-! A term with a translation has no loose variables. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {w : World B} {ζ : Sigs} {ℓ : Nat} {I : Interp ζ ℓ}

theorem reads_of_go {ζ : Sigs} {ℓ : Nat} {I : Interp ζ ℓ} (t : Tree) : ∀ {n} (v : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)) e,
    go I v bv t = some e → ∀ j, t.reads j → j < bv.length := by
  induction t with
  | atom | sort | const | lit => intro _ _ _ _ _ _ h; exact h.elim
  | bvar i =>
    rintro n v bv e h j rfl
    simp only [go] at h
    exact (List.getElem?_eq_some_iff.mp h).1
  | app f a hf ha =>
    intro n v bv e h j hj
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', e1, a', e2, -⟩ := h
    exact hj.elim (hf v bv _ e1 j) (ha v bv _ e2 j)
  | lam A b hA hb | pi A b hA hb =>
    intro n v bv e h j hj
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', e1, a', e2, -⟩ := h
    exact hj.elim (hA v bv _ e1 j) fun hj => by simpa [upBv] using hb _ _ _ e2 _ hj
  | letE A x b hA hx hb =>
    intro n v bv e h j hj
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', e1, a', e2, c', e3, -⟩ := h
    exact hj.elim (hA v bv _ e1 j) fun hj => hj.elim (hx v bv _ e2 j) fun hj => by
      simpa [upBv] using hb _ _ _ e3 _ hj
  | proj S i a ha =>
    intro n v bv e h j hj
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, a', e1, -⟩ := h
    exact ha v bv _ e1 j hj

theorem World.closed_of_tr {t : Tree} {e} (h : w.tr t = some e) : t.Closed :=
  fun j hj => absurd (reads_of_go t _ _ _ h j hj) (Nat.not_lt_zero _)

end Soulgem
