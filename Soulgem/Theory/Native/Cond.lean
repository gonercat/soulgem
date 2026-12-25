module

public import Soulgem.Checker.Recursors.FormOk

/-! A condition of a row: a call of an operation on two values, and the value it has. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m m' : Mem} {G G' : Ghost} {W : Named B}

theorem Fill.above_of (V : Vals m G) {t s : Tree} {v : Nat} {w' : World B} (h : World.Above t W.toWorld w')
    (hs : s.atoms ⊆ t.atoms) (iv : Is m v) (f : Fill m G W v s) : Fill m G (W.above w') v s := by
  induction h with
  | refl => exact f
  | @push w₁ k A A' hA hk _ ih => exact ih.lift V (W := W.above w₁) hA (fun h => hk (hs h)) iv

section
variable {w : World B} {f g x y A C F : Expr w.ζ w.ℓ w.n}

theorem _root_.Soulgem.World.SameE.at (h : w.SameE x y) (h1 : w.env[w.Γ] ⊢ x : A) (h2 : w.env[w.Γ] ⊢ y : A) :
    w.env[w.Γ] ⊢ x ≡ y : A := by
  rcases h with ⟨⟨P, hP, hp⟩, -⟩ | h
  · have hE := w.builds.envWF
    exact .proofIrrel (typeEq_at hE w.ctxWF (Defeq.uniqTy hE w.ctxWF hp h1) hP).right h1 h2
  · exact h A A h1 h2

theorem app_same (hf : w.env[w.Γ] ⊢ f ≡ g : F) (h : w.SameE x y) (h1 : w.env[w.Γ] ⊢ .app f x : A)
    (h2 : w.env[w.Γ] ⊢ .app g y : C) : w.env[w.Γ] ⊢ .app f x ≡ .app g y : A := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨_, _, a1, a2, a3⟩ := h1.app_inv
  obtain ⟨_, _, b1, b2, -⟩ := h2.app_inv
  have e := hf.retype hE hΓ a1
  have d := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ e.right b1)).1
  exact a3.symm.conv (e.app (h.at a2 (d.symm.conv b2)))

end

abbrev call₂ (c : Name) (a b : Tree) : Tree := .app (.app (.const c []) a) b

def Cond (m : Mem) (G : Ghost) (B : Blocks Φ) (op a b o : Nat) : Prop :=
  Is m a ∧ Is m b ∧ Is m o ∧ ∃ c out, G.con op 0 = some (c, []) ∧ out.atoms = ∅ ∧
    ∀ W : Named B, W.Declares {Φ.home c} → (W.Good out ∧ ∃ u, Fill m G W o u ∧ W.Red out u) ∧
      ∃ ta tb e e' A, (Fill m G W a ta ∧ W.Sat ta) ∧ (Fill m G W b tb ∧ W.Sat tb) ∧ W.tr (call₂ c ta tb) = some e ∧ W.tr out = some e' ∧
        W.env[W.Γ] ⊢ e ≡ e' : A

theorem Cond.fwd {op a b o : Nat} (V : Vals m G) (K : Grow m G m' G') (h : Cond m G B op a b o) : Cond m' G' B op a b o := by
  obtain ⟨ia, ib, io, c, out, h1, h2, h3⟩ := h
  refine ⟨K.is ia, K.is ib, K.is io, c, out, K.ghost.con h1, h2, fun W hW => ?_⟩
  obtain ⟨⟨h4, u, h5, h6⟩, ta, tb, e, e', A, f1, f2, r⟩ := h3 W hW
  exact ⟨⟨h4, u, h5.fwd K V io, h6⟩, ta, tb, e, e', A, ⟨f1.1.fwd K V ia, f1.2⟩, ⟨f2.1.fwd K V ib, f2.2⟩, r⟩

theorem tr_call₂ {w : World B} {c : Name} {a b : Tree} {e} (h : w.tr (call₂ c a b) = some e) :
    ∃ k x y, w.tr (.const c []) = some k ∧ w.tr a = some x ∧ w.tr b = some y ∧ e = .app (.app k x) y := by
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨_, ⟨k, h1, x, h2, rfl⟩, y, h3, rfl⟩ := h
  exact ⟨k, x, y, h1, h2, h3, rfl⟩

theorem Cond.red (V : Vals m G) {op a b o x y : Nat} {c : Name} (h : Cond m G B op a b o) (hc : G.con op 0 = some (c, []))
    (ix : Is m x) (iy : Is m y) (hx : EqV m G B x a) (hy : EqV m G B y b) {s t : Tree} (fs : Fill m G W x s)
    (ft : Fill m G W y t) (g : W.Good (call₂ c s t)) : ∃ u, Fill m G W o u ∧ W.Red (call₂ c s t) u := by
  obtain ⟨-, -, -, c', out, h1, h2, h3⟩ := h
  cases h1.symm.trans hc
  have dec {w : World B} (h : w.Declares ((call₂ c s t).consts Φ)) : w.Declares {Φ.home c} := by
    rintro _ rfl; exact h _ (.inl (.inl rfl))
  obtain ⟨⟨-, u, fu, ru⟩, -⟩ := h3 W (dec g.1.1)
  refine ⟨u, fu, World.Red.trans ⟨⟨by rw [h2]; exact Set.empty_subset _, fun w hw => ?_⟩, fun w' l hs e A he hA => ?_⟩ ru⟩
  · exact (h3 { w with nm := fun _ => none } (dec hw)).1.1.1.1
  · let W' := W.above w'
    obtain ⟨-, ta, tb, e₁, e₂, A₁, ⟨f1, s1⟩, ⟨f2, s2⟩, r1, r2, r3⟩ := h3 W' (dec hs.1)
    have gs : W'.Good (call₂ c s t) := ⟨hs, e, A, he, hA⟩
    obtain ⟨k, x', y', k1, k2, k3, rfl⟩ := tr_call₂ he
    obtain ⟨k', p, q, k4, k5, k6, rfl⟩ := tr_call₂ r1
    cases k1.symm.trans k4
    obtain ⟨_, _, j1, j2, -⟩ := hA.app_inv
    obtain ⟨_, _, j3, j4, -⟩ := r3.left.app_inv
    obtain ⟨_, _, j5, j6, -⟩ := j1.app_inv
    obtain ⟨_, _, -, j7, -⟩ := j3.app_inv
    have sx := hx W' x' p _ _ (.inl ⟨s, fs.above_of V l (fun _ h => .inl (.inr h)) ix, gs.app.1.app.2.1, k2⟩)
      (.inl ⟨ta, f1, s1, k5⟩) j6 j7
    have sy := hy W' y' q _ _ (.inl ⟨t, ft.above_of V l (fun _ h => .inr h) iy, gs.app.2.1, k3⟩)
      (.inl ⟨tb, f2, s2, k6⟩) j2 j4
    have e1 := app_same j5 sx j1 j3
    have e2 := app_same e1 sy hA r3.left
    exact ⟨e₂, r2, e2.trans (r3.retype W'.builds.envWF W'.ctxWF e2.right)⟩

end Soulgem.R
