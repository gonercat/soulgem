module

public import Soulgem.Checker.Recursors.FormOk

/-! A condition of a row: a call of an operation on two values, and the value it has. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost} {W : Named B}

theorem Fill.above_of (V : Vals m G) {t s : Tree} {v : Nat} {w' : World B} (h : World.Above t W.toWorld w')
    (hs : s.atoms ⊆ t.atoms) (iv : Is m v) (f : Fill m G W v s) : Fill m G (W.above w') v s := by
  induction h with
  | refl => exact f
  | @push w₁ k A hA hk _ ih => exact ih.lift V (W := W.above w₁) hA (fun h => hk (hs h)) iv
  | up _ ih => exact ih.up

theorem app_same {w : World B} {f g x y : Tree} (hf : w.DefEq f g) (h : w.Same x y) (h1 : w.IsTyped (.app f x)) (h2 : w.IsTyped (.app g y)) :
    w.DefEq (.app f x) (.app g y) :=
  h.elim (fun ⟨p, q⟩ => Judge.Lawful.app_proof_arg h1 h2 hf p q) fun h =>
    Judge.Lawful.app_eq h1 hf (h (.inl (Judge.Lawful.app_parts h1).2) (.inl (Judge.Lawful.app_parts h2).2))

abbrev call₂ (c : Name) (a b : Tree) : Tree := .app (.app (.const c []) a) b

def Cond (m : Mem) (G : Ghost) (B : Judge Φ) (op a b o : Nat) : Prop :=
  Is m a ∧ Is m b ∧ Is m o ∧ ∃ c out, G.con op 0 = some (c, []) ∧ out.atoms = ∅ ∧
    ∀ W : Named B, W.Declares {Φ.home c} → (W.Good out ∧ ∃ u, Fill m G W o u ∧ W.Red out u) ∧
      ∃ ta tb, (Fill m G W a ta ∧ W.Sat ta) ∧ (Fill m G W b tb ∧ W.Sat tb) ∧ W.DefEq (call₂ c ta tb) out

theorem Cond.fwd {op a b o : Nat} (V : Vals m G) (K : Grow m G m' G') (h : Cond m G B op a b o) : Cond m' G' B op a b o := by
  obtain ⟨ia, ib, io, c, out, h1, h2, h3⟩ := h
  refine ⟨K.is ia, K.is ib, K.is io, c, out, K.ghost.con h1, h2, fun W hW => ?_⟩
  obtain ⟨⟨h4, u, h5, h6⟩, ta, tb, f1, f2, r⟩ := h3 W hW
  exact ⟨⟨h4, u, h5.fwd K V io, h6⟩, ta, tb, ⟨f1.1.fwd K V ia, f1.2⟩, ⟨f2.1.fwd K V ib, f2.2⟩, r⟩

theorem Cond.red (V : Vals m G) {op a b o x y : Nat} {c : Name} (h : Cond m G B op a b o) (hc : G.con op 0 = some (c, []))
    (ix : Is m x) (iy : Is m y) (hx : EqV m G B x a) (hy : EqV m G B y b) {s t : Tree} (fs : Fill m G W x s)
    (ft : Fill m G W y t) (g : W.Good (call₂ c s t)) : ∃ u, Fill m G W o u ∧ W.Red (call₂ c s t) u := by
  obtain ⟨-, -, -, c', out, h1, h2, h3⟩ := h
  cases h1.symm.trans hc
  have dec {w : World B} (h : w.Declares ((call₂ c s t).consts Φ)) : w.Declares {Φ.home c} := by
    rintro _ rfl; exact h _ (.inl (.inl rfl))
  obtain ⟨⟨-, u, fu, ru⟩, -⟩ := h3 W (dec g.1.1)
  refine ⟨u, fu, World.Red.trans ⟨⟨by rw [h2]; exact Set.empty_subset _, fun w hw => ?_⟩, fun w' l hs ht => ?_⟩ ru⟩
  · exact (h3 { w with nm := fun _ => none } (dec hw)).1.1.1.1
  · let W' := W.above w'
    obtain ⟨-, ta, tb, ⟨f1, s1⟩, ⟨f2, s2⟩, r⟩ := h3 W' (dec hs.1)
    have gs : W'.Good (call₂ c s t) := ⟨hs, ht⟩
    have t1 : W'.IsTyped (call₂ c ta tb) := Judge.Lawful.left r
    have p1 := Judge.Lawful.app_parts gs.2
    have p2 := Judge.Lawful.app_parts t1
    have sx := hx.fill (fs.above_of V l (fun _ h => .inl (.inr h)) ix) f1 gs.app.1.app.2.1 s1
    have sy := hy.fill (ft.above_of V l (fun _ h => .inr h) iy) f2 gs.app.2.1 s2
    have e1 : W'.DefEq (.app (.const c []) s) (.app (.const c []) ta) :=
      app_same (Judge.Lawful.refl (.inl (Judge.Lawful.app_parts (.inl p1.1)).1)) sx (.inl p1.1) (.inl p2.1)
    exact Judge.Lawful.trans (app_same e1 sy gs.2 t1) r

end Soulgem.R
