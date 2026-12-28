module

public import Soulgem.Checker.Gate.Lang

@[expose] public section

namespace Soulgem.GateW

open RO

scoped infixr:60 " ;; " => Stmt.seq

def v (x : Nat) : Exp := .var x
def inc (x : Nat) : Stmt := .set x (.add (v x) (.lit 1))

def forAll (x : Nat) (n : Exp) (s : Stmt) : Stmt :=
  .set x (.lit 0) ;; .loop n (.lt (v x) n) (s ;; inc x)

abbrev T : Mem → Prop := fun _ => True

def Same (S : List Nat) (l l' : Loc) : Prop := ∀ y, y ∉ S → l' y = l y

theorem Same.set {S : List Nat} {l l' : Loc} (h : Same S l l') {x : Nat} (hx : x ∈ S) (w : Word) :
    Same S l (updL l' x w) := fun y hy => by
  have : y ≠ x := fun e => hy (e ▸ hx)
  simpa [updL, this] using h y hy

theorem Same.trans {S S' : List Nat} {l l' l'' : Loc} (h : Same S l l') (h' : Same S' l' l'')
    (hs : ∀ y ∈ S', y ∈ S) : Same S l l'' := fun y hy =>
  (h' y fun hy' => hy (hs y hy')).trans (h y hy)

section
variable {m : Mem} {z : Scr} {l : Loc}

theorem wp_test {c : Cnd} {Q : Post} : (need c).wp T Q m z l ↔ (c.holds m z l → Q m z l) :=
  wp_need (R := T) trivial

def Tested (S : List Nat) (m : Mem) (z : Scr) (l : Loc) (P : Prop) : Post := fun m' z' l' =>
  m' = m ∧ z' = z ∧ Same S l l' ∧ P

theorem wp_forAll {x : Nat} {n : Exp} {s : Stmt} (S : List Nat) (P : Word → Prop) (hx : x ∈ S)
    (hn : ∀ l', Same S l l' → n.eval m z l' = n.eval m z l)
    (hs : ∀ l', Same S l l' → l' x < n.eval m z l →
      s.wp T (fun m' z' l'' => Tested S m z l (P (l' x)) m' z' l'' ∧ l'' x = l' x) m z l') :
    (forAll x n s).wp T (Tested S m z l (∀ i < n.eval m z l, P i)) m z l := by
  simp only [forAll, wp_seq, wp_set]
  have h0 : Same S l (updL l x ((Exp.lit 0).eval m z l)) := Same.set (fun _ _ => rfl) hx _
  refine wp_loop (I := fun k m' z' l' => Tested S m z l (∀ i < l' x, P i) m' z' l' ∧
    (l' x).toNat + k = (n.eval m z l).toNat) ?_ ?_ ?_
  · refine ⟨⟨rfl, rfl, h0, fun i hi => ?_⟩, ?_⟩
    · simp [updL, Exp.eval] at hi
    · rw [hn _ h0]; simp [updL, Exp.eval]
  · rintro k _ _ l' ⟨⟨rfl, rfl, h1, h2⟩, h3⟩ hc
    simp only [Cnd.holds, Exp.eval, v, hn _ h1] at hc
    rw [wp_seq]
    refine wp_mono (fun _ _ l'' ⟨⟨e1, e2, h4, h5⟩, h6⟩ => ?_) (hs l' h1 hc)
    subst e1 e2
    simp only [inc, wp_set, Exp.eval, v]
    refine ⟨⟨rfl, rfl, h4.set hx _, fun i hi => ?_⟩, ?_⟩
    · simp only [updL, ite_true, h6] at hi
      by_cases e : i = l' x
      · exact e ▸ h5
      · exact h2 i (by bv_omega)
    · simp only [updL, ite_true, h6]; bv_omega
  · rintro k _ _ l' ⟨⟨rfl, rfl, h1, h2⟩, h3⟩ hc
    simp only [Cnd.holds, Exp.eval, v, hn _ h1] at hc
    exact ⟨rfl, rfl, h1, fun i hi => h2 i (by rcases hc with hc | hc <;> bv_omega)⟩

end

end Soulgem.GateW
