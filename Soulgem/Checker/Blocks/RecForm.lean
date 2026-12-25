module

public import Soulgem.Checker.Blocks.RecRow

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop}

namespace DSkel

variable {S : DSkel} {Φ : Table} {b : RawBlock} {ls : List RawLevel} {c : Tree → Tree → Tree} {H : Nat → Nat × Nat → List Tree → Tree → Tree}

theorem hypAt_foldr (D a g f : Nat) (k : Nat × Nat) (is : List Tree) : ∀ (As : List Tree) (e : Nat),
    S.hypAt Φ b ls c H D a g f e (As.foldr .pi (.recur k is)) =
      (As.mapIdx fun i A => (A.instL b.params ls).put (S.formVar Φ b D a g f) (e + i)).foldr c
        (H (D + (e + As.length)) k (is.map fun i => (i.instL b.params ls).put (S.formVar Φ b D a g f) (e + As.length))
          ((Tree.bvar (D + (e + As.length) - 1 - (a + f))).apps (varsAt (D + (e + As.length)) D (e + As.length))))
  | [], _ => rfl
  | A :: As, e => by
    have h := hypAt_foldr D a g f k is As (e + 1)
    have h2 : (fun i A => (Tree.instL b.params ls A).put (S.formVar Φ b D a g f) (e + 1 + i)) =
        fun i A => (Tree.instL b.params ls A).put (S.formVar Φ b D a g f) (e + (i + 1)) := by funext i A; congr 1; omega
    rw [h2, show e + 1 + As.length = e + (A :: As).length by simp; omega] at h
    simp only [List.foldr_cons, hypAt, h, List.mapIdx_cons, Nat.add_zero]

theorem formVar_eq {fr : Frm} {D a g f i : Nat} (hk : fr.k = 0) (hc : fr.cut = f) (hg : fr.gap = D - (a + f)) (hD : a + f ≤ D)
    (hs : fr.sh + (S.record Φ b g).types.length + (if g = 0 then 0 else b.types.length) = D - S.np) (hn : S.np ≤ D)
    (hi : i < f ∨ f + (S.record Φ b g).types.length + (if g = 0 then 0 else b.types.length) ≤ i ∧
      i < f + (S.record Φ b g).types.length + (if g = 0 then 0 else b.types.length) + S.np) : S.formVar Φ b D a g f i = fr.raw i := by
  simp only [formVar, Frm.raw, Frm.place, hc, hg, hk, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  split
  · congr 1; omega
  · rw [argsAt_varsAt (by omega)]; congr 1; omega

end DSkel

end Soulgem
