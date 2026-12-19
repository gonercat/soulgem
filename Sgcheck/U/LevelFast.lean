module

public import Soulgem.SpecK.NatOps.LevelDec
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Level equivalence through `max` atoms, before `levelEqB` -/

namespace Sgcheck.U

open Lean4Lean

/-- The atoms of a level with their offsets: `max` concatenates, `succ` adds one, any other level is one atom. -/
def atoms : VLevel → List (VLevel × Nat)
  | .zero => [(.zero, 0)]
  | .succ l => (atoms l).map fun p => (p.1, p.2 + 1)
  | .max a b => atoms a ++ atoms b
  | .param i => [(.param i, 0)]
  | .imax a b => [(.imax a b, 0)]

/-- The largest atom value plus offset under `ls` (0 for no atoms). -/
def amax (ls : List Nat) : List (VLevel × Nat) → Nat
  | [] => 0
  | p :: ps => max (p.1.eval ls + p.2) (amax ls ps)

theorem amax_append (ls : List Nat) : ∀ xs ys : List (VLevel × Nat),
    amax ls (xs ++ ys) = max (amax ls xs) (amax ls ys)
  | [], ys => by simp [amax]
  | x :: xs, ys => by
    simp only [List.cons_append, amax, amax_append ls xs ys]
    omega

theorem atoms_ne_nil : ∀ l : VLevel, atoms l ≠ []
  | .zero | .param _ | .imax _ _ => by simp [atoms]
  | .succ l => by simpa [atoms] using atoms_ne_nil l
  | .max a _ => by simp [atoms, atoms_ne_nil a]

theorem amax_map_succ (ls : List Nat) : ∀ xs : List (VLevel × Nat), xs ≠ [] →
    amax ls (xs.map fun p => (p.1, p.2 + 1)) = amax ls xs + 1
  | [], h => absurd rfl h
  | [x], _ => by simp only [List.map, amax]; omega
  | x :: y :: xs, _ => by
    have ih := amax_map_succ ls (y :: xs) (List.cons_ne_nil _ _)
    simp only [List.map] at ih ⊢
    simp only [amax] at ih ⊢
    omega

theorem eval_atoms (ls : List Nat) : ∀ l : VLevel, l.eval ls = amax ls (atoms l)
  | .zero => by simp [atoms, amax, VLevel.eval]
  | .param i => by simp [atoms, amax, VLevel.eval]
  | .imax a b => by simp [atoms, amax]
  | .succ l => by
    rw [atoms, amax_map_succ ls _ (atoms_ne_nil l), ← eval_atoms ls l]; rfl
  | .max a b => by
    rw [atoms, amax_append, ← eval_atoms ls a, ← eval_atoms ls b]; rfl

/-- `x` is at most some pair of `ys` under every assignment: the same atom at a larger offset, or `x` is `zero`. -/
def dom (ys : List (VLevel × Nat)) (x : VLevel × Nat) : Bool :=
  ys.any fun y => (decide (y.1 = x.1) || decide (x.1 = .zero)) && decide (x.2 ≤ y.2)

theorem le_amax_of_mem (ls : List Nat) {y : VLevel × Nat} :
    ∀ {ys : List (VLevel × Nat)}, y ∈ ys → y.1.eval ls + y.2 ≤ amax ls ys
  | _ :: _, .head _ => by simp only [amax]; omega
  | _ :: _, .tail _ h => by
    have := le_amax_of_mem ls h
    simp only [amax]; omega

theorem dom_le (ls : List Nat) {ys : List (VLevel × Nat)} {x : VLevel × Nat} (h : dom ys x = true) :
    x.1.eval ls + x.2 ≤ amax ls ys := by
  obtain ⟨y, hy, hd⟩ := List.any_eq_true.mp h
  have hm := le_amax_of_mem ls hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  obtain ⟨he | hz, hk⟩ := hd
  · rw [he] at hm; omega
  · rw [hz]; simp only [VLevel.eval]; omega

theorem amax_le_of_dom (ls : List Nat) {ys : List (VLevel × Nat)} :
    ∀ {xs : List (VLevel × Nat)}, xs.all (dom ys) = true → amax ls xs ≤ amax ls ys
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := dom_le ls h.1
    have h2 := amax_le_of_dom ls h.2
    simp only [amax]; omega

def levelEqA (a b : VLevel) : Bool := (atoms a).all (dom (atoms b)) && (atoms b).all (dom (atoms a))

theorem levelEqA_sound {a b : VLevel} (h : levelEqA a b = true) : a ≈ b := by
  simp only [levelEqA, Bool.and_eq_true] at h
  show a.eval = b.eval
  funext ls
  rw [eval_atoms ls a, eval_atoms ls b]
  exact Nat.le_antisymm (amax_le_of_dom ls h.1) (amax_le_of_dom ls h.2)

def isZeroU : VLevel → Bool
  | .zero => true
  | .succ _ | .param _ => false
  | .max a b => isZeroU a && isZeroU b
  | .imax _ b => isZeroU b

theorem isZeroU_sound : ∀ {l : VLevel}, isZeroU l = true → l ≈ .zero
  | .zero, _ => funext fun _ => rfl
  | .max a b, h => by
    simp only [isZeroU, Bool.and_eq_true] at h
    funext ls
    have ha := congrFun (isZeroU_sound h.1) ls
    have hb := congrFun (isZeroU_sound h.2) ls
    simp [VLevel.eval, ha, hb]
  | .imax _ b, h => by
    simp only [isZeroU] at h
    funext ls
    have hb := congrFun (isZeroU_sound (l := b) h) ls
    simp [VLevel.eval, hb, Lean.Nat.imax]

def evalAt (v : Nat → Nat) : VLevel → Nat
  | .zero => 0
  | .succ u => evalAt v u + 1
  | .max a b => max (evalAt v a) (evalAt v b)
  | .imax a b => let bv := evalAt v b; if bv == 0 then 0 else max (evalAt v a) bv
  | .param n => v n

def levelDiffFast (a b : VLevel) : Bool :=
  evalAt (fun _ => 0) a != evalAt (fun _ => 0) b ||
  evalAt (fun _ => 1) a != evalAt (fun _ => 1) b ||
  evalAt (fun i => i + 1) a != evalAt (fun i => i + 1) b ||
  evalAt (fun i => if i == 0 then 1 else 0) a != evalAt (fun i => if i == 0 then 1 else 0) b ||
  evalAt (fun i => if i == 1 then 1 else 0) a != evalAt (fun i => if i == 1 then 1 else 0) b

def levelEqU (a b : VLevel) : Bool :=
  decide (a = b) || levelEqA a b || (!levelDiffFast a b && Soulgem.SpecK.NatOps.levelEqB a b)

theorem levelEqU_sound {a b : VLevel} (h : levelEqU a b = true) : a ≈ b := by
  simp only [levelEqU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | h) | ⟨_, h⟩
  · exact funext fun _ => rfl
  · exact levelEqA_sound h
  · exact Soulgem.SpecK.NatOps.levelEqB_sound h

end Sgcheck.U
