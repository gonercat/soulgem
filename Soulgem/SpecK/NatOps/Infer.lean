import Lean4Lean.Theory.Typing.Basic
import Soulgem.Spec.Induct
import Soulgem.SpecK.NatOps.LevelDec

/-!
# A certified type inference for the conversion-free fragment

`infer` computes a type for variables, sorts, constants, applications whose argument type is
syntactically the domain, λ and Π. `infer_sound` turns a successful run into a derivation of
lean4lean's typing judgment, so the typing obligations of `SBlock.WF` for small concrete
blocks become computations (`by decide`). Nothing here is trusted: every use is checked by
`infer_sound`.
-/

namespace Soulgem.SpecK.NatOps
open Lean4Lean

/-- The type of variable `i` in `Γ`, lifted past the binders after it. -/
def lookupTy : List VExpr → Nat → Option VExpr
  | [], _ => none
  | A :: _, 0 => some A.lift
  | _ :: Γ, i + 1 => (lookupTy Γ i).map VExpr.lift

theorem lookupTy_sound : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
    lookupTy Γ i = some A → Lookup Γ i A
  | _ :: _, 0, _, h => by cases h; exact .zero
  | _ :: Γ, i + 1, A, h => by
    simp only [lookupTy, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, rfl⟩ := h
    exact .succ (lookupTy_sound hB)

def wfB (U : Nat) : VLevel → Bool
  | .zero => true
  | .succ l => wfB U l
  | .max a b | .imax a b => wfB U a && wfB U b
  | .param i => decide (i < U)

theorem wfB_sound {U : Nat} : ∀ {l : VLevel}, wfB U l = true → l.WF U
  | .zero, _ => trivial
  | .succ l, h => wfB_sound (l := l) h
  | .max a b, h | .imax a b, h => by
    simp only [wfB, Bool.and_eq_true] at h; exact ⟨wfB_sound h.1, wfB_sound h.2⟩
  | .param i, h => show i < U by simpa [wfB] using h

theorem forall₂_equiv_refl : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons rfl (forall₂_equiv_refl ls)

variable (env : VEnv) (U : Nat)

def infer : List VExpr → VExpr → Option VExpr
  | Γ, .bvar i => lookupTy Γ i
  | _, .sort l => if wfB U l then some (.sort l.succ) else none
  | _, .const c ls =>
    match env.constants c with
    | some ci => if ls.length = ci.uvars ∧ ls.all (wfB U) then some (ci.type.instL ls) else none
    | none => none
  | Γ, .app f a =>
    match infer Γ f, infer Γ a with
    | some (.forallE A B), some A' =>
      if A' = A then some (B.inst a) else
      match A', A with
      -- a type argument whose sort equals the domain's up to level equivalence
      | .sort l', .sort l => if wfB U l' && wfB U l && levelEqB l' l then some (B.inst a) else none
      | _, _ => none
    | _, _ => none
  | Γ, .lam A body =>
    match infer Γ A, infer (A :: Γ) body with
    | some (.sort _), some B => some (.forallE A B)
    | _, _ => none
  | Γ, .forallE A B =>
    match infer Γ A, infer (A :: Γ) B with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none

theorem infer_sound : ∀ {Γ : List VExpr} {e T : VExpr}, infer env U Γ e = some T →
    env.HasType U Γ e T
  | Γ, .bvar i, T, h => .bvar (lookupTy_sound h)
  | Γ, .sort l, T, h => by
    simp only [infer] at h
    split at h
    · cases h; rename_i hw; exact .sortDF (wfB_sound hw) (wfB_sound hw) rfl
    · cases h
  | Γ, .const c ls, T, h => by
    simp only [infer] at h
    split at h
    · rename_i ci hci
      split at h
      · rename_i hc
        cases h
        have hw : ∀ l ∈ ls, l.WF U := fun l hl => wfB_sound (List.all_eq_true.mp hc.2 l hl)
        exact .constDF hci hw hw hc.1 (forall₂_equiv_refl ls)
      · cases h
    · cases h
  | Γ, .app f a, T, h => by
    simp only [infer] at h
    split at h
    · rename_i A B A' hf ha
      split at h
      · rename_i hA; subst hA; cases h
        exact .appDF (infer_sound hf) (infer_sound ha)
      · split at h
        · rename_i l' l
          split at h
          · rename_i hl; cases h
            simp only [Bool.and_eq_true] at hl
            exact .appDF (infer_sound hf) (.defeqDF (.sortDF (wfB_sound hl.1.1) (wfB_sound hl.1.2)
              (levelEqB_sound hl.2)) (infer_sound ha))
          · cases h
        · cases h
    · cases h
  | Γ, .lam A body, T, h => by
    simp only [infer] at h
    split at h
    · rename_i u B hA hb; cases h
      exact .lamDF (infer_sound hA) (infer_sound hb)
    · cases h
  | Γ, .forallE A B, T, h => by
    simp only [infer] at h
    split at h
    · rename_i u v hA hB; cases h
      exact .forallEDF (infer_sound hA) (infer_sound hB)
    · cases h

/-- `A` is a type, by inference. -/
theorem isType_of_infer {Γ : List VExpr} {A : VExpr} {u : VLevel}
    (h : infer env U Γ A = some (.sort u)) : env.IsType U Γ A := ⟨u, infer_sound env U h⟩

end Soulgem.SpecK.NatOps
