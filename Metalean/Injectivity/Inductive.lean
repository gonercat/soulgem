/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Destructors

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Val (ζ : Sigs) (ℓ n m : Nat) := Fin m → V ζ ℓ n

abbrev Evaluation (ζ : Sigs) (ℓ n : Nat) :=
  ∀ m, Expr ζ ℓ m → Subst ζ ℓ m n → Val ζ ℓ n m →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n m k : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def apps (d : V ζ ℓ n) (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) : V ζ ℓ n :=
  Fin.foldl k (fun f i => app f (ts i) (xs i)) d

theorem apps_last (d : V ζ ℓ n) (ts : Fin (k + 1) → Expr ζ ℓ n) (xs : Val ζ ℓ n (k + 1)) :
    apps d ts xs = app (apps d (Fin.init ts) (Fin.init xs)) (ts (Fin.last k)) (xs (Fin.last k)) :=
  Fin.foldl_succ_last ..

@[scott_rule] theorem ωScottContinuous_apps {d : X → V ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {xs : X → Val ζ ℓ n k}
    (hd : ωScottContinuous d) (hx : ωScottContinuous xs) :
    ωScottContinuous fun w => apps (d w) ts (xs w) := by
  induction k with
  | zero => simpa [apps]
  | succ k ih =>
    simp only [apps_last]
    have h := ih (Fin.init ts) (xs := fun w => Fin.init (xs w)) (by scott)
    scott

variable (b : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)

/-- The code of a type: names of its arguments, and its field types as functions of the fields. `ws` are the
values of the type formers. -/
def inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n) (r : Evaluation ζ ℓ n) (xs : Val ζ ℓ n ι.nparams)
    (ws : Val ζ ℓ n ι.nsorts) : V ζ ℓ n :=
  let a := indArgsName E Γ b
  pack (.ind a s (indexNames E Γ b s is) fun c i ts =>
    .ofFun fun ys => r _ ((E.get b.head).block.types.type s c i){b.levels}
      (Fin.append (a.base E) ts) (Fin.append (Fin.append xs ws) ys))

@[scott_rule] theorem ωScottContinuous_inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    {r : X → Evaluation ζ ℓ n} {xs : X → Val ζ ℓ n ι.nparams} {ws : X → Val ζ ℓ n ι.nsorts}
    (hr : ωScottContinuous r) (hx : ωScottContinuous xs) (hw : ωScottContinuous ws) :
    ωScottContinuous fun w => inductiveCode E Γ b s is (r w) (xs w) (ws w) := by
  simp only [inductiveCode]
  apply ωScottContinuous.comp (g := pack) (by scott)
  apply Layer.ωScottContinuous_ind
  scott

variable (c : Fin (ι.nctors s)) (fs : Fin (ι.nfields s c) → Expr ζ ℓ n)

def constructorValue (xs : Val ζ ℓ n (ι.nfields s c)) : V ζ ℓ n :=
  if (E.get b.head).block.level{b.levels}.rel then
    let v := pack (.ctor (indArgsName E Γ b) s c (fun i => name E Γ (b.fieldType E s c fs i) (fs i)) xs)
    withFields s c v v
  else ⊥

@[scott_rule] theorem ωScottContinuous_constructorValue {xs : X → Val ζ ℓ n (ι.nfields s c)}
    (hx : ωScottContinuous xs) : ωScottContinuous fun w => constructorValue E Γ b s c fs (xs w) := by
  simp only [constructorValue]
  split <;> scott

end Metalean
