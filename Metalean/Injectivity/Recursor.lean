/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Inductive
public import Metalean.Injectivity.Reflector

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def canonical (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ n ι where
  args := indArgsName E Γ F.args
  level := F.level
  motive k := name E Γ (F.motiveType E k) (F.motive k)
  minor g s c := name E Γ (F.minorType E g s c) (F.minor g s c)

/-- The value of the recursor at a constructor, as a function of the fields. -/
def caseBody (F : Eliminator ζ ℓ m ι) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    Expr ζ ℓ m :=
  ((F.args.grp E g).fieldTele E s c).lam ((F.subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars m _ 0))

section

variable (s : Fin ι.nsorts) (cases : Fin (ι.nctors s) → V ζ ℓ n)

open scoped Classical in
def runAt (b : Σ κ : IndSig, Fin κ.nsorts) : (c : Fin (b.1.nctors b.2)) → V ζ ℓ n :=
  if h : b = ⟨ι, s⟩ then by subst b; exact cases else ⊥

def dataCase (z : Layer.Spine ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne _ => pack (.ne z)
  | .ctor _ i c fs xs => apps (runAt s cases ⟨_, i⟩ c) fs xs
  | _ => ⊥

/-- `a` are fields of a constructor of the type `b.ind s is`; `b` and `is` are names. -/
def Matches (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
    (a : (c : Fin (ι.nctors s)) × Subst ζ ℓ (ι.nfields s c) n) : Prop :=
  ∃ d : IndArgs ζ ℓ n ι,
    E[Γ] ⊢ d.ctor s a.1 a.2 : d.ind s (d.target E s a.1 a.2) ∧
      indName E Γ d s (d.target E s a.1 a.2) = b.ind s is

open scoped Classical in
/-- The values of the fields of a proof: a field is given by an index of the type, or is a proof. -/
def Group.erased {k : Nat} {G : GSig} (S : Group ζ k m G) {s : Fin G.nsorts} (c : Fin (G.nctors s))
    (js : Fin (G.nindices s) → V ζ ℓ n) (f : Fin (G.nfields s c)) : V ζ ℓ n :=
  if h : ∃ i, S.target s c i = .var (f.natAdd (m + G.nsorts)) then js h.choose else ⊥

open scoped Classical in
def eliminate (a : IndArgs ζ ℓ n ι) (z : Layer.Spine ζ ℓ n) (is : Subst ζ ℓ (ι.nindices s) n)
    (js : Fin (ι.nindices s) → V ζ ℓ n) (x : V ζ ℓ n) : V ζ ℓ n :=
  if (a.block E).level{a.levels}.rel then dataCase s cases z (unpack (unpack x).major)
  else if h : ∃ v, Matches E Γ s a is v then
    apps (cases h.choose.1) h.choose.2 ((a.block E).types.erased h.choose.1 js)
  else pack (.ne z)

end

def recursor (F : Eliminator ζ ℓ n ι) (k : ι.Cls) (cases : Fin ((ι.sigOf k.1).nctors k.2) → V ζ ℓ n)
    (is : Subst ζ ℓ (ι.ar k) n) (a : Expr ζ ℓ n) (js : Fin (ι.ar k) → V ζ ℓ n) (d x : V ζ ℓ n) : V ζ ℓ n :=
  let b := F.args.grp E k.1
  let is' := indexNames E Γ b k.2 is
  let t := Inductive.motiveResult (F.motive k) is a
  project E Γ (name E Γ t (F.apply k is a))
    (d, eliminate E Γ k.2 cases (indArgsName E Γ b)
      (.recr (canonical E Γ F) k is' (name E Γ (b.ind k.2 is) a)) is' js x)

section

variable (s : Fin ι.nsorts) {cases : X → Fin (ι.nctors s) → V ζ ℓ n}

@[scott_rule] theorem ωScottContinuous_runAt (b : Σ κ : IndSig, Fin κ.nsorts)
    (c : Fin (b.1.nctors b.2)) (hc : ωScottContinuous cases) :
    ωScottContinuous fun w => runAt s (cases w) b c := by
  by_cases h : b = ⟨ι, s⟩
  · subst b
    simp only [runAt, dite_true]
    scott
  · simp only [runAt, h, dite_false]
    scott

@[scott_rule] theorem ωScottContinuous_dataCase (z : Layer.Spine ζ ℓ n)
    {v : X → Layer ζ ℓ n (V ζ ℓ n)} (hc : ωScottContinuous cases) (hv : ωScottContinuous v) :
    ωScottContinuous fun w => dataCase s (cases w) z (v w) := by
  refine (ωScottContinuous.fromProd (f := fun p : X × Layer ζ ℓ n (V ζ ℓ n) =>
    dataCase s (cases p.1) z p.2) ?_ ?_).comp (ωScottContinuous.prodMk ωScottContinuous.id hv)
  · intro w
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> scott [dataCase]
  · intro a
    cases a <;> scott [dataCase]

@[scott_rule] theorem ωScottContinuous_erased {k : Nat} {G : GSig}
    (S : Group ζ k m G) {s : Fin G.nsorts} (c : Fin (G.nctors s))
    {js : X → Fin (G.nindices s) → V ζ ℓ n} (h : ωScottContinuous js) :
    ωScottContinuous fun w => S.erased c (js w) := by
  apply ωScottContinuous.of_apply₂
  intro f
  unfold Group.erased
  split
  · exact h.apply₂ _
  · scott

@[scott_rule] theorem ωScottContinuous_eliminate (a : IndArgs ζ ℓ n ι) (z : Layer.Spine ζ ℓ n)
    (is : Subst ζ ℓ (ι.nindices s) n) {js : X → Fin (ι.nindices s) → V ζ ℓ n} {x : X → V ζ ℓ n}
    (hc : ωScottContinuous cases) (hj : ωScottContinuous js) (hx : ωScottContinuous x) :
    ωScottContinuous fun w => eliminate E Γ s (cases w) a z is (js w) (x w) := by
  unfold eliminate
  split
  · scott
  · split <;> scott

end

@[scott_rule] theorem ωScottContinuous_recursor (F : Eliminator ζ ℓ n ι) (k : ι.Cls)
    {cases : X → Fin ((ι.sigOf k.1).nctors k.2) → V ζ ℓ n}
    (is : Subst ζ ℓ (ι.ar k) n) (a : Expr ζ ℓ n) {js : X → Fin (ι.ar k) → V ζ ℓ n} {d x : X → V ζ ℓ n}
    (hc : ωScottContinuous cases) (hj : ωScottContinuous js) (hd : ωScottContinuous d) (hx : ωScottContinuous x) :
    ωScottContinuous fun w => recursor E Γ F k (cases w) is a (js w) (d w) (x w) := by
  simp only [recursor]
  scott

end Metalean
