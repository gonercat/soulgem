import Soulgem.Spec.Env
/-! # Spec-side probes

The Spec half of two README divergence bullets (structure eta, level instantiation), as
kernel-checked facts about Spec's own functions: each example fails the build if Spec's rule
differs from what the bullet says.
The kernel half is `Checks/Kernel.lean`.
-/
open Lean4Lean Soulgem.Spec

namespace SpecProbes

/-- A `plain` field of type `t : Sort s`. -/
def field (t : VExpr) (s : VLevel) : SField := { ty := t, sort := s, cert := .plain t }

/-- A one-member, one-constructor block with no indices. -/
def struct (uvars : Nat) (params : List VExpr) (level : VLevel) (fs : List SField) : SBlock :=
  let c : SCtor := { name := `S.mk, type := .sort level, fields := fs, idx := [] }
  let t : SType := { name := `S, type := .sort level, indices := [], ctors := [c] }
  { uvars := uvars, params := params, level := level, types := [t] }

/-- `SDep.{u} (P : Prop) (Q : P → Prop) : Sort u := mk (h1 : P) (h2 : Q h1)` (Kernel.lean). -/
def sdep (level : VLevel) : SBlock :=
  struct 1 [.sort .zero, .forallE (.bvar 0) (.sort .zero)] level
    [field (.bvar 1) .zero, field (.app (.bvar 1) (.bvar 0)) .zero]

-- Structure eta: level possibly zero and a field depending on an earlier one: eta since the eta widening
-- as in the kernel, which accepts `SDep_eta`.
example : (sdep (.param 0)).etaCtor?.isSome = true := by decide
-- The same fields at a level that is never zero: eta.
example : (sdep (.succ (.param 0))).etaCtor?.isSome = true := by decide
-- Non-dependent fields at a level that may be zero: eta.
example : (struct 1 [.sort .zero, .sort .zero] (.param 0)
    [field (.bvar 1) .zero, field (.bvar 1) .zero]).etaCtor?.isSome = true := by decide
-- `PBox.{u} (α : Sort u) : Sort u := mk (v : α)` is not large-eliminating: no eta in Spec
-- (the kernel accepts `PBox_eta`).
example :
    (struct 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)]).etaCtor?.isSome = false :=
  by decide
-- A two-member block (the kernel's `MA`/`MB`): no one-member rule; `etaRuleM` gives it eta (below).
def mutualMAMB : SBlock :=
  let b := struct 0 [] (.succ .zero) [field (.const `Nat []) (.succ .zero)]
  let mbc : SCtor := { name := `MB.mk, type := .sort (.succ .zero),
                       fields := [field (.const `Nat []) (.succ .zero)], idx := [] }
  let mb : SType := { name := `MB, type := .sort (.succ .zero), indices := [], ctors := [mbc] }
  { b with types := b.types ++ [mb] }

example : mutualMAMB.etaCtor?.isSome = false := by decide

/-! Eta on members of larger blocks: the kernel gives member `j` eta when it has one
constructor and no indices and the block is not `is_rec` (`is_non_rec_structure`). Spec's `etaRuleM` grants it
when, in addition, the recursor can type every projection (large, or every field a proof); the rest of that class
(not large, a data field) gets no rule in Spec. One line per case. -/

/-- A two-member block at `level`, member `A` with constructor fields `fa`, member `B` with `fb`, both with no
indices. -/
def two (uvars : Nat) (params : List VExpr) (level : VLevel) (fa fb : List SField) : SBlock :=
  let ca : SCtor := { name := `A.mk, type := .sort level, fields := fa, idx := [] }
  let cb : SCtor := { name := `B.mk, type := .sort level, fields := fb, idx := [] }
  { uvars := uvars, params := params, level := level,
    types := [{ name := `A, type := .sort level, indices := [], ctors := [ca] },
              { name := `B, type := .sort level, indices := [], ctors := [cb] }] }

-- large (level never zero), a data field: eta on both members (the kernel's `MA`/`MB`).
example : (mutualMAMB.etaRuleM 0).isSome = true ∧ (mutualMAMB.etaRuleM 1).isSome = true := by decide
-- no fields, level may be zero (not large): unit-like defeq on both members (the kernel's `UA`/`UB`).
example : ((two 1 [] (.param 0) [] []).etaRuleM 0).isSome = true ∧
    ((two 1 [] (.param 0) [] []).etaRuleM 1).isSome = true := by decide
example : (two 1 [] (.param 0) [] []).large = false := by decide
-- not large, every field a proof (`P : Prop`): eta, the recursor's motives into `Prop`.
example : ((two 1 [.sort .zero] (.param 0) [field (.bvar 0) .zero] []).etaRuleM 0).isSome = true := by decide
-- not large, a data field (`α : Sort u`): no rule in Spec, while the kernel gives eta (`SA.{1} PUnit`).
example : ((two 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)] []).etaRuleM 0).isSome = false := by
  decide
-- the kernel gives no eta, and neither does Spec. A recursive block (a field names a member):
example : ((two 0 [] (.succ .zero) [field (.const `B []) (.succ .zero)] []).etaRuleM 0).isSome = false ∧
    ((two 0 [] (.succ .zero) [field (.const `B []) (.succ .zero)] []).etaRuleM 1).isSome = false := by decide
-- an indexed member,
example : (({ two 0 [] (.succ .zero) [] [] with
    types := [{ name := `A, type := .sort (.succ .zero), indices := [.sort .zero],
                ctors := [{ name := `A.mk, type := .sort (.succ .zero), fields := [], idx := [.const `True []] }] },
              (two 0 [] (.succ .zero) [] []).types[1]!] } : SBlock).etaRuleM 0).isSome = false := by decide
-- two constructors,
example : (({ two 0 [] (.succ .zero) [] [] with
    types := [{ name := `A, type := .sort (.succ .zero), indices := [],
                ctors := [{ name := `A.mk, type := .sort (.succ .zero), fields := [], idx := [] },
                          { name := `A.mk2, type := .sort (.succ .zero), fields := [], idx := [] }] },
              (two 0 [] (.succ .zero) [] []).types[1]!] } : SBlock).etaRuleM 0).isSome = false := by decide
-- and a one-member block, which keeps `etaRule` and adds `etaRuleS` before it:
example : ((sdep (.param 0)).etaRuleM 0).isSome = false ∧ (sdep (.param 0)).etaRuleS.isSome = true ∧
    (sdep (.param 0)).etaRule.isSome = true ∧ (sdep (.param 0)).etaRules.length = 2 := by decide
-- `PBox` has no eta rule at all.
example : (struct 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)]).etaRules.length = 0 := by decide

def hasMaxL : VLevel → Bool
  | .max .. => true
  | .succ l => hasMaxL l
  | .imax a b => hasMaxL a || hasMaxL b
  | _ => false

def hasMax : VExpr → Bool
  | .sort l => hasMaxL l
  | .const _ ls => ls.any hasMaxL
  | .app f a | .lam f a | .forallE f a => hasMax f || hasMax a
  | _ => false

/-- Kernel.lean's `J.{u} (α : Sort (u+2)) : Sort (u+2) := mk (a : α) (A : Sort (max u u))`. -/
def jBlock : SBlock :=
  let uu : VLevel := .succ (.succ (.param 0))
  let mu : VLevel := .max (.param 0) (.param 0)
  let c : SCtor :=
    { name := `J.mk
      type := .forallE (.sort uu) (.forallE (.bvar 0) (.forallE (.sort mu)
        (.app (.const `J [.param 0]) (.bvar 2))))
      fields := [field (.bvar 0) uu, field (.sort mu) (.succ mu)]
      idx := [] }
  { uvars := 1, params := [.sort uu], level := uu,
    types := [{ name := `J, type := .forallE (.sort uu) (.sort uu), indices := [], ctors := [c] }] }

/-- Kernel.lean's `T1.{u} : Sort (u+2) := mk (x : J.{u} T1)`. -/
def t1Decl : UDecl :=
  let t1 : VExpr := .const `T1 [.param 0]
  let t : UType :=
    { name := `T1
      type := .sort (.succ (.succ (.param 0)))
      ctors := [(`T1.mk, .forallE (.app (.const `J [.param 0]) t1) t1)] }
  { uvars := 1, nparams := 0, types := [t] }

/-- `elim` on `T1` made one auxiliary type and no constructor type of the result has a `max`. -/
def t1ElimNoMax : Bool :=
  match elim (indOf [.plain jBlock]) (fun _ => false) t1Decl with
  | .ok tr => tr.aux.length == 1 && !tr.types.any (·.ctors.any (hasMax ·.2))
  | .error _ => false

-- Level instantiation: `J.mk` has `max u u`, and Spec's nested translation of `T1` drops it
-- (`instLK` simplifies `max u u` to `u`); the kernel keeps it when the level object is shared
-- (Kernel.lean, `T1.rec has max`).
example : hasMax ((jBlock.types[0]!).ctors[0]!).type = true := by decide
example : t1ElimNoMax = true := by decide +kernel

end SpecProbes
