import Soulgem.Spec.Env
/-! # Spec-side probes -/
open Lean4Lean Soulgem.Spec

namespace SpecProbes

/-- A `plain` field of type `t : Sort s`. -/
def field (t : VExpr) (s : VLevel) : SField := { ty := t, sort := s, cert := .plain t }

def struct (uvars : Nat) (params : List VExpr) (level : VLevel) (fs : List SField) : SBlock :=
  let c : SCtor := { name := `S.mk, type := .sort level, fields := fs, idx := [] }
  let t : SType := { name := `S, type := .sort level, indices := [], ctors := [c] }
  { uvars := uvars, params := params, level := level, types := [t] }

def sdep (level : VLevel) : SBlock :=
  struct 1 [.sort .zero, .forallE (.bvar 0) (.sort .zero)] level
    [field (.bvar 1) .zero, field (.app (.bvar 1) (.bvar 0)) .zero]

example : ((sdep (.param 0)).etaCtor? Soulgem.Spec.KProfile.k436).isSome = true := by decide
example : ((sdep (.succ (.param 0))).etaCtor? Soulgem.Spec.KProfile.k436).isSome = true := by decide
example : ((struct 1 [.sort .zero, .sort .zero] (.param 0)
    [field (.bvar 1) .zero, field (.bvar 1) .zero]).etaCtor? Soulgem.Spec.KProfile.k436).isSome = true := by decide
example :
    ((struct 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)]).etaCtor? Soulgem.Spec.KProfile.k436).isSome = false :=
  by decide
def mutualMAMB : SBlock :=
  let b := struct 0 [] (.succ .zero) [field (.const `Nat []) (.succ .zero)]
  let mbc : SCtor := { name := `MB.mk, type := .sort (.succ .zero),
                       fields := [field (.const `Nat []) (.succ .zero)], idx := [] }
  let mb : SType := { name := `MB, type := .sort (.succ .zero), indices := [], ctors := [mbc] }
  { b with types := b.types ++ [mb] }

example : (mutualMAMB.etaCtor? Soulgem.Spec.KProfile.k436).isSome = false := by decide

/-! Eta on members of larger blocks. -/

def two (uvars : Nat) (params : List VExpr) (level : VLevel) (fa fb : List SField) : SBlock :=
  let ca : SCtor := { name := `A.mk, type := .sort level, fields := fa, idx := [] }
  let cb : SCtor := { name := `B.mk, type := .sort level, fields := fb, idx := [] }
  { uvars := uvars, params := params, level := level,
    types := [{ name := `A, type := .sort level, indices := [], ctors := [ca] },
              { name := `B, type := .sort level, indices := [], ctors := [cb] }] }

example : (mutualMAMB.etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = true ∧ (mutualMAMB.etaRuleM Soulgem.Spec.KProfile.k436 1).isSome = true := by decide
example : ((two 1 [] (.param 0) [] []).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = true ∧
    ((two 1 [] (.param 0) [] []).etaRuleM Soulgem.Spec.KProfile.k436 1).isSome = true := by decide
example : (two 1 [] (.param 0) [] []).large = false := by decide
example : ((two 1 [.sort .zero] (.param 0) [field (.bvar 0) .zero] []).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = true := by decide
example : ((two 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)] []).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = false := by
  decide
example : ((two 0 [] (.succ .zero) [field (.const `B []) (.succ .zero)] []).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = false ∧
    ((two 0 [] (.succ .zero) [field (.const `B []) (.succ .zero)] []).etaRuleM Soulgem.Spec.KProfile.k436 1).isSome = false := by decide
example : (({ two 0 [] (.succ .zero) [] [] with
    types := [{ name := `A, type := .sort (.succ .zero), indices := [.sort .zero],
                ctors := [{ name := `A.mk, type := .sort (.succ .zero), fields := [], idx := [.const `True []] }] },
              (two 0 [] (.succ .zero) [] []).types[1]!] } : SBlock).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = false := by decide
example : (({ two 0 [] (.succ .zero) [] [] with
    types := [{ name := `A, type := .sort (.succ .zero), indices := [],
                ctors := [{ name := `A.mk, type := .sort (.succ .zero), fields := [], idx := [] },
                          { name := `A.mk2, type := .sort (.succ .zero), fields := [], idx := [] }] },
              (two 0 [] (.succ .zero) [] []).types[1]!] } : SBlock).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = false := by decide
example : ((sdep (.param 0)).etaRuleM Soulgem.Spec.KProfile.k436 0).isSome = false ∧ ((sdep (.param 0)).etaRuleS Soulgem.Spec.KProfile.k436).isSome = true ∧
    ((sdep (.param 0)).etaRule Soulgem.Spec.KProfile.k436).isSome = true ∧ ((sdep (.param 0)).etaRules Soulgem.Spec.KProfile.k436).length = 2 := by decide
example : ((struct 1 [.sort (.param 0)] (.param 0) [field (.bvar 0) (.param 0)]).etaRules Soulgem.Spec.KProfile.k436).length = 0 := by decide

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

def t1Decl : UDecl :=
  let t1 : VExpr := .const `T1 [.param 0]
  let t : UType :=
    { name := `T1
      type := .sort (.succ (.succ (.param 0)))
      ctors := [(`T1.mk, .forallE (.app (.const `J [.param 0]) t1) t1)] }
  { uvars := 1, nparams := 0, types := [t] }

def t1ElimNoMax : Bool :=
  match elim (indOf [.plain jBlock]) (fun _ => false) t1Decl with
  | .ok tr => tr.aux.length == 1 && !tr.types.any (·.ctors.any (hasMax ·.2))
  | .error _ => false

example : hasMax ((jBlock.types[0]!).ctors[0]!).type = true := by decide
example : t1ElimNoMax = true := by decide +kernel

end SpecProbes
