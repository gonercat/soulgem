/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.LabelAttribute
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Assumption
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.Tactic.Replace

public section

/-- Rules of the tactic `scott`: `ωScottContinuous f`, or continuity of an application. -/
register_label_attr scott_rule

namespace Metalean.Scott

open Lean Meta

private meta def cpo (n : Name) : Name := `Metalean.OmegaCompletePartialOrder ++ n

private meta def claim? (e : Expr) : Option Expr :=
  if e.isAppOfArity (cpo `ωScottContinuous) 5 then some e.appArg! else none

private meta def withBody {α : Type} (f : Expr) (k : Expr → Expr → MetaM α) : MetaM α := do
  let .forallE _ d .. ← whnfR (← inferType f) | throwError "not a function: {f}"
  withLocalDeclD `x d fun x => do
    let b ← whnfR (f.beta #[x])
    let b ← match b.getAppFn with
      | .proj s i e => pure (mkAppN (← mkProjection e (getStructureFields (← getEnv) s)[i]!) b.getAppArgs)
      | _ => pure b
    k x (← if b.isAppOf ``Function.comp || b.isAppOf ``Function.uncurry then (·.headBeta) <$> unfoldDefinition b else pure b)

private meta def key (e : Expr) : Name :=
  .num (match e.getAppFn with
  | .const n _ => n
  | _ => .anonymous) e.getAppNumArgs

private meta def headOf (f : Expr) : MetaM Name := withBody f fun _ b => return key b

private meta def byHyp (h : LocalDecl) (g : MVarId) : MetaM Unit := g.withContext do
  unless (← withReducibleAndInstances (g.apply h.toExpr)).isEmpty do throwError "{h.toExpr} leaves goals"

private meta partial def solve (rules : NameMap (List Name)) (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
    let some f := claim? t
      | withReducibleAndInstances g.assumption
    let failures ← IO.mkRef #[]
    let attempt (t : MetaM Unit) : MetaM Bool := do
      let s ← saveState
      try t; return true catch e => s.restore; failures.modify (·.push (indentD e.toMessageData)); return false
    for h in ← getLCtx do
      unless h.isImplementationDetail do
        if ((← instantiateMVars h.type).getForallBody.getAppFn.isConstOf (cpo `ωScottContinuous)) then
          if ← attempt (byHyp h g) then return
          if ← attempt (do
            let e ← mkConstWithFreshMVarLevels (cpo `ContinuousHom.ωScottContinuous_of_apply₂)
            for g in ← withReducibleAndInstances (g.apply e) do byHyp h (← g.intros).2) then return
    withBody f fun x b => do
      let g ← g.replaceTargetDefEq (mkApp t.appFn! (← mkLambdaFVars #[x] b))
      let step (e : Expr) : MetaM Unit := do
        for h in ← withReducibleAndInstances (g.apply e) do solve rules h
      let to (n : Name) : MetaM Unit := do step (← mkConstWithFreshMVarLevels (cpo (`ωScottContinuous ++ n)))
      unless b.containsFVar x.fvarId! do return ← to `const
      if b == x then return ← to `id
      if b.isLambda then return ← to `of_apply₂
      for r in rules.find? (key b) |>.getD [] do
        if ← attempt (do step (← mkConstWithFreshMVarLevels r)) then return
      if let .num n k := key b then
        if (List.range 4).any fun i => rules.contains (.num n (k + i + 1)) then return ← to `of_apply₂
      if let .app h a := b then
        unless a.containsFVar x.fvarId! do
          let t ← mkFreshExprSyntheticOpaqueMVar (← mkAppM (cpo `ωScottContinuous) #[← mkLambdaFVars #[x] h])
          solve rules t.mvarId!
          return ← step (← mkAppM (cpo `ωScottContinuous.apply₂) #[t, a])
        if !h.containsFVar x.fvarId! && a != x then
          let t ← mkFreshExprSyntheticOpaqueMVar (← mkAppM (cpo `ωScottContinuous) #[h])
          let u ← mkFreshExprSyntheticOpaqueMVar (← mkAppM (cpo `ωScottContinuous) #[← mkLambdaFVars #[x] a])
          solve rules t.mvarId!
          solve rules u.mvarId!
          return ← step (← mkAppM (cpo `ωScottContinuous.comp) #[t, u])
      throwError "scott: no rule for{indentExpr b}{MessageData.joinSep (← failures.get).toList ""}"

elab "scott_core" : tactic => Elab.Tactic.liftMetaFinishingTactic fun g => do
  let mut rules : NameMap (List Name) := {}
  for r in ← labelled `scott_rule do
    let n ← forallMetaTelescope (← getConstInfo r).type >>= fun (_, _, e) => do
      let some f := claim? e | throwError "scott: {r} is not a continuity claim"
      headOf f
    rules := rules.insert n (r :: (rules.find? n).getD [])
  solve rules g

syntax "scott" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| scott) => `(tactic| scott_core)
  | `(tactic| scott [$ds,*]) => `(tactic| (simp only [$ds,*]; scott_core))

end Metalean.Scott
