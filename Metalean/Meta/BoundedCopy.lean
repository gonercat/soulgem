/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Binders
public meta import Lean.Meta.Constructions.CasesOn

@[expose] public section

namespace Metalean.Meta

open Lean Meta Elab Command Term

syntax copyPremises := "| " ident,+ " => " term

/-- `bounded_copy N₁, ... of J₁, ... (p : P)* where | rule => premise ...` copies the mutual inductive propositions `J₁`, ... at `ℓ = 0`, with
the further parameters `(p : P)*` and one more last premise for each rule that is listed. -/
syntax (name := boundedCopy)
  "bounded_copy " ident,+ " of " ident,+ (ppSpace bracketedBinder)* " where"
  (ppLine copyPremises)* : command

private meta partial def rename (map : NameMap Name) (params : Array Expr) (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    let some n' := map.find? n | return .continue
    return .visit (mkAppN (.const n' us) (params ++ e.getAppArgs.extract 3)))

@[command_elab boundedCopy]
meta def elabBoundedCopy : CommandElab
  | `(command| bounded_copy $new,* of $old,* $bs* where $[$rules]*) => liftTermElabM do
    let olds ← old.getElems.mapM fun i => realizeGlobalConstNoOverload i
    let ns ← getCurrNamespace
    let news := new.getElems.map (ns ++ ·.getId)
    unless olds.size = news.size do throwError "{olds.size} judgements, {news.size} names"
    let map := (olds.zip news).foldl (fun m (o, n) => m.insert o n) ({} : NameMap Name)
    let mut extra : NameMap (Syntax × Term) := {}
    for r in rules do
      let `(copyPremises| | $names,* => $t) := r | throwUnsupportedSyntax
      for n in names.getElems do
        extra := extra.insert n.getId (n, t)
    let build (type : Expr) (k : Expr → TermElabM Expr) : TermElabM (Expr × Nat) :=
      forallBoundedTelescope type (some 3) fun ps body => do
        let body := body.replaceFVar ps[2]! (mkNatLit 0)
        Term.elabBinders bs fun qs => do
          let params := #[ps[0]!, ps[1]!] ++ qs
          return (← mkForallFVars params (← rename map params (← k body)), params.size)
    let mut used : NameSet := {}
    let mut types : List InductiveType := []
    let mut nparams := 0
    for (o, n) in olds.zip news do
      let info ← getConstInfoInduct o
      let (type, np) ← build info.type pure
      nparams := np
      let mut ctors : List Constructor := []
      for c in info.ctors do
        let short := c.replacePrefix o .anonymous
        if extra.contains short then used := used.insert short
        let (ctype, _) ← build (← getConstInfoCtor c).type fun body =>
          forallTelescope body fun xs concl => do
            let some (_, t) := extra.find? short | mkForallFVars xs concl
            let p ← elabTermEnsuringType t (mkSort .zero)
            synthesizeSyntheticMVarsNoPostponing
            mkForallFVars xs (← mkArrow (← instantiateMVars p) concl)
        ctors := ctors ++ [⟨n ++ short, ctype.inferImplicit nparams true⟩]
      types := types ++ [{ info with name := n, type, ctors }]
    for (n, stx, _) in extra do
      unless used.contains n do throwErrorAt stx "no rule {n}"
    addDecl (.inductDecl [] nparams types false)
    for n in news do mkCasesOn n
  | _ => throwUnsupportedSyntax

end Metalean.Meta
