import Lean.Meta.Basic
import ConLeche.SetTheory.Core
/-! # The release conditions

The one definition of what the audited tree must satisfy. The gate's AUDIT-ALL (soulgem
`scripts/gate/landedaudit_files.sh`, which writes files that import this module and pins its blob) and
`Checks.ReleaseRoots` both call `audit`; neither holds its own copy.

1. Axioms: the walk from every safe non-axiom constant of the audited modules reaches no axiom outside `propext`,
   `Classical.choice`, `Quot.sound`, and no such axiom is declared outside the named probe modules (the kernel probes
   declare the axioms they send to the kernel; nothing may use them).
2. Carrier binding: in the statement of every safe theorem of the audited modules, every occurrence
   of `ConLeche.SetTheory` is applied to a variable bound by a `∀`, at a universe level that names a universe parameter
   after `Level.normalize` (`imax u 0` is `0`); and every constant whose statement (type, and value for a definition)
   reaches the class is named at levels that each name a parameter after `Level.normalize`. So a theorem's statement
   cannot write a carrier at a closed universe, a concrete, `ULift`, `let`- or `fun`-bound carrier, or name a
   class-reaching polymorphic constant at a closed level (`D.{0}`). Not decided: a carrier fixed inside the body of a
   definition with no universe parameter (`def M : Prop := ∀ (V : Type) [SetTheory V], ..`, named as `M`), and whether
   a statement's premises hold in F2's model (a file that this repository does not hold; a premise `False`, or one that pins or bounds the
   carrier's universe, passes). Those are read at meaning review, from the statements `audit` prints for the
   class-reaching `roots`.
-/
open Lean Meta

namespace Soulgem.ReleaseCond

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- One visited set over all constants; the cases are the kernel's (every kind visits its type, definitions, theorems
and opaques their value, an inductive its constructors; an axiom is collected). -/
partial def axWalk (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (s, a) => (s.insert c, a)
  let visit (e : Expr) : StateM (NameSet × Array Name) Unit := e.getUsedConstants.forM (axWalk env)
  match env.find? c with
  | some (.axiomInfo v) => modify (fun (s, a) => (s, a.push c)); visit v.type
  | some (.defnInfo v) => visit v.type; visit v.value
  | some (.thmInfo v) => visit v.type; visit v.value
  | some (.opaqueInfo v) => visit v.type; visit v.value
  | some (.quotInfo v) => visit v.type
  | some (.ctorInfo v) => visit v.type
  | some (.recInfo v) => visit v.type
  | some (.inductInfo v) => visit v.type; v.ctors.forM (axWalk env)
  | none => pure ()

/-- The constants a statement means: types, definition values and constructors, never a theorem's proof. -/
partial def stmtWalk (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  let visit (e : Expr) : StateM NameSet Unit := e.getUsedConstants.forM (stmtWalk env)
  match env.find? c with
  | some (.defnInfo v) => visit v.type; visit v.value
  | some (.inductInfo v) => visit v.type; v.ctors.forM (stmtWalk env)
  | some ci => visit ci.type
  | none => pure ()

def reachesSetTheory (env : Environment) (r : Name) : Bool :=
  ((stmtWalk env r).run {}).2.contains ``ConLeche.SetTheory

/-- Whether a constant's statement reaches the class, cached over all constants; the dependency graph is acyclic. -/
partial def reachMemo (env : Environment) (c : Name) : StateM (NameMap Bool) Bool := do
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  let deps : List Name := match env.find? c with
    | some (.defnInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
    | some (.inductInfo v) => v.type.getUsedConstants.toList ++ v.ctors
    | some ci => ci.type.getUsedConstants.toList
    | none => []
  let b ← if c == ``ConLeche.SetTheory then pure true else deps.anyM (reachMemo env)
  modify (·.insert c b); return b

/-- Condition 2 on one closed statement; `foralls` holds, innermost first, whether each enclosing binder is a `∀`. -/
partial def carrierFault? (reach : NameMap Bool) (foralls : List Bool) : Expr → Option String
  | .app (.const ``ConLeche.SetTheory [l]) x => match x with
    | .bvar i =>
      if !foralls.getD i false then some "a carrier bound by a `let` or `fun`, not by a `∀`"
      else if !l.normalize.hasParam then some s!"a carrier at the closed universe `{l}`"
      else none
    | _ => some s!"the class at `{x}`, which is no bound variable"
  | .const ``ConLeche.SetTheory _ => some "the class unapplied"
  | .const c ls =>
    if (reach.find? c).getD false && ls.any (!·.normalize.hasParam) then
      some s!"`{c}`, whose statement reaches the class, at the closed levels {ls}"
    else none
  | .app f a => carrierFault? reach foralls f <|> carrierFault? reach foralls a
  | .forallE _ t b _ => carrierFault? reach foralls t <|> carrierFault? reach (true :: foralls) b
  | .lam _ t b _ => carrierFault? reach foralls t <|> carrierFault? reach (false :: foralls) b
  | .letE _ t v b _ =>
    carrierFault? reach foralls t <|> carrierFault? reach foralls v <|> carrierFault? reach (false :: foralls) b
  | .mdata _ e | .proj _ _ e => carrierFault? reach foralls e
  | _ => none

/-- Condition 1 over every constant of `mods` (each must be loaded; `probes ⊆ mods`), condition 2 over every theorem
of `mods`; each of `roots` must exist, and the statement of each that reaches the class is printed as `ROOT-STMT`.
Prints `LABEL modules N, constants C, theorems T, unsafe (not walked) U, probe axioms P, read by module: nonstandard B
(must be 0) [..]; theorems naming SetTheory S, refused F (must be 0) [..]; roots R, reaching SetTheory Q`, throws if
F > 0, and returns B. -/
def audit (label : String) (mods probes roots : List Name) : CoreM Nat := do
  let env ← getEnv
  let idxs := mods.filterMap env.getModuleIdx?
  unless idxs.length == mods.length && probes.all mods.contains && roots.all env.contains do
    throwError m!"{label}: a module, probe or root is not loaded: {mods} {probes} {roots.filter (!env.contains ·)}"
  let mut total := 0
  let mut thms := 0
  let mut unsafeN := 0
  let mut probeAx := 0
  let mut naming := 0
  let mut refused : Array String := #[]
  let mut declared : Array Name := #[]
  let mut memo : NameMap Bool := {}
  let mut st : NameSet × Array Name := ({}, #[])
  -- membership by a mask over module indices: `idxs.any` per constant is quadratic over the tree
  let mut inMods : Array Bool := Array.replicate env.header.moduleNames.size false
  for i in idxs do inMods := inMods.set! i.toNat true
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless inMods.getD i.toNat false do continue
    total := total + 1
    -- the kernel refuses a safe constant that names an unsafe one, so an unsafe constant reaches no claim
    if ci.isUnsafe then unsafeN := unsafeN + 1; continue
    if ci.isTheorem then
      thms := thms + 1
      if ci.type.getUsedConstants.contains ``ConLeche.SetTheory then naming := naming + 1
      for d in ci.type.getUsedConstants do memo := ((reachMemo env d).run memo).2
      if let some m := carrierFault? memo [] ci.type then refused := refused.push s!"{n}: {m}"
    if let .axiomInfo _ := ci then
      unless stdAxioms.contains n do
        if probes.contains env.header.moduleNames[i.toNat]! then probeAx := probeAx + 1
        else declared := declared.push n
      continue
    st := ((axWalk env n).run st).2
  let bad := declared ++ st.2.filter fun a => !stdAxioms.contains a
  let reaching := roots.filter (reachesSetTheory env)
  for r in reaching do
    let ci ← getConstInfo r
    let s ← withOptions (·.setBool `pp.universes true) <| (ppExpr ci.type).run'
    IO.println s!"ROOT-STMT {r}.\{{", ".intercalate (ci.levelParams.map toString)}} : {s}"
  IO.println (s!"{label} modules {mods.length}, constants {total}, theorems {thms}, unsafe (not walked) {unsafeN}, " ++
    s!"probe axioms {probeAx}, read by module: nonstandard {bad.size} (must be 0) {bad.toList.take 12}; " ++
    s!"theorems naming SetTheory {naming}, refused {refused.size} (must be 0) {refused.toList.take 12}; " ++
    s!"roots {roots.length}, reaching SetTheory {reaching.length}")
  unless refused.isEmpty do
    throwError "{label}: theorems binding ConLeche.SetTheory outside condition 2: {refused.toList.take 12}"
  return bad.size

end Soulgem.ReleaseCond
