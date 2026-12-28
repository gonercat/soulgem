import Lean
import Soulgem.Theory.Gate.Fixed

/-! `fixedRecord` and `quotType` against the declarations of this Lean: every constant that its three axioms reach, `Nat` and `False`. -/

open Lean Elab Command

namespace Soulgem.FixedTest

partial def level : Level → Except String RawLevel
  | .zero => return .zero
  | .succ a => return .succ (← level a)
  | .max a b => return .max (← level a) (← level b)
  | .imax a b => return .imax (← level a) (← level b)
  | .param u => return .param u
  | .mvar _ => throw "open level"

partial def tree : Expr → Except String Tree
  | .bvar i => return .bvar i
  | .sort l => return .sort (← level l)
  | .const c ls => return .const c (← ls.mapM level)
  | .app f a => return .app (← tree f) (← tree a)
  | .lam _ A b _ => return .lam (← tree A) (← tree b)
  | .forallE _ A b _ => return .pi (← tree A) (← tree b)
  | .mdata _ e => tree e
  | e => throw s!"unexpected term {e.ctorName}"

def const (v : ConstantVal) : Except String Const :=
  return { name := v.name, params := v.levelParams, type := ← tree v.type }

def record (env : Environment) (c : Lean.Name) : Except String RawDecl := do
  match env.find? c with
  | some (.axiomInfo a) => return .axiom a.levelParams (← tree a.type)
  | some (.quotInfo _) => return .quot
  | some (.inductInfo i) =>
    let some (.recInfo r) := env.find? (mkRecName c) | throw s!"{c}: no recursor"
    let ctors : List Ctor ← i.ctors.mapM fun k => do
      let some (.ctorInfo x) := env.find? k | throw s!"{k}: no constructor"
      let t ← const x.toConstantVal
      return { t with induct := x.induct, cidx := x.cidx, nparams := x.numParams, nfields := x.numFields, isUnsafe := x.isUnsafe }
    let rules : List Rule ← r.rules.mapM fun u => return ⟨u.ctor, u.nfields, ← tree u.rhs⟩
    let t ← const i.toConstantVal
    let type : IndType := { t with
      nparams := i.numParams, nindices := i.numIndices, all := i.all, ctors := i.ctors, nnested := i.numNested, isRec := i.isRec,
      isUnsafe := i.isUnsafe, flags := .v320 i.isImpredicative i.isK i.hasProjections i.hasEta i.hasLargeElim }
    let t ← const r.toConstantVal
    let recursor : Recursor := { t with
      all := r.all, nparams := r.numParams, nindices := r.numIndices, nmotives := r.numMotives, nminors := r.numMinors, rules, k := r.k,
      isUnsafe := r.isUnsafe }
    return .block { types := [type], ctors, recs := [recursor] }
  | _ => throw s!"{c}: neither an axiom nor an inductive type"

partial def reached (env : Environment) (todo : List Lean.Name) (seen : NameSet) : NameSet := Id.run do
  let c :: todo := todo | return seen
  let c := match env.find? c with
    | some (.ctorInfo x) => x.induct
    | some (.quotInfo _) => `Quot
    | _ => c
  if seen.contains c then return reached env todo seen
  let some i := env.find? c | return reached env todo (seen.insert c)
  let more := match i with
    | .inductInfo v => v.ctors.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants.toList)).getD []
    | _ => []
  reached env (i.type.getUsedConstants.toList ++ more ++ todo) (seen.insert c)

run_cmd do
  let env ← getEnv
  let own := (reached env [``propext, ``Classical.choice, ``Quot.sound, ``Nat, ``False] {}).toList
  for c in own do
    let r ← ofExcept (record env c)
    unless fixedRecord .v320 r.level c == some r do throwError "{c}: another record than Lean's"
  for c in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
    let some i := env.find? c | throwError "{c}: missing"
    unless quotType .v320 c == some (i.levelParams, ← ofExcept (tree i.type)) do throwError "{c}: another type than Lean's"
  logInfo m!"compared: {own}"

end Soulgem.FixedTest
