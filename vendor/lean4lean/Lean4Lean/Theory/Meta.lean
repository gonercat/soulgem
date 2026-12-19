module

public import Batteries.Lean.Expr
public import Lean4Lean.Std.Control
public import Lean4Lean.Std.ToExpr
public import Lean4Lean.Theory.VEnv
public import Lean4Lean.Inductive.Reduce
public meta import Batteries.Lean.Expr
public meta import Lean4Lean.Std.Control
public meta import Lean4Lean.Std.ToExpr
public meta import Lean4Lean.Theory.VEnv
public meta import Lean4Lean.Inductive.Reduce
import all Batteries.Lean.Expr
import all Init.Control.Reader
import all Init.Control.State
import all Init.Control.StateRef
import all Init.Data.Array.Basic
import all Init.Data.Array.BinSearch
import all Init.Data.Array.InsertionSort
import all Init.Data.Array.QSort.Basic
import all Init.Data.Array.Subarray
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Format.Syntax
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Control
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Polymorphic.Iterators
import all Init.Data.Range.Polymorphic.RangeIterator
import all Init.Data.Repr
import all Init.Data.Slice.Operations
import all Init.Data.Stream
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Iterate
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Dynamic
import all Init.Meta.Defs
import all Init.MetaTypes
import all Init.Prelude
import all Init.System.IO
import all Init.System.IOError
import all Init.System.ST
import all Init.WFExtrinsicFix
import all Init.While
import all Lean.Attributes
import all Lean.AuxRecursor
import all Lean.Class
import all Lean.Compiler.MetaAttr
import all Lean.CoreM
import all Lean.Data.Json.Basic
import all Lean.Data.KVMap
import all Lean.Data.LOption
import all Lean.Data.Lsp.Utf16
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Data.Options
import all Lean.Data.PersistentArray
import all Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashSet
import all Lean.Data.Position
import all Lean.Data.SMap
import all Lean.Declaration
import all Lean.DocString.Links
import all Lean.Elab.Binders
import all Lean.Elab.Config
import all Lean.Elab.Exception
import all Lean.Elab.InfoTree.Main
import all Lean.Elab.InfoTree.Types
import all Lean.Elab.Term.TermElabM
import all Lean.Elab.Util
import all Lean.EnvExtension
import all Lean.Environment
import all Lean.Exception
import all Lean.Expr
import all Lean.ExtraModUses
import all Lean.InternalExceptionId
import all Lean.Level
import all Lean.LocalContext
import all Lean.Log
import all Lean.Message
import all Lean.Meta.AbstractMVars
import all Lean.Meta.AppBuilder
import all Lean.Meta.Basic
import all Lean.Meta.Check
import all Lean.Meta.Coe
import all Lean.Meta.CollectMVars
import all Lean.Meta.CtorRecognizer
import all Lean.Meta.DecLevel
import all Lean.Meta.DiscrTree.Basic
import all Lean.Meta.DiscrTree.Main
import all Lean.Meta.DiscrTree.Types
import all Lean.Meta.DiscrTree.Util
import all Lean.Meta.GetUnfoldableConst
import all Lean.Meta.InferType
import all Lean.Meta.Instances
import all Lean.Meta.LitValues
import all Lean.Meta.Match.MatchPatternAttr
import all Lean.Meta.Match.MatcherInfo
import all Lean.Meta.Sorry
import all Lean.Meta.SynthInstance
import all Lean.Meta.Transform
import all Lean.Meta.WHNF
import all Lean.MetavarContext
import all Lean.MonadEnv
import all Lean.OriginalConstKind
import all Lean.PrivateName
import all Lean.ProjFns
import all Lean.ReducibilityAttrs
import all Lean.ScopedEnvExtension
import all Lean.ToExpr
import all Lean.Util.CollectFVars
import all Lean.Util.FindExpr
import all Lean.Util.InstantiateLevelParams
import all Lean.Util.MonadBacktrack
import all Lean.Util.MonadCache
import all Lean.Util.PPExt
import all Lean.Util.Profile
import all Lean.Util.ReplaceExpr
import all Lean.Util.Sorry
import all Lean.Util.Trace
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public meta section

namespace Lean4Lean

namespace Meta
open Lean Meta Elab Term

def expandProj (structName : Name) (idx : Nat) (e : Expr) : MetaM Expr := do
  let failed {α} : Unit → MetaM α := fun _ => do
    throwError "invalid projection{indentExpr (mkProj structName idx e)}"
  let ival ← getConstInfoInduct structName
  let [ctor] := ival.ctors | failed ()
  let ctorInfo ← getConstInfoCtor ctor
  unless idx < ctorInfo.numFields do failed ()
  let args : Array Term ← (Array.range ctorInfo.numFields).mapM fun _ => do
    `($(mkIdent (← mkFreshId)):ident)
  let args' ← args.mapM fun x => `(Lean.Parser.Term.funBinder| $x)
  let casesOn := mkCIdent (mkCasesOnName structName)
  TermElabM.run' do
    let stx ← `($casesOn:ident $(← e.toSyntax) fun $args'* => $(args[idx]!))
    elabTerm stx (← inferType (.proj structName idx e))

partial def expandExpr (e : Expr) : MetaM Expr :=
  Meta.transform e
    (pre := fun
      | .mdata _ e => return .visit e
      | .proj s i e => return .continue (← expandProj s i e)
      | e@(.mvar _) => return .continue (← instantiateMVars e)
      | _ => return .continue)

variable (ls : List Name) (fvarToIdx : FVarIdMap Nat) in
partial def ofExpr : Expr → (k :_:= 0) → MetaM VExpr
  | .bvar i, _ => return .bvar i
  | .sort u, _ => return .sort (← VLevel.ofLevel ls u)
  | .const c us, _ => return .const c (← liftM <| us.mapM (VLevel.ofLevel ls))
  | .app fn arg, k => return .app (← ofExpr fn k) (← ofExpr arg k)
  | .lam _ ty body _, k => return .lam (← ofExpr ty k) (← ofExpr body (k+1))
  | .forallE _ ty body _, k => return .forallE (← ofExpr ty k) (← ofExpr body (k+1))
  | .mdata _ e, k => ofExpr e k
  | .lit l, k => ofExpr l.toConstructor k
  | .letE _ _ value body _, k => return (← ofExpr body (k+1)).inst (← ofExpr value k)
  | e@(.proj ..), _ => throwError "invalid expression {e}"
  | e@(.mvar ..), _ => throwError "expression contains metavariables {e}"
  | .fvar e, k => do
    if let some i := fvarToIdx.get? e then return .bvar (i+k)
    let lctx ← getLCtx
    let some e := (do (← lctx.find? e).value?) | throwError "undeclared free var {Expr.fvar e}"
    ofExpr e

deriving instance ToExpr for VLevel
deriving instance ToExpr for VExpr
deriving instance ToExpr for VConstant
deriving instance ToExpr for VDefEq

def toVExprWrapper (bis : Option (TSyntaxArray ``Parser.Term.funBinder))
    (x : FVarIdMap Nat → TermElabM α) : TermElabM α := do
  withLevelNames [] <|
  elabFunBinders (bis.getD #[]) none fun xs _ =>
  withAutoBoundImplicit <|
  x <|
  xs.foldr (fun fvar (n, m) => (n+1, m.insert fvar.fvarId! n)) (0, ({}:FVarIdMap Nat)) |>.2

def elabForVExpr (e : Expr) : TermElabM Expr := do
  let e ← levelMVarToParam e
  if ← logUnassignedUsingErrorInfos (← getMVars e) then throwAbortCommand
  expandExpr e

def toVExprCore (bis : Option (TSyntaxArray ``Parser.Term.funBinder))
    (e : Term) : TermElabM (Nat × VExpr) := do
  toVExprWrapper bis fun map => do
    let e ← elabForVExpr (← elabTerm e none)
    let ls := (← getLevelNames).reverse
    return (ls.length, ← ofExpr ls map e)

syntax "vexpr(" atomic(Parser.Term.funBinder* " ⊢ ")? term ")" : term

elab_rules : term
  | `(vexpr($[$bis* ⊢]? $e:term)) => return toExpr (← toVExprCore bis e).2

syntax "vconst(" atomic(Parser.Term.funBinder* " ⊢ ")? term ")" : term

elab_rules : term
  | `(vconst($[$bis* ⊢]? $e:term)) => do
    let (n, ve) ← toVExprCore bis e
    return toExpr (⟨n, ve⟩ : VConstant)

syntax "vdefeq(" atomic(Parser.Term.funBinder* " ⊢ ")?
  atomic(Parser.Term.funBinder* " => ")? term " ≡ " term ")" : term

elab_rules : term
  | `(vdefeq($[$bis* ⊢]? $[$args* =>]? $e₁:term ≡ $e₂:term)) => do
    toVExprWrapper bis fun map => do
      let (e₁, e₂) ← match args with
        | some args => pure (← `(fun $args* => $e₁), ← `(fun $args* => $e₂))
        | none => pure (e₁, e₂)
      let e₁ ← elabTerm e₁ none
      let ty ← inferType e₁
      let e₂ ← elabTerm e₂ ty
      let e₁ ← elabForVExpr e₁
      let e₂ ← elabForVExpr e₂
      let ty ← elabForVExpr ty
      let ls := (← getLevelNames).reverse
      return toExpr {
        uvars := ls.length
        lhs := ← ofExpr ls map e₁
        rhs := ← ofExpr ls map e₂
        type := ← ofExpr ls map ty
      : VDefEq }
