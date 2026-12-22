module

public import Lean.Environment
import all Init.Data.Hashable
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Data.PersistentHashMap
import all Lean.Data.SMap
import all Lean.Environment
import all Lean.Expr
import all Lean.Util.PtrSet
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

namespace Lean
namespace Expr

def prop : Expr := .sort .zero

def arrow (d b : Expr) : Expr := .forallE `a d b .default

def lam0 (ty e : Expr) : Expr := .lam `_ ty e default

namespace ReplaceImpl

unsafe abbrev ReplaceT := StateT (PtrMap Expr Expr)

@[inline]
unsafe def cacheT [Monad m] (key : Expr) (result : Expr) : ReplaceT m Expr := do
  modify (·.insert key result)
  pure result

@[specialize]
unsafe def replaceUnsafeT [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : ReplaceT m Expr := do
  let rec @[specialize] visit (e : Expr) := do
    if let some result := (← get).find? e then
      return result
    match ← f? e with
    | some eNew => cacheT e eNew
    | none      => match e with
      | Expr.forallE _ d b _   => cacheT e <| e.updateForallE! (← visit d) (← visit b)
      | Expr.lam _ d b _       => cacheT e <| e.updateLambdaE! (← visit d) (← visit b)
      | Expr.mdata _ b         => cacheT e <| e.updateMData! (← visit b)
      | Expr.letE _ t v b nd   => cacheT e <| e.updateLet! (← visit t) (← visit v) (← visit b) nd
      | Expr.app f a           => cacheT e <| e.updateApp! (← visit f) (← visit a)
      | Expr.proj _ _ b        => cacheT e <| e.updateProj! (← visit b)
      | e                      => pure e
  visit e

@[inline]
unsafe def replaceUnsafe' [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr :=
  (replaceUnsafeT f? e).run' mkPtrMap

end ReplaceImpl

/- TODO: use withPtrAddr, withPtrEq to avoid unsafe tricks above.
   We also need an invariant at `State` and proofs for the `uget` operations. -/

@[specialize]
def replaceNoCacheT [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr := do
  match ← f? e with
  | some eNew => pure eNew
  | none => match e with
    | .forallE _ d b _ =>
      return e.updateForallE! (← replaceNoCacheT f? d) (← replaceNoCacheT f? b)
    | .lam _ d b _ =>
      return e.updateLambdaE! (← replaceNoCacheT f? d) (← replaceNoCacheT f? b)
    | .mdata _ b =>
      return e.updateMData! (← replaceNoCacheT f? b)
    | .letE _ t v b nd =>
      return e.updateLet!
        (← replaceNoCacheT f? t) (← replaceNoCacheT f? v) (← replaceNoCacheT f? b) nd
    | .app f a =>
      return e.updateApp! (← replaceNoCacheT f? f) (← replaceNoCacheT f? a)
    | .proj _ _ b =>
      return e.updateProj! (← replaceNoCacheT f? b)
    | e => return e

@[implemented_by ReplaceImpl.replaceUnsafe']
partial def replaceM [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr :=
  e.replaceNoCacheT f?

def natZero : Expr := .const ``Nat.zero []
def natSucc : Expr := .const ``Nat.succ []

def isConstructorApp?' (env : Kernel.Environment) (e : Expr) : Option Name := do
  let .const fn _ := e.getAppFn | none
  let .ctorInfo _ ← env.find? fn | none
  return fn

def natLitToConstructor : Nat → Expr
  | 0 => natZero
  | n+1 => .app natSucc (.lit (.natVal n))

def strLitToConstructor (s : String) : Expr :=
  let char := .const ``Char []
  let listNil := .app (.const ``List.nil [.zero]) char
  let listCons := .app (.const ``List.cons [.zero]) char
  let stringMk := .const ``String.ofList []
  let charOfNat := .const ``Char.ofNat []
  .app stringMk <| s.toList.foldr (init := listNil) fun c e => -- TODO: use String.foldr
    .app (.app listCons <| .app charOfNat (.lit (.natVal c.toNat))) e

def byteArrayLitToConstructor (bs : ByteArray) : Expr :=
  let u8 := .const ``UInt8 []
  let l := bs.toList.foldr (init := .app (.const ``List.nil [.zero]) u8) fun b l =>
    .app (.app (.app (.const ``List.cons [.zero]) u8) (.app (.const ``UInt8.ofNat []) (.lit (.natVal b.toNat)))) l
  .app (.const ``ByteArray.mk []) (.app (.app (.const ``Array.mk [.zero]) u8) l)

end Expr

namespace Literal

def toConstructor : Literal → Expr
  | .natVal n => .natLitToConstructor n
  | .strVal s => .strLitToConstructor s
  | .byteArrayVal bs => .byteArrayLitToConstructor bs

/-- Return the type of a literal value. -/
def typeName : Literal → Name
  | .natVal _ => ``Nat
  | .strVal _ => ``String
  | .byteArrayVal _ => ``ByteArray

end Literal
