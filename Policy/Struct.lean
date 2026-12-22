module

public import Policy.Lean436
public import Lean.Data.NameMap
public import Std.Data.HashMap
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Prelude
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # P's structural functions -/

namespace Soulgem.Policy

open Lean

/-! ## Structural equality on R's parse -/

def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a.name == b.name
  | _, _ => false

def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

theorem levelEq_refl : ∀ l, levelEq l l = true
  | .zero => rfl
  | .succ a => by simp [levelEq, levelEq_refl a]
  | .max a b => by simp [levelEq, levelEq_refl a, levelEq_refl b]
  | .imax a b => by simp [levelEq, levelEq_refl a, levelEq_refl b]
  | .param _ => by simp [levelEq]
  | .mvar _ => by simp [levelEq]

theorem levelsEq_refl : ∀ ls, levelsEq ls ls = true
  | [] => rfl
  | l :: ls => by simp [levelsEq, levelEq_refl l, levelsEq_refl ls]

def exprEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a.name == b.name
  | .mvar a, .mvar b => a.name == b.name
  | .sort u, .sort v => levelEq u v
  | .const n us, .const m vs => n == m && levelsEq us vs
  | .app f a, .app g b => exprEq f g && exprEq a b
  | .lam _ t b _, .lam _ s c _ => exprEq t s && exprEq b c
  | .forallE _ t b _, .forallE _ s c _ => exprEq t s && exprEq b c
  | .letE _ t v b nd, .letE _ s w c nd' => nd == nd' && exprEq t s && exprEq v w && exprEq b c
  | .lit (.natVal n), .lit (.natVal m) => n == m
  | .lit (.strVal x), .lit (.strVal y) => x == y
  | .lit (.byteArrayVal x), .lit (.byteArrayVal y) => x == y
  | .mdata _ e, .mdata _ e' => exprEq e e'
  | .proj s i e, .proj s' j e' => s == s' && i == j && exprEq e e'
  | _, _ => false

theorem exprEq_refl : ∀ e, exprEq e e = true
  | .bvar _ | .fvar _ | .mvar _ => by simp [exprEq]
  | .sort u => by simp [exprEq, levelEq_refl]
  | .const _ us => by simp [exprEq, levelsEq_refl]
  | .app f a => by simp [exprEq, exprEq_refl f, exprEq_refl a]
  | .lam _ t b _ => by simp [exprEq, exprEq_refl t, exprEq_refl b]
  | .forallE _ t b _ => by simp [exprEq, exprEq_refl t, exprEq_refl b]
  | .letE _ t v b _ => by simp [exprEq, exprEq_refl t, exprEq_refl v, exprEq_refl b]
  | .lit (.natVal _) | .lit (.strVal _) | .lit (.byteArrayVal _) => by simp [exprEq]
  | .mdata _ e => by simp [exprEq, exprEq_refl e]
  | .proj _ _ e => by simp [exprEq, exprEq_refl e]

def exprEqF : (a b : Expr) → {r : Bool // r = exprEq a b}
  | .app f a, .app g b =>
      ⟨withPtrEq f g (fun _ => (exprEqF f g).1) (fun h => by subst h; rw [(exprEqF f f).2, exprEq_refl]) &&
        withPtrEq a b (fun _ => (exprEqF a b).1) (fun h => by subst h; rw [(exprEqF a a).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF f g).2, (exprEqF a b).2]⟩
  | .lam _ t b _, .lam _ s c _ =>
      ⟨withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF b c).2]⟩
  | .forallE _ t b _, .forallE _ s c _ =>
      ⟨withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF b c).2]⟩
  | .letE _ t v b nd, .letE _ s w c nd' =>
      ⟨nd == nd' &&
        withPtrEq t s (fun _ => (exprEqF t s).1) (fun h => by subst h; rw [(exprEqF t t).2, exprEq_refl]) &&
        withPtrEq v w (fun _ => (exprEqF v w).1) (fun h => by subst h; rw [(exprEqF v v).2, exprEq_refl]) &&
        withPtrEq b c (fun _ => (exprEqF b c).1) (fun h => by subst h; rw [(exprEqF b b).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF t s).2, (exprEqF v w).2, (exprEqF b c).2]⟩
  | .mdata _ e, .mdata _ e' =>
      ⟨withPtrEq e e' (fun _ => (exprEqF e e').1) (fun h => by subst h; rw [(exprEqF e e).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF e e').2]⟩
  | .proj s i e, .proj s' j e' =>
      ⟨s == s' && i == j &&
        withPtrEq e e' (fun _ => (exprEqF e e').1) (fun h => by subst h; rw [(exprEqF e e).2, exprEq_refl]),
       by simp only [withPtrEq, exprEq, (exprEqF e e').2]⟩
  | a, b => ⟨exprEq a b, rfl⟩

/-- `exprEq a b`, with the pointer shortcut at the root too: what P's comparisons call. -/
def exprEqP (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => (exprEqF a b).1) (fun h => by subst h; rw [(exprEqF a a).2, exprEq_refl])

theorem exprEqP_eq (a b : Expr) : exprEqP a b = exprEq a b := by
  simp only [exprEqP, withPtrEq, (exprEqF a b).2]

def cvalEq (a b : ConstantVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && exprEqP a.type b.type

def rulesEq : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | r :: rs, q :: qs => r.ctor == q.ctor && r.nfields == q.nfields && exprEqP r.rhs q.rhs && rulesEq rs qs
  | _, _ => false

def ciEq : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => cvalEq a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.hints == b.hints &&
        a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && exprEqP a.value b.value && a.isUnsafe == b.isUnsafe &&
        a.all == b.all
  | .quotInfo a, .quotInfo b => cvalEq a.toConstantVal b.toConstantVal && a.kind == b.kind
  | .inductInfo a, .inductInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
        a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx &&
        a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
      cvalEq a.toConstantVal b.toConstantVal && a.all == b.all && a.numParams == b.numParams &&
        a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
        rulesEq a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

/-! ## Used constants, structurally -/

def skelEqS : Expr → Expr → Bool
  | .const n _, .const m _ => n == m
  | .app f a, .app g b => skelEqS f g && skelEqS a b
  | .lam _ t b _, .lam _ s c _ => skelEqS t s && skelEqS b c
  | .forallE _ t b _, .forallE _ s c _ => skelEqS t s && skelEqS b c
  | .letE _ t v b _, .letE _ s w c _ => skelEqS t s && skelEqS v w && skelEqS b c
  | .mdata _ e, .mdata _ e' => skelEqS e e'
  | .proj s _ e, .proj s' _ e' => s == s' && skelEqS e e'
  | .bvar _, .bvar _ | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ | .lit _, .lit _ => true
  | _, _ => false

theorem skelEqS_refl : ∀ e, skelEqS e e = true
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => rfl
  | .const n _ => by simp [skelEqS]
  | .app f a => by simp [skelEqS, skelEqS_refl f, skelEqS_refl a]
  | .lam _ t b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl b]
  | .forallE _ t b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl b]
  | .letE _ t v b _ => by simp [skelEqS, skelEqS_refl t, skelEqS_refl v, skelEqS_refl b]
  | .mdata _ e => by simp [skelEqS, skelEqS_refl e]
  | .proj s _ e => by simp [skelEqS, skelEqS_refl e]

def skelEqF : (a b : Expr) → {r : Bool // r = skelEqS a b}
  | .app f a, .app g b =>
      ⟨withPtrEq f g (fun _ => (skelEqF f g).1) (fun h => by subst h; rw [(skelEqF f f).2, skelEqS_refl]) &&
        withPtrEq a b (fun _ => (skelEqF a b).1) (fun h => by subst h; rw [(skelEqF a a).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF f g).2, (skelEqF a b).2]⟩
  | .lam _ t b _, .lam _ s c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF b c).2]⟩
  | .forallE _ t b _, .forallE _ s c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF b c).2]⟩
  | .letE _ t v b _, .letE _ s w c _ =>
      ⟨withPtrEq t s (fun _ => (skelEqF t s).1) (fun h => by subst h; rw [(skelEqF t t).2, skelEqS_refl]) &&
        withPtrEq v w (fun _ => (skelEqF v w).1) (fun h => by subst h; rw [(skelEqF v v).2, skelEqS_refl]) &&
        withPtrEq b c (fun _ => (skelEqF b c).1) (fun h => by subst h; rw [(skelEqF b b).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF t s).2, (skelEqF v w).2, (skelEqF b c).2]⟩
  | .mdata _ e, .mdata _ e' =>
      ⟨withPtrEq e e' (fun _ => (skelEqF e e').1) (fun h => by subst h; rw [(skelEqF e e).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF e e').2]⟩
  | .proj s _ e, .proj s' _ e' =>
      ⟨s == s' &&
        withPtrEq e e' (fun _ => (skelEqF e e').1) (fun h => by subst h; rw [(skelEqF e e).2, skelEqS_refl]),
       by simp only [withPtrEq, skelEqS, (skelEqF e e').2]⟩
  | a, b => ⟨skelEqS a b, rfl⟩

/-- `skelEqS a b`, with the pointer shortcut at the root too. -/
def skelEq (a b : Expr) : Bool :=
  withPtrEq a b (fun _ => (skelEqF a b).1) (fun h => by subst h; rw [(skelEqF a a).2, skelEqS_refl])

abbrev Visited := Std.HashMap UInt64 (List Expr)

def Visited.has (v : Visited) (e : Expr) : Bool := (v.getD e.hash []).any (skelEq e ·)

def Visited.add (v : Visited) (e : Expr) : Visited := v.insert e.hash (e :: v.getD e.hash [])

def constNamesV : Expr → NameSet → Visited → NameSet × Visited
  | .const n _, acc, v => (acc.insert n, v)
  | e@(.app f a), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV f acc (v.add e); constNamesV a acc v
  | e@(.lam _ t b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e); constNamesV b acc v
  | e@(.forallE _ t b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e); constNamesV b acc v
  | e@(.letE _ t x b _), acc, v =>
      if v.has e then (acc, v) else
        let (acc, v) := constNamesV t acc (v.add e)
        let (acc, v) := constNamesV x acc v
        constNamesV b acc v
  | e@(.mdata _ b), acc, v => if v.has e then (acc, v) else constNamesV b acc (v.add e)
  | e@(.proj s _ b), acc, v => if v.has e then (acc, v) else constNamesV b (acc.insert s) (v.add e)
  | _, acc, v => (acc, v)

def constNames (e : Expr) (acc : NameSet) : NameSet := (constNamesV e acc {}).1

def usedConsts (c : ConstantInfo) : NameSet :=
  let ty := constNames c.type {}
  match c with
  | .defnInfo v => constNames v.value ty
  | .thmInfo v => constNames v.value ty
  | .opaqueInfo v => constNames v.value ty
  | .inductInfo v => v.ctors.foldl (·.insert ·) ty
  | .ctorInfo v => ty.insert v.name
  | .recInfo v => v.all.foldl (·.insert ·) ty
  | _ => ty

end Soulgem.Policy
