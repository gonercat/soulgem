module

public import Soulgem.Spec.Induct
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
import all Init.Util

@[expose] public section

/-! # Fast equality and hashing of terms -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean

deriving instance Hashable for VLevel

@[specialize] def decEqListP {α} [DecidableEq α]
    (pe : (a b : List α) → (k : Unit → Bool) → (h : a = b → k () = true) → Bool)
    (hw : ∀ a b k h, pe a b k h = k ()) : (a b : @& List α) → Decidable (a = b)
  | a, b => withPtrEqDecEq pe hw a b fun _ =>
    match a, b with
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      if h : x = y then
        match decEqListP pe hw xs ys with
        | isTrue h' => isTrue (h ▸ h' ▸ rfl)
        | isFalse h' => isFalse fun e => h' (List.cons.inj e).2
      else isFalse fun e => h (List.cons.inj e).1
    | [], _ :: _ => isFalse nofun
    | _ :: _, [] => isFalse nofun

def decEqV : (a b : @& VExpr) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .app f x, .app g y | .lam f x, .lam g y | .forallE f x, .forallE g y =>
      match decEqV f g, decEqV x y with
      | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
      | isFalse h, _ => isFalse fun e => h (by cases e; rfl)
      | _, isFalse h => isFalse fun e => h (by cases e; rfl)
    | .bvar i, .bvar j => if h : i = j then isTrue (h ▸ rfl) else isFalse fun e => h (VExpr.bvar.inj e)
    | .sort l, .sort l' => if h : l = l' then isTrue (h ▸ rfl) else isFalse fun e => h (VExpr.sort.inj e)
    | .const c ls, .const c' ls' =>
      if h : c = c' then
        match decEqListP withPtrEq (fun _ _ _ _ => rfl) ls ls' with
        | isTrue h' => isTrue (h ▸ h' ▸ rfl)
        | isFalse h' => isFalse fun e => h' (VExpr.const.inj e).2
      else isFalse fun e => h (VExpr.const.inj e).1
    | a, b => inferInstanceAs (Decidable (a = b))

instance (priority := high) : DecidableEq VExpr := decEqV

instance (priority := high) : DecidableEq (List VExpr) := decEqListP withPtrEq (fun _ _ _ _ => rfl)

def hashV : Nat → VExpr → UInt64
  | 0, _ => 11
  | _ + 1, .bvar i => mixHash 3 (hash i)
  | _ + 1, .sort l => mixHash 5 (hash l)
  | _ + 1, .const c ls => mixHash (hash c) (hash ls)
  | n + 1, .app f a => mixHash 13 (mixHash (hashV n f) (hashV n a))
  | n + 1, .lam A b => mixHash 17 (mixHash (hashV n A) (hashV n b))
  | n + 1, .forallE A b => mixHash 19 (mixHash (hashV n A) (hashV n b))

instance (priority := high) : Hashable VExpr := ⟨hashV 8⟩

/-! ### Kernel-evaluable key hashes -/

class KHash (κ : Type) where
  kh : κ → Nat

@[noinline] def khMod : Nat := 1099511627689

def mixN (h x : Nat) : Nat := (h * 1000003 + x + 1) % khMod

def nameN : Name → Nat
  | .anonymous => 7
  | .str p s => mixN (mixN (nameN p) 11) (s.toList.foldl (fun h c => mixN h c.toNat) 13)
  | .num p n => mixN (mixN (nameN p) 17) n

def levelN : VLevel → Nat
  | .zero => 1
  | .succ u => mixN 2 (levelN u)
  | .max a b => mixN (mixN 3 (levelN a)) (levelN b)
  | .imax a b => mixN (mixN 4 (levelN a)) (levelN b)
  | .param n => mixN 5 n

/-- The top `n` levels of a term, like `hashV`. -/
def exprN : Nat → VExpr → Nat
  | 0, _ => 11
  | _ + 1, .bvar i => mixN 21 i
  | _ + 1, .sort l => mixN 22 (levelN l)
  | _ + 1, .const c ls => mixN (mixN 23 (nameN c)) (ls.foldl (fun h l => mixN h (levelN l)) 19)
  | n + 1, .app f a => mixN (mixN 24 (exprN n f)) (exprN n a)
  | n + 1, .lam A b => mixN (mixN 25 (exprN n A)) (exprN n b)
  | n + 1, .forallE A b => mixN (mixN 26 (exprN n A)) (exprN n b)

instance : KHash Nat := ⟨fun n => n⟩
instance : KHash Bool := ⟨fun b => if b then 1 else 0⟩
instance : KHash VExpr := ⟨exprN 8⟩
instance : KHash VLevel := ⟨levelN⟩
instance {α} [KHash α] : KHash (List α) := ⟨fun l => l.foldl (fun h x => mixN h (KHash.kh x)) 29⟩
instance {α β} [KHash α] [KHash β] : KHash (α × β) := ⟨fun p => mixN (KHash.kh p.1) (KHash.kh p.2)⟩

end Soulgem.SpecK.NatOps
