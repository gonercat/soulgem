import Soulgem.Spec.Induct
/-!
# Fast equality and hashing of terms

Global instances for the checker's caches. Importing this file changes `DecidableEq VExpr` and
`Hashable VExpr` for every importer (high priority), which is why they live apart.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean

deriving instance Hashable for VLevel

/-- Equality of lists with a pointer test at every cell (core's `withPtrEqDecEq`), so lists that share a tail,
as contexts `A :: Γ` do, compare in constant time from the shared cell on. `@[specialize]` instantiates it per
element type, so no instance closure is built per call (Spec's derived instance allocates one for every level-list
compare, a file that this repository does not hold). Arguments are borrowed: an equality test takes no reference counts. -/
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

/-- Equality of terms with a pointer test at every node (core's `withPtrEqDecEq`), so subterms the
two sides share compare in constant time; the derived instance walks both trees in full.
Logically `withPtrEqDecEq a b k` is `k ()`, so every theorem about `decEqV` is about the tree walk;
the pointer test exists only in compiled code: `withPtrEq` is `noncomputable` and the compiler (4.36) substitutes `withPtrEqUnsafe` only after checking that `VExpr`, `List VLevel` and `List VExpr` hold no types or type formers,
and a run's answer trusts that substitution and the runtime's pointer semantics. Leaves are decided
  here, not by Spec's derived instance; only a constructor mismatch falls through to it. Arguments
  are borrowed. -/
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

/-- Contexts compare cell by cell with a pointer test (T4): equal contexts usually share their cells. -/
instance (priority := high) : DecidableEq (List VExpr) := decEqListP withPtrEq (fun _ _ _ _ => rfl)

/-- A hash of the top `n` levels of a term: a function of the term, so lawful with any lawful
equality, and bounded in cost on terms whose trees are exponential in their sharing. -/
def hashV : Nat → VExpr → UInt64
  | 0, _ => 11
  | _ + 1, .bvar i => mixHash 3 (hash i)
  | _ + 1, .sort l => mixHash 5 (hash l)
  | _ + 1, .const c ls => mixHash (hash c) (hash ls)
  | n + 1, .app f a => mixHash 13 (mixHash (hashV n f) (hashV n a))
  | n + 1, .lam A b => mixHash 17 (mixHash (hashV n A) (hashV n b))
  | n + 1, .forallE A b => mixHash 19 (mixHash (hashV n A) (hashV n b))

instance (priority := high) : Hashable VExpr := ⟨hashV 8⟩

/-! ### Kernel-evaluable key hashes

`mixHash`, `String.hash` and so `Name.hash` have no value in Lean's kernel, so a cache keyed by `hash` is stuck
there and `decide +kernel` of a certifier cannot run (`mixHash 3 4 == 0` is stuck). A cache
key's hash is not in any soundness statement (a wrong one can only miss, `HKey`), so the keys of `HKey.of` use this
class: the same walks over Nat arithmetic modulo a prime below 2^40. The modulus keeps `h * 1000003 + x + 1` below
2^60 for `h` below it and `x` below 2^40, so compiled code stays in unboxed scalars (Lean's small `Nat` is below 2^63):
with the Mersenne prime 2^61 - 1 every mix overflowed into GMP. A larger `x` (a long name's
  character
sum never is; a `.num` component or a bound variable index could be) only costs that one mix a GMP step. -/

class KHash (κ : Type) where
  kh : κ → Nat

/-- 2^40 - 87, prime. `@[noinline]`: inlined, the literal (above 2^32) compiles to `lean_cstr_to_nat("1099511627689")`
at every `mixN` call, a decimal parse through GMP per mix. Kept out of line, it is one boxed
  constant made once at initialization. -/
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
