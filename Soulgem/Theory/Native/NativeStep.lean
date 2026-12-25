module

public import Soulgem.Theory.Typing.QuotType

/-! The steps of a kernel on literals: the operations on numbers, strings and byte arrays. -/

@[expose] public section

namespace Soulgem

open Metalean

def litType : Literal → Tree
  | .nat _ => .const `Nat []
  | .str _ => .const `String []
  | .bytes _ => .const `ByteArray []

def natOps : List (Name × (Nat → Nat → Nat)) :=
  [(`Nat.add, (· + ·)), (`Nat.sub, (· - ·)), (`Nat.mul, (· * ·)), (`Nat.pow, (· ^ ·)),
   (`Nat.gcd, Nat.gcd), (`Nat.mod, (· % ·)), (`Nat.div, (· / ·)), (`Nat.land, Nat.land),
   (`Nat.lor, Nat.lor), (`Nat.xor, Nat.xor), (`Nat.shiftLeft, Nat.shiftLeft),
   (`Nat.shiftRight, Nat.shiftRight)]

def natPreds : List (Name × (Nat → Nat → Bool)) := [(`Nat.beq, Nat.beq), (`Nat.ble, Nat.ble)]

def boolTree (b : Bool) : Tree := .const (if b then `Bool.true else `Bool.false) []

def byteData (bs : List UInt8) : Tree :=
  let u8 : Tree := .const `UInt8 []
  .app (.app (.const `Array.mk [.zero]) u8) <| bs.foldr (init := .app (.const `List.nil [.zero]) u8)
    fun b r => .app (.app (.app (.const `List.cons [.zero]) u8)
      (.app (.const `UInt8.ofNat []) (.lit (.nat b.toNat)))) r

inductive NativeStep : Tree → Tree → Prop
  | op {c f} (h : (c, f) ∈ natOps) (m n : Nat) :
      NativeStep (.app (.app (.const c []) (.lit (.nat m))) (.lit (.nat n))) (.lit (.nat (f m n)))
  | pred {c f} (h : (c, f) ∈ natPreds) (m n : Nat) :
      NativeStep (.app (.app (.const c []) (.lit (.nat m))) (.lit (.nat n))) (boolTree (f m n))
  | size (bs) : NativeStep (.app (.const `ByteArray.size []) (.lit (.bytes bs)))
      (.lit (.nat bs.length))
  | get (bs) (i : Nat) :
      NativeStep (.app (.app (.const `ByteArray.getAsNat! []) (.lit (.bytes bs))) (.lit (.nat i)))
        (.lit (.nat (bs.getD i 0).toNat))
  | strBytes (s) : NativeStep (.proj `String 0 (.lit (.str s)))
      (.lit (.bytes s.toUTF8.toList))
  | bytesData (bs) : NativeStep (.proj `ByteArray 0 (.lit (.bytes bs))) (byteData bs)

end Soulgem
