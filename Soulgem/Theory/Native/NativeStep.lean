module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts

/-! The operations of a kernel on numbers, and the types of literals. -/

@[expose] public section

namespace Soulgem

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

end Soulgem
