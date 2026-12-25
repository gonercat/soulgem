module

public import Soulgem.Theory.Native.Rows
public import Soulgem.Theory.Native.NameCerts

/-! The facts that a program checks once for a file, and the check of a whole file as a list of them. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

def Tree.headArgs : Tree → Tree × List Tree
  | app f a => (f.headArgs.1, f.headArgs.2 ++ [a])
  | t => (t, [])

structure Holes where
  gcd : Nat → Tree
  dom : Tree
  bit : Nat → Tree
  fn : BitOp → Tree

structure Holes.Ok (H : Holes) : Prop where
  gcd : ∀ i < 4, (H.gcd i).atoms = ∅ ∧ (H.gcd i).Closed
  dom : H.dom.atoms = ∅ ∧ H.dom.Closed
  bit : ∀ i < 4, (H.bit i).atoms = ∅ ∧ ∀ j, (H.bit i).reads j → j = 0
  fn : ∀ o, (H.fn o).atoms = ∅ ∧ (H.fn o).Closed

def Holes.args (H : Holes) : Fn → List Tree
  | .gcdGo => (List.range 4).map H.gcd
  | .bitGo o => (List.range 4).map fun i => .app (.lam H.dom (H.bit i)) (H.fn o)
  | _ => []

def BitOp.name : BitOp → Name
  | land => `Nat.land
  | lor => `Nat.lor
  | xor => `Nat.xor

def term (H : Holes) (j : Fn) : Tree :=
  let hy := Tree.atom 4 (lt zero (succ y))
  let p := Tree.atom 3 (lt x z)
  let loop (c : Name) : Tree := (Tree.const c []).apps [succ y, hy, z, x, p]
  let fix (as : List Tree) : Tree :=
    (Tree.const `WellFounded.Nat.fix.go [.succ .zero, .succ .zero]).apps (as ++
      [z, (Tree.const `PSigma.mk [.succ .zero, .succ .zero]).apps [nat, .lam nat nat, x, y], p])
  match j with
  | .pred => .app (.const `Nat.pred []) x
  | .add => op₂ `Nat.add x y
  | .sub => op₂ `Nat.sub x y
  | .mul => op₂ `Nat.mul x y
  | .pow => op₂ `Nat.pow x y
  | .divGo => loop `Nat.div.go
  | .div => op₂ `Nat.div x y
  | .modGo => loop `Nat.modCore.go
  | .modCore => op₂ `Nat.modCore x y
  | .mod => op₂ `Nat.mod x y
  | .gcdGo | .bitGo _ => fix (H.args j)
  | .gcd => op₂ `Nat.gcd x y
  | .bit o => op₂ o.name x y
  | .shl => op₂ `Nat.shiftLeft x y
  | .shr => op₂ `Nat.shiftRight x y

namespace Tree

abbrev bytesOf : Tree := mkBytes (.atom 0 (listOf u8))
abbrev size (b : Tree) : Tree := .app (.const `ByteArray.size []) b
abbrev get (b i : Tree) : Tree := op₂ `ByteArray.getAsNat! b i
abbrev byteOf (t : Tree) : Tree := .app (.const `UInt8.ofNat []) t
abbrev charOf (t : Tree) : Tree := .app (.const `Char.ofNat []) t
abbrev charBytes (c : Tree) : Tree := .app (.const `String.utf8EncodeChar []) c

abbrev str : Tree := .const `String []
abbrev valid (b : Tree) : Tree := .app (.const `ByteArray.IsValidUTF8 []) b
abbrev eqBytes (a b : Tree) : Tree := app₃ (.const `Eq [.succ .zero]) bytes a b
abbrev utf8 (l : Tree) : Tree := .app (.const `List.utf8Encode []) l
abbrev flat8 (l : Tree) : Tree :=
  app₂ (app₂ (.const `List.flatMap [.zero, .zero]) char u8) (.const `String.utf8EncodeChar []) l
abbrev append8 (a b : Tree) : Tree := app₃ (.const `List.append [.zero]) u8 a b
abbrev concat8 (a b : Tree) : Tree := app₃ (.const `List.concat [.zero]) u8 a b
abbrev loop8 (l b : Tree) : Tree := op₂ `List.toByteArray.loop l b

end Tree

structure CharRow where
  eqs : List Cmp
  bytes : List RT

def charRows : List CharRow :=
  let x : RT := .var 0
  let op (j : Fn) (a b : RT) : RT := .call j a b .zero 9 9
  let le (a b : RT) (v : Bool) : Cmp := ⟨.ble, a, b, v.toNat⟩
  let part (d m k : Nat) : RT := op .add (op .mod (if d = 1 then x else op .div x (.num d)) (.num m)) (.num k)
  let low := [le (.succ x) (.num 55296) true]
  let high := [le (.succ x) (.num 55296) false, le (.succ (.num 57343)) x true,
    le (.succ x) (.num 1114112) true]
  let t1 := le x (.num 127)
  let t2 := le x (.num 2047)
  let t3 := le x (.num 65535)
  let three := [part 4096 16 224, part 64 64 128, part 1 64 128];
  ([⟨low ++ ([t1 true]), [x]⟩,
   ⟨low ++ ([t1 false, t2 true]), [part 64 32 192, part 1 64 128]⟩,
   ⟨low ++ ([t1 false, t2 false, t3 true]), three⟩,
   ⟨high ++ ([t1 false, t2 false, t3 true]), three⟩,
   ⟨high ++ ([t1 false, t2 false, t3 false]),
     [part 262144 8 240, part 4096 64 128, part 64 64 128, part 1 64 128]⟩])

def numTree (H : Holes) (t : RT) : Tree := t.tree (term H) fun _ => .sort .zero

def CharRow.equs (H : Holes) (r : CharRow) : RowEqs := r.eqs.map fun e =>
  (op₂ e.op.name (numTree H e.a) (numTree H e.b), e.out)

def consBytes (a : Tree) : Tree := mkBytes (cons u8 a (.atom 1 (listOf u8)))

inductive DutyClaim
  | eq (a b : Tree)
  | row (es : RowEqs) (a b : Tree)
  | ty (a A : Tree)
  | uses (cs : List Name)

structure Duty where
  of : List Name
  vars : List Tree := []
  claim : DutyClaim

def Table.homes (Φ : Table) (cs : List Name) : Set Name := {h | ∃ c ∈ cs, Φ.home c = h}

def Duty.Holds {Φ : Table} (B : Blocks Φ) (d : Duty) : Prop :=
  let S := Φ.homes d.of
  match d.claim with
  | .eq a b => Cv B S d.vars a b
  | .row es a b => ∀ S', (∀ w : World B, w.Declares S' → w.Declares S) → At B S' d.vars es a b
  | .ty a A => NTy B S d.vars a A
  | .uses cs => ∀ w : World B, w.Declares S → w.Declares (Φ.homes cs)

def Fn.start : Fn → Name
  | pred => `Nat.pred
  | add => `Nat.add
  | sub => `Nat.sub
  | mul => `Nat.mul
  | pow => `Nat.pow
  | divGo => `Nat.div.go
  | div => `Nat.div
  | modGo => `Nat.modCore.go
  | modCore => `Nat.modCore
  | mod => `Nat.mod
  | gcdGo => `Nat.gcd._unary
  | gcd => `Nat.gcd
  | bitGo o | bit o => o.name
  | shl => `Nat.shiftLeft
  | shr => `Nat.shiftRight

def fnList : List Fn :=
  [.pred, .add, .sub, .mul, .pow, .divGo, .div, .modGo, .modCore, .mod, .gcdGo, .gcd,
   .bitGo .land, .bit .land, .bitGo .lor, .bit .lor, .bitGo .xor, .bit .xor, .shl, .shr]

def NRow.needs (r : NRow) : List Name :=
  r.terms.flatMap (fun t => t.fns.map Fn.start) ++ (if r.hs = [] then [] else [`Nat.le.refl]) ++
    r.eqs.map fun e => e.op.name

def Fn.needs (j : Fn) : List Name :=
  [`Nat.zero, `Nat.succ] ++ j.rows.flatMap NRow.needs ++
    match j with | bitGo _ => [`Nat.bitwise._unary] | _ => []

def rowDuties (H : Holes) (j : Fn) : List Duty :=
  ⟨[j.start], [], .uses j.needs⟩ :: j.rows.map fun r =>
    ⟨[j.start], r.types (term H), .row (r.equs (term H)) (r.tree (term H) r.lhs) (r.tree (term H) r.rhs)⟩

def testDuties (le : Bool) : List Duty :=
  let c := if le then `Nat.ble else `Nat.beq;
  [⟨[c], [], .uses ([`Nat.zero, `Nat.succ])⟩,
   ⟨[c], [], .eq (op₂ c zero zero) (bl true)⟩,
   ⟨[c], [nat], .eq (op₂ c zero (succ x)) (bl le)⟩,
   ⟨[c], [nat], .eq (op₂ c (succ x) zero) (bl false)⟩,
   ⟨[c], [nat, nat], .eq (op₂ c (succ x) (succ y)) (op₂ c x y)⟩]

def baseDuties : List Duty :=
  [⟨[`Nat.zero], [], .uses ([`Nat])⟩, ⟨[`Nat.zero], [], .ty zero nat⟩,
   ⟨[`Nat.succ], [], .uses ([`Nat])⟩, ⟨[`Nat.succ], [], .ty (.const `Nat.succ []) (.pi nat nat)⟩,
   ⟨[`Bool.true], [], .ty (.const `Bool.true []) (.const `Bool [])⟩,
   ⟨[`Nat.le.refl], [nat], .ty (.app (.const `Nat.le.refl []) x) (op₂ `Nat.le x x)⟩,
   ⟨[`Nat.le.refl], [nat, nat, op₂ `Nat.le x y],
     .ty (app₃ (.const `Nat.le.step []) x y (.atom 2 (op₂ `Nat.le x y))) (op₂ `Nat.le x (succ y))⟩]

def listDuties (S : List Name) (A : Tree) : List Duty :=
  [⟨S, [], .ty (nil A) (listOf A)⟩,
   ⟨S, [A, listOf A], .ty (cons A (.atom 0 A) (.atom 1 (listOf A))) (listOf A)⟩]

def byteDuties : List Duty :=
  let S := [`ByteArray.mk]
  listDuties S u8 ++
  [⟨S, [listOf u8], .ty bytesOf bytes⟩,
   ⟨S, [listOf u8], .eq (.proj `ByteArray 0 bytesOf) (dataOf (.atom 0 (listOf u8)))⟩,
   ⟨[`UInt8.ofNat], [], .uses ([`Nat.zero, `Nat.succ])⟩, ⟨[`UInt8.ofNat], [nat], .ty (byteOf x) u8⟩]

def sizeDuties : List Duty :=
  let S := [`ByteArray.size];
  [⟨S, [], .uses ([`Nat.zero, `Nat.succ])⟩, ⟨S, [], .eq (size (mkBytes (nil u8))) zero⟩,
   ⟨S, [u8, listOf u8], .eq (size (consBytes (.atom 0 u8)))
      (succ (size (mkBytes (.atom 1 (listOf u8)))))⟩]

def getDuties : List Duty :=
  let S := [`ByteArray.getAsNat!]
  let S' := [`ByteArray.getAsNat!, `UInt8.ofNat];
  [⟨S, [], .uses ([`Nat.zero, `Nat.succ])⟩, ⟨S, [nat], .eq (get (mkBytes (nil u8)) x) zero⟩,
   ⟨S', [], .uses ([`Nat.mod, `Nat.pow])⟩,
   ⟨S', [nat, listOf u8], .eq (get (consBytes (byteOf x)) zero)
      (op₂ `Nat.mod x (op₂ `Nat.pow (num 2) (num 8)))⟩,
   ⟨S', [u8, listOf u8, nat], .eq (get (consBytes (.atom 0 u8)) (succ z))
      (get (mkBytes (.atom 1 (listOf u8))) z)⟩]

def strNames : List Name := [`String.ofByteArray, `ByteArray.IsValidUTF8.intro]

def arrayDuties (once : Bool) : List Duty :=
  let l := .atom 0 (listOf char)
  let a := .atom 2 (listOf u8)
  let b := .atom 0 u8
  if once then [⟨strNames, [listOf char], .eq (utf8 l) (mkBytes (flat8 l))⟩]
  else
    [⟨strNames, [listOf char], .eq (utf8 l) (loop8 (flat8 l) (mkBytes (nil u8)))⟩,
     ⟨strNames, [bytes], .eq (loop8 (nil u8) (.atom 0 bytes)) (.atom 0 bytes)⟩,
     ⟨strNames, [u8, listOf u8, listOf u8],
      .eq (loop8 (cons u8 b (.atom 1 (listOf u8))) (mkBytes a))
        (loop8 (.atom 1 (listOf u8)) (mkBytes (concat8 a b)))⟩,
     ⟨strNames, [u8], .eq (concat8 (nil u8) b) (cons u8 b (nil u8))⟩,
     ⟨strNames, [u8, listOf u8, u8], .eq (concat8 (cons u8 b (.atom 1 (listOf u8))) (.atom 2 u8))
        (cons u8 b (concat8 (.atom 1 (listOf u8)) (.atom 2 u8)))⟩]

def strDuties : List Duty :=
  let l := .atom 1 (listOf u8)
  let b := .atom 0 bytes
  let cs := .atom 1 (listOf char)
  listDuties strNames char ++
  [⟨strNames, [], .eq (flat8 (nil char)) (nil u8)⟩,
   ⟨strNames, [char, listOf char], .eq (flat8 (cons char (.atom 0 char) cs))
      (append8 (charBytes (.atom 0 char)) (flat8 cs))⟩,
   ⟨strNames, [listOf u8], .eq (append8 (nil u8) (.atom 0 (listOf u8))) (.atom 0 (listOf u8))⟩,
   ⟨strNames, [u8, listOf u8, listOf u8],
      .eq (append8 (cons u8 (.atom 0 u8) l) (.atom 2 (listOf u8)))
        (cons u8 (.atom 0 u8) (append8 l (.atom 2 (listOf u8))))⟩,
   ⟨strNames, [bytes], .ty (app₂ (.const `Eq.refl [.succ .zero]) bytes b) (eqBytes b b)⟩,
   ⟨strNames, [bytes, listOf char, eqBytes b (utf8 cs)],
      .ty (app₃ (.const `ByteArray.IsValidUTF8.intro []) b cs (.atom 2 (eqBytes b (utf8 cs)))) (valid b)⟩,
   ⟨strNames, [bytes, valid b], .ty (op₂ `String.ofByteArray b (.atom 1 (valid b))) str⟩,
   ⟨strNames, [bytes, valid b], .eq (.proj `String 0 (op₂ `String.ofByteArray b (.atom 1 (valid b)))) b⟩]

def charDuties (H : Holes) : List Duty :=
  let S := [`Char.ofNat, `ByteArray.IsValidUTF8.intro];
  [⟨S, [], .uses ([`Nat.zero, `Nat.succ, `Nat.add, `Nat.div, `Nat.mod, `Nat.ble])⟩,
   ⟨S, [nat], .ty (charOf x) char⟩] ++ charRows.map fun r =>
    ⟨S, [nat, nat, nat], .row (r.equs H) (charBytes (charOf x))
      (list u8 (r.bytes.map fun t => byteOf (numTree H t)))⟩

def duties (H : Holes) (once : Bool) : List Duty :=
  baseDuties ++ fnList.flatMap (rowDuties H) ++ testDuties true ++ testDuties false ++ byteDuties ++
    sizeDuties ++ getDuties ++ arrayDuties once ++ strDuties ++ charDuties H

def Certs {Φ : Table} (B : Blocks Φ) : Prop := ∃ H once, H.Ok ∧ ∀ d ∈ duties H once, d.Holds B

end Soulgem
