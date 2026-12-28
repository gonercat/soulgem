module

public import Soulgem.Theory.Native.Rows
public import Soulgem.Theory.Native.NameCerts

/-! The facts that a program checks once for a file, and the check of a whole file as a list of them. -/

@[expose] public section

namespace Soulgem

open Tree

def Tree.headArgs : Tree → Tree × List Tree
  | app f a => (f.headArgs.1, f.headArgs.2 ++ [a])
  | t => (t, [])

/-- Closed terms that the loader takes from the file: the order of numbers `L`, its two proofs `P` and `Q`, and the
loops of division, remainder, greatest common divisor and the bit operations, as functions of numbers and proofs. -/
abbrev Holes := Nat → Tree

def Holes.Ok (H : Holes) : Prop := ∀ i < 9, (H i).atoms = ∅ ∧ (H i).Closed

def BitOp.name : BitOp → Name
  | land => `Nat.land
  | lor => `Nat.lor
  | xor => `Nat.xor

def BitOp.hole : BitOp → Nat
  | land => 6
  | lor => 7
  | xor => 8

/-- The identity on numbers around a term whose head a file gives. -/
def idN (t : Tree) : Tree := .app (.lam nat (.bvar 0)) t

def term (H : Holes) (j : Fn) : Tree :=
  let p := Tree.atom 3 (app₂ (H 0) x z)
  let q := Tree.atom 4 (app₂ (H 0) zero (succ y))
  match j with
  | .pred => op₂ `Nat.sub x (succ zero)
  | .add => op₂ `Nat.add x y
  | .sub => op₂ `Nat.sub x y
  | .mul => op₂ `Nat.mul x y
  | .pow => op₂ `Nat.pow x y
  | .divGo => idN ((H 3).apps [x, y, z, p, q])
  | .div => op₂ `Nat.div x y
  | .modGo => idN ((H 4).apps [x, y, z, p, q])
  | .mod => op₂ `Nat.mod x y
  | .gcdGo => idN ((H 5).apps [x, y, z, p])
  | .bitGo o => idN ((H o.hole).apps [x, y, z, p])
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
abbrev ofList (l : Tree) : Tree := .app (.const `String.ofList []) l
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

def Duty.Holds {Φ : Table} (B : Judge Φ) (d : Duty) : Prop :=
  let S := Φ.homes d.of
  match d.claim with
  | .eq a b => Cv B S d.vars a b
  | .row es a b => ∀ S', (∀ w : World B, w.Declares S' → w.Declares S) → At B S' d.vars es a b
  | .ty a A => NTy B S d.vars a A
  | .uses cs => ∀ w : World B, w.Declares S → w.Declares (Φ.homes cs)

def Fn.start : Fn → Name
  | pred | sub => `Nat.sub
  | add => `Nat.add
  | mul => `Nat.mul
  | pow => `Nat.pow
  | divGo | div => `Nat.div
  | modGo | mod => `Nat.mod
  | gcdGo | gcd => `Nat.gcd
  | bitGo o | bit o => o.name
  | shl => `Nat.shiftLeft
  | shr => `Nat.shiftRight

def fnList : List Fn :=
  [.pred, .add, .sub, .mul, .pow, .divGo, .div, .modGo, .mod, .gcdGo, .gcd,
   .bitGo .land, .bit .land, .bitGo .lor, .bit .lor, .bitGo .xor, .bit .xor, .shl, .shr]

def NRow.needs (r : NRow) : List Name :=
  r.terms.flatMap (fun t => t.fns.map Fn.start) ++ r.eqs.map fun e => e.op.name

def Fn.needs (j : Fn) : List Name := [`Nat.zero, `Nat.succ] ++ j.rows.flatMap NRow.needs

def loopNames : List Name := [`Nat.div, `Nat.mod, `Nat.gcd, `Nat.land, `Nat.lor, `Nat.xor]

def orderDuties (H : Holes) (c : Name) : List Duty :=
  [⟨[c], [nat], .ty (.app (H 1) x) (app₂ (H 0) x (succ x))⟩,
   ⟨[c], [nat, nat, app₂ (H 0) x y], .ty (app₃ (H 2) x y (.atom 2 (app₂ (H 0) x y))) (app₂ (H 0) x (succ y))⟩]

def nameSet (cs : List Name) : List Name := cs.foldr (fun c r => if c ∈ r then r else c :: r) []

theorem mem_nameSet {a : Name} {cs : List Name} : a ∈ nameSet cs ↔ a ∈ cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show a ∈ (if c ∈ nameSet cs then nameSet cs else c :: nameSet cs) ↔ _
    split <;> rename_i h
    · rw [List.mem_cons, ← ih]; exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    · simp [ih]

/-- The names whose duties the values of `c` rest on. -/
def usesOf (c : Name) : List Name :=
  (fnList.filter fun j => j.start = c).flatMap Fn.needs ++
    if c = `Nat.ble ∨ c = `Nat.beq then [`Nat.zero, `Nat.succ] else []

def closure (c : Name) : List Name := go 8 [c]
where
  go : Nat → List Name → List Name
  | 0, cs => cs
  | n + 1, cs => go n (nameSet (cs ++ cs.flatMap usesOf))

def rowDuties (H : Holes) (j : Fn) : List Duty :=
  ⟨[j.start], [], .uses j.needs⟩ :: j.rows.map fun r =>
    ⟨[j.start], r.types (H 0) (term H),
      .row (r.equs (H 0) (term H)) (r.tree (H 0) (term H) r.lhs) (r.tree (H 0) (term H) r.rhs)⟩

def testDuties (le : Bool) : List Duty :=
  let c := if le then `Nat.ble else `Nat.beq;
  [⟨[c], [], .uses ([`Nat.zero, `Nat.succ])⟩,
   ⟨[c], [], .eq (op₂ c zero zero) (bl true)⟩,
   ⟨[c], [nat], .eq (op₂ c zero (succ x)) (bl le)⟩,
   ⟨[c], [nat], .eq (op₂ c (succ x) zero) (bl false)⟩,
   ⟨[c], [nat, nat], .eq (op₂ c (succ x) (succ y)) (op₂ c x y)⟩]

def baseDuties : List Duty :=
  [⟨[`Nat.zero], [], .uses ([`Nat])⟩, ⟨[`Nat.zero], [], .ty zero nat⟩,
   ⟨[`Nat.succ], [], .uses ([`Nat])⟩, ⟨[`Nat.succ], [], .ty (.const `Nat.succ []) (.pi nat nat)⟩]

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

def strNames : List Name := [`String.ofList]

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
  let cs := .atom 1 (listOf char)
  listDuties strNames char ++
  [⟨strNames, [], .eq (flat8 (nil char)) (nil u8)⟩,
   ⟨strNames, [char, listOf char], .eq (flat8 (cons char (.atom 0 char) cs))
      (append8 (charBytes (.atom 0 char)) (flat8 cs))⟩,
   ⟨strNames, [listOf u8], .eq (append8 (nil u8) (.atom 0 (listOf u8))) (.atom 0 (listOf u8))⟩,
   ⟨strNames, [u8, listOf u8, listOf u8],
      .eq (append8 (cons u8 (.atom 0 u8) l) (.atom 2 (listOf u8)))
        (cons u8 (.atom 0 u8) (append8 l (.atom 2 (listOf u8))))⟩,
   ⟨strNames, [listOf char], .ty (ofList (.atom 0 (listOf char))) str⟩,
   ⟨strNames, [listOf char], .eq (.proj `String 0 (ofList (.atom 0 (listOf char)))) (utf8 (.atom 0 (listOf char)))⟩,
   ⟨strNames, [], .uses ([`ByteArray.mk, `UInt8.ofNat])⟩]

def charDuties (H : Holes) : List Duty :=
  let S := [`Char.ofNat, `String.ofList];
  [⟨S, [], .uses ([`Nat.zero, `Nat.succ, `Nat.add, `Nat.div, `Nat.mod, `Nat.ble])⟩,
   ⟨S, [nat], .ty (charOf x) char⟩] ++ charRows.map fun r =>
    ⟨S, [nat, nat, nat], .row (r.equs H) (charBytes (charOf x))
      (list u8 (r.bytes.map fun t => byteOf (numTree H t)))⟩

def duties (H : Holes) (once : Bool) : List Duty :=
  baseDuties ++ fnList.flatMap (rowDuties H) ++ loopNames.flatMap (orderDuties H) ++ testDuties true ++ testDuties false ++ byteDuties ++
    sizeDuties ++ getDuties ++ arrayDuties once ++ strDuties ++ charDuties H

/-- The names of the duties that numbers, bytes and strings in literals rest on. -/
def textKeys : List (List Name) :=
  (nameSet ([`Nat.add, `Nat.div, `Nat.mod, `Nat.pow].flatMap closure)).map (fun c => [c]) ++
    [[`ByteArray.mk], [`UInt8.ofNat], [`ByteArray.size], [`ByteArray.getAsNat!], [`ByteArray.getAsNat!, `UInt8.ofNat],
      strNames, [`Char.ofNat, `String.ofList]]

/-- Every duty whose names `K` holds. -/
def Certs {Φ : Table} (B : Judge Φ) (K : List Name → Prop) : Prop :=
  ∃ (H : Holes) (once : Bool), H.Ok ∧ ∀ d ∈ duties H once, K d.of → d.Holds B

end Soulgem
