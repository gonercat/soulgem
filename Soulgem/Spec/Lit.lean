import Soulgem.Spec.Induct
import Lean4Lean.Theory.VDecl

/-!
# String literals: the reserved constant and its template

A string literal `s` is the constant `litName s : String`. `Admits` introduces it only by its `opaque` step at
`litVal s`, whose value `templ s` names constants of `String`'s own closure and no others, and equates it with
`strC s`, the kernel's expansion `String.ofList [...]`, by its `litEq` step once `strC s ≡ templ s` holds. Numerals
in the template are `natB` images (binary through `Nat.rec`, the form Tr gives a natural-number literal).
-/

namespace Soulgem.Spec
open Lean Lean4Lean

/-! ### Numerals (Tr's image of a natural-number literal; Spec_K reads them through `open Soulgem.Spec`) -/

def natTy : VExpr := .const ``Nat []
def natZeroV : VExpr := .const ``Nat.zero []
def natSuccV (e : VExpr) : VExpr := .app (.const ``Nat.succ []) e

/-- Numerals below this bound are built in unary; image depth is at most 255 + 3 log₂ n. -/
def natUnaryBelow : Nat := 256

/-- Doubling by Nat's own recursor: `Nat.rec.{1} (fun _ => Nat) Nat.zero (fun _ r => succ (succ r))`. -/
def dblV : VExpr := appN (.const ``Nat.rec [.succ .zero])
  [.lam natTy natTy, natZeroV, .lam natTy (.lam natTy (natSuccV (natSuccV (.bvar 0))))]

/-- Halving on fuel, unary base by `Nat.repeat`: both structural, so the kernel reduces `natB` at large numerals
(including 2^64) without the well-founded form's memory cost. The fuel `n` is never the limit: each
level halves `n` and spends one. -/
def natBGo : Nat → Nat → VExpr
  | 0, _ => natZeroV
  | f + 1, n =>
    if n < natUnaryBelow then Nat.repeat natSuccV n natZeroV
    else if n % 2 = 0 then .app dblV (natBGo f (n / 2)) else natSuccV (.app dblV (natBGo f (n / 2)))

/-- Tr's image of the natural-number literal `n`. -/
def natB (n : Nat) : VExpr := natBGo n n

def strTy : VExpr := .const ``String []

/-! ### The reserved name -/

/-- The reserved name of the string literal `s`; injective in `s`. No Init or Mathlib constant name has the root
`_lit`; Tr escapes any that would (`escLit`, Spec_K text). -/
def litName (s : String) : Name := .str (.str .anonymous "_lit") s

def IsLitName : Name → Bool
  | .str (.str .anonymous "_lit") _ => true
  | _ => false

theorem isLitName_litName (s : String) : IsLitName (litName s) = true := rfl

theorem litName_injective {s t : String} (h : litName s = litName t) : s = t := by
  unfold litName at h; injection h

/-! ### The template (the kernel term, `natB` for each literal) -/

/-- `BitVec 32`'s `Fin` bound as `BitVec.ofFin`'s type writes it at `w := 32`: `2 ^ 32` through `instHPow`,
`instPowNat` and `instNatPowNat`. -/
def templBnd : VExpr :=
  appN (.const ``HPow.hPow [.zero, .zero, .zero])
    [natTy, natTy, natTy,
     appN (.const ``instHPow [.zero, .zero])
       [natTy, natTy, appN (.const ``instPowNat [.zero]) [natTy, .const ``instNatPowNat []]],
     appN (.const ``OfNat.ofNat [.zero]) [natTy, natB 2, .app (.const ``instOfNatNat []) (natB 2)],
     natB 32]

/-- `Nat.le_of_ble_eq_true (n := a) (m := b) (Eq.refl true) : a ≤ b`. -/
def templLe (a b : VExpr) : VExpr :=
  appN (.const ``Nat.le_of_ble_eq_true [])
    [a, b, appN (.const ``Eq.refl [.succ .zero]) [.const ``Bool [], .const ``Bool.true []]]

def templLt (a b : VExpr) : VExpr := appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat [], a, b]

/-- `Char.mk ⟨BitVec.ofFin ⟨n, _⟩⟩ _` for the code point `n`; the validity proof picks the branch of
`Nat.isValidChar` that `n` satisfies (a code point of a Lean `String` always satisfies one). -/
def templChar (n : Nat) : VExpr :=
  let ln := natB n
  let fin := appN (.const ``Fin.mk []) [templBnd, ln, templLe (natB (n + 1)) templBnd]
  let val := .app (.const ``UInt32.ofBitVec []) (appN (.const ``BitVec.ofFin []) [natB 32, fin])
  let a := templLt ln (natB 0xd800)
  let c := templLt (natB 0xdfff) ln
  let d := templLt ln (natB 0x110000)
  let b := appN (.const ``And []) [c, d]
  let q := if n < 0xd800 then appN (.const ``Or.inl []) [a, b, templLe (natB (n + 1)) (natB 0xd800)]
    else appN (.const ``Or.inr []) [a, b, appN (.const ``And.intro [])
      [c, d, templLe (natB 0xe000) ln, templLe (natB (n + 1)) (natB 0x110000)]]
  appN (.const ``Char.mk []) [val, q]

def charTy : VExpr := .const ``Char []

/-- The list of `s`'s template characters, `List.cons`/`List.nil` at `Char`. -/
def templChars (s : String) : VExpr :=
  s.toList.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
    appN (.const ``List.cons [.zero]) [charTy, templChar c.toNat, e]

/-- The template at the character list `l`: `String.ofByteArray (List.utf8Encode l) (ByteArray.IsValidUTF8.intro _ l (Eq.refl _))`.
Its constants are all in `String`'s own closure. -/
def templOf (l : VExpr) : VExpr :=
  let u := .app (.const ``List.utf8Encode []) l
  let h := appN (.const ``ByteArray.IsValidUTF8.intro [])
    [u, l, appN (.const ``Eq.refl [.succ .zero]) [.const ``ByteArray [], u]]
  appN (.const ``String.ofByteArray []) [u, h]

/-- The template of `s`: `templOf` at `s`'s character list. -/
def templ (s : String) : VExpr := templOf (templChars s)

/-- The kernel's expansion with the template's characters in place of `Char.ofNat n`: names `String.ofList` and names of
`String`'s closure only. -/
def strC (s : String) : VExpr := .app (.const ``String.ofList []) (templChars s)

/-- The literal's equation, which `Admits.litEq` adds. -/
def litRule (s : String) : VDefEq := { uvars := 0, lhs := .const (litName s) [], rhs := strC s, type := strTy }

/-- The literal's introduction, `Admits.opaque` at this value. -/
def litVal (s : String) : VDefVal := { name := litName s, uvars := 0, type := strTy, value := templ s }

/-! ### The template at a proof provider

The kernel reads only `String` to type a literal and the data names of its expansion to unfold one. So
the template's proof positions are parameters: `templ` is the template at Prelude's proofs (`templWith_prelude`),
and `templQ` the template whose proofs are constants under the root `_litp`. -/

/-- The template's proof positions: `Fin`'s bound `2 ^ 32` in `BitVec.ofFin`'s type (data, at `bnd`), a code
point's `Fin` bound (`Fin.mk`'s third argument), a code point's validity (`Char.mk`'s second) and a string's UTF-8
validity (`String.ofByteArray`'s second, at the string, its encoding and its character list). -/
structure ProofSlots where
  bnd : VExpr
  fin : Nat → VExpr
  chr : Nat → VExpr
  utf : String → VExpr → VExpr → VExpr

/-- `templChar`'s validity proof. -/
def preludeChr (n : Nat) : VExpr :=
  let ln := natB n
  let a := templLt ln (natB 0xd800)
  let c := templLt (natB 0xdfff) ln
  let d := templLt ln (natB 0x110000)
  let b := appN (.const ``And []) [c, d]
  if n < 0xd800 then appN (.const ``Or.inl []) [a, b, templLe (natB (n + 1)) (natB 0xd800)]
    else appN (.const ``Or.inr []) [a, b, appN (.const ``And.intro [])
      [c, d, templLe (natB 0xe000) ln, templLe (natB (n + 1)) (natB 0x110000)]]

/-- The proofs `templ` writes. -/
def preludePf : ProofSlots where
  bnd := templBnd
  fin n := templLe (natB (n + 1)) templBnd
  chr := preludeChr
  utf _ u l := appN (.const ``ByteArray.IsValidUTF8.intro [])
    [u, l, appN (.const ``Eq.refl [.succ .zero]) [.const ``ByteArray [], u]]

/-- The data of the character `n`, `UInt32.ofBitVec (BitVec.ofFin ⟨n, _⟩)`, with the provider's `Fin` proof. -/
def templValWith (pf : ProofSlots) (n : Nat) : VExpr :=
  .app (.const ``UInt32.ofBitVec [])
    (appN (.const ``BitVec.ofFin []) [natB 32, appN (.const ``Fin.mk []) [pf.bnd, natB n, pf.fin n]])

def templCharWith (pf : ProofSlots) (n : Nat) : VExpr :=
  appN (.const ``Char.mk []) [templValWith pf n, pf.chr n]

def templCharsWith (pf : ProofSlots) (s : String) : VExpr :=
  s.toList.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
    appN (.const ``List.cons [.zero]) [charTy, templCharWith pf c.toNat, e]

def utf8Of (l : VExpr) : VExpr := .app (.const ``List.utf8Encode []) l

def templWith (pf : ProofSlots) (s : String) : VExpr :=
  let l := templCharsWith pf s
  appN (.const ``String.ofByteArray []) [utf8Of l, pf.utf s (utf8Of l) l]

theorem templCharsWith_prelude (s : String) : templCharsWith preludePf s = templChars s := rfl

/-- `templ` is the template at Prelude's proofs, so `litVal`, `litRule` and every lemma about `templ` keep their
statements. -/
theorem templWith_prelude (s : String) : templWith preludePf s = templ s := rfl

/-- A proof slot, named under the root `_litp` (Spec_K's `escLit` escapes every user root that starts with `_lit`):
the `Fin` and validity slots are per code point, the UTF-8 slot per string. -/
inductive Slot
  | fin (n : Nat)
  | chr (n : Nat)
  | utf (s : String)

def Slot.name : Slot → Name
  | .fin n => .num (.str (.str .anonymous "_litp") "fin") n
  | .chr n => .num (.str (.str .anonymous "_litp") "chr") n
  | .utf s => .str (.str (.str .anonymous "_litp") "utf") s

/-- The bound's definition, also under `_litp`. -/
def bndName : Name := .str (.str .anonymous "_litp") "bnd"

/-- The provider whose proofs are the slot constants and whose bound is `bndName`. -/
def slotPf : ProofSlots where
  bnd := .const bndName []
  fin n := .const (Slot.fin n).name []
  chr n := .const (Slot.chr n).name []
  utf s _ _ := .const (Slot.utf s).name []

/-- The reserved name of `s` under the proof-provider template. -/
def litNameQ (s : String) : Name := .str (.str .anonymous "_litq") s

theorem litNameQ_injective {s t : String} (h : litNameQ s = litNameQ t) : s = t := by
  unfold litNameQ at h; injection h

theorem litName_ne_litNameQ (s t : String) : litName s ≠ litNameQ t := by
  intro h; unfold litName litNameQ at h; injection h with h1; injection h1 with _ h2
  exact absurd h2 (by decide)

/-- Route A''s template and expansion: `templ` and `strC` with every proof position a slot. -/
def templQ (s : String) : VExpr := templWith slotPf s

def strCQ (s : String) : VExpr := .app (.const ``String.ofList []) (templCharsWith slotPf s)

def litValQ (s : String) : VDefVal := { name := litNameQ s, uvars := 0, type := strTy, value := templQ s }

def litRuleQ (s : String) : VDefEq :=
  { uvars := 0, lhs := .const (litNameQ s) [], rhs := strCQ s, type := strTy }

/-- The reserved names: `_lit` and `_litq`, the two roots with an equation step. `_litp` and Spec_K's `_litv` have
none and stay unreserved. -/
def IsLitNameG : Name → Bool
  | .str (.str .anonymous "_lit") _ => true
  | .str (.str .anonymous "_litq") _ => true
  | _ => false

theorem isLitNameG_litName (s : String) : IsLitNameG (litName s) = true := rfl

theorem isLitNameG_litNameQ (s : String) : IsLitNameG (litNameQ s) = true := rfl

theorem isLitNameG_of_isLitName {n : Name} (h : IsLitName n = true) : IsLitNameG n = true := by
  unfold IsLitName at h; split at h
  · rfl
  · exact absurd h Bool.false_ne_true

theorem isLitName_of_isLitNameG_false {n : Name} (h : IsLitNameG n = false) : IsLitName n = false := by
  cases hn : IsLitName n
  · rfl
  · rw [isLitNameG_of_isLitName hn] at h; exact absurd h (by decide)

/-- What `Admits` requires of a constant its `def`, `plain` and `nested` steps add: a name outside the reserved
roots. A reserved-name constant is a literal constant at its template value, introduced by `opaque` alone. -/
def NewNotLit (env env' : VEnv) : Prop :=
  ∀ c, (env'.constants c).isSome → env.constants c = none → IsLitNameG c = false

end Soulgem.Spec
