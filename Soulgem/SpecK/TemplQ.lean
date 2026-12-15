import Soulgem.Spec.Lit
/-!
# The template's generic questions (`templ_hasType` and `strC_defeq_templ`)

Every term here is a part of the template with its varying parts as context variables: the code point and its bound
proof (`uCtx`), the two propositions of a validity proof's head, the character list for the whole literal. Templ.lean
asks them of the certified conversion (NatOps/Conv.lean) on the pinned environment and substitutes the parts. The
certificate generator asks the same questions of the certificate search, from a copy of this file
and of Spec/Lit.lean; a question that differs between the two copies is a table miss, which the kernel refuses.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

def ltV (a b : VExpr) : VExpr := appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat [], a, b]
def leV (a b : VExpr) : VExpr := appN (.const ``LE.le [.zero]) [natTy, .const ``instLENat [], a, b]

/-- `Nat.isValidChar x` as `templChar`'s validity proof states it. -/
def validV (x : VExpr) : VExpr :=
  appN (.const ``Or []) [ltV x (natB 0xd800), appN (.const ``And []) [ltV (natB 0xdfff) x, ltV x (natB 0x110000)]]

/-- `templChar`'s `UInt32` value with the code point `#1` and its bound proof `#0`. -/
def uvalB : VExpr :=
  .app (.const ``UInt32.ofBitVec []) (appN (.const ``BitVec.ofFin []) [natB 32, appN (.const ``Fin.mk []) [templBnd, .bvar 1, .bvar 0]])

/-- The code point and its bound proof, innermost first. -/
def uCtx : List VExpr := [ltV (.bvar 0) templBnd, natTy]

def u32Ty : VExpr := .const ``UInt32 []

/-- `Char.mk`'s type. -/
def charMkTy : VExpr := .forallE u32Ty (.forallE (.app (.const ``UInt32.isValidChar []) (.bvar 0)) charTy)

/-- `OfNat.ofNat.{0} Nat k (instOfNatNat k)`, a numeral as `Nat.isValidChar`'s body writes it. -/
def ofNatV (k : VExpr) : VExpr := appN (.const ``OfNat.ofNat [.zero]) [natTy, k, .app (.const ``instOfNatNat []) k]

def listCharTy : VExpr := .app (.const ``List [.zero]) charTy

def natPowV (a b : VExpr) : VExpr := appN (.const ``Nat.pow []) [a, b]
def boolT : VExpr := .const ``Bool []
def trueV : VExpr := .const ``Bool.true []
def natBleV (a b : VExpr) : VExpr := appN (.const ``Nat.ble []) [a, b]

/-- `@Eq.{1} Bool b true`, the type `templLe`'s `Eq.refl` proof is checked at. -/
def eqTrueV (b : VExpr) : VExpr := appN (.const ``Eq [.succ .zero]) [boolT, b, trueV]

/-- A binary `Prop`-valued family at `Nat` or `Bool`, for congruence: `F a b` is `.app (.app F a) b`. -/
def propFam2 (A : VExpr) : VExpr := .forallE A (.forallE A (.sort .zero))

/-- `validV`'s two disjuncts and the second's conjuncts, at the code point `x`. -/
def vA (x : VExpr) : VExpr := ltV x (natB 0xd800)
def vC (x : VExpr) : VExpr := ltV (natB 0xdfff) x
def vD (x : VExpr) : VExpr := ltV x (natB 0x110000)
def vB (x : VExpr) : VExpr := appN (.const ``And []) [vC x, vD x]

/-- The equations, `(Δ, l, r, T)` with `Δ` outermost first: `<` is `≤` at the successor, the
bound is a power, and `String.ofList` is the template at every character list. -/
def templRows : List (List VExpr × VExpr × VExpr × VExpr) :=
  [([natTy, natTy], ltV (.bvar 1) (.bvar 0), leV (natSuccV (.bvar 1)) (.bvar 0), .sort .zero),
   ([], templBnd, natPowV (natB 2) (natB 32), natTy),
   ([listCharTy], .app (.const ``String.ofList []) (.bvar 0), templOf (.bvar 0), strTy),
   ([natTy, ltV (.bvar 0) templBnd], .app (.const ``UInt32.isValidChar []) uvalB,
     .app (.const ``Nat.isValidChar []) (.bvar 1), .sort .zero),
   ([natTy], ofNatV (.bvar 0), .bvar 0, natTy)]

/-- The typings, `(Γ, e, T)` with `Γ` innermost first: one character, the template at a character list, the list
constructors, `templLe`'s head at two numbers and its proof, the validity proof's heads at two propositions, and the
type families the conversions go through. No question holds a numeral above 32: the kernel types a large `natB`
numeral at a high memory cost, so the numerals enter by substitution (Templ.lean). -/
def templTypings : List (List VExpr × VExpr × VExpr) :=
  [(uCtx, uvalB, u32Ty),
   ([], .const ``Char.mk [], charMkTy),
   ([listCharTy], templOf (.bvar 0), strTy),
   ([], .app (.const ``List.nil [.zero]) charTy, listCharTy),
   ([listCharTy, charTy], appN (.const ``List.cons [.zero]) [charTy, .bvar 1, .bvar 0], listCharTy),
   ([natTy, natTy], appN (.const ``Nat.le_of_ble_eq_true []) [.bvar 1, .bvar 0],
     .forallE (eqTrueV (natBleV (.bvar 1) (.bvar 0))) (leV (.bvar 2) (.bvar 1))),
   ([], appN (.const ``Eq.refl [.succ .zero]) [boolT, trueV], eqTrueV trueV),
   ([], appN (.const ``Eq [.succ .zero]) [boolT], propFam2 boolT),
   ([], appN (.const ``LE.le [.zero]) [natTy, .const ``instLENat []], propFam2 natTy),
   ([], appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat []], propFam2 natTy),
   ([], .const ``Nat.ble [], .forallE natTy (.forallE natTy boolT)),
   ([], .const ``Or [], propFam2 (.sort .zero)),
   ([], .const ``And [], propFam2 (.sort .zero)),
   ([.sort .zero, .sort .zero], appN (.const ``Or.inl []) [.bvar 1, .bvar 0],
     .forallE (.bvar 1) (appN (.const ``Or []) [.bvar 2, .bvar 1])),
   ([.sort .zero, .sort .zero], appN (.const ``Or.inr []) [.bvar 1, .bvar 0],
     .forallE (.bvar 0) (appN (.const ``Or []) [.bvar 2, .bvar 1])),
   ([.sort .zero, .sort .zero], appN (.const ``And.intro []) [.bvar 1, .bvar 0],
     .forallE (.bvar 1) (.forallE (.bvar 1) (appN (.const ``And []) [.bvar 3, .bvar 2])))]

end Soulgem.SpecK
