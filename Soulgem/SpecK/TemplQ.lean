module

public import Soulgem.Spec.Lit

@[expose] public section

/-! # The template's generic questions (G29 R3, `templ_hasType` and `strC_defeq_templ`) -/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

def ltV (a b : VExpr) : VExpr := appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat [], a, b]
def leV (a b : VExpr) : VExpr := appN (.const ``LE.le [.zero]) [natTy, .const ``instLENat [], a, b]

/-- `Nat.isValidChar x` as `templChar`'s validity proof states it. -/
def validV (x : VExpr) : VExpr :=
  appN (.const ``Or []) [ltV x (natB 0xd800), appN (.const ``And []) [ltV (natB 0xdfff) x, ltV x (natB 0x110000)]]

def uvalB : VExpr :=
  .app (.const ``UInt32.ofBitVec []) (appN (.const ``BitVec.ofFin []) [natB 32, appN (.const ``Fin.mk []) [templBnd, .bvar 1, .bvar 0]])

def uCtx : List VExpr := [ltV (.bvar 0) templBnd, natTy]

def u32Ty : VExpr := .const ``UInt32 []

def charMkTy : VExpr := .forallE u32Ty (.forallE (.app (.const ``UInt32.isValidChar []) (.bvar 0)) charTy)

def ofNatV (k : VExpr) : VExpr := appN (.const ``OfNat.ofNat [.zero]) [natTy, k, .app (.const ``instOfNatNat []) k]

def listCharTy : VExpr := .app (.const ``List [.zero]) charTy

def natPowV (a b : VExpr) : VExpr := appN (.const ``Nat.pow []) [a, b]
def boolT : VExpr := .const ``Bool []
def trueV : VExpr := .const ``Bool.true []
def natBleV (a b : VExpr) : VExpr := appN (.const ``Nat.ble []) [a, b]

def eqTrueV (b : VExpr) : VExpr := appN (.const ``Eq [.succ .zero]) [boolT, b, trueV]

def propFam2 (A : VExpr) : VExpr := .forallE A (.forallE A (.sort .zero))

def vA (x : VExpr) : VExpr := ltV x (natB 0xd800)
def vC (x : VExpr) : VExpr := ltV (natB 0xdfff) x
def vD (x : VExpr) : VExpr := ltV x (natB 0x110000)
def vB (x : VExpr) : VExpr := appN (.const ``And []) [vC x, vD x]

def templRows : List (List VExpr × VExpr × VExpr × VExpr) :=
  [([natTy, natTy], ltV (.bvar 1) (.bvar 0), leV (natSuccV (.bvar 1)) (.bvar 0), .sort .zero),
   ([], templBnd, natPowV (natB 2) (natB 32), natTy),
   ([listCharTy], .app (.const ``String.ofList []) (.bvar 0), templOf (.bvar 0), strTy),
   ([natTy, ltV (.bvar 0) templBnd], .app (.const ``UInt32.isValidChar []) uvalB,
     .app (.const ``Nat.isValidChar []) (.bvar 1), .sort .zero),
   ([natTy], ofNatV (.bvar 0), .bvar 0, natTy)]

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
