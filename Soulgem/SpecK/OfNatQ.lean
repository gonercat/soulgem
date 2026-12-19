module

public import Soulgem.SpecK.TemplQ

@[expose] public section

/-! # `Char.ofNat`'s generic questions (KN K7: `strB s ≡ templ s`) -/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

def ivcV (x : VExpr) : VExpr := .app (.const ``Nat.isValidChar []) x
def notV (p : VExpr) : VExpr := .app (.const ``Not []) p
def decTV (p : VExpr) : VExpr := .app (.const ``Decidable []) p
def reflectsV (b p : VExpr) : VExpr := appN (.const ``Bool.Reflects []) [b, p]
def decideV (p d : VExpr) : VExpr := appN (.const ``Decidable.decide []) [p, d]
def reflDecV (p d : VExpr) : VExpr := appN (.const ``Decidable.reflects_decide []) [p, d]
def falseV : VExpr := .const ``Bool.false []
def orB (a b : VExpr) : VExpr := appN (.const ``Bool.or []) [a, b]
def andB (a b : VExpr) : VExpr := appN (.const ``Bool.and []) [a, b]
def orP (a b : VExpr) : VExpr := appN (.const ``Or []) [a, b]
def andP (a b : VExpr) : VExpr := appN (.const ``And []) [a, b]
def decLtV (a b : VExpr) : VExpr := appN (.const ``Nat.decLt []) [a, b]

/-- `Nat.isValidChar n`'s body with its three bounds `k₁ k₂ k₃` (as `OfNat.ofNat` numerals). -/
def orK (n k₁ k₂ k₃ : VExpr) : VExpr :=
  orP (ltV n (ofNatV k₁)) (andP (ltV (ofNatV k₂) n) (ltV n (ofNatV k₃)))

/-- `Char.ofNat`'s instance for `Nat.isValidChar n`, at the bounds `k₁ k₂ k₃`. -/
def instK (n k₁ k₂ k₃ : VExpr) : VExpr :=
  appN (.const ``instDecidableOr [])
    [ltV n (ofNatV k₁), andP (ltV (ofNatV k₂) n) (ltV n (ofNatV k₃)), decLtV n (ofNatV k₁),
     appN (.const ``instDecidableAnd [])
       [ltV (ofNatV k₂) n, ltV n (ofNatV k₃), decLtV (ofNatV k₂) n, decLtV n (ofNatV k₃)]]

def decK (n k₁ k₂ k₃ : VExpr) : VExpr :=
  orB (natBleV (natSuccV n) (ofNatV k₁))
    (andB (natBleV (natSuccV (ofNatV k₂)) n) (natBleV (natSuccV n) (ofNatV k₃)))

def privV (n h : VExpr) : VExpr := appN (.const `Char.ofNatAux._private_1 []) [n, h]
def auxV (n h : VExpr) : VExpr := appN (.const ``Char.ofNatAux []) [n, h]

def tV (n : VExpr) : VExpr := .lam (ivcV n) (auxV n.lift (.bvar 0))

def hpowK : VExpr :=
  appN (.const ``HPow.hPow [.zero, .zero, .zero])
    [natTy, natTy, natTy,
     appN (.const ``instHPow [.zero, .zero])
       [natTy, natTy, appN (.const ``instPowNat [.zero]) [natTy, .const ``instNatPowNat []]],
     ofNatV (natB 2), ofNatV (natB 32)]

def uvalT (x p : VExpr) : VExpr :=
  .app (.const ``UInt32.ofBitVec []) (appN (.const ``BitVec.ofFin []) [natB 32, appN (.const ``Fin.mk []) [templBnd, x, p]])

def ofNatLTV (n p : VExpr) : VExpr := appN (.const ``BitVec.ofNatLT []) [ofNatV (natB 32), n, p]

def dvalV : VExpr := .app (.const ``UInt32.ofBitVec []) (ofNatLTV (ofNatV (natB 0)) (.const `Char.ofNat._proof_1 []))
def dfltV : VExpr := appN (.const ``Char.mk []) [dvalV, .const `Char.ofNat._proof_2 []]

def eV (n : VExpr) : VExpr := .lam (notV (ivcV n)) dfltV

def motiveV (c : VExpr) : VExpr := .lam boolT (.forallE (reflectsV (.bvar 0) c.lift) charTy)

def csV (c b e t : VExpr) : VExpr := appN (.const ``Bool.casesOn [.succ .zero]) [motiveV c, b, e, t]

def diteV (c d t e : VExpr) : VExpr := appN (.const ``dite [.succ .zero]) [charTy, c, d, t, e]

def diteTy1 : VExpr :=
  .forallE (.sort (.succ .zero)) (.forallE (.sort .zero) (.forallE (decTV (.bvar 0))
    (.forallE (.forallE (.bvar 1) (.bvar 3)) (.forallE (.forallE (notV (.bvar 2)) (.bvar 4)) (.bvar 4)))))

def diteΔ : List VExpr := [natTy, decTV (ivcV (.bvar 0)), .forallE (notV (ivcV (.bvar 1))) charTy]

def csB : VExpr := csV (ivcV (.bvar 3)) (.bvar 0) (.bvar 1) (tV (.bvar 3))
def rtB : VExpr := reflectsV (.bvar 0) (ivcV (.bvar 3))

def ofNatRows : List (List VExpr × VExpr × VExpr × VExpr) :=
  [([.sort .zero, decTV (.bvar 0), .forallE (.bvar 1) charTy, .forallE (notV (.bvar 2)) charTy],
     diteV (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0),
     .app (csV (.bvar 3) (decideV (.bvar 3) (.bvar 2)) (.bvar 0) (.bvar 1)) (reflDecV (.bvar 3) (.bvar 2)), charTy),
   (diteΔ ++ [boolT], csB, csB, .forallE rtB charTy),
   (diteΔ ++ [boolT], .forallE rtB charTy, .forallE rtB charTy, .sort (.imax .zero (.succ .zero))),
   (diteΔ ++ [boolT], rtB, rtB, .sort .zero),
   (diteΔ, reflDecV (ivcV (.bvar 2)) (.bvar 1), reflDecV (ivcV (.bvar 2)) (.bvar 1),
     reflectsV (decideV (ivcV (.bvar 2)) (.bvar 1)) (ivcV (.bvar 2))),
   (diteΔ ++ [reflectsV trueV (ivcV (.bvar 2))],
     .app (csV (ivcV (.bvar 3)) trueV (.bvar 1) (tV (.bvar 3))) (.bvar 0), auxV (.bvar 3) (.bvar 0), charTy),
   ([natTy, reflectsV trueV (ivcV (.bvar 0))], .bvar 0, .bvar 0, ivcV (.bvar 1)),
   ([natTy, natTy, natTy, natTy], decideV (orK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1)) (instK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1)),
     decK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1), boolT),
   ([boolT], orB trueV (.bvar 0), trueV, boolT),
   ([boolT], orB falseV (.bvar 0), .bvar 0, boolT),
   ([boolT], andB trueV (.bvar 0), .bvar 0, boolT),
   ([u32Ty], .app (.const ``UInt32.isValidChar []) (.bvar 0), ivcV (.app (.const ``UInt32.toNat []) (.bvar 0)), .sort .zero),
   ([natTy, ltV (.bvar 0) hpowK], .app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 1) (.bvar 0)), uvalT (.bvar 1) (.bvar 0),
     u32Ty),
   ([natTy, ivcV (.bvar 0), ltV (.bvar 1) hpowK],
     .app (.const ``UInt32.toNat []) (.app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 2) (.bvar 0))), .bvar 2, natTy),
   ([], hpowK, templBnd, natTy)]

def ofNatTypings : List (List VExpr × VExpr × VExpr) :=
  [
   ([natTy, natTy, natTy, natTy], instK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1), decTV (orK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1))),
   ([natTy], tV (.bvar 0), .forallE (ivcV (.bvar 0)) charTy),
   ([natTy], ivcV (.bvar 0), .sort .zero),
   ([natTy], notV (ivcV (.bvar 0)), .sort .zero),
   ([], dvalV, u32Ty),
   ([], .const `Char.ofNat._proof_2 [], orK (.app (.const ``UInt32.toNat []) dvalV) (natB 0xd800) (natB 0xdfff) (natB 0x110000)),
   ([], .app (.const ``UInt32.toNat []) dvalV, natTy),
   ([], .const ``dite [.succ .zero], diteTy1),
   ([], .const ``Decidable [], .forallE (.sort .zero) (.sort (.succ .zero))),
   ([], .const ``Decidable.decide [], .forallE (.sort .zero) (.forallE (decTV (.bvar 0)) boolT)),
   ([], charTy, .sort (.succ .zero)),
   ([ltV (.bvar 1) hpowK, ivcV (.bvar 0), natTy], .app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 2) (.bvar 0)), u32Ty),
   ([ivcV (.bvar 0), natTy], privV (.bvar 1) (.bvar 0), ltV (.bvar 1) (.const ``UInt32.size [])),
   ([.forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy],
     diteV (ivcV (.bvar 2)) (.bvar 1) (tV (.bvar 2)) (.bvar 0), charTy),
   ([], .const ``Bool.or [], .forallE boolT (.forallE boolT boolT)),
   ([], .const ``Bool.and [], .forallE boolT (.forallE boolT boolT)),
   ([], .const ``Decidable.reflects_decide [],
     .forallE (.sort .zero) (.forallE (decTV (.bvar 0)) (reflectsV (decideV (.bvar 1) (.bvar 0)) (.bvar 1)))),
   ([], .const ``Bool.Reflects [], .forallE boolT (.forallE (.sort .zero) (.sort .zero))),
   ([], boolT, .sort (.succ .zero)),
   ([], .const ``UInt32.isValidChar [], .forallE u32Ty (.sort .zero))]

end Soulgem.SpecK
