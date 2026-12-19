module

public import Soulgem.Spec.Induct
public import Lean4Lean.Theory.VDecl
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

/-! # String literals: the reserved constant and its template (G29) -/

namespace Soulgem.Spec
open Lean Lean4Lean

/-! ### Numerals (Tr's image of a natural-number literal; Spec_K reads them through `open Soulgem.Spec`) -/

def natTy : VExpr := .const ``Nat []
def natZeroV : VExpr := .const ``Nat.zero []
def natSuccV (e : VExpr) : VExpr := .app (.const ``Nat.succ []) e

def natUnaryBelow : Nat := 256

/-- Doubling by Nat's own recursor: `Nat.rec.{1} (fun _ => Nat) Nat.zero (fun _ r => succ (succ r))`. -/
def dblV : VExpr := appN (.const ``Nat.rec [.succ .zero])
  [.lam natTy natTy, natZeroV, .lam natTy (.lam natTy (natSuccV (natSuccV (.bvar 0))))]

def natBGo : Nat → Nat → VExpr
  | 0, _ => natZeroV
  | f + 1, n =>
    if n < natUnaryBelow then Nat.repeat natSuccV n natZeroV
    else if n % 2 = 0 then .app dblV (natBGo f (n / 2)) else natSuccV (.app dblV (natBGo f (n / 2)))

def natB (n : Nat) : VExpr := natBGo n n

def strTy : VExpr := .const ``String []

/-! ### The reserved name -/

def litName (s : String) : Name := .str (.str .anonymous "_lit") s

def IsLitName : Name → Bool
  | .str (.str .anonymous "_lit") _ => true
  | _ => false

theorem isLitName_litName (s : String) : IsLitName (litName s) = true := rfl

theorem litName_injective {s t : String} (h : litName s = litName t) : s = t := by
  unfold litName at h; injection h

/-! ### The template -/

def templBnd : VExpr :=
  appN (.const ``HPow.hPow [.zero, .zero, .zero])
    [natTy, natTy, natTy,
     appN (.const ``instHPow [.zero, .zero])
       [natTy, natTy, appN (.const ``instPowNat [.zero]) [natTy, .const ``instNatPowNat []]],
     appN (.const ``OfNat.ofNat [.zero]) [natTy, natB 2, .app (.const ``instOfNatNat []) (natB 2)],
     natB 32]

def templLe (a b : VExpr) : VExpr :=
  appN (.const ``Nat.le_of_ble_eq_true [])
    [a, b, appN (.const ``Eq.refl [.succ .zero]) [.const ``Bool [], .const ``Bool.true []]]

def templLt (a b : VExpr) : VExpr := appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat [], a, b]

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

def templChars (s : String) : VExpr :=
  s.toList.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
    appN (.const ``List.cons [.zero]) [charTy, templChar c.toNat, e]

def templOf (l : VExpr) : VExpr :=
  let u := .app (.const ``List.utf8Encode []) l
  let h := appN (.const ``ByteArray.IsValidUTF8.intro [])
    [u, l, appN (.const ``Eq.refl [.succ .zero]) [.const ``ByteArray [], u]]
  appN (.const ``String.ofByteArray []) [u, h]

def templ (s : String) : VExpr := templOf (templChars s)

def strC (s : String) : VExpr := .app (.const ``String.ofList []) (templChars s)

def litRule (s : String) : VDefEq := { uvars := 0, lhs := .const (litName s) [], rhs := strC s, type := strTy }

def litVal (s : String) : VDefVal := { name := litName s, uvars := 0, type := strTy, value := templ s }

/-! ### The template at a proof provider -/

structure ProofSlots where
  bnd : VExpr
  fin : Nat → VExpr
  chr : Nat → VExpr
  utf : String → VExpr → VExpr → VExpr

def preludeChr (n : Nat) : VExpr :=
  let ln := natB n
  let a := templLt ln (natB 0xd800)
  let c := templLt (natB 0xdfff) ln
  let d := templLt ln (natB 0x110000)
  let b := appN (.const ``And []) [c, d]
  if n < 0xd800 then appN (.const ``Or.inl []) [a, b, templLe (natB (n + 1)) (natB 0xd800)]
    else appN (.const ``Or.inr []) [a, b, appN (.const ``And.intro [])
      [c, d, templLe (natB 0xe000) ln, templLe (natB (n + 1)) (natB 0x110000)]]

def preludePf : ProofSlots where
  bnd := templBnd
  fin n := templLe (natB (n + 1)) templBnd
  chr := preludeChr
  utf _ u l := appN (.const ``ByteArray.IsValidUTF8.intro [])
    [u, l, appN (.const ``Eq.refl [.succ .zero]) [.const ``ByteArray [], u]]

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

theorem templWith_prelude (s : String) : templWith preludePf s = templ s := rfl

inductive Slot
  | fin (n : Nat)
  | chr (n : Nat)
  | utf (s : String)

def Slot.name : Slot → Name
  | .fin n => .num (.str (.str .anonymous "_litp") "fin") n
  | .chr n => .num (.str (.str .anonymous "_litp") "chr") n
  | .utf s => .str (.str (.str .anonymous "_litp") "utf") s

def bndName : Name := .str (.str .anonymous "_litp") "bnd"

def slotPf : ProofSlots where
  bnd := .const bndName []
  fin n := .const (Slot.fin n).name []
  chr n := .const (Slot.chr n).name []
  utf s _ _ := .const (Slot.utf s).name []

def litNameQ (s : String) : Name := .str (.str .anonymous "_litq") s

theorem litNameQ_injective {s t : String} (h : litNameQ s = litNameQ t) : s = t := by
  unfold litNameQ at h; injection h

theorem litName_ne_litNameQ (s t : String) : litName s ≠ litNameQ t := by
  intro h; unfold litName litNameQ at h; injection h with h1; injection h1 with _ h2
  exact absurd h2 (by decide)

def templQ (s : String) : VExpr := templWith slotPf s

def strCQ (s : String) : VExpr := .app (.const ``String.ofList []) (templCharsWith slotPf s)

def litValQ (s : String) : VDefVal := { name := litNameQ s, uvars := 0, type := strTy, value := templQ s }

def litRuleQ (s : String) : VDefEq :=
  { uvars := 0, lhs := .const (litNameQ s) [], rhs := strCQ s, type := strTy }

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

def NewNotLit (env env' : VEnv) : Prop :=
  ∀ c, (env'.constants c).isSome → env.constants c = none → IsLitNameG c = false

end Soulgem.Spec
