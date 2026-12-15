import Reach.Transfer

/-! # The stand-in table agrees with the direct definitions

`toExprK`, `litC?` and `IsLitStep` are derived from one table (`standIns`). This file states the
three functions directly (`isLitStep01`, `litC01?`, `toExprK01`) and proves the derived ones equal
to them: `litC?` and `IsLitStep` on every input, and `toExprK` on every term with no π constant
(`NoPi`, which every log term satisfies, since no log name has the root `_litj`).
`toExprK_pi_differs` shows the restriction is needed: a full π application reads back as a projection. -/
namespace Soulgem.SpecK.K4
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer

/-- `IsLitStep` stated directly: the four literal roots. -/
def isLitStep01 (x : Name) : Bool :=
  match rootP x with
  | some r => r == "_lit" || r == "_litq" || r == "_litv" || r == "_litp"
  | none => false

/-- `litC?` stated directly: a string literal's constant at no levels. -/
def litC01? (c : Name) (us : List VLevel) : Option String :=
  match us with
  | [] => match c with
    | .str (.str .anonymous "_lit") s => some s
    | .str (.str .anonymous "_litq") s => some s
    | .str (.str .anonymous "_litv") s => some s
    | _ => none
  | _ :: _ => none

/-- `toExprK` stated directly, with no π constants. -/
def toExprK01 (small : Name → Bool) : VExpr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort (toLevelK u)
  | .const (.str (.str .anonymous "_lit") s) [] => .lit (.strVal s)
  | .const (.str (.str .anonymous "_litq") s) [] => .lit (.strVal s)
  | .const (.str (.str .anonymous "_litv") s) [] => .lit (.strVal s)
  | .const c us => .const c ((unpadV small c us).map toLevelK)
  | .app f a => .app (toExprK01 small f) (toExprK01 small a)
  | .lam t b => .lam `_ (toExprK01 small t) (toExprK01 small b) .default
  | .forallE t b => .forallE `_ (toExprK01 small t) (toExprK01 small b) .default

theorem standInOf?_none {r : String} (h1 : r ≠ "_lit") (h2 : r ≠ "_litq") (h3 : r ≠ "_litv") (h4 : r ≠ "_litp")
    (h5 : r ≠ "_litj") : standInOf? r = none := by
  have e : ∀ t : String, t ≠ r → (t == r) = false := fun t h => by simp [h]
  simp only [standInOf?, standIns, List.find?, e _ (Ne.symm h1), e _ (Ne.symm h2), e _ (Ne.symm h3),
    e _ (Ne.symm h4), e _ (Ne.symm h5)]

theorem isLitStep_eq : IsLitStep = isLitStep01 := by
  funext x
  unfold IsLitStep isLitStep01
  cases rootP x with
  | none => rfl
  | some r =>
    by_cases h1 : r = "_lit"
    · subst h1; rfl
    by_cases h2 : r = "_litq"
    · subst h2; rfl
    by_cases h3 : r = "_litv"
    · subst h3; rfl
    by_cases h4 : r = "_litp"
    · subst h4; rfl
    by_cases h5 : r = "_litj"
    · subst h5; rfl
    simp only [standInOf?_none h1 h2 h3 h4 h5]
    simp [h1, h2, h3, h4]

theorem litC?_eq (c : Name) (us : List VLevel) : litC? c us = litC01? c us := by
  match us, c with
  | [], .str (.str .anonymous r) s =>
    by_cases h1 : r = "_lit"
    · subst h1; rfl
    by_cases h2 : r = "_litq"
    · subst h2; rfl
    by_cases h3 : r = "_litv"
    · subst h3; rfl
    by_cases h4 : r = "_litp"
    · subst h4; rfl
    by_cases h5 : r = "_litj"
    · subst h5; rfl
    simp only [litC?, standInOf?_none h1 h2 h3 h4 h5]
    simp [litC01?, h1, h2, h3]
  | _ :: _, _ => rfl
  | [], .anonymous => rfl
  | [], .num _ _ => rfl
  | [], .str .anonymous _ => rfl
  | [], .str (.num _ _) _ => rfl
  | [], .str (.str (.str _ _) _) _ => rfl
  | [], .str (.str (.num _ _) _) _ => rfl

theorem toExprK01_const (sm : Name → Bool) (c : Name) (us : List VLevel) :
    toExprK01 sm (.const c us) = match litC01? c us with
      | some s => .lit (.strVal s)
      | none => .const c ((unpadV sm c us).map toLevelK) := by
  rw [toExprK01.eq_def]
  split <;> rename_i heq <;> cases heq
  all_goals first
    | rfl
    | (have e : litC01? c us = none := by
         unfold litC01?
         split
         · split <;> simp_all
         · rfl
       rw [e])

/-- No constant of the term decodes as a π name. -/
def NoPi : VExpr → Prop
  | .const c _ => piDecode? c = none
  | .app f a => NoPi f ∧ NoPi a
  | .lam t b => NoPi t ∧ NoPi b
  | .forallE t b => NoPi t ∧ NoPi b
  | _ => True

theorem constArity?_noPi : ∀ {f : VExpr} {c : Name} {n : Nat}, NoPi f → constArity? f = some (c, n) →
    piDecode? c = none
  | .const _ _, _, _, h, he => by cases he; exact h
  | .app f _, c, n, h, he => by
    simp only [constArity?, Option.map_eq_some_iff] at he
    obtain ⟨⟨c', n'⟩, hf, hp⟩ := he
    cases hp
    exact constArity?_noPi h.1 hf
  | .bvar _, _, _, _, he => by cases he
  | .sort _, _, _, _, he => by cases he
  | .lam _ _, _, _, _, he => by cases he
  | .forallE _ _, _, _, _, he => by cases he

theorem piHead?_noPi {f : VExpr} (h : NoPi f) : piHead? f = none := by
  unfold piHead?
  split
  · next c n hf => rw [constArity?_noPi h hf]
  · rfl

/-- `toExprK` equals `toExprK01` on every term with no π constant. -/
theorem toExprK_eq (sm : Name → Bool) : ∀ {e : VExpr}, NoPi e → toExprK sm e = toExprK01 sm e
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const c us, _ => by rw [toExprK01_const, ← litC?_eq]; rfl
  | .app f a, h => by
    simp only [toExprK, piHead?_noPi h.1, toExprK_eq sm h.1, toExprK_eq sm h.2]
    rfl
  | .lam t b, h => by simp only [toExprK, toExprK_eq sm h.1, toExprK_eq sm h.2]; rfl
  | .forallE t b, h => by simp only [toExprK, toExprK_eq sm h.1, toExprK_eq sm h.2]; rfl

/-- The restriction is needed: `π₀ Type P c` (`S`'s hidden projection at `S.{2}`) reads back as `proj S 0 c`, where
`toExprK01` reads an application of the constant. -/
def piS0 : VExpr := .app (.app (.app (.const (piName `S 2 0) [.succ (.succ .zero)]) (.sort (.succ .zero)))
  (.const `P [])) (.const `c [])
theorem toExprK_pi_differs :
    (match toExprK (fun _ => false) piS0 with | .proj `S 0 (.const `c []) => true | _ => false) = true ∧
    (match toExprK01 (fun _ => false) piS0 with | .app _ (.const `c []) => true | _ => false) = true := by
  decide +kernel

/-- The four families read back as literals or a constant: `_lit`, `_litq`, `_litv` as literals,
  `_litp` as a constant. -/
theorem four_families :
    [litC? (.str (.str .anonymous "_lit") "a") [], litC? (.str (.str .anonymous "_litq") "a") [],
      litC? (.str (.str .anonymous "_litv") "a") []].map Option.isSome = [true, true, true] ∧
    (litC? (.str (.str .anonymous "_litp") "a") []).isNone = true := by decide

end Soulgem.SpecK.K4
#print axioms Soulgem.SpecK.K4.isLitStep_eq
#print axioms Soulgem.SpecK.K4.litC?_eq
#print axioms Soulgem.SpecK.K4.toExprK_eq
#print axioms Soulgem.SpecK.K4.toExprK_pi_differs
#print axioms Soulgem.SpecK.K4.four_families
