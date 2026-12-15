import Soulgem.SpecK.OfNatCore
import Soulgem.SpecK.Sound
/-!
# The kernel's string-literal expansion equals the template (`strB s ≡ templ s`)

The kernel expands a string literal to `String.ofList [Char.ofNat c₁, ...]` (`strB`, inductive.cpp
`string_lit_to_constructor`); Spec_K's literal equation reads the template `templ s` (Spec/Lit.lean), through
`strC s`, the expansion with the template's characters in place of `Char.ofNat c`. `strC_defeq_templ` (Templ.lean)
proves `strC s ≡ templ s` under `TemplCore`. This file proves `strB s ≡ templ s` under `OfNatCore` (OfNatCore.lean):
`TemplCore` and the pins of `Char.ofNat`'s reduction at a code point, generated from Init. Inside the input
policy P the log's Prelude declarations are B's, so `OfNatCore` holds once `Char.ofNat` and its closure are declared.

The character step `ofNat_defeq_templChar` follows the kernel's reduction: `Char.ofNat n` unfolds to a `dite` on
`Nat.isValidChar n` (`bodyN`); the instance decides `true` at a code point (three `Nat.ble` steps); `dite`'s
`Bool.casesOn` takes the valid branch, `Char.ofNatAux n h`, which unfolds to `Char.mk ⟨BitVec.ofNatLT n _⟩ h`; that value
is the template's `⟨BitVec.ofFin ⟨n, _⟩⟩` (a certified row), and the proofs agree by proof irrelevance. The generic
parts are OfNatCore's certified questions at variables (no numeral above 32 in a question); the numerals enter by
substitution (`instNC`), each step normalised by `onorm`.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.BlockModel
open Soulgem.SpecK.NatOps hiding natTy

noncomputable section
set_option maxRecDepth 100000

theorem strCore_ofNatEnv : StrCore ofNatEnv := by
  have h : strCoreConsts.all (constB ofNatEnv) = true := by decide +kernel
  exact fun p hp => constB_sound (List.all_eq_true.mp h p hp)


theorem natB_liftN (m n k : Nat) : VExpr.liftN n (natB m) k = natB m := (natB_closed m).liftN_eq (Nat.zero_le _)

/-- `Char.ofNat`'s body (its pinned equation's right side under the binder). -/
def bodyN : VExpr :=
  diteV (ivcV (.bvar 0)) (instK (.bvar 0) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) (tV (.bvar 0)) (eV (.bvar 0))

/-- `Char.ofNatAux`'s body under its two binders `[h, n]`. -/
def body2 : VExpr :=
  appN (.const ``Char.mk []) [.app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 1) (privV (.bvar 1) (.bvar 0))), .bvar 0]

/-- One normal form for the statements below: the term builders unfolded, `inst` and `liftN` pushed to the leaves,
numerals closed. Two statements are compared by normalising both. -/
macro "onorm" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| try simp only [bodyN, body2, bodyO, diteV, csV, motiveV,
  reflectsV, decideV, reflDecV, tV, eV, auxV, privV, ivcV, notV, decTV, instK, decK, decLtV, orK, orP, andP, orB, andB,
  ltV, ofNatV, csB, rtB, VExpr.lift, natBleV, natSuccV, dfltV, dvalV, ofNatLTV, uvalT, uvalAt, uvalB, charAt, charMkTy, hpowK, falseV,
  trueV, boolT, boolV, charTy, natTy, u32Ty, templBnd, uCtx, appN, List.foldl, VExpr.inst, VExpr.liftN,
  VExpr.instVar_zero, VExpr.instVar_succ, VExpr.instVar_upper, VExpr.instVar_lower, natB_inst, natB_liftN,
  liftVar_base', liftVar_zero, liftVar_succ, Nat.reduceAdd, Nat.zero_add, ↓reduceIte] $[$loc]?)

macro "osimpa " t:term : tactic => `(tactic| (have h := $t; onorm at h ⊢; exact h))

/-! ## Transfer, weakening and congruence at `ofNatEnv` -/

theorem up {Γ : List VExpr} {e₁ e₂ A : VExpr} (h : templEnv.IsDefEq 0 Γ e₁ e₂ A) : ofNatEnv.IsDefEq 0 Γ e₁ e₂ A :=
  h.mono templEnv_le_ofNat

theorem weakE {Γ : List VExpr} {e₁ e₂ A : VExpr} (h : ofNatEnv.IsDefEq 0 [] e₁ e₂ A) : ofNatEnv.IsDefEq 0 Γ e₁ e₂ A :=
  IsDefEq.weak0C ofNatEnv_closed h

theorem cong2E {Γ : List VExpr} {F A S a a' b b' : VExpr} (hF : ofNatEnv.HasType 0 Γ F (.forallE A (.forallE A S)))
    (cA : A.ClosedN) (cS : S.ClosedN) (ha : ofNatEnv.IsDefEq 0 Γ a a' A) (hb : ofNatEnv.IsDefEq 0 Γ b b' A) :
    ofNatEnv.IsDefEq 0 Γ (.app (.app F a) b) (.app (.app F a') b') S := by
  have h1 := VEnv.IsDefEq.appDF hF ha
  simp only [VExpr.inst, inst_closed cA, inst_closed cS] at h1
  have h2 := VEnv.IsDefEq.appDF h1 hb
  rwa [inst_closed cS] at h2

theorem cong1E {Γ : List VExpr} {F A S a a' : VExpr} (hF : ofNatEnv.HasType 0 Γ F (.forallE A S)) (cS : S.ClosedN)
    (ha : ofNatEnv.IsDefEq 0 Γ a a' A) : ofNatEnv.IsDefEq 0 Γ (.app F a) (.app F a') S := by
  have h1 := VEnv.IsDefEq.appDF hF ha
  rwa [inst_closed cS] at h1

/-- Four `Nat` variables substituted, outermost first. -/
theorem inst4 {e₁ e₂ T a b c d : VExpr} (ha : ofNatEnv.HasType 0 [] a natTy) (hb : ofNatEnv.HasType 0 [] b natTy)
    (hc : ofNatEnv.HasType 0 [] c natTy) (hd : ofNatEnv.HasType 0 [] d natTy) (h : ofNatEnv.IsDefEq 0 [natTy, natTy, natTy, natTy] e₁ e₂ T) :
    ofNatEnv.IsDefEq 0 [] ((((e₁.inst a 3).inst b 2).inst c 1).inst d) ((((e₂.inst a 3).inst b 2).inst c 1).inst d)
      ((((T.inst a 3).inst b 2).inst c 1).inst d) :=
  IsDefEq.instNC ofNatEnv_closed hd .zero <| IsDefEq.instNC ofNatEnv_closed hc (.succ .zero) <|
    IsDefEq.instNC ofNatEnv_closed hb (.succ (.succ .zero)) <|
      IsDefEq.instNC ofNatEnv_closed ha (.succ (.succ (.succ .zero))) h

/-! ## The certified answers (OfNatQ.lean's questions, by index) -/

theorem o_inst : ofNatEnv.HasType 0 [natTy, natTy, natTy, natTy] (instK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1))
    (decTV (orK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1))) := typ_sound q_t0
theorem o_t : ofNatEnv.HasType 0 [natTy] (tV (.bvar 0)) (.forallE (ivcV (.bvar 0)) charTy) := typ_sound q_t1
theorem o_ivc : ofNatEnv.HasType 0 [natTy] (ivcV (.bvar 0)) (.sort .zero) := typ_sound q_t2
theorem o_not : ofNatEnv.HasType 0 [natTy] (notV (ivcV (.bvar 0))) (.sort .zero) := typ_sound q_t3
theorem o_dval : ofNatEnv.HasType 0 [] dvalV u32Ty := typ_sound q_t4
theorem o_p2 : ofNatEnv.HasType 0 [] (.const `Char.ofNat._proof_2 [])
    (orK (.app (.const ``UInt32.toNat []) dvalV) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) := typ_sound q_t5
theorem o_tn : ofNatEnv.HasType 0 [] (.app (.const ``UInt32.toNat []) dvalV) natTy := typ_sound q_t6
theorem o_dec : ofNatEnv.HasType 0 [] (.const ``Decidable []) (.forallE (.sort .zero) (.sort (.succ .zero))) := typ_sound q_t8
theorem o_decide : ofNatEnv.HasType 0 [] (.const ``Decidable.decide []) (.forallE (.sort .zero) (.forallE (decTV (.bvar 0)) boolT)) :=
  typ_sound q_t9
theorem o_uval : ofNatEnv.HasType 0 [ltV (.bvar 1) hpowK, ivcV (.bvar 0), natTy]
    (.app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 2) (.bvar 0))) u32Ty := typ_sound q_t11
theorem o_priv : ofNatEnv.HasType 0 [ivcV (.bvar 0), natTy] (privV (.bvar 1) (.bvar 0)) (ltV (.bvar 1) (.const ``UInt32.size [])) :=
  typ_sound q_t12
theorem o_dite : ofNatEnv.HasType 0 [.forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy]
    (diteV (ivcV (.bvar 2)) (.bvar 1) (tV (.bvar 2)) (.bvar 0)) charTy := typ_sound q_t13
theorem o_or : ofNatEnv.HasType 0 [] (.const ``Bool.or []) (.forallE boolT (.forallE boolT boolT)) := typ_sound q_t14
theorem o_and : ofNatEnv.HasType 0 [] (.const ``Bool.and []) (.forallE boolT (.forallE boolT boolT)) := typ_sound q_t15
theorem o_bool : ofNatEnv.HasType 0 [] boolT (.sort (.succ .zero)) := typ_sound q_t18
theorem o_uivc : ofNatEnv.HasType 0 [] (.const ``UInt32.isValidChar []) (.forallE u32Ty (.sort .zero)) := typ_sound q_t19

theorem o_dg : ofNatEnv.IsDefEq 0 [.forallE (notV (.bvar 2)) charTy, .forallE (.bvar 1) charTy, decTV (.bvar 0), .sort .zero]
    (diteV (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
    (.app (csV (.bvar 3) (decideV (.bvar 3) (.bvar 2)) (.bvar 0) (.bvar 1)) (reflDecV (.bvar 3) (.bvar 2))) charTy :=
  row_sound q_r0
theorem o_cs : ofNatEnv.IsDefEq 0 [boolT, .forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy] csB csB
    (.forallE rtB charTy) := row_sound q_r1
theorem o_fam : ofNatEnv.IsDefEq 0 [boolT, .forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy]
    (.forallE rtB charTy) (.forallE rtB charTy) (.sort (.imax .zero (.succ .zero))) := row_sound q_r2
theorem o_rt : ofNatEnv.IsDefEq 0 [boolT, .forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy] rtB rtB
    (.sort .zero) := row_sound q_r3
theorem o_refl : ofNatEnv.IsDefEq 0 [.forallE (notV (ivcV (.bvar 1))) charTy, decTV (ivcV (.bvar 0)), natTy]
    (reflDecV (ivcV (.bvar 2)) (.bvar 1)) (reflDecV (ivcV (.bvar 2)) (.bvar 1))
    (reflectsV (decideV (ivcV (.bvar 2)) (.bvar 1)) (ivcV (.bvar 2))) := row_sound q_r4
theorem o_iota : ofNatEnv.IsDefEq 0 [reflectsV trueV (ivcV (.bvar 2)), .forallE (notV (ivcV (.bvar 1))) charTy,
    decTV (ivcV (.bvar 0)), natTy]
    (.app (csV (ivcV (.bvar 3)) trueV (.bvar 1) (tV (.bvar 3))) (.bvar 0)) (auxV (.bvar 3) (.bvar 0)) charTy :=
  row_sound q_r5
theorem o_rprop : ofNatEnv.IsDefEq 0 [reflectsV trueV (ivcV (.bvar 0)), natTy] (.bvar 0) (.bvar 0) (ivcV (.bvar 1)) :=
  row_sound q_r6
theorem o_rdec : ofNatEnv.IsDefEq 0 [natTy, natTy, natTy, natTy]
    (decideV (orK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1)) (instK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1)))
    (decK (.bvar 0) (.bvar 3) (.bvar 2) (.bvar 1)) boolT := row_sound q_r7
theorem o_orT : ofNatEnv.IsDefEq 0 [boolT] (orB trueV (.bvar 0)) trueV boolT := row_sound q_r8
theorem o_orF : ofNatEnv.IsDefEq 0 [boolT] (orB falseV (.bvar 0)) (.bvar 0) boolT := row_sound q_r9
theorem o_andT : ofNatEnv.IsDefEq 0 [boolT] (andB trueV (.bvar 0)) (.bvar 0) boolT := row_sound q_r10
theorem o_uivcR : ofNatEnv.IsDefEq 0 [u32Ty] (.app (.const ``UInt32.isValidChar []) (.bvar 0))
    (ivcV (.app (.const ``UInt32.toNat []) (.bvar 0))) (.sort .zero) := row_sound q_r11
theorem o_bv : ofNatEnv.IsDefEq 0 [ltV (.bvar 0) hpowK, natTy] (.app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 1) (.bvar 0)))
    (uvalT (.bvar 1) (.bvar 0)) u32Ty := row_sound q_r12
theorem o_toNat : ofNatEnv.IsDefEq 0 [ltV (.bvar 1) hpowK, ivcV (.bvar 0), natTy]
    (.app (.const ``UInt32.toNat []) (.app (.const ``UInt32.ofBitVec []) (ofNatLTV (.bvar 2) (.bvar 0)))) (.bvar 2) natTy :=
  row_sound q_r13
theorem o_hpow : ofNatEnv.IsDefEq 0 [] hpowK templBnd natTy := row_sound q_r14

/-! ## The pinned equations read here -/

theorem ofNat_unfold : ofNatEnv.IsDefEq 0 [] (.const ``Char.ofNat []) (.lam natTy bodyN) (.forallE natTy charTy) :=
  VEnv.IsDefEq.extra (ls := [])
    (ofNat_rule (n := ``Char.ofNat) (d := ⟨0, .const ``Char.ofNat [], .lam natTy bodyN, .forallE natTy charTy⟩)
      (by decide +kernel)) (by simp) rfl

theorem aux_unfold : ofNatEnv.IsDefEq 0 [] (.const ``Char.ofNatAux []) (.lam natTy (.lam (ivcV (.bvar 0)) body2))
    (.forallE natTy (.forallE (ivcV (.bvar 0)) charTy)) :=
  VEnv.IsDefEq.extra (ls := [])
    (ofNat_rule (n := ``Char.ofNatAux) (d := ⟨0, .const ``Char.ofNatAux [], .lam natTy (.lam (ivcV (.bvar 0)) body2),
      .forallE natTy (.forallE (ivcV (.bvar 0)) charTy)⟩) (by decide +kernel)) (by simp) rfl

theorem size_unfold : ofNatEnv.IsDefEq 0 [] (.const ``UInt32.size []) (ofNatV (natB 4294967296)) natTy :=
  VEnv.IsDefEq.extra (ls := [])
    (ofNat_rule (n := ``UInt32.size) (d := ⟨0, .const ``UInt32.size [], ofNatV (natB 4294967296), natTy⟩)
      (by decide +kernel)) (by simp) rfl

/-! ## Numerals and `Nat.isValidChar` -/

theorem natB_tyE (n : Nat) : ofNatEnv.HasType 0 [] (natB n) natTy := up (natB_ty n)

theorem ble_eq (a b : Nat) : templEnv.IsDefEq 0 [] (natBleV (natB a) (natB b)) (boolV (decide (a ≤ b))) boolT := by
  have := natStep_derivable (U := 0) (Γ := []) natCore_templEnv natIn_templEnv (.ble a b)
    (by show NatStep.fam (.ble 0 0) ∈ structuralFams; decide)
  simp only [NatStep.lhsB, NatStep.rhsB, NatStep.ty] at this
  exact this

theorem succ_ofN (k : Nat) : templEnv.IsDefEq 0 [] (natSuccV (ofNatV (natB k))) (natB (k + 1)) natTy :=
  (VEnv.IsDefEq.appDF (natSucc_hasType natIn_templEnv []) (ofN_eq k)).trans (natB_succ natIn_templEnv k)

theorem size_eq : ofNatEnv.IsDefEq 0 [] (.const ``UInt32.size []) hpowK natTy := by
  have h : templEnv.IsDefEq 0 [] (ofNatV (natB 4294967296)) templBnd natTy := (ofN_eq _).trans bnd_eq.symm
  exact size_unfold.trans ((up h).trans o_hpow.symm)

/-- `Nat.isValidChar`'s body with numerals through `OfNat.ofNat`, under a binder of any context. -/
theorem bodyO_tyG (Γ : List VExpr) : ofNatEnv.HasType 0 (natTy :: Γ) bodyO (.sort .zero) := by
  have hy : ofNatEnv.HasType 0 (natTy :: Γ) (.bvar 0) natTy := .bvar .zero
  have hk (n : Nat) : ofNatEnv.HasType 0 (natTy :: Γ) (ofNatV (natB n)) natTy := weakE (up (ofN_eq n)).hasType.1
  have lt := weakE (Γ := natTy :: Γ) (up t_ltF)
  exact cong2E (weakE (up t_orF)) (by trivial) (by trivial)
    (cong2E lt (by trivial) (by trivial) hy (hk 0xd800))
    (cong2E (weakE (up t_andF)) (by trivial) (by trivial)
      (cong2E lt (by trivial) (by trivial) (hk 0xdfff) hy) (cong2E lt (by trivial) (by trivial) hy (hk 0x110000)))

theorem ivc_bodyO {Γ : List VExpr} {x : VExpr} (hx : ofNatEnv.HasType 0 Γ x natTy) :
    ofNatEnv.IsDefEq 0 Γ (ivcV x) (bodyO.inst x) (.sort .zero) :=
  (VEnv.IsDefEq.appDF (weakE (up ivc_unfold)) hx).trans (VEnv.IsDefEq.beta (bodyO_tyG Γ) hx)

/-! ## `Char.ofNat`'s body is typed -/

theorem inst_open : ofNatEnv.HasType 0 [natTy] (instK (.bvar 0) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
    (decTV (ivcV (.bvar 0))) := by
  have h3 := IsDefEq.instNC ofNatEnv_closed (natB_tyE 0x110000) (.succ .zero) <|
    IsDefEq.instNC ofNatEnv_closed (natB_tyE 0xdfff) (.succ (.succ .zero)) <|
      IsDefEq.instNC ofNatEnv_closed (natB_tyE 0xd800) (.succ (.succ (.succ .zero))) o_inst
  have hc := cong1E (weakE (Γ := [natTy]) o_dec) (by trivial) (ivc_bodyO (Γ := [natTy]) (.bvar .zero))
  have h4 := VEnv.IsDefEq.defeqDF (by osimpa hc.symm :
    ofNatEnv.IsDefEq 0 [natTy] (decTV (orK (.bvar 0) (natB 0xd800) (natB 0xdfff) (natB 0x110000))) (decTV (ivcV (.bvar 0)))
      (.sort (.succ .zero))) (by osimpa h3)
  exact h4

theorem dflt_ty : ofNatEnv.HasType 0 [] dfltV charTy := by
  have m1 : ofNatEnv.HasType 0 [] (.app (.const ``Char.mk []) dvalV)
      (.forallE (.app (.const ``UInt32.isValidChar []) dvalV) charTy) := by osimpa (VEnv.HasType.app (up t_mk) o_dval)
  have hu := IsDefEq.instNC ofNatEnv_closed o_dval .zero o_uivcR
  have hi := ivc_bodyO (Γ := []) o_tn
  have hc : ofNatEnv.IsDefEq 0 [] (orK (.app (.const ``UInt32.toNat []) dvalV) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
      (.app (.const ``UInt32.isValidChar []) dvalV) (.sort .zero) := by
    have h := (hi.symm.trans (by osimpa hu.symm : ofNatEnv.IsDefEq 0 [] (ivcV (.app (.const ``UInt32.toNat []) dvalV))
      (.app (.const ``UInt32.isValidChar []) dvalV) (.sort .zero)))
    osimpa h
  osimpa (VEnv.HasType.app m1 (VEnv.IsDefEq.defeqDF hc o_p2))

theorem e_open : ofNatEnv.HasType 0 [natTy] (eV (.bvar 0)) (.forallE (notV (ivcV (.bvar 0))) charTy) :=
  VEnv.IsDefEq.lamDF o_not (weakE dflt_ty)

theorem bodyN_ty : ofNatEnv.HasType 0 [natTy] bodyN charTy := by
  have h1 := IsDefEq.instNC ofNatEnv_closed inst_open (.succ .zero) o_dite
  onorm at h1
  have he := e_open
  onorm at he
  have h2 := IsDefEq.instNC ofNatEnv_closed he .zero h1
  osimpa h2

/-! ## One character -/

/-- The kernel's character `Char.ofNat n` equals the template's at every code point a `String` holds. -/
theorem ofNat_defeq_templChar {n : Nat} (hv : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    ofNatEnv.IsDefEq 0 [] (.app (.const ``Char.ofNat []) (natB n)) (templChar n) charTy := by
  have hn := natB_tyE n
  -- the closed parts: the proposition, the instance, the branches
  have hcC : ofNatEnv.HasType 0 [] (ivcV (natB n)) (.sort .zero) := by osimpa (IsDefEq.instNC ofNatEnv_closed hn .zero o_ivc)
  have hiC : ofNatEnv.HasType 0 [] (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) (decTV (ivcV (natB n))) := by
    osimpa (IsDefEq.instNC ofNatEnv_closed hn .zero inst_open)
  have htC : ofNatEnv.HasType 0 [] (tV (natB n)) (.forallE (ivcV (natB n)) charTy) := by
    osimpa (IsDefEq.instNC ofNatEnv_closed hn .zero o_t)
  have heC : ofNatEnv.HasType 0 [] (eV (natB n)) (.forallE (notV (ivcV (natB n))) charTy) := by
    osimpa (IsDefEq.instNC ofNatEnv_closed hn .zero e_open)
  have hiN := hiC; onorm at hiN
  have htN := htC; onorm at htN
  have heN := heC; onorm at heN
  -- step 1: `Char.ofNat n` unfolds to `dite` at `n`
  have s1 : ofNatEnv.IsDefEq 0 [] (.app (.const ``Char.ofNat []) (natB n))
      (diteV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) (tV (natB n)) (eV (natB n)))
      charTy := by
    osimpa ((VEnv.IsDefEq.appDF ofNat_unfold hn).trans (VEnv.IsDefEq.beta bodyN_ty hn))
  -- step 2: `dite` is `Bool.casesOn` of the decision applied to the reflected proof
  have g1 := IsDefEq.instNC ofNatEnv_closed hcC (.succ (.succ (.succ .zero))) o_dg
  onorm at g1
  have g2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ (.succ .zero)) g1
  onorm at g2
  have g3 := IsDefEq.instNC ofNatEnv_closed htN (.succ .zero) g2
  onorm at g3
  have g4 := IsDefEq.instNC ofNatEnv_closed heN .zero g3
  have s2 : ofNatEnv.IsDefEq 0 [] (diteV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
        (tV (natB n)) (eV (natB n)))
      (.app (csV (ivcV (natB n)) (decideV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)))
        (eV (natB n)) (tV (natB n))) (reflDecV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))))
      charTy := by osimpa g4
  -- step 3: the decision is `true`
  have dA : ofNatEnv.IsDefEq 0 [] (decideV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)))
      (decideV (orK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
        (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))) boolT := by
    have hcO : ofNatEnv.IsDefEq 0 [] (ivcV (natB n)) (orK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) (.sort .zero) := by
      osimpa (ivc_bodyO (Γ := []) hn)
    have m1 := VEnv.IsDefEq.appDF o_decide hcO
    onorm at m1
    osimpa (VEnv.IsDefEq.appDF m1 hiN)
  have dB : ofNatEnv.IsDefEq 0 [] (decideV (orK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
        (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)))
      (decK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) boolT := by
    osimpa (inst4 (natB_tyE 0xd800) (natB_tyE 0xdfff) (natB_tyE 0x110000) hn o_rdec)
  have bX := up ((cong2 t_bleF (by trivial) (by trivial) (natB_succ natIn_templEnv n) (ofN_eq 0xd800)).trans
    (ble_eq (n + 1) 0xd800))
  have bY := up ((cong2 t_bleF (by trivial) (by trivial) (succ_ofN 0xdfff) (VEnv.IsDefEq.hasType (natB_ty n)).1).trans
    (ble_eq (0xdfff + 1) n))
  have bZ := up ((cong2 t_bleF (by trivial) (by trivial) (natB_succ natIn_templEnv n) (ofN_eq 0x110000)).trans
    (ble_eq (n + 1) 0x110000))
  have dC : ofNatEnv.IsDefEq 0 [] (decK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000)) trueV boolT := by
    have hYZ := cong2E o_and (by trivial) (by trivial) bY bZ
    have hall := cong2E o_or (by trivial) (by trivial) bX hYZ
    rcases Nat.lt_or_ge n 0xd800 with h | h
    · have hw := (VEnv.IsDefEq.hasType hYZ).2
      have ht := IsDefEq.instNC ofNatEnv_closed hw .zero o_orT
      simp only [decide_eq_true (show n + 1 ≤ 0xd800 by omega)] at hall
      osimpa (hall.trans (by osimpa ht))
    · have h2 : 0xdfff + 1 ≤ n := by omega
      have h3 : n + 1 ≤ 0x110000 := by omega
      simp only [decide_eq_false (show ¬ n + 1 ≤ 0xd800 by omega), decide_eq_true h2, decide_eq_true h3] at hall
      have hw : ofNatEnv.HasType 0 [] (andB trueV trueV) boolT := by
        have h := (VEnv.IsDefEq.hasType hYZ).2
        simp only [decide_eq_true h2, decide_eq_true (show 57344 ≤ n by omega), decide_eq_true h3] at h
        osimpa h
      have hf := IsDefEq.instNC ofNatEnv_closed hw .zero o_orF
      have htv : ofNatEnv.HasType 0 [] trueV boolT := by
        have h := (VEnv.IsDefEq.hasType bZ).2
        simp only [decide_eq_true h3] at h
        osimpa h
      have ha := IsDefEq.instNC ofNatEnv_closed htv .zero o_andT
      osimpa (hall.trans ((by osimpa hf : ofNatEnv.IsDefEq 0 [] (orB falseV (andB trueV trueV)) (andB trueV trueV) boolT).trans
        (by osimpa ha)))
  have disc := dA.trans (dB.trans dC)
  -- step 4: `Bool.casesOn` at the decided discriminant, and the reflected proof at `true`
  have c1 := IsDefEq.instNC ofNatEnv_closed hn (.succ (.succ (.succ .zero))) o_cs
  onorm at c1
  have c2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ (.succ .zero)) c1
  onorm at c2
  have c3 := IsDefEq.instNC ofNatEnv_closed heN (.succ .zero) c2
  onorm at c3
  have f1 := IsDefEq.instNC ofNatEnv_closed hn (.succ (.succ (.succ .zero))) o_fam
  onorm at f1
  have f2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ (.succ .zero)) f1
  onorm at f2
  have f3 := IsDefEq.instNC ofNatEnv_closed heN (.succ .zero) f2
  onorm at f3
  have r1 := IsDefEq.instNC ofNatEnv_closed hn (.succ (.succ (.succ .zero))) o_rt
  onorm at r1
  have r2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ (.succ .zero)) r1
  onorm at r2
  have r3 := IsDefEq.instNC ofNatEnv_closed heN (.succ .zero) r2
  onorm at r3
  have p1 := IsDefEq.instNC ofNatEnv_closed hn (.succ (.succ .zero)) o_refl
  onorm at p1
  have p2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ .zero) p1
  onorm at p2
  have p3 := IsDefEq.instNC ofNatEnv_closed heN .zero p2
  onorm at p3
  have discN := disc; onorm at discN
  have hb := o_bool; onorm at hb
  have hc := congD hb c3 f3 discN
  onorm at hc
  have s4 := VEnv.IsDefEq.appDF hc p3
  have hrT := VEnv.IsDefEq.defeqDF (by
    have h := cong1 (C := .sort .zero) hb r3 discN
    onorm at h
    exact h) p3
  have i1 := IsDefEq.instNC ofNatEnv_closed hn (.succ (.succ (.succ .zero))) o_iota
  onorm at i1
  have i2 := IsDefEq.instNC ofNatEnv_closed hiN (.succ (.succ .zero)) i1
  onorm at i2
  have i3 := IsDefEq.instNC ofNatEnv_closed heN (.succ .zero) i2
  onorm at i3
  have i4 := IsDefEq.instNC ofNatEnv_closed hrT .zero i3
  have s34 := s4.trans (by onorm at i4 ⊢; exact i4)
  -- the reflected proof proves the proposition
  have q1 := IsDefEq.instNC ofNatEnv_closed hn (.succ .zero) o_rprop
  onorm at q1
  have hr := IsDefEq.instNC ofNatEnv_closed hrT .zero q1
  -- `r := Decidable.reflects_decide (Nat.isValidChar n) inst`
  let r := reflDecV (ivcV (natB n)) (instK (natB n) (natB 0xd800) (natB 0xdfff) (natB 0x110000))
  have hrI : ofNatEnv.HasType 0 [] r (ivcV (natB n)) := by osimpa hr
  have sA : ofNatEnv.IsDefEq 0 [] (.app (.const ``Char.ofNat []) (natB n)) (auxV (natB n) r) charTy := by
    have h := s1.trans s2
    onorm at h s34 ⊢
    exact h.trans s34
  -- step 5: `Char.ofNatAux n r` unfolds to `Char.mk ⟨BitVec.ofNatLT n _⟩ r`
  have hpr : ofNatEnv.HasType 0 [ivcV (.bvar 0), natTy] (privV (.bvar 1) (.bvar 0)) (ltV (.bvar 1) hpowK) :=
    VEnv.IsDefEq.defeqDF (cong2E (weakE (up t_ltF)) (by trivial) (by trivial) (.bvar (.succ .zero)) (weakE size_eq)) o_priv
  have hu2 := IsDefEq.instNC ofNatEnv_closed hpr .zero o_uval
  onorm at hu2
  have htn := IsDefEq.instNC ofNatEnv_closed hpr .zero o_toNat
  onorm at htn
  have hw := IsDefEq.weakRC ofNatEnv_closed (Γ := [u32Ty]) ⟨⟨⟩, trivial⟩ o_uivcR [ivcV (.bvar 0), natTy]
  have hui := IsDefEq.instNC ofNatEnv_closed hu2 .zero hw
  onorm at hui
  have hivc := cong1E (weakE (Γ := [ivcV (.bvar 0), natTy]) (up ivc_unfold).hasType.1) (by trivial) htn
  onorm at hivc
  have hh := VEnv.IsDefEq.defeqDF (hui.trans hivc).symm
    (.bvar .zero : ofNatEnv.HasType 0 [ivcV (.bvar 0), natTy] (.bvar 0) (ivcV (.bvar 1)))
  have mk1 := VEnv.HasType.app (weakE (Γ := [ivcV (.bvar 0), natTy]) (up t_mk)) hu2
  onorm at mk1 hh
  have hb2 : ofNatEnv.HasType 0 [ivcV (.bvar 0), natTy] body2 charTy := by osimpa (VEnv.HasType.app mk1 hh)
  have hL := VEnv.IsDefEq.lamDF o_ivc hb2
  have a1 := (VEnv.IsDefEq.appDF aux_unfold hn).trans (VEnv.IsDefEq.beta hL hn)
  onorm at a1
  have hrN := hrI; onorm at hrN
  have a2 := VEnv.IsDefEq.appDF a1 hrN
  have hb2' := IsDefEq.instNC ofNatEnv_closed hn (.succ .zero) hb2
  onorm at hb2'
  have a3 := VEnv.IsDefEq.beta hb2' hrN
  let pr := privV (natB n) r
  let u := VExpr.app (.const ``UInt32.ofBitVec []) (ofNatLTV (natB n) pr)
  have sB : ofNatEnv.IsDefEq 0 [] (auxV (natB n) r) (appN (.const ``Char.mk []) [u, r]) charTy := by
    have h := a2.trans a3
    onorm at h ⊢
    exact h
  -- step 6: the value is the template's, and the proofs agree
  have hprC : ofNatEnv.HasType 0 [] pr (ltV (natB n) hpowK) := by
    have h1 := IsDefEq.instNC ofNatEnv_closed hn (.succ .zero) hpr
    onorm at h1
    osimpa (IsDefEq.instNC ofNatEnv_closed hrN .zero h1)
  have hprN := hprC; onorm at hprN
  have bv := IsDefEq.instNC ofNatEnv_closed hprN .zero (by
    have h := IsDefEq.instNC ofNatEnv_closed hn (.succ .zero) o_bv
    onorm at h
    exact h)
  have hlt := cong2E (up t_ltF) (by trivial) (by trivial) hn (up bnd_ty)
  have hprT := VEnv.IsDefEq.defeqDF (cong2E (up t_ltF) (by trivial) (by trivial) hn o_hpow) hprC
  have hpT := up (lt_ty (a := n) bnd_ty (ble_bnd (by omega)))
  have hirr := VEnv.IsDefEq.proofIrrel hlt hprT hpT
  have tu := IsDefEq.instNC ofNatEnv_closed hn (.succ .zero) (up t_u)
  onorm at tu hlt hirr
  have huv := cong1 (C := u32Ty) hlt tu hirr
  have hu : ofNatEnv.IsDefEq 0 [] u (uvalAt (natB n) (templLe (natB (n + 1)) templBnd)) u32Ty := by
    onorm at bv huv ⊢
    exact bv.trans huv
  have ru : ofNatEnv.IsDefEq 0 [] (.app (.const ``UInt32.isValidChar []) (uvalAt (natB n) (templLe (natB (n + 1)) templBnd)))
      (ivcV (natB n)) (.sort .zero) := by
    have h := inst_uCtx (natB_ty n) (lt_ty (a := n) bnd_ty (ble_bnd (by omega))) r_u
    osimpa (up h)
  have hIV := (cong1E o_uivc (by trivial) hu).trans ru
  have hq := VEnv.IsDefEq.defeqDF (up (ivc_eq (natB_ty n))).symm (up (qTerm_ty hv))
  have hrq := VEnv.IsDefEq.proofIrrel (VEnv.IsDefEq.hasType hIV).1
    (VEnv.IsDefEq.defeqDF hIV.symm hrI) (VEnv.IsDefEq.defeqDF hIV.symm hq)
  have m1 := VEnv.IsDefEq.appDF (up t_mk) hu
  onorm at m1 hrq
  have m2 := VEnv.IsDefEq.appDF m1 hrq
  have sC : ofNatEnv.IsDefEq 0 [] (appN (.const ``Char.mk []) [u, r]) (templChar n) charTy := by
    rw [templChar_eq]
    onorm at m2 ⊢
    exact m2
  exact sA.trans (sB.trans sC)

/-! ## The list and the literal -/

theorem chars_defeq : ∀ cs : List Char,
    ofNatEnv.IsDefEq 0 []
      (cs.foldr (init := .app (.const ``List.nil [.zero]) (.const ``Char [])) fun c e =>
        .app (.app (.app (.const ``List.cons [.zero]) (.const ``Char [])) (.app (.const ``Char.ofNat []) (natB c.toNat))) e)
      (cs.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
        appN (.const ``List.cons [.zero]) [charTy, templChar c.toNat, e])
      lstTy
  | [] => strCore_nilChar strCore_ofNatEnv
  | c :: cs => .appDF (.appDF (strCore_consChar strCore_ofNatEnv) (ofNat_defeq_templChar (char_valid c)))
      (chars_defeq cs)

theorem strB_defeq_strC (s : String) : ofNatEnv.IsDefEq 0 [] (strB s) (strC s) strTy :=
  .appDF (strCore_ofList strCore_ofNatEnv) (chars_defeq s.toList)

/-- The kernel's expansion of a string literal equals Spec_K's template, in every environment holding
`OfNatCore`'s pins. -/
theorem strB_defeq_templ {env : VEnv} (h : OfNatCore env) (s : String) :
    env.IsDefEq 0 [] (strB s) (templ s) strTy :=
  ((strB_defeq_strC s).mono (ofNatEnv_le h)).trans (strC_defeq_templ h.1 s)

end
end Soulgem.SpecK
