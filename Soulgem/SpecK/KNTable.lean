module

public import Soulgem.SpecK.TemplOfNat
public import Soulgem.SpecK.NatOps.CertifyRun
public import Soulgem.SpecK.NatOps.WF.Div.Run
public import Soulgem.SpecK.NatOps.Bridge.DivLink
public import Soulgem.SpecK.NatOps.WF.Mod.Run
public import Soulgem.SpecK.NatOps.Bridge.ModLink
public import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
public import Soulgem.SpecK.NatOps.Bridge.ShiftRightLink
public import Soulgem.SpecK.NatOps.WF.Land.Run
public import Soulgem.SpecK.NatOps.Bridge.LandLink
public import Soulgem.SpecK.NatOps.WF.Lor.Run
public import Soulgem.SpecK.NatOps.Bridge.LorLink
public import Soulgem.SpecK.NatOps.WF.Xor.Run
public import Soulgem.SpecK.NatOps.Bridge.XorLink
public import Soulgem.SpecK.NatOps.WF.Gcd.Run
public import Soulgem.SpecK.NatOps.Bridge.GcdLink
public import Soulgem.SpecK.NatOps.OpBeqRun
public import Soulgem.SpecK.NatOps.Bridge.BeqLink
public import Soulgem.SpecK.NatOps.OpAddRun
public import Soulgem.SpecK.NatOps.Bridge.AddLink
public import Soulgem.SpecK.NatOps.OpMulRun
public import Soulgem.SpecK.NatOps.Bridge.MulLink
public import Soulgem.SpecK.NatOps.OpSubRun
public import Soulgem.SpecK.NatOps.Bridge.SubLink
public import Soulgem.SpecK.NatOps.OpPowRun
public import Soulgem.SpecK.NatOps.Bridge.PowLink
public import Soulgem.SpecK.NatOps.OpBleRun
public import Soulgem.SpecK.NatOps.Bridge.BleLink
public import Soulgem.SpecK.NatOps.OpShlRun
public import Soulgem.SpecK.NatOps.Bridge.ShlLink
import all Init.Control.State
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # The required direction at each keyed site, as stated theorems -/
namespace Soulgem.SpecK.KNTable
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK
open Soulgem.SpecK.NatOps hiding natTy

theorem n1_lit_type {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn kp env) (n : Nat) :
    env.HasType U Γ (natB n) natTy :=
  natB_hasType hN n

theorem n2_succ {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn kp env) (n : Nat) :
    env.IsDefEq U Γ (natSuccV (natB n)) (natB (n + 1)) natTy :=
  natB_succ hN n

theorem n2_unary {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn kp env) (n : Nat) :
    env.IsDefEq U Γ (natB n) (Nat.repeat natSuccV n natZeroV) natTy :=
  natB_defeq_unary hN n

theorem n3_beq {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Beq.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.beq a b).lhsB (NatStep.beq a b).rhsB (NatStep.beq a b).ty :=
  beq_step (Soulgem.SpecK.NatOps.Bridge.Beq.O1.beq_core_anyOrder hA hle hsub) hN a b

theorem n3_add {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Add.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.add a b).lhsB (NatStep.add a b).rhsB (NatStep.add a b).ty :=
  add_step (Soulgem.SpecK.NatOps.Bridge.Add.O1.add_core_anyOrder hA hle hsub) hN a b

theorem n3_mul {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Mul.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mul a b).lhsB (NatStep.mul a b).rhsB (NatStep.mul a b).ty :=
  mul_step (Soulgem.SpecK.NatOps.Bridge.Mul.O1.mul_core_anyOrder hA hle hsub) hN a b

theorem n3_sub {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Sub.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.sub a b).lhsB (NatStep.sub a b).rhsB (NatStep.sub a b).ty :=
  sub_step (Soulgem.SpecK.NatOps.Bridge.Sub.O1.sub_core_anyOrder hA hle hsub) hN a b

theorem n3_pow {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Pow.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.pow a b).lhsB (NatStep.pow a b).rhsB (NatStep.pow a b).ty :=
  pow_step (Soulgem.SpecK.NatOps.Bridge.Pow.O1.pow_core_anyOrder hA hle hsub) hN a b

theorem n3_ble {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Ble.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  ble_step (Soulgem.SpecK.NatOps.Bridge.Ble.O1.ble_core_anyOrder hA hle hsub) hN a b

theorem n3_shl {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Shl.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  shl_step (Soulgem.SpecK.NatOps.Bridge.Shl.O1.shl_core_anyOrder hA hle hsub) hN a b

theorem n3_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn kp env) (q : NatStep) (hF : q.fam.Facts env) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN hF

/-! The well-founded operations, in the structural cells' form. -/

theorem n3_div {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Div.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.div a b).lhsB (NatStep.div a b).rhsB (NatStep.div a b).ty :=
  Op.div_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Div.O1.div_core_bridge hA hle hsub) hN a b

theorem n3_mod {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Mod.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mod a b).lhsB (NatStep.mod a b).rhsB (NatStep.mod a b).ty :=
  Op.mod_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Mod.O1.mod_core_bridge hA hle hsub) hN a b

theorem n3_shr {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shr a b).lhsB (NatStep.shr a b).rhsB (NatStep.shr a b).ty :=
  Op.shiftRight_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1.shiftRight_core_bridge hA hle hsub) hN a b

theorem n3_land {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Land.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.land a b).lhsB (NatStep.land a b).rhsB (NatStep.land a b).ty :=
  Op.land_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Land.O1.land_core_bridge hA hle hsub) hN a b

theorem n3_lor {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Lor.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.lor a b).lhsB (NatStep.lor a b).rhsB (NatStep.lor a b).ty :=
  Op.lor_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Lor.O1.lor_core_bridge hA hle hsub) hN a b

theorem n3_xor {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Xor.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.xor a b).lhsB (NatStep.xor a b).rhsB (NatStep.xor a b).ty :=
  Op.xor_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Xor.O1.xor_core_bridge hA hle hsub) hN a b

theorem n3_gcd {kp : Soulgem.Spec.KProfile} {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK KMode.k436 Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Gcd.O1.zE, j ∈ E) (hN : NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.gcd a b).lhsB (NatStep.gcd a b).rhsB (NatStep.gcd a b).ty :=
  Op.gcd_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Gcd.O1.gcd_core_bridge hA hle hsub) hN a b

theorem s1_lit_intro {env : VEnv} (hT : TemplCore0 env) (s : String) : DefWF env (litVal s) :=
  templ_hasType hT s

theorem s2_strC {env : VEnv} (hT : TemplCore env) (s : String) : env.IsDefEq 0 [] (strC s) (templ s) strTy :=
  strC_defeq_templ hT.has s

theorem s2_strB {env : VEnv} (h : OfNatCore env) (s : String) : env.IsDefEq 0 [] (strB s) (templ s) strTy :=
  strB_defeq_templ h s

theorem lit_defeq_strB {env : VEnv} {s : String} (h : OfNatCore env) (hr : env.defeqs (litRule s)) :
    env.IsDefEq 0 [] (.const (litName s) []) (strB s) strTy := by
  have hC := strC_defeq_templ h.1 s
  have hid : (strC s).instL [] = strC s := (VEnv.IsDefEq.levelWF hC trivial).1.instL_id
  have e := VEnv.IsDefEq.extra (Γ := []) (uvars := 0) (ls := []) hr (by simp) rfl
  change env.IsDefEq 0 [] (.const (litName s) []) ((strC s).instL []) strTy at e
  rw [hid] at e
  exact (e.trans hC).trans (strB_defeq_templ h s).symm

theorem q2_quot : Soulgem.Core.coreEnv.defeqs quotDefEq := by
  simp [Soulgem.Core.coreEnv, Soulgem.Core.coreDefeqs]

theorem q2_quot_base {env : VEnv} (h : Soulgem.Core.coreEnv ≤ env) : env.defeqs quotDefEq := h.defeqs q2_quot

theorem r2_recName (b : SBlock) (j : Nat) : b.recName j = .str (b.types[j]!).name "rec" := rfl

end Soulgem.SpecK.KNTable
