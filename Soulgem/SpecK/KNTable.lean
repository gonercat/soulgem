import Soulgem.SpecK.TemplOfNat
import Soulgem.SpecK.NatOps.CertifyRun
import Soulgem.SpecK.NatOps.WF.Div.Run
import Soulgem.SpecK.NatOps.Bridge.DivLink
import Soulgem.SpecK.NatOps.WF.Mod.Run
import Soulgem.SpecK.NatOps.Bridge.ModLink
import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
import Soulgem.SpecK.NatOps.Bridge.ShiftRightLink
import Soulgem.SpecK.NatOps.WF.Land.Run
import Soulgem.SpecK.NatOps.Bridge.LandLink
import Soulgem.SpecK.NatOps.WF.Lor.Run
import Soulgem.SpecK.NatOps.Bridge.LorLink
import Soulgem.SpecK.NatOps.WF.Xor.Run
import Soulgem.SpecK.NatOps.Bridge.XorLink
import Soulgem.SpecK.NatOps.WF.Gcd.Run
import Soulgem.SpecK.NatOps.Bridge.GcdLink
import Soulgem.SpecK.NatOps.OpBeqRun
import Soulgem.SpecK.NatOps.Bridge.BeqLink
import Soulgem.SpecK.NatOps.OpAddRun
import Soulgem.SpecK.NatOps.Bridge.AddLink
import Soulgem.SpecK.NatOps.OpMulRun
import Soulgem.SpecK.NatOps.Bridge.MulLink
import Soulgem.SpecK.NatOps.OpSubRun
import Soulgem.SpecK.NatOps.Bridge.SubLink
import Soulgem.SpecK.NatOps.OpPowRun
import Soulgem.SpecK.NatOps.Bridge.PowLink
import Soulgem.SpecK.NatOps.OpBleRun
import Soulgem.SpecK.NatOps.Bridge.BleLink
import Soulgem.SpecK.NatOps.OpShlRun
import Soulgem.SpecK.NatOps.Bridge.ShlLink
/-!
# The required direction at each keyed site, as stated theorems

For each kernel site that reaches a constant by a fixed name: when the kernel takes the step, does Spec_K
derive the same equation? Each `theorem` below is one case: Spec_K's equation for the kernel's step, with the
hypotheses it needs written out. Whether those hypotheses hold at the point the kernel takes the step is a
separate question, open for some of the cases.

`lit_defeq_strB`: the literal constant equals the kernel's own expansion `strB s` (with `Char.ofNat`),
from the literal's rule and `strB_defeq_templ`.
-/
namespace Soulgem.SpecK.KNTable
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK
open Soulgem.SpecK.NatOps hiding natTy

/-- A Nat literal has type `Nat` (`infer_lit`; Lean's `Literal.type`). -/
theorem n1_lit_type {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.HasType U Γ (natB n) natTy :=
  natB_hasType hN n

/-- `Nat.succ` of a literal is the next literal (`reduce_nat`'s succ case). -/
theorem n2_succ {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.IsDefEq U Γ (natSuccV (natB n)) (natB (n + 1)) natTy :=
  natB_succ hN n

/-- A literal is its unary constructor chain (`nat_lit_to_constructor`; at `n = 0`, `Nat.zero`). -/
theorem n2_unary {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.IsDefEq U Γ (natB n) (Nat.repeat natSuccV n natZeroV) natTy :=
  natB_defeq_unary hN n

/-- `Nat.beq`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.beq`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.BeqLink`, `beq_core_anyOrder`). -/
theorem n3_beq {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Beq.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.beq a b).lhsB (NatStep.beq a b).rhsB (NatStep.beq a b).ty :=
  beq_step (Soulgem.SpecK.NatOps.Bridge.Beq.O1.beq_core_anyOrder hA hle hsub) hN a b

/-- `Nat.add`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.add`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.AddLink`, `add_core_anyOrder`). -/
theorem n3_add {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Add.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.add a b).lhsB (NatStep.add a b).rhsB (NatStep.add a b).ty :=
  add_step (Soulgem.SpecK.NatOps.Bridge.Add.O1.add_core_anyOrder hA hle hsub) hN a b

/-- `Nat.mul`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.mul`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.MulLink`, `mul_core_anyOrder`). -/
theorem n3_mul {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Mul.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mul a b).lhsB (NatStep.mul a b).rhsB (NatStep.mul a b).ty :=
  mul_step (Soulgem.SpecK.NatOps.Bridge.Mul.O1.mul_core_anyOrder hA hle hsub) hN a b

/-- `Nat.sub`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.sub`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.SubLink`, `sub_core_anyOrder`). -/
theorem n3_sub {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Sub.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.sub a b).lhsB (NatStep.sub a b).rhsB (NatStep.sub a b).ty :=
  sub_step (Soulgem.SpecK.NatOps.Bridge.Sub.O1.sub_core_anyOrder hA hle hsub) hN a b

/-- `Nat.pow`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.pow`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.PowLink`, `pow_core_anyOrder`). -/
theorem n3_pow {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Pow.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.pow a b).lhsB (NatStep.pow a b).rhsB (NatStep.pow a b).ty :=
  pow_step (Soulgem.SpecK.NatOps.Bridge.Pow.O1.pow_core_anyOrder hA hle hsub) hN a b

/-- `Nat.ble`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.ble`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.BleLink`, `ble_core_anyOrder`). -/
theorem n3_ble {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Ble.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  ble_step (Soulgem.SpecK.NatOps.Bridge.Ble.O1.ble_core_anyOrder hA hle hsub) hN a b

/-- `Nat.shiftLeft`, per operation: from an admitted log that holds the operation's closure (`zE`,
the kernel declarations of closure(`Nat.shiftLeft`), in any order and interleaved with other declarations) and
the `Nat` block. The pins follow from `AdmitsK` by image locality (`Bridge.ShlLink`, `shl_core_anyOrder`). -/
theorem n3_shl {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Shl.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  shl_step (Soulgem.SpecK.NatOps.Bridge.Shl.O1.shl_core_anyOrder hA hle hsub) hN a b

/-- The family case: a native step of one of the fourteen operations (and `Bool.true`/`Bool.false` as
its comparison results), from its own family's facts only. Every operation has a per-operation case from
`AdmitsK`: the structural seven above, the well-founded seven `n3_div` to `n3_gcd` below. -/
theorem n3_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (q : NatStep) (hF : q.fam.Facts env) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN hF

/-! The well-founded operations, in the structural cases' form: from an admitted log that holds
the operation's closure (`zE`, the kernel declarations of closure(`Nat.op`) GenItem prints from the 4.36 export, core
entries included, in any order and interleaved with other declarations) and the `Nat` block. The case is
`Op.<op>_step ∘ <op>_core_bridge`: the bridge gives the tier's pins (`Bridge.<Op>Link`, a
theorem pinned as its constant only, the bridge's theorem model), and `[.eq]`'s core environment from the same log
(`Bridge.WF.eqCore_le`). -/

theorem n3_div {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Div.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.div a b).lhsB (NatStep.div a b).rhsB (NatStep.div a b).ty :=
  Op.div_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Div.O1.div_core_bridge hA hle hsub) hN a b

theorem n3_mod {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Mod.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mod a b).lhsB (NatStep.mod a b).rhsB (NatStep.mod a b).ty :=
  Op.mod_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Mod.O1.mod_core_bridge hA hle hsub) hN a b

theorem n3_shr {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shr a b).lhsB (NatStep.shr a b).rhsB (NatStep.shr a b).ty :=
  Op.shiftRight_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1.shiftRight_core_bridge hA hle hsub) hN a b

theorem n3_land {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Land.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.land a b).lhsB (NatStep.land a b).rhsB (NatStep.land a b).ty :=
  Op.land_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Land.O1.land_core_bridge hA hle hsub) hN a b

theorem n3_lor {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Lor.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.lor a b).lhsB (NatStep.lor a b).rhsB (NatStep.lor a b).ty :=
  Op.lor_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Lor.O1.lor_core_bridge hA hle hsub) hN a b

theorem n3_xor {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Xor.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.xor a b).lhsB (NatStep.xor a b).rhsB (NatStep.xor a b).ty :=
  Op.xor_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Xor.O1.xor_core_bridge hA hle hsub) hN a b

theorem n3_gcd {E : List KDecl} {envP env : VEnv} {rec : List RBlock} {U : Nat} {Γ : List VExpr}
    (hA : AdmitsK Soulgem.Core.coreEnv E envP rec) (hle : envP ≤ env)
    (hsub : ∀ j ∈ Soulgem.SpecK.NatOps.Bridge.Gcd.O1.zE, j ∈ E) (hN : NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.gcd a b).lhsB (NatStep.gcd a b).rhsB (NatStep.gcd a b).ty :=
  Op.gcd_step (Soulgem.SpecK.NatOps.Bridge.WF.eqCore_le hA hle)
    (Soulgem.SpecK.NatOps.Bridge.Gcd.O1.gcd_core_bridge hA hle hsub) hN a b

/-- A string literal's constant is well typed, its value the template (`infer_lit`, Spec_K's `LitsIntro`). -/
theorem s1_lit_intro {env : VEnv} (hT : TemplCore0 env) (s : String) : DefWF env (litVal s) :=
  templ_hasType hT s

/-- Spec_K's expansion `strC s` is the template. -/
theorem s2_strC {env : VEnv} (hT : TemplCore env) (s : String) : env.IsDefEq 0 [] (strC s) (templ s) strTy :=
  strC_defeq_templ hT s

/-- The kernel's expansion `strB s`, with `Char.ofNat`, is the template. -/
theorem s2_strB {env : VEnv} (h : OfNatCore env) (s : String) : env.IsDefEq 0 [] (strB s) (templ s) strTy :=
  strB_defeq_templ h s

/-- Once the literal's rule is in the environment, the literal constant equals the kernel's own expansion. -/
theorem lit_defeq_strB {env : VEnv} {s : String} (h : OfNatCore env) (hr : env.defeqs (litRule s)) :
    env.IsDefEq 0 [] (.const (litName s) []) (strB s) strTy := by
  have hC := strC_defeq_templ h.1 s
  have hid : (strC s).instL [] = strC s := (VEnv.IsDefEq.levelWF hC trivial).1.instL_id
  have e := VEnv.IsDefEq.extra (Γ := []) (uvars := 0) (ls := []) hr (by simp) rfl
  change env.IsDefEq 0 [] (.const (litName s) []) ((strC s).instL []) strTy at e
  rw [hid] at e
  exact (e.trans hC).trans (strB_defeq_templ h s).symm

/-- The quotient's reduction rule is in Spec_K's base environment (`quot_reduce_rec`, gated on `Quot`'s
introduction). -/
theorem q2_quot : Soulgem.Core.coreEnv.defeqs quotDefEq := by
  simp [Soulgem.Core.coreEnv, Soulgem.Core.coreDefeqs]

/-- The same where K needs it: every `Env_t` holds the base (K's `S = all`), so the rule is there. -/
theorem q2_quot_base {env : VEnv} (h : Soulgem.Core.coreEnv ≤ env) : env.defeqs quotDefEq := h.defeqs q2_quot

/-- A block's recursor is `T.rec` by name (`mk_rec_name`). -/
theorem r2_recName (b : SBlock) (j : Nat) : b.recName j = .str (b.types[j]!).name "rec" := rfl

end Soulgem.SpecK.KNTable
