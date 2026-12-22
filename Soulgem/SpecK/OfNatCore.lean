module

public import Soulgem.SpecK.Templ
public import Soulgem.SpecK.OfNatPinData
public import Soulgem.SpecK.OfNatQ
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.CertifySound

@[expose] public section

/-! # `Char.ofNat`'s pins and certified questions (KN K7) -/
namespace Soulgem.SpecK
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.BlockModel
open Soulgem.SpecK.NatOps hiding natTy

noncomputable section
set_option maxRecDepth 100000

/-- `env` holds the template's pins (`TemplHas`) and those of `Char.ofNat`'s reduction at a numeral. -/
def OfNatCore (env : VEnv) : Prop :=
  TemplHas env ∧ (∀ p ∈ ofNatConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ ofNatDefs, env.defeqs p.2

def ofNatPins : List (Name × VConstant) := templPinsS ++ ofNatConsts
def ofNatRules : List (Name × VDefEq) := templRulesS ++ ofNatDefs

/-- The least environment holding `OfNatCore`'s pins. -/
def ofNatEnv : VEnv where
  constants n := match templBase.constants n with
    | some c => some c
    | none => ofNatPins.lookup n
  defeqs d := templBase.defeqs d ∨ ∃ p ∈ ofNatRules, p.2 = d

theorem ofNatEnv_le {env : VEnv} (h : OfNatCore env) : ofNatEnv ≤ env :=
  ⟨fun {n a} hn => by
    simp only [ofNatEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact h.1.1.constants hc
    · rcases List.mem_append.mp (lookup_mem hn) with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact h.1.2.1.1 _ hm
        · exact h.1.2.2.1 _ hm
      · exact h.2.1 _ hm,
   fun {_} hd => by
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact h.1.1.defeqs hd
    · rcases List.mem_append.mp hp with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact h.1.2.1.2 _ hm
        · exact h.1.2.2.2 _ hm
      · exact h.2.2 _ hm⟩

theorem ofNatCore_ofNatEnv : OfNatCore ofNatEnv := by
  have h1 : natCoreConsts.all (constB ofNatEnv) = true := by decide +kernel
  have h2 : templConsts.all (constB ofNatEnv) = true := by decide +kernel
  have h3 : ofNatConsts.all (constB ofNatEnv) = true := by decide +kernel
  have hc : templBase ≤ ofNatEnv :=
    ⟨fun {_ _} h => by simp only [ofNatEnv, h], fun h => Or.inl h⟩
  refine ⟨⟨hc, ⟨fun p hp => constB_sound (List.all_eq_true.mp h1 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩,
    fun p hp => constB_sound (List.all_eq_true.mp h2 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩,
    fun p hp => constB_sound (List.all_eq_true.mp h3 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · exact List.mem_append_right _ hp

theorem ofNatEnv_templHas : TemplHas ofNatEnv := ofNatCore_ofNatEnv.1

theorem templEnv_le_ofNat : templEnv ≤ ofNatEnv := templEnv_le ofNatEnv_templHas.core0

def ofNatClosedB : Bool :=
  ofNatPins.all (fun p => exprClosedB p.2.type 0) &&
    ofNatRules.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem ofNatClosedB_true : ofNatClosedB = true := by decide +kernel

theorem ofNatEnv_closed : Closed ofNatEnv := by
  have hg := templBase_good.1
  have h := ofNatClosedB_true
  simp only [ofNatClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · simp only [ofNatEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact hg.1 hc
    · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · intro df hd
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact hg.2 hd
    · have := h.2 p hp
      exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
        ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

theorem ofNat_rule {n : Name} {d : VDefEq} (h : (ofNatRules.lookup n).any (defB · d) = true) : ofNatEnv.defeqs d := by
  cases hl : ofNatRules.lookup n with
  | none => simp only [hl, Option.any_none, Bool.false_eq_true] at h
  | some d' =>
    simp only [hl, Option.any_some] at h
    exact Or.inr ⟨_, lookup_mem hl, defB_sound h⟩

/-! ## The certified questions -/

theorem ofNatRule {n : Name} {df : VDefEq} (h : ofNatRules.lookup n = some df) : ofNatEnv.defeqs df :=
  Or.inr ⟨(n, df), lookup_mem h, rfl⟩

set_option maxHeartbeats 0 in
theorem ofNatTypings_ok : RowsOk ofNatEnv (ofNatTypings.map fun x => (x.1.reverse, x.2.1, x.2.1, x.2.2)) := by
  replay_in natCoreConsts templConsts ofNatConsts ; natCoreDefs templDefs ofNatDefs ; ofNatRule

set_option maxHeartbeats 0 in
theorem ofNatRows_ok : RowsOk ofNatEnv ofNatRows := by replay_in natCoreConsts templConsts ofNatConsts ; natCoreDefs templDefs ofNatDefs ; ofNatRule

end
end Soulgem.SpecK
