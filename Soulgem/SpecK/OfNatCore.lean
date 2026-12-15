import Soulgem.SpecK.Templ
import Soulgem.SpecK.OfNatPinData
import Soulgem.SpecK.OfNatQ
import Soulgem.SpecK.OfNatCertData
/-!
# `Char.ofNat`'s pins and certified questions

`OfNatCore env`: `TemplCore` and the pins of `Char.ofNat`'s reduction at a code point (`ofNatConsts`, `ofNatDefs`,
generated from v4.36.0's Init). `ofNatEnv` is the least environment
holding them. OfNatQ.lean's questions are asked here of the recorded search (OfNatCertData.lean): one kernel run for
all typings and one for all rows. TemplOfNat.lean reads the answers.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.BlockModel
open Soulgem.SpecK.NatOps hiding natTy

noncomputable section
set_option maxRecDepth 100000

/-- `env` holds the template's pins (`TemplCore`) and those of `Char.ofNat`'s reduction at a numeral. -/
def OfNatCore (env : VEnv) : Prop :=
  TemplCore env ∧ (∀ p ∈ ofNatConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ ofNatDefs, env.defeqs p.2

def ofNatPins : List (Name × VConstant) := templPinsS ++ ofNatConsts
def ofNatRules : List (Name × VDefEq) := templRulesS ++ ofNatDefs

/-- The least environment holding `OfNatCore`'s pins. -/
def ofNatEnv : VEnv where
  constants n := match Soulgem.Core.coreEnv.constants n with
    | some c => some c
    | none => ofNatPins.lookup n
  defeqs d := Soulgem.Core.coreEnv.defeqs d ∨ ∃ p ∈ ofNatRules, p.2 = d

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

/-- Control: `OfNatCore` is satisfiable (every pin is the least environment's own; the pin lists do not shadow each
other, or `constB` would refuse the shadowed entry). -/
theorem ofNatCore_ofNatEnv : OfNatCore ofNatEnv := by
  have h1 : natCoreConsts.all (constB ofNatEnv) = true := by decide +kernel
  have h2 : templConsts.all (constB ofNatEnv) = true := by decide +kernel
  have h3 : ofNatConsts.all (constB ofNatEnv) = true := by decide +kernel
  have hc : Soulgem.Core.coreEnv ≤ ofNatEnv :=
    ⟨fun {_ _} h => by simp only [ofNatEnv, h], fun h => Or.inl h⟩
  refine ⟨⟨hc, ⟨fun p hp => constB_sound (List.all_eq_true.mp h1 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩,
    fun p hp => constB_sound (List.all_eq_true.mp h2 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩,
    fun p hp => constB_sound (List.all_eq_true.mp h3 p hp), fun p hp => Or.inr ⟨p, ?_, rfl⟩⟩
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_left _ (List.mem_append_right _ hp)
  · exact List.mem_append_right _ hp

theorem ofNatEnv_templCore : TemplCore ofNatEnv := ofNatCore_ofNatEnv.1

theorem templEnv_le_ofNat : templEnv ≤ ofNatEnv := templEnv_le ofNatEnv_templCore.core0

def ofNatClosedB : Bool :=
  ofNatPins.all (fun p => exprClosedB p.2.type 0) &&
    ofNatRules.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem ofNatClosedB_true : ofNatClosedB = true := by decide +kernel

theorem ofNatEnv_closed : Closed ofNatEnv := by
  have hg := (Soulgem.Core.coreEnv_good).1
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

/-- A pinned equation of `ofNatEnv`, found by name and compared (`ivc_rule`'s form). -/
theorem ofNat_rule {n : Name} {d : VDefEq} (h : (ofNatRules.lookup n).any (defB · d) = true) : ofNatEnv.defeqs d := by
  cases hl : ofNatRules.lookup n with
  | none => simp only [hl, Option.any_none, Bool.false_eq_true] at h
  | some d' =>
    simp only [hl, Option.any_some] at h
    exact Or.inr ⟨_, lookup_mem hl, defB_sound h⟩

/-! ## The certified questions -/

def ofNatConv : Conv := OfNatCert.ofNatCertTable.convX (fun n => ofNatRules.lookup n) 100000

theorem ofNatConv_sound : ofNatConv.Sound ofNatEnv :=
  OfNatCert.ofNatCertTable.convX_sound _ fun c df h => Or.inr ⟨(c, df), lookup_mem h, rfl⟩

def typB (x : List VExpr × VExpr × VExpr) : Bool := inferC ofNatEnv 0 ofNatConv x.1 x.2.1 == some x.2.2

-- one kernel run per question, so each run's peak memory is its own row's
theorem q_t0 : typB ofNatTypings[0] = true := by decide +kernel
theorem q_t1 : typB ofNatTypings[1] = true := by decide +kernel
theorem q_t2 : typB ofNatTypings[2] = true := by decide +kernel
theorem q_t3 : typB ofNatTypings[3] = true := by decide +kernel
theorem q_t4 : typB ofNatTypings[4] = true := by decide +kernel
theorem q_t5 : typB ofNatTypings[5] = true := by decide +kernel
theorem q_t6 : typB ofNatTypings[6] = true := by decide +kernel
theorem q_t7 : typB ofNatTypings[7] = true := by decide +kernel
theorem q_t8 : typB ofNatTypings[8] = true := by decide +kernel
theorem q_t9 : typB ofNatTypings[9] = true := by decide +kernel
theorem q_t10 : typB ofNatTypings[10] = true := by decide +kernel
theorem q_t11 : typB ofNatTypings[11] = true := by decide +kernel
theorem q_t12 : typB ofNatTypings[12] = true := by decide +kernel
theorem q_t13 : typB ofNatTypings[13] = true := by decide +kernel
theorem q_t14 : typB ofNatTypings[14] = true := by decide +kernel
theorem q_t15 : typB ofNatTypings[15] = true := by decide +kernel
theorem q_t16 : typB ofNatTypings[16] = true := by decide +kernel
theorem q_t17 : typB ofNatTypings[17] = true := by decide +kernel
theorem q_t18 : typB ofNatTypings[18] = true := by decide +kernel
theorem q_t19 : typB ofNatTypings[19] = true := by decide +kernel
theorem q_r0 : checkRow ofNatEnv ofNatConv ofNatRows[0] = true := by decide +kernel
theorem q_r1 : checkRow ofNatEnv ofNatConv ofNatRows[1] = true := by decide +kernel
theorem q_r2 : checkRow ofNatEnv ofNatConv ofNatRows[2] = true := by decide +kernel
theorem q_r3 : checkRow ofNatEnv ofNatConv ofNatRows[3] = true := by decide +kernel
theorem q_r4 : checkRow ofNatEnv ofNatConv ofNatRows[4] = true := by decide +kernel
theorem q_r5 : checkRow ofNatEnv ofNatConv ofNatRows[5] = true := by decide +kernel
theorem q_r6 : checkRow ofNatEnv ofNatConv ofNatRows[6] = true := by decide +kernel
theorem q_r7 : checkRow ofNatEnv ofNatConv ofNatRows[7] = true := by decide +kernel
theorem q_r8 : checkRow ofNatEnv ofNatConv ofNatRows[8] = true := by decide +kernel
theorem q_r9 : checkRow ofNatEnv ofNatConv ofNatRows[9] = true := by decide +kernel
theorem q_r10 : checkRow ofNatEnv ofNatConv ofNatRows[10] = true := by decide +kernel
theorem q_r11 : checkRow ofNatEnv ofNatConv ofNatRows[11] = true := by decide +kernel
theorem q_r12 : checkRow ofNatEnv ofNatConv ofNatRows[12] = true := by decide +kernel
theorem q_r13 : checkRow ofNatEnv ofNatConv ofNatRows[13] = true := by decide +kernel
theorem q_r14 : checkRow ofNatEnv ofNatConv ofNatRows[14] = true := by decide +kernel

theorem typ_sound {x : List VExpr × VExpr × VExpr} (h : typB x = true) : ofNatEnv.HasType 0 x.1 x.2.1 x.2.2 :=
  inferC_sound ofNatConv_sound (eq_of_beq h)

theorem row_sound {x : List VExpr × VExpr × VExpr × VExpr} (h : checkRow ofNatEnv ofNatConv x = true) :
    ofNatEnv.IsDefEq 0 x.1.reverse x.2.1 x.2.2.1 x.2.2.2 :=
  checkRow_sound ofNatConv_sound h

end
end Soulgem.SpecK
