module

public import Soulgem.CoreModel
public import Soulgem.Spec.Profile
import all Init.Data.Array.Basic
import all Init.Data.Format.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Tactics
import all Lean.Level

@[expose] public section

/-! # The core base at Lean v4.38.0-rc1: `Quot` in `Sort (max 1 u)` (quot.cpp:63) -/

namespace Soulgem.Core
open Lean4Lean Soulgem

def quotLvl : VLevel := .max (.succ .zero) (.param 0)

def quotConst438 : VConstant := { uvars := 1, type := forallTel quotTel (.sort quotLvl) }

def Quot_sound_res438 : VExpr := (.app (.app (.app (.const `Eq [quotLvl])
    (.app (.app (.const `Quot [(.param 0)]) (.bvar 4)) (.bvar 3)))
    (.app (.app (.app (.const `Quot.mk [(.param 0)]) (.bvar 4)) (.bvar 3)) (.bvar 2)))
    (.app (.app (.app (.const `Quot.mk [(.param 0)]) (.bvar 4)) (.bvar 3)) (.bvar 1)))

def Quot_sound_c438 : VConstant := { uvars := 1, type := forallTel Quot_sound_tel Quot_sound_res438 }

def coreConsts438 : List (Name × VConstant) :=
  [(`Eq, Eq_c.toVConstant), (`Eq.refl, Eq_refl_c.toVConstant), (`Eq.rec, Eq_rec_c.toVConstant),
   (`Iff, Iff_c.toVConstant), (`Iff.intro, Iff_intro_c.toVConstant),
   (`Iff.rec, Iff_rec_c.toVConstant), (`Nonempty, Nonempty_c.toVConstant),
   (`Nonempty.intro, Nonempty_intro_c.toVConstant), (`Nonempty.rec, Nonempty_rec_c.toVConstant),
   (`propext, propext_c.toVConstant), (`Classical.choice, Classical_choice_c.toVConstant),
   (`Quot, quotConst438), (`Quot.mk, quotMkConst), (`Quot.lift, quotLiftConst),
   (`Quot.ind, quotIndConst), (`Quot.sound, Quot_sound_c438)]

def coreEnv438 : VEnv where
  constants := lookupC coreConsts438
  defeqs := (· ∈ coreDefeqs)

def coreEnvOf438 (S : List CoreGroup) : VEnv where
  constants := lookupC (coreConsts438.filter fun p => inGroups S p.1)
  defeqs := fun df => ∃ g ∈ S, (df, g) ∈ coreDefeqsG

/-- The core base of a kernel profile. -/
def coreEnvK (p : Spec.KProfile) : VEnv := bif p.quotMax1 then coreEnv438 else coreEnv

def coreEnvOfK (p : Spec.KProfile) (S : List CoreGroup) : VEnv :=
  bif p.quotMax1 then coreEnvOf438 S else coreEnvOf S

theorem coreConsts438_nodup : (coreConsts438.map Prod.fst).Nodup := by decide +kernel

theorem coreEnvOf438_all : coreEnvOf438 CoreGroup.all = coreEnv438 := by
  have hall : coreConsts438.all (fun p => inGroups CoreGroup.all p.1) = true := by decide +kernel
  have hf : coreConsts438.filter (fun p => inGroups CoreGroup.all p.1) = coreConsts438 :=
    List.filter_eq_self.mpr fun a ha => List.all_eq_true.mp hall a ha
  refine VEnv.ext ?_ ?_
  · show lookupC _ = lookupC _; rw [hf]
  · funext df
    exact congrFun (congrArg VEnv.defeqs coreEnvOf_all) df

theorem coreEnvOfK_all (p : Spec.KProfile) : coreEnvOfK p CoreGroup.all = coreEnvK p := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreEnvOf_all
  · exact coreEnvOf438_all

theorem coreEnvK_k436 : coreEnvK .k436 = coreEnv := rfl

theorem coreEnvOfK_k436 (S : List CoreGroup) : coreEnvOfK .k436 S = coreEnvOf S := rfl

end Soulgem.Core
