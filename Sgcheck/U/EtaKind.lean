module

public import Sgcheck.U.EtaL4
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Structure η: the block kind's η rules -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

theorem etaStage {kp : Soulgem.Spec.KProfile} {E : VEnv} (hc : b.etaCtor? kp = some c) (hB : BlockAt kp b E) (hE : E.Ordered) (hI : E.InjChain)
    (hiota : E.defeqs (b.iota kp 0 0)) : EtaEnv kp E b c ∧ CtxOK E b b.params.reverse b.nparams := by
  obtain ⟨Hb, hCF, hcc⟩ := etaBase_of_blockAt hc hB hE hI hiota
  obtain ⟨env₀, envT, env₂, env₃, hwf, hwt, h2, h3, h3E⟩ := hB
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  have hTe : envT ≤ E := ((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans h3E
  have hcS : E.constants (b.types[0]!).name = some ⟨b.uvars, (b.types[0]!).type⟩ := by
    have h1 := hwt
    rw [withTypes_eq] at h1
    have hmem : ((b.types[0]!).name, ({ uvars := b.uvars, type := (b.types[0]!).type } : VConstant)) ∈ typeConsts b :=
      List.mem_map.mpr ⟨b.types[0]!, by simp [ht], rfl⟩
    exact hTe.constants (addFold_get h1 hmem)
  have h0T : env₀ ≤ envT := by
    have h := hwt
    rw [withTypes_eq] at h
    exact (addFold_spec h).2.2.1
  have hTy : DefEqTy E b.uvars [] (b.types[0]!).type
      (forallTel (b.params ++ (b.types[0]!).indices) (.sort b.level)) := by
    obtain ⟨-, ⟨u, hu⟩⟩ := hwf.types (b.types[0]!) (by simp [ht])
    exact ⟨u, hu.mono (h0T.trans hTe)⟩
  have hPC : b.ParamCtx b.params.reverse b.nparams := ⟨by simp [nparams], Nat.le_refl _, by simp⟩
  have hok0 : OnCtx b.params.reverse (E.IsType b.uvars) := by
    have := onCtx_params Hb b.nparams (Nat.le_refl _)
    rwa [show b.nparams = b.params.length from rfl, List.take_length] at this
  exact ⟨⟨Hb, hCF, hcc, fun h => mk_typed Hb hCF hcc h⟩, hPC, hok0, sd_typed Hb hcS hTy hPC⟩

theorem blockAt_consts {kp : Soulgem.Spec.KProfile} {K : Base} {E : VEnv} {d q : Nat} (hb : BlockAt kp b E) (hEK : E ≤ K.env) (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) :
    K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩ ∧
      K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩ := by
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2, h3, h3E⟩ := hb
  have hwt' := hwt
  rw [withTypes_eq] at hwt'
  have h23E : env₂ ≤ E := (addFold_spec h3).2.2.1.trans h3E
  have hTE : envT ≤ E := (addFold_spec h2).2.2.1.trans h23E
  have htm : b.types[d]! ∈ b.types := by
    rw [getElem!_pos b.types d hd]; exact List.getElem_mem hd
  have hcm : iCtor b d q ∈ b.ctors := List.mem_flatMap.2 ⟨_, htm, iCtor_mem hq⟩
  exact ⟨(hTE.trans hEK).constants (addFold_get hwt' (List.mem_map_of_mem htm)),
    (h23E.trans hEK).constants (addFold_get h2 (List.mem_map_of_mem hcm))⟩

end SBlock
end Soulgem.Spec
