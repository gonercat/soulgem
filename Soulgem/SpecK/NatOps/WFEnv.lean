module

public import Soulgem.SpecK.NatOps.OpCommon
public import Soulgem.SpecK.NatOps.FuelHoleData
public import Soulgem.SpecK.NatOps.NumShift
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
import all Init.Util
public import Soulgem.CoreModel

@[expose] public section

/-! # The WF tier's environments, generic in the operation -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean

/-- A template equation `(Δ, l, r, T)`, `Δ` outermost first (`checkRow`). -/
abbrev Row := List VExpr × VExpr × VExpr × VExpr

def shiftRows : List Row := shiftEqns.map fun (l, r, T) => (Γ2, l, r, T)

end Soulgem.SpecK.NatOps

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section

def wfEnv (G : List Core.CoreGroup) (C : Consts) (D : Defs) : VEnv where
  constants n := match (Core.coreEnvOf G).constants n with
    | some c => some c
    | none => C.lookup n
  defeqs d := (Core.coreEnvOf G).defeqs d ∨ ∃ p ∈ D, p.2 = d

theorem wfEnv_le {G : List Core.CoreGroup} {C : Consts} {D : Defs} {env : VEnv} (hG : Core.coreEnvOf G ≤ env)
    (h : PinCore C D env) : wfEnv G C D ≤ env :=
  ⟨fun {n a} hn => by
    simp only [wfEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact hG.constants hc
    · exact h.1 _ (lookup_mem hn),
   fun {_} hd => by
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact hG.defeqs hd
    · exact h.2 p hp⟩

def wfPinsB (G : List Core.CoreGroup) (C : Consts) : Bool :=
  C.all fun p => ((Core.coreEnvOf G).constants p.1).isNone && (C.lookup p.1).any (constEqB p.2)

theorem wfEnv_pins {G : List Core.CoreGroup} {C : Consts} {D : Defs} (h : wfPinsB G C = true) :
    PinCore C D (wfEnv G C D) := by
  refine ⟨fun p hp => ?_, fun p hp => Or.inr ⟨p, hp, rfl⟩⟩
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hp'
  obtain ⟨c, hc, e⟩ := any_some hp'.2
  simp only [wfEnv, hp'.1, hc, constEqB_sound e]

def pinsSubB (C : Consts) (D : Defs) (C' : Consts) (D' : Defs) : Bool :=
  C.all (fun p => (C'.lookup p.1).any (constEqB p.2)) && D.all (fun p => D'.any (fun q => defEqB q.2 p.2))

theorem PinCore.of_sub {C D C' D' env} (h : pinsSubB C D C' D' = true) (H : PinCore C' D' env) : PinCore C D env := by
  simp only [pinsSubB, Bool.and_eq_true] at h
  exact H.mono h.1 h.2

structure WFOp where
  groups : List Core.CoreGroup
  consts : Consts
  defs : Defs
  rows : List Row

def WFOp.env (o : WFOp) : VEnv := wfEnv o.groups o.consts o.defs

theorem WFOp.lift {o : WFOp} {C : Consts} {D : Defs} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB C D o.consts o.defs = true) : pinEnv C D ≤ o.env :=
  pinEnv_le (PinCore.of_sub h (wfEnv_pins hp))

theorem wfEnv_core_le (G : List Core.CoreGroup) (C : Consts) (D : Defs) : Core.coreEnvOf G ≤ wfEnv G C D :=
  ⟨fun {n a} hn => by simp only [wfEnv, hn], fun hd => Or.inl hd⟩

theorem WFOp.liftOp {o o' : WFOp} (hp : wfPinsB o.groups o.consts = true) (hg : o'.groups = o.groups)
    (h : pinsSubB o'.consts o'.defs o.consts o.defs = true) : o'.env ≤ o.env :=
  wfEnv_le (by rw [hg]; exact wfEnv_core_le _ _ _) (PinCore.of_sub h (wfEnv_pins hp))

end
end Soulgem.SpecK.NatOps.Op
