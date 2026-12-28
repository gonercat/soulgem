module

public import Soulgem.Rules.IotaV

/-! Values of declared constants after further constants and equations. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {K K' : Itp}

theorem TyVal.old {T : TyD} (h : TyVal S v K T) (hT : TyOK E T) (hE : SigOK E) (hK : ∀ c, E.Has c → K c = K' c) : TyVal S v K' T := fun ls => by
  have h1 : T.raw S v K ls = T.raw S v K' ls := by
    unfold TyD.raw
    refine congrFun (congrFun (Lams_old hK (uses_tele (hT.tel.uses)) (funext fun ρ => funext fun σ => ?_)) _) _
    unfold TyD.code
    congr 1
    refine funext fun i => funext fun z => funext fun d => D.ext fun t => exists_congr fun Fs => and_congr_right fun hF => ?_
    have hu := (hT.fields Fs hF).uses
    unfold scodB
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun A => and_congr_right fun hA => ?_
    simp only [ret_old hK (uses_tele fun B hB => hu B (List.mem_of_mem_take hB))]
    rw [val_old hK (all_instL.2 (hu A (List.mem_of_getElem? hA)))]
  rw [← hK T.name ⟨_, hT.mem, rfl⟩, h ls, h1, val_old hK (all_instL.2 (hE.const _ hT.mem))]

theorem DVal.old {d : DC} (h : DVal S v K d) (hm : d.const ∈ E.consts) {k : Nat} (hd : IsTel (E.at k) d.univs [] d.tele) (hE : SigOK E) (hK : ∀ c, E.Has c → K c = K' c) (hg : ∀ ls, d.g K ls = d.g K' ls) :
    DVal S v K' d := fun ls => by
  rw [← hK d.name ⟨_, hm, rfl⟩, h ls, val_old hK (all_instL.2 (hE.const _ hm)), Lams_old hK (uses_tele (hd.uses)) (hg ls)]

theorem CtOK.old {C : CtD} (hC : CtOK E C) (h : DVal S v K (C.dc S v)) (hE : SigOK E) {E' : Sig} (hE' : SigOK E') (hle : E.Le E') (hm : (C.dc S v).const ∈ E'.consts) (hK : ∀ c, E'.Has c → K c = K' c) :
    DVal S v K' (C.dc S v) := h.old hm (hC.tel.mono (hle.at (Nat.le_refl _))) hE' hK fun _ => rfl

end

def Sig.addEqns (E : Sig) (qs : List Eqn) : Sig := { E with eqns := E.eqns ++ qs }

theorem Sig.le_addEqns {E : Sig} {qs : List Eqn} : E.Le (E.addEqns qs) := ⟨fun _ h => h, fun _ h => List.mem_append_left _ h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩

theorem IOK.addEqns {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {I : Itp} {L : Literal → D} (h : IOK E S I L v) {qs : List Eqn} (hq : ∀ q ∈ qs, EqnC E S v I L q) : IOK (E.addEqns qs) S I L v :=
  ⟨fun c hc ls ls' hl => h.const_eq c hc ls ls' ⟨hl.1, hl.2, hl.3⟩, fun c hc ls hl => h.const_coh c hc ls ⟨hl.1, hl.2, hl.3⟩, fun c hc ls hl => h.const_ty c hc ls ⟨hl.1, hl.2, hl.3⟩, h.lit, fun q hm => (List.mem_append.1 hm).elim (h.eqn q) (hq q), h.proj⟩

section
variable {E : Sig} {n : Nat} (hE : ClosedEnv E)
include hE

/-- The bodies of an equation of functions are equal over the telescope. -/
theorem J.of_eqn {q : Eqn} (hq : q ∈ E.eqns) (hf : FitsIn (E.H.q q) E.M (Level.params q.univs)) {Δ : Tele} {a b C : Term} {l : Level} (h1 : q.lhs = lams Δ a) (h2 : q.rhs = lams Δ b) (hΔ : IsTel E q.univs [] Δ)
    (hC : J E q.univs Δ.reverse C C (.sort l)) (ha : J E q.univs Δ.reverse a a C) (hb : J E q.univs Δ.reverse b b C) : J E q.univs Δ.reverse a b C := by
  have ha' := lams_ty hΔ ⟨_, by rwa [List.append_nil]⟩ (by rwa [List.append_nil] : J E q.univs (Δ.reverse ++ []) a a C)
  have hb' := lams_ty hΔ ⟨_, by rwa [List.append_nil]⟩ (by rwa [List.append_nil] : J E q.univs (Δ.reverse ++ []) b b C)
  have h3 : J E q.univs [] (lams Δ a) (lams Δ b) (pis Δ C) := by
    have := J.eqn (E := E) (n := q.univs) (Γ := []) (ls := Level.params q.univs) hq (by simp [Level.params]) (fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl; exact List.mem_range.1 hi) hf (by rw [instL_params, h1]; exact ha') (by rw [instL_params, h2]; exact hb')
    rwa [instL_params, instL_params, h1, h2] at this
  exact .trans (.symm hC (J.beta_vars hE hΔ hC ha)) (.trans (J.vars hE hΔ h3) (J.beta_vars hE hΔ hC hb))
end
end Inj
