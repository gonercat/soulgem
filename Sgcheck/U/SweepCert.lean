import Sgcheck.U.SweepRow

/-! # The families' certification against the chain

`certNow` runs `certifyFams` in `certEnv`: the sweep's constants with exactly the equations its search is offered (and the
base's), so that the search's `Conv.Sound` holds by construction and the certified facts are those of a sub-environment
of the chain. Facts are monotone in the environment, so they hold in every chain environment from there on. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem certConv_sound (cfg : Cfg) (st : SwSt) : (certConv cfg st).Sound (certEnv cfg st) :=
  by
  refine ⟨fun c df h => Or.inr ⟨c, h⟩, fun f hf => ?_, fun h => ?_, fun h => ?_, fun _ _ _ f hf => ?_⟩
  · simp [certConv] at hf
  · simp [certConv, Search.ctxConv] at h
  · simp [certConv, Search.ctxConv] at h
  · simp [certConv, Search.ctxConv] at hf

/-- The certified families' facts hold in `certEnv`, given that the chain environment is closed. -/
theorem certNow_facts {cfg : Cfg} {st : SwSt} {env : VEnv} {nm : Name} (hinv : SwInv cfg st env) (hb : cfg.base ≤ env)
    (hC : NatOps.Closed env) : ∀ f ∈ certNow cfg st nm, f.Facts (certEnv cfg st) := by
  unfold certNow
  exact NatOps.certifyFams_sound (certConv_sound cfg st) (VEnv.OnTypes.mono (certEnv_le_chain hinv hb) id hC) hinv.famsOK

/-- A new family list for a state: its facts in the chain environment and in `certEnv`. -/
theorem SwInv.setFams {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) {fs : List NatOps.NumFam}
    (hf : ∀ f ∈ fs, f.Facts env) (hfo : ∀ f ∈ fs, f.Facts (certEnv cfg st)) :
    SwInv cfg { st with fams := fs } env :=
  { h with
    cx :=
      { h.cx with
        fams := fun f hf' => by
          have hf'' : f ∈ (if st.natIn then NatOps.NumFam.lit :: fs else fs) := hf'
          split at hf''
          · rename_i hn
            rcases List.mem_cons.mp hf'' with rfl | hm
            · exact fun {U Γ} n => h.cx.fams NatOps.NumFam.lit (by show _ ∈ st.famL; unfold SwSt.famL; simp [hn]) n
            · exact hf f hm
          · exact hf f hf'' }
    famsOK := hfo }

/-- The value row's commit: the certified families' facts join the state. -/
theorem valueCommit_inv {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {env2 : VEnv} (h : SwInv cfg (valueTables cfg st e nm lps ts3 tyI' vI) env2)
    (hb : cfg.base ≤ env2) (hC : NatOps.Closed env2) : SwInv cfg (valueCommit cfg st e nm lps ts3 tyI' vI) env2 := by
  unfold valueCommit
  exact h.setFams (fun f hf => Soulgem.SpecK.NatOps.NumFam.Facts.mono (certEnv_le_chain h hb)
    (certNow_facts h hb hC f hf)) (certNow_facts h hb hC)

/-- A definition joins a closed environment: still closed (types and values are closed). -/
theorem closed_addValue {env env' : VEnv} {ci : VDefVal} {dq : Option VDefEq} (hC : NatOps.Closed env)
    (hadd : env.addConst ci.name ci.toVConstant = some env') (ht : ci.type.ClosedN) (hv : ci.value.ClosedN)
    (hdq : ∀ d, dq = some d → d = ci.toDefEq) : NatOps.Closed (addDq env' dq) := by
  obtain ⟨hfresh, hcne, hnm⟩ := addConst_cases hadd
  have hdefs : env'.defeqs = env.defeqs := by
    unfold VEnv.addConst at hadd
    split at hadd
    · cases hadd
    · cases hadd; rfl
  refine ⟨fun {n c} h => ?_, fun {df} h => ?_⟩
  · rw [addDq_constants] at h
    by_cases hn : ci.name = n
    · subst hn
      rw [hnm] at h
      cases h
      exact ⟨.zero, ht, trivial⟩
    · rw [hcne n (Ne.symm hn)] at h
      exact hC.1 h
  · rw [addDq_defeqs, hdefs] at h
    rcases h with h | h
    · have hd : df = ci.toDefEq := hdq df (Option.mem_toList.mp h)
      subst hd
      exact ⟨⟨trivial, ht⟩, hv, ht⟩
    · exact hC.2 h


/-- A passing value row, certification included: the chain step's typing facts and the sweep's state after the row. -/
theorem valueRow_sound {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr}
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg)) (hb : cfg.base ≤ env)
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv = recViewG (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRow cfg st e spP nm lps tyS valS).1 = true) :
    ∃ ci : VDefVal, DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧ DefWF env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        SwInv cfg (valueRow cfg st e spP nm lps tyS valS).2.1
          (addDq env' ((match e.decl with | .defnDecl _ => some ci.toDefEq | _ => none : Option VDefEq))) ∧
        ∃ (ts3 : TSt) (rs' : Array Nat),
          (valueRow cfg st e spP nm lps tyS valS).2.1 =
            valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) ∧
          StPre st.ts.u (valueRow cfg st e spP nm lps tyS valS).2.1.ts.u ∧
          (valueRow cfg st e spP nm lps tyS valS).2.1.ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase) := by
  obtain ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', ⟨hinv', hpre3, hsrc3, hS23⟩, hcm⟩ :=
    valueRow_pass hinv hM hI hlook hkv hrs hN hsp hv hsrc hts hvs hsb hLk hrow
  refine ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ?_, ts3, rs', hcm, by rw [hcm]; exact hpre3, by rw [hcm]; exact hsrc3, hS23⟩
  have hC : NatOps.Closed env := hM.ordered.closed
  have hcl' := VEnv.IsDefEq.closedN' hC hwf (Γ := []) trivial
  have hle : env ≤ env' := VEnv.addConst_le hadd
  rw [hcm]
  cases hdecl : e.decl <;> simp only [hdecl, Option.map_some, Option.map_none] at hinv' ⊢ <;>
  exact valueCommit_inv hinv' (hb.trans (hle.trans (le_addDq _ _)))
    (closed_addValue hC hadd hcl'.2.2 hcl'.1 (by intro d hd; first | exact (Option.some.inj hd).symm | cases hd))

end Sgcheck.U.Sweep
