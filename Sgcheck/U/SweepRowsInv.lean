import Sgcheck.U.SweepRows
import Sgcheck.U.SweepCert

/-! # The block and core rows against the chain: table updates -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- Interning a closed term keeps the structural part of the state and every id, and gives the term an id. -/
theorem sok_ofV_run {ts : TSt} (h : SOk ts.u) {e : VExpr} {j : Nat} {ts' : TSt}
    (hr : runTM ts (TM.u (M.ofV e)) = (.ok j, ts')) :
    SOk ts'.u ∧ StPre ts.u ts'.u ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE e ∧ ts'.src = ts.src := by
  obtain ⟨hm, hs⟩ := runTM_u hr
  obtain ⟨h1, h2, h3, h4⟩ := Store.ofV_spec h.store e
  have e1 : M.ofV e ts.u = .ok (ts.u.s.ofV e).2 { ts.u with s := (ts.u.s.ofV e).1 } := rfl
  rw [e1] at hm
  obtain ⟨hj, hu⟩ := EStateM.Result.ok.inj hm
  subst hj
  refine ⟨?_, ?_, ?_, ?_, hs⟩
  · rw [← hu]
    exact ⟨h1, h.cx0, fun hc h0 => by
      obtain ⟨hA, hp⟩ := h.ctx hc h0
      exact ⟨Nat.lt_of_lt_of_le hA h2.size, hp⟩⟩
  · rw [← hu]; exact ⟨h2.size, fun i hi => h2.tm i hi, rfl, rfl, rfl, rfl⟩
  · rw [← hu]; exact h3
  · rw [← hu]; exact h4

theorem runTM_ofV (ts : TSt) (e : VExpr) : ∃ j ts', runTM ts (TM.u (M.ofV e)) = (.ok j, ts') :=
  ⟨_, _, rfl⟩

/-- Declaring a constant of the chain in U's table (its type interned) keeps the tables faithful. -/
theorem addTyTS_inv {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) {n : Name} {ci : VConstant}
    (hc : env.constants n = some ci) :
    SwInv cfg { st with ts := (addTyTS st.ts st.cty n ci).1, cty := (addTyTS st.ts st.cty n ci).2 } env := by
  obtain ⟨j, ts', hr⟩ := runTM_ofV st.ts ci.type
  obtain ⟨hso, hpre, hj, hjt, hsrc⟩ := sok_ofV_run h.su hr
  have e : addTyTS st.ts st.cty n ci = (ts', st.cty.insert n (ci.uvars, j)) := by simp only [addTyTS, hr]
  rw [e]
  refine { h with cx := ?_, su := hso, src := hsrc ▸ h.src }
  exact cxOK_commit (show env ≤ env from .rfl) (cty := st.cty) (defs := st.defs) (rules := st.rules)
    (etas := st.etas) (kenv := st.kenv) (shapes := st.shapes) (fams := st.famL) (cap := cfg.cap) (projs := st.projs)
    h.cx hpre (nm := n) (u := ci.uvars) (t := j) ⟨hj, ci, hc, rfl, hjt⟩ (ent := none) (fun w hw => by cases hw)
    (fun f hf => h.cx.fams f hf)

end Sgcheck.U.Sweep
