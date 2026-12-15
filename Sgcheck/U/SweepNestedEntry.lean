import Sgcheck.U.SweepNestedRow
import Sgcheck.U.SweepPlainEntry

/-! # The nested-block entry

`entryRow` on a nested inductive block is `templRow`, `natRow`, `litRow`, the store freeze, then `nestedRow`. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

/-- The states and verdict of a nested block entry's `entryRow`. -/
theorem entryRow_nested (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = none)
    (hd : e.decl = .inductDecl lps nps tys false) (hnn : notNestedP st0.ix.np nps tys = false)
    (hix3 : (pre3 st0 e eid).ix = st0.ix) :
    (entryRow cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 && ((litRow cfg (pre3 st0 e eid) e eid).1 &&
      (nestedRow cfg (freezeTs (litRow cfg (pre3 st0 e eid) e eid).2.1) e st0.sp lps nps tys).1)) ∧
    (entryRow cfg st0 e eid).2.1 = (nestedRow cfg (freezeTs (litRow cfg (pre3 st0 e eid) e eid).2.1) e st0.sp lps nps tys).2.1 := by
  obtain ⟨⟨con4, hix4⟩, -⟩ := litRow_same cfg (pre3 st0 e eid) e eid
  have hnp : ((litRow cfg (pre3 st0 e eid) e eid).2.1).ix.np = st0.ix.np := by
    rw [hix4, hix3]; rfl
  obtain ⟨dl, recs⟩ := e
  dsimp only at hd
  subst hd
  have hnp' : (freezeTs (litRow cfg (natRow (templRow (preRow st0 ⟨.inductDecl lps nps tys false, recs⟩) ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1).1
      ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1).ix.np = st0.ix.np := by rw [freezeTs_ix]; exact hnp
  unfold entryRow
  simp only [hcore, hvp, Bool.false_eq_true, ite_false, hnp', hnn, Bool.not_false, ite_true]
  exact ⟨rfl, rfl⟩

/-- A passing nested block entry (the `EntryLemmaP` at the nested kind). -/
theorem nested_entry {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK) (hbase : cfg.base = Core.coreEnv) :
    EntryLemmaP cfg d kL (NestedP cfg) := by
  intro E rec st env e eid hpk hrecs hR hA hF hon hk0 hk1 hEid hrow
  obtain ⟨hcore, hvp, lps, nps, tys, hd, hnn⟩ := hpk
  obtain ⟨dl, recs⟩ := e
  dsimp only at hd
  subst hd
  have hBU : baseU = cfg.base := by rw [hbase]; exact Core.coreEnvOf_all
  have hc : coreAt cfg.base = fun _ => true := by rw [hbase]; exact coreAt_coreEnv
  have hbe : cfg.base ≤ env := by
    have hs := Soulgem.SpecK.Transfer.AdmitsK.steps (hbase ▸ hbase_coreEnv) hA.toAdmitsK
    exact hs.inv.le
  obtain ⟨i3, l3, x_ix, x_ts, x_rs, x_pr, x_er, x_sp, x_li, x_on, x_nat⟩ :=
    pre3_facts hR.inv hR.lit (fun h => natLitFacts (Soulgem.SpecK.AdmitsK.natIn hA.toAdmitsK (hR.rs ▸ h))) ⟨.inductDecl lps nps tys false, recs⟩ eid
  have hsrc3 : (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).ts.src = st.ts.src := by rw [x_ts]
  have hmem : ∀ y, y ∈ declLitsS st.ts.src (.inductDecl lps nps tys false) eid ↔ y ∈ declLits (.inductDecl lps nps tys false) :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hc' : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨ kL ≤ E.length := by
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · exact Or.inr (Nat.le_of_not_lt hl)
  obtain ⟨envL, hL⟩ := litPhase_exists (.inductDecl lps nps tys false) hF hc'
  have hn : NewLits (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) env envL
      ((declLitsS (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).ts.src (.inductDecl lps nps tys false) eid).filter
        (!(pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).litIn.contains ·)) := by
    have h := newLits_of (st := pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) l3 hL (fun y => by rw [hsrc3]; exact hmem y)
    rw [hsrc3, x_li] at h ⊢
    exact h
  obtain ⟨i4, l4⟩ := litRow_sound (cfg := cfg) (st := pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid)
    (e := ⟨.inductDecl lps nps tys false, recs⟩) (eid := eid) i3 l3 hL.2.1 hn
  obtain ⟨⟨con4, hix4⟩, hrs4, hnat4, hsp4, hproj4, hEr4, hon4, hsrc4⟩ :=
    litRow_same cfg (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) ⟨.inductDecl lps nps tys false, recs⟩ eid
  obtain ⟨hv1, hv2⟩ := entryRow_nested cfg st ⟨.inductDecl lps nps tys false, recs⟩ eid hcore hvp rfl hnn x_ix
  generalize st4eq : (litRow cfg (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1 = st4 at *
  have hCE : CheckEnvKR envL rec := Or.inl ⟨E, env, .inductDecl lps nps tys false, by rw [hBU]; exact hA, hL.1⟩
  have hsrc4' : st4.ts.src =
      st.ts.src := by rw [hsrc4, hsrc3]
  have hpc : ∀ r, ((freezeTs st4).cx cfg).projs r =
      (st.cx cfg).projs r := fun r => by
    show st4.projs[r]? = st.projs[r]?
    rw [hproj4, x_pr]
  have hix' : (freezeTs st4).ix =
      { st.ix with con := con4 } := by rw [freezeTs_ix, hix4, x_ix]
  have RE : RowEnv cfg (freezeTs st4)
      env envL E rec [] (.inductDecl lps nps tys false) :=
    { inv := i4.freeze
      P := hP
      PI := fun envX hX {r u fns} h => hP.2 envX rec hX r.getPrefix (hR.projF r u fns (by rw [← hpc r]; exact h))
      A := ⟨by rw [hBU]; exact hA, hL.1⟩
      bU := hBU.symm
      Ix := by
        have : IxInvR cfg.base { st.ix with con := con4 } E rec := hR.ix.setCon con4
        show IxInvR cfg.base (freezeTs _).ix E rec
        rw [hix']; exact this
      c := hc
      rs := by
        show st4.rs = rec
        rw [hrs4, x_rs]; exact hR.rs
      N := by
        show st4.natIn = true → NatRec rec
        rw [hnat4]; intro h; rcases x_nat h with h | h
        · exact hR.nat h
        · rw [hR.rs] at h; exact h
      sb := by
        show cfg.srcBase ≤ st4.ts.src.size
        rw [hsrc4']; exact Nat.le_of_eq hR.src.2.1.symm
      base := hbe.trans hL.2.1 }
  have hrow2 := hrow
  rw [hv1] at hrow2
  simp only [Bool.and_eq_true] at hrow2
  obtain ⟨hT, -, hrowN⟩ := hrow2
  have hS : (entryRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1 =
      (nestedRow cfg (freezeTs st4) ⟨.inductDecl lps nps tys false, recs⟩ st.sp lps nps tys).2.1 := hv2
  obtain ⟨ud, tr, b, fams, env', hA', hPrem, hTy, hData, hRef, hExt, hV, hFl, hinvπ, hleπ, hfrN, hlitN, hpreS, hsrcx, c, fl_ix, fl_rs⟩ :=
    nestedRow_pass RE hR.sp hrowN
  obtain ⟨fl_litIn, fl_pend, fl_lz, fl_dfs, fl_nat, fl_sp, fl_on, fl_er, fl_pj⟩ := nestedRow_fields hrowN
  have hl4 : SwLit cfg (freezeTs st4) envL := l4.freeze
  have hon' : (freezeTs st4).litOn = true ↔ kL < E.length + 1 := by
    show st4.litOn = true ↔ _
    rw [hon4, x_on]; exact lit_on_iff hon hk0 hk1 hmem
  rw [hS]
  generalize (nestedRow cfg (freezeTs st4) ⟨.inductDecl lps nps tys false, recs⟩ st.sp lps nps tys).2.1 = S at *
  have hlit : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ E.length ∧ nestFreeB tr b ud.types.length = true := by
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · exact Or.inr ⟨by omega, hFl (hon'.2 (by omega))⟩
  have hspS : S.sp = st.sp.add ⟨.inductDecl lps nps tys false, recs⟩ := by
    rw [fl_sp]; show st4.sp = _; rw [hsp4, x_sp]
  refine ⟨env', rec ++ [{ b := b, nuser := ud.types.length, tr := tr }], ⟨hinvπ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun hTk => ?_⟩
  · -- lit
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, fun s => ?_, fun s => ?_⟩
    · rw [fl_litIn, hfrN _ (hlitN s).1, ← hl4.mirror s]
    · rw [fl_litIn] at hs; rw [hfrN _ (hlitN s).1]; exact hl4.ty s hs
    · rw [fl_litIn] at hs; exact hleπ.2 (hl4.eq s hs)
    · rw [fl_pend] at hs; rw [fl_litIn]; exact hl4.pend s hs
    · exact ⟨Nat.lt_of_lt_of_le hl4.strTP.1 hpreS.size, by rw [hpreS.tm _ hl4.strTP.1]; exact hl4.strTP.2⟩
    · rw [fl_lz]; exact hl4.lzNone s
    · rw [fl_dfs]; exact hl4.dfsLit s
  · -- ix
    have h0 : IxInvR cfg.base { st.ix with con := con4 } E rec := hR.ix.setCon con4
    rw [fl_ix, hix']
    exact (((h0.addE _).addR _).addQ _).setCon c
  · rw [hspS]; exact hR.sp.add _
  · rw [fl_rs]
  · rw [fl_nat]; show st4.natIn = true → _
    rw [hnat4]; intro h; rcases x_nat h with h | h
    · exact NatRec.snoc (hR.nat h) _
    · rw [hR.rs] at h; exact NatRec.snoc h _
  · rw [fl_er]; show (_ :: st4.Erev).reverse = _; rw [hEr4, x_er, List.reverse_cons, hR.erev]
  · have hsz : (freezeTs st4).ts.src.size = cfg.srcBase := by
      show st4.ts.src.size = _; rw [hsrc4']; exact hR.src.2.1
    obtain ⟨e1, e2⟩ := hsrcx hsz
    refine ⟨hR.src.1.trans (by rw [← hsrc4']; exact e1), e2, hR.src.2.2⟩
  · intro r u fns h
    have h' : S.projs[r]? = some (u, fns) := h
    rw [fl_pj] at h'
    exact FormerOf.snoc (hR.projF r u fns (by rw [← hpc r]; exact h')) _
  · exact hbe.trans (hL.2.1.trans hleπ)
  · rw [fl_on, List.length_append]; simpa using hon'
  · obtain ⟨hAd, hFr⟩ := nested_step (base := baseU) (kL := kL) hA' hF hL hPrem hTy hData hRef hExt hV hlit hTk
    rw [hBU] at hAd
    exact ⟨hAd, hFr⟩

end Sgcheck.U.Sweep
