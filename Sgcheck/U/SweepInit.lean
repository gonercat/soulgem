import Sgcheck.U.SweepUsweep
import Sgcheck.U.SweepPlain
import Sgcheck.U.SweepNestedEntry
import Sgcheck.U.SweepCoreEntry

/-! # The fold's start state satisfies `Rr 0`

`usweep_sound` takes `Rr cfg d [] st0 cfg.base []` for `initSt`'s state as a hypothesis. This file proves it, so the
whole-log theorem does not assume a state no run reaches. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

theorem store_empty_inv : (({} : Store)).Inv where
  v_size := rfl
  r_size := rfl
  node i x h := by
    have : (({} : Store).nodes)[i]? = none := TArr.getElem?_eq_none (by simp [TArr.size])
    rw [this] at h; cases h
  closed i := by
    show (tmOf (({} : Store).v) i).ClosedN (({} : Store).r[i]?.getD 0)
    have h1 : (({} : Store).v)[i]? = none := TArr.getElem?_eq_none (by simp [TArr.size])
    have h2 : (({} : Store).r)[i]? = none := TArr.getElem?_eq_none (by simp [TArr.size])
    simp only [tmOf, h1, h2, Option.getD_none]
    exact trivial

/-- `St.init`'s four constants, in its own order. -/
theorem normLvE_const_nil (n : Name) : normLvE (.const n []) = .const n [] := rfl

/-- `St.init`'s four constants, in its own order. -/
theorem stInit_facts (s : Store) (hs : s.Inv) :
    (St.init s).s.Inv ∧ s.Le (St.init s).s ∧
    ((St.init s).zero < (St.init s).s.size ∧ (St.init s).s.tm (St.init s).zero = .const ``Nat.zero []) ∧
    ((St.init s).succ < (St.init s).s.size ∧ (St.init s).s.tm (St.init s).succ = .const ``Nat.succ []) ∧
    ((St.init s).btrue < (St.init s).s.size ∧ (St.init s).s.tm (St.init s).btrue = .const ``Bool.true []) ∧
    ((St.init s).dbl < (St.init s).s.size ∧ (St.init s).s.tm (St.init s).dbl = normLvE Soulgem.Spec.dblV) := by
  unfold St.init
  obtain ⟨i1, l1, lt1, t1⟩ := Store.ofV_spec hs (.const ``Nat.zero [])
  generalize s.ofV (.const ``Nat.zero []) = A at i1 l1 lt1 t1 ⊢
  obtain ⟨s1, z⟩ := A
  dsimp only
  obtain ⟨i2, l2, lt2, t2⟩ := Store.ofV_spec i1 (.const ``Nat.succ [])
  generalize s1.ofV (.const ``Nat.succ []) = B at i2 l2 lt2 t2 ⊢
  obtain ⟨s2, sc⟩ := B
  dsimp only
  obtain ⟨i3, l3, lt3, t3⟩ := Store.ofV_spec i2 (.const ``Bool.true [])
  generalize s2.ofV (.const ``Bool.true []) = C at i3 l3 lt3 t3 ⊢
  obtain ⟨s3, bt⟩ := C
  dsimp only
  obtain ⟨i4, l4, lt4, t4⟩ := Store.ofV_spec i3 Soulgem.Spec.dblV
  generalize s3.ofV Soulgem.Spec.dblV = D at i4 l4 lt4 t4 ⊢
  obtain ⟨s4, db⟩ := D
  dsimp only
  have l24 := l2.trans (l3.trans l4)
  have l34 := l3.trans l4
  refine ⟨i4, l1.trans (l2.trans (l3.trans l4)), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨lt4, t4⟩⟩
  · exact Nat.lt_of_lt_of_le lt1 (l24.size)
  · rw [l24.tm _ lt1, t1]; exact normLvE_const_nil _
  · exact Nat.lt_of_lt_of_le lt2 l34.size
  · rw [l34.tm _ lt2, t2]; exact normLvE_const_nil _
  · exact Nat.lt_of_lt_of_le lt3 l4.size
  · rw [l4.tm _ lt3, t3]; exact normLvE_const_nil _

theorem base_noLit (s : String) : Core.coreEnv.constants (litName s) = none := by
  cases h : Core.coreEnv.constants (litName s) with
  | none => rfl
  | some c =>
    have hm := Core.lookupC_mem (show Core.lookupC Core.coreConsts (litName s) = some c from h)
    have hm' : litName s ∈ Core.coreConsts.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
    have := List.all_eq_true.mp coreConsts_notRoot _ hm'
    simp [isLitNameG_litName] at this

theorem nt_nil_find {α : Type} (c : Name) : (NT.nil : NT α).find? c = none := by
  simp [NT.find?, NT.findK]

theorem reix_nil (base : VEnv) : reix base NT.nil base = base := by
  refine VEnv.ext ?_ rfl
  funext c
  show (match (NT.nil : NT VConstant).find? c with | some v => some v | none => base.constants c) = base.constants c
  rw [nt_nil_find]

theorem withLazy_nil (env : VEnv) : withLazy env NT.nil = env := by
  refine VEnv.ext ?_ rfl
  funext c
  show (match (NT.nil : Lazy).find? c with
    | some (u, th) => (th.get).map fun ty => (⟨u, ty⟩ : VConstant)
    | none => env.constants c) = env.constants c
  rw [nt_nil_find]

theorem EnvLE.refl' (e : VEnv) : EnvLE e e := ⟨id, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem cxOK_empty {env : VEnv} {shapes : Std.HashMap Name Search.RecShape} {cap : Nat} {st : St}
    (hz : st.zero < st.s.size ∧ st.s.tm st.zero = .const ``Nat.zero [])
    (hs : st.succ < st.s.size ∧ st.s.tm st.succ = .const ``Nat.succ [])
    (hb : st.btrue < st.s.size ∧ st.s.tm st.btrue = .const ``Bool.true [])
    (hd : st.dbl < st.s.size ∧ st.s.tm st.dbl = normLvE Soulgem.Spec.dblV) :
    CxOK env (cxOf {} {} {} {} {} shapes [] cap {}) st where
  cty h := by simp [cxOf] at h
  ds h := by
    simp only [cxOf] at h
    split at h <;> simp at h
  iota h := by
    simp only [cxOf, Search.iotaName] at h
    simp at h
  projs h := by simp [cxOf] at h
  fams f hf := by simp [cxOf] at hf
  zero := hz
  succ := hs
  btrue := hb
  dbl := hd

theorem cxOK_shapes {env : VEnv} {cty defs rules etas kenv fams cap projs} {s s2 : Std.HashMap Name Search.RecShape} {st : St}
    (h : CxOK env (cxOf cty defs rules etas kenv s fams cap projs) st) :
    CxOK env (cxOf cty defs rules etas kenv s2 fams cap projs) st :=
  ⟨h.cty, h.ds, h.iota, h.projs, h.fams, h.zero, h.succ, h.btrue, h.dbl⟩

theorem rulesVAdd_mem (S : List VDefEq) : ∀ (dqs : List VDefEq) (m : Std.HashMap Name (Array VDefEq)),
    (∀ dq ∈ dqs, dq ∈ S) → (∀ (r : Name) (i : Nat) (df : VDefEq), (m.getD r #[])[i]? = some df → df ∈ S) →
    ∀ (r : Name) (i : Nat) (df : VDefEq), ((rulesVAdd m dqs).getD r #[])[i]? = some df → df ∈ S := by
  intro dqs
  induction dqs with
  | nil => intro m _ hm; exact hm
  | cons dq dqs ih =>
    intro m hd hm
    simp only [rulesVAdd, List.foldl_cons]
    refine ih _ (fun x hx => hd x (List.mem_cons_of_mem _ hx)) fun r i df h => ?_
    by_cases hr : vhead (lamBody dq.lhs) = r
    · subst hr
      rw [Std.HashMap.getD_insert_self] at h
      rw [Array.getElem?_push] at h
      split at h
      · exact (Option.some.inj h) ▸ hd dq (List.mem_cons_self ..)
      · exact hm _ _ _ h
    · rw [Std.HashMap.getD_insert, if_neg (by simpa using hr)] at h
      exact hm _ _ _ h

theorem stInit_cx (s : Store) : (St.init s).cx = #[(0, 0)] := by
  unfold St.init
  generalize s.ofV (.const ``Nat.zero []) = A; obtain ⟨s1, z⟩ := A; dsimp only

theorem sok_stInit : SOk (St.init ({} : Store)) := by
  obtain ⟨i, -⟩ := stInit_facts {} store_empty_inv
  refine ⟨i, ?_, fun {c A p} hc h0 => ?_⟩
  · rw [stInit_cx]; decide
  · rw [stInit_cx] at hc
    rcases Nat.lt_or_ge c 1 with h1 | h1
    · omega
    · rw [Array.getElem?_eq_none (by simp; omega)] at hc; cases hc

theorem initSt_Rr {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (h : initSt d cap memoR zI = .ok (cfg, st0)) (hI : (srcOf d).Inv) : Rr cfg d [] st0 cfg.base [] := by
  have hbase := initSt_base h
  unfold initSt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i st strTP heq
    cases h
    unfold initSw at heq
    generalize hI1 : iotaSlots Core.coreEnv { u := St.init {}, src := srcOf d } ∅ Core.coreDefeqs = A at heq
    obtain ⟨ts1, rules, tr⟩ := A
    dsimp only at heq
    generalize hI2 : runTM ts1 (TM.u (M.ofV strTy)) = B at heq
    obtain ⟨sres, ts2⟩ := B
    cases sres with
    | error e => dsimp only at heq; cases heq
    | ok sP =>
      dsimp only at heq
      have hp := Option.some.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨hs0, -, hz, hsu, hbt, hdb⟩ := stInit_facts {} store_empty_inv
      have hcx0 := cxOK_empty (env := Core.coreEnv) (shapes := {}) (cap := cap) hz hsu hbt hdb
      have hit := iotaSlots_sound (envR := Core.coreEnv) (envF := Core.coreEnv) (cty := {}) (defs := {}) (etas := {})
        (kenv := {}) (shapes := {}) (fams := []) (cap := cap) (projs := {}) (dqs := Soulgem.Core.coreDefeqs)
        (fun dq hdq => hdq) (fun dq _ hd => detB_sound hd) (({ u := St.init {}, src := srcOf d } : TSt), ∅, #[]) hcx0 sok_stInit
      have e1 : Soulgem.Core.coreDefeqs.foldl (iotaStep Core.coreEnv) (({ u := St.init {}, src := srcOf d } : TSt), ∅, #[]) = (ts1, rules, tr) := hI1
      rw [e1] at hit
      obtain ⟨hc1, hso1, hpre1, hsrc1⟩ := hit
      obtain ⟨hso2, hpre2, hlt2, htm2, hsrc2⟩ := sok_ofV_run hso1 hI2
      have hsrc : ts2.src = srcOf d := hsrc2.trans hsrc1
      have hcx2 := hc1.pre hpre2
      refine ⟨⟨?_, hso2, ?_, ?_, EnvLE.refl' _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
        SpS.Inv.empty, rfl, (fun hn => by cases hn), rfl, ⟨?_, ?_, ?_⟩, ?_, VEnv.LE.rfl⟩
      · exact cxOK_shapes hcx2
      · rw [hsrc]; exact hI
      · exact (withLazy_nil _).symm.trans (congrArg (fun e => withLazy e NT.nil) (reix_nil _).symm)
      · intro c; simp [Ix.empty, nt_nil_find]
      · intro c df h; simp at h
      · intro r i df h
        exact rulesVAdd_mem Soulgem.Core.coreDefeqs Soulgem.Core.coreDefeqs {} (fun _ h => h) (fun r i df h => by simp at h) r i df h
      · intro k df h; simp at h
      · intro c h; simp at h
      · intro f hf; simp at hf
      · intro k h; simp at h
      · intro s; simp; exact base_noLit s ▸ rfl
      · intro s h; simp at h
      · intro s h; simp at h
      · intro s h; simp at h
      · exact ⟨hlt2, by rw [htm2]⟩
      · intro s; exact nt_nil_find _
      · intro s; left; simp
      · have := IxInv.empty Core.coreEnv
        rw [← reix_nil Core.coreEnv] at this
        exact this
      · rw [hsrc]; exact SStore.Ext.refl _
      · show ts2.src.size = ts2.src.size; rfl
      · show ts2.src.size = (srcOf d).size; rw [hsrc]
      · intro r u fns h; simp [SwSt.cx, cxOf] at h

theorem initSt_litOn {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (h : initSt d cap memoR zI = .ok (cfg, st0)) : st0.litOn = false := by
  unfold initSt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i st strTP heq
    cases h
    unfold initSw at heq
    generalize iotaSlots Core.coreEnv { u := St.init {}, src := srcOf d } ∅ Core.coreDefeqs = A at heq
    obtain ⟨ts1, rules, tr⟩ := A
    dsimp only at heq
    generalize runTM ts1 (TM.u (M.ofV strTy)) = B at heq
    obtain ⟨sres, ts2⟩ := B
    cases sres with
    | error e => dsimp only at heq; cases heq
    | ok sP =>
      dsimp only at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      rfl

/-- THE CLAIM with the start state discharged: only `PiInjK`, the three entry lemmas and `hrecs` remain. -/
theorem usweep_sound_init {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK) (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : (srcOf d).Inv)
    (hrecs : ∀ (k : Nat) (x : KDecl × Array Nat), (claimLog d)[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [])
    (hcoreE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (CoreP cfg))
    (hplainE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (PlainP cfg))
    (hnestedE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (NestedP cfg))
    (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsKT cfg.base ((claimLog d).map Prod.fst) env rec :=
  usweep_sound hP hinit hE hI (initSt_Rr hinit hI) (initSt_litOn hinit) hrecs hcoreE hplainE hnestedE hacc

theorem hrecs_of_eid {d : Dec} (hE : Sgcheck.EidInv d) :
    ∀ (k : Nat) (x : KDecl × Array Nat), (claimLog d)[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [] := by
  intro k x hx hv
  obtain ⟨n, hn, -⟩ := claimLog_idx hx
  obtain ⟨h1, h2, h3⟩ := hE.recs0 hn
  cases hd : x.1.decl <;> simp only [hd, valTV, Option.isSome_none] at hv
  all_goals first | exact h1 _ hd | exact h2 _ hd | exact h3 _ hd | cases hv

/-- THE CLAIM: a log the sweep accepts is admitted by `AdmitsKT` over the core, given `PiInjK` alone (the start state,
the three entry lemmas and the decoder's record shape are proved). -/
theorem usweep_sound_pi {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK) (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : (srcOf d).Inv)
    (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsKT cfg.base ((claimLog d).map Prod.fst) env rec :=
  usweep_sound_init hP hinit hE hI (hrecs_of_eid hE) (core_entry hP (initSt_base hinit))
    (plain_entry hP (initSt_base hinit)) (nested_entry hP (initSt_base hinit)) hacc

/-- THE CLAIM from the export's lines: `d` is the decoder's fold over them (`decodeFile` runs this fold line by line, with the
header check on top), the start state and the sweep's verdict are `initSt`'s and `foldRows`'s, and `PiInjK` is the only
hypothesis. -/
theorem usweep_sound_lines {ls : List String} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hP : PiInjK)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsKT cfg.base ((claimLog d).map Prod.fst) env rec :=
  usweep_sound_pi hP hinit (Sgcheck.decodeLines_eid Sgcheck.EidInv.empty hd)
    (Sgcheck.srcOf_inv (Sgcheck.decodeLines_inv Sgcheck.DecInv.empty hd)) hacc

#print axioms initSt_Rr
#print axioms usweep_sound_lines

end Sgcheck.U.Sweep
