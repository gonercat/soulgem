import Sgcheck.U.SweepInv

/-! # The value row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem _root_.Sgcheck.U.EnvLE.typeOf_lit {a b : VEnv} (h : EnvLE a b) (sm : Name → Bool) (s : String) :
    ((typeOfEnvV sm a (litName s)).isSome = (typeOfEnvV sm b (litName s)).isSome) ∧
    ((typeOfEnvV sm a (litNameQ s)).isSome = (typeOfEnvV sm b (litNameQ s)).isSome) ∧
    ((typeOfEnvV sm a (litNameV s)).isSome = (typeOfEnvV sm b (litNameV s)).isSome) := by
  obtain ⟨h1, h2, h3⟩ := h.lit s
  simp [typeOfEnvV, h1, h2, h3]

/-- A forced lazy type is `TrK`'s image: the thunk's `trF` runs over the sweep's environment, `TrK` is about the
chain's, and `trF` is monotone in the constants' types (`trF_monoT`) and equals any `TrK` image (`trF_trK_eq`). -/
theorem trF_sweep_eq {senv genv : VEnv} (h : EnvLE senv genv) {look : Name → Option (List Name × Expr)} {kv : RecView}
    {rs : List RBlock} {lps : List Name} {e : Expr} {img t : VExpr}
    (hTr : TrK look kv genv rs lps lps.length [] [] e img)
    (ht : trF look kv (typeOfEnvV kv.small senv) rs lps linkFuel [] e = some t) : t = img :=
  trF_trK_eq hTr ((trF_monoT (fun c => h.ty _ c) (fun s => h.typeOf_lit _ s) linkFuel [] e).le t ht)

/-! ### What `cxOf` reads after a row inserts a type and an equation -/

theorem cxOf_cty (cty defs rules etas kenv shapes fams cap projs) (n : Name) :
    (cxOf cty defs rules etas kenv shapes fams cap projs).cty n = cty[n]? := rfl

/-- The δ table of the new state at a key other than the inserted one is the old table's. -/
theorem cxOf_ds_ne {defs : Std.HashMap Name (Nat × Nat × Nat)} (cty rules etas kenv shapes fams cap projs) {nm c : Name}
    (hne : c ≠ nm) (v : Nat × Nat × Nat) :
    (cxOf cty (defs.insert nm v) rules etas kenv shapes fams cap projs).ds c =
      (cxOf cty defs rules etas kenv shapes fams cap projs).ds c := by
  simp only [cxOf]
  split <;> first | rfl | (simp [Std.HashMap.getElem?_insert, hne.symm]; done)

theorem cxOf_ds_self {defs : Std.HashMap Name (Nat × Nat × Nat)} (cty rules etas kenv shapes fams cap projs) {nm : Name}
    (hr : ∀ r i, nm ≠ .num (.str r "_rule") i ∧ nm ≠ .num (.str r "_iota") i) (hk : ∀ k, nm ≠ .str k "_eta")
    (v : Nat × Nat × Nat) :
    (cxOf cty (defs.insert nm v) rules etas kenv shapes fams cap projs).ds nm = some v := by
  simp only [cxOf]
  split <;> simp_all [Std.HashMap.getElem?_insert]

/-- At the inserted key the new δ table either has the new entry or (for a key the table reads elsewhere: a rule's or
an η rule's name) is the old table. -/
theorem cxOf_ds_nm {defs : Std.HashMap Name (Nat × Nat × Nat)} (cty rules etas kenv shapes fams cap projs) (nm : Name)
    (v : Nat × Nat × Nat) :
    (cxOf cty (defs.insert nm v) rules etas kenv shapes fams cap projs).ds nm = some v ∨
    (cxOf cty (defs.insert nm v) rules etas kenv shapes fams cap projs).ds nm =
      (cxOf cty defs rules etas kenv shapes fams cap projs).ds nm := by
  simp only [cxOf]
  split <;> first | (right; rfl) | (left; simp [Std.HashMap.getElem?_insert])

theorem cxOf_ds_iota {defs : Std.HashMap Name (Nat × Nat × Nat)} (cty rules etas kenv shapes fams cap projs) (nm : Name)
    (v : Nat × Nat × Nat) (r : Name) (q : Nat) :
    (cxOf cty (defs.insert nm v) rules etas kenv shapes fams cap projs).ds (Search.iotaName r q) =
      (cxOf cty defs rules etas kenv shapes fams cap projs).ds (Search.iotaName r q) := by
  simp [cxOf, Search.iotaName]

/-- The checker's reading of the tables stays faithful when a row adds a constant's type, optionally the constant's
equation, and re-certifies the families. -/
theorem cxOK_commit {env env' : VEnv} (hle : env ≤ env') {cty defs rules etas kenv shapes fams cap projs}
    {st0 st1 : St} (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st0) (hp : StPre st0 st1)
    {nm : Name} {u t : Nat}
    (ht : t < st1.s.size ∧ ∃ ci, env'.constants nm = some ci ∧ ci.uvars = u ∧ st1.s.tm t = normLvE ci.type)
    {ent : Option (Nat × Nat × Nat)}
    (he : ∀ w, ent = some w → w.1 = u ∧ w.2.1 < st1.s.size ∧ w.2.2 < st1.s.size ∧ ∃ df, env'.defeqs df ∧
      df.uvars = u ∧ st1.s.tm w.2.1 = normLvE df.lhs ∧ st1.s.tm w.2.2 = normLvE df.rhs)
    {fams' : List NatOps.NumFam} (hf : ∀ f ∈ fams', f.Facts env') :
    CxOK env' (cxOf (cty.insert nm (u, t)) (insOpt defs nm ent) rules etas kenv
      shapes fams' cap projs) st1 := by
  have hx' := (hx.mono hle).pre hp
  refine ⟨fun {n u' t'} h => ?_, fun {n u' l r} h => ?_, fun {r q u' l rr} h => ?_,
    fun {r u' fns} h f hf => hx'.projs h f hf, hf, hx'.zero, hx'.succ, hx'.btrue, hx'.dbl⟩
  · simp only [cxOf, Std.HashMap.getElem?_insert] at h
    by_cases hn : nm = n
    · subst hn; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ht
    · simp [hn] at h; exact hx'.cty (by simpa [cxOf] using h)
  · cases ent with
    | none => exact hx'.ds h
    | some w =>
      by_cases hn : n = nm
      · subst hn
        rcases cxOf_ds_nm (cty.insert n (u, t)) rules etas kenv shapes fams' cap projs n w (defs := defs) with h1 | h1
        · simp only [insOpt] at h; rw [h1] at h; obtain rfl := Option.some.inj h
          obtain ⟨h0, hl, hr, df, hd, hu, htl, htr⟩ := he _ rfl
          exact ⟨hl, hr, df, hd, hu.trans h0.symm, htl, htr⟩
        · simp only [insOpt] at h; rw [h1] at h; exact hx'.ds (by simpa [cxOf] using h)
      · simp only [insOpt] at h; rw [cxOf_ds_ne (cty.insert nm (u, t)) rules etas kenv shapes fams' cap projs hn w] at h; exact hx'.ds (by simpa [cxOf] using h)
  · cases ent with
    | none => exact hx'.iota h
    | some w => simp only [insOpt] at h; rw [cxOf_ds_iota (cty.insert nm (u, t)) rules etas kenv shapes fams' cap projs nm w r q] at h; exact hx'.iota (by simpa [cxOf] using h)

/-! ### The lazily typed environment after a definition joins -/

theorem withLazy_constants (env : VEnv) (lz : Lazy) (c : Name) :
    (withLazy env lz).constants c = match lz.find? c with
      | some (u, th) => (th.get).map fun ty => (⟨u, ty⟩ : VConstant)
      | none => env.constants c := rfl

theorem reix_constants (base : VEnv) (con : NT VConstant) (env : VEnv) (c : Name) :
    (reix base con env).constants c = match con.find? c with | some v => some v | none => base.constants c := rfl

/-- The sweep's environment after a definition `nm` joins: it reads nothing the chain's environment `env''` lacks. -/
theorem envLE_insert {base env env'' : VEnv} {con : NT VConstant} {lz : Lazy} {nm : Name} {u : Nat} {vty : VExpr}
    {tyT : Thunk (Option VExpr)} {ty : VExpr}
    (hold : EnvLE (withLazy (reix base con base) lz) env) (hle : env ≤ env'')
    (hfresh : env.constants nm = none) (hc : ∀ c, c ≠ nm → env''.constants c = env.constants c)
    (hnm : env''.constants nm = some ⟨u, ty⟩) (hT : ∀ t, tyT.get = some t → t = ty)
    (hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s) :
    EnvLE (withLazy (reix base (con.insert nm ⟨u, vty⟩) base) (lz.insert nm (u, tyT))) env'' := by
  have key : ∀ x, nm ≠ x → (withLazy (reix base (con.insert nm ⟨u, vty⟩) base) (lz.insert nm (u, tyT))).constants x =
      (withLazy (reix base con base) lz).constants x := by
    intro x hx
    simp only [withLazy_constants, reix_constants, NT.find?_insert, hx, if_false]
  refine ⟨fun {c ci} h => ?_, fun s => ?_⟩
  · by_cases hn : nm = c
    · subst hn
      rw [withLazy_constants, NT.find?_insert] at h
      simp only [if_true] at h
      cases ht : tyT.get with
      | none => rw [ht] at h; simp at h
      | some t => rw [ht] at h; simp at h; rw [← h, hT t ht]; exact hnm
    · rw [key c hn] at h
      exact hle.1 (hold.cons h)
  · obtain ⟨h1, h2, h3⟩ := hold.lit s
    obtain ⟨n1, n2, n3⟩ := hlit s
    rw [key _ n1, key _ n2, key _ n3, hc _ (Ne.symm n1), hc _ (Ne.symm n2), hc _ (Ne.symm n3)]
    exact ⟨h1, h2, h3⟩

/-! ### The value row's table update -/

theorem runTM_u {α : Type} {m : M α} {ts : TSt} {a : α} {ts' : TSt} (h : runTM ts (TM.u m) = (.ok a, ts')) :
    m ts.u = .ok a ts'.u ∧ ts'.src = ts.src := by
  have hu : (TM.u m).run ts = match m ts.u with
      | .ok a s => .ok a { ts with u := s } | .error e s => .error e { ts with u := s } := rfl
  unfold runTM at h
  rw [hu] at h
  cases hm : m ts.u with
  | ok a' s => rw [hm] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | error e s => rw [hm] at h; simp at h

theorem _root_.Sgcheck.U.StPre.trans {a b c : St} (h1 : StPre a b) (h2 : StPre b c) : StPre a c :=
  ⟨Nat.le_trans h1.size h2.size, fun i hi => (h2.tm i (Nat.lt_of_lt_of_le hi h1.size)).trans (h1.tm i hi),
    h2.zero.trans h1.zero, h2.succ.trans h1.succ, h2.btrue.trans h1.btrue, h2.dbl.trans h1.dbl⟩

theorem _root_.Sgcheck.U.StPre.of_ext {a b : St} (h : a.Ext b) : StPre a b :=
  ⟨h.store.size, fun i hi => h.store.tm i hi, h.zero, h.succ, h.btrue, h.dbl⟩

theorem Ix.addE_con (ix : Ix) (e : KDecl) : (ix.addE e).con = ix.con := by
  unfold Ix.addE; split <;> rfl

theorem addConst_cases {env env' : VEnv} {nm : Name} {ci : VConstant} (h : env.addConst nm ci = some env') :
    env.constants nm = none ∧ (∀ c, c ≠ nm → env'.constants c = env.constants c) ∧ env'.constants nm = some ci := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · rename_i hn; cases h
    exact ⟨hn, fun c hc => by simp [Ne.symm hc], by simp⟩
theorem valueTables_core {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {tsF : TSt} {tyI' : Nat}
    {env env' : VEnv} {ci : VDefVal}
    (hinv : SwInv cfg st env) (hpre : StPre st.ts.u tsF.u) (hS : StOK env' lps.length tsF.u)
    (hsrc : tsF.src.Inv)
    (hty : tyI' < tsF.u.s.size ∧ tsF.u.s.tm tyI' = normLvE ci.type)
    (hname : ci.name = nm) (huv : ci.uvars = lps.length) (hadd : env.addConst nm ci.toVConstant = some env')
    (htyT : ∀ t, (lazyTy st lps (valTerms e.decl).1).get = some t → t = ci.type)
    (hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s)
    {ent : Option (Nat × Nat × Nat)}
    (hent : ∀ w, ent = some w → w.1 = lps.length ∧ w.2.1 < tsF.u.s.size ∧ w.2.2 < tsF.u.s.size ∧
      tsF.u.s.tm w.2.1 = normLvE ci.toDefEq.lhs ∧ tsF.u.s.tm w.2.2 = normLvE ci.value)
    {dfs' : Std.HashMap Name (Thunk (Option VDefEq))} (hdfs : DfsOK (addDq env' (ent.map fun _ => ci.toDefEq)) dfs')
    (hdk : ∀ c, c ≠ nm → dfs'[c]? = st.dfsV[c]?) :
    SwInv cfg (valueTablesWith cfg st e nm lps tsF tyI' ent dfs') (addDq env' (ent.map fun _ => ci.toDefEq)) := by
  obtain ⟨hfresh, hcne, hnm⟩ := addConst_cases hadd
  have hle : env ≤ env' := VEnv.addConst_le hadd
  have hle2 : env' ≤ addDq env' (ent.map fun _ => ci.toDefEq) := le_addDq _ _
  have hle3 : env ≤ addDq env' (ent.map fun _ => ci.toDefEq) := hle.trans hle2
  have hcon : (addDq env' (ent.map fun _ => ci.toDefEq)).constants = env'.constants := addDq_constants _ _
  have hnone : st.env.constants nm = none := by
    cases hh : st.env.constants nm with
    | none => rfl
    | some ci' => have h2 := hinv.le.cons hh; rw [hfresh] at h2; cases h2
  have hdn : st.dfsV[nm]? = none := by
    cases hh : st.dfsV[nm]? with
    | none => rfl
    | some t => have h2 := hinv.dfsKeys nm (by rw [hh]; rfl); rw [hfresh] at h2; cases h2
  have hgrows : st.Grows (valueTablesWith cfg st e nm lps tsF tyI' ent dfs') := by
    refine ⟨fun c ci h => ?_, fun c df h => ⟨c, dsNow_mono (st := st) (st' := valueTablesWith cfg st e nm lps tsF tyI' ent dfs') (nm := nm) rfl rfl hdk hdn c df h⟩⟩
    by_cases hn : nm = c
    · subst hn; rw [hnone] at h; cases h
    · simp only [valueTablesWith, withLazy_constants, reix_constants, NT.find?_insert, hn, if_false]
      rw [hinv.envEq, withLazy_constants, reix_constants] at h
      exact h
  refine ⟨?_, hS.sok, hsrc, rfl, ?_, ?_, hdfs, ?_, ?_, ?_, hinv.famsOK_of_grows hgrows rfl, ?_⟩
  · have ht : tyI' < tsF.u.s.size ∧ ∃ ci', (addDq env' (ent.map fun _ => ci.toDefEq)).constants nm = some ci' ∧
        ci'.uvars = lps.length ∧ tsF.u.s.tm tyI' = normLvE ci'.type :=
      ⟨hty.1, ci.toVConstant, by rw [hcon]; exact hnm, huv, hty.2⟩
    have he : ∀ w, ent = some w → w.1 = lps.length ∧ w.2.1 < tsF.u.s.size ∧ w.2.2 < tsF.u.s.size ∧
        ∃ df, (addDq env' (ent.map fun _ => ci.toDefEq)).defeqs df ∧ df.uvars = lps.length ∧
          tsF.u.s.tm w.2.1 = normLvE df.lhs ∧ tsF.u.s.tm w.2.2 = normLvE df.rhs := by
      intro w hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hent w hw
      refine ⟨h1, h2, h3, ci.toDefEq, ?_, huv, h4, h5⟩
      rw [addDq_defeqs]; left; simp [hw]
    exact cxOK_commit hle3 (cty := st.cty) (defs := st.defs) (rules := st.rules) (etas := st.etas) (kenv := st.kenv)
      (shapes := st.shapes) (fams := st.famL) (cap := cfg.cap) (projs := st.projs) hinv.cx hpre ht he
      (fun f hf => Soulgem.SpecK.NatOps.NumFam.Facts.mono hle3 (hinv.cx.fams f hf))
  · have hold : EnvLE (withLazy (reix cfg.base st.ix.con cfg.base) st.lz) env := hinv.envEq ▸ hinv.le
    refine envLE_insert hold hle3 hfresh (fun c hc => by rw [hcon, hcne c hc]) ?_ htyT hlit
    · rw [hcon, hnm]; rw [← huv]
  · intro c
    by_cases hn : nm = c
    · subst hn
      refine ⟨fun _ => Or.inr (by simp [valueTablesWith, NT.find?_insert]), fun _ => by rw [hcon, hnm]; rfl⟩
    · rw [hcon, hcne c (Ne.symm hn)]
      simp only [valueTablesWith, NT.find?_insert, hn, if_false]
      exact hinv.dom c
  · intro r i df h; exact hle3.2 (hinv.rul r i df h)
  · intro k df h; exact hle3.2 (hinv.eta k df h)
  · intro c hc
    by_cases hn : c = nm
    · subst hn; rw [hcon, hnm]; rfl
    · have hc' : (st.dfsV[c]?).isSome = true := by rw [← hdk c hn]; exact hc
      rw [hcon]; exact (Option.isSome_iff_exists.2 (let ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (hinv.dfsKeys c hc'); ⟨ci', hle.1 hci'⟩))
  · intro k hk
    rw [hcon]; exact (Option.isSome_iff_exists.2 (let ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (hinv.etaKeys k hk); ⟨ci', hle.1 hci'⟩))

/-- The chain adds equations only: the tables stay faithful (the constants are the same). -/
theorem SwInv.addDq {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (dq : Option VDefEq) :
    SwInv cfg st (addDq env dq) := by
  have hc := addDq_constants env dq
  have hle := le_addDq env dq
  refine ⟨h.cx.mono hle, h.su, h.src, h.envEq, ⟨fun hx => by rw [hc]; exact h.le.cons hx, fun s => by simp only [hc]; exact h.le.lit s⟩, fun c => by rw [hc]; exact h.dom c, fun c df hh => hle.2 (h.dfs c df hh), fun r i df hh => hle.2 (h.rul r i df hh), fun k df hh => hle.2 (h.eta k df hh), fun c hk => by rw [hc]; exact h.dfsKeys c hk, h.famsOK, fun k hk => by rw [hc]; exact h.etaKeys k hk⟩

theorem valueTables_inv {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {env env' : VEnv} {ci : VDefVal}
    (hinv : SwInv cfg st env) (hpre : StPre st.ts.u ts3.u) (hS3 : StOK env' lps.length ts3.u)
    (hsrc3 : ts3.src.Inv)
    (hty : tyI' < ts3.u.s.size ∧ ts3.u.s.tm tyI' = normLvE ci.type)
    (hval : ∀ v, vI = some v → v < ts3.u.s.size ∧ ts3.u.s.tm v = normLvE ci.value)
    (hname : ci.name = nm) (huv : ci.uvars = lps.length) (hadd : env.addConst nm ci.toVConstant = some env')
    (htyT : ∀ t, (lazyTy st lps (valTerms e.decl).1).get = some t → t = ci.type)
    (hvalT : ∀ x, trF st.ix.look st.ix.kv (typeOfEnvV st.ix.kv.small st.env) st.rs lps linkFuel [] (valTerms e.decl).2 =
      some x → x = ci.value)
    (hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s) :
    SwInv cfg (valueTables cfg st e nm lps ts3 tyI' vI) (addDq env' (vI.map fun _ => ci.toDefEq)) := by
  have hle : env ≤ env' := VEnv.addConst_le hadd
  cases vI with
  | none =>
    refine valueTables_core hinv hpre hS3 hsrc3 hty hname huv hadd htyT hlit (ent := none) (fun w hw => by cases hw)
      (dfs' := st.dfsV) ?_ (fun _ _ => rfl)
    intro c df h
    exact hle.2 (hinv.dfs c df h)
  | some v =>
    unfold valueTables
    simp only []
    split
    · rename_i lhs ts4 hr
      obtain ⟨hm, hs⟩ := runTM_u hr
      obtain ⟨hS4, hE4, hl4, hl4tm⟩ := ok_ofV hS3 (.const nm (ownLevels lps.length)) lhs ts4.u hm
      have hp4 : StPre ts3.u ts4.u := StPre.of_ext hE4
      have hv := hval v rfl
      refine valueTables_core hinv (hpre.trans hp4) hS4 (hs ▸ hsrc3) ⟨Nat.lt_of_lt_of_le hty.1 hp4.size,
        (hp4.tm _ hty.1).trans hty.2⟩ hname huv hadd htyT hlit
        (ent := some (lps.length, lhs, v)) ?_ ?_ ?_
      · intro w hw
        obtain rfl := Option.some.inj hw
        refine ⟨rfl, hl4, Nat.lt_of_lt_of_le hv.1 hp4.size, ?_, (hp4.tm _ hv.1).trans hv.2⟩
        rw [hl4tm]
        simp only [VDefVal.toDefEq, hname, huv]
        rfl
      · intro c df h
        by_cases hc : nm = c
        · subst hc
          simp only [Std.HashMap.getElem?_insert, beq_self_eq_true, if_true, Option.bind_some] at h
          have hh : (match (lazyTy st lps (valTerms e.decl).1).get, trF st.ix.look st.ix.kv
              (typeOfEnvV st.ix.kv.small st.env) st.rs lps linkFuel [] (valTerms e.decl).2 with
              | some ty, some x => some (⟨lps.length, .const nm (ownLevels lps.length), x, ty⟩ : VDefEq)
              | _, _ => none) = some df := h
          split at hh
          · rename_i ty x h1 h2
            obtain rfl := Option.some.inj hh
            rw [addDq_defeqs]; left
            simp only [Option.map_some, Option.toList_some, List.mem_singleton]
            rw [htyT ty h1, hvalT x h2]
            simp only [VDefVal.toDefEq, hname, huv]
            rfl
          · cases hh
        · simp only [Std.HashMap.getElem?_insert, show ¬ (nm == c) = true from by simpa using hc, if_false] at h
          exact (le_addDq env' _).2 (hle.2 (hinv.dfs c df h))
      · intro c hc
        have hnc : ¬ (nm == c) = true := by simpa using (Ne.symm hc)
        simp [Std.HashMap.getElem?_insert, hnc]
    · rename_i hr
      refine SwInv.addDq (valueTables_core hinv hpre hS3 hsrc3 hty hname huv hadd htyT hlit (ent := none)
        (fun w hw => by cases hw) (dfs' := st.dfsV) ?_ (fun _ _ => rfl)) _
      intro c df h
      exact hle.2 (hinv.dfs c df h)


/-- The state after `valueTables` extends the compacted one (a definition's `lhs` is interned) and keeps its source. -/
theorem valueTables_pre {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {env' : VEnv} (hpre : StPre st.ts.u ts3.u) (hS3 : StOK env' lps.length ts3.u) :
    StPre st.ts.u (valueTables cfg st e nm lps ts3 tyI' vI).ts.u ∧
      (valueTables cfg st e nm lps ts3 tyI' vI).ts.src = ts3.src := by
  cases vI with
  | none => exact ⟨hpre, rfl⟩
  | some v =>
    unfold valueTables
    simp only []
    split
    · rename_i lhs ts4 hr
      obtain ⟨hm, hs⟩ := runTM_u hr
      obtain ⟨-, hE4, -, -⟩ := ok_ofV hS3 (.const nm (ownLevels lps.length)) lhs ts4.u hm
      exact ⟨hpre.trans (StPre.of_ext hE4), hs⟩
    · exact ⟨hpre, rfl⟩

end Sgcheck.U.Sweep
