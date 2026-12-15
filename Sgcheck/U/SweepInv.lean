import Sgcheck.U.SweepCore
import Sgcheck.U.SpecFresh
import Sgcheck.U.SweepSound

/-! # The sweep-to-chain relation `SwInv` and the value row

`SwInv cfg st env` says the state's tables are faithful to the chain environment `env` (Spec_K's environment at the
current position): `CxOK` (every id the checker reads means what `env` says), the structural part of the checker's
state, and the lazily typed environment `st.env` reads no constant `env` does not have, with the same string-literal
constants. The tables are only ever SUBSETS of the chain (literals and equations the chain holds that the sweep has not
offered are fine), so `SwInv` is monotone in `env`. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- The structural part of the checker's state (what stays true when the caches are emptied). -/
structure SOk (st : St) : Prop where
  store : st.s.Inv
  cx0 : 0 < st.cx.size
  ctx {c A p} : st.cx[c]? = some (A, p) → 0 < c → A < st.s.size ∧ p < c

theorem _root_.Sgcheck.U.StOK.sok {env : VEnv} {U : Nat} {st : St} (h : StOK env U st) : SOk st := ⟨h.store, h.cx0, h.ctx⟩

/-- A fresh declaration's state: the caches emptied, `StOK` at any environment and universe count. -/
theorem SOk.fresh {ts : TSt} (h : SOk ts.u) (env : VEnv) (U : Nat) : StOK env U (Sweep.fresh ts).u where
  store := h.store
  cx0 := h.cx0
  ctx := h.ctx
  wc hr := by
    have h0 : (Sweep.fresh ts).u.wc = {} := rfl
    rw [h0] at hr; simp at hr
  wh hr := by
    have h0 : (Sweep.fresh ts).u.wh = {} := rfl
    rw [h0] at hr; simp at hr
  inf hr := by
    have h0 : (Sweep.fresh ts).u.inf = {} := rfl
    rw [h0] at hr; simp at hr
  chk hr := by
    have h0 : (Sweep.fresh ts).u.chk = {} := rfl
    rw [h0] at hr; simp at hr
  eqv hr := by
    have h0 : (Sweep.fresh ts).u.eqv = {} := rfl
    rw [h0] at hr; simp at hr
  il hr := by
    have h0 : (Sweep.fresh ts).u.il = {} := rfl
    rw [h0] at hr; simp at hr
  lm := by
    intro n i k j hj
    have h0 : (Sweep.fresh ts).u.lm = {} := rfl
    rw [h0] at hj; simp at hj

/-- Every equation a definition's thunk can yield is the chain's. -/
def DfsOK (env : VEnv) (dfsV : Std.HashMap Name (Thunk (Option VDefEq))) : Prop :=
  ∀ (c : Name) (df : VDefEq), ((dfsV[c]?).bind fun (t : Thunk (Option VDefEq)) => t.get) = some df → env.defeqs df

structure SwInv (cfg : Cfg) (st : SwSt) (env : VEnv) : Prop where
  cx : CxOK env (st.cx cfg) st.ts.u
  su : SOk st.ts.u
  src : st.ts.src.Inv
  envEq : st.env = withLazy (reix cfg.base st.ix.con cfg.base) st.lz
  le : EnvLE st.env env
  /-- the chain's constants are the base's and the index's names (`namesAbsentB` reads the index) -/
  dom : IxDom cfg.base st.ix env
  dfs : DfsOK env st.dfsV
  /-- the ι and η equations offered to the family search are the chain's (Spec's own rules, `hav`) -/
  rul : ∀ (r : Name) (i : Nat) (df : VDefEq), (st.rulesV.getD r #[])[i]? = some df → env.defeqs df
  eta : ∀ (k : Name) (df : VDefEq), st.etasV[k]? = some df → env.defeqs df
  /-- every equation key of `dfsV` names a constant of the chain (a new definition's key is fresh, so an insertion never
  replaces an offered equation) -/
  dfsKeys : ∀ c, (st.dfsV[c]?).isSome → (env.constants c).isSome
  /-- the certified families' facts, in the certification environment (`certEnv`, a sub-environment of the chain) -/
  famsOK : ∀ f ∈ st.fams, f.Facts (certEnv cfg st)
  /-- every key of `etasV` names a constant of the chain (a block's η keys are its constructor names, fresh, so an insertion never replaces an offered rule) -/
  etaKeys : ∀ k, (st.etasV[k]?).isSome → (env.constants k).isSome

/-- A later state offers every constant and equation an earlier one did (the tables only grow). -/
def SwSt.Grows (st st' : SwSt) : Prop :=
  (∀ c ci, st.env.constants c = some ci → st'.env.constants c = some ci) ∧
  (∀ c df, st.dsNow c = some df → ∃ c', st'.dsNow c' = some df)

theorem certEnv_le (cfg : Cfg) {st st' : SwSt} (h : st.Grows st') : certEnv cfg st ≤ certEnv cfg st' :=
  ⟨fun hc => h.1 _ _ hc, fun hd => hd.elim Or.inl fun ⟨c, hc⟩ => Or.inr (h.2 c _ hc)⟩

/-- The certification environment is a sub-environment of the chain's. -/
theorem certEnv_le_chain {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (hb : cfg.base ≤ env) :
    certEnv cfg st ≤ env :=
  ⟨fun hc => h.le.cons hc, fun hd => hd.elim (fun hb' => hb.2 hb') fun ⟨c, hc⟩ => by
    unfold SwSt.dsNow at hc
    split at hc
    · rename_i r i; exact h.rul r i _ hc
    · rename_i r i; exact h.rul r i _ hc
    · rename_i k; exact h.eta k _ hc
    · rename_i hn
      cases hd : st.dfsV[c]? with
      | none => rw [hd] at hc; simp at hc
      | some t => rw [hd] at hc; exact h.dfs c _ (by rw [hd]; exact hc)⟩

/-- A step that leaves the rule tables and every definition but `nm` alone offers every equation it offered (`nm` had
none). -/
theorem dsNow_mono {st st' : SwSt} {nm : Name} (hr : st'.rulesV = st.rulesV) (he : st'.etasV = st.etasV)
    (hd : ∀ c, c ≠ nm → st'.dfsV[c]? = st.dfsV[c]?) (hn : st.dfsV[nm]? = none) :
    ∀ c df, st.dsNow c = some df → st'.dsNow c = some df := by
  intro c df h
  unfold SwSt.dsNow at h ⊢
  rw [hr, he]
  split at h
  · rename_i r i; simpa using h
  · rename_i r i; simpa using h
  · rename_i k; simpa using h
  · rename_i hh
    by_cases hc : c = nm
    · subst hc; rw [hn] at h; simp at h
    · rw [hd c hc]; exact h

theorem SwInv.famsOK_of_grows {cfg : Cfg} {st st' : SwSt} {env : VEnv} (h : SwInv cfg st env) (hg : st.Grows st')
    (hf : st'.fams = st.fams) : ∀ f ∈ st'.fams, f.Facts (certEnv cfg st') := fun f hf' =>
  Soulgem.SpecK.NatOps.NumFam.Facts.mono (certEnv_le cfg hg) (h.famsOK f (hf ▸ hf'))

/-- A declaration's start: the translator's state over the sweep's store and checker state is `TOK`. -/
theorem fresh_tc_get {ts : TSt} {t : Nat} {x : Nat × Nat × Nat} (h : (Sweep.fresh ts).tc[t]? = some x) : t = 0 := by
  have h0 : (Sweep.fresh ts).tc = #[(0, 0, 0)] := rfl
  rw [h0] at h
  obtain ⟨hl, -⟩ := Array.getElem?_eq_some_iff.1 h
  simp at hl; omega

theorem tok_fresh {env : VEnv} {tcx : TCx} {ts : TSt} (hx : CxOK env tcx.u ts.u) (hsu : SOk ts.u)
    (hs : ts.src.Inv) (hle : EnvLE tcx.env tcx.genv)
    (hcl : tcx.cl = true → LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed tcx.kv.core tcx.recs) :
    TOK env tcx (Sweep.fresh ts) where
  hu := hsu.fresh env tcx.Us.length
  hx := hx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  hs := hs
  hle := hle
  low h := by simp [Sweep.fresh] at h
  cl := hcl
  hlen := rfl
  t0 := ⟨rfl, rfl⟩
  ids h := by simp [Sweep.fresh] at h
  tcSid t h0 ht := by simp [Sweep.fresh] at ht; omega
  tcAll t ht := by
    have : t = 0 := by simp [Sweep.fresh] at ht; omega
    subst this
    exact ⟨0, [], [], TCh.zero⟩
  tcG {t c Γk Γ} h := by
    have key := @fresh_tc_get ts
    cases h with
    | zero => rfl
    | succ h1 h2 _ _ _ => exact absurd (key h1) (by omega)
  ctx {t c Γk Γ} h := by
    have key := @fresh_tc_get ts
    cases h with
    | zero =>
      refine ⟨hsu.cx0, ?_, ?_, fun A hA => absurd hA List.not_mem_nil⟩
      · simp [Γx, ctxOf]
      · exact trivial
    | succ h1 h2 _ _ _ => exact absurd (key h1) (by omega)
  memoT h := by simp [Sweep.fresh] at h
  memo h := by simp [Sweep.fresh] at h
  fns h := by simp [Sweep.fresh] at h
  pm h := by simp [Sweep.fresh] at h

end Sgcheck.U.Sweep
