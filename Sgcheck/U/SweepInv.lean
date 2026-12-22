module

public import Sgcheck.U.SweepCore
public import Sgcheck.U.SpecFresh
public import Sgcheck.U.SweepSound
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Data.Name
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The sweep-to-chain relation `SwInv` and the value row -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- The structural part of the checker's state (what stays true when the caches are emptied). -/
structure SOk (st : St) : Prop where
  store : st.s.Inv

theorem _root_.Sgcheck.U.StOK.sok {env : VEnv} {U : Nat} {st : St} (h : StOK env U st) : SOk st := ⟨h.store⟩

theorem SOk.fresh {ts : TSt} (h : SOk ts.u) (env : VEnv) (U : Nat) : StOK env U (Sweep.fresh ts).u where
  store := h.store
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
  nat hr := by
    have h0 : (Sweep.fresh ts).u.nat = {} := rfl
    rw [h0] at hr; simp at hr
  lit hr := by
    have h0 : (Sweep.fresh ts).u.lit = {} := rfl
    rw [h0] at hr; simp at hr

/-- Every equation a definition's thunk can yield is the chain's. -/
def DfsOK (env : VEnv) (dfsV : Std.HashMap Name (Thunk (Option VDefEq))) : Prop :=
  ∀ (c : Name) (df : VDefEq), ((dfsV[c]?).bind fun (t : Thunk (Option VDefEq)) => t.get) = some df → env.defeqs df

structure SwInv (cfg : Cfg) (st : SwSt) (env : VEnv) : Prop where
  cx : CxOK env (st.cx cfg) st.ts.u
  su : SOk st.ts.u
  src : st.ts.src.Inv
  envEq : st.env = withLazy (reix cfg.base st.ix.con cfg.base) st.lz
  le : EnvLE st.env env
  dom : IxDom cfg.base st.ix env
  dfs : DfsOK env st.dfsV
  rul : ∀ (r : Name) (i : Nat) (df : VDefEq), (st.rulesV.getD r #[])[i]? = some df → env.defeqs df
  eta : ∀ (k : Name) (df : VDefEq), st.etasV[k]? = some df → env.defeqs df
  dfsKeys : ∀ c, (st.dfsV[c]?).isSome → (env.constants c).isSome
  famsOK : ∀ f ∈ st.fams, f.Facts env
  etaKeys : ∀ k, (st.etasV[k]?).isSome → (env.constants k).isSome

/-- A later state offers every constant and equation an earlier one did (the tables only grow). -/
def SwSt.Grows (st st' : SwSt) : Prop :=
  (∀ c ci, st.env.constants c = some ci → st'.env.constants c = some ci) ∧
  (∀ c df, st.dsNow c = some df → ∃ c', st'.dsNow c' = some df)

theorem certEnv_le (cfg : Cfg) {st st' : SwSt} (h : st.Grows st') : certEnv cfg st ≤ certEnv cfg st' :=
  ⟨fun hc => h.1 _ _ hc, fun hd => hd.elim Or.inl fun ⟨c, hc⟩ => Or.inr (h.2 c _ hc)⟩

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

theorem SwInv.famsOK_mono {cfg : Cfg} {st : SwSt} {env env' : VEnv} (h : SwInv cfg st env) (hle : env ≤ env') :
    ∀ f ∈ st.fams, f.Facts env' := fun f hf =>
  Soulgem.SpecK.NatOps.NumFam.Facts.mono hle (h.famsOK f hf)

theorem fresh_tc_get {ts : TSt} {t : Nat} {x : Nat × Nat × Nat} (h : (Sweep.fresh ts).tc[t]? = some x) : t = 0 := by
  have h0 : (Sweep.fresh ts).tc = #[(0, 0, 0)] := rfl
  rw [h0] at h
  obtain ⟨hl, -⟩ := Array.getElem?_eq_some_iff.1 h
  simp at hl; omega

theorem tok_fresh {kp : Soulgem.Spec.KProfile} {env : VEnv} {tcx : TCx} {ts : TSt} (hx : CxOK env tcx.u ts.u) (hsu : SOk ts.u)
    (hs : ts.src.Inv) (hle : EnvLE tcx.env tcx.genv)
    (hcl : tcx.cl = true → LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed kp tcx.kv.core tcx.recs) :
    TOK kp env tcx (Sweep.fresh ts) where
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
      have h0 : TM.tcXs (Sweep.fresh ts).tc 0 = #[] := by
        unfold TM.tcXs; cases (Sweep.fresh ts).tc.size <;> simp [TM.tcXs.go]
      refine ⟨⟨by rw [h0]; rfl, fun x hx => by rw [h0] at hx; simp at hx, fun i hi => absurd hi (by rw [h0]; simp),
        trivial⟩, fun A hA => absurd hA List.not_mem_nil⟩
    | succ h1 h2 _ _ _ => exact absurd (key h1) (by omega)
  memoT h := by simp [Sweep.fresh] at h
  memo h := by simp [Sweep.fresh] at h
  fns h := by simp [Sweep.fresh] at h
  pm h := by simp [Sweep.fresh] at h

end Sgcheck.U.Sweep
