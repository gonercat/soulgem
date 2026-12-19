module

public import Sgcheck.U.Meta
public import Sgcheck.U.Compact
public import Sgcheck.U.Block
import all Init.Data.Array.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Grind.Lemmas
import all Init.Prelude
import all Lean.Data.Name
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The sweep's tables against the chain -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK Soulgem.SpecK.Transfer Lean4Lean.VEnv

theorem CxOK.mono {env env' : VEnv} (hle : env ≤ env') {cx : Cx} {st : St} (hx : CxOK env cx st) :
    CxOK env' cx st where
  cty h := by
    obtain ⟨ht, ci, hc, hu, htm⟩ := hx.cty h
    exact ⟨ht, ci, hle.1 hc, hu, htm⟩
  ds h := by
    obtain ⟨hl, hr, df, hdf, hu, htl, htr⟩ := hx.ds h
    exact ⟨hl, hr, df, hle.2 hdf, hu, htl, htr⟩
  iota h := by
    obtain ⟨df, hdf, hu, htl, htr, hD⟩ := hx.iota h
    refine ⟨df, hle.2 hdf, hu, htl, htr, fun i hi => ?_⟩
    obtain ⟨h0, T, qs, rest, hh, hs, hd⟩ := hD i hi
    exact ⟨h0, T, qs, rest, hh.mono hle, hs, hd⟩
  projs h f hf := by
    obtain ⟨hlt, fe, Cs, h1, ⟨T, hT⟩, h3, hD⟩ := hx.projs h f hf
    refine ⟨hlt, fe, Cs, h1, ⟨T, hT.mono hle⟩, h3, fun i hi => ?_⟩
    obtain ⟨h0, T, qs, rest, hh, hs, hd⟩ := hD i hi
    exact ⟨h0, T, qs, rest, hh.mono hle, hs, hd⟩
  fams f hf := Soulgem.SpecK.NatOps.NumFam.Facts.mono hle (hx.fams f hf)
  zero := hx.zero
  succ := hx.succ
  btrue := hx.btrue
  dbl := hx.dbl

structure StPre (st st' : St) : Prop where
  size : st.s.size ≤ st'.s.size
  tm : ∀ i, i < st.s.size → st'.s.tm i = st.s.tm i
  zero : st'.zero = st.zero
  succ : st'.succ = st.succ
  btrue : st'.btrue = st.btrue
  dbl : st'.dbl = st.dbl

theorem CxOK.pre {env : VEnv} {cx : Cx} {st st' : St} (hx : CxOK env cx st) (h : StPre st st') : CxOK env cx st' where
  cty hc := let ⟨ht, ci, h1, h2, h3⟩ := hx.cty hc
    ⟨Nat.lt_of_lt_of_le ht h.size, ci, h1, h2, (h.tm _ ht).trans h3⟩
  ds hd := let ⟨hl, hr, df, h1, h2, h3, h4⟩ := hx.ds hd
    ⟨Nat.lt_of_lt_of_le hl h.size, Nat.lt_of_lt_of_le hr h.size, df, h1, h2,
      (h.tm _ hl).trans h3, (h.tm _ hr).trans h4⟩
  iota hd := let ⟨hl, hr, _⟩ := hx.ds hd; let ⟨df, h1, h2, h3, h4, h5⟩ := hx.iota hd
    ⟨df, h1, h2, (h.tm _ hl).trans h3, (h.tm _ hr).trans h4, h5⟩
  projs hp f hf := let ⟨hlt, fe, Cs, h1, h2, h3, h4⟩ := hx.projs hp f hf
    ⟨Nat.lt_of_lt_of_le hlt h.size, fe, Cs, (h.tm _ hlt).trans h1, by rw [h.tm _ hlt]; exact h2, h3, h4⟩
  fams := hx.fams
  zero := h.zero ▸ ⟨Nat.lt_of_lt_of_le hx.zero.1 h.size, (h.tm _ hx.zero.1).trans hx.zero.2⟩
  succ := h.succ ▸ ⟨Nat.lt_of_lt_of_le hx.succ.1 h.size, (h.tm _ hx.succ.1).trans hx.succ.2⟩
  btrue := h.btrue ▸ ⟨Nat.lt_of_lt_of_le hx.btrue.1 h.size, (h.tm _ hx.btrue.1).trans hx.btrue.2⟩
  dbl := h.dbl ▸ ⟨Nat.lt_of_lt_of_le hx.dbl.1 h.size, (h.tm _ hx.dbl.1).trans hx.dbl.2⟩

theorem compactTo_pre {env : VEnv} {U : Nat} {st0 st st' : St} {roots rs : Array Nat}
    (hS : st.s.Inv) (hm : st0.s.size ≤ st.s.size) (hpre : ∀ i, i < st0.s.size → st.s.tm i = st0.s.tm i)
    (hz : st.zero = st0.zero) (hsu : st.succ = st0.succ) (hb : st.btrue = st0.btrue) (hd : st.dbl = st0.dbl)
    (h : M.compactTo st0.s.size roots st = .ok rs st') :
    StOK env U st' ∧ StPre st0 st' ∧ rs.size = roots.size ∧
      ∀ (j : Nat) (hj : j < roots.size) (hj' : j < rs.size), rs[j] < st'.s.size ∧ st'.s.tm rs[j] = st.s.tm roots[j] := by
  obtain ⟨hS', hm', hlow, hsz, hroot⟩ := compactTo_spec (env := env) (U := U) hS hm h
  have hst : st'.zero = st.zero ∧ st'.succ = st.succ ∧ st'.btrue = st.btrue ∧ st'.dbl = st.dbl := by
    unfold M.compactTo at h; dsimp only at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  exact ⟨hS', ⟨hm', fun i hi => (hlow i hi).trans (hpre i hi), hst.1.trans hz, hst.2.1.trans hsu,
    hst.2.2.1.trans hb, hst.2.2.2.trans hd⟩, hsz, hroot⟩

end Sgcheck.U
