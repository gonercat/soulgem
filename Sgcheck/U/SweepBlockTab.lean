module

public import Sgcheck.U.SweepPlain
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Prelude
import all Lean.Data.Name
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index

@[expose] public section

/-! # A block row's tables keep `SwInv` -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem blockTables_inv {cfg : Cfg} {st stF : SwSt} {env envF : VEnv} (N : List Name) (hinv : SwInv cfg st env)
    (hle : env ≤ envF)
    (hcx : CxOK envF (stF.cx cfg) stF.ts.u) (hsu : SOk stF.ts.u) (hsrc : stF.ts.src.Inv)
    (henvF : stF.env = withLazy (reix cfg.base stF.ix.con cfg.base) st.lz) (hlz : stF.lz = st.lz)
    (hdfs : stF.dfsV = st.dfsV) (hfams : stF.fams = st.fams)
    (hconF : ∀ c, c ∉ N → stF.ix.con.find? c = st.ix.con.find? c)
    (hconN : ∀ c, c ∈ N → ∃ v, stF.ix.con.find? c = some v ∧ envF.constants c = some v)
    (hfrN : ∀ c, c ∉ N → envF.constants c = env.constants c)
    (hnoneN : ∀ c, c ∈ N → env.constants c = none)
    (hlitN : ∀ s, litName s ∉ N ∧ litNameQ s ∉ N ∧ litNameV s ∉ N)
    (hrul : ∀ (r : Name) (i : Nat) (df : VDefEq), (stF.rulesV.getD r #[])[i]? = some df → envF.defeqs df)
    (heta : ∀ (k : Name) (df : VDefEq), stF.etasV[k]? = some df → envF.defeqs df)
    (hetaK : ∀ k, (stF.etasV[k]?).isSome → (envF.constants k).isSome)
    (hds : ∀ c df, st.dsNow c = some df → ∃ c', stF.dsNow c' = some df) :
    SwInv cfg stF envF := by
  have hold : EnvLE st.env env := hinv.le
  have hsame : ∀ c, c ∉ N → stF.env.constants c = st.env.constants c := by
    intro c hc
    rw [henvF, hinv.envEq, withLazy_constants, withLazy_constants, reix_constants, reix_constants, hconF c hc]
  have hstN : ∀ c, c ∈ N → st.env.constants c = none := by
    intro c hc
    cases h : st.env.constants c with
    | none => rfl
    | some ci => have := hold.cons h; rw [hnoneN c hc] at this; cases this
  have hel : EnvLE stF.env envF := by
    refine ⟨fun {c ci} h => ?_, fun s => ?_⟩
    · by_cases hc : c ∈ N
      · obtain ⟨v, hv1, hv2⟩ := hconN c hc
        rw [henvF, withLazy_constants] at h
        cases hl : st.lz.find? c with
        | some p =>
          rw [hl] at h
          have : st.env.constants c = some ci := by rw [hinv.envEq, withLazy_constants, hl]; exact h
          rw [hstN c hc] at this; cases this
        | none =>
          rw [hl, reix_constants, hv1] at h
          cases h; exact hv2
      · rw [hsame c hc] at h
        rw [hfrN c hc]; exact hold.cons h
    · obtain ⟨h1, h2, h3⟩ := hold.lit s
      obtain ⟨n1, n2, n3⟩ := hlitN s
      rw [hsame _ n1, hsame _ n2, hsame _ n3, hfrN _ n1, hfrN _ n2, hfrN _ n3]
      exact ⟨h1, h2, h3⟩
  have hgrows : st.Grows stF := by
    refine ⟨fun c ci h => ?_, hds⟩
    by_cases hc : c ∈ N
    · rw [hstN c hc] at h; cases h
    · rw [hsame c hc]; exact h
  refine ⟨hcx, hsu, hsrc, ?_, hel, ?_, ?_, hrul, heta, ?_, ?_, hetaK⟩
  · rw [henvF, hlz]
  · intro c
    by_cases hc : c ∈ N
    · obtain ⟨v, hv1, hv2⟩ := hconN c hc
      refine ⟨fun _ => Or.inr (by rw [hv1]; rfl), fun _ => by rw [hv2]; rfl⟩
    · rw [hfrN c hc, hconF c hc]; exact hinv.dom c
  · intro c df h; rw [hdfs] at h; exact hle.2 (hinv.dfs c df h)
  · intro c hk; rw [hdfs] at hk
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv.dfsKeys c hk)
    exact Option.isSome_iff_exists.2 ⟨ci, hle.1 hci⟩
  · intro f hf
    rw [hfams] at hf
    exact Soulgem.SpecK.NatOps.NumFam.Facts.mono hle (hinv.famsOK f hf)

end Sgcheck.U.Sweep

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem vhead_foldl_app (as : List VExpr) : ∀ f : VExpr, vhead (as.foldl .app f) = vhead f := by
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; rw [List.foldl_cons, ih]; rfl

theorem lamBody_foldl_app (as : List VExpr) : ∀ f : VExpr, lamBody f = f → lamBody (as.foldl .app f) = as.foldl .app f := by
  induction as with
  | nil => intro f h; exact h
  | cons a as ih => intro f _; rw [List.foldl_cons]; exact ih _ (by simp [lamBody])

theorem lamBody_lamTel (Δ : List VExpr) (c : Name) (ls : List VLevel) (as : List VExpr) :
    lamBody (Spec.lamTel Δ (appN (.const c ls) as)) = appN (.const c ls) as := by
  induction Δ with
  | nil => exact lamBody_foldl_app as _ (by simp [lamBody])
  | cons A Δ ih => simp only [Spec.lamTel, lamBody]; exact ih

theorem vhead_lamBody_lamTel (Δ : List VExpr) (c : Name) (ls : List VLevel) (as : List VExpr) :
    vhead (lamBody (Spec.lamTel Δ (appN (.const c ls) as))) = c := by
  rw [lamBody_lamTel]; unfold appN; rw [vhead_foldl_app]; rfl

end Sgcheck.U.Sweep
