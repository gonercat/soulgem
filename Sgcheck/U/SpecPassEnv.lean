module

public import Sgcheck.U.SpecPass
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Lean.Data.KVMap
import all Lean.Expr

@[expose] public section

/-! # The index lemmas of the Spec checks, at any environment -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested

theorem plainPinT_eq_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv) (hc : coreAt base = fun _ => true)
    (n : Nat) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (b : SBlock) :
    plainPinT km n ix env₂ s.rs lps nps tys recs b = plainPin km (coreAt base) n s.E env₂ s.rs lps nps tys recs b := by
  have hI' := (hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR (RBlock.plain b)
  have hk := hI'.kv (km := km)
  unfold plainPinT plainPin trClosed
  simp only [hI.look, hc, recViewG_open]
  rw [hk]

theorem plainSpecB_sound_env {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (env₂ : VEnv) (hS : sp.Inv s.E)
    (hc : coreAt base = fun _ => true) {n : Nat} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {b : SBlock} (h : plainSpecB km n ix sp env₂ s.rs lps nps tys recs b = true) :
    notNested s.E nps tys = true ∧ plainPin km (coreAt base) n s.E env₂ s.rs lps nps tys recs b = true ∧
    uniformK lps nps tys = true ∧ stagesK s.E (.inductDecl lps nps tys false) = true ∧
    ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts km.prof b).map (·.1), IsLitNameG x = false := by
  unfold plainSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, h3, ?_, blockNamesPlainB_sound h5⟩
  · unfold notNested; rw [← hI.np]; exact h1
  · rw [← plainPinT_eq_env hI env₂ hc]; exact h2
  · rw [← stagesB_eq hS]; exact h4


theorem coreMatches_of_check_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv)
    (hc : coreAt base = fun _ => true) {n : Nat} {d : Declaration}
    (hT : ∀ c ∈ declConsts d, ∃ img, TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) env₂ s.rs c.2.1
      c.2.1.length [] [] c.2.2 img)
    (h : coreMatchB km n ix env₂ s.rs base d = true) :
    CoreMatches km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) env₂ s.rs base d := by
  have himg : ∀ c ∈ declConsts d, coreImgB km n ix env₂ s.rs base c = true →
      ∃ ci, base.constants c.1 = some ci ∧ ci.uvars = c.2.1.length ∧
        TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) env₂ s.rs c.2.1 c.2.1.length [] [] c.2.2 ci.type := by
    intro c hcm hb
    unfold coreImgB at hb
    cases hbase : base.constants c.1 with
    | none => simp [hbase] at hb
    | some ci =>
      simp only [hbase, Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨hu, hf⟩ := hb
      obtain ⟨img, hk⟩ := hT c hcm
      have hf' : trF km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs)
          (typeOfEnvV (recViewG km (coreAt base) s.E s.rs).small env₂) s.rs c.2.1 n [] c.2.2 = some ci.type := by
        have := hI.kv (km := km); have := hI.look
        simp only [hc, recViewG_open, ← hI.kv, ← hI.look]
        simpa using hf
      have := trF_trK_eq hk hf'
      subst this
      exact ⟨ci, rfl, hu, hk⟩
  unfold coreMatchB at h
  cases d with
  | quotDecl =>
    left
    refine ⟨rfl, fun c hc' hn => ?_⟩
    have := List.all_eq_true.mp h c hc'
    simp [hn] at this
  | axiomDecl v =>
    right
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hne, hall⟩, hs⟩ := h
    refine ⟨by simpa using hne, fun c hcm => himg c hcm (List.all_eq_true.mp hall c hcm), ?_⟩
    simpa [coreShapeB] using hs
  | inductDecl lps nps tys u =>
    right
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hne, hall⟩, hs⟩ := h
    refine ⟨by simpa using hne, fun c hcm => himg c hcm (List.all_eq_true.mp hall c hcm), ?_⟩
    unfold coreShapeB at hs
    match tys, u, hs with
    | [t], false, hs => exact ⟨rfl, t, rfl, by simpa using hs⟩
  | defnDecl _ => simp [coreShapeB] at h
  | thmDecl _ => simp [coreShapeB] at h
  | opaqueDecl _ => simp [coreShapeB] at h
  | mutualDefnDecl _ => simp [coreShapeB] at h

theorem coreRecPinT_eq_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv) (hc : coreAt base = fun _ => true)
    (n : Nat) (d : Declaration) (recs : List KRec) :
    coreRecPinT km n ix env₂ s.rs base d recs = coreRecPinB km (trClosed km.prof n s.E (recViewG km (coreAt base) s.E s.rs) env₂ s.rs)
      base d recs := by
  unfold coreRecPinT trClosed
  simp only [hI.look, hc, recViewG_open, hI.kv]

theorem coreSpecB_sound_env {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (env₂ : VEnv) (hS : sp.Inv s.E)
    (hc : coreAt base = fun _ => true) (hN : Core.NonemptyIn km.prof base) {n : Nat} {k : KDecl}
    (hT : ∀ c ∈ declConsts k.decl, ∃ img, TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) env₂ s.rs c.2.1
      c.2.1.length [] [] c.2.2 img)
    (h : coreSpecB km n ix sp env₂ s.rs base k = true) :
    CoreMatches km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) env₂ s.rs base k.decl ∧
    coreRecPinB km (trClosed km.prof n s.E (recViewG km (coreAt base) s.E s.rs) env₂ s.rs) base k.decl k.recs = true ∧
    coreLogK s.E k = true ∧
    (isNonemptyDecl k.decl = true → Core.NonemptyIn km.prof base ∧ recNamedK s.rs `Nonempty = false) := by
  unfold coreSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨coreMatches_of_check_env hI env₂ hc hT h1, by rw [← coreRecPinT_eq_env hI env₂ hc]; exact h2,
    by rw [← coreLogB_eq hS (hI.np) k]; exact h3, fun hn => ⟨hN, ?_⟩⟩
  simpa [hn] using h4


theorem _root_.Soulgem.SpecK.Transfer.IxInv.buildK_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) :
    buildK km.prof linkFuel ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env₂) s.rs lps nps tys =
      buildE km (fun _ => true) linkFuel s.E env₂ s.rs lps nps tys := by
  unfold buildE
  simp only [recViewG_open]
  rw [hI.look, hI.kv]

end Sgcheck.U
