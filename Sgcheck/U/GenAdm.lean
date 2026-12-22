module

public import Sgcheck.U.NestedExtra
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # `AdmitsKT`: Spec_K's walk with the typing facts of every generated declaration -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested
  Lean4Lean.VEnv.Glued

def AxWF (ax : List Name) (ov : OpaqueVal) (env : VEnv) (ci : VDefVal) : Prop :=
  ov.name ∈ ax ∧ ov.value = ov.type ∧ env.IsType ci.uvars [] ci.type

inductive AdmitsKT (km : Soulgem.SpecK.KMode) (ax : List Name) (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : AdmitsKT km ax base [] base []
  | core {E env rec k n} : AdmitsKT km ax base E env rec → CoreMatches km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec base k.decl →
      coreRecPinB km (trClosed km.prof n E (recViewG km (coreAt base) E rec) env rec) base k.decl k.recs = true → coreLogK E k = true →
      (isNonemptyDecl k.decl = true → Core.NonemptyIn km.prof base ∧ recNamedK rec `Nonempty = false) →
      AdmitsKT km ax base (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E envP env env' envQ rec} {dv : DefinitionVal} {ci : VDefVal} : AdmitsKT km ax base E envP rec →
      dv.safety = .safe → DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec dv.name dv.levelParams dv.type dv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.defnDecl dv) = true →
      LitsPre E (.defnDecl dv) envP env → IsLitNameG dv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.defnDecl dv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsKT km ax base (E ++ [⟨.defnDecl dv, []⟩]) envQ rec
  | thm {E envP env env' envQ rec} {tv : TheoremVal} {ci : VDefVal} : AdmitsKT km ax base E envP rec →
      DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec tv.name tv.levelParams tv.type tv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.thmDecl tv) = true →
      LitsPre E (.thmDecl tv) envP env → IsLitNameG tv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.thmDecl tv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsKT km ax base (E ++ [⟨.thmDecl tv, []⟩]) envQ rec
  | opaq {E envP env env' envQ rec} {ov : OpaqueVal} {ci : VDefVal} : AdmitsKT km ax base E envP rec → ov.isUnsafe = false →
      DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec ov.name ov.levelParams ov.type ov.value ci →
      (DefWF env ci ∨ AxWF ax ov env ci) → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.opaqueDecl ov) = true →
      LitsPre E (.opaqueDecl ov) envP env → IsLitNameG ov.name = false →
      LitsEq env' (litsNew E (.opaqueDecl ov) env env') envQ →
      AdmitsKT km ax base (E ++ [⟨.opaqueDecl ov, []⟩]) envQ rec
  | plain {E envP env env' envπ envQ rec lps nps tys recs n} {b : SBlock} : AdmitsKT km ax base E envP rec →
      PlainPrem km base E envP env env' envπ rec lps nps tys recs n b →
      plainRefusedB km.prof tys b = true →
      (∃ env₁ env₂, b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
        Typed env₂ (plainGen km.prof tys b) envπ) →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsKT km ax base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b])
  | nested {E envP env env' envπ envQ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} : AdmitsKT km ax base E envP rec →
      NestedPrem km base E envP env env' envπ rec lps nps tys recs n ud b tr fams →
      Typed env (nestedGen km.prof tys tr b ud.types.length rec fams) envπ → nestedDataB km.prof tr b ud.types.length = true →
      NestedRefused km.prof tys tr b ud.types.length rec fams → NestedExtra km.prof tr b ud.types.length rec env →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsKT km ax base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [{ b, nuser := ud.types.length, tr }])
  | quotU {E env env' rec} : AdmitsKT km ax base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      base.constants `Eq = none → quotInK E = false → quotK E = true →
      env.QuotReady → Spec.addQuotK km.prof env = some env' → AdmitsKT km ax base (E ++ [⟨.quotDecl, []⟩]) env' rec
  | quotAgain {E env rec} : AdmitsKT km ax base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      quotInK E = true → AdmitsKT km ax base (E ++ [⟨.quotDecl, []⟩]) env rec

theorem AdmitsKT.toAdmitsK {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (h : AdmitsKT km [] base E env rec) : AdmitsK km base E env rec := by
  induction h with
  | base => exact .base
  | core _ h1 h2 h3 h4 ih => exact .core ih h1 h2 h3 h4
  | defn _ h1 h2 h3 h4 h5 h6 h7 h8 ih => exact .defn ih h1 h2 h3 h4 h5 h6 h7 h8
  | thm _ h1 h2 h3 h4 h5 h6 h7 ih => exact .thm ih h1 h2 h3 h4 h5 h6 h7
  | opaq _ h1 h2 h3 h4 h5 h6 h7 h8 ih => exact .opaq ih h1 h2 (h3.resolve_right fun h => by cases h.1) h4 h5 h6 h7 h8
  | plain _ hp _ _ h13 ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    exact .plain ih h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13
  | nested _ hp _ _ _ _ h16 ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hp
    exact .nested ih h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h16
  | quotU _ h1 h2 h3 h4 h5 h6 ih => exact .quotU ih h1 h2 h3 h4 h5 h6
  | quotAgain _ h1 h2 ih => exact .quotAgain ih h1 h2

theorem AdmitsKT.steps {ax : List Name} {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (h : AdmitsKT km ax base E env rec) : Steps km.prof base E env rec := by
  induction h with
  | base => exact .base
  | core _ hc _ hlog hne ih => exact .step ih (.core (CoreMatches.coreLike hc) (coreLogK_neOk ih.inv.le hlog hne))
  | defn _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.defn himg.1 hadd)) (litsEq_grow heq)
  | thm _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (Step.thm (dfs := [_]) himg.1 hadd rfl)) (litsEq_grow heq)
  | opaq _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.opaq himg.1 hadd)) (litsEq_grow heq)
  | plain _ hp _ _ heq ih =>
    obtain ⟨hb, _, _, hadd, _, _, _, _, hpre, _, hpi⟩ := hp
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.plain (buildK_names hb) hadd)) (piEnvK_grow hpi))
      (litsEq_grow heq)
  | nested _ hp _ _ _ _ heq ih =>
    obtain ⟨hne, haux, _, hnwf, hadd, himg, _, _, _, _, _, hpre, _, hpi⟩ := hp
    simp only [coreAt_of_hbase hbase] at *
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.nested haux (nestedE_auxHeads hne)
      (nested_names hne) (nested_nuser_le hne hnwf himg) hadd)) (piEnvK_grow hpi)) (litsEq_grow heq)
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

theorem AdmitsKT.natIn {ax : List Name} {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsKT km ax base E env rec) (h : NatRec rec) : NatIn km.prof env := by
  have mono : ∀ {e e' : VEnv}, e ≤ e' → NatIn km.prof e → NatIn km.prof e' :=
    fun hle ⟨e₀, e₁, ha, hl⟩ => ⟨e₀, e₁, ha, hl.trans hle⟩
  induction H with
  | base => exact absurd h (by decide)
  | core _ _ _ _ _ ih =>
    unfold coreRecK at h
    split at h
    · rcases List.mem_append.mp h with hr | hb
      · exact ih hr
      · have := congrArg (fun r : RBlock => r.b.uvars) (List.mem_singleton.mp hb)
        simp [natBlock, Core.nonemptyBlock, RBlock.plain] at this
    · exact ih h
  | defn _ _ _ _ hadd _ hI _ hE ih =>
    exact mono (((hI.le.trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le) (ih h)
  | thm _ _ _ hadd _ hI _ hE ih =>
    exact mono (((hI.le.trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le) (ih h)
  | opaq _ _ _ _ hadd _ hI _ hE ih => exact mono ((hI.le.trans (VEnv.addConst_le hadd)).trans hE.le) (ih h)
  | @plain E envP env env' envπ envQ rec lps nps tys recs _ b _ hp _ _ hE ih =>
    obtain ⟨_, _, _, hadd, _, _, _, _, hI, _, hπ⟩ := hp
    rcases List.mem_append.mp h with hr | hb
    · exact mono ((((hI.le.trans (SBlock.add_le' hadd)).trans (plainEnvK_le _ _ _)).trans (piEnvK_le hπ)).trans hE.le)
        (ih hr)
    · obtain rfl : natBlock = b := by
        have := List.mem_singleton.mp hb
        injection this
      exact ⟨env, env', hadd, ((plainEnvK_le _ _ _).trans (piEnvK_le hπ)).trans hE.le⟩
  | nested _ hp _ _ _ _ hE ih =>
    obtain ⟨_, haux, _, _, hadd, _, _, _, _, _, _, hI, _, hπ⟩ := hp
    rcases List.mem_append.mp h with hr | hb
    · refine mono ?_ (ih hr)
      obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := addNested_spec hadd
      exact (hI.le.trans (((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans
        (addFold_spec h3).2.2.1).trans (SpecK.foldl_addDefEq_le _ _)).trans (SpecK.foldl_addDefEq_le _ _))).trans
        ((piEnvK_le hπ).trans hE.le)
    · exfalso
      have := congrArg (fun r : RBlock => r.tr.aux) (List.mem_singleton.mp hb)
      exact haux this.symm
  | quotU _ _ _ _ _ _ hA ih => exact mono (QuotId.addQuot_le hA) (ih h)
  | quotAgain _ _ _ ih => exact ih h

end Sgcheck.U
