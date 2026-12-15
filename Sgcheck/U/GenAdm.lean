import Sgcheck.U.NestedExtra

/-! # `AdmitsKT`: Spec_K's walk with the typing facts of every generated declaration

`AdmitsK` states what a block step adds; it does not say that the recursors, ι, η and π rules and, for a nested step,
the restored declarations are well typed at their stage (`Typed`). The sweep asks each of them before it takes the step,
so a log it accepts has an `AdmitsKT` derivation. `AdmitsKT` is `AdmitsK`'s constructors (copied) with extra premises
on the plain and the nested step. `toAdmitsK` forgets them. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested
  Lean4Lean.VEnv.Glued

inductive AdmitsKT (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : AdmitsKT base [] base []
  | core {E env rec k n} : AdmitsKT base E env rec → CoreMatches (defValOf E) (recViewG (coreAt base) E rec) env rec base k.decl →
      coreRecPinB (trClosed n E (recViewG (coreAt base) E rec) env rec) base k.decl k.recs = true → coreLogK E k = true →
      (isNonemptyDecl k.decl = true → Core.NonemptyIn base ∧ recNamedK rec `Nonempty = false) →
      AdmitsKT base (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E envP env env' envQ rec} {dv : DefinitionVal} {ci : VDefVal} : AdmitsKT base E envP rec →
      dv.safety = .safe → DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec dv.name dv.levelParams dv.type dv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.defnDecl dv) = true →
      LitsPre E (.defnDecl dv) envP env → IsLitNameG dv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.defnDecl dv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsKT base (E ++ [⟨.defnDecl dv, []⟩]) envQ rec
  | thm {E envP env env' envQ rec} {tv : TheoremVal} {ci : VDefVal} : AdmitsKT base E envP rec →
      DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec tv.name tv.levelParams tv.type tv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.thmDecl tv) = true →
      LitsPre E (.thmDecl tv) envP env → IsLitNameG tv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.thmDecl tv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsKT base (E ++ [⟨.thmDecl tv, []⟩]) envQ rec
  | opaq {E envP env env' envQ rec} {ov : OpaqueVal} {ci : VDefVal} : AdmitsKT base E envP rec → ov.isUnsafe = false →
      DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec ov.name ov.levelParams ov.type ov.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.opaqueDecl ov) = true →
      LitsPre E (.opaqueDecl ov) envP env → IsLitNameG ov.name = false →
      LitsEq env' (litsNew E (.opaqueDecl ov) env env') envQ →
      AdmitsKT base (E ++ [⟨.opaqueDecl ov, []⟩]) envQ rec
  | plain {E envP env env' envπ envQ rec lps nps tys recs n} {b : SBlock} : AdmitsKT base E envP rec →
      PlainPrem base E envP env env' envπ rec lps nps tys recs n b →
      plainRefusedB tys b = true →
      (∃ env₁ env₂, b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
        Typed env₂ (plainGen tys b) envπ) →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsKT base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b])
  | nested {E envP env env' envπ envQ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} : AdmitsKT base E envP rec →
      NestedPrem base E envP env env' envπ rec lps nps tys recs n ud b tr fams →
      Typed env (nestedGen tys tr b ud.types.length rec fams) envπ → nestedDataB tr b ud.types.length = true →
      NestedRefused tys tr b ud.types.length rec fams → NestedExtra tr b ud.types.length rec env →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsKT base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [{ b, nuser := ud.types.length, tr }])
  | quotU {E env env' rec} : AdmitsKT base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      base.constants `Eq = none → quotInK E = false → quotK E = true →
      env.QuotReady → env.addQuot = some env' → AdmitsKT base (E ++ [⟨.quotDecl, []⟩]) env' rec
  | quotAgain {E env rec} : AdmitsKT base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      quotInK E = true → AdmitsKT base (E ++ [⟨.quotDecl, []⟩]) env rec

theorem AdmitsKT.toAdmitsK {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (h : AdmitsKT base E env rec) : AdmitsK base E env rec := by
  induction h with
  | base => exact .base
  | core _ h1 h2 h3 h4 ih => exact .core ih h1 h2 h3 h4
  | defn _ h1 h2 h3 h4 h5 h6 h7 h8 ih => exact .defn ih h1 h2 h3 h4 h5 h6 h7 h8
  | thm _ h1 h2 h3 h4 h5 h6 h7 ih => exact .thm ih h1 h2 h3 h4 h5 h6 h7
  | opaq _ h1 h2 h3 h4 h5 h6 h7 h8 ih => exact .opaq ih h1 h2 h3 h4 h5 h6 h7 h8
  | plain _ hp _ _ h13 ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
    exact .plain ih h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13
  | nested _ hp _ _ _ _ h16 ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hp
    exact .nested ih h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h16
  | quotU _ h1 h2 h3 h4 h5 h6 ih => exact .quotU ih h1 h2 h3 h4 h5 h6
  | quotAgain _ h1 h2 ih => exact .quotAgain ih h1 h2

end Sgcheck.U
