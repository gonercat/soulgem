module

public import Examples.Checker.CheckWF
public meta import Sgcheck.U.NestedContView
public meta import Sgcheck.U.NestedKindL
public import Sgcheck.U.Gen
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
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
import all Lean.Level
public import Sgcheck.U.GluedBlock
public import Sgcheck.U.Infer
public import Sgcheck.U.NestedAuxRule
public import Sgcheck.U.NestedIota
public import Sgcheck.U.NestedProp
public import Sgcheck.U.NestedUser

@[expose] public section

/-! # The nested step's sweep facts -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Sgcheck.U

/-- The plain blocks of a walk's records (the core step's `Nonempty` record excluded: it has no kind). -/
def plainConts (rec : List RBlock) : List SBlock :=
  rec.filterMap fun r =>
    if r.tr.types.isEmpty && r.tr.aux.isEmpty && r.nuser == r.b.ntypes && (r.b.types[0]!).name != `Nonempty
    then some r.b else none

/-- The field sorts of a block's constructors, by constructor name and field index. -/
def srtB (b : SBlock) : Name → Nat → VLevel := fun cn a =>
  match b.ctors.find? (·.name == cn) with
  | some c => (c.fields[a]?.map (·.sort)).getD default
  | none => default

def auxLinkB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d : Nat) (bJ : SBlock) (jJ : Nat) : Bool :=
  decide (jJ < bJ.ntypes) && decide ((b.types[d]!).ctors.length = (bJ.types[jJ]!).ctors.length) &&
  (List.range (b.types[d]!).ctors.length).all (fun q =>
    (auxRuleC kp tr b nuser d q).ctorI == (bJ.types[jJ]!).name &&
    (auxRuleC kp tr b nuser d q).ctorC == (iCtor bJ jJ q).name &&
    decide ((auxRuleC kp tr b nuser d q).introPar.length = bJ.nparams) &&
    decide ((auxRuleC kp tr b nuser d q).nf = (iCtor bJ jJ q).fields.length) &&
    decide ((auxRuleC kp tr b nuser d q).ctorLs.length = bJ.uvars)) &&
  bJ.level.isNeverZero

def auxCleanB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d q : Nat) : Bool :=
  decide ((auxRecTable b nuser).find? (·.1 == b.recName d) = some (b.recName d, (auxRecTable b nuser)[d - nuser]!.2)) &&
  ((nestedTr kp tr b).aux.find? (·.name == b.recName d)).isNone && ((nestedTr kp tr b).auxOfCtor? (b.recName d)).isNone &&
  ((auxRecTable b nuser).find? (·.1 == (iCtor b d q).name)).isNone &&
  ((nestedTr kp tr b).aux.find? (·.name == (iCtor b d q).name)).isNone &&
  (match (nestedTr kp tr b).auxOfCtor? (iCtor b d q).name with
    | some a => a.name == (auxOf kp tr b nuser d).name && a.key == (auxOf kp tr b nuser d).key
    | none => false) &&
  (match headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf kp tr b nuser d).key) with
    | (.const _ _, _) => true
    | _ => false)

/-- Every auxiliary member has a container among `conts` and its rules link and are clean. -/
def nestedAuxB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) : Bool :=
  (List.range b.ntypes).all fun d => decide (d < nuser) ||
    conts.any fun bJ => (List.range bJ.ntypes).any fun jJ =>
      auxLinkB kp tr b nuser d bJ jJ &&
      (List.range (b.types[d]!).ctors.length).all (auxCleanB kp tr b nuser d)


def nestedAuxWhy (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) : List String :=
  (List.range b.ntypes).filterMap fun d =>
    if d < nuser then none else
    let hd : Name := match headArgs (auxOf kp tr b nuser d).key with | (.const c _, _) => c | _ => .anonymous
    let cs := conts.filter fun bJ => bJ.types.any (·.name == hd)
    let lk := cs.any fun bJ => (List.range bJ.ntypes).any fun jJ => auxLinkB kp tr b nuser d bJ jJ
    let cl := (List.range (b.types[d]!).ctors.length).all (auxCleanB kp tr b nuser d)
    some s!"member {d} head {hd} declaring-containers {cs.length} link {lk} clean {cl}"

theorem auxCleanB_sound {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser d q : Nat} (h : auxCleanB kp tr b nuser d q = true) :
    AuxClean kp tr b nuser d q := by
  simp only [auxCleanB, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · revert h6
    cases hA : (nestedTr kp tr b).auxOfCtor? (iCtor b d q).name with
    | none => simp
    | some a =>
      intro h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      obtain ⟨hn, hk⟩ := h6
      have : a = auxOf kp tr b nuser d := by
        cases a; cases hx : auxOf kp tr b nuser d; simp_all
      rw [← this]
  · revert h7
    generalize headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf kp tr b nuser d).key) = p
    obtain ⟨hd, as⟩ := p
    cases hd <;> simp

theorem auxLinkB_sound {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser d : Nat} {bJ : SBlock} {jJ : Nat}
    (h : auxLinkB kp tr b nuser d bJ jJ = true) : AuxLink kp tr b nuser d bJ jJ := by
  simp only [auxLinkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨hj, hq⟩, hall⟩, hz⟩ := h
  refine ⟨hj, hq, fun q hq' => (hall q hq').1.1.1.1, fun q hq' => (hall q hq').1.1.1.2,
    fun q hq' => (hall q hq').1.1.2, fun q hq' => (hall q hq').1.2, fun q hq' => (hall q hq').2, hz⟩

theorem nestedAuxB_sound {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {conts : List SBlock}
    (h : nestedAuxB kp tr b nuser conts = true) {d : Nat} (hu : nuser ≤ d) (hd : d < b.ntypes) :
    ∃ bJ ∈ conts, ∃ jJ, AuxLink kp tr b nuser d bJ jJ ∧
      ∀ q < (b.types[d]!).ctors.length, AuxClean kp tr b nuser d q := by
  simp only [nestedAuxB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h d hd with h | ⟨bJ, hb, jJ, -, hl, hc⟩
  · omega
  · exact ⟨bJ, hb, jJ, auxLinkB_sound hl, fun q hq => auxCleanB_sound (hc q hq)⟩


/-! ### The user view's constructor facts, asked of U -/

def userCtorB (ub : SBlock) (o : Soulgem.Checker.Oracle) (j : Nat) (c : SCtor) : Bool :=
  decide ((c.paramTys ub.nparams).length = ub.nparams) &&
  decide (c.type = Spec.forallTel (c.paramTys ub.nparams) (Spec.forallTel (c.fields.map (·.ty))
    (ub.indApp j (ub.nparams + c.fields.length) c.idx))) &&
  decide (c.idx.length = (ub.types[j]!).indices.length) &&
  o.isType [] c.type &&
  (List.range ub.nparams).all (fun i =>
    o.defEqTy (ub.params.take i).reverse (c.paramTys ub.nparams)[i]! ub.params[i]!) &&
  (List.range c.idx.length).all (fun l =>
    o.hasType (ub.params ++ c.fields.map (·.ty)).reverse c.idx[l]! (ub.idxType j c.fields.length c.idx l)) &&
  (List.range c.fields.length).all fun a =>
    o.hasType (ub.fieldCtx c a) (c.fields[a]!).ty (.sort (c.fields[a]!).sort) &&
    o.defEqTy (ub.fieldCtx c a) (c.fields[a]!).ty (consumeAnn (c.fields[a]!).ty)

def userFactsB (tr : Translated) (b : SBlock) (nuser : Nat) (o : Soulgem.Checker.Oracle) : Bool :=
  let ub := userView tr b nuser (srtB b)
  (List.range nuser).all fun j => ((ub.types[j]!).ctors).all (userCtorB ub o j)

theorem userFacts_of_B {tr : Translated} {b : SBlock} {nu : Nat} {env₀ E : VEnv} {o : Soulgem.Checker.Oracle}
    (hwf : b.WF env₀) (hle : env₀ ≤ E) (hu : nu ≤ b.ntypes) (hf : o.Sound E b.uvars)
    (h : userFactsB tr b nu o = true) {d q : Nat} (hd : d < nu) (hdb : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) : CtorFacts E (userView tr b nu (srtB b)) d q := by
  have hdU : d < (userView tr b nu (srtB b)).ntypes := by rw [userView_ntypes hu]; exact hd
  have hqU : q < ((userView tr b nu (srtB b)).types[d]!).ctors.length := by
    rw [userView_type hd hdb]; simpa using hq
  simp only [userFactsB, List.all_eq_true, List.mem_range] at h
  have hc := h d hd _ (iCtor_mem hqU)
  have hc' : userCtorB (userView tr b nu (srtB b)) o d (iCtor (userView tr b nu (srtB b)) d q) = true := hc
  unfold userCtorB at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc'
  have htm : b.types[d]! ∈ b.types := by rw [getElem!_pos b.types d hdb]; exact List.getElem_mem hdb
  obtain ⟨hidx, hT⟩ := hwf.types _ htm
  have hty : (userView tr b nu (srtB b)).types[d]!.type = (b.types[d]!).type := by rw [userView_type hd hdb]
  have hind : (userView tr b nu (srtB b)).types[d]!.indices = (b.types[d]!).indices := by
    rw [userView_type hd hdb]
  refine ⟨hdU, hqU, fun i hi => ?_, h1, h2, hf.isType h3, fun i hi => hf.defEqTy (h4 i hi),
    fun l hl => hf.hasType (h5 l hl), fun a ha => ⟨hf.hasType (h6 a ha).1, hf.defEqTy (h6 a ha).2⟩,
    ?_, fun a ha => ?_⟩
  · obtain ⟨⟨u, h1⟩, ⟨v, h2⟩⟩ := hwf.params i hi
    exact ⟨⟨u, h1.mono hle⟩, ⟨v, h2.mono hle⟩⟩
  · rw [hty, hind]
    obtain ⟨u, h⟩ := hT; exact ⟨u, h.mono hle⟩
  · rw [hind] at ha ⊢
    obtain ⟨⟨u, h⟩, _⟩ := hidx a ha
    exact ⟨u, by simpa [List.reverse_append, userView] using h.mono hle⟩


def nestedUserConts (rec : List RBlock) : List SBlock :=
  rec.filterMap fun r =>
    if !r.tr.aux.isEmpty && r.b.large then some (userView r.tr r.b r.nuser (srtB r.b)) else none

def allConts (rec : List RBlock) : List SBlock := plainConts rec ++ nestedUserConts rec

theorem mem_nestedUserConts {rec : List RBlock} {u : SBlock} (h : u ∈ nestedUserConts rec) :
    ∃ r ∈ rec, r.tr.aux ≠ [] ∧ r.b.large = true ∧ u = userView r.tr r.b r.nuser (srtB r.b) := by
  obtain ⟨r, hr, hs⟩ := List.mem_filterMap.1 h
  split at hs
  · rename_i hc
    cases hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    exact ⟨r, hr, hc.1, hc.2, rfl⟩
  · cases hs

theorem nestedUserConts_append (rec : List RBlock) (r : RBlock) :
    nestedUserConts (rec ++ [r]) = nestedUserConts rec ++ nestedUserConts [r] := by
  simp [nestedUserConts, List.filterMap_append]

theorem nestedUserConts_plain (b : SBlock) : nestedUserConts [RBlock.plain b] = [] := by
  simp [nestedUserConts, RBlock.plain]

open Soulgem.SpecK Soulgem.SpecK.Transfer in
def NestedRefused (kp : Soulgem.Spec.KProfile) (tys : List Lean.InductiveType) (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock)
    (fams : List Fam) : Prop :=
  piGen kp tys { b, nuser := nu, tr } = [] ∧ certTypings kp tr b nu rec fams = []

def NestedExtra (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock) (env : VEnv) : Prop :=
  b.large = true → nestedAuxB kp tr b nu (allConts rec) = true ∧
    ∃ env₁, addFold env (nTypeConsts b nu) = some env₁ ∧
      ∀ d q, d < nu → d < b.ntypes → q < (b.types[d]!).ctors.length →
        CtorFacts env₁ (userView tr b nu (srtB b)) d q

end Lean4Lean.VEnv.Glued
