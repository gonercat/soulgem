import Examples.Checker.CheckWF
import Sgcheck.U.NestedContView
import Sgcheck.U.NestedKindL
import Sgcheck.U.Gen

/-! # The nested step's sweep facts

`nestedAuxB` decides the syntactic facts that link each auxiliary member of a large nested block to a container: a
plain block of the walk (`plainConts rec`). `AuxRuleFacts` takes them with the walk's invariants (the container's
block at the stage, fresh and unshared names). The user view's well-formedness is asked of U (`userWFB`), not decided
here. -/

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

def auxLinkB (tr : Translated) (b : SBlock) (nuser d : Nat) (bJ : SBlock) (jJ : Nat) : Bool :=
  decide (jJ < bJ.ntypes) && decide ((b.types[d]!).ctors.length = (bJ.types[jJ]!).ctors.length) &&
  (List.range (b.types[d]!).ctors.length).all (fun q =>
    (auxRuleC tr b nuser d q).ctorI == (bJ.types[jJ]!).name &&
    (auxRuleC tr b nuser d q).ctorC == (iCtor bJ jJ q).name &&
    decide ((auxRuleC tr b nuser d q).introPar.length = bJ.nparams) &&
    decide ((auxRuleC tr b nuser d q).nf = (iCtor bJ jJ q).fields.length) &&
    decide ((auxRuleC tr b nuser d q).ctorLs.length = bJ.uvars)) &&
  bJ.level.isNeverZero

def auxCleanB (tr : Translated) (b : SBlock) (nuser d q : Nat) : Bool :=
  decide ((auxRecTable b nuser).find? (·.1 == b.recName d) = some (b.recName d, (auxRecTable b nuser)[d - nuser]!.2)) &&
  ((nestedTr tr b).aux.find? (·.name == b.recName d)).isNone && ((nestedTr tr b).auxOfCtor? (b.recName d)).isNone &&
  ((auxRecTable b nuser).find? (·.1 == (iCtor b d q).name)).isNone &&
  ((nestedTr tr b).aux.find? (·.name == (iCtor b d q).name)).isNone &&
  (match (nestedTr tr b).auxOfCtor? (iCtor b d q).name with
    | some a => a.name == (auxOf tr b nuser d).name && a.key == (auxOf tr b nuser d).key
    | none => false) &&
  (match headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf tr b nuser d).key) with
    | (.const _ _, _) => true
    | _ => false)

/-- Every auxiliary member has a container among `conts` and its rules link and are clean. -/
def nestedAuxB (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) : Bool :=
  (List.range b.ntypes).all fun d => decide (d < nuser) ||
    conts.any fun bJ => (List.range bJ.ntypes).any fun jJ =>
      auxLinkB tr b nuser d bJ jJ &&
      (List.range (b.types[d]!).ctors.length).all (auxCleanB tr b nuser d)


/-- Why `nestedAuxB` fails, per auxiliary member: the key's head constant, how many container blocks declare it, whether
a declaring block links and whether the member's rules are clean (a refusal's attribution; untrusted). -/
def nestedAuxWhy (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) : List String :=
  (List.range b.ntypes).filterMap fun d =>
    if d < nuser then none else
    let hd : Name := match headArgs (auxOf tr b nuser d).key with | (.const c _, _) => c | _ => .anonymous
    let cs := conts.filter fun bJ => bJ.types.any (·.name == hd)
    let lk := cs.any fun bJ => (List.range bJ.ntypes).any fun jJ => auxLinkB tr b nuser d bJ jJ
    let cl := (List.range (b.types[d]!).ctors.length).all (auxCleanB tr b nuser d)
    some s!"member {d} head {hd} declaring-containers {cs.length} link {lk} clean {cl}"

theorem auxCleanB_sound {tr : Translated} {b : SBlock} {nuser d q : Nat} (h : auxCleanB tr b nuser d q = true) :
    AuxClean tr b nuser d q := by
  simp only [auxCleanB, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · revert h6
    cases hA : (nestedTr tr b).auxOfCtor? (iCtor b d q).name with
    | none => simp
    | some a =>
      intro h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      obtain ⟨hn, hk⟩ := h6
      have : a = auxOf tr b nuser d := by
        cases a; cases hx : auxOf tr b nuser d; simp_all
      rw [← this]
  · revert h7
    generalize headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf tr b nuser d).key) = p
    obtain ⟨hd, as⟩ := p
    cases hd <;> simp

theorem auxLinkB_sound {tr : Translated} {b : SBlock} {nuser d : Nat} {bJ : SBlock} {jJ : Nat}
    (h : auxLinkB tr b nuser d bJ jJ = true) : AuxLink tr b nuser d bJ jJ := by
  simp only [auxLinkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨hj, hq⟩, hall⟩, hz⟩ := h
  refine ⟨hj, hq, fun q hq' => (hall q hq').1.1.1.1, fun q hq' => (hall q hq').1.1.1.2,
    fun q hq' => (hall q hq').1.1.2, fun q hq' => (hall q hq').1.2, fun q hq' => (hall q hq').2, hz⟩

/-- `nestedAuxB`'s facts for member `d`. -/
theorem nestedAuxB_sound {tr : Translated} {b : SBlock} {nuser : Nat} {conts : List SBlock}
    (h : nestedAuxB tr b nuser conts = true) {d : Nat} (hu : nuser ≤ d) (hd : d < b.ntypes) :
    ∃ bJ ∈ conts, ∃ jJ, AuxLink tr b nuser d bJ jJ ∧
      ∀ q < (b.types[d]!).ctors.length, AuxClean tr b nuser d q := by
  simp only [nestedAuxB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h d hd with h | ⟨bJ, hb, jJ, -, hl, hc⟩
  · omega
  · exact ⟨bJ, hb, jJ, auxLinkB_sound hl, fun q hq => auxCleanB_sound (hc q hq)⟩


/-! ### The user view's constructor facts, asked of U (c34u log 91)

`(userView ..).WF` is false on a block that nests a field (the view keeps the field's `.recursive` cert at an auxiliary
index); `CtorFacts` needs only the typings below. The shape, the parameter count and the index count are syntactic. -/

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

/-- The user members' constructors of the view with sorts `srtB b`, as the oracle `o` (sound where the user types are
declared) answers. -/
def userFactsB (tr : Translated) (b : SBlock) (nuser : Nat) (o : Soulgem.Checker.Oracle) : Bool :=
  let ub := userView tr b nuser (srtB b)
  (List.range nuser).all fun j => ((ub.types[j]!).ctors).all (userCtorB ub o j)

/-- `userFactsB`'s answers are the user view's constructor facts at `E` (the environment with the user types declared). -/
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


/-- The user views of the walk's large nested records: a later nested block may nest through one of their types
(`InfoTree` through `PersistentArrayNode`). -/
def nestedUserConts (rec : List RBlock) : List SBlock :=
  rec.filterMap fun r =>
    if !r.tr.aux.isEmpty && r.b.large then some (userView r.tr r.b r.nuser (srtB r.b)) else none

/-- The containers an auxiliary member may nest through: the walk's plain blocks and the user views of its large
nested blocks. -/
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
/-- What the sweep refuses so that `Kind.nested` covers every rule a nested step adds: no hidden-projection site and no
certified typing (`certTypings` and `piGen` empty). -/
def NestedRefused (tys : List Lean.InductiveType) (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock)
    (fams : List Fam) : Prop :=
  piGen tys { b, nuser := nu, tr } = [] ∧ certTypings tr b nu rec fams = []

/-- The nested step's facts the sweep asks of U and of the walk's records (large blocks): each auxiliary member has a
container among the walk's plain blocks and links to it, and the user view's constructor facts hold at the environment
with the user types declared. -/
def NestedExtra (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock) (env : VEnv) : Prop :=
  b.large = true → nestedAuxB tr b nu (allConts rec) = true ∧
    ∃ env₁, addFold env (nTypeConsts b nu) = some env₁ ∧
      ∀ d q, d < nu → d < b.ntypes → q < (b.types[d]!).ctors.length →
        CtorFacts env₁ (userView tr b nu (srtB b)) d q

end Lean4Lean.VEnv.Glued
