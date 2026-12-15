import Sgcheck.U.NestedUserSound
import Sgcheck.U.NestedAux
import Sgcheck.U.NestedAuxRule

/-! # Soundness of the restored ι rules of auxiliary members (M0)

The container `J` of the auxiliary member is a plain block `bJ` of the environment (`BlockAt bJ E`); its type
former and constructor rows are `typeRow`/`ctorRow` of `bJ` by `blockRows_type/ctor`. -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockModel

section Container
variable {bJ : SBlock} {jJ qJ : Nat} {E : VEnv} (hb : BlockAt bJ E) (hj : jJ < bJ.ntypes)
  (hq : qJ < (bJ.types[jJ]!).ctors.length)
include hb hj hq

/-- What a plain container block gives the rule of an auxiliary member: its constants at the stage, its
constructor facts, the index count. -/
theorem blockAt_container :
    E.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩ ∧
    E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩ ∧
    CtorFacts E bJ jJ qJ ∧ (iCtor bJ jJ qJ).idx.length = (bJ.types[jJ]!).indices.length := by
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2, h3, h3E⟩ := hb
  have hwt' := hwt
  rw [withTypes_eq] at hwt'
  have h23E : env₂ ≤ E := (addFold_spec h3).2.2.1.trans h3E
  have hTE : envT ≤ E := (addFold_spec h2).2.2.1.trans h23E
  have htm : bJ.types[jJ]! ∈ bJ.types := by
    rw [getElem!_pos bJ.types jJ hj]; exact List.getElem_mem hj
  have hcm : iCtor bJ jJ qJ ∈ bJ.ctors := List.mem_flatMap.2 ⟨_, htm, iCtor_mem hq⟩
  exact ⟨hTE.constants (addFold_get hwt' (List.mem_map_of_mem htm)),
    h23E.constants (addFold_get h2 (List.mem_map_of_mem hcm)), ctorFacts hwb hwt hTE hj hq,
    (hwb.syn.ctors jJ hj _ (iCtor_mem hq)).idx_len⟩

end Container

/-- The syntactic facts that link the rules of auxiliary member `d` to its container block `bJ` (member `jJ`):
the key's head is the container's type former, constructor `q` of the member restores to the container's
constructor `q` applied to the key's arguments, the counts agree, and the container's level is never zero. -/
structure AuxLink (tr : Translated) (b : SBlock) (nuser d : Nat) (bJ : SBlock) (jJ : Nat) : Prop where
  jj : jJ < bJ.ntypes
  nq : (b.types[d]!).ctors.length = (bJ.types[jJ]!).ctors.length
  nI : ∀ q < (b.types[d]!).ctors.length, (auxRuleC tr b nuser d q).ctorI = (bJ.types[jJ]!).name
  nC : ∀ q < (b.types[d]!).ctors.length, (auxRuleC tr b nuser d q).ctorC = (iCtor bJ jJ q).name
  np : ∀ q < (b.types[d]!).ctors.length, (auxRuleC tr b nuser d q).introPar.length = bJ.nparams
  nf : ∀ q < (b.types[d]!).ctors.length, (auxRuleC tr b nuser d q).nf = (iCtor bJ jJ q).fields.length
  ls : ∀ q < (b.types[d]!).ctors.length, (auxRuleC tr b nuser d q).ctorLs.length = bJ.uvars
  nz : bJ.level.isNeverZero = true

/-- The presentations of the restored ι rules of auxiliary member `d`. -/
def auxRules (tr : Translated) (b : SBlock) (nuser d : Nat) : List RuleP :=
  (List.range (b.types[d]!).ctors.length).map (auxRuleC tr b nuser d)

theorem auxRuleC_wf {tr : Translated} {b : SBlock} {nuser d q : Nat} (hd : d < b.ntypes)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length) : (auxRuleC tr b nuser d q).Wf := by
  have h := userRuleP_wf (tr := nestedTr tr b) (ar := auxRecTable b nuser) b d q hd hidx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold auxRuleC auxRuleP
  exact ⟨h1, h2, h3, h4, h5⟩


theorem blockAt_ctors_nodup {bJ : SBlock} {jJ : Nat} {E : VEnv} (hb : BlockAt bJ E) (hj : jJ < bJ.ntypes) :
    ((bJ.types[jJ]!).ctors.map (·.name)).Nodup := by
  obtain ⟨env₀, -, -, -, hwb, -⟩ := hb
  have htm : bJ.types[jJ]! ∈ bJ.types := by
    rw [getElem!_pos bJ.types jJ hj]; exact List.getElem_mem hj
  refine List.Nodup.sublist (List.Sublist.map _ ?_) (List.nodup_append.1 hwb.syn.nodup).2.1
  rw [SBlock.ctors, List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem htm)

/-- What a container block (a plain block, or the user view of an earlier nested block) gives the rule of an
auxiliary member at stage `E`: distinct names, its constants, constructor facts, index counts, constructor names. -/
structure ContAt (bJ : SBlock) (E : VEnv) : Prop where
  names : BlockNames bJ
  consts : ∀ j q, j < bJ.ntypes → q < (bJ.types[j]!).ctors.length →
    E.constants (bJ.types[j]!).name = some ⟨bJ.uvars, (bJ.types[j]!).type⟩ ∧
    E.constants (iCtor bJ j q).name = some ⟨bJ.uvars, (iCtor bJ j q).type⟩
  facts : ∀ j q, j < bJ.ntypes → q < (bJ.types[j]!).ctors.length → CtorFacts E bJ j q
  idx : ∀ j q, j < bJ.ntypes → q < (bJ.types[j]!).ctors.length →
    (iCtor bJ j q).idx.length = (bJ.types[j]!).indices.length
  nodup : ∀ j, j < bJ.ntypes → ((bJ.types[j]!).ctors.map (·.name)).Nodup

theorem ContAt.of_blockAt {bJ : SBlock} {E : VEnv} (hb : BlockAt bJ E) : ContAt bJ E :=
  ⟨hb.names, fun j q hj hq => ⟨(blockAt_container hb hj hq).1, (blockAt_container hb hj hq).2.1⟩,
    fun j q hj hq => (blockAt_container hb hj hq).2.2.1, fun j q hj hq => (blockAt_container hb hj hq).2.2.2,
    fun j hj => blockAt_ctors_nodup hb hj⟩


theorem auxRules_nodup {tr : Translated} {b : SBlock} {nuser d : Nat} {bJ : SBlock} {jJ : Nat} {E : VEnv}
    (hL : AuxLink tr b nuser d bJ jJ) (hb : ContAt bJ E) :
    ((auxRules tr b nuser d).map (·.ctorC)).Nodup := by
  have hn := hb.nodup _ hL.jj
  simp only [auxRules, List.map_map]
  refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {x y} hx hy hne h => hne ?_)
  have hx' := List.mem_range.1 hx
  have hy' := List.mem_range.1 hy
  simp only [Function.comp] at h
  rw [hL.nC x hx', hL.nC y hy'] at h
  have hx2 : x < (bJ.types[jJ]!).ctors.length := hL.nq ▸ hx'
  have hy2 : y < (bJ.types[jJ]!).ctors.length := hL.nq ▸ hy'
  have e1 : (bJ.types[jJ]!).ctors[x]! = (bJ.types[jJ]!).ctors[x] := getElem!_pos _ x hx2
  have e2 : (bJ.types[jJ]!).ctors[y]! = (bJ.types[jJ]!).ctors[y] := getElem!_pos _ y hy2
  exact nodup_map_inj (·.name) hn hx2 hy2 (by simp only [iCtor] at h; rw [e1, e2] at h; exact h)


section AuxSound
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
  {tr : Translated} {b : SBlock} {nuser d q : Nat} {bJ : SBlock} {jJ : Nat}
include henv hΓ₀

/-- The restored ι rule `(d, q)` of an auxiliary member of a nested block is sound (M0): its container is the plain
block `bJ` of the environment and is not an η type; the rows at the container's type former and constructor are
`bJ`'s, the rows at the member's recursor are the recursor row of the member's rules. -/
theorem auxRule_sound (hP : P.Mono) (hd : nuser ≤ d) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length)
    (hL : AuxLink tr b nuser d bJ jJ) (hcl : AuxClean tr b nuser d q)
    (hPT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls)
    (hPC : ∀ O ls, P O (iCtor bJ jJ q).name ls = ctorRow bJ jJ (iCtor bJ jJ q) ls)
    (hPR : ∀ O ls, P O (auxRuleC tr b nuser d q).recC ls = recRowP K (auxRules tr b nuser d) O ls)
    (hEta : ¬K.etaT (bJ.types[jJ]!).name) {env₀ : VEnv} (hwb : b.WF env₀)
    {E : VEnv} (hB : ContAt bJ E) (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hEK : E ≤ K.env)
    (hcR : E.constants (auxRuleC tr b nuser d q).recC =
      some ⟨b.recUvars, (nestedTr tr b).restore (auxRecTable b nuser) b.nparams (b.recType d)⟩)
    {df : VDefEq} (hdf : K.env.defeqs df) (hwf : df.WF E)
    (hdfe : df = restoredIota (nestedTr tr b) (auxRecTable b nuser) b d q) :
    DefeqSound K (rowO K P) df := by
  have hdfp : df = (auxRuleC tr b nuser d q).df := by rw [hdfe]; exact restoredIota_auxC hdb hcl
  subst hdfp
  have hq' : q < (bJ.types[jJ]!).ctors.length := hL.nq ▸ hq
  obtain ⟨hcT, hcC⟩ := hB.consts jJ q hL.jj hq'
  have hF := hB.facts jJ q hL.jj hq'
  have hidxJ := hB.idx jJ q hL.jj hq'
  have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length := by
    exact (hwb.syn.ctors d hdb _ (iCtor_mem hq)).idx_len
  have hp := auxRuleC_wf (tr := tr) (nuser := nuser) hdb hidx
  have hmem : auxRuleC tr b nuser d q ∈ auxRules tr b nuser d :=
    List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩
  have hsame : ∀ p' ∈ auxRules tr b nuser d, p'.pre = (auxRuleC tr b nuser d q).pre ∧
      p'.nidx = (auxRuleC tr b nuser d q).nidx := by
    intro p' hp'
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hp'
    exact ⟨rfl, rfl⟩
  have hnC := hL.nC q hq
  have hcR' : E.constants (auxRuleC tr b nuser d q).recC =
      some ⟨(auxRuleC tr b nuser d q).uvars, Soulgem.forallTel (auxRuleC tr b nuser d q).recTel
        (auxRuleC tr b nuser d q).recRes⟩ := by
    rw [hcR, userRuleP_recType (nestedTr tr b) (auxRecTable b nuser) b d q]; rfl
  have key : DefeqSound K (rowO K P) (auxRuleC tr b nuser d q).df := iota_soundAux henv hΓ₀ hP hp hmem (auxRules_nodup hL hB) hsame (hL.nI q hq) hnC (hL.np q hq)
    (hL.nf q hq) (hL.ls q hq) (fun O ls => by rw [hPT]) (fun O ls => by rw [← hnC] at hPC ⊢; exact hPC O ls)
    hPR hE hI hv hcT hcC hcR' hF hidxJ (fun ls _ => inst_ne_zero hL.nz _) hEta hEK hwf hdf
  exact @key

end AuxSound

end Lean4Lean.VEnv.Glued
#print axioms Lean4Lean.VEnv.Glued.auxRule_sound
