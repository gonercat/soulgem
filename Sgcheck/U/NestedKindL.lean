module

public import Sgcheck.U.NestedAuxSound
public import Sgcheck.U.NestedAuxEta13
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The key's arguments of an auxiliary member are closed over the block's parameters -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

theorem headArgs_args_closed {n : Nat} {e : VExpr} (h : e.ClosedN n) : ∀ a ∈ (headArgs e).2, a.ClosedN n := by
  have h' : (Spec.appN (headArgs e).1 (headArgs e).2).ClosedN n := by rw [Soulgem.appN_headArgs]; exact h
  exact (Soulgem.Nested.closedN_appN_inv h').2

theorem auxParsPre_of_key {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser d q : Nat} (hcl : AuxClean kp tr b nuser d q)
    (hk : (auxOf kp tr b nuser d).key.ClosedN b.nparams) : AuxParsPre (auxRuleC kp tr b nuser d q) b.nparams := by
  obtain ⟨Ic, Ils, Ds, hk'⟩ := hcl.keyHead
  have e : auxHead kp tr b nuser d q = (Ic, Ils, Ds) := by simp [auxHead, hk']
  have hr := Soulgem.headArgs_remap
    (fun i => (b.pre + (iCtor b d q).fields.length) - 1 - id (b.nparams - 1 - i)) 0 (auxOf kp tr b nuser d).key
  have hp : place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf kp tr b nuser d).key =
      remap (fun i => (b.pre + (iCtor b d q).fields.length) - 1 - id (b.nparams - 1 - i)) (auxOf kp tr b nuser d).key 0 := rfl
  rw [← hp, hk'] at hr
  refine ⟨(headArgs (auxOf kp tr b nuser d).key).2, ?_, headArgs_args_closed hk⟩
  have h2 := congrArg Prod.snd hr
  simp only at h2
  show (auxHead kp tr b nuser d q).2.2 = _
  rw [e]
  exact h2

#print axioms auxParsPre_of_key
end Lean4Lean.VEnv.Glued

/-! # The kind of a nested block that eliminates into any sort (M0 rules) -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The recursor rows of the auxiliary members. -/
def auxRecRows (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (K : Base) (O : Oracle) (c : Name)
    (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ j, nuser ≤ j ∧ j < b.ntypes ∧ c = nrecName b nuser j ∧ recRowA K (auxRules kp tr b nuser j) O ls τ

/-- The block declares the name `c` (a type former, a constructor or a recursor). -/
def BlockHas (b : SBlock) (c : Name) : Prop :=
  (∃ j < b.ntypes, c = (b.types[j]!).name) ∨ (∃ j < b.ntypes, ∃ c' ∈ (b.types[j]!).ctors, c = c'.name) ∨
    ∃ d < b.ntypes, c = b.recName d

/-- The rows of a large nested block: its own at its names, the containers' at theirs. -/
def nestedRows (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) (K : Base) (O : Oracle)
    (c : Name) (ls : List VLevel) (τ : Tok) : Prop :=
  (c ∈ nestedNames tr b nuser ∧
    (userRows kp tr b nuser (auxRecTable b nuser) K O c ls τ ∨ auxRecRows kp tr b nuser K O c ls τ)) ∨
  (c ∉ nestedNames tr b nuser ∧ blockRows kp K conts O c ls τ)

theorem nestedRows_mono {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) (K : Base)
    {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ) (c : Name) (ls : List VLevel) (τ : Tok) :
    nestedRows kp tr b nuser conts K O c ls τ → nestedRows kp tr b nuser conts K O' c ls τ := by
  rintro (⟨h1, h3 | ⟨j, hj, hjb, hc, h⟩⟩ | ⟨h1, h2⟩)
  · exact .inl ⟨h1, .inl (userRows_mono tr b nuser _ K hO c ls τ h3)⟩
  · exact .inl ⟨h1, .inr ⟨j, hj, hjb, hc, recRowA_mono K _ hO h⟩⟩
  · exact .inr ⟨h1, blockRows_mono K conts O O' hO c ls τ h2⟩

section Extract
variable {tr : Translated} {b : SBlock} {nuser : Nat} {conts : List SBlock} {K : Base}

theorem mem_nestedNames_rec {d : Nat} (hdb : d < b.ntypes) : nrecName b nuser d ∈ nestedNames tr b nuser := by
  rw [nestedNames_eq]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hdb))

theorem mem_nestedNames_type {d : Nat} (hu : nuser ≤ b.ntypes) (hd : d < nuser) (hdb : d < b.ntypes) :
    (b.types[d]!).name ∈ nestedNames tr b nuser := by
  rw [nestedNames_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_))
  rw [getElem!_pos b.types d hdb]
  exact List.mem_iff_getElem.2 ⟨d, by simp [SBlock.ntypes] at hu hdb ⊢; omega, List.getElem_take⟩

theorem mem_nestedNames_ctor {d q : Nat} (hu : nuser ≤ b.ntypes) (hd : d < nuser) (hdb : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) : (iCtor b d q).name ∈ nestedNames tr b nuser := by
  rw [nestedNames_eq]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, ?_, iCtor_mem hq⟩)))
  rw [getElem!_pos b.types d hdb]
  exact List.mem_iff_getElem.2 ⟨d, by simp [SBlock.ntypes] at hu hdb ⊢; omega, List.getElem_take⟩

variable (hN : UNames b nuser) (hu : nuser ≤ b.ntypes)
include hN hu

theorem nestedRows_auxRec {kp : Soulgem.Spec.KProfile} {d : Nat} (hd : nuser ≤ d) (hdb : d < b.ntypes) (O : Oracle) (ls : List VLevel) :
    nestedRows kp tr b nuser conts K O (nrecName b nuser d) ls = recRowA K (auxRules kp tr b nuser d) O ls := by
  let _ := hu
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inl ⟨mem_nestedNames_rec hdb, .inr ⟨d, hd, hdb, rfl, h⟩⟩⟩
  rcases h with ⟨-, hr | ⟨j, hj, hjb, hc, h⟩⟩ | ⟨hn, -⟩
  · rcases hr with ⟨j, hj, hc, -⟩ | ⟨j, hj, q, hq, hc, -⟩ | ⟨j, hj, hc, -⟩
    · exact (hN.type_rec hj hdb (by omega) hc.symm).elim
    · exact (hN.ctor_rec hj (by omega) hq hdb hc.symm).elim
    · have := hN.rec_inj (by omega) hdb ((nrecName_user hj).trans hc.symm)
      omega
  · obtain rfl := hN.rec_inj hjb hdb hc.symm
    exact h
  · exact (hn (mem_nestedNames_rec hdb)).elim

theorem nestedRows_user_type {kp : Soulgem.Spec.KProfile} {d : Nat} (hd : d < nuser) (hdb : d < b.ntypes) (O : Oracle) (ls : List VLevel) :
    nestedRows kp tr b nuser conts K O (b.types[d]!).name ls =
      userRows kp tr b nuser (auxRecTable b nuser) K O (b.types[d]!).name ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inl ⟨mem_nestedNames_type hu hd hdb, (.inl h)⟩⟩
  rcases h with ⟨-, hr | ⟨j, hj, hjb, hc, -⟩⟩ | ⟨hn, -⟩
  · exact hr
  · exact (hN.type_rec hd hjb hdb hc).elim
  · exact (hn (mem_nestedNames_type hu hd hdb)).elim

theorem nestedRows_user_ctor {kp : Soulgem.Spec.KProfile} {d q : Nat} (hd : d < nuser) (hdb : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) (O : Oracle) (ls : List VLevel) :
    nestedRows kp tr b nuser conts K O (iCtor b d q).name ls =
      userRows kp tr b nuser (auxRecTable b nuser) K O (iCtor b d q).name ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inl ⟨mem_nestedNames_ctor hu hd hdb hq, (.inl h)⟩⟩
  rcases h with ⟨-, hr | ⟨j, hj, hjb, hc, -⟩⟩ | ⟨hn, -⟩
  · exact hr
  · exact (hN.ctor_rec hd hdb hq hjb hc).elim
  · exact (hn (mem_nestedNames_ctor hu hd hdb hq)).elim

theorem nestedRows_user_rec {kp : Soulgem.Spec.KProfile} {d : Nat} (hd : d < nuser) (hdb : d < b.ntypes) (O : Oracle) (ls : List VLevel) :
    nestedRows kp tr b nuser conts K O (b.recName d) ls =
      userRows kp tr b nuser (auxRecTable b nuser) K O (b.recName d) ls := by
  let _ := hu
  have hm : b.recName d ∈ nestedNames tr b nuser := by
    rw [← nrecName_user hd]; exact mem_nestedNames_rec hdb
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inl ⟨hm, (.inl h)⟩⟩
  rcases h with ⟨-, hr | ⟨j, hj, hjb, hc, -⟩⟩ | ⟨hn, -⟩
  · exact hr
  · have := hN.rec_inj hdb hjb (by rw [nrecName_user hd]; exact hc)
    omega
  · exact (hn hm).elim

omit hN hu in
theorem nestedStage_recConst {E : VEnv} (hS : NestedStage km tr b nuser E) {d : Nat} (hdb : d < b.ntypes) :
    E.constants (nrecName b nuser d) =
      some ⟨b.recUvars km.prof, (nestedTr km.prof tr b).restore (auxRecTable b nuser) b.nparams (b.recType km.prof d)⟩ := by
  have hx : (nrecName b nuser d, (⟨b.recUvars km.prof, (nestedTr km.prof tr b).restore (auxRecTable b nuser) b.nparams (b.recType km.prof d)⟩ :
      VConstant)) ∈ nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser := by
    refine List.mem_append_right _ ?_
    unfold nRecConsts nestedRecs
    simp only [List.mem_map]
    exact ⟨_, ⟨d, List.mem_range.2 hdb, rfl⟩, by simp [nrecName, nestedTr]⟩
  exact (hS.consts _ hx).1

end Extract

theorem blockHas_of_row {kp : Soulgem.Spec.KProfile} {K : Base} {b : SBlock} {O : Oracle} {c : Name} {ls : List VLevel} {τ : Tok}
    (h : (∃ j < b.ntypes, c = (b.types[j]!).name ∧ typeRow K b j O ls τ) ∨
      (∃ j < b.ntypes, ∃ c' ∈ (b.types[j]!).ctors, c = c'.name ∧ ctorRow b j c' ls τ) ∨
      (∃ d < b.ntypes, c = b.recName d ∧ recRow kp K b d O ls τ)) : BlockHas b c := by
  rcases h with ⟨j, hj, hc, -⟩ | ⟨j, hj, c', hc', hc, -⟩ | ⟨d, hd, hc, -⟩
  · exact .inl ⟨j, hj, hc⟩
  · exact .inr (.inl ⟨j, hj, c', hc', hc⟩)
  · exact .inr (.inr ⟨d, hd, hc⟩)

theorem blockRows_conts {kp : Soulgem.Spec.KProfile} {K : Base} {conts : List SBlock} {bJ : SBlock} (hbJ : bJ ∈ conts) {c : Name}
    (hone : ∀ b' ∈ conts, BlockHas b' c → b' = bJ) (O : Oracle) (ls : List VLevel) :
    blockRows kp K conts O c ls = blockRows kp K [bJ] O c ls := by
  funext τ
  refine propext ⟨fun ⟨b', hb', h⟩ => ?_, fun ⟨b', hb', h⟩ => ⟨b', ?_, h⟩⟩
  · obtain rfl := hone b' hb' (blockHas_of_row h)
    exact ⟨_, List.mem_singleton_self _, h⟩
  · obtain rfl := List.mem_singleton.1 hb'
    exact hbJ

theorem nestedRows_dep {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {conts : List SBlock} {K : Base} {c : Name}
    (hn : c ∉ nestedNames tr b nuser) (O : Oracle) (ls : List VLevel) :
    nestedRows kp tr b nuser conts K O c ls = blockRows kp K conts O c ls := by
  funext τ
  exact propext ⟨fun h => h.elim (fun h => (hn h.1).elim) (·.2), fun h => .inr ⟨hn, h⟩⟩

#print axioms nestedRows_user_rec
#print axioms nestedRows_auxRec

structure AuxRuleFacts (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) (E : VEnv) (d q : Nat)
    (bJ : SBlock) (jJ : Nat) : Prop where
  aux : nuser ≤ d
  mem : bJ ∈ conts
  link : AuxLink kp tr b nuser d bJ jJ
  clean : AuxClean kp tr b nuser d q
  block : ContAt bJ E
  keyClosed : (auxOf kp tr b nuser d).key.ClosedN b.nparams
  freshT : (bJ.types[jJ]!).name ∉ nestedNames tr b nuser
  freshC : (iCtor bJ jJ q).name ∉ nestedNames tr b nuser
  oneT : ∀ b' ∈ conts, BlockHas b' (bJ.types[jJ]!).name → b' = bJ
  oneC : ∀ b' ∈ conts, BlockHas b' (iCtor bJ jJ q).name → b' = bJ
  wfb : ∃ env₀, b.WF env₀

def NestedLargeRule (km : Soulgem.SpecK.KMode) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) (E : VEnv)
    (df : VDefEq) : Prop :=
  b.large = true ∧ NestedUserData km.prof tr b nuser ∧ NestedStage km tr b nuser E ∧
    ∃ d q, d < b.ntypes ∧ q < (b.types[d]!).ctors.length ∧
      df = restoredIota km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q ∧
      (d < nuser ∨ ∃ bJ jJ, AuxRuleFacts km.prof tr b nuser conts E d q bJ jJ)

/-- The names of the containers' type formers and constructors. -/
def contNames (conts : List SBlock) : List Name :=
  conts.flatMap fun b' => b'.types.map (·.name) ++ b'.ctors.map (·.name)

theorem mem_contNames_type {conts : List SBlock} {bJ : SBlock} (h : bJ ∈ conts) {jJ : Nat} (hj : jJ < bJ.ntypes) :
    (bJ.types[jJ]!).name ∈ contNames conts := by
  refine List.mem_flatMap.2 ⟨bJ, h, List.mem_append_left _ (List.mem_map_of_mem ?_)⟩
  rw [getElem!_pos bJ.types jJ hj]; exact List.getElem_mem hj

theorem mem_contNames_ctor {conts : List SBlock} {bJ : SBlock} (h : bJ ∈ conts) {jJ q : Nat} (hj : jJ < bJ.ntypes)
    (hq : q < (bJ.types[jJ]!).ctors.length) : (iCtor bJ jJ q).name ∈ contNames conts := by
  refine List.mem_flatMap.2 ⟨bJ, h, List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, ?_, iCtor_mem hq⟩))⟩
  rw [getElem!_pos bJ.types jJ hj]; exact List.getElem_mem hj

theorem _root_.Soulgem.Spec.SBlock.largeK_eq_large_of_two_le {kp : Soulgem.Spec.KProfile} {b : Soulgem.Spec.SBlock}
    (h : 2 ≤ b.ntypes) : b.largeK kp = b.large := by
  have he : b.largeEta = false := by
    unfold Soulgem.Spec.SBlock.ntypes at h
    unfold Soulgem.Spec.SBlock.largeEta
    rcases hT : b.types with _ | ⟨t, _ | ⟨t2, rest⟩⟩ <;> simp_all
  unfold Soulgem.Spec.SBlock.largeK; cases kp.largeEta <;> simp [he]

def NestedPropRule (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam)
    (df : VDefEq) : Prop :=
  (b.largeK kp = false ∧ (∃ env₀, b.WF env₀) ∧ ∃ trx, (trx = tr ∨ trx = certTr tr rec fams) ∧
    ∃ d q, d < b.ntypes ∧ q < (b.types[d]!).ctors.length ∧
      df = restoredIota kp (nestedTr kp trx b) (auxRecTable b nuser) b d q) ∨ df.lhs = df.rhs

theorem nestedPropRule_addNested {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock) (fams : List Fam)
    (hl : b.largeK kp = false) (hwb : ∃ env₀, b.WF env₀) {df : VDefEq}
    (h : df ∈ (nestedRecs kp tr b nuser).flatMap (·.iota)) : NestedPropRule kp tr b nuser rec fams df := by
  obtain ⟨d, q, hd, hq, rfl⟩ := mem_nestedRecs_iota tr b nuser h
  exact .inl ⟨hl, hwb, tr, .inl rfl, d, q, hd, hq, rfl⟩

theorem nestedPropRule_certTypings {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock) (fams : List Fam)
    (hl : b.largeK kp = false) (hwb : ∃ env₀, b.WF env₀) {df : VDefEq}
    (h : df ∈ certTypings kp tr b nuser rec fams) : NestedPropRule kp tr b nuser rec fams df := by
  unfold certTypings at h
  split at h
  · cases h
  · simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨c, -, rfl⟩ | ⟨r, -, rfl⟩) | h
    · exact .inr rfl
    · exact .inr rfl
    · obtain ⟨d, q, hd, hq, rfl⟩ := mem_nestedRecs_iota (certTr tr rec fams) b nuser h
      exact .inl ⟨hl, hwb, certTr tr rec fams, .inr rfl, d, q, hd, hq, rfl⟩

def Kind.nested (km : Soulgem.SpecK.KMode) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam)
    (conts : List SBlock) (isPlain : SBlock → Prop := fun _ => True) : Kind where
  names := nestedNames tr b nuser
  deps := contNames conts
  depEta env n := ∃ b' ∈ conts, isPlain b' ∧ b'.EtaIn km.prof env n
  rows K := nestedRows km.prof tr b nuser conts K
  mono K O O' hO c ls τ h := nestedRows_mono tr b nuser conts K hO c ls τ h
  eta _ _ := False
  eta_names _ _ h := h.elim
  rule E df := NestedPropRule km.prof tr b nuser rec fams df ∨ NestedLargeRule km tr b nuser conts E df
  sound := by
    intro K P henv hΓ hP hrows heta hdeta E df hr hE hI hv hle hwf hK
    rcases hr with hr | ⟨hlarge, hD, hS, d, q, hdb, hq, hdfe, hcase⟩
    · rcases hr with ⟨hl, ⟨env₀, hwb⟩, trx, -, d, q, hd, hq, rfl⟩ | hrefl
      · have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length :=
          (hwb.syn.ctors d hd _ (iCtor_mem hq)).idx_len
        intro E' hE' hv' hle' hwf' ls hls hlen σ₁ σ₂ ρ τ
        exact restoredIota_prop_sound henv hΓ _ _ hd hl hidx hE hI hv hwf hE' hv' hle' hwf' hls hlen σ₁ σ₂ ρ τ
      · exact refl_const_sound hrefl
    · have hu : nuser ≤ b.ntypes := by have := hD.members.2; omega
      have hN := UNames.of_nodup hu hD.names
      have hrowN : ∀ O c ls, c ∈ nestedNames tr b nuser → P O c ls = nestedRows km.prof tr b nuser conts K O c ls :=
        fun O c ls hc => hrows O c ls (List.mem_append_left _ hc)
      rcases hcase with hd | ⟨bJ, jJ, hF⟩
      · have key : DefeqSound K (rowO K P) df := userRule_sound henv hΓ hD hlarge hd hq hP
          (fun O ls => by
            rw [hrowN O _ ls (mem_nestedNames_type hu hd hdb), nestedRows_user_type hN hu hd hdb])
          (fun O ls => by
            rw [hrowN O _ ls (mem_nestedNames_ctor hu hd hdb hq), nestedRows_user_ctor hN hu hd hdb hq])
          (fun O ls => by
            rw [hrowN O _ ls (by rw [← nrecName_user hd]; exact mem_nestedNames_rec hdb),
              nestedRows_user_rec hN hu hd hdb])
          (fun h => (heta _ (mem_nestedNames_type hu hd hdb)).1 h)
          hS hE hI hv hle hK hwf hdfe
        exact @key
      · obtain ⟨hd', hmem, hL, hcl, hB, hkey, hfT, hfC, hoT, hoC, ⟨env₀, hwb⟩⟩ := hF
        have hq' : q < (bJ.types[jJ]!).ctors.length := hL.nq ▸ hq
        have hBN := hB.names
        have hrc : (auxRuleC km.prof tr b nuser d q).recC = nrecName b nuser d := by
          simp [auxRuleC, auxRuleP, nrecName, Nat.not_lt.2 hd']
        have hPT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls := fun O ls => by
          rw [hrows O _ ls (List.mem_append_right _ (mem_contNames_type hmem hL.jj)), nestedRows_dep hfT,
            blockRows_conts hmem hoT, blockRows_type hBN hL.jj O ls]
        have hPC : ∀ O ls, P O (iCtor bJ jJ q).name ls = ctorRow bJ jJ (iCtor bJ jJ q) ls := fun O ls => by
          rw [hrows O _ ls (List.mem_append_right _ (mem_contNames_ctor hmem hL.jj hq')), nestedRows_dep hfC,
            blockRows_conts hmem hoC, blockRows_ctor hBN hL.jj hq' O ls]
        have hPR : ∀ O ls, P O (auxRuleC km.prof tr b nuser d q).recC ls = recRowA K (auxRules km.prof tr b nuser d) O ls :=
          fun O ls => by
            rw [hrc, hrowN O _ ls (mem_nestedNames_rec hdb), nestedRows_auxRec hN hu hd' hdb O ls]
        have hcR : E.constants (auxRuleC km.prof tr b nuser d q).recC =
            some ⟨b.recUvars km.prof, (nestedTr km.prof tr b).restore (auxRecTable b nuser) b.nparams (b.recType km.prof d)⟩ := by
          rw [hrc]; exact nestedStage_recConst hS hdb
        have hcR' : E.constants (auxRuleC km.prof tr b nuser d q).recC =
            some ⟨(auxRuleC km.prof tr b nuser d q).uvars, Soulgem.forallTel (auxRuleC km.prof tr b nuser d q).recTel
              (auxRuleC km.prof tr b nuser d q).recRes⟩ := by
          rw [hcR, userRuleP_recType (nestedTr km.prof tr b) (auxRecTable b nuser) b d q]; rfl
        rcases Classical.em (K.etaT (bJ.types[jJ]!).name) with hηJ | hηJ
        ·
          obtain ⟨b', hb', -, c, hc, hn, -, E', hle', H, hctx⟩ := (hdeta _ (mem_contNames_type hmem hL.jj)).1 hηJ
          obtain ⟨t, ht, -, -, hcs, -⟩ := SBlock.etaCtor_facts hc
          have h1 : b'.ntypes = 1 := by simp [SBlock.ntypes, ht]
          have hbb : bJ = b' := (hoT b' hb' (.inl ⟨0, by omega, hn⟩)).symm
          subst hbb
          have hdfp : df = (auxRuleC km.prof tr b nuser d q).df := by rw [hdfe]; exact restoredIota_auxC hdb hcl
          have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length :=
            (hwb.syn.ctors d hdb _ (iCtor_mem hq)).idx_len
          have hp := auxRuleC_wf (kp := km.prof) (tr := tr) (nuser := nuser) hdb hidx
          have hmemR : auxRuleC km.prof tr b nuser d q ∈ auxRules km.prof tr b nuser d :=
            List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩
          have hone : ∀ p' ∈ auxRules km.prof tr b nuser d, K.etaT p'.ctorI → p' = auxRuleC km.prof tr b nuser d q := by
            intro p' hp' _
            obtain ⟨q', hq'', rfl⟩ := List.mem_map.1 hp'
            have hq1 : (bJ.types[jJ]!).ctors.length = 1 := by
              have hj0 : jJ = 0 := by have := hL.jj; omega
              subst hj0
              rw [getElem!_pos bJ.types 0 (by simp [ht])]; simp [ht, hcs]
            have := hL.nq
            have := List.mem_range.1 hq''
            congr 1; omega
          obtain ⟨hcT, hcC⟩ := hB.consts jJ q hL.jj hq'
          subst hdfp
          have key : DefeqSound K (rowO K P) (auxRuleC km.prof tr b nuser d q).df :=
            iota_soundA henv hΓ hP hp hmemR (auxRules_nodup hL hB)
              (fun p' hp' => by obtain ⟨q', -, rfl⟩ := List.mem_map.1 hp'; exact ⟨rfl, rfl⟩) hone hc
              (hL.nI q hq) (hL.nC q hq) hL.jj hq' (hL.np q hq) (hL.nf q hq) (hL.ls q hq) (auxParsPre_of_key hcl hkey)
              (nparams_le_pre b) hPT hPC hPR hE hI hv hcT hcC hcR' (hB.facts jJ q hL.jj hq')
              (hB.idx jJ q hL.jj hq') (fun ls _ => inst_ne_zero hL.nz _)
              (fun _ => ⟨E', hle', H, hctx⟩) hle hwf hK
          exact @key
        · have key : DefeqSound K (rowO K P) df := auxRule_sound henv hΓ hP hd' hdb hq hL hcl hPT hPC
            (fun O ls => by
              rw [hPR O ls]
              exact recRowA_eq_of_noEta K _ (fun p' hp' hη' => by
                obtain ⟨q', hq'', rfl⟩ := List.mem_map.1 hp'
                exact hηJ (by rw [← hL.nI q' (by simpa using hq'')]; exact hη')) O ls)
            hηJ hwb hB hE hI hv hle hcR hK hwf hdfe
          exact @key

/-- The sweep's facts for every auxiliary member's rules. -/
def NestedAuxFacts (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (conts : List SBlock) (E : VEnv) : Prop :=
  ∀ d q, nuser ≤ d → d < b.ntypes → q < (b.types[d]!).ctors.length →
    ∃ bJ jJ, AuxRuleFacts kp tr b nuser conts E d q bJ jJ

theorem nestedLargeRule_addNested {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock) (fams : List Fam)
    (conts : List SBlock) {E : VEnv} (hl : b.large = true) (hD : NestedUserData km.prof tr b nuser)
    (hS : NestedStage km tr b nuser E) (hA : NestedAuxFacts km.prof tr b nuser conts E) {df : VDefEq}
    (h : df ∈ (nestedRecs km.prof tr b nuser).flatMap (·.iota)) : (Kind.nested km tr b nuser rec fams conts).rule E df := by
  obtain ⟨d, q, hd, hq, rfl⟩ := mem_nestedRecs_iota tr b nuser h
  refine .inr ⟨hl, hD, hS, d, q, hd, hq, rfl, ?_⟩
  by_cases hu : d < nuser
  · exact .inl hu
  · exact .inr (hA d q (by omega) hd hq)

theorem nestedRule_certTypings_prop {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock) (fams : List Fam)
    (conts : List SBlock) {E : VEnv} (hl : b.largeK km.prof = false) (hwb : ∃ env₀, b.WF env₀) {df : VDefEq}
    (h : df ∈ certTypings km.prof tr b nuser rec fams) : (Kind.nested km tr b nuser rec fams conts).rule E df :=
  .inl (nestedPropRule_certTypings rec fams hl hwb h)

theorem nestedRule_addNested_prop {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock) (fams : List Fam)
    (conts : List SBlock) {E : VEnv} (hl : b.largeK km.prof = false) (hwb : ∃ env₀, b.WF env₀) {df : VDefEq}
    (h : df ∈ (nestedRecs km.prof tr b nuser).flatMap (·.iota)) : (Kind.nested km tr b nuser rec fams conts).rule E df :=
  .inl (nestedPropRule_addNested rec fams hl hwb h)

#print axioms nestedLargeRule_addNested
#print axioms nestedPropRule_certTypings
#print axioms Kind.nested
end Lean4Lean.VEnv.Glued
