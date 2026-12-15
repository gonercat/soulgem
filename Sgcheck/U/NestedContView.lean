import Sgcheck.U.NestedKindL

/-! # A nested block's user view as a container of a later block

A block that nests through a user type of an earlier nested block reads that type's rows (`typeRow`, `ctorRow`
of the user view) and constructor facts. -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

section View
variable {tr : Translated} {b : SBlock} {nuser : Nat} {srt : Name → Nat → VLevel}

theorem userView_types_names : ((userView tr b nuser srt).types.map (·.name)) = (b.types.take nuser).map (·.name) := by
  simp [userView, List.map_map, Function.comp_def]

theorem userView_ctors_names :
    ((userView tr b nuser srt).ctors.map (·.name)) = ((b.types.take nuser).flatMap (·.ctors)).map (·.name) := by
  simp only [userView, SBlock.ctors, List.map_flatMap]
  rw [List.flatMap_map]
  congr 1
  funext t
  simp [restoreCtorU_name, List.map_map, Function.comp_def]

theorem userView_recName {d : Nat} (hd : d < nuser) (hdb : d < b.ntypes) :
    (userView tr b nuser srt).recName d = b.recName d := by
  unfold SBlock.recName; rw [userView_type hd hdb]

theorem userView_ntypes (hu : nuser ≤ b.ntypes) : (userView tr b nuser srt).ntypes = nuser := by
  simp [SBlock.ntypes, userView] at hu ⊢; omega

theorem userView_blockNames (hu : nuser ≤ b.ntypes) (hn : (nestedNames tr b nuser).Nodup) :
    BlockNames (userView tr b nuser srt) := by
  rw [nestedNames_eq, List.nodup_append, List.nodup_append] at hn
  obtain ⟨⟨hT, hC, hTC⟩, hR, hX⟩ := hn
  have hC' : (((b.types.take nuser).flatMap (·.ctors)).map (·.name)).Nodup := by
    simpa [List.map_flatMap] using hC
  refine ⟨by rw [userView_types_names]; exact hT, by rw [userView_ctors_names]; exact hC', ?_, ?_, ?_⟩
  · intro t ht c hc h
    have h1 := List.mem_map_of_mem (f := fun t : SType => t.name) ht
    have h2 := List.mem_map_of_mem (f := fun c : SCtor => c.name) hc
    rw [userView_types_names] at h1
    rw [userView_ctors_names] at h2
    exact hTC _ h1 _ h2 h
  · intro d hd t ht h
    rw [userView_ntypes hu] at hd
    have hdb : d < b.ntypes := by omega
    rw [userView_recName hd hdb] at h
    have h1 := List.mem_map_of_mem (f := fun t : SType => t.name) ht
    rw [userView_types_names] at h1
    exact hX _ (List.mem_append_left _ h1) _
      (by rw [← nrecName_user hd]; exact List.mem_map_of_mem (List.mem_range.2 hdb)) h.symm
  · intro d hd c hc h
    rw [userView_ntypes hu] at hd
    have hdb : d < b.ntypes := by omega
    rw [userView_recName hd hdb] at h
    have h1 := List.mem_map_of_mem (f := fun c : SCtor => c.name) hc
    rw [userView_ctors_names] at h1
    exact hX _ (List.mem_append_right _ h1) _
      (by rw [← nrecName_user hd]; exact List.mem_map_of_mem (List.mem_range.2 hdb)) h.symm


/-- The user view of a nested block is a container at the stage that types the block's constants. -/
theorem contAt_userView {E : VEnv} (srt : Name → Nat → VLevel) (hD : NestedUserData tr b nuser)
    (hS : NestedStage tr b nuser E)
    (hUF : ∀ d q, d < nuser → d < b.ntypes → q < (b.types[d]!).ctors.length → CtorFacts E (userView tr b nuser srt) d q) :
    ContAt (userView tr b nuser srt) E := by
  have hu : nuser ≤ b.ntypes := by have := hD.members.2; omega
  obtain ⟨env₀, hwB, -⟩ := hS.wB
  refine ⟨userView_blockNames hu hD.names, ?_, ?_, ?_, ?_⟩
  · intro j q hj hq
    rw [userView_ntypes hu] at hj
    have hjb : j < b.ntypes := by omega
    have hq' : q < (b.types[j]!).ctors.length := by rw [userView_type hj hjb] at hq; simpa using hq
    have hT : ∀ x ∈ nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser,
        E.constants x.1 = some x.2 ∧ x.2.WF E := hS.consts
    refine ⟨?_, ?_⟩
    · have hx : ((b.types[j]!).name, (⟨b.uvars, (b.types[j]!).type⟩ : VConstant)) ∈
          nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser := by
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        unfold nTypeConsts
        refine List.mem_map.2 ⟨b.types[j]!, ?_, rfl⟩
        rw [getElem!_pos b.types j hjb]
        exact List.mem_iff_getElem.2 ⟨j, by simp [SBlock.ntypes] at hjb ⊢; omega, List.getElem_take⟩
      rw [userView_type hj hjb]
      exact (hT _ hx).1
    · have hx : ((iCtor b j q).name, (⟨b.uvars, tr.restore [] b.nparams (iCtor b j q).type⟩ : VConstant)) ∈
          nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold nCtorConsts
        refine List.mem_map.2 ⟨iCtor b j q, ?_, rfl⟩
        refine List.mem_flatMap.2 ⟨b.types[j]!, ?_, iCtor_mem hq'⟩
        rw [getElem!_pos b.types j hjb]
        exact List.mem_iff_getElem.2 ⟨j, by simp [SBlock.ntypes] at hjb ⊢; omega, List.getElem_take⟩
      rw [userView_iCtor hj hjb hq']
      exact (hT _ hx).1
  · intro j q hj hq
    rw [userView_ntypes hu] at hj
    have hjb : j < b.ntypes := by omega
    have hq' : q < (b.types[j]!).ctors.length := by rw [userView_type hj hjb] at hq; simpa using hq
    exact hUF j q hj hjb hq'
  · intro j q hj hq
    rw [userView_ntypes hu] at hj
    have hjb : j < b.ntypes := by omega
    have hq' : q < (b.types[j]!).ctors.length := by rw [userView_type hj hjb] at hq; simpa using hq
    have hjU : j < (userView tr b nuser srt).ntypes := by rw [userView_ntypes hu]; exact hj
    have := (hwB.syn.ctors j hjb _ (iCtor_mem hq')).idx_len
    rw [userView_iCtor hj hjb hq', userView_type hj hjb]
    simpa [restoreCtorU] using this
  · intro j hj
    rw [userView_ntypes hu] at hj
    have hjb : j < b.ntypes := by omega
    have hN := userView_blockNames (tr := tr) (srt := srt) hu hD.names
    have htm : (userView tr b nuser srt).types[j]! ∈ (userView tr b nuser srt).types := by
      rw [getElem!_pos _ j (by rw [← SBlock.ntypes, userView_ntypes hu]; exact hj)]; exact List.getElem_mem _
    refine List.Nodup.sublist (List.Sublist.map _ ?_) hN.ctors
    rw [SBlock.ctors, List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem htm)

end View


/-- The rows of a nested kind at a user type former and constructor are the rows of the user view as a block: what
`TableOK.dep_owner` asks of a later kind that lists them in `deps`. -/
theorem nestedRows_userView_type {conts : List SBlock} {K : Base} {d : Nat} (hN : UNames b nuser) (hu : nuser ≤ b.ntypes)
    (hBN : BlockNames (userView tr b nuser srt)) (hd : d < nuser) (hdb : d < b.ntypes) (O : Oracle) (ls : List VLevel) :
    nestedRows tr b nuser conts K O (b.types[d]!).name ls =
      blockRows K [userView tr b nuser srt] O ((userView tr b nuser srt).types[d]!).name ls := by
  have hdU : d < (userView tr b nuser srt).ntypes := by rw [userView_ntypes hu]; exact hd
  have hn : ((userView tr b nuser srt).types[d]!).name = (b.types[d]!).name := by rw [userView_type hd hdb]
  rw [blockRows_type hBN hdU, nestedRows_user_type hN hu hd hdb, userRows_type hN hu hd hdb,
    typeRow_srt K hd hdb O ls]

theorem nestedRows_userView_ctor {conts : List SBlock} {K : Base} {d q : Nat} (hN : UNames b nuser) (hu : nuser ≤ b.ntypes)
    (hBN : BlockNames (userView tr b nuser srt)) (hd : d < nuser) (hdb : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) (O : Oracle) (ls : List VLevel) :
    nestedRows tr b nuser conts K O (iCtor b d q).name ls =
      blockRows K [userView tr b nuser srt] O (iCtor (userView tr b nuser srt) d q).name ls := by
  have hdU : d < (userView tr b nuser srt).ntypes := by rw [userView_ntypes hu]; exact hd
  have hqU : q < ((userView tr b nuser srt).types[d]!).ctors.length := by
    rw [userView_type hd hdb]; simpa using hq
  have hn : (iCtor (userView tr b nuser srt) d q).name = (iCtor b d q).name := by
    rw [userView_iCtor hd hdb hq]; rfl
  rw [blockRows_ctor hBN hdU hqU, nestedRows_user_ctor hN hu hd hdb hq, userRows_ctor hN hu hd hdb hq,
    ← ctorRow_userView hd hdb hq]

#print axioms contAt_userView
end Lean4Lean.VEnv.Glued
