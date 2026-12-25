module

public import Soulgem.Theory.Blocks.AtSyn

/-! The numbers of the signature follow from the reading of the skeleton. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig}

theorem Builds.shape {c : Name} {b : RawBlock} (hE : Builds (theBlocks Φ) E pl) (hd : Φ.decl c = some (.block b)) {κ : IndSig}
    {η : Head ζ (.inductive κ)} (hp : pl c = some η.position) : Shape b κ := by
  suffices h : ∃ (κ' : IndSig) (η' : Head ζ (.inductive κ')), pl c = some η'.position ∧ Shape b κ' by
    obtain ⟨κ', η', h1, h2⟩ := h
    have h3 := Sigs.lookup_position η'
    rw [show η'.position = η.position by simpa using h1.symm.trans hp, Sigs.lookup_position η] at h3
    cases h3
    exact h2
  have hc : (pl c).isSome := by rw [hp]; rfl
  clear hp η κ
  induction hE with
  | nil => cases hc
  | @snoc ζ E pl c₀ d₀ sig₀ e₀ hE' hn hd₀ he _ ih =>
    by_cases h : c = c₀
    · subst h
      rw [hd] at hd₀; cases hd₀
      simp only [trEntry] at he
      split at he
      · obtain ⟨⟨ι, I⟩, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        refine ⟨ι, .here, ?_, (theBlocks_entry h1).1.at_.shape⟩
        rw [Function.update_self, E.size_eq]; rfl
      · cases he
    · rw [Function.update_of_ne h] at hc
      obtain ⟨κ, η, h1, h2⟩ := ih hc
      exact ⟨κ, η.there, update_mono hn _ _ h1, h2⟩

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem open_type {s : Nat} {T : RType} (h : (S.open_ (b := b)).types[s]? = some T) :
    ∃ Cs, S.ctors[s]? = some Cs ∧ T.indices.length = (S.indices.getD s ([])).length ∧ T.ctors.length = Cs.length ∧
      ∀ (c : Nat) C, T.ctors[c]? = some C → ∃ C₀, Cs[c]? = some C₀ ∧ C.fields.length = C₀.fields.length := by
  simp only [open_, skel, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨Cs, h1, rfl⟩, rfl⟩ := h
  refine ⟨Cs, h1, by simp [withLevels], by simp, fun c C hC => ?_⟩
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at hC
  obtain ⟨_, ⟨C₀, h2, rfl⟩, rfl⟩ := hC
  exact ⟨C₀, h2, by simp [withLevels, DCtor.inVars]⟩

theorem sizes {I : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}
    (h : (S.open_ (b := b)).ReadsAt Φ E pl I vP vT) (hE : Builds (theBlocks Φ) E pl)
    (hh : HeadOK S Φ b) (hm : RecordsOK S Φ b) (hf : FormsOK S Φ b) : Sizes S Φ b ι := by
  have hP : S.np = ι.nparams := S.open_params.symm.trans h.nparams
  have hN : b.types.length = ι.nsorts := by
    rw [← hh.ctors.1, ← h.types]; simp [open_, skel]
  have hI : S.insts.length = ι.ninsts := by rw [← h.ninsts]; simp [open_, skel]
  have inst (g : Fin ι.ninsts) : ∃ b', S.record Φ b (g.val + 1) = b' ∧ Shape b' (ι.sigOf (some g)) := by
    have h1 : g.val < (S.open_ (b := b)).insts.length := h.ninsts.symm ▸ g.isLt
    obtain ⟨h2, -⟩ := h.insts g _ (List.getElem?_eq_getElem h1)
    have h3 : g.val < S.insts.length := hI.symm ▸ g.isLt
    have h4 : ((S.open_ (b := b)).insts[g.val]).head = S.insts[g.val].head := by simp [open_, skel]
    rw [h4] at h2
    obtain ⟨b', h5⟩ := hh.blocks _ (List.getElem_mem h3)
    exact ⟨b', by simp [record, List.getElem?_eq_getElem h3, recordOf, h5], hE.shape h5 h2⟩
  have type (s : Fin ι.nsorts) : ∃ t T Cs, b.types[s.val]? = some t ∧ S.typeAt Φ b (0, s.val) = t ∧
      (S.open_ (b := b)).types[s.val]? = some T ∧ S.ctors[s.val]? = some Cs ∧ T.ctors.length = Cs.length ∧
      T.indices.length = (S.indices.getD s.val ([])).length := by
    have h1 : s.val < b.types.length := hN.symm ▸ s.isLt
    have h2 : s.val < (S.open_ (b := b)).types.length := h.types.symm ▸ s.isLt
    obtain ⟨Cs, h3, h4, h5, -⟩ := S.open_type (List.getElem?_eq_getElem h2)
    exact ⟨_, _, Cs, List.getElem?_eq_getElem h1, by simp [typeAt, record, h1], List.getElem?_eq_getElem h2, h3, h5, h4⟩
  have own (s : Fin ι.nsorts) : (S.ctorsAt Φ b (0, s.val)).length = ι.nctors s := by
    obtain ⟨t, T, Cs, h1, h2, h3, h4, h5, -⟩ := type s
    rw [ctorsAt, h2, ← h.nctors s T h3, h5]
    exact hh.ctors.2 s t Cs h1 h4
  refine ⟨hP.symm, hI.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | g)
    · exact hP.symm.trans hm.nparams.symm
    · obtain ⟨b', h1, h2⟩ := inst g
      rw [grpNo, h1]; exact h2.nparams.symm
  · rintro (_ | g)
    · exact hN.symm
    · obtain ⟨b', h1, h2⟩ := inst g
      rw [grpNo, h1]; exact h2.types.symm
  · rintro ⟨_ | g, s⟩
    · obtain ⟨t, T, Cs, h1, h2, h3, -, -, h6⟩ := type s
      obtain ⟨ix, h7, h8⟩ := hh.indices s t h1
      change ι.nindices s = (S.typeAt Φ b (0, s.val)).nindices
      rw [List.getD_eq_getElem?_getD, h7] at h6
      rw [h2, h8]
      exact (h.nindices h3).symm.trans h6
    · obtain ⟨b', h1, h2⟩ := inst g
      have h3 : s.val < b'.types.length := h2.types.symm ▸ s.isLt
      rw [clsNo_eq, typeAt, grpNo, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
      exact (h2.ctors s _ (List.getElem?_eq_getElem h3)).1.symm
  · rintro ⟨_ | g, s⟩
    · exact (own s).symm
    · obtain ⟨b', h1, h2⟩ := inst g
      have h3 : s.val < b'.types.length := h2.types.symm ▸ s.isLt
      rw [clsNo_eq, ctorsAt, typeAt, grpNo, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
      exact (h2.ctors s _ (List.getElem?_eq_getElem h3)).2.1.symm
  · rintro ⟨_ | g, s⟩ c
    · obtain ⟨t, T, Cs, h1, h2, h3, h4, h5, -⟩ := type s
      have h6 : c.val < (S.ctorsAt Φ b (0, s.val)).length := (own s).symm ▸ c.isLt
      have h7 : c.val < T.ctors.length := (h.nctors s T h3).symm ▸ c.isLt
      obtain ⟨Cs', h8, -, -, h9⟩ := S.open_type h3
      obtain ⟨C₀, k1, k2⟩ := h9 c _ (List.getElem?_eq_getElem h7)
      obtain ⟨C, k3, k4, -⟩ := hf.ctor (0, s.val) (S.own_class (hN.symm ▸ s.isLt)) c _ (List.getElem?_eq_getElem h6)
      have k5 : C = C₀ := by
        simp only [ctorIn, DGroup.ctor, h8, Option.bind_some, k1, Option.some.injEq] at k3
        exact k3.symm
      change ι.nfields s c = ((S.ctorsAt Φ b (0, s.val)).getD c.val default).nfields
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6, Option.getD_some, ← k4, k5, ← k2]
      exact (h.nfields h3 (List.getElem?_eq_getElem h7)).symm
    · obtain ⟨b', h1, h2⟩ := inst g
      have h3 : s.val < b'.types.length := h2.types.symm ▸ s.isLt
      obtain ⟨-, h4, h5⟩ := h2.ctors s _ (List.getElem?_eq_getElem h3)
      have h6 : c.val < (b'.ctorsOf b'.types[s.val].name).length := h4.symm ▸ c.isLt
      rw [clsNo_eq, ctorsAt, typeAt, grpNo, h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3,
        Option.getD_some, List.getElem?_eq_getElem h6]
      exact (h5 c _ (List.getElem?_eq_getElem h6)).1.symm

end DSkel

end Soulgem
