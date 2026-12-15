import Sgcheck.U.EtaSound

/-! # Structure η: the model's reading of the projections (layer 6, part 4) -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

section Obs
open Soulgem.Spec
variable {K : Base} {P : RowKind}

/-- What the raw observations of an η type at parameters are: its head, or the type of its constructor's next
field after a chain of the constructor, at a level list equivalent to the type's. -/
theorem raw_typeRow_TT (hP : P.Mono) {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c)
    (hT : ∀ O ls, P O (b.types[0]!).name ls = typeRow K b 0 O ls)
    {L : List VLevel} {as : List VExpr} (hlen : as.length = b.nparams) {σ : Subst} {ρ : SEnv} {τ : Tok}
    (h : Raw K (rowO K P) (appN (.const (b.types[0]!).name L) as) σ ρ τ) :
    TT K (rowO K P) b (b.types[0]!).name c.name L as σ ρ τ := by
  obtain ⟨t, ht, hi0, -, hcs, -⟩ := SBlock.etaCtor_facts hc
  have hT0 : b.types[0]! = t := by rw [getElem!_pos b.types 0 (by simp [ht])]; simp [ht]
  obtain ⟨es, hf, hF⟩ := (raw_appN _ _ _).1 h
  obtain ⟨⟨ls0, hwf0, hls0, hp⟩, -⟩ := (rowO_fix hP _ _ _).1 hf
  rw [hT] at hp
  obtain ⟨esP, esI, e, heq, h1, h2, ⟨σT, ρT, hTel⟩, h3⟩ := hp
  obtain ⟨hes, rfl⟩ := lamN_inj heq.symm (by
    rw [List.length_append, h1, h2, forall₂_len hF, hlen, hT0, hi0]; simp)
  subst hes
  have hI0 : esI = [] := List.length_eq_zero_iff.1 (by rw [h2, hT0]; simpa using hi0)
  subst hI0
  simp only [List.append_nil] at hTel hF ⊢
  rcases h3 with rfl | ⟨c', hc', k, hk, fE, y, hfE, rfl, hy⟩
  · exact .inl ⟨ls0, _, σT, ρT, hwf0, hls0, hTel, hF, by simp⟩
  · have hc'0 := hc'
    rw [hT0, hcs] at hc'
    have hcc := List.mem_singleton.1 hc'
    exact .inr ⟨fE, _, y, ls0, _, σT, ρT, k, c', hwf0, hls0, hTel, hF, hc'0, by rw [hcc], hk, hfE, rfl, hy, by rw [hcc]⟩

end Obs
end Glued
end VEnv
end Lean4Lean

/-! # Structure η: a realizable chain is canonical (layer 6, part 5)

`chain_facts` unpacks `ChainOK` at an η type's constructor: the chain has the constructor's fields, its parameters
`as` number the block's, and each field is typed at the constructor's field type at the earlier field terms. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec

theorem piInst_forallTel_terms : ∀ (tel1 tel2 : List VExpr) (res : VExpr) (σ : Subst) (ts : List VExpr),
    ts.length = tel1.length →
    piInst (Soulgem.forallTel (tel1 ++ tel2) res) σ ts = some ((Soulgem.forallTel tel2 res).subst (tσ σ ts))
  | [], tel2, res, σ, [], _ => by simp [piInst, tσ]
  | A :: tel, tel2, res, σ, t :: ts, h => by
    simp only [List.cons_append, Soulgem.forallTel, piInst]
    exact piInst_forallTel_terms tel tel2 res _ ts (by simpa using h)
  | [], _, _, _, _ :: _, h => nomatch h
  | _ :: _, _, _, _, [], h => nomatch h

theorem piInst_prefix (tel : List VExpr) (res : VExpr) (σ : Subst) (ts : List VExpr) (h : ts.length ≤ tel.length) :
    piInst (Soulgem.forallTel tel res) σ ts =
      some ((Soulgem.forallTel (tel.drop ts.length) res).subst (tσ σ ts)) := by
  have := piInst_forallTel_terms (tel.take ts.length) (tel.drop ts.length) res σ ts (by simp; omega)
  rwa [List.take_append_drop] at this

end Glued
end VEnv
end Lean4Lean

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

theorem ctor_type_eta {E : VEnv} {b : SBlock} {c : SCtor} (F : EtaFacts b c) (hc : b.etaCtor? = some c)
    (hF : CtorFacts E b 0 0) :
    c.type = Soulgem.forallTel (c.paramTys b.nparams ++ c.fields.map (·.ty))
      (b.indApp 0 (b.nparams + c.fields.length) c.idx) := by
  have h := hF.shape
  rw [iCtor_eta F] at h
  rw [h, ← BlockModel.forallTel_append, spec_forallTel_eq]

/-- What an η type's realizable chain says (`ChainOK` unpacked): its parameters number the block's, its fields the
constructor's, and each field is typed at the constructor's field type at the earlier field terms. -/
theorem chain_facts {K : Base} {E : VEnv} {b : SBlock} {c : SCtor} (F : EtaFacts b c) (hc : b.etaCtor? = some c)
    (hF : CtorFacts E b 0 0) (hle : E ≤ K.env) (hcC : E.constants c.name = some ⟨b.uvars, c.type⟩)
    {P : Tok → Prop} {m T : VExpr} {fs : List (VExpr × VExpr × List Tok)} {I : Name} {L : List VLevel}
    (hη : K.etaT I) (hok : ChainOK K P m T fs (.cnil I c.name L)) :
    ∃ (l : VLevel) (as : List (VExpr × VExpr)), ¬l ≈ .zero ∧ P (.ind I l as) ∧ as.length = b.nparams ∧
      fs.length = c.fields.length ∧
      K.env.IsDefEq K.U K.Γ m (Glued.appN (.const c.name L) (as.map Prod.snd ++ fs.map (·.2.1))) T ∧
      ∀ (k : Nat) (hk : k < fs.length), K.env.HasType K.U K.Γ (fs[k]).2.1 (fs[k]).1 ∧
        TyEq K K.Γ (fs[k]).1 (((c.fields[k]!).ty.instL L).subst
          (tσ .id (as.map Prod.snd ++ (fs.take k).map (·.2.1)))) := by
  unfold ChainOK at hok
  obtain ⟨l, as, ci, R, args, hl, hind, hci, hpi, hsp, hforall, hconv, hηc, htie⟩ := hok
  have hci' : ci = ⟨b.uvars, c.type⟩ := Option.some.inj ((hci.symm.trans (hle.constants hcC)))
  subst hci'
  obtain ⟨hfs, hlen⟩ := hηc hη
  have hshape := ctor_type_eta F hc hF
  have hplen : (c.paramTys b.nparams).length = b.nparams := by
    have := hF.plen; rwa [iCtor_eta F] at this
  have hpa : piArity c.type = b.nparams + c.fields.length := by
    rw [hshape, piArity_forallTel, List.length_append, hplen, List.length_map]
    unfold SBlock.indApp
    rw [spec_appN_eq, piArity_appN _ _ rfl]
    simp
  have hinst : c.type.instL L = Soulgem.forallTel
      ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map (VExpr.instL L))
      ((b.indApp 0 (b.nparams + c.fields.length) c.idx).instL L) := by
    rw [hshape, instL_forallTel]
  have hres : ∃ (nm : Name) (ls' : List VLevel), (b.indApp 0 (b.nparams + c.fields.length) c.idx).instL L =
      Glued.appN (.const nm ls') ((Spec.vars (b.nparams + c.fields.length) 0 b.nparams ++ c.idx).map (VExpr.instL L)) := by
    refine ⟨(b.types[0]!).name, (ownLevels b.uvars).map (VLevel.inst L), ?_⟩
    unfold SBlock.indApp
    rw [spec_appN_eq, Glued.instL_appN]
    rfl
  obtain ⟨nm, ls', hres⟩ := hres
  have hntel : (c.paramTys b.nparams ++ c.fields.map (·.ty)).length = b.nparams + c.fields.length := by
    simp [hplen]
  have hca : chainArgs ⟨b.uvars, c.type⟩ as fs = as.map Prod.snd ++ fs.map (·.2.1) := by
    unfold chainArgs
    rw [List.take_of_length_le (by rw [hpa] at hlen ⊢; omega)]
  have hpi' : piInst (c.type.instL L) .id (as.map Prod.snd ++ fs.map (·.2.1)) = some R := by
    rw [← hca]; exact hpi
  have hts : (as.map Prod.snd ++ fs.map (·.2.1)).length = as.length + fs.length := by simp
  rw [hinst, piInst_prefix _ _ _ _ (by rw [hpa] at hlen; simp [hntel]; omega)] at hpi'
  have hsum : as.length + fs.length = b.nparams + c.fields.length := by
    refine Classical.byContradiction fun hne => ?_
    have hlt : (as.map Prod.snd ++ fs.map (·.2.1)).length < ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map
        (VExpr.instL L)).length := by simp [hntel]; rw [hpa] at hlen; omega
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map (VExpr.instL L)).drop
        (as.map Prod.snd ++ fs.map (·.2.1)).length = x :: rest :=
      ⟨_, _, List.drop_eq_getElem_cons hlt⟩
    rw [hxr] at hpi'
    obtain rfl := (Option.some.inj hpi')
    simp [Soulgem.forallTel, VExpr.subst, spine] at hsp
  have hdrop : ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map (VExpr.instL L)).drop
      (as.map Prod.snd ++ fs.map (·.2.1)).length = [] := by
    rw [List.drop_eq_nil_iff]; simp [hntel]; omega
  rw [hdrop] at hpi'
  obtain rfl := (Option.some.inj hpi')
  have hargs : args.length = b.nparams := by
    simp only [Soulgem.forallTel] at hsp
    rw [hres, Glued.subst_appN, spine_appN] at hsp
    have h2 := congrArg Prod.snd hsp
    simp only [spine] at h2
    rw [← h2]
    simp [F.idx, spine, Spec.vars]
  have hal : as.length = b.nparams := by rw [← hargs]; exact forall₂_len hforall
  have hfl : fs.length = c.fields.length := by omega
  refine ⟨l, as, hl, hind, hal, hfl, ?_, ?_⟩
  · rw [← hca]; exact hconv
  · intro k hk
    obtain ⟨hty, A, B, hpk, hD⟩ := htie k hk
    refine ⟨hty, ?_⟩
    have hkf : k < c.fields.length := hfl ▸ hk
    have htk : as.take (piArity c.type - fs.length) = as :=
      List.take_of_length_le (by rw [hpa]; omega)
    rw [htk] at hpk
    have hn : (as.map Prod.snd ++ (fs.take k).map (·.2.1)).length = b.nparams + k := by
      simp only [List.length_append, List.length_map, List.length_take]; omega
    have hlt2 : b.nparams + k < ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map (VExpr.instL L)).length := by
      simp only [List.length_map]; rw [hntel]; omega
    rw [hinst, piInst_prefix _ _ _ _ (by rw [hn]; omega), hn, List.drop_eq_getElem_cons hlt2] at hpk
    have hg : ((c.paramTys b.nparams ++ c.fields.map (·.ty)).map (VExpr.instL L))[b.nparams + k] =
        (c.fields[k]!).ty.instL L := by
      simp only [List.getElem_map]
      rw [List.getElem_append_right (by omega)]
      simp [hplen, getElem!_pos c.fields k hkf]
    rw [hg] at hpk
    simp only [Soulgem.forallTel, VExpr.subst] at hpk
    have hA := (VExpr.forallE.inj (Option.some.inj hpk)).1
    rw [← hA] at hD
    exact hD

end SBlock
end Soulgem.Spec
