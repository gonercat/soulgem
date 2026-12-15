import Sgcheck.U.EtaL3

/-! # Structure η: the major's projections observe the join of the chains' fields (layer 6, part 15) -/

namespace Lean4Lean
namespace VEnv
namespace Glued
variable {K : Base}

theorem relE_refl : ∀ es : List (VExpr × VExpr × List Tok), List.Forall₂ (RelE K) es es
  | [] => .nil
  | _ :: es => .cons ⟨.inl rfl, .inl rfl, fun _ hb => Down.self hb⟩ (relE_refl es)

theorem obs_subst {O : Oracle} (M : VExpr) (τ σ : VExpr.Subst) (ρ : SEnv) (u : Tok) :
    Obs K O (M.subst τ) σ ρ u ↔ Down K (Raw K O M (τ.comp σ) (fun i => Raw K O (τ i) σ ρ)) u := by
  unfold Obs; rw [Raw_subst]

end Glued
end VEnv
end Lean4Lean

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {K : Base} {O : Oracle} {E : VEnv} {b : SBlock} {c : SCtor} {ls : List VLevel}

/-- `canon_fit` for the whole field telescope too (`k ≤ nf`), at one list of entries: the result type is a sort. -/
theorem canon_fit_le (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hE : E.Ordered)
    (hv : Valid K O E) (H : EtaBase E b c) (hls : ∀ l ∈ ls, l.WF K.U)
    {k : Nat} (hk : k ≤ c.fields.length)
    {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}
    (hTelP : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σP ρP)
    {esC : List (VExpr × VExpr × List Tok)} {σC : VExpr.Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC) :
    Fits K O ((b.fieldCtx c k).map (VExpr.instL ls)) σC σC ρC := by
  have hΓp : OnCtx (b.params.reverse.map (VExpr.instL ls)) (E.IsType K.U) := by
    have := (fieldCtx_ok H 0 (Nat.zero_le _)).instL hls
    simpa [fieldCtx] using this
  have hΓk : OnCtx ((b.fieldCtx c k).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok H k hk).instL hls
  have hctxk' : (b.fieldCtx c k).map (VExpr.instL ls) =
      (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)).reverse ++ (b.params.map (VExpr.instL ls)).reverse := by
    simp [fieldCtx, List.map_reverse, List.map_append, List.map_take]
  have hsort : ∀ Γ : List VExpr, E.IsType K.U Γ (.sort .zero) := fun Γ =>
    ⟨_, .sortDF (l := .zero) (l' := .zero) trivial trivial (VLevel.equiv_def'.2 rfl)⟩
  have hT1 : E.IsType K.U [] (Soulgem.forallTel (b.params.map (VExpr.instL ls)) (.sort .zero)) :=
    isType_forallTel hE _ (by simpa [List.map_reverse] using hΓp) (hsort _)
  obtain ⟨hfit1, hρ1⟩ := TelRaw.fits2E (ρb := ρnil) (σb := .id) hKo hΓ₀ hE hv hTelP (relE_refl esP)
    (show OnCtx ([] : List VExpr) (E.IsType K.U) from trivial) hT1 (fits_nil .id .id ρnil)
    (fun i b hb => (hb : False).elim)
  have hT2 : E.IsType K.U (b.params.map (VExpr.instL ls)).reverse
      (Soulgem.forallTel (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) (.sort .zero)) := by
    refine isType_forallTel hE _ ?_ (hsort _)
    · rw [← hctxk']; exact hΓk
  obtain ⟨hfit2, -⟩ := TelRaw.fits2E hKo hΓ₀ hE hv hTelC (relE_refl esC) (by simpa [List.map_reverse] using hΓp) hT2
    (by simpa using hfit1) hρ1
  rw [hctxk']
  have e1 := (TelRaw.ent hTelP).1
  have e2 := (TelRaw.ent hTelC).1
  rw [← e1, ← e2] at hfit2
  exact hfit2


/-- A chain realizable at the major's type, with its `ChainData` at the rule. -/
def ChainPkg (K : Base) (E : VEnv) (b : SBlock) (c : SCtor) (ls : List VLevel) (σP : VExpr.Subst) (m : VExpr)
    (Pt : Tok → Prop) (T : VExpr) (y : Tok) : Prop :=
  ∃ (fE : List (VExpr × VExpr × List Tok)) (L : List VLevel) (as : List (VExpr × VExpr)),
    y = mkChain fE (.cnil (b.types[0]!).name c.name L) ∧ List.Forall₂ (· ≈ ·) L ls ∧
    ChainOK K Pt m T fE (.cnil (b.types[0]!).name c.name L) ∧ ChainData K E b c ls σP m as fE

theorem chainPkg_of_real {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}
    (R : RuleCtx K O E b c ls esP σP ρP) (hη : K.etaT (b.types[0]!).name) {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
      (entσ .id esP) (entρ ρnil esP)) τ)
    {m : VExpr} {y : Tok} (hy : RealAt K Pt m (((b.Sd b.nparams).instL ls).subst σP) y) :
    ChainPkg K E b c ls σP m Pt (((b.Sd b.nparams).instL ls).subst σP) y := by
  obtain rfl := R.hσ
  obtain ⟨fE, L, as, l, rfl, hL, hok, -, hD⟩ := chain_pack R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls R.hlen R.hesP
    R.W0 hη hPt hy
  exact ⟨fE, L, as, rfl, hL, hok, hD⟩

/-- The levels a chain token ends at. -/
def chainLs : Tok → List VLevel
  | .cnil _ _ L => L
  | _ => []


/-- A chain below the join of the chains of `X`, field by field, is entailed by `X`. -/
theorem ent_of_chain {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}
    (R : RuleCtx K O E b c ls esP σP ρP) (hη : K.etaT (b.types[0]!).name) {Pt : Tok → Prop} {m : VExpr}
    {T : VExpr} {X : List Tok} (hX : ∀ y ∈ X, ChainPkg K E b c ls σP m Pt T y)
    {z : Tok} (hz : ChainPkg K E b c ls σP m Pt T z)
    (htok : ∀ (fZ : List (VExpr × VExpr × List Tok)) (L : List VLevel),
      z = mkChain fZ (.cnil (b.types[0]!).name c.name L) → ∀ k (hk : k < fZ.length), ∀ u ∈ (fZ[k]).2.2,
      Down K (· ∈ X.flatMap fun y => fldToks y k) u) :
    Ent K X z := by
  obtain ⟨fZ, L, as, rfl, hLz, hokz, hDz⟩ := hz
  have htok := htok fZ L rfl
  have hrls := blockLs_lsOf (b := b) R.hlen
  by_cases hXe : X = []
  · subst hXe
    unfold ChainOK at hokz
    obtain ⟨l, as', ci, R', args, hl, hind, hci, hpi, hsp, hforall, hconv, hηc, htie⟩ := hokz
    obtain ⟨f, hf, hne⟩ := (hηc hη).1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨x, hx, he⟩ := htok k hk u hu
    have hx' : x = [] := List.eq_nil_iff_forall_not_mem.2 (fun v hv => by simpa using hx v hv)
    subst hx'
    exact (Ent.nil_false _ he).elim
  let Cs : List (List (VExpr × VExpr × List Tok) × List VLevel) := X.map fun y => (y.chain.1, chainLs y.chain.2)
  have hCs : ∀ p ∈ Cs, ∃ (fE : List (VExpr × VExpr × List Tok)) (Ly : List VLevel) (asy : List (VExpr × VExpr)),
      p = (fE, Ly) ∧ mkChain fE (.cnil (b.types[0]!).name c.name Ly) ∈ X ∧ List.Forall₂ (· ≈ ·) Ly ls ∧
      ChainData K E b c ls σP m asy fE := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    obtain ⟨fE, Ly, asy, rfl, hLy, -, hDy⟩ := hX y hy
    exact ⟨fE, Ly, asy, by simp [chain_mkChain_cnil, chainLs], hy, hLy, hDy⟩
  have hXcs : Cs.map (fun p => mkChain p.1 (.cnil (b.types[0]!).name c.name p.2)) = X := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) fun y hy => ?_).trans (List.map_id X)
    obtain ⟨fE, Ly, asy, rfl, -, -, -⟩ := hX y hy
    simp [chain_mkChain_cnil, chainLs]
  have hne : Cs ≠ [] := by simp [Cs, hXe]
  have key := ent_join (I := (b.types[0]!).name) (c := c.name) (L := L) fZ Cs hne
    (fun p hp => by
      obtain ⟨fE, Ly, asy, rfl, -, hLy, -⟩ := hCs p hp
      exact lvs_trans hLz (lvs_symm hLy))
    (fun p hp => by
      obtain ⟨fE, Ly, asy, rfl, -, -, hDy⟩ := hCs p hp
      simp only [hDy.hT, hDz.hT])
    (fun p hp k hk hk' => by
      obtain ⟨fE, Ly, asy, rfl, -, -, hDy⟩ := hCs p hp
      have hkc : k < c.fields.length := by rw [← hDz.hT]; exact hk
      have tz := chain_ty R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hDz k hkc
      have ty := chain_ty R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hDy k hkc
      refine ⟨TyEq.trans tz (TyEq.symm ty), ?_⟩
      have pz := projm_chain R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hDz.hA (by simp [hDz.hT]) hDz.hsp
        hDz.hmk hDz.hseA k hkc
      have py := projm_chain R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hDy.hA (by simp [hDy.hT]) hDy.hsp
        hDy.hmk hDy.hseA k hkc
      simp only [List.getElem_map] at pz py
      exact Or.inr (tz.symm.defeq (pz.symm.trans py)))
    (fun k hk u hu => by
      obtain ⟨x, hx, he⟩ := htok k hk u hu
      refine ⟨x, fun v hv => ?_, he⟩
      obtain ⟨y, hy, hv'⟩ := List.mem_flatMap.1 (hx v hv)
      obtain ⟨fE, Ly, asy, rfl, -, -, hDy⟩ := hX y hy
      have hkc : k < fE.length := by rw [hDy.hT, ← hDz.hT]; exact hk
      rw [fldToks_mkChain _ _ _ _ _ hkc] at hv'
      exact ⟨(fE, Ly), List.mem_map.2 ⟨_, hy, by simp [chain_mkChain_cnil, chainLs]⟩, hkc, hv'⟩)
  rw [hXcs] at key
  exact key


/-- The tokens realizable at the major's type are the type former's observations at the rule's entries. -/
abbrev EtaPt (K : Base) (O : Oracle) (b : SBlock) (ls : List VLevel) (σP : VExpr.Subst) (ρP : SEnv) : Tok → Prop :=
  Down K (Raw K O ((b.Sd b.nparams).instL ls) σP ρP)

/-- The setting of the η rule's soundness: a rule context, a major `m` typed at the type former, and the tokens `X`
of its entry, each realizable at the type former. -/
structure EtaX (K : Base) (O : Oracle) (E : VEnv) (b : SBlock) (c : SCtor) (ls : List VLevel)
    (esP : List (VExpr × VExpr × List Tok)) (σP : VExpr.Subst) (ρP : SEnv) (m : VExpr) (X : List Tok) : Prop where
  R : RuleCtx K O E b c ls esP σP ρP
  hη : K.etaT (b.types[0]!).name
  hPt : ∀ τ, EtaPt K O b ls σP ρP τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
    (entσ .id esP) (entρ ρnil esP)) τ
  hm : K.env.HasType K.U K.Γ m (((b.Sd b.nparams).instL ls).subst σP)
  hXr : ∀ y ∈ X, RealAt K (EtaPt K O b ls σP ρP) m (((b.Sd b.nparams).instL ls).subst σP) y

variable {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv} {m : VExpr} {X : List Tok}

theorem EtaX.pkg (H : EtaX K O E b c ls esP σP ρP m X) : ∀ y ∈ X,
    ChainPkg K E b c ls σP m (EtaPt K O b ls σP ρP) (((b.Sd b.nparams).instL ls).subst σP) y :=
  fun y hy => chainPkg_of_real H.R H.hη H.hPt (H.hXr y hy)

theorem EtaX.canon (H : EtaX K O E b c ls esP σP ρP m X) :
    ∃ (σC : VExpr.Subst) (ρC : SEnv), TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls))
      σP ρP ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC :=
  canon_telraw H.R H.hPt H.hm (fun y hy => by
    obtain ⟨fE, L, as, rfl, -, -, hD⟩ := H.pkg y hy
    exact ⟨fE, L, as, rfl, H.hXr _ hy, hD⟩) c.fields.length (Nat.le_refl _)


/-- The row oracle's data for the block's type former and constructor. -/
structure RowCtx (K : Base) (P : RowKind) (b : SBlock) : Prop where
  hP : P.Mono
  hT : ∀ O ls, P O (b.types[0]!).name ls = typeRow K b 0 O ls
  hC : ∀ O ls, P O (iCtor b 0 0).name ls = ctorRow b 0 (iCtor b 0 0) ls
  hcT : K.env.constants (b.types[0]!).name = some ⟨b.uvars, (b.types[0]!).type⟩
  hcC : K.env.constants (iCtor b 0 0).name = some ⟨b.uvars, (iCtor b 0 0).type⟩

theorem lsOf_wf (F : EtaFacts b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) : ∀ l ∈ b.lsOf ls, l.WF K.U := by
  intro l hl
  simp only [lsOf, F.large, if_true, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact trivial
  · exact hls l hl

/-- The constructor's row at the canonical entries: a chain of the canonical field entries. -/
theorem eta_ctor_row {P : RowKind} (RC : RowCtx K P b)
    (H : EtaX K (rowO K P) E b c ls esP σP ρP m X) {y0 : Tok} (hy0 : y0 ∈ X) :
    ∃ esC : List (VExpr × VExpr × List Tok),
      esC.map (·.2) = (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).map (·.2) ∧
      (∀ k (hk : k < c.fields.length) (h : b.nparams + k < esC.length),
        esC[b.nparams + k]'h = b.canonE c ls σP m X k) ∧
      rowO K P c.name ls (lamN esC (mkChain (esC.drop b.nparams) (.cnil (b.types[0]!).name c.name ls))) := by
  have R := H.R
  have F := R.H.facts
  have hls' := lsOf_wf F R.hls
  obtain ⟨σC, ρC, hcan⟩ := H.canon
  have hrls := blockLs_lsOf (b := b) R.hlen
  have hM : TelRaw K (rowO K P) (midTgt b 0 0 (b.lsOf ls)) .id ρnil
      (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC := by
    have := TelRaw.append R.hTelP hcan
    rw [List.take_of_length_le (by simp)] at this
    simp only [midTgt, iCtor_eta F, hrls, List.map_append]
    exact this
  have hF := R.H.ctorFacts
  obtain ⟨esC, hCt, hmap⟩ := TelRaw.convS R.hKo R.hΓ₀ R.H.ordered R.hv hM (hF.convCtor hls') trivial
    (fits_nil _ _ _)
  have hesM : (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length = b.nparams + c.fields.length := by
    simp [R.hesP]
  have hCl : esC.length = b.nparams + c.fields.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, hesM] at this
    exact this
  obtain ⟨fE0, L0, as0, e0, hL0, hok0, hD0⟩ := H.pkg y0 hy0
  have hη' : K.etaT (b.types[0]!).name → ∃ f ∈ esC.drop b.nparams, f.2.2 ≠ [] := by
    intro hη
    unfold ChainOK at hok0
    obtain ⟨l, as', ci, R', args, hl, hind, hci, hpi, hsp, hforall, hconv, hηc, htie⟩ := hok0
    obtain ⟨f, hf, hne⟩ := (hηc hη).1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    have hkc : k < c.fields.length := by rw [← hD0.hT]; exact hk
    have hi : b.nparams + k < esC.length := by omega
    refine ⟨esC[b.nparams + k], by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by rw [List.getElem_drop]⟩, ?_⟩
    have e1 := getElem_map_snd_eq hmap hi (by omega)
    rw [e1, List.getElem_append_right (by simp [R.hesP])]
    simp only [R.hesP, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, canonE]
    intro hem
    have : u ∈ X.flatMap fun y => fldToks y k :=
      List.mem_flatMap.2 ⟨y0, hy0, by rw [e0, fldToks_mkChain _ _ _ _ _ hk]; exact hu⟩
    rw [hem] at this
    exact absurd this (List.not_mem_nil)
  have hl : ¬b.level.inst (blockLs b (b.lsOf ls)) ≈ .zero := by rw [hrls]; exact hD0.hlev
  have hidx : (iCtor b 0 0).idx.length = (b.types[0]!).indices.length := by
    rw [iCtor_eta F, F.idx, F.tidx]
  have hηI : K.etaT (b.types[0]!).name → (b.types[0]!).indices = [] := fun _ => F.tidx
  have hrow := ctorRow_chain R.hKo R.hΓ₀ RC.hP RC.hT RC.hC RC.hcT RC.hcC R.H.ordered R.hv hF hidx hls' hl hM hCt
    hmap hη' hηI
  rw [iCtor_eta F, hrls] at hrow
  refine ⟨esC, hmap, fun k hk h => ?_, hrow⟩
  refine Prod.ext ?_ (by
    rw [getElem_map_snd_eq hmap h (by omega), List.getElem_append_right (by simp [R.hesP])]
    simp [R.hesP, canonE])
  have hfc : (iCtor b 0 0).fields.length = c.fields.length := by rw [iCtor_eta F]
  have hM2 : b.nparams + k < (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length := by omega
  have e1 := TelRaw.entry_type hCt (b.nparams + k) h (by simp [ctorTel, hF.plen]; omega)
  have e2 := TelRaw.entry_type hM (b.nparams + k) hM2 (by rw [midTgt_length]; simp [iCtor_eta F]; omega)
  have hsnd : ((esC.take (b.nparams + k)).map (·.2)) =
      (((esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).take (b.nparams + k)).map (·.2)) := by
    rw [List.map_take, List.map_take, hmap]
  rw [(ent_congr hsnd .id ρnil).1] at e1
  have h1 : (ctorTel b 0 0 (b.lsOf ls))[b.nparams + k]'(by simp [ctorTel, hF.plen]; omega) =
      (midTgt b 0 0 (b.lsOf ls))[b.nparams + k]'(by rw [midTgt_length]; simp [iCtor_eta F]; omega) := by
    have hkf : k < (iCtor b 0 0).fields.length := by rw [iCtor_eta F]; exact hk
    rw [midTgt_field hkf]
    simp only [ctorTel, List.getElem_map]
    rw [List.getElem_append_right (by rw [hF.plen]; omega), List.getElem_map, getElem!_pos _ k hkf]
    simp [hF.plen]
  rw [e1, h1, ← e2, List.getElem_append_right (by simp [R.hesP])]
  simp [R.hesP, canonE]



/-- Every chain of `X` is entailed by the canonical chain the constructor's row observes. -/
theorem eta_out_ent {P : RowKind} (H : EtaX K (rowO K P) E b c ls esP σP ρP m X)
    {esC : List (VExpr × VExpr × List Tok)}
    (hCl : esC.length = b.nparams + c.fields.length)
    (hfld : ∀ k (hk : k < c.fields.length) (h : b.nparams + k < esC.length),
        esC[b.nparams + k]'h = b.canonE c ls σP m X k) {y : Tok} (hy : y ∈ X) :
    Ent K [mkChain (esC.drop b.nparams) (.cnil (b.types[0]!).name c.name ls)] y := by
  have R := H.R
  have hrls := blockLs_lsOf (b := b) R.hlen
  obtain ⟨fE, L, as, rfl, hL, -, hD⟩ := H.pkg y hy
  have hdl : (esC.drop b.nparams).length = c.fields.length := by simp; omega
  have key := ent_join (K := K) (I := (b.types[0]!).name) (c := c.name) (L := L) fE
    [(esC.drop b.nparams, ls)] (by simp) (fun p hp => by simp at hp; subst hp; exact hL)
    (fun p hp => by simp at hp; subst hp; simp only [hdl, hD.hT])
    (fun p hp k hk hk' => by
      simp at hp; subst hp
      have hkc : k < c.fields.length := by rw [← hD.hT]; exact hk
      have hd : (esC.drop b.nparams)[k]'hk' = b.canonE c ls σP m X k := by
        rw [List.getElem_drop]; exact hfld k hkc _
      have ty := chain_ty R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hD k hkc
      have py := projm_chain R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hD.hA (by simp [hD.hT]) hD.hsp
        hD.hmk hD.hseA k hkc
      simp only [List.getElem_map] at py
      rw [hd]
      exact ⟨by simpa [canonE] using ty, Or.inr (ty.symm.defeq (by simpa [canonE] using py.symm))⟩)
    (fun k hk u hu => by
      have hkc : k < c.fields.length := by rw [← hD.hT]; exact hk
      refine Down.self ⟨(esC.drop b.nparams, ls), by simp, by simp; omega, ?_⟩
      have hd : (esC.drop b.nparams)[k]'(by omega) = b.canonE c ls σP m X k := by
        rw [List.getElem_drop]; exact hfld k hkc _
      rw [hd]
      simp only [canonE]
      exact List.mem_flatMap.2 ⟨_, hy, by rw [fldToks_mkChain _ _ _ _ _ hk]; exact hu⟩)
  simpa using key


/-- A chain realizable at the major's type makes the major convertible to the constructor applied to the rule's
parameters and projections of the major. -/
theorem mconv {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}
    (R : RuleCtx K O E b c ls esP σP ρP) {m : VExpr} {as : List (VExpr × VExpr)}
    {fE : List (VExpr × VExpr × List Tok)} (hD : ChainData K E b c ls σP m as fE) :
    K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst (tσ σP (b.projms c ls (σP.cons m) c.fields.length)))
      (((b.Sd b.nparams).instL ls).subst σP) := by
  have hrls := blockLs_lsOf (b := b) R.hlen
  have hT : (fE.map (·.2.1)).length = c.fields.length := by simp [hD.hT]
  have ih := projm_chain R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hD.hA hT hD.hsp hD.hmk hD.hseA
  have Q := projs_se R.hKo R.hΓ₀ R.hv.le R.H R.hls R.W0 (m := m) hT (n := c.fields.length) (Nat.le_refl _)
    (fun j hj => ih j hj)
  have hse := hD.hseA c.fields.length (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at hse Q
  have SE := seTrans R.hKo R.hΓ₀ hse (seSymm R.hKo R.hΓ₀ Q)
  have hI := ((mkRaw_typed R.H R.hctx).instL R.hls).mono R.hv.le
  have hI2 := hI.substDF R.hKo SE.left.wf R.hΓ₀ SE
  have h1 := hD.hmk
  unfold mkAt at h1
  have hSd := Sd_tau (b := b) (c := c) (b.lsOf ls) (es := chainEnts as (fE.map (·.2.1)))
    (by rw [chainEnts_length, hD.hA, hT])
  rw [blockLs_lsOf R.hlen, chainEnts_σ hD.hA, chainEnts_σP hD.hA] at hSd
  rw [hSd] at hI2
  have hTy : TyEq K K.Γ (((b.Sd b.nparams).instL ls).subst (tσ .id (as.map Prod.snd)))
      (((b.Sd b.nparams).instL ls).subst σP) := by
    obtain ⟨uS, huS⟩ := R.hctx.2.2
    have hT2 := ((huS.instL R.hls).mono R.hv.le).substDF R.hKo hD.hsp.left.wf R.hΓ₀ hD.hsp
    exact .inr (.one (by simpa [VExpr.instL, VExpr.subst] using hT2))
  exact h1.trans (hTy.defeq hI2)


/-- The whole field telescope's canonical entries, with the substitution and semantic environment they reach. -/
theorem EtaX.full (H : EtaX K O E b c ls esP σP ρP m X) :
    ∃ (σC : VExpr.Subst) (ρC : SEnv),
      TelRaw K O ((b.params ++ c.fields.map (·.ty)).map (VExpr.instL ls)) .id ρnil
        (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC := by
  obtain ⟨σC, ρC, hcan⟩ := H.canon
  refine ⟨σC, ρC, ?_⟩
  have := TelRaw.append H.R.hTelP hcan
  rw [List.take_of_length_le (by simp)] at this
  simpa [List.map_append] using this

/-- A field variable, read at the canonical entries, observes the join of the chains' tokens of that field. -/
theorem raw_canon_var (H : EtaX K O E b c ls esP σP ρP m X) {a : Nat} (ha : a < c.fields.length)
    {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) :
    Raw K O ((Spec.var (b.nparams + c.fields.length) (b.nparams + a)).instL ls) σC ρC =
      (· ∈ (b.canonE c ls σP m X a).2.2) := by
  have R := H.R
  have hρ : ρC = entρ ρnil (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)) := by
    rw [entρ_append, ← (TelRaw.ent R.hTelP).2, ← (TelRaw.ent hcan).2]
  have hl : (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length =
      b.nparams + c.fields.length := by simp [R.hesP]
  have hi : b.nparams + a < (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length := by omega
  have hv := var_entρ hi ρnil
  rw [hl, ← hρ] at hv
  have : (Spec.var (b.nparams + c.fields.length) (b.nparams + a)).instL ls =
      Spec.var (b.nparams + c.fields.length) (b.nparams + a) := by simp [Spec.var, VExpr.instL]
  rw [this]
  show ρC _ = _
  rw [hv, List.getElem_append_right (by simp [R.hesP])]
  simp [R.hesP, canonE]

/-- The iota instance at the canonical entries: the projection of the constructor applied to the field variables
observes the join of the chains' field tokens. -/
theorem proj_join (H : EtaX K O E b c ls esP σP ρP m X) {a : Nat} (ha : a < c.fields.length)
    {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) (u : Tok) :
    Obs K O ((b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL ls) σC ρC u ↔
      Down K (· ∈ (b.canonE c ls σP m X a).2.2) u := by
  have R := H.R
  have hΓk : OnCtx ((b.fieldCtx c c.fields.length).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok R.H.toEtaBase c.fields.length (Nat.le_refl _)).instL R.hls
  have hty := (iotaAt_raw R.H R.hctx ha).instL R.hls
  have sA := sound R.hKo R.hΓ₀ R.hv (IsDefEq.strong R.H.ordered hΓk hty)
  have hfit := canon_fit_le R.hKo R.hΓ₀ R.H.ordered R.hv R.H.toEtaBase R.hls (k := c.fields.length)
    (Nat.le_refl _) R.hTelP hcan
  refine ((sA σC σC ρC hfit).1 u).trans ?_
  have hraw := raw_canon_var H ha hcan
  unfold Obs
  rw [hraw]


/-- The rule's projection of a major with the constructor application as the major, against the iota side. -/
theorem proj_subst (H : EtaX K O E b c ls esP σP ρP m X) {a : Nat} (ha : a < c.fields.length)
    {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) (u : Tok) :
    Obs K O ((b.projB c a).instL ls) (σP.cons (((b.mkTm c b.nparams).instL ls).subst σC))
      (ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) u ↔
    Obs K O ((b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL ls) σC ρC u := by
  have R := H.R
  have e := projVM_subst_nat R.H R.H.hc R.hctx ha (D := b.nparams + c.fields.length) (by omega) (b.mkTm c b.nparams)
  have e2 : (b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL ls =
      ((b.projB c a).instL ls).subst (fun i => ((tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++
        [b.mkTm c b.nparams])) i).instL ls) := by
    rw [← e, instL_subst]; rfl
  have hcl := (projB_closed R.H R.hctx ha).instL (ls := ls)
  have hσ : σC = entσ σP ((List.range c.fields.length).map (b.canonE c ls σP m X)) := (TelRaw.ent hcan).1
  have hρ : ρC = entρ ρP ((List.range c.fields.length).map (b.canonE c ls σP m X)) := (TelRaw.ent hcan).2
  have hnf : ((List.range c.fields.length).map (b.canonE c ls σP m X)).length = c.fields.length := by simp
  have hσ' : ∀ j, j < b.nparams → σC (c.fields.length + j) = σP j := fun j _ => by
    rw [hσ, entσ_apply, dif_neg (by rw [hnf]; omega), hnf]; congr 1; omega
  have hρ' : ∀ j, j < b.nparams → ρC (c.fields.length + j) = ρP j := fun j _ => by
    rw [hρ, entρ_apply, dif_neg (by rw [hnf]; omega), hnf]; congr 1; omega
  have hτ : ∀ j, j < b.nparams → (tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++
      [b.mkTm c b.nparams])) (j + 1) = var (b.nparams + c.fields.length) (b.nparams - 1 - j) := fun j hj => by
    rw [tσ_ps]; simp only [List.length_singleton]; rw [dif_neg (by omega), if_pos (by omega)]; congr 1
  have hτ0 : (tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++ [b.mkTm c b.nparams])) 0 =
      b.mkTm c b.nparams := by rw [tσ_ps]; simp
  generalize hτ1 : (fun i => ((tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++
        [b.mkTm c b.nparams])) i).instL ls) = τ1 at e2
  have hτ1' : ∀ i, τ1 i = ((tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++
        [b.mkTm c b.nparams])) i).instL ls := fun i => by rw [← hτ1]
  rw [e2]
  refine Iff.trans ?_ (obs_subst (O := O) ((b.projB c a).instL ls) τ1 σC ρC u).symm
  have hσe : ∀ i < b.nparams + 1, (σP.cons (((b.mkTm c b.nparams).instL ls).subst σC)) i =
      (VExpr.Subst.comp τ1 σC) i := by
    intro i hi
    cases i with
    | zero => show _ = (τ1 0).subst σC; rw [hτ1', hτ0]; rfl
    | succ j =>
      have hj : j < b.nparams := by omega
      show σP j = (τ1 (j + 1)).subst σC
      rw [hτ1', hτ j hj]
      simp only [Spec.var, VExpr.instL, VExpr.subst]
      rw [← hσ' j hj]; congr 1; omega
  have hρe : ∀ i < b.nparams + 1, (ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) i =
      (fun i => Raw K O (τ1 i) σC ρC) i := by
    intro i hi
    cases i with
    | zero => simp only [hτ1', hτ0]; rfl
    | succ j =>
      have hj : j < b.nparams := by omega
      simp only [SEnv.cons]
      rw [hτ1', hτ j hj]
      simp only [Spec.var, VExpr.instL]
      show ρP j = ρC _
      rw [← hρ' j hj]; congr 1; omega
  have hRaw : Raw K O ((b.projB c a).instL ls) (σP.cons (((b.mkTm c b.nparams).instL ls).subst σC))
      (ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) =
      Raw K O ((b.projB c a).instL ls) (VExpr.Subst.comp τ1 σC) (fun i => Raw K O (τ1 i) σC ρC) :=
    funext fun t => propext ⟨Raw_closed hcl hσe hρe t, Raw_closed hcl (fun i hi => (hσe i hi).symm)
      (fun i hi => (hρe i hi).symm) t⟩
  unfold Obs
  rw [hRaw]


/-- The canonical entries leave the parameters' substitution and environment as they were, shifted by the fields. -/
theorem canon_shift (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) :
    (∀ j, σC (c.fields.length + j) = σP j) ∧ (∀ j, ρC (c.fields.length + j) = ρP j) := by
  have hnf : ((List.range c.fields.length).map (b.canonE c ls σP m X)).length = c.fields.length := by simp
  constructor
  · intro j
    rw [(TelRaw.ent hcan).1, entσ_apply, dif_neg (by rw [hnf]; omega), hnf]; congr 1; omega
  · intro j
    rw [(TelRaw.ent hcan).2, entρ_apply, dif_neg (by rw [hnf]; omega), hnf]; congr 1; omega

theorem liftN_shiftS (e : VExpr) (n : Nat) : e.liftN n 0 = e.subst (shiftS n) := liftN_eq_subst e n

theorem sd_shift (ls : List VLevel) :
    (b.Sd (b.nparams + c.fields.length)).instL ls =
      ((b.Sd b.nparams).instL ls).subst (shiftS c.fields.length) := by
  have h := Sd_liftN (b := b) b.nparams (Nat.le_refl _) c.fields.length
  rw [← h, liftN_shiftS, instL_subst]
  rfl

/-- The type former at the rule's parameters, read at the canonical entries, is read at the parameters' entries. -/
theorem sd_raw (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) :
    Raw K O ((b.Sd (b.nparams + c.fields.length)).instL ls) σC ρC = Raw K O ((b.Sd b.nparams).instL ls) σP ρP ∧
    ((b.Sd (b.nparams + c.fields.length)).instL ls).subst σC = ((b.Sd b.nparams).instL ls).subst σP := by
  obtain ⟨hs, hr⟩ := canon_shift H hcan
  have hcl : ((b.Sd b.nparams).instL ls).ClosedN b.nparams := by
    obtain ⟨uS, huS⟩ := H.R.hctx.2.2
    have := huS.closedN H.R.H.ordered (VEnv.CtxWF.closed H.R.H.ordered H.R.hctx.2.1)
    simpa [nparams] using this.instL (ls := ls)
  rw [sd_shift ls]
  constructor
  · funext t
    rw [Raw_subst]
    have h1 : ∀ i < b.nparams, (shiftS c.fields.length).comp σC i = σP i := fun i _ => by
      show σC (i + c.fields.length) = _; rw [Nat.add_comm]; exact hs i
    have h2 : ∀ i < b.nparams, Raw K O (shiftS c.fields.length i) σC ρC = ρP i := fun i _ => by
      show ρC (i + c.fields.length) = _; rw [Nat.add_comm]; exact hr i
    exact propext ⟨Raw_closed hcl h1 h2 t, Raw_closed hcl (fun i hi => (h1 i hi).symm) (fun i hi => (h2 i hi).symm) t⟩
  · rw [VExpr.subst_subst]
    exact subst_congr_closed hcl fun i _ => by
      show σC (i + c.fields.length) = _; rw [Nat.add_comm]; exact hs i


/-- Soundness of the type former at the rule's parameters, and the fit of the parameters. -/
theorem params_fit (H : EtaX K O E b c ls esP σP ρP m X) :
    Sound K O (b.params.reverse.map (VExpr.instL ls)) ((b.Sd b.nparams).instL ls) ((b.Sd b.nparams).instL ls)
      (.sort (H.R.hctx.2.2.choose.inst ls)) ∧
    Fits K O (b.params.reverse.map (VExpr.instL ls)) σP σP ρP := by
  have R := H.R
  have hΓp : OnCtx (b.params.reverse.map (VExpr.instL ls)) (E.IsType K.U) := by
    have := (fieldCtx_ok R.H.toEtaBase 0 (Nat.zero_le _)).instL R.hls
    simpa [fieldCtx] using this
  refine ⟨?_, ?_⟩
  · have := R.hctx.2.2.choose_spec.instL R.hls
    have h2 : E.HasType K.U (b.params.reverse.map (VExpr.instL ls)) ((b.Sd b.nparams).instL ls)
        (.sort (R.hctx.2.2.choose.inst ls)) := by simpa [List.map_reverse, VExpr.instL] using this
    exact sound R.hKo R.hΓ₀ R.hv (IsDefEq.strong R.H.ordered hΓp h2)
  · have := canon_fit_le R.hKo R.hΓ₀ R.H.ordered R.hv R.H.toEtaBase R.hls (k := 0) (Nat.zero_le _) R.hTelP
      (esC := []) (σC := σP) (ρC := ρP) (by simpa using TelRaw.nil)
    simpa [fieldCtx, List.map_reverse] using this

/-- The tokens of the constructor application's raw observations are realizable at the type former. -/
theorem Mtok_real (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    (hconvm : K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC)
      (((b.Sd b.nparams).instL ls).subst σP)) (t : Tok)
    (ht : Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC t) :
    RealAt K (EtaPt K O b ls σP ρP) m (((b.Sd b.nparams).instL ls).subst σP) t := by
  have R := H.R
  have hΓk : OnCtx ((b.fieldCtx c c.fields.length).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok R.H.toEtaBase c.fields.length (Nat.le_refl _)).instL R.hls
  have sTm := sound R.hKo R.hΓ₀ R.hv
    (IsDefEq.strong R.H.ordered hΓk ((mkRaw_typed R.H R.hctx).instL R.hls))
  have fit := canon_fit_le R.hKo R.hΓ₀ R.H.ordered R.hv R.H.toEtaBase R.hls (k := c.fields.length)
    (Nat.le_refl _) R.hTelP hcan
  have h1 := (sTm σC σC ρC fit).2.1 t ht
  obtain ⟨hraw, hsub⟩ := sd_raw H hcan
  obtain ⟨sSd, fitP⟩ := params_fit H
  refine RealAt.move (P := Obs K O ((b.Sd (b.nparams + c.fields.length)).instL ls) σC ρC) (fun τ hτ => ?_)
    (sSd.tyReal fitP) (.inl hsub) hconvm.symm t h1
  show Down K (Raw K O ((b.Sd b.nparams).instL ls) σP ρP) τ
  rw [← hraw]; exact hτ


/-- The major, and the constructor application at the canonical entries, fit the type former and the parameters. -/
theorem fits_major (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    (hconvm : K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC)
      (((b.Sd b.nparams).instL ls).subst σP)) :
    Fits K O ((b.Sd b.nparams :: b.params.reverse).map (VExpr.instL ls)) (σP.cons m)
      (σP.cons (((b.mkTm c b.nparams).instL ls).subst σC))
      (ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) := by
  have R := H.R
  obtain ⟨sSd, fitP⟩ := params_fit H
  have hA : K.env.HasType K.U (b.params.reverse.map (VExpr.instL ls)) ((b.Sd b.nparams).instL ls)
      (.sort (R.hctx.2.2.choose.inst ls)) := by
    have := (R.hctx.2.2.choose_spec.instL R.hls).mono R.hv.le
    simpa [List.map_reverse, VExpr.instL] using this
  exact Fits.cons' R.hKo R.hΓ₀ fitP hA sSd hconvm (fun t ht => Mtok_real H hcan hconvm t ht)

/-- The rule's projection of the major observes the join of the chains' field tokens, given that the constructor
application's observations and the major's tokens entail each other. -/
theorem proj_obs (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    (hconvm : K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC)
      (((b.Sd b.nparams).instL ls).subst σP))
    (hXM : ∀ y ∈ X, Down K (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC) y)
    (hMX : ∀ t, Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC t → Down K (· ∈ X) t)
    {a : Nat} (ha : a < c.fields.length) (u : Tok) :
    Obs K O ((b.projB c a).instL ls) (σP.cons m) (ρP.cons (· ∈ X)) u ↔
      Down K (· ∈ (b.canonE c ls σP m X a).2.2) u := by
  have R := H.R
  obtain ⟨hcons, hz⟩ := ctxOK_cons R.H.toEtaBase R.hctx
  have hty := projVM0_typedE R.H hcons.1 hcons.2.1 hz ha
  have hΓ' := hcons.2.1.instL R.hls
  have sP := sound R.hKo R.hΓ₀ R.hv (IsDefEq.strong R.H.ordered hΓ' (hty.instL R.hls))
  have fitm := fits_major H hcan hconvm
  have h1 : ∀ i t, (ρP.cons (· ∈ X)) i t → Down K ((ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) i) t :=
    cons_le hXM
  have h2 : ∀ i t, (ρP.cons (Raw K O ((b.mkTm c b.nparams).instL ls) σC ρC)) i t → Down K ((ρP.cons (· ∈ X)) i) t :=
    cons_le hMX
  constructor
  · intro h
    have h1' := Obs_mono R.hKo R.hΓ₀ h1 h
    have h2' := (sP.congr fitm u).1 h1'
    exact (proj_join H ha hcan u).1 ((proj_subst H ha hcan u).1 h2')
  · intro h
    have h3 := (proj_subst H ha hcan u).2 ((proj_join H ha hcan u).2 h)
    exact Obs_mono R.hKo R.hΓ₀ h2 ((sP.congr fitm u).2 h3)


theorem mkArgs_get (b : SBlock) (c : SCtor) {i : Nat} (hi : i < b.nparams + c.fields.length)
    (h : i < (vars (b.nparams + c.fields.length) 0 b.nparams ++
      vars (b.nparams + c.fields.length) b.nparams c.fields.length).length) :
    (vars (b.nparams + c.fields.length) 0 b.nparams ++
      vars (b.nparams + c.fields.length) b.nparams c.fields.length)[i] = var (b.nparams + c.fields.length) i := by
  by_cases h' : i < b.nparams
  · rw [List.getElem_append_left (by simpa [vars] using h'), vars_getElem _ _ _ _ (by simpa [vars] using h')]
    simp
  · rw [List.getElem_append_right (by simpa [vars] using h'), vars_getElem _ _ _ _ (by simp [vars]; omega)]
    simp [vars]; congr 1; omega

/-- The constructor row's chain is a raw observation of the constructor applied to the field variables, read at
the canonical entries. -/
theorem out_mem {P : RowKind} (RC : RowCtx K P b) (H : EtaX K (rowO K P) E b c ls esP σP ρP m X) {y0 : Tok}
    (hy0 : y0 ∈ X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K (rowO K P) (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) :
    ∃ out : Tok, Raw K (rowO K P) ((b.mkTm c b.nparams).instL ls) σC ρC out ∧ ∀ y ∈ X, Ent K [out] y := by
  have R := H.R
  obtain ⟨esC, hmap, hfld, hrow⟩ := eta_ctor_row RC H hy0
  have hesF : ((List.range c.fields.length).map (b.canonE c ls σP m X)).length = c.fields.length := by simp
  have hCl : esC.length = b.nparams + c.fields.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_append, R.hesP, hesF] at this
    exact this
  refine ⟨mkChain (esC.drop b.nparams) (.cnil (b.types[0]!).name c.name ls), ?_, fun y hy => eta_out_ent H hCl hfld hy⟩
  have eL : (b.mkTm c b.nparams).instL ls = Glued.appN (.const c.name ls)
      ((vars (b.nparams + c.fields.length) 0 b.nparams ++
        vars (b.nparams + c.fields.length) b.nparams c.fields.length).map (VExpr.instL ls)) := by
    have e0 : b.mkTm c b.nparams = Glued.appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + c.fields.length) 0 b.nparams ++
          vars (b.nparams + c.fields.length) b.nparams c.fields.length) := rfl
    rw [e0, Glued.instL_appN]
    simp only [VExpr.instL, Glued.ownLevels_inst R.hlen]
  rw [eL]
  refine (raw_appN _ _ _).2 ⟨esC, hrow, forall₂_of_get (by simp [hCl, vars]) fun i h h' => ?_⟩
  have hD : i < b.nparams + c.fields.length := by omega
  have hl : (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length = b.nparams + c.fields.length := by
    simp [R.hesP]
  have hσC : σC = entσ .id (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)) := by
    rw [entσ_append, ← (TelRaw.ent R.hTelP).1, (TelRaw.ent hcan).1]
  have hρC : ρC = entρ ρnil (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)) := by
    rw [entρ_append, ← (TelRaw.ent R.hTelP).2, (TelRaw.ent hcan).2]
  have hsnd := getElem_map_snd_eq hmap (by omega) (by omega)
  have hread := var_ent_read (K := K) (O := rowO K P) hσC hρC (L := i) (by omega) (e := esC[i]'(by omega)) hsnd
  rw [hl] at hread
  simp only [List.getElem_map]
  rw [mkArgs_get b c hD (by simpa [vars] using hD)]
  simpa [Spec.var, VExpr.instL] using hread


/-- What a constructor row token says: a chain of the entries after the parameters. -/
theorem ctor_row_inv {P : RowKind} (RC : RowCtx K P b) (F : EtaFacts b c) {ls : List VLevel}
    {es : List (VExpr × VExpr × List Tok)} {t : Tok} (hlen : es.length = b.nparams + c.fields.length)
    (hf : rowO K P c.name ls (lamN es t)) :
    ∃ (esP' fZ : List (VExpr × VExpr × List Tok)) (ls0 : List VLevel), es = esP' ++ fZ ∧ esP'.length = b.nparams ∧
      fZ.length = c.fields.length ∧ t = mkChain fZ (.cnil (b.types[0]!).name c.name ls0) := by
  obtain ⟨⟨ls0, hwf0, hls0, hp⟩, -⟩ := (rowO_fix RC.hP _ _ _).1 hf
  rw [show c.name = (iCtor b 0 0).name by rw [iCtor_eta F], RC.hC] at hp
  obtain ⟨esP', esF', hτ, h1, h2⟩ := hp
  rw [iCtor_eta F] at h2 hτ
  have hl2 : es.length = (esP' ++ esF').length := by simp [h1, h2, hlen]
  obtain ⟨hes, rfl⟩ := lamN_inj hτ hl2
  exact ⟨esP', esF', ls0, hes, h1, h2, rfl⟩

/-- A raw observation of the constructor applied to the field variables is a chain whose field tokens lie below the
join of the chains' tokens. -/
theorem raw_mk_inv {P : RowKind} (RC : RowCtx K P b) (H : EtaX K (rowO K P) E b c ls esP σP ρP m X)
    {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K (rowO K P) (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC) {t : Tok}
    (ht : Raw K (rowO K P) ((b.mkTm c b.nparams).instL ls) σC ρC t) :
    ∃ (fZ : List (VExpr × VExpr × List Tok)) (ls0 : List VLevel),
      t = mkChain fZ (.cnil (b.types[0]!).name c.name ls0) ∧ fZ.length = c.fields.length ∧
      ∀ k (hk : k < fZ.length), ∀ u ∈ (fZ[k]).2.2, Down K (· ∈ X.flatMap fun y => fldToks y k) u := by
  have R := H.R
  have F := R.H.facts
  have eL : (b.mkTm c b.nparams).instL ls = Glued.appN (.const c.name ls)
      ((vars (b.nparams + c.fields.length) 0 b.nparams ++
        vars (b.nparams + c.fields.length) b.nparams c.fields.length).map (VExpr.instL ls)) := by
    have e0 : b.mkTm c b.nparams = Glued.appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + c.fields.length) 0 b.nparams ++
          vars (b.nparams + c.fields.length) b.nparams c.fields.length) := rfl
    rw [e0, Glued.instL_appN]
    simp only [VExpr.instL, Glued.ownLevels_inst R.hlen]
  rw [eL] at ht
  obtain ⟨es, hf, hF⟩ := (raw_appN _ _ _).1 ht
  have hlen : es.length = b.nparams + c.fields.length := by
    rw [forall₂_len hF]; simp [vars]
  obtain ⟨esP', esF', ls0, hes, h1, h2, rfl⟩ := ctor_row_inv RC F hlen hf
  subst hes
  refine ⟨esF', ls0, rfl, h2, fun k hk u hu => ?_⟩
  have hkf : k < c.fields.length := by rw [← h2]; exact hk
  have hD : b.nparams + k < b.nparams + c.fields.length := by omega
  have hi : b.nparams + k < (esP' ++ esF').length := by simp [h1]; omega
  have hr := forall₂_getElem hF (b.nparams + k) hi (by simp [vars]; omega)
  rw [List.getElem_append_right (by omega)] at hr
  simp only [List.getElem_map, h1, Nat.add_sub_cancel_left] at hr
  rw [mkArgs_get b c hD (by simpa [vars] using hD), raw_canon_var H hkf hcan] at hr
  exact hr.2 u hu


/-- A chain realizable at the major's type makes the major convertible to the constructor application read at the
canonical entries. -/
theorem hconvm_of_data (H : EtaX K O E b c ls esP σP ρP m X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K O (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    {as : List (VExpr × VExpr)} {fE : List (VExpr × VExpr × List Tok)} (hD : ChainData K E b c ls σP m as fE) :
    K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC) (((b.Sd b.nparams).instL ls).subst σP) := by
  have hσ := canon_σ (b := b) (m := m) (k := c.fields.length) hcan (by simp) (fun j hj => by simp [canonE])
  rw [hσ]
  exact mconv H.R hD

/-- Every raw observation of the constructor application at the canonical entries is entailed by the major's tokens. -/
theorem M_ent {P : RowKind} (RC : RowCtx K P b) (H : EtaX K (rowO K P) E b c ls esP σP ρP m X)
    {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K (rowO K P) (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    (hconvm : K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC)
      (((b.Sd b.nparams).instL ls).subst σP)) {t : Tok}
    (ht : Raw K (rowO K P) ((b.mkTm c b.nparams).instL ls) σC ρC t) : Down K (· ∈ X) t := by
  have hreal := Mtok_real H hcan hconvm t ht
  have hz := chainPkg_of_real H.R H.hη H.hPt hreal
  refine ⟨X, fun y hy => hy, ent_of_chain H.R H.hη (fun y hy => H.pkg y hy) hz ?_⟩
  intro fZ L e k hk u hu
  obtain ⟨fZ', ls0, e', hl, htok⟩ := raw_mk_inv RC H hcan ht
  have : fZ = fZ' := by
    have := congrArg (fun z => z.chain.1) (e.symm.trans e')
    simpa [chain_mkChain_cnil] using this
  subst this
  exact htok k hk u hu


theorem var_cons_subst (n i : Nat) (hi : i < n) (σ : VExpr.Subst) (m : VExpr) :
    (Spec.var (n + 1) i).subst (σ.cons m) = (Spec.var n i).subst σ := by
  show (σ.cons m) (n + 1 - 1 - i) = σ (n - 1 - i)
  rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega]; rfl

theorem var_cons_raw {O : Oracle} (n i : Nat) (hi : i < n) (σ : VExpr.Subst) (m : VExpr) (ρ : SEnv)
    (S : Tok → Prop) : Raw K O (Spec.var (n + 1) i) (σ.cons m) (ρ.cons S) = Raw K O (Spec.var n i) σ ρ := by
  show (ρ.cons S) (n + 1 - 1 - i) = ρ (n - 1 - i)
  rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega]; rfl

/-- The rule's constructor application `c ps (projB 0 x) … (projB (nf-1) x)` over the parameters and the major. -/
def ruleMk (b : SBlock) (c : SCtor) : VExpr :=
  Glued.appN (.const c.name (ownLevels b.uvars))
    (vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c))

/-- The rule's right side observes the constructor row's chain of the canonical entries. -/
theorem out_rule {P : RowKind} (RC : RowCtx K P b) (H : EtaX K (rowO K P) E b c ls esP σP ρP m X) {y0 : Tok}
    (hy0 : y0 ∈ X) {σC : VExpr.Subst} {ρC : SEnv}
    (hcan : TelRaw K (rowO K P) (((c.fields.map (·.ty)).take c.fields.length).map (VExpr.instL ls)) σP ρP
      ((List.range c.fields.length).map (b.canonE c ls σP m X)) σC ρC)
    (hconvm : K.env.IsDefEq K.U K.Γ m (((b.mkTm c b.nparams).instL ls).subst σC)
      (((b.Sd b.nparams).instL ls).subst σP)) :
    ∃ out : Tok, Raw K (rowO K P) ((ruleMk b c).instL ls) (σP.cons m) (ρP.cons (· ∈ X)) out ∧
      ∀ y ∈ X, Ent K [out] y := by
  have R := H.R
  obtain ⟨esC, hmap, hfld, hrow⟩ := eta_ctor_row RC H hy0
  have hesF : ((List.range c.fields.length).map (b.canonE c ls σP m X)).length = c.fields.length := by simp
  have hCl : esC.length = b.nparams + c.fields.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_append, R.hesP, hesF] at this
    exact this
  have hXM : ∀ y ∈ X, Down K (Raw K (rowO K P) ((b.mkTm c b.nparams).instL ls) σC ρC) y := by
    intro y hy
    obtain ⟨out, hout, hent⟩ := out_mem RC H hy hcan
    exact ⟨[out], fun t ht => by rw [List.mem_singleton.1 ht]; exact hout, hent y hy⟩
  have hMX := fun t ht => M_ent RC H hcan hconvm (t := t) ht
  refine ⟨mkChain (esC.drop b.nparams) (.cnil (b.types[0]!).name c.name ls), ?_,
    fun y hy => eta_out_ent H hCl hfld hy⟩
  have eL : (ruleMk b c).instL ls = Glued.appN (.const c.name ls)
      ((vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c)).map (VExpr.instL ls)) := by
    unfold ruleMk
    rw [Glued.instL_appN]
    simp only [VExpr.instL, Glued.ownLevels_inst R.hlen]
  rw [eL]
  refine (raw_appN _ _ _).2 ⟨esC, hrow, forall₂_of_get (by simp [hCl, vars]) fun i h h' => ?_⟩
  have hlP : esP.length = b.nparams := R.hesP
  have hl : (esP ++ (List.range c.fields.length).map (b.canonE c ls σP m X)).length = b.nparams + c.fields.length := by
    simp [R.hesP]
  by_cases hi : i < b.nparams
  · have hA : ((vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c)).map
        (VExpr.instL ls))[i] = Spec.var (b.nparams + 1) i := by
      simp only [List.getElem_map]
      rw [List.getElem_append_left (by simpa [vars] using hi), vars_getElem _ _ _ _ (by simpa [vars] using hi)]
      simp [Spec.var, VExpr.instL]
    rw [hA, var_cons_subst _ _ hi, var_cons_raw _ _ hi]
    have hsnd := getElem_map_snd_eq hmap (by omega) (by omega)
    rw [List.getElem_append_left (by omega)] at hsnd
    have hr := var_ent_read (K := K) (O := rowO K P) R.hσ (TelRaw.ent R.hTelP).2 (L := i) (by omega)
      (e := esC[i]'(by omega)) hsnd
    rw [hlP] at hr
    exact hr
  · obtain ⟨j, rfl⟩ : ∃ j, i = b.nparams + j := ⟨i - b.nparams, by omega⟩
    have hj : j < c.fields.length := by omega
    have hA : ((vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c)).map
        (VExpr.instL ls))[b.nparams + j] = (b.projB c j).instL ls := by
      simp only [List.getElem_map]
      rw [List.getElem_append_right (by simpa [vars] using hi)]
      simp [vars]
    rw [hA]
    have he := hfld j hj (by omega)
    rw [he]
    refine ⟨Or.inl rfl, fun u hu => ?_⟩
    exact (proj_obs H hcan hconvm hXM hMX hj u).2 (Down.self hu)


/-- The type former's observations at the rule's parameters are among the type former row's tokens. -/
theorem etaPt_TT {P : RowKind} (RC : RowCtx K P b) {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst}
    {ρP : SEnv} (R : RuleCtx K (rowO K P) E b c ls esP σP ρP) :
    ∀ τ, EtaPt K (rowO K P) b ls σP ρP τ → Down K (TT K (rowO K P) b (b.types[0]!).name c.name ls
      (Spec.vars esP.length 0 b.nparams) (entσ .id esP) (entρ ρnil esP)) τ := by
  have hSd : (b.Sd b.nparams).instL ls = Glued.appN (.const (b.types[0]!).name ls)
      (Spec.vars esP.length 0 b.nparams) := by
    unfold SBlock.Sd
    rw [spec_appN_eq, Glued.instL_appN, vars_instL, R.hesP]
    simp only [VExpr.instL, Glued.ownLevels_inst R.hlen]
  have hσ := R.hσ
  have hρ := (TelRaw.ent R.hTelP).2
  intro τ hτ
  unfold EtaPt at hτ
  rw [hSd] at hτ
  refine Down.mono (fun τ' h' => ?_) hτ
  rw [hσ, hρ] at h'
  exact raw_typeRow_TT RC.hP R.H.hc RC.hT (by simp [Spec.vars, R.hesP]) h'

/-- The rule's telescope's entries: the parameters' entries and the major. -/
theorem rule_tel {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((b.params ++ [b.Sd b.nparams]).map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    ∃ (esP : List (VExpr × VExpr × List Tok)) (σP : VExpr.Subst) (ρP : SEnv) (m : VExpr) (X : List Tok),
      TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σP ρP ∧ σ' = σP.cons m ∧ ρ' = ρP.cons (· ∈ X) ∧
      K.env.HasType K.U K.Γ m (((b.Sd b.nparams).instL ls).subst σP) ∧
      RealAtL K (Down K (Raw K O ((b.Sd b.nparams).instL ls) σP ρP)) m (((b.Sd b.nparams).instL ls).subst σP) X := by
  rw [List.map_append] at htel
  obtain ⟨σP, ρP, h1, h2⟩ := TelRaw.split htel
  rw [List.length_map] at h1 h2
  generalize es.drop b.params.length = esd at h2
  cases h2 with
  | cons ht hx hn =>
    cases hn
    exact ⟨_, σP, ρP, _, _, h1, rfl, rfl, ht, hx⟩


theorem sd_closed (R : RuleCtx K O E b c ls esP σP ρP) : ((b.Sd b.nparams).instL ls).ClosedN b.nparams := by
  obtain ⟨uS, huS⟩ := R.hctx.2.2
  have := huS.closedN R.H.ordered (VEnv.CtxWF.closed R.H.ordered R.hctx.2.1)
  simpa [nparams] using this.instL (ls := ls)

/-- The type former over the parameters and one more variable is read at the parameters. -/
theorem sd_raw_cons (R : RuleCtx K O E b c ls esP σP ρP) (m : VExpr) (S : Tok → Prop) :
    Raw K O ((b.Sd (b.nparams + 1)).instL ls) (σP.cons m) (ρP.cons S) = Raw K O ((b.Sd b.nparams).instL ls) σP ρP ∧
    ((b.Sd (b.nparams + 1)).instL ls).subst (σP.cons m) = ((b.Sd b.nparams).instL ls).subst σP := by
  have hcl := sd_closed R
  have e : (b.Sd (b.nparams + 1)).instL ls = ((b.Sd b.nparams).instL ls).subst (shiftS 1) := by
    have h := Sd_liftN (b := b) b.nparams (Nat.le_refl _) 1
    rw [← h, liftN_shiftS, instL_subst]
    rfl
  rw [e]
  have h1 : ∀ i < b.nparams, (shiftS 1).comp (σP.cons m) i = σP i := fun i _ => rfl
  have h2 : ∀ i < b.nparams, Raw K O (shiftS 1 i) (σP.cons m) (ρP.cons S) = ρP i := fun i _ => rfl
  constructor
  · funext t
    rw [Raw_subst]
    exact propext ⟨Raw_closed hcl h1 h2 t, Raw_closed hcl (fun i hi => (h1 i hi).symm) (fun i hi => (h2 i hi).symm) t⟩
  · rw [VExpr.subst_subst]
    exact subst_congr_closed hcl fun i _ => rfl

/-- Forward direction of the η rule: a token of the major is a token of the constructor of the projections. -/
theorem eta_fwd {P : RowKind} (RC : RowCtx K P b) (hv : Valid K (rowO K P) E) (hKo : K.env.Ordered)
    (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams)
    (hη : K.etaT (b.types[0]!).name) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((b.params ++ [b.Sd b.nparams]).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) ((Spec.var (b.nparams + 1) b.nparams).instL ls) σ' ρ' y) :
    Obs K (rowO K P) ((ruleMk b c).instL ls) σ' ρ' y := by
  obtain ⟨esP, σP, ρP, m, X, hTelP, rfl, rfl, hm, hx⟩ := rule_tel htel
  have R : RuleCtx K (rowO K P) E b c ls esP σP ρP := ⟨hKo, hΓ₀, hv, H, hctx, hls, hlen, hTelP⟩
  have H' : EtaX K (rowO K P) E b c ls esP σP ρP m X := ⟨R, hη, etaPt_TT RC R, hm, (realAtL_iff _).1 hx⟩
  have hvar : (Spec.var (b.nparams + 1) b.nparams).instL ls = .bvar 0 := by simp [Spec.var, VExpr.instL]
  rw [hvar] at hy
  have hyX : y ∈ X := hy
  obtain ⟨σC, ρC, hcan⟩ := H'.canon
  obtain ⟨fE, L, as, -, -, -, hD⟩ := H'.pkg y hyX
  have hconvm := hconvm_of_data H' hcan hD
  obtain ⟨out, hout, hent⟩ := out_rule RC H' hyX hcan hconvm
  exact ⟨[out], fun t ht => by rw [List.mem_singleton.1 ht]; exact hout, hent y hyX⟩


/-- Backward direction of the η rule: a realizable token of the constructor of the projections is a token of the
major. -/
theorem eta_bwd {P : RowKind} (RC : RowCtx K P b) (hv : Valid K (rowO K P) E) (hKo : K.env.Ordered)
    (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams)
    (hη : K.etaT (b.types[0]!).name) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv} {z : Tok}
    (htel : TelRaw K (rowO K P) ((b.params ++ [b.Sd b.nparams]).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hz : Raw K (rowO K P) ((ruleMk b c).instL ls) σ' ρ' z)
    (hreal : RealAt K (Obs K (rowO K P) ((b.Sd (b.nparams + 1)).instL ls) σ' ρ')
      (((Spec.var (b.nparams + 1) b.nparams).instL ls).subst σ') (((b.Sd (b.nparams + 1)).instL ls).subst σ') z) :
    Obs K (rowO K P) ((Spec.var (b.nparams + 1) b.nparams).instL ls) σ' ρ' z := by
  obtain ⟨esP, σP, ρP, m, X, hTelP, rfl, rfl, hm, hx⟩ := rule_tel htel
  have R : RuleCtx K (rowO K P) E b c ls esP σP ρP := ⟨hKo, hΓ₀, hv, H, hctx, hls, hlen, hTelP⟩
  have H' : EtaX K (rowO K P) E b c ls esP σP ρP m X := ⟨R, hη, etaPt_TT RC R, hm, (realAtL_iff _).1 hx⟩
  have hvar : (Spec.var (b.nparams + 1) b.nparams).instL ls = .bvar 0 := by simp [Spec.var, VExpr.instL]
  obtain ⟨hraw, hsub⟩ := sd_raw_cons R m (· ∈ X)
  -- the token is realizable at the type former
  have hreal' : RealAt K (EtaPt K (rowO K P) b ls σP ρP) m (((b.Sd b.nparams).instL ls).subst σP) z := by
    rw [hvar] at hreal
    have e1 : Obs K (rowO K P) ((b.Sd (b.nparams + 1)).instL ls) (σP.cons m) (ρP.cons (· ∈ X)) =
        EtaPt K (rowO K P) b ls σP ρP := by
      unfold Obs EtaPt; rw [hraw]
    rw [e1, hsub] at hreal
    exact hreal
  obtain ⟨σC, ρC, hcan⟩ := H'.canon
  obtain ⟨fZ, L, as, e, hLz, hokz, hDz⟩ := chainPkg_of_real R hη H'.hPt hreal'
  have hconvm := hconvm_of_data H' hcan hDz
  have hXM : ∀ y ∈ X, Down K (Raw K (rowO K P) ((b.mkTm c b.nparams).instL ls) σC ρC) y := by
    intro y hy
    obtain ⟨out, hout, hent⟩ := out_mem RC H' hy hcan
    exact ⟨[out], fun t ht => by rw [List.mem_singleton.1 ht]; exact hout, hent y hy⟩
  have hMX := fun t ht => M_ent RC H' hcan hconvm (t := t) ht
  have eL : (ruleMk b c).instL ls = Glued.appN (.const c.name ls)
      ((vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c)).map (VExpr.instL ls)) := by
    unfold ruleMk
    rw [Glued.instL_appN]
    simp only [VExpr.instL, Glued.ownLevels_inst hlen]
  have hent : Ent K X z := by
    refine ent_of_chain R hη (fun y hy => H'.pkg y hy) ⟨fZ, L, as, e, hLz, hokz, hDz⟩ ?_
    intro fZ' L' e' k hk u hu
    rw [eL] at hz
    obtain ⟨es0, hf, hF⟩ := (raw_appN _ _ _).1 hz
    have hl0 : es0.length = b.nparams + c.fields.length := by
      rw [forall₂_len hF]; simp [vars]
    obtain ⟨esP', fZ0, ls0, hes, h1, h2, ez⟩ := ctor_row_inv RC R.H.facts hl0 hf
    have hfz : fZ' = fZ0 := by
      have := congrArg (fun t => t.chain.1) (e'.symm.trans ez)
      simpa [chain_mkChain_cnil] using this
    subst hfz
    subst hes
    have hkf : k < c.fields.length := by rw [← h2]; exact hk
    have hi : b.nparams + k < (esP' ++ fZ').length := by simp [h1]; omega
    have hr := forall₂_getElem hF (b.nparams + k) hi (by simp [vars]; omega)
    have hA : ((vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map (b.projB c)).map
        (VExpr.instL ls))[b.nparams + k]'(by simp [vars]; omega) = (b.projB c k).instL ls := by
      simp only [List.getElem_map]
      rw [List.getElem_append_right (by simp [vars])]
      simp [vars]
    rw [hA, List.getElem_append_right (by omega)] at hr
    simp only [h1, Nat.add_sub_cancel_left] at hr
    have hu' := hr.2 u hu
    exact (proj_obs H' hcan hconvm hXM hMX hkf u).1 hu'
  rw [hvar]
  exact ⟨X, fun t ht => ht, hent⟩


/-- The structure-η rule `λ ps x, x ≡ λ ps x, c ps (proj_0 x) … (proj_(nf-1) x)` of a one-member block is sound in the
row model, at a stage `E` that carries the block's η facts. -/
theorem etaSound_rS {P : RowKind} (RC : RowCtx K P b) (hv : Valid K (rowO K P) E) (hKo : K.env.Ordered)
    (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams)
    (hη : K.etaT (b.types[0]!).name) {rS : VDefEq} (hS : b.etaRuleS = some rS) (hdf : K.env.defeqs rS)
    (hT : Lean4Lean.VEnv.Infer.TelTyped K.env b.uvars [] (b.params ++ [b.Sd b.nparams]) (Spec.var (b.nparams + 1) b.nparams)
      (b.Sd (b.nparams + 1))) :
    DefeqSound K (rowO K P) rS := by
  have hrS : rS = ⟨b.uvars, Spec.lamTel (b.params ++ [b.Sd b.nparams]) (Spec.var (b.nparams + 1) b.nparams),
      Spec.lamTel (b.params ++ [b.Sd b.nparams]) (ruleMk b c),
      Spec.forallTel (b.params ++ [b.Sd b.nparams]) (b.Sd (b.nparams + 1))⟩ := by
    unfold SBlock.etaRuleS at hS
    rw [H.hc] at hS
    exact (Option.some.inj hS).symm
  subst hrS
  intro E' hE' hv' hle' hwf' ls' hls' hlen'
  refine defeqSound_tel (O := rowO K P) (tel := b.params ++ [b.Sd b.nparams])
    (lb := Spec.var (b.nparams + 1) b.nparams) (rb := ruleMk b c) (res := b.Sd (b.nparams + 1)) hKo hΓ₀
    ⟨spec_lamTel_eq _ _, spec_lamTel_eq _ _, spec_forallTel_eq _ _⟩ hdf hT ?_ ?_ hE' hv' hle' hwf' hls' hlen'
  · intro ls hls hlen es σ' ρ' y htel hy
    exact eta_fwd RC hv hKo hΓ₀ H hctx hη hls hlen htel hy
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    exact eta_bwd RC hv hKo hΓ₀ H hctx hη hls hlen htel hy hreal

end SBlock
end Soulgem.Spec

