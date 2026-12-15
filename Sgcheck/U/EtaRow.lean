import Sgcheck.U.EtaN

/-! # The η fields in their declared context (layer 6, M2 transport, part 1)

`IotaAt` is stated in the context of the η fields with annotations stripped. The model's rows read the fields as the
constructor's declared binders, so this part proves the projection's ι instance in `b.fieldCtx c nf`, the declared
context, where the field variables have the declared field types. -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

theorem fieldCtx_ok {E : VEnv} (H : EtaBase E b c) :
    ∀ a ≤ c.fields.length, OnCtx (b.fieldCtx c a) (E.IsType b.uvars)
  | 0, _ => by
    have := onCtx_params H b.nparams (Nat.le_refl _)
    rw [show b.nparams = b.params.length from rfl, List.take_length] at this
    simpa [fieldCtx] using this
  | a + 1, ha => by
    have ha' : a < c.fields.length := by omega
    rw [fieldCtx_succ b c ha']
    exact ⟨fieldCtx_ok H a (by omega), _, (H.hFt a ha').1⟩

theorem fieldCtx_length (a : Nat) (ha : a ≤ c.fields.length) : (b.fieldCtx c a).length = b.nparams + a := by
  simp [fieldCtx, nparams]; omega

theorem psiA_raw (a : Nat) (ha : a ≤ c.fields.length) :
    b.psiA c b.nparams a = fun k => .bvar (k + (c.fields.length - a)) := by
  funext k
  simp only [psiA]
  by_cases h : k < a
  · rw [if_pos h]; congr 1; omega
  · rw [if_neg h]; congr 1; omega

theorem liftN_eq_subst (e : VExpr) (k : Nat) : e.liftN k 0 = e.subst (fun i => .bvar (i + k)) := by
  rw [← VExpr.subst_id (e := e.liftN k 0), subst_liftN_skip]; rfl

theorem phiRaw_ok {E : VEnv} (H : EtaBase E b c) (h : CtxOK E b b.params.reverse b.nparams) :
    CtxOK E b (b.fieldCtx c c.fields.length) (b.nparams + c.fields.length) := by
  have hl := fieldCtx_length (b := b) (c := c) c.fields.length (Nat.le_refl _)
  refine ⟨⟨hl, by omega, ?_⟩, fieldCtx_ok H _ (Nat.le_refl _), ?_⟩
  · simp [fieldCtx, nparams]
  · obtain ⟨u, hu⟩ := h.2.2
    refine ⟨u, ?_⟩
    have hw := hu.weakN H.ordered (n := (c.fields.map (·.ty)).reverse.length) (k := 0) (Γ' := b.fieldCtx c c.fields.length)
      (by
        have := Ctx.LiftN.zero (n := (c.fields.map (·.ty)).reverse.length) (Γ := b.params.reverse)
          (c.fields.map (·.ty)).reverse rfl
        simpa [fieldCtx, List.take_of_length_le] using this)
    simpa [Sd_liftN b.nparams (Nat.le_refl _), VExpr.liftN] using hw

/-- The field variables of the declared context have the declared types. -/
theorem fieldVarRaw {E : VEnv} (H : EtaBase E b c) {a : Nat} (ha : a < c.fields.length) :
    E.HasType b.uvars (b.fieldCtx c c.fields.length) (var (b.nparams + c.fields.length) (b.nparams + a))
      ((c.fields[a]!).ty.subst (b.psiA c b.nparams a)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = c.fields.map (·.ty) := ⟨_, rfl⟩
  have hMl : M.length = c.fields.length := by simp [hM]
  have hlt : a < M.length := by omega
  have hlk := lookup_rev_eq M b.params.reverse a hlt
  have hctx : b.fieldCtx c c.fields.length = M.reverse ++ b.params.reverse := by
    simp [fieldCtx, hM, List.take_of_length_le]
  have hvar : var (b.nparams + c.fields.length) (b.nparams + a) = .bvar (M.length - 1 - a) := by
    simp only [var, hMl]; congr 1; omega
  have hMa : M[a] = (c.fields[a]!).ty := by simp [hM, getElem!_pos c.fields a ha]
  rw [hctx, hvar]
  have e : (c.fields[a]!).ty.subst (b.psiA c b.nparams a) = (M[a]).liftN (M.length - a) 0 := by
    rw [hMa, psiA_raw a (by omega : a ≤ c.fields.length), liftN_eq_subst, hMl]
  rw [e]
  exact .bvar hlk

/-- `psiA` as a substitution of the declared context into itself is a `SubstEq` when the field variables are typed. -/
theorem seRaw {E : VEnv} (H : EtaBase E b c) (hΦ : OnCtx (b.fieldCtx c c.fields.length) (E.IsType b.uvars))
    (hp : VEnv.Ctx.SubstEq E b.uvars (b.fieldCtx c c.fields.length) (b.psiA c b.nparams 0)
      (b.psiA c b.nparams 0) b.params.reverse) :
    ∀ a ≤ c.fields.length, VEnv.Ctx.SubstEq E b.uvars (b.fieldCtx c c.fields.length) (b.psiA c b.nparams a)
      (b.psiA c b.nparams a) (b.fieldCtx c a)
  | 0, _ => by simpa [fieldCtx] using hp
  | a + 1, ha => by
    have ha' : a < c.fields.length := by omega
    have W := seRaw H hΦ hp a (by omega)
    rw [fieldCtx_succ b c ha']
    refine .cons (by rw [psiA_tail b.nparams a ha]; exact W) (H.hFt a ha').1 ?_
    rw [psiA_tail b.nparams a ha]
    have e : (b.psiA c b.nparams (a + 1)).head = var (b.nparams + c.fields.length) (b.nparams + a) := by
      simp only [VExpr.Subst.head, psiA, var]; rw [if_pos (by omega)]; congr 1; omega
    rw [e]
    exact fieldVarRaw H ha'

theorem seRaw_all {E : VEnv} (H : EtaBase E b c) (h : CtxOK E b b.params.reverse b.nparams) :
    ∀ a ≤ c.fields.length, VEnv.Ctx.SubstEq E b.uvars (b.fieldCtx c c.fields.length) (b.psiA c b.nparams a)
      (b.psiA c b.nparams a) (b.fieldCtx c a) := by
  have hΦ := phiRaw_ok H h
  have hp := paramSubst hΦ.1 hΦ.2.1
  rw [← psiA_zero (b := b) (c := c) b.nparams] at hp
  exact seRaw H hΦ.2.1 hp

/-- The consumed-annotation form of the field variables' types. -/
theorem fieldVarRaw2 {E : VEnv} (H : EtaBase E b c) (h : CtxOK E b b.params.reverse b.nparams) {a : Nat}
    (ha : a < c.fields.length) :
    E.HasType b.uvars (b.fieldCtx c c.fields.length) (var (b.nparams + c.fields.length) (b.nparams + a))
      ((consumeAnn (c.fields[a]!).ty).subst (b.psiA c b.nparams a)) := by
  have W := seRaw_all H h a (by omega)
  have hΦ := phiRaw_ok H h
  obtain ⟨hA, v, hv0⟩ := H.hFt a ha
  have hret := H.inj.retype H.ordered W.wf hv0 hA
  have hsub := hret.substDF H.ordered W.wf hΦ.2.1 W
  exact .defeqDF hsub (fieldVarRaw H ha)

/-- The projection's ι instance in the declared context of the fields. -/
theorem iotaAt_raw {E : VEnv} (H : EtaEnv E b c) (h : CtxOK E b b.params.reverse b.nparams) {a : Nat}
    (ha : a < c.fields.length) :
    E.IsDefEq b.uvars (b.fieldCtx c c.fields.length)
      (b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)
      (var (b.nparams + c.fields.length) (b.nparams + a))
      ((c.fields[a]!).ty.subst (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)) :=
  iotaAt_gen H.toEtaBase ha (pieces_all H a ha) (Nat.le_refl _) (phiRaw_ok H.toEtaBase h)
    (fun a' h' => fieldVarRaw H.toEtaBase h') (fun a' h' => fieldVarRaw2 H.toEtaBase h h')


/-- The projections of the constructor at the field variables, against the field variables, as a `SubstEq` of the
declared fields' context into itself. -/
theorem sePairRaw {E : VEnv} (H : EtaEnv E b c) (h : CtxOK E b b.params.reverse b.nparams) :
    ∀ i ≤ c.fields.length, VEnv.Ctx.SubstEq E b.uvars (b.fieldCtx c c.fields.length)
      (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) i) (b.psiA c b.nparams i) (b.fieldCtx c i)
  | 0, _ => by
    have hΦ := phiRaw_ok H.toEtaBase h
    have := paramSubst hΦ.1 hΦ.2.1
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil]
    have e1 : b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) 0 =
        fun k => VExpr.bvar (k + (b.nparams + c.fields.length - b.nparams)) := by
      funext k; simp [rhoH]
    rw [e1, psiA_zero]
    exact this
  | a + 1, ha => by
    have ha' : a < c.fields.length := by omega
    have W := sePairRaw H h a (by omega)
    rw [fieldCtx_succ b c ha']
    refine .cons (by rw [rhoH_tail, psiA_tail _ _ ha]; exact W) (H.hFt a ha').1 ?_
    rw [rhoH_tail]
    have := iotaAt_raw H h ha'
    have e : (b.psiA c b.nparams (a + 1)).head = var (b.nparams + c.fields.length) (b.nparams + a) := by
      simp only [VExpr.Subst.head, psiA, var]; rw [if_pos (by omega)]; congr 1; omega
    rw [e]
    simpa only [VExpr.Subst.head, rhoH, Nat.add_sub_cancel, if_pos (Nat.succ_pos a), Nat.sub_zero,
      show a + 1 - 1 - 0 = a from rfl] using this

/-! ## The ι rule's entries as a substitution of the declared context -/

section Entries
open Lean4Lean.VEnv.Glued

theorem sh_instL_gen (e : VExpr) (ls : List VLevel) : (b.sh e).instL ls = e.instL (b.blockLevels.map (VLevel.inst ls)) := by
  unfold sh; exact VExpr.instL_instL

/-- The ι rule's field binder `a`, read at the rule's entries, is the declared field type at the parameters' and
earlier fields' entries (the motive and minor premise entries are skipped). -/
theorem fsI_subst (F : EtaFacts b c) (ls : List VLevel) {P MM Fs : List (VExpr × VExpr × List Tok)}
    (hP : P.length = b.nparams) (hM : MM.length = 2) {a : Nat} (hFs : Fs.length = a) (ha : a < c.fields.length) :
    ((b.sh (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty)).instL ls).subst
        (entσ .id (P ++ MM ++ Fs)) =
      (((c.fields[a]!).ty).instL (b.blockLevels.map (VLevel.inst ls))).subst (entσ .id (P ++ Fs)) := by
  rw [sh_instL_gen, place_eq_subst, instL_subst_subst]
  refine subst_congr_closed (F.fclosed a ha).instL fun k hk => ?_
  show entσ .id (P ++ MM ++ Fs) (b.nparams + 2 + a - 1 - b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k)) =
    entσ .id (P ++ Fs) k
  rw [entσ_apply, entσ_apply]
  have hl1 : (P ++ MM ++ Fs).length = b.nparams + 2 + a := by simp [hP, hM, hFs]; omega
  have hl2 : (P ++ Fs).length = b.nparams + a := by simp [hP, hFs]
  have hrev1 : (P ++ MM ++ Fs).reverse = Fs.reverse ++ (MM.reverse ++ P.reverse) := by simp
  have hrev2 : (P ++ Fs).reverse = Fs.reverse ++ P.reverse := by simp
  by_cases hka : k < a
  · have h1 : ¬ (b.nparams + a - 1 - k < b.nparams) := by omega
    have e1 : b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = a - 1 - k + b.nparams + 2 := by
      simp only [σ1, if_neg h1]; omega
    have hj : b.nparams + 2 + a - 1 - b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = k := by omega
    rw [hj, dif_pos (by omega), dif_pos (by omega)]
    rw [List.getElem_of_eq hrev1 (by simp; omega), List.getElem_append_left (by simp [hFs]; omega),
      List.getElem_of_eq hrev2 (by simp; omega), List.getElem_append_left (by simp [hFs]; omega)]
  · have h1 : b.nparams + a - 1 - k < b.nparams := by omega
    have e1 : b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = b.nparams + a - 1 - k := by simp only [σ1, if_pos h1]
    have hj : b.nparams + 2 + a - 1 - b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = k + 2 := by omega
    rw [hj, dif_pos (by omega), dif_pos (by omega)]
    rw [List.getElem_of_eq hrev1 (by simp; omega),
      List.getElem_append_right (by simp [hFs]; omega), List.getElem_append_right (by simp [hM, hFs]; omega),
      List.getElem_of_eq hrev2 (by simp; omega), List.getElem_append_right (by simp [hFs]; omega)]
    simp only [List.length_reverse, hFs, hM, show k + 2 - a - 2 = k - a by omega]

theorem iotaTel_eta (F : EtaFacts b c) (hc : b.etaCtor? = some c) : iotaTel b 0 0 = b.preTel ++ b.fsI c := by
  have hp := pre_eta hc
  have hcc : (b.types[0]!).ctors[0]! = c := iCtor_eta F
  simp only [iotaTel, rulePieces, hp, hcc, F.idx, F.recFields, F.ntypes, List.map_nil, List.append_nil,
    List.length_range, List.length_map, appN, List.foldl_nil, List.nil_append, ctorBase, List.take_zero, List.sum_nil,
    Nat.add_zero, fsI]

theorem TelRaw.entry_typed {K : Base} {O : Oracle} {tel : List VExpr} {σ σ' : VExpr.Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') :
    ∀ i (hi : i < es.length), K.env.HasType K.U K.Γ (es[i]'hi).2.1 (es[i]'hi).1 := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons ht _ _ ih =>
    intro i hi
    cases i with
    | zero => exact ht
    | succ i => exact ih i (by simpa using hi)

theorem entσ_take_succ (es : List (VExpr × VExpr × List Tok)) {i : Nat} (hi : i < es.length) (σ : VExpr.Subst) :
    entσ σ (es.take (i + 1)) = (entσ σ (es.take i)).cons (es[i]'hi).2.1 := by
  rw [List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some, entσ_append]
  rfl

end Entries

/-! ## Transport of declared-context facts to the model's base context -/

section Transport
open Lean4Lean.VEnv

theorem seMono {E E' : VEnv} (hle : E ≤ E') {U : Nat} {Γ0 : List VExpr} {σ σ' : VExpr.Subst} {Γ : List VExpr}
    (W : Ctx.SubstEq E U Γ0 σ σ' Γ) : Ctx.SubstEq E' U Γ0 σ σ' Γ := by
  induction W with
  | nil => exact .nil
  | cons _ hA hh ih => exact .cons ih (hA.mono hle) (hh.mono hle)

theorem seInstL {E : VEnv} {U U' : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U') {Γ0 : List VExpr}
    {σ σ' : VExpr.Subst} {Γ : List VExpr} (W : Ctx.SubstEq E U Γ0 σ σ' Γ) :
    Ctx.SubstEq E U' (Γ0.map (VExpr.instL ls)) (fun k => (σ k).instL ls) (fun k => (σ' k).instL ls)
      (Γ.map (VExpr.instL ls)) := by
  induction W with
  | nil => exact .nil
  | @cons σ σ' Γ A u _ hA hh ih =>
    refine .cons ih (hA.instL hls) ?_
    have := hh.instL hls
    rwa [instL_subst] at this

theorem seComp {E : VEnv} {U : Nat} (hE : E.Ordered) {Γ0 Γ1 : List VExpr} (h0 : OnCtx Γ0 (E.IsType U))
    {σ1 σ2 : VExpr.Subst} (W2 : Ctx.SubstEq E U Γ0 σ1 σ2 Γ1) {ρ1 ρ2 : VExpr.Subst} {Δ : List VExpr}
    (W1 : Ctx.SubstEq E U Γ1 ρ1 ρ2 Δ) :
    Ctx.SubstEq E U Γ0 (fun k => (ρ1 k).subst σ1) (fun k => (ρ2 k).subst σ2) Δ := by
  induction W1 with
  | nil => exact .nil
  | @cons ρ ρ' Δ A u _ hA hh ih =>
    refine .cons ih hA ?_
    have := hh.substDF hE W2.left.wf h0 W2
    rw [VExpr.subst_subst] at this
    exact this

variable {K : Base} {E : VEnv}

/-- A declared-context judgment, at the block's levels, read in the model's base context. -/
theorem substK (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr} (H : E.IsDefEq U Γ e1 e2 A)
    {σ σ' : VExpr.Subst} (W : Ctx.SubstEq K.env K.U K.Γ σ σ' (Γ.map (VExpr.instL ls))) :
    K.env.IsDefEq K.U K.Γ ((e1.instL ls).subst σ) ((e2.instL ls).subst σ') ((A.instL ls).subst σ) :=
  ((H.instL hls).mono hle).substDF hKo W.wf hΓ₀ W

/-- A declared-context substitution pair, read in the model's base context along `W`. -/
theorem seK (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {U : Nat} {Γ0 Δ : List VExpr} {ρ1 ρ2 : VExpr.Subst}
    (W1 : Ctx.SubstEq E U Γ0 ρ1 ρ2 Δ) {σ1 σ2 : VExpr.Subst}
    (W2 : Ctx.SubstEq K.env K.U K.Γ σ1 σ2 (Γ0.map (VExpr.instL ls))) :
    Ctx.SubstEq K.env K.U K.Γ (fun k => ((ρ1 k).instL ls).subst σ1) (fun k => ((ρ2 k).instL ls).subst σ2)
      (Δ.map (VExpr.instL ls)) :=
  seComp hKo hΓ₀ W2 (seMono hle (seInstL hls W1))

/-- The projection's ι instance read at a substitution `τ` of the declared fields' context into the base context. -/
theorem projIota_K (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env) {lsB : List VLevel}
    (hls : ∀ l ∈ lsB, l.WF K.U) (H : EtaEnv E b c) (h : CtxOK E b b.params.reverse b.nparams)
    {τ : VExpr.Subst}
    (Wτ : Ctx.SubstEq K.env K.U K.Γ τ τ ((b.fieldCtx c c.fields.length).map (VExpr.instL lsB))) {a : Nat}
    (ha : a < c.fields.length) :
    K.env.IsDefEq K.U K.Γ (((b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL lsB).subst τ)
      (τ (c.fields.length - 1 - a))
      ((((c.fields[a]!).ty.subst (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)).instL lsB).subst τ) := by
  have := substK hKo hΓ₀ hle hls (iotaAt_raw H h ha) Wτ
  have e : ((var (b.nparams + c.fields.length) (b.nparams + a)).instL lsB).subst τ = τ (c.fields.length - 1 - a) := by
    simp only [var, VExpr.instL, VExpr.subst]
    congr 1; omega
  rw [e] at this
  exact this

/-- The two substitutions of the declared fields' context (the projections of the constructor, and the field
variables) read at `τ`, related over the prefix of the first `a` fields. -/
theorem projPair_K (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env) {lsB : List VLevel}
    (hls : ∀ l ∈ lsB, l.WF K.U) (H : EtaEnv E b c) (h : CtxOK E b b.params.reverse b.nparams)
    {τ : VExpr.Subst}
    (Wτ : Ctx.SubstEq K.env K.U K.Γ τ τ ((b.fieldCtx c c.fields.length).map (VExpr.instL lsB))) {a : Nat}
    (ha : a ≤ c.fields.length) :
    Ctx.SubstEq K.env K.U K.Γ
      (fun k => (((b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a) k).instL lsB).subst τ)
      (fun k => (((b.psiA c b.nparams a) k).instL lsB).subst τ) ((b.fieldCtx c a).map (VExpr.instL lsB)) :=
  seK hKo hΓ₀ hle hls (sePairRaw H h a ha) Wτ

section EntriesW
open Lean4Lean.VEnv.Glued

theorem preTel_len_eta (hc : b.etaCtor? = some c) : b.preTel.length = b.nparams + 2 := by
  rw [preTel_length b 0 0, pre_eta hc]

theorem es_length_eta (F : EtaFacts b c) (hc : b.etaCtor? = some c) {K : Base} {O : Oracle} {ls : List VLevel}
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    es.length = b.nparams + 2 + c.fields.length := by
  rw [TelRaw.length_eq htel, List.length_map, iotaTel_eta F hc, List.length_append, preTel_len_eta hc]
  simp [fsI]

/-- The telescope's binder `i < nparams` is the parameter's, annotation-stripped. -/
theorem tel_param (F : EtaFacts b c) (hc : b.etaCtor? = some c) (ls : List VLevel) {i : Nat} (hi : i < b.nparams)
    (hl : i < ((iotaTel b 0 0).map (VExpr.instL ls)).length) :
    ((iotaTel b 0 0).map (VExpr.instL ls))[i] = (consumeAnn (b.params[i]!)).instL (blockLs b ls) := by
  rw [List.getElem_map]
  have : (iotaTel b 0 0)[i]'(by simpa using hl) = b.binder b.params[i]! := by
    simp only [iotaTel_eta F hc, preTel_eta hc]
    rw [List.getElem_append_left (by simp [preTel_eta hc]; omega), List.getElem_append_left (by simpa using hi)]
    simp
  rw [this]
  unfold binder
  rw [consumeAnn_instL, sh_instL_gen, ← consumeAnn_instL]
  rfl

theorem tel_field (F : EtaFacts b c) (hc : b.etaCtor? = some c) (ls : List VLevel) {a : Nat}
    (ha : a < c.fields.length)
    (hl : b.nparams + 2 + a < ((iotaTel b 0 0).map (VExpr.instL ls)).length) :
    ((iotaTel b 0 0).map (VExpr.instL ls))[b.nparams + 2 + a] =
      (b.sh (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty)).instL ls := by
  rw [List.getElem_map]
  have : (iotaTel b 0 0)[b.nparams + 2 + a]'(by simpa using hl) =
      b.sh (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty) := by
    simp only [iotaTel_eta F hc]
    rw [List.getElem_append_right (by simp [preTel_len_eta hc])]
    simp [preTel_len_eta hc, fsI]
  rw [this]

/-- The ι rule's entries (the parameters, then the fields, skipping the motive and the minor premise) are a substitution
of the declared fields' context into the base context. -/
theorem entriesW (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) {O : Oracle}
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    Ctx.SubstEq K.env K.U K.Γ (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs b ls))) := by
  have hlsB := blockLs_wf (b := b) hls
  have hlen := es_length_eta H.facts H.hc htel
  have hn : b.nparams ≤ es.length := by omega
  -- the parameters
  have WP : ∀ i ≤ b.nparams, Ctx.SubstEq K.env K.U K.Γ (entσ .id (es.take i)) (entσ .id (es.take i))
      ((b.params.take i).reverse.map (VExpr.instL (blockLs b ls))) := by
    intro i
    induction i with
    | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
    | succ i ih =>
      intro hi
      have hW := ih (by omega)
      have hil : i < b.params.length := by simp [nparams] at hi; omega
      have hies : i < es.length := by omega
      have hP := H.hP i (by omega)
      have e : (b.params.take (i + 1)).reverse = b.params[i]! :: (b.params.take i).reverse := by
        rw [List.take_succ, List.getElem?_eq_getElem hil, getElem!_pos b.params i hil]; simp
      rw [e, List.map_cons, entσ_take_succ es hies]
      obtain ⟨u, hu⟩ := hP.1
      refine .cons (u := u.inst (blockLs b ls)) hW (((hu.instL hlsB).mono hle)) ?_
      · have htyp := TelRaw.entry_typed htel i hies
        have hty := TelRaw.entry_type htel i hies (by simp [iotaTel_eta H.facts H.hc, preTel_len_eta H.hc]; omega)
        rw [tel_param H.facts H.hc ls (by omega) (by simp [iotaTel_eta H.facts H.hc, preTel_len_eta H.hc]; omega)] at hty
        rw [hty] at htyp
        obtain ⟨v, hv⟩ := hP.2
        have hconv := substK hKo hΓ₀ hle hlsB hv hW
        simp only [getElem!_pos b.params i hil] at hty htyp hconv ⊢
        exact .defeqDF hconv.symm htyp
  -- the fields
  have hdl : (es.drop (b.nparams + 2)).length = c.fields.length := by rw [List.length_drop]; omega
  have WF : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ
      (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))
      (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))
      ((b.fieldCtx c a).map (VExpr.instL (blockLs b ls))) := by
    intro a
    induction a with
    | zero =>
      intro _
      have := WP b.nparams (Nat.le_refl _)
      simpa [fieldCtx, List.take_of_length_le (show b.params.length ≤ b.nparams by simp [nparams])] using this
    | succ a ih =>
      intro ha
      have ha' : a < c.fields.length := by omega
      have hW := ih (by omega)
      have hesa : b.nparams + 2 + a < es.length := by omega
      have hdrop : a < (es.drop (b.nparams + 2)).length := by omega
      have e : es.take b.nparams ++ (es.drop (b.nparams + 2)).take (a + 1) =
          (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a) ++ [es[b.nparams + 2 + a]] := by
        rw [List.take_succ, List.getElem?_eq_getElem hdrop, Option.toList_some, List.getElem_drop]
        simp
      rw [fieldCtx_succ b c ha', List.map_cons, e, entσ_append]
      refine .cons (u := ((c.fields[a]!).sort).inst (blockLs b ls)) hW
        (((H.hFt a ha').1.instL hlsB).mono hle) ?_
      have htyp := TelRaw.entry_typed htel (b.nparams + 2 + a) hesa
      have hlt : b.nparams + 2 + a < ((iotaTel b 0 0).map (VExpr.instL ls)).length := by
        simp [iotaTel_eta H.facts H.hc, preTel_len_eta H.hc, fsI]; omega
      have hty := TelRaw.entry_type htel (b.nparams + 2 + a) hesa hlt
      rw [tel_field H.facts H.hc ls ha' hlt] at hty
      have ht3 : es.take (b.nparams + 2 + a) =
          es.take b.nparams ++ (es.drop b.nparams).take 2 ++ (es.drop (b.nparams + 2)).take a := by
        rw [Nat.add_assoc, List.take_add, List.take_add, List.drop_drop]
        simp [Nat.add_comm]
      have hsub := fsI_subst (b := b) (c := c) H.facts ls (P := es.take b.nparams) (MM := (es.drop b.nparams).take 2)
        (Fs := (es.drop (b.nparams + 2)).take a) (by simp; omega) (by simp; omega) (by simp; omega) ha'
      rw [ht3, hsub] at hty
      rw [hty] at htyp
      exact htyp
  have := WF c.fields.length (Nat.le_refl _)
  rwa [List.take_of_length_le (l := es.drop (b.nparams + 2)) (by omega)] at this

theorem ownLevels_inst (ls : List VLevel) :
    (ownLevels b.uvars).map (VLevel.inst (blockLs b ls)) = blockLs b ls := by
  have hl : (blockLs b ls).length = b.uvars := by simp [blockLs, blockLevels]
  apply List.ext_getElem (by simp [ownLevels, hl])
  intro i h1 h2
  simp only [ownLevels, List.getElem_map, List.getElem_range, VLevel.inst, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

/-- The constructor applied to the rule's parameter and field entries. -/
def mkA (b : SBlock) (c : SCtor) (ls : List VLevel) (es : List (VExpr × VExpr × List Tok)) : VExpr :=
  ((b.mkTm c b.nparams).instL (blockLs b ls)).subst (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))

theorem mkA_eq (F : EtaFacts b c) (hc : b.etaCtor? = some c) (ls : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + 2 + c.fields.length) :
    b.mkA c ls es = ((iIntro b 0 0).instL ls).subst (entσ .id es) := by
  have eL : b.mkTm c b.nparams = Lean4Lean.VEnv.Glued.appN (.const c.name (ownLevels b.uvars))
      (vars (b.nparams + c.fields.length) 0 b.nparams ++ vars (b.nparams + c.fields.length) b.nparams c.fields.length) := rfl
  have eR : iIntro b 0 0 = Lean4Lean.VEnv.Glued.appN (.const c.name b.blockLevels)
      (vars (b.nparams + 2 + c.fields.length) 0 b.nparams ++
        vars (b.nparams + 2 + c.fields.length) (b.nparams + 2) c.fields.length) := by
    rw [iIntro_eq, iCtor_eta F, pre_eta hc]
  unfold mkA
  rw [eL, eR, Lean4Lean.VEnv.Glued.instL_appN, Lean4Lean.VEnv.Glued.subst_appN, Lean4Lean.VEnv.Glued.instL_appN,
    Lean4Lean.VEnv.Glued.subst_appN]
  have hτ : (es.take b.nparams ++ es.drop (b.nparams + 2)).length = b.nparams + c.fields.length := by
    simp; omega
  have hlv : (ownLevels b.uvars).map (VLevel.inst (blockLs b ls)) = b.blockLevels.map (VLevel.inst ls) := by
    rw [ownLevels_inst]; rfl
  congr 1
  · simp only [VExpr.instL, VExpr.subst, hlv]
  · simp only [List.map_map, List.map_append, vars_instL, Function.comp_def]
    have hv1 : ∀ L (hL : L < b.nparams + c.fields.length),
        (var (b.nparams + c.fields.length) L).subst
          (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) =
        ((es.take b.nparams ++ es.drop (b.nparams + 2))[L]'(by omega)).2.1 := by
      intro L hL
      have := var_entσ (es := es.take b.nparams ++ es.drop (b.nparams + 2)) (L := L) (by omega) .id
      simpa only [hτ] using this
    have hv2 : ∀ L (hL : L < es.length), (var es.length L).subst (entσ .id es) = (es[L]'hL).2.1 := fun L hL =>
      var_entσ hL .id
    have hD : b.nparams + 2 + c.fields.length = es.length := hes.symm
    congr 1
    · apply List.ext_getElem (by simp [vars])
      intro k h1 h2
      have hk : k < b.nparams := by simpa [vars] using h1
      simp only [List.getElem_map, vars_getElem, Nat.zero_add]
      rw [hD, hv1 k (by omega), hv2 k (by omega), List.getElem_append_left (by simp; omega)]
      simp
    · apply List.ext_getElem (by simp [vars])
      intro a h1 h2
      have ha : a < c.fields.length := by simpa [vars] using h1
      simp only [List.getElem_map, vars_getElem]
      rw [hD, hv1 (b.nparams + a) (by omega), hv2 (b.nparams + 2 + a) (by omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_drop, List.length_take]
      congr 2
      have e : b.nparams + a - min b.nparams es.length = a := by omega
      simp only [e]

theorem projB_closed {E : VEnv} (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {a : Nat}
    (ha : a < c.fields.length) : (b.projB c a).ClosedN (b.nparams + 1) := by
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
  have hcl := hty.closedN H.ordered (VEnv.CtxWF.closed H.ordered hcons.2.1)
  simpa [projB, nparams] using hcl

/-- The projection read at the rule's entries and the constructor's value is the parameter-and-major form. -/
theorem projVM_tau {E : VEnv} (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) (ls : List VLevel)
    {es : List (VExpr × VExpr × List Tok)} (hes : es.length = b.nparams + 2 + c.fields.length) {a : Nat}
    (ha : a < c.fields.length) :
    ((b.projVM 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL (blockLs b ls)).subst
        (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) =
      ((b.projB c a).instL (blockLs b ls)).subst ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es)) := by
  have hN := projVM_subst_nat H H.hc hctx ha (D := b.nparams + c.fields.length) (by omega) (b.mkTm c b.nparams)
  rw [← hN, instL_subst_subst]
  refine subst_congr_closed (projB_closed H hctx ha).instL fun k hk => ?_
  have hτ : (es.take b.nparams ++ es.drop (b.nparams + 2)).length = b.nparams + c.fields.length := by
    simp; omega
  cases k with
  | zero =>
    show ((tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++ [b.mkTm c b.nparams]) 0).instL (blockLs b ls)).subst _ = _
    rw [tσ_ps]; simp only [List.length_singleton, Nat.lt_irrefl, dif_pos (Nat.zero_lt_one), List.reverse_singleton]
    rfl
  | succ j =>
    have hj : j < b.nparams := by omega
    show ((tσ .id (vars (b.nparams + c.fields.length) 0 b.nparams ++ [b.mkTm c b.nparams]) (j + 1)).instL (blockLs b ls)).subst
      (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) = (entσ .id (es.take b.nparams)) j
    rw [tσ_ps]
    simp only [List.length_singleton, Nat.not_lt_zero, dif_neg, Nat.add_sub_cancel]
    rw [if_pos (by omega)]
    simp only [var, VExpr.instL]
    have h1 := var_entσ (es := es.take b.nparams ++ es.drop (b.nparams + 2)) (L := b.nparams - 1 - j) (by omega) .id
    have h2 := var_entσ (es := es.take b.nparams) (L := b.nparams - 1 - j) (by simp; omega) .id
    simp only [var, hτ] at h1
    simp only [var, List.length_take, Nat.min_eq_left (show b.nparams ≤ es.length by omega)] at h2
    rw [dif_neg (by omega)]
    rw [show b.nparams - 1 - (b.nparams - 1 - j) = j by omega] at h2
    show (VExpr.bvar _).subst _ = _
    rw [h1]
    have h3 : entσ .id (es.take b.nparams) j = ((es.take b.nparams)[b.nparams - 1 - j]'(by simp; omega)).snd.fst := h2
    rw [h3, List.getElem_append_left (by simp; omega)]

theorem tau_len {es : List (VExpr × VExpr × List Tok)} (hes : es.length = b.nparams + 2 + c.fields.length) :
    (es.take b.nparams ++ es.drop (b.nparams + 2)).length = b.nparams + c.fields.length := by simp; omega

/-- The substitution of the declared context at the rule's entries, read at the last field. -/
theorem tau_field {es : List (VExpr × VExpr × List Tok)} (hes : es.length = b.nparams + 2 + c.fields.length) {a : Nat}
    (ha : a < c.fields.length) :
    entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)) (c.fields.length - 1 - a) =
      (es[b.nparams + 2 + a]'(by omega)).2.1 := by
  rw [entσ_apply, dif_pos (by rw [tau_len hes]; omega), List.getElem_reverse,
    List.getElem_append_right (by simp; omega)]
  simp only [List.getElem_drop, List.length_append, List.length_take, List.length_drop]
  congr 2
  simp only [Nat.min_eq_left (show b.nparams ≤ es.length by omega)]
  congr 1; omega

/-- The `psiA` substitution at the rule's entries is the entries' prefix substitution. -/
theorem psiA_tau (ls : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + 2 + c.fields.length) {a : Nat} (ha : a ≤ c.fields.length) :
    (fun k => (((b.psiA c b.nparams a) k).instL (blockLs b ls)).subst
        (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))) =
      entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a) := by
  funext k
  have e : es.take b.nparams ++ (es.drop (b.nparams + 2)).take a =
      (es.take b.nparams ++ es.drop (b.nparams + 2)).take (b.nparams + a) := by
    have hA : (es.take b.nparams).length = b.nparams := by simp; omega
    rw [List.take_append (l₁ := es.take b.nparams) (l₂ := es.drop (b.nparams + 2)) (i := b.nparams + a),
      List.take_of_length_le (l := es.take b.nparams) (by omega), hA, Nat.add_sub_cancel_left]
  rw [e, entσ_take, tau_len hes, psiA_raw a ha]
  show entσ .id _ (k + (c.fields.length - a)) = entσ .id _ (k + (b.nparams + c.fields.length - (b.nparams + a)))
  congr 1; omega

/-- The type of the rule's field entry: the declared type at the earlier entries. -/
theorem entry_field_type (F : EtaFacts b c) (hc : b.etaCtor? = some c) {K : Base} {O : Oracle} {ls : List VLevel}
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ' ρ') {a : Nat} (ha : a < c.fields.length) :
    (es[b.nparams + 2 + a]'(by rw [es_length_eta F hc htel]; omega)).1 =
      (((c.fields[a]!).ty).instL (blockLs b ls)).subst (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a)) := by
  have hes := es_length_eta F hc htel
  have hesa : b.nparams + 2 + a < es.length := by omega
  have hlt : b.nparams + 2 + a < ((iotaTel b 0 0).map (VExpr.instL ls)).length := by
    simp [iotaTel_eta F hc, preTel_len_eta hc, fsI]; omega
  have hty := TelRaw.entry_type htel (b.nparams + 2 + a) hesa hlt
  rw [tel_field F hc ls ha hlt] at hty
  have ht3 : es.take (b.nparams + 2 + a) =
      es.take b.nparams ++ (es.drop b.nparams).take 2 ++ (es.drop (b.nparams + 2)).take a := by
    rw [Nat.add_assoc, List.take_add, List.take_add, List.drop_drop]
    simp [Nat.add_comm]
  have hsub := fsI_subst (b := b) (c := c) F ls (P := es.take b.nparams) (MM := (es.drop b.nparams).take 2)
    (Fs := (es.drop (b.nparams + 2)).take a) (by simp; omega) (by simp; omega) (by simp; omega) ha
  rw [ht3, hsub] at hty
  exact hty

/-- The projection of a constructor value is the field, at the rule's entries (the model's ι for η, in `K.env`). -/
theorem iotaK (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {O : Oracle} {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ' ρ') {a : Nat}
    (ha : a < c.fields.length) :
    K.env.IsDefEq K.U K.Γ
      (((b.projB c a).instL (blockLs b ls)).subst ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es)))
      (es[b.nparams + 2 + a]'(by rw [es_length_eta H.facts H.hc htel]; omega)).2.1
      (es[b.nparams + 2 + a]'(by rw [es_length_eta H.facts H.hc htel]; omega)).1 := by
  have hes := es_length_eta H.facts H.hc htel
  have hlsB := blockLs_wf (b := b) hls
  have W := entriesW hKo hΓ₀ hle H.toEtaBase hls htel
  have h1 := projIota_K hKo hΓ₀ hle hlsB H hctx W ha
  rw [projVM_tau H hctx ls hes ha, tau_field hes ha] at h1
  have hconv := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 (projPair_K hKo hΓ₀ hle hlsB H hctx W (a := a) (by omega))
  rw [psiA_tau ls hes (by omega), ← entry_field_type H.facts H.hc htel ha] at hconv
  have eT := instL_subst_subst (blockLs b ls) (c.fields[a]!).ty
    (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)
    (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
  rw [eT] at h1
  exact .defeqDF hconv h1

end EntriesW

end Transport

end SBlock
end Soulgem.Spec
