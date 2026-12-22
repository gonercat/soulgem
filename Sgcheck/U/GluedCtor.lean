module

public import Sgcheck.U.GluedIntro
public import Soulgem.Model.BlockSetting
public import Soulgem.Model.BlockScope
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # A constructor's telescope inside its ι rule -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec

/-! ## Placing and universe instantiation -/

theorem remap_instL (g : Nat → Nat) (ls : List VLevel) :
    ∀ (e : VExpr) (k : Nat), (Spec.remap g e k).instL ls = Spec.remap g (e.instL ls) k
  | .bvar i, k => by simp only [Spec.remap, VExpr.instL]; split <;> rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp only [Spec.remap, VExpr.instL, remap_instL g ls f k, remap_instL g ls a k]
  | .lam A B, k => by simp only [Spec.remap, VExpr.instL, remap_instL g ls A k, remap_instL g ls B (k + 1)]
  | .forallE A B, k => by
    simp only [Spec.remap, VExpr.instL, remap_instL g ls A k, remap_instL g ls B (k + 1)]

theorem place_instL (d0 : Nat) (m : Nat → Nat) (d : Nat) (ls : List VLevel) (e : VExpr) :
    (Spec.place d0 m d e).instL ls = Spec.place d0 m d (e.instL ls) :=
  remap_instL _ ls e 0

theorem remap_eq_subst (g : Nat → Nat) (e : VExpr) : Spec.remap g e 0 = e.subst fun i => .bvar (g i) := by
  have := remap_subst g e 0 .id
  simp only [subst_id, Nat.not_lt_zero, ite_false, Nat.sub_zero, Nat.add_zero] at this
  exact this

theorem place_self {k : Nat} {m : Nat → Nat} {e : VExpr} (he : e.ClosedN k) (hm : ∀ L < k, m L = L) :
    Spec.place k m k e = e := by
  rw [Spec.place, remap_eq_subst]
  conv => rhs; rw [← subst_id (e := e)]
  refine subst_congr_closed he fun i hi => ?_
  show VExpr.bvar _ = VExpr.bvar i
  rw [hm _ (by omega)]; congr 1; omega

/-! ## The ι telescope's parameter and field binders -/

/-- The block's universe levels inside the recursor, at the recursor's instance `ls`. -/
def blockLs (kp : Soulgem.Spec.KProfile) (b : SBlock) (ls : List VLevel) : List VLevel := (b.blockLevels kp).map (VLevel.inst ls)

theorem sh_instL {kp : Soulgem.Spec.KProfile} (b : SBlock) (ls : List VLevel) (e : VExpr) : (b.sh kp e).instL ls = e.instL (blockLs kp b ls) :=
  VExpr.instL_instL

theorem preTel_length {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) : (b.preTel kp).length = b.pre := by
  have h := iotaTel_length (kp := kp) b d q
  rw [iotaTel, List.length_append, iFs_length] at h
  omega

theorem nparams_le_pre (b : SBlock) : b.nparams ≤ b.pre := by
  simp only [SBlock.pre]; omega

theorem iotaTel_param {kp : Soulgem.Spec.KProfile} {b : SBlock} {d q : Nat} (ls : List VLevel) {k : Nat} (hk : k < b.nparams) :
    ((iotaTel kp b d q).map (VExpr.instL ls))[k]! = consumeAnn ((b.params[k]!).instL (blockLs kp b ls)) := by
  have h1 : (iotaTel kp b d q)[k]? = some (b.binder kp b.params[k]!) := by
    simp only [iotaTel, SBlock.preTel, List.append_assoc]
    rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, List.getElem?_range hk]
    rfl
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h1]
  show (consumeAnn (b.sh kp _)).instL ls = _
  rw [← consumeAnn_instL, sh_instL]

theorem iotaTel_field {kp : Soulgem.Spec.KProfile} {b : SBlock} {d q : Nat} (ls : List VLevel) {a : Nat}
    (ha : a < (iCtor b d q).fields.length) :
    ((iotaTel kp b d q).map (VExpr.instL ls))[b.pre + a]! = Spec.place (b.nparams + a) (b.σ1 b.pre) (b.pre + a)
      (((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls)) := by
  have h1 : (iotaTel kp b d q)[b.pre + a]? =
      some (b.sh kp (Spec.place (b.nparams + a) (b.σ1 b.pre) (b.pre + a) ((iCtor b d q).fields[a]!).ty)) := by
    rw [iotaTel, List.getElem?_append_right (by rw [preTel_length b d q]; omega), preTel_length b d q,
      Nat.add_sub_cancel_left]
    simp only [SBlock.rulePieces, iCtor]
    rw [List.getElem?_map, List.getElem?_range (by simpa [iCtor] using ha)]
    rfl
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h1]
  show (b.sh kp _).instL ls = _
  rw [sh_instL, place_instL]

/-! ## Selecting the parameter and field entries -/

/-- The parameters (annotation-free) and fields of constructor `q` of member `d`, at the block levels. -/
def midSrc (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) (ls : List VLevel) : List VExpr :=
  (List.range b.nparams).map (fun k => consumeAnn ((b.params[k]!).instL (blockLs kp b ls))) ++
    (List.range (iCtor b d q).fields.length).map fun a => ((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls)

theorem midSrc_length {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) (ls : List VLevel) :
    (midSrc kp b d q ls).length = b.nparams + (iCtor b d q).fields.length := by simp [midSrc]

theorem σ1_lt {b : SBlock} {k : Nat} (hk : k < b.nparams) : b.σ1 b.pre k = k := by
  simp [SBlock.σ1, hk]

theorem σ1_ge {b : SBlock} {a : Nat} : b.σ1 b.pre (b.nparams + a) = b.pre + a := by
  simp only [SBlock.σ1]; split <;> omega

structure IotaShape (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) (pre : Nat) (tel : List VExpr) : Prop where
  np : b.nparams ≤ pre
  len : tel.length = pre + (iCtor b d q).fields.length
  param : ∀ k < b.nparams, tel[k]? = some (consumeAnn (b.sh kp b.params[k]!))
  field : ∀ a < (iCtor b d q).fields.length,
    tel[pre + a]? = some (b.sh kp (Spec.place (b.nparams + a) (b.σ1 pre) (pre + a) ((iCtor b d q).fields[a]!).ty))

theorem iotaShape_iotaTel {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) : IotaShape kp b d q b.pre (iotaTel kp b d q) where
  np := nparams_le_pre b
  len := iotaTel_length b d q
  param k hk := by
    simp only [iotaTel, SBlock.preTel, List.append_assoc]
    rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, List.getElem?_range hk]
    rfl
  field a ha := by
    rw [iotaTel, List.getElem?_append_right (by rw [preTel_length b d q]; omega), preTel_length b d q,
      Nat.add_sub_cancel_left]
    simp only [SBlock.rulePieces, iCtor]
    rw [List.getElem?_map, List.getElem?_range (by simpa [iCtor] using ha)]
    rfl

namespace IotaShape
variable {b : SBlock} {d q pre : Nat} {tel : List VExpr}

theorem param_get {kp : Soulgem.Spec.KProfile} (h : IotaShape kp b d q pre tel) (ls : List VLevel) {k : Nat} (hk : k < b.nparams) :
    (tel.map (VExpr.instL ls))[k]! = consumeAnn ((b.params[k]!).instL (blockLs kp b ls)) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h.param k hk]
  show (consumeAnn (b.sh kp _)).instL ls = _
  rw [← consumeAnn_instL, sh_instL]

theorem field_get {kp : Soulgem.Spec.KProfile} (h : IotaShape kp b d q pre tel) (ls : List VLevel) {a : Nat}
    (ha : a < (iCtor b d q).fields.length) :
    (tel.map (VExpr.instL ls))[pre + a]! = Spec.place (b.nparams + a) (b.σ1 pre) (pre + a)
      (((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls)) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, h.field a ha]
  show (b.sh kp _).instL ls = _
  rw [sh_instL, place_instL]

end IotaShape

section Chain
variable {K : Base} {O : Oracle} {b : SBlock} {d q pre : Nat} {tel : List VExpr}

theorem telAt_midSrcG {kp : Soulgem.Spec.KProfile} (hS : IotaShape kp b d q pre tel) {ls : List VLevel} {es : List (VExpr × VExpr × List Tok)}
    {σ' : Subst} {ρ' : SEnv} (htel : TelRaw K O (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hPc : ∀ k < b.nparams, (b.params[k]!).ClosedN k)
    (hFc : ∀ a < (iCtor b d q).fields.length, ((iCtor b d q).fields[a]!).ty.ClosedN (b.nparams + a)) :
    TelAt K O (midSrc kp b d q ls) .id ρnil (es.take b.nparams ++ es.drop pre) := by
  have hT := telAt_of_telRaw htel
  have hesl : es.length = pre + (iCtor b d q).fields.length := by
    rw [hT.1, List.length_map, hS.len]
  have hnp := hS.np
  have hsel := hT.select (tel' := midSrc kp b d q ls) (b.σ1 pre)
    (fun k hk => by
      rw [midSrc_length] at hk
      rw [List.length_map, hS.len]
      simp only [SBlock.σ1]; split <;> omega)
    (fun L k hL hk => by
      rw [midSrc_length] at hk
      simp only [SBlock.σ1]; split <;> split <;> omega)
    (fun k hk => by
      rw [midSrc_length] at hk
      by_cases hkn : k < b.nparams
      · have hget : (midSrc kp b d q ls)[k]'(by rw [midSrc_length]; omega) =
            consumeAnn ((b.params[k]!).instL (blockLs kp b ls)) := by
          simp only [midSrc]
          rw [List.getElem_append_left (by simpa using hkn), List.getElem_map, List.getElem_range]
        have hc : (consumeAnn ((b.params[k]!).instL (blockLs kp b ls))).ClosedN k :=
          Soulgem.closedN_consumeAnn _ (hPc k hkn).instL
        have hσ : b.σ1 pre k = k := by simp [SBlock.σ1, hkn]
        rw [hget, hσ, hS.param_get ls hkn]
        exact ⟨hc, (place_self hc fun L hL => by simp [SBlock.σ1]; omega).symm⟩
      · obtain ⟨a, rfl⟩ : ∃ a, k = b.nparams + a := ⟨k - b.nparams, by omega⟩
        have ha : a < (iCtor b d q).fields.length := by omega
        have hget : (midSrc kp b d q ls)[b.nparams + a]'(by rw [midSrc_length]; omega) =
            ((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls) := by
          simp only [midSrc]
          rw [List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
          simp
        have hσ : b.σ1 pre (b.nparams + a) = pre + a := by simp only [SBlock.σ1]; split <;> omega
        rw [hget, hσ, hS.field_get ls ha]
        exact ⟨(hFc a ha).instL, rfl⟩)
  have heq : ((List.range (midSrc kp b d q ls).length).map fun k => es[b.σ1 pre k]!) =
      es.take b.nparams ++ es.drop pre := by
    rw [midSrc_length]
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < b.nparams
    · have hσ : b.σ1 pre i = i := by simp [SBlock.σ1, hi]
      rw [hσ, List.getElem_append_left (by simp; omega), List.getElem_take,
        getElem!_pos es _ (by omega)]
    · obtain ⟨a, rfl⟩ : ∃ a, i = b.nparams + a := ⟨i - b.nparams, by omega⟩
      have hσ : b.σ1 pre (b.nparams + a) = pre + a := by simp only [SBlock.σ1]; split <;> omega
      rw [hσ, List.getElem_append_right (by simp; omega), List.getElem_drop,
        getElem!_pos es _ (by simp at h1; omega)]
      congr 1; simp; omega
  rwa [heq] at hsel

end Chain

variable {K : Base} {O : Oracle}

theorem telAt_midSrc {kp : Soulgem.Spec.KProfile} {b : SBlock} {d q : Nat} {ls : List VLevel} {es : List (VExpr × VExpr × List Tok)}
    {σ' : Subst} {ρ' : SEnv} (htel : TelRaw K O ((iotaTel kp b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hPc : ∀ k < b.nparams, (b.params[k]!).ClosedN k)
    (hFc : ∀ a < (iCtor b d q).fields.length, ((iCtor b d q).fields[a]!).ty.ClosedN (b.nparams + a)) :
    TelAt K O (midSrc kp b d q ls) .id ρnil (es.take b.nparams ++ es.drop b.pre) :=
  telAt_midSrcG (iotaShape_iotaTel b d q) htel hPc hFc

/-! ## Telescope conversions from pointwise ones -/

theorem telConvT_of_get {E : VEnv} {U : Nat} : ∀ {Γ0 tel tel' : List VExpr}, tel.length = tel'.length →
    (∀ k (h : k < tel.length) (h' : k < tel'.length),
      ∃ u, E.IsDefEq U ((tel'.take k).reverse ++ Γ0) (tel[k]'h) (tel'[k]'h') (.sort u)) →
    TelConvT E U Γ0 tel tel'
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, hl, _ => absurd hl (by simp)
  | _, _ :: _, [], hl, _ => absurd hl (by simp)
  | Γ0, A :: tel, A' :: tel', hl, H => by
    obtain ⟨u, h0⟩ := H 0 (by simp) (by simp)
    refine .cons (u := u) (by simpa using h0) (telConvT_of_get (by simpa using hl) fun k h h' => ?_)
    obtain ⟨v, hk⟩ := H (k + 1) (by simpa using h) (by simpa using h')
    exact ⟨v, by simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hk⟩

theorem telConvS_of_get {E : VEnv} {U : Nat} : ∀ {Γ0 tel tel' : List VExpr}, tel.length = tel'.length →
    (∀ k (h : k < tel.length) (h' : k < tel'.length),
      ∃ u, E.IsDefEq U ((tel.take k).reverse ++ Γ0) (tel[k]'h) (tel'[k]'h') (.sort u)) →
    TelConvS E U Γ0 tel tel'
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, hl, _ => absurd hl (by simp)
  | _, _ :: _, [], hl, _ => absurd hl (by simp)
  | Γ0, A :: tel, A' :: tel', hl, H => by
    obtain ⟨u, h0⟩ := H 0 (by simp) (by simp)
    refine .cons (u := u) (by simpa using h0) (telConvS_of_get (by simpa using hl) fun k h h' => ?_)
    obtain ⟨v, hk⟩ := H (k + 1) (by simpa using h) (by simpa using h')
    exact ⟨v, by simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hk⟩

/-! ## The block's facts at its constructor -/

/-- The block's parameters, then constructor `q`'s fields, at the block levels. -/
def midTgt (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) (ls : List VLevel) : List VExpr :=
  (b.params ++ (iCtor b d q).fields.map (·.ty)).map (VExpr.instL (blockLs kp b ls))

/-- Constructor `q`'s own parameter binders, then its fields, at the block levels. -/
def ctorTel (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) (ls : List VLevel) : List VExpr :=
  ((iCtor b d q).paramTys b.nparams ++ (iCtor b d q).fields.map (·.ty)).map (VExpr.instL (blockLs kp b ls))

/-- What the block's well-formedness says at constructor `q` of member `d`, in a larger ordered `E`. -/
structure CtorFacts (E : VEnv) (b : SBlock) (d q : Nat) : Prop where
  hd : d < b.ntypes
  hq : q < (b.types[d]!).ctors.length
  params : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
    AnnOK E b.uvars (b.params.take i).reverse b.params[i]!
  plen : ((iCtor b d q).paramTys b.nparams).length = b.nparams
  shape : (iCtor b d q).type = Spec.forallTel ((iCtor b d q).paramTys b.nparams)
    (Spec.forallTel ((iCtor b d q).fields.map (·.ty)) (b.indApp d (b.nparams + (iCtor b d q).fields.length)
      (iCtor b d q).idx))
  typed : E.IsType b.uvars [] (iCtor b d q).type
  cparams : ∀ i < b.nparams, DefEqTy E b.uvars (b.params.take i).reverse
    ((iCtor b d q).paramTys b.nparams)[i]! b.params[i]!
  idx_typed : ∀ l < (iCtor b d q).idx.length, E.HasType b.uvars
    (b.params ++ (iCtor b d q).fields.map (·.ty)).reverse (iCtor b d q).idx[l]!
    (b.idxType d (iCtor b d q).fields.length (iCtor b d q).idx l)
  fields : ∀ a < (iCtor b d q).fields.length,
    E.HasType b.uvars (b.fieldCtx (iCtor b d q) a) ((iCtor b d q).fields[a]!).ty
      (.sort ((iCtor b d q).fields[a]!).sort) ∧
    AnnOK E b.uvars (b.fieldCtx (iCtor b d q) a) ((iCtor b d q).fields[a]!).ty
  types : DefEqTy E b.uvars [] (b.types[d]!).type (Spec.forallTel (b.params ++ (b.types[d]!).indices)
    (.sort b.level))
  indices : ∀ a < (b.types[d]!).indices.length,
    E.IsType b.uvars ((b.params ++ (b.types[d]!).indices.take a).reverse) (b.types[d]!).indices[a]!

theorem iCtor_mem {b : SBlock} {d q : Nat} (hq : q < (b.types[d]!).ctors.length) :
    iCtor b d q ∈ (b.types[d]!).ctors := by
  unfold iCtor
  rw [getElem!_pos (b.types[d]!).ctors q hq]; exact List.getElem_mem hq

theorem ctorFacts {b : SBlock} {d q : Nat} {env₀ envT E : VEnv} (hwf : b.WF env₀)
    (hwt : b.withTypes env₀ = some envT) (hle : envT ≤ E) (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) : CtorFacts E b d q := by
  have h0T : env₀ ≤ envT := by
    rw [BlockModel.withTypes_eq] at hwt; exact (addFold_spec hwt).2.2.1
  have h0E := h0T.trans hle
  obtain ⟨env₁, hw1, hok⟩ := hwf.ctors
  rw [hwt] at hw1; cases hw1
  have hok := hok d hd _ (iCtor_mem hq)
  have hy := hwf.syn.ctors d hd _ (iCtor_mem hq)
  obtain ⟨⟨Ps, body⟩, hs, hb⟩ := Option.map_eq_some_iff.mp hy.shape
  simp only at hb; subst hb
  obtain ⟨hPl, hty⟩ := stripPi_eq hs
  have hP : (iCtor b d q).paramTys b.nparams = Ps := by simp [SCtor.paramTys, hs]
  have htm : b.types[d]! ∈ b.types := by
    rw [getElem!_pos b.types d hd]; exact List.getElem_mem hd
  obtain ⟨hidx, hT⟩ := hwf.types _ htm
  obtain ⟨h1, h2, h3, h5⟩ := hok
  refine ⟨hd, hq, fun i hi => ?_, by rw [hP]; exact hPl, by rw [hP]; exact hty, ?_, fun i hi => ?_,
    fun l hl => (h3 l hl).mono hle, fun a ha => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨⟨u, h1⟩, ⟨v, h2⟩⟩ := hwf.params i hi
    exact ⟨⟨u, h1.mono h0E⟩, ⟨v, h2.mono h0E⟩⟩
  · obtain ⟨u, h⟩ := h1; exact ⟨u, h.mono hle⟩
  · obtain ⟨u, h⟩ := h2 i hi; exact ⟨u, h.mono hle⟩
  · obtain ⟨g1, ⟨u, g2⟩, _⟩ := h5 a ha
    exact ⟨g1.mono hle, ⟨u, g2.mono hle⟩⟩
  · obtain ⟨u, h⟩ := hT; exact ⟨u, h.mono h0E⟩
  · obtain ⟨⟨u, h⟩, _⟩ := hidx a ha
    exact ⟨u, by simpa [List.reverse_append] using h.mono h0E⟩

section Mid
variable {E : VEnv} {b : SBlock} {d q : Nat}

theorem CtorFacts.midOK (hF : CtorFacts E b d q) :
    ∀ i (hi : i < (b.params ++ (iCtor b d q).fields.map (·.ty)).length),
    E.IsType b.uvars (((b.params ++ (iCtor b d q).fields.map (·.ty)).take i).reverse ++ [])
      (b.params ++ (iCtor b d q).fields.map (·.ty))[i] := by
  intro i hi
  rw [List.append_nil]
  by_cases hin : i < b.params.length
  · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hin, ← getElem!_pos b.params i hin]
    exact (hF.params i hin).1
  · obtain ⟨a, rfl⟩ : ∃ a, i = b.params.length + a := ⟨i - b.params.length, by omega⟩
    have ha : a < (iCtor b d q).fields.length := by simp at hi; omega
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.getElem_append_right (by omega), List.getElem_map]
    simp only [Nat.add_sub_cancel_left]
    have := (hF.fields a ha).1
    rw [getElem!_pos _ a ha] at this
    exact ⟨_, by simpa [SBlock.fieldCtx, List.map_take] using this⟩

theorem CtorFacts.closed (hE : E.Ordered) (hF : CtorFacts E b d q) {i : Nat}
    (hi : i < (b.params ++ (iCtor b d q).fields.map (·.ty)).length) :
    ((b.params ++ (iCtor b d q).fields.map (·.ty))[i]).ClosedN i := by
  have := BlockModel.tel_entry_closed hE.closed (Γ0 := []) trivial hF.midOK hi
  simpa using this

theorem CtorFacts.pclosed (hE : E.Ordered) (hF : CtorFacts E b d q) {k : Nat} (hk : k < b.nparams) :
    (b.params[k]!).ClosedN k := by
  have := hF.closed hE (i := k) (by simp [SBlock.nparams] at hk ⊢; omega)
  rwa [List.getElem_append_left hk, ← getElem!_pos b.params k hk] at this

theorem CtorFacts.fclosed (hE : E.Ordered) (hF : CtorFacts E b d q) {a : Nat}
    (ha : a < (iCtor b d q).fields.length) : ((iCtor b d q).fields[a]!).ty.ClosedN (b.nparams + a) := by
  have hlen : b.nparams + a < (b.params ++ (iCtor b d q).fields.map (·.ty)).length := by
    simp [SBlock.nparams]; omega
  have := hF.closed hE hlen
  have e : (b.params ++ (iCtor b d q).fields.map (·.ty))[b.nparams + a]'hlen = ((iCtor b d q).fields[a]!).ty := by
    simp only [SBlock.nparams]
    rw [List.getElem_append_right (by omega), List.getElem_map, getElem!_pos (iCtor b d q).fields a ha]
    simp
  rwa [e] at this

theorem midTgt_take_params {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {k : Nat} (hk : k ≤ b.nparams) :
    ((midTgt kp b d q ls).take k).reverse ++ [] = ((b.params.take k).reverse).map (VExpr.instL (blockLs kp b ls)) := by
  rw [midTgt, List.append_nil, ← List.map_take, List.take_append_of_le_length (by simpa [SBlock.nparams] using hk),
    List.map_reverse]

theorem midTgt_take_fields {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {a : Nat} (_ha : a ≤ (iCtor b d q).fields.length) :
    ((midTgt kp b d q ls).take (b.nparams + a)).reverse ++ [] =
      (b.fieldCtx (iCtor b d q) a).map (VExpr.instL (blockLs kp b ls)) := by
  rw [midTgt, List.append_nil, ← List.map_take, SBlock.fieldCtx, List.map_reverse, List.take_append,
    List.take_of_length_le (by simp [SBlock.nparams]), show b.nparams + a - b.params.length = a by
      simp [SBlock.nparams], List.map_take]

theorem midTgt_param {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {k : Nat} (hk : k < b.nparams) (h : k < (midTgt kp b d q ls).length) :
    (midTgt kp b d q ls)[k] = (b.params[k]!).instL (blockLs kp b ls) := by
  simp only [midTgt, List.getElem_map]
  rw [List.getElem_append_left (by simpa [SBlock.nparams] using hk), getElem!_pos b.params k hk]

theorem midTgt_field {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {a : Nat} (ha : a < (iCtor b d q).fields.length)
    (h : b.nparams + a < (midTgt kp b d q ls).length) :
    (midTgt kp b d q ls)[b.nparams + a] = ((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls) := by
  simp only [midTgt, List.getElem_map]
  rw [List.getElem_append_right (by simp [SBlock.nparams]), List.getElem_map, getElem!_pos _ a ha]
  simp [SBlock.nparams]

theorem midTgt_length {kp : Soulgem.Spec.KProfile} (ls : List VLevel) :
    (midTgt kp b d q ls).length = b.nparams + (iCtor b d q).fields.length := by simp [midTgt, SBlock.nparams]

theorem midSrc_param {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {k : Nat} (hk : k < b.nparams) (h : k < (midSrc kp b d q ls).length) :
    (midSrc kp b d q ls)[k] = consumeAnn ((b.params[k]!).instL (blockLs kp b ls)) := by
  simp only [midSrc]
  rw [List.getElem_append_left (by simpa using hk), List.getElem_map, List.getElem_range]

theorem midSrc_field {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {a : Nat} (_ha : a < (iCtor b d q).fields.length)
    (h : b.nparams + a < (midSrc kp b d q ls).length) :
    (midSrc kp b d q ls)[b.nparams + a] = ((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls) := by
  simp only [midSrc]
  rw [List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
  simp

theorem blockLs_wf {kp : Soulgem.Spec.KProfile} {ls : List VLevel} {U : Nat} (hls : ∀ l ∈ ls, l.WF U) : ∀ l ∈ blockLs kp b ls, l.WF U := by
  intro l hl
  obtain ⟨l0, -, rfl⟩ := List.mem_map.1 hl
  exact VLevel.WF.inst hls

theorem CtorFacts.convMid {kp : Soulgem.Spec.KProfile} (hF : CtorFacts E b d q) {ls : List VLevel} {U : Nat} (hls : ∀ l ∈ ls, l.WF U) :
    TelConvT E U [] (midSrc kp b d q ls) (midTgt kp b d q ls) := by
  refine telConvT_of_get (by rw [midSrc_length, midTgt_length]) fun k h h' => ?_
  have h0 := h
  rw [midSrc_length] at h0
  by_cases hk : k < b.nparams
  · rw [midSrc_param hk h, midTgt_param hk h', midTgt_take_params (by omega)]
    obtain ⟨u, hu⟩ := (hF.params k hk).2
    have := hu.symm.instL (blockLs_wf (kp := kp) (b := b) hls)
    rw [consumeAnn_instL]
    exact ⟨_, this⟩
  · obtain ⟨a, rfl⟩ : ∃ a, k = b.nparams + a := ⟨k - b.nparams, by omega⟩
    have ha : a < (iCtor b d q).fields.length := by omega
    rw [midSrc_field ha h, midTgt_field ha h', midTgt_take_fields (by omega)]
    exact ⟨_, (hF.fields a ha).1.instL (blockLs_wf (b := b) hls)⟩

theorem ctorTel_length {kp : Soulgem.Spec.KProfile} (ls : List VLevel) (hF : CtorFacts E b d q) :
    (ctorTel kp b d q ls).length = b.nparams + (iCtor b d q).fields.length := by
  simp [ctorTel, hF.plen]

theorem CtorFacts.convCtor {kp : Soulgem.Spec.KProfile} (hF : CtorFacts E b d q) {ls : List VLevel} {U : Nat} (hls : ∀ l ∈ ls, l.WF U) :
    TelConvS E U [] (midTgt kp b d q ls) (ctorTel kp b d q ls) := by
  refine telConvS_of_get (by rw [midTgt_length, ctorTel_length ls hF]) fun k h h' => ?_
  have h0 := h
  rw [midTgt_length] at h0
  by_cases hk : k < b.nparams
  · rw [midTgt_param hk h, midTgt_take_params (by omega)]
    have hc : (ctorTel kp b d q ls)[k] = (((iCtor b d q).paramTys b.nparams)[k]!).instL (blockLs kp b ls) := by
      simp only [ctorTel, List.getElem_map]
      rw [List.getElem_append_left (by rw [hF.plen]; exact hk), getElem!_pos _ k (by rw [hF.plen]; exact hk)]
    rw [hc]
    obtain ⟨u, hu⟩ := hF.cparams k hk
    exact ⟨_, hu.symm.instL (blockLs_wf (b := b) hls)⟩
  · obtain ⟨a, rfl⟩ : ∃ a, k = b.nparams + a := ⟨k - b.nparams, by omega⟩
    have ha : a < (iCtor b d q).fields.length := by omega
    have hc : (ctorTel kp b d q ls)[b.nparams + a] = ((iCtor b d q).fields[a]!).ty.instL (blockLs kp b ls) := by
      simp only [ctorTel, List.getElem_map]
      rw [List.getElem_append_right (by rw [hF.plen]; omega), List.getElem_map, getElem!_pos _ a ha]
      simp [hF.plen]
    rw [midTgt_field ha h, hc, midTgt_take_fields (by omega)]
    exact ⟨_, (hF.fields a ha).1.instL (blockLs_wf (b := b) hls)⟩

end Mid

section Tels
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem telRaw_ctorG {kp : Soulgem.Spec.KProfile} {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {b : SBlock} {d q pre : Nat}
    {tel : List VExpr} (hS : IotaShape kp b d q pre tel)
    (hF : CtorFacts E b d q) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K O (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    ∃ (esM esC : List (VExpr × VExpr × List Tok)) (σM : Subst) (ρM : SEnv),
      TelRaw K O (midTgt kp b d q ls) .id ρnil esM σM ρM ∧ TelRaw K O (ctorTel kp b d q ls) .id ρnil esC σM ρM ∧
      esM.map (·.2) = (es.take b.nparams ++ es.drop pre).map (·.2) ∧ esC.map (·.2) = esM.map (·.2) := by
  have hS' := telRaw_of_telAt (telAt_midSrcG hS htel (fun k hk => hF.pclosed hE hk) fun a ha => hF.fclosed hE ha)
  obtain ⟨esM, hM, hM2⟩ := TelRaw.convT henv hΓ₀ hE hv hS' (hF.convMid hls) trivial (fits_nil _ _ _)
  obtain ⟨esC, hC, hC2⟩ := TelRaw.convS henv hΓ₀ hE hv hM (hF.convCtor hls) trivial (fits_nil _ _ _)
  exact ⟨esM, esC, _, _, hM, hC, hM2, hC2⟩

theorem telRaw_ctor {kp : Soulgem.Spec.KProfile} {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {b : SBlock} {d q : Nat}
    (hF : CtorFacts E b d q) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel kp b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    ∃ (esM esC : List (VExpr × VExpr × List Tok)) (σM : Subst) (ρM : SEnv),
      TelRaw K O (midTgt kp b d q ls) .id ρnil esM σM ρM ∧ TelRaw K O (ctorTel kp b d q ls) .id ρnil esC σM ρM ∧
      esM.map (·.2) = (es.take b.nparams ++ es.drop b.pre).map (·.2) ∧ esC.map (·.2) = esM.map (·.2) :=
  telRaw_ctorG henv hΓ₀ hE hv (iotaShape_iotaTel b d q) hF hls htel

end Tels

end Glued
end VEnv
end Lean4Lean
