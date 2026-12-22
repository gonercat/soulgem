module

public import Sgcheck.U.NestedRestore
public meta import Sgcheck.U.GluedProp
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level
public import Lean4Lean.Theory.VEnv
public import Soulgem.Spec.Induct
public import Soulgem.Spec.Nested

@[expose] public section

/-! # Restored ι rules of a nested block that eliminates only into `Prop`, and refl rules -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

theorem res_prop_of_shape {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) {U : Nat} {Δ : List VExpr}
    {lb res : VExpr} (hL : TelTyped E U [] Δ lb res) {m k : Nat} (hm : m < Δ.length)
    (hent : EndsProp k Δ[m]) {args : List VExpr} (hres : res = appN (.bvar (Δ.length - 1 - m)) args)
    (hlen : args.length = k) : E.HasType U Δ.reverse res (.sort .zero) := by
  have hctx := Glued.TelTyped.ctx hL trivial
  have hbody := Glued.TelTyped.body hL
  rw [List.append_nil] at hctx hbody
  obtain ⟨u, hres0⟩ := IsDefEq.isType hE hctx hbody
  obtain ⟨T, hlk, tel', hlen', rfl⟩ := lookup_rev (P := EndsProp k) (fun _ h => h.lift) Δ [] m hm hent
  rw [List.append_nil] at hlk
  have hvar := (IsDefEq.bvar hlk : E.HasType U _ _ _)
  rw [hres] at hres0 ⊢
  have hlen2 : args.length = tel'.length := by rw [hlen, hlen']
  have := hasType_appN_res hI hE hctx args tel' _ (.sort .zero) .id hlen2 hres0 (by rw [subst_id]; exact hvar)
  obtain ⟨w, hdf⟩ := this
  have wf := hdf.sort_inv_l hE
  exact .defeqDF (hI.retype hE hctx hdf (.sortDF wf wf rfl)) hres0

open Soulgem.Spec in
/-- The restored form of the translated block's ι rule `(d, q)`. -/
def restoredIota (kp : Soulgem.Spec.KProfile) (tr : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat) : VDefEq :=
  let r := b.iota kp d q
  { uvars := r.uvars, lhs := tr.restore ar b.nparams r.lhs, rhs := tr.restore ar b.nparams r.rhs,
    type := tr.restore ar b.nparams r.type }

open Soulgem.Spec in
theorem restoredIota_eq {kp : Soulgem.Spec.KProfile} (tr : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat} (hd : d < b.ntypes) :
    restoredIota kp tr ar b d q =
      { uvars := b.recUvars kp,
        lhs := lamTelE (tr.rtelP ar b.nparams (iotaTel kp b d q))
          (tr.restoreBody ar b.nparams (iotaLb kp b d q) (iotaTel kp b d q).length),
        rhs := lamTelE (tr.rtelP ar b.nparams (iotaTel kp b d q))
          (tr.restoreBody ar b.nparams (iotaRhs kp b d q) (iotaTel kp b d q).length),
        type := Soulgem.forallTel (tr.rtelP ar b.nparams (iotaTel kp b d q))
          (tr.restoreBody ar b.nparams (iotaRes kp b d q) (iotaTel kp b d q).length) } := by
  have hlen : b.nparams ≤ (iotaTel kp b d q).length := by
    rw [iotaTel_length]; have := nparams_le_pre b; omega
  have hne : iotaTel kp b d q ≠ [] := by
    intro h
    have := iotaTel_length (kp := kp) b d q
    rw [h] at this
    simp only [SBlock.pre, SBlock.ntypes] at this hd
    simp at this; omega
  have h1 : ∀ x, tr.restore ar b.nparams (lamTelE (iotaTel kp b d q) x) =
      lamTelE (tr.rtelP ar b.nparams (iotaTel kp b d q)) (tr.restoreBody ar b.nparams x (iotaTel kp b d q).length) :=
    fun x => by
      simp only [← spec_lamTel_eq]; exact Translated.restore_lamTel _ _ _ _ _ hlen hne
  have h2 : tr.restore ar b.nparams (Soulgem.forallTel (iotaTel kp b d q) (iotaRes kp b d q)) =
      Soulgem.forallTel (tr.rtelP ar b.nparams (iotaTel kp b d q))
        (tr.restoreBody ar b.nparams (iotaRes kp b d q) (iotaTel kp b d q).length) := by
    simp only [← spec_forallTel_eq]; exact Translated.restore_forallTel _ _ _ _ _ hlen hne
  have := iota_eq (kp := kp) b d q
  unfold restoredIota
  rw [this]
  simp only [h1, h2]

open Soulgem.Spec in
theorem endsProp_restore (tr : Translated) (ar : List (Name × Name)) (n : Nat) {k : Nat} {T : VExpr} (d : Nat)
    (h : EndsProp k T) : EndsProp k (tr.restoreBody ar n T d) := by
  obtain ⟨tel, rfl, rfl⟩ := h
  refine ⟨tr.rtel ar n tel d, ?_, ?_⟩
  · exact Translated.rtel_length tr ar n tel d
  · rw [← spec_forallTel_eq, Translated.rb_forallTel, Soulgem.restoreBody_sort, spec_forallTel_eq]

section Sound
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

open Soulgem.Spec in
theorem restoredIota_prop_sound {kp : Soulgem.Spec.KProfile} (tr : Translated) (ar : List (Name × Name)) {b : SBlock} {d q : Nat}
    (hd : d < b.ntypes) (hl : b.largeK kp = false)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length) {E : VEnv} (hE : E.Ordered)
    (hI : E.InjChain) (hv : Valid K (rowO K P) E) (hwf : (restoredIota kp tr ar b d q).WF E) :
    DefeqSound K (rowO K P) (restoredIota kp tr ar b d q) := by
  have heq := restoredIota_eq (kp := kp) tr ar b (q := q) hd
  have hn := nparams_le_pre b
  have hlen := iotaTel_length (kp := kp) b d q
  rw [heq] at hwf ⊢
  have hL := telTyped_of_hasType hI hE (U := b.recUvars kp) (Γ := []) trivial hwf.1
  obtain ⟨hlt, hent⟩ := iotaTel_motive b q hd
  have hm : b.nparams + d < (tr.rtelP ar b.nparams (iotaTel kp b d q)).length := by
    rw [Translated.rtelP_length _ _ _ _ (by omega)]; exact hlt
  have hprop := res_prop_of_shape hE hI hL hm (k := (b.types[d]!).indices.length + 1)
    (by rw [Translated.rtelP_getElem _ _ _ _ (by omega) (by omega) hm, hent]
        exact endsProp_restore tr ar _ _ (motiveTy_ends hl d))
    (args := ((iIdx kp b d q) ++ [iIntro kp b d q]).map
      (tr.restoreBody ar b.nparams · (iotaTel kp b d q).length))
    (by
      have e : iotaRes kp b d q = appN (.bvar ((iotaTel kp b d q).length - 1 - (b.nparams + d)))
          (iIdx kp b d q ++ [iIntro kp b d q]) := by
        rw [appN_snoc, iotaTel_length]; rfl
      rw [e, ← spec_appN_eq, Translated.rb_appN_bvar,
        Translated.rtelP_length _ _ _ _ (by omega), spec_appN_eq])
    (by simp [iIdx_length, hidx])
  intro E' hE' hv' hle' hwf' ls hls hlen σ₁ σ₂ ρ τ
  exact propRule_sound (K := K) (O := rowO K P) henv hΓ₀ ⟨rfl, rfl, rfl⟩ hE hv hwf hprop hE' hv' hle' hwf' hls hlen
    σ₁ σ₂ ρ τ

end Sound

section Refl
variable {K : Base} {P : RowKind}

theorem refl_const_sound {df : VDefEq} (hl : df.lhs = df.rhs) :
    DefeqSound K (rowO K P) df := by
  intro E hE hv hle hwf ls hls hlen σ₁ σ₂ ρ τ
  have hcl := (IsDefEq.closedN hE hwf.1 trivial).instL (ls := ls)
  rw [← hl]
  unfold Obs
  constructor <;> intro h
  · exact Down.mono (fun τ' h' => Raw_closed0 hcl h') h
  · exact Down.mono (fun τ' h' => Raw_closed0 hcl h') h

end Refl

open Soulgem.Spec Soulgem.Nested in
/-- The translation `nestedRecs` restores with: the keys shifted into the recursor's level parameters. -/
def nestedTr (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) : Translated :=
  { tr with aux := tr.aux.map fun (a : Aux) => { a with key := b.sh kp a.key } }

open Soulgem.Spec Soulgem.Nested in
theorem mem_nestedRecs_iota {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) {df : VDefEq}
    (h : df ∈ (nestedRecs kp tr b nuser).flatMap (·.iota)) :
    ∃ d q, d < b.ntypes ∧ q < (b.types[d]!).ctors.length ∧
      df = restoredIota kp (nestedTr kp tr b) (auxRecTable b nuser) b d q := by
  obtain ⟨r, hr, hdf⟩ := List.mem_flatMap.1 h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hdf
  exact ⟨d, q, List.mem_range.1 hd, List.mem_range.1 hq, rfl⟩

#print axioms res_prop_of_shape
#print axioms restoredIota_eq

end Glued
end VEnv
end Lean4Lean
