module

public import Sgcheck.U.NestedIota
public import Sgcheck.U.GluedRec
public meta import Sgcheck.U.NestedAlg
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude

@[expose] public section

/-! # User members of a nested block: the presentation of their restored ι rules -/

namespace Soulgem.Nested
open Lean4Lean Soulgem Soulgem.Spec

/-- Restoration leaves the constant `c` and its applications alone. -/
def Clean (T : Translated) (ar : List (Name × Name)) (c : Name) : Prop :=
  ar.find? (·.1 == c) = none ∧ T.aux.find? (·.name == c) = none ∧ T.auxOfCtor? c = none

theorem tailNode_clean {T : Translated} {ar : List (Name × Name)} {c : Name} (h : Clean T ar c) (n d : Nat)
    (args : List VExpr) : tailNode T n d c args = none := by
  unfold tailNode
  rw [h.2.1]
  simp [h.2.2]

theorem rb_appN_const {T : Translated} {ar : List (Name × Name)} {c : Name} (h : Clean T ar c) (n : Nat)
    (ls : List VLevel) (args : List VExpr) (d : Nat) :
    T.restoreBody ar n (appN (.const c ls) args) d = appN (.const c ls) (args.map (T.restoreBody ar n · d)) := by
  have e : ∀ as a, appN (VExpr.const c ls) (as ++ [a]) = .app (appN (.const c ls) as) a := fun as a => by
    simp [appN, List.foldl_append]
  suffices H : ∀ r : List VExpr, T.restoreBody ar n (appN (.const c ls) r.reverse) d =
      appN (.const c ls) (r.reverse.map (T.restoreBody ar n · d)) by
    simpa using H args.reverse
  intro r
  induction r with
  | nil =>
    have hn : T.restoreNode ar n d (.const c ls) = none := by
      rw [restoreNode_const, h.1]; exact tailNode_clean h n d []
    simp only [List.reverse_nil, appN, List.foldl, List.map]
    exact Soulgem.restoreBody_const T ar n d hn
  | cons a r ih =>
    rw [List.reverse_cons, e]
    have hn : T.restoreNode ar n d (VExpr.app (appN (.const c ls) r.reverse) a) = none := by
      rw [restoreNode_app]
      have : headArgs (VExpr.app (appN (.const c ls) r.reverse) a) = (.const c ls, r.reverse ++ [a]) := by
        have := Soulgem.headArgs_appN (.const c ls) (r.reverse ++ [a])
        rw [e] at this
        simpa [headArgs] using this
      rw [this]; exact tailNode_clean h n d _
    rw [Soulgem.restoreBody_app T ar n d hn, ih, List.map_append, List.map_singleton, e]

end Soulgem.Nested

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The presentation of the restored ι rule `(d, q)` of a nested block: the translated rule's binders restored. -/
def userRuleP (kp : Soulgem.Spec.KProfile) (T : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat) : RuleP :=
  let n := b.nparams
  let R := T.rtelP ar n (iotaTel kp b d q)
  let Rr := T.rtelP ar n (recTel kp b d)
  let nf := (iCtor b d q).fields.length
  let ni := (b.types[d]!).indices.length
  { recC := b.recName d, uvars := b.recUvars kp, pre := b.pre, nf := nf, nidx := ni,
    preTel := R.take b.pre, fs := R.drop b.pre,
    recIdx := (Rr.drop b.pre).take ni, recMaj := Rr.getD (b.pre + ni) default,
    mot := n + d, idx := (iIdx kp b d q).map (T.restoreBody ar n · (b.pre + nf)),
    introPar := Spec.vars (b.pre + nf) 0 n,
    ctorI := (b.types[d]!).name, ctorC := (iCtor b d q).name, ctorLs := b.blockLevels kp,
    rhs := T.restoreBody ar n (iotaRhs kp b d q) (b.pre + nf) }

theorem userRuleP_tel {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat) :
    (userRuleP kp T ar b d q).tel = T.rtelP ar b.nparams (iotaTel kp b d q) := by
  simp [userRuleP, RuleP.tel]

theorem userRuleP_intro {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat) :
    (userRuleP kp T ar b d q).intro = iIntro kp b d q := by
  rw [iIntro_eq]; rfl

theorem rb_vars (T : Translated) (ar : List (Name × Name)) (n m L k d : Nat) :
    (Spec.vars m L k).map (T.restoreBody ar n · d) = Spec.vars m L k := by
  simp only [Spec.vars, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Spec.var, Soulgem.restoreBody_bvar]

theorem rb_intro {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat}
    (hc : Clean T ar (iCtor b d q).name) :
    T.restoreBody ar b.nparams (iIntro kp b d q) (b.pre + (iCtor b d q).fields.length) = iIntro kp b d q := by
  rw [iIntro_eq, ← spec_appN_eq, rb_appN_const hc]
  simp only [List.map_append, rb_vars]

theorem restoredIota_user {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat}
    (hd : d < b.ntypes) (hrec : Clean T ar (b.recName d)) (hc : Clean T ar (iCtor b d q).name) :
    restoredIota kp T ar b d q = (userRuleP kp T ar b d q).df := by
  rw [restoredIota_eq T ar b hd]
  have hL := iotaTel_length (kp := kp) b d q
  have hlb : T.restoreBody ar b.nparams (iotaLb kp b d q) (iotaTel kp b d q).length = (userRuleP kp T ar b d q).lb := by
    have e : iotaLb kp b d q = appN (.const (b.recName d) (b.recLevels kp))
        (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.pre ++ iIdx kp b d q ++ [iIntro kp b d q]) := by
      rw [appN_snoc]; rfl
    rw [e, ← spec_appN_eq, rb_appN_const hrec]
    show _ = appN (.const (b.recName d) (VLevel.params (b.recUvars kp))) _
    simp only [RuleP.args, userRuleP, spec_appN_eq]
    congr 1
    simp only [List.map_append, List.map_singleton, hL, rb_vars, rb_intro T ar b hc]
    exact congrArg (fun x => _ ++ [x]) (userRuleP_intro T ar b d q).symm
  have hres : T.restoreBody ar b.nparams (iotaRes kp b d q) (iotaTel kp b d q).length = (userRuleP kp T ar b d q).res := by
    have e : iotaRes kp b d q = appN (.bvar (b.pre + (iCtor b d q).fields.length - 1 - (b.nparams + d)))
        (iIdx kp b d q ++ [iIntro kp b d q]) := by
      rw [appN_snoc]; rfl
    rw [e, ← spec_appN_eq, Translated.rb_appN_bvar, hL, List.map_append, List.map_singleton, rb_intro T ar b hc]
    rw [spec_appN_eq, appN_snoc, ← userRuleP_intro T ar b d q]
    rfl
  unfold RuleP.df
  rw [userRuleP_tel, hlb, hres, hL]
  rfl

end Lean4Lean.VEnv.Glued

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- A constructor with its type, field types and indices restored (`tr.restore [] np`, as `nCtorConsts` declares). -/
def restoreCtorU (tr : Translated) (n : Nat) (srt : Name → Nat → VLevel) (c : SCtor) : SCtor :=
  { c with type := tr.restore [] n c.type,
           fields := c.fields.mapIdx fun a f => { f with ty := tr.restoreBody [] n f.ty (n + a), sort := srt c.name a },
           idx := c.idx.map (tr.restoreBody [] n · (n + c.fields.length)) }

/-- The user's view of a nested block: its user members with restored constructors. -/
def userView (tr : Translated) (b : SBlock) (nuser : Nat) (srt : Name → Nat → VLevel) : SBlock :=
  { b with types := (b.types.take nuser).map fun t => { t with ctors := t.ctors.map (restoreCtorU tr b.nparams srt) } }

section View
variable {tr : Translated} {b : SBlock} {nuser d q : Nat} {srt : Name → Nat → VLevel}

theorem userView_type (hd : d < nuser) (hdb : d < b.ntypes) :
    (userView tr b nuser srt).types[d]! = { b.types[d]! with
      ctors := (b.types[d]!).ctors.map (restoreCtorU tr b.nparams srt) } := by
  have h1 : d < (b.types.take nuser).length := by simp [SBlock.ntypes] at hdb ⊢; omega
  simp only [userView]
  rw [getElem!_pos _ d (by simpa using h1), getElem!_pos b.types d hdb]
  simp only [List.getElem_map, List.getElem_take]
  rfl

theorem userView_iCtor (hd : d < nuser) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length) :
    iCtor (userView tr b nuser srt) d q = restoreCtorU tr b.nparams srt (iCtor b d q) := by
  unfold iCtor
  rw [userView_type hd hdb]
  simp only []
  rw [getElem!_pos _ q (by simpa using hq), getElem!_pos _ q hq]
  simp

theorem userView_fields_length (hd : d < nuser) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length) :
    (iCtor (userView tr b nuser srt) d q).fields.length = (iCtor b d q).fields.length := by
  rw [userView_iCtor hd hdb hq]; simp [restoreCtorU]

theorem userView_field_ty (hd : d < nuser) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length) {a : Nat}
    (ha : a < (iCtor b d q).fields.length) :
    (((iCtor (userView tr b nuser srt) d q).fields[a]!)).ty =
      tr.restoreBody [] b.nparams ((iCtor b d q).fields[a]!).ty (b.nparams + a) := by
  rw [userView_iCtor hd hdb hq]
  simp only [restoreCtorU]
  rw [getElem!_pos _ a (by simpa using ha), getElem!_pos _ a ha]
  simp

end View

end Lean4Lean.VEnv.Glued

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

section Shape
variable {tr : Translated} {ar : List (Name × Name)} {b : SBlock} {nuser d q : Nat} {srt : Name → Nat → VLevel}

theorem userView_sh {kp : Soulgem.Spec.KProfile} (hlg : (userView tr b nuser srt).largeK kp = b.largeK kp) (e : VExpr) :
    (userView tr b nuser srt).sh kp e = b.sh kp e := by
  unfold SBlock.sh SBlock.blockLevels
  rw [hlg]
  rfl

theorem userRuleP_shape {kp : Soulgem.Spec.KProfile} (hd : d < nuser) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length)
    (hkc : ∀ a ∈ tr.aux, a.key.ClosedN b.nparams)
    (hfld : ∀ a < (iCtor b d q).fields.length,
      tr.restoreBody ar b.nparams ((iCtor b d q).fields[a]!).ty (b.nparams + a) =
        tr.restoreBody [] b.nparams ((iCtor b d q).fields[a]!).ty (b.nparams + a))
    (hlg : (userView tr b nuser srt).largeK kp = b.largeK kp) :
    IotaShape kp (userView tr b nuser srt) d q (userRuleP kp (nestedTr kp tr b) ar b d q).pre
      (userRuleP kp (nestedTr kp tr b) ar b d q).tel := by
  have hS := iotaShape_iotaTel (kp := kp) b d q
  have hnp := nparams_le_pre b
  have hlen := iotaTel_length (kp := kp) b d q
  have hfl := userView_fields_length (tr := tr) (srt := srt) hd hdb hq
  have hR : (T : Translated) → (T.rtelP ar b.nparams (iotaTel kp b d q)).length = b.pre + (iCtor b d q).fields.length :=
    fun T => by rw [Translated.rtelP_length _ _ _ _ (by omega), hlen]
  refine ⟨hnp, ?_, fun k hk => ?_, fun a ha => ?_⟩
  · rw [userRuleP_tel, hR, hfl]; rfl
  · have hk : k < b.nparams := hk
    rw [userRuleP_tel, userView_sh hlg]
    show (Translated.rtelP (nestedTr kp tr b) ar b.nparams (iotaTel kp b d q))[k]? = _
    rw [Translated.rtelP, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]
    exact hS.param k hk
  · have ha : a < (iCtor b d q).fields.length := by rw [← hfl]; exact ha
    have hpre : (userRuleP kp (nestedTr kp tr b) ar b d q).pre = b.pre := rfl
    have hfa := userView_field_ty (tr := tr) (nuser := nuser) (srt := srt) hd hdb hq ha
    rw [hpre, userRuleP_tel, userView_sh hlg, hfa]
    have hlt : b.pre + a < (Translated.rtelP (nestedTr kp tr b) ar b.nparams (iotaTel kp b d q)).length := by
      rw [Translated.rtelP_length _ _ _ _ (by omega), hlen]; omega
    rw [List.getElem?_eq_getElem hlt, Translated.rtelP_getElem _ _ _ _ (by omega) (by rw [hlen]; omega) hlt]
    have hS' := hS.field a ha
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hS'
    have hS'' := Option.some.inj hS'
    rw [hS'']
    show some _ = some _
    congr 1
    have hrs : (nestedTr kp tr b) = shiftTr tr (b.blockLevels kp) := rfl
    rw [hrs]
    show (shiftTr tr (b.blockLevels kp)).restoreBody ar b.nparams (VExpr.instL (b.blockLevels kp) _) _ = VExpr.instL (b.blockLevels kp) _
    rw [Soulgem.Nested.restoreBody_instL]
    congr 1
    rw [← hfld a ha]
    show tr.restoreBody ar b.nparams (place (b.nparams + a) (b.σ1 b.pre) (b.pre + a) _) (b.pre + a) =
      place (b.nparams + a) (b.σ1 b.pre) (b.pre + a) _
    unfold Spec.place
    have hg : ∀ i < b.nparams, (fun i => b.pre + a - 1 - b.σ1 b.pre (b.nparams + a - 1 - i)) (b.nparams + a - b.nparams + i)
        = b.pre + a - b.nparams + i := by
      intro i hi
      simp only [SBlock.σ1]
      rw [ite_eq_left (by omega)]; omega
    have := restore_remap (tr := tr) (ar := ar) hkc (F := b.nparams + a) (F' := b.pre + a) (by omega) (by omega)
      (fun i => b.pre + a - 1 - b.σ1 b.pre (b.nparams + a - 1 - i)) hg
      ((iCtor b d q).fields[a]!).ty 0
    simpa using this

end Shape
end Lean4Lean.VEnv.Glued

#print axioms Lean4Lean.VEnv.Glued.restoredIota_user
