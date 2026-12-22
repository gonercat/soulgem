module

public import Sgcheck.U.NestedUser
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude

@[expose] public section

/-! # Auxiliary members of a nested block: the presentation of their restored ι rules -/

namespace Soulgem.Nested
open Lean4Lean Soulgem Soulgem.Spec

theorem rb_appN_rec {T : Translated} {ar : List (Name × Name)} {c r : Name} {p : Name × Name}
    (hp : ar.find? (·.1 == c) = some p) (hpr : p.2 = r) (h2 : T.aux.find? (·.name == c) = none)
    (h3 : T.auxOfCtor? c = none) (n : Nat) (ls : List VLevel) (args : List VExpr) (d : Nat) :
    T.restoreBody ar n (appN (.const c ls) args) d = appN (.const r ls) (args.map (T.restoreBody ar n · d)) := by
  have e : ∀ as a, appN (VExpr.const c ls) (as ++ [a]) = .app (appN (.const c ls) as) a := fun as a => by
    simp [appN, List.foldl_append]
  suffices H : ∀ rr : List VExpr, T.restoreBody ar n (appN (.const c ls) rr.reverse) d =
      appN (.const r ls) (rr.reverse.map (T.restoreBody ar n · d)) by
    simpa using H args.reverse
  intro rr
  induction rr with
  | nil =>
    simp only [List.reverse_nil, appN, List.foldl, List.map]
    exact Soulgem.restoreBody_some T ar n d (Soulgem.restoreNode_rec T ar n d hp hpr)
  | cons a rr ih =>
    rw [List.reverse_cons, e]
    have hn : T.restoreNode ar n d (VExpr.app (appN (.const c ls) rr.reverse) a) = none := by
      rw [restoreNode_app]
      have : headArgs (VExpr.app (appN (.const c ls) rr.reverse) a) = (.const c ls, rr.reverse ++ [a]) := by
        have := Soulgem.headArgs_appN (.const c ls) (rr.reverse ++ [a])
        rw [e] at this
        simpa [headArgs] using this
      rw [this]; show tailNode T n d c _ = none
      unfold tailNode; rw [h2]; simp [h3]
    rw [Soulgem.restoreBody_app T ar n d hn, ih, List.map_append, List.map_singleton]
    simp [appN, List.foldl_append]

end Soulgem.Nested

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

def auxRuleP (kp : Soulgem.Spec.KProfile) (T : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat) (r : Name) (a : Aux)
    (Ic : Name) (Ils : List VLevel) (Ds : List VExpr) : RuleP :=
  let u := userRuleP kp T ar b d q
  { u with
    recC := r
    introPar := Ds
    ctorI := Ic
    ctorC := (iCtor b d q).name.replacePrefix a.name Ic
    ctorLs := Ils }

theorem appN_ne_const : ∀ (xs : List VExpr) (f x : VExpr) (c : Name) (ls : List VLevel),
    appN f (x :: xs) ≠ .const c ls
  | [], f, x, c, ls => by simp [appN]
  | y :: xs, f, x, c, ls => by
    have := appN_ne_const xs (f.app x) y c ls
    simpa [appN] using this

theorem rb_intro_aux {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat} {r : Name} {a : Aux}
    {Ic : Name} {Ils : List VLevel} {Ds : List VExpr}
    (h1 : ar.find? (·.1 == (iCtor b d q).name) = none) (h2 : T.aux.find? (·.name == (iCtor b d q).name) = none)
    (h3 : T.auxOfCtor? (iCtor b d q).name = some a)
    (hk : headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) a.key) = (.const Ic Ils, Ds)) :
    T.restoreBody ar b.nparams (iIntro kp b d q) (b.pre + (iCtor b d q).fields.length) =
      (auxRuleP kp T ar b d q r a Ic Ils Ds).intro := by
  have hnr : NotRec ar (iIntro kp b d q) := by
    intro c ls h
    rw [iIntro_eq] at h
    generalize (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.nparams ++
        Spec.vars (b.pre + (iCtor b d q).fields.length) b.pre (iCtor b d q).fields.length) = xs at h
    cases xs with
    | nil => simp [appN] at h; obtain ⟨rfl, -⟩ := h; exact h1
    | cons x xs => exact absurd h (appN_ne_const xs _ x c ls)
  have hh : headArgs (iIntro kp b d q) = (.const (iCtor b d q).name (b.blockLevels kp),
      Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.nparams ++
        Spec.vars (b.pre + (iCtor b d q).fields.length) b.pre (iCtor b d q).fields.length) := by
    rw [iIntro_eq]; exact Soulgem.headArgs_appN_of_not_app (fun _ _ h => VExpr.noConfusion h) _
  rw [Soulgem.restoreBody_some T ar b.nparams _ (Soulgem.restoreNode_ctor T ar b.nparams _ hnr hh h2 h3 hk)]
  have hdrop : (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.nparams ++
      Spec.vars (b.pre + (iCtor b d q).fields.length) b.pre (iCtor b d q).fields.length).drop b.nparams =
      Spec.vars (b.pre + (iCtor b d q).fields.length) b.pre (iCtor b d q).fields.length := by
    exact List.drop_left' (by simp [Spec.vars])
  rw [hdrop]
  rfl

theorem restoredIota_aux {kp : Soulgem.Spec.KProfile} (T : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat}
    (hd : d < b.ntypes) {r : Name} {p0 : Name × Name} {a : Aux} {Ic : Name} {Ils : List VLevel} {Ds : List VExpr}
    (hrec : ar.find? (·.1 == b.recName d) = some p0) (hpr : p0.2 = r)
    (hr2 : T.aux.find? (·.name == b.recName d) = none) (hr3 : T.auxOfCtor? (b.recName d) = none)
    (h1 : ar.find? (·.1 == (iCtor b d q).name) = none) (h2 : T.aux.find? (·.name == (iCtor b d q).name) = none)
    (h3 : T.auxOfCtor? (iCtor b d q).name = some a)
    (hk : headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) a.key) = (.const Ic Ils, Ds)) :
    restoredIota kp T ar b d q = (auxRuleP kp T ar b d q r a Ic Ils Ds).df := by
  rw [restoredIota_eq T ar b hd]
  have hL := iotaTel_length (kp := kp) b d q
  have hI := rb_intro_aux (kp := kp) T ar b h1 h2 h3 hk (r := r)
  have hlb : T.restoreBody ar b.nparams (iotaLb kp b d q) (iotaTel kp b d q).length =
      (auxRuleP kp T ar b d q r a Ic Ils Ds).lb := by
    have e : iotaLb kp b d q = appN (.const (b.recName d) (b.recLevels kp))
        (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.pre ++ iIdx kp b d q ++ [iIntro kp b d q]) := by
      rw [appN_snoc]; rfl
    rw [e, ← spec_appN_eq, rb_appN_rec hrec hpr hr2 hr3]
    show _ = appN (.const r (VLevel.params (b.recUvars kp))) _
    simp only [RuleP.args, auxRuleP, userRuleP, spec_appN_eq]
    congr 1
    simp only [List.map_append, List.map_singleton, hL, rb_vars]
    rw [hI]; rfl
  have hres : T.restoreBody ar b.nparams (iotaRes kp b d q) (iotaTel kp b d q).length =
      (auxRuleP kp T ar b d q r a Ic Ils Ds).res := by
    have e : iotaRes kp b d q = appN (.bvar (b.pre + (iCtor b d q).fields.length - 1 - (b.nparams + d)))
        (iIdx kp b d q ++ [iIntro kp b d q]) := by
      rw [appN_snoc]; rfl
    rw [e, ← spec_appN_eq, Translated.rb_appN_bvar, hL, List.map_append, List.map_singleton, hI]
    rw [spec_appN_eq, appN_snoc]
    rfl
  unfold RuleP.df
  have ht : (auxRuleP kp T ar b d q r a Ic Ils Ds).tel = T.rtelP ar b.nparams (iotaTel kp b d q) :=
    userRuleP_tel T ar b d q
  rw [ht, hlb, hres, hL]
  rfl

end Lean4Lean.VEnv.Glued

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The auxiliary entry of member `d` (member `nuser + i` is the `i`th auxiliary type). -/
def auxOf (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d : Nat) : Aux := (nestedTr kp tr b).aux[d - nuser]!

/-- The key's head constant, levels and arguments placed at the depth of rule `(d, q)`. -/
def auxHead (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d q : Nat) : Name × List VLevel × List VExpr :=
  match headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf kp tr b nuser d).key) with
  | (.const I ls, Ds) => (I, ls, Ds)
  | _ => (default, [], [])

/-- The presentation of the restored ι rule `(d, q)` of auxiliary member `d`. -/
def auxRuleC (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d q : Nat) : RuleP :=
  let h := auxHead kp tr b nuser d q
  auxRuleP kp (nestedTr kp tr b) (auxRecTable b nuser) b d q (auxRecTable b nuser)[d - nuser]!.2 (auxOf kp tr b nuser d)
    h.1 h.2.1 h.2.2

structure AuxClean (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser d q : Nat) : Prop where
  recFind : (auxRecTable b nuser).find? (·.1 == b.recName d) = some (b.recName d, (auxRecTable b nuser)[d - nuser]!.2)
  recAux : (nestedTr kp tr b).aux.find? (·.name == b.recName d) = none
  recCtor : (nestedTr kp tr b).auxOfCtor? (b.recName d) = none
  ctor1 : (auxRecTable b nuser).find? (·.1 == (iCtor b d q).name) = none
  ctor2 : (nestedTr kp tr b).aux.find? (·.name == (iCtor b d q).name) = none
  ctor3 : (nestedTr kp tr b).auxOfCtor? (iCtor b d q).name = some (auxOf kp tr b nuser d)
  keyHead : ∃ Ic Ils Ds, headArgs (place b.nparams id (b.pre + (iCtor b d q).fields.length) (auxOf kp tr b nuser d).key) =
    (.const Ic Ils, Ds)

theorem restoredIota_auxC {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser d q : Nat} (hd : d < b.ntypes)
    (h : AuxClean kp tr b nuser d q) :
    restoredIota kp (nestedTr kp tr b) (auxRecTable b nuser) b d q = (auxRuleC kp tr b nuser d q).df := by
  obtain ⟨Ic, Ils, Ds, hk⟩ := h.keyHead
  have e : auxHead kp tr b nuser d q = (Ic, Ils, Ds) := by simp [auxHead, hk]
  unfold auxRuleC
  rw [e]
  exact restoredIota_aux _ _ b hd h.recFind rfl h.recAux h.recCtor h.ctor1 h.ctor2 h.ctor3 hk

end Lean4Lean.VEnv.Glued
#print axioms Lean4Lean.VEnv.Glued.restoredIota_auxC
