import Examples.Checker.CheckWF
import Soulgem.Spec.Env

/-! # A verified checker for `NestedWF` (`nestedWFB_sound`) -/

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec

instance (b : SBlock) (U n : Nat) (ts : List UType) : Decidable (b.Certifies U n ts) := by
  unfold SBlock.Certifies; infer_instance

def equivB (a b : VLevel) : Bool := leN a b && leN b a

theorem equivB_sound {a b : VLevel} (h : equivB a b = true) : a ≈ b := by
  simp only [equivB, Bool.and_eq_true] at h
  exact funext fun ls => Nat.le_antisymm (leN_sound h.1 ls) (leN_sound h.2 ls)

def all₂ (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all₂ p as bs
  | _, _ => false

theorem all₂_sound {p : α → β → Bool} {P : α → β → Prop} (hp : ∀ a b, p a b = true → P a b) :
    ∀ {as : List α} {bs : List β}, all₂ p as bs = true → List.Forall₂ P as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [all₂, Bool.and_eq_true] at h
    exact .cons (hp a b h.1) (all₂_sound hp h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [all₂] at h

def eqLB : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => equivB u v
  | .const c us, .const d vs => c == d && all₂ equivB us vs
  | .app f a, .app g b => eqLB f g && eqLB a b
  | .lam A b, .lam B c => eqLB A B && eqLB b c
  | .forallE A b, .forallE B c => eqLB A B && eqLB b c
  | _, _ => false

theorem eqLB_sound : ∀ {a b : VExpr}, eqLB a b = true → a.EqL b
  | .bvar i, .bvar j, h => by simpa [eqLB, VExpr.EqL] using h
  | .sort u, .sort v, h => equivB_sound h
  | .const c us, .const d vs, h => by
    simp only [eqLB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, all₂_sound (fun _ _ => equivB_sound) h.2⟩
  | .app f a, .app g b, h | .lam f a, .lam g b, h | .forallE f a, .forallE g b, h => by
    simp only [eqLB, Bool.and_eq_true] at h
    exact ⟨eqLB_sound h.1, eqLB_sound h.2⟩
  | .bvar _, .sort _, h | .bvar _, .const .., h | .bvar _, .app .., h | .bvar _, .lam .., h
  | .bvar _, .forallE .., h | .sort _, .bvar _, h | .sort _, .const .., h | .sort _, .app .., h
  | .sort _, .lam .., h | .sort _, .forallE .., h | .const .., .bvar _, h | .const .., .sort _, h
  | .const .., .app .., h | .const .., .lam .., h | .const .., .forallE .., h
  | .app .., .bvar _, h | .app .., .sort _, h | .app .., .const .., h | .app .., .lam .., h
  | .app .., .forallE .., h | .lam .., .bvar _, h | .lam .., .sort _, h | .lam .., .const .., h
  | .lam .., .app .., h | .lam .., .forallE .., h | .forallE .., .bvar _, h
  | .forallE .., .sort _, h | .forallE .., .const .., h | .forallE .., .app .., h
  | .forallE .., .lam .., h => by simp [eqLB] at h

def eqLTelB (lv : List VLevel) (Ds : List VExpr) : Nat → List VExpr → List VExpr → Bool
  | _, [], [] => true
  | k, a :: as, b :: bs => eqLB a (atKey lv Ds k b) && eqLTelB lv Ds (k + 1) as bs
  | _, _, _ => false

theorem eqLTelB_sound {lv : List VLevel} {Ds : List VExpr} :
    ∀ {k : Nat} {as bs : List VExpr}, eqLTelB lv Ds k as bs = true → EqLTel lv Ds k as bs
  | _, [], [], _ => trivial
  | k, a :: as, b :: bs, h => by
    simp only [eqLTelB, Bool.and_eq_true] at h
    exact ⟨eqLB_sound h.1, eqLTelB_sound h.2⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [eqLTelB] at h

variable (tr : Translated) (b : SBlock) (nuser : Nat)

/-- `a` and `b` differ in shape, or two corresponding levels differ at the assignment `ls`: a refutation of `EqL`. -/
def keyDiffB (ls : List Nat) : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i != j
  | .sort u, .sort v => u.eval ls != v.eval ls
  | .const c us, .const d vs => c != d || levelsDiffB us vs
  | .app f a, .app g b | .lam f a, .lam g b | .forallE f a, .forallE g b =>
    keyDiffB ls f g || keyDiffB ls a b
  | _, _ => true
where
  levelsDiffB : List VLevel → List VLevel → Bool
    | [], [] => false
    | u :: us, v :: vs => u.eval ls != v.eval ls || levelsDiffB us vs
    | _, _ => true

theorem levelsDiffB_sound {ls : List Nat} : ∀ {us vs : List VLevel},
    keyDiffB.levelsDiffB ls us vs = true → ¬ List.Forall₂ (· ≈ ·) us vs
  | [], [], h, _ => by simp [keyDiffB.levelsDiffB] at h
  | u :: us, v :: vs, h, .cons huv hr => by
    simp only [keyDiffB.levelsDiffB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h (congrFun huv ls)
    · exact levelsDiffB_sound h hr
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem keyDiffB_sound {ls : List Nat} : ∀ {a b : VExpr}, keyDiffB ls a b = true → ¬ a.EqL b
  | .bvar i, .bvar j, h, he => by simp [keyDiffB, VExpr.EqL] at h he; exact h he
  | .sort u, .sort v, h, he => by
    simp only [keyDiffB, bne_iff_ne, ne_eq] at h; exact h (congrFun he ls)
  | .const c us, .const d vs, h, he => by
    simp only [keyDiffB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h he.1
    · exact levelsDiffB_sound h he.2
  | .app f a, .app g b, h, he | .lam f a, .lam g b, h, he | .forallE f a, .forallE g b, h, he => by
    simp only [keyDiffB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact keyDiffB_sound h he.1
    · exact keyDiffB_sound h he.2
  | .bvar _, .sort _, _, he | .bvar _, .const .., _, he | .bvar _, .app .., _, he
  | .bvar _, .lam .., _, he | .bvar _, .forallE .., _, he | .sort _, .bvar _, _, he
  | .sort _, .const .., _, he | .sort _, .app .., _, he | .sort _, .lam .., _, he
  | .sort _, .forallE .., _, he | .const .., .bvar _, _, he | .const .., .sort _, _, he
  | .const .., .app .., _, he | .const .., .lam .., _, he | .const .., .forallE .., _, he
  | .app .., .bvar _, _, he | .app .., .sort _, _, he | .app .., .const .., _, he
  | .app .., .lam .., _, he | .app .., .forallE .., _, he | .lam .., .bvar _, _, he
  | .lam .., .sort _, _, he | .lam .., .const .., _, he | .lam .., .app .., _, he
  | .lam .., .forallE .., _, he | .forallE .., .bvar _, _, he | .forallE .., .sort _, _, he
  | .forallE .., .const .., _, he | .forallE .., .app .., _, he | .forallE .., .lam .., _, he =>
    he.elim

def levelSizeK : VLevel → Nat
  | .zero | .param _ => 1
  | .succ l => levelSizeK l + 1
  | .max a b | .imax a b => levelSizeK a + levelSizeK b + 1

/-- The size of every level in a key, summed: above every constant and offset the key's levels contain. -/
def keyLevelSize : VExpr → Nat
  | .sort u => levelSizeK u
  | .const _ us => us.foldl (fun s u => s + levelSizeK u) 0
  | .app f a | .lam f a | .forallE f a => keyLevelSize f + keyLevelSize a
  | _ => 0

/-- Assignments of `n` universe parameters that tell apart any two keys whose levels are not equivalent, for `N`
above every constant and offset in both: for each set of parameters at 0, the others at 1, and each other one at `N`
with the rest at 1 (Spec_K's `refuteAssignments`, where the argument is written). Any list is sound for `keyRefB`. -/
def refuteAssignments (n N : Nat) : List (List Nat) :=
  (List.range (2 ^ n)).flatMap fun z =>
    let base := (List.range n).map fun p => if z.testBit p then 0 else 1
    base :: ((List.range n).filter (fun i => !z.testBit i)).map fun i => base.set i N

def keyRelB (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, r.slotKey σ with
  | some a, some key => eqLB a.key (atKey F.lv F.Ds 0 key)
  | _, _ => false

theorem keyRelB_sound {F : Fam} {r : RBlock} {g σ : Nat} (h : keyRelB tr F r g σ = true) :
    KeyRel tr F.lv F.Ds r g σ := by
  unfold keyRelB at h
  split at h
  · rename_i a key ha hk; exact ⟨a, key, ha, hk, eqLB_sound h⟩
  · cases h

/-- Auxiliary type `g` is not key-related to slot `σ`: no such auxiliary type or key, or the keys differ at an
assignment of `b`'s parameters. -/
def keyRefB (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, r.slotKey σ with
  | some a, some key =>
    (refuteAssignments b.uvars (keyLevelSize a.key + keyLevelSize (atKey F.lv F.Ds 0 key) + 2)).any fun ls =>
      keyDiffB ls a.key (atKey F.lv F.Ds 0 key)
  | _, _ => true

theorem keyRefB_sound {F : Fam} {r : RBlock} {g σ : Nat} (h : keyRefB tr b F r g σ = true) :
    ¬ KeyRel tr F.lv F.Ds r g σ := by
  rintro ⟨a, key, ha, hk, he⟩
  unfold keyRefB at h
  rw [ha, hk] at h
  obtain ⟨ls, -, hd⟩ := List.any_eq_true.mp h
  exact keyDiffB_sound hd he

def fieldCorrB (F : Fam) (earlier : Nat → Bool) (r : RBlock) (k : Nat) (fb fJ : SField) : Bool :=
  match fJ.cert, fb.cert with
  | .recursive xs m idx, .recursive xs' s idx' =>
    (decide (nuser ≤ s) && keyRelB tr F r (s - nuser) m) &&
    eqLTelB F.lv F.Ds k xs' xs &&
    all₂ (fun e e' => eqLB e (atKey F.lv F.Ds (k + xs.length) e')) idx' idx
  | .recursive .., .plain _ => false
  | .plain _, _ =>
    (eqLB (tr.restoreBody [] b.nparams fb.ty (b.nparams + k)) (atKey F.lv F.Ds k fJ.ty) &&
      !mentions r.b.names fJ.ty &&
      (List.range tr.aux.length).all fun g => match tr.aux[g]? with
      | some a => !mentions [a.name] fb.ty || earlier g
      | none => true) ||
    (eqLB (tr.restoreBody [] b.nparams fb.ty (b.nparams + k))
        (atKey F.lv F.Ds k (r.tr.restoreBody [] r.b.nparams fJ.ty (r.b.nparams + k))) &&
      RestoreSafe r.tr r.b r.nuser &&
      uniformOcc ((r.b.types.take r.nuser).map (·.name)) (ownLevels r.b.uvars) r.b.nparams fJ.ty
        (r.b.nparams + k) &&
      (match fb.cert with
      | .recursive _ s _ => !decide (nuser ≤ s) || earlier (s - nuser)
      | .plain _ => true) &&
      (List.range tr.aux.length).all fun g => match tr.aux[g]? with
      | some a => !mentions [a.name] fb.ty || earlier g || (List.range r.b.ntypes).any (keyRelB tr F r g ·)
      | none => true)

theorem fieldCorrB_sound {F : Fam} {earlier : Nat → Bool} {E : Nat → Prop}
    (hE : ∀ g, earlier g = true → E g) {r : RBlock} {k : Nat} {fb fJ : SField}
    (h : fieldCorrB tr b nuser F earlier r k fb fJ = true) :
    FieldCorr tr b nuser F E r k fb fJ := by
  unfold fieldCorrB at h
  unfold FieldCorr
  cases hJ : fJ.cert <;> cases hb : fb.cert <;> simp only [hJ, hb] at h ⊢
  rotate_left 2
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨⟨h0, keyRelB_sound tr h1⟩, eqLTelB_sound h2, all₂_sound (fun _ _ => eqLB_sound) h3⟩
  all_goals
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · refine Or.inl ⟨eqLB_sound h1, h2, fun g a ha hm => ?_⟩
      have hg : g < tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
      have := List.all_eq_true.mp h3 g (List.mem_range.mpr hg)
      simp only [ha, hm, Bool.not_true, Bool.false_or] at this
      exact hE g this
    · refine Or.inr ⟨eqLB_sound h1, h2, h3, fun xs s idx hc hs => ?_, fun g a ha hm => ?_⟩
      · cases hc
        all_goals
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h4
          rcases h4 with h4 | h4
          · exact absurd hs h4
          · exact hE _ h4
      · have hg : g < tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
        have := List.all_eq_true.mp h5 g (List.mem_range.mpr hg)
        simp only [ha, hm, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
        rcases this with he | hk
        · exact Or.inl (hE g he)
        · obtain ⟨σ, hσ, hk⟩ := List.any_eq_true.mp hk
          exact Or.inr ⟨σ, List.mem_range.mp hσ, keyRelB_sound tr hk⟩

def ctorCorrB (F : Fam) (earlier : Nat → Bool) (r : RBlock) (a : Aux) (tJ : SType)
    (cb cJ : SCtor) : Bool :=
  cb.name == cJ.name.replacePrefix tJ.name a.name &&
  cb.name.replacePrefix a.name tJ.name == cJ.name &&
  cb.fields.length == cJ.fields.length &&
  all₂ (fun e e' => eqLB e (atKey F.lv F.Ds cb.fields.length e')) cb.idx cJ.idx &&
  (List.range cb.fields.length).all fun k => match cb.fields[k]?, cJ.fields[k]? with
    | some fb, some fJ => fieldCorrB tr b nuser F earlier r k fb fJ
    | _, _ => false

theorem ctorCorrB_sound {F : Fam} {earlier : Nat → Bool} {E : Nat → Prop}
    (hE : ∀ g, earlier g = true → E g) {r : RBlock} {a : Aux} {tJ : SType}
    {cb cJ : SCtor} (h : ctorCorrB tr b nuser F earlier r a tJ cb cJ = true) :
    CtorCorr tr b nuser F E r a tJ cb cJ := by
  unfold ctorCorrB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h4, all₂_sound (fun _ _ => eqLB_sound) h5, fun k hk hk' => ?_⟩
  have := List.all_eq_true.mp h6 k (List.mem_range.mpr hk)
  simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this
  exact fieldCorrB_sound tr b nuser hE this

def slotCorrB (earlier : Nat → Bool) (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, b.types[nuser + g]?, r.b.types[σ]? with
  | some a, some t, some tJ =>
    eqLTelB F.lv F.Ds 0 t.indices tJ.indices && t.ctors.length == tJ.ctors.length &&
    (List.range t.ctors.length).all fun q => match t.ctors[q]?, tJ.ctors[q]? with
      | some cb, some cJ => ctorCorrB tr b nuser F earlier r a tJ cb cJ
      | _, _ => false
  | _, _, _ => false

theorem slotCorrB_sound {earlier : Nat → Bool} {E : Nat → Prop}
    (hE : ∀ g, earlier g = true → E g) {F : Fam} {r : RBlock} {g σ : Nat}
    (h : slotCorrB tr b nuser earlier F r g σ = true) : SlotCorr tr b nuser E F r g σ := by
  unfold slotCorrB at h
  split at h
  · rename_i a t tJ ha ht htJ
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨g1, g2⟩, g3⟩ := h
    refine ⟨a, t, tJ, ha, ht, htJ, eqLTelB_sound g1, g2, fun q hq hq' => ?_⟩
    have := List.all_eq_true.mp g3 q (List.mem_range.mpr hq)
    simp only [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hq'] at this
    exact ctorCorrB_sound tr b nuser hE this
  · cases h

/-- Every slot has a key-related auxiliary type, and every auxiliary type passes against the slot or is refuted as
key-related to it. -/
def famAtB (earlier : Nat → Bool) (F : Fam) (r : RBlock) : Bool :=
  F.Ds.length == r.b.nparams && F.lv.length == r.b.uvars &&
  equivB b.level (r.b.level.inst F.lv) &&
  F.Ds.all (fun D => !mentions (keyHidden tr b nuser) D) &&
  (List.range r.b.ntypes).all fun σ =>
    (List.range tr.aux.length).any (keyRelB tr F r · σ) &&
    (List.range tr.aux.length).all fun g => keyRefB tr b F r g σ || slotCorrB tr b nuser earlier F r g σ

theorem famAtB_sound {earlier : Nat → Bool} {E : Nat → Prop} (hE : ∀ g, earlier g = true → E g)
    {F : Fam} {r : RBlock} (h : famAtB tr b nuser earlier F r = true) : FamAt tr b nuser E F r := by
  unfold famAtB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, hD⟩, h5⟩ := h
  refine ⟨h2, h3, equivB_sound h4, fun D hD' => by simpa using List.all_eq_true.mp hD D hD',
    fun σ hσ => ?_⟩
  have := List.all_eq_true.mp h5 σ (List.mem_range.mpr hσ)
  simp only [Bool.and_eq_true] at this
  obtain ⟨hex, hall⟩ := this
  refine ⟨?_, fun g hk => ?_⟩
  · obtain ⟨g, -, hg⟩ := List.any_eq_true.mp hex
    exact ⟨g, keyRelB_sound tr hg⟩
  · have hk' := hk
    obtain ⟨_, _, ha, -⟩ := hk'
    have hg : g < tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
    have := List.all_eq_true.mp hall g (List.mem_range.mpr hg)
    simp only [Bool.or_eq_true] at this
    rcases this with hr | hs
    · exact absurd hk (keyRefB_sound tr b hr)
    · exact slotCorrB_sound tr b nuser hE hs

/-- `ClosedN`, decided (the same function as `exprClosedB` of the NatOps certifier, which Examples does not
import). -/
def closedB : VExpr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .sort .., _ => true
  | .const .., _ => true
  | .app f a, k => closedB f k && closedB a k
  | .lam t e, k => closedB t k && closedB e (k + 1)
  | .forallE t e, k => closedB t k && closedB e (k + 1)

theorem closedB_sound : ∀ {e : VExpr} {k : Nat}, closedB e k = true → e.ClosedN k
  | .bvar i, k, h => by simpa [closedB, VExpr.ClosedN] using h
  | .sort .., _, _ => trivial
  | .const .., _, _ => trivial
  | .app f a, k, h | .lam f a, k, h | .forallE f a, k, h => by
    simp only [closedB, Bool.and_eq_true] at h
    exact ⟨closedB_sound h.1, closedB_sound h.2⟩

/-- Every constant `e` names satisfies `p`. -/
def constsAllB (p : Name → Bool) : VExpr → Bool
  | .const c _ => p c
  | .app f a | .lam f a | .forallE f a => constsAllB p f && constsAllB p a
  | _ => true

theorem constsAllB_sound {p : Name → Bool} : ∀ {e : VExpr}, constsAllB p e = true →
    ∀ c, mentions [c] e = true → p c = true
  | .const d _, h, c, hc => by
    simp only [mentions, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hc
    subst hc; exact h
  | .app f a, h, c, hc | .lam f a, h, c, hc | .forallE f a, h, c, hc => by
    simp only [constsAllB, Bool.and_eq_true] at h
    simp only [mentions, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact constsAllB_sound h.1 c hc
    · exact constsAllB_sound h.2 c hc
  | .bvar _, _, c, hc | .sort _, _, c, hc => by simp [mentions] at hc

/-- User constructor `c` names, in its translated type, only auxiliary types `earlier` holds. -/
def ctorReadyB (earlier : Nat → Bool) (c : SCtor) : Bool :=
  (List.range tr.aux.length).all fun g => match tr.aux[g]? with
    | some a => !mentions [a.name] c.type || earlier g
    | none => true

theorem ctorReadyB_sound {earlier : Nat → Bool} {E : Nat → Prop} (hE : ∀ g, earlier g = true → E g)
    {c : SCtor} (h : ctorReadyB tr earlier c = true) : CtorReady tr E c := fun g a ha hm => by
  have hg : g < tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
  have := List.all_eq_true.mp h g (List.mem_range.mpr hg)
  simp only [ha, hm, Bool.not_true, Bool.false_or] at this
  exact hE g this

/-- One argument: typed in `envT`, or in the restored environment of every user constructor `earlier` makes ready. -/
def argTypedB (env envT : VEnv) (earlier : Nat → Bool) (D A : VExpr) : Bool :=
  typedAsB envT b.uvars b.params.reverse D A ||
  match addRestored tr b nuser (((b.types.take nuser).flatMap (·.ctors)).filter (ctorReadyB tr earlier)) env with
  | some envR => typedAsB envR b.uvars b.params.reverse D A && closedB D b.nparams &&
      constsAllB (fun c => (envR.constants c).isSome) D
  | none => false

theorem argTypedB_sound {env envT : VEnv} {earlier : Nat → Bool} {E : Nat → Prop}
    (hE : ∀ g, earlier g = true → E g) {D A : VExpr} (h : argTypedB tr b nuser env envT earlier D A = true) :
    ArgTyped tr b nuser env envT E D A := by
  unfold argTypedB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Or.inl (typedAsB_sound h)
  · split at h
    · rename_i envR hR
      simp only [Bool.and_eq_true] at h
      refine Or.inr ⟨_, envR, fun c hc => ?_, hR, typedAsB_sound h.1.1, closedB_sound h.1.2,
        constsAllB_sound h.2⟩
      obtain ⟨hc, hr⟩ := List.mem_filter.mp hc
      exact ⟨hc, ctorReadyB_sound tr hE hr⟩
    · cases h

def argsTypedB (env envT : VEnv) (earlier : Nat → Bool) (r : RBlock) (F : Fam) : Bool :=
  let Ps := r.b.params.map (·.instL F.lv)
  F.Ds.length == Ps.length && (List.range F.Ds.length).all fun i => match F.Ds[i]?, Ps[i]? with
    | some D, some P => argTypedB tr b nuser env envT earlier D (subst (argSubst (F.Ds.take i)) P 0)
    | _, _ => false

theorem argsTypedB_sound {env envT : VEnv} {earlier : Nat → Bool} {E : Nat → Prop}
    (hE : ∀ g, earlier g = true → E g) {r : RBlock} {F : Fam}
    (h : argsTypedB tr b nuser env envT earlier r F = true) :
    ArgsTyped (ArgTyped tr b nuser env envT E) (r.b.params.map (·.instL F.lv)) F.Ds := by
  unfold argsTypedB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi hi' => ?_⟩
  have := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  exact argTypedB_sound tr b nuser hE this

/-- Auxiliary type `g` is key-related to a slot of one of the families. -/
def coveredB (rec : List RBlock) (fams : List Fam) (g : Nat) : Bool :=
  (List.range fams.length).any fun j => match fams[j]? with
    | some F => match rec[F.ri]? with
      | some r => (List.range r.b.ntypes).any (keyRelB tr F r g ·)
      | none => false
    | none => false

theorem coveredB_sound {rec : List RBlock} {fams : List Fam} {g : Nat}
    (h : coveredB tr rec fams g = true) : Covered tr rec fams g := by
  obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
  have hj' := List.mem_range.mp hj
  simp only [List.getElem?_eq_getElem hj'] at h
  split at h
  · rename_i r hr
    obtain ⟨σ, hσ, hk⟩ := List.any_eq_true.mp h
    exact ⟨j, hj', r, hr, σ, List.mem_range.mp hσ, keyRelB_sound tr hk⟩
  · cases h

def famsOKB (rec : List RBlock) (env envT : VEnv) (fams : List Fam) : Bool :=
  ((List.range fams.length).all fun j => match fams[j]? with
    | some F => match rec[F.ri]? with
      | some r => famAtB tr b nuser (coveredB tr rec (fams.take j)) F r &&
        argsTypedB tr b nuser env envT (coveredB tr rec (fams.take j)) r F
      | none => false
    | none => false) &&
  (List.range tr.aux.length).all (coveredB tr rec fams)

theorem famsOKB_sound {rec : List RBlock} {env envT : VEnv} {fams : List Fam}
    (h : famsOKB tr b nuser rec env envT fams = true) :
    FamsOK tr b nuser rec env envT fams := by
  unfold famsOKB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun j hj => ?_, fun g hg => coveredB_sound tr (List.all_eq_true.mp h.2 g (List.mem_range.mpr hg))⟩
  have := List.all_eq_true.mp h.1 j (List.mem_range.mpr hj)
  simp only [List.getElem?_eq_getElem hj] at this
  split at this
  · rename_i r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨r, hr, famAtB_sound tr b nuser (fun g hg => coveredB_sound tr hg) this.1,
      argsTypedB_sound tr b nuser (fun g hg => coveredB_sound tr hg) this.2⟩
  · cases this

def nestedWFB (rec : List RBlock) (env : VEnv) (u : UDecl) (fams : List Fam) :
    Bool :=
  decide (b.Certifies u.uvars u.nparams tr.types) && b.checkWF env && RestoreSafe tr b nuser &&
  ((b.types.drop nuser).all fun t => t.ctors.all fun c => (env.constants c.name).isNone) &&
  ((List.range (b.ntypes - nuser)).all fun i => (env.constants (b.recName (nuser + i))).isNone) &&
  AuxMembers tr b nuser && RecNames b nuser && fams.all (·.kernelDs.isNone) &&
  match b.add env with
  | some envT => famsOKB tr b nuser rec env envT fams
  | none => false

theorem nestedWFB_none {rec : List RBlock} {env : VEnv} {u : UDecl} {fams : List Fam}
    (h : nestedWFB tr b nuser rec env u fams = true) : ∀ F ∈ fams, F.kernelDs = none := by
  unfold nestedWFB at h
  simp only [Bool.and_eq_true] at h
  exact fun F hF => by simpa using List.all_eq_true.mp h.1.2 F hF

theorem nestedWFB_sound {rec : List RBlock} {env : VEnv} {u : UDecl} {fams : List Fam}
    (h : nestedWFB tr b nuser rec env u fams = true) : NestedWF tr b nuser rec env u fams := by
  have hnone := nestedWFB_none tr b nuser h
  unfold nestedWFB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, ha1⟩, ha2⟩, hm⟩, hr⟩, -⟩, hy⟩ := h
  refine ⟨hc, b.checkWF_sound hw, hs, ⟨ha1, ha2⟩, hm, hr, ?_⟩
  split at hy
  · rename_i envT he
    refine ⟨envT, he, ?_, fun j hj Ks hK => ?_⟩
    · rw [certTr_of_none tr hnone]
      exact famsOKB_sound tr b nuser hy
    · simp [hnone _ (List.getElem_mem hj)] at hK
  · cases hy

/-- The position in `rec` of the block declaring user type `J`. -/
def recIdx (rec : List RBlock) (J : Name) : Option Nat :=
  (List.range rec.length).find? fun i =>
    (List.range rec[i]!.nuser).any fun d => (rec[i]!.b.types[d]!).name == J

/-- Candidate families: one per (block, levels, parameters) run of auxiliary key heads, a run whose key-related
auxiliary types another run's include dropped, ordered by `famAtB`; `nestedWFB` checks them. Grouping is read off
the keys alone (no slot-to-auxiliary index), as in Spec_K's `familiesForK`. -/
def familiesFor (rec : List RBlock) (tr : Translated) (b : SBlock) (nuser : Nat) : List Fam :=
  let n := tr.aux.length
  let runs := (List.range n).foldl (init := ([] : List Fam)) fun fams g => match tr.aux[g]? with
    | some a => match headArgs a.key with
      | (.const J lv, Ds) => match recIdx rec J with
        | some ri => if fams.any (fun F => F.ri == ri && F.lv == lv && F.Ds == Ds) then fams
          else fams ++ [{ ri, lv, Ds }]
        | none => fams
      | _ => fams
    | none => fams
  let rel (F : Fam) : List Nat := match rec[F.ri]? with
    | some r => (List.range n).filter fun g => (List.range r.b.ntypes).any (keyRelB tr F r g ·)
    | none => []
  let covered (i j : Nat) : Bool := match runs[i]?, runs[j]? with
    | some F, some F' => (rel F).all (rel F').contains
    | _, _ => false
  let groups := ((List.range runs.length).filter fun i =>
    !((List.range runs.length).any fun j => j != i && covered i j && (!covered j i || decide (j < i)))).filterMap
      (runs[·]?)
  let passes (done : List Fam) (F : Fam) : Bool := match rec[F.ri]? with
    | some r => famAtB tr b nuser (coveredB tr rec done) F r
    | none => false
  let rec order : Nat → List Fam → List Fam → List Fam
    | 0, done, rest => done ++ rest
    | n + 1, done, rest => match rest.findIdx? (passes done) with
      | some i => order n (done ++ [rest[i]!]) (rest.eraseIdx i)
      | none => done ++ rest
  order groups.length [] groups

end Soulgem.Checker
