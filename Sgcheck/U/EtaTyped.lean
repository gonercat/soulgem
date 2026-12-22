module

public import Sgcheck.U.EtaProj
public import Sgcheck.U.EtaS1
public import Sgcheck.U.GluedCtorRow
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Typing of `projVM 0`: the η block's recursor applied to a major -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv.Glued

variable {b : SBlock} {c : SCtor}

theorem consumeAnn_subst_ren (θ : VExpr.Subst) (hθ : ∀ k, ∃ m, θ k = .bvar m) (e : VExpr) :
    consumeAnn (e.subst θ) = (consumeAnn e).subst θ := by
  refine consumeAnn_map (VExpr.subst · θ) (fun _ _ => rfl) (fun c us => ⟨us, rfl⟩) ?_ ?_ e
  · intro e x y h
    cases e with
    | bvar k => obtain ⟨m, hm⟩ := hθ k; simp [VExpr.subst, hm] at h
    | app f a => simp only [VExpr.subst, VExpr.app.injEq] at h; exact ⟨f, a, rfl, h⟩
    | _ => simp [VExpr.subst] at h
  · intro e c us h
    cases e with
    | bvar k => obtain ⟨m, hm⟩ := hθ k; simp [VExpr.subst, hm] at h
    | const c' us' => simp only [VExpr.subst, VExpr.const.injEq] at h; exact ⟨us', by rw [h.1]⟩
    | _ => simp [VExpr.subst] at h

theorem levelWF_remap {U : Nat} (g : Nat → Nat) : ∀ (e : VExpr) (k : Nat), e.LevelWF U → (remap g e k).LevelWF U
  | .bvar i, k, _ => by simp only [remap]; split <;> simp [VExpr.LevelWF]
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app f a, k, h => ⟨levelWF_remap g f k h.1, levelWF_remap g a k h.2⟩
  | .lam A B, k, h => ⟨levelWF_remap g A k h.1, levelWF_remap g B (k + 1) h.2⟩
  | .forallE A B, k, h => ⟨levelWF_remap g A k h.1, levelWF_remap g B (k + 1) h.2⟩


/-! ## Substituting into a telescope -/

theorem subst_lift_liftN (σ : VExpr.Subst) : ∀ k, σ.lift.liftN k = σ.liftN (k + 1)
  | 0 => rfl
  | k + 1 => by rw [VExpr.Subst.liftN, subst_lift_liftN σ k]; rfl

/-- The binders of a telescope after substituting `σ` into the whole `forallTel`. -/
def substTel (σ : VExpr.Subst) : List VExpr → List VExpr
  | [] => []
  | A :: tel => A.subst σ :: substTel σ.lift tel

theorem substTel_length (σ : VExpr.Subst) : ∀ tel : List VExpr, (substTel σ tel).length = tel.length
  | [] => rfl
  | _ :: tel => by simp [substTel, substTel_length σ.lift tel]

theorem forallTel_subst (σ : VExpr.Subst) : ∀ (tel : List VExpr) (res : VExpr),
    (forallTel tel res).subst σ = forallTel (substTel σ tel) (res.subst (σ.liftN tel.length))
  | [], _ => rfl
  | A :: tel, res => by
    simp only [forallTel, VExpr.subst, substTel, forallTel_subst σ.lift tel res, List.length_cons,
      subst_lift_liftN]

theorem substTel_getElem (σ : VExpr.Subst) : ∀ (tel : List VExpr) (a : Nat) (h : a < tel.length)
    (h' : a < (substTel σ tel).length), (substTel σ tel)[a] = tel[a].subst (σ.liftN a)
  | A :: tel, 0, _, _ => rfl
  | A :: tel, a + 1, h, h' => by
    simp only [substTel, List.getElem_cons_succ]
    rw [substTel_getElem σ.lift tel a (by simpa using h) (by simpa [substTel_length] using h'),
      subst_lift_liftN]

theorem lamTel_subst (σ : VExpr.Subst) : ∀ (tel : List VExpr) (res : VExpr),
    (lamTel tel res).subst σ = lamTel (substTel σ tel) (res.subst (σ.liftN tel.length))
  | [], _ => rfl
  | A :: tel, res => by
    simp only [lamTel, VExpr.subst, substTel, lamTel_subst σ.lift tel res, List.length_cons,
      subst_lift_liftN]

/-! ## What an η block is -/

structure EtaFacts (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) : Prop where
  ntypes : b.ntypes = 1
  ctors : (b.types[0]!).ctors = [c]
  large : b.largeK kp = true
  idx : c.idx = []
  tidx : (b.types[0]!).indices = []
  recFields : c.recFields = []
  fclosed : ∀ a < c.fields.length, (c.fields[a]!).ty.ClosedN (b.nparams + a)
  flevel : ∀ a < c.fields.length, (c.fields[a]!).ty.LevelWF b.uvars
  pclosed : ∀ k < b.nparams, (b.params[k]!).ClosedN k
  plevel : ∀ k < b.nparams, (b.params[k]!).LevelWF b.uvars

theorem minorTy_eta {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (D : Nat) :
    b.minorTy kp 0 c D = forallTel ((List.range c.fields.length).map fun a =>
      b.binder kp (place (b.nparams + a) (b.σ1 D) (D + a) (c.fields[a]!).ty))
      (.app (var (D + c.fields.length) b.nparams)
        (appN (.const c.name (b.blockLevels kp)) (vars (D + c.fields.length) 0 b.nparams ++
          vars (D + c.fields.length) D c.fields.length))) := by
  simp [minorTy, F.recFields, F.idx, appN]


/-! ## The substitution after the parameters and the motive -/

theorem vars_reverse_getElem (d n j : Nat) (h : j < (vars d 0 n).reverse.length) :
    (vars d 0 n).reverse[j] = var d (n - 1 - j) := by
  simp only [vars, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range] at h ⊢
  congr 1; omega

theorem tσ_pM (d n : Nat) (M : VExpr) (i : Nat) :
    tσ .id (vars d 0 n ++ [M]) i =
      if i = 0 then M else if i < n + 1 then var d (n - i) else .bvar (i - (n + 1)) := by
  rw [tσ_apply]
  have hl : (vars d 0 n ++ [M]).length = n + 1 := by simp [vars]
  by_cases h0 : i = 0
  · subst h0
    simp [hl]
  · by_cases h1 : i < n + 1
    · rw [dite_eq_left (by rw [hl]; exact h1), ite_eq_right h0, ite_eq_left h1]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have e : (vars d 0 n ++ [M]).reverse = M :: (vars d 0 n).reverse := by simp
      have hj : j < (vars d 0 n).reverse.length := by simp [vars]; omega
      have := vars_reverse_getElem d n j hj
      rw [List.getElem_of_eq e (by simp [vars]; omega), List.getElem_cons_succ, this]
      congr 1; omega
    · rw [dite_eq_right (by rw [hl]; exact h1), ite_eq_right h0, ite_eq_right h1, hl]
      rfl


theorem binder_instL {kp : Soulgem.Spec.KProfile} (hl : b.largeK kp = true) (u : VLevel) {e : VExpr} (he : e.LevelWF b.uvars) :
    (b.binder kp e).instL (u :: ownLevels b.uvars) = consumeAnn e := by
  unfold binder
  rw [consumeAnn_instL, sh_instL hl u he]

theorem liftN_subst_apply (σ : VExpr.Subst) (a i : Nat) :
    σ.liftN a i = if i < a then .bvar i else (σ (i - a)).liftN a 0 := by
  rw [liftSN_eq]; simp only [liftSN]

/-- The renaming that sends variable `i` to variable `g i`. -/
def renSub (g : Nat → Nat) : VExpr.Subst := fun i => .bvar (g i)

theorem place_eq_subst (d0 : Nat) (m : Nat → Nat) (D : Nat) (e : VExpr) :
    place d0 m D e = e.subst (renSub fun i => D - 1 - m (d0 - 1 - i)) :=
  (remap_eq_subst (fun i => D - 1 - m (d0 - 1 - i)) e 0).trans (spec_subst0 _ e)

theorem minorBinder_eq {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M : VExpr) (u : VLevel) {a : Nat}
    (ha : a < c.fields.length) :
    ((b.binder kp (place (b.nparams + a) (b.σ1 (b.nparams + 1)) (b.nparams + 1 + a) (c.fields[a]!).ty)).instL
        (u :: ownLevels b.uvars)).subst ((tσ .id (vars d 0 b.nparams ++ [M])).liftN a) =
      consumeAnn (b.place' (b.nparams + a) d (d + a) (c.fields[a]!).ty) := by
  have hlw : (place (b.nparams + a) (b.σ1 (b.nparams + 1)) (b.nparams + 1 + a) (c.fields[a]!).ty).LevelWF b.uvars :=
    levelWF_remap _ _ 0 (F.flevel a ha)
  rw [binder_instL F.large u hlw]
  unfold place'
  rw [place_eq_subst, place_eq_subst, consumeAnn_subst_ren (renSub _) (fun k => ⟨_, rfl⟩),
    consumeAnn_subst_ren (renSub _) (fun k => ⟨_, rfl⟩), VExpr.subst_subst]
  refine subst_congr_closed (closedN_consumeAnn _ (F.fclosed a ha)) fun k hk => ?_
  simp only [VExpr.Subst.comp, renSub, VExpr.subst]
  rw [liftN_subst_apply, tσ_pM]
  by_cases hka : k < a
  · have h1 : ¬ (b.nparams + a - 1 - k < b.nparams) := by omega
    have e1 : b.σ1 (b.nparams + 1) (b.nparams + a - 1 - k) = a - 1 - k + b.nparams + 1 := by
      simp only [σ1, ite_eq_right h1]; omega
    have e2 : b.σ1 d (b.nparams + a - 1 - k) = a - 1 - k + d := by simp only [σ1, ite_eq_right h1]; omega
    rw [e1, e2, ite_eq_left (by omega)]
    congr 1; omega
  · have h1 : b.nparams + a - 1 - k < b.nparams := by omega
    have e1 : b.σ1 (b.nparams + 1) (b.nparams + a - 1 - k) = b.nparams + a - 1 - k := by
      simp only [σ1, ite_eq_left h1]
    have e2 : b.σ1 d (b.nparams + a - 1 - k) = b.nparams + a - 1 - k := by simp only [σ1, ite_eq_left h1]
    rw [e1, e2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [var, VExpr.liftN, liftVar]
    omega


/-! ## The parameters of the context -/

theorem ParamCtx.split {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d) {k : Nat} (hk : k < b.nparams) :
    ∃ As, Γ = As ++ (b.params[k]!) :: (b.params.take k).reverse ∧ As.length = d - 1 - k := by
  obtain ⟨hlen, hnd, hdrop⟩ := hΓ
  have hpl : b.params.length = b.nparams := by
    have := congrArg List.length hdrop
    simp at this; omega
  have hP : Γ.drop (d - b.nparams) = b.params.reverse := by
    rw [← hdrop, List.reverse_reverse]
  have hk' : k < b.params.length := by omega
  have hsplit : b.params = b.params.take (k + 1) ++ b.params.drop (k + 1) := (List.take_append_drop _ _).symm
  have htk : (b.params.take (k + 1)).reverse = b.params[k]! :: (b.params.take k).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    simp [getElem!_pos b.params k hk']
  refine ⟨Γ.take (d - b.nparams) ++ (b.params.drop (k + 1)).reverse, ?_, ?_⟩
  · have h1 := List.take_append_drop (d - b.nparams) Γ
    rw [hP] at h1
    have h2 : b.params.reverse = (b.params.drop (k + 1)).reverse ++ b.params[k]! :: (b.params.take k).reverse := by
      rw [← htk, ← List.reverse_append]; exact congrArg List.reverse hsplit.symm ▸ rfl
    rw [h2, ← List.append_assoc] at h1
    exact h1.symm
  · simp [List.length_take, List.length_drop, hlen, hpl]; omega


theorem param_var_typed {E : VEnv} (henv : E.Ordered) {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d)
    (hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
      AnnOK E b.uvars (b.params.take i).reverse b.params[i]!)
    {k : Nat} (hk : k < b.nparams) :
    E.HasType b.uvars Γ (var d k) ((consumeAnn b.params[k]!).liftN (d - k) 0) := by
  obtain ⟨As, hΓeq, hlen⟩ := hΓ.split hk
  have hkd : k < d := by have := hΓ.2.1; omega
  obtain ⟨v, hv⟩ := (hP k hk).2
  have hlk : Lookup Γ (d - 1 - k) ((b.params[k]!).liftN (d - k) 0) := by
    have h0 : Lookup ((b.params[k]!) :: (b.params.take k).reverse) 0 (b.params[k]!).lift := .zero
    have := h0.weakN (n := As.length) (k := 0) (.zero As rfl)
    rw [← hΓeq] at this
    simp only [liftVar, Nat.not_lt_zero, ite_false] at this
    rw [hlen] at this
    have e : (b.params[k]!).lift.liftN (d - 1 - k) 0 = (b.params[k]!).liftN (d - k) 0 := by
      rw [VExpr.lift, VExpr.liftN_liftN]; congr 1; omega
    rwa [e, show d - 1 - k = d - 1 - k from rfl] at this
  have hw := hv.weakN henv (n := d - k) (k := 0) (Γ' := Γ) (by
    rw [hΓeq]
    have := Ctx.LiftN.zero (n := d - k) (Γ := (b.params.take k).reverse) (As ++ [b.params[k]!])
      (by simp [hlen]; omega)
    simpa using this)
  have hb : E.HasType b.uvars Γ (var d k) ((b.params[k]!).liftN (d - k) 0) := .bvar hlk
  exact VEnv.IsDefEq.defeqDF (by simpa [VExpr.liftN] using hw) hb


/-! ## Evaluating the argument substitutions -/

theorem tσ_ps (d n : Nat) (rest : List VExpr) (i : Nat) :
    tσ .id (vars d 0 n ++ rest) i =
      if h : i < rest.length then rest.reverse[i]'(by simpa using h)
      else if i < rest.length + n then var d (n - 1 - (i - rest.length))
      else .bvar (i - (rest.length + n)) := by
  rw [tσ_apply]
  have hl : (vars d 0 n ++ rest).length = rest.length + n := by simp [vars, Nat.add_comm]
  have e : (vars d 0 n ++ rest).reverse = rest.reverse ++ (vars d 0 n).reverse := List.reverse_append ..
  by_cases h1 : i < rest.length
  · rw [dite_eq_left (by rw [hl]; omega), dite_eq_left h1,
      List.getElem_of_eq e (by simp; omega), List.getElem_append_left (by simpa using h1)]
  · by_cases h2 : i < rest.length + n
    · have hj : i - rest.length < (vars d 0 n).reverse.length := by simp [vars]; omega
      rw [dite_eq_left (by rw [hl]; omega), dite_eq_right h1, ite_eq_left h2,
        List.getElem_of_eq e (by simp [vars]; omega), List.getElem_append_right (by simp; omega)]
      have := vars_reverse_getElem d n (i - rest.length) hj
      simpa using this
    · rw [dite_eq_right (by rw [hl]; omega), dite_eq_right h1, ite_eq_right h2, hl]
      show VExpr.bvar _ = _
      congr 1

theorem instL_appN (ls : List VLevel) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).instL ls = appN (f.instL ls) (as.map (VExpr.instL ls))
  | [], _ => rfl
  | a :: as, f => instL_appN ls as (.app f a)

theorem subst_ps_prefix {a d : Nat} (had : a ≤ d) {e : VExpr} (he : e.ClosedN a) :
    e.subst (tσ .id (vars d 0 a)) = e.liftN (d - a) 0 := by
  have : e.liftN (d - a) 0 = e.subst (fun i => .bvar (i + (d - a))) := by
    rw [← VExpr.subst_id (e := e.liftN (d - a) 0), subst_liftN_skip]; rfl
  rw [this]
  refine subst_congr_closed he fun j hj => ?_
  have := tσ_ps d a [] j
  simp only [List.append_nil, List.length_nil, Nat.not_lt_zero, Nat.zero_add, ite_eq_left hj] at this
  rw [this]
  rw [dite_eq_right (by simp)]; simp only [var]; congr 1; omega


/-! ## The recursor's binders at the arguments -/

/-- The constructor applied to the parameters and the `nf` innermost variables, under `d + nf` binders. -/
def mkTm (b : SBlock) (c : SCtor) (d : Nat) : VExpr :=
  appN (.const c.name (ownLevels b.uvars)) (vars (d + c.fields.length) 0 b.nparams ++
    vars (d + c.fields.length) d c.fields.length)

theorem motiveTy_eta {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) :
    b.motiveTy kp 0 = .forallE (appN (b.tconst kp 0) (vars b.nparams 0 b.nparams)) (b.elimSort kp) := by
  simp only [motiveTy, F.tidx, List.length_nil, List.range_zero, List.map_nil, forallTel, Nat.add_zero,
    vars, List.append_nil]

theorem subst_appN' (σ : VExpr.Subst) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).subst σ = appN (f.subst σ) (as.map (VExpr.subst · σ))
  | [], _ => rfl
  | a :: as, f => subst_appN' σ as (.app f a)

theorem vars_getElem (d L n k : Nat) (h : k < (vars d L n).length) : (vars d L n)[k] = var d (L + k) := by
  simp [vars]

theorem subst_vars_ps {d n : Nat} (hd : n ≤ d) (rest : List VExpr) :
    (vars (n + rest.length) 0 n).map (fun e => e.subst (tσ .id (vars d 0 n ++ rest))) = vars d 0 n := by
  apply List.ext_getElem (by simp [vars])
  intro k h1 h2
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
  simp only [Nat.zero_add]
  show tσ .id (vars d 0 n ++ rest) (n + rest.length - 1 - k) = var d k
  have hk : k < n := by simpa [vars] using h1
  rw [tσ_ps, dite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [var]; congr 1; omega

theorem elimSort_inst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (u : VLevel) :
    (b.elimSort kp).instL (u :: ownLevels b.uvars) = .sort u := by
  simp [elimSort, F.large, VExpr.instL, VLevel.inst]

theorem tconst_inst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (u : VLevel) :
    (b.tconst kp 0).instL (u :: ownLevels b.uvars) = .const (b.types[0]!).name (ownLevels b.uvars) := by
  simp only [tconst, VExpr.instL, blockLevels_inst F.large u]

theorem tel_motive {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (u : VLevel) :
    ((b.motiveTy kp 0).instL (u :: ownLevels b.uvars)).subst (tσ .id (vars d 0 b.nparams)) =
      .forallE (b.Sd d) (.sort u) := by
  rw [motiveTy_eta F]
  simp only [VExpr.instL, VExpr.subst, elimSort_inst F, instL_appN, tconst_inst F, Sd]
  rw [subst_appN']
  have := subst_vars_ps hd []
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at this
  have h2 : ((vars b.nparams 0 b.nparams).map (VExpr.instL (u :: ownLevels b.uvars))) = vars b.nparams 0 b.nparams := by
    simp [vars, var, VExpr.instL]
  rw [h2, this]; rfl


theorem instL_forallTel' (ls : List VLevel) : ∀ (tel : List VExpr) (res : VExpr),
    (forallTel tel res).instL ls = forallTel (tel.map (VExpr.instL ls)) (res.instL ls)
  | [], _ => rfl
  | A :: tel, res => by simp [forallTel, VExpr.instL, instL_forallTel' ls tel res]

theorem map_instL_vars (ls : List VLevel) (d L n : Nat) : (vars d L n).map (VExpr.instL ls) = vars d L n := by
  simp [vars, var, VExpr.instL]

theorem const_blockLevels_inst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (u : VLevel) (nm : Name) :
    (VExpr.const nm (b.blockLevels kp)).instL (u :: ownLevels b.uvars) = .const nm (ownLevels b.uvars) := by
  simp only [VExpr.instL, blockLevels_inst F.large u]

theorem subst_vars_lifted {kp : Soulgem.Spec.KProfile} (_F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M : VExpr) :
    (vars (b.nparams + 1 + c.fields.length) 0 b.nparams).map
        (fun e => e.subst ((tσ .id (vars d 0 b.nparams ++ [M])).liftN c.fields.length)) =
      vars (d + c.fields.length) 0 b.nparams := by
  apply List.ext_getElem (by simp [vars])
  intro k h1 h2
  have hk : k < b.nparams := by simpa [vars] using h1
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
  simp only [Nat.zero_add, var, VExpr.subst]
  rw [liftN_subst_apply, ite_eq_right (by omega), tσ_pM]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp [var, VExpr.liftN, liftVar]
  omega

theorem subst_vars_fields {kp : Soulgem.Spec.KProfile} (_F : EtaFacts kp b c) {d : Nat} (M : VExpr) :
    (vars (b.nparams + 1 + c.fields.length) (b.nparams + 1) c.fields.length).map
        (fun e => e.subst ((tσ .id (vars d 0 b.nparams ++ [M])).liftN c.fields.length)) =
      vars (d + c.fields.length) d c.fields.length := by
  apply List.ext_getElem (by simp [vars])
  intro k h1 h2
  have hk : k < c.fields.length := by simpa [vars] using h1
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
  simp only [var, VExpr.subst]
  rw [liftN_subst_apply, ite_eq_left (by omega)]
  congr 1; omega

theorem tel_minor {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M : VExpr) (u : VLevel) :
    ((b.minorTy kp 0 c (b.nparams + 1)).instL (u :: ownLevels b.uvars)).subst
        (tσ .id (vars d 0 b.nparams ++ [M])) =
      forallTel (b.etaFields c d) (.app (M.liftN c.fields.length 0) (b.mkTm c d)) := by
  rw [minorTy_eta F, instL_forallTel', forallTel_subst]
  congr 1
  · apply List.ext_getElem (by simp [substTel_length, etaFields])
    intro a h1 h2
    have ha : a < c.fields.length := by simpa [substTel_length] using h1
    rw [substTel_getElem _ _ _ (by simpa using ha)]
    simp only [List.getElem_map, List.getElem_range, etaFields]
    exact minorBinder_eq F hd M u ha
  · simp only [List.length_map, List.length_range, VExpr.instL, VExpr.subst, instL_appN, mkTm,
      subst_appN', List.map_append, List.map_map]
    have h1 : List.map ((fun x => x.subst ((tσ .id (vars d 0 b.nparams ++ [M])).liftN c.fields.length)) ∘
        VExpr.instL (u :: ownLevels b.uvars)) (vars (b.nparams + 1 + c.fields.length) 0 b.nparams) =
        vars (d + c.fields.length) 0 b.nparams := by
      rw [← List.map_map, map_instL_vars]; exact subst_vars_lifted F hd M
    have h2 : List.map ((fun x => x.subst ((tσ .id (vars d 0 b.nparams ++ [M])).liftN c.fields.length)) ∘
        VExpr.instL (u :: ownLevels b.uvars)) (vars (b.nparams + 1 + c.fields.length) (b.nparams + 1) c.fields.length) =
        vars (d + c.fields.length) d c.fields.length := by
      rw [← List.map_map, map_instL_vars]; exact subst_vars_fields F M
    have h3 : (VExpr.instL (u :: ownLevels b.uvars) (var (b.nparams + 1 + c.fields.length) b.nparams)).subst
        ((tσ .id (vars d 0 b.nparams ++ [M])).liftN c.fields.length) = M.liftN c.fields.length 0 := by
      simp only [var, VExpr.instL, VExpr.subst]
      rw [liftN_subst_apply, ite_eq_right (by omega), tσ_pM, ite_eq_left (by omega)]
    rw [h1, h2, h3, blockLevels_inst F.large u]

end SBlock
end Soulgem.Spec

namespace Lean4Lean.VEnv.EtaTyped
open Lean4Lean VExpr Soulgem Lean4Lean.VEnv.Glued
variable {E : VEnv} {U : Nat} {Γ : List VExpr}

theorem TelArgs.append {tel1 tel2 : List VExpr} {σ σ' σ'' : Subst} {ts1 ts2 : List VExpr}
    (h1 : TelArgs E U Γ tel1 σ ts1 σ') (h2 : TelArgs E U Γ tel2 σ' ts2 σ'') :
    TelArgs E U Γ (tel1 ++ tel2) σ (ts1 ++ ts2) σ'' := by
  induction h1 with
  | nil => exact h2
  | cons ht _ ih => exact .cons ht (ih h2)

theorem TelArgs.of_get : ∀ (tel ts : List VExpr) (σ : Subst), tel.length = ts.length →
    (∀ a (h : a < tel.length) (h' : a < ts.length),
      E.HasType U Γ ts[a] (tel[a].subst (tσ σ (ts.take a)))) → TelArgs E U Γ tel σ ts (tσ σ ts)
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | A :: tel, t :: ts, σ, h, H => by
    have h0 := H 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, tσ, List.foldl_nil] at h0
    refine .cons h0 ?_
    exact TelArgs.of_get tel ts (σ.cons t) (by simpa using h) fun a ha ha' => by
      have := H (a + 1) (by simpa using ha) (by simpa using ha')
      simp only [List.getElem_cons_succ, List.take_succ_cons, tσ, List.foldl_cons] at this
      exact this

end Lean4Lean.VEnv.EtaTyped

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped
variable {b : SBlock} {c : SCtor}

theorem ownLevels_wf (U : Nat) (u : VLevel) (hu : u.WF U) : ∀ l ∈ u :: ownLevels U, l.WF U := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact hu
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    simpa [VLevel.WF] using List.mem_range.1 hi

theorem take_vars (d n a : Nat) (h : a ≤ n) : (vars d 0 n).take a = vars d 0 a := by
  simp only [vars]
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem paramArgs {kp : Soulgem.Spec.KProfile} {E : VEnv} (henv : E.Ordered) (F : EtaFacts kp b c) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d)
    (hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
      AnnOK E b.uvars (b.params.take i).reverse b.params[i]!) (u : VLevel) :
    TelArgs E b.uvars Γ (((List.range b.nparams).map fun i => b.binder kp b.params[i]!).map
      (VExpr.instL (u :: ownLevels b.uvars))) .id (vars d 0 b.nparams) (tσ .id (vars d 0 b.nparams)) := by
  have hd := hΓ.2.1
  refine TelArgs.of_get _ _ _ (by simp [vars]) fun a h1 h2 => ?_
  have ha : a < b.nparams := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [binder_instL F.large u (F.plevel a ha), take_vars d _ _ (Nat.le_of_lt ha),
    subst_ps_prefix (by omega) (closedN_consumeAnn _ (F.pclosed a ha)), vars_getElem _ _ _ _ (by simpa [vars] using h2)]
  simpa using param_var_typed henv hΓ hP ha


theorem tel_major {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M mn : VExpr) (u : VLevel) :
    ((appN (b.tconst kp 0) (vars (b.nparams + 2) 0 b.nparams)).instL (u :: ownLevels b.uvars)).subst
        (tσ .id (vars d 0 b.nparams ++ [M, mn])) = b.Sd d := by
  rw [instL_appN, tconst_inst F, subst_appN', map_instL_vars]
  have := subst_vars_ps hd [M, mn]
  simp only [List.length_cons, List.length_nil] at this
  rw [show b.nparams + 2 = b.nparams + (0 + 1 + 1) from rfl] at *
  simp only [Sd, VExpr.subst]
  rw [this]

theorem tel_res {kp : Soulgem.Spec.KProfile} (_F : EtaFacts kp b c) (M mn z : VExpr) (u : VLevel) {d : Nat} :
    ((VExpr.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))).instL
        (u :: ownLevels b.uvars)).subst (tσ .id (vars d 0 b.nparams ++ [M, mn, z])) = .app M z := by
  simp only [VExpr.instL, var, VExpr.subst]
  rw [tσ_ps, tσ_ps]
  simp

theorem tσ_snoc (σ : VExpr.Subst) (ts : List VExpr) (t : VExpr) : (tσ σ ts).cons t = tσ σ (ts ++ [t]) := by
  simp [tσ, List.foldl_append]

theorem recApp {kp : Soulgem.Spec.KProfile} {E : VEnv} (henv : E.Ordered) (F : EtaFacts kp b c) (hc : b.etaCtor? kp = some c)
    (hrec : E.constants (b.recName 0) = some ⟨b.recUvars kp, b.recType kp 0⟩) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d)
    (hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
      AnnOK E b.uvars (b.params.take i).reverse b.params[i]!) {u : VLevel} (hu : u.WF b.uvars)
    {M mn z : VExpr} (hM : E.HasType b.uvars Γ M (.forallE (b.Sd d) (.sort u)))
    (hmn : E.HasType b.uvars Γ mn (forallTel (b.etaFields c d) (.app (M.liftN c.fields.length 0) (b.mkTm c d))))
    (hz : E.HasType b.uvars Γ z (b.Sd d)) :
    E.HasType b.uvars Γ (appN (.const (b.recName 0) (u :: ownLevels b.uvars)) (vars d 0 b.nparams ++ [M, mn, z]))
      (.app M z) := by
  have hd := hΓ.2.1
  have hls := ownLevels_wf b.uvars u hu
  have hlen : (u :: ownLevels b.uvars).length = b.recUvars kp := by simp [recUvars, F.large, ownLevels]
  have hc0 := VEnv.IsDefEq.constDF (Γ := Γ) hrec hls hls hlen (lvs_refl _)
  rw [recType_eta hc, instL_forallTel'] at hc0
  have hT1 := paramArgs henv F hΓ hP u
  have e1 : (tσ .id (vars d 0 b.nparams)).cons M = tσ .id (vars d 0 b.nparams ++ [M]) := tσ_snoc ..
  have e2 : (tσ .id (vars d 0 b.nparams ++ [M])).cons mn = tσ .id (vars d 0 b.nparams ++ [M, mn]) := by
    rw [tσ_snoc]; simp
  have hT2 : TelArgs E b.uvars Γ ([b.motiveTy kp 0, b.minorTy kp 0 c (b.nparams + 1),
        appN (b.tconst kp 0) (vars (b.nparams + 2) 0 b.nparams)].map (VExpr.instL (u :: ownLevels b.uvars)))
      (tσ .id (vars d 0 b.nparams)) [M, mn, z]
      ((((tσ .id (vars d 0 b.nparams)).cons M).cons mn).cons z) := by
    refine .cons (by rw [tel_motive F hd u]; exact hM) (.cons ?_ (.cons ?_ .nil))
    · rw [e1, tel_minor F hd M u]; exact hmn
    · rw [e1, e2, tel_major F hd M mn u]; exact hz
  have hT := hT1.append hT2
  have hc1 : E.HasType b.uvars Γ (.const (b.recName 0) (u :: ownLevels b.uvars))
      (forallTel (((List.range b.nparams).map (fun i => b.binder kp b.params[i]!)).map
          (VExpr.instL (u :: ownLevels b.uvars)) ++
        [b.motiveTy kp 0, b.minorTy kp 0 c (b.nparams + 1),
          appN (b.tconst kp 0) (vars (b.nparams + 2) 0 b.nparams)].map (VExpr.instL (u :: ownLevels b.uvars)))
        ((VExpr.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))).instL
          (u :: ownLevels b.uvars))) := by
    have h0 := hc0
    simp only [List.map_cons, List.map_nil, List.map_append, List.append_assoc, List.cons_append,
      List.nil_append] at h0 ⊢
    exact h0
  have := hasType_appN_tel (res := ((VExpr.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))).instL
    (u :: ownLevels b.uvars))) hT (by rw [VExpr.subst_id, ← spec_forallTel_eq]; exact hc1)
  have e3 : (tσ .id (vars d 0 b.nparams ++ [M, mn])).cons z = tσ .id (vars d 0 b.nparams ++ [M, mn, z]) := by
    rw [tσ_snoc]; simp
  rw [e1, e2, e3, tel_res F M mn z u] at this
  exact this


theorem onCtx_drop {P : List VExpr → VExpr → Prop} : ∀ (As Q : List VExpr), OnCtx (As ++ Q) P → OnCtx Q P
  | [], _, h => h
  | _ :: As, Q, h => onCtx_drop As Q h.1

theorem lookup_append (As Q : List VExpr) (A : VExpr) :
    Lookup (As ++ A :: Q) As.length (A.liftN (As.length + 1) 0) := by
  have h0 : Lookup (A :: Q) 0 A.lift := .zero
  have := h0.weakN (n := As.length) (k := 0) (.zero As rfl)
  simp only [liftVar, Nat.not_lt_zero, ite_false] at this
  rw [VExpr.lift, VExpr.liftN_liftN, Nat.add_comm 1] at this
  exact this

theorem shiftSubstEq {E : VEnv} {U : Nat} : ∀ (Q As : List VExpr), OnCtx Q (E.IsType U) →
    VEnv.Ctx.SubstEq E U (As ++ Q) (fun k => .bvar (k + As.length)) (fun k => .bvar (k + As.length)) Q
  | [], _, _ => .nil
  | A :: Q, As, ⟨hQ, u, hA⟩ => by
    refine .cons ?_ hA ?_
    · have := shiftSubstEq Q (As ++ [A]) hQ
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
      have e : (VExpr.Subst.tail fun k => VExpr.bvar (k + As.length)) =
          fun k => VExpr.bvar (k + (As.length + 1)) := by
        funext k; simp [VExpr.Subst.tail]; omega
      rw [e]; exact this
    · have hl := lookup_append As Q A
      have e : A.subst (VExpr.Subst.tail fun k => VExpr.bvar (k + As.length)) = A.liftN (As.length + 1) 0 := by
        rw [← VExpr.subst_id (e := A.liftN (As.length + 1) 0), subst_liftN_skip]
        congr 1; funext k; simp [VExpr.Subst.tail, VExpr.Subst.id]; omega
      rw [e]
      exact .bvar (by simpa using hl)

theorem paramSubst {E : VEnv} {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d) (hΓok : OnCtx Γ (E.IsType b.uvars)) :
    VEnv.Ctx.SubstEq E b.uvars Γ (fun k => .bvar (k + (d - b.nparams))) (fun k => .bvar (k + (d - b.nparams)))
      b.params.reverse := by
  obtain ⟨hlen, hnd, hdrop⟩ := hΓ
  have hP : Γ.drop (d - b.nparams) = b.params.reverse := by rw [← hdrop, List.reverse_reverse]
  have hΓeq : Γ = Γ.take (d - b.nparams) ++ b.params.reverse := by
    rw [← hP, List.take_append_drop]
  have hq : OnCtx b.params.reverse (E.IsType b.uvars) := by
    have := onCtx_drop _ _ (hΓeq ▸ hΓok)
    exact this
  have := shiftSubstEq b.params.reverse (Γ.take (d - b.nparams)) hq
  rw [← hΓeq, List.length_take, hlen] at this
  rwa [Nat.min_eq_left (by omega)] at this


/-- Shift every variable up by `s`. -/
abbrev shiftS (s : Nat) : VExpr.Subst := fun k => .bvar (k + s)

/-- The context of the first `a` η fields over `Γ`. -/
def fctx (b : SBlock) (c : SCtor) (d : Nat) (Γ : List VExpr) (a : Nat) : List VExpr :=
  ((b.etaFields c d).take a).reverse ++ Γ

theorem fieldCtx_succ (b : SBlock) (c : SCtor) {a : Nat} (ha : a < c.fields.length) :
    b.fieldCtx c (a + 1) = (c.fields[a]!).ty :: b.fieldCtx c a := by
  simp only [fieldCtx, List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, getElem!_pos c.fields a ha]

theorem fctx_succ (b : SBlock) (c : SCtor) (d : Nat) (Γ : List VExpr) {a : Nat} (ha : a < c.fields.length) :
    b.fctx c d Γ (a + 1) = (b.etaFields c d)[a]'(by simpa [etaFields] using ha) :: b.fctx c d Γ a := by
  have hl : a < (b.etaFields c d).length := by simpa [etaFields] using ha
  simp only [fctx, List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, 
    List.cons_append]

theorem etaFields_getElem (b : SBlock) (c : SCtor) (d a : Nat) (h : a < (b.etaFields c d).length) :
    (b.etaFields c d)[a] = consumeAnn (b.place' (b.nparams + a) d (d + a) (c.fields[a]!).ty) := by
  simp [etaFields]

theorem etaField_eq_subst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) {a : Nat}
    (ha : a < c.fields.length) (h : a < (b.etaFields c d).length) :
    (consumeAnn (c.fields[a]!).ty).subst ((shiftS (d - b.nparams)).liftN a) = (b.etaFields c d)[a] := by
  rw [etaFields_getElem b c d a h]
  unfold place'
  rw [place_eq_subst, consumeAnn_subst_ren (renSub _) (fun k => ⟨_, rfl⟩)]
  refine subst_congr_closed (closedN_consumeAnn _ (F.fclosed a ha)) fun k hk => ?_
  rw [liftN_subst_apply]
  simp only [renSub]
  by_cases hka : k < a
  · have h1 : ¬ (b.nparams + a - 1 - k < b.nparams) := by omega
    have e2 : b.σ1 d (b.nparams + a - 1 - k) = a - 1 - k + d := by simp only [σ1, ite_eq_right h1]; omega
    rw [ite_eq_left hka, e2]; congr 1; omega
  · have h1 : b.nparams + a - 1 - k < b.nparams := by omega
    have e2 : b.σ1 d (b.nparams + a - 1 - k) = b.nparams + a - 1 - k := by simp only [σ1, ite_eq_left h1]
    rw [ite_eq_right hka, e2]
    simp [VExpr.liftN, liftVar]
    omega

theorem fieldsSubstEq {kp : Soulgem.Spec.KProfile} {E : VEnv} (henv : E.Ordered) (hI : E.InjChain) (F : EtaFacts kp b c) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d) (hΓok : OnCtx Γ (E.IsType b.uvars))
    (hFt : ∀ a < c.fields.length,
      E.HasType b.uvars (b.fieldCtx c a) (c.fields[a]!).ty (.sort (c.fields[a]!).sort) ∧
      AnnOK E b.uvars (b.fieldCtx c a) (c.fields[a]!).ty) :
    ∀ a ≤ c.fields.length, OnCtx (b.fctx c d Γ a) (E.IsType b.uvars) ∧ VEnv.Ctx.SubstEq E b.uvars (b.fctx c d Γ a)
      ((shiftS (d - b.nparams)).liftN a) ((shiftS (d - b.nparams)).liftN a)
      (b.fieldCtx c a) := by
  intro a
  induction a with
  | zero =>
    intro _
    have := paramSubst hΓ hΓok
    simp only [fctx, fieldCtx, List.take_zero, List.reverse_nil, List.nil_append, List.map_nil, List.append_nil]
    exact ⟨hΓok, this⟩
  | succ a ih =>
    intro ha
    have ha' : a < c.fields.length := by omega
    obtain ⟨hok, W⟩ := ih (Nat.le_of_lt ha')
    obtain ⟨hA, hAnn⟩ := hFt a ha'
    have hlen : a < (b.etaFields c d).length := by simpa [etaFields] using ha'
    rw [fieldCtx_succ b c ha', fctx_succ b c d Γ ha']
    obtain ⟨v, hv0⟩ := hAnn
    have hv := hI.retype henv W.wf hv0 hA
    have hsub := hv.substDF henv W.wf hok W
    rw [show ((VExpr.sort (c.fields[a]!).sort).subst ((shiftS (d - b.nparams)).liftN a)) = .sort (c.fields[a]!).sort from rfl,
      etaField_eq_subst F hΓ.2.1 ha' hlen] at hsub
    have hAX := hsub
    refine ⟨⟨hok, _, hsub.hasType.2⟩, W.lift_at henv hA hAX⟩


theorem skipN_substEq {E : VEnv} {U : Nat} (henv : E.Ordered) {Γ₀ Γ : List VExpr} {σ σ' : VExpr.Subst}
    (W : VEnv.Ctx.SubstEq E U Γ₀ σ σ' Γ) :
    ∀ As : List VExpr, VEnv.Ctx.SubstEq E U (As ++ Γ₀) (fun k => (σ k).liftN As.length 0)
      (fun k => (σ' k).liftN As.length 0) Γ
  | [] => by simpa using W
  | B :: As => by
    have := (skipN_substEq henv W As).skip (B := B) henv
    have e2 : ∀ τ : VExpr.Subst, VExpr.Subst.lift_r (fun k => VExpr.liftN As.length (τ k)) (.skip .refl) =
        fun k => VExpr.liftN (B :: As).length (τ k) := by
      intro τ; funext k
      simp only [VExpr.Subst.lift_r, ← VExpr.lift_eq_lift', List.length_cons]
      rw [VExpr.liftN_succ]
    rw [e2, e2] at this
    exact this

theorem hasType_lamTel {E : VEnv} {U : Nat} : ∀ {Γ tel : List VExpr} {body res : VExpr},
    Lean4Lean.VEnv.Infer.TelTyped E U Γ tel body res → E.HasType U Γ (lamTelE tel body) (Soulgem.forallTel tel res)
  | _, [], _, _, h => h
  | _, _A :: _tel, _, _, ⟨⟨_u, hA⟩, h⟩ => .lamDF hA (hasType_lamTel h)

theorem telTyped_of_ctx {E : VEnv} {U : Nat} {body res : VExpr} : ∀ (tel Γ0 : List VExpr),
    (∀ a (h : a < tel.length), E.IsType U ((tel.take a).reverse ++ Γ0) tel[a]) →
    E.HasType U (tel.reverse ++ Γ0) body res → Lean4Lean.VEnv.Infer.TelTyped E U Γ0 tel body res
  | [], _, _, h => by simp only [List.reverse_nil, List.nil_append] at h; exact h
  | A :: tel, Γ0, H, h => by
    refine ⟨?_, telTyped_of_ctx tel (A :: Γ0) (fun a ha => ?_) (by simpa using h)⟩
    · exact H 0 (by simp)
    · have := H (a + 1) (by simpa using ha)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] at this
      exact this


theorem pre_eta {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) : b.pre = b.nparams + 2 := by
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  simp [pre, nctors, ntypes, ctors, ht, hcs]

theorem preTel_eta {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) :
    b.preTel kp = (List.range b.nparams).map (fun i => b.binder kp b.params[i]!) ++
      [b.motiveTy kp 0, b.minorTy kp 0 c (b.nparams + 1)] := by
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  simp [preTel, ntypes, ht, hcs, ctorBase]

theorem iCtor_eta {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) : iCtor b 0 0 = c := by
  unfold iCtor
  rw [F.ctors]; rfl

theorem iota_eta {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (hc : b.etaCtor? kp = some c) :
    b.iota kp 0 0 =
      { uvars := b.recUvars kp
        lhs := lamTel (b.preTel kp ++ (List.range c.fields.length).map fun a =>
            b.sh kp (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty))
          (.app (appN (.const (b.recName 0) (b.recLevels kp)) (vars (b.nparams + 2 + c.fields.length) 0 (b.nparams + 2)))
            (appN (.const c.name (b.blockLevels kp)) (vars (b.nparams + 2 + c.fields.length) 0 b.nparams ++
              vars (b.nparams + 2 + c.fields.length) (b.nparams + 2) c.fields.length)))
        rhs := lamTel (b.preTel kp ++ (List.range c.fields.length).map fun a =>
            b.sh kp (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty))
          (appN (var (b.nparams + 2 + c.fields.length) (b.nparams + 1))
            (vars (b.nparams + 2 + c.fields.length) (b.nparams + 2) c.fields.length))
        type := forallTel (b.preTel kp ++ (List.range c.fields.length).map fun a =>
            b.sh kp (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty))
          (.app (var (b.nparams + 2 + c.fields.length) b.nparams)
            (appN (.const c.name (b.blockLevels kp)) (vars (b.nparams + 2 + c.fields.length) 0 b.nparams ++
              vars (b.nparams + 2 + c.fields.length) (b.nparams + 2) c.fields.length))) } := by
  have hp := pre_eta hc
  have hcc : (b.types[0]!).ctors[0]! = c := iCtor_eta F
  simp only [iota, rulePieces, hp, hcc, F.idx, F.recFields, F.ntypes, List.map_nil, List.append_nil, List.length_range,
    List.length_map, appN, List.foldl_nil, ctorBase, List.take_zero, List.sum_nil, Nat.add_zero]


/-- The ι rule's field binders. -/
def fsI (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) : List VExpr :=
  (List.range c.fields.length).map fun a =>
    b.sh kp (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty)

theorem fs_inst_eq {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M mn : VExpr) (u : VLevel)
    (ts : List VExpr) {a : Nat} (ha : a < c.fields.length) (hat : a ≤ ts.length) :
    (((b.sh kp (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty)).instL
        (u :: ownLevels b.uvars)).subst (tσ .id (vars d 0 b.nparams ++ ([M, mn] ++ ts.take a)))) =
      (c.fields[a]!).ty.subst (tσ .id (vars d 0 b.nparams ++ ts.take a)) := by
  have hlw : (place (b.nparams + a) (b.σ1 (b.nparams + 2)) (b.nparams + 2 + a) (c.fields[a]!).ty).LevelWF b.uvars :=
    levelWF_remap _ _ 0 (F.flevel a ha)
  rw [sh_instL F.large u hlw, place_eq_subst, VExpr.subst_subst]
  refine subst_congr_closed (F.fclosed a ha) fun k hk => ?_
  simp only [VExpr.Subst.comp, renSub, VExpr.subst]
  have hl : (ts.take a).length = a := by simp [hat]
  rw [tσ_ps, tσ_ps]
  by_cases hka : k < a
  · have h1 : ¬ (b.nparams + a - 1 - k < b.nparams) := by omega
    have e1 : b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = a - 1 - k + b.nparams + 2 := by
      simp only [σ1, ite_eq_right h1]; omega
    rw [e1]
    have h2 : b.nparams + 2 + a - 1 - (a - 1 - k + b.nparams + 2) = k := by omega
    rw [h2]
    simp only [List.length_append, List.length_cons, List.length_nil, hl]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    have e : ([M, mn] ++ ts.take a).reverse = (ts.take a).reverse ++ [mn, M] := by simp
    rw [List.getElem_of_eq e (by simp [hl]; omega), List.getElem_append_left (by simp [hl]; omega)]
  · have h1 : b.nparams + a - 1 - k < b.nparams := by omega
    have e1 : b.σ1 (b.nparams + 2) (b.nparams + a - 1 - k) = b.nparams + a - 1 - k := by simp only [σ1, ite_eq_left h1]
    rw [e1]
    have h2 : b.nparams + 2 + a - 1 - (b.nparams + a - 1 - k) = k + 2 := by omega
    rw [h2]
    simp only [List.length_append, List.length_cons, List.length_nil, hl]
    rw [dite_eq_right (by omega), ite_eq_left (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [var]; congr 1; omega


theorem varD_subst {d n nf : Nat} (hd : n ≤ d) (M mn : VExpr) (ts : List VExpr) (hlen : ts.length = nf) {L : Nat}
    (hL : L < n + 2 + nf) :
    (var (n + 2 + nf) L).subst (tσ .id (vars d 0 n ++ ([M, mn] ++ ts))) =
      if L < n then var d L else if L = n then M else if L = n + 1 then mn else ts[L - (n + 2)]! := by
  simp only [var, VExpr.subst]
  rw [tσ_ps]
  have hr : ([M, mn] ++ ts).reverse = ts.reverse ++ [mn, M] := by simp
  simp only [List.length_append, List.length_cons, List.length_nil, hlen]
  by_cases h1 : L < n
  · rw [dite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]; simp only [var]; congr 1; omega
  · by_cases h2 : L = n
    · subst h2
      rw [dite_eq_left (by omega), ite_eq_right h1, ite_eq_left rfl]
      rw [List.getElem_of_eq hr (by simp [hlen]; omega), List.getElem_append_right (by simp [hlen]; omega)]
      have : L + 1 + nf - L - nf = 1 := by omega
      simp [hlen, this]
    · by_cases h3 : L = n + 1
      · subst h3
        rw [dite_eq_left (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
        rw [List.getElem_of_eq hr (by simp [hlen]), List.getElem_append_right (by simp [hlen])]
        simp [hlen]
      · rw [dite_eq_left (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        rw [List.getElem_of_eq hr (by simp [hlen]; omega), List.getElem_append_left (by simp [hlen]; omega)]
        rw [List.getElem_reverse]
        rw [getElem!_pos ts (L - (n + 2)) (by omega)]
        congr 1; omega


theorem recLevels_inst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (u : VLevel) :
    (b.recLevels kp).map (VLevel.inst (u :: ownLevels b.uvars)) = u :: ownLevels b.uvars := by
  unfold recLevels recUvars ownLevels
  rw [F.large]
  simp only [ite_true, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp_def, VLevel.inst]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.1 hi),
    Option.map_some, Option.getD_some]

theorem tσ_append_aux {σ : VExpr.Subst} {l1 l2 : List VExpr} : tσ σ (l1 ++ l2) = tσ (tσ σ l1) l2 := by
  simp [tσ, List.foldl_append]

theorem map_vars_params {d n nf : Nat} (hd : n ≤ d) (M mn : VExpr) (ts : List VExpr) (hlen : ts.length = nf) :
    (vars (n + 2 + nf) 0 n).map (fun e => e.subst (tσ .id (vars d 0 n ++ ([M, mn] ++ ts)))) = vars d 0 n := by
  apply List.ext_getElem (by simp [vars])
  intro k h1 h2
  have hk : k < n := by simpa [vars] using h1
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1),
    Nat.zero_add, varD_subst hd M mn ts hlen (by omega), ite_eq_left hk]

theorem map_vars_pre {d n nf : Nat} (hd : n ≤ d) (M mn : VExpr) (ts : List VExpr) (hlen : ts.length = nf) :
    (vars (n + 2 + nf) 0 (n + 2)).map (fun e => e.subst (tσ .id (vars d 0 n ++ ([M, mn] ++ ts)))) =
      vars d 0 n ++ [M, mn] := by
  apply List.ext_getElem (by simp [vars])
  intro k h1 h2
  have hk : k < n + 2 := by simpa [vars] using h1
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1), Nat.zero_add,
    varD_subst hd M mn ts hlen (by omega)]
  by_cases h3 : k < n
  · rw [ite_eq_left h3, List.getElem_append_left (by simpa [vars] using h3), vars_getElem _ _ _ _ (by simpa [vars] using h3),
      Nat.zero_add]
  · rw [ite_eq_right h3, List.getElem_append_right (by simp [vars]; omega)]
    by_cases h4 : k = n
    · subst h4; simp [vars]
    · have : k = n + 1 := by omega
      subst this; simp [vars]

theorem map_vars_fields {d n nf : Nat} (hd : n ≤ d) (M mn : VExpr) (ts : List VExpr) (hlen : ts.length = nf) :
    (vars (n + 2 + nf) (n + 2) nf).map (fun e => e.subst (tσ .id (vars d 0 n ++ ([M, mn] ++ ts)))) = ts := by
  apply List.ext_getElem (by simp [vars, hlen])
  intro k h1 h2
  have hk : k < nf := by simpa [vars] using h1
  rw [List.getElem_map, vars_getElem _ _ _ _ (by simpa [vars] using h1),
    varD_subst hd M mn ts hlen (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    getElem!_pos ts _ (by omega)]
  congr 1; omega

theorem iota_eval {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (M mn : VExpr) (u : VLevel) (ts : List VExpr)
    (hlen : ts.length = c.fields.length) :
    let ρ := tσ .id (vars d 0 b.nparams ++ ([M, mn] ++ ts))
    let ls := u :: ownLevels b.uvars
    let D := b.nparams + 2 + c.fields.length
    let mkA := appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++ ts)
    (((VExpr.app (appN (.const (b.recName 0) (b.recLevels kp)) (vars D 0 (b.nparams + 2)))
        (appN (.const c.name (b.blockLevels kp)) (vars D 0 b.nparams ++ vars D (b.nparams + 2) c.fields.length))).instL ls).subst ρ =
      appN (.const (b.recName 0) ls) (vars d 0 b.nparams ++ [M, mn, mkA])) ∧
    ((appN (var D (b.nparams + 1)) (vars D (b.nparams + 2) c.fields.length)).instL ls).subst ρ = appN mn ts ∧
    ((VExpr.app (var D b.nparams) (appN (.const c.name (b.blockLevels kp))
        (vars D 0 b.nparams ++ vars D (b.nparams + 2) c.fields.length))).instL ls).subst ρ = .app M mkA := by
  intro ρ ls D mkA
  have hP := map_vars_params hd M mn ts hlen
  have hQ := map_vars_pre hd M mn ts hlen
  have hF := map_vars_fields hd M mn ts hlen
  have hv1 := varD_subst hd M mn ts hlen (L := b.nparams) (by omega)
  have hv2 := varD_subst hd M mn ts hlen (L := b.nparams + 1) (by omega)
  rw [ite_eq_right (by omega), ite_eq_left rfl] at hv1
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at hv2
  have hLv := recLevels_inst F u
  have hBl := blockLevels_inst F.large u
  refine ⟨?_, ?_, ?_⟩
  · simp only [VExpr.instL, VExpr.subst, instL_appN, subst_appN', map_instL_vars, List.map_append]
    rw [hLv, hBl, hP, hF, hQ]
    have e : vars d 0 b.nparams ++ [M, mn, mkA] = (vars d 0 b.nparams ++ [M, mn]) ++ [mkA] := by simp
    rw [e]
    simp only [appN, List.foldl_append, List.foldl_cons, List.foldl_nil, mkA]
    rfl
  · simp only [instL_appN, subst_appN', map_instL_vars]
    rw [hF]
    have : (var D (b.nparams + 1)).instL ls = var D (b.nparams + 1) := by simp [var, VExpr.instL]
    rw [this, hv2]
  · simp only [VExpr.instL, VExpr.subst, instL_appN, subst_appN', map_instL_vars, List.map_append]
    rw [hBl, hP, hF]
    have : (var D b.nparams).instL ls = var D b.nparams := by simp [var, VExpr.instL]
    rw [this, hv1]

theorem iotaApp {kp : Soulgem.Spec.KProfile} {E : VEnv} (henv : E.Ordered) (hI : E.InjChain) (F : EtaFacts kp b c) (hc : b.etaCtor? kp = some c)
    (hiota : E.defeqs (b.iota kp 0 0)) {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d)
    (hΓok : OnCtx Γ (E.IsType b.uvars))
    (hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
      AnnOK E b.uvars (b.params.take i).reverse b.params[i]!) {u : VLevel} (hu : u.WF b.uvars)
    {M mn : VExpr} {ts : List VExpr} (hlen : ts.length = c.fields.length)
    (hM : E.HasType b.uvars Γ M (.forallE (b.Sd d) (.sort u)))
    (hmn : E.HasType b.uvars Γ mn (forallTel (b.etaFields c d) (.app (M.liftN c.fields.length 0) (b.mkTm c d))))
    (hts : ∀ a (h : a < c.fields.length), E.HasType b.uvars Γ (ts[a]'(by omega))
      ((c.fields[a]!).ty.subst (tσ .id (vars d 0 b.nparams ++ ts.take a)))) :
    E.IsDefEq b.uvars Γ
      (appN (.const (b.recName 0) (u :: ownLevels b.uvars)) (vars d 0 b.nparams ++
        [M, mn, appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++ ts)]))
      (appN mn ts) (.app M (appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++ ts))) := by
  have hd := hΓ.2.1
  have hls := ownLevels_wf b.uvars u hu
  have hlenL : (u :: ownLevels b.uvars).length = b.recUvars kp := by simp [recUvars, F.large, ownLevels]
  have hWF := henv.defEqWF hiota
  rw [iota_eta F hc] at hiota hWF
  obtain ⟨hWl, hWr⟩ := hWF
  simp only [spec_lamTel_eq, spec_forallTel_eq] at hWl hWr
  have Tl := telTyped_of_hasType hI henv (U := b.recUvars kp) (Γ := []) trivial hWl
  have Tr := telTyped_of_hasType hI henv (U := b.recUvars kp) (Γ := []) trivial hWr
  have Tl' := Tl.instL hls
  have Tr' := Tr.instL hls
  have hext := VEnv.IsDefEq.extra (Γ := Γ) hiota hls hlenL
  simp only [List.map_nil] at Tl' Tr'
  rw [preTel_eta hc] at Tl' Tr' hext
  simp only [List.map_append] at Tl' Tr'
  have hT1 := paramArgs henv F hΓ hP u
  have e1 : (tσ .id (vars d 0 b.nparams)).cons M = tσ .id (vars d 0 b.nparams ++ [M]) := tσ_snoc ..
  have e2 : tσ .id (vars d 0 b.nparams ++ [M, mn]) = ((tσ .id (vars d 0 b.nparams)).cons M).cons mn := by
    rw [e1, tσ_snoc]; simp
  have hT2 : TelArgs E b.uvars Γ ([b.motiveTy kp 0, b.minorTy kp 0 c (b.nparams + 1)].map (VExpr.instL (u :: ownLevels b.uvars)))
      (tσ .id (vars d 0 b.nparams)) [M, mn] (tσ .id (vars d 0 b.nparams ++ [M, mn])) := by
    rw [e2]
    exact .cons (by rw [tel_motive F hd u]; exact hM) (.cons (by rw [e1, tel_minor F hd M u]; exact hmn) .nil)
  have hT3 : TelArgs E b.uvars Γ ((b.fsI kp c).map (VExpr.instL (u :: ownLevels b.uvars)))
      (tσ .id (vars d 0 b.nparams ++ [M, mn])) ts (tσ .id (vars d 0 b.nparams ++ ([M, mn] ++ ts))) := by
    have := TelArgs.of_get ((b.fsI kp c).map (VExpr.instL (u :: ownLevels b.uvars))) ts
      (tσ .id (vars d 0 b.nparams ++ [M, mn])) (by simp [fsI, hlen]) (fun a h1 h2 => by
        have ha : a < c.fields.length := by simpa [fsI] using h1
        have hat : a ≤ ts.length := by omega
        have hh := hts a ha
        rw [show tσ (tσ .id (vars d 0 b.nparams ++ [M, mn])) (ts.take a) = tσ .id (vars d 0 b.nparams ++ [M, mn] ++ ts.take a) from tσ_append_aux.symm]
        simp only [fsI, List.getElem_map, List.getElem_range]
        rw [List.append_assoc, fs_inst_eq F hd M mn u ts ha hat]
        exact hh)
    rw [← tσ_append_aux, List.append_assoc] at this
    exact this
  have hT := (hT1.append hT2).append hT3
  have hbl := beta_tel henv hΓok hT .nil Tl'
  have hbr := beta_tel henv hΓok hT .nil Tr'
  rw [VExpr.subst_id] at hbl hbr
  rw [spec_lamTel_eq, spec_lamTel_eq, spec_forallTel_eq, instL_lamTelE, instL_lamTelE, instL_forallTel] at hext
  simp only [List.map_append] at hext
  have hch := defeq_appN_tel hT (by rw [VExpr.subst_id]; exact hext)
  have hmain := (hbl.symm.trans hch).trans hbr
  obtain ⟨e1, e2, e3⟩ := iota_eval F hd M mn u ts hlen
  rw [e1, e2, e3] at hmain
  exact hmain

end SBlock
end Soulgem.Spec
