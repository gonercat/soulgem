import Soulgem.Spec.Env
import Lean4Lean.Theory.Typing.Strong
import Sgcheck.U.GluedCtorRow
import Sgcheck.U.Infer

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean

variable {b : SBlock} {c : SCtor}

theorem etaCtor_facts (hc : b.etaCtor? = some c) :
    ∃ t, b.types = [t] ∧ t.indices = [] ∧ b.large = true ∧ t.ctors = [c] ∧
      ∀ f ∈ c.fields, (f.cert matches .plain _) = true ∧ mentions b.names f.ty = false := by
  unfold etaCtor? at hc
  split at hc
  · rename_i t ht
    split at hc
    · rename_i h1
      split at hc
      · rename_i c' hc'
        split at hc
        · rename_i h2
          cases hc
          simp only [Bool.and_eq_true] at h1
          refine ⟨t, ht, by simpa using h1.1, h1.2, hc', fun f hf => ?_⟩
          have := List.all_eq_true.1 h2 f hf
          rw [Bool.and_eq_true] at this
          exact ⟨this.1, by simpa using this.2⟩
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-- The substitution turning field `i`'s type into the motive body `F`: earlier fields through the projections of the
motive's own variable, parameters by their variables one binder deeper. -/
def rhoF (c : SCtor) (d i : Nat) : VExpr.Subst := fun k =>
  if k < i then b.projVM 0 c (d + 1) (var (d + 1) d) (i - 1 - k) else var (d + 1) (b.nparams - 1 - (k - i))

/-- The function part of `projVM 0`: everything but the major (motive body written as one substitution). -/
def projFn (c : SCtor) (d i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let S := appN (.const (b.types[0]!).name own) (vars d 0 n)
  appN (.const (b.recName 0) (f.sort :: own))
    (vars d 0 n ++ [.lam S (f.ty.subst (b.rhoF c d i)),
      lamTel (b.etaFields c d) (var (d + c.fields.length) (d + i))])

theorem hasVar_lt : ∀ (e : VExpr) (k v : Nat), e.ClosedN k → hasVar e v = true → v < k
  | .bvar j, k, v, h, hv => by simp [hasVar] at hv; simp [VExpr.ClosedN] at h; omega
  | .sort _, _, _, _, hv => by simp [hasVar] at hv
  | .const _ _, _, _, _, hv => by simp [hasVar] at hv
  | .app f a, k, v, h, hv => by
    simp only [VExpr.ClosedN] at h
    simp only [hasVar, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact hasVar_lt f k v h.1 hv
    · exact hasVar_lt a k v h.2 hv
  | .lam A B, k, v, h, hv => by
    simp only [VExpr.ClosedN] at h
    simp only [hasVar, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact hasVar_lt A k v h.1 hv
    · have := hasVar_lt B (k + 1) (v + 1) h.2 hv; omega
  | .forallE A B, k, v, h, hv => by
    simp only [VExpr.ClosedN] at h
    simp only [hasVar, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact hasVar_lt A k v h.1 hv
    · have := hasVar_lt B (k + 1) (v + 1) h.2 hv; omega

theorem recFields_nil (hc : b.etaCtor? = some c) : c.recFields = [] := by
  obtain ⟨t, ht, hi, hl, hcs, hf⟩ := etaCtor_facts hc
  unfold SCtor.recFields
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  have hlt := List.mem_range.1 ha
  have := (hf _ (List.getElem_mem hlt)).1
  rw [getElem!_pos c.fields a hlt]
  revert this
  cases (c.fields[a]'hlt).cert <;> simp

/-- The recursor's binders for an η block: parameters, motive, minor, major. -/
theorem recType_eta (hc : b.etaCtor? = some c) :
    b.recType 0 = forallTel ((List.range b.nparams).map (fun i => b.binder b.params[i]!) ++
      [b.motiveTy 0, b.minorTy 0 c (b.nparams + 1)] ++
      [appN (b.tconst 0) (vars (b.nparams + 2) 0 b.nparams)])
      (.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))) := by
  obtain ⟨t, ht, hi, hl, hcs, hf⟩ := etaCtor_facts hc
  have h1 : b.nctors = 1 := by simp [nctors, ctors, ht, hcs]
  have h2 : b.ntypes = 1 := by simp [ntypes, ht]
  have h3 : b.ctorBase 0 = 0 := rfl
  simp [recType, preTel, pre, h1, h2, h3, ht, hi, hcs, List.range_succ]
  simp [vars, appN]

/-- A large block's `sh` undone by the recursor's levels `u :: own`. -/
theorem blockLevels_inst (hl : b.large = true) (u : VLevel) :
    b.blockLevels.map (VLevel.inst (u :: ownLevels b.uvars)) = ownLevels b.uvars := by
  unfold blockLevels ownLevels
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  simp [hl, VLevel.inst, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi']

theorem sh_instL (hl : b.large = true) (u : VLevel) {e : VExpr} (he : e.LevelWF b.uvars) :
    (b.sh e).instL (u :: ownLevels b.uvars) = e := by
  unfold sh
  rw [VExpr.instL_instL, blockLevels_inst hl u]
  exact he.instL_id

/-- `consumeAnn` commutes with a map that is an homomorphism on application and keeps constant heads. -/
theorem consumeAnn_map (g : VExpr → VExpr)
    (happ : ∀ f a, g (.app f a) = .app (g f) (g a))
    (hconst : ∀ c us, ∃ us', g (.const c us) = .const c us')
    (hinvApp : ∀ e x y, g e = .app x y → ∃ f a, e = .app f a ∧ g f = x ∧ g a = y)
    (hinvConst : ∀ e c us', g e = .const c us' → ∃ us, e = .const c us) :
    ∀ e : VExpr, consumeAnn (g e) = g (consumeAnn e) := by
  intro e
  induction e using consumeAnn.induct with
  | case1 us A arg ih =>
    rw [consumeAnn, happ, happ]
    obtain ⟨us', h⟩ := hconst `optParam us
    rw [h, consumeAnn, ih]
  | case2 us A arg ih =>
    rw [consumeAnn, happ, happ]
    obtain ⟨us', h⟩ := hconst `autoParam us
    rw [h, consumeAnn, ih]
  | case3 us A ih =>
    rw [consumeAnn, happ]
    obtain ⟨us', h⟩ := hconst `outParam us
    rw [h, consumeAnn, ih]
  | case4 us A ih =>
    rw [consumeAnn, happ]
    obtain ⟨us', h⟩ := hconst `semiOutParam us
    rw [h, consumeAnn, ih]
  | case5 e h1 h2 h3 h4 =>
    rw [consumeAnn.eq_5 e h1 h2 h3 h4]
    refine consumeAnn.eq_5 _ ?_ ?_ ?_ ?_
    · intro us A arg h
      obtain ⟨f, a, rfl, hf, ha⟩ := hinvApp _ _ _ h
      obtain ⟨f2, A2, rfl, hf2, hA2⟩ := hinvApp _ _ _ hf
      obtain ⟨us2, rfl⟩ := hinvConst _ _ _ hf2
      exact h1 us2 A2 a rfl
    · intro us A arg h
      obtain ⟨f, a, rfl, hf, ha⟩ := hinvApp _ _ _ h
      obtain ⟨f2, A2, rfl, hf2, hA2⟩ := hinvApp _ _ _ hf
      obtain ⟨us2, rfl⟩ := hinvConst _ _ _ hf2
      exact h2 us2 A2 a rfl
    · intro us A h
      obtain ⟨f, a, rfl, hf, ha⟩ := hinvApp _ _ _ h
      obtain ⟨us2, rfl⟩ := hinvConst _ _ _ hf
      exact h3 us2 a rfl
    · intro us A h
      obtain ⟨f, a, rfl, hf, ha⟩ := hinvApp _ _ _ h
      obtain ⟨us2, rfl⟩ := hinvConst _ _ _ hf
      exact h4 us2 a rfl

theorem consumeAnn_instL (ls : List VLevel) (e : VExpr) :
    (consumeAnn e).instL ls = consumeAnn (e.instL ls) := by
  refine (consumeAnn_map (VExpr.instL ls) (fun _ _ => rfl) (fun c us => ⟨_, rfl⟩) ?_ ?_ e).symm
  · intro e x y h; cases e <;> simp [VExpr.instL] at h ⊢ <;> exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · intro e c us h; cases e <;> simp [VExpr.instL] at h ⊢ <;> exact h.1

theorem consumeAnn_liftN (k n : Nat) (e : VExpr) :
    (consumeAnn e).liftN k n = consumeAnn (e.liftN k n) := by
  refine (consumeAnn_map (VExpr.liftN k · n) (fun _ _ => rfl) (fun c us => ⟨us, rfl⟩) ?_ ?_ e).symm
  · intro e x y h; cases e <;> simp [VExpr.liftN] at h ⊢ <;> exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · intro e c us h; cases e <;> simp [VExpr.liftN] at h ⊢ <;> exact h.1

theorem liftN_remap (g g' : Nat → Nat) (m s' : Nat)
    (hg : ∀ x < m, (g x < s' ∧ g' x = g x) ∨ (s' ≤ g x ∧ g' x = g x + 1)) :
    ∀ (e : VExpr) (k : Nat), e.ClosedN (m + k) →
      (remap g e k).liftN 1 (s' + k) = remap g' e k
  | .bvar i, k, h => by
    simp only [remap]
    by_cases hi : i < k
    · simp [hi, VExpr.liftN, liftVar]; omega
    · simp only [hi, if_false, VExpr.liftN, liftVar]
      have hx : i - k < m := by simp [VExpr.ClosedN] at h; omega
      rcases hg _ hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h2]; omega
      · simp [h2]
        rw [if_neg (by omega)]; omega
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, k, h => by
    simp only [VExpr.ClosedN] at h
    simp only [remap, VExpr.liftN, liftN_remap g g' m s' hg f k h.1, liftN_remap g g' m s' hg a k h.2]
  | .lam A B, k, h => by
    simp only [VExpr.ClosedN] at h
    have h2 : B.ClosedN (m + (k + 1)) := by simpa [Nat.add_assoc] using h.2
    simp only [remap, VExpr.liftN, liftN_remap g g' m s' hg A k h.1]
    have := liftN_remap g g' m s' hg B (k + 1) h2
    rw [show s' + k + 1 = s' + (k + 1) by omega, this]
  | .forallE A B, k, h => by
    simp only [VExpr.ClosedN] at h
    have h2 : B.ClosedN (m + (k + 1)) := by simpa [Nat.add_assoc] using h.2
    simp only [remap, VExpr.liftN, liftN_remap g g' m s' hg A k h.1]
    have := liftN_remap g g' m s' hg B (k + 1) h2
    rw [show s' + k + 1 = s' + (k + 1) by omega, this]

open Lean4Lean.VEnv.Glued in
theorem liftSN_eq (σ : VExpr.Subst) : ∀ k, σ.liftN k = liftSN σ k
  | 0 => by funext i; simp [VExpr.Subst.liftN, liftSN]
  | k + 1 => by rw [VExpr.Subst.liftN, liftSN_eq σ k]; exact liftSN_lift σ k


open Lean4Lean.VEnv.Glued in
theorem subst_congr_hasVar : ∀ (e : VExpr) (k : Nat) (σ τ : VExpr.Subst),
    (∀ v, hasVar e (v + k) = true → σ v = τ v) → e.subst (σ.liftN k) = e.subst (τ.liftN k)
  | .bvar j, k, σ, τ, h => by
    simp only [VExpr.subst, liftSN_eq, liftSN]
    by_cases hj : j < k
    · simp [hj]
    · simp only [hj, if_false]
      rw [h (j - k) (by simp [hasVar]; omega)]
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .app f a, k, σ, τ, h => by
    simp only [VExpr.subst]
    rw [subst_congr_hasVar f k σ τ (fun v hv => h v (by simp [hasVar, hv])),
      subst_congr_hasVar a k σ τ (fun v hv => h v (by simp [hasVar, hv]))]
  | .lam A B, k, σ, τ, h => by
    simp only [VExpr.subst]
    rw [subst_congr_hasVar A k σ τ (fun v hv => h v (by simp [hasVar, hv]))]
    have := subst_congr_hasVar B (k + 1) σ τ (fun v hv => h v (by simp [hasVar]; right; simpa [Nat.add_assoc] using hv))
    exact congrArg _ this
  | .forallE A B, k, σ, τ, h => by
    simp only [VExpr.subst]
    rw [subst_congr_hasVar A k σ τ (fun v hv => h v (by simp [hasVar, hv]))]
    have := subst_congr_hasVar B (k + 1) σ τ (fun v hv => h v (by simp [hasVar]; right; simpa [Nat.add_assoc] using hv))
    exact congrArg _ this

open Lean4Lean.VEnv.Glued in
/-- The motive body, however field `i` depends on the earlier fields, is field `i`'s type under `rhoF`. -/
theorem F_eq (d i : Nat) (c : SCtor) (hd : b.nparams ≤ d) (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i)) :
    (if !c.fieldDep i then b.place' (b.nparams + i) d (d + 1) (c.fields[i]!).ty
      else subst (fun k => if h : k < i then
          have : i - 1 - k < i := by omega
          b.projVM 0 c (d + 1) (var (d + 1) d) (i - 1 - k)
        else var (d + 1) (b.nparams - 1 - (k - i))) (c.fields[i]!).ty) =
      (c.fields[i]!).ty.subst (b.rhoF c d i) := by
  split
  · rename_i hnd
    have hnd' : ∀ j < i, hasVar (c.fields[i]!).ty j = false := by
      intro j hj
      simp [SCtor.fieldDep, List.any_eq_true] at hnd
      simpa using hnd j hj
    unfold place' Spec.place
    rw [remap_eq_subst]
    have := subst_congr_hasVar (c.fields[i]!).ty 0 (fun x => .bvar ((d + 1) - 1 - b.σ1 d (b.nparams + i - 1 - x)))
      (b.rhoF c d i) (fun v hv => by
        rw [Nat.add_zero] at hv
        have hv1 : ¬ v < i := fun h => by rw [hnd' v h] at hv; cases hv
        have hv2 := hasVar_lt _ _ _ hcl hv
        simp only [rhoF, hv1, if_false, var, σ1]
        rw [if_pos (by omega)]
        congr 1; omega)
    rw [spec_subst0]
    exact this
  · rw [spec_subst0]
    congr 1


theorem projVM_eq (hc : b.etaCtor? = some c) (d i : Nat) (hd : b.nparams ≤ d)
    (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i)) (y : VExpr) :
    b.projVM 0 c d y i = .app (b.projFn c d i) y := by
  obtain ⟨t, ht, hi, hl, hcs, -⟩ := etaCtor_facts hc
  rw [projVM, projFn, ← F_eq d i c hd hcl]
  simp [SBlock.ntypes, ht, hl, hcs, appN, List.foldl_append]


theorem liftN_appN (k t : Nat) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).liftN k t = appN (f.liftN k t) (as.map (VExpr.liftN k · t))
  | [], _ => rfl
  | a :: as, f => by simp only [appN, List.foldl_cons, List.map_cons]; exact liftN_appN k t as (.app f a)

/-- Lifting the binder types of a telescope, each at its own depth. -/
def liftTel (t : Nat) : List VExpr → List VExpr
  | [] => []
  | A :: tys => A.liftN 1 t :: liftTel (t + 1) tys

theorem liftN_lamTel (t : Nat) : ∀ (tys : List VExpr) (body : VExpr),
    (lamTel tys body).liftN 1 t = lamTel (liftTel t tys) (body.liftN 1 (t + tys.length))
  | [], _ => rfl
  | A :: tys, body => by
    simp only [lamTel, VExpr.liftN, liftTel, List.length_cons, liftN_lamTel (t + 1) tys body]
    rw [show t + (tys.length + 1) = t + 1 + tys.length by omega]

theorem liftTel_of_get (t : Nat) : ∀ (tys tys' : List VExpr), tys'.length = tys.length →
    (∀ a (h : a < tys.length) (h' : a < tys'.length), tys'[a] = (tys[a]).liftN 1 (t + a)) →
    tys' = liftTel t tys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | A :: tys, A' :: tys', h, H => by
    simp only [liftTel, List.cons.injEq]
    have h0 := H 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨h0, liftTel_of_get (t + 1) tys tys' (by simpa using h) ?_⟩
    intro a ha ha'
    have := H (a + 1) (by simp; omega) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 a] using this

theorem liftN_var (d L t : Nat) (h : t + (L + 1) ≤ d) : (var d L).liftN 1 t = var (d + 1) L := by
  simp [var, VExpr.liftN, liftVar]
  rw [if_neg (by omega)]; omega

theorem vars_lift (d n t : Nat) (h : t + n ≤ d) :
    (vars d 0 n).map (VExpr.liftN 1 · t) = vars (d + 1) 0 n := by
  simp only [vars, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp only [Function.comp, Nat.zero_add]
  exact liftN_var d i t (by omega)

theorem etaFields_lift (hc : b.etaCtor? = some c) (hFc : ∀ a < c.fields.length, (c.fields[a]!).ty.ClosedN (b.nparams + a))
    (d t : Nat) (h : t + b.nparams ≤ d) :
    b.etaFields c (d + 1) = liftTel t (b.etaFields c d) := by
  apply liftTel_of_get
  · simp [etaFields]
  · intro a ha ha'
    simp only [etaFields, List.getElem_map, List.getElem_range, List.length_map, List.length_range] at ha ⊢
    rw [consumeAnn_liftN]
    congr 1
    unfold place' Spec.place
    have := liftN_remap (fun x => (d + a) - 1 - b.σ1 d (b.nparams + a - 1 - x))
      (fun x => (d + 1 + a) - 1 - b.σ1 (d + 1) (b.nparams + a - 1 - x)) (b.nparams + a) (t + a)
      (fun x hx => by
        simp only [σ1]
        by_cases hL : b.nparams + a - 1 - x < b.nparams
        · rw [if_pos hL, if_pos hL]; right; omega
        · rw [if_neg hL, if_neg hL]; left; omega) (c.fields[a]!).ty 0 (by simpa using hFc a ha)
    simpa using this.symm


/-- Naturality: the function part of `projVM 0` one binder deeper is the same term lifted. -/
theorem projFn_succ (hc : b.etaCtor? = some c)
    (hFc : ∀ a < c.fields.length, (c.fields[a]!).ty.ClosedN (b.nparams + a)) :
    ∀ i, i < c.fields.length → ∀ d t, t + b.nparams ≤ d →
      b.projFn c (d + 1) i = (b.projFn c d i).liftN 1 t := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi d t hd
  have hd' : b.nparams ≤ d := by omega
  have hFi := hFc i hi
  have hS : (appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)).liftN 1 t =
      appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars (d + 1) 0 b.nparams) := by
    rw [liftN_appN, vars_lift d b.nparams t hd]; rfl
  unfold projFn
  rw [liftN_appN, List.map_append, vars_lift d b.nparams t hd]
  simp only [VExpr.liftN, List.map_cons, List.map_nil]
  rw [hS, liftN_lamTel, ← etaFields_lift hc hFc d t hd]
  have hF : ((c.fields[i]!).ty.subst (b.rhoF c d i)).liftN 1 (t + 1) =
      (c.fields[i]!).ty.subst (b.rhoF c (d + 1) i) := by
    rw [← VExpr.lift'_consN_skipN, VExpr.lift'_subst]
    refine Lean4Lean.VEnv.Glued.subst_congr_closed hFi fun k hk => ?_
    simp only [VExpr.Subst.lift_r, rhoF]
    by_cases hki : k < i
    · simp only [hki, if_true]
      rw [projVM_eq hc (d + 1) _ (by omega) (hFc _ (by omega)), projVM_eq hc (d + 2) _ (by omega) (hFc _ (by omega))]
      simp only [VExpr.lift'_consN_skipN, VExpr.liftN, var]
      rw [ih (i - 1 - k) (by omega) (by omega) (d + 1) (t + 1) (by omega)]
      simp [liftVar]
    · simp only [hki, if_false]
      rw [VExpr.lift'_consN_skipN]
      exact liftN_var (d + 1) _ (t + 1) (by omega)
  rw [hF]
  have hb : (var (d + c.fields.length) (d + i)).liftN 1 (t + (b.etaFields c d).length) =
      var (d + 1 + c.fields.length) (d + 1 + i) := by
    simp [etaFields, var, VExpr.liftN, liftVar]
    rw [if_pos (by omega)]
    omega
  simp only [etaFields, List.length_map, List.length_range] at hb
  simp only [etaFields, List.length_map, List.length_range, hb]

end SBlock
end Soulgem.Spec

/-! ## Token-free typed arguments along a telescope (a port of `TelRaw`'s typing part) -/

