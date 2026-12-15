import Sgcheck.U.Meta
import Sgcheck.U.Det

/-! # Typing an equation instance's arguments from the reduct's typing

The ι, η and δ moves build `betaHead (lhs as)` and compare it with the term being reduced, without typing `as`.
`apps_defeq_of_closed` (Sound.lean) needs `lhs as` well typed. Part A (syntax): when every variable of the λ telescope of
`lhs` occurs as an argument of a constant-headed spine in the body (`Det`), each argument `aᵢ` occurs in the β-reduct
`seqB Cs b as` at a known domain. Part B (typing): that occurrence types `aᵢ` (app inversion, uniqueness of typing,
Π-injectivity: `MetaK`), and the typed arguments type `lhs as` (`lamTel_apps_wf`). No hypothesis beyond `MetaK`. -/

namespace Sgcheck.U
open Lean Lean4Lean
open Soulgem.SpecK.NatOps (lnorm mkMax imaxN succN imaxGen eval_lnorm)

section
variable {env : VEnv} {U : Nat}

/-- A well-typed spine has a well-typed head and well-typed arguments. -/
theorem VExpr.WF.apps_inv (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {as : List VExpr} {f : VExpr}, VExpr.WF env U Γ (as.foldl .app f) →
      VExpr.WF env U Γ f ∧ ∀ a ∈ as, VExpr.WF env U Γ a
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | a :: as, f, h => by
    obtain ⟨hfa, has⟩ := VExpr.WF.apps_inv hM hΓ (as := as) (f := .app f a) h
    obtain ⟨_, _, hfT, haT⟩ := hfa.app_inv hM.ordered hΓ
    refine ⟨⟨_, hfT⟩, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, haT⟩
    · exact has b hb


/-- In a well-typed spine `f q₁ … qₙ a` whose head has type `T`, the argument `a` has `T`'s domain at `qs`
(app inversion, uniqueness of typing and Π-injectivity). -/
theorem spine_arg_typed (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {qs : List VExpr} {f T a D : VExpr}, env.HasType U Γ f T → domAt T qs = some D →
      VExpr.WF env U Γ ((qs ++ [a]).foldl .app f) → env.HasType U Γ a D
  | [], f, T, a, D, hf, hd, hw => by
    match T, hd with
    | .forallE A B, hd =>
      cases hd
      obtain ⟨_, _, hfT, haT⟩ := VExpr.WF.app_inv hM.ordered hΓ hw
      obtain ⟨_, hTT⟩ := hM.uniq hΓ hf hfT
      obtain ⟨⟨_, hAA⟩, _⟩ := hM.forallE_inv hΓ ⟨_, hTT⟩
      exact .defeqDF hAA.symm haT
  | q :: qs, f, T, a, D, hf, hd, hw => by
    match T, hd with
    | .forallE A B, hd =>
      simp only [List.cons_append, List.foldl_cons] at hw
      have hfq : VExpr.WF env U Γ (.app f q) := (VExpr.WF.apps_inv hM hΓ hw).1
      obtain ⟨_, _, hfT, hqT⟩ := VExpr.WF.app_inv hM.ordered hΓ hfq
      obtain ⟨_, hTT⟩ := hM.uniq hΓ hf hfT
      obtain ⟨⟨_, hAA⟩, _⟩ := hM.forallE_inv hΓ ⟨_, hTT⟩
      exact spine_arg_typed hM hΓ (f := .app f q) (.appDF hf (.defeqDF hAA.symm hqT)) hd hw

/-- A head of type `T` applied to arguments each typed at `T`'s domain at the arguments before it is well typed. -/
theorem apps_wf_of_dom {Γ : List VExpr} :
    ∀ {as : List VExpr} {f T : VExpr}, env.HasType U Γ f T →
      (∀ i (h : i < as.length), ∃ D, domAt T (as.take i) = some D ∧ env.HasType U Γ as[i] D) →
      VExpr.WF env U Γ (as.foldl .app f)
  | [], _, _, hf, _ => ⟨_, hf⟩
  | a :: as, f, T, hf, ha => by
    obtain ⟨D, hd, haD⟩ := ha 0 (Nat.zero_lt_succ _)
    match T, hd with
    | .forallE A B, hd =>
      cases hd
      refine apps_wf_of_dom (f := .app f a) (T := B.inst a) (.appDF hf haD) fun i hi => ?_
      obtain ⟨D', hd', h'⟩ := ha (i + 1) (Nat.succ_lt_succ hi)
      exact ⟨D', by simpa only [List.take_succ_cons, domAt] using hd', by simpa using h'⟩

/-! ### Occurrences of a rule's variables (syntax only) -/

theorem Sub.inst {e t a : VExpr} {k : Nat} (h : Sub e t) : Sub (e.inst a k) (t.inst a k) := by
  induction h with
  | refl => exact .refl
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

theorem apps_inst (a : VExpr) (k : Nat) : ∀ (as : List VExpr) (f : VExpr),
    (as.foldl .app f).inst a k = (as.map (·.inst a k)).foldl .app (f.inst a k)
  | [], _ => rfl
  | b :: as, f => by
    simp only [List.foldl_cons, List.map_cons]; rw [apps_inst a k as (.app f b)]; rfl

theorem domAt_inst (a : VExpr) : ∀ {T : VExpr} {qs : List VExpr} {D : VExpr} {k : Nat},
    domAt T qs = some D → domAt (T.inst a k) (qs.map (·.inst a k)) = some (D.inst a k)
  | .forallE _ _, [], D, k, h => by cases h; rfl
  | .forallE _ B, q :: qs, D, k, h => by
    simp only [domAt] at h
    have := domAt_inst a (k := k) h
    simp only [VExpr.inst, List.map_cons, domAt]
    rwa [← VExpr.inst0_inst_hi]
  | .bvar _, _, _, _, h => by simp [domAt] at h
  | .sort _, _, _, _, h => by simp [domAt] at h
  | .const _ _, _, _, _, h => by simp [domAt] at h
  | .app _ _, _, _, _, h => by simp [domAt] at h
  | .lam _ _, _, _, _, h => by simp [domAt] at h

theorem Occ.inst (hO : env.Ordered) {t x D a : VExpr} {k : Nat} (h : Occ env U t x D) :
    Occ env U (t.inst a k) (x.inst a k) (D.inst a k) := by
  obtain ⟨h, T, qs, rest, hh, hs, hd⟩ := h
  have ⟨hhc, _, hTc⟩ := hh.closedN' hO.closed trivial
  refine ⟨h, T, qs.map (·.inst a k), rest.map (·.inst a k), hh, ?_, ?_⟩
  · have := hs.inst (a := a) (k := k)
    simp only [apps_inst, List.map_append, List.map_cons] at this
    rwa [hhc.instN_eq (Nat.zero_le _)] at this
  · have := domAt_inst a (k := k) hd
    rwa [hTc.instN_eq (Nat.zero_le _)] at this

@[simp] theorem instTel_length (a : VExpr) (Cs : List VExpr) : (instTel a Cs).length = Cs.length := by
  simp [instTel]

theorem Det.step (hO : env.Ordered) {C a b : VExpr} {Cs : List VExpr} (h : Det env U (C :: Cs) b) :
    Det env U (instTel a Cs) (b.inst a Cs.length) := by
  intro i hi
  simp only [instTel_length] at hi ⊢
  have := (h (i + 1) (by simp; omega)).inst hO (a := a) (k := Cs.length)
  simp only [List.length_cons, List.getElem_cons_succ] at this
  have e1 : Cs.length + 1 - 1 - (i + 1) = Cs.length - 1 - i := by omega
  have e2 : Cs.length + 1 - (i + 1) = Cs.length - i := by omega
  rw [e1, e2] at this
  have hv : (VExpr.bvar (Cs.length - 1 - i)).inst a Cs.length = .bvar (Cs.length - 1 - i) := by
    simp only [VExpr.inst, VExpr.instVar]; rw [ite_eq_left (show Cs.length - 1 - i < Cs.length by omega)]
  have hl : (VExpr.liftN (Cs.length - i) Cs[i]).inst a Cs.length =
      VExpr.liftN (Cs.length - i) (Cs[i].inst a i) := by
    have := VExpr.liftN_instN_lo (Cs.length - i) Cs[i] a i 0 (Nat.zero_le _)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  rw [hv, hl] at this
  simpa [instTel] using this

theorem Det.head (hO : env.Ordered) {C a b : VExpr} {Cs : List VExpr} (h : Det env U (C :: Cs) b) :
    Occ env U (b.inst a Cs.length) (VExpr.liftN Cs.length a) (VExpr.liftN Cs.length C) := by
  have := (h 0 (by simp)).inst hO (a := a) (k := Cs.length)
  simp only [List.length_cons, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero] at this
  have hv : (VExpr.bvar Cs.length).inst a Cs.length = VExpr.liftN Cs.length a := by
    simp only [VExpr.inst, VExpr.instVar]; simp
  rwa [hv, VExpr.inst_liftN_lo] at this

theorem Occ.pending (hO : env.Ordered) {x D : VExpr} : ∀ {Cs : List VExpr} {b : VExpr} {as : List VExpr},
    as.length = Cs.length → Occ env U b (VExpr.liftN Cs.length x) (VExpr.liftN Cs.length D) →
      Occ env U (seqB Cs b as) x D
  | [], b, [], _, h => by simpa [seqB] using h
  | C :: Cs, b, a :: as, hl, h => by
    simp only [seqB]
    refine Occ.pending hO (by simp at hl ⊢; omega) ?_
    have := h.inst hO (a := a) (k := Cs.length)
    simp only [List.length_cons] at this
    simp only [instTel_length]
    rwa [VExpr.inst_liftN_lo, VExpr.inst_liftN_lo] at this

theorem Det.occ (hO : env.Ordered) : ∀ {Cs : List VExpr} {b : VExpr} {as : List VExpr},
    as.length = Cs.length → Det env U Cs b →
      ∀ i (h : i < as.length), Occ env U (seqB Cs b as) as[i] (domTel Cs as i)
  | [], _, as, hl, _, i, h => by simp at hl; simp [hl] at h
  | _ :: _, _, [], hl, _, _, _ => by simp at hl
  | C :: Cs, b, a :: as, hl, hD, 0, _ => by
    simp only [seqB, domTel, List.getElem_cons_zero]
    have := hD.head hO (a := a)
    exact Occ.pending hO (by simp at hl ⊢; omega) (by simpa only [instTel_length] using this)
  | C :: Cs, b, a :: as, hl, hD, i + 1, hi => by
    simp only [seqB, domTel, List.getElem_cons_succ]
    exact Det.occ hO (by simp at hl ⊢; omega) (hD.step hO) i (by simpa using hi)

/-! ### Part B: typing the arguments from the reduced term's typing -/

/-- A well-typed λ telescope has a Π telescope type over the same binders (`lam_inv`, then the λ rule). -/
theorem lamTel_typed (hM : MetaK env) : ∀ {Cs : List VExpr} {Γ : List VExpr} {b : VExpr},
    OnCtx Γ (env.IsType U) → VExpr.WF env U Γ (lamTel Cs b) → ∃ B, env.HasType U Γ (lamTel Cs b) (forallTel Cs B)
  | [], _, _, _, ⟨B, h⟩ => ⟨B, h⟩
  | C :: Cs, Γ, b, hΓ, ⟨_, h⟩ => by
    have h' : env.HasType U Γ (.lam C (lamTel Cs b)) _ := h
    obtain ⟨hC, hb⟩ := VEnv.HasType.lam_inv hM.ordered hΓ h'
    obtain ⟨B, hB⟩ := lamTel_typed hM (Γ := C :: Γ) ⟨hΓ, hC⟩ hb
    obtain ⟨_, hu⟩ := hC
    exact ⟨B, VEnv.HasType.lam hu hB⟩

theorem forallTel_inst (a : VExpr) : ∀ (Cs : List VExpr) (B : VExpr) (k : Nat),
    (forallTel Cs B).inst a k =
      forallTel (Cs.mapIdx fun j C => C.inst a (j + k)) (B.inst a (Cs.length + k))
  | [], B, k => by simp [forallTel]
  | _ :: Cs, B, k => by
    simp only [forallTel, VExpr.inst, List.mapIdx_cons, List.length_cons, Nat.zero_add]
    rw [forallTel_inst a Cs B (k + 1)]
    congr 2
    · congr 1; funext j C; rw [Nat.add_right_comm, Nat.add_assoc]
    · rw [Nat.add_right_comm, Nat.add_assoc]

theorem forallTel_inst0 (a : VExpr) (Cs : List VExpr) (B : VExpr) :
    (forallTel Cs B).inst a = forallTel (instTel a Cs) (B.inst a Cs.length) := by
  rw [forallTel_inst a Cs B 0]; simp [instTel]

theorem domAt_forallTel : ∀ {Cs as : List VExpr} {B : VExpr} {i : Nat}, as.length = Cs.length → i < as.length →
    domAt (forallTel Cs B) (as.take i) = some (domTel Cs as i)
  | [], as, _, i, hl, hi => by simp at hl; simp [hl] at hi
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | C :: Cs, a :: as, B, 0, _, _ => by simp [forallTel, domAt, domTel]
  | C :: Cs, a :: as, B, i + 1, hl, hi => by
    simp only [forallTel, List.take_succ_cons, domAt, domTel]
    rw [forallTel_inst0]
    exact domAt_forallTel (by simp at hl ⊢; omega) (by simpa using hi)

theorem Sub.wf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {e t : VExpr} (h : Sub e t) :
    VExpr.WF env U Γ t → VExpr.WF env U Γ e := by
  induction h with
  | refl => exact id
  | fn _ ih => intro hw; obtain ⟨_, _, hf, _⟩ := hw.app_inv hM.ordered hΓ; exact ih ⟨_, hf⟩
  | arg _ ih => intro hw; obtain ⟨_, _, _, ha⟩ := hw.app_inv hM.ordered hΓ; exact ih ⟨_, ha⟩

/-- An occurrence in a well-typed term types its argument at its domain. -/
theorem Occ.typed (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {t x D : VExpr}
    (h : Occ env U t x D) (ht : VExpr.WF env U Γ t) : env.HasType U Γ x D := by
  obtain ⟨h, T, qs, rest, hh, hs, hd⟩ := h
  have hw := Sub.wf hM hΓ hs ht
  rw [List.append_cons, List.foldl_append] at hw
  exact spine_arg_typed hM hΓ (hh.weak0 hM.ordered) hd (VExpr.WF.apps_inv hM hΓ hw).1

/-- If every telescope variable occurs determinately in `b` and the β-reduct `seqB Cs b as` is well
typed, then so is the unreduced application `lamTel Cs b as`, given the telescope itself is well typed. -/
theorem lamTel_apps_wf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {Cs as : List VExpr}
    {b : VExpr} (hl : as.length = Cs.length) (hD : Det env U Cs b) (hlam : VExpr.WF env U Γ (lamTel Cs b))
    (hw : VExpr.WF env U Γ (seqB Cs b as)) : VExpr.WF env U Γ (as.foldl .app (lamTel Cs b)) := by
  obtain ⟨B, hB⟩ := lamTel_typed hM hΓ hlam
  exact apps_wf_of_dom hB fun i hi =>
    ⟨_, domAt_forallTel hl hi, Occ.typed hM hΓ (Det.occ hM.ordered hl hD i hi) hw⟩

/-! ### Levels: the store keeps terms in `lnorm` form (`normLvE`) -/

theorem mkMax_wf {a b : VLevel} (ha : a.WF U) (hb : b.WF U) : (mkMax a b).WF U := by
  unfold mkMax; repeat' split
  all_goals first | exact ha | exact hb | exact ⟨ha, hb⟩

theorem imaxGen_wf {a b : VLevel} (ha : a.WF U) (hb : b.WF U) : (imaxGen a b).WF U := by
  unfold imaxGen; repeat' split
  all_goals first | exact ha | exact hb | exact ⟨ha, hb⟩

theorem imaxN_wf {a b : VLevel} (ha : a.WF U) (hb : b.WF U) : (imaxN a b).WF U := by
  cases b with
  | zero => trivial
  | _ => simp only [imaxN]; split
         · exact mkMax_wf ha hb
         · exact imaxGen_wf ha hb

theorem succN_wf : ∀ {l : VLevel}, l.WF U → (succN l).WF U
  | .max _ _, h => mkMax_wf (succN_wf h.1) (succN_wf h.2)
  | .zero, h | .param _, h | .succ _, h | .imax _ _, h => h

theorem lnorm_wf : ∀ {l : VLevel}, l.WF U → (lnorm l).WF U
  | .zero, h | .param _, h => h
  | .succ _, h => succN_wf (lnorm_wf h)
  | .max _ _, h => mkMax_wf (lnorm_wf h.1) (lnorm_wf h.2)
  | .imax _ _, h => imaxN_wf (lnorm_wf h.1) (lnorm_wf h.2)

theorem equiv_lnorm (l : VLevel) : l ≈ lnorm l := funext fun ls => (eval_lnorm l ls).symm

theorem forall₂_lnorm : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls (ls.map lnorm)
  | [] => .nil
  | l :: ls => .cons (equiv_lnorm l) (forall₂_lnorm ls)

/-- A term and its `lnorm` form are equal up to levels. -/
theorem eqUpToLevels_normLvE : ∀ {e : VExpr}, e.LevelWF U → VEnv.EqUpToLevels U e (normLvE e)
  | .bvar _, _ => .bvar
  | .sort _, h => .sort h (lnorm_wf h) (equiv_lnorm _)
  | .const _ ls, h => .const h (fun l hl => by
      obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl; exact lnorm_wf (h l0 h0)) (forall₂_lnorm ls)
  | .app _ _, h => .app (eqUpToLevels_normLvE h.1) (eqUpToLevels_normLvE h.2)
  | .lam _ _, h => .lam (eqUpToLevels_normLvE h.1) (eqUpToLevels_normLvE h.2)
  | .forallE _ _, h => .forallE (eqUpToLevels_normLvE h.1) (eqUpToLevels_normLvE h.2)

theorem onCtx_levelWF : ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U) → OnCtx Γ fun _ A => A.LevelWF U
  | [], _ => trivial
  | _ :: _, ⟨hΓ, _, hA⟩ => ⟨onCtx_levelWF hΓ, (hA.levelWF (onCtx_levelWF hΓ)).1⟩

/-- A well-typed term's `lnorm` form has the same type (levels are compared semantically). -/
theorem HasType.normLvE (hO : env.Ordered) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {e T : VExpr}
    (h : env.HasType U Γ e T) : env.HasType U Γ (normLvE e) T := by
  have he := VEnv.IsDefEq.eqUpToLevels hO hΓ h (eqUpToLevels_normLvE (h.levelWF (onCtx_levelWF hΓ)).1)
  exact he.symm.trans he

/-! ### Part C: the determinacy check, run once per rule when the tables are built -/

theorem appSpine_spec : ∀ {e : VExpr} {acc args : List VExpr} {h : VExpr},
    appSpine e acc = (h, args) → args.foldl .app h = acc.foldl .app e
  | .app f a, acc, _, _, hs => by simp only [appSpine] at hs; rw [appSpine_spec hs]; rfl
  | .bvar _, _, _, _, hs | .sort _, _, _, _, hs | .const _ _, _, _, _, hs | .lam _ _, _, _, _, hs
  | .forallE _ _, _, _, _, hs => by cases hs; rfl

theorem lamTel_lamSplit : ∀ e : VExpr, lamTel (lamSplit e).1 (lamSplit e).2 = e
  | .lam A b => by simp only [lamSplit, lamTel]; rw [lamTel_lamSplit b]
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .forallE _ _ => rfl

theorem hitB_sound {uv : Nat} {x D t : VExpr} (h : hitB env uv x D t = true) : Occ env uv t x D := by
  unfold hitB at h
  split at h
  · rename_i c ls args heq
    split at h
    · rename_i ci hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, List.mem_range] at h
      obtain ⟨⟨hls, hlen⟩, j, hj, hx, hd⟩ := h
      obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hx
      refine ⟨.const c ls, _, args.take j, args.drop (j + 1), VEnv.HasType.const hc hls hlen, ?_, hd⟩
      rw [← List.drop_eq_getElem_cons hj', List.take_append_drop, appSpine_spec heq]
      exact .refl
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem occB_sound {uv : Nat} {x D : VExpr} : ∀ {t : VExpr}, occB env uv x D t = true → Occ env uv t x D
  | .app f a, h => by
    simp only [occB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact hitB_sound h
    · obtain ⟨hd, T, qs, rest, hh, hs, hdm⟩ := occB_sound h; exact ⟨hd, T, qs, rest, hh, .fn hs, hdm⟩
    · obtain ⟨hd, T, qs, rest, hh, hs, hdm⟩ := occB_sound h; exact ⟨hd, T, qs, rest, hh, .arg hs, hdm⟩
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h => hitB_sound h

theorem detB_sound {df : VDefEq} (h : detB env df = true) :
    Det env df.uvars (lamSplit df.lhs).1 (lamSplit df.lhs).2 := by
  intro i hi
  simp only [detB, List.all_eq_true, List.mem_range] at h
  have := occB_sound (h i hi)
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at this

/-! ### Transport: `Det` of an environment rule carries to the store's instance of it -/

theorem normLvE_liftN (n : Nat) : ∀ (e : VExpr) (k : Nat), normLvE (e.liftN n k) = (normLvE e).liftN n k
  | .bvar _, _ => rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by simp only [VExpr.liftN, normLvE]; rw [normLvE_liftN n f, normLvE_liftN n a]
  | .lam A b, k | .forallE A b, k => by
    simp only [VExpr.liftN, normLvE]; rw [normLvE_liftN n A, normLvE_liftN n b]

theorem normLvE_inst (a : VExpr) : ∀ (e : VExpr) (k : Nat), normLvE (e.inst a k) = (normLvE e).inst (normLvE a) k
  | .bvar i, k => by
    simp only [VExpr.inst, VExpr.instVar, normLvE]
    split
    · rfl
    · split
      · exact normLvE_liftN k a 0
      · rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f b, k => by simp only [VExpr.inst, normLvE]; rw [normLvE_inst a f, normLvE_inst a b]
  | .lam A b, k | .forallE A b, k => by
    simp only [VExpr.inst, normLvE]; rw [normLvE_inst a A, normLvE_inst a b]

theorem apps_normLvE : ∀ (as : List VExpr) (f : VExpr),
    normLvE (as.foldl .app f) = (as.map normLvE).foldl .app (normLvE f)
  | [], _ => rfl
  | b :: as, f => by simp only [List.foldl_cons, List.map_cons]; rw [apps_normLvE as (.app f b)]; rfl

theorem apps_instL (ls : List VLevel) : ∀ (as : List VExpr) (f : VExpr),
    (as.foldl .app f).instL ls = (as.map (·.instL ls)).foldl .app (f.instL ls)
  | [], _ => rfl
  | b :: as, f => by simp only [List.foldl_cons, List.map_cons]; rw [apps_instL ls as (.app f b)]; rfl

theorem Sub.normLvE {e t : VExpr} (h : Sub e t) : Sub (normLvE e) (normLvE t) := by
  induction h with
  | refl => exact .refl
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

theorem Sub.instL {ls : List VLevel} {e t : VExpr} (h : Sub e t) : Sub (e.instL ls) (t.instL ls) := by
  induction h with
  | refl => exact .refl
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

theorem domAt_normLvE : ∀ {T : VExpr} {qs : List VExpr} {D : VExpr},
    domAt T qs = some D → domAt (normLvE T) (qs.map normLvE) = some (normLvE D)
  | .forallE _ _, [], D, h => by cases h; rfl
  | .forallE _ B, q :: qs, D, h => by
    simp only [domAt] at h
    simp only [normLvE, List.map_cons, domAt]
    rw [← normLvE_inst]; exact domAt_normLvE h
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .app _ _, _, _, h | .lam _ _, _, _, h => by
    simp [domAt] at h

theorem domAt_instL (ls : List VLevel) : ∀ {T : VExpr} {qs : List VExpr} {D : VExpr},
    domAt T qs = some D → domAt (T.instL ls) (qs.map (·.instL ls)) = some (D.instL ls)
  | .forallE _ _, [], D, h => by cases h; rfl
  | .forallE _ B, q :: qs, D, h => by
    simp only [domAt] at h
    simp only [VExpr.instL, List.map_cons, domAt]
    rw [← VExpr.instL_instN]; exact domAt_instL ls h
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .app _ _, _, _, h | .lam _ _, _, _, h => by
    simp [domAt] at h

theorem Occ.normLvE (hO : env.Ordered) {t x D : VExpr} (h : Occ env U t x D) :
    Occ env U (normLvE t) (normLvE x) (normLvE D) := by
  obtain ⟨h, T, qs, rest, hh, hs, hd⟩ := h
  have h0 : OnCtx ([] : List VExpr) (env.IsType U) := trivial
  obtain ⟨u, hT⟩ := hh.isType hO h0
  have hTT := VEnv.IsDefEq.eqUpToLevels hO h0 hT
    (eqUpToLevels_normLvE (hT.levelWF trivial).1)
  refine ⟨Sgcheck.U.normLvE h, Sgcheck.U.normLvE T, qs.map Sgcheck.U.normLvE, rest.map Sgcheck.U.normLvE,
    .defeqDF hTT (HasType.normLvE hO h0 hh), ?_, domAt_normLvE hd⟩
  have := hs.normLvE
  rwa [apps_normLvE, List.map_append, List.map_cons] at this

theorem Occ.instL {uv : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) {t x D : VExpr} (h : Occ env uv t x D) :
    Occ env U (t.instL ls) (x.instL ls) (D.instL ls) := by
  obtain ⟨h, T, qs, rest, hh, hs, hd⟩ := h
  refine ⟨h.instL ls, T.instL ls, qs.map (·.instL ls), rest.map (·.instL ls), hh.instL hls, ?_, domAt_instL ls hd⟩
  have := hs.instL (ls := ls)
  rwa [apps_instL, List.map_append, List.map_cons] at this

theorem lamTel_normLvE : ∀ (Cs : List VExpr) (b : VExpr),
    normLvE (lamTel Cs b) = lamTel (Cs.map normLvE) (normLvE b)
  | [], _ => rfl
  | C :: Cs, b => by simp only [lamTel, Sgcheck.U.normLvE, List.map_cons]; rw [lamTel_normLvE Cs b]

theorem lamTel_instL (ls : List VLevel) : ∀ (Cs : List VExpr) (b : VExpr),
    (lamTel Cs b).instL ls = lamTel (Cs.map (·.instL ls)) (b.instL ls)
  | [], _ => rfl
  | C :: Cs, b => by simp only [lamTel, VExpr.instL, List.map_cons]; rw [lamTel_instL ls Cs b]

theorem Det.normLvE (hO : env.Ordered) {Cs : List VExpr} {b : VExpr} (h : Det env U Cs b) :
    Det env U (Cs.map Sgcheck.U.normLvE) (Sgcheck.U.normLvE b) := by
  intro i hi
  simp only [List.length_map] at hi ⊢
  have := (h i hi).normLvE hO
  rw [normLvE_liftN] at this; rw [List.getElem_map]; exact this

theorem Det.instL {uv : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) {Cs : List VExpr} {b : VExpr}
    (h : Det env uv Cs b) : Det env U (Cs.map (·.instL ls)) (b.instL ls) := by
  intro i hi
  simp only [List.length_map] at hi ⊢
  have := (h i hi).instL hls
  rw [VExpr.instL_liftN] at this; rw [List.getElem_map]; exact this

theorem mem_zip_self {α : Type} : ∀ {l : List α} {a b : α}, (a, b) ∈ l.zip l → a = b
  | [], _, _, h => nomatch h
  | c :: l, a, b, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; rfl
    · exact mem_zip_self h

end
end Sgcheck.U
