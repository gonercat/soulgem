import Soulgem.Model.BlockEta

/-! # Structure eta beyond one large member

Model obligations of `etaRuleM` (members of blocks with two or more members), and the
step lemma for `addEta`'s fold.
The member-general recursor facts here (`rec_iotaNR`, `rec_valM`, `Ext.range_flatMap`) read any member and
any motives and minors in `pre_facts`'s form, for reuse by the projection items.
-/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem

/-- What the eta model reads about member `j`'s eta constructor `c`: a non-recursive block, no indices, `c` the only
constructor, and a recursor that types every projection. `etaCtorM?` gives it at every member of a larger block, and
`etaCtor?` at member 0 of a one-member block (S1's rule, `etaRuleS`). -/
def EtaFacts (b : SBlock) (j : Nat) (c : SCtor) : Prop :=
  b.nonRec = true ∧ j < b.ntypes ∧ (b.types[j]!).indices = [] ∧ ctorsOf b j = [c] ∧
    (b.large = true ∨ ∀ f ∈ c.fields, f.sort.isAlwaysZero = true)

/-- Member `j`'s eta rule at constructor `c`: the body of `etaRuleM j`, and of `etaRuleS` at `j = 0`. -/
def ruleM (b : SBlock) (j : Nat) (c : SCtor) : VDefEq :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[j]!).name own) (vars n 0 n)]
  let mk := appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map (b.projVM j c D (var D n)))
  { uvars := b.uvars, lhs := Spec.lamTel Δ (var D n), rhs := Spec.lamTel Δ mk,
    type := Spec.forallTel Δ (appN (.const (b.types[j]!).name own) (vars D 0 n)) }

theorem etaCtorM_spec {b : SBlock} {j : Nat} {c : SCtor} (h : b.etaCtorM? j = some c) :
    EtaFacts b j c := by
  unfold SBlock.etaCtorM? at h
  by_cases hg : (b.ntypes < 2 || !b.nonRec) = true
  · rw [if_pos hg] at h; cases h
  rw [if_neg hg] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
  match ht : b.types[j]?, h with
  | some t, h =>
    have hj : j < b.ntypes := (List.getElem?_eq_some_iff.mp ht).1
    have ht' : b.types[j]! = t := by rw [List.getElem!_eq_getElem?_getD, ht]; rfl
    simp only [ht] at h
    by_cases hi : (!t.indices.isEmpty) = true
    · rw [if_pos hi] at h; cases h
    rw [if_neg hi] at h
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hi
    match hc : t.ctors, h with
    | [c'], h =>
      simp only [hc] at h
      by_cases hz : (b.large || c'.fields.all (·.sort.isAlwaysZero)) = true
      · rw [if_pos hz] at h
        cases h
        simp only [Bool.or_eq_true, List.all_eq_true] at hz
        exact ⟨hg.2, hj, by rw [ht', hi], by simp [ctorsOf, ht', hc], hz⟩
      · rw [if_neg hz] at h; cases h
    | [], h => simp [hc] at h
    | _ :: _ :: _, h => simp [hc] at h
  | none, h => simp [ht] at h

theorem etaCtor_etaFacts {b : SBlock} {c : SCtor} (h : b.etaCtor? = some c) : EtaFacts b 0 c := by
  obtain ⟨t, ht, hidx, hlg, hcs, hf⟩ := etaCtor_spec h
  have h0 : b.types[0]! = t := by rw [ht]; rfl
  refine ⟨?_, by simp [SBlock.ntypes, ht], by rw [h0, hidx], by simp [ctorsOf, h0, hcs], .inl hlg⟩
  simp only [SBlock.nonRec, SBlock.ctors, ht, hcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  intro f hf'
  obtain ⟨⟨w, hw⟩, hm⟩ := hf f hf'
  exact ⟨by rw [hw], hm⟩

/-- S1's rule is member 0's rule at its constructor. -/
theorem etaRuleS_eq {b : SBlock} {c : SCtor} (h : b.etaCtor? = some c) : b.etaRuleS = some (ruleM b 0 c) := by
  unfold SBlock.etaRuleS; rw [h]; rfl

/-- Member `j`'s rule of a larger block is its rule at its constructor. -/
theorem etaRuleM_eq {b : SBlock} {j : Nat} {c : SCtor} (h : b.etaCtorM? j = some c) :
    b.etaRuleM j = some (ruleM b j c) := by
  unfold SBlock.etaRuleM; rw [h]; rfl

theorem Ext.range_flatMap {M : CInterp V} {ls : List Nat} (F : Nat → List VExpr) (G : Nat → List V)
    {ρ : List V} : ∀ {K : Nat},
    (∀ k < K, Ext M ls (F k) (((List.range k).flatMap G).reverse ++ ρ) (G k)) →
    Ext M ls ((List.range K).flatMap F) ρ ((List.range K).flatMap G) := by
  intro K
  induction K with
  | zero => intro _; simpa using (Ext.nil : Ext M ls [] ρ [])
  | succ K ih =>
    intro h
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    exact Ext.append (ih fun k hk => h k (by omega)) (h K (by omega))

theorem blev_rec (b : SBlock) {ls : List Nat} (hl : ls.length = b.uvars) (s : Nat) :
    blev b (if b.large then s :: ls else ls) = ls := by
  by_cases hlg : b.large = true
  · rw [ite_eq_left hlg]; exact blev_cons hlg s hl
  · have hlg' : b.large = false := by revert hlg; cases b.large <;> simp
    rw [ite_eq_right (by simp [hlg'])]
    apply List.ext_getElem (by simp [blev, SBlock.blockLevels, hl])
    intro i h1 h2
    simp [blev, SBlock.blockLevels, hlg', VLevel.eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2]; rfl

theorem elimLev_rec (b : SBlock) {ls : List Nat} (lv : VLevel)
    (hlv : b.large = false → lv.eval ls = 0) :
    elimLev b (if b.large then lv.eval ls :: ls else ls) = lv.eval ls := by
  unfold elimLev
  by_cases hlg : b.large = true
  · simp [hlg]
  · have hlg' : b.large = false := by revert hlg; cases b.large <;> simp
    simp [hlg', hlv hlg']

theorem nonRec_recFields {b : SBlock} (hnr : b.nonRec = true) {k : Nat} (hk : k < b.ntypes)
    {c' : SCtor} (hc' : c' ∈ (b.types[k]!).ctors) : c'.recFields = [] := by
  unfold SCtor.recFields
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  have ha' : a < c'.fields.length := by simpa using ha
  have hc_mem : c' ∈ b.ctors := by
    unfold SBlock.ctors
    refine List.mem_flatMap.mpr ⟨b.types[k]!, ?_, hc'⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  unfold SBlock.nonRec at hnr
  simp only [List.all_eq_true, Bool.and_eq_true] at hnr
  have hf := (hnr c' hc_mem c'.fields[a] (List.getElem_mem ha')).1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']
  simp only [Option.getD_some]
  cases h : c'.fields[a].cert with
  | plain _ => rfl
  | recursive _ _ _ => simp [h] at hf

theorem lamTel_append' {M : CInterp V} {ls : List Nat} (As Bs : List VExpr) (B : List V → V) :
    ∀ ρ, Soulgem.lamTel M ls (As ++ Bs) B ρ =
      Soulgem.lamTel M ls As (Soulgem.lamTel M ls Bs B) ρ := by
  induction As with
  | nil => intro _; rfl
  | cons A As ih =>
    intro ρ
    simp only [List.cons_append, Soulgem.lamTel]
    exact clam_congr fun x _ => ih (x :: ρ)

theorem interp_dummyMotive {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃)
    {k : Nat} (hk : k < b.ntypes) {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs : List V} (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d)
    (T : VExpr) :
    interp (M₃ M b) ls (b.dummyMotive k d T) (ps ++ zs).reverse =
      Soulgem.lamTel M ls (b.types[k]!).indices (fun ρ =>
        clam (app (carrier M ls b ps.reverse k) (mkTower (ρ.take (b.types[k]!).indices.length).reverse))
          fun _ => cpi (interp (M₃ M b) ls T (ps ++ zs).reverse)
            fun _ => interp (M₃ M b) ls T (ps ++ zs).reverse) ps.reverse := by
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hown := ownLevels_eval (b := b) hl
  unfold SBlock.dummyMotive
  simp only []
  rw [interp_lamTel', lamTel_append']
  refine lamTel_transfer (by simp) (fun a ha ha' ys hys => ?_) fun ys hys => ?_
  · have hya : ys.length = a := by
      rw [Ext.length_eq M _ hys, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ha')
    simp only [List.getElem_map, List.getElem_range, SBlock.place']
    have hcl := S.indices_closed hk ha'
    rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp,
      interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
        (fun L hL => by unfold SBlock.σ1; split <;> omega),
      pull_σ1 b hplen (by omega) a hya, List.reverse_append]
    have e : (b.types[k]!).indices[a]! = (b.types[k]!).indices[a] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
    have hci := S.indices_consts hk _ (List.getElem_mem ha')
    have hcongr : ConstsIn (fun x => M₃ M b x = M x) (b.types[k]!).indices[a] :=
      (hci.and (S.free₀ hci)).mono fun x ⟨h1, h2⟩ => (hag x (Dom.mono S.le₁ h1)).trans h2
    rw [e, interp_congr hcongr]
  · have hm : ys.length = (b.types[k]!).indices.length := Ext.length_eq M _ hys
    have htk : (ys.reverse ++ ps.reverse).take (b.types[k]!).indices.length = ys.reverse :=
      (List.take_append_of_le_length (by simp [hm])).trans (List.take_of_length_le (by simp [hm]))
    rw [htk, List.reverse_reverse]
    simp only [Soulgem.lamTel, interp]
    have hrev : ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse := by simp
    have hmaj : interp (M₃ M b) ls (appN (.const (b.types[k]!).name (ownLevels b.uvars))
        (vars (d + (b.types[k]!).indices.length) 0 b.nparams ++
          vars (d + (b.types[k]!).indices.length) d (b.types[k]!).indices.length))
        (ys.reverse ++ (ps ++ zs).reverse) =
        app (carrier M ls b ps.reverse k) (mkTower ys) := by
      rw [hrev, interp_appN, List.map_append,
        interp_vars _ _ (by simp [hplen, hm]; omega) (by omega),
        interp_vars _ _ (by simp [hplen, hm]; omega) (by simp)]
      simp only [interp, hown]
      rw [hag _ (S.type_dom hk)]
      unfold Setting.Mc
      have e : (b.types[k]!).name = (b.types[k]'hk).name := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [e, M₁_type S.nodup hk]
      have e1 : ((ps ++ zs ++ ys).drop 0).take b.nparams = ps := by simp [hplen]
      have e2 : ((ps ++ zs ++ ys).drop d).take (b.types[k]!).indices.length = ys := by
        rw [← hm, show d = (ps ++ zs).length by simp [hplen]; omega, List.drop_left, List.take_length]
      rw [e1, e2, apps_former hps hys]
    rw [hmaj]
    refine clam_congr fun x _ => ?_
    have hL1 : interp (M₃ M b) ls (T.liftN ((b.types[k]!).indices.length + 1))
        (x :: (ys.reverse ++ (ps ++ zs).reverse)) =
        interp (M₃ M b) ls T (ps ++ zs).reverse := by
      have := interp_liftN (M₃ M b) ls ((b.types[k]!).indices.length + 1) T 0 []
        (x :: ys.reverse) (ps ++ zs).reverse rfl (by simp [hm])
      simpa using this
    rw [hL1]
    refine cpi_congr fun t _ => ?_
    have hL2 : interp (M₃ M b) ls (T.liftN ((b.types[k]!).indices.length + 2))
        (t :: x :: (ys.reverse ++ (ps ++ zs).reverse)) =
        interp (M₃ M b) ls T (ps ++ zs).reverse := by
      have := interp_liftN (M₃ M b) ls ((b.types[k]!).indices.length + 2) T 0 []
        (t :: x :: ys.reverse) (ps ++ zs).reverse rfl (by simp [hm])
      simpa using this
    rw [hL2]

/-- Holds for arbitrary `d = b.nparams + zs.length` and `mots₀` of length `k`,
matching `pre_facts` (`BlockIota.lean:160`) and `projVM_val`. -/
theorem dummy_motive_mem {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃)
    {j k : Nat} {c : SCtor} (_hc : EtaFacts b j c) (hk : k < b.ntypes)
    (_hkj : k ≠ j) {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs mots₀ : List V} (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d)
    (hm0 : mots₀.length = k) (lv : VLevel) (hlv : b.large = false → lv.eval ls = 0)
    (T : VExpr) (hT : interp (M₃ M b) ls T (ps ++ zs).reverse ∈ˢ univ (lv.eval ls)) :
    let ls' := if b.large then lv.eval ls :: ls else ls
    interp (M₃ M b) ls (b.dummyMotive k d T) (ps ++ zs).reverse ∈ˢ
      interp (M₃ M b) ls' (b.motiveTy k) (mots₀.reverse ++ ps.reverse) := by
  intro ls'
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hbl : blev b ls' = ls := blev_rec b hl (lv.eval ls)
  have hel : elimLev b ls' = lv.eval ls := elimLev_rec b lv hlv
  rw [S.interp_motiveTy' hag (by rwa [hbl]) hk hm0, hbl, hel,
    interp_dummyMotive S h2 h3 hk hl hps hd T]
  unfold motSp
  refine lamTel_mem_piTel fun ys _ => clam_mem_cpi fun _ _ => ?_
  have hcpi := cpi_mem_univ hT (fun _ _ => hT)
  have himax : Lean.Nat.imax (lv.eval ls) (lv.eval ls) = lv.eval ls := by
    unfold Lean.Nat.imax; split <;> simp [*]
  rwa [himax] at hcpi

/-- Holds for arbitrary `d = b.nparams + zs.length`, `mots` of length `b.ntypes`,
and `mins₀` of length `b.ctorBase k + q`, matching `pre_facts` (`BlockIota.lean:161, 177-179`). -/
theorem dummy_minor_mem {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃)
    {j k q : Nat} {c c' : SCtor} (hc : EtaFacts b j c) (hk : k < b.ntypes)
    (_hkj : k ≠ j) (hc' : (ctorsOf b k)[q]? = some c') {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs mots mins₀ : List V} (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d)
    (hmotl : mots.length = b.ntypes) (hmin0 : mins₀.length = b.ctorBase k + q)
    (lv : VLevel) (T : VExpr)
    (hmk : mots[k]? = some (interp (M₃ M b) ls (b.dummyMotive k d T) (ps ++ zs).reverse)) :
    let ls' := if b.large then lv.eval ls :: ls else ls
    interp (M₃ M b) ls (b.dummyMinor c' d T) (ps ++ zs).reverse ∈ˢ
      interp (M₃ M b) ls' (b.minorTy k c' (b.nparams + b.ntypes + b.ctorBase k + q))
        (ps ++ mots ++ mins₀).reverse := by
  intro ls'
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hbl : blev b ls' = ls := blev_rec b hl (lv.eval ls)
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hc_mem : c' ∈ (b.types[k]!).ctors := List.mem_of_getElem? hc'
  have hrf : c'.recFields = [] := nonRec_recFields hc.1 hk hc_mem
  have hD : ps.length + (mots ++ mins₀).length = b.nparams + b.ntypes + b.ctorBase k + q := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  let D := b.nparams + b.ntypes + b.ctorBase k + q
  let nf := c'.fields.length
  let Bs := (List.range nf).map fun a =>
    b.binder (place (b.nparams + a) (b.σ1 D) (D + a) (c'.fields[a]!).ty)
  have hpsM : Ext (M₃ M b) ls b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mp hps
  have hpS : Sat (M₃ M b) (blev b ls') b.params.reverse ps.reverse := by
    rw [hbl]; simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM
  have hBext : ∀ xs, Ext (M₃ M b) ls' Bs (ps ++ (mots ++ mins₀)).reverse xs ↔
      Ext (M₃ M b) ls (c'.fields.map (·.ty)) ps.reverse xs := by
    intro xs
    have := S.ext_fields hM3 hplen hk hc_mem (mid := mots ++ mins₀) (D := D) hD hpS xs
    rwa [hbl] at this
  have hmin_eq : b.minorTy k c' D =
      Spec.forallTel Bs (.app (appN (var (D + nf) (b.nparams + k))
        (c'.idx.map fun t => b.sh (place (b.nparams + nf) (b.σ1 D) (D + nf) t)))
        (appN (.const c'.name b.blockLevels) (vars (D + nf) 0 b.nparams ++ vars (D + nf) D nf))) := by
    unfold SBlock.minorTy
    simp [hrf, Bs, nf]
  rw [show b.nparams + b.ntypes + b.ctorBase k + q = D from rfl, hmin_eq, interp_forallTel]
  unfold SBlock.dummyMinor
  rw [interp_lamTel']
  have hlamEq : Soulgem.lamTel (M₃ M b) ls (b.etaFields c' d)
      (interp (M₃ M b) ls (.lam (T.liftN nf) (.bvar 0))) (ps ++ zs).reverse =
      Soulgem.lamTel (M₃ M b) ls' Bs
        (fun _ => clam (interp (M₃ M b) ls T (ps ++ zs).reverse) (fun t => t))
        (ps ++ mots ++ mins₀).reverse := by
    refine lamTel_transfer (by simp [SBlock.etaFields, Bs, nf]) (fun a ha ha' ys hys => ?_)
      fun ys hys => ?_
    · have ha2 : a < nf := by simpa [Bs] using ha'
      have hya : ys.length = a := by
        rw [Ext.length_eq _ _ hys, List.length_take]; simp [Bs]; omega
      simp only [SBlock.etaFields, Bs, List.getElem_map, List.getElem_range,
        SBlock.binder, SBlock.sh, consumeAnn_instL, consumeAnn_place, SBlock.place',
        interp_instL, hbl]
      have hcl := closedN_consumeAnn _
        (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hk hc_mem ha2).1
      rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp,
        show ys.reverse ++ (ps ++ mots ++ mins₀).reverse = (ps ++ (mots ++ mins₀) ++ ys).reverse by simp,
        interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
          (fun L hL => by unfold SBlock.σ1; split <;> omega),
        interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
          (fun L hL => by unfold SBlock.σ1; split <;> omega),
        pull_σ1 b hplen (mid := zs) (by omega) a hya,
        pull_σ1 b hplen (mid := mots ++ mins₀) hD a hya]
    · have hyl : ys.length = nf := by rw [Ext.length_eq _ _ hys]; simp [Bs]
      simp only [interp]
      have hLT : interp (M₃ M b) ls (T.liftN nf) (ys.reverse ++ (ps ++ zs).reverse) =
          interp (M₃ M b) ls T (ps ++ zs).reverse := by
        have := interp_liftN (M₃ M b) ls nf T 0 [] ys.reverse (ps ++ zs).reverse rfl (by simp [hyl])
        simpa using this
      rw [hLT]
      exact clam_congr fun t _ => rfl
  rw [hlamEq]
  refine lamTel_mem_piTel fun xs hxs => ?_
  have hxl : xs.length = nf := by rw [Ext.length_eq _ _ hxs]; simp [Bs]
  have hxE : Ext (M₃ M b) ls (c'.fields.map (·.ty)) ps.reverse xs :=
    (hBext xs).mp (by simpa [List.append_assoc] using hxs)
  have hsat3 : Sat (M₃ M b) ls (Setting.fctx b c' c'.fields.length) (xs.reverse ++ ps.reverse) := by
    have := Sat.of_ext (by simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM) hxE
    simpa [Setting.fctx] using this
  have hsatc := (Sat.congrM' (M' := Setting.Mc M b) (fun x hx => hag x hx)
    (S.fctx_consts hk hc_mem c'.fields.length (Nat.le_refl _))).mp hsat3
  have hfit : FFit M ls (carrier M ls b ps.reverse) c'.fields ps.reverse xs := by
    have := (S.ffit_iff_sat (carrier_tupleFn M b) hl hk hc_mem hps c'.fields.length (Nat.le_refl _) xs hxl).mpr hsatc
    simpa using this
  have hW : (ps ++ (mots ++ mins₀) ++ xs).length = D + nf := by
    simp only [List.length_append, hplen, hmotl, hmin0, hxl, D]; omega
  have hrv : xs.reverse ++ (ps ++ mots ++ mins₀).reverse = (ps ++ (mots ++ mins₀) ++ xs).reverse := by simp
  rw [hrv]
  simp only [interp]
  rw [interp_appN, interp_appN, List.map_append, interp_var _ _ hW (by omega),
    interp_vars _ _ hW (by omega), interp_vars _ _ hW (by omega)]
  have e_mot : (ps ++ (mots ++ mins₀) ++ xs).getD (b.nparams + k) pt =
      interp (M₃ M b) ls (b.dummyMotive k d T) (ps ++ zs).reverse := by
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
      hplen, Nat.add_sub_cancel_left, List.append_assoc, List.getElem?_append_left (by omega), hmk]
    rfl
  have e_ps : ((ps ++ (mots ++ mins₀) ++ xs).drop 0).take b.nparams = ps := by simp [hplen]
  have e_xs : ((ps ++ (mots ++ mins₀) ++ xs).drop D).take nf = xs := by
    rw [show D = (ps ++ (mots ++ mins₀)).length by simp [hplen, hmotl, hmin0, D]; omega,
      List.drop_left, ← hxl, List.take_length]
  rw [e_mot, e_ps, e_xs]
  simp only [interp, BlockModel.Setting.hctor₃ h2 h3 k hk q c' hc', hbl]
  have hpsc : Ext (Setting.Mc M b) ls b.params [] ps :=
    (Ext.congrM (M := M) (M' := Setting.Mc M b) (fun _ h => h) fun A hA =>
      (S.free₀ (S.params_consts' A hA)).mono fun _ h => h.symm).mp hps
  have hfsc : Ext (Setting.Mc M b) ls (c'.fields.map (·.ty)) ps.reverse xs := by
    refine (Ext.congrM (M := M₃ M b) (M' := Setting.Mc M b) (fun x hx => hag x hx) fun A hA => ?_).mp hxE
    exact S.fctx_consts hk hc_mem c'.fields.length (Nat.le_refl _) A
      (by simp only [Setting.fctx, List.take_length, List.mem_reverse, List.mem_append]; exact .inr hA)
  have hintro : (ps ++ xs).foldl app (Setting.ctorVal b (Setting.Mc M b) ls q c') = enc ls b q xs := by
    unfold Setting.ctorVal
    rw [List.foldl_append, apps_lamTel hpsc]
    simp only [List.append_nil]
    rw [apps_lamTel hfsc]
    have htk : (xs.reverse ++ ps.reverse).take nf = xs.reverse :=
      (List.take_append_of_le_length (by simp [hxl])).trans (List.take_of_length_le (by simp [hxl]))
    rw [htk, List.reverse_reverse]
  rw [hintro]
  obtain ⟨hidxl, hidx⟩ := S.ctor_idx hk hc_mem
  let iv := c'.idx.map (interp M ls · (xs.reverse ++ ps.reverse))
  have hidxv : (c'.idx.map fun t => b.sh (place (b.nparams + nf) (b.σ1 D) (D + nf) t)).map
      (interp (M₃ M b) ls' · (ps ++ (mots ++ mins₀) ++ xs).reverse) = iv := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨htc, htd, htm⟩ := hidx t ht
    simp only [Function.comp]
    rw [interp_sh_place (M₃ M b) ls' b _ _ _ t _ htc hW (fun L hL => by unfold SBlock.σ1; split <;> omega),
      pull_σ1 b hplen hD nf hxl]
    change interp (M₃ M b) (blev b ls') t (ps ++ xs).reverse = _
    rw [hbl, interp_congr (S.free' hag htd htm), List.reverse_append]
  rw [hidxv]
  have hiv : Ext M ls (b.types[k]!).indices ps.reverse iv := S.ctor_result hl hc' hps hfit
  have hi : mkTower iv ∈ˢ Is M ls b ps.reverse k := mkTower_mem_extSet M _ hiv
  have henc : enc ls b q xs ∈ˢ app (carrier M ls b ps.reverse k) (mkTower iv) :=
    enc_mem S.hK (S.hSmall hl hps) (S.hBound hl hps) hk hc' hfit hi
  rw [interp_dummyMotive S h2 h3 hk hl hps hd T, apps_lamTel hiv]
  have hivl : iv.length = (b.types[k]!).indices.length := Ext.length_eq M _ hiv
  have htk : (iv.reverse ++ ps.reverse).take (b.types[k]!).indices.length = iv.reverse :=
    (List.take_append_of_le_length (by simp [hivl])).trans (List.take_of_length_le (by simp [hivl]))
  rw [htk, List.reverse_reverse, app_clam henc]
  exact clam_mem_cpi fun t ht => ht


/-- `interp_place_nodep` at any depth `D` and field level `d`: a field type that reads no earlier field, placed
under `D` binders, reads the parameters only. -/
theorem interp_place_nodepD {M' : CInterp V} {ls' : List Nat} {b : SBlock} {c : SCtor} {i : Nat}
    (hnd : c.fieldDep i = false) (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i))
    {ps rest : List V} (hp : ps.length = b.nparams) {d D : Nat} (hD : b.nparams + rest.length = D)
    (ys : List V) (hys : ys.length = i) :
    interp M' ls' (b.place' (b.nparams + i) d D (c.fields[i]!).ty) (ps ++ rest).reverse =
      interp M' ls' (c.fields[i]!).ty (ys.reverse ++ ps.reverse) := by
  unfold SBlock.place' place
  rw [interp_remap M' ls' _ _ (b.nparams + i) _ ((List.range (b.nparams + i)).map fun k =>
      (ps ++ rest).reverse.getD (D - 1 - b.σ1 d (b.nparams + i - 1 - k)) pt) hcl
      (fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk])]
  apply interp_eq_of_agree
  intro j hj
  have hji : i ≤ j := by
    refine Nat.le_of_not_lt fun h => ?_
    have : c.fieldDep i = true := by
      unfold SCtor.fieldDep; exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by omega), hj⟩
    simp [hnd] at this
  by_cases hjn : j < b.nparams + i
  · have hσ : b.σ1 d (b.nparams + i - 1 - j) = b.nparams + i - 1 - j := by
      unfold SBlock.σ1; rw [ite_eq_left (by omega)]
    have e1 : (ps ++ rest).reverse = rest.reverse ++ ps.reverse := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjn]
    simp only [Option.map_some, Option.getD_some, hσ, e1]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 2
    simp; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]

namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- The parameters of member `j` in the model, from their `Ext` under the base. -/
theorem ext_params₃ {ls : List Nat} {ps : List V} (hps : Ext M ls b.params [] ps) :
    Ext (M₃ M b) ls b.params [] ps :=
  (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
    (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
      fun x ⟨e1, e2⟩ => e1.symm.trans (BlockModel.Setting.hag₃₁ h2 h3 x e2).symm).mp hps

/-- An `Ext` over `etaFields c d` (under `ps ++ mid`) is an `Ext` over the field types (under `ps`). -/
theorem ext_etaFields {j : Nat} (hj : j < b.ntypes) {c : SCtor} (hc' : c ∈ (b.types[j]!).ctors)
    {ls : List Nat} (hl : ls.length = b.uvars) {ps mid : List V} (hps : Ext M ls b.params [] ps)
    {d : Nat} (hd : ps.length + mid.length = d) (xs : List V) :
    Ext (M₃ M b) ls (b.etaFields c d) (ps ++ mid).reverse xs ↔
      Ext (M₃ M b) ls (c.fields.map (·.ty)) ps.reverse xs := by
  have hM3 := S.model₃₁ h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hb : blev b (if b.large then 0 :: ls else ls) = ls := blev_rec b hl 0
  have hpS : Sat (M₃ M b) (blev b (if b.large then 0 :: ls else ls)) b.params.reverse
      ps.reverse := by
    rw [hb]; simpa using Sat.of_ext (Γ := []) (ρ := []) trivial (S.ext_params₃ h2 h3 hps)
  have hE := S.ext_fields hM3 (ls' := if b.large then 0 :: ls else ls) hplen hj hc' (mid := mid)
    hd hpS xs
  rw [hb] at hE
  rw [← hE]
  refine ext_transfer (by simp [SBlock.etaFields]) fun a ha ha' ys hys => ?_
  simp only [SBlock.etaFields, List.getElem_map, List.getElem_range, SBlock.binder, SBlock.sh,
    consumeAnn_instL, interp_instL, SBlock.place']
  rw [show b.blockLevels.map (VLevel.eval (if b.large then 0 :: ls else ls)) = ls from hb]

/-- Parameters and member `j`'s type over them: the telescope's scoping. -/
theorem telS_scoped {j : Nat} (hj : j < b.ntypes) :
    ∀ i (h : i < (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]).length), Scoped (Dom env₃) (0 + i)
      (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars b.nparams 0 b.nparams)])[i] := by
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  intro i hi
  have hpl : b.params.length = b.nparams := rfl
  by_cases hin : i < b.nparams
  · rw [List.getElem_append_left (by omega)]
    have := S.params_scoped (P := Dom env₃) hle hin
    have e : b.params[i]! = b.params[i] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e] at this; rw [Nat.zero_add]; exact this
  · have hi' : i = b.nparams := by simp at hi; omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp only [hpl, Nat.sub_self, List.getElem_cons_zero, Nat.zero_add]
    exact Scoped.appN (Scoped.const (hle _ (S.type_dom hj))) (Scoped.vars (by omega))

/-- The field telescope `etaFields c d` is scoped. -/
theorem etaFields_scoped {j : Nat} (hj : j < b.ntypes) {c : SCtor} (hc' : c ∈ (b.types[j]!).ctors)
    {d : Nat} (hd : b.nparams ≤ d) :
    ∀ i (h : i < (b.etaFields c d).length), Scoped (Dom env₃) (d + i) (b.etaFields c d)[i] := by
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  intro i hi
  have hi' : i < c.fields.length := by simpa [SBlock.etaFields] using hi
  simp only [SBlock.etaFields, List.getElem_map, List.getElem_range, SBlock.place']
  have := Scoped.place (σ := b.σ1 d) (d := d + i) (S.field_scoped (P := Dom env₃) hle hj hc' hi')
    (fun L hL => by unfold SBlock.σ1; split <;> omega)
  exact ⟨closedN_consumeAnn _ this.1, constsIn_consumeAnn _ this.2⟩

theorem type_appsAt {j : Nat} (hj : j < b.ntypes) (hidx : (b.types[j]!).indices = []) {ls : List Nat}
    {ps : List V} (hps : Ext M ls b.params [] ps) :
    ps.foldl app (M₃ M b (b.types[j]!).name ls) = app (carrier M ls b ps.reverse j) (mkTower []) := by
  rw [BlockModel.Setting.hag₃₁ h2 h3 _ (S.type_dom hj)]
  have e : (b.types[j]!) = b.types[j]'hj := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hidx' : (b.types[j]'hj).indices = [] := by rw [← e]; exact hidx
  unfold Mc
  rw [e, M₁_type S.nodup hj]
  have := apps_former (M := M) (b := b) (C := fun ls ρp => carrier M ls b ρp) (k := j)
      (is := []) hps (by rw [e, hidx']; exact .nil)
  simpa using this

/-- A field's type lies in its sort (as `field_mem_sort`, any constructor of any member). -/
theorem field_mem_sortAt {j : Nat} {c : SCtor} (hj : j < b.ntypes) (hc' : c ∈ (b.types[j]!).ctors)
    {ls : List Nat} (hl : ls.length = b.uvars) {ps : List V} (hps : Ext M ls b.params [] ps) {a : Nat}
    (ha : a < c.fields.length) {fs : List V} (hfs : fs.length = a)
    (hfit : FFit M ls (carrier M ls b ps.reverse) (c.fields.take a) ps.reverse fs) :
    interp (M₃ M b) ls (c.fields[a]!).ty (fs.reverse ++ ps.reverse) ∈ˢ
      univ ((c.fields[a]!).sort.eval ls) := by
  have hsat := (S.ffit_iff_sat (carrier_tupleFn M b) hl hj hc' hps a (Nat.le_of_lt ha) fs
      hfs).mp hfit
  obtain ⟨hty, -, -, -⟩ := S.field_ok hj hc' ha
  have hs := ((S.model₁ (carrier_tupleFn M b)).1.sound hty ls _ hsat).2
  have hct : ConstsIn (Dom env₁) (c.fields[a]!).ty :=
    (IsDefEq.constsIn S.good₁.2 hty (S.fctx_consts hj hc' a (Nat.le_of_lt ha))).1
  rw [interp_congr (hct.mono fun x hx => BlockModel.Setting.hag₃₁ h2 h3 x hx)]
  simpa [interp] using hs

/-- Fitting fields form an `Ext` over the field types (as `ffit_ext`). -/
theorem ffit_extAt {j : Nat} {c : SCtor} (hj : j < b.ntypes) (hc' : c ∈ (b.types[j]!).ctors)
    {ls : List Nat} (hl : ls.length = b.uvars) {ps : List V} (hps : Ext M ls b.params [] ps)
    {xs : List V} (hx : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs) :
    Ext (M₃ M b) ls (c.fields.map (·.ty)) ps.reverse xs := by
  have hxl : xs.length = c.fields.length := by
    have := FFit.length_eq (M := M) (ls := ls) hx; simpa using this
  have hsat := (S.ffit_iff_sat (carrier_tupleFn M b) hl hj hc' hps c.fields.length
    (Nat.le_refl _) xs hxl).mp (by simpa using hx)
  have hsat3 := (Sat.congrM' (M' := Mc M b) (fun x hx => BlockModel.Setting.hag₃₁ h2 h3 x hx)
    (S.fctx_consts hj hc' c.fields.length (Nat.le_refl _))).mpr hsat
  have e : fctx b c c.fields.length = (c.fields.map (·.ty)).reverse ++ b.params.reverse := by
    simp [fctx]
  rw [e] at hsat3
  exact (Ext.of_sat (by simp [hxl]) hsat3).2

/-- Iota for a constructor without recursive fields, any member `j` and constructor `q`, at any motives
and minors typed as `pre_facts` reads them: the recursor at the constructor is the minor applied to the
fields, in the motive at the constructor's indices. -/
theorem rec_iotaNR {j q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c) (hrf : c.recFields = [])
    {ls : List Nat} (hl : ls.length = b.recUvars) {ps mots mins : List V}
    (hP : Ext (M₃ M b) ls ((List.range b.nparams).map fun i => b.binder b.params[i]!) [] ps)
    (hT : Ext (M₃ M b) ls ((List.range b.ntypes).map b.motiveTy) (ps.reverse ++ []) mots)
    (hN : Ext (M₃ M b) ls (minorList b) ((ps ++ mots).reverse ++ []) mins)
    {fs : List V} (hfit : FFit M (blev b ls) (carrier M (blev b ls) b ps.reverse) c.fields
        ps.reverse fs) :
    (ps ++ mots ++ mins ++ c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse)) ++
        [enc (blev b ls) b q fs]).foldl app
        (M₃ M b (b.recName j) (b.recLevels.map (VLevel.eval ls))) =
      fs.foldl app (mins.getD (b.ctorBase j + q) pt) ∧
    fs.foldl app (mins.getD (b.ctorBase j + q) pt) ∈ˢ
      app ((c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))).foldl app
        (mots.getD j pt)) (enc (blev b ls) b q fs) := by
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hlb := blev_length b ls
  obtain ⟨hps, hmotl, hminl, hMot, hMin⟩ := S.pre_facts hag hM3
      (BlockModel.Setting.hctor₃ h2 h3) hP hT hN
  have hpre : Ext (M₃ M b) ls b.preTel [] (ps ++ mots ++ mins) := by
    rw [preTel_eq]
    exact Ext.append (Ext.append hP (by simpa using hT)) (by simpa using hN)
  have hiv : Ext M (blev b ls) (b.types[j]!).indices ps.reverse
      (c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))) :=
    S.ctor_result hlb hcq hps hfit
  have hK := S.hK
  have hs := S.hSmall hlb hps
  have hB := S.hBound hlb hps
  have hi := mkTower_mem_extSet M _ hiv
  have henc := enc_mem hK hs hB hj hcq hfit hi
  have hu : tagged j (mkTower (c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))))
      (enc (blev b ls) b q fs) ∈ˢ U M (blev b ls) b ps.reverse :=
    mem_unionSet.mpr ⟨j, hj, _, hi, _, henc, rfl⟩
  have hdec : Dec M (blev b ls) b ps.reverse (tagged j (mkTower (c.idx.map
      (interp M (blev b ls) · (fs.reverse ++ ps.reverse)))) (enc (blev b ls) b q fs)) (j, q, fs) :=
    ⟨_, hi, ⟨c, hcq, hfit, rfl⟩, rfl⟩
  have huq : elimLev b ls ≠ 0 → lev (blev b ls) b = 0 → HUniq M (blev b ls) b ps.reverse := by
    intro hr h0
    have hlg : b.large = true := by
      unfold elimLev at hr; revert hr; cases b.large <;> simp
    exact S.hUniq hlb hps h0 hlg
  have hcall := S.rec_call_eq h2 h3 hl hpre hps hmotl hminl hj hiv henc
  have hstep := rec_eq hK hs hB hMot hMin huq hu hdec
  have hrec := rec_mem hK hs hB hMot hMin huq hu
  unfold st at hstep
  simp only [hcq, hrf, List.map_nil, List.append_nil] at hstep
  unfold Bnd at hrec
  rw [untag_tagged] at hrec
  simp only [] at hrec
  rw [projList_mkTower _ _ (by simp only [nidx]; exact (Ext.length_eq M _ hiv))] at hrec
  rw [hcall, hstep]
  rw [hstep] at hrec
  exact ⟨rfl, hrec⟩

/-- A minor `λ fs, H` for constructor `q` of index-free member `j` (no recursive fields) lies in its minor
type at any motives and earlier minors, when `H` at fitting fields lies in the motive at the constructor
(as `dummy_minor_mem`, with the body and the motive general). -/
theorem minor_mem {j q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c) (hrf : c.recFields = [])
    (hidx : (b.types[j]!).indices = []) {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs mots mins₀ : List V} (hps : Ext M ls b.params [] ps) {d : Nat}
    (hd : b.nparams + zs.length = d) (hmotl : mots.length = b.ntypes)
    (hmin0 : mins₀.length = b.ctorBase j + q) (lv : VLevel) (H : VExpr) {mot : V}
    (hmj : mots[j]? = some mot)
    (hH : ∀ xs, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs →
      interp (M₃ M b) ls H (ps ++ zs ++ xs).reverse ∈ˢ app mot (enc ls b q xs)) :
    interp (M₃ M b) ls (Spec.lamTel (b.etaFields c d) H) (ps ++ zs).reverse ∈ˢ
      interp (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
        (b.minorTy j c (b.nparams + b.ntypes + b.ctorBase j + q)) (ps ++ mots ++ mins₀).reverse := by
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hbl : blev b (if b.large then lv.eval ls :: ls else ls) = ls := blev_rec b hl (lv.eval ls)
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hc_mem : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hcidx : c.idx = [] := by
    have := (S.ctor_idx hj hc_mem).1
    rw [hidx] at this; exact List.length_eq_zero_iff.mp this
  have hD : ps.length + (mots ++ mins₀).length = b.nparams + b.ntypes + b.ctorBase j + q := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  let D := b.nparams + b.ntypes + b.ctorBase j + q
  let nf := c.fields.length
  let Bs := (List.range nf).map fun a =>
    b.binder (place (b.nparams + a) (b.σ1 D) (D + a) (c.fields[a]!).ty)
  have hpsM : Ext (M₃ M b) ls b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mp hps
  have hpS : Sat (M₃ M b) (blev b (if b.large then lv.eval ls :: ls else ls)) b.params.reverse
      ps.reverse := by
    rw [hbl]; simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM
  have hBext : ∀ xs, Ext (M₃ M b) (if b.large then lv.eval ls :: ls else ls) Bs
      (ps ++ (mots ++ mins₀)).reverse xs ↔ Ext (M₃ M b) ls (c.fields.map (·.ty)) ps.reverse xs := by
    intro xs
    have := S.ext_fields hM3 hplen hj hc_mem (mid := mots ++ mins₀) (D := D) hD hpS xs
    rwa [hbl] at this
  have hmin_eq : b.minorTy j c D =
      Spec.forallTel Bs (.app (appN (var (D + nf) (b.nparams + j))
        (c.idx.map fun t => b.sh (place (b.nparams + nf) (b.σ1 D) (D + nf) t)))
        (appN (.const c.name b.blockLevels) (vars (D + nf) 0 b.nparams ++ vars (D + nf) D nf))) := by
    unfold SBlock.minorTy
    simp [hrf, Bs, nf]
  rw [show b.nparams + b.ntypes + b.ctorBase j + q = D from rfl, hmin_eq, interp_forallTel,
    interp_lamTel']
  have hlamEq : Soulgem.lamTel (M₃ M b) ls (b.etaFields c d) (interp (M₃ M b) ls H)
        (ps ++ zs).reverse =
      Soulgem.lamTel (M₃ M b) (if b.large then lv.eval ls :: ls else ls) Bs
        (fun ρ => interp (M₃ M b) ls H (ρ.take nf ++ (ps ++ zs).reverse))
        (ps ++ mots ++ mins₀).reverse := by
    refine lamTel_transfer (by simp [SBlock.etaFields, Bs, nf]) (fun a ha ha' ys hys => ?_)
      fun ys hys => ?_
    · have ha2 : a < nf := by simpa [Bs] using ha'
      have hya : ys.length = a := by
        rw [Ext.length_eq _ _ hys, List.length_take]; simp [Bs]; omega
      simp only [SBlock.etaFields, Bs, List.getElem_map, List.getElem_range,
        SBlock.binder, SBlock.sh, consumeAnn_instL, consumeAnn_place, SBlock.place',
        interp_instL, hbl]
      have hcl := closedN_consumeAnn _
        (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hj hc_mem ha2).1
      rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp,
        show ys.reverse ++ (ps ++ mots ++ mins₀).reverse = (ps ++ (mots ++ mins₀) ++ ys).reverse by simp,
        interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
          (fun L hL => by unfold SBlock.σ1; split <;> omega),
        interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
          (fun L hL => by unfold SBlock.σ1; split <;> omega),
        pull_σ1 b hplen (mid := zs) (by omega) a hya,
        pull_σ1 b hplen (mid := mots ++ mins₀) hD a hya]
    · have hyl : ys.length = nf := by rw [Ext.length_eq _ _ hys]; simp [Bs]
      have htk : (ys.reverse ++ (ps ++ mots ++ mins₀).reverse).take nf = ys.reverse :=
        (List.take_append_of_le_length (by simp [hyl])).trans (List.take_of_length_le (by simp [hyl]))
      rw [htk]
  rw [hlamEq]
  refine lamTel_mem_piTel fun xs hxs => ?_
  have hxl : xs.length = nf := by rw [Ext.length_eq _ _ hxs]; simp [Bs]
  have hxE : Ext (M₃ M b) ls (c.fields.map (·.ty)) ps.reverse xs :=
    (hBext xs).mp (by simpa [List.append_assoc] using hxs)
  have hsat3 : Sat (M₃ M b) ls (Setting.fctx b c c.fields.length) (xs.reverse ++ ps.reverse) := by
    have := Sat.of_ext (by simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM) hxE
    simpa [Setting.fctx] using this
  have hsatc := (Sat.congrM' (M' := Setting.Mc M b) (fun x hx => hag x hx)
    (S.fctx_consts hj hc_mem c.fields.length (Nat.le_refl _))).mp hsat3
  have hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs := by
    have := (S.ffit_iff_sat (carrier_tupleFn M b) hl hj hc_mem hps c.fields.length (Nat.le_refl _) xs
      hxl).mpr hsatc
    simpa using this
  have htk : (xs.reverse ++ (ps ++ mots ++ mins₀).reverse).take nf = xs.reverse :=
    (List.take_append_of_le_length (by simp [hxl])).trans (List.take_of_length_le (by simp [hxl]))
  have hW : (ps ++ (mots ++ mins₀) ++ xs).length = D + nf := by
    simp only [List.length_append, hplen, hmotl, hmin0, hxl, D]; omega
  have hrv : xs.reverse ++ (ps ++ mots ++ mins₀).reverse = (ps ++ (mots ++ mins₀) ++ xs).reverse := by
    simp
  simp only [htk]
  rw [hrv, hcidx]
  simp only [interp, List.map_nil, show ∀ f : VExpr, appN f [] = f from fun _ => rfl]
  rw [interp_appN, List.map_append, interp_var _ _ hW (by omega),
    interp_vars _ _ hW (by omega), interp_vars _ _ hW (by omega)]
  have e_mot : (ps ++ (mots ++ mins₀) ++ xs).getD (b.nparams + j) pt = mot := by
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
      hplen, Nat.add_sub_cancel_left, List.append_assoc, List.getElem?_append_left (by omega), hmj]
    rfl
  have e_ps : ((ps ++ (mots ++ mins₀) ++ xs).drop 0).take b.nparams = ps := by simp [hplen]
  have e_xs : ((ps ++ (mots ++ mins₀) ++ xs).drop D).take nf = xs := by
    rw [show D = (ps ++ (mots ++ mins₀)).length by simp [hplen, hmotl, hmin0, D]; omega,
      List.drop_left, ← hxl, List.take_length]
  rw [e_mot, e_ps, e_xs]
  simp only [interp, BlockModel.Setting.hctor₃ h2 h3 j hj q c hcq, hbl]
  have hpsc : Ext (Setting.Mc M b) ls b.params [] ps :=
    (Ext.congrM (M := M) (M' := Setting.Mc M b) (fun _ h => h) fun A hA =>
      (S.free₀ (S.params_consts' A hA)).mono fun _ h => h.symm).mp hps
  have hfsc : Ext (Setting.Mc M b) ls (c.fields.map (·.ty)) ps.reverse xs := by
    refine (Ext.congrM (M := M₃ M b) (M' := Setting.Mc M b) (fun x hx => hag x hx) fun A hA => ?_).mp hxE
    exact S.fctx_consts hj hc_mem c.fields.length (Nat.le_refl _) A
      (by simp only [Setting.fctx, List.take_length, List.mem_reverse, List.mem_append]; exact .inr hA)
  have hintro : (ps ++ xs).foldl app (Setting.ctorVal b (Setting.Mc M b) ls q c) = enc ls b q xs := by
    unfold Setting.ctorVal
    rw [List.foldl_append, apps_lamTel hpsc]
    simp only [List.append_nil]
    rw [apps_lamTel hfsc]
    have htk : (xs.reverse ++ ps.reverse).take nf = xs.reverse :=
      (List.take_append_of_le_length (by simp [hxl])).trans (List.take_of_length_le (by simp [hxl]))
    rw [htk, List.reverse_reverse]
  rw [hintro, show xs.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ xs).reverse by simp]
  exact hH xs hfit

/-- The recursor of member `j` at projection-shaped motives and minors (as `rec_val`): member `j`'s motive
`λ z, G` and minor `λ fs, H`, every other member's dummy motive and minors at `T`. -/
theorem rec_valM {j : Nat} {c : SCtor} (hc : EtaFacts b j c) {ls : List Nat}
    (hl : ls.length = b.uvars) {ps zs : List V} (hps : Ext M ls b.params [] ps) {d : Nat}
    (hd : b.nparams + zs.length = d) (lv : VLevel) (hlv : b.large = false → lv.eval ls = 0)
    (G H T y : VExpr) {fs : List V}
    (hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs)
    (hy : interp (M₃ M b) ls y (ps ++ zs).reverse = enc ls b 0 fs)
    (hG : ∀ z, z ∈ˢ app (carrier M ls b ps.reverse j) (mkTower []) →
      interp (M₃ M b) ls G (z :: (ps ++ zs).reverse) ∈ˢ univ (lv.eval ls))
    (hT : interp (M₃ M b) ls T (ps ++ zs).reverse ∈ˢ univ (lv.eval ls))
    (hH : ∀ fs', FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs' →
      interp (M₃ M b) ls H (ps ++ zs ++ fs').reverse ∈ˢ
        interp (M₃ M b) ls G (enc ls b 0 fs' :: (ps ++ zs).reverse)) :
    interp (M₃ M b) ls (appN (.const (b.recName j)
        (if b.large then lv :: ownLevels b.uvars else ownLevels b.uvars))
      (vars d 0 b.nparams ++ (List.range b.ntypes).map (fun k => if k = j then
          .lam (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)) G
        else b.dummyMotive k d T) ++
        (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map fun c' =>
          if k = j then Spec.lamTel (b.etaFields c d) H else b.dummyMinor c' d T) ++ [y]))
        (ps ++ zs).reverse =
      interp (M₃ M b) ls H (ps ++ zs ++ fs).reverse ∧
    interp (M₃ M b) ls H (ps ++ zs ++ fs).reverse ∈ˢ
      interp (M₃ M b) ls G (enc ls b 0 fs :: (ps ++ zs).reverse) := by
  obtain ⟨hnr, hj, hidx, hcs, -⟩ := id hc
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hc_mem : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hrf : c.recFields = [] := nonRec_recFields hnr hj hc_mem
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hown := ownLevels_eval (b := b) hl
  have hcidx : c.idx = [] := by
    have := (S.ctor_idx hj hc_mem).1
    rw [hidx] at this; exact List.length_eq_zero_iff.mp this
  obtain ⟨ls', hls'⟩ : ∃ l, l = if b.large then lv.eval ls :: ls else ls := ⟨_, rfl⟩
  have hl' : ls'.length = b.recUvars := by
    rw [hls']; unfold SBlock.recUvars; by_cases hlg : b.large = true <;> simp [hlg, hl]
  have hbl : blev b ls' = ls := by rw [hls']; exact blev_rec b hl (lv.eval ls)
  have hel : elimLev b ls' = lv.eval ls := by rw [hls']; exact elimLev_rec b lv hlv
  have hD : (ps ++ zs).length = d := by simp [hplen]; omega
  have hvars : (vars d 0 b.nparams).map (interp (M₃ M b) ls · (ps ++ zs).reverse) = ps := by
    rw [interp_vars _ _ hD (by simp [← hD, hplen])]; simp [hplen]
  have hSv : interp (M₃ M b) ls (appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars d 0 b.nparams)) (ps ++ zs).reverse = app (carrier M ls b ps.reverse j) (mkTower []) := by
    rw [interp_appN, hvars]
    simp only [interp, hown]
    exact S.type_appsAt h2 h3 hj hidx hps
  have henc : ∀ xs, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs →
      enc ls b 0 xs ∈ˢ app (carrier M ls b ps.reverse j) (mkTower []) := by
    intro xs hx
    have hi := mkTower_mem_extSet M _ (S.ctor_result hl hcq hps hx)
    have := enc_mem S.hK (S.hSmall hl hps) (S.hBound hl hps) hj hcq hx hi
    simpa [cidx, hcidx] using this
  -- the motive and minor values, as one list each
  let ev : VExpr → V := fun e => interp (M₃ M b) ls e (ps ++ zs).reverse
  let mE : Nat → VExpr := fun k => if k = j then
      .lam (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)) G
    else b.dummyMotive k d T
  let Gm : Nat → List V := fun k => (b.types[k]!).ctors.map fun c' =>
    ev (if k = j then Spec.lamTel (b.etaFields c d) H else b.dummyMinor c' d T)
  have hGl : ∀ i, (Gm i).length = (b.types[i]!).ctors.length := fun i => by
    simp only [Gm, List.length_map]
  obtain ⟨mots, hmv⟩ : ∃ m, m = (List.range b.ntypes).map fun k => ev (mE k) := ⟨_, rfl⟩
  obtain ⟨mins, hminv⟩ : ∃ m, m = (List.range b.ntypes).flatMap Gm := ⟨_, rfl⟩
  have hmotl : mots.length = b.ntypes := by simp [hmv]
  have hmotk : ∀ k, k < b.ntypes → mots[k]? = some (ev (mE k)) := by
    intro k hk; simp [hmv, hk]
  have hmotj : ev (mE j) = clam (app (carrier M ls b ps.reverse j) (mkTower []))
      (fun z => interp (M₃ M b) ls G (z :: (ps ++ zs).reverse)) := by
    simp only [ev, mE, if_pos rfl, interp]; rw [hSv]
  have hP : Ext (M₃ M b) ls' ((List.range b.nparams).map fun i => b.binder b.params[i]!) [] ps :=
    (S.ext_params hag hM3 ps).mpr (by rw [hbl]; exact hps)
  have hT' : Ext (M₃ M b) ls' ((List.range b.ntypes).map b.motiveTy) (ps.reverse ++ []) mots := by
    refine Ext.of_get (by simp [hmotl]) fun l h1 h2' => ?_
    have hl1 : l < b.ntypes := by simpa using h1
    have e : mots[l] = ev (mE l) :=
      Option.some.inj ((List.getElem?_eq_getElem h2').symm.trans (hmotk l hl1))
    have hm0 : (mots.take l).length = l := by simp [hmotl]; omega
    simp only [List.getElem_map, List.getElem_range, List.append_nil]
    rw [e]
    by_cases hlj : l = j
    · subst hlj
      rw [S.interp_motiveTy' hag (by rw [hbl]; exact hps) hl1 hm0, hbl, hel, hmotj]
      simp only [motSp, hidx, piTel, List.length_nil, List.take_zero, List.reverse_nil]
      exact clam_mem_cpi fun z hz => hG z hz
    · have := dummy_motive_mem S h2 h3 hc hl1 hlj hl hps hd hm0 lv hlv T hT
      simp only [ev, mE, if_neg hlj]
      rw [hls']; exact this
  have hN : Ext (M₃ M b) ls' (minorList b) ((ps ++ mots).reverse ++ []) mins := by
    rw [hminv]
    refine Ext.range_flatMap _ Gm fun k hk => ?_
    dsimp only
    refine Ext.of_get (by simp [Gm]) fun q h1 h2' => ?_
    have hq : q < (b.types[k]!).ctors.length := by simpa using h1
    have hcq' : (ctorsOf b k)[q]? = some (b.types[k]!).ctors[q] := List.getElem?_eq_getElem hq
    have hmin0 : ((List.range k).flatMap Gm ++ (Gm k).take q).length = b.ctorBase k + q := by
      rw [List.length_append, List.length_flatMap, List.length_take, ctorBase_eq b (Nat.le_of_lt hk),
        hGl k]
      simp only [hGl]; omega
    simp only [List.getElem_map, List.getElem_range]
    rw [show (b.types[k]!).ctors[q]! = (b.types[k]!).ctors[q] by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl,
      show ((Gm k).take q).reverse ++ (((List.range k).flatMap Gm).reverse ++
          ((ps ++ mots).reverse ++ [])) =
        (ps ++ mots ++ ((List.range k).flatMap Gm ++ (Gm k).take q)).reverse by simp]
    have e : (Gm k)[q] = ev (if k = j then Spec.lamTel (b.etaFields c d) H
        else b.dummyMinor (b.types[k]!).ctors[q] d T) := by simp [Gm]
    rw [e]
    by_cases hkj : k = j
    · subst hkj
      have hq0 : q = 0 := by
        have : (b.types[k]!).ctors.length = 1 := by
          rw [show (b.types[k]!).ctors = [c] from hcs]; rfl
        omega
      subst hq0
      have hc0 : (b.types[k]!).ctors[0] = c := by
        have := hcq'; rw [hcq] at this; exact (Option.some.inj this).symm
      rw [hc0, if_pos rfl, hls']
      refine S.minor_mem h2 h3 hcq hrf hidx hl hps hd hmotl hmin0 lv H (hmotk k hk) fun xs hx => ?_
      rw [hmotj, app_clam (henc xs hx)]
      exact hH xs hx
    · rw [if_neg hkj, hls']
      exact dummy_minor_mem S h2 h3 hc hk hkj hcq' hl hps hd hmotl hmin0 lv T
        (by rw [hmotk k hk]; simp only [ev, mE, if_neg hkj])
  have hfit' : FFit M (blev b ls') (carrier M (blev b ls') b ps.reverse) c.fields ps.reverse fs := by
    rw [hbl]; exact hfit
  obtain ⟨h1, -⟩ := S.rec_iotaNR h2 h3 hcq hrf hl' hP hT' hN hfit'
  rw [hbl, recLevels_eval _ hl', hcidx] at h1
  simp only [List.map_nil, List.append_nil, Nat.add_zero] at h1
  have hmj0 : mins.getD (b.ctorBase j) pt = ev (Spec.lamTel (b.etaFields c d) H) := by
    have hGj : Gm j = [ev (Spec.lamTel (b.etaFields c d) H)] := by
      simp only [Gm]; rw [show (b.types[j]!).ctors = [c] from hcs]; simp
    have hix : b.ctorBase j = ((List.range j).map fun i => (Gm i).length).sum + 0 := by
      rw [ctorBase_eq b (Nat.le_of_lt hj), Nat.add_zero]; simp only [hGl]
    rw [hminv, List.getD_eq_getElem?_getD, hix,
      flatMap_range_getElem? Gm hj (by rw [hGj]; simp), hGj]
    rfl
  have hval : fs.foldl app (ev (Spec.lamTel (b.etaFields c d) H)) =
      interp (M₃ M b) ls H (ps ++ zs ++ fs).reverse := by
    simp only [ev]
    rw [interp_lamTel', apps_lamTel ((S.ext_etaFields h2 h3 hj hc_mem hl hps (mid := zs)
      (by rw [hplen]; exact hd) fs).mpr (S.ffit_extAt h2 h3 hj hc_mem hl hps hfit))]
    simp
  have hm_eq : ((List.range b.ntypes).map fun k => if k = j then
        .lam (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)) G
      else b.dummyMotive k d T).map (interp (M₃ M b) ls · (ps ++ zs).reverse) = mots := by
    rw [hmv, List.map_map]; rfl
  have hn_eq : ((List.range b.ntypes).flatMap fun k => (b.types[k]!).ctors.map fun c' =>
        if k = j then Spec.lamTel (b.etaFields c d) H else b.dummyMinor c' d T).map
      (interp (M₃ M b) ls · (ps ++ zs).reverse) = mins := by
    rw [hminv, List.map_flatMap]; simp only [List.map_map]; rfl
  have hconst : interp (M₃ M b) ls (.const (b.recName j)
      (if b.large then lv :: ownLevels b.uvars else ownLevels b.uvars)) (ps ++ zs).reverse =
      M₃ M b (b.recName j) ls' := by
    rw [hls']; simp only [interp]; by_cases hlg : b.large = true <;> simp [hlg, hown]
  rw [interp_appN, List.map_append, List.map_append, List.map_append, hvars, hm_eq, hn_eq]
  simp only [List.map_cons, List.map_nil]
  rw [hy, hconst, h1, hmj0, hval]
  exact ⟨rfl, hH fs hfit⟩

/-- The projection's value (as `proj_val'`). -/
theorem projVM_val {j : Nat} {c : SCtor} (hc : EtaFacts b j c) {ls : List Nat}
    (hl : ls.length = b.uvars) {ps : List V} (hps : Ext M ls b.params [] ps) (i : Nat) :
    ∀ {d : Nat} {zs fs : List V}, b.nparams + zs.length = d →
    FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs → i < c.fields.length →
    interp (M₃ M b) ls (b.projVM j c (d + 1) (var (d + 1) d) i)
      (ps ++ zs ++ [enc ls b 0 fs]).reverse = fs.getD i pt := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro d zs fs hd hfit hi
  obtain ⟨-, hj, -, hcs, hlz⟩ := id hc
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hfl : fs.length = c.fields.length := by
    have := FFit.length_eq (M := M) (ls := ls) hfit; simpa using this
  have hcl := (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hj hc' hi).1
  have hlast : ∀ (xs : List V) (x : V), (xs ++ [x]).getD xs.length pt = x := fun xs x => by
    simp [List.getD_eq_getElem?_getD]
  let nf := c.fields.length
  let ty := (c.fields[i]!).ty
  let gF : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVM j c (d + 1 + 1) (var (d + 1 + 1) (d + 1)) (i - 1 - k)
    else var (d + 1 + 1) (b.nparams - 1 - (k - i))
  let gT : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVM j c (d + 1) (var (d + 1) d) (i - 1 - k)
    else var (d + 1) (b.nparams - 1 - (k - i))
  let F := if !c.fieldDep i then b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty else subst gF ty
  let T := if !c.fieldDep i then b.place' (b.nparams + i) (d + 1) (d + 1) ty else subst gT ty
  have hproj : b.projVM j c (d + 1) (var (d + 1) d) i =
      appN (.const (b.recName j)
        (if b.large then (c.fields[i]!).sort :: ownLevels b.uvars else ownLevels b.uvars))
        (vars (d + 1) 0 b.nparams ++ (List.range b.ntypes).map (fun k => if k = j then
            .lam (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars (d + 1) 0 b.nparams)) F
          else b.dummyMotive k (d + 1) T) ++
          (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map fun c' =>
            if k = j then Spec.lamTel (b.etaFields c (d + 1)) (var (d + 1 + nf) (d + 1 + i))
            else b.dummyMinor c' (d + 1) T) ++ [var (d + 1) d]) := by
    rw [SBlock.projVM]
  have hlen_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      fz.length = c.fields.length := fun fz hfz => by
    have := FFit.length_eq (M := M) (ls := ls) hfz; simpa using this
  have hpre_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      FFit M ls (carrier M ls b ps.reverse) (c.fields.take i) ps.reverse (fz.take i) := by
    intro fz hfz
    have hfzl := hlen_of fz hfz
    have e : c.fields = c.fields.take i ++ c.fields.drop i := (List.take_append_drop _ _).symm
    rw [e, ← List.take_append_drop i fz] at hfz
    exact ((FFit.append (by simp; omega)).mp hfz).1
  have hmem_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) ∈ˢ
        univ ((c.fields[i]!).sort.eval ls) := fun fz hfz =>
    S.field_mem_sortAt h2 h3 hj hc' hl hps hi (fs := fz.take i)
      (by rw [List.length_take, hlen_of fz hfz]; omega) (hpre_of fz hfz)
  -- field `i`'s type with earlier fields read through `projVM`, at fields `fz` behind `rest`
  have hsubv : ∀ (rest : List V) (g : Nat → VExpr) (fz : List V), fz.length = c.fields.length →
      (∀ k, k < i → interp (M₃ M b) ls (g k) (ps ++ rest).reverse = fz.getD (i - 1 - k) pt) →
      (∀ k, i ≤ k → g k = var (ps ++ rest).length (b.nparams - 1 - (k - i))) →
      b.nparams ≤ (ps ++ rest).length →
      interp (M₃ M b) ls (subst g ty) (ps ++ rest).reverse =
        interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) := by
    intro rest g fz hfzl hlt hge hn
    have hsub := interp_subst (M₃ M b) ls g ty 0 (b.nparams + i) [] (ps ++ rest).reverse
        ((fz.take i).reverse ++ ps.reverse) (by rw [Nat.zero_add]; exact hcl) rfl (fun k hk => ?_)
    · simpa using hsub
    by_cases hki : k < i
    · rw [hlt k hki, getD_append_lt (l₁ := (fz.take i).reverse) (by simp; omega),
        getD_reverse (xs := fz.take i) (by simp; omega)]
      simp only [List.length_take, hfzl, Nat.min_eq_left (Nat.le_of_lt hi),
          List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega)]
    · rw [hge k (by omega), interp_var _ _ rfl (by omega),
        getD_append_ge (l₁ := (fz.take i).reverse) (by simp; omega),
        getD_append_lt (l₁ := ps) (by omega), getD_reverse (xs := ps) (by simp; omega)]
      simp only [List.length_take, List.length_reverse, hfzl,
          Nat.min_eq_left (Nat.le_of_lt hi), hplen]
  have hFval : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      interp (M₃ M b) ls F (enc ls b 0 fz :: (ps ++ (zs ++ [enc ls b 0 fs])).reverse) =
        interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) := by
    intro fz hfz
    have hrv : enc ls b 0 fz :: (ps ++ (zs ++ [enc ls b 0 fs])).reverse =
        (ps ++ (zs ++ [enc ls b 0 fs, enc ls b 0 fz])).reverse := by simp
    rw [hrv]
    by_cases hdep : c.fieldDep i
    · have hF : F = subst gF ty := by simp only [F, hdep]; rfl
      rw [hF]
      refine hsubv _ gF fz (hlen_of fz hfz) (fun k hk => ?_) (fun k hk => ?_) (by simp [hplen])
      · have hih := ih (i - 1 - k) (by omega) (d := d + 1) (zs := zs ++ [enc ls b 0 fs]) (fs := fz)
          (by simp; omega) hfz (by omega)
        simp only [gF, dite_eq_left hk]
        rw [show ps ++ (zs ++ [enc ls b 0 fs, enc ls b 0 fz]) = ps ++ (zs ++ [enc ls b 0 fs]) ++
            [enc ls b 0 fz] by simp, hih]
      · simp only [gF, dite_eq_right (show ¬ k < i by omega)]
        congr 1; simp [hplen]; omega
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have hF : F = b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty := by simp only [F, hnd]; rfl
      rw [hF]
      exact interp_place_nodepD hnd hcl hplen (rest := zs ++ [enc ls b 0 fs, enc ls b 0 fz])
        (by simp; omega) _ (by rw [List.length_take, hlen_of fz hfz]; omega)
  have hTval : interp (M₃ M b) ls T (ps ++ (zs ++ [enc ls b 0 fs])).reverse =
      interp (M₃ M b) ls ty ((fs.take i).reverse ++ ps.reverse) := by
    by_cases hdep : c.fieldDep i
    · have hT : T = subst gT ty := by simp only [T, hdep]; rfl
      rw [hT]
      refine hsubv _ gT fs hfl (fun k hk => ?_) (fun k hk => ?_) (by simp [hplen])
      · have hih := ih (i - 1 - k) (by omega) (d := d) (zs := zs) (fs := fs) hd hfit (by omega)
        simp only [gT, dite_eq_left hk]
        rw [← List.append_assoc, hih]
      · simp only [gT, dite_eq_right (show ¬ k < i by omega)]
        congr 1; simp [hplen]; omega
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have hT : T = b.place' (b.nparams + i) (d + 1) (d + 1) ty := by simp only [T, hnd]; rfl
      rw [hT]
      exact interp_place_nodepD hnd hcl hplen (rest := zs ++ [enc ls b 0 fs]) (by simp; omega) _
        (by rw [List.length_take, hfl]; omega)
  have hlv : b.large = false → (c.fields[i]!).sort.eval ls = 0 := by
    intro hlg
    have hf : c.fields[i]! ∈ c.fields := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    rcases hlz with h | h
    · rw [hlg] at h; cases h
    · exact VLevel.eval_of_isAlwaysZero (h _ hf)
  have hval := S.rec_valM h2 h3 hc hl hps (zs := zs ++ [enc ls b 0 fs]) (d := d + 1) (by simp; omega)
    (c.fields[i]!).sort hlv F (var (d + 1 + nf) (d + 1 + i)) T (var (d + 1) d) hfit
    (by rw [← List.append_assoc,
          interp_var _ _ (by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            (by omega),
          show d = (ps ++ zs).length by simp only [List.length_append]; omega]
        exact hlast _ _)
    (fun z hz => by
      have hi0 : mkTower [] ∈ˢ Is M ls b ps.reverse j :=
        mkTower_mem_extSet M _ (by
            rw [show (b.types[j]!).indices = [] from hc.2.2.1]; exact .nil :
          Ext M ls (b.types[j]!).indices ps.reverse [])
      obtain ⟨q, c', fz, hq, hfz, -, rfl⟩ := S.mem_carrier_inv hl hps hj hi0 hz
      have hq0 : q = 0 ∧ c' = c := by
        rw [hcs] at hq
        cases q with
        | zero => simp at hq; exact ⟨rfl, hq.symm⟩
        | succ q => simp at hq
      obtain ⟨rfl, rfl⟩ := hq0
      rw [hFval fz hfz]; exact hmem_of fz hfz)
    (by rw [hTval]; exact hmem_of fs hfit)
    (fun fz hfz => by
      have hfzl := hlen_of fz hfz
      rw [interp_var _ _ (xs := ps ++ (zs ++ [enc ls b 0 fs]) ++ fz)
          (by simp [hplen, hfzl, nf]; omega)
        (by omega), hFval fz hfz]
      have hE := (S.ffit_extAt h2 h3 hj hc' hl hps hfz).get i (by simpa using hi) (by omega)
      have e1 : (ps ++ (zs ++ [enc ls b 0 fs]) ++ fz).getD (d + 1 + i) pt = fz[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hplen]; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, hplen]
        rw [show d + 1 + i - (b.nparams + (zs.length + (0 + 1))) = i by omega,
          List.getElem?_eq_getElem (show i < fz.length by omega)]
        rfl
      have e2 : (c.fields.map (·.ty))[i]'(by simpa using hi) = ty := by
        simp [ty, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [e1]; rw [e2] at hE; exact hE)
  rw [hproj, show ps ++ zs ++ [enc ls b 0 fs] = ps ++ (zs ++ [enc ls b 0 fs]) from
    List.append_assoc _ _ _, hval.1]
  rw [interp_var _ _ (xs := ps ++ (zs ++ [enc ls b 0 fs]) ++ fs)
      (by simp [hplen, hfl, nf]; omega) (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hplen]; omega),
    List.getD_eq_getElem?_getD]
  simp only [List.length_append, List.length_cons, List.length_nil, hplen]
  rw [show d + 1 + i - (b.nparams + (zs.length + (0 + 1))) = i by omega]

/-- The eta law for member `j` (as `eta_core`). -/
theorem etaM_core {j : Nat} {c : SCtor} (hc : EtaFacts b j c) {ls : List Nat}
    (hl : ls.length = b.uvars) {ws : List V}
    (hws : Ext (M₃ M b) ls (b.params ++
      [appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars b.nparams 0 b.nparams)]) [] ws) :
    interp (M₃ M b) ls (var (b.nparams + 1) b.nparams) ws.reverse =
      interp (M₃ M b) ls (appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + 1) 0 b.nparams ++ (List.range c.fields.length).map
          (b.projVM j c (b.nparams + 1) (var (b.nparams + 1) b.nparams)))) ws.reverse ∧
    interp (M₃ M b) ls (var (b.nparams + 1) b.nparams) ws.reverse ∈ˢ
      interp (M₃ M b) ls (appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars (b.nparams + 1) 0 b.nparams)) ws.reverse := by
  obtain ⟨-, hd0, hidx, hcs, -⟩ := id hc
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  obtain ⟨ps, xl, rfl, hP, hX⟩ : ∃ ps xl, ws = ps ++ xl ∧
      Ext (M₃ M b) ls b.params [] ps ∧
      Ext (M₃ M b) ls [appN (.const (b.types[j]!).name (ownLevels b.uvars))
        (vars b.nparams 0 b.nparams)] (ps.reverse ++ []) xl := by
    have h := BlockModel.Ext.split hws
    exact ⟨_, _, (List.take_append_drop _ _).symm, h.1, h.2⟩
  obtain ⟨x, hx⟩ : ∃ x, xl = [x] := by
    have := Ext.length_eq _ _ hX
    match xl, this with
    | [x], _ => exact ⟨x, rfl⟩
  subst hx
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq _ _ hP]; rfl
  have hps : Ext M ls b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mpr hP
  have hown := ownLevels_eval (b := b) hl
  have hSv : ∀ xs : List V, ∀ D, (ps ++ xs).length = D →
      interp (M₃ M b) ls (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars D 0 b.nparams))
        (ps ++ xs).reverse = app (carrier M ls b ps.reverse j) (mkTower []) := by
    intro xs D hD
    rw [interp_appN, interp_vars _ _ hD (by simp [← hD, hplen])]
    simp only [interp, hown, List.drop_zero, List.take_append_of_le_length
        (by omega : b.nparams ≤ ps.length)]
    rw [List.take_of_length_le (by omega)]
    exact S.type_appsAt h2 h3 hd0 hidx hps
  have hxS : x ∈ˢ app (carrier M ls b ps.reverse j) (mkTower []) := by
    have h := hX
    cases h with
    | cons hx _ =>
      have := hSv [] b.nparams (by simp [hplen])
      simp only [List.append_nil] at this hx
      rw [this] at hx; exact hx
  have hi0 : mkTower [] ∈ˢ Is M ls b ps.reverse j :=
    mkTower_mem_extSet M _ (by rw [hidx]; exact .nil : Ext M ls (b.types[j]!).indices ps.reverse [])
  obtain ⟨q, c', fs, hq, hfit, -, rfl⟩ := S.mem_carrier_inv hl hps hd0 hi0 hxS
  have hq0 : q = 0 ∧ c' = c := by
    rw [hcs] at hq
    cases q with
    | zero => simp at hq; exact ⟨rfl, hq.symm⟩
    | succ q => simp at hq
  obtain ⟨rfl, rfl⟩ := hq0
  have hfl : fs.length = c'.fields.length := by
    have := FFit.length_eq (M := M) (ls := ls) hfit; simpa using this
  have hW : (ps ++ [enc ls b 0 fs]).length = b.nparams + 1 := by simp [hplen]
  have hvar : interp (M₃ M b) ls (var (b.nparams + 1) b.nparams) (ps ++ [enc ls b 0 fs]).reverse =
      enc ls b 0 fs := by
    rw [interp_var _ _ hW (by omega)]; simp [List.getD_eq_getElem?_getD, hplen]
  refine ⟨?_, by rw [hvar, hSv [enc ls b 0 fs] _ hW]; exact hxS⟩
  rw [hvar, interp_appN, List.map_append, interp_vars _ _ hW (by omega)]
  have hprojs : ((List.range c'.fields.length).map (b.projVM j c' (b.nparams + 1)
      (var (b.nparams + 1) b.nparams))).map (interp (M₃ M b) ls ·
          (ps ++ [enc ls b 0 fs]).reverse) = fs := by
    apply List.ext_getElem (by simp [hfl])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hpv := S.projVM_val h2 h3 hc hl hps i (d := b.nparams) (zs := []) (by simp) hfit
      (by simpa using hi1)
    simp only [List.append_nil] at hpv
    rw [hpv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hprojs]
  have e0 : ((ps ++ [enc ls b 0 fs]).drop 0).take b.nparams = ps := by simp [hplen]
  rw [e0]
  simp only [interp, hown, BlockModel.Setting.hctor₃ h2 h3 j hd0 0 c' hcq]
  have hpsc : Ext (Mc M b) ls b.params [] ps :=
    (Ext.congrM (M := M) (M' := Mc M b) (fun _ h => h) fun A hA =>
      (S.free₀ (S.params_consts' A hA)).mono fun _ h => h.symm).mp hps
  have hc' : c' ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hfsc : Ext (Mc M b) ls (c'.fields.map (·.ty)) ps.reverse fs := by
    refine (Ext.congrM (M := M₃ M b) (M' := Mc M b) (fun x hx => hag x hx) fun A hA => ?_).mp
      (S.ffit_extAt h2 h3 hd0 hc' hl hps hfit)
    exact S.fctx_consts hd0 hc' c'.fields.length (Nat.le_refl _) A
      (by simp only [fctx, List.take_length, List.mem_reverse, List.mem_append]; exact .inr hA)
  show enc ls b 0 fs = (ps ++ fs).foldl app (ctorVal b (Mc M b) ls 0 c')
  unfold ctorVal
  rw [List.foldl_append, apps_lamTel hpsc]
  simp only [List.append_nil]
  rw [apps_lamTel hfsc]
  have htk : (fs.reverse ++ ps.reverse).take c'.fields.length = fs.reverse :=
    (List.take_append_of_le_length (by simp [hfl])).trans (List.take_of_length_le (by simp [hfl]))
  rw [htk, List.reverse_reverse]

/-- Member `k`'s dummy motive under `d` binders is scoped when `T` is. -/
theorem dummyMotive_scoped {k : Nat} (hk : k < b.ntypes) {d : Nat} (hd : b.nparams ≤ d) {T : VExpr}
    (hT : Scoped (Dom env₃) d T) : Scoped (Dom env₃) d (b.dummyMotive k d T) := by
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  unfold SBlock.dummyMotive
  dsimp only
  refine Scoped.lamTel (fun a ha => ?_) ?_
  · by_cases ham : a < (b.types[k]!).indices.length
    · rw [List.getElem_append_left (by simpa using ham)]
      simp only [List.getElem_map, List.getElem_range, SBlock.place']
      exact Scoped.place (σ := b.σ1 d) (d := d + a) (S.index_scoped (P := Dom env₃) hle hk ham)
        (fun L hL => by unfold SBlock.σ1; split <;> omega)
    · have hm : a = (b.types[k]!).indices.length := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
          List.length_nil] at ha
        omega
      subst hm
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
      exact Scoped.appN (Scoped.const (hle _ (S.type_dom hk))) fun a ha =>
        (List.mem_append.mp ha).elim (Scoped.vars (by omega) a) (Scoped.vars (by omega) a)
  · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]
    exact Scoped.forallE ⟨hT.1.liftN.mono (by omega), constsIn_liftN.mpr hT.2⟩
      ⟨hT.1.liftN.mono (by omega), constsIn_liftN.mpr hT.2⟩

/-- A dummy minor under `d` binders is scoped when `T` is. -/
theorem dummyMinor_scoped {k : Nat} (hk : k < b.ntypes) {c' : SCtor} (hc' : c' ∈ (b.types[k]!).ctors)
    {d : Nat} (hd : b.nparams ≤ d) {T : VExpr} (hT : Scoped (Dom env₃) d T) :
    Scoped (Dom env₃) d (b.dummyMinor c' d T) := by
  unfold SBlock.dummyMinor
  refine Scoped.lamTel (S.etaFields_scoped h2 h3 hk hc' hd) ?_
  have hl : (b.etaFields c' d).length = c'.fields.length := by simp [SBlock.etaFields]
  rw [hl]
  exact Scoped.lam ⟨hT.1.liftN, constsIn_liftN.mpr hT.2⟩ ⟨show 0 < _ by omega, trivial⟩

/-- Member `j`'s projections are scoped (as `projV_scoped'`). -/
theorem projVM_scoped' {j : Nat} {c : SCtor} (hc : EtaFacts b j c) (i : Nat) :
    ∀ {d : Nat}, b.nparams ≤ d → i < c.fields.length →
    Scoped (Dom env₃) (d + 1) (b.projVM j c (d + 1) (var (d + 1) d) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro d hdn hi
  obtain ⟨-, hj, -, hcs, -⟩ := id hc
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hTd : Dom env₃ (b.types[j]!).name := hle _ (S.type_dom hj)
  have hR : Dom env₃ (b.recName j) :=
    BlockModel.Setting.rec_dom h3 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hfs : Scoped (Dom env₃) (b.nparams + i) (c.fields[i]!).ty :=
    S.field_scoped (P := Dom env₃) hle hj hc' hi
  have hS : ∀ d, b.nparams ≤ d → Scoped (Dom env₃) d
      (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)) :=
    fun d hd => Scoped.appN (Scoped.const hTd) (Scoped.vars (by omega))
  have hEFl : ∀ d, (b.etaFields c d).length = c.fields.length := by simp [SBlock.etaFields]
  let nf := c.fields.length
  let ty := (c.fields[i]!).ty
  have hsubS : ∀ (D : Nat) (g : Nat → VExpr), b.nparams + 1 ≤ D →
      (∀ k, k < i → Scoped (Dom env₃) D (g k)) →
      (∀ k, ¬ k < i → g k = var D (b.nparams - 1 - (k - i))) → Scoped (Dom env₃) D (subst g ty) := by
    intro D g hD hlt hge
    have hg : ∀ k, Scoped (Dom env₃) D (g k) := fun k =>
      if hki : k < i then hlt k hki else by rw [hge k hki]; exact Scoped.var (by omega)
    refine ⟨?_, Nested.constsIn_subst (fun k => (hg k).2) hfs.2⟩
    have := Nested.closedN_subst (f := g) (N := b.nparams + i) (n := D) (fun k _ => (hg k).1)
      (e := ty) (k := 0) (by rw [Nat.zero_add]; exact hfs.1)
    simpa using this
  let gF : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVM j c (d + 1 + 1) (var (d + 1 + 1) (d + 1)) (i - 1 - k)
    else var (d + 1 + 1) (b.nparams - 1 - (k - i))
  let gT : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVM j c (d + 1) (var (d + 1) d) (i - 1 - k)
    else var (d + 1) (b.nparams - 1 - (k - i))
  let F := if !c.fieldDep i then b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty else subst gF ty
  let T := if !c.fieldDep i then b.place' (b.nparams + i) (d + 1) (d + 1) ty else subst gT ty
  have hproj : b.projVM j c (d + 1) (var (d + 1) d) i =
      appN (.const (b.recName j)
        (if b.large then (c.fields[i]!).sort :: ownLevels b.uvars else ownLevels b.uvars))
        (vars (d + 1) 0 b.nparams ++ (List.range b.ntypes).map (fun k => if k = j then
            .lam (appN (.const (b.types[j]!).name (ownLevels b.uvars)) (vars (d + 1) 0 b.nparams)) F
          else b.dummyMotive k (d + 1) T) ++
          (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map fun c' =>
            if k = j then Spec.lamTel (b.etaFields c (d + 1)) (var (d + 1 + nf) (d + 1 + i))
            else b.dummyMinor c' (d + 1) T) ++ [var (d + 1) d]) := by
    rw [SBlock.projVM]
  have hTs : Scoped (Dom env₃) (d + 1) T := by
    by_cases hdep : c.fieldDep i
    · have e : T = subst gT ty := by simp only [T, hdep]; rfl
      rw [e]
      exact hsubS (d + 1) gT (by omega)
        (fun k hk => by simp only [gT, dite_eq_left hk]; exact ih (i - 1 - k) (by omega) hdn (by omega))
        (fun k hk => by simp only [gT, dite_eq_right hk])
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have e : T = b.place' (b.nparams + i) (d + 1) (d + 1) ty := by simp only [T, hnd]; rfl
      rw [e]
      exact scoped_place_any hfs (by omega)
  have hFs : Scoped (Dom env₃) (d + 1 + 1) F := by
    by_cases hdep : c.fieldDep i
    · have e : F = subst gF ty := by simp only [F, hdep]; rfl
      rw [e]
      exact hsubS (d + 1 + 1) gF (by omega)
        (fun k hk => by
          simp only [gF, dite_eq_left hk]; exact ih (i - 1 - k) (by omega) (by omega) (by omega))
        (fun k hk => by simp only [gF, dite_eq_right hk])
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have e : F = b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty := by simp only [F, hnd]; rfl
      rw [e]
      exact scoped_place_any hfs (by omega)
  rw [hproj]
  refine Scoped.appN (Scoped.const hR) fun a ha => ?_
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with ((ha | ha) | ha) | rfl
  · exact Scoped.vars (by omega) a ha
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hk' := List.mem_range.mp hk
    by_cases hkj : k = j
    · simp only [hkj, ite_true]; exact Scoped.lam (hS _ (by omega)) hFs
    · simp only [hkj, ite_false]; exact S.dummyMotive_scoped h2 h3 hk' (by omega) hTs
  · obtain ⟨k, hk, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨c', hc'', rfl⟩ := List.mem_map.mp ha
    have hk' := List.mem_range.mp hk
    by_cases hkj : k = j
    · simp only [hkj, ite_true]
      refine Scoped.lamTel (S.etaFields_scoped h2 h3 hj hc' (by omega)) ?_
      rw [hEFl]; exact Scoped.var (by omega)
    · simp only [hkj, ite_false]; exact S.dummyMinor_scoped h2 h3 hk' hc'' (by omega) hTs
  · exact Scoped.var (by omega)

/-- Scoping of the rule (as `etaRule_scoped`). -/
theorem ruleM_scoped {j : Nat} {c : SCtor} (hc : EtaFacts b j c) :
    Scoped (Dom env₃) 0 (ruleM b j c).lhs ∧ Scoped (Dom env₃) 0 (ruleM b j c).rhs ∧
      Scoped (Dom env₃) 0 (ruleM b j c).type := by
  obtain ⟨-, hj, -, hcs, -⟩ := id hc
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hD := S.telS_scoped h2 h3 hj
  have hDl : (b.params ++ [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars b.nparams 0 b.nparams)]).length = b.nparams + 1 := by simp; rfl
  have hC : Dom env₃ c.name := by
    have := BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq)
    exact Dom.mono (addFold_spec h3).2.2.1 this
  refine ⟨Scoped.lamTel hD (by rw [hDl, Nat.zero_add]; exact Scoped.var (by omega)),
    Scoped.lamTel hD ?_, Scoped.forallTel hD ?_⟩
  · rw [hDl, Nat.zero_add]
    refine Scoped.appN (Scoped.const hC) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact Scoped.vars (by omega) a ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact S.projVM_scoped' h2 h3 hc i (Nat.le_refl _) (List.mem_range.mp hi)
  · rw [hDl, Nat.zero_add]
    exact Scoped.appN (Scoped.const (hle _ (S.type_dom hj))) (Scoped.vars (by omega))

/-- The rule's law (as `eta_law`). -/
theorem ruleM_law {j : Nat} {c : SCtor} (hc : EtaFacts b j c) {ls : List Nat}
    (hl : ls.length = (ruleM b j c).uvars) (ρ : List V) :
    interp (M₃ M b) ls (ruleM b j c).lhs ρ = interp (M₃ M b) ls (ruleM b j c).rhs ρ ∧
      interp (M₃ M b) ls (ruleM b j c).lhs ρ ∈ˢ interp (M₃ M b) ls (ruleM b j c).type ρ := by
  obtain ⟨hlS, hrS, htS⟩ := S.ruleM_scoped h2 h3 hc
  rw [interp_closed (M₃ M b) ls hlS.1 ρ, interp_closed (M₃ M b) ls hrS.1 ρ,
    interp_closed (M₃ M b) ls htS.1 ρ]
  simp only [ruleM] at hl ⊢
  rw [interp_lamTel', interp_lamTel', interp_forallTel]
  refine ⟨lamTel_congr fun ws hws => ?_, lamTel_mem_piTel fun ws hws => ?_⟩
  · have := (S.etaM_core h2 h3 hc hl hws).1; simpa using this
  · have := (S.etaM_core h2 h3 hc hl hws).2; simpa using this

/-- Every eta rule of the block is scoped and valid. -/
theorem etaRules_good {r : VDefEq} (hr : r ∈ b.etaRules) :
    (Scoped (Dom env₃) 0 r.lhs ∧ Scoped (Dom env₃) 0 r.rhs ∧ Scoped (Dom env₃) 0 r.type) ∧
    ∀ {ls : List Nat}, ls.length = r.uvars → ∀ ρ : List V,
      interp (M₃ M b) ls r.lhs ρ = interp (M₃ M b) ls r.rhs ρ ∧
        interp (M₃ M b) ls r.lhs ρ ∈ˢ interp (M₃ M b) ls r.type ρ := by
  unfold SBlock.etaRules at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · cases h : b.etaCtor? with
      | none => simp [SBlock.etaRuleS, h] at hr
      | some c =>
        rw [etaRuleS_eq h, Option.toList_some, List.mem_singleton] at hr
        subst hr
        exact ⟨S.ruleM_scoped h2 h3 (etaCtor_etaFacts h), fun hl ρ => S.ruleM_law h2 h3 (etaCtor_etaFacts h) hl ρ⟩
    · have hr' : b.etaRule = some r := by
        cases h : b.etaRule with
        | none => simp [h] at hr
        | some r' => simp [h] at hr; rw [hr]
      exact ⟨S.etaRule_scoped h2 h3 hr', fun hl ρ => S.eta_law h2 h3 hr' hl ρ⟩
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hr
    cases h : b.etaCtorM? j with
    | none => simp [SBlock.etaRuleM, h] at hj
    | some c =>
      rw [etaRuleM_eq h, Option.some.injEq] at hj
      subst hj
      exact ⟨S.ruleM_scoped h2 h3 (etaCtorM_spec h), fun hl ρ => S.ruleM_law h2 h3 (etaCtorM_spec h) hl ρ⟩

end Setting

namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S

/-- The plain step's eta (`Admits.model`'s plain case): every rule of `etaRules` in turn. -/
theorem eta_model {env' : VEnv} (hadd : b.add env = some env') (hM' : IsModel (M₃ M b) env')
    (hG' : Good env') : IsModel (M₃ M b) (b.addEta env') ∧ Good (b.addEta env') := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  have he : e₁ = env₁ := by rw [S.hwt] at h1; exact (Option.some.inj h1).symm
  subst he
  unfold SBlock.addEta
  have hfold : ∀ (rs : List VDefEq) (E : VEnv), (∀ r ∈ rs, r ∈ b.etaRules) →
      (∀ x, Dom e₃ x → Dom E x) → IsModel (M₃ M b) E → Good E →
      IsModel (M₃ M b) (rs.foldl VEnv.addDefEq E) ∧ Good (rs.foldl VEnv.addDefEq E) := by
    intro rs
    induction rs with
    | nil => intro E _ _ hM hG; exact ⟨hM, hG⟩
    | cons r rs ih =>
      intro E hrs hD hM hG
      obtain ⟨⟨hlS, hrS, htS⟩, hlaw⟩ := S.etaRules_good h2 h3 (hrs r (List.mem_cons_self ..))
      have hP : ∀ {e : VExpr}, Scoped (Dom e₃) 0 e → Scoped (Dom E) 0 e :=
        fun h => ⟨h.1, h.2.mono fun _ hx => hD _ hx⟩
      have hle : E ≤ E.addDefEq r := foldl_addDefEq_le [r] E
      exact ih (E.addDefEq r) (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
        (fun x hx => Dom.mono hle (hD x hx)) (IsModel.addDefEq hM fun ls hl ρ => hlaw hl ρ)
        (Good.addDefEq hG (hP hlS) (hP hrS) (hP htS))
  exact hfold b.etaRules _ (fun _ h => h) (fun x hx => dom_iotaFold.mpr hx) hM' hG'

end Setting
end BlockModel
end Soulgem
