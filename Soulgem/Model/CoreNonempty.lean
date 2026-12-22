module

public import Soulgem.Spec.CoreBlock
public import Soulgem.Model.EtaProjCore
public import Soulgem.Model.CoreBase438
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # `Nonempty`'s record: Core's model is the canonical one -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel Core

universe u
variable {V : Type u} [SetTheory V]


theorem nb_lev (ls : List Nat) : lev ls nonemptyBlock = 0 := rfl

theorem nb_HK : HK nonemptyBlock := by
  intro m hm c hc f hf xs k idx hcert
  have hm0 : m = 0 := by simp [nonemptyBlock, SBlock.ntypes] at hm; omega
  subst hm0
  simp only [ctorsOf, nonemptyBlock, List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  subst hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  cases hcert

/-! ## The block is well formed over the empty environment -/

/-- The empty environment with `Nonempty`'s type former. -/
def nbEnv₁ : VEnv where
  constants n := if `Nonempty = n then some { uvars := 1, type := .forallE (.sort (.param 0)) (.sort .zero) }
    else none
  defeqs _ := False

theorem nb_withTypes : nonemptyBlock.withTypes VEnv.empty = some nbEnv₁ := by
  simp only [SBlock.withTypes, nonemptyBlock, List.foldlM, VEnv.addConst, VEnv.empty, nbEnv₁]; rfl

theorem nb_WF : nonemptyBlock.WF VEnv.empty := by
  have hu : VLevel.WF 1 (.param 0) := by decide
  have hS (Γ : List VExpr) : VEnv.empty.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF hu hu (funext fun _ => rfl)
  refine ⟨?_, trivial, ?_, ?_, ?_⟩
  · refine ⟨by simp [nonemptyBlock], by decide, ?_⟩
    intro j hj c hc
    have hj0 : j = 0 := by simp [nonemptyBlock, SBlock.ntypes] at hj; omega
    subst hj0
    simp only [nonemptyBlock, List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine ⟨by decide, by decide, by simp, by decide, ?_⟩
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
    show mentions _ _ = false; decide
  · intro i hi
    have hi0 : i = 0 := by simp [nonemptyBlock, SBlock.nparams] at hi; omega
    subst hi0
    exact ⟨⟨_, hS []⟩, ⟨_, hS []⟩⟩
  · intro t ht
    simp only [nonemptyBlock, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨fun a ha => by simp at ha, ⟨.imax (.succ (.param 0)) (.succ .zero),
      .forallEDF (hS []) (.sortDF trivial trivial rfl)⟩⟩
  · refine ⟨_, nb_withTypes, ?_⟩
    intro j hj c hc
    have hj0 : j = 0 := by simp [nonemptyBlock, SBlock.ntypes] at hj; omega
    subst hj0
    simp only [nonemptyBlock, List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    have hS1 (Γ : List VExpr) : nbEnv₁.HasType 1 Γ (.sort (.param 0)) (.sort (.succ (.param 0))) :=
      .sortDF hu hu (funext fun _ => rfl)
    have hv0 (Γ : List VExpr) : nbEnv₁.HasType 1 (.sort (.param 0) :: Γ) (.bvar 0) (.sort (.param 0)) :=
      .bvar .zero
    have hN : nbEnv₁.HasType 1 [.bvar 0, .sort (.param 0)]
        (.app (.const `Nonempty [.param 0]) (.bvar 1)) (.sort .zero) := by
      have hc : nbEnv₁.HasType 1 [.bvar 0, .sort (.param 0)] (.const `Nonempty [.param 0])
          (.forallE (.sort (.param 0)) (.sort .zero)) :=
        .constDF (ci := ⟨1, .forallE (.sort (.param 0)) (.sort .zero)⟩) (by simp [nbEnv₁])
          (by simp [hu]) (by simp [hu]) rfl (.cons (VLevel.equiv_def'.2 rfl) .nil)
      exact .appDF hc (.bvar (.succ .zero))
    refine ⟨⟨_, .forallEDF (hS1 []) (.forallEDF (hv0 []) hN)⟩, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp [nonemptyBlock, SBlock.nparams] at hi; omega
      subst hi0
      exact ⟨_, hS1 []⟩
    · intro l hl; simp at hl
    · intro a ha
      have ha0 : a = 0 := by simp at ha; omega
      subst ha0
      exact ⟨hv0 [], ⟨_, hv0 []⟩, Or.inl rfl, ⟨_, hv0 []⟩⟩

/-! ## The three values -/

section
variable (MJ : CInterp V)

theorem nb_ctorVal (M' : CInterp V) (ls : List Nat) (q : Nat) (c : SCtor) :
    Setting.ctorVal nonemptyBlock M' ls q c = pt := by
  unfold Setting.ctorVal
  have e : ∀ fs : List V, enc ls nonemptyBlock q fs = pt := fun _ => by
    unfold enc; exact ite_eq_left (nb_lev ls)
  simp only [e, lamTel_pt]

theorem nb_carrier (ls : List Nat) (α : V) :
    app (carrier MJ ls nonemptyBlock [α] 0) (mkTower []) = truthVal (∃ x, x ∈ˢ α) := by
  have hi : (mkTower [] : V) ∈ˢ Is MJ ls nonemptyBlock [α] 0 := (mem_extSet MJ ls).mpr ⟨[], .nil, rfl⟩
  rw [app_carrier nb_HK (fun h => absurd (nb_lev ls) h) (fun h => absurd (nb_lev ls) h)
    (by decide) hi]
  refine SetTheory.ext fun z => ?_
  rw [mem_fib_zero (nb_lev ls), mem_truthVal]
  constructor
  · rintro ⟨rfl, q, fs, c, hc, hf, -⟩
    refine ⟨?_, rfl⟩
    match q, hc with
    | 0, hc =>
      simp only [ctorsOf, nonemptyBlock, List.getElem!_cons_zero, List.getElem?_cons_zero,
        Option.some.injEq] at hc
      subst hc
      cases hf with
      | cons hx _ => exact ⟨_, hx⟩
    | q + 1, hc => simp [ctorsOf, nonemptyBlock] at hc
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨rfl, 0, [x], _, rfl, .cons hx .nil, rfl⟩

theorem coreM_Nonempty_canon :
    coreM (V := V) `Nonempty = M₁ MJ nonemptyBlock (carrierFn MJ nonemptyBlock) `Nonempty := by
  funext ls
  refine (coreM_Nonempty ls).trans ?_
  refine Eq.trans ?_ (M₁_type (M := MJ) (C := carrierFn MJ nonemptyBlock) (by decide) (j := 0) (by decide) ls).symm
  unfold former
  rw [lamTel_congrM (M' := MJ) (fun A hA => by simp [Nonempty_tel] at hA; subst hA; trivial)]
  refine lamTel_congr fun xs hxs => ?_
  obtain ⟨α, _, rfl, -, rfl⟩ := by simpa only [Nonempty_tel, Ext_cons_iff, Ext_nil_iff] using hxs
  simp only [carrierFn, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  exact (nb_carrier MJ ls α).symm

theorem coreM_intro_canon :
    coreM (V := V) `Nonempty.intro = M₂ MJ nonemptyBlock `Nonempty.intro := by
  funext ls
  rw [coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    M₂_ctor (M := MJ) (b := nonemptyBlock) (by decide) (j := 0) (q := 0) rfl]
  exact (nb_ctorVal _ ls 0 _).symm

theorem isModel_empty : IsModel MJ VEnv.empty := ⟨fun h => (nomatch h), fun h => (h : False).elim⟩

theorem good_empty : Good VEnv.empty :=
  ⟨⟨fun h => (nomatch h), fun h => (h : False).elim⟩, ⟨fun h => (nomatch h), fun h => (h : False).elim⟩⟩

theorem nb_setting : Setting MJ VEnv.empty nbEnv₁ nonemptyBlock :=
  ⟨isModel_empty MJ, good_empty, nb_WF, nb_withTypes⟩

theorem nb_recType : nonemptyBlock.recType kp 0 = Spec.forallTel Nonempty_rec_tel Nonempty_rec_res := by
  rcases kp with ⟨_, _, _, _, _, _, _ | _⟩ <;> rfl

theorem coreM_rec_canon :
    coreM (V := V) `Nonempty.rec = M₃ kp MJ nonemptyBlock `Nonempty.rec := by
  funext ls
  have S := nb_setting MJ
  obtain ⟨e₂, h2⟩ : ∃ e₂, addFold nbEnv₁ (ctorConsts nonemptyBlock) = some e₂ :=
    ⟨_, by simp only [addFold, ctorConsts, SBlock.ctors, nonemptyBlock, List.flatMap,
      VEnv.addConst, nbEnv₁]; rfl⟩
  rw [coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    show (`Nonempty.rec : Name) = nonemptyBlock.recName 0 from rfl,
    M₃_rec (by decide) (by decide : 0 < nonemptyBlock.ntypes)]
  have hmem := S.rec_typed (kp := kp) (BlockModel.Setting.hag₂ h2) (S.model₂₁ h2) (BlockModel.Setting.hctor₂ h2) ls
    (by decide : 0 < nonemptyBlock.ntypes)
  rw [nb_recType] at hmem
  refine (eq_pt_of_mem_forallTel (fun xs hxs y hy => ?_) hmem).symm
  obtain ⟨α, _, rfl, hα, mot, _, rfl, hmot, mn, _, rfl, -, t, _, rfl, ht, rfl⟩ := by
    simpa only [Nonempty_rec_tel, Ext_cons_iff, Ext_nil_iff] using hxs
  vsimp at hmot ht hy
  vsimp [Nonempty_rec_res] at hy
  exact mem_univ_zero (app_mem_cpi hmot ht) hy

end

theorem M₃_coreM_nb : M₃ kp (coreM (V := V)) nonemptyBlock = coreM := by
  funext c
  by_cases h1 : c = `Nonempty.rec
  · subst h1; exact (coreM_rec_canon (coreM (V := V))).symm
  rw [M₃_other (x := c) (by simpa [SBlock.ntypes, nonemptyBlock, SBlock.recName] using h1)]
  by_cases h2 : c = `Nonempty.intro
  · subst h2; exact (coreM_intro_canon (coreM (V := V))).symm
  rw [M₂_other (x := c) (by simpa [SBlock.ctors, nonemptyBlock] using h2)]
  by_cases h3 : c = `Nonempty
  · subst h3; exact (coreM_Nonempty_canon (coreM (V := V))).symm
  exact M₁_other (by simpa [SBlock.names, nonemptyBlock] using h3)

theorem _root_.Soulgem.Core.nonemptyIn_coreEnv436 : NonemptyIn KProfile.k436 coreEnv := by
  obtain ⟨e, he⟩ : ∃ e, nonemptyBlock.add KProfile.k436 VEnv.empty = some e := ⟨_, rfl⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec he
  rw [withTypes_eq] at h1
  have hi : iotaFold KProfile.k436 nonemptyBlock e₃ = e₃.addDefEq (nonemptyBlock.iota KProfile.k436 0 0) := rfl
  rw [hi]
  refine ⟨fun {c ci} hc => ?_, fun {d} hd => ?_⟩
  · rcases (addFold_spec h3).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show recConsts KProfile.k436 nonemptyBlock = [(nonemptyBlock.recName 0,
        { uvars := (nonemptyBlock.recUvars KProfile.k436), type := nonemptyBlock.recType KProfile.k436 0 })] from rfl,
        List.mem_singleton] at hx
      subst hx
      rw [nb_recType]; rfl
    rcases (addFold_spec h2).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show ctorConsts nonemptyBlock = [(`Nonempty.intro,
        { uvars := 1, type := Nonempty_intro_ty })] from rfl, List.mem_singleton] at hx
      subst hx; rfl
    rcases (addFold_spec h1).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show typeConsts nonemptyBlock = [(`Nonempty, { uvars := 1, type := Nonempty_ty })] from rfl,
        List.mem_singleton] at hx
      subst hx; rfl
    · exact (nomatch hc)
  · rcases hd with rfl | hd
    · have : nonemptyBlock.iota KProfile.k436 0 0 = Nonempty_rec_iota0 := by first | decide | rfl
      rw [this]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [(addFold_spec h3).2.1, (addFold_spec h2).2.1, (addFold_spec h1).2.1] at hd
      exact hd.elim

theorem _root_.Soulgem.Core.nonemptyIn_coreEnv438 : NonemptyIn KProfile.k436 coreEnv438 := by
  obtain ⟨e, he⟩ : ∃ e, nonemptyBlock.add KProfile.k436 VEnv.empty = some e := ⟨_, rfl⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec he
  rw [withTypes_eq] at h1
  have hi : iotaFold KProfile.k436 nonemptyBlock e₃ = e₃.addDefEq (nonemptyBlock.iota KProfile.k436 0 0) := rfl
  rw [hi]
  refine ⟨fun {c ci} hc => ?_, fun {d} hd => ?_⟩
  · rcases (addFold_spec h3).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show recConsts KProfile.k436 nonemptyBlock = [(nonemptyBlock.recName 0,
        { uvars := (nonemptyBlock.recUvars KProfile.k436), type := nonemptyBlock.recType KProfile.k436 0 })] from rfl,
        List.mem_singleton] at hx
      subst hx
      rw [nb_recType]; rfl
    rcases (addFold_spec h2).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show ctorConsts nonemptyBlock = [(`Nonempty.intro,
        { uvars := 1, type := Nonempty_intro_ty })] from rfl, List.mem_singleton] at hx
      subst hx; rfl
    rcases (addFold_spec h1).2.2.2.1 c ci hc with ⟨x, hx, rfl, rfl⟩ | hc
    · rw [show typeConsts nonemptyBlock = [(`Nonempty, { uvars := 1, type := Nonempty_ty })] from rfl,
        List.mem_singleton] at hx
      subst hx; rfl
    · exact (nomatch hc)
  · rcases hd with rfl | hd
    · have : nonemptyBlock.iota KProfile.k436 0 0 = Nonempty_rec_iota0 := by first | decide | rfl
      rw [this]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [(addFold_spec h3).2.1, (addFold_spec h2).2.1, (addFold_spec h1).2.1] at hd
      exact hd.elim

theorem nonemptyIn_consts436 {env : VEnv} (h : NonemptyIn KProfile.k436 env) :
    env.constants `Nonempty = some { uvars := 1, type := Nonempty_ty } ∧
      env.constants `Nonempty.intro = some { uvars := 1, type := Nonempty_intro_ty } ∧
      env.constants `Nonempty.rec = some { uvars := 1, type := Nonempty_rec_ty } := by
  obtain ⟨e, he, hle⟩ := h
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec he
  rw [withTypes_eq] at h1
  have l3 : ∀ {c ci}, e₃.constants c = some ci → env.constants c = some ci := fun hc =>
    hle.1 ((le_iotaFold nonemptyBlock e₃).1 hc)
  have l2 : ∀ {c ci}, e₂.constants c = some ci → env.constants c = some ci := fun hc =>
    l3 ((addFold_spec h3).2.2.1.1 hc)
  have l1 : ∀ {c ci}, e₁.constants c = some ci → env.constants c = some ci := fun hc =>
    l2 ((addFold_spec h2).2.2.1.1 hc)
  have hr := addFold_get h3 (x := (nonemptyBlock.recName 0,
    { uvars := nonemptyBlock.recUvars KProfile.k436, type := nonemptyBlock.recType KProfile.k436 0 })) (List.mem_singleton_self _)
  rw [nb_recType] at hr
  have hr' : e₃.constants `Nonempty.rec = some { uvars := 1, type := Nonempty_rec_ty } := by
    rw [Nonempty_rec_ty_eq]; exact hr
  exact ⟨l1 (addFold_get h1 (x := (`Nonempty, { uvars := 1, type := Nonempty_ty })) (List.mem_singleton_self _)),
    l2 (addFold_get h2 (x := (`Nonempty.intro, { uvars := 1, type := Nonempty_intro_ty }))
      (List.mem_singleton_self _)), l3 hr'⟩

theorem _root_.Soulgem.Core.nonemptyBlock_add (kp : KProfile) :
    nonemptyBlock.add kp = nonemptyBlock.add .k436 := by
  rcases kp with ⟨_, _, _, _, _, _, _ | _⟩ <;> rfl

theorem _root_.Soulgem.Core.nonemptyIn_k436 {env : VEnv} : NonemptyIn kp env ↔ NonemptyIn .k436 env := by
  unfold NonemptyIn; rw [Core.nonemptyBlock_add]

theorem _root_.Soulgem.Core.nonemptyIn_coreEnv : NonemptyIn kp coreEnv :=
  Core.nonemptyIn_k436.mpr Core.nonemptyIn_coreEnv436

theorem _root_.Soulgem.Core.nonemptyIn_coreEnvK (p : KProfile) : NonemptyIn kp (coreEnvK p) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact Core.nonemptyIn_coreEnv
  · exact Core.nonemptyIn_k436.mpr Core.nonemptyIn_coreEnv438

theorem nonemptyIn_consts {env : VEnv} (h : NonemptyIn kp env) :
    env.constants `Nonempty = some { uvars := 1, type := Nonempty_ty } ∧
      env.constants `Nonempty.intro = some { uvars := 1, type := Nonempty_intro_ty } ∧
      env.constants `Nonempty.rec = some { uvars := 1, type := Nonempty_rec_ty } :=
  nonemptyIn_consts436 (Core.nonemptyIn_k436.mp h)

theorem valid_nonempty_canon {M : CInterp V} {env : VEnv} (hM : IsModel M env)
    (hN : env.constants `Nonempty = some { uvars := 1, type := Nonempty_ty })
    (hI : env.constants `Nonempty.intro = some { uvars := 1, type := Nonempty_intro_ty })
    (hR : env.constants `Nonempty.rec = some { uvars := 1, type := Nonempty_rec_ty }) (u : Nat) :
    M `Nonempty [u] = coreM `Nonempty [u] ∧ M `Nonempty.intro [u] = coreM `Nonempty.intro [u] ∧
      M `Nonempty.rec [u] = coreM `Nonempty.rec [u] := by
  have mN : M `Nonempty [u] ∈ˢ cpi (univ u) (fun _ => (univ 0 : V)) := by
    have := hM.const hN [u] rfl []
    simpa [Nonempty_ty, interp, VLevel.eval] using this
  have hT : ∀ α, α ∈ˢ (univ u : V) → app (M `Nonempty [u]) α ∈ˢ (univ 0 : V) :=
    fun α hα => app_mem_cpi mN hα
  have mI := hM.const hI [u] rfl []
  rw [Nonempty_intro_ty_eq] at mI
  replace mI : M `Nonempty.intro [u] ∈ˢ interp M [u] (Spec.forallTel Nonempty_intro_tel Nonempty_intro_res) [] := mI
  have mR := hM.const hR [u] rfl []
  rw [Nonempty_rec_ty_eq] at mR
  replace mR : M `Nonempty.rec [u] ∈ˢ interp M [u] (Spec.forallTel Nonempty_rec_tel Nonempty_rec_res) [] := mR
  have hIpt : M `Nonempty.intro [u] = pt := by
    refine eq_pt_of_mem_forallTel (fun xs hxs y hy => ?_) mI
    obtain ⟨α, _, rfl, hα, a, _, rfl, ha, rfl⟩ := by
      simpa only [Nonempty_intro_tel, Ext_cons_iff, Ext_nil_iff] using hxs
    vsimp at hα ha
    vsimp [Nonempty_intro_res] at hy
    exact mem_univ_zero (hT α hα) hy
  have hRpt : M `Nonempty.rec [u] = pt := by
    refine eq_pt_of_mem_forallTel (fun xs hxs y hy => ?_) mR
    obtain ⟨α, _, rfl, hα, mot, _, rfl, hmot, mn, _, rfl, -, t, _, rfl, ht, rfl⟩ := by
      simpa only [Nonempty_rec_tel, Ext_cons_iff, Ext_nil_iff] using hxs
    vsimp at hmot ht hy
    vsimp [Nonempty_rec_res] at hy
    exact mem_univ_zero (app_mem_cpi hmot ht) hy
  have hNeq : M `Nonempty [u] = coreM `Nonempty [u] := by
    rw [coreM_Nonempty, ← clam_app_eta mN]
    simp only [Nonempty_tel, lamTel, interp, VLevel.eval, List.getD_cons_zero]
    refine clam_congr fun α hα => ?_
    refine SetTheory.ext fun z => ?_
    rw [mem_truthVal]
    constructor
    · intro hz
      refine ⟨?_, mem_univ_zero (hT α hα) hz⟩
      refine Classical.byContradiction fun hne => ?_
      let mot : V := clam (app (M `Nonempty [u]) α) (fun _ => empty)
      let mn : V := clam α (fun _ => pt)
      have hmot : mot ∈ˢ cpi (app (M `Nonempty [u]) α) (fun _ => (univ 0 : V)) :=
        clam_mem_cpi fun _ _ => empty_mem_univ 0
      have hmn : ∀ B : V → V, mn ∈ˢ cpi α B :=
        fun _ => clam_mem_cpi fun x hx => absurd ⟨x, hx⟩ hne
      have hE : Ext M [u] Nonempty_rec_tel [] [α, mot, mn, z] := by
        refine .cons (by vsimp; exact hα) (.cons (by vsimp; exact hmot) (.cons (by vsimp; exact hmn _)
          (.cons (by vsimp; exact hz) .nil)))
      have hy := apps_mem_forallTel mR hE
      vsimp [Nonempty_rec_res] at hy
      rw [app_clam hz] at hy
      exact not_mem_empty _ hy
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hE : Ext M [u] Nonempty_intro_tel [] [α, x] :=
        .cons (by vsimp; exact hα) (.cons (by vsimp; exact hx) .nil)
      have hy := apps_mem_forallTel mI hE
      vsimp [Nonempty_intro_res] at hy
      rw [hIpt] at hy
      simp only [List.foldl, app_pt] at hy
      exact hy
  refine ⟨hNeq, ?_, ?_⟩
  · rw [hIpt, coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hRpt, coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]


end Soulgem.Nested
