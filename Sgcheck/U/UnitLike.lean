module

public import Sgcheck.U.Sound
import all Init.Prelude

@[expose] public section

/-! # Unit-like types: any two inhabitants of every substitution instance are convertible -/

namespace Sgcheck.U
open Lean Lean4Lean

section
variable {env : VEnv} {U : Nat}

theorem ULv.of_prop (hM : MetaK env) {Γ : List VExpr} {T : VExpr} (hT : env.HasType U Γ T (.sort .zero)) :
    ULv env U Γ T := fun _ _ hΓ₀ W _ _ ha hb =>
  .proofIrrel (VEnv.HasType.subst hM.ordered W hT hΓ₀) ha hb

theorem ULv.of_defeqU (hM : MetaK env) {Γ : List VExpr} {T I : VExpr} (hTI : env.IsDefEqU U Γ T I)
    (h : ULv env U Γ I) : ULv env U Γ T := by
  intro Γ₀ σ hΓ₀ W a b ha hb
  obtain ⟨_, hTI⟩ := hTI
  obtain ⟨u, e⟩ := IsDefEqU.toSort hM hΓ₀ (VEnv.IsDefEq.isType hM.ordered hΓ₀ ha)
    ⟨_, VEnv.IsDefEq.substDF hM.ordered W.wf hΓ₀ W hTI⟩
  exact .defeqDF e.symm (h Γ₀ σ hΓ₀ W a b (.defeqDF e ha) (.defeqDF e hb))

theorem HasType.app_bvar0 (hM : MetaK env) {Γ : List VExpr} {a A B : VExpr} (ha : env.HasType U Γ a (.forallE A B))
    (hA : env.IsType U Γ A) : env.HasType U (A :: Γ) (.app a.lift (.bvar 0)) B := by
  have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.weak hM.ordered (B := A) ha) (.bvar Lookup.zero)
  rwa [VExpr.inst_liftN_bvar] at h

theorem IsDefEqU.of_app_bvar0 (hM : MetaK env) {Γ : List VExpr} {t s A B : VExpr} {u : VLevel}
    (hΓ : OnCtx Γ (env.IsType U)) (hA : env.HasType U Γ A (.sort u)) (ht : env.HasType U Γ t (.forallE A B))
    (hs : env.HasType U Γ s (.forallE A B))
    (h : env.IsDefEqU U (A :: Γ) (.app t.lift (.bvar 0)) (.app s.lift (.bvar 0))) : env.IsDefEqU U Γ t s := by
  obtain ⟨C, h⟩ := h
  have hΓ1 : OnCtx (A :: Γ) (env.IsType U) := ⟨hΓ, u, hA⟩
  obtain ⟨_, e⟩ := hM.uniq hΓ1 h (HasType.app_bvar0 hM hs ⟨u, hA⟩)
  exact ⟨_, .trans (.symm (.eta ht)) (.trans (.lamDF hA (.defeqDF e h)) (.eta hs))⟩

theorem Store.Fits.cons {s : Store} (hs : s.Inv) {Γ : List VExpr} {e : Nat} (X : VExpr) (hf : s.Fits Γ e) :
    s.Fits (X :: Γ) e := by
  refine ⟨by simp only [List.length_cons]; have := hf.1; omega, fun {i l A} hr hn => ?_⟩
  have h1 := hf.2 hr hn
  have h2 := Store.reach_lvl hs hr hn
  have h3 := hf.1
  simp only [List.length_cons]
  rw [show Γ.length + 1 - 1 - l = (Γ.length - 1 - l) + 1 by omega, List.getElem?_cons_succ, h1]

theorem Store.Fits.fvar_top {s : Store} (hs : s.Inv) {Γ : List VExpr} {x A : Nat} (hA : s.Fits Γ A)
    (hx : s.nodes[x]? = some (.fvar Γ.length A)) : s.Fits (s.tm A Γ.length 0 :: Γ) x := by
  refine ⟨by rw [hs.lv_eq x _ hx]; have := hA.1; simp only [Node.level, Store.lvl, List.length_cons] at this ⊢; omega,
    fun {i l A'} hr hn => ?_⟩
  cases hr with
  | refl => rw [hx] at hn; cases hn; simp
  | ann hx' hA' =>
    rw [hx] at hx'; cases hx'
    exact (Store.Fits.cons hs _ hA).2 hA' hn
  | appF hx' _ | appA hx' _ | lamA hx' _ | lamB hx' _ | piA hx' _ | piB hx' _ => rw [hx] at hx'; cases hx'

theorem ULv.of_pi (hM : MetaK env) {Γ : List VExpr} {A B : VExpr} {u : VLevel} (hA : env.HasType U Γ A (.sort u))
    (h : ULv env U (A :: Γ) B) : ULv env U Γ (.forallE A B) := by
  intro Γ₀ σ hΓ₀ W a b ha hb
  have hAσ : env.HasType U Γ₀ (A.subst σ) (.sort u) := by simpa using VEnv.HasType.subst hM.ordered W hA hΓ₀
  have hΓ₁ : OnCtx (A.subst σ :: Γ₀) (env.IsType U) := ⟨hΓ₀, _, hAσ⟩
  have W' := W.lift hM.ordered hA
  have hb' := h _ _ hΓ₁ W' _ _ (HasType.app_bvar0 hM ha ⟨_, hAσ⟩) (HasType.app_bvar0 hM hb ⟨_, hAσ⟩)
  exact .trans (.symm (.eta ha)) (.trans (.lamDF hAσ hb') (.eta hb))

theorem TelV.zero {Γ : List VExpr} {F : VExpr} : TelV env U Γ F 0 := by
  intro _ _ _ _ h h' as bs ha hb hh _ _
  rw [List.length_eq_zero_iff] at ha hb
  subst ha hb
  exact ⟨_, hh⟩

theorem HasType.arg_of_app (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {h a D B : VExpr}
    (hh : env.HasType U Γ h (.forallE D B)) (hw : VExpr.WF env U Γ (.app h a)) : env.HasType U Γ a D := by
  obtain ⟨_, _, hfT, haT⟩ := hw.app_inv hM.ordered hΓ
  obtain ⟨_, hTT⟩ := hM.uniq hΓ hfT hh
  obtain ⟨⟨_, hAA⟩, _⟩ := hM.forallE_inv hΓ ⟨_, hTT⟩
  exact .defeqDF hAA haT

theorem TelV.succ (hM : MetaK env) {Γ : List VExpr} {F D B F' : VExpr} {u : VLevel} {k : Nat}
    (hF : env.IsDefEqU U Γ F (.forallE D B)) (hDt : env.HasType U Γ D (.sort u)) (hD : ULv env U Γ D)
    (hB : env.IsDefEqU U (D :: Γ) B F') (hT : TelV env U (D :: Γ) F' k) : TelV env U Γ F (k + 1) := by
  intro Γ₀ σ hΓ₀ W h h' as bs hla hlb hh hwa hwb
  obtain ⟨a0, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hla
  obtain ⟨b0, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlb
  have hFσ : env.IsDefEqU U Γ₀ (F.subst σ) (.forallE (D.subst σ) (B.subst σ.lift)) :=
    let ⟨_, hF⟩ := hF; ⟨_, VEnv.IsDefEq.substDF hM.ordered W.wf hΓ₀ W hF⟩
  obtain ⟨_, eF⟩ := IsDefEqU.toSort hM hΓ₀ (VEnv.IsDefEq.isType hM.ordered hΓ₀ hh) hFσ
  have hh2 := VEnv.IsDefEq.defeqDF eF hh
  have hwa0 := (VExpr.WF.apps_inv hM hΓ₀ (as := as) (f := .app h a0) hwa).1
  have hwb0 := (VExpr.WF.apps_inv hM hΓ₀ (as := bs) (f := .app h' b0) hwb).1
  have ha0 := HasType.arg_of_app hM hΓ₀ hh2.hasType.1 hwa0
  have hb0 := HasType.arg_of_app hM hΓ₀ hh2.hasType.2 hwb0
  have hab := hD Γ₀ σ hΓ₀ W a0 b0 ha0 hb0
  have happ := VEnv.IsDefEq.appDF hh2 hab
  rw [VExpr.inst_lift_cons] at happ
  have W0 : VEnv.Ctx.SubstEq env U Γ₀ (σ.cons a0) (σ.cons a0) (D :: Γ) := .cons W hDt ha0
  have hBσ : env.IsDefEqU U Γ₀ (B.subst (σ.cons a0)) (F'.subst (σ.cons a0)) :=
    let ⟨_, hB⟩ := hB; ⟨_, VEnv.IsDefEq.substDF hM.ordered W0.wf hΓ₀ W0 hB⟩
  obtain ⟨_, eB⟩ := IsDefEqU.toSort hM hΓ₀ (VEnv.IsDefEq.isType hM.ordered hΓ₀ happ) hBσ
  exact hT Γ₀ (σ.cons a0) hΓ₀ W0 (.app h a0) (.app h' b0) as bs (Nat.succ.inj hla) (Nat.succ.inj hlb)
    (.defeqDF eB happ) hwa hwb

theorem foldl_app_subst (σ : VExpr.Subst) : ∀ (fs : List VExpr) (f : VExpr),
    (fs.foldl .app f).subst σ = (fs.map (·.subst σ)).foldl .app (f.subst σ)
  | [], _ => rfl
  | a :: fs, f => foldl_app_subst σ fs (.app f a)

theorem ULv.of_eta (hM : MetaK env) {Γ : List VExpr} {I mk F : VExpr} {fs : List VExpr} {u : VLevel}
    (hI : env.HasType U Γ I (.sort u)) (hmk : env.HasType U (I :: Γ) mk.lift F)
    (hη : env.IsDefEqU U (I :: Γ) (.bvar 0) (fs.foldl .app mk.lift)) (hT : TelV env U (I :: Γ) F fs.length) :
    ULv env U Γ I := by
  intro Γ₀ σ hΓ₀ W a b ha hb
  have Wx : ∀ x, env.HasType U Γ₀ x (I.subst σ) → VEnv.Ctx.SubstEq env U Γ₀ (σ.cons x) (σ.cons x) (I :: Γ) :=
    fun x hx => .cons W hI hx
  have side : ∀ x, env.HasType U Γ₀ x (I.subst σ) →
      env.IsDefEqU U Γ₀ x ((fs.map (·.subst (σ.cons x))).foldl .app (mk.subst σ)) := fun x hx => by
    obtain ⟨_, hη⟩ := hη
    have := VEnv.IsDefEq.substDF hM.ordered (Wx x hx).wf hΓ₀ (Wx x hx) hη
    rw [foldl_app_subst, VExpr.lift_subst_cons] at this
    exact ⟨_, this⟩
  have sa := side a ha
  have sb := side b hb
  have hmkσ := VEnv.HasType.subst hM.ordered (Wx a ha) hmk hΓ₀
  rw [VExpr.lift_subst_cons] at hmkσ
  have hab := hT Γ₀ (σ.cons a) hΓ₀ (Wx a ha) _ _ (fs.map (·.subst (σ.cons a))) (fs.map (·.subst (σ.cons b)))
    (by simp) (by simp) hmkσ (IsDefEqU.wf_right sa) (IsDefEqU.wf_right sb)
  obtain ⟨_, h⟩ := IsDefEqU.trans hM hΓ₀ sa (IsDefEqU.trans hM hΓ₀ hab (let ⟨_, h⟩ := sb; ⟨_, h.symm⟩))
  obtain ⟨_, e⟩ := hM.uniq hΓ₀ h.symm ha
  exact .defeqDF e h

theorem SemQ.ext {P : List VExpr → VExpr → Prop} {st st' : St} {T : Nat} (hS : StOK env U st) (h : st.Ext st')
    (hq : SemQ env U P T st) : SemQ env U P T st' := by
  obtain ⟨hT, hq⟩ := hq
  have hle := h.store
  refine ⟨Nat.lt_of_lt_of_le hT hle.size, fun h0 Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  rw [hle.rng _ hT] at h0
  rw [hle.lvl _ hT] at hlen
  rw [hle.tm _ hT] at hw ⊢
  exact hq h0 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle hT).1 hf) hl hΓ hw

theorem SemQ.hit {P : List VExpr → VExpr → Prop} {st : St} (hs : st.s.Inv) {T : Nat} (hq : SemQ env U P T st)
    (hr : st.s.rng T = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 T)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hw : env.IsType U Γ' ((st.s.tm T Γ1.length 0).lift' l)) : P Γ' ((st.s.tm T Γ1.length 0).lift' l) := by
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl T)).length = st.s.lvl T := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq.2 hr _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm T (Nat.le_refl _) hr] at h
  exact h hw

theorem MemoQ.ext {m : Std.HashMap Nat Bool} {st st' : St} (hS : StOK env U st) (h : st.Ext st')
    (hm : MemoQ env U m st) : MemoQ env U m st' := fun T hT => (hm T hT).ext hS h

theorem MemoQ.empty {st : St} : MemoQ env U {} st := fun T h => by simp at h

theorem MemoQ.insert {m : Std.HashMap Nat Bool} {st : St} {T : Nat} {b : Bool} (hm : MemoQ env U m st)
    (hb : b = true → SemQ env U (ULv env U) T st) : MemoQ env U (m.insert T b) st := by
  intro T' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i he
    obtain rfl := beq_iff_eq.1 he
    exact hb (Option.some.inj h)
  · exact hm T' h

end

end Sgcheck.U
