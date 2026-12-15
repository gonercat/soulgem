import Soulgem.Model.EtaProjCore
import Soulgem.Model.CertEnv
import Soulgem.Model.BlockCongr
import Soulgem.Model.BlockEtaM
import Soulgem.Model.CoreNonempty
import Soulgem.Model.SmallProjN

/-!
# Every admitted environment has a model

`Admits base env rec` builds `env` from `base` by definitions, opaque constants, plain mutual
blocks, structure eta through projection functions and nested blocks; `rec` records the blocks.
-/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u

variable {V : Type u} [SetTheory V]

/-- A user slot's key reads, under `M`, the value `M₁` gives the user type, given `M` agrees with it at the block's
level lists (`userSlot` for a function equation). -/
theorem userSlotL {M MJ : CInterp V} {env : VEnv} {r : RBlock} {σ : Nat} (hσ : σ < r.nuser)
    (hnu : r.nuser ≤ r.b.ntypes) (hdom : Dom env (r.b.types[σ]!).name)
    (ht : ∀ ls, ls.length = r.b.uvars →
      M (r.b.types[σ]!).name ls = M₁ MJ r.b (carrierFn MJ r.b) (r.b.types[σ]!).name ls) :
    ∃ k, r.slotKey σ = some k ∧ k.ClosedN r.b.nparams ∧ ConstsIn (Dom env) k ∧
      (∃ c us as, k = appN (.const c us) as) ∧
      ∀ ls ρ, ls.length = r.b.uvars → Ext MJ ls r.b.params [] ρ →
        interp M ls k ρ.reverse = ρ.foldl app (M₁ MJ r.b (carrierFn MJ r.b)
            (r.b.types[σ]!).name ls) := by
  have hσt : σ < r.b.types.length := Nat.lt_of_lt_of_le hσ hnu
  refine ⟨appN (.const (r.b.types[σ]!).name (ownLevels r.b.uvars)) (vars r.b.nparams 0 r.b.nparams),
    by unfold RBlock.slotKey; rw [ite_eq_left hσ, List.getElem?_eq_getElem hσt, Option.map_some,
      getElem_eq_getElem! hσt], closedN_ownKey _ _ _, ?_, ⟨_, _, _, rfl⟩, fun ls ρ hl hρ => ?_⟩
  · refine (constsIn_appN _ _).mpr ⟨hdom, fun D hD => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hD
    trivial
  · rw [interp_ownKey M ls hl (by rw [Ext.length_eq _ _ hρ]; rfl), ht ls hl]

theorem userSlot {M MJ : CInterp V} {env : VEnv} {r : RBlock} {σ : Nat} (hσ : σ < r.nuser)
    (hnu : r.nuser ≤ r.b.ntypes) (hdom : Dom env (r.b.types[σ]!).name)
    (ht : M (r.b.types[σ]!).name = M₁ MJ r.b (carrierFn MJ r.b) (r.b.types[σ]!).name) :
    ∃ k, r.slotKey σ = some k ∧ k.ClosedN r.b.nparams ∧ ConstsIn (Dom env) k ∧
      (∃ c us as, k = appN (.const c us) as) ∧
      ∀ ls ρ, ls.length = r.b.uvars → Ext MJ ls r.b.params [] ρ →
        interp M ls k ρ.reverse = ρ.foldl app (M₁ MJ r.b (carrierFn MJ r.b)
            (r.b.types[σ]!).name ls) :=
  userSlotL hσ hnu hdom fun ls _ => congrFun ht ls

/-- A user slot's constructor key reads the constructor value, given `M` agrees with it at the block's level lists
(`userSlotCtor` for a function equation). -/
theorem userSlotCtorL {M MJ : CInterp V} {env : VEnv} {r : RBlock} {σ : Nat} (hσ : σ < r.nuser)
    (hnu : r.nuser ≤ r.b.ntypes) {q : Nat} {c : SCtor}
    (hc : Dom env c.name ∧ ∀ ls, ls.length = r.b.uvars →
      M c.name ls = Setting.ctorVal r.b (Setting.Mc MJ r.b) ls q c) :
    ∀ k, r.slotKey σ = some k → ∀ Ic Ils Ds, headArgs k = (.const Ic Ils, Ds) →
      Dom env (c.name.replacePrefix (r.b.types[σ]!).name Ic) ∧
      ∀ ls ρ, ls.length = r.b.uvars → Ext MJ ls r.b.params [] ρ →
        interp M ls (appN (.const (c.name.replacePrefix (r.b.types[σ]!).name Ic) Ils)
            Ds) ρ.reverse =
          ρ.foldl app (Setting.ctorVal r.b (Setting.Mc MJ r.b) ls q c) := by
  intro k hk Ic Ils Ds hh
  have hσt : σ < r.b.types.length := Nat.lt_of_lt_of_le hσ hnu
  unfold RBlock.slotKey at hk
  rw [ite_eq_left hσ, List.getElem?_eq_getElem hσt, Option.map_some, Option.some.injEq,
    getElem_eq_getElem! hσt] at hk
  subst hk
  rw [headArgs_appN_const] at hh
  simp only [Prod.mk.injEq, VExpr.const.injEq] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  rw [replacePrefix_same]
  refine ⟨hc.1, fun ls ρ hl hρ => ?_⟩
  rw [interp_ownKey M ls hl (by rw [Ext.length_eq _ _ hρ]; rfl), hc.2 ls hl]

theorem userSlotCtor {M MJ : CInterp V} {env : VEnv} {r : RBlock} {σ : Nat} (hσ : σ < r.nuser)
    (hnu : r.nuser ≤ r.b.ntypes) {q : Nat} {c : SCtor}
    (hc : Dom env c.name ∧ M c.name = fun ls => Setting.ctorVal r.b (Setting.Mc MJ r.b) ls q c) :
    ∀ k, r.slotKey σ = some k → ∀ Ic Ils Ds, headArgs k = (.const Ic Ils, Ds) →
      Dom env (c.name.replacePrefix (r.b.types[σ]!).name Ic) ∧
      ∀ ls ρ, ls.length = r.b.uvars → Ext MJ ls r.b.params [] ρ →
        interp M ls (appN (.const (c.name.replacePrefix (r.b.types[σ]!).name Ic) Ils)
            Ds) ρ.reverse =
          ρ.foldl app (Setting.ctorVal r.b (Setting.Mc MJ r.b) ls q c) :=
  userSlotCtorL hσ hnu ⟨hc.1, fun ls _ => congrFun hc.2 ls⟩

theorem CanonR.mono {M M' : CInterp V} {env env' : VEnv} {r : RBlock} {MJ : CInterp V}
    {envJ envJ₁ : VEnv} (C : CanonR M env r MJ envJ envJ₁) (hle : env ≤ env')
    (hag : ∀ c, Dom env c → M' c = M c) : CanonR M' env' r MJ envJ envJ₁ where
  setting := C.setting
  syn := C.syn
  le := VEnv.LE.trans C.le hle
  agree := fun c hc => (hag c (Dom.mono C.le hc)).trans (C.agree c hc)
  slots := fun σ hσ => by
    obtain ⟨k, hk, hc, hcon, hform, hread⟩ := C.slots σ hσ
    exact ⟨k, hk, hc, hcon.mono fun _ h => Dom.mono hle h, hform, fun ls ρ hl hρ => by
      rw [interp_congr (hcon.mono fun c hc => hag c hc) _, hread ls ρ hl hρ]⟩
  slotCtors := fun σ hσ q c hc k hk Ic Ils Ds hh => by
    obtain ⟨hd, hv⟩ := C.slotCtors σ hσ q c hc k hk Ic Ils Ds hh
    obtain ⟨k', hk', -, hcon, ⟨c0, us0, as0, rfl⟩, -⟩ := C.slots σ hσ
    rw [hk, Option.some.injEq] at hk'
    subst hk'
    rw [headArgs_appN_const] at hh
    simp only [Prod.mk.injEq, VExpr.const.injEq] at hh
    obtain ⟨⟨-, -⟩, h3⟩ := hh
    have hcon' : ConstsIn (Dom env) (appN (.const (c.name.replacePrefix (r.b.types[σ]!).name
        Ic) Ils) Ds) :=
      (constsIn_appN _ _).mpr ⟨hd, h3 ▸ ((constsIn_appN _ _).mp hcon).2⟩
    exact ⟨Dom.mono hle hd, fun ls ρ hl hρ => by
      rw [interp_congr (hcon'.mono fun c hc => hag c hc) _, hv ls ρ hl hρ]⟩
  recs := fun h hd hlg => by
    obtain ⟨e₂, e₃, h2, h3, hD, hv⟩ := C.recs h hd hlg
    exact ⟨e₂, e₃, h2, h3, Dom.mono hle hD, (hag _ hD).trans hv⟩
  agreeAll := fun h hd hlg => by
    obtain ⟨e₂, e₃, h2, h3, hv⟩ := C.agreeAll h hd hlg
    exact ⟨e₂, e₃, h2, h3, fun c hc => ⟨Dom.mono hle (hv c hc).1,
      ((hag c (hv c hc).1).trans (hv c hc).2)⟩⟩
  auxNil := C.auxNil
  nest := fun h => (C.nest h).mono (fun _ ha => (C.aux_key ha).2.1) hle hag
  nestAdd := C.nestAdd

structure RecInv (M : CInterp V) (env : VEnv) (rec : List RBlock) (MJf : RBlock → CInterp V)
    (envJf envJ₁f : RBlock → VEnv) : Prop where
  canon : ∀ r ∈ rec, CanonR M env r (MJf r) (envJf r) (envJ₁f r)

namespace RecInv
variable {M M' : CInterp V} {env env' : VEnv} {rec : List RBlock} {MJf : RBlock → CInterp V}
  {envJf envJ₁f : RBlock → VEnv}

theorem empty (M : CInterp V) (env : VEnv) (MJf : RBlock → CInterp V)
    (envJf envJ₁f : RBlock → VEnv) : RecInv M env [] MJf envJf envJ₁f :=
  ⟨nofun⟩

theorem mono (I : RecInv M env rec MJf envJf envJ₁f) (hle : env ≤ env')
    (hag : ∀ c, Dom env c → M' c = M c) : RecInv M' env' rec MJf envJf envJ₁f where
  canon := fun r hr => (I.canon r hr).mono hle hag

open Classical in
theorem push (I : RecInv M env rec MJf envJf envJ₁f) (hle : env ≤ env')
    (hag : ∀ c, Dom env c → M' c = M c) {rn : RBlock} {MJ : CInterp V} {envJ envJ₁ : VEnv}
    (C : CanonR M' env' rn MJ envJ envJ₁) :
    RecInv M' env' (rec ++ [rn]) (fun r => if r = rn then MJ else MJf r)
      (fun r => if r = rn then envJ else envJf r) (fun r => if r =
          rn then envJ₁ else envJ₁f r) where
  canon := fun r hr => by
    by_cases h : r = rn
    · subst h; simp only [ite_true]; exact C
    · simp only [ite_eq_right h]
      rcases List.mem_append.mp hr with hr | hr
      · exact (I.canon r hr).mono hle hag
      · exact absurd (List.mem_singleton.mp hr) h

end RecInv

theorem addConst_fresh {env env' : VEnv} {n : Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env.constants n = none := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · assumption

theorem addConst_dom_other {env env' : VEnv} {n c : Name} {ci : VConstant}
    (h : env.addConst n ci = some env') (hc : Dom env' c) (hne : c ≠ n) : Dom env c := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · cases h
    unfold Dom at hc ⊢
    simpa [Ne.symm hne] using hc

/-- A constant `addFold` adds is one of its list's names. -/
theorem addFold_new {e e' : VEnv} {cs : List (Name × VConstant)} (h : addFold e cs = some e')
    {x : Name} (hx : Dom e' x) (hn : ¬ Dom e x) : x ∈ cs.map (·.1) := by
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases (addFold_spec h).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | he
  · exact List.mem_map.mpr ⟨y, hy, hyx⟩
  · exact absurd (by unfold Dom; rw [he]; nofun) hn

theorem addFold3_new {e e₁ e₂ e₃ : VEnv} {c₁ c₂ c₃ : List (Name × VConstant)}
    (h1 : addFold e c₁ = some e₁) (h2 : addFold e₁ c₂ = some e₂) (h3 : addFold e₂ c₃ = some e₃)
    {x : Name} (hx : Dom e₃ x) (hn : ¬ Dom e x) : x ∈ (c₁ ++ c₂ ++ c₃).map (·.1) := by
  simp only [List.map_append, List.mem_append]
  by_cases d₂ : Dom e₂ x
  · by_cases d₁ : Dom e₁ x
    · exact .inl (.inl (addFold_new h1 d₁ hn))
    · exact .inl (.inr (addFold_new h2 d₂ d₁))
  · exact .inr (addFold_new h3 hx d₂)

/-- The constants a plain block adds are its types', constructors' and recursors' names. -/
theorem plain_new_names {b : SBlock} {env env' : VEnv} (h : b.add env = some env') {x : Name}
    (hx : Dom (b.addEta env') x) (hn : ¬ Dom env x) :
    x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec h
  rw [withTypes_eq] at h1
  refine addFold3_new h1 h2 h3 ?_ hn
  unfold Dom at hx ⊢
  rwa [SBlock.addEta, constants_foldl_addDefEq, constants_iotaFold] at hx

/-- A plain block whose names are outside the reserved root adds no reserved name. -/
theorem newNotLit_plain {b : SBlock} {env env' : VEnv} (h : b.add env = some env')
    (hn : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false) :
    NewNotLit env (b.addEta env') := fun c hc hnone =>
  hn c (plain_new_names h (Option.isSome_iff_ne_none.mp hc) fun hd => hd hnone)

/-- `plainNoEta`'s environment has `plain`'s constants (eta adds rules only). -/
theorem newNotLit_plainNoEta {b : SBlock} {env env' : VEnv} (h : b.add env = some env')
    (hn : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false) :
    NewNotLit env env' := fun c hc hnone => by
  have hd : Dom (b.addEta env') c := by
    unfold Dom; rw [SBlock.addEta, constants_foldl_addDefEq]; exact Option.isSome_iff_ne_none.mp hc
  exact hn c (plain_new_names h hd fun hd => hd hnone)

/-- The constants a nested block adds are its user types', constructors' and recursors' names. -/
theorem nested_new_names {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock}
    {fams : List Fam} {env env' : VEnv} (h : addNested tr b nuser env = some env') {x : Name}
    (hx : Dom (addCertified tr b nuser rec fams env') x) (hn : ¬ Dom env x) :
    x ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := addNested_spec h
  refine addFold3_new h1 h2 h3 ?_ hn
  unfold Dom at hx ⊢
  rwa [addCertified, constants_foldl_addDefEq, nIotaFold, constants_foldl_addDefEq] at hx

theorem newNotLit_nested {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock}
    {fams : List Fam} {env env' : VEnv} (h : addNested tr b nuser env = some env')
    (hn : ∀ x ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1),
      IsLitNameG x = false) :
    NewNotLit env (addCertified tr b nuser rec fams env') := fun c hc hnone =>
  hn c (nested_new_names h (Option.isSome_iff_ne_none.mp hc) fun hd => hd hnone)

/-! ### String literals (G29): the reserved constant reads as its template -/

/-- The literal constant `n` of template `t`, if `env` has it, reads under `M` as `t`, whose constants are in
`env`. -/
def LitInvAt (M : CInterp V) (env : VEnv) (n : Name) (t : VExpr) : Prop :=
  Dom env n → ConstsIn (Dom env) t ∧ M n [] = interp M [] t []

/-- Every reserved-name constant of `env` reads, under `M`, as its template (`templ s` at `_lit`, `templQ s` at
`_litq`, G33), and the template's constants are in `env`. `Admits.opaque` is the only step that adds a reserved
name, and only at `litVal s` or `litValQ s`. -/
def LitInv (M : CInterp V) (env : VEnv) : Prop :=
  ∀ s, LitInvAt M env (litName s) (templ s) ∧ LitInvAt M env (litNameQ s) (templQ s)

theorem not_dom_of_newNotLit {env env' : VEnv} (h : NewNotLit env env') :
    ∀ c, Dom env' c → ¬ Dom env c → IsLitNameG c = false := fun c hc hn =>
  h c (Option.isSome_iff_ne_none.mpr hc) (Classical.not_not.mp hn)

theorem LitInvAt.mono {M M' : CInterp V} {env env' : VEnv} {n : Name} {t : VExpr} (hI : LitInvAt M env n t)
    (hle : env ≤ env') (hag : ∀ c, Dom env c → M' c = M c) (hnew : Dom env' n → ¬ Dom env n → False) :
    LitInvAt M' env' n t := by
  intro hs
  by_cases h : Dom env n
  · obtain ⟨hc, hv⟩ := hI h
    refine ⟨hc.mono fun _ => Dom.mono hle, ?_⟩
    rw [hag _ h, hv]
    exact interp_congr (hc.mono fun c hc => (hag c hc).symm) []
  · exact (hnew hs h).elim

/-- Preservation under a step that keeps `M` on the old domain and adds no reserved name. -/
theorem LitInv.mono {M M' : CInterp V} {env env' : VEnv} (hI : LitInv M env) (hle : env ≤ env')
    (hag : ∀ c, Dom env c → M' c = M c)
    (hnew : ∀ c, Dom env' c → ¬ Dom env c → IsLitNameG c = false) : LitInv M' env' := fun s =>
  ⟨(hI s).1.mono hle hag (fun h1 h2 => nomatch (isLitNameG_litName s).symm.trans (hnew _ h1 h2)),
    (hI s).2.mono hle hag (fun h1 h2 => nomatch (isLitNameG_litNameQ s).symm.trans (hnew _ h1 h2))⟩

/-- The step adds a rule and no constant, and keeps `M`. -/
theorem LitInv.addDefEq {M : CInterp V} {env : VEnv} {df : VDefEq} (hI : LitInv M env) :
    LitInv M (env.addDefEq df) := hI

/-- `IsModel.addConst`'s extension reads the new constant as its value, which is the template `t` whenever the
new constant is `n`. -/
theorem LitInvAt.addConst {M : CInterp V} {env env' : VEnv} {ci : VDefVal} {n : Name} {t : VExpr}
    (hI : LitInvAt M env n t) (hG : Good env) (hci : DefWF env ci)
    (hadd : env.addConst ci.name ci.toVConstant = some env') (hval : n = ci.name → ci.value = t) :
    LitInvAt (fun c ls => if c = ci.name then interp M ls ci.value [] else M c ls) env' n t := by
  have hfr := addConst_fresh hadd
  have hle := VEnv.addConst_le hadd
  have hag : ∀ c, Dom env c →
      (fun c ls => if c = ci.name then interp M ls ci.value [] else M c ls) c = M c := fun c hc => by
    funext ls
    simp only [ite_eq_right (fun h : c = _ => hc (h ▸ hfr))]
  intro hs
  by_cases h : n = ci.name
  · obtain rfl := hval h
    obtain ⟨hv, -, -⟩ := IsDefEq.constsIn hG.2 hci nofun
    refine ⟨hv.mono fun _ => Dom.mono hle, ?_⟩
    simp only [h, ite_true]
    exact interp_congr (hv.mono fun c hc => (hag c hc).symm) []
  · obtain ⟨hc, hv⟩ := hI (addConst_dom_other hadd hs h)
    refine ⟨hc.mono fun _ => Dom.mono hle, ?_⟩
    simp only [h, ite_false, hv]
    exact interp_congr (hc.mono fun c hc => (hag c hc).symm) []

/-- The `opaque` and `def` steps: a new reserved constant is `litVal s` or `litValQ s` by the step's reservation
premise, so it reads as its template. -/
theorem LitInv.addConst {M : CInterp V} {env env' : VEnv} {ci : VDefVal} (hI : LitInv M env)
    (hG : Good env) (hci : DefWF env ci) (hadd : env.addConst ci.name ci.toVConstant = some env')
    (hres : IsLitNameG ci.name = true → (∃ s, ci = litVal s) ∨ ∃ s, ci = litValQ s) :
    LitInv (fun c ls => if c = ci.name then interp M ls ci.value [] else M c ls) env' := fun s =>
  ⟨(hI s).1.addConst hG hci hadd fun h => (by
      rcases hres (h ▸ isLitNameG_litName s) with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · obtain rfl : s = t := litName_injective h
        rfl
      · exact absurd h (litName_ne_litNameQ s t)),
    (hI s).2.addConst hG hci hadd fun h => (by
      rcases hres (h ▸ isLitNameG_litNameQ s) with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact absurd h.symm (litName_ne_litNameQ t s)
      · obtain rfl : s = t := litNameQ_injective h
        rfl)⟩

/-- The `litEq` step's rule holds in a model whose literal constants read as their templates: the literal reads as
`templ s`, and `strC s ≡ templ s` is sound. -/
theorem litEq_law {M : CInterp V} {env : VEnv} {s : String} (hM : IsModel M env) (hG : Good env)
    (hI : LitInv M env) (hc : env.constants (litName s) = some ⟨0, strTy⟩)
    (h : env.IsDefEq 0 [] (strC s) (templ s) strTy) :
    ∀ ls : List Nat, ls.length = (litRule s).uvars → ∀ ρ,
      interp M ls (litRule s).lhs ρ = interp M ls (litRule s).rhs ρ ∧
      interp M ls (litRule s).lhs ρ ∈ˢ interp M ls (litRule s).type ρ := by
  intro ls hl ρ
  obtain rfl : ls = [] := List.eq_nil_of_length_eq_zero hl
  have hd : Dom env (litName s) := by unfold Dom; rw [hc]; nofun
  obtain ⟨hcS, hcT, hcA⟩ := h.closedN' hG.1 trivial
  obtain ⟨hE, hm⟩ := hM.sound h [] [] trivial
  have hlit : interp M [] (.const (litName s) []) ρ = interp M [] (strC s) ρ := by
    rw [interp_closed M [] hcS ρ, hE]
    exact ((hI s).1 hd).2
  refine ⟨hlit, ?_⟩
  show interp M [] (.const (litName s) []) ρ ∈ˢ interp M [] strTy ρ
  rw [hlit, interp_closed M [] hcS ρ, interp_closed M [] hcA ρ]
  exact hm

/-- `litEq_law` at the `_litq` root (G33): the `litEqQ` step's rule holds, by the same argument. -/
theorem litEqQ_law {M : CInterp V} {env : VEnv} {s : String} (hM : IsModel M env) (hG : Good env)
    (hI : LitInv M env) (hc : env.constants (litNameQ s) = some ⟨0, strTy⟩)
    (h : env.IsDefEq 0 [] (strCQ s) (templQ s) strTy) :
    ∀ ls : List Nat, ls.length = (litRuleQ s).uvars → ∀ ρ,
      interp M ls (litRuleQ s).lhs ρ = interp M ls (litRuleQ s).rhs ρ ∧
      interp M ls (litRuleQ s).lhs ρ ∈ˢ interp M ls (litRuleQ s).type ρ := by
  intro ls hl ρ
  obtain rfl : ls = [] := List.eq_nil_of_length_eq_zero hl
  have hd : Dom env (litNameQ s) := by unfold Dom; rw [hc]; nofun
  obtain ⟨hcS, hcT, hcA⟩ := h.closedN' hG.1 trivial
  obtain ⟨hE, hm⟩ := hM.sound h [] [] trivial
  have hlit : interp M [] (.const (litNameQ s) []) ρ = interp M [] (strCQ s) ρ := by
    rw [interp_closed M [] hcS ρ, hE]
    exact ((hI s).2 hd).2
  refine ⟨hlit, ?_⟩
  show interp M [] (.const (litNameQ s) []) ρ ∈ˢ interp M [] strTy ρ
  rw [hlit, interp_closed M [] hcS ρ, interp_closed M [] hcA ρ]
  exact hm

theorem RSyn.plain (b : SBlock) (envJ : VEnv) : RSyn (RBlock.plain b) envJ where
  len := rfl
  names := by simp [RBlock.plain, SBlock.ntypes]
  ctor := fun c => by simp [RBlock.plain, SBlock.ntypes, Translated.auxOfCtor?]
  fresh := by simp [RBlock.plain, SBlock.ntypes]

/-- The canonical model of a plain block's declaration and the block's `CanonR` over it. -/
theorem plain_canon {M : CInterp V} {env env' : VEnv} (hM : IsModel M env) (hG : Good env) {b : SBlock}
    (hwf : b.WF env) (hadd : b.add env = some env') :
    ∃ env₁, CanonR (M₃ M b) env' (RBlock.plain b) M env env₁ ∧ IsModel (M₃ M b) env' ∧ Good env' ∧
      env ≤ env' ∧ ∀ c, Dom env c → M₃ M b c = M c := by
  obtain ⟨env₁, env₂, env₃, hwt, h2, h3, he⟩ := add_spec hadd
  have S : Setting M env env₁ b := ⟨hM, hG, hwf, hwt⟩
  obtain ⟨hM', hG'⟩ := S.model_add hadd
  subst he
  have hle₁ := S.le₁
  have hle₃ : env₁ ≤ iotaFold b env₃ :=
    VEnv.LE.trans (VEnv.LE.trans (addFold_spec h2).2.2.1 (addFold_spec h3).2.2.1)
        (le_iotaFold b env₃)
  have hle := VEnv.LE.trans hle₁ hle₃
  have hag : ∀ c, Dom env c → M₃ M b c = M c := fun c hc =>
    (BlockModel.Setting.hag₃₁ h2 h3 c (Dom.mono hle₁ hc)).trans (S.agree hc)
  have hct : ∀ d < b.ntypes, ∀ q (c : SCtor), (ctorsOf b d)[q]? = some c →
      Dom (iotaFold b env₃) c.name ∧ M₃ M b c.name = fun ls => Setting.ctorVal b
          (Setting.Mc M b) ls q c :=
    fun d hd q c hcq => ⟨Dom.mono (VEnv.LE.trans (addFold_spec h3).2.2.1 (le_iotaFold b env₃))
      (BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq)), BlockModel.Setting.hctor₃ h2 h3
          d hd q c hcq⟩
  have C : CanonR (M₃ M b) (iotaFold b env₃) (RBlock.plain b) M env env₁ :=
    { setting := S, syn := RSyn.plain b env, le := hle, agree := hag,
      slots := fun σ hσ => userSlot (r := RBlock.plain b) hσ (Nat.le_refl _)
        (Dom.mono hle₃ (S.type_dom hσ)) (BlockModel.Setting.hag₃₁ h2 h3 _ (S.type_dom hσ)),
      slotCtors := fun σ hσ q c hc => userSlotCtor (r := RBlock.plain b) hσ (Nat.le_refl _)
        (hct σ hσ q c hc)
      recs := fun _ hd _ => ⟨env₂, env₃, h2, h3, Dom.mono (le_iotaFold b env₃)
        (BlockModel.Setting.rec_dom h3 (List.mem_map.mpr ⟨0, List.mem_range.mpr hd, rfl⟩)), rfl⟩,
      agreeAll := fun _ _ _ => ⟨env₂, env₃, h2, h3, fun c hc => ⟨Dom.mono (le_iotaFold b env₃) hc, rfl⟩⟩
      auxNil := fun _ _ => rfl, nest := fun h => absurd rfl h, nestAdd := fun h => absurd rfl h }
  exact ⟨env₁, C, hM', hG', hle, hag⟩

theorem step_plain {M : CInterp V} {env env' : VEnv} {rec : List RBlock}
    {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) {b : SBlock} (hwf : b.WF env)
    (hadd : b.add env = some env') :
    ∃ (M' : CInterp V) (MJf' : RBlock → CInterp V) (envJf' envJ₁f' : RBlock → VEnv),
      IsModel M' (b.addEta env') ∧ Good (b.addEta env') ∧
        RecInv M' (b.addEta env') (rec ++ [RBlock.plain b]) MJf' envJf' envJ₁f' ∧
        env ≤ b.addEta env' ∧ ∀ c, Dom env c → M' c = M c := by
  obtain ⟨_, C, hM', hG', hle, hag⟩ := plain_canon hM hG hwf hadd
  obtain ⟨hMe, hGe⟩ := C.setting.eta_model hadd hM' hG'
  exact ⟨_, _, _, _, hMe, hGe, (I.push hle hag C).mono (BlockModel.addEta_le b _) fun _ _ => rfl,
    VEnv.LE.trans hle (BlockModel.addEta_le b _), hag⟩

/-- `step_plain` before its last step, the eta rules (`Admits.plainNoEta`, G4). -/
theorem step_plainNoEta {M : CInterp V} {env env' : VEnv} {rec : List RBlock}
    {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) {b : SBlock} (hwf : b.WF env)
    (hadd : b.add env = some env') :
    ∃ (M' : CInterp V) (MJf' : RBlock → CInterp V) (envJf' envJ₁f' : RBlock → VEnv),
      IsModel M' env' ∧ Good env' ∧ RecInv M' env' (rec ++ [RBlock.plain b]) MJf' envJf' envJ₁f' ∧
        env ≤ env' ∧ ∀ c, Dom env c → M' c = M c := by
  obtain ⟨_, C, hM', hG', hle, hag⟩ := plain_canon hM hG hwf hadd
  exact ⟨_, _, _, _, hM', hG', I.push hle hag C, hle, hag⟩

/-- `Nonempty`'s record in every model of an environment that holds it (`Admits.coreRecord`, G23).
  Its slot and constructor are read at level lists of length 1, where every model takes Core's
  values
(`valid_nonempty_canon`), which are the canonical ones (`coreM_Nonempty_canon`, `nb_ctorVal`); the block is not large,
so `recs` and `agreeAll` ask nothing. -/
theorem nb_canonR {M : CInterp V} {env : VEnv} (hM : IsModel M env) (h : Core.NonemptyIn env) :
    CanonR M env (RBlock.plain Core.nonemptyBlock) M VEnv.empty nbEnv₁ := by
  obtain ⟨hN, hI, hR⟩ := nonemptyIn_consts h
  have hv := valid_nonempty_canon hM hN hI hR
  have hlen : ∀ ls : List Nat, ls.length = (RBlock.plain Core.nonemptyBlock).b.uvars → ∃ u, ls = [u] := by
    intro ls hl
    match ls, hl with
    | [u], _ => exact ⟨u, rfl⟩
  have hle0 : VEnv.empty ≤ env := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  refine ⟨nb_setting M, RSyn.plain _ _, hle0, fun c hc => absurd rfl hc, fun σ hσ => ?_, fun σ hσ q c hc => ?_,
    fun _ _ hlg => absurd hlg (by decide), fun _ _ hlg => absurd hlg (by decide), fun _ _ => rfl,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · obtain rfl : σ = 0 := by simpa [RBlock.plain, SBlock.ntypes, Core.nonemptyBlock] using hσ
    refine userSlotL (r := RBlock.plain Core.nonemptyBlock) (by decide) (Nat.le_refl _)
      (show env.constants `Nonempty ≠ none by rw [hN]; nofun) fun ls hl => ?_
    obtain ⟨u, rfl⟩ := hlen ls hl
    exact (hv u).1.trans (congrFun (coreM_Nonempty_canon M) [u])
  · obtain rfl : σ = 0 := by simpa [RBlock.plain, SBlock.ntypes, Core.nonemptyBlock] using hσ
    have hn : c.name = `Nonempty.intro := by
      match q, hc with
      | 0, hc =>
        simp [ctorsOf, Core.nonemptyBlock, RBlock.plain] at hc
        rw [← hc]
      | _ + 1, hc => simp [ctorsOf, Core.nonemptyBlock, RBlock.plain] at hc
    refine userSlotCtorL (r := RBlock.plain Core.nonemptyBlock) (by decide) (Nat.le_refl _)
      ⟨show env.constants c.name ≠ none by rw [hn, hI]; nofun, fun ls hl => ?_⟩
    obtain ⟨u, rfl⟩ := hlen ls hl
    rw [hn, (hv u).2.1, show (RBlock.plain Core.nonemptyBlock).b = Core.nonemptyBlock from rfl, nb_ctorVal,
      Core.coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

theorem restoreSafe_certTr {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock)
    (fams : List Fam) : RestoreSafe (certTr tr rec fams) b nuser = RestoreSafe tr b nuser := by
  unfold RestoreSafe auxNames; rw [certTr_aux_names]

theorem auxMembers_certTr {tr : Translated} {b : SBlock} {nuser : Nat} (rec : List RBlock)
    (fams : List Fam) : AuxMembers (certTr tr rec fams) b nuser = AuxMembers tr b nuser := by
  unfold AuxMembers; rw [certTr_aux_names]

def SameDom (e₁ e₂ : VEnv) : Prop := ∀ n, (e₁.constants n).isNone = (e₂.constants n).isNone

theorem addConst_sameDom {e₁ e₂ e₁' : VEnv} {n : Name} {c₁ c₂ : VConstant} (hd : SameDom e₁ e₂)
    (h : e₁.addConst n c₁ = some e₁') : ∃ e₂', e₂.addConst n c₂ = some e₂' ∧ SameDom e₁' e₂' := by
  have h₁ := addConst_fresh h
  have h₂ : e₂.constants n = none := by
    have := hd n; rw [h₁] at this; simpa using this.symm
  unfold VEnv.addConst at h ⊢
  rw [h₁] at h; rw [h₂]
  cases h
  refine ⟨_, rfl, fun m => ?_⟩
  by_cases hm : n = m <;> simp [hm, hd m]

theorem foldlM_addConst_sameDom {α β : Type} (f₁ : α → Name) (g₁ : α → VConstant)
    (f₂ : β → Name) (g₂ : β → VConstant) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.map f₁ = l₂.map f₂ → ∀ {e₁ e₂ e₁' : VEnv}, SameDom e₁ e₂ →
      l₁.foldlM (fun e x => e.addConst (f₁ x) (g₁ x)) e₁ = some e₁' →
      ∃ e₂', l₂.foldlM (fun e x => e.addConst (f₂ x) (g₂ x)) e₂ = some e₂' ∧ SameDom e₁' e₂'
  | [], [], _, _, _, _, hd, h => by cases h; exact ⟨_, rfl, hd⟩
  | [], _ :: _, hn, _, _, _, _, _ => by simp at hn
  | _ :: _, [], hn, _, _, _, _, _ => by simp at hn
  | x :: l₁, y :: l₂, hn, e₁, e₂, e₁', hd, h => by
    simp only [List.map_cons, List.cons.injEq] at hn
    simp only [List.foldlM_cons] at h ⊢
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m₂, hm₂, hd₂⟩ := addConst_sameDom (c₂ := g₂ y) hd hm
    rw [hn.1] at hm₂
    obtain ⟨e₂', h₂, hd'⟩ := foldlM_addConst_sameDom f₁ g₁ f₂ g₂ l₁ l₂ hn.2 hd₂ h
    exact ⟨e₂', by rw [hm₂]; exact h₂, hd'⟩

theorem nestedRecs_names_certTr (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock)
    (fams : List Fam) :
    (nestedRecs (certTr tr rec fams) b nuser).map (·.name) = (nestedRecs tr b nuser).map
        (·.name) := by
  simp [nestedRecs]

theorem addNested_certTr {tr : Translated} {b : SBlock} {nuser : Nat} {env env' : VEnv}
    (rec : List RBlock) (fams : List Fam) (hadd : addNested tr b nuser env = some env') :
    ∃ envB, addNested (certTr tr rec fams) b nuser env = some envB := by
  unfold addNested at hadd ⊢
  have hd₀ : SameDom env env := fun _ => rfl
  obtain ⟨e₁, h₁, hadd⟩ := Option.bind_eq_some_iff.mp hadd
  obtain ⟨f₁, hf₁, hd₁⟩ := foldlM_addConst_sameDom _ _ _ _ _ _ rfl hd₀ h₁
  obtain ⟨e₂, h₂, hadd⟩ := Option.bind_eq_some_iff.mp hadd
  obtain ⟨f₂, hf₂, hd₂⟩ := foldlM_addConst_sameDom _ _ (fun c : SCtor => c.name)
    (fun c => ({ uvars := b.uvars, type := (certTr tr rec fams).restore [] b.nparams c.type }
        : VConstant))
    _ _ rfl hd₁ h₂
  obtain ⟨e₃, h₃, -⟩ := Option.bind_eq_some_iff.mp hadd
  obtain ⟨f₃, hf₃, -⟩ := foldlM_addConst_sameDom _ _ (fun r : RecOut => r.name)
    (fun r => ({ uvars := b.recUvars, type := r.type } : VConstant))
    _ _ (nestedRecs_names_certTr tr b nuser rec fams).symm hd₂ h₃
  exact ⟨_, Option.bind_eq_some_iff.mpr ⟨f₁, hf₁, Option.bind_eq_some_iff.mpr ⟨f₂, hf₂,
    Option.bind_eq_some_iff.mpr ⟨f₃, hf₃, rfl⟩⟩⟩⟩

theorem certTr_aux_length (tr : Translated) (rec : List RBlock) (fams : List Fam) :
    (certTr tr rec fams).aux.length = tr.aux.length := by
  simp [certTr]

theorem certTr_aux_name (tr : Translated) (rec : List RBlock) (fams : List Fam) {i : Nat}
    (hi : i < (certTr tr rec fams).aux.length) (hi' : i < tr.aux.length) :
    (certTr tr rec fams).aux[i].name = tr.aux[i].name := by
  simp [certTr]

theorem auxOfCtor_isSome_congr {tr tr' : Translated} (ht : tr'.types = tr.types)
    (ha : tr'.aux.map (·.name) = tr.aux.map (·.name)) (c : Name) :
    (tr'.auxOfCtor? c).isSome = (tr.auxOfCtor? c).isSome := by
  unfold Translated.auxOfCtor?
  rw [ht, Bool.eq_iff_iff, List.find?_isSome, List.find?_isSome]
  have key : ∀ {l l' : List Aux}, l.map (·.name) = l'.map (·.name) → ∀ a ∈ l,
      ∃ a' ∈ l', a'.name = a.name := fun h a ha => by
    have : a.name ∈ _ := List.mem_map_of_mem (f := fun x : Aux => x.name) ha
    rw [h] at this
    obtain ⟨a', ha', he⟩ := List.mem_map.mp this
    exact ⟨a', ha', he⟩
  constructor
  · rintro ⟨a, ha', hp⟩
    obtain ⟨a', h1, h2⟩ := key ha a ha'
    exact ⟨a', h1, by simp only [h2]; exact hp⟩
  · rintro ⟨a, ha', hp⟩
    obtain ⟨a', h1, h2⟩ := key ha.symm a ha'
    exact ⟨a', h1, by simp only [h2]; exact hp⟩

theorem auxNs_certTr (tr : Translated) (rec : List RBlock) (fams : List Fam) (b : SBlock)
    (nuser : Nat) : auxNs (certTr tr rec fams) b nuser = auxNs tr b nuser :=
  auxNames_certTr tr rec fams b nuser

theorem auxMs_certTr (tr : Translated) (rec : List RBlock) (fams : List Fam) (b : SBlock)
    (nuser : Nat) : auxMs (certTr tr rec fams) b nuser = auxMs tr b nuser := by
  unfold auxMs; rw [auxNs_certTr]

theorem nRecConsts_names_certTr (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock)
    (fams : List Fam) :
    (nRecConsts (certTr tr rec fams) b nuser).map (·.1) = (nRecConsts tr b nuser).map (·.1) := by
  unfold nRecConsts
  simpa [List.map_map, Function.comp_def] using nestedRecs_names_certTr tr b nuser rec fams

theorem addFold_dom_of_names {e e' e₁ e₂ : VEnv} {cs cs' : List (Name × VConstant)}
    (hb : ∀ x, Dom e x → Dom e' x) (h : addFold e cs = some e₁) (h' : addFold e' cs' = some e₂)
    (hn : cs.map (·.1) = cs'.map (·.1)) (x : Name) (hx : Dom e₁ x) : Dom e₂ x := by
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases (addFold_spec h).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | he
  · have hm : x ∈ cs'.map (·.1) := hn ▸ List.mem_map.mpr ⟨y, hy, hyx⟩
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hm
    exact addFold_dom h' hy'
  · exact Dom.mono (addFold_spec h').2.2.1 (hb x (by unfold Dom; rw [he]; nofun))

theorem SameHead.instL {a₁ a₂ : Aux} (us : List VLevel) (h : SameHead a₁ a₂) :
    SameHead { a₁ with key := a₁.key.instL us } { a₂ with key := a₂.key.instL us } := by
  obtain ⟨hn, Ic, Ils₁, Ils₂, Ds₁, Ds₂, h₁, h₂⟩ := h
  exact ⟨hn, Ic, Ils₁.map (·.inst us), Ils₂.map (·.inst us), Ds₁.map (·.instL us),
    Ds₂.map (·.instL us), by simp only [headArgs_instL, h₁, VExpr.instL],
    by simp only [headArgs_instL, h₂, VExpr.instL]⟩

theorem auxOfCtor_slot_certTr {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock}
    {rec : List RBlock} {tr : Translated} {nuser : Nat} {fams : List Fam}
    {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
    (N : NWF M env env₁ envT b rec (certTr tr rec fams) nuser fams MJf envJf envJ₁f)
    {i : Nat} {a : Aux} (ha : tr.aux[i]? = some a) (hd : nuser + i < b.ntypes)
    {c : SCtor} (hc : c ∈ (b.types[nuser + i]!).ctors) : tr.auxOfCtor? c.name = some a := by
  have hnd : (b.types.flatMap fun t => t.ctors.map (·.name)).Nodup := by
    have := (List.nodup_append.mp N.S.hwf.syn.nodup).2.1
    simpa [SBlock.ctors, List.map_flatMap] using this
  have hlen : tr.aux.length = b.ntypes - nuser := by
    rw [← certTr_aux_length tr rec fams]; exact N.aux_length
  have hp : ∀ j (hj : j < tr.aux.length),
      (tr.types.find? (·.name == tr.aux[j].name)).any (·.ctors.any (·.1 == c.name)) =
        (b.types[nuser + j]'(by have : b.ntypes = b.types.length := rfl; omega)).ctors.any
          (·.name == c.name) := by
    intro j hj
    have hjb : nuser + j < b.types.length := by have : b.ntypes = b.types.length := rfl; omega
    have hjc : j < (certTr tr rec fams).aux.length := by rw [certTr_aux_length]; exact hj
    have hn := N.member_name (List.getElem?_eq_getElem hjc) hjb
    rw [certTr_aux_name tr rec fams hjc hj] at hn
    rw [← hn, ← getElem_eq_getElem! hjb, show tr.types = (certTr tr rec fams).types from rfl,
      N.find_type hjb, Option.any_some, (N.cert_get _ hjb).2]
    simp [List.any_map, Function.comp_def]
  have hi : i < tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
  have hai : tr.aux[i] = a := (List.getElem?_eq_some_iff.mp ha).2
  have hib : nuser + i < b.types.length := hd
  unfold Translated.auxOfCtor?
  refine List.find?_eq_some_iff_getElem.mpr ⟨?_, i, hi, hai, fun j hj => ?_⟩
  · rw [← hai, hp i hi]
    exact List.any_eq_true.mpr ⟨c, by rw [getElem_eq_getElem! hib]; exact hc, by simp⟩
  · have hjl : j < tr.aux.length := by omega
    have hjb : nuser + j < b.types.length := by have : b.ntypes = b.types.length := rfl; omega
    rw [hp j hjl]
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    intro c' hc' he
    have := nodup_flatMap_pos hnd hjb hib (x := c.name) (List.mem_map.mpr ⟨c', hc', he⟩)
      (List.mem_map.mpr ⟨c, by rw [getElem_eq_getElem! hib]; exact hc, rfl⟩)
    omega

/-- No auxiliary type or constructor of a nested block is declared by the environment the block is added to:
`env` lacks them, and the user types, user constructors and recursors added after are distinct names (`Syn.nodup`,
`RecNames`). -/
theorem auxNs_not_final {b : SBlock} {nuser : Nat} {tr : Translated} {env e₁ e₂ e₃ : VEnv}
    (hnd : (b.names ++ b.ctors.map (·.name)).Nodup) (hRN : RecNames b nuser = true)
    (hdn : (b.types.drop nuser).map (·.name) = tr.aux.map (·.name))
    (henv : ∀ c ∈ auxNs tr b nuser, ¬ Dom env c)
    (h1 : addFold env (nTypeConsts b nuser) = some e₁)
    (h2 : addFold e₁ (nCtorConsts tr b nuser) = some e₂)
    (h3 : addFold e₂ (nRecConsts tr b nuser) = some e₃)
    {c : Name} (hc : c ∈ auxNs tr b nuser) : ¬ Dom e₃ c := by
  have RN := RecNames.spec hRN
  have hsplit := List.nodup_append.mp hnd
  have hnames : b.names = (b.types.take nuser).map (·.name) ++ (b.types.drop nuser).map (·.name) := by
    rw [← List.map_append, List.take_append_drop]; rfl
  have hctors : b.ctors.map (·.name) = ((b.types.take nuser).flatMap (·.ctors)).map (·.name) ++
      ((b.types.drop nuser).flatMap (·.ctors)).map (·.name) := by
    rw [← List.map_append, ← List.flatMap_append, List.take_append_drop]; rfl
  have hcase : c ∈ (b.types.drop nuser).map (·.name) ∨
      c ∈ ((b.types.drop nuser).flatMap (·.ctors)).map (·.name) := by
    unfold auxNs auxNames at hc
    rcases List.mem_append.mp hc with h | h
    · left; rw [hdn]; exact h
    · right
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
      exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨t, ht, hc'⟩, rfl⟩
  have hblk : c ∈ b.names ∨ c ∈ b.ctors.map (·.name) := by
    rcases hcase with h | h
    · left; rw [hnames]; exact List.mem_append_right _ h
    · right; rw [hctors]; exact List.mem_append_right _ h
  intro hd
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hd
  rcases (addFold_spec h3).2.2.2.1 c ci hci with ⟨y, hy, hyc, -⟩ | hci
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    obtain ⟨d, hd', rfl⟩ := List.getElem_of_mem hr
    have hdb : d < b.ntypes := by rwa [nestedRecs_length] at hd'
    simp only at hyc
    subst hyc
    rw [nestedRecs_name tr b nuser hdb] at hblk
    split at hblk
    · rcases hblk with h | h
      · exact RN.rec_names _ (recName_mem hdb) h
      · exact RN.rec_ctors _ (recName_mem hdb) h
    · have hf : ((auxRecTable b nuser)[d - nuser]!).2 ∈ (auxRecTable b nuser).map (·.2) :=
        List.mem_map_of_mem (getElem!_mem' (by simp [auxRecTable]; omega))
      rcases hblk with h | h
      · exact RN.fin_names _ hf h
      · exact RN.fin_ctors _ hf h
  rcases (addFold_spec h2).2.2.2.1 c ci hci with ⟨y, hy, hyc, -⟩ | hci
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
    simp only at hyc
    subst hyc
    have hu : c'.name ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name) := List.mem_map_of_mem hc'
    rcases hcase with h | h
    · exact hsplit.2.2 _ (by rw [hnames]; exact List.mem_append_right _ h) _
        (by rw [hctors]; exact List.mem_append_left _ hu) rfl
    · have h2' := hsplit.2.1
      rw [hctors] at h2'
      exact (List.nodup_append.mp h2').2.2 _ hu _ h rfl
  rcases (addFold_spec h1).2.2.2.1 c ci hci with ⟨y, hy, hyc, -⟩ | hci
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    simp only at hyc
    subst hyc
    have hu : t.name ∈ (b.types.take nuser).map (·.name) := List.mem_map_of_mem ht
    rcases hcase with h | h
    · have h1' := hsplit.1
      rw [hnames] at h1'
      exact (List.nodup_append.mp h1').2.2 _ hu _ h rfl
    · exact hsplit.2.2 _ (by rw [hnames]; exact List.mem_append_left _ hu) _
        (by rw [hctors]; exact List.mem_append_right _ h) rfl
  · exact henv c hc (by unfold Dom; rw [hci]; nofun)

theorem step_nested_gen {M : CInterp V} {env env' envT : VEnv} {rec : List RBlock}
    {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) {u : UDecl} {b : SBlock} {tr : Translated}
    {fams : List Fam} (hlen : u.types.length ≤ tr.types.length)
    (hcert : b.Certifies u.uvars u.nparams tr.types) (hwf : b.WF env)
    (hsafe : RestoreSafe tr b u.types.length = true) (hfresh : AuxFresh b u.types.length env)
    (hmem : AuxMembers tr b u.types.length = true) (hRN : RecNames b u.types.length = true)
    (hT : b.add env = some envT)
    (hfams : FamsOK (certTr tr rec fams) b u.types.length rec env envT fams)
    (hok : CertsOK tr b u.types.length rec fams envT)
    (hbase : ∀ c ∈ b.ctors.map (·.name), M c = M₂ M b c)
    (hadd : addNested tr b u.types.length env = some env') :
    ∃ (MJf' : RBlock → CInterp V) (envJf' envJ₁f' : RBlock → VEnv),
      IsModel (Mrec M b u.types.length) (addCertified tr b u.types.length rec fams env') ∧
        Good (addCertified tr b u.types.length rec fams env') ∧
        RecInv (Mrec M b u.types.length) (addCertified tr b u.types.length rec fams env')
          (rec ++ [{ b, nuser := u.types.length, tr }]) MJf' envJf' envJ₁f' ∧
        env ≤ addCertified tr b u.types.length rec fams env' ∧
        ∀ c, Dom env c → Mrec M b u.types.length c = M c := by
  obtain ⟨env₁, -, -, hwt, -⟩ := add_spec hT
  have S : Setting M env env₁ b := ⟨hM, hG, hwf, hwt⟩
  have hcert' : b.Certifies b.uvars b.nparams tr.types := by
    have h := hcert; rw [← hcert.1, ← hcert.2.1] at h; exact h
  have N : NWF M env env₁ envT b rec (certTr tr rec fams) u.types.length fams MJf envJf envJ₁f :=
    { S, cert := hcert', hT, famsOK := hfams, base := hbase,
      safe := by rw [restoreSafe_certTr]; exact hsafe,
      fresh := hfresh, members := by rw [auxMembers_certTr]; exact hmem, canon := I.canon }
  have hnl : u.types.length ≤ b.ntypes := by
    have h : u.types.length ≤ (certTr tr rec fams).types.length := hlen
    rw [N.cert_length] at h; exact h
  obtain ⟨envB, hB⟩ := addNested_certTr rec fams hadd
  obtain ⟨e₁, e₂B, e₃B, e₂T, e₃T, h1, h2B, h3B, hBeq, hfin, hrecu, hctu, h2T, h3T, hT'⟩ :=
    addNested_facts N hRN hnl hB
  obtain ⟨e₁', e₂, e₃, h1', h2, h3, rfl⟩ := addNested_spec hadd
  obtain rfl : e₁ = e₁' := Option.some.inj (h1.symm.trans h1')
  have hd₂ : ∀ x, Dom e₂B x → Dom e₂ x :=
    addFold_dom_of_names (fun _ h => h) h2B h2 (by simp [nCtorConsts])
  have hd₃ : ∀ x, Dom e₃B x → Dom e₃ x :=
    addFold_dom_of_names hd₂ h3B h3 (nRecConsts_names_certTr tr b _ rec fams)
  have hle₁₂ := (addFold_spec h2).2.2.1
  have hle₂₃ := (addFold_spec h3).2.2.1
  have hle₃ : e₃ ≤ nIotaFold tr b u.types.length e₃ := le_foldl_addDefEq _ _
  have hagree := fun {ls : List Nat} (hl : ls.length = b.uvars) =>
    N.aux_agree hRN hfin hrecu hctu h1 h2B h2T h3T hT' hok hl
  have hsame : List.Forall₂ SameHead (certTr tr rec fams).aux tr.aux :=
    List.Forall₂.imp (fun _ _ h => AuxAgree.sameHead h)
      (hagree (List.length_replicate (n := b.uvars) (a := 0)))
  have hkeyS : ∀ a ∈ tr.aux, Scoped (Dom e₃) b.nparams a.key := fun a ha => by
    have hks := N.kernel_key_scoped hRN hfin hrecu hctu h1 h2B h2T h3T hT' hok ha
    refine ⟨hks.1, hks.2.mono fun c hc => ?_⟩
    rcases hc with ⟨hc, hna⟩ | hc | ⟨d, hd, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Dom.mono (VEnv.LE.trans hle₁₂ hle₂₃)
        (N.dom₁_e₁ h1 hc (by rw [certTr_aux_names]; exact hna))
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact Dom.mono hle₂₃ (addFold_dom h2 (List.mem_map.mpr ⟨c', hc', rfl⟩))
    · have hdb : d < b.ntypes := by omega
      have hdl : d < (nestedRecs tr b u.types.length).length := by
        rw [nestedRecs_length]; exact hdb
      have hname := nestedRecs_name tr b u.types.length hdb
      rw [ite_eq_left hd] at hname
      rw [← hname]
      exact addFold_dom h3 (List.mem_map.mpr ⟨_, List.getElem_mem hdl, rfl⟩)
    · exact hd₃ _ (NWF.fin_dom h3B hp)
  have RC : ∀ {ls : List Nat}, ls.length = b.uvars →
      RestoreHyp (Mrec M b u.types.length) (Mrec M b u.types.length) ls tr []
        (auxNs tr b u.types.length) (auxMs tr b u.types.length) (ownLevels b.uvars) b.nparams
        (fun xs => Ext M ls b.params [] xs) := fun hl => by
    have H := (N.restoreHyp_ctor hRN hfin hrecu hctu hl).rekey (tr₂ := tr) rfl (hagree hl)
    rw [auxNs_certTr, auxMs_certTr] at H
    exact H
  have RR : ∀ ls' : List Nat,
      RestoreHyp (Mrec M b u.types.length) (Mrec M b u.types.length) ls'
        (shiftTr tr b.blockLevels) (auxRecTable b u.types.length) (auxNs tr b u.types.length)
        (auxMs tr b u.types.length) b.blockLevels b.nparams
        (fun xs => Ext M (blev b ls') b.params [] xs) := fun ls' =>
    (RC (blev_length b ls')).shift b.blockLevels rfl (blev_length b ls') (fun p hp => by
      obtain ⟨i, hi, he⟩ := mem_auxRecTable hp
      unfold auxMs; rw [he]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      (fun _ hp => by have h := N.auxRec_not_ns hRN hp; rw [auxNs_certTr] at h; exact h)
      (fun c _ => NWF.Mrec_rename hRN c)
  have SC : ScopeHyp tr [] (auxNs tr b u.types.length) (auxMs tr b u.types.length) b.nparams
      (Dom env₁) (Dom e₃) := by
    have H := ((N.scopeHyp_ctor h1 h2B).mono_target fun x hx => Dom.mono hle₂₃ (hd₂ x hx)).rekey
      (tr₂ := tr) rfl hsame hkeyS
    rw [auxNs_certTr, auxMs_certTr] at H
    exact H
  have SR : ScopeHyp (shiftTr tr b.blockLevels) (auxRecTable b u.types.length)
      (auxNs tr b u.types.length) (auxMs tr b u.types.length) b.nparams
      (Dom (iotaFold b e₃T)) (Dom e₃) := by
    have hsameS : List.Forall₂ SameHead (shiftTr (certTr tr rec fams) b.blockLevels).aux
        (shiftTr tr b.blockLevels).aux :=
      forall₂_map (fun _ _ h => SameHead.instL b.blockLevels h) hsame
    have H := ((N.scopeHyp_rec hRN h1 h2B h3B h2T h3T).mono_target fun x hx => hd₃ x hx).rekey
      (tr₂ := shiftTr tr b.blockLevels) rfl hsameS (fun a' ha' => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        have h := hkeyS a ha
        exact ⟨h.1.instL, constsIn_instL.mpr h.2⟩)
    rw [auxNs_certTr, auxMs_certTr] at H
    exact H
  obtain ⟨hM', hG'⟩ := N.model_addNested hRN hfin hrecu hctu h1 h2 h3 h2T h3T hT' RC RR SC SR hsafe
  have hle₁' : e₁ ≤ nIotaFold tr b u.types.length e₃ := VEnv.LE.trans
      (VEnv.LE.trans hle₁₂ hle₂₃) hle₃
  have hle₂' : e₂ ≤ nIotaFold tr b u.types.length e₃ := VEnv.LE.trans hle₂₃ hle₃
  have hle := VEnv.LE.trans (addFold_spec h1).2.2.1 hle₁'
  have hMd := fun {x} (hx : Dom env₁ x) => N.Mrec_dom₁ hRN hfin hrecu hctu hx
  have hag : ∀ c, Dom env c → Mrec M b u.types.length c = M c := fun c hc =>
    (hMd (Dom.mono S.le₁ hc)).trans (S.agree hc)
  have htake : ∀ d < u.types.length, b.types[d]! ∈ b.types.take u.types.length := fun d hd => by
    rw [getElem!_types (show d < b.ntypes by omega)]
    have hdl : d < b.types.length := show d < b.ntypes by omega
    exact List.mem_iff_getElem.mpr ⟨d, by
        simp only [List.length_take]; omega, by rw [List.getElem_take]; rfl⟩
  have hctor_user : ∀ d < u.types.length, ∀ q (c : SCtor), (ctorsOf b d)[q]? = some c →
      c ∈ (b.types.take u.types.length).flatMap (·.ctors) := fun d hd q c hcq =>
    List.mem_flatMap.mpr ⟨b.types[d]!, htake d hd, List.mem_of_getElem? hcq⟩
  have hctv : ∀ d < b.ntypes, ∀ q (c : SCtor), (ctorsOf b d)[q]? = some c →
      Mrec M b u.types.length c.name = fun ls => Setting.ctorVal b (Setting.Mc M b) ls q c :=
    fun d hd q c hcq => by
      have hdT : Dom (iotaFold b e₃T) c.name :=
        Dom.mono (VEnv.LE.trans (addFold_spec h3T).2.2.1 (le_iotaFold b e₃T))
          (BlockModel.Setting.ctor_dom h2T (mem_ctors_name hcq))
      exact (N.hagT hRN hfin h2T h3T hdT).trans (BlockModel.Setting.hctor₃ h2T h3T d hd q c hcq)
  have hct : ∀ d < u.types.length, ∀ q (c : SCtor), (ctorsOf b d)[q]? = some c →
      Dom (nIotaFold tr b u.types.length e₃) c.name ∧
        Mrec M b u.types.length c.name = fun ls => Setting.ctorVal b (Setting.Mc M b) ls q c :=
    fun d hd q c hcq => ⟨Dom.mono hle₂' (addFold_dom h2 (List.mem_map.mpr
        ⟨c, hctor_user d hd q c hcq, rfl⟩)),
      hctv d (by omega) q c hcq⟩
  have hdomU : ∀ d < u.types.length, Dom (nIotaFold tr b u.types.length e₃) (b.types[d]!).name :=
    fun d hd => Dom.mono hle₁' (addFold_dom h1 (List.mem_map.mpr ⟨_, htake d hd, rfl⟩))
  have haux : ∀ σ < b.ntypes, ¬ σ < u.types.length → ∃ a, tr.aux[σ - u.types.length]? = some a ∧
      (b.types[σ]!).name = a.name := fun σ hσ hu => by
    have hl := N.aux_length
    have hlc := certTr_aux_length tr rec fams
    have hi : σ - u.types.length < tr.aux.length := by omega
    have hic : σ - u.types.length < (certTr tr rec fams).aux.length := by omega
    have hn := N.member_name (List.getElem?_eq_getElem hic)
      (by omega : u.types.length + (σ - u.types.length) < b.ntypes)
    rw [Nat.add_sub_cancel' (by omega), certTr_aux_name tr rec fams hic hi] at hn
    exact ⟨_, List.getElem?_eq_getElem hi, hn⟩
  have hkey : ∀ σ, ¬ σ < u.types.length → ∀ a, tr.aux[σ - u.types.length]? = some a →
      ({ b, nuser := u.types.length, tr } : RBlock).slotKey σ = some a.key := fun σ hu a ha => by
    unfold RBlock.slotKey; simp only [ite_eq_right hu, ha, Option.map_some]
  have hdomT : ∀ x, Dom env₁ x → Dom (iotaFold b e₃T) x := fun x hx =>
    Dom.mono (VEnv.LE.trans (addFold_spec h3T).2.2.1 (le_iotaFold b e₃T)) (Dom.mono (addFold_spec h2T).2.2.1 hx)
  have hdomC : ∀ x ∈ b.ctors.map (·.name), Dom (iotaFold b e₃T) x := fun x hx =>
    Dom.mono (VEnv.LE.trans (addFold_spec h3T).2.2.1 (le_iotaFold b e₃T)) (BlockModel.Setting.ctor_dom h2T hx)
  have hfin₃ : ∀ {c}, c ∈ auxNames tr b u.types.length → ¬ Dom e₃ c := fun hc =>
    auxNs_not_final N.S.hwf.syn.nodup hRN
      (by have h := N.drop_names; rw [certTr_aux_names] at h; exact h)
      (fun c hc => N.auxMs_not_dom (by rw [auxMs_certTr]; exact List.mem_append_left _ hc)) h1' h2 h3 hc
  have C : CanonR (Mrec M b u.types.length) (nIotaFold tr b u.types.length e₃)
      { b, nuser := u.types.length, tr } M env env₁ :=
    { setting := S, le := hle, agree := hag,
      syn := ⟨by
          show u.types.length + tr.aux.length = b.ntypes
          have h1 := N.aux_length; rw [certTr_aux_length] at h1; omega,
        by have h := N.drop_names; rw [certTr_aux_names] at h; exact h,
        fun c => by
          have h := N.auxCtor_iff c
          rw [auxOfCtor_isSome_congr (tr := tr) (tr' := certTr tr rec fams) rfl
            (certTr_aux_names tr rec fams)] at h
          exact h,
        fun c hc => by
          obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
          have := List.all_eq_true.mp (List.all_eq_true.mp N.fresh.1 t ht) c' hc'
          simpa [Option.isNone_iff_eq_none] using this⟩,
      slots := fun σ hσ => by
        by_cases hu : σ < u.types.length
        · exact userSlot (r := { b, nuser := u.types.length, tr }) hu hnl (hdomU σ hu)
            (hMd (S.type_dom hσ))
        obtain ⟨a, ha, hn⟩ := haux σ hσ hu
        have haM : a ∈ tr.aux := List.mem_of_getElem? ha
        have hks := hkeyS a haM
        obtain ⟨Ic, Ils, Ds, hh⟩ :=
          (RC (List.length_replicate (n := b.uvars) (a := 0))).key_head a haM
        have hk' := appN_headArgs a.key
        rw [hh] at hk'
        refine ⟨a.key, hkey σ hu a ha, hks.1, hks.2.mono fun c hc => Dom.mono hle₃ hc,
          ⟨_, _, _, hk'.symm⟩, fun ls ρ hl hρ => ?_⟩
        have H := RC hl
        rw [← H.aux a haM ρ (by rw [Ext.length_eq _ _ hρ]; rfl) hρ, ownLevels_eval hl]
        show ρ.foldl app (Mrec M b u.types.length a.name ls) = _
        rw [← hn]
        exact congrArg (fun F => ρ.foldl app (F ls)) (hMd (S.type_dom hσ)),
      slotCtors := fun σ hσ q c hc => by
        have hσb : σ < b.ntypes := hσ
        by_cases hu : σ < u.types.length
        · exact userSlotCtor (r := { b, nuser := u.types.length, tr }) hu hnl (hct σ hu q c hc)
        intro k hk Ic Ils Ds hh
        obtain ⟨a, ha, hn⟩ := haux σ hσ hu
        rw [hkey σ hu a ha, Option.some.injEq] at hk
        subst hk
        have hca : tr.auxOfCtor? c.name = some a := auxOfCtor_slot_certTr N ha (by omega) (by
          rw [Nat.add_sub_cancel' (by omega)]; exact List.mem_of_getElem? hc)
        show Dom _ (c.name.replacePrefix (b.types[σ]!).name Ic) ∧ _
        rw [hn]
        refine ⟨Dom.mono hle₃ (SC.ctor c.name a hca Ic Ils Ds hh), fun ls ρ hl hρ => ?_⟩
        have H := RC hl
        rw [← H.ctor c.name a hca Ic Ils Ds hh ρ (by rw [Ext.length_eq _ _ hρ]; rfl) hρ,
          ownLevels_eval hl, hctv σ hσ q c hc]
      recs := fun h hd _ => absurd (N.cert_length.symm.trans (congrArg List.length
          h)) (Nat.pos_iff_ne_zero.mp hd),
      agreeAll := fun h hd _ => absurd (N.cert_length.symm.trans (congrArg List.length
          h)) (Nat.pos_iff_ne_zero.mp hd)
      auxNil := fun h hd => absurd (N.cert_length.symm.trans (congrArg List.length
          h)) (Nat.pos_iff_ne_zero.mp hd),
      nest := fun _ => {
        safe := hsafe,
        userTy := fun d hd => ⟨hdomU d hd, N.hagT hRN hfin h2T h3T (hdomT _ (S.type_dom (by have : d < u.types.length := hd; omega)))⟩,
        userCtor := fun d hd q c hcq => ⟨(hct d hd q c hcq).1,
          N.hagT hRN hfin h2T h3T (hdomC _ (mem_ctors_name hcq))⟩,
        ctorDom := fun c a hca Ic Ils Ds hh => Dom.mono hle₃ (SC.ctor c a hca Ic Ils Ds hh),
        keyClean := fun a ha => mentions_eq_false_of_constsIn (fun _ hc hd => hfin₃ hc hd) (SC.key a ha).2,
        ctorClean := fun c a hca Ic Ils Ds hh hm => hfin₃ hm (SC.ctor c a hca Ic Ils Ds hh),
        restore := fun ls hl => by
          have hX : canonX (Mrec M b u.types.length) M { b, nuser := u.types.length, tr } =
              Mrec M b u.types.length := by
            funext x
            unfold canonX
            split
            · rename_i hx
              refine (N.hagT hRN hfin h2T h3T ?_).symm
              rcases List.mem_append.mp hx with hx | hx
              · have hdn : (b.types.drop u.types.length).map (·.name) = tr.aux.map (·.name) := by
                  have h := N.drop_names; rw [certTr_aux_names] at h; exact h
                rw [← hdn] at hx
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
                obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop ht)
                have := S.type_dom (j := d) hd
                rw [← getElem_eq_getElem! hd] at this
                exact hdomT _ this
              · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hx
                obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
                exact hdomC _ (List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨t, List.mem_of_mem_drop ht, hc'⟩, rfl⟩)
            · rfl
          rw [hX]
          exact RC hl },
      nestAdd := fun _ => ⟨_, _, h2T, h3T⟩ }
  obtain ⟨hMB, hGB⟩ := exists_model_addNested N hRN hnl hB
  have hCB : ∀ x ∈ nCtorConsts (certTr tr rec fams) b u.types.length ++
      nRecConsts (certTr tr rec fams) b u.types.length, envB.constants x.1 = some x.2 := by
    intro x hx
    rw [hBeq, nIotaFold, constants_foldl_addDefEq]
    rcases List.mem_append.mp hx with hx | hx
    · exact (addFold_spec h3B).2.2.1.1 (addFold_get h2B hx)
    · exact addFold_get h3B hx
  have hdB : ∀ y, Dom envB y → Dom (nIotaFold tr b u.types.length e₃) y := fun y hy => by
    have h3 : Dom e₃B y := by
      unfold Dom at hy ⊢; rwa [hBeq, nIotaFold, constants_foldl_addDefEq] at hy
    have h := hd₃ y h3
    unfold Dom at h ⊢; rwa [nIotaFold, constants_foldl_addDefEq]
  obtain ⟨hM'', hG''⟩ := foldl_addDefEq (dfs := certTypings tr b u.types.length rec fams) hM' hG'
    fun df hdf => by
      unfold certTypings at hdf
      split at hdf
      · cases hdf
      rcases List.mem_append.mp hdf with hdf | hdf
      rotate_left
      · have hdfB : envB.defeqs df := by
          rw [hBeq, nIotaFold]; exact defeqs_foldl _ _ _ (.inr hdf)
        obtain ⟨⟨hl, ht⟩, hr, -⟩ := hGB.1.2 hdfB
        obtain ⟨⟨cl, ct⟩, cr, -⟩ := hGB.2.2 hdfB
        exact ⟨hMB.defeq hdfB, ⟨hl, cl.mono hdB⟩, ⟨hr, cr.mono hdB⟩, ⟨ht, ct.mono hdB⟩⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ nCtorConsts (certTr tr rec fams) b u.types.length ++
          nRecConsts (certTr tr rec fams) b u.types.length,
          df = { uvars := x.2.uvars, lhs := .const x.1 (ownLevels x.2.uvars),
                 rhs := .const x.1 (ownLevels x.2.uvars), type := x.2.type } := by
        simp only [List.mem_append, List.mem_map] at hdf
        rcases hdf with ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩
        · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), rfl⟩
      have hci := hCB x hx
      obtain ⟨_, hcl, -⟩ := hGB.1.1 hci
      obtain ⟨_, hcs, -⟩ := hGB.2.1 hci
      have hdom : Dom envB x.1 := by simp [Dom, hci]
      refine ⟨fun ls hl ρ => ⟨rfl, ?_⟩, ⟨trivial, hdB _ hdom⟩, ⟨trivial, hdB _ hdom⟩,
        ⟨hcl, hcs.mono hdB⟩⟩
      have h := hMB.const hci ls hl ρ
      simp only [interp]
      rwa [show (ownLevels x.2.uvars).map (VLevel.eval ls) = ls from map_eval_params hl]
  exact ⟨_, _, _, hM'', hG'', (I.push hle hag C).mono (le_foldl_addDefEq _ _) fun _ _ => rfl,
    VEnv.LE.trans hle (le_foldl_addDefEq _ _), hag⟩

theorem step_nested {M : CInterp V} {env env' : VEnv} {rec : List RBlock}
    {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) {u : UDecl} {b : SBlock} {tr : Translated}
    {fams : List Fam} (htr : TrExtends u tr)
    (hnwf : NestedWF tr b u.types.length rec env u fams)
    (hadd : addNested tr b u.types.length env = some env') :
    ∃ (M' : CInterp V) (MJf' : RBlock → CInterp V) (envJf' envJ₁f' : RBlock → VEnv),
      IsModel M' (addCertified tr b u.types.length rec fams env') ∧
          Good (addCertified tr b u.types.length rec fams env') ∧
        RecInv M' (addCertified tr b u.types.length rec fams env')
            (rec ++ [{ b, nuser := u.types.length, tr }])
          MJf' envJf' envJ₁f' ∧
        env ≤ addCertified tr b u.types.length rec fams env' ∧ ∀ c, Dom env c → M' c = M c := by
  obtain ⟨hcert, hwf, hsafe, hfresh, hmem, hRN, envT, hT, hfams, hcok⟩ := hnwf
  obtain ⟨e₁, e₂, -, h1, h2, -⟩ := add_spec hT
  have S₀ : Setting M env e₁ b := ⟨hM, hG, hwf, h1⟩
  have hag₀ : ∀ c, Dom env c → M c = M₂ M b c := fun c hc => by
    rw [M₂_other fun h => BlockModel.Setting.ctor_fresh h2 h (Dom.mono S₀.le₁ hc)]
    exact (S₀.agree hc).symm
  obtain ⟨MJf', envJf', envJ₁f', h⟩ := step_nested_gen (IsModel.congr hM hG fun c h =>
      (hag₀ c h).symm)
    hG (I.mono VEnv.LE.rfl fun c h => (hag₀ c h).symm) htr.1 hcert hwf
        hsafe hfresh
    hmem hRN hT hfams hcok (fun c hc => S₀.M₂_base hag₀ (Or.inl hc)) hadd
  obtain ⟨hM', hG', I', hle, hag⟩ := h
  exact ⟨_, MJf', envJf', envJ₁f', hM', hG', I', hle, fun c hc => (hag c hc).trans (hag₀ c hc).symm⟩

theorem quot_newNotLit {env env' : VEnv} (h : env.addQuot = some env') :
    ∀ c, Dom env' c → ¬ Dom env c → IsLitNameG c = false := fun c h1 h2 => by
  have hm := QuotId.addQuot_new h c h1 h2
  simp only [QuotId.quotNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

/-- G2 (`Admits.smallProj`): the hidden projections of a recorded block's small member are read as the decoder
(Model/SmallProj.lean). A nested record goes through `SmallProj.smallProj_model_nested`. -/
theorem step_smallProj {env env' : VEnv} {rec : List RBlock} {M : CInterp V} {MJf : RBlock → CInterp V}
    {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) (hI : LitInv M env) {r : RBlock} (hr : r ∈ rec) {j : Nat}
    (hjn : j < r.nuser) {c : SCtor} (hsc : r.b.smallCtor? j = some c) {nm : Nat → Name}
    (hnl : ∀ i < c.fields.length, IsLitNameG (nm i) = false)
    (hrn : ∀ i < c.fields.length, nm i ∉ r.restoredNames) (hadd : r.addPiProj nm j c env = some env') :
    ∃ M', IsModel M' env' ∧ Good env' ∧ RecInv M' env' rec MJf envJf envJ₁f ∧ LitInv M' env' ∧
      env ≤ env' ∧ ∀ x, Dom env x → M' x = M x := by
  have hC := I.canon r hr
  obtain ⟨-, hnz, hj, hcs⟩ := SmallProj.smallCtor_spec hsc
  by_cases htr : r.tr.types = []
  · obtain ⟨e₂, e₃, h2, h3, hall⟩ := hC.agreeAll htr (by omega) (by simp [hnz])
    obtain ⟨M', hM', hG', hle, hag, hnew⟩ := SmallProj.Setting.smallProj_model hC.setting h2 h3 hM hG
      (fun x hx => hall x (Dom.mono (addFold_spec h3).2.2.1 hx))
      hnz hcs rfl (hC.auxNil htr (by omega)) hadd
    refine ⟨M', hM', hG', I.mono hle hag, hI.mono hle hag fun x h1 h2 => ?_, hle, hag⟩
    obtain ⟨i, hi, rfl⟩ := hnew x h1 h2
    exact hnl i hi
  · obtain ⟨M', hM', hG', hle, hag, hnew⟩ := SmallProj.smallProj_model_nested hM hG hC htr hjn hnz hcs hrn hadd
    refine ⟨M', hM', hG', I.mono hle hag, hI.mono hle hag fun x h1 h2 => ?_, hle, hag⟩
    obtain ⟨i, hi, rfl⟩ := hnew x h1 h2
    exact hnl i hi

/-- G15 (`Admits.smallEta`): structure eta through a small member's hidden projections holds in the model already
built, since its projections satisfy their iota rules (`SmallProj.Setting.smallEta_law`). A nested record
goes through `SmallProj.smallEta_model_nested`. -/
theorem step_smallEta {env : VEnv} {rec : List RBlock} {M : CInterp V} {MJf : RBlock → CInterp V}
    {envJf envJ₁f : RBlock → VEnv} (hM : IsModel M env) (hG : Good env)
    (I : RecInv M env rec MJf envJf envJ₁f) {r : RBlock} (hr : r ∈ rec) {j : Nat} (hjn : j < r.nuser)
    {c : SCtor} (hsc : r.b.smallCtor? j = some c) (hidx : (r.b.types[j]!).indices = []) {nm : Nat → Name}
    (hrn : ∀ i < c.fields.length, nm i ∉ r.restoredNames)
    (hk : ∀ i < c.fields.length,
      env.constants (nm i) = some ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩)
    (hδ : ∀ i < c.fields.length, env.defeqs (r.piIota nm c i)) :
    IsModel M (env.addDefEq (r.b.etaRulePM nm j c)) ∧ Good (env.addDefEq (r.b.etaRulePM nm j c)) := by
  have hC := I.canon r hr
  obtain ⟨-, hnz, hj, hcs⟩ := SmallProj.smallCtor_spec hsc
  by_cases htr : r.tr.types = []
  · obtain ⟨e₂, e₃, h2, h3, hall⟩ := hC.agreeAll htr (by omega) (by simp [hnz])
    have hres : ∀ e, r.restoreP e = e := fun e => by
      simp [RBlock.restoreP, hC.auxNil htr (by omega)]
    have hδ' : ∀ i < c.fields.length, env.defeqs (r.b.projIotaPM nm c i) := fun i hi => by
      have := hδ i hi
      simp only [RBlock.piIota, hres] at this
      exact this
    have hall₂ : ∀ x, Dom e₂ x → Dom env x ∧ M x = M₃ (MJf r) r.b x := fun x hx =>
      hall x (Dom.mono (addFold_spec h3).2.2.1 hx)
    obtain ⟨hlS, hrS, htS⟩ := SmallProj.Setting.etaRulePM_scoped hC.setting h2 h3 (P := Dom env)
      (fun x h => (hall₂ x h).1) hcs fun i hi => by unfold Dom; rw [hk i hi]; nofun
    exact ⟨hM.addDefEq fun ls hl ρ => SmallProj.Setting.smallEta_law hC.setting h2 h3
      (fun x h => (hall₂ x h).2) hcs hidx hl (fun i hi => (hM.defeq (hδ' i hi) ls hl []).1) ρ,
      Good.addDefEq hG hlS hrS htS⟩
  · exact SmallProj.smallEta_model_nested hM hG hC htr hjn hcs hidx hrn hk hδ

/-- An admitted environment over a good modelled base whose literal constants read as their templates has a
model extending the base's, in which they still do. -/
theorem Admits.model {base env : VEnv} {rec : List RBlock} {M : CInterp V} (hM : IsModel M base)
    (hb : Good base) (hL : LitInv M base) (H : Admits base env rec) :
    ∃ (M' : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M' env ∧ Good env ∧ RecInv M' env rec MJf envJf envJ₁f ∧ LitInv M' env ∧
        base ≤ env ∧ ∀ c, Dom base c → M' c = M c := by
  induction H with
  | base => exact ⟨M, fun _ => M, fun _ => base, fun _ => base, hM, hb, RecInv.empty _ _ _ _ _, hL,
      VEnv.LE.rfl, fun _ _ => rfl⟩
  | «opaque» _ hci hadd hres ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    have hfr := addConst_fresh hadd
    refine ⟨_, MJf, envJf, envJ₁f, (hM.addConst hG hci hadd).1, hG.addConst hci hadd,
      I.mono (VEnv.addConst_le hadd) fun c hc => ?_, hI.addConst hG hci hadd hres,
      VEnv.LE.trans hle (VEnv.addConst_le hadd), fun c hc => ?_⟩
    · simp only [ite_eq_right (fun h : c = _ => hc (h ▸ hfr))]
    · funext ls
      simp only [ite_eq_right (fun h : c = _ => Dom.mono hle hc (h ▸ hfr))]
      exact congrFun (hfr₀ c hc) ls
  | @«def» env env' _ ci _ hci hadd hres ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    have hfr := addConst_fresh hadd
    obtain ⟨hM', -, hdf⟩ := hM.addConst hG hci hadd
    have hle' : env ≤ env'.addDefEq ci.toDefEq :=
      VEnv.LE.trans (VEnv.addConst_le hadd) ⟨fun h => h, fun h => Or.inr h⟩
    refine ⟨_, MJf, envJf, envJ₁f, ⟨fun h => hM'.const h, fun {df} h ls hl ρ => ?_⟩,
      hG.addDef hci hadd, I.mono hle' fun c hc => ?_,
      LitInv.addDefEq (hI.addConst hG hci hadd fun h => absurd (hres.symm.trans h) nofun),
      VEnv.LE.trans hle hle', fun c hc => ?_⟩
    · rcases h with rfl | h
      · exact hdf ls hl ρ
      · exact hM'.defeq h ls hl ρ
    · simp only [ite_eq_right (fun h : c = _ => hc (h ▸ hfr))]
    · funext ls
      simp only [ite_eq_right (fun h : c = _ => Dom.mono hle hc (h ▸ hfr))]
      exact congrFun (hfr₀ c hc) ls
  | plain _ hwf hadd hnl ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hle', hag⟩ := step_plain hM hG I hwf hadd
    exact ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hI.mono hle' hag (not_dom_of_newNotLit hnl),
      VEnv.LE.trans hle hle', fun c hc => (hag c (Dom.mono hle hc)).trans (hfr₀ c hc)⟩
  | plainNoEta _ hwf hadd hnl ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hle', hag⟩ := step_plainNoEta hM hG I hwf hadd
    exact ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hI.mono hle' hag (not_dom_of_newNotLit hnl),
      VEnv.LE.trans hle hle', fun c hc => (hag c (Dom.mono hle hc)).trans (hfr₀ c hc)⟩
  | @etaProj env rec b c nm H hb hη hlen hk hδ ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    have hC := I.canon _ hb
    obtain ⟨t, ht, -, -, hc, -⟩ := etaCtor_spec hη
    have hle₁ := setting_le H hb hC.le hC.setting.hwt
    have R : ProjRec _ _ t _ _ := ⟨ht, hc, hlen, hk, hδ⟩
    obtain ⟨hlS, hrS, htS⟩ := etaRuleP_scoped hC hle₁ R
    have hle' : env ≤ env.addDefEq (b.etaRuleP (nm.getD · .anonymous) c) :=
        ⟨fun h => h, fun h => Or.inr h⟩
    exact ⟨M', MJf, envJf, envJ₁f, hM.addDefEq fun ls hl ρ => etaRuleP_law hM hC hle₁ R hη hl ρ,
      Good.addDefEq hG hlS hrS htS, I.mono hle' fun _ _ => rfl, hI.addDefEq, VEnv.LE.trans hle hle',
      hfr₀⟩
  | smallProj _ hr hjn hsc hnl hrn hadd ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨M'', hM'', hG'', I'', hI'', hle', hag⟩ := step_smallProj hM hG I hI hr hjn hsc hnl hrn hadd
    exact ⟨M'', MJf, envJf, envJ₁f, hM'', hG'', I'', hI'', VEnv.LE.trans hle hle',
      fun c hc => (hag c (Dom.mono hle hc)).trans (hfr₀ c hc)⟩
  | @smallEta env rec r j c nm _ hr hjn hsc _ hidx hrn hk hδ ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨hM', hG'⟩ := step_smallEta hM hG I hr hjn hsc hidx hrn hk hδ
    have hle' : env ≤ env.addDefEq (r.b.etaRulePM nm j c) := ⟨fun h => h, fun h => Or.inr h⟩
    exact ⟨M', MJf, envJf, envJ₁f, hM', hG', I.mono hle' fun _ _ => rfl, hI.addDefEq,
      VEnv.LE.trans hle hle', hfr₀⟩
  | coreRecord _ hNe _ ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨e, he, hle'⟩ := hNe
    exact ⟨M', _, _, _, hM, hG, I.push VEnv.LE.rfl (fun _ _ => rfl) (nb_canonR hM ⟨e, he, hle'.trans hle⟩), hI,
      hle, hfr₀⟩
  | nested _ htr hnwf hadd hnl ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hle', hag⟩ :=
        step_nested hM hG I htr hnwf hadd
    exact ⟨M'', MJf', envJf', envJ₁f', hM'', hG'', I'', hI.mono hle' hag (not_dom_of_newNotLit hnl),
      VEnv.LE.trans hle hle', fun c hc => (hag c (Dom.mono hle hc)).trans (hfr₀ c hc)⟩
  | @litEq env rec s _ hc h ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    have hd : Dom env (litName s) := by unfold Dom; rw [hc]; nofun
    obtain ⟨hcS, hcT, hcA⟩ := h.closedN' hG.1 trivial
    obtain ⟨dS, -, dA⟩ := IsDefEq.constsIn hG.2 h nofun
    have hle' : env ≤ env.addDefEq (litRule s) := ⟨fun h => h, fun h => Or.inr h⟩
    exact ⟨M', MJf, envJf, envJ₁f, hM.addDefEq (litEq_law hM hG hI hc h),
      Good.addDefEq hG ⟨trivial, hd⟩ ⟨hcS, dS⟩ ⟨hcA, dA⟩, I.mono hle' fun _ _ => rfl, hI.addDefEq,
      VEnv.LE.trans hle hle', hfr₀⟩
  | @litEqQ env rec s _ hc h ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    have hd : Dom env (litNameQ s) := by unfold Dom; rw [hc]; nofun
    obtain ⟨hcS, hcT, hcA⟩ := h.closedN' hG.1 trivial
    obtain ⟨dS, -, dA⟩ := IsDefEq.constsIn hG.2 h nofun
    have hle' : env ≤ env.addDefEq (litRuleQ s) := ⟨fun h => h, fun h => Or.inr h⟩
    exact ⟨M', MJf, envJf, envJ₁f, hM.addDefEq (litEqQ_law hM hG hI hc h),
      Good.addDefEq hG ⟨trivial, hd⟩ ⟨hcS, dS⟩ ⟨hcA, dA⟩, I.mono hle' fun _ _ => rfl, hI.addDefEq,
      VEnv.LE.trans hle hle', hfr₀⟩
  | quot _ hq hadd ih =>
    obtain ⟨M', MJf, envJf, envJ₁f, hM, hG, I, hI, hle, hfr₀⟩ := ih
    obtain ⟨hM', hG', hle', hag⟩ := QuotId.addQuot_model hM hG hq hadd
    exact ⟨_, MJf, envJf, envJ₁f, hM', hG', I.mono hle' hag, hI.mono hle' hag (quot_newNotLit hadd),
      VEnv.LE.trans hle hle', fun c hc => (hag c (Dom.mono hle hc)).trans (hfr₀ c hc)⟩


/-- No core constant has a reserved name. -/
theorem Core.not_dom_litName (s : String) : ¬ Dom Core.coreEnv (litName s) := fun hs => by
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hs
  have := Core.lookupC_mem hci
  simp only [Core.coreConsts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp [litName] at h

theorem Core.not_dom_litNameQ (s : String) : ¬ Dom Core.coreEnv (litNameQ s) := fun hs => by
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hs
  have := Core.lookupC_mem hci
  simp only [Core.coreConsts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp [litNameQ] at h

/-- So the core model satisfies `LitInv` vacuously. -/
theorem Core.litInv_coreM : LitInv (Core.coreM (V := V)) Core.coreEnv :=
  fun s => ⟨fun hs => absurd hs (Core.not_dom_litName s), fun hs => absurd hs (Core.not_dom_litNameQ s)⟩

/-- B-5. The same on every sub-base. -/
theorem Core.litInv_coreEnvOf (S : List Core.CoreGroup) : LitInv (Core.coreM (V := V)) (Core.coreEnvOf S) :=
  fun s => ⟨fun hs => absurd (Dom.mono (Core.coreEnvOf_le S) hs) (Core.not_dom_litName s),
    fun hs => absurd (Dom.mono (Core.coreEnvOf_le S) hs) (Core.not_dom_litNameQ s)⟩

/-- B-3. A model of an environment models every smaller one (`IsModel` reads the environment by membership). -/
theorem isModel_anti {M : CInterp V} {env env' : VEnv} (h : env' ≤ env) (hM : IsModel M env) :
    IsModel M env' :=
  ⟨fun hc ls hl ρ => hM.const (h.constants hc) ls hl ρ, fun hd ls hl ρ => hM.defeq (h.defeqs hd) ls hl ρ⟩

/-- `Admits.model` over Core: `Core.coreEnv`, `coreM` and `Core.litInv_coreM`. -/
theorem Admits.model_core {env : VEnv} {rec : List RBlock} (H : Admits Core.coreEnv env rec) :
    ∃ (M' : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M' env ∧ Good env ∧ RecInv M' env rec MJf envJf envJ₁f ∧ LitInv M' env ∧
        Core.coreEnv ≤ env ∧ ∀ c, Dom Core.coreEnv c → M' c = Core.coreM c :=
  Admits.model (Core.coreM_model (V := V)) Core.coreEnv_good Core.litInv_coreM H

/-- **Consistency** of every admitted extension of a modelled base environment whose literal constants read as
their templates (`LitInv`; vacuous when the base has no reserved names, as Core has none). -/
theorem consistency_admits {base env : VEnv} {rec : List RBlock} {M : CInterp V}
    (hM : IsModel M base) (hb : Good base) (hL : LitInv M base) (H : Admits base env rec) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e VExpr.false :=
  let ⟨_, _, _, _, hM', _⟩ := Admits.model hM hb hL H
  no_false_of_model hM'

/-- B-6. No environment admitted over a closed sub-base of `Core.coreEnv` has a closed proof of `∀ p : Prop, p`. -/
theorem Core.consistency_sub (V : Type u) [SetTheory V] (S : List Core.CoreGroup) (hS : Core.Closed S)
    {env : VEnv} {rec : List RBlock} (H : Admits (Core.coreEnvOf S) env rec) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e VExpr.false :=
  consistency_admits (isModel_anti (Core.coreEnvOf_le S) (Core.coreM_model (V := V))) (Core.coreEnvOf_good S hS)
    (Core.litInv_coreEnvOf S) H U

/-- No environment admitted over `Core.coreEnv` has a closed proof of `∀ p : Prop, p`. -/
theorem Core.consistency_nested (V : Type u) [SetTheory V] {env : VEnv} {rec : List RBlock}
    (H : Admits Core.coreEnv env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false :=
  consistency_admits (Core.coreM_model (V := V)) Core.coreEnv_good Core.litInv_coreM H U

end Soulgem.Nested
