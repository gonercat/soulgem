module

public import Soulgem.Rules.TRecB

/-! The recursors of a block satisfy the hypotheses of the model. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)
open Inj

theorem name_inj' {α : Type} {g : α → Name} {xs : List α} (h : (xs.map g).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (e : g a = g b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    cases ha with
    | head => cases hb with
      | head => rfl
      | tail _ hb => exact (h1 (e ▸ List.mem_map_of_mem hb)).elim
    | tail _ ha => cases hb with
      | head => exact (h1 (e ▸ List.mem_map_of_mem ha)).elim
      | tail _ hb => exact ih h2 ha hb

theorem allCtors_uniq {B : Block} (hd : ∀ (j : Nat) f, B.fams[j]? = some f → (f.ctors.map (·.name)).Nodup) {q q' j : Nat} {f f' : Family} {c c' : Ctor}
    (h : B.allCtors[q]? = some (j, f, c)) (h' : B.allCtors[q']? = some (j, f', c')) (e : c.name = c'.name) : q = q' := by
  have hn : (B.allCtors.map fun x => (x.1, x.2.2.name)).Nodup := by
    unfold Block.allCtors
    rw [List.map_flatMap]
    refine List.pairwise_flatMap.2 ⟨fun ⟨f, j⟩ hf => ?_, ?_⟩
    · have h1 := hd j f (List.mem_zipIdx_iff_getElem?.1 hf)
      rw [List.map_map]
      refine List.pairwise_map.2 ((List.pairwise_map.1 h1).imp fun h h' => h (congrArg Prod.snd h'))
    · have h1 : (B.fams.zipIdx.map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
      refine (List.pairwise_map.1 h1).imp fun {a b} h x hx y hy hxy => h ?_
      simp only [List.map_map, List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact congrArg Prod.fst hxy
  have h1 : (B.allCtors.map fun x => (x.1, x.2.2.name))[q]? = some (j, c.name) := by simp [h]
  have h2 : (B.allCtors.map fun x => (x.1, x.2.2.name))[q']? = some (j, c.name) := by simp [h', e]
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hn).1 (h1.trans h2.symm)

theorem Blk.ctor_names {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con) {f : Family} (hf : f ∈ B.own) : (f.ctors.map (·.name)).Nodup := by
  have h1 : (B.ctorConsts.map (·.name)).Nodup := by
    refine List.Nodup.sublist ?_ hB.nd
    show (B.ctorConsts.map _).Sublist (((B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts).map _)
    refine List.Sublist.map _ ?_
    rw [List.append_assoc, List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  unfold Block.ctorConsts at h1
  rw [List.map_flatMap] at h1
  have := (List.pairwise_flatMap.1 h1).1 f hf
  rwa [List.map_map] at this

theorem Host.names {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con) {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : Host H E B f ls Ds B₀ g) :
    (g.ctors.map (·.name)).Nodup ∧ f.ctors.map (·.name) = g.ctors.map (·.name) := by
  obtain ⟨E', _, _, hB₀, _⟩ := h.blk hB
  refine ⟨hB₀.ctor_names h.mem, List.ext_getElem (by simpa using h.clen) fun i h1 h2 => ?_⟩
  simp only [List.length_map] at h1 h2
  simpa using (h.ctor i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)).1

theorem Blk.fam_names {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con) (j : Nat) (f : Family) (hf : B.fams[j]? = some f) : (f.ctors.map (·.name)).Nodup := by
  obtain ⟨_, _, _, _, h⟩ := host hB (List.mem_of_getElem? hf)
  rw [(h.names hB).2]; exact (h.names hB).1
end TE

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)

/-- The rule of the constructor `c`, number `q`, whose host is `c₀` of `g`. -/
def ruleD (H : Name → Nat) (B B₀ : Block) (g : Family) (q : Nat) (c c₀ : Ctor) : RuleD :=
  ⟨ctD H B₀ g c₀, (TE.fldT B c).map (·.instL (TE.mL B)), (TE.rhsT B q c).instL (TE.mL B), (TE.cidxT B c).map (·.instL (TE.mL B))⟩

def rulesD (H : Name → Nat) (B B₀ : Block) (j : Nat) (g : Family) : List RuleD :=
  B.allCtors.zipIdx.flatMap fun x => if x.1.1 = j then (g.ctors.filter (·.name = x.1.2.2.name)).map (ruleD H B B₀ g x.2 x.1.2.2) else []

/-- The recursor of family `j`. -/
def recD (H : Name → Nat) (B : Block) (j : Nat) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : RecD where
  name := B.recName j
  univs := B.recUnivs
  pre := B.recPrefix.map (·.instL (TE.mL B))
  idx := (TE.idxT B f).map (·.instL (TE.mL B))
  T := tyD H B₀ g
  lsT := ls.map (·.inst (TE.mL B))
  Ds := (Ds.map (·.subst (wk (TE.off B)))).map (·.instL (TE.mL B))
  ml := B.motiveLevel.inst (TE.mL B)
  res := (TE.resT B j f).instL (TE.mL B)
  rules := rulesD H B B₀ j g

section
variable {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : TE.Blk H E B t Con) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}
  (h : TE.Host H E B f ls Ds B₀ g)

include hB hf h in
theorem rules_mem {r : RuleD} : r ∈ rulesD H B B₀ j g ↔ ∃ (q i : Nat) (c c₀ : Ctor), B.allCtors[q]? = some (j, f, c) ∧ f.ctors[i]? = some c ∧ g.ctors[i]? = some c₀ ∧ r = ruleD H B B₀ g q c c₀ := by
  have hn := (h.names hB)
  constructor
  · intro hr
    obtain ⟨⟨⟨j', f', c⟩, q⟩, h1, h2⟩ := List.mem_flatMap.1 hr
    have h1 : B.allCtors[q]? = some (j', f', c) := List.mem_zipIdx_iff_getElem?.1 h1
    split at h2
    · rename_i e
      cases (e : j' = j)
      obtain ⟨c₀, h3, rfl⟩ := List.mem_map.1 h2
      obtain ⟨h3', h4⟩ := List.mem_filter.1 h3
      obtain ⟨h5, h6⟩ := TE.allCtors_mem (List.mem_of_getElem? h1)
      cases hf.symm.trans h5
      obtain ⟨i, hi⟩ := List.getElem?_of_mem h6
      obtain ⟨i', hi'⟩ := List.getElem?_of_mem h3'
      have h7 : c₀.name = c.name := of_decide_eq_true h4
      have h8 : i = i' := by
        have e1 : (g.ctors.map (·.name))[i]? = some c.name := by rw [← hn.2]; simp [hi]
        have e2 : (g.ctors.map (·.name))[i']? = some c.name := by simp [hi', h7]
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 e1).1 hn.1).1 (e1.trans e2.symm)
      exact ⟨q, i, c, c₀, h1, hi, h8 ▸ hi', rfl⟩
    · cases h2
  · rintro ⟨q, i, c, c₀, h1, hi, hi', rfl⟩
    refine List.mem_flatMap.2 ⟨((j, f, c), q), List.mem_zipIdx_iff_getElem?.2 h1, ?_⟩
    rw [ite_eq_left rfl]
    exact List.mem_map.2 ⟨c₀, List.mem_filter.2 ⟨List.mem_of_getElem? hi', decide_eq_true (h.ctor i c c₀ hi hi').1.symm⟩, rfl⟩

include h in
theorem recD_maj : (recD H B j f ls Ds B₀ g).maj = (TE.majT B f).instL (TE.mL B) := by
  have hl : (TE.idxT B f).length = f.indices.length := TE.telS_length
  have e0 : (TE.majT B f) = apps (.const f.name ls) (Ds.map (·.subst (TE.cmp (wk (TE.off B)) (wk f.indices.length))) ++ lst .var f.indices.length) := by
    rw [TE.majT, TE.maj, subst_apps, TE.lst_upn, TE.subst_cmp, TE.wk_upn, h.hat, subst_apps, ← apps_append]; rfl
  rw [e0, instL_apps, List.map_append, TE.lst_instL, RecD.maj]
  simp only [recD, List.length_map, hl, tyD, h.name, List.map_map]
  refine congrArg (fun as => apps _ (as ++ _)) (List.map_congr_left fun D _ => ?_)
  simp only [Function.comp]
  rw [← TE.subst_cmp, TE.shift_wk, TE.instL_wk (k := f.indices.length)]

include h in
theorem recD_tele : (recD H B j f ls Ds B₀ g).tele = (TE.teleT B f).map (·.instL (TE.mL B)) := by
  rw [RecD.tele, recD_maj h]
  simp only [recD, TE.teleT, List.map_append, List.map_cons, List.map_nil]

theorem recD_ctx {q : Nat} {c c₀ : Ctor} : (ruleD H B B₀ g q c c₀).F.reverse ++ (recD H B j f ls Ds B₀ g).pre.reverse = ((TE.fldT B c).reverse ++ B.recPrefix.reverse).map (·.instL (TE.mL B)) := by
  simp [ruleD, recD]

include hB in
theorem data₂ : TE.Data (TE.E₂ (TE.bsg H E B) B) B B.recUnivs := TE.data₂ hB.bj hB.g₁ hB.n₁
include hB in
theorem wfE₃ : SigOK (TE.E₃ (TE.bsg H E B) B) := TE.wf₃ hB.bj hB.g₁ hB.n₁
include hB in
theorem data₃ : TE.Data (TE.E₃ (TE.bsg H E B) B) B B.recUnivs := (data₂ hB).mono TE.le_axs (wfE₃ hB)
include hB in
theorem recH : ∀ c ∈ B.recConsts, (TE.bsg H E B).H.c c.name = (TE.bsg H E B).M := fun c h => hB.bj.key c (List.mem_append_right _ h)

/-! ### Kinds -/

include hB hf h in
/-- A type that goes into data is a type or alone in its block. -/
theorem elim_cases {v : Nat → Nat} {M : Nat} {us : List Level} (h0 : ((B.motiveLevel.inst (TE.mL B)).inst us).eval v ≠ 0) (hk : (tyD H B₀ g).kind v M ((ls.map (·.inst (TE.mL B))).map (·.inst us)) ≠ .data) :
    g.hasProj ∨ ∀ (i : Nat) (c : Ctor), f.ctors[i]? = some c → f.ctors.length = 1 ∧ ∀ p a, c.fields[p]? = some a → a.level.AlwaysProp ∨ .var (c.fields.length - 1 - p) ∈ c.indices := by
  have hL : B.largeElim := by
    refine Decidable.byContradiction fun hn => h0 ?_
    simp [Block.motiveLevel, hn, Level.inst, Level.eval]
  by_cases hn : B.level.NeverProp
  · refine .inl (Decidable.byContradiction fun hp => hk ?_)
    have hv := (h.level hB (List.mem_of_getElem? hf)).1
    have h1 : ((tyD H B₀ g).level.inst ((ls.map (·.inst (TE.mL B))).map (·.inst us))).eval v ≠ 0 := by
      have hs : B₀.level.Scoped ls.length := by
        obtain ⟨_, _, _, hB₀, _⟩ := h.blk hB
        rw [h.len]; exact hB₀.bj.level
      show (B₀.level.inst _).eval v ≠ 0
      rw [← Level.inst_inst (by simpa using hs), ← Level.inst_inst hs, Level.eval_inst, Level.eval_inst, OwnTheory.eval_of hv]
      exact hn _
    unfold TyD.kind
    rw [ite_eq_right h1]; exact ite_eq_right fun h => hp (tyD_proj h.1)
  · obtain ⟨f', h1, h2, h3⟩ := TE.single hB.ok hL hn
    have hf' : f = f' := by
      have := List.mem_of_getElem? hf
      simpa [Block.fams, h1, h2] using this
    subst hf'
    have hg : g = f := by
      rcases h.own with ⟨_, _, e⟩ | ⟨h4, _⟩
      · exact e
      · rw [h2] at h4; cases h4
    subst hg
    have hm : g ∈ B.own := h1 ▸ .head _
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact .inl (hB.bj.eta g hm h3).1
    · exact .inr fun i c hc => ⟨by have := (List.getElem?_eq_some_iff.1 hc).1; omega, h4 c (List.mem_of_getElem? hc)⟩

include hB hf h in
theorem elim_one {v : Nat → Nat} {M : Nat} {us : List Level} (h0 : ((B.motiveLevel.inst (TE.mL B)).inst us).eval v ≠ 0) (hk : (tyD H B₀ g).kind v M ((ls.map (·.inst (TE.mL B))).map (·.inst us)) ≠ .data) {i : Nat} {c : Ctor}
    (hc : f.ctors[i]? = some c) : f.ctors.length = 1 := by
  rcases elim_cases hB hf h h0 hk with h1 | h1
  · obtain ⟨_, _, _, hB₀, _⟩ := h.blk hB
    rw [h.clen]; exact (hB₀.bj.proj g h.mem h1).1
  · exact (h1 i c hc).1

variable {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {M : Nat} {Ω : Sig} (hΩ : SigOK Ω) (hle : (TE.sg H M (.induct B :: E)).Le Ω)
include hB hf h hΩ hle

omit hf h hΩ in
theorem to_Ω : (TE.bsg H (.induct B :: E) B).Le (Ω.at (H (blockKey B) + 2)) := hle.at (M := H (blockKey B) + 2) (M' := H (blockKey B) + 2) (Nat.le_refl _)

theorem recOK : RecOK ((TE.E₂ (TE.sg H M E) B)) ((TE.E₃ (TE.sg H M E) B)) Ω S v (recD H B j f ls Ds B₀ g) := by
  have hD := data₂ hB
  have hw := hD.ok
  have e : (TE.E₂ (TE.sg H M E) B).H.c (recD H B j f ls Ds B₀ g).name = H (blockKey B) + 2 := recH hB _ (TE.recConst_eq hf)
  obtain ⟨ht, l, hr⟩ := TE.tele_ok hD hf
  have hΓt : CtxOK (TE.E₂ (TE.bsg H E B) B) B.recUnivs (TE.teleT B f).reverse := by simpa using ht.ctx (Γ := []) trivial
  have hΓp : CtxOK (TE.E₂ (TE.bsg H E B) B) B.recUnivs B.recPrefix.reverse := by simpa using (TE.prefix_ty hD).ctx (Γ := []) trivial
  have hrule {r : RuleD} (hr : r ∈ (recD H B j f ls Ds B₀ g).rules) := (rules_mem hB hf h).1 hr
  constructor
  case tel => rw [e, recD_tele h]; exact TE.tel_mL (Γ := []) hw trivial ht
  case res => rw [e, recD_tele h, List.append_nil, ← List.map_reverse]; exact ⟨l.inst (TE.mL B), TE.at_mL hw hΓt hr⟩
  case F =>
    intro r hr
    obtain ⟨q, i, c, c₀, h1, _, _, rfl⟩ := hrule hr
    have := TE.tel_mL hw hΓp (TE.fld_ok hD hf h1)
    rw [List.map_reverse] at this
    rw [e]; exact this
  case b =>
    intro r hr
    obtain ⟨q, i, c, c₀, h1, _, _, rfl⟩ := hrule hr
    have := TE.at_mL (wfE₃ hB) (TE.rule_ctx (data₃ hB) hf h1) (TE.sides_ok (data₃ hB) hf h1 (fun _ h => List.mem_append_left _ h) (recH hB)).2
    exact ⟨_, by rw [e, recD_ctx]; exact this⟩
  case uniq =>
    intro r hr r' hr' e
    obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := hrule hr
    obtain ⟨q', i', c', c₀', h1', h2', h3', rfl⟩ := hrule hr'
    have e : c₀.name = c₀'.name := e
    have e' : c.name = c'.name := ((h.ctor i c c₀ h2 h3).1.trans e).trans (h.ctor i' c' c₀' h2' h3').1.symm
    cases TE.allCtors_uniq hB.fam_names h1 h1' e'
    cases h1.symm.trans h1'
    have : c₀ = c₀' := TE.name_inj' (h.names hB).1 (List.mem_of_getElem? h3) (List.mem_of_getElem? h3') e
    rw [this]
  case one =>
    intro us h0 hk r hr r' hr'
    obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := hrule hr
    obtain ⟨q', i', c', c₀', h1', h2', h3', rfl⟩ := hrule hr'
    have hl := elim_one hB hf h h0 hk h2
    have hi := (List.getElem?_eq_some_iff.1 h2).1
    have hi' := (List.getElem?_eq_some_iff.1 h2').1
    obtain rfl : i = i' := by omega
    cases h2.symm.trans h2'
    cases h3.symm.trans h3'
    rw [TE.allCtors_uniq hB.fam_names h1 h1' rfl]
  case prj =>
    intro us h0 hk hF r hr
    obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := hrule hr
    have hlen : (ruleD H B B₀ g q c c₀).F.length = c.fields.length := by simp [ruleD, TE.fldT, TE.telS_length, TE.types_length]
    rw [e, hlen]
    have hp : g.hasProj := tyD_proj (H := H) (B := B₀) (Option.isSome_iff_ne_none.2 hF)
    · have hO := to_Ω hB hle
      have hΩ' : SigOK (Ω.at (H (blockKey B) + 2)) := hΩ.at
      have hd := (data₂ hB).mono ((TE.le_E₂ hB).trans hO) hΩ'
      have hE := hΩ'.closed
      have hi0 : f.indices = [] := by
        obtain ⟨E', _, _, hB₀, _⟩ := h.blk hB
        have h5 := (h.level hB (List.mem_of_getElem? hf)).2
        rw [(hB₀.bj.proj g h.mem hp).2.1] at h5
        exact List.length_eq_zero_iff.1 h5.symm
      have ht' := (TE.tele_ok hd hf).1
      have hΓ : CtxOK (Ω.at (H (blockKey B) + 2)) B.recUnivs (TE.teleT B f).reverse := by simpa using ht'.ctx (Γ := []) trivial
      have e : (TE.teleT B f).reverse = TE.majT B f :: ((TE.idxT B f).reverse ++ B.recPrefix.reverse) := by simp [TE.teleT]
      rw [e] at hΓ
      have hw1 := SubEq.wk hE (Δ := TE.majT B f :: (TE.idxT B f).reverse) hΓ
      have hρ := SubEq.cmp hE (TE.alg_pre hd).par hw1
      have hs := (SubEq.id hE hΓ).left 0 _ rfl
      rw [LeanRules.Term.subst_var, TE.shift_wk] at hs
      have ha := h.prjs hB hΩ' TE.recUnivs_le hρ hO hp h2 h3 (s := .var 0) (by
        refine cast (congrArg (J (Ω.at (H (blockKey B) + 2)) B.recUnivs _ _ _) ?_) hs
        have : TE.majT B f = (f.at B f.name).subst (wk (TE.off B)) := by
          rw [TE.majT, TE.maj, hi0]; simp only [List.length_nil]; rw [show lst .var 0 = [] from rfl, TE.wk_zero, LeanRules.Term.subst_var]; rfl
        rw [this, TE.subst_cmp, TE.idxT, hi0]; rfl)
      have ha' := TE.args_mL hΩ' hΓ (Args.telS ha)
      have := ha'
      rw [recD_maj h]
      simp only [recD, List.length_map, tyD, h.name]
      have e2 : (TE.prs f.name (.var 0) c.fields.length).map (·.instL (TE.mL B)) = prjs f.name (.var 0) c.fields.length := by simp only [TE.prs, prjs, List.map_map]; rfl
      rw [e2] at this
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_reverse, List.length_cons, List.length_reverse] at this ⊢
      exact this
  case prf =>
    intro us hus h0 hk hF r hr k A hA hpos
    obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := hrule hr
    obtain ⟨_, _, _, hB₀, _⟩ := h.blk hB
    rcases elim_cases hB hf h h0 hk with hp | hp
    · obtain ⟨c', hc'⟩ := List.length_eq_one_iff.1 (hB₀.bj.proj g h.mem hp).1
      have : (tyD H B₀ g).fields = none := hF
      simp [tyD, hp, hc'] at this
    have hlen : (ruleD H B B₀ g q c c₀).F.length = c.fields.length := by simp [ruleD, TE.fldT, TE.telS_length, TE.types_length]
    have hkl : k < c.fields.length := hlen ▸ (List.getElem?_eq_some_iff.1 hA).1
    have ha : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem hkl
    have hz : c.fields[k].level.AlwaysProp := ((hp i c h2).2 k _ ha).resolve_right fun hm => by
      obtain ⟨m, hm⟩ := List.getElem?_of_mem hm
      have h5 : (ruleD H B B₀ g q c c₀).cidx[m]? = some (.var ((ruleD H B B₀ g q c c₀).F.length - 1 - k)) := by
        rw [hlen]
        simp only [ruleD, TE.cidxT, List.getElem?_map, hm, Option.map_some]
        rw [show (Term.var (c.fields.length - 1 - k)).subst (upn c.fields.length (wk (TE.off B))) = .var (c.fields.length - 1 - k) from upn_lt (by omega)]; rfl
      have h6 : (ruleD H B B₀ g q c c₀).pos k ≠ none := by unfold RuleD.pos; rw [dite_eq_left ⟨m, h5⟩]; nofun
      exact h6 hpos
    have hE := hw.closed
    have hwM : SigOK (TE.E₂ (TE.sg H M E) B) := hw.at (M := M)
    have hC := (hD.ctor j f hf c (List.mem_of_getElem? h2)).1
    obtain ⟨T, hT, h5⟩ := hC.lev k _ ha
    have hT1 := (IsTel.append.1 (by rw [List.take_append_drop]; exact hC.tele : IsTel (TE.E₂ (TE.bsg H E B) B) B.recUnivs B.params.reverse ((B.types c).take k ++ (B.types c).drop k))).1
    obtain ⟨h6, hs⟩ := (TE.alg_pre hD).par.upn hE hT1
    have hkt : ((B.types c).take k).length = k := by rw [List.length_take, TE.types_length]; omega
    have h7 := h5.subst hE hs
    have hΔ := TE.tel_mL (Γ := []) hw trivial (IsTel.append.2 ⟨TE.prefix_ty hD, by rw [List.append_nil]; exact h6⟩)
    have h8 := TE.at_mL hw hs.ctx h7
    have hΔ := (IsTel.instL (E := TE.E₂ (TE.sg H M E) B) (k := H (blockKey B) + 2) hwM.closed hwM.lev hus.1 hus.2 hus.2 .rfl (e ▸ hus.3) hΔ .nil).2
    have eF : (ruleD H B B₀ g q c c₀).F.take k = (TE.telS (wk (TE.off B)) ((B.types c).take k)).map (·.instL (TE.mL B)) := by
      simp only [ruleD, TE.fldT, ← List.map_take]
      refine congrArg _ ?_
      conv => lhs; rw [← List.take_append_drop k (B.types c), TE.telS_append]
      exact List.take_left' (by rw [TE.telS_length, hkt])
    have eA : A = (T.subst (upn k (wk (TE.off B)))).instL (TE.mL B) := by
      simp only [ruleD, TE.fldT, List.getElem?_map, TE.telS_get, hT, Option.map_some] at hA
      exact (Option.some.inj hA).symm
    rw [hkt] at h8
    have hx := hΔ
    rw [show (Term.sort c.fields[k].level).subst (upn k (wk (TE.off B))) = .sort c.fields[k].level from rfl] at h8
    have h9 := J.instL (E := TE.E₂ (TE.sg H M E) B) (k := H (blockKey B) + 2) hwM.closed hwM.lev h8 hus.1 hus.2 hus.2 .rfl (e ▸ hus.3) (by simpa using hx.ctx) (by simpa using hx.var)
    rw [eF, eA]
    refine .sortc (l := (c.fields[k].level.inst (TE.mL B)).inst us) (by simpa [recD, Tele.instL, TE.off, Term.instL] using h9) trivial fun v => ?_
    simp [Level.eval_inst, hz _, Level.eval]
  case lsc =>
    refine ⟨fun l hl => ?_, Level.inst_scoped hD.lev TE.mL_len TE.mL_sc⟩
    obtain ⟨l', h1, rfl⟩ := List.mem_map.1 hl
    exact Level.inst_scoped (TE.scoped_mono (h.sc l' h1) TE.recUnivs_le) TE.mL_len TE.mL_sc
end
end Inj
