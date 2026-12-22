module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.SoundWhnf
public import Sgcheck.U.SoundInfer
public import Sgcheck.U.UnitLike
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Batteries.Data.List.Basic
public import Lean.Declaration
public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.Typing.Lemmas
public import Lean4Lean.Theory.Typing.Strong
public import Lean4Lean.Theory.VEnv
public import Lean4Lean.Theory.VExpr
public import Lean4Lean.Theory.VLevel
public import Sgcheck.Search.Base
public import Sgcheck.U.Check
public import Sgcheck.U.Det
public import Sgcheck.U.LevelFast
public import Sgcheck.U.Meta
public import Sgcheck.U.OpsSpec
public import Sgcheck.U.AbsSpec
public import Sgcheck.U.Store
public import Soulgem.Spec.Lit
public import Soulgem.SpecK.NatOps.LevelDec
public import Soulgem.SpecK.NatOps.Num2

@[expose] public section

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Sgcheck.U.Store

section
variable {env : VEnv} {U : Nat}

theorem isVarsAbove_spec {s : Store} (hs : s.Inv) {k : Nat} : ∀ {xs : List Nat}, M.isVarsAbove s k xs = true →
    ∀ L k', xs.map (fun x => s.tm x L k') = (varsL (xs.length + k)).take xs.length
  | [], _, _, _ => by simp
  | x :: xs, h, L, k' => by
    simp only [M.isVarsAbove, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, Store.tm_node hs h.1, isVarsAbove_spec hs h.2 L k', List.length_cons,
      show xs.length + 1 + k = (xs.length + k) + 1 by omega, varsL, List.take_succ_cons]
    rfl

theorem headVarsB_spec {s : Store} (hs : s.Inv) {S : Name} {np d X : Nat} (hX : X < s.size)
    (h : M.headVarsB s S np d X = true) : ∀ L, HeadVars S np d (s.tm X L 0) := by
  intro L
  unfold M.headVarsB at h
  have hsp := (spine_spec hs hX).2.2.1 L 0
  generalize s.spine X = p at h hsp
  obtain ⟨hd, xs⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhead, hnl⟩, hnd⟩, hv⟩ := h
  split at hhead
  · rename_i S' lv hn
    have hS : S' = S := by simpa using hhead
    subst hS
    have hv' := isVarsAbove_spec hs hv L 0
    rw [List.length_take, Nat.min_eq_left hnl, Nat.add_sub_cancel' hnd] at hv'
    refine ⟨hnd, lv, (xs.drop np).map fun a => s.tm a L 0, ?_⟩
    rw [← hsp, Store.tmApps_eq', Store.tm_node hs hn, ← hv', ← List.map_append, List.take_append_drop]
    rfl
  · simp at hhead

theorem cty_lvl0 {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {n : Name} {u t : Nat}
    (hc : cx.cty n = some (u, t)) : st.s.lvl t = 0 := by
  obtain ⟨-, ci, -, -, htm⟩ := hx.cty hc
  exact (closed_of_tm_const_aux hS.store t 0 fun L k => by rw [htm]).1

theorem recMajB_spec {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {r S : Name} {np d : Nat}
    (h : M.recMajB cx st.s r S np d = true) : ∃ cr, env.constants r = some cr ∧ RecMajShape S np d cr.type := by
  unfold M.recMajB at h
  split at h
  · rename_i u tR hc
    obtain ⟨htR, ci, hci, -, htm⟩ := hx.cty hc
    split at h
    · rename_i Bs b1 hp
      obtain ⟨hBl, -, hb1, -, hpt⟩ := peelPi_spec hS.store htR (cty_lvl0 hS hx hc) hp
      split at h
      · rename_i D B hn
        have hDB := (hS.store.node b1 _ hn).1
        have hHV := headVarsB_spec hS.store (Nat.lt_trans hDB.1 hb1) h 0
        refine ⟨ci, hci, RecMajShape.of_normLvE ?_⟩
        have e : normLvE ci.type = st.s.tm tR 0 0 := by rw [htm]
        rw [e, hpt, Store.tm_node hS.store hn 0 0]
        exact ⟨Bs.map fun x => st.s.tm x 0 0, st.s.tm D 0 0, st.s.tm B 0 1, rfl, by simp [hBl], hHV⟩
      · simp at h
    · simp at h
  · simp at h

theorem ctorResB_spec {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {kn S : Name} {np d : Nat}
    (h : M.ctorResB cx st.s kn S np d = true) : ∃ ck, env.constants kn = some ck ∧ CtorResShape S np d ck.type := by
  unfold M.ctorResB at h
  split at h
  · rename_i u tK hc
    obtain ⟨htK, ci, hci, -, htm⟩ := hx.cty hc
    split at h
    · rename_i Cs R hp
      obtain ⟨hCl, -, hR, -, hpt⟩ := peelPi_spec hS.store htK (cty_lvl0 hS hx hc) hp
      refine ⟨ci, hci, CtorResShape.of_normLvE ?_⟩
      have e : normLvE ci.type = st.s.tm tK 0 0 := by rw [htm]
      rw [e, hpt]
      exact ⟨Cs.map fun x => st.s.tm x 0 0, st.s.tm R 0 0, rfl, by simp [hCl], headVarsB_spec hS.store hR h 0⟩
    · simp at h
  · simp at h

theorem paramsSkip_spec {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {f k : Nat}
    {pre ms bs : List Nat} {np : Nat} (h : M.paramsSkip cx st.s f k pre ms bs np = true) :
    ∃ r Lr kn Lk cr ck, (∀ L k', st.s.tm f L k' = .const r Lr) ∧ (∀ L k', st.s.tm k L k' = .const kn Lk) ∧
      (∃ u fns, cx.projs r = some (u, fns)) ∧ env.constants r = some cr ∧ env.constants kn = some ck ∧
      RecMajShape r.getPrefix np pre.length cr.type ∧ CtorResShape r.getPrefix np ms.length ck.type ∧
      bs.take np = pre.take np := by
  unfold M.paramsSkip at h
  split at h
  · rename_i r lr kn lk hfn hkn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp, hbs⟩, hR⟩, hK⟩ := h
    obtain ⟨⟨u, fns⟩, hpj⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨cr, hcr, hRs⟩ := recMajB_spec hS hx hR
    obtain ⟨ck, hck, hKs⟩ := ctorResB_spec hS hx hK
    exact ⟨r, lr, kn, lk, cr, ck, Store.tm_node hS.store hfn, Store.tm_node hS.store hkn, ⟨u, fns, hpj⟩, hcr, hck,
      hRs, hKs, hbs⟩
  · simp at h

theorem ok_closedId {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.closedId i) st (fun j st' => j = i ∧ st'.s.rng i = 0) := by
  unfold M.closedId
  refine ok_bind _ (ok_rng hS) fun r st₁ hS₁ _ hr => ?_
  split
  · rename_i h0; exact ok_pure _ hS₁ ⟨rfl, by rw [← hr]; exact h0⟩
  · exact ok_throw _ _ _

theorem fvFrom_lam {s : Store} {t A b : Nat} (h : s.nodes[t]? = some (.lam A b)) : s.FvFrom t [A, b] := by
  intro i l A' hr hn
  cases hr with
  | refl => rw [h] at hn; cases hn
  | appF h' _ | appA h' _ | piA h' _ | piB h' _ | ann h' _ => rw [h] at h'; cases h'
  | lamA h' r => rw [h] at h'; cases h'; exact ⟨_, by simp, _, r, hn⟩
  | lamB h' r => rw [h] at h'; cases h'; exact ⟨_, by simp, _, r, hn⟩

theorem fvFrom_app {s : Store} {t f a : Nat} (h : s.nodes[t]? = some (.app f a)) : s.FvFrom t [f, a] := by
  intro i l A' hr hn
  cases hr with
  | refl => rw [h] at hn; cases hn
  | lamA h' _ | lamB h' _ | piA h' _ | piB h' _ | ann h' _ => rw [h] at h'; cases h'
  | appF h' r => rw [h] at h'; cases h'; exact ⟨_, by simp, _, r, hn⟩
  | appA h' r => rw [h] at h'; cases h'; exact ⟨_, by simp, _, r, hn⟩

theorem fvFrom_bvar {s : Store} {t j : Nat} (h : s.nodes[t]? = some (.bvar j)) (srcs : List Nat) : s.FvFrom t srcs := by
  intro i l A' hr hn
  cases hr with
  | refl => rw [h] at hn; cases hn
  | appF h' _ | appA h' _ | lamA h' _ | lamB h' _ | piA h' _ | piB h' _ | ann h' _ => rw [h] at h'; cases h'

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem ok_recMissing {st : St} {s : Nat} (hS : StOK env U st) (hs : s < st.s.size) :
    Ok env U (M.recMissing cx s) st (fun _ _ => True) := by
  unfold M.recMissing
  refine ok_bind _ (ok_spine hS hs) fun sp st₁ hS₁ _ _ => ?_
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ _ _ => ?_
  repeat' (first | exact ok_pure _ hS₂ trivial | split)

theorem EqTQ.of_eqQ {st : St} {t s : Nat} (h : EqQ env U t s true st) : EqTQ env U t s st :=
  fun h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ _ hT hS => h rfl h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ ⟨_, hT⟩ ⟨_, hS⟩

theorem EqQ.of_tq (hM : MetaK env) {st : St} (hst : st.s.Inv) {t s tT sT : Nat} (ht : InferQ env U t tT st)
    (hs : InferQ env U s sT st) (hT : EqQ env U tT sT true st)
    (h : st.s.rng t = 0 → st.s.rng s = 0 → EqTQ env U t s st) : EqQ env U t s true st := by
  intro _ h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ hwt hws
  obtain ⟨htT0, hftT, -⟩ := ht.2 h0t
  obtain ⟨hsT0, hfsT, -⟩ := hs.2 h0s
  have h1 := InferQ.hit hst ht h0t hft hl hΓ hwt
  have h2 := InferQ.hit hst hs h0s hfs hl hΓ hws
  have h3 := EqQ.hit hst hT htT0 hsT0 (Store.Fits.sub hst hft hftT) (Store.Fits.sub hst hfs hfsT) hl hΓ
    (wf_of_hasType hM hΓ h1) (wf_of_hasType hM hΓ h2)
  exact h h0t h0s h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ _ (hasType_of_red hM hΓ h1 fun _ => h3) h2

theorem EqTQ.of_app_fvar (hM : MetaK env) {st : St} (hs : st.s.Inv) {t s T W A B x t1 s1 : Nat}
    (hT : InferQ env U s T st) (hW : RedQ env U T W st) (hWn : st.s.nodes[W]? = some (.pi A B))
    (hxn : st.s.nodes[x]? = some (.fvar (max (st.s.lvl t) (st.s.lvl s)) A))
    (ht1 : st.s.nodes[t1]? = some (.app t x)) (hs1 : st.s.nodes[s1]? = some (.app s x))
    (h : EqTQ env U t1 s1 st) : EqTQ env U t s st := by
  intro h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ C htC hsC
  obtain ⟨h0T, hfT, -⟩ := hT.2 h0s
  have FT := Store.Fits.sub hs hfs hfT
  have hsT := InferQ.hit hs hT h0s hfs hl hΓ ⟨_, hsC⟩
  obtain ⟨-, hfW, -⟩ := hW.2 h0T
  have FW := Store.Fits.sub hs FT hfW
  have hTW := RedQ.hit hs hW h0T FT hl hΓ (wf_of_hasType hM hΓ hsT)
  obtain ⟨htm, -, -, hfA, -, -, -⟩ := Store.pi_parts hs hWn
  have FA := Store.Fits.sub hs FW hfA
  rw [htm] at hTW
  simp only [VExpr.lift'] at hTW
  have hsW := hasType_of_red hM hΓ hsT fun _ => hTW
  obtain ⟨_, eC⟩ := hM.uniq hΓ hsC hsW
  have htW : env.HasType U Γ' _ _ := .defeqDF eC htC
  obtain ⟨_, hPi⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hsW
  obtain ⟨⟨u, hAt⟩, -⟩ := VEnv.HasType.forallE_inv hM.ordered hPi
  have hxn' : st.s.nodes[x]? = some (.fvar Γ0.length A) := by rw [hlen]; exact hxn
  have Fx := Store.Fits.fvar_top hs FA hxn'
  have hrx : st.s.rng x = 0 := by rw [hs.r_eq x _ hxn]; rfl
  have hlv : st.s.lvl t1 = Γ0.length + 1 ∧ st.s.lvl s1 = Γ0.length + 1 := by
    have e1 := hs.lv_eq t1 _ ht1
    have e2 := hs.lv_eq s1 _ hs1
    have ex := hs.lv_eq x _ hxn'
    have a1 := FA.1
    have a2 := hft.1
    have a3 := hfs.1
    simp only [Node.level, Store.lvl] at e1 e2 ex a1 a2 a3 ⊢
    omega
  have h0t1 : st.s.rng t1 = 0 := by rw [hs.r_eq t1 _ ht1]; simp only [Node.range, Store.rng] at h0t hrx ⊢; omega
  have h0s1 : st.s.rng s1 = 0 := by rw [hs.r_eq s1 _ hs1]; simp only [Node.range, Store.rng] at h0s hrx ⊢; omega
  have hfit : ∀ {e e1 : Nat}, st.s.nodes[e1]? = some (.app e x) → st.s.lvl e1 = Γ0.length + 1 →
      st.s.Fits Γ0 e → st.s.Fits (st.s.tm A Γ0.length 0 :: Γ0) e1 := fun {e e1} hn hl1 hf => by
    refine Store.Fits.of_from (srcs := [e, x]) (fun y hy => ?_) (by simp only [List.length_cons]; omega)
      (fvFrom_app hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Store.Fits.cons hs _ hf
    · exact Fx
  have hx1 : st.s.tm x (Γ0.length + 1) 0 = .bvar 0 := by
    rw [Store.tm_node hs hxn']; simp [Node.denote]
  have htm1 : ∀ {e e1 : Nat}, st.s.nodes[e1]? = some (.app e x) → st.s.Fits Γ0 e → st.s.rng e = 0 →
      (st.s.tm e1 (Γ0.length + 1) 0).lift' (.cons l) = .app ((st.s.tm e Γ0.length 0).lift' l).lift (.bvar 0) :=
    fun {e e1} hn hf h0 => by
      rw [Store.tm_node hs hn, Node.denote]
      show (VExpr.app (st.s.tm e (Γ0.length + 1) 0) (st.s.tm x (Γ0.length + 1) 0)).lift' _ = _
      have hw : st.s.tm e (Γ0.length + 1) 0 = (st.s.tm e Γ0.length 0).lift :=
        Store.tm_weak hs 1 e Γ0.length 0 hf.1 (by omega)
      rw [hw, hx1]
      simp only [VExpr.lift', Lift.liftVar, lift_lift'_cons]
  have hΓ1 : OnCtx ((st.s.tm A Γ0.length 0).lift' l :: Γ') (env.IsType U) := ⟨hΓ, u, hAt⟩
  have hq := h h0t1 h0s1 _ (.cons l) _ (by simp only [List.length_cons, hlv.1, hlv.2, Nat.max_self])
    (hfit ht1 hlv.1 hft) (hfit hs1 hlv.2 hfs) (.cons hl) hΓ1 _
    (by simp only [List.length_cons]; rw [htm1 ht1 hft h0t]; exact HasType.app_bvar0 hM htW ⟨u, hAt⟩)
    (by simp only [List.length_cons]; rw [htm1 hs1 hfs h0s]; exact HasType.app_bvar0 hM hsW ⟨u, hAt⟩)
  simp only [List.length_cons] at hq
  rw [htm1 ht1 hft h0t, htm1 hs1 hfs h0s] at hq
  exact IsDefEqU.of_app_bvar0 hM hΓ hAt htW hsW hq

theorem etaSat_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : EtaSatOK env U cx (n + 1) := by
  intro c t s k st hS hx ht hs
  cases k with
  | zero =>
    rw [M.etaSat.eq_2]
    refine ok_pure _ hS fun p hp => ?_
    cases hp
    exact ⟨ht, hs, fun _ _ _ h0t h0s => ⟨h0t, h0s, EqTQ.of_eqQ⟩⟩
  | succ k =>
    rw [M.etaSat.eq_3]
    refine ok_bind _ (ih.infer c s st hS hx hs) fun T st₁ hS₁ hE₁ hq₁ => ?_
    refine ok_bind _ (ih.whnf c T st₁ hS₁ (hx.ext hE₁) hq₁.1) fun W st₂ hS₂ hE₂ hq₂ => ?_
    refine ok_bind _ (ok_node hS₂) fun nd st₃ hS₃ hE₃ hnd => ?_
    split
    · rename_i A B
      have hWA := (Store.pi_parts hS₃.store hnd).2.2.2.2.2.1
      have hW3 := hE₃.lt hq₂.1
      refine ok_bind _ (ok_lvlOf hS₃) fun a st₄ hS₄ hE₄ ha => ?_
      refine ok_bind _ (ok_lvlOf hS₄) fun b st₅ hS₅ hE₅ hb => ?_
      have E35 := hE₄.trans hE₅
      refine ok_bind _ (ok_internN hS₅ (x := .fvar (max a b) A) (E35.lt (Nat.lt_trans hWA hW3)))
        fun x st₆ hS₆ hE₆ hxq => ?_
      have E1t : st.Ext st₆ := hE₁.trans (hE₂.trans (hE₃.trans (E35.trans hE₆)))
      refine ok_bind _ (ok_internN hS₆ (x := .app t x) ⟨E1t.lt ht, hxq.1⟩) fun t1 st₇ hS₇ hE₇ ht1 => ?_
      refine ok_bind _ (ok_internN hS₇ (x := .app s x) ⟨(E1t.trans hE₇).lt hs, hE₇.lt hxq.1⟩)
        fun s1 st₈ hS₈ hE₈ hs1 => ?_
      have E8 := E1t.trans (hE₇.trans hE₈)
      refine ok_weaken (ih.etaSat c t1 s1 k st₈ hS₈ (hx.ext E8) (hE₈.lt ht1.1) hs1.1)
        fun o st₉ hS₉ hE₉ hq₉ => ?_
      intro p hp
      obtain ⟨hp1, hp2, hK⟩ := hq₉ p hp
      refine ⟨hp1, hp2, fun st' hS' hE' h0t h0s => ?_⟩
      have G8 : st₈.Ext st' := hE₉.trans hE'
      have G6 : st₆.Ext st' := hE₇.trans (hE₈.trans G8)
      have G3 : st₃.Ext st' := E35.trans (hE₆.trans G6)
      have G5 : st₅.Ext st' := hE₆.trans G6
      have G4 : st₄.Ext st' := hE₅.trans G5
      have hsF := hS'.store
      have hxn : st'.s.nodes[x]? = some (.fvar (max (st'.s.lvl t) (st'.s.lvl s)) A) := by
        rw [G6.store.nodes x hxq.1, hxq.2.2, ha, hb,
          G4.store.lvl t ((hE₁.trans (hE₂.trans (hE₃.trans hE₄))).lt ht),
          G5.store.lvl s ((hE₁.trans (hE₂.trans (hE₃.trans E35))).lt hs)]
        rfl
      have ht1n : st'.s.nodes[t1]? = some (.app t x) := by
        rw [(hE₈.trans G8).store.nodes t1 ht1.1]; exact ht1.2.2
      have hs1n : st'.s.nodes[s1]? = some (.app s x) := by
        rw [G8.store.nodes s1 hs1.1]; exact hs1.2.2
      have hrx : st'.s.rng x = 0 := by rw [hsF.r_eq x _ hxn]; rfl
      have h0t1 : st'.s.rng t1 = 0 := by
        rw [hsF.r_eq t1 _ ht1n]; simp only [Node.range, Store.rng] at h0t hrx ⊢; omega
      have h0s1 : st'.s.rng s1 = 0 := by
        rw [hsF.r_eq s1 _ hs1n]; simp only [Node.range, Store.rng] at h0s hrx ⊢; omega
      obtain ⟨h0p1, h0p2, himp⟩ := hK st' hS' hE' h0t1 h0s1
      refine ⟨h0p1, h0p2, fun hq => EqTQ.of_app_fvar hM hsF
        (hq₁.ext hS₁ (hE₂.trans (hE₃.trans (E35.trans (hE₆.trans G6)))) (hE₁.lt hs))
        (hq₂.ext hS₂ (hE₃.trans (E35.trans (hE₆.trans G6))) (hE₂.lt hq₁.1))
        (by rw [G3.store.nodes _ hW3]; exact hnd) hxn ht1n hs1n (himp hq)⟩
    · exact ok_pure _ hS₃ fun _ h => nomatch h

theorem etaExp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : EtaExpOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.etaExp.eq_2]
  refine ok_bind _ (ok_node hS) fun zs st₁ hS₁ hE₁ _ => ?_
  split
  · exact ok_pure _ hS₁ fun h => absurd h (by decide)
  refine ok_bind _ (ok_node hS₁) fun zt st₂ hS₂ hE₂ _ => ?_
  have E2 := hE₁.trans hE₂
  split
  · refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E2) (E2.lt hs)) fun T st₃ hS₃ hE₃ hq₃ => ?_
    have E3 := E2.trans hE₃
    refine ok_bind _ (ih.whnf c T st₃ hS₃ (hx.ext E3) hq₃.1) fun r st₄ hS₄ hE₄ hq₄ => ?_
    have E4 := E3.trans hE₄
    refine ok_bind _ (ok_node hS₄) fun z st₅ hS₅ hE₅ hz => ?_
    have E5 := E4.trans hE₅
    split
    · rename_i A B
      have hr5 : r < st₅.s.size := hE₅.lt hq₄.1
      have hA5 : A < st₅.s.size := Nat.lt_trans (hS₅.store.node r _ hz).1.1 hr5
      refine ok_bind _ (ok_closedId hS₅) fun s' st₆ hS₆ hE₆ hs' => ?_
      obtain ⟨rfl, -⟩ := hs'
      refine ok_bind _ (ok_internN hS₆ (x := .bvar 0) trivial) fun b0 st₇ hS₇ hE₇ hb0 => ?_
      have E57 := hE₆.trans hE₇
      refine ok_bind _ (ok_internN hS₇ (x := .app s' b0) ⟨(E5.trans E57).lt hs, hb0.1⟩)
        fun ap st₈ hS₈ hE₈ hap => ?_
      refine ok_bind _ (ok_internN hS₈ (x := .lam A ap) ⟨(E57.trans hE₈).lt hA5, hap.1⟩)
        fun ex st₉ hS₉ hE₉ hex => ?_
      have E59 := E57.trans (hE₈.trans hE₉)
      refine ok_weaken (ih.defeq c t ex st₉ hS₉ (hx.ext (E5.trans E59)) ((E5.trans E59).lt ht) hex.1)
        fun r' st₁₀ hS₁₀ hE₁₀ hq => ?_
      intro hr h0t h0s Γ0 l Γ' _ hft hfs hl hΓ hwt hws
      have hr' : r' = true := hr
      subst hr'
      have hsF := hS₁₀.store
      have E5F := E59.trans hE₁₀
      have q3 := hq₃.ext hS₃ (hE₄.trans (hE₅.trans E5F)) (E3.lt hs)
      have q4 := hq₄.ext hS₄ (hE₅.trans E5F) (hE₄.lt hq₃.1)
      have hzF : st₁₀.s.nodes[r]? = some (.pi A B) := by rw [E5F.store.nodes r hr5]; exact hz
      have hb0F : st₁₀.s.nodes[b0]? = some (.bvar 0) := by
        rw [(hE₈.trans (hE₉.trans hE₁₀)).store.nodes b0 hb0.1]; exact hb0.2.2
      have hapF : st₁₀.s.nodes[ap]? = some (.app s' b0) := by
        rw [(hE₉.trans hE₁₀).store.nodes ap hap.1]; exact hap.2.2
      have hexF : st₁₀.s.nodes[ex]? = some (.lam A ap) := by
        rw [hE₁₀.store.nodes ex hex.1]; exact hex.2.2
      obtain ⟨hrr, hfr, hFr, hty, -⟩ := Sgcheck.U.typed_whnf_hit hM hsF q3 q4 h0s hfs hl hΓ hws
      obtain ⟨hrtm, -, -, hfA, -⟩ := Store.pi_parts hsF hzF
      have hrA : st₁₀.s.rng A = 0 := by have := (Sgcheck.U.pi_rng hsF hzF).1; omega
      have hrb0 : st₁₀.s.rng b0 = 1 := hsF.r_eq b0 _ hb0F
      have hrap : st₁₀.s.rng ap = 1 := by
        rw [hsF.r_eq ap _ hapF]; simp only [Node.range, Store.rng] at h0s hrb0 ⊢; omega
      have hrex : st₁₀.s.rng ex = 0 := by
        rw [hsF.r_eq ex _ hexF]; simp only [Node.range, Store.rng] at hrA hrap ⊢; omega
      have hfex : st₁₀.s.FvFrom ex [s'] := by
        apply Store.FvFrom.trans (fvFrom_lam hexF)
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Sgcheck.U.FvFrom.chain hfA hfr
        · apply Store.FvFrom.trans (fvFrom_app hapF)
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Store.FvFrom.self (List.mem_singleton_self _)
          · exact fvFrom_bvar hb0F _
      have hexm : ∀ L, st₁₀.s.tm ex L 0 = .lam (st₁₀.s.tm A L 0) (.app (st₁₀.s.tm s' L 0).lift (.bvar 0)) := by
        intro L
        rw [Store.tm_node hsF hexF, Node.denote]
        show VExpr.lam (st₁₀.s.tm A L 0) (st₁₀.s.tm ap L (0 + 1)) = _
        rw [Store.tm_node hsF hapF, Node.denote]
        show VExpr.lam (st₁₀.s.tm A L 0) (VExpr.app (st₁₀.s.tm s' L (0 + 1)) (st₁₀.s.tm b0 L (0 + 1))) = _
        rw [Store.tm_node hsF hb0F, tm_liftC hsF 1 L s' 0 (by omega)]
        rfl
      have hpi : env.HasType U Γ' ((st₁₀.s.tm s' Γ0.length 0).lift' l)
          (.forallE ((st₁₀.s.tm A Γ0.length 0).lift' l) ((st₁₀.s.tm B Γ0.length 1).lift' (.cons l))) := by
        rw [hrtm] at hty; exact hty
      have heta := VEnv.IsDefEq.eta hpi
      have hexl : (st₁₀.s.tm ex Γ0.length 0).lift' l =
          .lam ((st₁₀.s.tm A Γ0.length 0).lift' l) (.app ((st₁₀.s.tm s' Γ0.length 0).lift' l).lift (.bvar 0)) := by
        rw [hexm]; simp only [VExpr.lift', Lift.liftVar, lift_lift'_cons]
      have hq' := EqQ.hit hsF hq h0t hrex hft (Store.Fits.sub hsF hfs hfex) hl hΓ hwt
        (by rw [hexl]; exact ⟨_, heta.hasType.1⟩)
      rw [hexl] at hq'
      exact IsDefEqU.trans_defEq hM hΓ hq' heta
    · exact ok_pure _ hS₅ fun h => absurd h (by decide)
  · refine ok_bind _ (ok_recMissing hS₂ (E2.lt hs)) fun km st₃ hS₃ hE₃ _ => ?_
    have E3 := E2.trans hE₃
    split
    rotate_left
    · exact ok_pure _ hS₃ fun h => absurd h (by decide)
    rename_i k
    refine ok_bind _ (ih.infer c t st₃ hS₃ (hx.ext E3) (E3.lt ht)) fun tT st₄ hS₄ hE₄ hq₄ => ?_
    have E4 := E3.trans hE₄
    refine ok_bind _ (ih.infer c s st₄ hS₄ (hx.ext E4) (E4.lt hs)) fun sT st₅ hS₅ hE₅ hq₅ => ?_
    have E5 := E4.trans hE₅
    refine ok_bind _ (ih.defeq c tT sT st₅ hS₅ (hx.ext E5) (hE₅.lt hq₄.1) hq₅.1) fun b st₆ hS₆ hE₆ hq₆ => ?_
    have E6 := E5.trans hE₆
    split
    rotate_left
    · exact ok_pure _ hS₆ fun h => absurd h (by decide)
    rename_i hb
    have hbt : b = true := by simpa using hb
    subst hbt
    refine ok_bind _ (ih.etaSat c t s k st₆ hS₆ (hx.ext E6) (E6.lt ht) (E6.lt hs)) fun o st₇ hS₇ hE₇ hq₇ => ?_
    have E7 := E6.trans hE₇
    split
    rotate_left
    · exact ok_pure _ hS₇ fun h => absurd h (by decide)
    rename_i t' s'
    obtain ⟨hp1, hp2, hK⟩ := hq₇ (t', s') rfl
    refine ok_bind _ (ih.whnfCore c s' st₇ hS₇ (hx.ext E7) hp2) fun r st₈ hS₈ hE₈ hq₈ => ?_
    split
    · exact ok_pure _ hS₈ fun h => absurd h (by decide)
    refine ok_weaken (ih.defeq c t' r st₈ hS₈ (hx.ext (E7.trans hE₈)) (hE₈.lt hp1) hq₈.1)
      fun b2 st₉ hS₉ hE₉ hq₉ => ?_
    intro hb2
    have hb2' : b2 = true := hb2
    subst hb2'
    have F7 : st₇.Ext st₉ := hE₈.trans hE₉
    have hsF := hS₉.store
    refine EqQ.of_tq hM hsF (hq₄.ext hS₄ (hE₅.trans (hE₆.trans (hE₇.trans F7))) (E4.lt ht))
      (hq₅.ext hS₅ (hE₆.trans (hE₇.trans F7)) (E5.lt hs))
      (hq₆.ext hS₆ (hE₇.trans F7) (hE₆.lt (hE₅.lt hq₄.1)) (hE₆.lt hq₅.1)) (fun h0t h0s => ?_) rfl
    obtain ⟨-, -, himp⟩ := hK st₉ hS₉ F7 h0t h0s
    exact himp (EqQ.of_red hM hsF (RedQ.refl (F7.lt hp1)) (hq₈.ext hS₈ hE₉ (hE₈.lt hp2)) hq₉)

theorem Store.lvl_le_of_fromL {s : Store} (hs : s.Inv) {r n : Nat} {srcs : List Nat} (h : s.FvFrom r srcs)
    (hn : ∀ e ∈ srcs, s.lvl e ≤ n) : s.lvl r ≤ n := by
  rcases Nat.eq_zero_or_pos (s.lvl r) with h0 | hpos
  · omega
  obtain ⟨j, l, A, hr, hx, hle⟩ := Store.lvl_witness hs r hpos
  obtain ⟨e, he, j', hr', hx'⟩ := h hr hx
  have := Store.reach_lvl hs hr' hx'
  have := hn e he
  omega

theorem etaStruct_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : EtaStructOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.etaStruct.eq_2]
  refine ok_bind _ (ok_spine hS hs) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, args⟩ := sp
  obtain ⟨hh, hargs, hsm, hps⟩ := hsp
  dsimp only at hh hargs hsm hps
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ _ => ?_
  have E2 := hE₁.trans hE₂
  split
  rotate_left
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  split
  rotate_left
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  split
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  split
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E2) (E2.lt hs)) fun sT st₃ hS₃ hE₃ hq₃ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ih.infer c t st₃ hS₃ (hx.ext E3) (E3.lt ht)) fun tT st₄ hS₄ hE₄ hq₄ => ?_
  have E4 := E3.trans hE₄
  refine ok_bind _ (ih.defeq c tT sT st₄ hS₄ (hx.ext E4) hq₄.1 (hE₄.lt hq₃.1))
    fun b st₅ hS₅ hE₅ hq₅ => ?_
  have E5 := E4.trans hE₅
  split
  rotate_left
  · exact ok_pure _ hS₅ fun h => absurd h (by decide)
  rename_i hb
  have hbt : b = true := by simpa using hb
  subst hbt
  have hsT5 : sT < st₅.s.size := (hE₄.trans hE₅).lt hq₃.1
  split
  · refine ok_bind _ (ih.etaSat c t s _ st₅ hS₅ (hx.ext E5) (E5.lt ht) (E5.lt hs)) fun o st₆ hS₆ hE₆ hq₆ => ?_
    split
    rotate_left
    · exact ok_pure _ hS₆ fun h => absurd h (by decide)
    rename_i t' s'
    obtain ⟨hp1, hp2, hK⟩ := hq₆ (t', s') rfl
    refine ok_weaken (ih.etaStruct c t' s' st₆ hS₆ (hx.ext (E5.trans hE₆)) hp1 hp2) fun b st₇ hS₇ hE₇ hq₇ => ?_
    intro hb
    have hb' : b = true := hb
    subst hb'
    exact EqQ.of_tq hM hS₇.store (hq₄.ext hS₄ (hE₅.trans (hE₆.trans hE₇)) (E4.lt ht))
      (hq₃.ext hS₃ (hE₄.trans (hE₅.trans (hE₆.trans hE₇))) (E3.lt hs))
      (hq₅.ext hS₅ (hE₆.trans hE₇) (hE₅.lt hq₄.1) hsT5)
      (fun h0t h0s => (hK st₇ hS₇ hE₇ h0t h0s).2.2 hq₇) rfl
  refine ok_bind _ (ih.whnf c sT st₅ hS₅ (hx.ext E5) hsT5) fun T st₆ hS₆ hE₆ hq₆ => ?_
  have E6 := E5.trans hE₆
  refine ok_bind _ (Sgcheck.U.ok_etaRule (c := 0) hM hS₆ (hx.ext E6) hq₆.1 (E6.lt ht)) fun o st₇ hS₇ hE₇ hq₇ => ?_
  have E7 := E6.trans hE₇
  split
  rotate_left
  · exact ok_pure _ hS₇ fun h => absurd h (by decide)
  rename_i r
  have hr7 := (hq₇ r rfl).1
  refine ok_bind _ (ok_spine hS₇ hr7) fun sp2 st₈ hS₈ hE₈ hsp2 => ?_
  obtain ⟨rh, fs⟩ := sp2
  obtain ⟨hrh, hfs, hrm, hpr⟩ := hsp2
  dsimp only at hrh hfs hrm hpr ⊢
  have E8 := E7.trans hE₈
  split
  · exact ok_pure _ hS₈ fun h => absurd h (by decide)
  rename_i hlen
  have hlen' : fs.length = args.length := by simpa using hlen
  have E18 : st₁.Ext st₈ := hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₈)))))
  have hargs8 : ∀ a ∈ args, a < st₈.s.size := fun a ha => E18.lt (hargs a ha)
  have hzip : ∀ p ∈ fs.zip args, p.1 < st₈.s.size ∧ p.2 < st₈.s.size := fun p hp =>
    ⟨hfs _ (List.of_mem_zip hp).1, hargs8 _ (List.of_mem_zip hp).2⟩
  refine ok_bind _ (ih.defeqArgs c (fs.zip args) st₈ hS₈ (hx.ext E8) hzip)
    fun b2 st₉ hS₉ hE₉ hq₉ => ?_
  split
  rotate_left
  · exact ok_pure _ hS₉ fun h => absurd h (by decide)
  rename_i hb2
  have hb2t : b2 = true := by simpa using hb2
  subst hb2t
  have E9 := E8.trans hE₉
  have hh9 : h < st₉.s.size := (E18.trans hE₉).lt hh
  refine ok_weaken (ih.defeq c rh h st₉ hS₉ (hx.ext E9) (hE₉.lt hrh) hh9) fun b3 st₁₀ hS₁₀ hE₁₀ hq₁₀ => ?_
  intro hb3 h0t h0s Γ0 l Γ' _ hft hfs0 hl hΓ hwt hws
  have hb3' : b3 = true := hb3
  subst hb3'
  have hsF := hS₁₀.store
  have F1 : st₁.Ext st₁₀ := E18.trans (hE₉.trans hE₁₀)
  have F7 : st₇.Ext st₁₀ := hE₈.trans (hE₉.trans hE₁₀)
  have F8 : st₈.Ext st₁₀ := hE₉.trans hE₁₀
  have q3 := hq₃.ext hS₃ (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans F7)))) (E3.lt hs)
  have q4 := hq₄.ext hS₄ (hE₅.trans (hE₆.trans (hE₇.trans F7))) (E4.lt ht)
  have q5 := hq₅.ext hS₅ (hE₆.trans (hE₇.trans F7)) (hE₅.lt hq₄.1) hsT5
  have q6 := hq₆.ext hS₆ (hE₇.trans F7) (hE₆.lt hsT5)
  have q7 := hq₇.ext hS₇ F7 (hE₇.lt hq₆.1) (E7.lt ht)
  have q9 := hq₉.ext hS₉ hE₁₀ fun p hp => ⟨hE₉.lt (hzip p hp).1, hE₉.lt (hzip p hp).2⟩
  have hrs : EqQ env U r s true st₁₀ := by
    have hfs8 : ∀ x ∈ rh :: fs, x < st₈.s.size := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hrh
      · exact hfs x hx
    have hargs1 : ∀ x ∈ h :: args, x < st₁.s.size := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hh
      · exact hargs x hx
    refine eqQ_apps hM hsF hlen' (fun L k => ?_) (fun L k => ?_)
      (Parts.le hS₈.store F8.store (hE₈.lt hr7) hfs8 hpr) (Parts.le hS₁.store F1.store (hE₁.lt hs) hargs1 hps)
      hq₁₀ (q9 rfl)
    · rw [Store.tmApps_eq', F8.store.tm r (hE₈.lt hr7), ← hrm, Store.tmApps_eq']
      congr 1 <;> first
        | exact List.map_congr_left fun p hp => by rw [F8.store.tm p (hfs p hp)]
        | rw [F8.store.tm rh hrh]
    · rw [Store.tmApps_eq', F1.store.tm s (hE₁.lt hs), ← hsm, Store.tmApps_eq']
      congr 1 <;> first
        | exact List.map_congr_left fun p hp => by rw [F1.store.tm p (hargs p hp)]
        | rw [F1.store.tm h hh]
  obtain ⟨hsT0, hfsT, -⟩ := q3.2 h0s
  obtain ⟨htT0, hftT, -⟩ := q4.2 h0t
  obtain ⟨hT0, hfT, -⟩ := q6.2 hsT0
  have fsT := Store.Fits.sub hsF hfs0 hfsT
  have ftT := Store.Fits.sub hsF hft hftT
  have fT := Store.Fits.sub hsF fsT hfT
  have h1 := InferQ.hit hsF q3 h0s hfs0 hl hΓ hws
  have h2 := InferQ.hit hsF q4 h0t hft hl hΓ hwt
  have w1 := wf_of_hasType hM hΓ h1
  have w2 := wf_of_hasType hM hΓ h2
  have h5 := EqQ.hit hsF q5 htT0 hsT0 ftT fsT hl hΓ w2 w1
  have htsT := hasType_of_red hM hΓ h2 fun _ => h5
  have h6 := RedQ.hit hsF q6 hsT0 fsT hl hΓ w1
  have htT' := hasType_of_red hM hΓ htsT fun _ => h6
  obtain ⟨-, hq7⟩ := q7 r rfl
  obtain ⟨hr0, hfr, hq7⟩ := hq7 hT0 h0t
  have htr := hq7 Γ0 l Γ' fT hft hl hΓ (wf_of_hasType hM hΓ htT') htT'
  have fr : st₁₀.s.Fits Γ0 r := by
    refine Store.Fits.of_from (srcs := [T, t]) (fun e he => ?_) (Store.lvl_le_of_fromL hsF hfr fun e he => ?_) hfr
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    all_goals rcases he with rfl | rfl
    · exact fT
    · exact hft
    · exact fT.1
    · exact hft.1
  obtain ⟨_, htr'⟩ := htr
  exact IsDefEqU.trans hM hΓ ⟨_, htr'⟩
    (EqQ.hit hsF hrs hr0 h0s fr hfs0 hl hΓ ⟨_, htr'.hasType.2⟩ hws)

theorem defeqCore_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqCoreOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.defeqCore.eq_2]
  refine ok_bind _ (ih.quick c t s st hS hx ht hs) fun q st₁ hS₁ hE₁ hq => ?_
  split
  · exact ok_pure _ hS₁ (EqOQ.some' hq)
  refine ok_bind _ (ok_get hS₁) fun a st₂ hS₂ hE₂ ha => ?_
  subst ha
  extract_lets jp
  have hjp : ∀ st', StOK env U st' → st.Ext st' → Ok env U (jp ()) st' (EqQ env U t s) := by
    intro st₃ hS₃ hE₃
    simp (config := { zeta := false }) only [jp]
    refine ok_bind _ (ih.proofIrrel c t s st₃ hS₃ (hx.ext hE₃) (hE₃.lt ht) (hE₃.lt hs)) fun p st₃' hS₃' hE₃' hp => ?_
    split
    · exact ok_pure _ hS₃' (EqOQ.some' hp)
    have E3' := hE₃.trans hE₃'
    refine ok_bind _ (ih.whnfCore c t st₃' hS₃' (hx.ext E3') (E3'.lt ht)) fun tn st₄ hS₄ hE₄ htn => ?_
    have E4 := E3'.trans hE₄
    refine ok_bind _ (ih.whnfCore c s st₄ hS₄ (hx.ext E4) (E4.lt hs)) fun sn st₅ hS₅ hE₅ hsn => ?_
    have E5 := E4.trans hE₅
    have htn5 := htn.ext hS₄ hE₅ (E4.lt ht)
    have fin : ∀ st' b, StOK env U st' → st₅.Ext st' → EqQ env U tn sn b st' → EqQ env U t s b st' :=
      fun st' b hS' h hq => EqQ.of_red hM hS'.store (htn5.ext hS₅ h (E5.lt ht)) (hsn.ext hS₅ h (E5.lt hs)) hq
    extract_lets jp2
    have hjp2 : ∀ st', StOK env U st' → st₅.Ext st' → Ok env U (jp2 ()) st' (EqQ env U t s) := by
      intro st₆ hS₆ hE₆
      simp (config := { zeta := false }) only [jp2]
      have E6 := E5.trans hE₆
      refine ok_bind _ (ih.lazyDelta c tn sn st₆ hS₆ (hx.ext E6) (hE₆.lt htn5.1) (hE₆.lt hsn.1))
        fun l st₈ hS₈ hE₈ hl => ?_
      rcases l with ⟨r, tn', sn'⟩
      obtain ⟨hr, htn', hsn'⟩ := hl
      have E58 := hE₆.trans hE₈
      have fin2 : ∀ st' b, StOK env U st' → st₈.Ext st' → EqQ env U tn' sn' b st' → EqQ env U t s b st' :=
        fun st' b hS' h hq => fin st' b hS' (E58.trans h) (EqQ.of_red hM hS'.store
          (htn'.ext hS₈ h (E58.lt htn5.1)) (hsn'.ext hS₈ h (E58.lt hsn.1)) hq)
      dsimp (config := { zeta := false }) only at hr htn' hsn' ⊢
      split
      · exact ok_pure _ hS₈ (fin _ _ hS₈ E58 (EqOQ.some' hr))
      refine ok_bind _ (ok_node hS₈) fun x st₉ hS₉ hE₉ hnx => ?_
      refine ok_bind _ (ok_node hS₉) fun y st₁₀ hS₁₀ hE₁₀ hny => ?_
      have E810 := hE₉.trans hE₁₀
      have ht10 : tn' < st₁₀.s.size := E810.lt htn'.1
      have hs10 : sn' < st₁₀.s.size := E810.lt hsn'.1
      have hnx10 : st₁₀.s.nodes[tn']? = some x := by rw [hE₁₀.store.nodes _ (hE₉.lt htn'.1)]; exact hnx
      extract_lets jp3
      have hjp3 : ∀ st', StOK env U st' → st₁₀.Ext st' → Ok env U (jp3 ()) st' (EqQ env U t s) := by
        intro st₀ hS₀ hE₀
        simp (config := { zeta := false }) only [jp3]
        have F0 := E810.trans hE₀
        have G0 := E6.trans (hE₈.trans F0)
        refine ok_bind _ (ih.projEq c tn' sn' st₀ hS₀ (hx.ext G0) (hE₀.lt ht10) (hE₀.lt hs10))
          fun bp st₁₁ hS₁₁ hE₁₁p hbp => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₁ (fin2 _ _ hS₁₁ (F0.trans hE₁₁p) (h ▸ hbp))
        have hE₁₁ := hE₀.trans hE₁₁p
        have F := E810.trans hE₁₁
        have G := G0.trans hE₁₁p
        refine ok_bind _ (ih.defeqApp c tn' sn' st₁₁ hS₁₁ (hx.ext G) (hE₁₁.lt ht10) (hE₁₁.lt hs10))
          fun b st₁₂ hS₁₂ hE₁₂ hb => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₂ (fin2 _ _ hS₁₂ (F.trans hE₁₂) (h ▸ hb))
        have G2 := G.trans hE₁₂
        have F2 := hE₁₁.trans hE₁₂
        refine ok_bind _ (ih.etaExp c tn' sn' st₁₂ hS₁₂ (hx.ext G2) (F2.lt ht10) (F2.lt hs10))
          fun b st₁₃ hS₁₃ hE₁₃ hb => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₃ (fin2 _ _ hS₁₃ ((F.trans hE₁₂).trans hE₁₃) (h ▸ hb))
        have G3 := G2.trans hE₁₃
        have F3 := F2.trans hE₁₃
        refine ok_bind _ (ih.etaExp c sn' tn' st₁₃ hS₁₃ (hx.ext G3) (F3.lt hs10) (F3.lt ht10))
          fun b st₁₄ hS₁₄ hE₁₄ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₄ (fin2 _ _ hS₁₄ (((F.trans hE₁₂).trans hE₁₃).trans hE₁₄) (EqQ.symm (h ▸ hb)))
        have G4 := G3.trans hE₁₄
        have F4 := F3.trans hE₁₄
        refine ok_bind _ (ih.etaStruct c tn' sn' st₁₄ hS₁₄ (hx.ext G4) (F4.lt ht10) (F4.lt hs10))
          fun b st₁₅ hS₁₅ hE₁₅ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₅ (fin2 _ _ hS₁₅ ((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅) (h ▸ hb))
        have G5 := G4.trans hE₁₅
        have F5 := F4.trans hE₁₅
        refine ok_bind _ (ih.etaStruct c sn' tn' st₁₅ hS₁₅ (hx.ext G5) (F5.lt hs10) (F5.lt ht10))
          fun b st₁₆ hS₁₆ hE₁₆ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₆
            (fin2 _ _ hS₁₆ (((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅).trans hE₁₆) (EqQ.symm (h ▸ hb)))
        have G6 := G5.trans hE₁₆
        have F6 := F5.trans hE₁₆
        exact ok_weaken (ih.unitLike c tn' sn' st₁₆ hS₁₆ (hx.ext G6) (F6.lt ht10) (F6.lt hs10))
          fun b st' hS' hE hq =>
            fin2 _ _ hS' ((((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅).trans hE₁₆).trans hE) hq
      split
      · rename_i a la b lb
        split
        · rename_i hab
          refine ok_pure _ hS₁₀ (fin2 _ _ hS₁₀ E810 ?_)
          intro _ _ _ Γ0 l Γ' _ _ _ hl hΓ hwt hws
          rw [Store.tm_node hS₁₀.store hnx10] at hwt ⊢
          rw [Store.tm_node hS₁₀.store hny] at hws ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          obtain ⟨rfl, hlv⟩ := hab
          exact IsDefEqU.const_congr hM hΓ hwt hws (levelsEq_forall₂ hlv)
        · exact hjp3 _ hS₁₀ (.refl _)
      · rename_i i j
        split
        · rename_i hij
          refine ok_pure _ hS₁₀ (fin2 _ _ hS₁₀ E810 ?_)
          intro _ _ _ Γ0 l Γ' _ _ _ hl hΓ hwt hws
          rw [Store.tm_node hS₁₀.store hnx10] at hwt ⊢
          rw [Store.tm_node hS₁₀.store hny]
          simp only [beq_iff_eq] at hij
          subst hij
          exact VEnv.IsDefEqU.refl hwt
        · exact hjp3 _ hS₁₀ (.refl _)
      · exact hjp3 _ hS₁₀ (.refl _)
    split
    · refine ok_bind _ (ih.quick c tn sn st₅ hS₅ (hx.ext E5) htn5.1 hsn.1) fun q st₆ hS₆ hE₆ hq => ?_
      split
      · exact ok_pure _ hS₆ (fin _ _ hS₆ hE₆ (EqOQ.some' hq))
      · exact hjp2 _ hS₆ hE₆
    · exact hjp2 _ hS₅ (.refl _)
  split
  · refine ok_bind _ (ok_lvlOf hS₂) fun _ st₃ hS₃ hE₃ _ => ?_
    have E3 := hE₁.trans (hE₂.trans hE₃)
    split
    · refine ok_bind _ (ih.whnf c t st₃ hS₃ (hx.ext E3) (E3.lt ht)) fun w st₄ hS₄ hE₄ hw => ?_
      split
      · rename_i hws; subst hws
        exact ok_pure _ hS₄ fun _ h0t _ Γ0 l Γ' _ hft _ hl hΓ hwt _ => RedQ.hit hS₄.store hw h0t hft hl hΓ hwt
      · exact hjp _ hS₄ (E3.trans hE₄)
    · exact hjp _ hS₃ E3
  · exact hjp _ hS₂ (hE₁.trans hE₂)

end
end Sgcheck.U
