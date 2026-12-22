module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.Sound
public import Sgcheck.U.SoundNat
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
set_option maxErrors 5000

theorem closed_of_tm_const_aux {s : Store} (hs : s.Inv) : ∀ (i c : Nat), (∀ L k, s.tm i L (c + k) = s.tm i 0 c) →
    s.lvl i = 0 ∧ ∀ n, (s.tm i 0 c).ClosedN n → s.rng i ≤ n := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro c h
  cases hx : s.nodes[i]? with
  | none =>
    have hn : s.nodes.size ≤ i := by
      rcases Nat.lt_or_ge i s.nodes.size with h' | h'
      · rw [CArr.getElem?_eq_some h'] at hx; cases hx
      · exact h'
    have hr : s.r[i]? = none := NArr.getElem?_eq_none (by have := hs.r_size; omega)
    have hl : s.lv[i]? = none := NArr.getElem?_eq_none (by have := hs.lv_size; omega)
    simp only [rng, lvl, hr, hl, Option.getD_none, Nat.zero_le, implies_true, and_self]
  | some x =>
    have hb := (hs.node i x hx).1
    have hrx := hs.r_eq i x hx
    have hlx := hs.lv_eq i x hx
    have ht : ∀ L k, s.tm i L k = x.denote s.v L k := Store.tm_node hs hx
    simp only [ht] at h ⊢
    cases x with
    | bvar j =>
      simp only [Node.level] at hlx; simp only [Node.range] at hrx
      refine ⟨hlx, fun n hn => ?_⟩
      simp only [Node.denote, VExpr.ClosedN] at hn; omega
    | sort u =>
      simp only [Node.level] at hlx; simp only [Node.range] at hrx
      exact ⟨hlx, fun n _ => by omega⟩
    | const c' us =>
      simp only [Node.level] at hlx; simp only [Node.range] at hrx
      exact ⟨hlx, fun n _ => by omega⟩
    | lit m =>
      simp only [Node.level] at hlx; simp only [Node.range] at hrx
      exact ⟨hlx, fun n _ => by omega⟩
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [Node.denote] at h ⊢
      have ha := ih a hb.1 c fun L k => (VExpr.app.inj (h L k)).1
      have hb' := ih b hb.2 c fun L k => (VExpr.app.inj (h L k)).2
      simp only [rng, lvl] at ha hb' hrx hlx ⊢
      refine ⟨by omega, fun n hn => ?_⟩
      have h1 := ha.2 n hn.1
      have h2 := hb'.2 n hn.2
      omega
    | lam A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [Node.denote] at h ⊢
      have ha := ih A hb.1 c fun L k => (VExpr.lam.inj (h L k)).1
      have hb' := ih b hb.2 (c + 1) fun L k => by
        have := (VExpr.lam.inj (h L k)).2; rwa [show c + k + 1 = c + 1 + k by omega] at this
      simp only [rng, lvl] at ha hb' hrx hlx ⊢
      refine ⟨by omega, fun n hn => ?_⟩
      have h1 := ha.2 n hn.1
      have h2 := hb'.2 (n + 1) hn.2
      omega
    | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [Node.denote] at h ⊢
      have ha := ih A hb.1 c fun L k => (VExpr.forallE.inj (h L k)).1
      have hb' := ih b hb.2 (c + 1) fun L k => by
        have := (VExpr.forallE.inj (h L k)).2; rwa [show c + k + 1 = c + 1 + k by omega] at this
      simp only [rng, lvl] at ha hb' hrx hlx ⊢
      refine ⟨by omega, fun n hn => ?_⟩
      have h1 := ha.2 n hn.1
      have h2 := hb'.2 (n + 1) hn.2
      omega
    | fvar l A =>
      have h1 := h 0 1
      simp only [Node.denote] at h1
      injection h1 with h1
      omega

theorem closed_of_tm_const {s : Store} (hs : s.Inv) {i : Nat} {e : VExpr} (h : ∀ L k, s.tm i L k = e)
    (hc : e.ClosedN) : s.rng i = 0 ∧ s.lvl i = 0 := by
  have := closed_of_tm_const_aux hs i 0 fun L k => by rw [h, h]
  exact ⟨Nat.le_zero.1 (this.2 0 (by rw [h]; exact hc)), this.1⟩

theorem FvFrom.of_lvl0 {s : Store} (hs : s.Inv) {j : Nat} (h : s.lvl j = 0) (srcs : List Nat) : s.FvFrom j srcs :=
  fun hr hn => absurd (reach_lvl hs hr hn) (by omega)

theorem Parts.fits {s : Store} (hs : s.Inv) {e : Nat} {xs : List Nat} (hp : Parts s e xs) {Γ : List VExpr}
    (hf : s.Fits Γ e) : ∀ x ∈ xs, s.Fits Γ x := fun x hx =>
  Fits.of_from (fun e' he' => by simp only [List.mem_singleton] at he'; subst he'; exact hf)
    (Nat.le_trans (lvl_le_of_from hs (hp x hx).2) hf.1) (hp x hx).2

theorem tm_lvl0 {s : Store} (hs : s.Inv) : ∀ i, s.lvl i = 0 → ∀ L k, s.tm i L k = s.tm i 0 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro h0 L k
  cases hx : s.nodes[i]? with
  | none => rw [Store.tm_none hs hx, Store.tm_none hs hx]
  | some x =>
    have hb := (hs.node i x hx).1
    have hlx := hs.lv_eq i x hx
    rw [Store.tm_node hs hx, Store.tm_node hs hx]
    cases x with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx; simp only [lvl] at hlx h0
      simp only [Node.denote]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 (by simp only [lvl]; omega) L k, ih b hb.2 (by simp only [lvl]; omega) L k]
    | lam A b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx; simp only [lvl] at hlx h0
      simp only [Node.denote]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 (by simp only [lvl]; omega) L k, ih b hb.2 (by simp only [lvl]; omega) L (k + 1),
        ih b hb.2 (by simp only [lvl]; omega) 0 1]
    | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx; simp only [lvl] at hlx h0
      simp only [Node.denote]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 (by simp only [lvl]; omega) L k, ih b hb.2 (by simp only [lvl]; omega) L (k + 1),
        ih b hb.2 (by simp only [lvl]; omega) 0 1]
    | fvar l A => simp only [Node.level] at hlx; simp only [lvl] at hlx h0; omega

theorem lvl0_child {s : Store} (hs : s.Inv) {i : Nat} {x : Node} (hx : s.nodes[i]? = some x) (h0 : s.lvl i = 0) :
    (∀ A b, x = .lam A b ∨ x = .pi A b ∨ x = .app A b → s.lvl A = 0 ∧ s.lvl b = 0) := by
  intro A b hx'
  have hlx := hs.lv_eq i x hx
  rcases hx' with rfl | rfl | rfl <;> simp only [Node.level, lvl] at hlx h0 ⊢ <;> omega

theorem peelLam_spec {s : Store} (hs : s.Inv) : ∀ {n i : Nat} {Bs : List Nat} {b : Nat}, i < s.size →
    s.lvl i = 0 → M.peelLam s n i = some (Bs, b) →
    Bs.length = n ∧ (∀ B ∈ Bs, B < s.size ∧ s.lvl B = 0) ∧ b < s.size ∧ s.lvl b = 0 ∧
      s.tm i 0 0 = lamTel (Bs.map fun B => s.tm B 0 0) (s.tm b 0 0)
  | 0, i, Bs, b, hi, h0, h => by
    simp only [M.peelLam, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hi, h0, rfl⟩
  | n + 1, i, Bs, b, hi, h0, h => by
    unfold M.peelLam at h
    split at h
    · rename_i A b0 hx
      obtain ⟨⟨Bs', b'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hB : A < i ∧ b0 < i := (hs.node i _ hx).1
      have hl := lvl0_child hs hx h0 A b0 (.inl rfl)
      obtain ⟨l, hBs, hb, hb0, ht⟩ := peelLam_spec hs (Nat.lt_trans hB.2 hi) hl.2 h'
      refine ⟨by simp [l], fun B hB' => ?_, hb, hb0, ?_⟩
      · rcases List.mem_cons.1 hB' with rfl | hB'
        · exact ⟨Nat.lt_trans hB.1 hi, hl.1⟩
        · exact hBs B hB'
      · rw [Store.tm_node hs hx]; show VExpr.lam (s.tm A 0 0) (s.tm b0 0 1) = _
        rw [tm_lvl0 hs b0 hl.2 0 1, ht]; rfl
    · cases h

theorem peelPi_spec {s : Store} (hs : s.Inv) : ∀ {n i : Nat} {Bs : List Nat} {b : Nat}, i < s.size →
    s.lvl i = 0 → M.peelPi s n i = some (Bs, b) →
    Bs.length = n ∧ (∀ B ∈ Bs, B < s.size ∧ s.lvl B = 0) ∧ b < s.size ∧ s.lvl b = 0 ∧
      s.tm i 0 0 = forallTel (Bs.map fun B => s.tm B 0 0) (s.tm b 0 0)
  | 0, i, Bs, b, hi, h0, h => by
    simp only [M.peelPi, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hi, h0, rfl⟩
  | n + 1, i, Bs, b, hi, h0, h => by
    unfold M.peelPi at h
    split at h
    · rename_i A b0 hx
      obtain ⟨⟨Bs', b'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hB : A < i ∧ b0 < i := (hs.node i _ hx).1
      have hl := lvl0_child hs hx h0 A b0 (.inr (.inl rfl))
      obtain ⟨l, hBs, hb, hb0, ht⟩ := peelPi_spec hs (Nat.lt_trans hB.2 hi) hl.2 h'
      refine ⟨by simp [l], fun B hB' => ?_, hb, hb0, ?_⟩
      · rcases List.mem_cons.1 hB' with rfl | hB'
        · exact ⟨Nat.lt_trans hB.1 hi, hl.1⟩
        · exact hBs B hB'
      · rw [Store.tm_node hs hx]; show VExpr.forallE (s.tm A 0 0) (s.tm b0 0 1) = _
        rw [tm_lvl0 hs b0 hl.2 0 1, ht]; rfl
    · cases h

theorem isVars_spec {s : Store} (hs : s.Inv) : ∀ {xs : List Nat}, M.isVars s xs = true →
    ∀ L k, xs.map (fun x => s.tm x L k) = varsL xs.length
  | [], _, _, _ => rfl
  | x :: xs, h, L, k => by
    simp only [M.isVars, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.length_cons, varsL, isVars_spec hs h.2 L k]
    rw [Store.tm_node hs h.1]; rfl

theorem etaHead_spec {s : Store} (hs : s.Inv) {cx : Cx} {uv lhs n Xh : Nat} (hl : lhs < s.size)
    (hl0 : s.lvl lhs = 0) (hty : ∀ {I u t}, cx.cty I = some (u, t) → t < s.size ∧ s.lvl t = 0)
    (h : M.etaHead cx s uv lhs n = some Xh) :
    ∃ (Bs : List Nat) (bd : Nat) (I : Name) (lv : List VLevel) (tI r : Nat),
      Bs.length = n ∧ (∀ B ∈ Bs, B < s.size) ∧
      s.tm lhs 0 0 = lamTel ((Bs.map fun B => s.tm B 0 0) ++ [(varsL n).foldl .app (.const I lv)]) (s.tm bd 0 0) ∧
      Xh < s.size ∧ (∀ L k, s.tm Xh L k = .const I lv) ∧ M.isOwnLevels lv 0 = true ∧ lv.length = uv ∧
      cx.cty I = some (uv, tI) ∧ s.tm tI 0 0 = forallTel (Bs.map fun B => s.tm B 0 0) (s.tm r 0 0) := by
  unfold M.etaHead at h
  split at h
  · rename_i Bs' bd hp
    obtain ⟨hlen, hBs, hbd, -, htl⟩ := peelLam_spec hs hl hl0 hp
    split at h
    · rename_i X hX
      have hXlt : n < Bs'.length := by rw [hlen]; omega
      have hXe : Bs'[n] = X := by rw [List.getElem?_eq_getElem hXlt] at hX; exact Option.some.inj hX
      have hXs : X < s.size ∧ s.lvl X = 0 := hBs X (hXe ▸ List.getElem_mem hXlt)
      obtain ⟨hsp1, -, hsp3, -⟩ := spine_spec hs hXs.1
      simp only at h
      split at h
      · rename_i I lv hnode
        split at h
        · rename_i hg
          simp only [Bool.and_eq_true, beq_iff_eq] at hg
          obtain ⟨⟨⟨hown, hlv⟩, hxl⟩, hvars⟩ := hg
          split at h
          · rename_i uI tI hc
            split at h
            · rename_i Qs r hq
              split at h
              · rename_i hg2
                simp only [Bool.and_eq_true, beq_iff_eq] at hg2
                obtain ⟨rfl, rfl⟩ := hg2
                cases h
                obtain ⟨-, -, -, -, htI⟩ := peelPi_spec hs (hty hc).1 (hty hc).2 hq
                have hXh : ∀ L k, s.tm (s.spine X).1 L k = .const I lv := fun L k => by
                  rw [Store.tm_node hs hnode]; rfl
                refine ⟨Bs'.take n, bd, I, lv, tI, r, by simp [hlen], fun B hB => (hBs B (List.mem_of_mem_take hB)).1,
                  ?_, hsp1, hXh, hown, hlv, hc, htI⟩
                rw [htl]
                congr 1
                have e : Bs' = Bs'.take n ++ [X] := by
                  rw [← hXe, ← List.take_succ_eq_append_getElem hXlt, List.take_of_length_le (by omega)]
                conv => lhs; rw [e]
                rw [List.map_append, List.map_singleton, ← hsp3, Store.tmApps_eq', hXh, isVars_spec hs hvars, hxl]
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem ok_instLC_closed {st : St} {ls : List VLevel} {i : Nat} {e : VExpr} (hS : StOK env U st)
    (hi : i < st.s.size) (ht : st.s.tm i = fun _ _ => normLvE e) (hc : e.ClosedN) :
    Ok env U (M.instLC ls i) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = (fun _ _ => storeSide ls e) ∧
      st'.s.rng j = 0 ∧ st'.s.lvl j = 0) := by
  have hci := closed_of_tm_const hS.store (fun L k => by rw [ht]) (closedN_normLvE hc)
  refine ok_weaken (ok_instLC hS hi) fun j st' _ hE ⟨hj, h⟩ => ?_
  have ht' : st'.s.tm i = fun _ _ => normLvE e := by rw [hE.store.tm i hi, ht]
  rcases h with ⟨he, rfl⟩ | ⟨he, hL⟩
  · refine ⟨hj, by rw [ht']; unfold storeSide; simp [he], by rw [hE.store.rng _ hi]; exact hci.1,
      by rw [hE.store.lvl _ hi]; exact hci.2⟩
  · have hr := hL.2.2.1
    rw [hE.store.rng _ hi, hci.1] at hr
    refine ⟨hj, ?_, Nat.le_zero.1 hr, hL.2.2.2.2⟩
    funext L k
    rw [hL.2.1 L k, ht']
    unfold storeSide; simp [he]

theorem ok_unfold (hM : MetaK env) {st : St} {c i : Nat} (hS : StOK env U st) (hx : CxOK env cx st)
    (hi : i < st.s.size) :
    Ok env U (M.unfold cx i) st (fun o st' => ∀ x, o = some x → RedQ env U i x st') := by
  unfold M.unfold
  refine ok_bind _ (ok_spine hS hi) fun p st₁ hS₁ hE₁ hp => ?_
  obtain ⟨h, args⟩ := p
  obtain ⟨hh, hargs, htm, hparts⟩ := hp
  dsimp only
  refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ hy => ?_
  split
  · rename_i nm ls
    refine ok_bind _ (ok_litOf hS₂) fun v st₃ hS₃ hE₃ _ => ?_
    split
    · exact ok_pure _ hS₃ fun _ h => nomatch h
    split
    · rename_i uv l rhs hds
      split
      · exact ok_pure _ hS₃ fun _ h => nomatch h
      rename_i huv
      refine ok_bind _ (ok_node hS₃) fun z st₄ hS₄ hE₄ hz => ?_
      split
      · rename_i n' lps
        split
        · exact ok_pure _ hS₄ fun _ h => nomatch h
        rename_i hcond
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
          Bool.not_eq_false] at hcond huv
        obtain ⟨⟨rfl, hlen⟩, hown⟩ := hcond
        have E14 := hE₁.trans (hE₂.trans (hE₃.trans hE₄))
        obtain ⟨hl, hr, df, hd, hdu, htl, htr⟩ := (hx.ext E14).ds hds
        have hlps : lps = VLevel.params uv := by have := isOwnLevels_params hown; rwa [hlen] at this
        have hlhs : normLvE df.lhs = .const n' (VLevel.params df.uvars) := by
          rw [← congrFun (congrFun htl 0) 0, congrFun (congrFun (tm_node hS₄ (.refl _) hz).2.2 0) 0, hdu, ← hlps]
          rfl
        have F4 := hE₂.trans (hE₃.trans hE₄)
        have hi1 := hE₁.lt hi
        refine ok_bind _ (ok_instLC_closed hS₄ hr htr (hM.ordered.closed.2 hd).2.1) fun j st₅ hS₅ hE₅ hj => ?_
        have F5 := F4.trans hE₅
        have hargs5 : ∀ a ∈ args, a < st₅.s.size := fun a ha => F5.lt (hargs a ha)
        refine ok_bind _ (ok_apps hS₅ hj.1 hargs5) fun k st₆ hS₆ hE₆ hk => ?_
        refine ok_pure _ hS₆ fun x hxk => ?_
        cases hxk
        have F6 := F5.trans hE₆
        refine ⟨hk.1, fun hri => ?_⟩
        have hri1 : st₁.s.rng i = 0 := by rw [← F6.store.rng i hi1]; exact hri
        have hfv : st₆.s.FvFrom k [i] := Store.FvFrom.trans hk.2.2.2 fun y hy' => by
          rcases List.mem_cons.1 hy' with rfl | hy'
          · exact FvFrom.of_lvl0 hS₆.store (by rw [hE₆.store.lvl _ hj.1]; exact hj.2.2.2) _
          · exact Store.FvFrom.le hS₁.store F6.store (hargs y hy') (by simpa using hi1)
              (hparts y (List.mem_cons_of_mem _ hy')).2
        refine ⟨Nat.le_zero.1 (hk.2.2.1 0 (Nat.le_of_eq hj.2.2.1) fun a ha => by
            rw [F5.store.rng a (hargs a ha)]; have := (hparts a (List.mem_cons_of_mem _ ha)).1; omega),
          hfv, fun Γ0 l Γ' _ _ W hΓ hw => ?_⟩
        have hlsn : ls.length = df.uvars := by rw [hdu]; exact huv.symm
        have hi6 : st₆.s.tm i Γ0.length 0 =
            (args.map fun a => st₆.s.tm a Γ0.length 0).foldl .app (.const n' ls) := by
          rw [F6.store.tm i hi1, ← htm Γ0.length 0, ← Store.tmApps_le F6.store hargs, Store.tmApps_eq']
          congr 1
          rw [← hE₂.store.tm h hh]; exact congrFun (congrFun (tm_node hS₂ (.refl _) hy).2.2 _) _
        have hk6 : st₆.s.tm k Γ0.length 0 =
            (args.map fun a => st₆.s.tm a Γ0.length 0).foldl .app (storeSide ls df.rhs) := by
          rw [hk.2.1 Γ0.length 0, congrFun (congrFun hj.2.1 _) _, ← Store.tmApps_le hE₆.store hargs5,
            Store.tmApps_eq']
        rw [hi6, lift'_foldl_app] at hw ⊢
        rw [hk6, lift'_foldl_app, storeSide_rhs_lift' hM hd]
        exact delta_apps hM hΓ hd hlsn hlhs hw
      · exact ok_pure _ hS₄ fun _ h => nomatch h
    · exact ok_pure _ hS₃ fun _ h => nomatch h
  · exact ok_pure _ hS₂ fun _ h => nomatch h

theorem ok_leafTy (hM : MetaK env) {st : St} {c e : Nat} (hS : StOK env U st) (hx : CxOK env cx st)
    (he : e < st.s.size) :
    Ok env U (M.leafTy cx c e) st (fun r st' => ∀ t, r = some t → CheckQ env U e t st') := by
  unfold M.leafTy
  refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hnx => ?_
  have he₁ := hE₁.lt he
  split
  · exact ok_throw _ _ _
  · rename_i l A
    have hA₁ : A < st₁.s.size := Nat.lt_trans (tm_node hS₁ (.refl _) hnx).1 he₁
    refine ok_bind _ (ok_rng hS₁) fun ra st₂ hS₂ hE₂ hra => ?_
    refine ok_bind _ (ok_get hS₂) fun g st₃ hS₃ hE₃ hg => ?_
    have hg' := hg.symm
    subst hg' hra
    have E3 := hE₂.trans hE₃
    split
    · rename_i hc
      refine ok_pure _ hS₃ fun t ht => ?_
      cases ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hr0, hlA⟩ := hc
      have hn3 : st₃.s.nodes[e]? = some (.fvar l A) := by rw [E3.store.nodes e he₁]; exact hnx
      have hA3 : A < st₃.s.size := E3.lt hA₁
      have hrA : st₃.s.rng A = 0 := by rw [hE₃.store.rng A (hE₂.lt hA₁)]; exact hr0
      refine ⟨hA3, fun _ => ⟨hrA, FvFrom.of_reach (.ann hn3 (.refl _)), fun Γ0 l' Γ' hlen hfit W _ _ => ?_⟩⟩
      have hle : st₃.s.lvl e = l + 1 := by
        rw [hS₃.store.lv_eq e _ hn3]; simp only [Node.level]
        rw [show st₃.s.lv[A]?.getD 0 = st₃.s.lvl A from rfl]; omega
      cases Γ0 with
      | nil => simp at hlen; omega
      | cons X rest =>
        have hrl : rest.length = l := by simp at hlen; omega
        have hX := hfit.2 (.refl _) hn3
        simp only [List.length_cons, hrl, show l + 1 - 1 - l = 0 by omega, List.getElem?_cons_zero,
          Option.some.injEq] at hX
        subst hX
        simp only [List.length_cons, hrl]
        rw [Store.tm_node hS₃.store hn3, Store.tm_weak hS₃.store 1 A l 0 hlA (by omega)]
        simp only [Node.denote, show 0 + (l + 1 - 1 - l) = 0 by omega]
        exact .bvar (Lookup.weak' W .zero)
    · exact ok_throw _ _ _
  · rename_i l
    refine ok_bind _ (ok_intern hS₁ (x := .sort l.succ) trivial) fun j st₂ hS₂ hE₂ hj =>
      ok_pure _ hS₂ fun t ht => ?_
    cases ht
    have hjc := closed_of_tm_const hS₂.store (fun L k => by rw [hj.2]; rfl) (e := .sort (SpecK.NatOps.lnorm l.succ)) trivial
    refine ⟨hj.1, fun _ => ⟨hjc.1, FvFrom.of_lvl0 hS₂.store hjc.2 _, fun Γ0 ρ Γ' _ _ _ _ hl => ?_⟩⟩
    rw [(tm_node hS₁ hE₂ hnx).2.2] at hl ⊢
    rw [hj.2]
    show env.HasType U _ (.sort l) (.sort (SpecK.NatOps.lnorm l.succ))
    have hl : l.WF U := hl
    exact .defeqDF (.sortDF (l := l.succ) hl (lnorm_wf (l := l.succ) hl) (equiv_lnorm _)) (.sortDF hl hl rfl)
  · rename_i nm ls
    split
    · rename_i uv ty hcty
      split
      · rename_i huv
        obtain ⟨hty, ci, hci, hcu, htmty⟩ := (hx.ext hE₁).cty hcty
        refine ok_bind _ (ok_instLC_closed hS₁ hty htmty (hM.ordered.closedC hci)) fun j st₂ hS₂ hE₂ hj =>
          ok_pure _ hS₂ fun t ht => ?_
        cases ht
        refine ⟨hj.1, fun _ => ⟨hj.2.2.1, FvFrom.of_lvl0 hS₂.store hj.2.2.2 _, fun Γ0 ρ Γ' _ _ _ _ hl => ?_⟩⟩
        rw [(tm_node hS₁ hE₂ hnx).2.2] at hl ⊢
        rw [hj.2.1]
        have hls : ∀ l ∈ ls, l.WF U := hl
        have hlen : ls.length = ci.uvars := by rw [hcu]; exact (beq_iff_eq.1 huv).symm
        show env.HasType U Γ' _ ((storeSide ls ci.type).lift' ρ)
        rw [lift'_closed (closedN_storeSide (hM.ordered.closedC hci)) ρ]
        exact hasType_const_storeSide hM (Γ := Γ') hci hls hlen
      · exact ok_throw _ _ _
    · exact ok_throw _ _ _
  · rename_i v
    split
    · rename_i hfam
      refine ok_bind _ (ok_intern hS₁ (x := .const ``Nat []) trivial) fun j st₂ hS₂ hE₂ hj =>
        ok_pure _ hS₂ fun t ht => ?_
      cases ht
      have hjc := closed_of_tm_const hS₂.store (fun L k => by rw [hj.2]; rfl) (e := .const ``Nat []) trivial
      refine ⟨hj.1, fun _ => ⟨hjc.1, FvFrom.of_lvl0 hS₂.store hjc.2 _, fun Γ0 ρ Γ' _ _ _ _ _ => ?_⟩⟩
      rw [(tm_node hS₁ hE₂ hnx).2.2, hj.2]
      show env.HasType U Γ' ((Soulgem.Spec.natB v).lift' ρ) ((VExpr.const ``Nat []).lift' ρ)
      rw [lift'_closed (Soulgem.SpecK.natB_closed v) ρ]
      exact ((hx.ext hE₁).litF hfam v).hasType.1
    · exact ok_throw _ _ _
  · exact ok_pure _ hS₁ fun t ht => nomatch ht

theorem whnfCore_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : WhnfCoreOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.whnfCore.eq_2]
  refine ok_bind _ (ok_node hS) fun y st₂ hS₂ hE₂ hy => ?_
  split
  · refine ok_bind _ (ok_litOf hS₂) fun v st₃ hS₃ hE₃ _ => ?_
    have E3 := hE₂.trans hE₃
    split
    · exact ok_pure _ hS₃ (RedQ.refl (E3.lt he))
    refine ok_bind _ (ok_get hS₃) fun a st₄ hS₄ hE₄ ha => ?_
    subst ha
    split
    · rename_i r hr; exact ok_pure _ hS₄ (hS₄.wc hr).2
    have E4 := E3.trans hE₄
    refine ok_bind _ (ok_tick hS₄) fun _ st₅ hS₅ hE₅ _ => ?_
    have E5 := E4.trans hE₅
    refine ok_bind _ (ok_spine hS₅ (E5.lt he)) fun p st₆ hS₆ hE₆ hp => ?_
    obtain ⟨h, args⟩ := p
    obtain ⟨hh, hargs, htm, hparts⟩ := hp
    have E6 := E5.trans hE₆
    have he₆ := E6.lt he
    dsimp (config := { zeta := false }) only
    extract_lets jp
    have hjp : ∀ r st', StOK env U st' → st₆.Ext st' → RedQ env U e r st' →
        Ok env U (jp r) st' (RedQ env U e) := by
      intro r st' hS' hE' hq
      simp only [jp]
      refine ok_bind _ (ok_insert_wc hS' (hE'.lt he₆) hq) fun _ st'' hS'' hE'' _ => ?_
      exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.lt he₆))
    refine ok_bind _ (ok_node hS₆) fun z st₇ hS₇ hE₇ hz => ?_
    have F7 := E6.trans hE₇
    have he₇ := hE₇.lt he₆
    split
    · refine ok_bind _ (ok_betaHead hS₇ he₇) fun j st₈ hS₈ hE₈ hj => ?_
      have F8 := F7.trans hE₈
      refine ok_bind _ (ih.whnfCore c j st₈ hS₈ (hx.ext F8) hj.1) fun r st₉ hS₉ hE₉ hr => ?_
      refine hjp r st₉ hS₉ (hE₇.trans (hE₈.trans hE₉)) ?_
      have hb : RedQ env U e j st₈ := ⟨hj.1, fun hre => ⟨hj.2.2.1 (by rw [← hE₈.store.rng e he₇]; exact hre),
        hj.2.2.2, fun Γ0 l Γ' _ _ W hΓ hw => by
          have hbs := hj.2.1 Γ0.length
          rw [← hE₈.store.tm e he₇] at hbs
          exact IsDefEqU.betaStar hM hΓ (hbs.lift' l) hw⟩⟩
      exact RedQ.trans hM hS₉.store (hb.ext hS₈ hE₉ (hE₈.lt he₇)) hr
    · rename_i nm ls
      have hargs₇ : ∀ a ∈ args, a < st₇.s.size := fun a ha => hE₇.lt (hargs a ha)
      refine ok_bind _ (ih.reduceRec c nm ls args st₇ hS₇ (hx.ext F7) hargs₇) fun o st₈ hS₈ hE₈ ho => ?_
      have F8 := F7.trans hE₈
      have he₈ := hE₈.lt he₇
      have G : st₆.s.Le st₈.s := (hE₇.trans hE₈).store
      have happ : ∀ L, appsTm st₈ (.const nm ls) args L = st₈.s.tm e L 0 := fun L => by
        have hh8 : st₈.s.tm h L 0 = .const nm ls := by
          rw [G.tm h hh, ← hE₇.store.tm h hh]; exact congrFun (congrFun (tm_node hS₇ (.refl _) hz).2.2 L) 0
        rw [← hh8, appsTm, Store.tmApps_le G hargs, G.tm h hh, G.tm e he₆]
        exact htm L 0
      split
      · rename_i r
        obtain ⟨hr8, hq⟩ := ho r rfl
        refine ok_bind _ (ih.whnfCore c r st₈ hS₈ (hx.ext F8) hr8) fun r' st₉ hS₉ hE₉ hr' => ?_
        refine hjp r' st₉ hS₉ (hE₇.trans (hE₈.trans hE₉)) ?_
        have hp8 := Parts.le hS₆.store G he₆ (fun x hx' => by
          rcases List.mem_cons.1 hx' with rfl | hx'
          · exact hh
          · exact hargs x hx') hparts
        have hb : RedQ env U e r st₈ := ⟨hr8, fun hre => by
          have hra : ∀ a ∈ args, st₈.s.rng a = 0 := fun a ha => by
            have := (hp8 a (List.mem_cons_of_mem _ ha)).1; omega
          obtain ⟨hr0, hfr, hq⟩ := hq hra
          refine ⟨hr0, Store.FvFrom.trans hfr fun a ha => (hp8 a (List.mem_cons_of_mem _ ha)).2,
            fun Γ0 l Γ' _ hfit W hΓ hw => ?_⟩
          have := hq Γ0 l Γ' (fun a ha => Parts.fits hS₈.store hp8 hfit a (List.mem_cons_of_mem _ ha)) W hΓ
            (by rw [happ]; exact hw)
          rwa [happ] at this⟩
        exact RedQ.trans hM hS₉.store (hb.ext hS₈ hE₉ he₈) hr'
      · exact hjp e st₈ hS₈ (hE₇.trans hE₈) (RedQ.refl he₈)
    · exact hjp e st₇ hS₇ hE₇ (RedQ.refl he₇)
  · exact ok_pure _ hS₂ (RedQ.refl (hE₂.lt he))

theorem whnf_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : WhnfOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.whnf.eq_2]
  refine ok_bind _ (ok_node hS) fun y st₂ hS₂ hE₂ hy => ?_
  split <;> try exact ok_pure _ hS₂ (RedQ.refl (hE₂.lt he))
  refine ok_bind _ (ok_litOf hS₂) fun v st₃ hS₃ hE₃ _ => ?_
  have E3 := hE₂.trans hE₃
  split
  · exact ok_pure _ hS₃ (RedQ.refl (E3.lt he))
  refine ok_bind _ (ok_get hS₃) fun st₄ st₄' hS₄ hE₄ ha => ?_
  subst ha
  have E4 := E3.trans hE₄
  have he₄ := E4.lt he
  split
  · rename_i r hr; exact ok_pure _ hS₄ (hS₄.wh hr).2
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  let P : Nat × Nat × Bool → St → Prop := fun b st' =>
    st₄.Ext st' ∧ RedQ env U e b.1 st' ∧ RedQ env U e b.2.1 st'
  have hstep : ∀ (a : Nat) (b : Nat × Nat × Bool) (stA : St), StOK env U stA → P b stA →
      Ok env U (do
        M.tick cx
        let t1 ← M.whnfCore cx n c b.fst
        let __do_lift ← M.reduceNat cx n c t1
        match __do_lift with
          | some v => pure (ForInStep.done (b.fst, v, true))
          | x => do
            let __do_lift ← M.unfold cx t1
            match __do_lift with
              | some t2 => pure (ForInStep.yield (t2, b.snd.fst, b.snd.snd))
              | none => pure (ForInStep.done (b.fst, t1, true))) stA (fun r st' => P r.value st') := by
    intro _ b stA hSA hP
    obtain ⟨hEA, ht, hr⟩ := hP
    have GA := E4.trans hEA
    refine ok_bind _ (ok_tick hSA) fun _ stB hSB hEB _ => ?_
    have GB := hEA.trans hEB
    refine ok_bind _ (ih.whnfCore c b.1 stB hSB (hx.ext (GA.trans hEB)) (hEB.lt ht.1)) fun t1 stC hSC hEC ht1 => ?_
    have GC := GB.trans hEC
    have heA := hEA.lt he₄
    have ht1' : RedQ env U e t1 stC := RedQ.trans hM hSC.store (ht.ext hSA (hEB.trans hEC) heA) ht1
    refine ok_bind _ (ih.reduceNat c t1 stC hSC (hx.ext (E4.trans GC)) ht1.1) fun o stD hSD hED ho => ?_
    have GD := GC.trans hED
    split
    · rename_i v
      exact ok_pure _ hSD ⟨GD, ht.ext hSA (hEB.trans (hEC.trans hED)) heA,
        RedQ.trans hM hSD.store (ht1'.ext hSC hED ((hEB.trans hEC).lt heA)) (ho v rfl)⟩
    · refine ok_bind _ (ok_unfold (c := c) hM hSD (hx.ext (E4.trans GD)) (hED.lt ht1.1))
        fun o2 stE hSE hEE ho2 => ?_
      have GE := GD.trans hEE
      split
      · rename_i t2
        exact ok_pure _ hSE ⟨GE, RedQ.trans hM hSE.store (ht1'.ext hSC (hED.trans hEE) ((hEB.trans hEC).lt heA))
          (ho2 t2 rfl), hr.ext hSA (hEB.trans (hEC.trans (hED.trans hEE))) heA⟩
      · exact ok_pure _ hSE ⟨GE, ht.ext hSA (hEB.trans (hEC.trans (hED.trans hEE))) heA,
          ht1'.ext hSC (hED.trans hEE) ((hEB.trans hEC).lt heA)⟩
  refine ok_bind P (ok_forIn_inv P hstep _ _ _ hS₄ ⟨.refl _, RedQ.refl he₄, RedQ.refl he₄⟩)
    fun b st₅ hS₅ hE₅ hb => ?_
  obtain ⟨-, -, hr⟩ := hb
  split
  · refine ok_bind _ (ok_insert_wh hS₅ (hE₅.lt he₄) hr) fun _ st₆ hS₆ hE₆ _ => ?_
    exact ok_pure _ hS₆ (hr.ext hS₅ hE₆ (hE₅.lt he₄))
  · exact ok_throw_bind _ _ _ _

theorem app_parts {s : Store} (hs : s.Inv) {i f a : Nat} (h : s.nodes[i]? = some (.app f a)) :
    f < s.size ∧ a < s.size ∧ (∀ L k, s.tm i L k = .app (s.tm f L k) (s.tm a L k)) ∧ Parts s i [f, a] := by
  have hb := (hs.node i _ h).1
  have hi : i < s.size := CArr.lt_size_of_getElem? h
  have hr := hs.r_eq i _ h
  simp only [Node.Below] at hb; simp only [Node.range] at hr
  refine ⟨Nat.lt_trans hb.1 hi, Nat.lt_trans hb.2 hi, fun L k => by rw [Store.tm_node hs h]; rfl, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by simp only [Store.rng] at hr ⊢; omega, FvFrom.of_reach (.appF h (.refl _))⟩
  · exact ⟨by simp only [Store.rng] at hr ⊢; omega, FvFrom.of_reach (.appA h (.refl _))⟩

theorem eqvMem_ok (t s : Nat) (st : St) (hS : StOK env U st) : Ok env U (M.eqvMem t s) st (EqQ env U t s) := by
  unfold M.eqvMem
  split
  · rename_i hts; subst hts
    exact ok_pure _ hS fun _ _ _ _ _ _ _ _ _ _ _ hw _ => let ⟨_, h⟩ := hw; ⟨_, h⟩
  refine ok_bind _ (ok_get hS) fun a st₂ hS₂ hE₂ ha => ?_
  subst ha
  refine ok_pure _ hS₂ fun hb => ?_
  rcases Bool.or_eq_true_iff.1 hb with hm | hm
  · exact (hS₂.eqv (Std.HashSet.contains_iff_mem.1 hm)).2.2 rfl
  · exact (hS₂.eqv (Std.HashSet.contains_iff_mem.1 hm)).2.2.symm rfl

theorem eqvC_ok (hM : MetaK env) : ∀ (n t s : Nat) (st : St), StOK env U st → t < st.s.size → s < st.s.size →
    Ok env U (M.eqvC n t s) st (EqQ env U t s)
  | 0, _, _, st, hS, _, _ => by
    rw [M.eqvC.eq_1]; exact ok_pure _ hS fun h => absurd h Bool.false_ne_true
  | n + 1, t, s, st, hS, ht, hs => by
    rw [M.eqvC.eq_2]
    split
    · rename_i hts; subst hts
      exact ok_pure _ hS fun _ _ _ _ _ _ _ _ _ _ _ hw _ => let ⟨_, h⟩ := hw; ⟨_, h⟩
    refine ok_bind _ (ok_get hS) fun a st₂ hS₂ hE₂ ha => ?_
    subst ha
    dsimp only
    split
    · rename_i hm
      rcases Bool.or_eq_true_iff.1 hm with hm | hm
      · exact ok_pure _ hS₂ (hS₂.eqv (Std.HashSet.contains_iff_mem.1 hm)).2.2
      · exact ok_pure _ hS₂ (hS₂.eqv (Std.HashSet.contains_iff_mem.1 hm)).2.2.symm
    refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hx => ?_
    refine ok_bind _ (ok_node hS₃) fun y st₄ hS₄ hE₄ hy => ?_
    have E4 := hE₂.trans (hE₃.trans hE₄)
    split
    · rename_i f a g b
      have hx' : st₄.s.nodes[t]? = some (.app f a) := by
        rw [hE₄.store.nodes t ((hE₂.trans hE₃).lt ht)]; exact hx
      obtain ⟨hf, ha, htm, hpt⟩ := app_parts hS₄.store hx'
      obtain ⟨hg, hb, hsm, hps⟩ := app_parts hS₄.store hy
      refine ok_bind _ (eqvC_ok hM n f g st₄ hS₄ hf hg) fun r₁ st₅ hS₅ hE₅ hq₁ => ?_
      split
      rotate_left
      · exact ok_pure _ hS₅ fun h => absurd h Bool.false_ne_true
      rename_i hr₁
      have hr₁' : r₁ = true := by simpa using hr₁
      subst hr₁'
      refine ok_bind _ (eqvMem_ok a b st₅ hS₅) fun r₂ st₆ hS₆ hE₆ hq₂ => ?_
      split
      rotate_left
      · exact ok_pure _ hS₆ fun h => absurd h Bool.false_ne_true
      rename_i hr₂
      have hr₂' : r₂ = true := by simpa using hr₂
      subst hr₂'
      have E6 := hE₅.trans hE₆
      have hq : EqQ env U t s true st₆ :=
        eqQ_split hM hS₄ hS₆ E6 (as := [a]) (bs := [b]) rfl (E4.lt ht) (E4.lt hs) hf hg
          (by simpa using ha) (by simpa using hb) (fun L k => (htm L k).symm) (fun L k => (hsm L k).symm) hpt hps
          (hq₁.ext hS₅ hE₆ (hE₅.lt hf) (hE₅.lt hg)) (by simpa using hq₂)
      refine ok_bind _ (ok_insert_eqv hS₆ ((E4.trans E6).lt ht) ((E4.trans E6).lt hs) hq) fun _ st₇ hS₇ hE₇ _ => ?_
      exact ok_pure _ hS₇ (hq.ext hS₆ hE₇ ((E4.trans E6).lt ht) ((E4.trans E6).lt hs))
    · exact ok_pure _ hS₄ fun h => absurd h Bool.false_ne_true

section
open SpecK.NatOps

theorem litOf_go_spec {st : St} (hS : StOK env U st) (hx : CxOK env cx st) :
    ∀ f i k, M.litOf?.go st f i = some k → i < st.s.size ∧ ∀ L k', st.s.tm i L k' = Soulgem.Spec.natB k
  | 0, _, _, h => by simp [M.litOf?.go] at h
  | f + 1, i, k, h => by
    simp only [M.litOf?.go] at h
    split at h
    · rename_i hi; cases h; subst hi; exact ⟨hx.zero.1, fun L k' => by rw [hx.zero.2]; rfl⟩
    split at h
    · rename_i g x hgx
      refine ⟨CArr.lt_size_of_getElem? hgx, fun L d => ?_⟩
      have hti : st.s.tm i L d = .app (st.s.tm g L d) (st.s.tm x L d) := (app_parts hS.store hgx).2.2.1 L d
      split at h
      · rename_i hg
        subst hg
        cases hk : M.litOf?.go st f x with
        | none => rw [hk] at h; cases h
        | some k' =>
          rw [hk] at h
          have ih := (litOf_go_spec hS hx f x k' hk).2 L d
          simp only [Option.bind_some] at h
          have hsc : st.s.tm st.succ L d = .const ``Nat.succ [] := by rw [hx.succ.2]
          rw [hti, hsc, ih]
          split at h
          · rename_i hc
            cases h
            rcases Bool.or_eq_true_iff.1 hc.1 with hc | hc
            · exact (Soulgem.SpecK.natB_succ_lt (by simpa using hc)).symm
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              obtain ⟨hge, hev⟩ := hc
              rw [Soulgem.SpecK.natB_ge (n := k' + 1) (by omega), Soulgem.SpecK.natB_ge (n := k') hge]
              simp only [show (k' + 1) % 2 ≠ 0 by omega, hev, ite_true, ite_false, show (k' + 1) / 2 = k' / 2 by omega]
              rfl
          · cases h
      · split at h
        · rename_i hg
          subst hg
          cases hk : M.litOf?.go st f x with
          | none => rw [hk] at h; cases h
          | some k' =>
            rw [hk] at h
            have ih := (litOf_go_spec hS hx f x k' hk).2 L d
            simp only [Option.bind_some] at h
            have hdb : st.s.tm st.dbl L d = normLvE Soulgem.Spec.dblV := by rw [hx.dbl.2]
            rw [hti, hdb, ih, normLvE_dblV]
            split at h
            · rename_i hc
              cases h
              rw [Soulgem.SpecK.natB_ge (n := 2 * k') (by simpa using hc.1)]
              simp only [show 2 * k' % 2 = 0 by omega, ite_true, show 2 * k' / 2 = k' by omega]
            · cases h
        · cases h
    · rename_i n hn
      cases h
      exact ⟨CArr.lt_size_of_getElem? hn, fun L k' => by rw [Store.tm_node hS.store hn]; rfl⟩
    · cases h

theorem ok_litOf' {st : St} {i : Nat} (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (M.litOf? i) st (fun o st' => ∀ k, o = some k → i < st'.s.size ∧
      (∀ L k', st'.s.tm i L k' = Soulgem.Spec.natB k) ∧ st'.s.lvl i = 0 ∧ st'.s.rng i = 0) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.litOf? i st = .ok ((M.litHit st i).orElse fun _ => M.litOf?.go st (i + 1) i) st := rfl
  rw [e] at h; cases h
  refine ⟨rfl, fun k hk => ?_⟩
  have hit : i < st.s.size ∧ ∀ L k', st.s.tm i L k' = Soulgem.Spec.natB k := by
    cases hl : M.litHit st i with
    | none => rw [hl] at hk; exact litOf_go_spec hS hx (i + 1) i k hk
    | some n =>
      rw [hl] at hk; cases hk
      unfold M.litHit at hl
      split at hl
      · split at hl
        · obtain ⟨hi, ht, -, -⟩ := hS.lit hl; exact ⟨hi, ht⟩
        · cases hl
      · cases hl
  obtain ⟨hi, ht⟩ := hit
  have hc := closed_of_tm_const hS.store ht (Soulgem.SpecK.natB_closed k)
  exact ⟨hi, ht, hc.2, hc.1⟩

theorem ok_litOfG {st : St} {i : Nat} (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (if cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true then M.litOf? i else pure none) st
      (fun o st' => ∀ k, o = some k → cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true ∧
        i < st'.s.size ∧ (∀ L k', st'.s.tm i L k' = Soulgem.Spec.natB k) ∧ st'.s.lvl i = 0 ∧ st'.s.rng i = 0) := by
  by_cases hl : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true
  · rw [if_pos hl]
    exact ok_weaken (ok_litOf' hS hx) fun o st' _ _ h k hk => ⟨hl, h k hk⟩
  · rw [if_neg hl]
    exact ok_pure _ hS fun _ h => nomatch h

theorem ok_succOf {st : St} {i : Nat} (hM : MetaK env) (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (M.succOf? cx i) st (fun o st' => ∀ x, o = some x → x < st'.s.size ∧ Parts st'.s i [x] ∧
      ∀ L (l : Lift) Γ, OnCtx Γ (env.IsType U) → VExpr.WF env U Γ ((st'.s.tm i L 0).lift' l) →
        env.IsDefEqU U Γ ((st'.s.tm i L 0).lift' l) (.app (.const ``Nat.succ []) ((st'.s.tm x L 0).lift' l))) := by
  unfold M.succOf?
  refine ok_bind _ (ok_get hS) fun st₁ st₁' hS₁ hE₁ ha => ?_
  subst ha
  extract_lets jp
  have hjp : Ok env U (jp ()) st₁ (fun o st' => ∀ x, o = some x → x < st'.s.size ∧ Parts st'.s i [x] ∧
      ∀ L (l : Lift) Γ, OnCtx Γ (env.IsType U) → VExpr.WF env U Γ ((st'.s.tm i L 0).lift' l) →
        env.IsDefEqU U Γ ((st'.s.tm i L 0).lift' l) (.app (.const ``Nat.succ []) ((st'.s.tm x L 0).lift' l))) := by
    simp only [jp]
    by_cases hnl : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = false
    · have : (!cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit) = true := by rw [hnl]; rfl
      rw [if_pos this]
      exact ok_pure _ hS₁ fun _ h => nomatch h
    have hl : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true := by simpa using hnl
    have : ¬ (!cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit) = true := by rw [hl]; decide
    rw [if_neg this]
    refine ok_bind _ (ok_litOf' hS₁ (hx.ext hE₁)) fun o st₂ hS₂ hE₂ ho => ?_
    split
    · rename_i k
      have hk := ho (k + 1) rfl
      refine ok_bind _ (ok_natC hS₂ k) fun j st₃ hS₃ hE₃ hj => ?_
      refine ok_pure _ hS₃ fun x hxj => ?_
      cases hxj
      have hj0 : st₃.s.rng j = 0 := Nat.le_zero.1 (hj.2.2.2 0 (Soulgem.SpecK.natB_closed k))
      refine ⟨hj.1, fun y hy => ?_, fun L l Γ hΓ _ => ?_⟩
      · simp only [List.mem_singleton] at hy; subst hy
        exact ⟨by rw [hj0]; exact Nat.zero_le _, FvFrom.of_lvl0 hS₃.store hj.2.2.1 _⟩
      rw [hE₃.store.tm i hk.1, hk.2.1, hj.2.1, normLvE_natB, lift'_closed (Soulgem.SpecK.natB_closed _),
        lift'_closed (Soulgem.SpecK.natB_closed _)]
      exact natB_succ_defeq hM ((hx.ext (hE₁.trans hE₂)).litF hl) hΓ k
    · exact ok_pure _ hS₂ fun _ h => nomatch h
  split
  · rename_i g x' hnx
    split
    · rename_i hg
      subst hg
      refine ok_pure _ hS₁ fun x hxx => ?_
      cases hxx
      obtain ⟨-, hx'', htm, hp⟩ := app_parts hS₁.store hnx
      refine ⟨hx'', fun y hy => hp y (by simp at hy; simp [hy]), fun L l Γ hΓ hw => ?_⟩
      have hsc : st₁.s.tm st₁.succ L 0 = .const ``Nat.succ [] := by rw [(hx.ext hE₁).succ.2]
      rw [htm, hsc] at hw ⊢
      exact VEnv.IsDefEqU.refl hw
    · exact hjp
  · exact hjp

theorem offset_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : OffsetOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.offset.eq_2]
  refine ok_bind _ (ok_litOf' (i := t) hS hx) fun o1 st₁ hS₁ hE₁ ho1 => ?_
  refine ok_bind _ (ok_litOf' (i := s) hS₁ (hx.ext hE₁)) fun o2 st₂ hS₂ hE₂ ho2 => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i hcnd
    simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
    obtain ⟨rfl, rfl⟩ := hcnd
    refine ok_pure _ hS₂ fun _ _ _ Γ0 l Γ' _ _ _ _ _ hwt _ => ?_
    have h1 := ho1 0 rfl
    have e1 : st₂.s.tm t Γ0.length 0 = Soulgem.Spec.natB 0 := by rw [hE₂.store.tm t h1.1]; exact h1.2.1 _ _
    rw [e1] at hwt; rw [e1, (ho2 0 rfl).2.1]
    exact VEnv.IsDefEqU.refl hwt
  refine ok_bind _ (ok_succOf (i := t) hM hS₂ (hx.ext E2)) fun p1 st₃ hS₃ hE₃ hp1 => ?_
  refine ok_bind _ (ok_succOf (i := s) hM hS₃ (hx.ext (E2.trans hE₃))) fun p2 st₄ hS₄ hE₄ hp2 => ?_
  have E4 := E2.trans (hE₃.trans hE₄)
  split
  · rename_i t' s'
    obtain ⟨ht', hpt, hT⟩ := hp1 t' rfl
    obtain ⟨hs', hps, hS'⟩ := hp2 s' rfl
    refine ok_bind _ (ih.defeqCore c t' s' st₄ hS₄ (hx.ext E4) (hE₄.lt ht') hs')
      fun r st₅ hS₅ hE₅ hr => ?_
    refine ok_pure _ hS₅ fun hb hrt hrs Γ0 l Γ' _ hft hfs W hΓ hwt hws => ?_
    have hr' : r = true := by simpa using hb
    subst hr'
    have F35 := hE₄.trans hE₅
    have ht3 : t < st₃.s.size := (E2.trans hE₃).lt ht
    have hs4 : s < st₄.s.size := E4.lt hs
    have et : st₅.s.tm t = st₃.s.tm t := F35.store.tm t ht3
    have et' : st₅.s.tm t' = st₃.s.tm t' := F35.store.tm t' ht'
    have es : st₅.s.tm s = st₄.s.tm s := hE₅.store.tm s hs4
    have es' : st₅.s.tm s' = st₄.s.tm s' := hE₅.store.tm s' hs'
    have hpt5 : Parts st₅.s t [t'] := Parts.le hS₃.store F35.store ht3 (by simpa using ht') hpt
    have hps5 : Parts st₅.s s [s'] := Parts.le hS₄.store hE₅.store hs4 (by simpa using hs') hps
    have hT' := hT Γ0.length l Γ' hΓ (by rw [← et]; exact hwt)
    have hS'' := hS' Γ0.length l Γ' hΓ (by rw [← es]; exact hws)
    obtain ⟨_, _, _, hwt'⟩ := (IsDefEqU.wf_right hT').app_inv hM.ordered hΓ
    obtain ⟨_, _, hsucc, hws'⟩ := (IsDefEqU.wf_right hS'').app_inv hM.ordered hΓ
    have heq := EqQ.hit hS₅.store hr (by have := (hpt5 t' (by simp)).1; omega)
      (by have := (hps5 s' (by simp)).1; omega) (Parts.fits hS₅.store hpt5 hft t' (by simp))
      (Parts.fits hS₅.store hps5 hfs s' (by simp)) W hΓ (by rw [et']; exact ⟨_, hwt'⟩) (by rw [es']; exact ⟨_, hws'⟩)
    rw [et', es'] at heq
    rw [et] at ⊢; rw [es]
    have hc' := IsDefEqU.app_congr hM hΓ (IsDefEqU.wf_right hT') (VEnv.IsDefEqU.refl ⟨_, hsucc⟩) heq
    exact IsDefEqU.trans hM hΓ hT' (IsDefEqU.trans hM hΓ hc' hS''.symm)
  · exact ok_pure _ hS₄ fun h => absurd h (by decide)

theorem rhsB_closed (q : NatStep) : q.rhsB.ClosedN := by
  cases q <;> simp only [NatStep.rhsB] <;> first
    | exact Soulgem.SpecK.natB_closed _
    | exact ⟨trivial, Soulgem.SpecK.natB_closed _⟩
    | trivial
    | (split <;> trivial)

theorem reduceNat_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ReduceNatOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.reduceNat.eq_2]
  refine ok_bind _ (ok_litOf' (i := e) hS hx) fun o st₁ hS₁ hE₁ _ => ?_
  split
  · exact ok_pure _ hS₁ fun _ h => nomatch h
  rename_i hguard
  have hl : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true := by
    cases hc : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit
    · exfalso; apply hguard; rw [hc]; simp
    · rfl
  refine ok_bind _ (ok_get hS₁) fun st₂ st₂' hS₂ hE₂ ha => ?_
  subst ha
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ok_node hS₂) fun y0 st₃ hS₃ hE₃ hy0 => ?_
  have E3 := E2.trans hE₃
  have he₃ := E3.lt he
  split
  · rename_i g y
    obtain ⟨hg, hy, htm, hp⟩ := app_parts hS₃.store hy0
    split
    · rename_i hgs
      split
      · exact ok_pure _ hS₃ fun _ h => nomatch h
      refine ok_bind _ (ih.whnf c y st₃ hS₃ (hx.ext E3) hy) fun y' st₄ hS₄ hE₄ hy' => ?_
      have E4 := E3.trans hE₄
      refine ok_bind _ (ok_litOf' (i := y') hS₄ (hx.ext E4)) fun o st₅ hS₅ hE₅ ho => ?_
      have E5 := E4.trans hE₅
      split
      · rename_i v
        refine ok_bind _ (ok_natC hS₅ (v + 1)) fun j st₆ hS₆ hE₆ hj => ?_
        refine ok_pure _ hS₆ fun x hxj => ?_
        cases hxj
        have F := hE₄.trans (hE₅.trans hE₆)
        have G := hE₅.trans hE₆
        refine ⟨hj.1, fun hre => ⟨Nat.le_zero.1 (hj.2.2.2 0 (Soulgem.SpecK.natB_closed _)),
          FvFrom.of_lvl0 hS₆.store hj.2.2.1 _, fun Γ0 l Γ' _ hfit W hΓ hw => ?_⟩⟩
        have hp6 := Parts.le hS₃.store F.store he₃ (by simp [hg, hy]) hp
        have hsc := (hx.ext E2).succ
        have he6 : st₆.s.tm e Γ0.length 0 = .app (.const ``Nat.succ []) (st₃.s.tm y Γ0.length 0) := by
          rw [F.store.tm e he₃, htm, hgs, hE₃.store.tm _ hsc.1, hsc.2]
        rw [he6] at hw ⊢
        rw [hj.2.1, normLvE_natB, lift'_closed (Soulgem.SpecK.natB_closed _)]
        simp only [VExpr.lift'] at hw ⊢
        refine natSucc_red hM ((hx.ext E4).litF hl) hΓ hw fun hwy => ?_
        have hv := ho v rfl
        have hq6 := RedQ.ext hS₄ G (hE₄.lt hy) hy'
        have := RedQ.hit hS₆.store hq6 (by have := (hp6 y (by simp)).1; omega)
          (Parts.fits hS₆.store hp6 hfit y (by simp)) W hΓ (by rw [F.store.tm y hy]; exact hwy)
        rwa [F.store.tm y hy, hE₆.store.tm y' hv.1, hv.2.1, lift'_closed (Soulgem.SpecK.natB_closed _)] at this
      · exact ok_pure _ hS₅ fun _ h => nomatch h
    · refine ok_bind _ (ok_node hS₃) fun z st₄ hS₄ hE₄ hz => ?_
      have E4 := E3.trans hE₄
      split
      · rename_i op x
        obtain ⟨hop, hx0, htmg, hpg⟩ := app_parts hS₄.store hz
        refine ok_bind _ (ok_node hS₄) fun w st₅ hS₅ hE₅ hw0 => ?_
        have E5 := E4.trans hE₅
        split
        · rename_i opn
          have hopm := (tm_node hS₅ (.refl _) hw0).2.2
          split
          · rename_i q0 hq0
            split
            · exact ok_pure _ hS₅ fun _ h => nomatch h
            refine ok_bind _ (ih.whnf c x st₅ hS₅ (hx.ext E5) (hE₅.lt hx0))
              fun x' st₆ hS₆ hE₆ hx' => ?_
            have E6 := E5.trans hE₆
            refine ok_bind _ (ok_litOf' (i := x') hS₆ (hx.ext E6)) fun oa st₇ hS₇ hE₇ hoa => ?_
            have E7 := E6.trans hE₇
            split
            · rename_i a
              refine ok_bind _ (ih.whnf c y st₇ hS₇ (hx.ext E7) ((hE₄.trans (hE₅.trans (hE₆.trans hE₇))).lt hy))
                fun y' st₈ hS₈ hE₈ hy' => ?_
              have E8 := E7.trans hE₈
              refine ok_bind _ (ok_litOf' (i := y') hS₈ (hx.ext E8)) fun ob st₉ hS₉ hE₉ hob => ?_
              have E9 := E8.trans hE₉
              split
              · rename_i b
                split
                · rename_i q hq
                  split
                  · exact ok_pure _ hS₉ fun _ h => nomatch h
                  rename_i hcert
                  refine ok_bind _ (ok_rhsC hS₉ q) fun j st₁₀ hS₁₀ hE₁₀ hj => ?_
                  refine ok_pure _ hS₁₀ fun r hr => ?_
                  cases hr
                  have F := hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀)))))
                  have F4 := hE₅.trans (hE₆.trans (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))))
                  refine ⟨hj.1, fun hre => ⟨Nat.le_zero.1 (hj.2.2.2 0 (rhsB_closed q)),
                    FvFrom.of_lvl0 hS₁₀.store hj.2.2.1 _, fun Γ0 l Γ' _ hfit W hΓ hw => ?_⟩⟩
                  have hp10 := Parts.le hS₃.store F.store he₃ (by simp [hg, hy]) hp
                  have hpg10 := Parts.le hS₄.store F4.store (hE₄.lt hg) (by simp [hop, hx0]) hpg
                  have hfg := Parts.fits hS₁₀.store hp10 hfit g (by simp)
                  have hrg : st₁₀.s.rng g = 0 := by have := (hp10 g (by simp)).1; omega
                  have he10 : st₁₀.s.tm e Γ0.length 0 =
                      .app (.app (.const opn []) (st₄.s.tm x Γ0.length 0)) (st₃.s.tm y Γ0.length 0) := by
                    rw [F.store.tm e he₃, htm, ← hE₄.store.tm g hg, htmg, ← hE₅.store.tm op hop, hopm]
                    rfl
                  rw [he10] at hw ⊢
                  rw [hj.2.1, normLvE_rhsB, rhsB_lift']
                  simp only [VExpr.lift'] at hw ⊢
                  have hcf : certified cx.fams q = true := by simpa using hcert
                  refine natOp_red hM ((hx.ext E9).litF hl) (hx.ext E9).fams hΓ hq hcf hw (fun hwx => ?_) (fun hwy => ?_)
                  · have G := hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))
                    have hx5 : x < st₅.s.size := hE₅.lt hx0
                    have hq10 := RedQ.ext hS₆ G (hE₆.lt hx5) hx'
                    have := RedQ.hit hS₁₀.store hq10 (by have := (hpg10 x (by simp)).1; omega)
                      (Parts.fits hS₁₀.store hpg10 hfg x (by simp)) W hΓ
                      (by rw [F4.store.tm x hx0]; exact hwx)
                    rwa [F4.store.tm x hx0, (hE₈.trans (hE₉.trans hE₁₀)).store.tm x' (hoa a rfl).1, (hoa a rfl).2.1,
                      lift'_closed (Soulgem.SpecK.natB_closed _)] at this
                  · have G := hE₉.trans hE₁₀
                    have hq10 := RedQ.ext hS₈ G ((hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₈)))).lt hy) hy'
                    have := RedQ.hit hS₁₀.store hq10 (by have := (hp10 y (by simp)).1; omega)
                      (Parts.fits hS₁₀.store hp10 hfit y (by simp)) W hΓ (by rw [F.store.tm y hy]; exact hwy)
                    rwa [F.store.tm y hy, hE₁₀.store.tm y' (hob b rfl).1, (hob b rfl).2.1,
                      lift'_closed (Soulgem.SpecK.natB_closed _)] at this
                · exact ok_throw _ _ _
              · exact ok_pure _ hS₉ fun _ h => nomatch h
            · exact ok_pure _ hS₇ fun _ h => nomatch h
          · exact ok_pure _ hS₅ fun _ h => nomatch h
        · exact ok_pure _ hS₅ fun _ h => nomatch h
      · exact ok_pure _ hS₄ fun _ h => nomatch h
  · exact ok_pure _ hS₃ fun _ h => nomatch h

end

theorem FvFrom.sub {s : Store} {x : Nat} {ys zs : List Nat} (h : s.FvFrom x ys) (hs : ∀ y ∈ ys, y ∈ zs) :
    s.FvFrom x zs := Store.FvFrom.trans h fun y hy => Store.FvFrom.self (hs y hy)

theorem ok_instLC_stI {st : St} {ls : List VLevel} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.instLC ls i) st (fun j st' => j < st'.s.size ∧ ∀ L k, st'.s.tm j L k = stI ls (st.s.tm i L k)) := by
  refine ok_weaken (ok_instLC hS hi) fun j st' _ hE ⟨hj, h⟩ => ⟨hj, fun L k => ?_⟩
  rcases h with ⟨he, rfl⟩ | ⟨he, hL⟩
  · rw [hE.store.tm _ hi]; unfold stI; simp [he]
  · rw [hL.2.1 L k, hE.store.tm _ hi]; unfold stI; simp [he]

theorem CxOK.cty_lvl (hM : MetaK env) {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {I : Name} {u t : Nat}
    (h : cx.cty I = some (u, t)) : t < st.s.size ∧ st.s.lvl t = 0 := by
  obtain ⟨ht, ci, hci, -, htm⟩ := hx.cty h
  exact ⟨ht, (closed_of_tm_const hS.store (fun L k => by rw [htm]) (closedN_normLvE (hM.ordered.closedC hci))).2⟩

theorem ok_etaRule (hM : MetaK env) {cx : Cx} {st : St} {c : Nat} {k : Name} {T x : Nat} (hS : StOK env U st)
    (hx : CxOK env cx st) (hT : T < st.s.size) (hxs : x < st.s.size) :
    Ok env U (M.etaRule cx k T x) st (EtaQ env U T x) := by
  unfold M.etaRule
  split
  rotate_left
  · exact ok_pure _ hS fun _ h => nomatch h
  rename_i uv lhs rhs hds
  obtain ⟨hl, hr, df, hdf, hdu, htl, htr⟩ := hx.ds (etaDs_some hds)
  have hcl := hM.ordered.closed.2 hdf
  refine ok_bind _ (ok_spine hS hT) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨Th, ps⟩ := sp
  obtain ⟨hTh, hps, hspe, hparts⟩ := hsp
  dsimp only at hTh hps hspe hparts
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ hnd => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i I' ls
    have hThtm : ∀ L k, st₂.s.tm Th L k = .const I' ls := fun L k => by
      rw [(tm_node hS₂ (.refl _) hnd).2.2]; rfl
    split
    · exact ok_pure _ hS₂ fun _ h => nomatch h
    rename_i huv
    have huv' : uv = ls.length := by simpa using huv
    refine ok_bind _ (ok_get hS₂) fun st₃ st₃' hS₃ hE₃ ha => ?_
    subst ha
    split
    rotate_left
    · exact ok_pure _ hS₃ fun _ h => nomatch h
    rename_i Xh hXh
    have E3 := E2.trans hE₃
    have hx₃ := hx.ext E3
    have hl3 := E3.lt hl
    have hl0 : st₃.s.lvl lhs = 0 :=
      (closed_of_tm_const hS₃.store (fun L k => by rw [(E3.store.tm lhs hl).trans htl]) (closedN_normLvE hcl.1.1)).2
    obtain ⟨Bs, bd, I, lv, tI, r, hBl, hBs, htlhs, hXhs, hXtm, hown, hlv, hcty, htI⟩ :=
      etaHead_spec hS₃.store hl3 hl0 (fun h => CxOK.cty_lvl hM hS₃ hx₃ h) hXh
    obtain ⟨-, ci, hci, hcu, htIci⟩ := hx₃.cty hcty
    refine ok_bind _ (ok_instLC_stI hS₃ hXhs) fun j st₄ hS₄ hE₄ hj => ?_
    split
    · exact ok_pure _ hS₄ fun _ h => nomatch h
    rename_i hjTh
    have hjTh' : Th = j := by
      have h' : j = Th := by simpa using hjTh
      exact h'.symm
    subst hjTh'
    have E4 := E3.trans hE₄
    have hps4 : ∀ a ∈ ps ++ [x], a < st₄.s.size := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact ((hE₂.trans hE₃).trans hE₄).lt (hps a ha)
      · rw [List.mem_singleton.1 ha]; exact E4.lt hxs
    refine ok_bind _ (ok_instLC_closed hS₄ (E4.lt hl) ((E4.store.tm lhs hl).trans htl) hcl.1.1)
      fun l' st₅ hS₅ hE₅ hl' => ?_
    refine ok_bind _ (ok_apps hS₅ hl'.1 fun a ha => hE₅.lt (hps4 a ha)) fun a st₆ hS₆ hE₆ ha => ?_
    refine ok_bind _ (ok_betaHead hS₆ ha.1) fun Lb st₇ hS₇ hE₇ hLb => ?_
    split
    · exact ok_pure _ hS₇ fun _ h => nomatch h
    rename_i hLbx
    have hLbx' : Lb = x := by simpa using hLbx
    have E7 := ((E4.trans hE₅).trans hE₆).trans hE₇
    refine ok_bind _ (ok_instLC_closed hS₇ (E7.lt hr) ((E7.store.tm rhs hr).trans htr) hcl.2.1)
      fun r' st₈ hS₈ hE₈ hr' => ?_
    have F48 := ((hE₅.trans hE₆).trans hE₇).trans hE₈
    refine ok_bind _ (ok_apps hS₈ hr'.1 fun a ha => F48.lt (hps4 a ha)) fun a2 st₉ hS₉ hE₉ ha2 => ?_
    refine ok_bind _ (ok_betaHead hS₉ ha2.1) fun R st₁₀ hS₁₀ hE₁₀ hR => ?_
    refine ok_pure _ hS₁₀ fun R' hR' => ?_
    cases hR'
    have G4 : st₄.Ext st₁₀ := (((((hE₅.trans hE₆).trans hE₇).trans hE₈).trans hE₉).trans hE₁₀)
    have G0 : st.Ext st₁₀ := E4.trans G4
    have G1 : st₁.Ext st₁₀ := ((hE₂.trans hE₃).trans hE₄).trans G4
    have hT1 := hE₁.lt hT
    refine ⟨hR.1, fun hrT hrx => ?_⟩
    have hrT1 : st₁.s.rng T = 0 := by rw [← G1.store.rng T hT1]; exact hrT
    have hrx8 : st₈.s.rng x = 0 := by rw [← (hE₉.trans hE₁₀).store.rng x (E7.trans hE₈ |>.lt hxs)]; exact hrx
    have hpsr : ∀ p ∈ ps, st₈.s.rng p = 0 := fun p hp => by
      rw [((hE₂.trans hE₃).trans (hE₄.trans F48)).store.rng p (hps p hp)]
      have := (hparts p (List.mem_cons_of_mem _ hp)).1; omega
    refine ⟨hR.2.2.1 (Nat.le_zero.1 (ha2.2.2.1 0 (Nat.le_of_eq hr'.2.2.1) fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact Nat.le_of_eq (hpsr p hp)
        · rw [List.mem_singleton.1 hp]; exact Nat.le_of_eq hrx8)), ?_, fun Γ1 ρ Γ' _ _ W hΓ hWT hxT => ?_⟩
    · refine Store.FvFrom.trans hR.2.2.2 fun y hy => ?_
      simp only [List.mem_singleton] at hy; subst hy
      refine Store.FvFrom.trans (Store.FvFrom.le hS₉.store hE₁₀.store ha2.1 (fun e he => ?_) ha2.2.2.2) fun y hy => ?_
      · rcases List.mem_cons.1 he with rfl | he
        · exact hE₉.lt hr'.1
        · exact hE₉.lt (F48.lt (hps4 e he))
      rcases List.mem_cons.1 hy with rfl | hy
      · exact FvFrom.of_lvl0 hS₁₀.store (by rw [(hE₉.trans hE₁₀).store.lvl _ hr'.1]; exact hr'.2.2.2) _
      rcases List.mem_append.1 hy with hy | hy
      · exact FvFrom.sub (Store.FvFrom.le hS₁.store G1.store (hps y hy) (by simpa using hT1)
          (hparts y (List.mem_cons_of_mem _ hy)).2) (by simp)
      · rw [List.mem_singleton.1 hy]; exact Store.FvFrom.self (by simp)
    have hj4 : ∀ L k, st₄.s.tm Th L k = .const I (ls.map SpecK.NatOps.lnorm) := fun L k => by
      rw [hj.2 L k, hXtm, stI_const_own hown (by rw [hlv, ← huv'])]
    have hTh2 : st₄.s.tm Th 0 0 = st₂.s.tm Th 0 0 := by rw [(hE₃.trans hE₄).store.tm Th (hE₂.lt hTh)]
    rw [hj4, hThtm] at hTh2
    injection hTh2 with hI hN
    subst hI
    obtain ⟨L, hLdef⟩ : ∃ L, L = Γ1.length := ⟨_, rfl⟩
    rw [← hLdef] at hWT hxT ⊢
    have hTtm : st₁₀.s.tm T L 0 = (ps.map fun p => st₁₀.s.tm p L 0).foldl .app (.const I ls) := by
      rw [G1.store.tm T hT1, ← hspe, ← Store.tmApps_le G1.store hps, Store.tmApps_eq',
        ← hE₂.store.tm Th hTh, hThtm]
    have G5 : st₅.Ext st₁₀ := ((((hE₆.trans hE₇).trans hE₈).trans hE₉).trans hE₁₀)
    have G8 : st₈.Ext st₁₀ := hE₉.trans hE₁₀
    have ha10 : st₆.s.tm a L 0 = ((ps ++ [x]).map fun p => st₁₀.s.tm p L 0).foldl .app (storeSide ls df.lhs) := by
      rw [ha.2.1, congrFun (congrFun hl'.2.1 _) _, ← Store.tmApps_le G5.store (fun p hp => hE₅.lt (hps4 p hp)),
        Store.tmApps_eq']
    have ha2' : st₉.s.tm a2 L 0 = ((ps ++ [x]).map fun p => st₁₀.s.tm p L 0).foldl .app (storeSide ls df.rhs) := by
      rw [ha2.2.1, congrFun (congrFun hr'.2.1 _) _, ← Store.tmApps_le G8.store (fun p hp => F48.lt (hps4 p hp)),
        Store.tmApps_eq']
    have hL0 : normLvE df.lhs = lamTel ((Bs.map fun B => st₃.s.tm B 0 0) ++
        [(varsL (Bs.map fun B => st₃.s.tm B 0 0).length).foldl .app (.const I lv)]) (st₃.s.tm bd 0 0) := by
      rw [← congrFun (congrFun ((E3.store.tm lhs hl).trans htl) 0) 0, htlhs, List.length_map, hBl]
    have htI' : normLvE ci.type = forallTel (Bs.map fun B => st₃.s.tm B 0 0) (st₃.s.tm r 0 0) := by
      rw [← htI, htIci]
    rw [hTtm, lift'_foldl_app] at hWT hxT
    simp only [VExpr.lift'] at hWT hxT
    have key := eta_store hM hΓ hdf (by rw [hdu, huv']) hN hL0 hown (by rw [hlv, hdu]) hci (by rw [hcu, hdu])
      htI' (ps := (ps.map fun p => st₁₀.s.tm p L 0).map (·.lift' ρ)) (by simp [hBl]) hWT
      (x := (st₁₀.s.tm x L 0).lift' ρ) hxT
    rw [List.map_append, List.map_singleton] at ha10 ha2'
    have ha10' : (st₆.s.tm a L 0).lift' ρ = ((ps.map fun p => st₁₀.s.tm p L 0).map (·.lift' ρ) ++
        [(st₁₀.s.tm x L 0).lift' ρ]).foldl .app (storeSide ls df.lhs) := by
      rw [ha10, lift'_foldl_app, storeSide_lhs_lift' hM hdf, List.map_append, List.map_singleton]
    have ha2'' : (st₉.s.tm a2 L 0).lift' ρ = ((ps.map fun p => st₁₀.s.tm p L 0).map (·.lift' ρ) ++
        [(st₁₀.s.tm x L 0).lift' ρ]).foldl .app (storeSide ls df.rhs) := by
      rw [ha2', lift'_foldl_app, storeSide_rhs_lift' hM hdf, List.map_append, List.map_singleton]
    rw [← ha10', ← ha2''] at key
    obtain ⟨_, hk⟩ := key
    have hb1 := IsDefEqU.betaStar hM hΓ ((hLb.2.1 L).lift' ρ) ⟨_, hk.hasType.1⟩
    have hb2 := IsDefEqU.betaStar hM hΓ ((hR.2.1 L).lift' ρ) ⟨_, hk.hasType.2⟩
    have e7 : st₇.s.tm Lb L 0 = st₁₀.s.tm x L 0 := by
      rw [hLbx', (((hE₈.trans hE₉).trans hE₁₀)).store.tm x (E7.lt hxs)]
    rw [e7] at hb1
    obtain ⟨_, h1⟩ := hb1
    exact IsDefEqU.trans hM hΓ ⟨_, h1.symm⟩ (IsDefEqU.trans hM hΓ ⟨_, hk⟩ hb2)
  · exact ok_pure _ hS₂ fun _ h => nomatch h


theorem Store.Fits.sub {s : Store} (hs : s.Inv) {Γ : List VExpr} {e x : Nat} (hf : s.Fits Γ e) (h : s.FvFrom x [e]) :
    s.Fits Γ x :=
  Fits.of_from (fun e' he' => by simp only [List.mem_singleton] at he'; subst he'; exact hf)
    (Nat.le_trans (lvl_le_of_from hs h) hf.1) h

theorem FvFrom.chain {s : Store} {x y e : Nat} (h1 : s.FvFrom x [y]) (h2 : s.FvFrom y [e]) : s.FvFrom x [e] :=
  Store.FvFrom.trans h1 fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact h2

theorem PropQ.hit {st : St} (hs : st.s.Inv) {T : Nat} {b : Bool} (hq : PropQ env U T b st) (hb : b = true)
    (hre : st.s.rng T = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 T)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hw : VExpr.WF env U Γ' ((st.s.tm T Γ1.length 0).lift' l)) :
    env.HasType U Γ' ((st.s.tm T Γ1.length 0).lift' l) (.sort .zero) := by
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl T)).length = st.s.lvl T := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq hb hre _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm T (Nat.le_refl _) hre] at h
  exact h hw

theorem typed_whnf_hit (hM : MetaK env) {st : St} (hs : st.s.Inv) {e t T : Nat} (hI : InferQ env U e t st)
    (hR : RedQ env U t T st) (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr}
    (hf : st.s.Fits Γ1 e) (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hw : VExpr.WF env U Γ' ((st.s.tm e Γ1.length 0).lift' l)) :
    st.s.rng T = 0 ∧ st.s.FvFrom T [e] ∧ st.s.Fits Γ1 T ∧
    env.HasType U Γ' ((st.s.tm e Γ1.length 0).lift' l) ((st.s.tm T Γ1.length 0).lift' l) ∧
    VExpr.WF env U Γ' ((st.s.tm T Γ1.length 0).lift' l) := by
  obtain ⟨hrt, hft, -⟩ := hI.2 hre
  obtain ⟨hrT, hfT, -⟩ := hR.2 hrt
  have hfT' : st.s.FvFrom T [e] := FvFrom.chain hfT hft
  have h1 := InferQ.hit hs hI hre hf hl hΓ hw
  have h2 := typed_of_inferWhnf hM hΓ h1 fun hwt => RedQ.hit hs hR hrt (Store.Fits.sub hs hf hft) hl hΓ hwt
  exact ⟨hrT, hfT', Store.Fits.sub hs hf hfT', h2.1, h2.2⟩

theorem toCtorWhenStructure_succ (hM : MetaK env) (ih : ChecksOK env U cx n) :
    ToCtorWhenStructureOK env U cx (n + 1) := by
  intro c sh ls args major st hS hx hm
  rw [M.toCtorWhenStructure.eq_2]
  repeat' (first | (exact ok_pure _ hS fun _ h => nomatch h) | split)
  all_goals refine ok_bind _ (ok_isSelector hS) fun b st₁ hS₁ hE₁ _ => ?_
  all_goals repeat' (first | (exact ok_pure _ hS₁ fun _ h => nomatch h) | split)
  refine ok_bind _ (ih.infer c major st₁ hS₁ (hx.ext hE₁) (hE₁.lt hm)) fun mT st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ih.whnf c mT st₂ hS₂ (hx.ext E2) hq₂.1) fun T st₃ hS₃ hE₃ hq₃ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ok_spine hS₃ hq₃.1) fun sp st₄ hS₄ hE₄ _ => ?_
  have E4 := E3.trans hE₄
  obtain ⟨h, targs⟩ := sp
  dsimp only
  refine ok_bind _ (ok_node hS₄) fun nd st₅ hS₅ hE₅ _ => ?_
  have E5 := E4.trans hE₅
  repeat' (first | (exact ok_pure _ hS₅ fun _ h => nomatch h) | split)
  have hT5 : T < st₅.s.size := (hE₄.trans hE₅).lt hq₃.1
  refine ok_weaken (ok_etaRule (c := c) hM hS₅ (hx.ext E5) hT5 (E5.lt hm))
    fun o st₇ hS₇ hE₇ hq₇ x hox => ?_
  subst hox
  obtain ⟨hxl, hq⟩ := hq₇ x rfl
  have F2 : st₂.Ext st₇ := hE₃.trans (hE₄.trans (hE₅.trans hE₇))
  have q2 := hq₂.ext hS₂ F2 (E2.lt hm)
  have q3 := hq₃.ext hS₃ (hE₄.trans (hE₅.trans hE₇)) (hE₃.lt hq₂.1)
  refine ⟨hxl, fun hrm => ?_⟩
  obtain ⟨hrt, hft, -⟩ := q2.2 hrm
  obtain ⟨hrT, hfT, -⟩ := q3.2 hrt
  obtain ⟨hrx, hfx, hq'⟩ := hq hrT hrm
  refine ⟨hrx, Store.FvFrom.trans hfx fun y hy => ?_, fun Γ0 l Γ' _ hfit W hΓ hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact FvFrom.chain hfT hft
    · exact Store.FvFrom.self (by simp)
  obtain ⟨-, -, hfT', hmT, hTw⟩ := typed_whnf_hit hM hS₇.store q2 q3 hrm hfit W hΓ hw
  exact hq' Γ0 l Γ' hfT' hfit W hΓ hTw hmT


theorem toCtorWhenK_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ToCtorWhenKOK env U cx (n + 1) := by
  intro c sh major st hS hx hm
  have bail : ∀ st' : St, StOK env U st' → major < st'.s.size →
      Ok env U (pure major : M Nat) st' (RedQ env U major) := fun st' h hm' => ok_pure _ h (RedQ.refl hm')
  rw [M.toCtorWhenK.eq_2]
  repeat' (first | exact bail _ hS hm | split)
  rename_i _ k np hrules _ cv hfind _ uk tk hctyk
  refine ok_bind _ (ih.infer c major st hS hx hm) fun mT st₁ hS₁ hE₁ hq₁ => ?_
  have hm1 := hE₁.lt hm
  refine ok_bind _ (ih.whnf c mT st₁ hS₁ (hx.ext hE₁) hq₁.1) fun T st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  have hm2 := hE₂.lt hm1
  refine ok_bind _ (ok_spine hS₂ hq₂.1) fun sp st₃ hS₃ hE₃ hsp => ?_
  have E3 := E2.trans hE₃
  have hm3 := hE₃.lt hm2
  obtain ⟨h, targs⟩ := sp
  obtain ⟨hh, htargs, hspe, hparts⟩ := hsp
  dsimp only at hh htargs hspe hparts ⊢
  refine ok_bind _ (ok_node hS₃) fun nd st₄ hS₄ hE₄ hnd => ?_
  have E4 := E3.trans hE₄
  have hm4 := hE₄.lt hm3
  split
  rotate_left
  · exact bail _ hS₄ hm4
  rename_i I lsI
  split
  · exact bail _ hS₄ hm4
  rename_i hI
  split
  · exact bail _ hS₄ hm4
  rename_i hN
  split
  · exact bail _ hS₄ hm4
  rename_i hnp
  split
  rotate_left
  · exact bail _ hS₄ hm4
  rename_i uI tI hctyI
  split
  · exact bail _ hS₄ hm4
  rename_i hlev
  refine ok_bind _ (ok_get hS₄) fun st₅ st₅' hS₅ hE₅ ha => ?_
  subst ha
  have hm5 := hE₅.lt hm4
  split
  rotate_left
  · exact bail _ hS₅ hm5
  rename_i Ak sk hpk
  split
  rotate_left
  · exact bail _ hS₅ hm5
  rename_i AI sI hpI
  split
  · exact bail _ hS₅ hm5
  rename_i hAk
  have hT5 : T < st₅.s.size := (hE₃.trans (hE₄.trans hE₅)).lt hq₂.1
  refine ok_bind _ (ih.isProp c T st₅ hS₅ (hx.ext (E4.trans hE₅)) hT5) fun b st₆ hS₆ hE₆ hq₆ => ?_
  have hm6 := hE₆.lt hm5
  split
  rotate_left
  · exact bail _ hS₆ hm6
  rename_i hb
  have E5 := E4.trans hE₅
  have E6 := E5.trans hE₆
  refine ok_bind _ (ok_intern hS₆ (x := .const k lsI) trivial) fun j st₇ hS₇ hE₇ hj => ?_
  have E7 := E6.trans hE₇
  have F37 : st₃.Ext st₇ := hE₄.trans (hE₅.trans (hE₆.trans hE₇))
  have hts7 : ∀ a ∈ List.take np targs, a < st₇.s.size := fun a ha => F37.lt (htargs a (List.mem_of_mem_take ha))
  refine ok_bind _ (ok_apps hS₇ hj.1 hts7) fun ca st₈ hS₈ hE₈ hca => ?_
  have E8 := E7.trans hE₈
  refine ok_bind _ (ih.infer c ca st₈ hS₈ (hx.ext E8) hca.1) fun ity st₉ hS₉ hE₉ hq₉ => ?_
  have E9 := E8.trans hE₉
  have F39 : st₃.Ext st₉ := hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₈.trans hE₉))))
  have hT9 : T < st₉.s.size := (hE₃.trans F39).lt hq₂.1
  refine ok_bind _ (ih.defeq c T ity st₉ hS₉ (hx.ext E9) hT9 hq₉.1) fun r st₁₀ hS₁₀ hE₁₀ hq₁₀ => ?_
  split
  rotate_left
  · exact bail _ hS₁₀ ((E9.trans hE₁₀).lt hm)
  rename_i hr
  have hr' : r = true := by simpa using hr
  subst hr'
  have G0 : st.Ext st₁₀ := E9.trans hE₁₀
  have G2 : st₂.Ext st₁₀ := hE₃.trans (F39.trans hE₁₀)
  have G3 : st₃.Ext st₁₀ := F39.trans hE₁₀
  have hj0 := closed_of_tm_const hS₇.store (fun L k' => by rw [hj.2]; rfl)
    (e := .const k (lsI.map SpecK.NatOps.lnorm)) trivial
  have q1 := hq₁.ext hS₁ (hE₂.trans G2) hm1
  have q2 := hq₂.ext hS₂ G2 (hE₂.lt hq₁.1)
  have q9 := hq₉.ext hS₉ hE₁₀ (hE₉.lt hca.1)
  refine ok_pure _ hS₁₀ ⟨(hE₉.trans hE₁₀).lt hca.1, fun hrm => ?_⟩
  obtain ⟨hrt, hft, -⟩ := q1.2 hrm
  obtain ⟨hrT, hfT, -⟩ := q2.2 hrt
  have hfTm : st₁₀.s.FvFrom T [major] := FvFrom.chain hfT hft
  have hparts10 := Parts.le hS₃.store G3.store (hE₃.lt hq₂.1) (fun x hx' => by
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact hh
    · exact htargs x hx') hparts
  have hrca : st₁₀.s.rng ca = 0 := by
    rw [(hE₉.trans hE₁₀).store.rng ca hca.1]
    refine Nat.le_zero.1 (hca.2.2.1 0 (Nat.le_of_eq hj0.1) fun a ha => ?_)
    have h1 := (hparts10 a (List.mem_cons_of_mem _ (List.mem_of_mem_take ha))).1
    rw [(hE₈.trans (hE₉.trans hE₁₀)).store.rng a (hts7 a ha)] at h1
    omega
  have hfca : st₁₀.s.FvFrom ca [major] := by
    refine Store.FvFrom.trans (Store.FvFrom.le hS₈.store (hE₉.trans hE₁₀).store hca.1 (fun e he => ?_) hca.2.2.2)
      fun y hy => ?_
    · rcases List.mem_cons.1 he with rfl | he
      · exact hE₈.lt hj.1
      · exact hE₈.lt (hts7 e he)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact FvFrom.of_lvl0 hS₁₀.store (by rw [(hE₈.trans (hE₉.trans hE₁₀)).store.lvl _ hj.1]; exact hj0.2) _
    · exact FvFrom.chain (hparts10 y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy))).2 hfTm
  refine ⟨hrca, hfca, fun Γ0 l Γ' _ hfit W hΓ hw => ?_⟩
  obtain ⟨-, -, hfitT, hmajT, hTw⟩ := typed_whnf_hit hM hS₁₀.store q1 q2 hrm hfit W hΓ hw
  obtain ⟨hrity, hfity, -⟩ := q9.2 hrca
  have hth3 : ∀ L, st₃.s.tm h L 0 = .const I lsI := fun L => by
    have := congrFun (congrFun (tm_node hS₄ (.refl _) hnd).2.2 L) 0
    rw [hE₄.store.tm h hh] at this; exact this
  have hT10 : st₁₀.s.tm T Γ0.length 0 =
      (targs.map fun a => st₃.s.tm a Γ0.length 0).foldl .app (.const I lsI) := by
    rw [G2.store.tm T hq₂.1, ← hE₃.store.tm T hq₂.1, ← hspe, Store.tmApps_eq', hth3]
  have hTwA := hTw
  rw [hT10, lift'_foldl_const] at hTwA
  obtain ⟨ci', hci', hls, -⟩ := (VExpr.WF.apps_inv hM hΓ hTwA).1.const_inv hM.ordered hΓ
  obtain ⟨htIlt, ciI, hciI, hcuI, htI'⟩ := hx.cty hctyI
  obtain ⟨htklt, cik, hcik, hcuk, htk'⟩ := hx.cty hctyk
  have hciI' : ciI = ci' := Option.some.inj (hciI.symm.trans hci')
  subst hciI'
  have hu : uk = lsI.length ∧ uI = uk := by simpa [bne_iff_ne] using hlev
  have hAk' : Ak = AI := by simpa using hAk
  have hN' : lsI.map SpecK.NatOps.lnorm = lsI := by simpa using hN
  have hx5 := hx.ext E5
  obtain ⟨hAl, -, -, -, hktm⟩ :=
    peelPi_spec hS₅.store (E5.lt htklt) (CxOK.cty_lvl hM hS₅ hx5 hctyk).2 hpk
  obtain ⟨-, -, -, -, hItm⟩ :=
    peelPi_spec hS₅.store (E5.lt htIlt) (CxOK.cty_lvl hM hS₅ hx5 hctyI).2 hpI
  rw [← hAk'] at hItm
  have hTk : normLvE cik.type = forallTel (Ak.map fun B => st₅.s.tm B 0 0) (st₅.s.tm sk 0 0) := by
    rw [← hktm, E5.store.tm tk htklt, htk']
  have hTI : normLvE ciI.type = forallTel (Ak.map fun B => st₅.s.tm B 0 0) (st₅.s.tm sI 0 0) := by
    rw [← hItm, E5.store.tm tI htIlt, htI']
  have hpl : (((targs.take np).map fun a => st₃.s.tm a Γ0.length 0).map (·.lift' l)).length =
      (Ak.map fun B => st₅.s.tm B 0 0).length := by
    simp only [List.length_map, List.length_take, hAl]; omega
  have hpre : VExpr.WF env U Γ' ((((targs.take np).map fun a => st₃.s.tm a Γ0.length 0).map (·.lift' l)).foldl
      .app (.const I lsI)) := by
    have e : targs = targs.take np ++ targs.drop np := (List.take_append_drop _ _).symm
    rw [e, List.map_append, List.map_append, List.foldl_append] at hTwA
    exact (VExpr.WF.apps_inv hM hΓ hTwA).1
  have hwfk := ctorApp_wf hM hΓ hciI hcik hls (by omega) (by omega) hTI hTk hpl hpre
  have hca10 : st₁₀.s.tm ca Γ0.length 0 =
      ((targs.take np).map fun a => st₃.s.tm a Γ0.length 0).foldl .app (.const k lsI) := by
    rw [(hE₉.trans hE₁₀).store.tm ca hca.1, hca.2.1, Store.tmApps_eq', hj.2]
    show List.foldl _ (VExpr.const k (lsI.map SpecK.NatOps.lnorm)) _ = _
    rw [hN']
    congr 1
    exact List.map_congr_left fun x hx => by rw [F37.store.tm x (htargs x (List.mem_of_mem_take hx))]
  have hfca' := Store.Fits.sub hS₁₀.store hfit hfca
  have h3 := InferQ.hit hS₁₀.store q9 hrca hfca' W hΓ (by rw [hca10, lift'_foldl_const]; exact hwfk)
  rw [hca10, lift'_foldl_const] at h3
  have h4 := EqQ.hit hS₁₀.store hq₁₀ hrT hrity hfitT (Store.Fits.sub hS₁₀.store hfit (FvFrom.chain hfity hfca)) W hΓ
    hTw (wf_of_hasType hM hΓ h3)
  have hctorT : env.HasType U Γ' ((((targs.take np).map fun a => st₃.s.tm a Γ0.length 0).map (·.lift' l)).foldl
      .app (.const k lsI)) ((st₁₀.s.tm T Γ0.length 0).lift' l) :=
    hasType_of_red hM hΓ h3 fun _ => let ⟨_, hh⟩ := h4; ⟨_, hh.symm⟩
  have G6 : st₆.Ext st₁₀ := hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))
  have hT6 : st₆.s.tm T = st₁₀.s.tm T := (G6.store.tm T (hE₆.lt hT5)).symm
  have hprop := PropQ.hit hS₆.store hq₆ (by simpa using hb) (by rw [← G6.store.rng T (hE₆.lt hT5)]; exact hrT)
    ((Fits.le_iff hS₆.store G6.store (hE₆.lt hT5)).1 hfitT) W hΓ (by rw [hT6]; exact hTw)
  rw [hT6] at hprop
  rw [hca10, lift'_foldl_const]
  exact ⟨_, .proofIrrel hprop hmajT hctorT⟩


theorem projEq_succ (hM : MetaK env) (ih : ChecksOK env U cx n) :
    ProjEqOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.projEq.eq_2]
  refine ok_bind _ (ok_spine hS ht) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm, hpt⟩ := hsp
  dsimp only at hh has htm hpt
  refine ok_bind _ (ok_spine hS₁ (hE₁.lt hs)) fun sp st₂ hS₂ hE₂ hsp => ?_
  obtain ⟨h', bs⟩ := sp
  obtain ⟨hh', hbs, hsm, hps⟩ := hsp
  dsimp only at hh' hbs hsm hps
  refine ok_bind _ (ok_node hS₂) fun nd st₃ hS₃ hE₃ hnd => ?_
  split
  rotate_left
  · exact ok_pure _ hS₃ fun h => absurd h (by decide)
  refine ok_bind _ (ok_node hS₃) fun nd' st₄ hS₄ hE₄ hnd' => ?_
  split
  rotate_left
  · exact ok_pure _ hS₄ fun h => absurd h (by decide)
  split
  · exact ok_pure _ hS₄ fun h => absurd h (by decide)
  rename_i _ rec ls _ rec' ls' hcond
  have hfalse : ∀ {st' : St}, StOK env U st' →
      Ok env U (pure false : M Bool) st' (EqQ env U t s) := fun hS' => ok_pure _ hS' fun h => absurd h (by decide)
  rcases hr : cx.recs rec with _ | sh
  · simp only [hr]; exact hfalse hS₄
  simp only [hr]
  rcases hp : cx.projs rec with _ | ⟨uv, fns⟩
  · simp only [hp]; exact hfalse hS₄
  simp only [hp]
  split
  · exact hfalse hS₄
  rename_i hcond2
  rcases hru : sh.rules with _ | ⟨⟨_, _, nf⟩, _ | ⟨_, _⟩⟩
  · simp only [hru]; exact hfalse hS₄
  rotate_left
  · simp only [hru]; exact hfalse hS₄
  simp only [hru]
  rcases hsel : as[sh.nPre - 1]? with _ | sel
  · simp only [hsel]; exact hfalse hS₄
  simp only [hsel]
  refine ok_bind _ (ok_selIdx hS₄) fun jo st₅ hS₅ hE₅ _ => ?_
  rcases jo with _ | j
  · exact hfalse hS₅
  dsimp only
  rcases hfj : fns[j]? with _ | _ | f
  · simp only [hfj]; exact hfalse hS₅
  · simp only [hfj]; exact hfalse hS₅
  simp only [hfj]
  rcases hxa : as[sh.nPre]? with _ | x
  · simp only [hxa]; exact hfalse hS₅
  simp only [hxa]
  rcases hxb : bs[sh.nPre]? with _ | x'
  · simp only [hxb]; exact hfalse hS₅
  simp only [hxb]
  have E4 : st.Ext st₄ := ((hE₁.trans hE₂).trans hE₃).trans hE₄
  have E5 : st.Ext st₅ := E4.trans hE₅
  have hmem : some f ∈ fns.toList := by simpa using Array.mem_of_getElem? hfj
  obtain ⟨hfsz, fe, Cs, hfe, ⟨T, hT⟩, hCs, hD⟩ := (hx.ext E5).projs hp f hmem
  have hxas : x ∈ as := List.mem_of_getElem? hxa
  have hxbs : x' ∈ bs := List.mem_of_getElem? hxb
  refine ok_bind _ (ok_instLC_stI hS₅ hfsz) fun fl st₆ hS₆ hE₆ hfl => ?_
  have hargs1 : ∀ a ∈ as.take (sh.nPre - 2) ++ [x], a < st₆.s.size := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans hE₆)))).lt (has a (List.mem_of_mem_take ha))
    · rw [List.mem_singleton.1 ha]
      exact (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans hE₆)))).lt (has x hxas)
  refine ok_bind _ (ok_betaExact hS₆ hfl.1 hargs1) fun t1o st₇ hS₇ hE₇ hbe1 => ?_
  rcases t1o with _ | t1
  · exact hfalse hS₇
  dsimp only
  split
  rotate_left
  · exact hfalse hS₇
  rename_i ht1
  have hfsz7 : f < st₇.s.size := (hE₆.trans hE₇).lt hfsz
  refine ok_bind _ (ok_instLC_stI hS₇ hfsz7) fun fl' st₇' hS₇' hE₇' hfl' => ?_
  have hargs2 : ∀ a ∈ bs.take (sh.nPre - 2) ++ [x'], a < st₇'.s.size := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₇'))))).lt (hbs a (List.mem_of_mem_take ha))
    · rw [List.mem_singleton.1 ha]
      exact (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₇'))))).lt (hbs x' hxbs)
  refine ok_bind _ (ok_betaExact hS₇' hfl'.1 hargs2) fun s1o st₈ hS₈ hE₈ hbe2 => ?_
  rcases s1o with _ | s1
  · exact hfalse hS₈
  dsimp only
  split
  rotate_left
  · exact hfalse hS₈
  rename_i hs1
  have E8 : st.Ext st₈ := E5.trans (hE₆.trans (hE₇.trans (hE₇'.trans hE₈)))
  have hxlt : x < st₈.s.size :=
    (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans hE₈))))))).lt (has x hxas)
  have hx'lt : x' < st₈.s.size :=
    (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans hE₈)))))).lt (hbs x' hxbs)
  refine ok_weaken (ih.defeq c x x' st₈ hS₈ (hx.ext E8) hxlt hx'lt) fun b st₉ hS₉ hE₉ hq => ?_
  have F1 : st₁.Ext st₉ :=
    hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans (hE₈.trans hE₉)))))))
  have F2 : st₂.Ext st₉ := hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans (hE₈.trans hE₉))))))
  have F6 : st₆.Ext st₉ := hE₇.trans (hE₇'.trans (hE₈.trans hE₉))
  have F7 : st₇'.Ext st₉ := hE₈.trans hE₉
  have htlt : t < st₁.s.size := hE₁.lt ht
  have hslt : s < st₂.s.size := (hE₁.trans hE₂).lt hs
  have hpt9 : Parts st₉.s t (h :: as) := Parts.le hS₁.store F1.store htlt
    (fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ hh) (has a)) hpt
  have hps9 : Parts st₉.s s (h' :: bs) := Parts.le hS₂.store F2.store hslt
    (fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ hh') (hbs a)) hps
  intro hb hrt hrs Γ0 l Γ' _ hft hfs hl hΓ hwt hws
  have hx9 := hpt9 x (List.mem_cons_of_mem _ hxas)
  have hx'9 := hps9 x' (List.mem_cons_of_mem _ hxbs)
  have hqx : VExpr.WF env U Γ' ((st₉.s.tm x Γ0.length 0).lift' l) →
      VExpr.WF env U Γ' ((st₉.s.tm x' Γ0.length 0).lift' l) →
      env.IsDefEqU U Γ' ((st₉.s.tm x Γ0.length 0).lift' l) ((st₉.s.tm x' Γ0.length 0).lift' l) :=
    EqQ.hit hS₉.store (hb ▸ hq) (by have := hx9.1; omega) (by have := hx'9.1; omega)
      (Store.Fits.sub hS₉.store hft hx9.2) (Store.Fits.sub hS₉.store hfs hx'9.2) hl hΓ
  obtain ⟨-, hbL1, -, -⟩ := hbe1 t1 rfl
  obtain ⟨-, hbL2, -, -⟩ := hbe2 s1 rfl
  obtain ⟨Ds, b₁, hDsl, hflD, hnl, hbt1⟩ := hbL1 Γ0.length
  obtain ⟨Ds₂, b₂, hDsl₂, hflD₂, hnl₂, hbt2⟩ := hbL2 Γ0.length
  rw [beq_iff_eq.1 ht1] at hbt1
  rw [beq_iff_eq.1 hs1] at hbt2
  have hnode : ∀ L k, st₃.s.tm h L k = .const rec ls := fun L k => by
    rw [congrFun (congrFun (tm_node hS₃ (.refl _) hnd).2.2 L) k]; rfl
  have hnode' : ∀ L k, st₄.s.tm h' L k = .const rec' ls' := fun L k => by
    rw [congrFun (congrFun (tm_node hS₄ (.refl _) hnd').2.2 L) k]; rfl
  have htm9 : st₉.s.tm t Γ0.length 0 = (as.map fun a => st₉.s.tm a Γ0.length 0).foldl .app (.const rec ls) := by
    rw [F1.store.tm t htlt, ← htm, ← Store.tmApps_le F1.store has, Store.tmApps_eq',
      ← (hE₂.trans hE₃).store.tm h hh, hnode]
  have hsm9 : st₉.s.tm s Γ0.length 0 = (bs.map fun a => st₉.s.tm a Γ0.length 0).foldl .app (.const rec' ls') := by
    rw [F2.store.tm s hslt, ← hsm, ← Store.tmApps_le F2.store hbs, Store.tmApps_eq',
      ← (hE₃.trans hE₄).store.tm h' hh', hnode']
  have hlsAll : ∀ l ∈ ls, l.WF U := by
    have := levelsWF_of_lift' (levelsWF_of_wf hΓ hwt)
    rw [htm9] at this
    exact LevelsWF.apps_head _ _ this
  have hlsAll' : ∀ l ∈ ls', l.WF U := by
    have := levelsWF_of_lift' (levelsWF_of_wf hΓ hws)
    rw [hsm9] at this
    exact LevelsWF.apps_head _ _ this
  have hargsW : ∀ a ∈ (bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0, LevelsWF U a := by
    have hall := LevelsWF.apps_args (bs.map fun a => st₉.s.tm a Γ0.length 0) (.const rec' ls')
      (by rw [← hsm9]; exact levelsWF_of_lift' (levelsWF_of_wf hΓ hws))
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    refine hall _ (List.mem_map.2 ⟨y, ?_, rfl⟩)
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_of_mem_take hy
    · rw [List.mem_singleton.1 hy]; exact hxbs
  have hleq : List.Forall₂ (· ≈ ·) ls ls' :=
    levelsEq_forall₂ (Classical.byContradiction fun hh => hcond (by simp [hh]))
  have hlen' : ls'.length = ls.length := (List.Forall₂.length_eq hleq).symm
  have huv : ¬ uv > ls.length := fun h' => hcond2 (by simp [h'])
  have hn : (ls.drop (ls.length - uv)).length = uv := by simp; omega
  have hnS : (ls'.drop (ls'.length - uv)).length = uv := by simp; omega
  have hls' : ∀ l ∈ ls.drop (ls.length - uv), l.WF U := fun l hl => hlsAll l (List.mem_of_mem_drop hl)
  have hlsS : ∀ l ∈ ls'.drop (ls'.length - uv), l.WF U := fun l hl => hlsAll' l (List.mem_of_mem_drop hl)
  have hdrop : List.Forall₂ (· ≈ ·) (ls'.drop (ls'.length - uv)) (ls.drop (ls.length - uv)) := by
    rw [hlen']; exact forall₂_drop _ (forall₂_equiv_symm hleq)
  have hT' : env.HasType uv [] (normLvE fe) T := by rw [hfe] at hT; exact hT
  have hflS : st₆.s.tm fl Γ0.length 0 = storeSide (ls.drop (ls.length - uv)) fe := by
    rw [hfl.2, hfe]; rfl
  have hflS' : st₇'.s.tm fl' Γ0.length 0 = storeSide (ls'.drop (ls'.length - uv)) fe := by
    rw [hfl'.2, (hE₆.trans hE₇).store.tm f hfsz, hfe]; rfl
  rw [hflS] at hflD
  rw [hflS'] at hflD₂
  have hsplit : ∀ L, storeSide L fe = lamTel ((lamSplit fe).1.map (storeSide L)) (storeSide L (lamSplit fe).2) := by
    intro L; rw [← storeSide_lamTel, lamTel_lamSplit]
  obtain ⟨-, hb1⟩ := lamTel_eq_nonlam ((hsplit _).symm.trans hflD) (storeSide_nonlam _ (lamSplit_nonlam fe)) hnl
  obtain ⟨-, hb2⟩ := lamTel_eq_nonlam ((hsplit _).symm.trans hflD₂) (storeSide_nonlam _ (lamSplit_nonlam fe)) hnl₂
  have hwS : LevelsWF U (storeSide (ls'.drop (ls'.length - uv)) fe) := by
    rw [storeSide_eq_stI]
    obtain ⟨T', h⟩ := stI_hasType hM.ordered hlsS hnS hT'
    exact levelsWF_of_wf (Γ := []) trivial ⟨T', h⟩
  have hEqT := eqUpTo_storeSide hlsS hls' hdrop hwS
  rw [hsplit (ls'.drop _), hsplit (ls.drop _)] at hEqT
  have hEqB : VEnv.EqUpToLevels U b₂ b₁ := by
    rw [← hb1, ← hb2]; exact eqUpTo_lamTel_body (by simp) hEqT
  have hasl : as.length = sh.nPre + 1 := by
    refine Classical.byContradiction fun hh => hcond2 (by simp [hh])
  have hbsl : bs.length = as.length := by
    refine Classical.byContradiction fun hh => hcond (by simp [Ne.symm hh])
  have hT9 : st₉.s.tm t Γ0.length 0 =
      instSeq b₁ ((as.take (sh.nPre - 2) ++ [x]).map fun a => st₉.s.tm a Γ0.length 0) 0 := by
    rw [(hE₇'.trans F7).store.tm t ((hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))).lt htlt), hbt1,
      List.map_congr_left (g := fun a => st₉.s.tm a Γ0.length 0) fun a ha => by rw [F6.store.tm a (hargs1 a ha)]]
  have hS9 : st₉.s.tm s Γ0.length 0 =
      instSeq b₂ ((bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0) 0 := by
    rw [hE₉.store.tm s ((hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans hE₈)))))).lt hslt), hbt2,
      List.map_congr_left (g := fun a => st₉.s.tm a Γ0.length 0) fun a ha => by rw [F7.store.tm a (hargs2 a ha)]]
  have hclS : ∀ {L : List VLevel} {Es : List VExpr} {bb : VExpr}, (∀ l ∈ L, l.WF U) →
      L.length = uv → storeSide L fe = lamTel Es bb → bb.ClosedN Es.length := by
    intro L Es bb hL hLn he
    have : (storeSide L fe).ClosedN := by
      rw [storeSide_eq_stI]
      obtain ⟨T', h⟩ := stI_hasType hM.ordered hL hLn hT'
      exact h.closedN hM.ordered trivial
    rw [he] at this
    simpa using closedN_lamTel_body Es this
  have hcl1 : b₁.ClosedN ((as.take (sh.nPre - 2) ++ [x]).map fun a => st₉.s.tm a Γ0.length 0).length := by
    have := hclS hls' hn hflD
    simpa [hDsl, hasl] using this
  have hcl2 : b₂.ClosedN ((bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0).length := by
    have := hclS hlsS hnS hflD₂
    simpa [hDsl₂, hasl, hbsl] using this
  have hargsW' : ∀ a ∈ ((bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0).map (·.lift' l),
      LevelsWF U a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact levelsWF_lift' (hargsW y hy)
  have hEqS := eqUpTo_instSeq (((bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0).map
    (·.lift' l)) (k := 0) hEqB hargsW'
  rw [hT9, lift'_instSeq_closed hcl1] at hwt
  rw [hS9, lift'_instSeq_closed hcl2] at hws
  rw [hT9, hS9, lift'_instSeq_closed hcl1, lift'_instSeq_closed hcl2]
  obtain ⟨A, hA⟩ := hws
  have hA' := VEnv.IsDefEq.eqUpToLevels hM.ordered hΓ hA hEqS
  have hws'' : VExpr.WF env U Γ'
      (instSeq b₁ (((bs.take (sh.nPre - 2) ++ [x']).map fun a => st₉.s.tm a Γ0.length 0).map (·.lift' l)) 0) :=
    ⟨A, hA'.symm.trans hA'⟩
  simp only [List.map_append, List.map_singleton, List.map_map] at hwt hws'' hA' ⊢
  have core := projEq_core hM (ih.inj hp) hΓ hls' hn hT' hCs hD hflD hnl
    (ps := (as.take (sh.nPre - 2)).map ((·.lift' l) ∘ fun a => st₉.s.tm a Γ0.length 0))
    (ps' := (bs.take (sh.nPre - 2)).map ((·.lift' l) ∘ fun a => st₉.s.tm a Γ0.length 0))
    (by simp [hDsl, hasl]) (by simp [hDsl, hasl, hbsl]) hwt hws'' hqx
  exact IsDefEqU.trans hM hΓ core ⟨A, hA'.symm⟩


theorem stI_closedN (ls : List VLevel) {y : VExpr} (h : y.ClosedN) : (stI ls y).ClosedN := by
  unfold stI
  split
  · exact h
  · exact closedN_normLvE h.instL

theorem pi_rng {s : Store} (hs : s.Inv) {i A B : Nat} (h : s.nodes[i]? = some (.pi A B)) :
    s.rng A ≤ s.rng i ∧ s.rng B ≤ s.rng i + 1 := by
  have := hs.r_eq i _ h
  simp only [Node.range] at this
  simp only [Store.rng] at this ⊢
  omega

theorem fv_mv {st st' : St} (hS : StOK env U st) (h : st.Ext st') {x e : Nat} (hx : x < st.s.size)
    (he : e < st.s.size) (hf : st.s.FvFrom x [e]) : st'.s.FvFrom x [e] :=
  FvFrom.le hS.store h.store hx (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact he) hf

theorem checkProj_succ {env : VEnv} {U : Nat} {cx : Cx} {n : Nat} (hM : MetaK env) (ih : ChecksOK env U cx n) :
    CheckProjOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.checkProj.eq_2]
  have hnone : ∀ {st' : St}, StOK env U st' →
      Ok env U (pure none : M (Option Nat)) st' (fun o st'' => ∀ T, o = some T → CheckQ env U e T st'') :=
    fun hS' => ok_pure _ hS' fun T h => nomatch h
  refine ok_bind _ (ok_node hS) fun nd st₁ hS₁ hE₁ hnd => ?_
  split
  rotate_left
  · exact hnone hS₁
  rename_i f _
  refine ok_bind _ (ok_get hS₁) fun g st₃ hS₃ hE₃ hg => ?_
  subst hg
  split
  · exact hnone hS₃
  have E3 := hE₁.trans hE₃
  refine ok_bind _ (ok_spine hS₃ (E3.lt he)) fun sp st₄ hS₄ hE₄ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm, hpt⟩ := hsp
  dsimp only at hh has htm hpt
  refine ok_bind _ (ok_node hS₄) fun nd' st₅ hS₅ hE₅ hnd' => ?_
  split
  rotate_left
  · exact hnone hS₅
  rename_i rec ls
  rcases hr : cx.recs rec with _ | sh
  · simp only [hr]; exact hnone hS₅
  simp only [hr]
  rcases hp : cx.projs rec with _ | ⟨uv, fns⟩
  · simp only [hp]; exact hnone hS₅
  simp only [hp]
  split
  · exact hnone hS₅
  rename_i hcond
  rcases hru : sh.rules with _ | ⟨⟨_, _, nf⟩, _ | ⟨_, _⟩⟩
  · simp only [hru]; exact hnone hS₅
  rotate_left
  · simp only [hru]; exact hnone hS₅
  simp only [hru]
  rcases hsel : as[sh.nPre - 1]? with _ | sel
  · simp only [hsel]; exact hnone hS₅
  simp only [hsel]
  refine ok_bind _ (ok_selIdx hS₅) fun jo st₆ hS₆ hE₆ _ => ?_
  rcases jo with _ | j
  · exact hnone hS₆
  dsimp only
  rcases hfj : fns[j]? with _ | _ | fn
  · simp only [hfj]; exact hnone hS₆
  · simp only [hfj]; exact hnone hS₆
  simp only [hfj]
  rcases hxa : as[sh.nPre]? with _ | x
  · simp only [hxa]; exact hnone hS₆
  simp only [hxa]
  have E6 : st.Ext st₆ := E3.trans (hE₄.trans (hE₅.trans hE₆))
  have hmem : some fn ∈ fns.toList := by simpa using Array.mem_of_getElem? hfj
  obtain ⟨hfsz, fe, Cs, hfe, ⟨T0, hT0⟩, -, -⟩ := (hx.ext E6).projs hp fn hmem
  have hT' : env.HasType uv [] (normLvE fe) T0 := by rw [hfe] at hT0; exact hT0
  have hxas : x ∈ as := List.mem_of_getElem? hxa
  refine ok_bind _ (ok_instLC_stI hS₆ hfsz) fun fl st₇ hS₇ hE₇ hfl => ?_
  generalize hFl : storeSide (ls.drop (ls.length - uv)) fe = Fl
  have hflc : ∀ L k, st₇.s.tm fl L k = Fl := fun L k => by rw [hfl.2, hfe, ← hFl]; rfl
  have hflcl : Fl.ClosedN := hFl ▸ stI_closedN _ (hT'.closedN hM.ordered trivial)
  have hfl0 := closed_of_tm_const hS₇.store hflc hflcl
  have F47 : st₄.Ext st₇ := hE₅.trans (hE₆.trans hE₇)
  generalize hargsDef : as.take (sh.nPre - 2) ++ [x] = args
  have hargsAs : ∀ a ∈ args, a ∈ as := by
    intro a ha
    rw [← hargsDef] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_of_mem_take ha
    · rw [List.mem_singleton.1 ha]; exact hxas
  have hargs : ∀ a ∈ args, a < st₇.s.size := fun a ha => F47.lt (has a (hargsAs a ha))
  refine ok_bind _ (ok_betaExact hS₇ hfl.1 hargs) fun t1o st₈ hS₈ hE₈ hbe => ?_
  rcases t1o with _ | t1
  · exact hnone hS₈
  dsimp only
  split
  rotate_left
  · exact hnone hS₈
  rename_i ht1
  obtain ⟨ht1lt, hbL, -, -⟩ := hbe t1 rfl
  have ht1e : t1 = e := beq_iff_eq.1 ht1
  subst ht1e
  have E8 : st.Ext st₈ := E6.trans (hE₇.trans hE₈)
  refine ok_bind _ (ih.infer 0 fl st₈ hS₈ (hx.ext E8) (hE₈.lt hfl.1)) fun ty0 st₉ hS₉ hE₉ hty0 => ?_
  have E9 : st.Ext st₉ := E8.trans hE₉
  have F79 : st₇.Ext st₉ := hE₈.trans hE₉
  have hnode : ∀ L k, st₅.s.tm h L k = .const rec ls := fun L k => by
    rw [congrFun (congrFun (tm_node hS₅ (.refl _) hnd').2.2 L) k]; rfl
  have he4 : t1 < st₄.s.size := (E3.trans hE₄).lt he
  have hetm : ∀ stA : St, st₄.Ext stA → ∀ L,
      stA.s.tm t1 L 0 = (as.map fun a => stA.s.tm a L 0).foldl .app (.const rec ls) := by
    intro stA hA L
    rw [hA.store.tm t1 he4, ← htm, ← Store.tmApps_le hA.store has, Store.tmApps_eq', ← hE₅.store.tm h hh, hnode]
  have hlsOf : ∀ stA : St, st₄.Ext stA → ∀ L, LevelsWF U (stA.s.tm t1 L 0) → ∀ l ∈ ls, l.WF U := by
    intro stA hA L hl
    rw [hetm stA hA L] at hl
    exact LevelsWF.apps_head _ _ hl
  have hargLv : ∀ stA : St, st₄.Ext stA → ∀ L, LevelsWF U (stA.s.tm t1 L 0) →
      ∀ a ∈ args, LevelsWF U (stA.s.tm a L 0) := by
    intro stA hA L hl a ha
    rw [hetm stA hA L] at hl
    exact LevelsWF.apps_args _ _ hl _ (List.mem_map.2 ⟨a, hargsAs a ha, rfl⟩)
  have hargP : ∀ stA : St, st₄.Ext stA → ∀ a ∈ args, stA.s.rng a ≤ stA.s.rng t1 ∧ stA.s.FvFrom a [t1] :=
    fun stA hA a ha => Parts.le hS₄.store hA.store he4
      (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hh) (has y)) hpt a
      (List.mem_cons_of_mem _ (hargsAs a ha))
  have hrng : ∀ stA : St, st.Ext stA → stA.s.rng t1 = st.s.rng t1 := fun stA hA => hA.store.rng t1 he
  have hn : (ls.drop (ls.length - uv)).length = uv := by
    have : ¬ uv > ls.length := fun h' => hcond (by simp [h'])
    simp; omega
  have hwfl : ∀ Γ, OnCtx Γ (env.IsType U) → (∀ l ∈ ls, l.WF U) → VExpr.WF env U Γ Fl := by
    intro Γ hΓ hlsAll
    have hls' : ∀ l ∈ ls.drop (ls.length - uv), l.WF U := fun l hl => hlsAll l (List.mem_of_mem_drop hl)
    rw [← hFl, storeSide_eq_stI]
    obtain ⟨T', h'⟩ := stI_hasType hM.ordered hls' hn hT'
    exact ⟨T', h'.weak0 hM.ordered⟩
  have hfl9 : ∀ L k, st₉.s.tm fl L k = Fl := fun L k => by rw [F79.store.tm fl hfl.1, hflc]
  let P : List Nat → Option Nat → St → Prop := fun rem r stA => ∃ k, rem = args.drop k ∧ st₉.Ext stA ∧
    ∀ T, r = some T → T < stA.s.size ∧ (st.s.rng t1 = 0 → stA.s.rng T = 0 ∧ stA.s.FvFrom T [t1] ∧
      ∀ Γ1 l Γ', stA.s.Fits Γ1 t1 → Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
        LevelsWF U (stA.s.tm t1 Γ1.length 0) →
        env.HasType U Γ' ((stA.s.tmApps Fl (args.take k) Γ1.length 0).lift' l) ((stA.s.tm T Γ1.length 0).lift' l))
  have hinit : P args (some ty0) st₉ := ⟨0, rfl, .refl _, fun T hT => by
    cases hT
    refine ⟨hty0.1, fun _ => ?_⟩
    have hrf : st₉.s.rng fl = 0 := by rw [F79.store.rng fl hfl.1]; exact hfl0.1
    have hlf : st₉.s.lvl fl = 0 := by rw [F79.store.lvl fl hfl.1]; exact hfl0.2
    obtain ⟨hr0, hf0, -⟩ := hty0.2 hrf
    have hl0 : st₉.s.lvl ty0 = 0 := Nat.le_zero.1 (hlf ▸ Store.lvl_le_of_from hS₉.store hf0)
    refine ⟨hr0, FvFrom.of_lvl0 hS₉.store hl0 _, fun Γ1 l Γ' _ W hΓ hlv => ?_⟩
    have hff : st₉.s.Fits Γ1 fl :=
      Fits.of_from (srcs := []) (by simp) (by rw [hlf]; exact Nat.zero_le _) (FvFrom.of_lvl0 hS₉.store hlf _)
    have := InferQ.hit hS₉.store hty0 hrf hff W hΓ
      (by rw [hfl9, lift'_closed hflcl]; exact hwfl _ hΓ (hlsOf st₉ (F47.trans F79) _ hlv))
    rw [hfl9, lift'_closed hflcl] at this
    simpa only [List.take_zero, Store.tmApps_eq', List.map_nil, List.foldl_nil, lift'_closed hflcl] using this⟩
  refine ok_bind _ (ok_forIn P ?step args (some ty0) st₉ hS₉ hinit) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
  · intro a rem r stA hSA hPA
    obtain ⟨k, hk, hEA, hPr⟩ := hPA
    obtain ⟨hrem, htake⟩ := drop_cons_take hk.symm
    have ha : a ∈ args := List.mem_of_mem_drop (by rw [← hk]; simp)
    have GA : st₄.Ext stA := (F47.trans F79).trans hEA
    have haA : a < stA.s.size := (F79.trans hEA).lt (hargs a ha)
    have hsome : ∀ r' stB, StOK env U stB → stA.Ext stB → (∀ T, r' = some T → T < stB.s.size ∧
        (st.s.rng t1 = 0 → stB.s.rng T = 0 ∧ stB.s.FvFrom T [t1] ∧
          ∀ Γ1 l Γ', stB.s.Fits Γ1 t1 → Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
            LevelsWF U (stB.s.tm t1 Γ1.length 0) →
            env.HasType U Γ' ((stB.s.tmApps Fl (args.take (k + 1)) Γ1.length 0).lift' l)
              ((stB.s.tm T Γ1.length 0).lift' l))) →
        Ok env U (pure (ForInStep.yield r') : M (ForInStep (Option Nat))) stB
          (fun res st' => ∃ b', res = .yield b' ∧ P rem b' st') :=
      fun r' stB hSB hEB hB => ok_pure _ hSB ⟨r', rfl, k + 1, hrem, hEA.trans hEB, hB⟩
    rcases r with _ | ty
    · simp only [pure_bind]
      exact hsome none stA hSA (.refl _) fun T h => nomatch h
    obtain ⟨hty, hP⟩ := hPr ty rfl
    dsimp only
    refine ok_bind _ (ih.whnf c ty stA hSA (hx.ext (E9.trans hEA)) hty) fun ty' stB hSB hEB hred' => ?_
    refine ok_bind _ (ok_node hSB) fun z stC hSC hEC hz => ?_
    have FC : stA.Ext stC := hEB.trans hEC
    split
    rotate_left
    · simp only [pure_bind]
      exact hsome none stC hSC FC fun T h => nomatch h
    rename_i A B
    have hty'C : ty' < stC.s.size := hEC.lt hred'.1
    have hAB : A < ty' ∧ B < ty' := (hSC.store.node ty' _ hz).1
    have hAC : A < stC.s.size := Nat.lt_trans hAB.1 hty'C
    have hBC : B < stC.s.size := Nat.lt_trans hAB.2 hty'C
    refine ok_bind _ (ih.check c a stC hSC (hx.ext (E9.trans (hEA.trans FC))) (FC.lt haA))
      fun aT stD hSD hED haT => ?_
    refine ok_bind _ (ih.defeq c A aT stD hSD (hx.ext (E9.trans (hEA.trans (FC.trans hED))))
      (hED.lt hAC) haT.1) fun bq stE hSE hEE hbq => ?_
    split
    rotate_left
    · simp only [pure_bind]
      exact hsome none stE hSE (FC.trans (hED.trans hEE)) fun T h => nomatch h
    rename_i hbt
    have FE : stC.Ext stE := hED.trans hEE
    refine ok_bind _ (ok_inst hSE (FE.lt hBC) ((FC.trans FE).lt haA)) fun jj stF hSF hEF hjj => ?_
    have FF : stA.Ext stF := FC.trans (FE.trans hEF)
    have CF : stC.Ext stF := FE.trans hEF
    simp only [pure_bind]
    refine hsome (some jj) stF hSF FF fun T hT => ?_
    cases hT
    refine ⟨hjj.1, fun hre => ?_⟩
    have hs := hSF.store
    have hred := hred'.ext hSB (hEC.trans CF) (hEB.lt hty)
    have haT' := haT.ext hSD (hEE.trans hEF) (hED.lt (FC.lt haA))
    have hbq' := hbq.ext hSE hEF (FE.lt hAC) (hEE.lt haT.1)
    have hz' : stF.s.nodes[ty']? = some (.pi A B) := (CF.store.nodes ty' hty'C).trans hz
    obtain ⟨hrty, hfty, hPty⟩ := hP hre
    have hrtyF : stF.s.rng ty = 0 := by rw [FF.store.rng ty hty]; exact hrty
    have hfF : stF.s.FvFrom ty [t1] := fv_mv hSA FF hty (GA.lt he4) hfty
    obtain ⟨hrty', hfty', -⟩ := hred.2 hrtyF
    have hpr := pi_rng hs hz'
    have hrA : stF.s.rng A = 0 := by have := hpr.1; omega
    have hap := hargP stF (GA.trans FF) a ha
    have hrt1F : stF.s.rng t1 = 0 := by rw [hrng stF (E9.trans (hEA.trans FF))]; exact hre
    have hra : stF.s.rng a = 0 := by have := hap.1; omega
    obtain ⟨hraT, hfaT, -⟩ := haT'.2 hra
    have hfA : stF.s.FvFrom A [t1] :=
      FvFrom.chain (FvFrom.chain (Store.FvFrom.of_reach (.piA hz' (.refl A))) hfty') hfF
    have hfB : stF.s.FvFrom B [t1] :=
      FvFrom.chain (FvFrom.chain (Store.FvFrom.of_reach (.piB hz' (.refl B))) hfty') hfF
    refine ⟨?_, Store.FvFrom.trans hjj.2.2.2.2 fun y hy => ?_, fun Γ1 l Γ' hf W hΓ hlv => ?_⟩
    · have := hjj.2.2.1; have := hpr.2; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hfB
      · exact hap.2
    have hargsTA : ∀ y ∈ args.take k, y < stA.s.size := fun y hy =>
      (F79.trans hEA).lt (hargs y (List.mem_of_mem_take hy))
    have hfA' : stA.s.Fits Γ1 t1 := (Fits.le_iff hSA.store FF.store (GA.lt he4)).1 hf
    have hlvA : LevelsWF U (stA.s.tm t1 Γ1.length 0) := by rwa [← FF.store.tm t1 (GA.lt he4)]
    have hpre := hPty Γ1 l Γ' hfA' W hΓ hlvA
    rw [← Store.tmApps_le FF.store hargsTA, ← FF.store.tm ty hty] at hpre
    have hfpi : env.HasType U Γ' ((stF.s.tmApps Fl (args.take k) Γ1.length 0).lift' l)
        (.forallE ((stF.s.tm A Γ1.length 0).lift' l) ((stF.s.tm B Γ1.length 1).lift' l.cons)) := by
      refine hasType_of_red hM hΓ hpre fun hwT => ?_
      have := RedQ.hit hs hred hrtyF (Store.Fits.sub hs hf hfF) W hΓ hwT
      rw [Store.tm_node hs hz' Γ1.length 0] at this
      exact this
    have hfa1 : stF.s.Fits Γ1 a := Store.Fits.sub hs hf hap.2
    have haTy := CheckQ.hit hs haT' hra hfa1 W hΓ (hargLv stF (GA.trans FF) _ hlv a ha)
    obtain ⟨_, hw⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hfpi
    obtain ⟨hAt, -⟩ := VEnv.HasType.forallE_inv hM.ordered hw
    have haTt := VEnv.IsDefEq.isType hM.ordered hΓ haTy
    have heq := EqQ.hit hs (hbt ▸ hbq') hrA hraT (Store.Fits.sub hs hf hfA) (Store.Fits.sub hs hfa1 hfaT) W hΓ
      (let ⟨_, h⟩ := hAt; ⟨_, h⟩) (let ⟨_, h⟩ := haTt; ⟨_, h⟩)
    obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hΓ hAt heq
    have happ := VEnv.IsDefEq.appDF hfpi (.defeqDF hd.symm haTy)
    have hgoal : stF.s.tmApps Fl (args.take (k + 1)) Γ1.length 0 =
        .app (stF.s.tmApps Fl (args.take k) Γ1.length 0) (stF.s.tm a Γ1.length 0) := by
      rw [htake, Store.tmApps_eq', Store.tmApps_eq', List.map_append, List.foldl_append]; rfl
    rw [hgoal, hjj.2.1, VExpr.lift'_inst_hi]
    exact happ
  refine ok_pure _ hS₁₀ fun T hT => ?_
  obtain ⟨k, hk, hE10, hPT⟩ := hr
  obtain ⟨hTlt, hPT⟩ := hPT T hT
  have hkl : args.length ≤ k := by
    have := congrArg List.length hk
    simp only [List.length_nil, List.length_drop] at this; omega
  refine ⟨hTlt, fun hre10 => ?_⟩
  obtain ⟨hrT, hfT, hPT⟩ := hPT (by rw [← hrng st₁₀ (E9.trans hE10)]; exact hre10)
  refine ⟨hrT, hfT, fun Γ0 l Γ' _ hf W hΓ hl => ?_⟩
  have hred := hPT Γ0 l Γ' hf W hΓ hl
  rw [List.take_of_length_le hkl] at hred
  obtain ⟨Ds, b, hDsl, hflD, -, hbt⟩ := hbL Γ0.length
  rw [hflc] at hflD
  have he10 : st₁₀.s.tm t1 Γ0.length 0 = instSeq b (args.map fun a => st₁₀.s.tm a Γ0.length 0) 0 := by
    rw [(hE₉.trans hE10).store.tm t1 ht1lt, hbt,
      List.map_congr_left (g := fun a => st₁₀.s.tm a Γ0.length 0) fun y hy => by
        rw [(F79.trans hE10).store.tm y (hargs y hy)]]
  have hLcl : (lamTel Ds b).ClosedN := hflD ▸ hflcl
  have hbcl : b.ClosedN (args.map fun a => st₁₀.s.tm a Γ0.length 0).length := by
    simpa [hDsl] using closedN_lamTel_body Ds hLcl
  rw [Store.tmApps_eq', hflD, lift'_foldl_app, lift'_closed hLcl] at hred
  have hlen : ((args.map fun a => st₁₀.s.tm a Γ0.length 0).map (·.lift' l)).length = Ds.length := by
    simp [hDsl]
  have b1 : BetaStar (((args.map fun a => st₁₀.s.tm a Γ0.length 0).map (·.lift' l)).foldl .app (lamTel Ds b))
      (instSeq b ((args.map fun a => st₁₀.s.tm a Γ0.length 0).map (·.lift' l)) 0) := by
    simpa using betaStar_lamTel ((args.map fun a => st₁₀.s.tm a Γ0.length 0).map (·.lift' l)) (rest := [])
      (e := instSeq b ((args.map fun a => st₁₀.s.tm a Γ0.length 0).map (·.lift' l)) 0) hlen.symm (.refl _)
  obtain ⟨_, hd⟩ := IsDefEqU.betaStar hM hΓ b1 ⟨_, hred⟩
  obtain ⟨_, hu⟩ := hM.uniq hΓ hd.symm hred
  rw [he10, lift'_instSeq_closed hbcl]
  exact (VEnv.IsDefEq.defeqDF hu hd).hasType.2


theorem fits_of_fromL {s : Store} (hs : s.Inv) {Γ : List VExpr} {x : Nat} {srcs : List Nat}
    (hf : ∀ e ∈ srcs, s.Fits Γ e) (h : s.FvFrom x srcs) : s.Fits Γ x := by
  refine Fits.of_from hf ?_ h
  rcases Nat.eq_zero_or_pos (s.lvl x) with h0 | hp
  · omega
  obtain ⟨j, l, A, hr, hn, hle⟩ := Store.lvl_witness hs x hp
  obtain ⟨e', he', j', hj', hjn⟩ := h hr hn
  have := Store.reach_lvl hs hj' hjn
  have := (hf e' he').1
  omega

def MajQ (env : VEnv) (U : Nat) (R : VExpr) (args : List Nat) (m x : Nat) (st : St) : Prop :=
  x < st.s.size ∧ ((∀ a ∈ args, st.s.rng a = 0) → st.s.rng x = 0 ∧ st.s.FvFrom x args ∧
    ∀ (Γ1 : List VExpr) l Γ', (∀ a ∈ args, st.s.Fits Γ1 a) → Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
      VExpr.WF env U Γ' ((appsTm st R args Γ1.length).lift' l) →
      env.IsDefEqU U Γ' ((appsTm st R args Γ1.length).lift' l)
        ((((args.map fun a => st.s.tm a Γ1.length 0).take m ++ st.s.tm x Γ1.length 0 ::
          (args.map fun a => st.s.tm a Γ1.length 0).drop (m + 1)).foldl .app R).lift' l))

theorem MajQ.ext {R : VExpr} {args : List Nat} {m x : Nat} {st st' : St} (hS : StOK env U st) (h : st.Ext st')
    (hargs : ∀ a ∈ args, a < st.s.size) (hq : MajQ env U R args m x st) : MajQ env U R args m x st' := by
  obtain ⟨hx, hq⟩ := hq
  refine ⟨h.lt hx, fun hA => ?_⟩
  have hA0 : ∀ a ∈ args, st.s.rng a = 0 := fun a ha => by rw [← h.store.rng a (hargs a ha)]; exact hA a ha
  obtain ⟨hrx, hfx, H⟩ := hq hA0
  have hmap : ∀ L, (args.map fun a => st'.s.tm a L 0) = args.map fun a => st.s.tm a L 0 := fun L =>
    List.map_congr_left fun a ha => by rw [h.store.tm a (hargs a ha)]
  refine ⟨by rw [h.store.rng x hx]; exact hrx, FvFrom.le hS.store h.store hx hargs hfx,
    fun Γ1 l Γ' hf W hΓ hw => ?_⟩
  have hf' : ∀ a ∈ args, st.s.Fits Γ1 a := fun a ha => (Fits.le_iff hS.store h.store (hargs a ha)).1 (hf a ha)
  have happ : appsTm st' R args Γ1.length = appsTm st R args Γ1.length := Store.tmApps_le h.store hargs
  rw [happ] at hw ⊢
  rw [hmap, h.store.tm x hx]
  exact H Γ1 l Γ' hf' W hΓ hw

theorem MajQ.step (hM : MetaK env) {R : VExpr} {args : List Nat} {m x y : Nat} {st : St} (hs : st.s.Inv)
    (hq : MajQ env U R args m x st) (hr : RedQ env U x y st) : MajQ env U R args m y st := by
  refine ⟨hr.1, fun hA => ?_⟩
  obtain ⟨hrx, hfx, H⟩ := hq.2 hA
  obtain ⟨hry, hfy, -⟩ := hr.2 hrx
  refine ⟨hry, Store.FvFrom.trans hfy fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hfx,
    fun Γ1 l Γ' hf W hΓ hw => ?_⟩
  have h1 := H Γ1 l Γ' hf W hΓ hw
  simp only [lift'_foldl_app, List.map_append, List.map_cons] at h1 ⊢
  have hw1 := IsDefEqU.wf_right h1
  have hwx : VExpr.WF env U Γ' ((st.s.tm x Γ1.length 0).lift' l) := (VExpr.WF.apps_inv hM hΓ hw1).2 _ (by simp)
  exact IsDefEqU.trans hM hΓ h1
    (spine_replace hM hΓ _ _ hw1 (RedQ.hit hs hr hrx (fits_of_fromL hs hf hfx) W hΓ hwx))

theorem MajQ.init {R : VExpr} {args : List Nat} {m x : Nat} {st : St} (hx : x < st.s.size)
    (hm : args[m]? = some x) : MajQ env U R args m x st := by
  refine ⟨hx, fun hA => ⟨hA x (List.mem_of_getElem? hm), Store.FvFrom.self (List.mem_of_getElem? hm),
    fun Γ1 l Γ' _ _ _ hw => ?_⟩⟩
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  have hlt' : m < (args.map fun a => st.s.tm a Γ1.length 0).length := by simpa using hlt
  have e : st.s.tm args[m] Γ1.length 0 = (args.map fun a => st.s.tm a Γ1.length 0)[m] := by simp
  simp only [appsTm, Store.tmApps_eq'] at hw ⊢
  rw [e, ← List.drop_eq_getElem_cons hlt', List.take_append_drop]
  exact VEnv.IsDefEqU.refl hw

theorem ok_iotaTail (hM : MetaK env) {st : St} {rec : Name} {ls : List VLevel} {args asI rest : List Nat}
    {uv rhs : Nat} {df : VDefEq} {Ds : List VExpr} {b : VExpr} (hS : StOK env U st)
    (hargs : ∀ a ∈ args, a < st.s.size) (hasI : ∀ a ∈ asI, a < st.s.size)
    (hrest : ∀ a ∈ rest, a ∈ args) (hrr : rhs < st.s.size) (hrtm : st.s.tm rhs = fun _ _ => normLvE df.rhs)
    (hdf : env.defeqs df) (hdfu : df.uvars = uv) (hDet : Det env uv (lamSplit df.lhs).1 (lamSplit df.lhs).2)
    (hlen : uv = ls.length) (hfl : storeSide ls df.lhs = lamTel Ds b) (hnl : ∀ A c, b ≠ .lam A c)
    (hlD : Ds.length = asI.length)
    (hA : (∀ a ∈ args, st.s.rng a = 0) → ∀ a ∈ asI, st.s.rng a = 0 ∧ st.s.FvFrom a args)
    (H : (∀ a ∈ args, st.s.rng a = 0) → ∀ (Γ1 : List VExpr) l Γ', (∀ a ∈ args, st.s.Fits Γ1 a) →
      Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
      VExpr.WF env U Γ' ((appsTm st (.const rec ls) args Γ1.length).lift' l) →
      env.IsDefEqU U Γ' ((appsTm st (.const rec ls) args Γ1.length).lift' l)
        (((rest.map fun a => st.s.tm a Γ1.length 0).foldl .app
          (instSeq b (asI.map fun a => st.s.tm a Γ1.length 0) 0)).lift' l)) :
    Ok env U (do
      let j ← M.instLC ls rhs
      let j ← M.apps j asI
      let j ← M.apps j rest
      pure (some j) : M (Option Nat)) st (RecQ env U rec ls args) := by
  refine ok_bind _ (ok_instLC_closed hS hrr hrtm (hM.ordered.closed.2 hdf).2.1) fun j1 st₁ hS₁ hE₁ hj1 => ?_
  have has1 : ∀ a ∈ asI, a < st₁.s.size := fun a ha => hE₁.lt (hasI a ha)
  refine ok_bind _ (ok_apps hS₁ hj1.1 has1) fun j2 st₂ hS₂ hE₂ hj2 => ?_
  have hargs2 : ∀ a ∈ args, a < st₂.s.size := fun a ha => (hE₁.trans hE₂).lt (hargs a ha)
  have hre2 : ∀ a ∈ rest, a < st₂.s.size := fun a ha => hargs2 a (hrest a ha)
  refine ok_bind _ (ok_apps hS₂ hj2.1 hre2) fun j3 st₃ hS₃ hE₃ hj3 => ?_
  have F3 := hE₁.trans (hE₂.trans hE₃)
  refine ok_pure _ hS₃ fun x hx' => ?_
  cases hx'
  refine ⟨hj3.1, fun hA3 => ?_⟩
  have hA0 : ∀ a ∈ args, st.s.rng a = 0 := fun a ha => by rw [← F3.store.rng a (hargs a ha)]; exact hA3 a ha
  have hAs := hA hA0
  have hr2 : st₂.s.rng j2 ≤ 0 := hj2.2.2.1 0 (Nat.le_of_eq hj1.2.2.1) fun a ha => Nat.le_of_eq (by
    rw [hE₁.store.rng a (hasI a ha), (hAs a ha).1])
  have hr3 : st₃.s.rng j3 ≤ 0 := hj3.2.2.1 0 hr2 fun a ha => Nat.le_of_eq (by
    rw [(hE₁.trans hE₂).store.rng a (hargs a (hrest a ha)), hA0 a (hrest a ha)])
  refine ⟨by omega, Store.FvFrom.trans hj3.2.2.2 fun y hy => ?_, fun Γ1 l Γ' hf W hΓ hw => ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · have hsrc : ∀ z ∈ j1 :: asI, z < st₂.s.size := fun z hz =>
        (List.mem_cons.1 hz).elim (fun e => e ▸ hE₂.lt hj1.1) (fun hz => hE₂.lt (has1 z hz))
      apply Store.FvFrom.trans (FvFrom.le hS₂.store hE₃.store hj2.1 hsrc hj2.2.2.2)
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact FvFrom.of_lvl0 hS₃.store (by rw [(hE₂.trans hE₃).store.lvl _ hj1.1]; exact hj1.2.2.2) _
      · exact FvFrom.le hS.store F3.store (hasI z hz) hargs (hAs z hz).2
    · exact Store.FvFrom.self (hrest y hy)
  have hf' : ∀ a ∈ args, st.s.Fits Γ1 a := fun a ha => (Fits.le_iff hS.store F3.store (hargs a ha)).1 (hf a ha)
  have hApp : appsTm st₃ (.const rec ls) args Γ1.length = appsTm st (.const rec ls) args Γ1.length :=
    Store.tmApps_le F3.store hargs
  rw [hApp] at hw ⊢
  have hH := H hA0 Γ1 l Γ' hf' W hΓ hw
  have hbcl : b.ClosedN (asI.map fun a => st.s.tm a Γ1.length 0).length := by
    have h0 := closedN_storeSide (ls := ls) (hM.ordered.closed.2 hdf).1.1
    rw [hfl] at h0
    simpa [hlD] using closedN_lamTel_body Ds h0
  rw [lift'_foldl_app, lift'_instSeq_closed hbcl] at hH
  have hLbw := IsDefEqU.wf_right hH
  have hlsAll : ∀ l ∈ ls, l.WF U := by
    have := levelsWF_of_lift' (levelsWF_of_wf hΓ hw)
    rw [appsTm, Store.tmApps_eq'] at this
    exact LevelsWF.apps_head _ _ this
  have hic := iota_core hM hΓ hdf (by rw [hdfu]; exact hDet) hlsAll (by omega) hfl hnl
    (rest := (rest.map fun a => st.s.tm a Γ1.length 0).map (·.lift' l))
    (as := (asI.map fun a => st.s.tm a Γ1.length 0).map (·.lift' l)) (by simpa using hlD) hLbw
  have hm1 : (asI.map fun a => st₁.s.tm a Γ1.length 0) = asI.map fun a => st.s.tm a Γ1.length 0 :=
    List.map_congr_left fun a ha => by rw [hE₁.store.tm a (hasI a ha)]
  have hm2 : (rest.map fun a => st₂.s.tm a Γ1.length 0) = rest.map fun a => st.s.tm a Γ1.length 0 :=
    List.map_congr_left fun a ha => by rw [(hE₁.trans hE₂).store.tm a (hargs a (hrest a ha))]
  have e3 : st₃.s.tm j3 Γ1.length 0 = ((asI.map fun a => st.s.tm a Γ1.length 0) ++
      rest.map fun a => st.s.tm a Γ1.length 0).foldl .app (storeSide ls df.rhs) := by
    rw [hj3.2.1, hj2.2.1, hj1.2.1, Store.tmApps_eq', Store.tmApps_eq', hm1, hm2, List.foldl_append]
  rw [e3, lift'_foldl_app, storeSide_rhs_lift' hM hdf, List.map_append]
  exact IsDefEqU.trans hM hΓ hH hic

end
end Sgcheck.U
