module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.SoundConv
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

theorem Store.Fits.of_lvl0 {s : Store} (hs : s.Inv) {Γ : List VExpr} {e : Nat} (h0 : s.lvl e = 0) : s.Fits Γ e :=
  ⟨by rw [h0]; exact Nat.zero_le _, fun hr hn => absurd (Store.reach_lvl hs hr hn) (by omega)⟩

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem unitLike_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : UnitLikeOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.unitLike.eq_2]
  refine ok_bind _ (ih.infer c t st hS hx ht) fun tT st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c tT st₁ hS₁ (hx.ext hE₁) hq₁.1) fun T st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ok_spine hS₂ hq₂.1) fun sp st₃ hS₃ hE₃ _ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ok_node hS₃) fun nd st₄ hS₄ hE₄ _ => ?_
  have E4 := E3.trans hE₄
  repeat' (first | (exact ok_pure _ hS₄ fun h => absurd h (by decide)) | split)
  refine ok_bind _ (ih.infer c s st₄ hS₄ (hx.ext E4) (E4.lt hs)) fun sT st₅ hS₅ hE₅ hq₅ => ?_
  have E5 := E4.trans hE₅
  have G25 := hE₃.trans (hE₄.trans hE₅)
  have hT5 : T < st₅.s.size := G25.lt hq₂.1
  refine ok_bind _ (ih.defeq c T sT st₅ hS₅ (hx.ext E5) hT5 hq₅.1) fun b st₆ hS₆ hE₆ hq₆ => ?_
  have E6 := E5.trans hE₆
  split
  rotate_left
  · exact ok_pure _ hS₆ fun h => absurd h (by decide)
  rename_i hb
  refine ok_bind _ (ok_etaRule hM (c := c) hS₆ (hx.ext E6) (hE₆.lt hT5) (E6.lt ht)) fun ot st₇ hS₇ hE₇ hq₇ => ?_
  have E7 := E6.trans hE₇
  split
  rotate_left
  · exact ok_pure _ hS₇ fun h => absurd h (by decide)
  rename_i rt
  refine ok_bind _ (ok_etaRule hM (c := c) hS₇ (hx.ext E7) ((hE₆.trans hE₇).lt hT5) (E7.lt hs))
    fun os st₈ hS₈ hE₈ hq₈ => ?_
  have E8 := E7.trans hE₈
  split
  rotate_left
  · exact ok_pure _ hS₈ fun h => absurd h (by decide)
  rename_i rs
  refine ok_pure _ hS₈ fun he h0t h0s Γ0 l Γ' _ hft hfs hl hΓ hwt hws => ?_
  have hrr : rt = rs := of_decide_eq_true (by simpa using he)
  subst hrr
  have hbt : b = true := by simpa using hb
  subst hbt
  have hsF := hS₈.store
  have q1 := hq₁.ext hS₁ (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₈))))))
    (hE₁.lt ht)
  have q2 := hq₂.ext hS₂ (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₈))))) (hE₂.lt hq₁.1)
  have q5 := hq₅.ext hS₅ (hE₆.trans (hE₇.trans hE₈)) (hE₅.lt (E4.lt hs))
  have q6 := hq₆.ext hS₆ (hE₇.trans hE₈) (hE₆.lt hT5) (hE₆.lt hq₅.1)
  have q7 := hq₇.ext hS₇ hE₈ ((hE₆.trans hE₇).lt hT5) (E7.lt ht)
  obtain ⟨hrT, hfvT, hfT, htT, hTw⟩ := Sgcheck.U.typed_whnf_hit hM hsF q1 q2 h0t hft hl hΓ hwt
  have hsS := InferQ.hit hsF q5 h0s hfs hl hΓ hws
  obtain ⟨hrsT, hfvsT, -⟩ := q5.2 h0s
  have hfsT := Store.Fits.sub hsF hfs hfvsT
  have hsTw : VExpr.WF env U Γ' ((st₈.s.tm sT Γ0.length 0).lift' l) :=
    let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hsS; ⟨_, h⟩
  have h6 := EqQ.hit hsF q6 hrT hrsT hfT hfsT hl hΓ hTw hsTw
  have hsT : env.HasType U Γ' ((st₈.s.tm s Γ0.length 0).lift' l) ((st₈.s.tm T Γ0.length 0).lift' l) :=
    hasType_of_red hM hΓ hsS fun _ => let ⟨_, h⟩ := h6; ⟨_, h.symm⟩
  obtain ⟨-, e7⟩ := q7 rt rfl
  have e7 := (e7 hrT h0t).2.2 Γ0 l Γ' hfT hft hl hΓ hTw htT
  obtain ⟨hrtl, e8⟩ := hq₈ rt rfl
  have e8 := (e8 hrT h0s).2.2 Γ0 l Γ' hfT hfs hl hΓ hTw hsT
  obtain ⟨_, h8⟩ := e8
  exact IsDefEqU.trans hM hΓ e7 ⟨_, h8.symm⟩

theorem lazyDelta_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : LazyDeltaOK env U cx (n + 1) := by
  intro c t s st hS hx hts hss
  rw [M.lazyDelta.eq_2]
  extract_lets delta cont jpD jpF jpM
  have hdelta : ∀ e stA, StOK env U stA → st.Ext stA → e < stA.s.size →
      Ok env U (delta e) stA (fun r st' => RedQ env U e r st') := by
    intro e stA hSA hEA he
    simp only [delta]
    refine ok_bind _ (ok_unfold (c := c) hM hSA (hx.ext hEA) he) fun o stB hSB hEB ho => ?_
    split
    · rename_i e'
      have hq := ho e' rfl
      exact ok_weaken (ih.whnfCore c e' stB hSB (hx.ext (hEA.trans hEB)) hq.1) fun r st' hS' hE hr =>
        (hq.ext hSB hE (hEB.lt he)).trans hM hS'.store hr
    · exact ok_throw _ _ _
  have hcont : ∀ t' s' stA, StOK env U stA → st.Ext stA → t' < stA.s.size → s' < stA.s.size →
      Ok env U (cont t' s') stA (LazyQ env U t' s') := by
    intro t' s' stA hSA hEA ht' hs'
    simp only [cont]
    refine ok_bind _ (ih.quick c t' s' stA hSA (hx.ext hEA) ht' hs') fun q stB hSB hEB hq => ?_
    split
    · exact ok_pure _ hSB ⟨hq, RedQ.refl (hEB.lt ht'), RedQ.refl (hEB.lt hs')⟩
    · exact ih.lazyDelta c t' s' stB hSB (hx.ext (hEA.trans hEB)) (hEB.lt ht') (hEB.lt hs')
  have hL : ∀ stA, StOK env U stA → st.Ext stA →
      Ok env U (do let x ← delta t; cont x s) stA (LazyQ env U t s) := by
    intro stA hSA hEA
    refine ok_bind _ (hdelta t stA hSA hEA (hEA.lt hts)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    exact ok_weaken (hcont x s stB hSB GB hq.1 (GB.lt hss)) fun r st' hS' hE hr =>
      LazyQ.of_red hM hS'.store (hq.ext hSB hE (hEB.lt (hEA.lt hts))) (RedQ.refl ((GB.trans hE).lt hss)) hr
  have hR : ∀ stA, StOK env U stA → st.Ext stA →
      Ok env U (do let x ← delta s; cont t x) stA (LazyQ env U t s) := by
    intro stA hSA hEA
    refine ok_bind _ (hdelta s stA hSA hEA (hEA.lt hss)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    exact ok_weaken (hcont t x stB hSB GB (GB.lt hts) hq.1) fun r st' hS' hE hr =>
      LazyQ.of_red hM hS'.store (RedQ.refl ((GB.trans hE).lt hts)) (hq.ext hSB hE (hEB.lt (hEA.lt hss))) hr
  have hjpD : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpD ()) stA (LazyQ env U t s) := by
    intro stA hSA hEA
    simp only [jpD]
    refine ok_bind _ (hdelta t stA hSA hEA (hEA.lt hts)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    refine ok_bind _ (hdelta s stB hSB GB (GB.lt hss)) fun y stC hSC hEC hq' => ?_
    have GC := GB.trans hEC
    exact ok_weaken (hcont x y stC hSC GC (hEC.lt hq.1) hq'.1) fun r st' hS' hE hr =>
      LazyQ.of_red hM hS'.store (hq.ext hSB (hEC.trans hE) (hEB.lt (hEA.lt hts)))
        (hq'.ext hSC hE (hEC.lt (GB.lt hss))) hr
  have hjpF : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpF ()) stA (LazyQ env U t s) := by
    intro stA hSA hEA
    simp only [jpF]
    exact ok_bind _ (ok_insert_fail hSA) fun _ stB hSB hEB _ => hjpD stB hSB (hEA.trans hEB)
  have hjpM : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpM ()) stA (LazyQ env U t s) := by
    intro stA hSA hEA
    simp only [jpM]
    refine ok_bind _ (ok_isDelta hSA (hEA.lt hts)) fun _ stB hSB hEB _ => ?_
    have GB := hEA.trans hEB
    refine ok_bind _ (ok_isDelta hSB (GB.lt hss)) fun _ stC hSC hEC _ => ?_
    have GC := GB.trans hEC
    split
    · exact ok_pure _ hSC ⟨(fun h => nomatch h), RedQ.refl (GC.lt hts), RedQ.refl (GC.lt hss)⟩
    · exact hL stC hSC GC
    · exact hR stC hSC GC
    · split
      · exact hR stC hSC GC
      split
      · exact hL stC hSC GC
      refine ok_bind _ (ok_get hSC) fun stD stD' hSD hED hd => ?_
      subst hd
      have GD := GC.trans hED
      split
      · refine ok_bind _ (ok_argPairs hSD (GD.lt hts) (GD.lt hss)) fun pr stE hSE hEE hpr => ?_
        have GE := GD.trans hEE
        split
        · rename_i f g ps
          obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm, hpt, hps⟩ := hpr f g ps rfl
          refine ok_bind _ (ok_node hSE) fun x stF hSF hEF hxn => ?_
          refine ok_bind _ (ok_node hSF) fun y stG hSG hEG hyn => ?_
          have GG := GE.trans (hEF.trans hEG)
          have FG := hEF.trans hEG
          split
          · split
            · rename_i a la b lb heq hcnd
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              refine ok_bind _ (ih.defeqArgs c (as.zip bs) stG hSG (hx.ext GG) fun p hp =>
                let hq := List.of_mem_zip hp; ⟨FG.lt (has _ hq.1), FG.lt (hbs _ hq.2)⟩) fun r stH hSH hEH hr => ?_
              split
              · rename_i hrt
                have HG := FG.trans hEH
                have hle := HG.store
                have hsE := hSE.store
                have hsH := hSH.store
                have hfF : f < stF.s.size := hEF.lt hf
                have hxH : stH.s.nodes[f]? = some (.const a la) := by
                  rw [(hEG.trans hEH).store.nodes f hfF]; exact hxn
                have hyH : stH.s.nodes[g]? = some (.const b lb) := by
                  rw [hEH.store.nodes g (FG.lt hg)]; exact hyn
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcnd
                obtain ⟨⟨hab, hlev⟩, -⟩ := hcnd
                subst hab
                have hfg : EqQ env U f g true stH := by
                  intro _ _ _ Γ0 l Γ' _ _ _ _ hΓ hw1 hw2
                  have hfm : stH.s.tm f Γ0.length 0 = .const a la := by rw [Store.tm_node hsH hxH]; rfl
                  have hgm : stH.s.tm g Γ0.length 0 = .const a lb := by rw [Store.tm_node hsH hyH]; rfl
                  rw [hfm] at hw1 ⊢; rw [hgm] at hw2 ⊢
                  simp only [VExpr.lift'] at hw1 hw2 ⊢
                  exact IsDefEqU.const_congr hM hΓ hw1 hw2 (levelsEq_forall₂ hlev)
                have hfa : ∀ x ∈ f :: as, x < stE.s.size := fun x hx => by
                  rcases List.mem_cons.1 hx with rfl | hx
                  · exact hf
                  · exact has x hx
                have hgb : ∀ x ∈ g :: bs, x < stE.s.size := fun x hx => by
                  rcases List.mem_cons.1 hx with rfl | hx
                  · exact hg
                  · exact hbs x hx
                have X : EqQ env U t s true stH := by
                  refine eqQ_apps hM hsH hl (f := f) (g := g) ?_ ?_
                    (Sgcheck.U.Parts.le hsE hle (GE.lt hts) hfa hpt) (Sgcheck.U.Parts.le hsE hle (GE.lt hss) hgb hps)
                    hfg (hr hrt)
                  · intro L k
                    rw [Store.tmApps_le hle has, hle.tm f hf, hle.tm t (GE.lt hts)]; exact htm L k
                  · intro L k
                    rw [Store.tmApps_le hle hbs, hle.tm g hg, hle.tm s (GE.lt hss)]; exact hsm L k
                exact ok_pure _ hSH ⟨by simpa [EqOQ] using X, RedQ.refl ((GG.trans hEH).lt hts),
                  RedQ.refl ((GG.trans hEH).lt hss)⟩
              · exact hjpF stH hSH (GG.trans hEH)
            · exact hjpF stG hSG GG
          · exact hjpF stG hSG GG
        · exact hjpF stE hSE GE
      · exact hjpD stD hSD GD
  refine ok_bind _ (ok_tick hS) fun _ st₁ hS₁ hE₁ _ => ?_
  refine ok_bind _ (ih.offset c t s st₁ hS₁ (hx.ext hE₁) (hE₁.lt hts) (hE₁.lt hss))
    fun o st₂ hS₂ hE₂ ho => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i r
    exact ok_pure _ hS₂ ⟨ho, RedQ.refl (E2.lt hts), RedQ.refl (E2.lt hss)⟩
  refine ok_bind _ (ok_lvlOf hS₂) fun _ st₃ hS₃ hE₃ _ => ?_
  refine ok_bind _ (ok_lvlOf hS₃) fun _ st₄ hS₄ hE₄ _ => ?_
  have E4 := E2.trans (hE₃.trans hE₄)
  split
  · refine ok_bind _ (ih.reduceNat c t st₄ hS₄ (hx.ext E4) (E4.lt hts)) fun o st₅ hS₅ hE₅ ho => ?_
    have E5 := E4.trans hE₅
    split
    · rename_i t'
      have hq := ho t' rfl
      refine ok_bind _ (ih.defeqCore c t' s st₅ hS₅ (hx.ext E5) hq.1 (E5.lt hss))
        fun r st₆ hS₆ hE₆ hr => ?_
      have E6 := E5.trans hE₆
      refine ok_pure _ hS₆ ⟨?_, RedQ.refl (E6.lt hts), RedQ.refl (E6.lt hss)⟩
      exact EqQ.of_red hM hS₆.store (hq.ext hS₅ hE₆ (E5.lt hts)) (RedQ.refl (E6.lt hss)) (by simpa [EqOQ] using hr)
    · refine ok_bind _ (ih.reduceNat c s st₅ hS₅ (hx.ext E5) (E5.lt hss)) fun o st₆ hS₆ hE₆ ho => ?_
      have E6 := E5.trans hE₆
      split
      · rename_i s'
        have hq := ho s' rfl
        refine ok_bind _ (ih.defeqCore c t s' st₆ hS₆ (hx.ext E6) (E6.lt hts) hq.1)
          fun r st₇ hS₇ hE₇ hr => ?_
        have E7 := E6.trans hE₇
        refine ok_pure _ hS₇ ⟨?_, RedQ.refl (E7.lt hts), RedQ.refl (E7.lt hss)⟩
        exact EqQ.of_red hM hS₇.store (RedQ.refl (E7.lt hts)) (hq.ext hS₆ hE₇ (E6.lt hss))
          (by simpa [EqOQ] using hr)
      · exact hjpM st₆ hS₆ E6
  · exact hjpM st₄ hS₄ E4

end
end Sgcheck.U
