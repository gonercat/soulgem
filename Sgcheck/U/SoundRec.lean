module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.SoundNat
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
set_option maxErrors 5000

section
variable {env : VEnv} {U : Nat}

theorem Parts.args {s : Store} {e : Nat} {xs args : List Nat} (hp : Parts s e xs) (hr : s.rng e = 0)
    (hf : s.FvFrom e args) : ∀ x ∈ xs, s.rng x = 0 ∧ s.FvFrom x args := by
  intro x hx
  refine ⟨by have := (hp x hx).1; omega, ?_⟩
  apply Store.FvFrom.trans (hp x hx).2
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hf

theorem RA.mv {st st' : St} (hS : StOK env U st) (h : st.Ext st') {x : Nat} {args : List Nat}
    (hx : x < st.s.size) (hargs : ∀ a ∈ args, a < st.s.size) (hq : st.s.rng x = 0 ∧ st.s.FvFrom x args) :
    st'.s.rng x = 0 ∧ st'.s.FvFrom x args :=
  ⟨by rw [h.store.rng x hx]; exact hq.1, FvFrom.le hS.store h.store hx hargs hq.2⟩

theorem pair_hit {st : St} (hs : st.s.Inv) {x y : Nat} {args : List Nat} (hq : EqQ env U x y true st)
    (hrx : st.s.rng x = 0 ∧ st.s.FvFrom x args) (hry : st.s.rng y = 0 ∧ st.s.FvFrom y args)
    {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : ∀ a ∈ args, st.s.Fits Γ1 a) (W : Ctx.Lift' l Γ1 Γ')
    (hΓ : OnCtx Γ' (env.IsType U)) (hwx : VExpr.WF env U Γ' ((st.s.tm x Γ1.length 0).lift' l))
    (hwy : x ≠ y → VExpr.WF env U Γ' ((st.s.tm y Γ1.length 0).lift' l)) :
    env.IsDefEqU U Γ' ((st.s.tm x Γ1.length 0).lift' l) ((st.s.tm y Γ1.length 0).lift' l) := by
  by_cases hxy : x = y
  · subst hxy; exact VEnv.IsDefEqU.refl hwx
  · exact EqQ.hit hs hq hrx.1 hry.1 (fits_of_fromL hs hf hrx.2) (fits_of_fromL hs hf hry.2) W hΓ hwx (hwy hxy)

theorem reduceRec_succ (hM : MetaK env) {cx : Cx} {n : Nat} (hI : ProjInj env cx) (ih : ChecksOK env U cx n) :
    ReduceRecOK env U cx (n + 1) := by
  intro c rec ls args st hS hx hargs
  rw [M.reduceRec.eq_2]
  have none_ok : ∀ st' : St, StOK env U st' → Ok env U (pure none : M (Option Nat)) st' (RecQ env U rec ls args) :=
    fun st' h => ok_pure _ h fun _ h => nomatch h
  split <;> try exact none_ok _ hS
  rename_i sh hsh
  extract_lets m
  split <;> try exact none_ok _ hS
  rename_i major0 hmaj0
  rename_i _ isCtor rest jp3 jp2 jp1 _
  have hmaj0lt : major0 < st.s.size := hargs _ (List.mem_of_getElem? hmaj0)
  have toA0 : ∀ stK : St, st.Ext stK → (∀ a ∈ args, stK.s.rng a = 0) → ∀ a ∈ args, st.s.rng a = 0 :=
    fun stK hK hA a ha => by rw [← hK.store.rng a (hargs a ha)]; exact hA a ha
  have hApp : ∀ (stK : St) (L : Nat), appsTm stK (.const rec ls) args L =
      (args.map fun a => stK.s.tm a L 0).foldl .app (.const rec ls) := fun stK L => Store.tmApps_eq' _ _ _ _ _
  have hrest : ∀ a ∈ rest, a ∈ args := fun a ha => List.mem_of_mem_drop ha
  have hrestL : ∀ (stK : St) (L : Nat), (rest.map fun a => stK.s.tm a L 0) =
      (args.map fun a => stK.s.tm a L 0).drop (m + 1) := fun stK L => by simp [rest, List.map_drop]
  have hjp3 : ∀ major st₁, StOK env U st₁ → st.Ext st₁ → MajQ env U (.const rec ls) args m major st₁ →
      Ok env U (jp3 () major) st₁ (RecQ env U rec ls args) := by
    intro major st₁ hS₁ hE₁ hq
    have hmj := hq.1
    have hargs1 : ∀ a ∈ args, a < st₁.s.size := fun a ha => hE₁.lt (hargs a ha)
    simp only [jp3]
    refine ok_bind _ (ok_spine hS₁ hmj) fun p st₂ hS₂ hE₂ hp => ?_
    obtain ⟨h, margs⟩ := p
    obtain ⟨hh, hmargs, hmtm, hmP⟩ := hp
    dsimp only at hh hmargs hmtm hmP ⊢
    have hargs2 : ∀ a ∈ args, a < st₂.s.size := fun a ha => hE₂.lt (hargs1 a ha)
    have hmajA : (∀ a ∈ args, st.s.rng a = 0) → st₂.s.rng major = 0 ∧ st₂.s.FvFrom major args := fun hA =>
      RA.mv hS₁ hE₂ hmj hargs1
        (let h := hq.2 (fun a ha => by rw [hE₁.store.rng a (hargs a ha)]; exact hA a ha); ⟨h.1, h.2.1⟩)
    have hmargsA : (∀ a ∈ args, st.s.rng a = 0) → ∀ a ∈ margs, st₂.s.rng a = 0 ∧ st₂.s.FvFrom a args :=
      fun hA a ha => Parts.args hmP (hmajA hA).1 (hmajA hA).2 a (List.mem_cons_of_mem _ ha)
    refine ok_bind _ (ok_node hS₂) fun nd st₃ hS₃ hE₃ hnd => ?_
    have F3 := hE₁.trans (hE₂.trans hE₃)
    split <;> try exact none_ok _ hS₃
    rename_i k us
    split <;> try exact none_ok _ hS₃
    rename_i q hq1
    split
    · exact none_ok _ hS₃
    rename_i hnf
    split <;> try exact none_ok _ hS₃
    rename_i uv lhs rhs hds
    split
    · exact none_ok _ hS₃
    rename_i hlen
    refine ok_bind _ (ok_intern hS₃ (x := Node.const rec ls) trivial) fun ic st₄ hS₄ hE₄ hic => ?_
    have F4 := F3.trans hE₄
    have hargs4 : ∀ a ∈ args, a < st₄.s.size := fun a ha => F4.lt (hargs a ha)
    have hmj4 := (hE₂.trans (hE₃.trans hE₄)).lt hmj
    have hmargs4 : ∀ a ∈ margs, a < st₄.s.size := fun a ha => (hE₃.trans hE₄).lt (hmargs a ha)
    have hid4 : ∀ a ∈ List.take m args ++ [major], a < st₄.s.size := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hargs4 a (List.mem_of_mem_take ha)
      · rw [List.mem_singleton.1 ha]; exact hmj4
    have hic0 := closed_of_tm_const hS₄.store (e := .const rec (ls.map SpecK.NatOps.lnorm))
      (fun L k => by rw [hic.2]; rfl) trivial
    refine ok_bind _ (ok_apps hS₄ hic.1 hid4) fun e0 st₅ hS₅ hE₅ he0 => ?_
    have F5 := F4.trans hE₅
    have hx5 := hx.ext F5
    obtain ⟨hlL, hrL, -⟩ := hx5.ds hds
    obtain ⟨df, hdf, hdfu, hltm, hrtm, hDet⟩ := hx5.iota hds
    refine ok_bind _ (ok_instLC_closed hS₅ hlL hltm (hM.ordered.closed.2 hdf).1.1) fun fl st₆ hS₆ hE₆ hfl => ?_
    have F6 := F5.trans hE₆
    have hid6 : ∀ a ∈ List.take sh.nPre args ++ List.drop (margs.length - sh.rules[q]!.2.snd) margs,
        a < st₆.s.size := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (hE₅.trans hE₆).lt (hargs4 a (List.mem_of_mem_take ha))
      · exact (hE₅.trans hE₆).lt (hmargs4 a (List.mem_of_mem_drop ha))
    refine ok_bind _ (ok_betaExact hS₆ hfl.1 hid6) fun bo st₇ hS₇ hE₇ hbo => ?_
    have F7 := F6.trans hE₇
    rcases bo with _ | Lb
    · exact none_ok _ hS₇
    dsimp only
    have hasIsub : ∀ a ∈ List.take sh.nPre args ++ List.drop (margs.length - sh.rules[q]!.2.snd) margs,
        a ∈ args ∨ a ∈ margs := fun a ha =>
      (List.mem_append.1 ha).imp List.mem_of_mem_take List.mem_of_mem_drop
    generalize hasI : List.take sh.nPre args ++ List.drop (margs.length - sh.rules[q]!.2.snd) margs = asI
      at hid6 hbo hasIsub ⊢
    obtain ⟨hLb, hbL, hrLb, hfLb⟩ := hbo Lb rfl
    obtain ⟨Ds, b, hDsl, hflD, hnl, -⟩ := hbL 0
    have hlen' : uv = ls.length := by simpa using hlen
    have hflS : storeSide ls df.lhs = lamTel Ds b := by rw [← hflD, hfl.2.1]
    have hbt : ∀ L, st₇.s.tm Lb L 0 = instSeq b (asI.map fun a => st₆.s.tm a L 0) 0 := by
      intro L
      obtain ⟨Ds', b', -, hf', hn', ht'⟩ := hbL L
      rw [hfl.2.1] at hf'
      obtain ⟨-, rfl⟩ := lamTel_eq_nonlam (hflS.symm.trans hf') hnl hn'
      exact ht'
    have hasA : ∀ stK : St, st₂.Ext stK → (∀ a ∈ args, st.s.rng a = 0) →
        ∀ a ∈ asI, stK.s.rng a = 0 ∧ stK.s.FvFrom a args := by
      intro stK hK hA a ha
      rcases hasIsub a ha with ha | ha
      · exact ⟨by rw [(hE₁.trans (hE₂.trans hK)).store.rng a (hargs a ha)]; exact hA a ha, Store.FvFrom.self ha⟩
      · exact RA.mv hS₂ hK (hmargs a ha) hargs2 (hmargsA hA a ha)
    have hXq : ∀ stK : St, st₅.Ext stK → ∀ L, stK.s.tm e0 L 0 =
        ((args.map fun a => stK.s.tm a L 0).take m ++ [stK.s.tm major L 0]).foldl .app
          (.const rec (ls.map SpecK.NatOps.lnorm)) := by
      intro stK hF L
      have hm4 : (args.map fun a => st₄.s.tm a L 0) = args.map fun a => stK.s.tm a L 0 :=
        List.map_congr_left fun a ha => by rw [(hE₅.trans hF).store.tm a (hargs4 a ha)]
      rw [hF.store.tm e0 he0.1, he0.2.1 L 0, Store.tmApps_eq', hic.2, List.map_append, List.map_take, hm4,
        List.map_singleton, (hE₅.trans hF).store.tm major hmj4]
      rfl
    have he0A : (∀ a ∈ args, st.s.rng a = 0) → st₅.s.rng e0 = 0 ∧ st₅.s.FvFrom e0 args := by
      intro hA
      have hmA := RA.mv hS₂ (hE₃.trans hE₄) (hE₂.lt hmj) hargs2 (hmajA hA)
      refine ⟨Nat.le_zero.1 (he0.2.2.1 0 (Nat.le_of_eq hic0.1) fun a ha => ?_), ?_⟩
      · rcases List.mem_append.1 ha with ha | ha
        · exact Nat.le_of_eq (by rw [F4.store.rng a (hargs a (List.mem_of_mem_take ha))]; exact hA a (List.mem_of_mem_take ha))
        · rw [List.mem_singleton.1 ha]; exact Nat.le_of_eq hmA.1
      apply Store.FvFrom.trans he0.2.2.2
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact FvFrom.of_lvl0 hS₅.store (by rw [hE₅.store.lvl _ hic.1]; exact hic0.2) _
      rcases List.mem_append.1 hy with hy | hy
      · exact Store.FvFrom.self (List.mem_of_mem_take hy)
      · rw [List.mem_singleton.1 hy]
        exact FvFrom.le hS₄.store hE₅.store hmj4 hargs4 hmA.2
    have hLbA : (∀ a ∈ args, st.s.rng a = 0) → st₇.s.rng Lb = 0 ∧ st₇.s.FvFrom Lb args := by
      intro hA
      refine ⟨hrLb fun a ha => ?_, ?_⟩
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hfl.2.2.1
        · exact (hasA st₆ (hE₃.trans (hE₄.trans (hE₅.trans hE₆))) hA a ha).1
      apply Store.FvFrom.trans hfLb
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact FvFrom.of_lvl0 hS₇.store (by rw [hE₇.store.lvl _ hfl.1]; exact hfl.2.2.2) _
      · exact (hasA st₇ (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇)))) hA y hy).2
    split
    · rename_i hne
      have he07 : e0 < st₇.s.size := (hE₆.trans hE₇).lt he0.1
      refine ok_bind _ (ok_argPairs hS₇ he07 hLb) fun r st₈ hS₈ hE₈ hr => ?_
      rcases r with _ | ⟨f, g, ps⟩
      · exact none_ok _ hS₈
      obtain ⟨hf8, hg8, as₁, bs₁, hl₁, hps, has₁, hbs₁, htm₁, htm₁', hP1, hP1'⟩ := hr f g ps rfl
      dsimp only
      split
      · exact none_ok _ hS₈
      rename_i hfg
      have hfg' : f = g := by simpa using hfg
      subst hfg'
      rcases hlast : ps.getLast? with _ | ⟨aL, mL⟩
      · exact none_ok _ hS₈
      dsimp only
      subst hps
      obtain ⟨pre, pre', hpre1, hpre2, hlp, hdl⟩ := zip_getLast hl₁ hlast
      have haL : aL < st₈.s.size := has₁ aL (by rw [hpre1]; simp)
      have hmL : mL < st₈.s.size := hbs₁ mL (by rw [hpre2]; simp)
      refine ok_bind _ (ok_argPairs hS₈ haL hmL) fun r₂ st₉ hS₉ hE₉ hr₂ => ?_
      rcases r₂ with _ | ⟨k, k', kps⟩
      · exact none_ok _ hS₉
      obtain ⟨hk9, hk'9, as₂, bs₂, hl₂, hkps, has₂, hbs₂, htm₂, htm₂', hP2, hP2'⟩ := hr₂ k k' kps rfl
      subst hkps
      dsimp only
      refine ok_bind _ (ok_get hS₉) fun gs st₉g hS₉g hEg hgs => ?_
      generalize hsk : M.paramsSkip cx gs.s f k (((as₁.zip bs₁).dropLast).map (·.1)) ((as₂.zip bs₂).map (·.1))
        ((as₂.zip bs₂).map (·.2)) (margs.length - sh.rules[q]!.2.snd) = skip
      generalize hkq : (if skip = true then (as₂.zip bs₂).drop (margs.length - sh.rules[q]!.2.snd)
        else as₂.zip bs₂) = kq
      have hkq_sub : ∀ p ∈ kq, p ∈ as₂.zip bs₂ := by
        intro p hp
        rw [← hkq] at hp
        split at hp
        · exact List.mem_of_mem_drop hp
        · exact hp
      have hqsb : ∀ p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq, p.1 < st₉g.s.size ∧ p.2 < st₉g.s.size := by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · rw [hdl] at hp
          have h2 := List.of_mem_zip hp
          exact ⟨hEg.lt (hE₉.lt (has₁ _ (by rw [hpre1]; simp [h2.1]))),
            hEg.lt (hE₉.lt (hbs₁ _ (by rw [hpre2]; simp [h2.2])))⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hEg.lt hk9, hEg.lt hk'9⟩
          · have h2 := List.of_mem_zip (hkq_sub p hp)
            exact ⟨hEg.lt (has₂ _ h2.1), hEg.lt (hbs₂ _ h2.2)⟩
      have F9 : st.Ext st₉g := F7.trans (hE₈.trans (hE₉.trans hEg))
      refine ok_bind _ (ok_checkLoop ih hS₉g (hx.ext F9) asI _ hqsb) fun _ st₁₀ hS₁₀ hE₁₀ hL => ?_
      have F10 : st.Ext st₁₀ := F9.trans hE₁₀
      refine ok_bind _ (ih.defeqArgs c _ st₁₀ hS₁₀ (hx.ext F10)
        (fun p hp => ⟨hE₁₀.lt (hqsb p hp).1, hE₁₀.lt (hqsb p hp).2⟩)) fun bq st₁₁ hS₁₁ hE₁₁ hAq => ?_
      have F11 : st.Ext st₁₁ := F10.trans hE₁₁
      split
      · rename_i hbq
        have K11 : st₆.Ext st₁₁ := hE₇.trans (hE₈.trans (hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁))))
        have K5 : st₅.Ext st₁₁ := hE₆.trans K11
        have K7 : st₇.Ext st₁₁ := hE₈.trans (hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁)))
        have K8 : st₈.Ext st₁₁ := hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁))
        have K9 : st₉.Ext st₁₁ := hEg.trans (hE₁₀.trans hE₁₁)
        have K2 : st₂.Ext st₁₁ := hE₃.trans (hE₄.trans (hE₅.trans K5))
        have hrr11 : rhs < st₁₁.s.size := K5.lt hrL
        refine ok_iotaTail hM hS₁₁ (fun a ha => F11.lt (hargs a ha)) (fun a ha => K11.lt (hid6 a ha)) hrest hrr11
          (by rw [K5.store.tm rhs hrL]; exact hrtm) hdf hdfu hDet hlen' hflS hnl (by simpa using hDsl)
          (fun hA => hasA st₁₁ K2 (toA0 st₁₁ F11 hA)) ?_
        intro hA11 Γ1 l Γ' hf W hΓ hw
        have hA := toA0 st₁₁ F11 hA11
        have hs := hS₁₁.store
        have hargs11 : ∀ a ∈ args, a < st₁₁.s.size := fun a ha => F11.lt (hargs a ha)
        obtain ⟨-, -, Hm⟩ := (hq.ext hS₁ (hE₂.trans K2) hargs1).2 hA11
        have hmaj := Hm Γ1 l Γ' hf W hΓ hw
        rw [hApp st₁₁] at hw hmaj ⊢
        rw [lift'_foldl_const] at hw ⊢
        rw [lift'_foldl_const, lift'_foldl_const, List.map_append, List.map_cons, List.map_take, List.map_drop]
          at hmaj
        have hRR := const_lnorm_defeq hM hΓ hw
        have hXe : ((((args.map fun a => st₁₁.s.tm a Γ1.length 0).map (·.lift' l)).take m ++
            [(st₁₁.s.tm major Γ1.length 0).lift' l]).foldl .app
            (.const rec (ls.map SpecK.NatOps.lnorm))) = (st₁₁.s.tm e0 Γ1.length 0).lift' l := by
          rw [hXq st₁₁ K5 Γ1.length, lift'_foldl_const, List.map_append, List.map_take]; rfl
        have h1 := H_from_maj hM hΓ hmaj hRR hXe
        have hwX0 := (VExpr.WF.apps_inv hM hΓ (IsDefEqU.wf_right h1)).1
        have hwMt : VExpr.WF env U Γ' ((st₁₁.s.tm major Γ1.length 0).lift' l) :=
          (VExpr.WF.apps_inv hM hΓ (IsDefEqU.wf_right hmaj)).2 _ (by simp)
        have hwTas : ∀ a ∈ args, VExpr.WF env U Γ' ((st₁₁.s.tm a Γ1.length 0).lift' l) := fun a ha =>
          (VExpr.WF.apps_inv hM hΓ hw).2 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)
        have hlsAll : ∀ l ∈ ls, l.WF U := LevelsWF.apps_head _ _ (levelsWF_of_wf hΓ hw)
        obtain ⟨T, hxT⟩ := storeSide_defeq hM.ordered hdf hlsAll (by omega : ls.length = df.uvars)
        rw [hflS] at hxT
        have hLevb : LevelsWF U b :=
          LevelsWF.lamTel_body Ds b (LevelsWF.of_levelWF (hxT.levelWF (W := trivial)).1)
        have hmaj12 : st₁₁.s.tmApps (st₁₁.s.tm h Γ1.length 0) margs Γ1.length 0 = st₁₁.s.tm major Γ1.length 0 := by
          rw [Store.tmApps_le K2.store hmargs, K2.store.tm h hh, K2.store.tm major (hE₂.lt hmj)]
          exact hmtm _ _
        have hmargsW : ∀ a ∈ margs, VExpr.WF env U Γ' ((st₁₁.s.tm a Γ1.length 0).lift' l) := by
          have hm := congrArg (·.lift' l) hmaj12
          simp only [Store.tmApps_eq', lift'_foldl_app, List.map_map] at hm
          have := (VExpr.WF.apps_inv hM hΓ (f := (st₁₁.s.tm h Γ1.length 0).lift' l)
            (as := margs.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)) (by rw [hm]; exact hwMt)).2
          intro a ha; exact this _ (List.mem_map_of_mem ha)
        have hLevAs : ∀ x ∈ asI.map fun a => st₁₁.s.tm a Γ1.length 0, LevelsWF U x := by
          intro x hx0
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx0
          rcases hasIsub a ha with ha | ha
          · exact levelsWF_of_lift' (levelsWF_of_wf hΓ (hwTas a ha))
          · exact levelsWF_of_lift' (levelsWF_of_wf hΓ (hmargsW a ha))
        have hLbT : st₁₁.s.tm Lb Γ1.length 0 = instSeq b (asI.map fun a => st₁₁.s.tm a Γ1.length 0) 0 := by
          rw [K7.store.tm Lb hLb, hbt,
            List.map_congr_left (g := fun a => st₁₁.s.tm a Γ1.length 0) fun a ha => by rw [K11.store.tm a (hid6 a ha)]]
        have hLevLb : LevelsWF U (st₁₁.s.tm Lb Γ1.length 0) := by
          rw [hLbT]; exact LevelsWF.instSeq _ hLevb hLevAs
        have hXs : st₁₁.s.tm e0 Γ1.length 0 = ((pre.map fun a => st₁₁.s.tm a Γ1.length 0) ++
            [st₁₁.s.tm aL Γ1.length 0]).foldl .app (st₁₁.s.tm f Γ1.length 0) := by
          have := htm₁ Γ1.length 0
          rw [← Store.tmApps_le K8.store has₁, ← K8.store.tm f hf8, ← K8.store.tm e0 (hE₈.lt he07),
            Store.tmApps_eq', hpre1, List.map_append] at this
          simpa using this.symm
        have hLbs : st₁₁.s.tm Lb Γ1.length 0 = ((pre'.map fun a => st₁₁.s.tm a Γ1.length 0) ++
            [st₁₁.s.tm mL Γ1.length 0]).foldl .app (st₁₁.s.tm f Γ1.length 0) := by
          have := htm₁' Γ1.length 0
          rw [← Store.tmApps_le K8.store hbs₁, ← K8.store.tm f hf8, ← K8.store.tm Lb (hE₈.lt hLb),
            Store.tmApps_eq', hpre2, List.map_append] at this
          simpa using this.symm
        have ha2 : st₁₁.s.tm aL Γ1.length 0 =
            (as₂.map fun a => st₁₁.s.tm a Γ1.length 0).foldl .app (st₁₁.s.tm k Γ1.length 0) := by
          have := htm₂ Γ1.length 0
          rw [← Store.tmApps_le K9.store has₂, ← K9.store.tm k hk9, ← K9.store.tm aL (hE₉.lt haL),
            Store.tmApps_eq'] at this
          exact this.symm
        have hmL2 : st₁₁.s.tm mL Γ1.length 0 =
            (bs₂.map fun a => st₁₁.s.tm a Γ1.length 0).foldl .app (st₁₁.s.tm k' Γ1.length 0) := by
          have := htm₂' Γ1.length 0
          rw [← Store.tmApps_le K9.store hbs₂, ← K9.store.tm k' hk'9, ← K9.store.tm mL (hE₉.lt hmL),
            Store.tmApps_eq'] at this
          exact this.symm
        have hLevs' := LevelsWF.apps_args _ _ (hLbs ▸ hLevLb)
        have hLevmL : LevelsWF U (st₁₁.s.tm mL Γ1.length 0) := hLevs' _ (by simp)
        have hLevmL' := hmL2 ▸ hLevmL
        have hLevk' : LevelsWF U (st₁₁.s.tm k' Γ1.length 0) := LevelsWF.apps_head _ _ hLevmL'
        have hLevbs : ∀ a ∈ bs₂, LevelsWF U (st₁₁.s.tm a Γ1.length 0) := fun a ha =>
          LevelsWF.apps_args _ _ hLevmL' _ (List.mem_map.2 ⟨a, ha, rfl⟩)
        have hLevpre' : ∀ a ∈ pre', LevelsWF U (st₁₁.s.tm a Γ1.length 0) := fun a ha =>
          hLevs' _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))
        have hXsL : (st₁₁.s.tm e0 Γ1.length 0).lift' l = (pre.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0) ++
            [(st₁₁.s.tm aL Γ1.length 0).lift' l]).foldl .app ((st₁₁.s.tm f Γ1.length 0).lift' l) := by
          rw [hXs, lift'_foldl_app, List.map_append, List.map_map]; rfl
        have hLbsL : (st₁₁.s.tm Lb Γ1.length 0).lift' l = (pre'.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0) ++
            [(st₁₁.s.tm mL Γ1.length 0).lift' l]).foldl .app ((st₁₁.s.tm f Γ1.length 0).lift' l) := by
          rw [hLbs, lift'_foldl_app, List.map_append, List.map_map]; rfl
        have ha2L : (st₁₁.s.tm aL Γ1.length 0).lift' l = (as₂.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)).foldl
            .app ((st₁₁.s.tm k Γ1.length 0).lift' l) := by
          rw [ha2, lift'_foldl_app, List.map_map]
        have hmL2L : (st₁₁.s.tm mL Γ1.length 0).lift' l = (bs₂.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)).foldl
            .app ((st₁₁.s.tm k' Γ1.length 0).lift' l) := by
          rw [hmL2, lift'_foldl_app, List.map_map]
        have hwXs := hXsL ▸ hwX0
        obtain ⟨_, hargsX⟩ := VExpr.WF.apps_inv hM hΓ hwXs
        have hwaL : VExpr.WF env U Γ' ((st₁₁.s.tm aL Γ1.length 0).lift' l) := hargsX _ (by simp)
        obtain ⟨hwk, hwas₂⟩ := VExpr.WF.apps_inv hM hΓ (ha2L ▸ hwaL)
        have he0R := RA.mv hS₅ K5 he0.1 (fun a ha => F5.lt (hargs a ha)) (he0A hA)
        have hLbR := RA.mv hS₇ K7 hLb (fun a ha => F7.lt (hargs a ha)) (hLbA hA)
        have hP1R : ∀ x ∈ f :: as₁, st₁₁.s.rng x = 0 ∧ st₁₁.s.FvFrom x args :=
          Parts.args (Parts.le hS₈.store K8.store (hE₈.lt he07)
            (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hf8) (has₁ y)) hP1) he0R.1 he0R.2
        have hP1R' : ∀ x ∈ f :: bs₁, st₁₁.s.rng x = 0 ∧ st₁₁.s.FvFrom x args :=
          Parts.args (Parts.le hS₈.store K8.store (hE₈.lt hLb)
            (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hf8) (hbs₁ y)) hP1') hLbR.1 hLbR.2
        have haLR := hP1R aL (List.mem_cons_of_mem _ (by rw [hpre1]; simp))
        have hmLR := hP1R' mL (List.mem_cons_of_mem _ (by rw [hpre2]; simp))
        have hP2R : ∀ x ∈ k :: as₂, st₁₁.s.rng x = 0 ∧ st₁₁.s.FvFrom x args :=
          Parts.args (Parts.le hS₉.store K9.store (hE₉.lt haL)
            (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hk9) (has₂ y)) hP2) haLR.1 haLR.2
        have hP2R' : ∀ x ∈ k' :: bs₂, st₁₁.s.rng x = 0 ∧ st₁₁.s.FvFrom x args :=
          Parts.args (Parts.le hS₉.store K9.store (hE₉.lt hmL)
            (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hk'9) (hbs₂ y)) hP2') hmLR.1 hmLR.2
        have hqR : ∀ p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq,
            (st₁₁.s.rng p.1 = 0 ∧ st₁₁.s.FvFrom p.1 args) ∧ (st₁₁.s.rng p.2 = 0 ∧ st₁₁.s.FvFrom p.2 args) := by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · rw [hdl] at hp
            have h2 := List.of_mem_zip hp
            exact ⟨hP1R _ (List.mem_cons_of_mem _ (by rw [hpre1]; simp [h2.1])),
              hP1R' _ (List.mem_cons_of_mem _ (by rw [hpre2]; simp [h2.2]))⟩
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hP2R _ (List.mem_cons_self ..), hP2R' _ (List.mem_cons_self ..)⟩
            · have h2 := List.of_mem_zip (hkq_sub p hp)
              exact ⟨hP2R _ (List.mem_cons_of_mem _ h2.1), hP2R' _ (List.mem_cons_of_mem _ h2.2)⟩
        have hch11 : ∀ p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq, p.1 ≠ p.2 →
            LevelsWF U (st₁₁.s.tm p.2 Γ1.length 0) → VExpr.WF env U Γ' ((st₁₁.s.tm p.2 Γ1.length 0).lift' l) := by
          intro p hp hne hlev
          by_cases hin : p.2 ∈ asI
          · rcases hasIsub _ hin with ha | ha
            · exact hwTas _ ha
            · exact hmargsW _ ha
          · obtain ⟨t, ht⟩ := hL.2 p hp hne hin
            have ht' := ht.ext hS₁₀ hE₁₁ (hE₁₀.lt (hqsb p hp).2)
            exact ⟨_, CheckQ.hit hs ht' (hqR p hp).2.1 (fits_of_fromL hs hf (hqR p hp).2.2) W hΓ hlev⟩
        have hqm1 : ∀ p ∈ pre.zip pre', p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq := fun p hp =>
          List.mem_append_left _ (by rw [hdl]; exact hp)
        have hqm2 : (k, k') ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq :=
          List.mem_append_right _ (List.mem_cons_self ..)
        have hqm3 : ∀ p ∈ kq, p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq := fun p hp =>
          List.mem_append_right _ (List.mem_cons_of_mem _ hp)
        have hpair : ∀ p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq,
            VExpr.WF env U Γ' ((st₁₁.s.tm p.1 Γ1.length 0).lift' l) → LevelsWF U (st₁₁.s.tm p.2 Γ1.length 0) →
            env.IsDefEqU U Γ' ((st₁₁.s.tm p.1 Γ1.length 0).lift' l) ((st₁₁.s.tm p.2 Γ1.length 0).lift' l) :=
          fun p hp hwx hlev => pair_hit hs (hAq hbq p hp) (hqR p hp).1 (hqR p hp).2 hf W hΓ hwx
            fun hne => hch11 p hp hne hlev
        have hpre : ∀ p ∈ (pre.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)).zip
            (pre'.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)), env.IsDefEqU U Γ' p.1 p.2 := by
          intro p hp
          rw [List.zip_map, List.mem_map] at hp
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
          have hx := List.of_mem_zip hxy
          exact hpair _ (hqm1 _ hxy) (hargsX _ (List.mem_append_left _ (List.mem_map_of_mem hx.1)))
            (hLevpre' y hx.2)
        have hk : env.IsDefEqU U Γ' ((st₁₁.s.tm k Γ1.length 0).lift' l) ((st₁₁.s.tm k' Γ1.length 0).lift' l) :=
          hpair _ hqm2 hwk hLevk'
        have hkps : ∀ p ∈ (as₂.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)).zip
            (bs₂.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0)), env.IsDefEqU U Γ' p.1 p.2 := by
          intro p hp
          rw [List.zip_map, List.mem_map] at hp
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
          have hxm := List.of_mem_zip hxy
          by_cases hin : (x, y) ∈ kq
          · exact hpair _ (hqm3 _ hin) (hwas₂ _ (List.mem_map_of_mem hxm.1)) (hLevbs y hxm.2)
          cases skip with
          | false =>
            rw [if_neg (by decide)] at hkq
            subst hkq
            exact absurd hxy hin
          | true =>
            rw [if_pos rfl] at hkq
            subst hkq
            generalize margs.length - sh.rules[q]!.2.snd = np at hin hsk
            have htk : (x, y) ∈ (as₂.zip bs₂).take np := by
              rw [← List.take_append_drop np (as₂.zip bs₂)] at hxy
              rcases List.mem_append.1 hxy with h | h
              · exact h
              · exact absurd h hin
            rw [hgs] at hsk
            have hpre_eq : ((as₁.zip bs₁).dropLast).map (·.1) = pre := by
              rw [hdl]; exact List.map_fst_zip (by omega)
            have has_eq : (as₂.zip bs₂).map (·.1) = as₂ := List.map_fst_zip (by omega)
            have hbs_eq : (as₂.zip bs₂).map (·.2) = bs₂ := List.map_snd_zip (by omega)
            rw [hpre_eq, has_eq, hbs_eq] at hsk
            obtain ⟨r, Lr, kn, Lk, cr, ck, hfr, hkr, ⟨u, fns, hpj⟩, hcr, hck, hRs, hKs, hbs⟩ :=
              Sgcheck.U.paramsSkip_spec hS₉g (hx.ext F9) hsk
            have K9g : st₉g.Ext st₁₁ := hE₁₀.trans hE₁₁
            have hf11 : st₁₁.s.tm f Γ1.length 0 = .const r Lr := by
              rw [K9g.store.tm f ((hE₉.trans hEg).lt hf8)]; exact hfr _ _
            have hk11 : st₁₁.s.tm k Γ1.length 0 = .const kn Lk := by
              rw [K9g.store.tm k (hEg.lt hk9)]; exact hkr _ _
            have hw0 := hwXs
            rw [ha2L, hf11, hk11] at hw0
            simp only [VExpr.lift'] at hw0
            have core := params_defeq_of_typed hM (hI hpj) hΓ hcr hck
              (qs := pre.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0))
              (ms := as₂.map ((·.lift' l) ∘ fun a => st₁₁.s.tm a Γ1.length 0))
              (by simpa using hRs) (by simpa using hKs) hw0
            refine forall₂_zip core ((st₁₁.s.tm x Γ1.length 0).lift' l, (st₁₁.s.tm y Γ1.length 0).lift' l) ?_
            rw [← List.map_take, ← List.map_take, List.zip_map, ← hbs, ← take_zip']
            exact List.mem_map_of_mem htk
        have key := B_core hM hΓ (R := .const rec ls) (R' := .const rec (ls.map SpecK.NatOps.lnorm))
          (fT := (st₁₁.s.tm f Γ1.length 0).lift' l) (kT := (st₁₁.s.tm k Γ1.length 0).lift' l)
          (k'T := (st₁₁.s.tm k' Γ1.length 0).lift' l)
          (Tas := (args.map fun a => st₁₁.s.tm a Γ1.length 0).map (·.lift' l)) (m := m) hmaj hRR hXe hXsL hLbsL
          (by simp [hlp]) (by simp [hl₂]) ha2L hmL2L hpre hk hkps
        rw [← hLbT, hrestL st₁₁, lift'_foldl_app, List.map_drop]
        exact key
      · exact none_ok _ hS₁₁
    · rename_i hne
      have heq : e0 = Lb := by simpa using hne
      subst heq
      have hrr7 : rhs < st₇.s.size := (hE₆.trans hE₇).lt hrL
      refine ok_iotaTail hM hS₇ (fun a ha => F7.lt (hargs a ha)) (fun a ha => hE₇.lt (hid6 a ha)) hrest hrr7
        (by rw [(hE₆.trans hE₇).store.tm rhs hrL]; exact hrtm) hdf hdfu hDet hlen' hflS hnl (by simpa using hDsl)
        (fun hA => hasA st₇ (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇)))) (toA0 st₇ F7 hA)) ?_
      intro hA7 Γ1 l Γ' hf W hΓ hw
      obtain ⟨-, -, Hm⟩ := (hq.ext hS₁ (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))) hargs1).2 hA7
      have hmaj := Hm Γ1 l Γ' hf W hΓ hw
      rw [hApp st₇] at hw hmaj ⊢
      rw [lift'_foldl_const] at hw ⊢
      rw [lift'_foldl_const, lift'_foldl_const, List.map_append, List.map_cons, List.map_take, List.map_drop] at hmaj
      have hh := H_from_maj hM hΓ hmaj (const_lnorm_defeq hM hΓ hw) (X := (st₇.s.tm e0 Γ1.length 0).lift' l)
        (by rw [hXq st₇ (hE₆.trans hE₇) Γ1.length, lift'_foldl_const, List.map_append, List.map_take]; rfl)
      have has7 : (asI.map fun a => st₇.s.tm a Γ1.length 0) = asI.map fun a => st₆.s.tm a Γ1.length 0 :=
        List.map_congr_left fun a ha => by rw [hE₇.store.tm a (hid6 a ha)]
      rw [hrestL st₇, has7, ← hbt, lift'_foldl_app, List.map_drop]
      exact hh
  have hjp2 : ∀ major st', StOK env U st' → st.Ext st' → MajQ env U (.const rec ls) args m major st' →
      Ok env U (jp2 () major) st' (RecQ env U rec ls args) := by
    intro major st₁ hS₁ hE₁ hq
    have hmj := hq.1
    have hargs1 : ∀ a ∈ args, a < st₁.s.size := fun a ha => hE₁.lt (hargs a ha)
    simp only [jp2]
    refine ok_bind _ (ok_isCtorAux (rules := sh.rules) hS₁ hmj) fun b st₂ hS₂ hE₂ _ => ?_
    have F2 := hE₁.trans hE₂
    have hmj2 := hE₂.lt hmj
    split
    · refine ok_bind _ (ih.toCtorWhenStructure c sh ls args major st₂ hS₂ (hx.ext F2) hmj2)
        fun o st₃ hS₃ hE₃ ho => ?_
      have F3 := F2.trans hE₃
      have hq3 := hq.ext hS₁ (hE₂.trans hE₃) hargs1
      rcases o with _ | x
      · exact hjp3 major st₃ hS₃ F3 hq3
      · exact hjp3 x st₃ hS₃ F3 (hq3.step hM hS₃.store (ho x rfl))
    · exact hjp3 major st₂ hS₂ F2 (hq.ext hS₁ hE₂ hargs1)
  have hjp1 : ∀ major1 st', StOK env U st' → st.Ext st' → MajQ env U (.const rec ls) args m major1 st' →
      Ok env U (jp1 major1) st' (RecQ env U rec ls args) := by
    intro major1 st₁ hS₁ hE₁ hq
    have hargs1 : ∀ a ∈ args, a < st₁.s.size := fun a ha => hE₁.lt (hargs a ha)
    simp only [jp1]
    refine ok_bind (fun _ _ => True) ?_ fun pm st₁' hS₁' hE₁' _ => ?_
    · split
      · exact ok_bind _ (ih.infer c major1 st₁ hS₁ (hx.ext hE₁) hq.1) fun T st' hS' hE' hT =>
          ok_weaken (ih.isProp c T st' hS' (hx.ext (hE₁.trans hE')) hT.1) fun _ _ _ _ _ => trivial
      · exact ok_pure _ hS₁ trivial
    have hq' := hq.ext hS₁ hE₁' hargs1
    have hargs1' : ∀ a ∈ args, a < st₁'.s.size := fun a ha => hE₁'.lt (hargs1 a ha)
    refine ok_bind (fun major st₂ => MajQ env U (.const rec ls) args m major st₂) ?_
      fun major st₂ hS₂ hE₂ hq2 => ?_
    · split
      · exact ok_pure _ hS₁' hq'
      · exact ok_weaken (ih.whnf c major1 st₁' hS₁' (hx.ext (hE₁.trans hE₁')) hq'.1) fun major st₂ hS₂ hE₂ hr =>
          (hq'.ext hS₁' hE₂ hargs1').step hM hS₂.store hr
    have F2 := hE₁.trans (hE₁'.trans hE₂)
    refine ok_bind _ (ok_litOfG (cx := cx) (i := major) hS₂ (hx.ext F2)) fun o st₃ hS₃ hE₃ ho => ?_
    have F3 := F2.trans hE₃
    have hq3 := hq2.ext hS₂ hE₃ (fun a ha => F2.lt (hargs a ha))
    rcases o with _ | v
    · exact hjp2 _ st₃ hS₃ F3 hq3
    dsimp only
    split
    · rename_i hv
      refine ok_bind _ (ok_natC hS₃ (v - 1)) fun j st₄ hS₄ hE₄ hj => ?_
      refine ok_bind _ (ok_get hS₄) fun a st₅ hS₅ hE₅ ha => ?_
      subst ha
      have F5 := F3.trans (hE₄.trans hE₅)
      have hsucc := (hx.ext F5).succ
      refine ok_bind _ (ok_apps hS₅ hsucc.1 (by simpa using hE₅.lt hj.1)) fun r st₆ hS₆ hE₆ hr6 => ?_
      have F6 := F5.trans hE₆
      obtain ⟨hlF, hmaj3, hmtm, -, -⟩ := ho v rfl
      have hvv : v = (v - 1) + 1 := by
        have : 256 ≤ v := hv
        omega
      have hsc0 := closed_of_tm_const hS₅.store (e := .const ``Nat.succ []) (fun L k => by rw [hsucc.2]) trivial
      have hj0 : st₄.s.rng j = 0 := Nat.le_zero.1 (hj.2.2.2 0 (Soulgem.SpecK.natB_closed _))
      refine hjp2 r st₆ hS₆ F6 ((hq3.ext hS₃ (hE₄.trans (hE₅.trans hE₆)) (fun a ha => F3.lt (hargs a ha))).step
        hM hS₆.store ⟨hr6.1, fun _ => ⟨?_, ?_, fun Γ0 l Γ' _ _ _ hΓ _ => ?_⟩⟩)
      · refine Nat.le_zero.1 (hr6.2.2.1 0 (Nat.le_of_eq hsc0.1) fun y hy => ?_)
        simp only [List.mem_singleton] at hy
        subst hy
        exact Nat.le_of_eq (by rw [hE₅.store.rng _ hj.1, hj0])
      · apply Store.FvFrom.trans hr6.2.2.2
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact FvFrom.of_lvl0 hS₆.store (by rw [hE₆.store.lvl _ hsucc.1]; exact hsc0.2) _
        · simp only [List.mem_singleton] at hy
          subst hy
          exact FvFrom.of_lvl0 hS₆.store (by rw [(hE₅.trans hE₆).store.lvl _ hj.1]; exact hj.2.2.1) _
      rw [(hE₄.trans (hE₅.trans hE₆)).store.tm _ hmaj3, hmtm, hr6.2.1, Store.tmApps_eq', hsucc.2]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [hE₅.store.tm j hj.1, hj.2.1, normLvE_natB]
      simp only [VExpr.lift']
      rw [lift'_closed (Soulgem.SpecK.natB_closed _), lift'_closed (Soulgem.SpecK.natB_closed _)]
      have := natB_succ_defeq hM ((hx.ext F6).litF hlF) hΓ (v - 1)
      rwa [← hvv] at this
    · exact hjp2 _ st₃ hS₃ F3 hq3
  have hq0 : MajQ env U (.const rec ls) args m major0 st := MajQ.init hmaj0lt hmaj0
  simp only [isCtor]
  refine ok_bind _ (ok_isCtorAux (rules := sh.rules) hS hmaj0lt) fun b st₁ hS₁ hE₁ _ => ?_
  have hq1 := hq0.ext hS hE₁ hargs
  have hargs1 : ∀ a ∈ args, a < st₁.s.size := fun a ha => hE₁.lt (hargs a ha)
  split
  · refine ok_bind _ (ih.toCtorWhenK c sh major0 st₁ hS₁ (hx.ext hE₁) (hE₁.lt hmaj0lt))
      fun major1 st₂ hS₂ hE₂ hr => ?_
    exact hjp1 major1 st₂ hS₂ (hE₁.trans hE₂) ((hq1.ext hS₁ hE₂ hargs1).step hM hS₂.store hr)
  · refine ok_bind _ (ok_pure (Q := fun r _ => r = major0) major0 hS₁ rfl) fun major1 st₂ hS₂ hE₂ hr => ?_
    subst hr
    exact hjp1 major1 st₂ hS₂ (hE₁.trans hE₂) (hq1.ext hS₁ hE₂ hargs1)

end
end Sgcheck.U
