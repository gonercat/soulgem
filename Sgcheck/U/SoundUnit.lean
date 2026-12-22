module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.SoundDelta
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

/-! # Unit-like defeq (type_checker.cpp `is_unit_like`, 4.38): the walk and the check -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Sgcheck.U.Store

section
variable {env : VEnv} {U : Nat}

theorem SemQ.ulv_of_red (hM : MetaK env) {st : St} (hS : StOK env U st) {T I : Nat} (hT : T < st.s.size)
    (hR : RedQ env U T I st) (hI : SemQ env U (ULv env U) I st) : SemQ env U (ULv env U) T st := by
  refine ⟨hT, fun h0 Γ0 l Γ' _ hf hl hΓ hw => ?_⟩
  have hs := hS.store
  obtain ⟨hrI, hfI, -⟩ := hR.2 h0
  have hd := RedQ.hit hs hR h0 hf hl hΓ (let ⟨_, h⟩ := hw; ⟨_, h⟩)
  obtain ⟨u, e⟩ := IsDefEqU.toSort hM hΓ hw hd
  exact ULv.of_defeqU hM hd (SemQ.hit hs hI hrI (Store.Fits.sub hs hf hfI) hl hΓ ⟨u, e.hasType.2⟩)

theorem SemQ.ulv_pi (hM : MetaK env) {st : St} (hS : StOK env U st) {I A B o : Nat} (hI : I < st.s.size)
    (hnd : st.s.nodes[I]? = some (.pi A B)) (ho : OpenQ st.s B A (st.s.lvl I) o)
    (hq : SemQ env U (ULv env U) o st) : SemQ env U (ULv env U) I st := by
  have hs := hS.store
  obtain ⟨htm, hrng, -, hfA, hfB, -, -⟩ := Store.pi_parts hs hnd
  refine ⟨hI, fun h0 Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  have hrA : st.s.rng A = 0 := by omega
  have hrB : st.s.rng B ≤ 1 := by omega
  obtain ⟨-, -, hro, hfo, -⟩ := ho
  obtain ⟨hro, hto⟩ := hro hrB
  have Fo := hfo Γ0 hlen (Store.Fits.sub hs hf hfB) (Store.Fits.sub hs hf hfA)
  rw [← hlen] at Fo
  have hto' : st.s.tm o (st.s.tm A Γ0.length 0 :: Γ0).length 0 = st.s.tm B Γ0.length 1 := by
    rw [List.length_cons, hlen, hto]
  rw [htm] at hw ⊢
  simp only [VExpr.lift'] at hw ⊢
  obtain ⟨_, hw'⟩ := hw
  obtain ⟨⟨u, hAt⟩, ⟨v, hBt⟩⟩ := VEnv.HasType.forallE_inv hM.ordered hw'
  have h := SemQ.hit hs hq hro Fo (.cons hl) ⟨hΓ, u, hAt⟩ (by rw [hto']; exact ⟨v, hBt⟩)
  rw [hto'] at h
  exact ULv.of_pi hM hAt h

theorem SemQ.tel_pi (hM : MetaK env) {st : St} (hS : StOK env U st) {F D B o F' k : Nat} (hF : F < st.s.size)
    (hnd : st.s.nodes[F]? = some (.pi D B)) (hD : PropQ env U D true st ∨ SemQ env U (ULv env U) D st)
    (ho : OpenQ st.s B D (st.s.lvl F) o) (hR : RedQ env U o F' st)
    (hT : SemQ env U (fun Γ X => TelV env U Γ X k) F' st) : SemQ env U (fun Γ X => TelV env U Γ X (k + 1)) F st := by
  have hs := hS.store
  obtain ⟨htm, hrng, -, hfD, hfB, -, -⟩ := Store.pi_parts hs hnd
  refine ⟨hF, fun h0 Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  have hrD : st.s.rng D = 0 := by omega
  have hrB : st.s.rng B ≤ 1 := by omega
  obtain ⟨-, -, hro, hfo, -⟩ := ho
  obtain ⟨hro, hto⟩ := hro hrB
  have FD := Store.Fits.sub hs hf hfD
  have Fo := hfo Γ0 hlen (Store.Fits.sub hs hf hfB) FD
  rw [← hlen] at Fo
  have hto' : st.s.tm o (st.s.tm D Γ0.length 0 :: Γ0).length 0 = st.s.tm B Γ0.length 1 := by
    rw [List.length_cons, hlen, hto]
  rw [htm] at hw ⊢
  simp only [VExpr.lift'] at hw ⊢
  obtain ⟨_, hw'⟩ := hw
  obtain ⟨⟨u, hDt⟩, ⟨v, hBt⟩⟩ := VEnv.HasType.forallE_inv hM.ordered hw'
  have hΓ' : OnCtx ((st.s.tm D Γ0.length 0).lift' l :: Γ') (env.IsType U) := ⟨hΓ, u, hDt⟩
  have hBo := RedQ.hit hs hR hro Fo (.cons hl) hΓ' (by rw [hto']; exact ⟨_, hBt⟩)
  rw [hto'] at hBo
  obtain ⟨hrF', hfF', -⟩ := hR.2 hro
  obtain ⟨w, eB⟩ := IsDefEqU.toSort hM hΓ' ⟨v, hBt⟩ hBo
  have hT' := SemQ.hit hs hT hrF' (Store.Fits.sub hs Fo hfF') (.cons hl) hΓ' ⟨w, eB.hasType.2⟩
  have hDv : ULv env U Γ' ((st.s.tm D Γ0.length 0).lift' l) := by
    rcases hD with hP | hU
    · exact ULv.of_prop hM (PropQ.hit hs hP rfl hrD FD hl hΓ ⟨_, hDt⟩)
    · exact SemQ.hit hs hU hrD FD hl hΓ ⟨u, hDt⟩
  exact TelV.succ hM ⟨_, hw'⟩ hDt hDv hBo hT'

theorem Store.Le.foldl_tm {s t : Store} (hle : s.Le t) {f : Nat} {as : List Nat} (hf : f < s.size)
    (has : ∀ a ∈ as, a < s.size) (L k : Nat) :
    (as.map fun a => t.tm a L k).foldl .app (t.tm f L k) = (as.map fun a => s.tm a L k).foldl .app (s.tm f L k) := by
  rw [hle.tm _ hf, List.map_congr_left (fun a ha => by rw [hle.tm _ (has a ha)])]

theorem SemQ.ulv_eta (hM : MetaK env) {st : St} (hS : StOK env U st) {I x r rh mk F np nf : Nat}
    {rargs : List Nat} (hI : I < st.s.size) (hxn : st.s.nodes[x]? = some (.fvar (st.s.lvl I) I))
    (hη : EtaQ env U I x (some r) st)
    (hr : ∀ L, st.s.tm r L 0 = (rargs.map fun a => st.s.tm a L 0).foldl .app (st.s.tm rh L 0))
    (hlen : rargs.length = np + nf)
    (hmk : ∀ L, st.s.tm mk L 0 = ((rargs.take np).map fun a => st.s.tm a L 0).foldl .app (st.s.tm rh L 0))
    (hmkr : st.s.rng I = 0 → st.s.rng mk = 0 ∧ st.s.FvFrom mk [I]) (hinf : InferQ env U mk F st)
    (hT : SemQ env U (fun Γ X => TelV env U Γ X nf) F st) : SemQ env U (ULv env U) I st := by
  have hs := hS.store
  refine ⟨hI, fun h0 Γ0 l Γ' hlen0 hf hl hΓ hw => ?_⟩
  obtain ⟨u, hIt⟩ := hw
  obtain ⟨hmr, hmf⟩ := hmkr h0
  have hxn' : st.s.nodes[x]? = some (.fvar Γ0.length I) := by rw [hlen0]; exact hxn
  have hrx : st.s.rng x = 0 := by rw [hs.r_eq x _ hxn]; rfl
  have hΓ1 : OnCtx ((st.s.tm I Γ0.length 0).lift' l :: Γ') (env.IsType U) := ⟨hΓ, u, hIt⟩
  have hl1 : Ctx.Lift' (.cons l) (st.s.tm I Γ0.length 0 :: Γ0) ((st.s.tm I Γ0.length 0).lift' l :: Γ') := .cons hl
  have FI1 := Store.Fits.cons hs (st.s.tm I Γ0.length 0) hf
  have Fx1 := Store.Fits.fvar_top hs hf hxn'
  have hI1 : st.s.tm I (Γ0.length + 1) 0 = (st.s.tm I Γ0.length 0).lift :=
    Store.tm_weak hs 1 I Γ0.length 0 (by omega) (by omega)
  have hmkl : st.s.lvl mk ≤ Γ0.length := by have := Store.lvl_le_of_from hs hmf; omega
  have hmk1 : st.s.tm mk (Γ0.length + 1) 0 = (st.s.tm mk Γ0.length 0).lift :=
    Store.tm_weak hs 1 mk Γ0.length 0 hmkl (by omega)
  have hx1 : st.s.tm x (Γ0.length + 1) 0 = .bvar 0 := by
    rw [Store.tm_node hs hxn']; simp [Node.denote]
  have hR1 : st.s.tm r (Γ0.length + 1) 0 =
      ((rargs.drop np).map fun a => st.s.tm a (Γ0.length + 1) 0).foldl .app (st.s.tm mk Γ0.length 0).lift := by
    rw [hr, ← hmk1, hmk, ← List.foldl_append, ← List.map_append, List.take_append_drop]
  obtain ⟨-, hq⟩ := hη r rfl
  obtain ⟨-, -, hR⟩ := hq h0 hrx
  have hRη := hR _ _ _ FI1 Fx1 hl1 hΓ1
    (by simp only [List.length_cons]; rw [hI1, lift_lift'_cons]; exact ⟨_, VEnv.IsDefEq.weak hM.ordered hIt⟩)
    (by simp only [List.length_cons]; rw [hI1, hx1, lift_lift'_cons]; exact .bvar Lookup.zero)
  simp only [List.length_cons] at hRη
  rw [hx1, hR1, lift'_foldl_app, lift_lift'_cons] at hRη
  simp only [VExpr.lift', Lift.liftVar] at hRη
  have Fmk1 := Store.Fits.sub hs FI1 hmf
  have hmkF := InferQ.hit hs hinf hmr Fmk1 hl1 hΓ1 (by
    simp only [List.length_cons]; rw [hmk1, lift_lift'_cons]
    exact (VExpr.WF.apps_inv hM hΓ1 (IsDefEqU.wf_right hRη)).1)
  simp only [List.length_cons] at hmkF
  rw [hmk1, lift_lift'_cons] at hmkF
  obtain ⟨hrF, hfF, -⟩ := hinf.2 hmr
  have hT1 := SemQ.hit hs hT hrF (Store.Fits.sub hs Fmk1 hfF) hl1 hΓ1
    (by simp only [List.length_cons]; exact VEnv.IsDefEq.isType hM.ordered hΓ1 hmkF)
  simp only [List.length_cons] at hT1
  refine ULv.of_eta hM hIt hmkF hRη ?_
  rwa [List.length_map, List.length_map, List.length_drop, hlen, Nat.add_sub_cancel_left]

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem isUnitLike_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : IsUnitLikeOK env U cx (n + 1) := by
  intro c T m st hS hx hT hm
  rw [M.isUnitLike.eq_2]
  split
  · rename_i b hb
    exact ok_pure _ hS ⟨hm, fun h => hm T (by rw [hb]; exact congrArg some h)⟩
  refine ok_bind _ (ih.whnf c T st hS hx hT) fun I st₁ hS₁ hE₁ hI => ?_
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ hnd => ?_
  have E2 := hE₁.trans hE₂
  have hI2 : I < st₂.s.size := hE₂.lt hI.1
  refine ok_bind (fun (p : Bool × Std.HashMap Nat Bool) st' =>
      MemoQ env U p.2 st' ∧ (p.1 = true → SemQ env U (ULv env U) I st')) ?_ fun p st₃ hS₃ hE₃ hp => ?_
  · split
    · rename_i A B
      have hnd2 : st₂.s.nodes[I]? = some (.pi A B) := hnd
      obtain ⟨-, -, hlv, -, -, hAI, hBI⟩ := Store.pi_parts hS₂.store hnd2
      refine ok_bind _ (ok_lvlOf hS₂) fun d st₃ hS₃ hE₃ hd => ?_
      have hle3 := hE₃.store
      have hnd3 : st₃.s.nodes[I]? = some (.pi A B) := by rw [hle3.nodes _ hI2]; exact hnd2
      have hlv3 := (Store.pi_parts hS₃.store hnd3).2.2.1
      refine ok_bind _ (ok_open hS₃ (hE₃.lt (Nat.lt_trans hBI hI2)) (hE₃.lt (Nat.lt_trans hAI hI2))
        (by rw [hd]; omega) (by rw [hd]; omega)) fun o st₄ hS₄ hE₄ ho => ?_
      have E4 := E2.trans (hE₃.trans hE₄)
      refine ok_weaken (ih.isUnitLike c o m st₄ hS₄ (hx.ext E4) ho.1 (hm.ext hS E4))
        fun p st₅ hS₅ hE₅ hp => ⟨hp.1, fun hb => ?_⟩
      have hle5 := hE₄.trans hE₅ |>.store
      have hI3 : I < st₃.s.size := hE₃.lt hI2
      refine SemQ.ulv_pi hM hS₅ ((hE₄.trans hE₅).lt hI3) (by rw [hle5.nodes _ hI3]; exact hnd3) ?_ (hp.2 hb)
      rw [hle5.lvl _ hI3, ← hd]
      exact ho.mono hS₄.store hE₅.store (hE₄.lt (hE₃.lt (Nat.lt_trans hBI hI2)))
        (hE₄.lt (hE₃.lt (Nat.lt_trans hAI hI2)))
    · exact ih.ulStruct c I m st₂ hS₂ (hx.ext E2) hI2 (hm.ext hS E2)
  obtain ⟨b, m'⟩ := p
  have F3 := E2.trans hE₃
  have hsem : b = true → SemQ env U (ULv env U) T st₃ := fun hb =>
    SemQ.ulv_of_red hM hS₃ (F3.lt hT) (hI.ext hS₁ (hE₂.trans hE₃) (hE₁.lt hT)) (hp.2 hb)
  exact ok_pure _ hS₃ ⟨MemoQ.insert hp.1 hsem, hsem⟩

theorem ulFields_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : UlFieldsOK env U cx (n + 1) := by
  intro c F k m st hS hx hF hm
  cases k with
  | zero =>
    rw [M.ulFields.eq_2]
    exact ok_pure _ hS ⟨hm, fun _ => ⟨hF, fun _ _ _ _ _ _ _ _ _ => TelV.zero⟩⟩
  | succ k =>
  rw [M.ulFields.eq_3]
  refine ok_bind _ (ok_node hS) fun nd st₁ hS₁ hE₁ hnd => ?_
  split
  rotate_left
  · exact ok_pure _ hS₁ ⟨hm.ext hS hE₁, fun h => absurd h Bool.false_ne_true⟩
  rename_i D B
  have hF1 : F < st₁.s.size := hE₁.lt hF
  have hnd1 : st₁.s.nodes[F]? = some (.pi D B) := hnd
  obtain ⟨-, -, hlv, -, -, hDF, hBF⟩ := Store.pi_parts hS₁.store hnd1
  have hD1 : D < st₁.s.size := Nat.lt_trans hDF hF1
  have hB1 : B < st₁.s.size := Nat.lt_trans hBF hF1
  refine ok_bind _ (ih.isProp c D st₁ hS₁ (hx.ext hE₁) hD1) fun bP st' hS' hE' hbP => ?_
  refine ok_bind (fun (p : Bool × Std.HashMap Nat Bool) st'' => MemoQ env U p.2 st'' ∧
      (p.1 = true → PropQ env U D true st'' ∨ SemQ env U (ULv env U) D st'')) ?_ fun p st₂ hS₂ hE₂' hp => ?_
  · split
    · rename_i h
      exact ok_pure _ hS' ⟨hm.ext hS (hE₁.trans hE'), fun _ => .inl (h ▸ hbP)⟩
    · exact ok_weaken (ih.isUnitLike c D m st' hS' (hx.ext (hE₁.trans hE')) (hE'.lt hD1)
        (hm.ext hS (hE₁.trans hE'))) fun p _ _ _ hp => ⟨hp.1, fun h => .inr (hp.2 h)⟩
  have hE₂ := hE'.trans hE₂'
  obtain ⟨b, m'⟩ := p
  dsimp only at hp ⊢
  split
  · exact ok_pure _ hS₂ ⟨hp.1, fun h => absurd h Bool.false_ne_true⟩
  rename_i hb
  have hbt : b = true := by simpa using hb
  have E2 := hE₁.trans hE₂
  have hle2 := hE₂.store
  refine ok_bind _ (ok_lvlOf hS₂) fun d st₃ hS₃ hE₃ hd => ?_
  have hle3 := hE₃.store
  have hlvF : st₁.s.lvl F = max (st₁.s.lvl D) (st₁.s.lvl B) := hlv
  have hd' : d = st₁.s.lvl F := by rw [hd, hle3.lvl _ (hE₂.lt hF1), hle2.lvl _ hF1]
  refine ok_bind _ (ok_open hS₃ ((hE₂.trans hE₃).lt hB1) ((hE₂.trans hE₃).lt hD1)
    (by rw [(hE₂.trans hE₃).store.lvl _ hB1, hd']; omega)
    (by rw [(hE₂.trans hE₃).store.lvl _ hD1, hd']; omega)) fun o st₄ hS₄ hE₄ ho => ?_
  have E4 := E2.trans (hE₃.trans hE₄)
  refine ok_bind _ (ih.whnf c o st₄ hS₄ (hx.ext E4) ho.1) fun F' st₅ hS₅ hE₅ hF' => ?_
  have E5 := E4.trans hE₅
  refine ok_weaken (ih.ulFields c F' k m' st₅ hS₅ (hx.ext E5) hF'.1 (hp.1.ext hS₂ (hE₃.trans (hE₄.trans hE₅))))
    fun p st₆ hS₆ hE₆ hp6 => ⟨hp6.1, fun h => ?_⟩
  have G := (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans hE₆))))
  have G4 := hE₄.trans (hE₅.trans hE₆)
  refine SemQ.tel_pi hM hS₆ (G.lt hF1) (by rw [G.store.nodes _ hF1]; exact hnd1) ?_ ?_
    (hF'.ext hS₅ hE₆ (hE₅.lt ho.1)) (hp6.2 h)
  · rcases hp.2 hbt with hP | hU
    · exact .inl (PropQ.ext hS₂ (hE₃.trans (hE₄.trans (hE₅.trans hE₆))) (hE₂.lt hD1) hP)
    · exact .inr (hU.ext hS₂ (hE₃.trans (hE₄.trans (hE₅.trans hE₆))))
  · rw [G.store.lvl _ hF1, ← hd']
    exact ho.mono hS₄.store (hE₅.trans hE₆).store ((hE₂.trans hE₃).trans hE₄ |>.lt hB1)
      ((hE₂.trans hE₃).trans hE₄ |>.lt hD1)


theorem ulStruct_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : UlStructOK env U cx (n + 1) := by
  intro c I m st hS hx hI hm
  rw [M.ulStruct.eq_2]
  have fail : ∀ st', StOK env U st' → st.Ext st' →
      Ok env U (pure (false, m) : M (Bool × Std.HashMap Nat Bool)) st'
        (fun r st' => MemoQ env U r.2 st' ∧ (r.1 = true → SemQ env U (ULv env U) I st')) :=
    fun st' h hE => ok_pure _ h ⟨hm.ext hS hE, fun h => absurd h Bool.false_ne_true⟩
  refine ok_bind _ (ok_spine hS hI) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, args⟩ := sp
  obtain ⟨-, hargs, -, hparts⟩ := hsp
  dsimp only at hargs hparts ⊢
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ _ => ?_
  have E2 := hE₁.trans hE₂
  repeat' (first | exact fail _ hS₂ E2 | split)
  rename_i nI ls hh _ k np nf hctor hnp
  refine ok_bind _ (ok_lvlOf hS₂) fun d st₃ hS₃ hE₃ hd => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ok_internN hS₃ (x := .fvar d I) (E3.lt hI)) fun x st₄ hS₄ hE₄ hxq => ?_
  have E4 := E3.trans hE₄
  refine ok_bind _ (ok_etaRule hM (c := c) hS₄ (hx.ext E4) (E4.lt hI) hxq.1) fun ro st₅ hS₅ hE₅ hη => ?_
  have E5 := E4.trans hE₅
  split
  rotate_left
  · exact fail _ hS₅ E5
  rename_i r
  have hr5 := (hη r rfl).1
  refine ok_bind _ (ok_spine hS₅ hr5) fun sp st₆ hS₆ hE₆ hsp => ?_
  obtain ⟨rh, rargs⟩ := sp
  obtain ⟨hrh, hrargs, htmR, -⟩ := hsp
  dsimp only at hrh hrargs htmR ⊢
  have E6 := E5.trans hE₆
  split
  · exact fail _ hS₆ E6
  rename_i hlen
  refine ok_bind _ (ok_internN hS₆ (x := .const _ _) trivial) fun kc st₇ hS₇ hE₇ hkc => ?_
  have L1 := hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))
  have hargs7 : ∀ a ∈ args, a < st₇.s.size := fun a ha => L1.lt (hargs a ha)
  refine ok_bind _ (ok_apps hS₇ hkc.1 hargs7) fun mk st₈ hS₈ hE₈ hmk => ?_
  have G68 := hE₇.trans hE₈
  have htake : ∀ a ∈ rargs.take np, a < st₈.s.size := fun a ha => G68.lt (hrargs a (List.mem_of_mem_take ha))
  refine ok_bind _ (ok_apps hS₈ (G68.lt hrh) htake) fun mk' st₉ hS₉ hE₉ hmk' => ?_
  split
  · exact fail _ hS₉ (E6.trans (G68.trans hE₉))
  rename_i heq
  have hmm : mk' = mk := by simpa using heq
  subst hmm
  have E9 := E6.trans (G68.trans hE₉)
  refine ok_bind _ (ih.infer c mk' st₉ hS₉ (hx.ext E9) hmk'.1) fun F st₁₀ hS₁₀ hE₁₀ hF => ?_
  refine ok_weaken (ih.ulFields c F _ m st₁₀ hS₁₀ (hx.ext (E9.trans hE₁₀)) hF.1 (hm.ext hS (E9.trans hE₁₀)))
    fun p st₁₁ hS₁₁ hE₁₁ hp => ⟨hp.1, fun hb => ?_⟩
  have H5 := hE₆.trans (G68.trans (hE₉.trans (hE₁₀.trans hE₁₁)))
  have H6 := G68.trans (hE₉.trans (hE₁₀.trans hE₁₁))
  have H8 := hE₉.trans (hE₁₀.trans hE₁₁)
  have H3 := hE₄.trans (hE₅.trans H5)
  have hI3 : I < st₃.s.size := E3.lt hI
  have hx4 := hxq.1
  refine SemQ.ulv_eta (rh := rh) hM hS₁₁ ((E9.trans (hE₁₀.trans hE₁₁)).lt hI) ?_
    (EtaQ.ext hS₅ H5 (E5.lt hI) (hE₅.lt hx4) hη) (fun L => ?_) (by simpa using hlen) (fun L => ?_) ?_
    (hF.ext hS₁₀ hE₁₁ (hE₁₀.lt hmk'.1)) (hp.2 hb)
  · rw [(hE₅.trans H5).store.nodes _ hx4, hxq.2.2, hd, H3.store.lvl _ hI3]; rfl
  · rw [H6.store.tm _ (hE₆.lt hr5), H6.store.foldl_tm hrh hrargs L 0, ← htmR L 0, Store.tmApps_eq']
  · rw [(hE₁₀.trans hE₁₁).store.tm _ hmk'.1, hmk'.2.1 L 0, Store.tmApps_eq', H8.store.foldl_tm (G68.lt hrh) htake]
  · intro h0
    have hI1 : I < st₁.s.size := hE₁.lt hI
    have h01 : st₁.s.rng I = 0 := by rw [← (L1.trans (hE₈.trans H8)).store.rng _ hI1]; exact h0
    have hpa : ∀ a ∈ h :: args, st₁.s.rng a = 0 ∧ st₁.s.FvFrom a [I] :=
      fun a ha => ⟨by have := (hparts a ha).1; omega, (hparts a ha).2⟩
    have hkc0 : st₇.s.rng kc = 0 := by rw [hS₇.store.r_eq kc _ hkc.2.2]; simp [Node.normLv, Node.range]
    have hkl0 : st₇.s.lvl kc = 0 := by rw [hS₇.store.lv_eq kc _ hkc.2.2]; simp [Node.normLv, Node.level]
    have hmr : st₈.s.rng mk' = 0 := Nat.le_zero.1 (hmk.2.2.1 0 (by omega) fun a ha => by
      rw [L1.store.rng _ (hargs a ha)]; exact Nat.le_of_eq (hpa a (List.mem_cons_of_mem _ ha)).1)
    have hmf : st₈.s.FvFrom mk' [I] := by
      apply Store.FvFrom.trans hmk.2.2.2
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact FvFrom.of_lvl0 hS₈.store (by rw [hE₈.store.lvl _ hkc.1]; exact hkl0) _
      · exact Store.FvFrom.le hS₁.store (L1.trans hE₈).store (hargs y hy) (by simp [hI1])
          (hpa y (List.mem_cons_of_mem _ hy)).2
    exact ⟨by rw [H8.store.rng _ hmk.1]; exact hmr,
      Store.FvFrom.le hS₈.store H8.store hmk.1 (by simp [(L1.trans hE₈).lt hI1]) hmf⟩

theorem unitLike_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : UnitLikeOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.unitLike.eq_2]
  refine ok_bind _ (ih.infer c t st hS hx ht) fun tT st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c tT st₁ hS₁ (hx.ext hE₁) hq₁.1) fun T st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ih.isUnitLike c T {} st₂ hS₂ (hx.ext E2) hq₂.1 MemoQ.empty) fun p st₃ hS₃ hE₃ hp => ?_
  have E3 := E2.trans hE₃
  split
  rotate_left
  · exact ok_pure _ hS₃ fun h => absurd h Bool.false_ne_true
  rename_i hb
  refine ok_bind _ (ih.infer c s st₃ hS₃ (hx.ext E3) (E3.lt hs)) fun sT st₄ hS₄ hE₄ hq₄ => ?_
  have E4 := E3.trans hE₄
  have hT4 : T < st₄.s.size := (hE₃.trans hE₄).lt hq₂.1
  refine ok_weaken (ih.defeq c T sT st₄ hS₄ (hx.ext E4) hT4 hq₄.1) fun b st₅ hS₅ hE₅ hq₅ => ?_
  intro hbt h0t h0s Γ0 l Γ' _ hft hfs hl hΓ hwt hws
  subst hbt
  have hsF := hS₅.store
  have q1 := hq₁.ext hS₁ (hE₂.trans (hE₃.trans (hE₄.trans hE₅))) (hE₁.lt ht)
  have q2 := hq₂.ext hS₂ (hE₃.trans (hE₄.trans hE₅)) (hE₂.lt hq₁.1)
  have q4 := hq₄.ext hS₄ hE₅ (hE₄.lt (E3.lt hs))
  have hU := (hp.2 (by simpa using hb)).ext hS₃ (hE₄.trans hE₅)
  obtain ⟨hrT, -, hfT, htT, hTw⟩ := Sgcheck.U.typed_whnf_hit hM hsF q1 q2 h0t hft hl hΓ hwt
  have hsS := InferQ.hit hsF q4 h0s hfs hl hΓ hws
  obtain ⟨hrsT, hfvsT, -⟩ := q4.2 h0s
  have hfsT := Store.Fits.sub hsF hfs hfvsT
  have hsTw : VExpr.WF env U Γ' ((st₅.s.tm sT Γ0.length 0).lift' l) :=
    let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hsS; ⟨_, h⟩
  have h6 := EqQ.hit hsF hq₅ hrT hrsT hfT hfsT hl hΓ hTw hsTw
  have hsT : env.HasType U Γ' ((st₅.s.tm s Γ0.length 0).lift' l) ((st₅.s.tm T Γ0.length 0).lift' l) :=
    hasType_of_red hM hΓ hsS fun _ => let ⟨_, h⟩ := h6; ⟨_, h.symm⟩
  have hv := SemQ.hit hsF hU hrT hfT hl hΓ (VEnv.IsDefEq.isType hM.ordered hΓ htT)
  have := hv Γ' .id hΓ (VEnv.Ctx.SubstEq.id hM.ordered hΓ) _ _ (by rw [VExpr.subst_id]; exact htT)
    (by rw [VExpr.subst_id]; exact hsT)
  exact ⟨_, this⟩

end

end Sgcheck.U
