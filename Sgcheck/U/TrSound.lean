module

public import Sgcheck.U.SoundNat
public import Sgcheck.U.Tr
public import Sgcheck.U.Block
public import Sgcheck.U.TypeOfMono
public import Examples.Checker.TrKB
public import Sgcheck.U.TrWeakK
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
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `TM.tr` is sound for `TrK` -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker VEnv
set_option maxErrors 5000

/-- `TrK` at the translator's parameters. -/
abbrev TrKt (kp : Soulgem.Spec.KProfile) (tcx : TCx) := TrK kp tcx.look tcx.kv tcx.genv tcx.recs tcx.Us tcx.Us.length

inductive TrP (kp : Soulgem.Spec.KProfile) (tcx : TCx) : Expr → VExpr → Prop where
  | bvar {i : Nat} : TrP kp tcx (.bvar i) (.bvar i)
  | leaf {e : Expr} {img : VExpr} : (∀ Γk Γ, TrKt kp tcx Γk Γ e img) → TrP kp tcx e img
  | app {f a : Expr} {f' a' : VExpr} : TrP kp tcx f f' → TrP kp tcx a a' → TrP kp tcx (.app f a) (.app f' a')
  | lam {x : Name} {t b : Expr} {bi : BinderInfo} {t' b' : VExpr} : TrP kp tcx t t' → TrP kp tcx b b' →
      TrP kp tcx (.lam x t b bi) (.lam t' b')
  | forallE {x : Name} {t b : Expr} {bi : BinderInfo} {t' b' : VExpr} : TrP kp tcx t t' → TrP kp tcx b b' →
      TrP kp tcx (.forallE x t b bi) (.forallE t' b')

inductive TCh (kp : Soulgem.Spec.KProfile) (tcx : TCx) (tc : Array (Nat × Nat × Nat)) (src : SStore) : Nat → Nat → List Expr → List VExpr → Prop where
  | zero : TCh kp tcx tc src 0 0 [] []
  | succ {t p sid c cp : Nat} {Γk : List Expr} {Γ : List VExpr} {img : VExpr} :
      tc[t]? = some (p, sid, c) → 0 < t → p < t → sid < src.size → TCh kp tcx tc src p cp Γk Γ →
      TrKt kp tcx Γk Γ (src.tm sid) img → TCh kp tcx tc src t c (src.tm sid :: Γk) (img :: Γ)

/-- What the projection functions' ids mean. -/
def FnKey (kp : Soulgem.Spec.KProfile) (tcx : TCx) (key : Name × Nat × Nat) (fn : VExpr) : Prop :=
  (key.2.2 = 0 ∧ ∃ st, siteOf kp tcx.kv.core tcx.recs key.1 = some st ∧ fn = st.fn kp key.2.1) ∨
  (key.2.2 = 1 ∧ ∃ s, siteOfAll kp tcx.kv.core tcx.recs key.1 = some (.inr s) ∧ fn = s.fn kp key.2.1)

/-- The translator's state means what it says. -/
structure TOK (kp : Soulgem.Spec.KProfile) (env : VEnv) (tcx : TCx) (ts : TSt) : Prop where
  hu : StOK env tcx.Us.length ts.u
  hx : CxOK env tcx.u ts.u
  hs : ts.src.Inv
  hlen : ts.tcG.size = ts.tc.size
  t0 : ts.tc[0]? = some (0, 0, 0) ∧ ts.tcG[0]? = some []
  ids : ∀ {k : Nat × Nat} {j : Nat}, ts.tcIds[k]? = some j → 0 < j
  tcSid : ∀ t, 0 < t → t < ts.tc.size → ∃ p sid c, ts.tc[t]? = some (p, sid, c) ∧ p < t ∧ sid < ts.src.size
  tcAll : ∀ t, t < ts.tc.size → ∃ c Γk Γ, TCh kp tcx ts.tc ts.src t c Γk Γ
  tcG : ∀ {t c Γk Γ}, TCh kp tcx ts.tc ts.src t c Γk Γ → ts.tcG[t]? = some Γk
  ctx : ∀ {t c Γk Γ}, TCh kp tcx ts.tc ts.src t c Γk Γ →
    CtxOfQ env tcx.Us.length Γ (TM.tcXs ts.tc t) ts.u ∧ ∀ A ∈ Γ, LevelsWF tcx.Us.length A
  memoT : ∀ {t e j : Nat}, ts.memo[((t, e) : Nat × Nat)]? = some j → t < ts.tc.size
  memo : ∀ {t e j : Nat}, ts.memo[((t, e) : Nat × Nat)]? = some j → ∀ {c Γk Γ}, TCh kp tcx ts.tc ts.src t c Γk Γ →
    e < ts.src.size ∧ ∃ img, TrKt kp tcx Γk Γ (ts.src.tm e) img ∧ ImgAt ts.u.s Γ j (normLvE img) ∧
      LevelsWF tcx.Us.length img
  fns : ∀ {key j}, ts.fns[key]? = some j → j < ts.u.s.size ∧ ts.u.s.lvl j = 0 ∧
    ∃ fn, (∀ L k, ts.u.s.tm j L k = normLvE fn) ∧ FnKey kp tcx key fn
  pm : ∀ {e j : Nat}, ts.pm[e]? = some j → e < ts.src.size ∧ j < ts.u.s.size ∧
    ts.u.s.lvl j = 0 ∧ ∃ img, TrP kp tcx (ts.src.tm e) img ∧ (∀ L k, ts.u.s.tm j L k = normLvE img) ∧
      LevelsWF tcx.Us.length img
  hle : EnvLE tcx.env tcx.genv
  low : MemoW ts.src ts.lowM
  cl : tcx.cl = true → LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed kp tcx.kv.core tcx.recs

/-- `ts'` extends `ts`: the checker's state and the source store grow, translation contexts are kept. -/
structure TExt (ts ts' : TSt) : Prop where
  u : ts.u.Ext ts'.u
  src : SStore.Ext ts.src ts'.src
  tc : ts.tc.size ≤ ts'.tc.size ∧ ∀ i, i < ts.tc.size → ts'.tc[i]? = ts.tc[i]?
  tcG : ts.tcG.size ≤ ts'.tcG.size ∧ ∀ i, i < ts.tcG.size → ts'.tcG[i]? = ts.tcG[i]?

theorem TExt.refl (ts : TSt) : TExt ts ts :=
  ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩

theorem TExt.trans {a b c : TSt} (h₁ : TExt a b) (h₂ : TExt b c) : TExt a c :=
  ⟨h₁.u.trans h₂.u, h₁.src.trans h₂.src,
    ⟨Nat.le_trans h₁.tc.1 h₂.tc.1, fun i hi => (h₂.tc.2 i (Nat.lt_of_lt_of_le hi h₁.tc.1)).trans (h₁.tc.2 i hi)⟩,
    ⟨Nat.le_trans h₁.tcG.1 h₂.tcG.1, fun i hi => (h₂.tcG.2 i (Nat.lt_of_lt_of_le hi h₁.tcG.1)).trans (h₁.tcG.2 i hi)⟩⟩

/-- A successful run of `m` from `ts` keeps the state's meaning and extends it, and meets `Q`. -/
def TOk (kp : Soulgem.Spec.KProfile) (env : VEnv) (tcx : TCx) {α : Type} (m : TM α) (ts : TSt) (Q : α → TSt → Prop) : Prop :=
  ∀ a ts', m ts = .ok a ts' → TOK kp env tcx ts' ∧ TExt ts ts' ∧ Q a ts'

section
variable {env : VEnv} {tcx : TCx}

theorem tok_throw {kp : Soulgem.Spec.KProfile} {α : Type} (e : String) (ts : TSt) (Q : α → TSt → Prop) : TOk kp env tcx (throw e) ts Q := by
  intro a ts' h; cases h

theorem tok_pure {kp : Soulgem.Spec.KProfile} {α : Type} {ts : TSt} {Q : α → TSt → Prop} (a : α) (hT : TOK kp env tcx ts) (hQ : Q a ts) :
    TOk kp env tcx (pure a) ts Q := by
  intro a' ts' h; cases h; exact ⟨hT, .refl _, hQ⟩

theorem tok_bind {kp : Soulgem.Spec.KProfile} {α β : Type} {ts : TSt} {m : TM α} {f : α → TM β} {Q : β → TSt → Prop} (P : α → TSt → Prop)
    (hm : TOk kp env tcx m ts P)
    (hf : ∀ a ts', TOK kp env tcx ts' → TExt ts ts' → P a ts' → TOk kp env tcx (f a) ts' Q) :
    TOk kp env tcx (m >>= f) ts Q := by
  intro b ts'' h
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a ts' hma
    obtain ⟨hT', hE', hP'⟩ := hm a ts' hma
    obtain ⟨hT'', hE'', hQ''⟩ := hf a ts' hT' hE' hP' b ts'' h
    exact ⟨hT'', hE'.trans hE'', hQ''⟩
  · cases h

theorem tok_weaken {kp : Soulgem.Spec.KProfile} {α : Type} {ts : TSt} {m : TM α} {P Q : α → TSt → Prop} (hm : TOk kp env tcx m ts P)
    (hPQ : ∀ a ts', TOK kp env tcx ts' → TExt ts ts' → P a ts' → Q a ts') : TOk kp env tcx m ts Q :=
  fun a ts' h => let ⟨h1, h2, h3⟩ := hm a ts' h; ⟨h1, h2, hPQ a ts' h1 h2 h3⟩

theorem tok_get {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) : TOk kp env tcx (get : TM TSt) ts (fun a ts' => a = ts ∧ ts' = ts) := by
  intro a ts' h
  have : (get : TM TSt) ts = .ok ts ts := rfl
  rw [this] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem TCh.ext' {kp : Soulgem.Spec.KProfile} {tc tc' : Array (Nat × Nat × Nat)} {src src' : SStore} {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (h : TCh kp tcx tc src t c Γk Γ) (htc : ∀ i, i < tc.size → tc'[i]? = tc[i]?)
    (hE : SStore.Ext src src') : TCh kp tcx tc' src' t c Γk Γ := by
  induction h with
  | zero => exact .zero
  | succ htc0 ht hp hsid hch hTr ih =>
    rename_i t p sid c cp Γk Γ img
    have hlt : t < tc.size := (Array.getElem?_eq_some_iff.1 htc0).1
    have e := hE.tm hsid
    have h := TCh.succ (tc := tc') (src := src') ((htc t hlt).trans htc0) ht hp
      (Nat.lt_of_lt_of_le hsid hE.size) ih (img := img) (by rw [e]; exact hTr)
    rwa [e] at h

theorem TCh.ext {kp : Soulgem.Spec.KProfile} {ts ts' : TSt} {t c : Nat} {Γk : List Expr} {Γ : List VExpr} (h : TCh kp tcx ts.tc ts.src t c Γk Γ)
    (hE : TExt ts ts') : TCh kp tcx ts'.tc ts'.src t c Γk Γ :=
  h.ext' hE.tc.2 hE.src

theorem TCh.tc_get {kp : Soulgem.Spec.KProfile} {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (ht0 : tc[0]? = some (0, 0, 0)) (h : TCh kp tcx tc src t c Γk Γ) : ∃ p sid, tc[t]? = some (p, sid, c) := by
  cases h with
  | zero => exact ⟨0, 0, ht0⟩
  | succ htc => exact ⟨_, _, htc⟩

theorem TCh.restrict {kp : Soulgem.Spec.KProfile} {tc tc' : Array (Nat × Nat × Nat)} {src src' : SStore} {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (h : TCh kp tcx tc' src' t c Γk Γ) (hlt : t < tc.size) (htc : ∀ i, i < tc.size → tc'[i]? = tc[i]?)
    (hsid : ∀ i, 0 < i → i < tc.size → ∃ p sid c, tc[i]? = some (p, sid, c) ∧ p < i ∧ sid < src.size)
    (hE : SStore.Ext src src') : TCh kp tcx tc src t c Γk Γ := by
  induction h with
  | zero => exact .zero
  | succ htc' ht hp hsid' hch hTr ih =>
    rename_i t p sid c cp Γk Γ img
    have e1 := htc t hlt
    obtain ⟨p1, sid1, c1, h1, hp1, hs1⟩ := hsid t ht hlt
    rw [htc'] at e1
    rw [h1] at e1
    cases e1
    have e := hE.tm hs1
    have h := TCh.succ (tc := tc) (src := src) h1 ht hp hs1 (ih (Nat.lt_trans hp hlt)) (img := img)
      (by rw [← e]; exact hTr)
    rwa [← e] at h
theorem TCh.lt {kp : Soulgem.Spec.KProfile} {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (ht0 : tc[0]? = some (0, 0, 0)) (h : TCh kp tcx tc src t c Γk Γ) : t < tc.size := by
  obtain ⟨p, sid, h1⟩ := h.tc_get ht0
  exact (Array.getElem?_eq_some_iff.1 h1).1

theorem TOK.ofU {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {st : St} (hS : StOK env tcx.Us.length st) (hE : ts.u.Ext st) :
    TOK kp env tcx { ts with u := st } where
  hu := hS
  hle := hT.hle
  low := hT.low
  cl := hT.cl
  hx := hT.hx.ext hE
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids h := hT.ids h
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG h := hT.tcG h
  ctx h := ⟨(hT.ctx h).1.ext hT.hu hE, (hT.ctx h).2⟩
  memoT hm := hT.memoT hm
  memo {t e j} hm {c Γk Γ} hch := by
    obtain ⟨h1, img, h3, h4, h5⟩ := hT.memo hm hch
    exact ⟨h1, img, h3, h4.le hT.hu.store hE.store, h5⟩
  fns {key j} hf := by
    obtain ⟨h1, h0, fn, h2, h3⟩ := hT.fns hf
    exact ⟨Nat.lt_of_lt_of_le h1 hE.store.size, (hE.store.lvl _ h1).trans h0, fn,
      fun L k => by rw [hE.store.tm _ h1]; exact h2 L k, h3⟩
  pm {e j} hp := by
    obtain ⟨h1, h2, h0, img, h3, h4, h5⟩ := hT.pm hp
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hE.store.size, (hE.store.lvl _ h2).trans h0, img, h3,
      fun L k => by rw [hE.store.tm _ h2]; exact h4 L k, h5⟩

theorem TOK.ofSrc {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {s : SStore} (hs : s.Inv) (hE : SStore.Ext ts.src s) :
    TOK kp env tcx { ts with src := s } where
  hu := hT.hu
  hle := hT.hle
  low := MemoW.ext hT.low hE
  cl := hT.cl
  hx := hT.hx
  hs := hs
  hlen := hT.hlen
  t0 := hT.t0
  ids h := hT.ids h
  tcSid t h0 hlt := by
    obtain ⟨p, sid, c, h1, h2, h3⟩ := hT.tcSid t h0 hlt
    exact ⟨p, sid, c, h1, h2, Nat.lt_of_lt_of_le h3 hE.size⟩
  tcAll t ht := by
    obtain ⟨c, Γk, Γ, h⟩ := hT.tcAll t ht
    exact ⟨c, Γk, Γ, h.ext' (fun _ _ => rfl) hE⟩
  tcG {t c Γk Γ} h := hT.tcG (h.restrict (tc := ts.tc) (src := ts.src) (h.lt hT.t0.1) (fun _ _ => rfl) hT.tcSid hE)
  ctx {t c Γk Γ} h := hT.ctx (h.restrict (tc := ts.tc) (src := ts.src) (h.lt hT.t0.1) (fun _ _ => rfl) hT.tcSid hE)
  memoT hm := hT.memoT hm
  memo {t e j} hm {c Γk Γ} hch := by
    have hch' := hch.restrict (tc := ts.tc) (src := ts.src) (hch.lt hT.t0.1) (fun _ _ => rfl) hT.tcSid hE
    obtain ⟨h1, img, h3, h4, h5⟩ := hT.memo hm hch'
    exact ⟨Nat.lt_of_lt_of_le h1 hE.size, img, by rw [hE.tm h1]; exact h3, h4, h5⟩
  fns hf := hT.fns hf
  pm {e j} hp := by
    obtain ⟨h1, h2, h0, img, h3, h4, h5⟩ := hT.pm hp
    exact ⟨Nat.lt_of_lt_of_le h1 hE.size, h2, h0, img, by rw [hE.tm h1]; exact h3, h4, h5⟩

theorem tok_u {kp : Soulgem.Spec.KProfile} {α : Type} {ts : TSt} {m : M α} {P : α → St → Prop} (hT : TOK kp env tcx ts)
    (hm : Ok env tcx.Us.length m ts.u P) :
    TOk kp env tcx (TM.u m) ts (fun a ts' => ∃ st, ts' = { ts with u := st } ∧ ts.u.Ext st ∧ P a st) := by
  intro a ts' h
  simp only [TM.u] at h
  split at h
  · rename_i a1 s hm'
    cases h
    obtain ⟨hS, hE, hP⟩ := hm _ _ hm'
    exact ⟨hT.ofU hS hE, ⟨hE, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
      s, rfl, hE, hP⟩
  · cases h

theorem TCh.unique {kp : Soulgem.Spec.KProfile} {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (h : TCh kp tcx tc src t c Γk Γ) :
    ∀ {c' : Nat} {Γk' : List Expr} {Γ' : List VExpr}, TCh kp tcx tc src t c' Γk' Γ' → c = c' ∧ Γk = Γk' ∧ Γ = Γ' := by
  induction h with
  | zero =>
    intro c' Γk' Γ' h2
    cases h2 with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ _ ht => exact absurd ht (Nat.lt_irrefl _)
  | succ htc ht hp hsid hch hTr ih =>
    intro c' Γk' Γ' h2
    cases h2 with
    | zero => exact absurd ht (Nat.lt_irrefl _)
    | succ htc' ht' hp' hsid' hch' hTr' =>
      rw [htc] at htc'; cases htc'
      obtain ⟨rfl, rfl, rfl⟩ := ih hch'
      have := trK_functional hTr hTr'
      subst this
      exact ⟨rfl, rfl, rfl⟩

theorem TCh.length_eq {kp : Soulgem.Spec.KProfile} {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (h : TCh kp tcx tc src t c Γk Γ) : Γk.length = Γ.length := by
  induction h with
  | zero => rfl
  | succ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem tok_onSrc {kp : Soulgem.Spec.KProfile} {α : Type} {ts : TSt} {f : SStore → α × SStore} {Q : α → SStore → Prop} (hT : TOK kp env tcx ts)
    (hf : (f ts.src).2.Inv ∧ SStore.Ext ts.src (f ts.src).2 ∧ Q (f ts.src).1 (f ts.src).2) :
    TOk kp env tcx (TM.onSrc f) ts (fun a ts' => ts' = { ts with src := (f ts.src).2 } ∧ Q a (f ts.src).2) := by
  intro a ts' h
  have e : TM.onSrc f ts = .ok (f ts.src).1 { ts with src := (f ts.src).2 } := rfl
  rw [e] at h; cases h
  exact ⟨hT.ofSrc hf.1 hf.2.1, ⟨.refl _, hf.2.1, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
    rfl, hf.2.2⟩

theorem tok_srcE {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) (i : Nat) :
    TOk kp env tcx (TM.srcE i) ts (fun e ts' => e = ts.src.tm i ∧ ts' = ts) := by
  unfold TM.srcE
  refine tok_bind _ (tok_get hT) ?_
  rintro s ts1 hT1 - ⟨rfl, rfl⟩
  cases ho : ts1.src.exprOf i with
  | some e => exact tok_pure _ hT1 ⟨(SStore.exprOf_tm hT1.hs ho).symm, rfl⟩
  | none => exact tok_throw _ _ _

theorem TOK.setAux {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) (x : Std.HashMap Nat Nat) (y : Std.HashSet Nat) :
    TOK kp env tcx { ts with msk := x, pn := y } where
  hu := hT.hu
  hle := hT.hle
  low := hT.low
  cl := hT.cl
  hx := hT.hx
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids := hT.ids
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG := hT.tcG
  ctx := hT.ctx
  memoT := hT.memoT
  memo := hT.memo
  fns := hT.fns
  pm := hT.pm

theorem TOK.setLow {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {l : Std.HashMap (Nat × Nat × Nat) Nat}
    (hl : MemoW ts.src l) : TOK kp env tcx { ts with lowM := l } where
  hu := hT.hu
  hle := hT.hle
  low := hl
  cl := hT.cl
  hx := hT.hx
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids := hT.ids
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG := hT.tcG
  ctx := hT.ctx
  memoT := hT.memoT
  memo := hT.memo
  fns := hT.fns
  pm := hT.pm

theorem TExt.aux (ts : TSt) (x : Std.HashMap Nat Nat) (y : Std.HashSet Nat) :
    TExt ts { ts with msk := x, pn := y } :=
  ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩

theorem tok_ucx {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) :
    TOk kp env tcx (TM.ucx t) ts (fun a ts' => a = c ∧ ts' = ts) := by
  obtain ⟨p, sid, h1⟩ := hch.tc_get hT.t0.1
  intro a ts' h
  have e : TM.ucx t ts = .ok c ts := by
    simp only [TM.ucx, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h1]; rfl
  rw [e] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem tok_gk {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) :
    TOk kp env tcx (TM.gk t) ts (fun a ts' => a = Γk ∧ ts' = ts) := by
  intro a ts' h
  have e : TM.gk t ts = .ok Γk ts := by
    simp only [TM.gk, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hT.tcG hch]; rfl
  rw [e] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem tok_xsOf {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) (t : Nat) :
    TOk kp env tcx (TM.xsOf t) ts (fun a ts' => a = TM.tcXs ts.tc t ∧ ts' = ts) := by
  intro a ts' h
  have e : TM.xsOf t ts = .ok (TM.tcXs ts.tc t) ts := rfl
  rw [e] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem tok_snode {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {e : Nat} {x : SNode} (h1 : ts.src.nodes[e]? = some x) :
    TOk kp env tcx (TM.snode e) ts (fun a ts' => a = x ∧ ts' = ts) := by
  intro a ts' h
  have e' : TM.snode e ts = .ok x ts := by
    simp only [TM.snode, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h1]; rfl
  rw [e'] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩
/-- The state `addCtx` produces. -/
def ctxState (ts : TSt) (t sid c : Nat) (g : List Expr) : TSt :=
  { ts with
    tc := ts.tc.push (t, sid, c)
    tcIds := ts.tcIds.insert (t, sid) ts.tc.size
    tcG := ts.tcG.push g }

/-! ### Context variables of a translation context (`TM.tcXs`) -/

theorem TExt.lt {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.u.s.size) : i < ts'.u.s.size :=
  Nat.lt_of_lt_of_le hi h.u.store.size

theorem TExt.tm {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.u.s.size) :
    ts'.u.s.tm i = ts.u.s.tm i := h.u.store.tm i hi

theorem TExt.srcLt {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.src.size) : i < ts'.src.size :=
  Nat.lt_of_lt_of_le hi h.src.size

theorem TExt.srcTm {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.src.size) :
    ts'.src.tm i = ts.src.tm i := h.src.tm hi

theorem tcXs_go_acc (tc : Array (Nat × Nat × Nat)) : ∀ (f t : Nat) (acc : Array Nat),
    TM.tcXs.go tc f t acc = acc ++ TM.tcXs.go tc f t #[]
  | 0, _, acc => by simp [TM.tcXs.go]
  | f + 1, t, acc => by
    simp only [TM.tcXs.go]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, if_false]
      cases hc : tc[t]? with
      | none => simp
      | some q =>
        obtain ⟨p, s, x⟩ := q
        by_cases hp : p < t
        · simp only [hp, if_true]
          rw [tcXs_go_acc tc f p (acc.push x), tcXs_go_acc tc f p (#[].push x)]
          simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
        · simp [hp]

theorem tcXs_go_fuel (tc : Array (Nat × Nat × Nat)) (t : Nat) :
    ∀ (f f' : Nat) (acc : Array Nat), t ≤ f → t ≤ f' → TM.tcXs.go tc f t acc = TM.tcXs.go tc f' t acc := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro f f' acc hf hf'
  by_cases ht : t = 0
  · subst ht; cases f <;> cases f' <;> simp [TM.tcXs.go]
  · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    simp only [TM.tcXs.go, ht, if_false]
    cases hc : tc[t]? with
    | none => rfl
    | some q =>
      obtain ⟨p, s, x⟩ := q
      by_cases hp : p < t
      · simp only [hp, if_true]; exact ih p hp g g' _ (by omega) (by omega)
      · simp [hp]

theorem tcXs_go_congr {tc tc' : Array (Nat × Nat × Nat)} : ∀ (f t : Nat) (acc : Array Nat),
    (∀ i, i ≤ t → tc'[i]? = tc[i]?) → TM.tcXs.go tc' f t acc = TM.tcXs.go tc f t acc
  | 0, _, _, _ => rfl
  | f + 1, t, acc, h => by
    simp only [TM.tcXs.go, h t (Nat.le_refl t)]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, if_false]
      cases hc : tc[t]? with
      | none => rfl
      | some q =>
        obtain ⟨p, s, x⟩ := q
        by_cases hp : p < t
        · simp only [hp, if_true]; exact tcXs_go_congr f p _ fun i hi => h i (by omega)
        · simp [hp]

theorem tcXs_succ {tc : Array (Nat × Nat × Nat)} {t p sid x : Nat} (h : tc[t]? = some (p, sid, x)) (ht : 0 < t)
    (hp : p < t) : TM.tcXs tc t = #[x] ++ TM.tcXs tc p := by
  have hlt : t < tc.size := (Array.getElem?_eq_some_iff.1 h).1
  unfold TM.tcXs
  obtain ⟨g, hg⟩ : ∃ g, tc.size = g + 1 := ⟨tc.size - 1, by omega⟩
  have step : TM.tcXs.go tc (g + 1) t #[] = TM.tcXs.go tc g p (#[].push x) := by
    simp only [TM.tcXs.go, Nat.ne_of_gt ht, ite_false, h, hp, ite_true]
  rw [hg, step, tcXs_go_acc, tcXs_go_fuel tc p g (g + 1) _ (by omega) (by omega)]
  simp

theorem tcXs_push {tc : Array (Nat × Nat × Nat)} (e : Nat × Nat × Nat) {t : Nat} (ht : t < tc.size) :
    TM.tcXs (tc.push e) t = TM.tcXs tc t := by
  unfold TM.tcXs
  rw [tcXs_go_congr (tc := tc) _ _ _ fun i hi => by
      rw [Array.getElem?_push]; simp only [Nat.ne_of_lt (Nat.lt_of_le_of_lt hi ht), ite_false],
    Array.size_push, tcXs_go_fuel tc t (tc.size + 1) tc.size _ (by omega) (by omega)]


theorem TOK.addCtx {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c0 Γk Γ) {sid x a : Nat} {iE : VExpr} {g : List Expr}
    (hsid : sid < ts.src.size) (hg : g = ts.src.tm sid :: Γk) (hx : ts.u.s.nodes[x]? = some (.fvar Γ.length a))
    (ha : ImgAt ts.u.s Γ a (normLvE iE))
    (hon : OnCtx (normLvE iE :: Γ.map normLvE) (env.IsType tcx.Us.length)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt kp tcx Γk Γ (ts.src.tm sid) iE) :
    TOK kp env tcx (ctxState ts t sid x g) ∧
    TCh kp tcx (ts.tc.push (t, sid, x)) ts.src ts.tc.size x (ts.src.tm sid :: Γk) (iE :: Γ) := by
  have hlt : t < ts.tc.size := hch.lt hT.t0.1
  have hpos : 0 < ts.tc.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hold : ∀ i, i < ts.tc.size → (ts.tc.push (t, sid, x))[i]? = ts.tc[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  have holdG : ∀ i, i < ts.tc.size → (ts.tcG.push g)[i]? = ts.tcG[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [hT.hlen, Nat.ne_of_lt hi, ite_false]
  have hnew : (ts.tc.push (t, sid, x))[ts.tc.size]? = some (t, sid, x) := by
    simp only [Array.getElem?_push, ite_true]
  have hnewG : (ts.tcG.push g)[ts.tc.size]? = some g := by
    simp only [Array.getElem?_push, hT.hlen, ite_true]
  have hch' : TCh kp tcx (ts.tc.push (t, sid, x)) ts.src t c0 Γk Γ := hch.ext' hold (.refl _)
  have hnch : TCh kp tcx (ts.tc.push (t, sid, x)) ts.src ts.tc.size x (ts.src.tm sid :: Γk) (iE :: Γ) :=
    .succ hnew hpos hlt hsid hch' hTr
  have hres : ∀ {t' c' Γk' Γ'}, TCh kp tcx (ts.tc.push (t, sid, x)) ts.src t' c' Γk' Γ' → t' < ts.tc.size →
      TCh kp tcx ts.tc ts.src t' c' Γk' Γ' := fun h hl =>
    h.restrict (tc := ts.tc) (src := ts.src) hl hold hT.tcSid (.refl _)
  have hlast : ∀ {c' Γk' Γ'}, TCh kp tcx (ts.tc.push (t, sid, x)) ts.src ts.tc.size c' Γk' Γ' →
      c' = x ∧ Γk' = ts.src.tm sid :: Γk ∧ Γ' = iE :: Γ := fun h => h.unique hnch
  have hsz : (ts.tc.push (t, sid, x)).size = ts.tc.size + 1 := by simp
  refine ⟨?_, hnch⟩
  unfold ctxState
  exact {
    hu := hT.hu
    hle := hT.hle
    low := hT.low
    cl := hT.cl
    hx := hT.hx
    hs := hT.hs
    hlen := by dsimp only; simp only [Array.size_push, hT.hlen]
    t0 := ⟨by dsimp only; rw [hold 0 hpos]; exact hT.t0.1, by dsimp only; rw [holdG 0 hpos]; exact hT.t0.2⟩
    ids := fun {k j} hk => by
      simp only [Std.HashMap.getElem?_insert] at hk
      split at hk
      · cases hk; exact hpos
      · exact hT.ids hk
    tcSid := fun t' h0 hl => by
      simp only [hsz] at hl
      by_cases hlo : t' < ts.tc.size
      · obtain ⟨p, s, c', h1, h2, h3⟩ := hT.tcSid t' h0 hlo
        exact ⟨p, s, c', by rw [hold t' hlo]; exact h1, h2, h3⟩
      · have : t' = ts.tc.size := by omega
        subst this
        exact ⟨t, sid, x, hnew, hlt, hsid⟩
    tcAll := fun t' ht' => by
      simp only [hsz] at ht'
      by_cases hlo : t' < ts.tc.size
      · obtain ⟨c', Γk', Γ', h⟩ := hT.tcAll t' hlo
        exact ⟨c', Γk', Γ', h.ext' hold (.refl _)⟩
      · have : t' = ts.tc.size := by omega
        subst this
        exact ⟨x, _, _, hnch⟩
    tcG := fun {t' c' Γk' Γ'} h => by
      by_cases hlo : t' < ts.tc.size
      · rw [holdG t' hlo]; exact hT.tcG (hres h hlo)
      · have hl : t' < ts.tc.size + 1 := by rw [← hsz]; exact h.lt (by rw [hold 0 hpos]; exact hT.t0.1)
        have : t' = ts.tc.size := by omega
        subst this
        obtain ⟨-, rfl, -⟩ := hlast h
        rw [hnewG, hg]
    ctx := fun {t' c' Γk' Γ'} h => by
      dsimp only
      by_cases hlo : t' < ts.tc.size
      · rw [tcXs_push _ hlo]; exact hT.ctx (hres h hlo)
      · have hl : t' < ts.tc.size + 1 := by rw [← hsz]; exact h.lt (by rw [hold 0 hpos]; exact hT.t0.1)
        have : t' = ts.tc.size := by omega
        subst this
        obtain ⟨rfl, -, rfl⟩ := hlast h
        rw [tcXs_succ hnew hpos hlt, tcXs_push _ hlt]
        obtain ⟨hq, hl⟩ := hT.ctx hch
        refine ⟨CtxOfQ.cons hT.hu.store hq hx ha.1 ha.2.2.1 ha.2.2.2 hon, ?_⟩
        intro A hA
        rcases List.mem_cons.1 hA with rfl | hA
        · exact hwf
        · exact hl A hA
    memoT := fun {t' e j} hm => by simp only [hsz]; exact Nat.lt_succ_of_lt (hT.memoT hm)
    memo := fun {t' e j} hm {c' Γk' Γ'} h => hT.memo hm (hres h (hT.memoT hm))
    fns := fun hf => hT.fns hf
    pm := fun hp => hT.pm hp }

theorem tok_addCtx {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c0 Γk Γ) {sid x a : Nat} {iE : VExpr} {g : List Expr}
    (hsid : sid < ts.src.size) (hg : g = ts.src.tm sid :: Γk) (hx : ts.u.s.nodes[x]? = some (.fvar Γ.length a))
    (ha : ImgAt ts.u.s Γ a (normLvE iE))
    (hon : OnCtx (normLvE iE :: Γ.map normLvE) (env.IsType tcx.Us.length)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt kp tcx Γk Γ (ts.src.tm sid) iE) :
    TOk kp env tcx (TM.addCtx t sid x g) ts (fun a ts' => a = ts.tc.size ∧
      TCh kp tcx ts'.tc ts'.src a x (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  intro a' ts' h
  have e : TM.addCtx t sid x g ts = .ok ts.tc.size (ctxState ts t sid x g) := rfl
  rw [e] at h; cases h
  obtain ⟨hn, hnch⟩ := hT.addCtx hch hsid hg hx ha hon hwf hTr
  have hold : ∀ i, i < ts.tc.size → (ts.tc.push (t, sid, x))[i]? = ts.tc[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  have holdG : ∀ i, i < ts.tcG.size → (ts.tcG.push g)[i]? = ts.tcG[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  exact ⟨hn, ⟨.refl _, .refl _, ⟨by simp only [ctxState, Array.size_push]; omega, hold⟩,
    ⟨by simp only [ctxState, Array.size_push]; omega, holdG⟩⟩, rfl, hnch⟩

theorem tok_tdepth {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) : TOk kp env tcx (TM.tdepth t) ts (fun d _ => d = Γ.length) := by
  unfold TM.tdepth
  by_cases ht : t = 0
  · subst ht
    have hΓ : Γ = [] := by cases hch with | zero => rfl | succ _ h => exact absurd h (Nat.lt_irrefl _)
    simp only [if_true]
    exact tok_pure 0 hT (by rw [hΓ]; rfl)
  · simp only [ht, if_false]
    refine tok_bind _ (tok_ucx hT hch) ?_
    rintro c' ts1 hT1 _ ⟨rfl, rfl⟩
    refine tok_bind _ (tok_u hT (ok_node hT.hu)) ?_
    rintro y ts2 hT2 _ ⟨st, rfl, hEu, hy⟩
    split
    · rename_i l A
      refine tok_pure _ hT2 ?_
      cases hch with
      | zero => exact absurd rfl ht
      | succ htc ht' hp hsid hpar hTr =>
        rename_i p sid cp Γk0 Γ0 img
        have hxs := tcXs_succ htc ht' hp
        obtain ⟨⟨-, hmem, hrd, -⟩, -⟩ := hT.ctx (TCh.succ htc ht' hp hsid hpar hTr)
        have hc0 := hrd 0 (by rw [hxs]; simp; omega)
        obtain ⟨hcl, -, hcf⟩ := hmem c' (by rw [hxs]; simp)
        simp only [hxs, List.length_cons] at hc0
        rw [show (#[c'] ++ TM.tcXs ts1.tc p)[0]'(by simp; omega) = c' by simp] at hc0
        have hy0 : ts1.u.s.nodes[c']? = some (.fvar l A) := by rw [← hEu.store.nodes c' hcl]; exact hy
        rw [Store.tm_node hT.hu.store hy0] at hc0
        simp only [Node.denote, VExpr.bvar.injEq] at hc0
        have hlv := hT.hu.store.lv_eq c' _ hy0
        have hf := hcf.1
        simp only [Node.level, List.length_map, List.length_cons] at hlv hf
        simp only [List.length_cons]
        omega
    · exact tok_throw _ _ _

theorem tok_pushNew {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c0 Γk Γ) {sid img : Nat} {iE : VExpr} (hsid : sid < ts.src.size)
    (hit : ImgAt ts.u.s Γ img (normLvE iE)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt kp tcx Γk Γ (ts.src.tm sid) iE) (hty : env.IsType tcx.Us.length (Γ.map normLvE) (normLvE iE)) :
    TOk kp env tcx (TM.pushNew t sid img) ts (fun a ts' => ∃ c', TCh kp tcx ts'.tc ts'.src a c' (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  unfold TM.pushNew
  refine tok_bind _ (tok_tdepth hT hch) ?_
  rintro d ts1 hT1 hE1 rfl
  refine tok_bind _ (tok_u hT1 (ok_internN hT1.hu (x := .fvar Γ.length img) (hE1.lt hit.1))) ?_
  rintro x ts2 hT2 hE2 ⟨st, rfl, hEu, -, -, hn⟩
  refine tok_bind _ (tok_srcE hT2 sid) ?_
  rintro e ts3 hT3 hE3 ⟨rfl, rfl⟩
  refine tok_bind _ (tok_get hT3) ?_
  rintro s4 ts4 hT4 hE4 ⟨rfl, rfl⟩
  have hch1 := hch.ext hE1
  have hg : ({ ts1 with u := st } : TSt).tcG[t]?.getD [] = Γk := by
    show ts1.tcG[t]?.getD [] = Γk
    rw [hT1.tcG hch1]; rfl
  rw [hg]
  have hit2 : ImgAt st.s Γ img (normLvE iE) := hit.le hT.hu.store (hE1.u.trans hEu).store
  have hs1 : ts1.src.tm sid = ts.src.tm sid := hE1.srcTm hsid
  refine tok_weaken (tok_addCtx (ts := { ts1 with u := st }) hT2 (c0 := c0) (Γk := Γk) (Γ := Γ)
    (iE := iE) hch1 (sid := sid) (x := x) (g := ts1.src.tm sid :: Γk) (hE1.srcLt hsid) rfl hn hit2
    ⟨(hT.ctx hch).1.2.2.2, hty⟩ hwf (by show TrKt kp tcx Γk Γ (ts1.src.tm sid) iE; rw [hs1]; exact hTr)) ?_
  rintro a ts' - - ⟨-, h⟩
  exact ⟨x, by simpa only [hs1] using h⟩

theorem tok_pushT {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c0 Γk Γ) {sid img : Nat} {iE : VExpr} (hsid : sid < ts.src.size)
    (hit : ImgAt ts.u.s Γ img (normLvE iE)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt kp tcx Γk Γ (ts.src.tm sid) iE) (hty : env.IsType tcx.Us.length (Γ.map normLvE) (normLvE iE)) :
    TOk kp env tcx (TM.pushT t sid img) ts (fun a ts' => ∃ c', TCh kp tcx ts'.tc ts'.src a c' (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  unfold TM.pushT
  refine tok_bind _ (tok_get hT) ?_
  rintro st ts1 hT1 hE1 ⟨rfl, rfl⟩
  have hnew := tok_pushNew hT1 hch hsid hit hwf hTr hty
  split
  · rename_i j hj
    split
    · rename_i hjl
      dsimp only
      split
      · rename_i hmatch
        refine tok_pure j hT1 ?_
        have hj0 := hT1.ids hj
        have hjt : ts1.tc[j]? = some (t, sid, (ts1.tc[j]'hjl).2.2) := by
          rw [Array.getElem?_eq_getElem hjl]
          exact congrArg some (Prod.ext hmatch.1 (Prod.ext hmatch.2 rfl))
        obtain ⟨c', Γk', Γ', hc'⟩ := hT1.tcAll j hjl
        cases hc' with
        | zero => exact absurd hj0 (Nat.lt_irrefl _)
        | succ htc ht hp hs hpar hTr' =>
          rw [hjt] at htc; cases htc
          obtain ⟨-, rfl, rfl⟩ := hpar.unique hch
          have := trK_functional hTr hTr'
          subst this
          exact ⟨_, .succ hjt hj0 hp hs hpar hTr⟩
      · exact hnew
    · exact hnew
  · exact hnew

/-! ### Typing answers of the checker at the exact terms -/

theorem hasType_exact {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {e T : VExpr} (he : LevelsWF U e)
    (h : env.HasType U (Γ.map normLvE) (normLvE e) T) : env.HasType U Γ e T :=
  (back_eq hO hΓ he he h).defeqDFC hO (ctx_back hO hl hΓ)

theorem tok_check {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {j : Nat} {v : VExpr}
    (hj : ImgAt ts.u.s Γ j v) (hlv : LevelsWF tcx.Us.length v) :
    TOk kp env tcx (TM.u (M.check tcx.u M.depth c j)) ts (fun T ts' => ∃ st, ts' = { ts with u := st } ∧
      ImgAt st.s Γ T (st.s.tm T Γ.length 0) ∧ env.HasType tcx.Us.length (Γ.map normLvE) v (st.s.tm T Γ.length 0)) :=
  tok_weaken (tok_u hT (ok_check_at hM hI M.depth c hT.hu hT.hx hj hlv (hT.ctx hch).1.2.2.2))
    fun _ _ _ _ ⟨st, h1, _, h2, h3⟩ => ⟨st, h1, h2, h3⟩

theorem tok_checkSort {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {j : Nat} {v : VExpr}
    (hj : ImgAt ts.u.s Γ j v) (hlv : LevelsWF tcx.Us.length v) :
    TOk kp env tcx (TM.u (M.checkSort tcx.u M.depth c j)) ts (fun u ts' => ∃ st, ts' = { ts with u := st } ∧
      env.HasType tcx.Us.length (Γ.map normLvE) v (.sort u)) :=
  tok_weaken (tok_u hT (ok_checkSort_at hM hI M.depth c hT.hu hT.hx hj hlv (hT.ctx hch).1.2.2.2))
    fun _ _ _ _ ⟨st, h1, _, h2⟩ => ⟨st, h1, h2⟩

theorem tok_hasType {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e T : Nat} {ve vT : VExpr}
    (he : ImgAt ts.u.s Γ e ve) (hT' : ImgAt ts.u.s Γ T vT) (hlv : LevelsWF tcx.Us.length ve)
    (hTT : env.IsType tcx.Us.length (Γ.map normLvE) vT) :
    TOk kp env tcx (TM.hasType tcx c e T) ts (fun b ts' => ∃ st, ts' = { ts with u := st } ∧
      (b = true → env.HasType tcx.Us.length (Γ.map normLvE) ve vT)) := by
  have hon := (hT.ctx hch).1.2.2.2
  unfold TM.hasType
  refine tok_bind _ (tok_check hM hI hT hch he hlv) ?_
  rintro eT ts1 hT1 hE1 ⟨st1, rfl, hI1, hty⟩
  have hT2 : ImgAt st1.s Γ T vT := hT'.le hT.hu.store hE1.u.store
  refine tok_weaken (tok_u hT1 (ok_defeq_at hM hI M.depth c hT1.hu hT1.hx hI1 hT2 hon)) ?_
  rintro b ts' _ _ ⟨st2, rfl, -, hq⟩
  refine ⟨st2, rfl, fun hb => ?_⟩
  have hvT := VEnv.IsDefEq.isType hM.ordered hon hty
  obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hon hvT
    (hq hb (let ⟨_, h⟩ := hvT; ⟨_, h⟩) (let ⟨_, h⟩ := hTT; ⟨_, h⟩))
  exact .defeqDF hd hty

/-- What `tr` (and so `rec`, its recursive calls) delivers. -/
def TrPost (kp : Soulgem.Spec.KProfile) (tcx : TCx) (ts : TSt) (Γk : List Expr) (Γ : List VExpr) (e : Nat) (j : Nat) (ts' : TSt) : Prop :=
  ∃ img, TrKt kp tcx Γk Γ (ts.src.tm e) img ∧ ImgAt ts'.u.s Γ j (normLvE img) ∧ LevelsWF tcx.Us.length img

/-- The recursive calls' contract. -/
def RecSpec (kp : Soulgem.Spec.KProfile) (env : VEnv) (tcx : TCx) (rec : Nat → Nat → TM Nat) : Prop :=
  ∀ {ts : TSt}, TOK kp env tcx ts → ∀ {t c : Nat} {Γk : List Expr} {Γ : List VExpr}, TCh kp tcx ts.tc ts.src t c Γk Γ →
    ∀ {e : Nat}, e < ts.src.size → TOk kp env tcx (rec t e) ts (TrPost kp tcx ts Γk Γ e)

theorem TrPost.ext {kp : Soulgem.Spec.KProfile} {ts ts1 ts2 : TSt} {Γk : List Expr} {Γ : List VExpr} {e j : Nat} (hE : TExt ts ts1)
    (h : TrPost kp tcx ts1 Γk Γ e j ts2) (he : e < ts.src.size) : TrPost kp tcx ts Γk Γ e j ts2 := by
  obtain ⟨img, h1, h2⟩ := h
  exact ⟨img, by rw [← hE.src.tm he] at *; exact h1, h2⟩

theorem src_tm_node {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {e : Nat} {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    ts.src.tm e = x.denote ts.src.v := hT.hs.tm_node hx

theorem tok_bvar {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e i : Nat} (_he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.bvar i)) {rec : Nat → Nat → TM Nat} :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.bvar i)) ts (TrPost kp tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .bvar i := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  refine tok_bind _ (tok_gk hT hch) ?_
  rintro g ts3 hT3 hE3 ⟨hg, hts3⟩
  subst g ts3
  split
  · refine tok_bind _ (tok_xsOf hT t) ?_
    rintro xs ts4 _ _ ⟨rfl, rfl⟩
    split
    · rename_i x hxi
      refine tok_pure x hT ?_
      obtain ⟨⟨hsz, hmem, hrd, -⟩, -⟩ := hT.ctx hch
      obtain ⟨hlt, hx'⟩ := Array.getElem?_eq_some_iff.1 hxi
      obtain ⟨hxs, hxr, hxf⟩ := hmem x (hx' ▸ Array.getElem_mem hlt)
      obtain ⟨A, hA⟩ : ∃ A, Γ[i]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨.bvar i, by rw [hsrc]; exact .bvar hA, ⟨hxs, hxr, hxf, hx' ▸ hrd i hlt⟩, trivial⟩
    · exact tok_throw _ _ _
  · exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim

/-! ### Leaves -/

theorem levelsWF_repeat {U : Nat} (hf : ∀ x, LevelsWF U x → LevelsWF U (Soulgem.Spec.natSuccV x)) :
    ∀ (n : Nat) (z : VExpr), LevelsWF U z → LevelsWF U (Nat.repeat Soulgem.Spec.natSuccV n z)
  | 0, _z, h => h
  | n + 1, z, h => hf _ (levelsWF_repeat hf n z h)

theorem levelsWF_natB (U : Nat) (m : Nat) : LevelsWF U (Soulgem.Spec.natB m) := by
  have hs : ∀ x, LevelsWF U x → LevelsWF U (Soulgem.Spec.natSuccV x) := fun x hx =>
    ⟨fun l hl => by simp at hl, hx⟩
  have hz : LevelsWF U Soulgem.Spec.natZeroV := fun l hl => by simp at hl
  have hdbl : LevelsWF U Soulgem.Spec.dblV := levelsWFB_sound (by rfl)
  have hd : ∀ x, LevelsWF U x → LevelsWF U (.app Soulgem.Spec.dblV x) := fun x hx => ⟨hdbl, hx⟩
  have key : ∀ f n, LevelsWF U (Soulgem.Spec.natBGo f n) := by
    intro f
    induction f with
    | zero => intro n; exact hz
    | succ f ih =>
      intro n
      simp only [Soulgem.Spec.natBGo]
      split
      · exact levelsWF_repeat hs n _ hz
      · split
        · exact hd _ (ih _)
        · exact hs _ (hd _ (ih _))
  exact key m m

theorem tok_sort {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (_hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {l : Level} (_he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.sort l)) (_henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.sort l)) ts (TrPost kp tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .sort l := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i l' hl
    refine tok_weaken (tok_u hT (ok_internN hT.hu (x := .sort l') trivial)) ?_
    rintro j ts'' hT'' _ ⟨st, rfl, hEu, hj, htm, hn⟩
    refine ⟨.sort l', by rw [hsrc]; exact .sort hl, ?_, VLevel.WF.of_ofLevel hl⟩
    have h := ImgAt.of_leaf (Γ := Γ) hT''.hu.store hn rfl rfl
    rw [htm] at h; exact h
  · exact tok_throw _ _ _

theorem levelsWF_padL {U : Nat} (small : Name → Bool) (c : Name) (us : List VLevel) (h : ∀ l ∈ us, l.WF U) :
    ∀ l ∈ padL small c .zero us, l.WF U := by
  unfold padL
  split
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · trivial
    · exact h l hl
  · exact h

theorem ofLevel_mapM_wf (Us : List Name) : ∀ (us : List Level) {us' : List VLevel},
    us.mapM (VLevel.ofLevel Us) = some us' → ∀ l ∈ us', l.WF Us.length
  | [], us', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; intro l hl; simp at hl
  | l :: us, us', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact VLevel.WF.of_ofLevel ha
    · exact ofLevel_mapM_wf Us us hb x hx

theorem tok_const {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (_hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {k : Name} {us : List Level} (_he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.const k us)) (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.const k us)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .const k us := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i uv ty us' hcty hus
    split
    · rename_i hsm
      refine tok_weaken (tok_u hT (ok_internN hT.hu (x := .const k (padL tcx.kv.small k .zero us')) trivial)) ?_
      rintro j ts'' hT'' _ ⟨st, rfl, hEu, hj, htm, hn⟩
      obtain ⟨-, ci, hci, hcu, -⟩ := hT.hx.cty hcty
      refine ⟨.const k (padL tcx.kv.small k .zero us'), by
        rw [hsrc]; exact .const (by rw [hci]; rfl) hus (fun h1 => ⟨ci, hci, by rw [hcu]; exact hsm h1⟩), ?_, ?_⟩
      · have h := ImgAt.of_leaf (Γ := Γ) hT''.hu.store hn rfl rfl
        rw [htm] at h; exact h
      · exact levelsWF_padL _ _ _ (ofLevel_mapM_wf _ _ hus)
    · exact tok_throw _ _ _
  · exact tok_throw _ _ _
  · exact tok_throw _ _ _

theorem tok_litNat {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (_hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e m : Nat} (_he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.lit (.natVal m))) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.lit (.natVal m))) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .lit (.natVal m) := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i hn
    refine tok_weaken (tok_u hT (ok_natBV hT.hu m)) ?_
    rintro j ts'' hT'' _ ⟨st, rfl, hEu, hj, htm, hl, hr⟩
    exact ⟨_, by rw [hsrc]; exact .litNat (hN hn), ImgAt.of_closed hT''.hu.store hj
      (Nat.le_zero.1 (hr 0 (Soulgem.SpecK.natB_closed m))) hl (htm _ _), levelsWF_natB _ _⟩
  · exact tok_throw _ _ _

theorem inferG {kp : Soulgem.Spec.KProfile} {tcx : TCx} (hle : EnvLE tcx.env tcx.genv) {Γk : List Expr} {xE Tk : Expr}
    (h : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk) :
    inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.genv) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk :=
  (inferK_monoT (hle.ty _) _ _ _).le _ h

theorem whnfG {kp : Soulgem.Spec.KProfile} {tcx : TCx} (hle : EnvLE tcx.env tcx.genv) {Γk : List Expr} {Tk T : Expr}
    (h : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T) :
    whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.genv) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T :=
  (whnfK_monoT (hle.ty _) _ _ _).le _ h

theorem litK_trK {kp : Soulgem.Spec.KProfile} {tcx : TCx} {Γk : List Expr} {Γ : List VExpr} {s : String} {e' : VExpr}
    (hle : EnvLE tcx.env tcx.genv) (h0 : litK tcx.env s = some e') : TrKt kp tcx Γk Γ (.lit (.strVal s)) e' := by
  have h : litK tcx.genv s = some e' := by
    obtain ⟨h1, h2, h3⟩ := hle.lit s
    simpa only [litK, strConstB, h1, h2, h3] using h0
  unfold litK at h
  split at h
  · rename_i h1; cases h; exact .litStr (strConstB_true h1)
  · cases h
  · rename_i h1; split at h
    · rename_i h2; cases h; exact .litStrQ (strConstB_none h1) (strConstB_true h2)
    · cases h
    · rename_i h2; split at h
      · rename_i h3; cases h; exact .litStrV (strConstB_none h1) (strConstB_none h2) (strConstB_true h3)
      · cases h

theorem litK_const {env : VEnv} {s : String} {e' : VExpr} (h : litK env s = some e') : ∃ k, e' = .const k [] := by
  unfold litK at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h

theorem tok_litStr {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (_hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {s : String} (_he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.lit (.strVal s))) {rec : Nat → Nat → TM Nat} :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.lit (.strVal s))) ts (TrPost kp tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .lit (.strVal s) := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i e' hl
    refine tok_weaken (tok_u hT (ok_ofV hT.hu e')) ?_
    rintro j ts'' hT'' _ ⟨st, rfl, hEu, hj, htm, hlv, hr⟩
    obtain ⟨k, rfl⟩ := litK_const hl
    exact ⟨_, by rw [hsrc]; exact litK_trK hT.hle hl, ImgAt.of_closed hT''.hu.store hj
      (Nat.le_zero.1 (hr 0 (by trivial))) hlv (htm _ _), fun l hl => by simp at hl⟩
  · exact tok_throw _ _ _

theorem tok_litByte {kp : Soulgem.Spec.KProfile} {ts : TSt} {t c : Nat} {b : ByteArray} {rec : Nat → Nat → TM Nat}
    {Q : Nat → TSt → Prop} : TOk kp env tcx (TM.trCase kp tcx rec t c (.lit (.byteArrayVal b))) ts Q := by
  simp only [TM.trCase]; exact tok_throw _ _ _

theorem TrPost.mono {kp : Soulgem.Spec.KProfile} {ts ts1 ts2 : TSt} (hs : ts1.u.s.Inv) (hE : TExt ts1 ts2) {Γk : List Expr} {Γ : List VExpr}
    {e j : Nat} (h : TrPost kp tcx ts Γk Γ e j ts1) : TrPost kp tcx ts Γk Γ e j ts2 :=
  let ⟨img, h1, h2, h3⟩ := h
  ⟨img, h1, h2.le hs hE.u.store, h3⟩

theorem ImgAt.app {s : Store} (hs : s.Inv) {Γ : List VExpr} {j f a : Nat} {vf va : VExpr} (hj : j < s.size)
    (hn : s.nodes[j]? = some (.app f a)) (hf : ImgAt s Γ f vf) (ha : ImgAt s Γ a va) :
    ImgAt s Γ j (.app vf va) := by
  refine ⟨hj, ?_, ⟨?_, fun hr hx => ?_⟩, ?_⟩
  · rw [hs.r_eq _ _ hn]; show max (s.rng f) (s.rng a) = 0; rw [hf.2.1, ha.2.1]; rfl
  · rw [hs.lv_eq _ _ hn]; exact Nat.max_le.2 ⟨hf.2.2.1.1, ha.2.2.1.1⟩
  · cases hr with
    | refl => rw [hn] at hx; cases hx
    | appF h r => rw [hn] at h; cases h; exact hf.2.2.1.2 r hx
    | appA h r => rw [hn] at h; cases h; exact ha.2.2.1.2 r hx
    | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
  · rw [Store.tm_node hs hn]; show VExpr.app (s.tm f _ 0) (s.tm a _ 0) = _; rw [hf.2.2.2, ha.2.2.2]

theorem src_children {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {e : Nat} {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    x.Below e := (hT.hs.node hx).1

theorem tok_app {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e f a : Nat}
    (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.app f a)) (henv : tcx.genv = env)
    {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec) :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.app f a)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .app (ts.src.tm f) (ts.src.tm a) := by rw [src_tm_node hT hx]; rfl
  have hbel : f < e ∧ a < e := src_children hT hx
  have hf : f < ts.src.size := Nat.lt_trans hbel.1 he
  have ha : a < ts.src.size := Nat.lt_trans hbel.2 he
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hf) ?_
  intro f' ts1 hT1 hE1 hPf
  refine tok_bind _ (hrec hT1 (hch.ext hE1) (hE1.srcLt ha)) ?_
  intro a' ts2 hT2 hE2 hPa
  obtain ⟨imgf, hTrf, hjf, hwf⟩ := hPf.mono hT1.hu.store hE2
  obtain ⟨imga, hTra, hja, hwa⟩ := hPa
  rw [hE1.srcTm ha] at hTra
  refine tok_bind _ (tok_u hT2 (ok_internN hT2.hu (x := .app f' a') ⟨hjf.1, hja.1⟩)) ?_
  rintro j ts3 hT3 hE3 ⟨st, rfl, hEu, hj, -, hn⟩
  have hE : TExt ts ({ ts2 with u := st } : TSt) := hE1.trans (hE2.trans hE3)
  have hst := hT3.hu.store
  have hI3 : ImgAt st.s Γ j (normLvE (.app imgf imga)) :=
    ImgAt.app hst hj hn (hjf.le hT2.hu.store hEu.store) (hja.le hT2.hu.store hEu.store)
  refine tok_bind _ (tok_check hM hI hT3 (hch.ext hE) hI3 (levelsWF_normLvE ⟨hwf, hwa⟩)) ?_
  rintro T ts4 hT4 hE4 ⟨st4, rfl, -, hty⟩
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  obtain ⟨A, B, hfa, haa⟩ := HasType.app_inv hM.ordered hon hty
  refine tok_pure j hT4 ⟨.app imgf imga, ?_, hI3.le hst hE4.u.store, ⟨hwf, hwa⟩⟩
  rw [hsrc]
  exact .app (hasType_exact hM.ordered hl hon hwf hfa) (hasType_exact hM.ordered hl hon hwa haa) hTrf hTra

theorem AbsR.body {s : Store} (hs : s.Inv) {Γ : List VExpr} {x vb : VExpr} {b j : Nat}
    (hb : ImgAt s (x :: Γ) b vb) (ha : AbsR Γ.length s b 0 j) :
    j < s.size ∧ s.rng j ≤ 1 ∧ s.Fits (Γ.map normLvE) j ∧ s.tm j Γ.length 1 = vb := by
  obtain ⟨hj, htm, hl, hr, hf⟩ := ha
  refine ⟨hj, by rw [hb.2.1] at hr; simpa using hr, ⟨by simpa using hl, fun {i l A} hr' hx => ?_⟩, by rw [htm]; exact hb.2.2.2⟩
  obtain ⟨e, he, i2, hr2, hn2⟩ := hf hr' hx
  rw [List.mem_singleton] at he
  subst he
  have h1 := hb.2.2.1.2 hr2 hn2
  have hlt := Store.reach_lvl hs hr' hx
  simp only [List.map_cons, List.length_cons, List.length_map] at h1 ⊢
  rw [show Γ.length + 1 - 1 - l = (Γ.length - 1 - l) + 1 by omega, List.getElem?_cons_succ] at h1
  exact h1

theorem ImgAt.lam {s : Store} (hs : s.Inv) {Γ : List VExpr} {n A b : Nat} {vA vb : VExpr} (hn' : n < s.size)
    (hn : s.nodes[n]? = some (.lam A b)) (hA : ImgAt s Γ A vA)
    (hb : b < s.size ∧ s.rng b ≤ 1 ∧ s.Fits (Γ.map normLvE) b ∧ s.tm b Γ.length 1 = vb) :
    ImgAt s Γ n (.lam vA vb) := by
  refine ⟨hn', ?_, ⟨?_, fun hr hx => ?_⟩, ?_⟩
  · rw [hs.r_eq _ _ hn]; show max (s.rng A) (s.rng b - 1) = 0; have := hb.2.1; rw [hA.2.1]; omega
  · rw [hs.lv_eq _ _ hn]; exact Nat.max_le.2 ⟨hA.2.2.1.1, hb.2.2.1.1⟩
  · cases hr with
    | refl => rw [hn] at hx; cases hx
    | lamA h r => rw [hn] at h; cases h; exact hA.2.2.1.2 r hx
    | lamB h r => rw [hn] at h; cases h; exact hb.2.2.1.2 r hx
    | appF h _ | appA h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
  · rw [Store.tm_node hs hn]; show VExpr.lam (s.tm A _ 0) (s.tm b _ 1) = _; rw [hA.2.2.2, hb.2.2.2]

theorem ImgAt.pi {s : Store} (hs : s.Inv) {Γ : List VExpr} {n A b : Nat} {vA vb : VExpr} (hn' : n < s.size)
    (hn : s.nodes[n]? = some (.pi A b)) (hA : ImgAt s Γ A vA)
    (hb : b < s.size ∧ s.rng b ≤ 1 ∧ s.Fits (Γ.map normLvE) b ∧ s.tm b Γ.length 1 = vb) :
    ImgAt s Γ n (.forallE vA vb) := by
  refine ⟨hn', ?_, ⟨?_, fun hr hx => ?_⟩, ?_⟩
  · rw [hs.r_eq _ _ hn]; show max (s.rng A) (s.rng b - 1) = 0; have := hb.2.1; rw [hA.2.1]; omega
  · rw [hs.lv_eq _ _ hn]; exact Nat.max_le.2 ⟨hA.2.2.1.1, hb.2.2.1.1⟩
  · cases hr with
    | refl => rw [hn] at hx; cases hx
    | piA h r => rw [hn] at h; cases h; exact hA.2.2.1.2 r hx
    | piB h r => rw [hn] at h; cases h; exact hb.2.2.1.2 r hx
    | appF h _ | appA h _ | lamA h _ | lamB h _ | ann h _ => rw [hn] at h; cases h
  · rw [Store.tm_node hs hn]; show VExpr.forallE (s.tm A _ 0) (s.tm b _ 1) = _; rw [hA.2.2.2, hb.2.2.2]

theorem isType_exact {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {A : VExpr} {u : VLevel} (hA : LevelsWF U A)
    (h : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u)) : env.IsType U Γ A :=
  ⟨u, hasType_exact hO hl hΓ hA h⟩

theorem tok_lam {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty b : Nat}
    {bi : BinderInfo} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.lam x ty b bi))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec) :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.lam x ty b bi)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hbel : ty < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2 he
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hwT⟩ := hPt
  refine tok_bind _ (tok_checkSort hM hI hT1 (hch.ext hE1) hjT (levelsWF_normLvE hwT)) ?_
  rintro u ts2 hT2 hE2 ⟨st2, rfl, hcs⟩
  have hE12 := hE1.trans hE2
  have hjT2 : ImgAt st2.s Γ t' (normLvE imgT) := hjT.le hT1.hu.store hE2.u.store
  refine tok_bind _ (tok_pushT hT2 (hch.ext hE12) (hE12.srcLt hty) hjT2 hwT
    (by rw [hE12.srcTm hty]; exact hTrT) ⟨u, hcs⟩) ?_
  rintro tn ts3 hT3 hE3 ⟨cn, hchn⟩
  have hE123 := hE12.trans hE3
  refine tok_bind _ (hrec hT3 hchn (hE123.srcLt hb)) ?_
  intro b' ts4 hT4 hE4 hPb
  obtain ⟨imgB, hTrB, hjB, hwB⟩ := hPb
  rw [hE123.srcTm hb, hE12.srcTm hty] at hTrB
  have hE1234 := hE123.trans hE4
  refine tok_bind _ (tok_tdepth hT4 (hch.ext hE1234)) ?_
  rintro d ts5 hT5 hE5 rfl
  have hjB5 : ImgAt ts5.u.s (imgT :: Γ) b' (normLvE imgB) := hjB.le hT4.hu.store hE5.u.store
  refine tok_bind _ (tok_u hT5 (ok_absAt hT5.hu hjB5.1)) ?_
  rintro j ts6 hT6 hE6 ⟨st6, rfl, hEu6, hab⟩
  have hjB6 := hjB5.le hT5.hu.store hEu6.store
  have hjT6 : ImgAt st6.s Γ t' (normLvE imgT) :=
    hjT2.le hT2.hu.store (hE3.trans (hE4.trans (hE5.trans hE6))).u.store
  refine tok_weaken (tok_u hT6 (ok_internN hT6.hu (x := .lam t' j) ⟨hjT6.1, hab.1⟩)) ?_
  rintro n ts7 hT7 _ ⟨st7, rfl, hEu7, hn', -, hn⟩
  have hst7 := hT7.hu.store
  have hbody := AbsR.body hst7 (hjB6.le hT6.hu.store hEu7.store) (hab.mono hT6.hu.store hEu7.store hjB6.1)
  refine ⟨.lam imgT imgB, ?_, ImgAt.lam hst7 hn' hn (hjT6.le hT6.hu.store hEu7.store) hbody, ⟨hwT, hwB⟩⟩
  rw [src_tm_node hT hx]
  exact .lam (isType_exact hM.ordered hl hon hwT hcs) hTrT hTrB

theorem tok_pi {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty b : Nat}
    {bi : BinderInfo} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.pi x ty b bi))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec) :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.pi x ty b bi)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hbel : ty < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2 he
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hwT⟩ := hPt
  refine tok_bind _ (tok_checkSort hM hI hT1 (hch.ext hE1) hjT (levelsWF_normLvE hwT)) ?_
  rintro u ts2 hT2 hE2 ⟨st2, rfl, hcs⟩
  have hE12 := hE1.trans hE2
  have hjT2 : ImgAt st2.s Γ t' (normLvE imgT) := hjT.le hT1.hu.store hE2.u.store
  refine tok_bind _ (tok_pushT hT2 (hch.ext hE12) (hE12.srcLt hty) hjT2 hwT
    (by rw [hE12.srcTm hty]; exact hTrT) ⟨u, hcs⟩) ?_
  rintro tn ts3 hT3 hE3 ⟨cn, hchn⟩
  have hE123 := hE12.trans hE3
  refine tok_bind _ (hrec hT3 hchn (hE123.srcLt hb)) ?_
  intro b' ts4 hT4 hE4 hPb
  obtain ⟨imgB, hTrB, hjB, hwB⟩ := hPb
  rw [hE123.srcTm hb, hE12.srcTm hty] at hTrB
  obtain ⟨⟨-, -, -, honn⟩, hln⟩ := hT3.ctx hchn
  have hchn4 := hchn.ext hE4
  refine tok_bind _ (tok_ucx hT4 hchn4) ?_
  rintro cn' ts5' hT5' hE5' ⟨rfl, rfl⟩
  refine tok_bind _ (tok_checkSort hM hI hT4 hchn4 hjB (levelsWF_normLvE hwB)) ?_
  rintro u2 ts6p hT6p hE6p ⟨st6p, rfl, hcs2⟩
  have hjBp : ImgAt st6p.s (imgT :: Γ) b' (normLvE imgB) := hjB.le hT4.hu.store hE6p.u.store
  have hE1234 := hE123.trans (hE4.trans hE6p)
  refine tok_bind _ (tok_tdepth hT6p (hch.ext hE1234)) ?_
  rintro d ts5 hT5 hE5 rfl
  have hjB5 : ImgAt ts5.u.s (imgT :: Γ) b' (normLvE imgB) := hjBp.le hT6p.hu.store hE5.u.store
  refine tok_bind _ (tok_u hT5 (ok_absAt hT5.hu hjB5.1)) ?_
  rintro j ts6 hT6 hE6 ⟨st6, rfl, hEu6, hab⟩
  have hjB6 := hjB5.le hT5.hu.store hEu6.store
  have hjT6 : ImgAt st6.s Γ t' (normLvE imgT) :=
    hjT2.le hT2.hu.store (hE3.trans (hE4.trans (hE6p.trans (hE5.trans hE6)))).u.store
  refine tok_weaken (tok_u hT6 (ok_internN hT6.hu (x := .pi t' j) ⟨hjT6.1, hab.1⟩)) ?_
  rintro n ts7 hT7 _ ⟨st7, rfl, hEu7, hn', -, hn⟩
  have hst7 := hT7.hu.store
  have hbody := AbsR.body hst7 (hjB6.le hT6.hu.store hEu7.store) (hab.mono hT6.hu.store hEu7.store hjB6.1)
  refine ⟨.forallE imgT imgB, ?_, ImgAt.pi hst7 hn' hn (hjT6.le hT6.hu.store hEu7.store) hbody, ⟨hwT, hwB⟩⟩
  rw [src_tm_node hT hx]
  exact .forallE (isType_exact hM.ordered hl hon hwT hcs) (isType_exact (u := u2) hM.ordered hln honn hwB hcs2)
    hTrT hTrB

theorem instE_full {s t : SStore} (hs : s.Inv) {b v j : Nat} (hb : b < s.size) (hv : v < s.size)
    (h : s.instE b v = (some j, t)) :
    t.Inv ∧ SStore.Ext s t ∧ j < t.size ∧ t.tm j = Soulgem.SpecK.instE (s.tm b) (s.tm v) := by
  have := sinstGo_spec v b 0 (s, {}, {}) hs (fun hm => by simp at hm) (fun hm => by simp at hm) hv hb
  unfold SStore.instE at h
  cases hr : (sinstGo v b 0).run (s, {}, {}) with
  | ok a c' =>
    rw [hr] at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, -, -, h5, h6⟩ := this a c' hr
    exact ⟨h1, h2, h5, h6⟩
  | error _ c' => rw [hr] at h; simp at h

theorem tok_sinst {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {b v : Nat} (hb : b < ts.src.size) (hv : v < ts.src.size) :
    TOk kp env tcx (TM.sinst b v) ts (fun j ts' => ∃ s, ts' = { ts with src := s } ∧ s.Inv ∧ SStore.Ext ts.src s ∧
      j < s.size ∧ s.tm j = Soulgem.SpecK.instE (ts.src.tm b) (ts.src.tm v)) := by
  intro a ts' h
  have e : TM.onSrc (fun s => s.instE b v) ts =
      .ok (ts.src.instE b v).1 { ts with src := (ts.src.instE b v).2 } := rfl
  unfold TM.sinst at h
  simp only [bind, EStateM.bind, e] at h
  rcases hr : ts.src.instE b v with ⟨o, s'⟩
  rw [hr] at h
  cases o with
  | none => cases h
  | some j =>
    simp only [pure, EStateM.pure] at h
    cases h
    obtain ⟨h1, h2, h3, h4⟩ := instE_full hT.hs hb hv hr
    exact ⟨hT.ofSrc h1 h2, ⟨.refl _, h2, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
      s', rfl, h1, h2, h3, h4⟩

theorem tok_letE {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty v b : Nat}
    {nd : Bool} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.letE x ty v b nd))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec) :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.letE x ty v b nd)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .letE x (ts.src.tm ty) (ts.src.tm v) (ts.src.tm b) nd := by
    rw [src_tm_node hT hx]; rfl
  have hbel : ty < e ∧ v < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hv : v < ts.src.size := Nat.lt_trans hbel.2.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2.2 he
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hwT⟩ := hPt
  refine tok_bind _ (hrec hT1 (hch.ext hE1) (hE1.srcLt hv)) ?_
  intro v' ts2 hT2 hE2 hPv
  obtain ⟨imgV, hTrV, hjV, hwV⟩ := hPv
  rw [hE1.srcTm hv] at hTrV
  have hE12 := hE1.trans hE2
  have hjT2 := hjT.le hT1.hu.store hE2.u.store
  refine tok_bind _ (tok_checkSort hM hI hT2 (hch.ext hE12) hjT2 (levelsWF_normLvE hwT)) ?_
  rintro u ts3 hT3 hE3 ⟨st3, -, hcs⟩
  have hE123 := hE12.trans hE3
  refine tok_bind _ (tok_hasType hM hI hT3 (hch.ext hE123) (hjV.le hT2.hu.store hE3.u.store)
    (hjT2.le hT2.hu.store hE3.u.store) (levelsWF_normLvE hwV) ⟨u, hcs⟩) ?_
  rintro bb ts4 hT4 hE4 ⟨st4, -, hbb⟩
  split
  · rename_i hbt
    have hht := hbb hbt
    have hE1234 := hE123.trans hE4
    have hhas : tcx.genv.HasType tcx.Us.length Γ imgV imgT :=
      back_hasType hM.ordered hl hon hwV hwT (u := u) hcs hht
    have hist : tcx.genv.IsType tcx.Us.length Γ imgT := isType_exact (u := u) hM.ordered hl hon hwT hcs
    have hvs4 : v < ts4.src.size := hE1234.srcLt hv
    have hbs4 : b < ts4.src.size := hE1234.srcLt hb
    refine tok_bind _ (tok_sinst hT4 hbs4 hvs4) ?_
    rintro j ts5 hT5 hE5 ⟨s5, hts5, hs5inv, hs5ext, hjs, hjtm⟩
    have hE12345 := hE1234.trans hE5
    refine tok_weaken (hrec hT5 (hch.ext hE12345) (hE5.srcLt (hE1234.srcLt he) |> fun _ => by
      rw [hts5]; exact hjs)) ?_
    intro j' ts6 hT6 hE6 hP6
    obtain ⟨imgR, hTrR, hj6, hw6⟩ := hP6
    refine ⟨imgR, ?_, hj6, hw6⟩
    rw [hsrc]
    refine .letE hist hhas hTrT hTrV ?_
    rw [hts5] at hTrR
    rw [hjtm, hE1234.srcTm hb, hE1234.srcTm hv] at hTrR
    exact hTrR
  · exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim

/-! ### Projections: spines and normalization -/

theorem normLvE_foldl_app (h : VExpr) : ∀ xs : List VExpr,
    normLvE (xs.foldl .app h) = (xs.map normLvE).foldl .app (normLvE h)
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons, List.map_cons]
    exact normLvE_foldl_app (.app h x) xs

theorem spineV_foldl_gen : ∀ (xs : List VExpr) (h : VExpr),
    spineV (xs.foldl .app h) = ((spineV h).1, (spineV h).2 ++ xs)
  | [], h => by simp
  | x :: xs, h => by
    simp only [List.foldl_cons]
    rw [spineV_foldl_gen xs (.app h x)]
    simp [spineV]

theorem spineV_foldl (h : VExpr) (hn : ∀ f a, h ≠ .app f a) (xs : List VExpr) :
    spineV (xs.foldl .app h) = (h, xs) := by
  rw [spineV_foldl_gen]
  cases h with
  | app f a => exact absurd rfl (hn f a)
  | _ => simp [spineV]

theorem spineV_head_ne_app : ∀ x : VExpr, ∀ f a, (spineV x).1 ≠ .app f a
  | .app g b, f, a => by simp only [spineV]; exact spineV_head_ne_app g f a
  | .bvar _, _, _ | .sort _, _, _ | .const .., _, _ | .lam .., _, _ | .forallE .., _, _ => by
    simp only [spineV]; intro h; cases h

theorem foldl_spineV : ∀ x : VExpr, (spineV x).2.foldl .app (spineV x).1 = x
  | .app g b => by
    simp only [spineV, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_spineV g]
  | .bvar _ | .sort _ | .const .. | .lam .. | .forallE .. => by simp [spineV]

theorem spineV_normLvE : ∀ x : VExpr, spineV (normLvE x) = (normLvE (spineV x).1, (spineV x).2.map normLvE)
  | .app g b => by
    simp only [normLvE, spineV, List.map_append, List.map_cons, List.map_nil]
    rw [spineV_normLvE g]
  | .bvar _ | .sort _ | .const .. | .lam .. | .forallE .. => by simp [spineV, normLvE]

theorem trK_spine_head {kp : Soulgem.Spec.KProfile} {Γk : List Expr} {Γ : List VExpr} {T : Expr} {img : VExpr} {cT : Name} {usT : List Level}
    (h : TrKt kp tcx Γk Γ T img) (hf : T.getAppFn = .const cT usT) :
    ∃ us' psx, usT.mapM (VLevel.ofLevel tcx.Us) = some us' ∧
      spineV img = (.const cT (padL tcx.kv.small cT .zero us'), psx) := by
  induction h with
  | const _ hus _ =>
    simp only [Expr.getAppFn, Expr.const.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨_, [], hus, rfl⟩
  | @app _ _ f a f' a' _ _ _ _ _ _ ihf _ =>
    simp only [Expr.getAppFn] at hf
    obtain ⟨us', psx, h1, h2⟩ := ihf hf
    refine ⟨us', psx ++ [a'], h1, ?_⟩
    simp only [spineV, h2]
  | _ => simp [Expr.getAppFn] at hf

theorem normLvE_appBeta : ∀ (As : List VExpr) (F : VExpr),
    normLvE (appBeta F As) = appBeta (normLvE F) (As.map normLvE)
  | [], F => by simp [appBeta, appN]
  | a :: As, .lam _ b => by
    simp only [appBeta, normLvE, List.map_cons]
    rw [normLvE_appBeta As _, normLvE_inst]
  | a :: As, .bvar i => by simp [appBeta, appN, normLvE, normLvE_foldl_app]
  | a :: As, .sort u => by simp [appBeta, appN, normLvE, normLvE_foldl_app]
  | a :: As, .const c us => by simp [appBeta, appN, normLvE, normLvE_foldl_app]
  | a :: As, .app f g => by simp [appBeta, appN, normLvE, normLvE_foldl_app]
  | a :: As, .forallE A B => by simp [appBeta, appN, normLvE, normLvE_foldl_app]

theorem levelsWF_foldl_app {U : Nat} : ∀ (xs : List VExpr) (h : VExpr), LevelsWF U h → (∀ x ∈ xs, LevelsWF U x) →
    LevelsWF U (xs.foldl .app h)
  | [], _, hh, _ => hh
  | x :: xs, h, hh, hx =>
    levelsWF_foldl_app xs (.app h x) ⟨hh, hx x (List.mem_cons_self ..)⟩ fun y hy => hx y (List.mem_cons_of_mem _ hy)

theorem levelsWF_appBeta {U : Nat} : ∀ (As : List VExpr) (F : VExpr), LevelsWF U F → (∀ a ∈ As, LevelsWF U a) →
    LevelsWF U (appBeta F As)
  | [], F, hF, _ => by simpa [appBeta, appN] using hF
  | a :: As, .lam _ b, hF, hA => by
    simp only [appBeta]
    refine levelsWF_appBeta As _ (LevelsWF.of_levelWF ?_) fun x hx => hA x (List.mem_cons_of_mem _ hx)
    exact VExpr.LevelWF.inst (LevelsWF.to_levelWF hF.2) (LevelsWF.to_levelWF (hA a (List.mem_cons_self ..)))
  | a :: As, .bvar i, hF, hA => by
    simp only [appBeta, appN]; exact levelsWF_foldl_app _ _ hF hA
  | a :: As, .sort u, hF, hA => by
    simp only [appBeta, appN]; exact levelsWF_foldl_app _ _ hF hA
  | a :: As, .const c us, hF, hA => by
    simp only [appBeta, appN]; exact levelsWF_foldl_app _ _ hF hA
  | a :: As, .app f g, hF, hA => by
    simp only [appBeta, appN]; exact levelsWF_foldl_app _ _ hF hA
  | a :: As, .forallE A B, hF, hA => by
    simp only [appBeta, appN]; exact levelsWF_foldl_app _ _ hF hA

theorem appBeta_not_lam (F : VExpr) (hF : ∀ A b, F ≠ .lam A b) (As : List VExpr) : appBeta F As = appN F As := by
  cases F with
  | lam A b => exact absurd rfl (hF A b)
  | _ => cases As <;> simp [appBeta, appN]

theorem tmApps_eq_appN (s : Store) (F : VExpr) (xs : List Nat) (L k : Nat) :
    s.tmApps F xs L k = appN F (xs.map fun x => s.tm x L k) := by
  simp only [Store.tmApps, appN, List.foldl_map]



theorem Store.Fits.of_fromL {s : Store} (hs : s.Inv) {Γ : List VExpr} {r : Nat} {srcs : List Nat}
    (hf : ∀ e ∈ srcs, s.Fits Γ e) (ho : s.FvFrom r srcs) : s.Fits Γ r :=
  Store.Fits.of_from hf (Store.lvl_le_of_fromL hs ho fun e he => (hf e he).1) ho

theorem Store.Fits.lift {s t : Store} (hs : s.Inv) (hle : s.Le t) {Γ : List VExpr} {e : Nat} (he : e < s.size)
    (h : s.Fits Γ e) : e < t.size ∧ t.Fits Γ e :=
  ⟨Nat.lt_of_lt_of_le he hle.size, (Store.Fits.le_iff hs hle he).2 h⟩

theorem tok_appBetaI {kp : Soulgem.Spec.KProfile} {Γ : List VExpr} : ∀ (as : List Nat) {ts : TSt} (_hT : TOK kp env tcx ts) {f : Nat}
    (_hf : f < ts.u.s.size) (_hfF : ts.u.s.Fits (Γ.map normLvE) f),
    (∀ a ∈ as, a < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) a) →
    TOk kp env tcx (TM.appBetaI f as) ts (fun j ts' => j < ts'.u.s.size ∧ ts'.u.s.Fits (Γ.map normLvE) j ∧
      ts'.u.s.tm j Γ.length 0 = appBeta (ts.u.s.tm f Γ.length 0) (as.map fun a => ts.u.s.tm a Γ.length 0))
  | [], ts, hT, f, hf, hfF, _ => by
    unfold TM.appBetaI
    exact tok_pure f hT ⟨hf, hfF, by simp [appBeta, appN]⟩
  | a :: as, ts, hT, f, hf, hfF, has => by
    unfold TM.appBetaI
    have ha := has a (List.mem_cons_self ..)
    have hs0 := hT.hu.store
    refine tok_bind _ (tok_u hT (ok_node hT.hu (i := f))) ?_
    rintro x ts1 hT1 hE1 ⟨st1, rfl, hEu1, hnode⟩
    have hs1 := hT1.hu.store
    have hle1 := hEu1.store
    have hf1 : f < st1.s.size := Nat.lt_of_lt_of_le hf hle1.size
    have hnb := hs1.node f x hnode
    cases x with
    | lam A b =>
      have hb1 : b < st1.s.size := Nat.lt_trans hnb.1.2 hf1
      have ha1 : a < st1.s.size := Nat.lt_of_lt_of_le ha.1 hle1.size
      refine tok_bind _ (tok_u hT1 (ok_inst hT1.hu (i := b) (a := a) (k := 0) hb1 ha1)) ?_
      rintro j ts2 hT2 hE2 ⟨st2, rfl, hEu2, hj, htmj, -, hlvj, hfv⟩
      have hs2 := hT2.hu.store
      have hle02 := hle1.trans hEu2.store
      have hnode2 : st2.s.nodes[f]? = some (.lam A b) := by rw [hEu2.store.nodes _ hf1]; exact hnode
      have hfF2 := (Store.Fits.lift hs0 hle02 hf hfF).2
      have haF2 := (Store.Fits.lift hs0 hle02 ha.1 ha.2).2
      have hlvf : st2.s.lvl f = max (st2.s.lvl A) (st2.s.lvl b) := hs2.lv_eq f _ hnode2
      have hjF : st2.s.Fits (Γ.map normLvE) j := by
        refine ⟨?_, fun {i l A'} hr hx => ?_⟩
        · have h1 := hfF2.1; have h2 := haF2.1
          have : st2.s.lvl b ≤ st2.s.lvl f := by rw [hlvf]; exact Nat.le_max_right _ _
          have : max (st2.s.lvl b) (st2.s.lvl a) ≤ (Γ.map normLvE).length := Nat.max_le.2 ⟨by omega, h2⟩
          omega
        · obtain ⟨e, he, i2, hr2, hn2⟩ := hfv hr hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hfF2.2 (.lamB hnode2 hr2) hn2
          · exact haF2.2 hr2 hn2
      have has2 : ∀ x ∈ as, x < st2.s.size ∧ st2.s.Fits (Γ.map normLvE) x := fun x hx =>
        have h := has x (List.mem_cons_of_mem _ hx)
        Store.Fits.lift hs0 hle02 h.1 h.2
      refine tok_weaken (tok_appBetaI as hT2 hj hjF has2) ?_
      rintro j' ts3 hT3 hE3 ⟨hj3, hF3, htm3⟩
      refine ⟨hj3, hF3, ?_⟩
      have hmap : as.map (fun x => st2.s.tm x Γ.length 0) = as.map (fun x => ts.u.s.tm x Γ.length 0) :=
        List.map_congr_left fun x hx => by rw [hle02.tm x (has x (List.mem_cons_of_mem _ hx)).1]
      have hlam : ts.u.s.tm f Γ.length 0 = .lam (st2.s.tm A Γ.length 0) (st2.s.tm b Γ.length 1) := by
        rw [← hle02.tm f hf, Store.tm_node hs2 hnode2]; rfl
      have hta : st2.s.tm a Γ.length 0 = ts.u.s.tm a Γ.length 0 := by rw [hle02.tm a ha.1]
      rw [htm3]
      change appBeta (st2.s.tm j Γ.length 0) (as.map fun x => st2.s.tm x Γ.length 0) = _
      rw [htmj, hmap, hlam, hta]
      simp only [List.map_cons, appBeta]
    | bvar _ | sort _ | const _ _ | app _ _ | pi _ _ | fvar _ _ | lit _ =>
      have hnl : ∀ A b, ts.u.s.tm f Γ.length 0 ≠ .lam A b := by
        intro A b h; rw [← hle1.tm f hf, Store.tm_node hs1 hnode] at h
        first | exact natB_ne_lam _ h | simp [Node.denote] at h
      have hasl : ∀ x ∈ a :: as, x < st1.s.size := fun x hx => Nat.lt_of_lt_of_le (has x hx).1 hle1.size
      refine tok_weaken (tok_u hT1 (ok_apps hT1.hu hf1 hasl)) ?_
      rintro j ts2 hT2 hE2 ⟨st2, rfl, hEu2, hj, htm, -, hfv⟩
      have hle02 := hle1.trans hEu2.store
      refine ⟨hj, Store.Fits.of_fromL hT2.hu.store (fun e he => ?_) hfv, ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact (Store.Fits.lift hs0 hle02 hf hfF).2
        · exact (Store.Fits.lift hs0 hle02 (has e he).1 (has e he).2).2
      · show st2.s.tm j Γ.length 0 = _
        rw [htm, tmApps_eq_appN, hle1.tm f hf, appBeta_not_lam _ hnl]
        congr 1
        exact List.map_congr_left fun x hx => by rw [hle1.tm x (has x hx).1]

/-- The state after `fnId` records a projection function's id. -/
abbrev fnsState (ts : TSt) (key : Name × Nat × Nat) (j : Nat) : TSt :=
  { ts with
    fns := ts.fns.insert key j }

theorem FnKey.functional {kp : Soulgem.Spec.KProfile} {key : Name × Nat × Nat} {f1 f2 : VExpr} (h1 : FnKey kp tcx key f1) (h2 : FnKey kp tcx key f2) :
    f1 = f2 := by
  rcases h1 with ⟨k1, st1, hs1, rfl⟩ | ⟨k1, s1, hs1, rfl⟩ <;> rcases h2 with ⟨k2, st2, hs2, rfl⟩ | ⟨k2, s2, hs2, rfl⟩
  · rw [hs1] at hs2; cases hs2; rfl
  · omega
  · omega
  · rw [hs1] at hs2; cases hs2; rfl

theorem TOK.insFns {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {key : Name × Nat × Nat} {j : Nat} {fnv : VExpr}
    (hj : j < ts.u.s.size) (hl : ts.u.s.lvl j = 0) (htm : ∀ L k, ts.u.s.tm j L k = normLvE fnv)
    (hk : FnKey kp tcx key fnv) : TOK kp env tcx (fnsState ts key j) where
  hu := hT.hu
  hle := hT.hle
  low := hT.low
  cl := hT.cl
  hx := hT.hx
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids h := hT.ids h
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG h := hT.tcG h
  ctx h := hT.ctx h
  memoT hm := hT.memoT hm
  memo {t e j} hm {c Γk Γ} h := hT.memo hm h
  pm hp := hT.pm hp
  fns := fun {k j'} hf => by
    simp only [Std.HashMap.getElem?_insert] at hf
    split at hf
    · rename_i hkk
      cases hf
      have : key = k := by simpa using hkk
      subst this
      exact ⟨hj, hl, fnv, htm, hk⟩
    · exact hT.fns hf

theorem tok_fnId {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {key : Name × Nat × Nat} {fnv : VExpr} (hk : FnKey kp tcx key fnv) :
    TOk kp env tcx (TM.fnId key fun _ => fnv) ts (fun j ts' => j < ts'.u.s.size ∧ ts'.u.s.lvl j = 0 ∧
      ∀ L k, ts'.u.s.tm j L k = normLvE fnv) := by
  unfold TM.fnId
  refine tok_bind _ (tok_get hT) ?_
  rintro st ts1 hT1 hE1 ⟨hst, hts1⟩
  subst st ts1
  split
  · rename_i j hj
    obtain ⟨hjs, hl, fn', hfn, hk'⟩ := hT.fns hj
    exact tok_pure j hT ⟨hjs, hl, fun L k => by rw [hfn, hk'.functional hk]⟩
  · refine tok_bind _ (tok_u hT (ok_ofV hT.hu fnv)) ?_
    rintro j ts2 hT2 hE2 ⟨st2, rfl, hEu2, hj2, htm2, hl2, -⟩
    have hmod : TOk kp env tcx (modify fun st : TSt => let m := st.fns; let st := { st with fns := {} };
        { st with fns := m.insert key j }) { ts with u := st2 } (fun _ ts' => ts' = fnsState { ts with u := st2 } key j) := by
      intro a ts' h
      have e : (modify fun st : TSt => let m := st.fns; let st := { st with fns := {} };
          { st with fns := m.insert key j } : TM Unit) { ts with u := st2 } = .ok () (fnsState { ts with u := st2 } key j) := rfl
      rw [e] at h; cases h
      exact ⟨hT2.insFns hj2 hl2 htm2 hk, ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, rfl⟩
    refine tok_bind _ hmod ?_
    rintro _ ts3 hT3 hE3 rfl
    exact tok_pure j hT3 ⟨hj2, hl2, htm2⟩

theorem vlevel_inst_nil : ∀ {l : VLevel}, l.WF 0 → l.inst [] = l
  | .zero, _ => rfl
  | .succ l, h => by simp only [VLevel.inst]; rw [vlevel_inst_nil (l := l) h]
  | .max a b, h => by simp only [VLevel.inst]; rw [vlevel_inst_nil h.1, vlevel_inst_nil h.2]
  | .imax a b, h => by simp only [VLevel.inst]; rw [vlevel_inst_nil h.1, vlevel_inst_nil h.2]
  | .param i, h => absurd h (Nat.not_lt_zero _)

theorem instL_nil : ∀ {e : VExpr}, LevelsWF 0 e → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort u, h => by simp only [VExpr.instL]; rw [vlevel_inst_nil h]
  | .const c us, h => by
    simp only [VExpr.instL]
    congr 1
    exact List.map_congr_left (fun l hl => vlevel_inst_nil (h l hl)) |>.trans (List.map_id _)
  | .app f a, h => by simp only [VExpr.instL]; rw [instL_nil h.1, instL_nil h.2]
  | .lam A b, h => by simp only [VExpr.instL]; rw [instL_nil h.1, instL_nil h.2]
  | .forallE A b, h => by simp only [VExpr.instL]; rw [instL_nil h.1, instL_nil h.2]

theorem hasType_ctx {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {e T : VExpr}
    (h : env.HasType U (Γ.map normLvE) e T) : env.HasType U Γ e T :=
  h.defeqDFC hO (ctx_back hO hl hΓ)

theorem tok_ofE {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) (T : Expr) :
    TOk kp env tcx (TM.ofE T) ts (fun j ts' => ∃ s, ts' = { ts with src := s } ∧ s.Inv ∧ SStore.Ext ts.src s ∧
      j < s.size ∧ s.tm j = T) := by
  intro a ts' h
  have e : TM.onSrc (fun s => s.ofE T) ts =
      .ok (ts.src.ofE T).1 { ts with src := (ts.src.ofE T).2 } := rfl
  unfold TM.ofE at h
  simp only [bind, EStateM.bind, e] at h
  have hsp := SStore.ofE_spec hT.hs T
  rcases hr : ts.src.ofE T with ⟨o, s'⟩
  rw [hr] at h hsp
  cases o with
  | none => cases h
  | some j =>
    simp only [pure, EStateM.pure] at h
    cases h
    obtain ⟨h1, h2, h3⟩ := hsp
    obtain ⟨h4, h5⟩ := h3 _ rfl
    exact ⟨hT.ofSrc h1 h2, ⟨.refl _, h2, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
      s', rfl, h1, h2, h4, h5⟩

theorem onCtx_lvWF {env : VEnv} {U : Nat} : ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U) →
    OnCtx Γ fun _ A => A.LevelWF U
  | [], _ => trivial
  | _A :: _Γ, ⟨h, _u, hu⟩ => ⟨onCtx_lvWF h, (hu.levelWF (onCtx_lvWF h)).1⟩

theorem hasType_levelsWF {U : Nat} {Γ : List VExpr} (hon : OnCtx Γ (env.IsType U)) {e A : VExpr}
    (h : env.HasType U Γ e A) : LevelsWF U A :=
  LevelsWF.of_levelWF (IsDefEq.levelWF (env := env) h (onCtx_lvWF hon)).2.2

theorem proj_inst_eq {fn : VExpr} {lsE ls : List VLevel} (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm)
    (hc : TM.projFnOK fn ls lsE = true) :
    (if ls.isEmpty then normLvE fn else normLvE ((normLvE fn).instL ls)) = normLvE (fn.instL lsE) := by
  unfold TM.projFnOK at hc
  by_cases he : ls.isEmpty = true
  · have hl0 : lsE = [] := by
      subst hls; simpa using he
    have hw : levelsWFB 0 fn = true := by simpa [he] using hc
    simp only [he, ite_true, hl0]
    rw [instL_nil (levelsWFB_sound hw)]
  · simp only [he] at hc ⊢
    subst hls
    unfold TM.projLevelsOK at hc
    exact of_decide_eq_true hc

theorem tok_projFn {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {key : Name × Nat × Nat} {fn : VExpr} (hk : FnKey kp tcx key fn)
    {ls lsE : List VLevel} (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk kp env tcx (TM.projFn key fn ls lsE) ts (fun j ts' => j < ts'.u.s.size ∧ ts'.u.s.lvl j = 0 ∧
      ∀ L k, ts'.u.s.tm j L k = normLvE (fn.instL lsE)) := by
  unfold TM.projFn
  split
  · rename_i hc
    have hpe := proj_inst_eq hls hc
    refine tok_bind _ (tok_fnId hT hk) ?_
    rintro jf ts1 hT1 hE1 ⟨hjf, hlf, htmf⟩
    refine tok_weaken (tok_u hT1 (ok_instL hT1.hu (ls := ls) hjf)) ?_
    rintro jl ts2 hT2 hE2 ⟨st2, rfl, hEu2, hjl, hcase⟩
    refine ⟨hjl, ?_⟩
    rcases hcase with ⟨he, rfl⟩ | ⟨he, hL⟩
    · rw [if_pos he] at hpe
      exact ⟨by rw [hEu2.store.lvl _ hjf]; exact hlf, fun L k => by rw [hEu2.store.tm _ hjf, htmf, hpe]⟩
    · rw [if_neg he] at hpe
      exact ⟨hL.2.2.2.2, fun L k => by rw [hL.2.1, hEu2.store.tm _ hjf, htmf, hpe]⟩
  · refine tok_weaken (tok_u hT (ok_ofV hT.hu (fn.instL lsE))) ?_
    rintro jl ts2 hT2 hE2 ⟨st2, rfl, hEu2, hjl, html, hll, -⟩
    exact ⟨hjl, hll, html⟩



theorem tok_projImg {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {key : Name × Nat × Nat} {fn : VExpr}
    (hk : FnKey kp tcx key fn) (np : Bool) {e' : Nat} {ls : List VLevel} {ps : List Nat} (As : List VExpr)
    (lsE : List VLevel) (hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) a)
    (hAs : (ps ++ [e']).map (fun a => ts.u.s.tm a Γ.length 0) = As.map normLvE)
    (hAw : ∀ a ∈ As, LevelsWF tcx.Us.length a) (hfw : LevelsWF tcx.Us.length (fn.instL lsE))
    (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk kp env tcx (TM.projImg tcx c key fn np e' ls ps lsE) ts (fun j ts' =>
      ImgAt ts'.u.s Γ j (normLvE (appBeta (fn.instL lsE) As)) ∧ ∃ A,
        env.HasType tcx.Us.length (Γ.map normLvE) (normLvE (appBeta (fn.instL lsE) As)) A ∧
        (np = true → env.HasType tcx.Us.length (Γ.map normLvE) A (.sort .zero))) := by
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  unfold TM.projImg
  refine tok_bind _ (tok_projFn hT hk hls) ?_
  rintro jl ts2 hT2 hE12 ⟨hjl2, hll2, hjltm⟩
  have hlt2 : ∀ a ∈ ps ++ [e'], a < ts2.u.s.size ∧ ts2.u.s.Fits (Γ.map normLvE) a := fun a ha =>
    Store.Fits.lift hT.hu.store hE12.u.store (hlt a ha).1 (hlt a ha).2
  refine tok_bind _ (tok_appBetaI (ps ++ [e']) hT2 hjl2 (Store.Fits.of_lvl0 hT2.hu.store hll2) hlt2) ?_
  rintro img ts3 hT3 hE3 ⟨himg, hF3, htmimg⟩
  have hmap : (ps ++ [e']).map (fun a => ts2.u.s.tm a Γ.length 0) = As.map normLvE := by
    rw [← hAs]; exact List.map_congr_left fun x hx => by rw [hE12.tm (hlt x hx).1]
  have htm3 : ts3.u.s.tm img Γ.length 0 = normLvE (appBeta (fn.instL lsE) As) := by
    rw [htmimg, hjltm, hmap, ← normLvE_appBeta]
  have hE123 : TExt ts ts3 := hE12.trans hE3
  refine tok_bind _ (tok_u hT3 (ok_rng hT3.hu (i := img))) ?_
  rintro r ts4 hT4 hE4 ⟨st4, rfl, hEu4, rfl⟩
  by_cases hr0 : st4.s.rng img = 0
  · simp only [hr0, ↓reduceIte]
    have hI4 : ImgAt st4.s Γ img (normLvE (appBeta (fn.instL lsE) As)) :=
      ⟨Nat.lt_of_lt_of_le himg hEu4.store.size, hr0, (Store.Fits.lift hT3.hu.store hEu4.store himg hF3).2,
        by rw [hEu4.store.tm _ himg]; exact htm3⟩
    have hE1234 : TExt ts _ := hE123.trans hE4
    refine tok_bind _ (tok_check hM hI hT4 (hch.ext hE1234) hI4
      (levelsWF_normLvE (levelsWF_appBeta As _ hfw hAw))) ?_
    rintro A ts5 hT5 hE5 ⟨st5, hts5, hIA0, hty⟩
    have hIA : ImgAt ts5.u.s Γ A (st5.s.tm A Γ.length 0) := by rw [hts5]; exact hIA0
    have hI5 := hI4.le hT4.hu.store hE5.u.store
    cases np with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact tok_pure img hT5 ⟨hI5, _, hty, fun h => absurd h (by simp)⟩
    | true =>
      simp only [ite_true]
      have hpf : TOk kp env tcx (do let d ← TM.u (M.intern (.sort .zero)); TM.hasType tcx c A d)
          ts5 (fun b ts' => TExt ts5 ts' ∧
            (b = true → env.HasType tcx.Us.length (Γ.map normLvE) (st5.s.tm A Γ.length 0) (.sort .zero))) := by
        refine tok_bind _ (tok_u hT5 (ok_internN hT5.hu (x := .sort .zero) trivial)) ?_
        rintro j0 ts6 hT6 hE6 ⟨st6, rfl, hEu6, hj0, -, hn0⟩
        have hs6 := hT6.hu.store
        have hI0 : ImgAt st6.s Γ j0 (.sort .zero) :=
          ImgAt.of_closed hs6 hj0 (by rw [hs6.r_eq _ _ hn0]; rfl) (by rw [hs6.lv_eq _ _ hn0]; rfl)
            (by rw [Store.tm_node hs6 hn0]; rfl)
        refine tok_weaken (tok_hasType hM hI hT6 (hch.ext (hE1234.trans (hE5.trans hE6)))
          (hIA.le hT5.hu.store hEu6.store) hI0 (hasType_levelsWF hon hty)
          ⟨.succ .zero, .sortDF trivial trivial (show VLevel.Equiv _ _ from rfl)⟩) ?_
        rintro b ts7 hT7 hE7 ⟨st7, rfl, hb⟩
        exact ⟨hE6.trans hE7, hb⟩
      refine tok_bind _ hpf ?_
      rintro b ts6 hT6 hE6 ⟨hE56, hb⟩
      split
      · rename_i hbt
        exact tok_pure img hT6 ⟨hI5.le hT5.hu.store hE56.u.store, _, hty, fun _ => hb hbt⟩
      · exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim
  · simp only [hr0, ↓reduceIte]
    exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim

theorem tok_ite_throw {kp : Soulgem.Spec.KProfile} {α : Type} {ts : TSt} (c : Prop) [Decidable c] (e : String) {m : TM α} {Q : α → TSt → Prop}
    (hm : c → TOk kp env tcx m ts Q) : TOk kp env tcx (if c then m else (do throw e; m)) ts Q := by
  intro a ts' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact hm hc a ts' h
  · simp only [hc, ↓reduceIte] at h
    cases h






theorem tok_projSite1 {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr} {st : PSite}
    (hx : TrKt kp tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt kp tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg) (hst : siteOf kp tcx.kv.core tcx.recs S = some st)
    (he' : ImgAt ts.u.s Γ e' (normLvE imge)) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) p)
    (hpm : ps.map (fun p => ts.u.s.tm p Γ.length 0) = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm)
    :
    TOk kp env tcx (TM.projSite kp tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt kp tcx Γk Γ (.proj S i xE) img ∧ ImgAt ts'.u.s Γ j (normLvE img) ∧
        LevelsWF tcx.Us.length img) := by
  subst henv
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.projSite, hst]
  refine tok_ite_throw _ _ fun h1 => tok_ite_throw _ _ fun h2 => ?_
  have hfw : LevelsWF tcx.Us.length ((st.fn kp i).instL lsE) := levelsWFB_sound (by simpa using h2)
  have hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hps a h
    · rw [List.mem_singleton.1 h]; exact ⟨he'.1, he'.2.2.1⟩
  have hAs : (ps ++ [e']).map (fun a => ts.u.s.tm a Γ.length 0) = (psx ++ [imge]).map normLvE := by
    simp only [List.map_append, List.map_cons, List.map_nil, hpm, he'.2.2.2]
  have hAw : ∀ a ∈ psx ++ [imge], LevelsWF tcx.Us.length a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hpw a h
    · rw [List.mem_singleton.1 h]; exact hlve
  refine tok_weaken (tok_projImg hM hI hT hch (key := (S, i, 0)) (Or.inl ⟨rfl, st, hst, rfl⟩) (st.needsProof kp)
    (psx ++ [imge]) lsE hlt hAs hAw hfw hls) ?_
  rintro j ts' hT' hE' ⟨hj, A, hA, hpf⟩
  have hw : LevelsWF tcx.Us.length (appBeta ((st.fn kp i).instL lsE) (psx ++ [imge])) :=
    levelsWF_appBeta _ _ hfw hAw
  refine ⟨projImage kp st i lsE psx imge, ?_, hj, hw⟩
  have hA' : tcx.genv.HasType tcx.Us.length Γ (projImage kp st i lsE psx imge) A :=
    hasType_exact hM.ordered hl hon hw hA
  have hlen1 : lsE.length = st.uvars := by
    have := h1.2.1; rw [hls, List.length_map] at this; exact this
  have hlen2 : psx.length = st.nparams := by
    have := congrArg List.length hpm; simp only [List.length_map] at this; rw [← this]; exact h1.2.2
  exact .proj hx (inferG hT.hle hinf) (whnfG hT.hle hwh) hTT hsp hst h1.1 hlen1 hlen2 hhas hA' fun hn => hasType_ctx hM.ordered hl hon (hpf hn)

theorem tok_projSite2 {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr} {s : MSite}
    (hx : TrKt kp tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt kp tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg) (hso : siteOf kp tcx.kv.core tcx.recs S = none)
    (hst : siteOfAll kp tcx.kv.core tcx.recs S = some (.inr s))
    (he' : ImgAt ts.u.s Γ e' (normLvE imge)) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) p)
    (hpm : ps.map (fun p => ts.u.s.tm p Γ.length 0) = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk kp env tcx (TM.projSite kp tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt kp tcx Γk Γ (.proj S i xE) img ∧ ImgAt ts'.u.s Γ j (normLvE img) ∧
        LevelsWF tcx.Us.length img) := by
  subst henv
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.projSite, hso, hst]
  refine tok_ite_throw _ _ fun h1 => tok_ite_throw _ _ fun h2 => ?_
  have hfw : LevelsWF tcx.Us.length ((s.fn kp i).instL lsE) := levelsWFB_sound (by simpa using h2)
  have hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hps a h
    · rw [List.mem_singleton.1 h]; exact ⟨he'.1, he'.2.2.1⟩
  have hAs : (ps ++ [e']).map (fun a => ts.u.s.tm a Γ.length 0) = (psx ++ [imge]).map normLvE := by
    simp only [List.map_append, List.map_cons, List.map_nil, hpm, he'.2.2.2]
  have hAw : ∀ a ∈ psx ++ [imge], LevelsWF tcx.Us.length a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hpw a h
    · rw [List.mem_singleton.1 h]; exact hlve
  refine tok_weaken (tok_projImg hM hI hT hch (key := (S, i, 1)) (Or.inr ⟨rfl, s, hst, rfl⟩) (s.needsProof kp)
    (psx ++ [imge]) lsE hlt hAs hAw hfw hls) ?_
  rintro j ts' hT' hE' ⟨hj, A, hA, hpf⟩
  have hw : LevelsWF tcx.Us.length (appBeta ((s.fn kp i).instL lsE) (psx ++ [imge])) :=
    levelsWF_appBeta _ _ hfw hAw
  have hlen2 : psx.length = s.nparams + s.nidx := by
    have := congrArg List.length hpm; simp only [List.length_map] at this; rw [← this]; exact h1.2.2
  have himg : mImage kp s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge =
      appBeta ((s.fn kp i).instL lsE) (psx ++ [imge]) := by
    unfold mImage; rw [List.take_append_drop]
  refine ⟨mImage kp s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge, ?_, by rw [himg]; exact hj, by rw [himg]; exact hw⟩
  have hA' : tcx.genv.HasType tcx.Us.length Γ (mImage kp s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge) A :=
    hasType_exact hM.ordered hl hon (by rw [himg]; exact hw) (by rw [himg]; exact hA)
  have hlen1 : lsE.length = s.uvars := by
    have := h1.2.1; rw [hls, List.length_map] at this; exact this
  exact .projM hx (inferG hT.hle hinf) (whnfG hT.hle hwh) hTT hsp hst h1.1 hlen1 hlen2 hhas hA' fun hn => hasType_ctx hM.ordered hl hon (hpf hn)

theorem tok_projSite {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr}
    (hx : TrKt kp tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo kp tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt kp tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg)
    (he' : ImgAt ts.u.s Γ e' (normLvE imge)) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size ∧ ts.u.s.Fits (Γ.map normLvE) p)
    (hpm : ps.map (fun p => ts.u.s.tm p Γ.length 0) = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk kp env tcx (TM.projSite kp tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt kp tcx Γk Γ (.proj S i xE) img ∧ ImgAt ts'.u.s Γ j (normLvE img) ∧
        LevelsWF tcx.Us.length img) := by
  rcases hso : siteOf kp tcx.kv.core tcx.recs S with _ | st
  · rcases hsa : siteOfAll kp tcx.kv.core tcx.recs S with _ | (st' | s)
    · subst henv; simp only [TM.projSite, hso, hsa]; exact tok_throw _ _ _
    · subst henv; simp only [TM.projSite, hso, hsa]; exact tok_throw _ _ _
    · exact tok_projSite2 hM hI hT hch henv hx hinf hwh hTT hsp hhas hso hsa he' hlve hps hpm hpw hls
  · exact tok_projSite1 hM hI hT hch henv hx hinf hwh hTT hsp hhas hso he' hlve hps hpm hpw hls

theorem spine_store_facts {img : VExpr} {cT S' : Name} {lsX ls : List VLevel} {psx : List VExpr} {ps : List Nat}
    {s : Store} {h Timg L : Nat} (hsp : spineV img = (.const cT lsX, psx)) (hh : s.tm h L 0 = .const S' ls)
    (happ : s.tmApps (s.tm h L 0) ps L 0 = s.tm Timg L 0) (htm : s.tm Timg L 0 = normLvE img) :
    S' = cT ∧ ls = lsX.map Soulgem.SpecK.NatOps.lnorm ∧ ps.map (fun p => s.tm p L 0) = psx.map normLvE := by
  rw [tmApps_eq_appN, htm, hh] at happ
  have h1 : spineV (appN (.const S' ls) (ps.map fun p => s.tm p L 0)) = (.const S' ls, ps.map fun p => s.tm p L 0) :=
    spineV_foldl _ (fun f a h => by cases h) _
  rw [happ, spineV_normLvE, hsp] at h1
  simp only [normLvE, Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  simp only [VExpr.const.injEq] at h2
  exact ⟨h2.1.symm, h2.2.symm, h3.symm⟩

theorem map_tm_ext {ts ts' : TSt} (hE : TExt ts ts') {ps : List Nat} (hl : ∀ p ∈ ps, p < ts.u.s.size) :
    ps.map ts'.u.s.tm = ps.map ts.u.s.tm := List.map_congr_left fun p hp => hE.tm (hl p hp)

theorem tok_proj {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} {S : Name} {i x : Nat}
    (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.proj S i x)) (henv : tcx.genv = env)
    {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec) :
    TOk kp env tcx (TM.trCase kp tcx rec t c (.proj S i x)) ts (TrPost kp tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .proj S i (ts.src.tm x) := by rw [src_tm_node hT hx]; rfl
  have hbel : x < e := src_children hT hx
  have hxs : x < ts.src.size := Nat.lt_trans hbel he
  obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hxs) ?_
  intro e' ts1 hT1 hE1 hPx
  obtain ⟨imge, hTrx, hje, hwe⟩ := hPx
  have hch1 := hch.ext hE1
  refine tok_bind _ (tok_gk hT1 hch1) ?_
  rintro Γk' ts2 hT2 hE2 ⟨hΓk, hts2⟩
  subst hΓk; subst hts2
  refine tok_bind _ (tok_srcE hT1 x) ?_
  rintro xE ts3 hT3 hE3 ⟨hs, hts3⟩
  subst hs; subst hts3
  split
  · rename_i Tk hinf
    rw [hE1.srcTm hxs] at hinf
    split
    · rename_i T hwh
      refine tok_bind _ (tok_ofE hT1 T) ?_
      rintro jT ts4 hT4 hE4 ⟨s4, hts4, hs4inv, hs4ext, hjT, htmT⟩
      have hch4 := hch1.ext hE4
      have hjT4 : jT < ts4.src.size := by rw [hts4]; exact hjT
      refine tok_bind _ (hrec hT4 hch4 hjT4) ?_
      intro Timg ts5 hT5 hE5 hPT
      obtain ⟨imgT, hTrT, hjTi, hwT⟩ := hPT
      have hTjT : ts4.src.tm jT = T := by rw [hts4]; exact htmT
      rw [hTjT] at hTrT
      split
      · rename_i cT usT hf
        split
        · rename_i usE hus
          refine tok_bind _ (tok_u hT5 (ok_spine hT5.hu hjTi.1)) ?_
          rintro ⟨h, ps⟩ ts6 hT6 hE6 ⟨st6, rfl, hEu6, hhl, hpl, happ, hparts⟩
          refine tok_bind _ (tok_u hT6 (ok_node hT6.hu (i := h))) ?_
          rintro nd ts7 hT7 hE7 ⟨st7, rfl, hEu7, hnode⟩
          have hs6 := hT6.hu.store
          rw [hEu7.store.nodes _ hhl] at hnode
          cases nd with
          | const S' ls =>
            have hTI6 : ImgAt st6.s Γ Timg (normLvE imgT) := hjTi.le hT5.hu.store hEu6.store
            have hhtm6 : st6.s.tm h Γ.length 0 = .const S' ls := by rw [Store.tm_node hs6 hnode]; rfl
            obtain ⟨us', psx, hus', hsp⟩ := trK_spine_head hTrT hf
            have hus2 : us' = usE := by rw [hus'] at hus; exact Option.some.inj hus
            subst hus2
            obtain ⟨hcT, hls, hpsm⟩ := spine_store_facts (s := st6.s) hsp hhtm6 (happ _ _) hTI6.2.2.2
            subst hcT
            refine tok_ite_throw _ _ fun hS => ?_
            subst hS
            have hEa : TExt ts _ := hE1.trans (hE4.trans (hE5.trans (hE6.trans hE7)))
            have hTI7 := hTI6.le hs6 hEu7.store
            refine tok_bind _ (tok_checkSort hM hI hT7 (hch.ext hEa) hTI7 (levelsWF_normLvE hwT)) ?_
            rintro u8 ts8 hT8 hE8 ⟨st8, rfl, hcs⟩
            have hEb := hEa.trans hE8
            have hje8 : ImgAt st8.s Γ e' (normLvE imge) :=
              hje.le hT1.hu.store (hE4.trans (hE5.trans (hE6.trans (hE7.trans hE8)))).u.store
            have hTI8 := hTI7.le hT7.hu.store hE8.u.store
            refine tok_bind _ (tok_hasType hM hI hT8 (hch.ext hEb) hje8 hTI8 (levelsWF_normLvE hwe) ⟨u8, hcs⟩) ?_
            rintro b ts9 hT9 hE9 ⟨st9, rfl, hbb⟩
            refine tok_ite_throw _ _ fun hb => ?_
            have hhas : tcx.genv.HasType tcx.Us.length Γ imge imgT :=
              back_hasType hM.ordered hl hon hwe hwT hcs (hbb hb)
            have hlv_head : psx.foldl .app (.const S' (padL tcx.kv.small S' .zero us')) = imgT := by
              have := foldl_spineV imgT; rw [hsp] at this; exact this
            have hpw : ∀ a ∈ psx, LevelsWF tcx.Us.length a := by
              intro a ha
              refine LevelsWF.apps_args psx (.const S' (padL tcx.kv.small S' .zero us')) ?_ a ha
              rw [hlv_head]; exact hwT
            have hps6 : ∀ p ∈ ps, p < st6.s.size ∧ st6.s.Fits (Γ.map normLvE) p := fun p hp =>
              ⟨hpl p hp, Store.Fits.of_fromL hs6 (fun e he => by rw [List.mem_singleton.1 he]; exact hTI6.2.2.1)
                (hparts p (List.mem_cons_of_mem _ hp)).2⟩
            have hle69 : st6.s.Le st9.s := (hE7.trans (hE8.trans hE9)).u.store
            have hps9 : ∀ p ∈ ps, p < st9.s.size ∧ st9.s.Fits (Γ.map normLvE) p := fun p hp =>
              Store.Fits.lift hs6 hle69 (hps6 p hp).1 (hps6 p hp).2
            have hpm9 : ps.map (fun p => st9.s.tm p Γ.length 0) = psx.map normLvE := by
              rw [← hpsm]; exact List.map_congr_left fun p hp => by rw [hle69.tm p (hps6 p hp).1]
            refine tok_weaken (tok_projSite hM hI hT9 (hch.ext (hEb.trans hE9)) rfl hTrx hinf hwh hTrT hsp hhas
              (hje8.le hT8.hu.store hE9.u.store) hwe hps9 hpm9 hpw hls) ?_
            rintro j ts' hT' hE' ⟨img, hTrI, hI', hw⟩
            exact ⟨img, by rw [hsrc]; exact hTrI, hI', hw⟩
          | bvar _ | sort _ | app _ _ | lam _ _ | pi _ _ | fvar _ _ | lit _ => exact tok_throw _ _ _
        · exact tok_throw _ _ _
      · exact tok_throw _ _ _
    · exact tok_throw _ _ _
  · exact tok_throw _ _ _

/-- The state after `tr` records an image. -/
abbrev memoState (ts : TSt) (t e j : Nat) : TSt := { ts with memo := ts.memo.insert (t, e) j }

theorem TOK.insMemo {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e j : Nat} (he : e < ts.src.size)
    {img : VExpr} (hTr : TrKt kp tcx Γk Γ (ts.src.tm e) img) (hm : ImgAt ts.u.s Γ j (normLvE img))
    (hw : LevelsWF tcx.Us.length img) : TOK kp env tcx (memoState ts t e j) where
  hu := hT.hu
  hle := hT.hle
  low := hT.low
  cl := hT.cl
  hx := hT.hx
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids h := hT.ids h
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG h := hT.tcG h
  ctx h := hT.ctx h
  fns hf := hT.fns hf
  pm hp := hT.pm hp
  memoT {t' e' j'} hm' := by
    simp only [Std.HashMap.getElem?_insert] at hm'
    split at hm'
    · rename_i hk
      have : (t, e) = (t', e') := by simpa using hk
      cases this
      exact hch.lt hT.t0.1
    · exact hT.memoT hm'
  memo {t' e' j'} hm' {c' Γk' Γ'} h' := by
    simp only [Std.HashMap.getElem?_insert] at hm'
    split at hm'
    · rename_i hk
      have h1 : (t, e) = (t', e') := by simpa using hk
      cases h1
      cases hm'
      obtain ⟨rfl, rfl, rfl⟩ := hch.unique h'
      exact ⟨he, img, hTr, hm, hw⟩
    · exact hT.memo hm' h'

/-! ### The pure translator (`TM.trP`): images without premises, typed once in the asking context -/

theorem lookup_getElem? : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr}, Lookup Γ i A → ∃ B, Γ[i]? = some B := by
  intro Γ i A h
  induction h with
  | zero => exact ⟨_, rfl⟩
  | succ _ ih => simpa using ih

theorem TrP.trK {kp : Soulgem.Spec.KProfile} (hO : tcx.genv.Ordered) {e : Expr} {img : VExpr} (h : TrP kp tcx e img) :
    ∀ {Γk : List Expr} {Γ : List VExpr}, (∀ A ∈ Γ, LevelsWF tcx.Us.length A) →
      OnCtx (Γ.map normLvE) (tcx.genv.IsType tcx.Us.length) → LevelsWF tcx.Us.length img →
      VExpr.WF tcx.genv tcx.Us.length (Γ.map normLvE) (normLvE img) → TrKt kp tcx Γk Γ e img := by
  induction h with
  | bvar =>
    intro Γk Γ _ hon _ hwf
    obtain ⟨V, hV⟩ := hwf
    obtain ⟨A, hA⟩ := HasType.bvar_inv hO hon hV
    obtain ⟨B, hB⟩ := lookup_getElem? hA
    rw [List.getElem?_map] at hB
    obtain ⟨B', hB', -⟩ := Option.map_eq_some_iff.1 hB
    exact .bvar hB'
  | leaf h => intro Γk Γ _ _ _ _; exact h Γk Γ
  | app _ _ ihf iha =>
    intro Γk Γ hl hon hw hwf
    obtain ⟨V, hV⟩ := hwf
    obtain ⟨A, B, hf, ha⟩ := HasType.app_inv hO hon hV
    exact .app (hasType_exact hO hl hon hw.1 hf) (hasType_exact hO hl hon hw.2 ha) (ihf hl hon hw.1 ⟨_, hf⟩)
      (iha hl hon hw.2 ⟨_, ha⟩)
  | lam _ _ iht ihb =>
    intro Γk Γ hl hon hw hwf
    obtain ⟨V, hV⟩ := hwf
    obtain ⟨⟨u, ht⟩, hb⟩ := HasType.lam_inv hO hon hV
    have hl' := List.forall_mem_cons.2 ⟨hw.1, hl⟩
    exact .lam (isType_exact hO hl hon hw.1 ht) (iht hl hon hw.1 ⟨_, ht⟩) (ihb hl' ⟨hon, ⟨u, ht⟩⟩ hw.2 hb)
  | forallE _ _ iht ihb =>
    intro Γk Γ hl hon hw hwf
    obtain ⟨V, hV⟩ := hwf
    obtain ⟨⟨u, ht⟩, ⟨v, hb⟩⟩ := HasType.forallE_inv hO hV
    have hl' := List.forall_mem_cons.2 ⟨hw.1, hl⟩
    have hon' : OnCtx ((_ :: Γ).map normLvE) (tcx.genv.IsType tcx.Us.length) := ⟨hon, ⟨u, ht⟩⟩
    exact .forallE (isType_exact hO hl hon hw.1 ht) (isType_exact hO hl' hon' hw.2 hb) (iht hl hon hw.1 ⟨_, ht⟩)
      (ihb hl' hon' hw.2 ⟨_, hb⟩)

theorem TrKt.sort_any {kp : Soulgem.Spec.KProfile} {Γk : List Expr} {Γ : List VExpr} {u : Level} {img : VExpr}
    (h : TrKt kp tcx Γk Γ (.sort u) img) (Γk' : List Expr) (Γ' : List VExpr) : TrKt kp tcx Γk' Γ' (.sort u) img := by
  cases h with
  | sort h1 => exact .sort h1

theorem TrKt.const_any {kp : Soulgem.Spec.KProfile} {Γk : List Expr} {Γ : List VExpr} {k : Name} {us : List Level} {img : VExpr}
    (h : TrKt kp tcx Γk Γ (.const k us) img) (Γk' : List Expr) (Γ' : List VExpr) :
    TrKt kp tcx Γk' Γ' (.const k us) img := by
  cases h with
  | const h1 h2 h3 => exact .const h1 h2 h3

theorem TrKt.lit_any {kp : Soulgem.Spec.KProfile} {Γk : List Expr} {Γ : List VExpr} {l : Literal} {img : VExpr}
    (h : TrKt kp tcx Γk Γ (.lit l) img) (Γk' : List Expr) (Γ' : List VExpr) : TrKt kp tcx Γk' Γ' (.lit l) img := by
  cases h with
  | litNat h1 => exact .litNat h1
  | litStr h1 => exact .litStr h1
  | litStrQ h1 h2 => exact .litStrQ h1 h2
  | litStrV h1 h2 h3 => exact .litStrV h1 h2 h3

/-- What `trP` delivers: a `TrP` image of source id `e` (read in `ts`), its store id in `ts'`. -/
def PureImg (kp : Soulgem.Spec.KProfile) (tcx : TCx) (ts : TSt) (e j : Nat) (ts' : TSt) : Prop :=
  ∃ img, TrP kp tcx (ts.src.tm e) img ∧ j < ts'.u.s.size ∧ ts'.u.s.lvl j = 0 ∧
    (∀ L k, ts'.u.s.tm j L k = normLvE img) ∧ LevelsWF tcx.Us.length img

theorem PureImg.mono {kp : Soulgem.Spec.KProfile} {ts ts1 ts2 : TSt} (hE : TExt ts1 ts2) {e j : Nat} (h : PureImg kp tcx ts e j ts1) :
    PureImg kp tcx ts e j ts2 := by
  obtain ⟨img, h1, h2, h3, h4, h5⟩ := h
  exact ⟨img, h1, hE.lt h2, by rw [hE.u.store.lvl _ h2]; exact h3, fun L k => by rw [hE.tm h2]; exact h4 L k, h5⟩

/-- `trP`'s recursive calls' contract. -/
def PRecSpec (kp : Soulgem.Spec.KProfile) (env : VEnv) (tcx : TCx) (rec : Nat → TM (Option Nat)) : Prop :=
  ∀ {ts : TSt}, TOK kp env tcx ts → ∀ {e : Nat}, e < ts.src.size →
    TOk kp env tcx (rec e) ts (fun r ts' => ∀ j, r = some j → PureImg kp tcx ts e j ts')

abbrev pmState (ts : TSt) (e j : Nat) : TSt := { ts with pm := ts.pm.insert e j }

theorem TOK.insPm {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {e j : Nat} (h : PureImg kp tcx ts e j ts) (he : e < ts.src.size) :
    TOK kp env tcx (pmState ts e j) where
  hu := hT.hu
  hle := hT.hle
  low := hT.low
  cl := hT.cl
  hx := hT.hx
  hs := hT.hs
  hlen := hT.hlen
  t0 := hT.t0
  ids h := hT.ids h
  tcSid := hT.tcSid
  tcAll := hT.tcAll
  tcG h := hT.tcG h
  ctx h := hT.ctx h
  fns hf := hT.fns hf
  memoT hm := hT.memoT hm
  memo {t e j} hm {c Γk Γ} h := hT.memo hm h
  pm {e' j'} hp := by
    simp only [Std.HashMap.getElem?_insert] at hp
    split at hp
    · rename_i hk
      have h1 : e = e' := by simpa using hk
      subst h1
      cases hp
      obtain ⟨img, h1, h2, h3, h4, h5⟩ := h
      exact ⟨he, h2, h3, img, h1, h4, h5⟩
    · exact hT.pm hp

theorem Store.tm_lvl0 {s : Store} (hs : s.Inv) (i : Nat) :
    ∀ L k L' k', s.lvl i = 0 → s.tm i L k = s.tm i L' k' := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro L k L' k' hl
  cases hx : s.nodes[i]? with
  | none => rw [Store.tm_none hs hx, Store.tm_none hs hx]
  | some x =>
    have hb := (hs.node i x hx).1
    have hlx := hs.lv_eq i x hx
    rw [Store.tm_node hs hx, Store.tm_node hs hx]
    cases x with
    | bvar j => rfl
    | sort u => rfl
    | const c us => rfl
    | app a b | lam a b | pi a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx
      have ha : s.lvl a = 0 := by simp only [Store.lvl] at hl hlx ⊢; omega
      have hb' : s.lvl b = 0 := by simp only [Store.lvl] at hl hlx ⊢; omega
      simp only [Node.denote]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl, ih a hb.1 L k L' k' ha]
      first | rw [ih b hb.2 L k L' k' hb'] | rw [ih b hb.2 L (k + 1) L' (k' + 1) hb']
    | fvar l A => simp only [Node.level] at hlx; simp only [Store.lvl] at hl hlx; omega
    | lit n => rfl

theorem tok_trPNode {kp : Soulgem.Spec.KProfile} (henv : tcx.genv = env) (hN : tcx.natRec = true → NatRec tcx.recs)
    {rec : Nat → TM (Option Nat)} (hrec : PRecSpec kp env tcx rec) {ts : TSt} (hT : TOK kp env tcx ts) {e : Nat}
    (he : e < ts.src.size) {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    TOk kp env tcx (TM.trPNode kp tcx rec x) ts (fun r ts' => ∀ j, r = some j → PureImg kp tcx ts e j ts') := by
  have leaf : ∀ (P : TM Nat), TOk kp env tcx P ts (TrPost kp tcx ts [] [] e) → (∀ img, TrKt kp tcx [] [] (ts.src.tm e) img →
      ∀ Γk Γ, TrKt kp tcx Γk Γ (ts.src.tm e) img) →
      TOk kp env tcx (do return some (← P)) ts (fun r ts' => ∀ j, r = some j → PureImg kp tcx ts e j ts') := by
    intro P hP hany
    refine tok_bind _ hP fun j ts1 hT1 _ hj => tok_pure _ hT1 fun j' h => ?_
    cases h
    obtain ⟨img, h1, h2, h3⟩ := hj
    have hl0 : ts1.u.s.lvl j = 0 := by have := h2.2.2.1.1; simp only [List.map_nil, List.length_nil] at this; omega
    exact ⟨img, .leaf (hany img h1), h2.1, hl0,
      fun L k => by rw [Store.tm_lvl0 hT1.hu.store j L k 0 0 hl0]; exact h2.2.2.2, h3⟩
  cases x with
  | bvar i =>
    have hsrc : ts.src.tm e = .bvar i := by rw [src_tm_node hT hx]; rfl
    simp only [TM.trPNode]
    refine tok_bind _ (tok_u hT (ok_internN hT.hu (x := .bvar i) trivial)) ?_
    rintro j ts1 hT1 _ ⟨st, rfl, hEu, hj, htm, hn⟩
    refine tok_pure _ hT1 fun j' h => ?_
    cases h
    exact ⟨.bvar i, by rw [hsrc]; exact .bvar, hj, by rw [hT1.hu.store.lv_eq j _ hn]; rfl,
      fun L k => by rw [htm]; rfl, trivial⟩
  | sort l =>
    have hsrc : ts.src.tm e = .sort l := by rw [src_tm_node hT hx]; rfl
    exact leaf _ (tok_sort hT TCh.zero he hx henv) fun img h => by rw [hsrc] at h ⊢; exact h.sort_any
  | const k us =>
    have hsrc : ts.src.tm e = .const k us := by rw [src_tm_node hT hx]; rfl
    exact leaf _ (tok_const hT TCh.zero he hx henv) fun img h => by rw [hsrc] at h ⊢; exact h.const_any
  | lit l =>
    have hsrc : ts.src.tm e = .lit l := by rw [src_tm_node hT hx]; rfl
    cases l with
    | natVal m => exact leaf _ (tok_litNat hT TCh.zero he hx henv hN) fun img h => by rw [hsrc] at h ⊢; exact h.lit_any
    | strVal s => exact leaf _ (tok_litStr hT TCh.zero he hx) fun img h => by rw [hsrc] at h ⊢; exact h.lit_any
    | byteArrayVal _ => exact leaf _ tok_litByte fun img h => by rw [hsrc] at h ⊢; exact h.lit_any
  | letE => simp only [TM.trPNode]; exact tok_pure _ hT fun _ h => by cases h
  | proj => simp only [TM.trPNode]; exact tok_pure _ hT fun _ h => by cases h
  | app f a =>
    have hsrc : ts.src.tm e = .app (ts.src.tm f) (ts.src.tm a) := by rw [src_tm_node hT hx]; rfl
    have hbel : f < e ∧ a < e := src_children hT hx
    simp only [TM.trPNode]
    refine tok_bind _ (hrec hT (Nat.lt_trans hbel.1 he)) fun o1 ts1 hT1 hE1 hP1 => ?_
    refine tok_bind _ (hrec hT1 (hE1.srcLt (Nat.lt_trans hbel.2 he))) fun o2 ts2 hT2 hE2 hP2 => ?_
    split
    · rename_i f' a'
      obtain ⟨imgf, hTrf, hjf, hlf, hmf, hwf⟩ := (hP1 f' rfl).mono hE2
      obtain ⟨imga, hTra, hja, hla, hma, hwa⟩ := hP2 a' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTra
      refine tok_bind _ (tok_u hT2 (ok_internN hT2.hu (x := .app f' a') ⟨hjf, hja⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm, hn⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.app imgf imga, by rw [hsrc]; exact .app hTrf hTra, hj, ?_, fun L k => ?_, ⟨hwf, hwa⟩⟩
      · rw [hT3.hu.store.lv_eq j _ hn]
        show max (st.s.lvl f') (st.s.lvl a') = 0
        rw [hEu.store.lvl _ hjf, hEu.store.lvl _ hja, hlf, hla]; rfl
      · rw [htm]; show VExpr.app (ts2.u.s.tm f' L k) (ts2.u.s.tm a' L (k)) = _
        rw [hmf, hma]; rfl
    · exact tok_pure _ hT2 fun _ h => by cases h
  | lam n ty b bi =>
    have hsrc : ts.src.tm e = .lam n (ts.src.tm ty) (ts.src.tm b) bi := by rw [src_tm_node hT hx]; rfl
    have hbel : ty < e ∧ b < e := src_children hT hx
    simp only [TM.trPNode]
    refine tok_bind _ (hrec hT (Nat.lt_trans hbel.1 he)) fun o1 ts1 hT1 hE1 hP1 => ?_
    refine tok_bind _ (hrec hT1 (hE1.srcLt (Nat.lt_trans hbel.2 he))) fun o2 ts2 hT2 hE2 hP2 => ?_
    split
    · rename_i t' b'
      obtain ⟨imgT, hTrT, hjT, hlT, hmT, hwT⟩ := (hP1 t' rfl).mono hE2
      obtain ⟨imgB, hTrB, hjB, hlB, hmB, hwB⟩ := hP2 b' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTrB
      refine tok_bind _ (tok_u hT2 (ok_internN hT2.hu (x := .lam t' b') ⟨hjT, hjB⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm, hn⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.lam imgT imgB, by rw [hsrc]; exact .lam hTrT hTrB, hj, ?_, fun L k => ?_, ⟨hwT, hwB⟩⟩
      · rw [hT3.hu.store.lv_eq j _ hn]
        show max (st.s.lvl t') (st.s.lvl b') = 0
        rw [hEu.store.lvl _ hjT, hEu.store.lvl _ hjB, hlT, hlB]; rfl
      · rw [htm]; show VExpr.lam (ts2.u.s.tm t' L k) (ts2.u.s.tm b' L (k + 1)) = _
        rw [hmT, hmB]; rfl
    · exact tok_pure _ hT2 fun _ h => by cases h
  | pi n ty b bi =>
    have hsrc : ts.src.tm e = .forallE n (ts.src.tm ty) (ts.src.tm b) bi := by rw [src_tm_node hT hx]; rfl
    have hbel : ty < e ∧ b < e := src_children hT hx
    simp only [TM.trPNode]
    refine tok_bind _ (hrec hT (Nat.lt_trans hbel.1 he)) fun o1 ts1 hT1 hE1 hP1 => ?_
    refine tok_bind _ (hrec hT1 (hE1.srcLt (Nat.lt_trans hbel.2 he))) fun o2 ts2 hT2 hE2 hP2 => ?_
    split
    · rename_i t' b'
      obtain ⟨imgT, hTrT, hjT, hlT, hmT, hwT⟩ := (hP1 t' rfl).mono hE2
      obtain ⟨imgB, hTrB, hjB, hlB, hmB, hwB⟩ := hP2 b' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTrB
      refine tok_bind _ (tok_u hT2 (ok_internN hT2.hu (x := .pi t' b') ⟨hjT, hjB⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm, hn⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.forallE imgT imgB, by rw [hsrc]; exact .forallE hTrT hTrB, hj, ?_, fun L k => ?_, ⟨hwT, hwB⟩⟩
      · rw [hT3.hu.store.lv_eq j _ hn]
        show max (st.s.lvl t') (st.s.lvl b') = 0
        rw [hEu.store.lvl _ hjT, hEu.store.lvl _ hjB, hlT, hlB]; rfl
      · rw [htm]; show VExpr.forallE (ts2.u.s.tm t' L k) (ts2.u.s.tm b' L (k + 1)) = _
        rw [hmT, hmB]; rfl
    · exact tok_pure _ hT2 fun _ h => by cases h

theorem tok_trP {kp : Soulgem.Spec.KProfile} (henv : tcx.genv = env) (hN : tcx.natRec = true → NatRec tcx.recs) :
    ∀ n, PRecSpec kp env tcx (TM.trP kp tcx n)
  | 0 => by
    intro hT e he
    simp only [TM.trP]
    exact tok_pure _ hT fun _ h => by cases h
  | n + 1 => by
    intro hT e he
    rename_i ts
    unfold TM.trP
    refine tok_bind _ (tok_get hT) ?_
    rintro s ts1 hT1 hE1 ⟨hs, hts⟩
    subst hs; subst hts
    split
    · rename_i j hj
      obtain ⟨-, hjs, hl, img, hP, hm, hw⟩ := hT.pm hj
      exact tok_pure _ hT fun j' h => by cases h; exact ⟨img, hP, hjs, hl, hm, hw⟩
    · refine tok_bind _ (tok_get hT) ?_
      rintro s ts1 hT1 hE1 ⟨hs, hts⟩
      subst hs; subst hts
      split
      · exact tok_pure _ hT fun _ h => by cases h
      have hx := NTab.getElem?_eq_some he
      refine tok_bind _ (tok_snode hT hx) ?_
      rintro x ts2 hT2 hE2 ⟨hx', hts2⟩
      subst x ts2
      refine tok_bind _ (tok_trPNode henv hN (tok_trP henv hN n) hT he hx) ?_
      intro r ts3 hT3 hE3 hr
      split
      · rename_i j
        have hP := hr j rfl
        have he3 : e < ts3.src.size := hE3.srcLt he
        have hP3 : PureImg kp tcx ts3 e j ts3 := by
          obtain ⟨img, h1, h2, h3, h4, h5⟩ := hP
          exact ⟨img, by rw [hE3.srcTm he]; exact h1, h2, h3, h4, h5⟩
        have hmodify : TOk kp env tcx (modify fun st : TSt => let m := st.pm; let st := { st with pm := {} };
            { st with pm := m.insert e j } : TM Unit) ts3 (fun _ ts' => ts' = pmState ts3 e j) := by
          intro a ts' h
          have e1 : (modify fun st : TSt => let m := st.pm; let st := { st with pm := {} };
              { st with pm := m.insert e j } : TM Unit) ts3 = .ok () (pmState ts3 e j) := rfl
          rw [e1] at h; cases h
          exact ⟨hT3.insPm hP3 he3, ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩,
            ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, rfl⟩
        refine tok_bind _ hmodify ?_
        rintro _ ts4 hT4 _ hts4
        subst hts4
        exact tok_pure _ hT4 fun j' h => by cases h; exact hP
      · have hmodify : TOk kp env tcx (modify fun st : TSt => let p := st.pn; let st := { st with pn := {} };
            { st with pn := p.insert e } : TM Unit) ts3 (fun _ _ => True) := by
          intro a ts' h
          have e1 : (modify fun st : TSt => let p := st.pn; let st := { st with pn := {} };
              { st with pn := p.insert e } : TM Unit) ts3 = .ok () { ts3 with msk := ts3.msk, pn := ts3.pn.insert e } :=
            rfl
          rw [e1] at h; cases h
          exact ⟨hT3.setAux _ _, TExt.aux _ _ _, trivial⟩
        refine tok_bind _ hmodify ?_
        rintro _ ts4 hT4 _ _
        exact tok_pure _ hT4 fun _ h => by cases h

theorem tok_trCase {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec)
    {e : Nat} (he : e < ts.src.size) {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    TOk kp env tcx (TM.trCase kp tcx rec t c x) ts (TrPost kp tcx ts Γk Γ e) := by
  cases x with
  | bvar i => exact tok_bvar hT hch he hx
  | sort l => exact tok_sort hT hch he hx henv
  | const k us => exact tok_const hT hch he hx henv
  | app f a => exact tok_app hM hI hT hch he hx henv hrec
  | lam n ty b bi => exact tok_lam hM hI hT hch he hx henv hrec
  | pi n ty b bi => exact tok_pi hM hI hT hch he hx henv hrec
  | letE n ty v b nd => exact tok_letE hM hI hT hch he hx henv hrec
  | lit l =>
    cases l with
    | natVal m => exact tok_litNat hT hch he hx henv hN
    | strVal s => exact tok_litStr hT hch he hx
    | byteArrayVal _ => exact tok_litByte
  | proj S i y => exact tok_proj hM hI hT hch he hx henv hrec

theorem tok_trNode {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec)
    {e : Nat} (he : e < ts.src.size) : TOk kp env tcx (TM.trNode kp tcx rec t e) ts (TrPost kp tcx ts Γk Γ e) := by
  unfold TM.trNode
  refine tok_bind _ (tok_ucx hT hch) ?_
  rintro c' ts1 hT1 hE1 ⟨hc', hts1⟩
  subst c' ts1
  refine tok_bind _ (tok_trP henv hN M.depth hT he) ?_
  intro o ts2 hT2 hE2 ho
  split
  · rename_i j
    obtain ⟨img, hP, hj, hl0, hm, hw⟩ := ho j rfl
    obtain ⟨⟨-, -, -, hon⟩, hl⟩ := hT.ctx hch
    have hq2 := (hT2.ctx (hch.ext hE2)).1
    refine tok_bind _ (tok_u hT2 (ok_rng hT2.hu (i := j))) ?_
    rintro r ts3 hT3 hE3 ⟨st3, rfl, hEu3, rfl⟩
    have hle3 := hEu3.store
    have hj3 : j < st3.s.size := Nat.lt_of_lt_of_le hj hle3.size
    have hm3 : ∀ L k, st3.s.tm j L k = normLvE img := fun L k => by rw [hle3.tm _ hj]; exact hm L k
    have hl3 : st3.s.lvl j = 0 := by rw [hle3.lvl _ hj]; exact hl0
    have hE23 := hE2.trans hE3
    dsimp only
    split
    · rename_i hr0
      simp only [pure_bind]
      have hIx : ImgAt st3.s Γ j (normLvE img) := ⟨hj3, hr0, Store.Fits.of_lvl0 hT3.hu.store hl3, hm3 _ _⟩
      refine tok_bind _ (tok_check hM hI hT3 (hch.ext hE23) hIx (levelsWF_normLvE hw)) ?_
      rintro T ts6 hT6 hE6 ⟨st6, rfl, -, hty⟩
      exact tok_pure _ hT6 ⟨img, by subst henv; exact hP.trK hM.ordered hl hon hw ⟨_, hty⟩,
        hIx.le hT3.hu.store hE6.u.store, hw⟩
    · refine tok_bind _ (tok_xsOf hT3 t) ?_
      rintro xs ts4 hT4 hE4 ⟨rfl, rfl⟩
      refine tok_bind _ (tok_u hT3 (ok_openL hT3.hu (hq2.ext hT2.hu hEu3) hj3 hm3 hl3)) ?_
      rintro a ts5 hT5 hE5 ⟨st5, rfl, -, h1, h2, h3, h4⟩
      have hIx : ImgAt st5.s Γ a (normLvE img) := ⟨h1, h2, h3, h4⟩
      refine tok_bind _ (tok_check hM hI hT5 (hch.ext (hE23.trans hE5)) hIx (levelsWF_normLvE hw)) ?_
      rintro T ts6 hT6 hE6 ⟨st6, rfl, -, hty⟩
      exact tok_pure _ hT6 ⟨img, by subst henv; exact hP.trK hM.ordered hl hon hw ⟨_, hty⟩,
        hIx.le hT5.hu.store hE6.u.store, hw⟩
  · have he2 : e < ts2.src.size := hE2.srcLt he
    have hx2 : ts2.src.nodes[e]? = some ts2.src.nodes[e] := NTab.getElem?_eq_some he2
    refine tok_bind _ (tok_snode hT2 hx2) ?_
    rintro x ts3 hT3 hE3 ⟨hx', hts3⟩
    subst x ts3
    refine tok_weaken (tok_trCase hM hI hT2 (hch.ext hE2) henv hN hrec he2 hx2) ?_
    intro j ts4 _ _ hP
    exact hP.ext hE2 he

/-! ### Class T: a node translated one context out and lifted (`trLow`) -/

theorem tok_smask {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) (e : Nat) :
    TOk kp env tcx (TM.smask e) ts (fun _ _ => True) := by
  intro a ts' h
  have e1 : TM.smask e ts = .ok ((TM.smaskGo ts.src e).run ts.msk).1
      { ts with msk := ((TM.smaskGo ts.src e).run ts.msk).2, pn := ts.pn } := rfl
  rw [e1] at h; cases h
  exact ⟨hT.setAux _ _, TExt.aux _ _ _, trivial⟩

theorem parentOf_tch {kp : Soulgem.Spec.KProfile} {tc : Array (Nat × Nat × Nat)} {src : SStore} :
    ∀ (k t to : Nat), TM.parentOf tc k t = some to → ∀ {c : Nat} {Γk : List Expr} {Γ : List VExpr},
      TCh kp tcx tc src t c Γk Γ → ∃ (c' : Nat) (Γk' : List Expr) (Γ' : List VExpr) (Δk : List Expr) (Δ : List VExpr), TCh kp tcx tc src to c' Γk' Γ' ∧
        Γk = Δk ++ Γk' ∧ Γ = Δ ++ Γ' ∧ Δ.length = k ∧ Δk.length = k
  | 0, t, to, h, c, Γk, Γ, hch => by
    simp only [TM.parentOf, Option.some.injEq] at h
    subst h
    exact ⟨c, Γk, Γ, [], [], hch, rfl, rfl, rfl, rfl⟩
  | k + 1, t, to, h, c, Γk, Γ, hch => by
    cases hch with
    | zero => simp [TM.parentOf] at h
    | @succ _ p sid _ cp Γk0 Γ0 img htc ht hp _ hpch _ =>
      simp only [TM.parentOf, Nat.ne_of_gt ht, ↓reduceIte, htc, hp] at h
      obtain ⟨c', Γk', Γ', Δk, Δ, h1, h2, h3, h4, h5⟩ := parentOf_tch k p to h hpch
      exact ⟨c', Γk', Γ', src.tm sid :: Δk, img :: Δ, h1, by rw [h2]; rfl, by rw [h3]; rfl, by simp [h4],
        by simp [h5]⟩

theorem tok_lowerT {kp : Soulgem.Spec.KProfile} {ts : TSt} (hT : TOK kp env tcx ts) {k e : Nat} (he : e < ts.src.size) :
    TOk kp env tcx (TM.lowerT k e) ts (fun o ts' => ∀ j, o = some j → j < ts'.src.size ∧
      ts.src.tm e = liftE k (ts'.src.tm j) 0) := by
  intro a ts' h
  have hspec := slowerGo_spec e k 0 (ts.src, {}, ts.lowM) hT.hs hT.low he
  simp only [TM.lowerT] at h
  cases hr : EStateM.run (slowerGo k e 0) (ts.src, ∅, ts.lowM) with
  | ok o c' =>
    obtain ⟨s', m', l'⟩ := c'
    simp only [hr] at h
    cases h
    obtain ⟨hI, hE, hM, -, hr'⟩ := hspec _ (s', m', l') hr
    exact ⟨(hT.ofSrc hI hE).setLow hM,
      ⟨.refl _, hE, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, hr'⟩
  | error x c' =>
    obtain ⟨s', m', l'⟩ := c'
    simp only [hr] at h
    cases h

theorem Store.Fits.append {s : Store} (hs : s.Inv) {Γ : List VExpr} {e : Nat} (Δ : List VExpr)
    (h : s.Fits Γ e) : s.Fits (Δ ++ Γ) e := by
  induction Δ with
  | nil => exact h
  | cons B Δ ih => exact Store.Fits.cons hs B ih

theorem tok_trLow {kp : Soulgem.Spec.KProfile} (hO : tcx.genv.Ordered)
    (hC : LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed kp tcx.kv.core tcx.recs) {ts : TSt} (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec)
    {e : Nat} (he : e < ts.src.size) :
    TOk kp env tcx (TM.trLow rec t e) ts (fun o ts' => ∀ r, o = some r → TrPost kp tcx ts Γk Γ e r ts') := by
  unfold TM.trLow
  refine tok_bind _ (tok_smask hT e) ?_
  rintro m ts1 hT1 hE1 -
  dsimp only
  split
  · refine tok_bind _ (tok_get hT1) ?_
    rintro s ts2 hT2 hE2 ⟨rfl, rfl⟩
    split
    · rename_i to hto
      obtain ⟨c', Γk', Γ', Δk, Δ, hch', hΓk, hΓ, hlen, hlenk⟩ := parentOf_tch _ _ _ hto (hch.ext hE1)
      refine tok_bind _ (tok_lowerT hT1 (hE1.srcLt he)) ?_
      rintro o ts3 hT3 hE3 ho
      split
      · rename_i e'
        obtain ⟨he', hte⟩ := ho e' rfl
        refine tok_bind _ (hrec hT3 (hch'.ext hE3) he') ?_
        rintro img ts4 hT4 hE4 ⟨img0, hTr0, hi4, hw4⟩
        refine tok_pure _ hT4 fun r' hr' => ?_
        cases hr'
        have hs4 := hT4.hu.store
        have hlv4 : ts4.u.s.lvl img ≤ Γ'.length := by simpa using hi4.2.2.1.1
        refine ⟨img0.liftN (Hx.tz (m >>> 1)) 0, ?_, ⟨hi4.1, hi4.2.1, ?_, ?_⟩, (levelsWF_liftN img0 _ 0).2 hw4⟩
        · have hTr := trK_weakK hO hC.1 hC.2.1 hC.2.2 hTr0 (Ctx.LiftN.zero Δ hlen) (KLiftN.zero Δk hlenk)
          rw [← hE1.srcTm he, hte, hΓ, hΓk]
          exact hTr
        · rw [hΓ, List.map_append]; exact Store.Fits.append hs4 _ hi4.2.2.1
        · rw [hΓ, List.length_append, Nat.add_comm, Store.tm_weak hs4 _ img _ 0 hlv4 (by rw [hi4.2.1]; exact Nat.le_refl 0),
            hi4.2.2.2, ← hlen, normLvE_liftN]
      · exact tok_pure _ hT3 fun _ h => by cases h
    · exact tok_pure _ hT2 fun _ h => by cases h
  · exact tok_pure _ hT1 fun _ h => by cases h

theorem tok_trOne {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK kp env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec kp env tcx rec)
    {e : Nat} (he : e < ts.src.size) : TOk kp env tcx (TM.trOne kp tcx rec t e) ts (TrPost kp tcx ts Γk Γ e) := by
  unfold TM.trOne
  have hlow : TOk kp env tcx (if tcx.cl then TM.trLow rec t e else pure none) ts
      (fun o ts' => ∀ r, o = some r → TrPost kp tcx ts Γk Γ e r ts') := by
    split
    · rename_i hcl
      exact tok_trLow (by rw [henv]; exact hM.ordered) (hT.cl hcl) hT hch hrec he
    · exact tok_pure _ hT fun _ h => by cases h
  refine tok_bind _ hlow ?_
  intro o ts1 hT1 hE1 ho
  cases o with
  | some r => exact tok_pure r hT1 (ho r rfl)
  | none =>
    exact tok_weaken (tok_trNode hM hI hT1 (hch.ext hE1) henv hN hrec (hE1.srcLt he))
      fun j ts2 _ _ hP => hP.ext hE1 he

theorem tr_ok {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) : ∀ n, RecSpec kp env tcx (TM.tr kp tcx n)
  | 0 => by
    intro hT t c Γk Γ hch e he a ts' h
    simp only [TM.tr] at h
    cases h
  | n + 1 => by
    rename_i ts
    intro hT t c Γk Γ hch e he
    unfold TM.tr
    refine tok_bind _ (tok_get hT) ?_
    rintro s ts1 hT1 hE1 ⟨hs, hts⟩
    subst hs; subst hts
    split
    · rename_i j hj
      obtain ⟨hes, img, hTr, hm, hw⟩ := hT.memo hj hch
      exact tok_pure j hT ⟨img, hTr, hm, hw⟩
    · refine tok_bind _ (tok_trOne hM hI hT hch henv hN (tr_ok hM hI henv hN n) he) ?_
      intro j ts2 hT2 hE2 hP
      obtain ⟨img, hTr, hj, hw⟩ := hP
      have hch2 := hch.ext hE2
      have hTr2 : TrKt kp tcx Γk Γ (ts2.src.tm e) img := by rw [hE2.srcTm he]; exact hTr
      have hmodify : TOk kp env tcx (modify fun st : TSt => let m := st.memo; let st := { st with memo := {} };
          { st with memo := m.insert (t, e) j } : TM Unit) ts2 (fun _ ts' => ts' = memoState ts2 t e j) := by
        intro a ts' h
        have e1 : (modify fun st : TSt => let m := st.memo; let st := { st with memo := {} };
            { st with memo := m.insert (t, e) j } : TM Unit) ts2 = .ok () (memoState ts2 t e j) := rfl
        rw [e1] at h; cases h
        exact ⟨hT2.insMemo hch2 (hE2.srcLt he) hTr2 hj hw, ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩,
          ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, rfl⟩
      refine tok_bind _ hmodify ?_
      rintro _ ts3 hT3 hE3 hts3
      subst hts3
      exact tok_pure j hT3 ⟨img, hTr, hj, hw⟩

theorem TM.tr_sound {kp : Soulgem.Spec.KProfile} {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) (hT : TOK kp env tcx ts) {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (hch : TCh kp tcx ts.tc ts.src t c Γk Γ) {e : Nat} (he : e < ts.src.size) (n : Nat)
    {j : Nat} {ts' : TSt} (h : TM.tr kp tcx n t e ts = .ok j ts') :
    TOK kp env tcx ts' ∧ TExt ts ts' ∧ ∃ img, TrKt kp tcx Γk Γ (ts.src.tm e) img ∧ ImgAt ts'.u.s Γ j (normLvE img) ∧
      LevelsWF tcx.Us.length img :=
  tr_ok hM hI henv hN n hT hch he j ts' h
end

end Sgcheck.U
