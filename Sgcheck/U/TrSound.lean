import Sgcheck.U.Tr
import Sgcheck.U.Block
import Sgcheck.U.TypeOfMono
import Examples.Checker.TrKB
import Sgcheck.U.TrWeakK

/-! # `TM.tr` is sound for `TrK`

The translator's run from a meaningful state returns an id whose store term is `normLvE` of a `TrK` image of the source
term, in the kernel and Spec contexts of its translation context. The state's meaning (`TOK`): the checker's state
(`StOK`, `CxOK`), the source store's invariant, the translation contexts as chains of `TrK` images (`TCh`), the memo
and the projection functions' ids. Every answer holds for the exact (un-normalized) image: the store keeps levels in
`lnorm` form, and a typing answer of the checker about normalized terms is moved back by `hasType_exact`. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker VEnv

/-- `TrK` at the translator's parameters. -/
abbrev TrKt (tcx : TCx) := TrK tcx.look tcx.kv tcx.genv tcx.recs tcx.Us tcx.Us.length

/-- A pure node's image (`TM.trP`), with no typing premise: `TrK`'s `app`, `lam` and `forallE` cases without theirs,
and a leaf (`sort`, `const`, a literal) by `TrK` in every context, since its rules read none. `TrP.trK` recovers `TrK`
from the image's typing in a context (inversion of typing). -/
inductive TrP (tcx : TCx) : Expr → VExpr → Prop where
  | bvar {i : Nat} : TrP tcx (.bvar i) (.bvar i)
  | leaf {e : Expr} {img : VExpr} : (∀ Γk Γ, TrKt tcx Γk Γ e img) → TrP tcx e img
  | app {f a : Expr} {f' a' : VExpr} : TrP tcx f f' → TrP tcx a a' → TrP tcx (.app f a) (.app f' a')
  | lam {x : Name} {t b : Expr} {bi : BinderInfo} {t' b' : VExpr} : TrP tcx t t' → TrP tcx b b' →
      TrP tcx (.lam x t b bi) (.lam t' b')
  | forallE {x : Name} {t b : Expr} {bi : BinderInfo} {t' b' : VExpr} : TrP tcx t t' → TrP tcx b b' →
      TrP tcx (.forallE x t b bi) (.forallE t' b')

/-- The chain of translation contexts: context `t`, its U context `c`, its kernel context `Γk` and Spec context `Γ`
(the images of its binder types). A context is `(parent, source binder type id, U context)`. -/
inductive TCh (tcx : TCx) (tc : Array (Nat × Nat × Nat)) (src : SStore) : Nat → Nat → List Expr → List VExpr → Prop where
  | zero : TCh tcx tc src 0 0 [] []
  | succ {t p sid c cp : Nat} {Γk : List Expr} {Γ : List VExpr} {img : VExpr} :
      tc[t]? = some (p, sid, c) → 0 < t → p < t → sid < src.size → TCh tcx tc src p cp Γk Γ →
      TrKt tcx Γk Γ (src.tm sid) img → TCh tcx tc src t c (src.tm sid :: Γk) (img :: Γ)

/-- What the projection functions' ids mean. -/
def FnKey (tcx : TCx) (key : Name × Nat × Nat) (fn : VExpr) : Prop :=
  (key.2.2 = 0 ∧ ∃ st, siteOf tcx.kv.core tcx.recs key.1 = some st ∧ fn = st.fn key.2.1) ∨
  (key.2.2 = 1 ∧ ∃ s, siteOfAll tcx.kv.core tcx.recs key.1 = some (.inr s) ∧ fn = s.fn key.2.1)

/-- The translator's state means what it says. -/
structure TOK (env : VEnv) (tcx : TCx) (ts : TSt) : Prop where
  hu : StOK env tcx.Us.length ts.u
  hx : CxOK env tcx.u ts.u
  hs : ts.src.Inv
  hlen : ts.tcG.size = ts.tc.size
  t0 : ts.tc[0]? = some (0, 0, 0) ∧ ts.tcG[0]? = some []
  ids : ∀ {k : Nat × Nat} {j : Nat}, ts.tcIds[k]? = some j → 0 < j
  tcSid : ∀ t, 0 < t → t < ts.tc.size → ∃ p sid c, ts.tc[t]? = some (p, sid, c) ∧ p < t ∧ sid < ts.src.size
  tcAll : ∀ t, t < ts.tc.size → ∃ c Γk Γ, TCh tcx ts.tc ts.src t c Γk Γ
  tcG : ∀ {t c Γk Γ}, TCh tcx ts.tc ts.src t c Γk Γ → ts.tcG[t]? = some Γk
  ctx : ∀ {t c Γk Γ}, TCh tcx ts.tc ts.src t c Γk Γ → c < ts.u.cx.size ∧ Γx ts.u c [] = Γ.map normLvE ∧
    OnCtx (Γ.map normLvE) (env.IsType tcx.Us.length) ∧ ∀ A ∈ Γ, LevelsWF tcx.Us.length A
  memoT : ∀ {t e j : Nat}, ts.memo[((t, e) : Nat × Nat)]? = some j → t < ts.tc.size
  memo : ∀ {t e j : Nat}, ts.memo[((t, e) : Nat × Nat)]? = some j → ∀ {c Γk Γ}, TCh tcx ts.tc ts.src t c Γk Γ →
    e < ts.src.size ∧ j < ts.u.s.size ∧ ∃ img, TrKt tcx Γk Γ (ts.src.tm e) img ∧
      ts.u.s.tm j = normLvE img ∧ LevelsWF tcx.Us.length img
  fns : ∀ {key j}, ts.fns[key]? = some j → j < ts.u.s.size ∧ ∃ fn, ts.u.s.tm j = normLvE fn ∧ FnKey tcx key fn
  /-- a pure node's image (`TM.trP`), in no context -/
  pm : ∀ {e j : Nat}, ts.pm[e]? = some j → e < ts.src.size ∧ j < ts.u.s.size ∧
    ∃ img, TrP tcx (ts.src.tm e) img ∧ ts.u.s.tm j = normLvE img ∧ LevelsWF tcx.Us.length img
  /-- what `TM.tr` computes from `tcx.env` holds in the walk's environment `tcx.genv` (the ghost one `TrKt` is about) -/
  hle : EnvLE tcx.env tcx.genv
  /-- the lowering memo (`slowerGo`, class T) -/
  low : MemoW ts.src ts.lowM
  /-- Lowering a node with projections needs closed tables and projection functions -/
  cl : tcx.cl = true → LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed tcx.kv.core tcx.recs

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
def TOk (env : VEnv) (tcx : TCx) {α : Type} (m : TM α) (ts : TSt) (Q : α → TSt → Prop) : Prop :=
  ∀ a ts', m ts = .ok a ts' → TOK env tcx ts' ∧ TExt ts ts' ∧ Q a ts'

section
variable {env : VEnv} {tcx : TCx}

theorem tok_throw {α : Type} (e : String) (ts : TSt) (Q : α → TSt → Prop) : TOk env tcx (throw e) ts Q := by
  intro a ts' h; cases h

theorem tok_pure {α : Type} {ts : TSt} {Q : α → TSt → Prop} (a : α) (hT : TOK env tcx ts) (hQ : Q a ts) :
    TOk env tcx (pure a) ts Q := by
  intro a' ts' h; cases h; exact ⟨hT, .refl _, hQ⟩

theorem tok_bind {α β : Type} {ts : TSt} {m : TM α} {f : α → TM β} {Q : β → TSt → Prop} (P : α → TSt → Prop)
    (hm : TOk env tcx m ts P)
    (hf : ∀ a ts', TOK env tcx ts' → TExt ts ts' → P a ts' → TOk env tcx (f a) ts' Q) :
    TOk env tcx (m >>= f) ts Q := by
  intro b ts'' h
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a ts' hma
    obtain ⟨hT', hE', hP'⟩ := hm a ts' hma
    obtain ⟨hT'', hE'', hQ''⟩ := hf a ts' hT' hE' hP' b ts'' h
    exact ⟨hT'', hE'.trans hE'', hQ''⟩
  · cases h

theorem tok_weaken {α : Type} {ts : TSt} {m : TM α} {P Q : α → TSt → Prop} (hm : TOk env tcx m ts P)
    (hPQ : ∀ a ts', TOK env tcx ts' → TExt ts ts' → P a ts' → Q a ts') : TOk env tcx m ts Q :=
  fun a ts' h => let ⟨h1, h2, h3⟩ := hm a ts' h; ⟨h1, h2, hPQ a ts' h1 h2 h3⟩

theorem tok_get {ts : TSt} (hT : TOK env tcx ts) : TOk env tcx (get : TM TSt) ts (fun a ts' => a = ts ∧ ts' = ts) := by
  intro a ts' h
  have : (get : TM TSt) ts = .ok ts ts := rfl
  rw [this] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem TCh.ext' {tc tc' : Array (Nat × Nat × Nat)} {src src' : SStore} {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (h : TCh tcx tc src t c Γk Γ) (htc : ∀ i, i < tc.size → tc'[i]? = tc[i]?)
    (hE : SStore.Ext src src') : TCh tcx tc' src' t c Γk Γ := by
  induction h with
  | zero => exact .zero
  | succ htc0 ht hp hsid hch hTr ih =>
    rename_i t p sid c cp Γk Γ img
    have hlt : t < tc.size := (Array.getElem?_eq_some_iff.1 htc0).1
    have e := hE.tm hsid
    have h := TCh.succ (tc := tc') (src := src') ((htc t hlt).trans htc0) ht hp
      (Nat.lt_of_lt_of_le hsid hE.size) ih (img := img) (by rw [e]; exact hTr)
    rwa [e] at h

theorem TCh.ext {ts ts' : TSt} {t c : Nat} {Γk : List Expr} {Γ : List VExpr} (h : TCh tcx ts.tc ts.src t c Γk Γ)
    (hE : TExt ts ts') : TCh tcx ts'.tc ts'.src t c Γk Γ :=
  h.ext' hE.tc.2 hE.src

theorem TOK.ofU {ts : TSt} (hT : TOK env tcx ts) {st : St} (hS : StOK env tcx.Us.length st) (hE : ts.u.Ext st) :
    TOK env tcx { ts with u := st } where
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
  ctx {t c Γk Γ} h := by
    obtain ⟨hc, h1, h2, h3⟩ := hT.ctx h
    exact ⟨Nat.lt_of_lt_of_le hc hE.cxSize, by
      show Γx st _ [] = _
      rw [Γx_ext hT.hu hE hc]; exact h1, h2, h3⟩
  memoT hm := hT.memoT hm
  memo {t e j} hm {c Γk Γ} hch := by
    obtain ⟨h1, h2, img, h3, h4, h5⟩ := hT.memo hm hch
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hE.store.size, img, h3, (hE.store.tm _ h2).trans h4, h5⟩
  fns {key j} hf := by
    obtain ⟨h1, fn, h2, h3⟩ := hT.fns hf
    exact ⟨Nat.lt_of_lt_of_le h1 hE.store.size, fn, (hE.store.tm _ h1).trans h2, h3⟩
  pm {e j} hp := by
    obtain ⟨h1, h2, img, h3, h4, h5⟩ := hT.pm hp
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hE.store.size, img, h3, (hE.store.tm _ h2).trans h4, h5⟩

theorem tok_u {α : Type} {ts : TSt} {m : M α} {P : α → St → Prop} (hT : TOK env tcx ts)
    (hm : Ok env tcx.Us.length m ts.u P) :
    TOk env tcx (TM.u m) ts (fun a ts' => ∃ st, ts' = { ts with u := st } ∧ ts.u.Ext st ∧ P a st) := by
  intro a ts' h
  simp only [TM.u] at h
  split at h
  · rename_i a1 s hm'
    cases h
    obtain ⟨hS, hE, hP⟩ := hm _ _ hm'
    exact ⟨hT.ofU hS hE, ⟨hE, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
      s, rfl, hE, hP⟩
  · cases h

theorem TCh.unique {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (h : TCh tcx tc src t c Γk Γ) :
    ∀ {c' : Nat} {Γk' : List Expr} {Γ' : List VExpr}, TCh tcx tc src t c' Γk' Γ' → c = c' ∧ Γk = Γk' ∧ Γ = Γ' := by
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

theorem TCh.tc_get {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (ht0 : tc[0]? = some (0, 0, 0)) (h : TCh tcx tc src t c Γk Γ) : ∃ p sid, tc[t]? = some (p, sid, c) := by
  cases h with
  | zero => exact ⟨0, 0, ht0⟩
  | succ htc => exact ⟨_, _, htc⟩

theorem TCh.length_eq {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (h : TCh tcx tc src t c Γk Γ) : Γk.length = Γ.length := by
  induction h with
  | zero => rfl
  | succ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- A chain of an extended table at an old index is an old chain. -/
theorem TCh.restrict {tc tc' : Array (Nat × Nat × Nat)} {src src' : SStore} {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (h : TCh tcx tc' src' t c Γk Γ) (hlt : t < tc.size) (htc : ∀ i, i < tc.size → tc'[i]? = tc[i]?)
    (hsid : ∀ i, 0 < i → i < tc.size → ∃ p sid c, tc[i]? = some (p, sid, c) ∧ p < i ∧ sid < src.size)
    (hE : SStore.Ext src src') : TCh tcx tc src t c Γk Γ := by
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
theorem TCh.lt {tc : Array (Nat × Nat × Nat)} {src : SStore} {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (ht0 : tc[0]? = some (0, 0, 0)) (h : TCh tcx tc src t c Γk Γ) : t < tc.size := by
  obtain ⟨p, sid, h1⟩ := h.tc_get ht0
  exact (Array.getElem?_eq_some_iff.1 h1).1

theorem TOK.ofSrc {ts : TSt} (hT : TOK env tcx ts) {s : SStore} (hs : s.Inv) (hE : SStore.Ext ts.src s) :
    TOK env tcx { ts with src := s } where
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
    obtain ⟨h1, h2, img, h3, h4, h5⟩ := hT.memo hm hch'
    exact ⟨Nat.lt_of_lt_of_le h1 hE.size, h2, img, by rw [hE.tm h1]; exact h3, h4, h5⟩
  fns hf := hT.fns hf
  pm {e j} hp := by
    obtain ⟨h1, h2, img, h3, h4, h5⟩ := hT.pm hp
    exact ⟨Nat.lt_of_lt_of_le h1 hE.size, h2, img, by rw [hE.tm h1]; exact h3, h4, h5⟩

theorem tok_onSrc {α : Type} {ts : TSt} {f : SStore → α × SStore} {Q : α → SStore → Prop} (hT : TOK env tcx ts)
    (hf : (f ts.src).2.Inv ∧ SStore.Ext ts.src (f ts.src).2 ∧ Q (f ts.src).1 (f ts.src).2) :
    TOk env tcx (TM.onSrc f) ts (fun a ts' => ts' = { ts with src := (f ts.src).2 } ∧ Q a (f ts.src).2) := by
  intro a ts' h
  have e : TM.onSrc f ts = .ok (f ts.src).1 { ts with src := (f ts.src).2 } := rfl
  rw [e] at h; cases h
  exact ⟨hT.ofSrc hf.1 hf.2.1, ⟨.refl _, hf.2.1, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩,
    rfl, hf.2.2⟩
/-- `TOK` reads neither the mask memo nor the negative set. -/
theorem TOK.setAux {ts : TSt} (hT : TOK env tcx ts) (x : Std.HashMap Nat Nat) (y : Std.HashSet Nat) :
    TOK env tcx { ts with msk := x, pn := y } where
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

theorem TOK.setLow {ts : TSt} (hT : TOK env tcx ts) {l : Std.HashMap (Nat × Nat × Nat) Nat}
    (hl : MemoW ts.src l) : TOK env tcx { ts with lowM := l } where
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

theorem tok_ucx {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) :
    TOk env tcx (TM.ucx t) ts (fun a ts' => a = c ∧ ts' = ts) := by
  obtain ⟨p, sid, h1⟩ := hch.tc_get hT.t0.1
  intro a ts' h
  have e : TM.ucx t ts = .ok c ts := by
    simp only [TM.ucx, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h1]; rfl
  rw [e] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem tok_gk {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) :
    TOk env tcx (TM.gk t) ts (fun a ts' => a = Γk ∧ ts' = ts) := by
  intro a ts' h
  have e : TM.gk t ts = .ok Γk ts := by
    simp only [TM.gk, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hT.tcG hch]; rfl
  rw [e] at h; cases h
  exact ⟨hT, .refl _, rfl, rfl⟩

theorem tok_snode {ts : TSt} (hT : TOK env tcx ts) {e : Nat} {x : SNode} (h1 : ts.src.nodes[e]? = some x) :
    TOk env tcx (TM.snode e) ts (fun a ts' => a = x ∧ ts' = ts) := by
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

theorem TOK.addCtx {ts : TSt} (hT : TOK env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c0 Γk Γ) {sid c : Nat} {iE : VExpr} {g : List Expr}
    (hsid : sid < ts.src.size) (hg : g = ts.src.tm sid :: Γk) (hc : c < ts.u.cx.size)
    (hΓc : Γx ts.u c [] = normLvE iE :: Γ.map normLvE)
    (hon : OnCtx (normLvE iE :: Γ.map normLvE) (env.IsType tcx.Us.length)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt tcx Γk Γ (ts.src.tm sid) iE) :
    TOK env tcx (ctxState ts t sid c g) ∧
    TCh tcx (ts.tc.push (t, sid, c)) ts.src ts.tc.size c (ts.src.tm sid :: Γk) (iE :: Γ) := by
  have hlt : t < ts.tc.size := hch.lt hT.t0.1
  have hpos : 0 < ts.tc.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hold : ∀ i, i < ts.tc.size → (ts.tc.push (t, sid, c))[i]? = ts.tc[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  have holdG : ∀ i, i < ts.tc.size → (ts.tcG.push g)[i]? = ts.tcG[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [hT.hlen, Nat.ne_of_lt hi, ite_false]
  have hnew : (ts.tc.push (t, sid, c))[ts.tc.size]? = some (t, sid, c) := by
    simp only [Array.getElem?_push, ite_true]
  have hnewG : (ts.tcG.push g)[ts.tc.size]? = some g := by
    simp only [Array.getElem?_push, hT.hlen, ite_true]
  have hch' : TCh tcx (ts.tc.push (t, sid, c)) ts.src t c0 Γk Γ := hch.ext' hold (.refl _)
  have hnch : TCh tcx (ts.tc.push (t, sid, c)) ts.src ts.tc.size c (ts.src.tm sid :: Γk) (iE :: Γ) :=
    .succ hnew hpos hlt hsid hch' hTr
  have hres : ∀ {t' c' Γk' Γ'}, TCh tcx (ts.tc.push (t, sid, c)) ts.src t' c' Γk' Γ' → t' < ts.tc.size →
      TCh tcx ts.tc ts.src t' c' Γk' Γ' := fun h hl =>
    h.restrict (tc := ts.tc) (src := ts.src) hl hold hT.tcSid (.refl _)
  have hlast : ∀ {c' Γk' Γ'}, TCh tcx (ts.tc.push (t, sid, c)) ts.src ts.tc.size c' Γk' Γ' →
      c' = c ∧ Γk' = ts.src.tm sid :: Γk ∧ Γ' = iE :: Γ := fun h => h.unique hnch
  have hsz : (ts.tc.push (t, sid, c)).size = ts.tc.size + 1 := by simp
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
        exact ⟨t, sid, c, hnew, hlt, hsid⟩
    tcAll := fun t' ht' => by
      simp only [hsz] at ht'
      by_cases hlo : t' < ts.tc.size
      · obtain ⟨c', Γk', Γ', h⟩ := hT.tcAll t' hlo
        exact ⟨c', Γk', Γ', h.ext' hold (.refl _)⟩
      · have : t' = ts.tc.size := by omega
        subst this
        exact ⟨c, _, _, hnch⟩
    tcG := fun {t' c' Γk' Γ'} h => by
      by_cases hlo : t' < ts.tc.size
      · rw [holdG t' hlo]; exact hT.tcG (hres h hlo)
      · have hl : t' < ts.tc.size + 1 := by rw [← hsz]; exact h.lt (by rw [hold 0 hpos]; exact hT.t0.1)
        have : t' = ts.tc.size := by omega
        subst this
        obtain ⟨-, rfl, -⟩ := hlast h
        rw [hnewG, hg]
    ctx := fun {t' c' Γk' Γ'} h => by
      by_cases hlo : t' < ts.tc.size
      · exact hT.ctx (hres h hlo)
      · have hl : t' < ts.tc.size + 1 := by rw [← hsz]; exact h.lt (by rw [hold 0 hpos]; exact hT.t0.1)
        have : t' = ts.tc.size := by omega
        subst this
        obtain ⟨rfl, -, rfl⟩ := hlast h
        refine ⟨hc, by simpa only [List.map_cons] using hΓc, by simpa only [List.map_cons] using hon, ?_⟩
        intro A hA
        rcases List.mem_cons.1 hA with rfl | hA
        · exact hwf
        · exact (hT.ctx hch).2.2.2 A hA
    memoT := fun {t' e j} hm => by simp only [hsz]; exact Nat.lt_succ_of_lt (hT.memoT hm)
    memo := fun {t' e j} hm {c' Γk' Γ'} h => hT.memo hm (hres h (hT.memoT hm))
    fns := fun hf => hT.fns hf
    pm := fun hp => hT.pm hp }

theorem tok_addCtx {ts : TSt} (hT : TOK env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c0 Γk Γ) {sid c : Nat} {iE : VExpr} {g : List Expr}
    (hsid : sid < ts.src.size) (hg : g = ts.src.tm sid :: Γk) (hc : c < ts.u.cx.size)
    (hΓc : Γx ts.u c [] = normLvE iE :: Γ.map normLvE)
    (hon : OnCtx (normLvE iE :: Γ.map normLvE) (env.IsType tcx.Us.length)) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt tcx Γk Γ (ts.src.tm sid) iE) :
    TOk env tcx (TM.addCtx t sid c g) ts (fun a ts' => a = ts.tc.size ∧
      TCh tcx ts'.tc ts'.src a c (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  intro a ts' h
  have e : TM.addCtx t sid c g ts = .ok ts.tc.size (ctxState ts t sid c g) := rfl
  rw [e] at h; cases h
  obtain ⟨hn, hnch⟩ := hT.addCtx hch hsid hg hc hΓc hon hwf hTr
  have hlt : t < ts.tc.size := hch.lt hT.t0.1
  have hold : ∀ i, i < ts.tc.size → (ts.tc.push (t, sid, c))[i]? = ts.tc[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  have holdG : ∀ i, i < ts.tcG.size → (ts.tcG.push g)[i]? = ts.tcG[i]? := fun i hi => by
    rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
  exact ⟨hn, ⟨.refl _, .refl _, ⟨by simp only [ctxState, Array.size_push]; omega, hold⟩,
    ⟨by simp only [ctxState, Array.size_push]; omega, holdG⟩⟩, rfl, hnch⟩
theorem tok_pushNew {ts : TSt} (hT : TOK env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c0 Γk Γ) {sid img : Nat} {iE : VExpr} (hsid : sid < ts.src.size)
    (himg : img < ts.u.s.size) (hit : ts.u.s.tm img = normLvE iE) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt tcx Γk Γ (ts.src.tm sid) iE) (hty : env.IsType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm img)) :
    TOk env tcx (TM.pushNew t sid img) ts (fun a ts' => ∃ c', TCh tcx ts'.tc ts'.src a c' (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  unfold TM.pushNew
  obtain ⟨hc0, hΓ0, hon0, hwf0⟩ := hT.ctx hch
  refine tok_bind _ (tok_ucx hT hch) ?_
  rintro c0' ts1 hT1 hE1 ⟨rfl, rfl⟩
  refine tok_bind _ (tok_u hT1 (ok_push hT.hu hc0 himg)) ?_
  rintro c ts2 hT2 hE2 ⟨st, rfl, hEu, hcl, hΓc⟩
  refine tok_bind _ (tok_get hT2) ?_
  rintro s3 ts3 hT3 hE3 ⟨rfl, rfl⟩
  refine tok_bind _ (tok_get hT3) ?_
  rintro s4 ts4 hT4 hE4 ⟨rfl, rfl⟩
  have hg : ({ ts1 with u := st } : TSt).tcG[t]?.getD [] = Γk := by
    show ts1.tcG[t]?.getD [] = Γk
    rw [hT.tcG hch]; rfl
  rw [hg]
  have hit' : st.s.tm img = normLvE iE := (hEu.store.tm img himg).trans hit
  have hΓc' : Γx st c [] = normLvE iE :: Γ.map normLvE := by
    rw [hΓc [], hit', Γx_ext hT.hu hEu hc0, hΓ0]
  refine tok_weaken (tok_addCtx (ts := { ts1 with u := st }) hT2 (c0 := c0') (Γk := Γk) (Γ := Γ)
    (iE := iE) (by exact hch) (sid := sid) (c := c) (g := ts1.src.tm sid :: Γk) hsid rfl hcl hΓc' ?_ hwf hTr) ?_
  · exact ⟨hon0, hit ▸ hty⟩
  · rintro a ts' - - ⟨-, h⟩
    exact ⟨c, h⟩
theorem tok_pushT {ts : TSt} (hT : TOK env tcx ts) {t c0 : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c0 Γk Γ) {sid img : Nat} {iE : VExpr} (hsid : sid < ts.src.size)
    (himg : img < ts.u.s.size) (hit : ts.u.s.tm img = normLvE iE) (hwf : LevelsWF tcx.Us.length iE)
    (hTr : TrKt tcx Γk Γ (ts.src.tm sid) iE) (hty : env.IsType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm img)) :
    TOk env tcx (TM.pushT t sid img) ts (fun a ts' => ∃ c', TCh tcx ts'.tc ts'.src a c' (ts.src.tm sid :: Γk) (iE :: Γ)) := by
  unfold TM.pushT
  refine tok_bind _ (tok_get hT) ?_
  rintro st ts1 hT1 hE1 ⟨rfl, rfl⟩
  have hnew := tok_pushNew hT1 hch hsid himg hit hwf hTr hty
  split
  · rename_i j hj
    split
    · rename_i hmatch
      refine tok_pure j hT1 ?_
      have hj0 := hT1.ids hj
      obtain ⟨p, s, c1, hjt⟩ : ∃ p s c1, ts1.tc[j]? = some (p, s, c1) := by
        cases hx : ts1.tc[j]? with
        | none => rw [hx] at hmatch; simp at hmatch
        | some q => exact ⟨q.1, q.2.1, q.2.2, rfl⟩
      rw [hjt] at hmatch
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      have hjl : j < ts1.tc.size := (Array.getElem?_eq_some_iff.1 hjt).1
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
/-! ### Typing answers of the checker, moved to the exact terms -/

theorem hasType_exact {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {e T : VExpr} (he : LevelsWF U e)
    (h : env.HasType U (Γ.map normLvE) (normLvE e) T) : env.HasType U Γ e T :=
  (back_eq hO hΓ he he h).defeqDFC hO (ctx_back hO hl hΓ)

theorem tok_check (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {j : Nat} (hj : j < ts.u.s.size)
    (hlv : LevelsWF tcx.Us.length (ts.u.s.tm j)) :
    TOk env tcx (TM.u (M.check tcx.u M.depth c j)) ts (fun T ts' => ∃ st, ts' = { ts with u := st } ∧
      T < st.s.size ∧ env.HasType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm j) (st.s.tm T)) := by
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  refine tok_weaken (tok_u hT ((checksOK hM M.depth tcx.u hI).check c j ts.u hT.hu hT.hx hc hj)) ?_
  rintro T ts' _ _ ⟨st, rfl, hEu, hTq, hq⟩
  refine ⟨st, rfl, hTq, ?_⟩
  have h1 : Γx st c [] = Γ.map normLvE := (Γx_ext hT.hu hEu hc []).trans hΓ
  have := CheckQ.base ⟨hTq, hq⟩ [] (by rw [h1]; exact hon) (by rw [hEu.store.tm j hj]; exact hlv)
  rwa [h1, hEu.store.tm j hj] at this

theorem tok_checkSort (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {j : Nat} (hj : j < ts.u.s.size)
    (hlv : LevelsWF tcx.Us.length (ts.u.s.tm j)) :
    TOk env tcx (TM.u (M.checkSort tcx.u M.depth c j)) ts (fun u ts' => ∃ st, ts' = { ts with u := st } ∧
      env.HasType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm j) (.sort u)) := by
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  refine tok_weaken (tok_u hT ((checksOK hM M.depth tcx.u hI).checkSort c j ts.u hT.hu hT.hx hc hj)) ?_
  rintro u ts' _ _ ⟨st, rfl, hEu, hq⟩
  refine ⟨st, rfl, ?_⟩
  have h1 : Γx st c [] = Γ.map normLvE := (Γx_ext hT.hu hEu hc []).trans hΓ
  have := CheckSortQ.base hq [] (by rw [h1]; exact hon) (by rw [hEu.store.tm j hj]; exact hlv)
  rwa [h1, hEu.store.tm j hj] at this
theorem tok_hasType (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e T : Nat} (he : e < ts.u.s.size)
    (hT' : T < ts.u.s.size) (hlv : LevelsWF tcx.Us.length (ts.u.s.tm e))
    (hTT : env.IsType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm T)) :
    TOk env tcx (TM.hasType tcx c e T) ts (fun b ts' => ∃ st, ts' = { ts with u := st } ∧
      (b = true → env.HasType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm e) (ts.u.s.tm T))) := by
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  unfold TM.hasType
  refine tok_bind _ (tok_check hM hI hT hch he hlv) ?_
  rintro eT ts1 hT1 hE1 ⟨st1, rfl, hlt, hty⟩
  have hEu : ts.u.Ext st1 := hE1.u
  have hc1 : c < st1.cx.size := Nat.lt_of_lt_of_le hc hEu.cxSize
  have hΓ1 : Γx st1 c [] = Γ.map normLvE := (Γx_ext hT.hu hEu hc []).trans hΓ
  have hT1' : T < st1.s.size := Nat.lt_of_lt_of_le hT' hEu.store.size
  refine tok_weaken (tok_u hT1 ((checksOK hM M.depth tcx.u hI).defeq c eT T st1 hT1.hu hT1.hx hc1 hlt hT1')) ?_
  rintro b ts' _ _ ⟨st2, rfl, hEu2, hq⟩
  refine ⟨st2, rfl, fun hb => ?_⟩
  have hvT : env.IsType tcx.Us.length (Γ.map normLvE) (st1.s.tm eT) := VEnv.IsDefEq.isType hM.ordered hon hty
  have h2 : Γx st2 c [] = Γ.map normLvE := (Γx_ext hT1.hu hEu2 hc1 []).trans hΓ1
  have heq := EqQ.base (fun _ => hq hb) [] (by rw [h2]; exact hon)
    (by rw [h2, hEu2.store.tm eT hlt]; exact let ⟨_, h⟩ := hvT; ⟨_, h⟩)
    (by rw [h2, hEu2.store.tm T hT1', hEu.store.tm T hT']; exact let ⟨_, h⟩ := hTT; ⟨_, h⟩)
  rw [h2, hEu2.store.tm eT hlt, hEu2.store.tm T hT1', hEu.store.tm T hT'] at heq
  obtain ⟨_, hd⟩ := IsDefEqU.toSort (Γ := Γ.map normLvE) hM hon hvT heq
  have hty' : env.HasType tcx.Us.length (Γ.map normLvE) (ts.u.s.tm e) (st1.s.tm eT) := by
    simpa only [hEu.store.tm e he] using hty
  exact .defeqDF hd hty'
/-- What `tr` (and so `rec`, its recursive calls) delivers. -/
def TrPost (tcx : TCx) (ts : TSt) (Γk : List Expr) (Γ : List VExpr) (e : Nat) (j : Nat) (ts' : TSt) : Prop :=
  ∃ img, TrKt tcx Γk Γ (ts.src.tm e) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
    LevelsWF tcx.Us.length img

/-- The recursive calls' contract. -/
def RecSpec (env : VEnv) (tcx : TCx) (rec : Nat → Nat → TM Nat) : Prop :=
  ∀ {ts : TSt}, TOK env tcx ts → ∀ {t c : Nat} {Γk : List Expr} {Γ : List VExpr}, TCh tcx ts.tc ts.src t c Γk Γ →
    ∀ {e : Nat}, e < ts.src.size → TOk env tcx (rec t e) ts (TrPost tcx ts Γk Γ e)

theorem TrPost.ext {ts ts1 ts2 : TSt} {Γk : List Expr} {Γ : List VExpr} {e j : Nat} (hE : TExt ts ts1)
    (h : TrPost tcx ts1 Γk Γ e j ts2) (he : e < ts.src.size) : TrPost tcx ts Γk Γ e j ts2 := by
  obtain ⟨img, h1, h2⟩ := h
  exact ⟨img, by rw [← hE.src.tm he] at *; exact h1, h2⟩

theorem src_tm_node {ts : TSt} (hT : TOK env tcx ts) {e : Nat} {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    ts.src.tm e = x.denote ts.src.v := hT.hs.tm_node hx

theorem tok_bvar {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e i : Nat} (he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.bvar i)) {rec : Nat → Nat → TM Nat} :
    TOk env tcx (TM.trCase tcx rec t c (.bvar i)) ts (TrPost tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .bvar i := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  refine tok_bind _ (tok_gk hT hch) ?_
  rintro g ts3 hT3 hE3 ⟨hg, hts3⟩
  subst g ts3
  split
  · rename_i hi
    refine tok_weaken (tok_u hT (ok_intern hT.hu (x := .bvar i) trivial)) ?_
    rintro j ts'' _ _ ⟨st, rfl, hEu, hj, htm⟩
    have hlen := hch.length_eq
    have hA : ∃ A, Γ[i]? = some A := ⟨Γ[i], by rw [List.getElem?_eq_getElem (by omega)]⟩
    obtain ⟨A, hA⟩ := hA
    refine ⟨.bvar i, by rw [hsrc]; exact .bvar hA, hj, ?_, trivial⟩
    rw [htm]; rfl
  · exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim

/-! ### Leaves -/

theorem levelsWF_repeat {U : Nat} (hf : ∀ x, LevelsWF U x → LevelsWF U (Soulgem.Spec.natSuccV x)) :
    ∀ (n : Nat) (z : VExpr), LevelsWF U z → LevelsWF U (Nat.repeat Soulgem.Spec.natSuccV n z)
  | 0, z, h => h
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

theorem tok_sort {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {l : Level} (he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.sort l)) (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} :
    TOk env tcx (TM.trCase tcx rec t c (.sort l)) ts (TrPost tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .sort l := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i l' hl
    refine tok_weaken (tok_u hT (ok_intern hT.hu (x := .sort l') trivial)) ?_
    rintro j ts'' _ _ ⟨st, rfl, hEu, hj, htm⟩
    refine ⟨.sort l', by rw [hsrc]; exact .sort hl, hj, ?_, VLevel.WF.of_ofLevel hl⟩
    rw [htm]; rfl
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

theorem tok_const {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {k : Name} {us : List Level} (he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.const k us)) (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} :
    TOk env tcx (TM.trCase tcx rec t c (.const k us)) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .const k us := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i uv ty us' hcty hus
    split
    · rename_i hsm
      refine tok_weaken (tok_u hT (ok_intern hT.hu (x := .const k (padL tcx.kv.small k .zero us')) trivial)) ?_
      rintro j ts'' _ _ ⟨st, rfl, hEu, hj, htm⟩
      obtain ⟨-, ci, hci, hcu, -⟩ := hT.hx.cty hcty
      refine ⟨.const k (padL tcx.kv.small k .zero us'), by
        rw [hsrc]; exact .const (by rw [hci]; rfl) hus (fun h1 => ⟨ci, hci, by rw [hcu]; exact hsm h1⟩), hj, ?_, ?_⟩
      · rw [htm]; rfl
      · exact levelsWF_padL _ _ _ (ofLevel_mapM_wf _ _ hus)
    · exact tok_throw _ _ _
  · exact tok_throw _ _ _
  · exact tok_throw _ _ _

theorem tok_litNat {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e m : Nat} (he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.lit (.natVal m))) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} :
    TOk env tcx (TM.trCase tcx rec t c (.lit (.natVal m))) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .lit (.natVal m) := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i hn
    refine tok_weaken (tok_u hT (ok_ofV hT.hu (Soulgem.Spec.natB m))) ?_
    rintro j ts'' _ _ ⟨st, rfl, hEu, hj, htm⟩
    exact ⟨_, by rw [hsrc]; exact .litNat (hN hn), hj, htm, levelsWF_natB _ _⟩
  · exact tok_throw _ _ _

theorem inferG {tcx : TCx} (hle : EnvLE tcx.env tcx.genv) {Γk : List Expr} {xE Tk : Expr}
    (h : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk) :
    inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.genv) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk :=
  (inferK_monoT (hle.ty _) _ _ _).le _ h

theorem whnfG {tcx : TCx} (hle : EnvLE tcx.env tcx.genv) {Γk : List Expr} {Tk T : Expr}
    (h : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T) :
    whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.genv) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T :=
  (whnfK_monoT (hle.ty _) _ _ _).le _ h

theorem litK_trK {tcx : TCx} {Γk : List Expr} {Γ : List VExpr} {s : String} {e' : VExpr}
    (hle : EnvLE tcx.env tcx.genv) (h0 : litK tcx.env s = some e') : TrKt tcx Γk Γ (.lit (.strVal s)) e' := by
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

theorem tok_litStr {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {s : String} (he : e < ts.src.size)
    (hx : ts.src.nodes[e]? = some (.lit (.strVal s))) {rec : Nat → Nat → TM Nat} :
    TOk env tcx (TM.trCase tcx rec t c (.lit (.strVal s))) ts (TrPost tcx ts Γk Γ e) := by
  have hsrc : ts.src.tm e = .lit (.strVal s) := by rw [src_tm_node hT hx]; rfl
  simp only [TM.trCase]
  split
  · rename_i e' hl
    refine tok_weaken (tok_u hT (ok_ofV hT.hu e')) ?_
    rintro j ts'' _ _ ⟨st, rfl, hEu, hj, htm⟩
    obtain ⟨k, rfl⟩ := litK_const hl
    exact ⟨_, by rw [hsrc]; exact litK_trK hT.hle hl, hj, htm, fun l hl => by simp at hl⟩
  · exact tok_throw _ _ _

theorem TExt.lt {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.u.s.size) : i < ts'.u.s.size :=
  Nat.lt_of_lt_of_le hi h.u.store.size

theorem TExt.tm {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.u.s.size) :
    ts'.u.s.tm i = ts.u.s.tm i := h.u.store.tm i hi

theorem TExt.srcLt {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.src.size) : i < ts'.src.size :=
  Nat.lt_of_lt_of_le hi h.src.size

theorem TExt.srcTm {ts ts' : TSt} (h : TExt ts ts') {i : Nat} (hi : i < ts.src.size) :
    ts'.src.tm i = ts.src.tm i := h.src.tm hi

theorem TrPost.mono {ts ts1 ts2 : TSt} (hE : TExt ts1 ts2) {Γk : List Expr} {Γ : List VExpr} {e j : Nat}
    (h : TrPost tcx ts Γk Γ e j ts1) : TrPost tcx ts Γk Γ e j ts2 := by
  obtain ⟨img, h1, h2, h3, h4⟩ := h
  exact ⟨img, h1, hE.lt h2, by rw [hE.tm h2]; exact h3, h4⟩

theorem src_children {ts : TSt} (hT : TOK env tcx ts) {e : Nat} {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    x.Below e := (hT.hs.node hx).1

theorem tok_app {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e f a : Nat}
    (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.app f a)) (henv : tcx.genv = env)
    {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec) :
    TOk env tcx (TM.trCase tcx rec t c (.app f a)) ts (TrPost tcx ts Γk Γ e) := by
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
  obtain ⟨imgf, hTrf, hjf, hmf, hwf⟩ := hPf.mono hE2
  obtain ⟨imga, hTra, hja, hma, hwa⟩ := hPa
  rw [hE1.srcTm ha] at hTra
  refine tok_bind _ (tok_u hT2 (ok_intern hT2.hu (x := .app f' a') ⟨hjf, hja⟩)) ?_
  rintro j ts3 hT3 hE3 ⟨st, rfl, hEu, hj, htm⟩
  have hE : TExt ts ({ ts2 with u := st } : TSt) := hE1.trans (hE2.trans hE3)
  have htm' : st.s.tm j = normLvE (.app imgf imga) := by
    rw [htm]; show VExpr.app (ts2.u.s.tm f') (ts2.u.s.tm a') = _
    rw [hmf, hma]; rfl
  have hlv : LevelsWF tcx.Us.length (st.s.tm j) := by
    rw [htm']; exact levelsWF_normLvE ⟨hwf, hwa⟩
  refine tok_bind _ (tok_check hM hI hT3 (hch.ext hE) hj hlv) ?_
  rintro T ts4 hT4 hE4 ⟨st4, rfl, hTlt, hty⟩
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  have hty' : tcx.genv.HasType tcx.Us.length (Γ.map normLvE) (.app (normLvE imgf) (normLvE imga)) (st4.s.tm T) := by
    rw [htm'] at hty; exact hty
  obtain ⟨A, B, hfa, haa⟩ := HasType.app_inv hM.ordered hon hty'
  refine tok_pure j hT4 ⟨.app imgf imga, ?_, ?_, ?_, ⟨hwf, hwa⟩⟩
  · rw [hsrc]
    exact .app (hasType_exact hM.ordered hl hon hwf hfa) (hasType_exact hM.ordered hl hon hwa haa) hTrf hTra
  · exact hE4.lt hj
  · show st4.s.tm j = _
    rw [← htm']
    exact hE4.tm hj

theorem isType_exact {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {A : VExpr} {u : VLevel} (hA : LevelsWF U A)
    (h : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u)) : env.IsType U Γ A :=
  ⟨u, hasType_exact hO hl hΓ hA h⟩

theorem tok_lam {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty b : Nat}
    {bi : BinderInfo} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.lam x ty b bi))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec) :
    TOk env tcx (TM.trCase tcx rec t c (.lam x ty b bi)) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .lam x (ts.src.tm ty) (ts.src.tm b) bi := by rw [src_tm_node hT hx]; rfl
  have hbel : ty < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2 he
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hmT, hwT⟩ := hPt
  have hch1 := hch.ext hE1
  refine tok_bind _ (tok_checkSort hM hI hT1 hch1 hjT (by rw [hmT]; exact levelsWF_normLvE hwT)) ?_
  rintro u ts2 hT2 hE2 ⟨st2, -, hcs⟩
  have hE12 := hE1.trans hE2
  have hch2 := hch.ext hE12
  have hsid1 : ty < ts1.src.size := hE1.srcLt hty
  have hTrT' : TrKt tcx Γk Γ (ts2.src.tm ty) imgT := by rw [hE12.srcTm hty]; exact hTrT
  have hit2 : ts2.u.s.tm t' = normLvE imgT := by rw [hE2.tm hjT]; exact hmT
  have hty2 : tcx.genv.IsType tcx.Us.length (Γ.map normLvE) (ts2.u.s.tm t') :=
    ⟨u, by rw [hE2.tm hjT]; exact hcs⟩
  refine tok_bind _ (tok_pushT hT2 hch2 (sid := ty) (img := t') (iE := imgT) (hE12.srcLt hty) (hE2.lt hjT) hit2 hwT
    hTrT' hty2) ?_
  rintro tn ts3 hT3 hE3 ⟨cn, hchn⟩
  have hE123 := hE12.trans hE3
  have hb3 : b < ts3.src.size := hE123.srcLt hb
  refine tok_bind _ (hrec hT3 hchn hb3) ?_
  intro b' ts4 hT4 hE4 hPb
  obtain ⟨imgB, hTrB, hjB, hmB, hwB⟩ := hPb
  rw [hE123.srcTm hb, hE12.srcTm hty] at hTrB
  have hjT4 : t' < ts4.u.s.size := (hE2.trans (hE3.trans hE4)).lt hjT
  refine tok_weaken (tok_u hT4 (ok_intern hT4.hu (x := .lam t' b') ⟨hjT4, hjB⟩)) ?_
  rintro j ts5 _ _ ⟨st, hts5, hEu, hj, htm⟩
  subst hts5
  have hmT4 : ts4.u.s.tm t' = normLvE imgT := by
    rw [(hE3.trans hE4).tm (hE2.lt hjT), hit2]
  refine ⟨.lam imgT imgB, ?_, hj, ?_, ⟨hwT, hwB⟩⟩
  · rw [hsrc]
    refine .lam (isType_exact hM.ordered hl hon hwT (by rw [hmT] at hcs; exact hcs)) hTrT ?_
    exact hTrB
  · rw [htm]; show VExpr.lam (ts4.u.s.tm t') (ts4.u.s.tm b') = _
    rw [hmT4, hmB]; rfl

theorem tok_pi {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty b : Nat}
    {bi : BinderInfo} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.pi x ty b bi))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec) :
    TOk env tcx (TM.trCase tcx rec t c (.pi x ty b bi)) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .forallE x (ts.src.tm ty) (ts.src.tm b) bi := by rw [src_tm_node hT hx]; rfl
  have hbel : ty < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2 he
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hmT, hwT⟩ := hPt
  have hch1 := hch.ext hE1
  refine tok_bind _ (tok_checkSort hM hI hT1 hch1 hjT (by rw [hmT]; exact levelsWF_normLvE hwT)) ?_
  rintro u ts2 hT2 hE2 ⟨st2, -, hcs⟩
  have hE12 := hE1.trans hE2
  have hch2 := hch.ext hE12
  have hTrT' : TrKt tcx Γk Γ (ts2.src.tm ty) imgT := by rw [hE12.srcTm hty]; exact hTrT
  have hit2 : ts2.u.s.tm t' = normLvE imgT := by rw [hE2.tm hjT]; exact hmT
  have hty2 : tcx.genv.IsType tcx.Us.length (Γ.map normLvE) (ts2.u.s.tm t') :=
    ⟨u, by rw [hE2.tm hjT]; exact hcs⟩
  refine tok_bind _ (tok_pushT hT2 hch2 (sid := ty) (img := t') (iE := imgT) (hE12.srcLt hty) (hE2.lt hjT) hit2 hwT
    hTrT' hty2) ?_
  rintro tn ts3 hT3 hE3 ⟨cn, hchn⟩
  have hE123 := hE12.trans hE3
  have hb3 : b < ts3.src.size := hE123.srcLt hb
  refine tok_bind _ (hrec hT3 hchn hb3) ?_
  intro b' ts4 hT4 hE4 hPb
  obtain ⟨imgB, hTrB, hjB, hmB, hwB⟩ := hPb
  rw [hE123.srcTm hb, hE12.srcTm hty] at hTrB
  have hchn4 := hchn.ext hE4
  refine tok_bind _ (tok_ucx hT4 hchn4) ?_
  rintro cn' ts5 hT5 hE5 ⟨hcn, hts5⟩
  subst cn' ts5
  obtain ⟨hcn0, hΓn, honn, hln⟩ := hT3.ctx hchn
  refine tok_bind _ (tok_checkSort hM hI hT4 hchn4 hjB (by rw [hmB]; exact levelsWF_normLvE hwB)) ?_
  rintro u2 ts6 hT6 hE6 ⟨st6, -, hcs2⟩
  have hjT6 : t' < ts6.u.s.size := (hE2.trans (hE3.trans (hE4.trans hE6))).lt hjT
  have hjB6 : b' < ts6.u.s.size := hE6.lt hjB
  refine tok_weaken (tok_u hT6 (ok_intern hT6.hu (x := .pi t' b') ⟨hjT6, hjB6⟩)) ?_
  rintro j ts7 _ _ ⟨st, hts7, hEu, hj, htm⟩
  subst hts7
  have hmT6 : ts6.u.s.tm t' = normLvE imgT := by
    rw [(hE3.trans (hE4.trans hE6)).tm (hE2.lt hjT), hit2]
  have hmB6 : ts6.u.s.tm b' = normLvE imgB := by rw [hE6.tm hjB, hmB]
  refine ⟨.forallE imgT imgB, ?_, hj, ?_, ⟨hwT, hwB⟩⟩
  · rw [hsrc]
    refine .forallE (isType_exact hM.ordered hl hon hwT (by rw [hmT] at hcs; exact hcs)) ?_ hTrT hTrB
    refine isType_exact (u := u2) hM.ordered hln honn hwB ?_
    rw [hmB] at hcs2
    simpa only [List.map_cons] using hcs2
  · rw [htm]; show VExpr.forallE (ts6.u.s.tm t') (ts6.u.s.tm b') = _
    rw [hmT6, hmB6]; rfl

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

theorem tok_sinst {ts : TSt} (hT : TOK env tcx ts) {b v : Nat} (hb : b < ts.src.size) (hv : v < ts.src.size) :
    TOk env tcx (TM.sinst b v) ts (fun j ts' => ∃ s, ts' = { ts with src := s } ∧ s.Inv ∧ SStore.Ext ts.src s ∧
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

theorem tok_letE {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {x : Name} {ty v b : Nat}
    {nd : Bool} (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.letE x ty v b nd))
    (henv : tcx.genv = env) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec) :
    TOk env tcx (TM.trCase tcx rec t c (.letE x ty v b nd)) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .letE x (ts.src.tm ty) (ts.src.tm v) (ts.src.tm b) nd := by
    rw [src_tm_node hT hx]; rfl
  have hbel : ty < e ∧ v < e ∧ b < e := src_children hT hx
  have hty : ty < ts.src.size := Nat.lt_trans hbel.1 he
  have hv : v < ts.src.size := Nat.lt_trans hbel.2.1 he
  have hb : b < ts.src.size := Nat.lt_trans hbel.2.2 he
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hty) ?_
  intro t' ts1 hT1 hE1 hPt
  obtain ⟨imgT, hTrT, hjT, hmT, hwT⟩ := hPt
  refine tok_bind _ (hrec hT1 (hch.ext hE1) (hE1.srcLt hv)) ?_
  intro v' ts2 hT2 hE2 hPv
  obtain ⟨imgV, hTrV, hjV, hmV, hwV⟩ := hPv
  rw [hE1.srcTm hv] at hTrV
  have hE12 := hE1.trans hE2
  refine tok_bind _ (tok_checkSort hM hI hT2 (hch.ext hE12) (hE2.lt hjT)
    (by rw [hE2.tm hjT, hmT]; exact levelsWF_normLvE hwT)) ?_
  rintro u ts3 hT3 hE3 ⟨st3, -, hcs⟩
  have hE123 := hE12.trans hE3
  have hmT3 : ts3.u.s.tm t' = normLvE imgT := by rw [hE3.tm (hE2.lt hjT), hE2.tm hjT, hmT]
  have hmV3 : ts3.u.s.tm v' = normLvE imgV := by rw [hE3.tm hjV, hmV]
  have hty3 : tcx.genv.IsType tcx.Us.length (Γ.map normLvE) (ts3.u.s.tm t') := ⟨u, by rw [hE3.tm (hE2.lt hjT)]; exact hcs⟩
  refine tok_bind _ (tok_hasType hM hI hT3 (hch.ext hE123) (hE3.lt hjV) (hE3.lt (hE2.lt hjT))
    (by rw [hmV3]; exact levelsWF_normLvE hwV) hty3) ?_
  rintro bb ts4 hT4 hE4 ⟨st4, -, hbb⟩
  split
  · rename_i hbt
    have hht := hbb hbt
    have hE1234 := hE123.trans hE4
    have hhas : tcx.genv.HasType tcx.Us.length Γ imgV imgT := by
      refine back_hasType hM.ordered hl hon hwV hwT (u := u) ?_ ?_
      · rw [hE2.tm hjT, hmT] at hcs; exact hcs
      · rw [hmV3, hmT3] at hht; exact hht
    have hist : tcx.genv.IsType tcx.Us.length Γ imgT :=
      isType_exact (u := u) hM.ordered hl hon hwT (by rw [hE2.tm hjT, hmT] at hcs; exact hcs)
    have hvs4 : v < ts4.src.size := hE1234.srcLt hv
    have hbs4 : b < ts4.src.size := hE1234.srcLt hb
    refine tok_bind _ (tok_sinst hT4 hbs4 hvs4) ?_
    rintro j ts5 hT5 hE5 ⟨s5, hts5, hs5inv, hs5ext, hjs, hjtm⟩
    have hE12345 := hE1234.trans hE5
    refine tok_weaken (hrec hT5 (hch.ext hE12345) (hE5.srcLt (hE1234.srcLt he) |> fun _ => by
      rw [hts5]; exact hjs)) ?_
    intro j' ts6 hT6 hE6 hP6
    obtain ⟨imgR, hTrR, hj6, hm6, hw6⟩ := hP6
    refine ⟨imgR, ?_, hj6, hm6, hw6⟩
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

theorem trK_spine_head {Γk : List Expr} {Γ : List VExpr} {T : Expr} {img : VExpr} {cT : Name} {usT : List Level}
    (h : TrKt tcx Γk Γ T img) (hf : T.getAppFn = .const cT usT) :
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

theorem tmApps_eq_appN (s : Store) (F : VExpr) (xs : List Nat) : s.tmApps F xs = appN F (xs.map s.tm) := by
  simp only [Store.tmApps, appN, List.foldl_map]

theorem tok_appBetaI : ∀ (as : List Nat) {ts : TSt} (hT : TOK env tcx ts) {f : Nat} (hf : f < ts.u.s.size),
    (∀ a ∈ as, a < ts.u.s.size) →
    TOk env tcx (TM.appBetaI f as) ts (fun j ts' => j < ts'.u.s.size ∧
      ts'.u.s.tm j = appBeta (ts.u.s.tm f) (as.map ts.u.s.tm))
  | [], ts, hT, f, hf, _ => by
    unfold TM.appBetaI
    exact tok_pure f hT ⟨hf, by simp [appBeta, appN]⟩
  | a :: as, ts, hT, f, hf, has => by
    unfold TM.appBetaI
    have ha : a < ts.u.s.size := has a (List.mem_cons_self ..)
    refine tok_bind _ (tok_u hT (ok_node hT.hu (i := f))) ?_
    rintro x ts1 hT1 hE1 ⟨st1, hts1, hEu1, hnode⟩
    have hu1 : ts1.u = st1 := by rw [hts1]
    have hnode1 : ts1.u.s.nodes[f]? = some x := by rw [hu1]; exact hnode
    have hf1 : f < ts1.u.s.size := hE1.lt hf
    have ha1 : a < ts1.u.s.size := hE1.lt ha
    have hnb := hT1.hu.store.node f x hnode1
    have hftm : ts1.u.s.tm f = ts.u.s.tm f := hE1.tm hf
    cases x with
    | lam A b =>
      have hb1 : b < ts1.u.s.size := Nat.lt_trans hnb.1.2 hf1
      refine tok_bind _ (tok_u hT1 (ok_inst hT1.hu (i := b) (a := a) (k := 0) hb1 ha1)) ?_
      rintro j ts2 hT2 hE2 ⟨st2, hts2, hEu2, hj, htm⟩
      have hu2 : ts2.u = st2 := by rw [hts2]
      have hE12 := hE1.trans hE2
      have has2 : ∀ x ∈ as, x < ts2.u.s.size := fun x hx => hE12.lt (has x (List.mem_cons_of_mem _ hx))
      have hj2 : j < ts2.u.s.size := by rw [hu2]; exact hj
      refine tok_weaken (tok_appBetaI as hT2 hj2 has2) ?_
      rintro j' ts3 hT3 hE3 ⟨hj3, htm3⟩
      refine ⟨hj3, ?_⟩
      rw [htm3]
      have hmap : as.map ts2.u.s.tm = as.map ts.u.s.tm := List.map_congr_left fun x hx =>
        hE12.tm (has x (List.mem_cons_of_mem _ hx))
      have htj : ts2.u.s.tm j = (ts1.u.s.tm b).inst (ts1.u.s.tm a) 0 := by rw [hu2, htm, hu1]
      have hlam : ts.u.s.tm f = .lam (ts1.u.s.tm A) (ts1.u.s.tm b) := by
        rw [← hftm, hnb.2]; show _ = VExpr.lam (tmOf ts1.u.s.v A) (tmOf ts1.u.s.v b); rfl
      rw [hmap, htj, hlam]
      simp only [List.map_cons, appBeta]
      rw [hE1.tm ha]
    | bvar _ | sort _ | const _ _ | app _ _ | pi _ _ =>
      have hnl : ∀ A b, ts.u.s.tm f ≠ .lam A b := by
        intro A b h; rw [← hftm, hnb.2] at h; simp [Node.denote] at h
      have hnl1 : ∀ A b, ts1.u.s.tm f ≠ .lam A b := by rw [hftm]; exact hnl
      refine tok_weaken (tok_u hT1 (ok_apps hT1.hu hf1 (as := a :: as) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha1
        · exact hE1.lt (has x (List.mem_cons_of_mem _ hx))))) ?_
      rintro j ts2 hT2 hE2 ⟨st2, hts2, hEu2, hj, htm⟩
      have hu2 : ts2.u = st2 := by rw [hts2]
      refine ⟨by rw [hu2]; exact hj, ?_⟩
      rw [hu2, htm, tmApps_eq_appN, ← hftm]
      rw [appBeta_not_lam _ hnl1]
      congr 1
      exact List.map_congr_left fun x hx => hE1.tm (has x hx)

/-- The state after `fnId` records a projection function's id. -/
abbrev fnsState (ts : TSt) (key : Name × Nat × Nat) (j : Nat) : TSt :=
  { ts with
    fns := ts.fns.insert key j }

theorem FnKey.functional {key : Name × Nat × Nat} {f1 f2 : VExpr} (h1 : FnKey tcx key f1) (h2 : FnKey tcx key f2) :
    f1 = f2 := by
  rcases h1 with ⟨k1, st1, hs1, rfl⟩ | ⟨k1, s1, hs1, rfl⟩ <;> rcases h2 with ⟨k2, st2, hs2, rfl⟩ | ⟨k2, s2, hs2, rfl⟩
  · rw [hs1] at hs2; cases hs2; rfl
  · omega
  · omega
  · rw [hs1] at hs2; cases hs2; rfl

theorem TOK.insFns {ts : TSt} (hT : TOK env tcx ts) {key : Name × Nat × Nat} {j : Nat} {fnv : VExpr}
    (hj : j < ts.u.s.size) (htm : ts.u.s.tm j = normLvE fnv) (hk : FnKey tcx key fnv) :
    TOK env tcx (fnsState ts key j) where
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
    simp only [fnsState, Std.HashMap.getElem?_insert] at hf
    split at hf
    · rename_i hkk
      cases hf
      have : key = k := by simpa using hkk
      subst this
      exact ⟨hj, fnv, htm, hk⟩
    · exact hT.fns hf

theorem tok_fnId {ts : TSt} (hT : TOK env tcx ts) {key : Name × Nat × Nat} {fnv : VExpr} (hk : FnKey tcx key fnv) :
    TOk env tcx (TM.fnId key fun _ => fnv) ts (fun j ts' => j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE fnv) := by
  unfold TM.fnId
  refine tok_bind _ (tok_get hT) ?_
  rintro st ts1 hT1 hE1 ⟨hst, hts1⟩
  subst st ts1
  split
  · rename_i j hj
    obtain ⟨hjs, fn', hfn, hk'⟩ := hT.fns hj
    refine tok_pure j hT ⟨hjs, ?_⟩
    rw [hfn, hk'.functional hk]
  · refine tok_bind _ (tok_u hT (ok_ofV hT.hu fnv)) ?_
    rintro j ts2 hT2 hE2 ⟨st2, hts2, hEu2, hj2, htm2⟩
    have hmod : TOk env tcx (modify fun st : TSt => let m := st.fns; let st := { st with fns := {} };
        { st with fns := m.insert key j }) ts2 (fun _ ts' => ts' = fnsState ts2 key j) := by
      intro a ts' h
      have e : (modify fun st : TSt => let m := st.fns; let st := { st with fns := {} };
          { st with fns := m.insert key j } : TM Unit) ts2 = .ok () (fnsState ts2 key j) := rfl
      rw [e] at h; cases h
      have hu2 : ts2.u = st2 := by rw [hts2]
      refine ⟨hT2.insFns (by rw [hu2]; exact hj2) (by rw [hu2]; exact htm2) hk, ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, rfl⟩
    refine tok_bind _ hmod ?_
    rintro _ ts3 hT3 hE3 hts3
    subst hts3
    refine tok_pure j hT3 ⟨?_, ?_⟩
    · show j < ts2.u.s.size; rw [show ts2.u = st2 by rw [hts2]]; exact hj2
    · show ts2.u.s.tm j = _; rw [show ts2.u = st2 by rw [hts2]]; exact htm2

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

theorem tok_ofE {ts : TSt} (hT : TOK env tcx ts) (T : Expr) :
    TOk env tcx (TM.ofE T) ts (fun j ts' => ∃ s, ts' = { ts with src := s } ∧ s.Inv ∧ SStore.Ext ts.src s ∧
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
  | A :: Γ, ⟨h, u, hu⟩ => ⟨onCtx_lvWF h, (hu.levelWF (onCtx_lvWF h)).1⟩

theorem hasType_levelsWF {U : Nat} {Γ : List VExpr} (hon : OnCtx Γ (env.IsType U)) {e A : VExpr}
    (h : env.HasType U Γ e A) : LevelsWF U A :=
  LevelsWF.of_levelWF (IsDefEq.levelWF (env := env) h (onCtx_lvWF hon)).2.2

/-- The site function's instance at the store's levels is the normalized instance at the exact ones (the checks of
`projSite`). -/
theorem proj_inst_eq {fn : VExpr} {lsE ls : List VLevel} (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm)
    (hc : TM.projLevelsOK fn lsE = true) (hne : (!ls.isEmpty || levelsWFB 0 fn) = true) :
    (if ls.isEmpty then normLvE fn else normLvE ((normLvE fn).instL ls)) = normLvE (fn.instL lsE) := by
  by_cases he : ls.isEmpty = true
  · have hl0 : lsE = [] := by
      subst hls; simpa using he
    have hw : levelsWFB 0 fn = true := by simpa [he] using hne
    simp only [he, ite_true, hl0]
    rw [instL_nil (levelsWFB_sound hw)]
  · simp only [he, ite_false]
    subst hls
    unfold TM.projLevelsOK at hc
    exact of_decide_eq_true hc

/-- `projFn`'s id holds the site function's normalized instance at the exact levels, on either path. -/
theorem tok_projFn {ts : TSt} (hT : TOK env tcx ts) {key : Name × Nat × Nat} {fn : VExpr} (hk : FnKey tcx key fn)
    {ls lsE : List VLevel} (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk env tcx (TM.projFn key fn ls lsE) ts (fun j ts' => j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE (fn.instL lsE)) := by
  unfold TM.projFn
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    refine tok_bind _ (tok_fnId hT hk) ?_
    rintro jf ts1 hT1 hE1 ⟨hjf, htmf⟩
    refine tok_weaken (tok_u hT1 (ok_instL hT1.hu (ls := ls) hjf)) ?_
    rintro jl ts2 hT2 hE2 ⟨st2, hts2, hEu2, hjl, html⟩
    have hu2 : ts2.u = st2 := by rw [hts2]
    exact ⟨by rw [hu2]; exact hjl, by rw [hu2, html, htmf]; exact proj_inst_eq hls hc.2 hc.1⟩
  · refine tok_weaken (tok_u hT (ok_ofV hT.hu (fn.instL lsE))) ?_
    rintro jl ts2 hT2 hE2 ⟨st2, hts2, hEu2, hjl, html⟩
    have hu2 : ts2.u = st2 := by rw [hts2]
    exact ⟨by rw [hu2]; exact hjl, by rw [hu2]; exact html⟩

theorem tok_projImg (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {key : Name × Nat × Nat} {fn : VExpr}
    (hk : FnKey tcx key fn) (np : Bool) {e' : Nat} {ls : List VLevel} {ps : List Nat} (As : List VExpr)
    (lsE : List VLevel)
    (hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size) (hAs : (ps ++ [e']).map ts.u.s.tm = As.map normLvE)
    (hAw : ∀ a ∈ As, LevelsWF tcx.Us.length a) (hfw : LevelsWF tcx.Us.length (fn.instL lsE))
    (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk env tcx (TM.projImg tcx c key fn np e' ls ps lsE) ts (fun j ts' => j < ts'.u.s.size ∧
      ts'.u.s.tm j = normLvE (appBeta (fn.instL lsE) As) ∧ ∃ A, env.HasType tcx.Us.length (Γ.map normLvE) (ts'.u.s.tm j) A ∧
        (np = true → env.HasType tcx.Us.length (Γ.map normLvE) A (.sort .zero))) := by
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  unfold TM.projImg
  refine tok_bind _ (tok_projFn hT hk hls) ?_
  rintro jl ts2 hT2 hE12 ⟨hjl2, hjltm⟩
  have hlt2 : ∀ a ∈ ps ++ [e'], a < ts2.u.s.size := fun a ha => hE12.lt (hlt a ha)
  refine tok_bind _ (tok_appBetaI (ps ++ [e']) hT2 hjl2 hlt2) ?_
  rintro img ts3 hT3 hE3 ⟨himg, htmimg⟩
  have hmap : (ps ++ [e']).map ts2.u.s.tm = As.map normLvE := by
    rw [← hAs]; exact List.map_congr_left fun x hx => hE12.tm (hlt x hx)
  have htm3 : ts3.u.s.tm img = normLvE (appBeta (fn.instL lsE) As) := by
    rw [htmimg, hjltm, hmap, ← normLvE_appBeta]
  have hE123 : TExt ts ts3 := hE12.trans hE3
  have hlv : LevelsWF tcx.Us.length (ts3.u.s.tm img) := by
    rw [htm3]; exact levelsWF_normLvE (levelsWF_appBeta As _ hfw hAw)
  refine tok_bind _ (tok_check hM hI hT3 (hch.ext hE123) himg hlv) ?_
  rintro A ts4 hT4 hE4 ⟨st4, hts4, hAlt, hty⟩
  have hE1234 : TExt ts ts4 := hE123.trans hE4
  have hQ : ∀ {ts5 : TSt}, TExt ts4 ts5 →
      (np = true → env.HasType tcx.Us.length (Γ.map normLvE) (st4.s.tm A) (.sort .zero)) →
      img < ts5.u.s.size ∧ ts5.u.s.tm img = normLvE (appBeta (fn.instL lsE) As) ∧ ∃ A',
        env.HasType tcx.Us.length (Γ.map normLvE) (ts5.u.s.tm img) A' ∧
        (np = true → env.HasType tcx.Us.length (Γ.map normLvE) A' (.sort .zero)) := by
    intro ts5 hE5 hp
    have himg5 : img < ts5.u.s.size := hE5.lt (hE4.lt himg)
    have htm5 : ts5.u.s.tm img = normLvE (appBeta (fn.instL lsE) As) := by
      rw [hE5.tm (hE4.lt himg), hE4.tm himg, htm3]
    refine ⟨himg5, htm5, st4.s.tm A, ?_, hp⟩
    rw [htm5, ← htm3]; exact hty
  cases np with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine tok_pure img hT4 ?_
    obtain ⟨a, b, A', c, -⟩ := hQ (TExt.refl _) fun h => absurd h (by simp)
    exact ⟨a, b, A', c, fun h => h.elim⟩
  | true =>
    simp only [ite_true]
    have hu4 : ts4.u = st4 := by rw [hts4]
    have hA4 : A < ts4.u.s.size := by rw [hu4]; exact hAlt
    have htyA : env.HasType tcx.Us.length (Γ.map normLvE) (ts4.u.s.tm img) (ts4.u.s.tm A) := by
      rw [hE4.tm himg, hu4]; exact hty
    have hpf : TOk env tcx (do let d ← TM.u (M.intern (.sort .zero)); TM.hasType tcx c A d) ts4
        (fun b ts' => TExt ts4 ts' ∧
          (b = true → env.HasType tcx.Us.length (Γ.map normLvE) (st4.s.tm A) (.sort .zero))) := by
      refine tok_bind _ (tok_u hT4 (ok_intern hT4.hu (x := .sort .zero) trivial)) ?_
      rintro j0 ts5 hT5 hE5 ⟨st5, hts5, hEu5, hj0, htm0⟩
      have hu5 : ts5.u = st5 := by rw [hts5]
      have htm0' : ts5.u.s.tm j0 = .sort .zero := by rw [hu5, htm0]; rfl
      have hj05 : j0 < ts5.u.s.size := by rw [hu5]; exact hj0
      have hlvA : LevelsWF tcx.Us.length (ts5.u.s.tm A) := by
        rw [hE5.tm hA4, hu4]; exact hasType_levelsWF hon hty
      refine tok_weaken (tok_hasType hM hI hT5 (hch.ext (hE1234.trans hE5)) (hE5.lt hA4) hj05 hlvA ?_) ?_
      · rw [htm0']; exact ⟨.succ .zero, .sortDF trivial trivial (show VLevel.Equiv _ _ from rfl)⟩
      · rintro b ts6 hT6 hE6 ⟨st6, hts6, hb⟩
        refine ⟨hE5.trans hE6, fun hbt => ?_⟩
        have := hb hbt
        rwa [htm0', hE5.tm hA4, hu4] at this
    refine tok_bind _ hpf ?_
    rintro b ts6 hT6 hE6 ⟨hE46, hb⟩
    split
    · rename_i hbt
      refine tok_pure img hT6 ?_
      obtain ⟨a, b', A', c', d'⟩ := hQ hE46 fun _ => hb hbt
      exact ⟨a, b', A', c', fun _ => d' rfl⟩
    · exact tok_bind (fun _ _ => False) (tok_throw _ _ _) fun _ _ _ _ h => h.elim

theorem tok_ite_throw {α : Type} {ts : TSt} (c : Prop) [Decidable c] (e : String) {m : TM α} {Q : α → TSt → Prop}
    (hm : c → TOk env tcx m ts Q) : TOk env tcx (if c then m else (do throw e; m)) ts Q := by
  intro a ts' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact hm hc a ts' h
  · simp only [hc, ↓reduceIte] at h
    cases h

theorem tok_projSite1 (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr} {st : PSite}
    (hx : TrKt tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg) (hst : siteOf tcx.kv.core tcx.recs S = some st)
    (he' : e' < ts.u.s.size) (hme : ts.u.s.tm e' = normLvE imge) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size) (hpm : ps.map ts.u.s.tm = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm)
    :
    TOk env tcx (TM.projSite tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt tcx Γk Γ (.proj S i xE) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
        LevelsWF tcx.Us.length img) := by
  subst henv
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.projSite, hst]
  refine tok_ite_throw _ _ fun h1 => tok_ite_throw _ _ fun h2 => ?_
  have hfw : LevelsWF tcx.Us.length ((st.fn i).instL lsE) := levelsWFB_sound (by simpa using h2)
  have hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hps a h
    · rw [List.mem_singleton.1 h]; exact he'
  have hAs : (ps ++ [e']).map ts.u.s.tm = (psx ++ [imge]).map normLvE := by
    simp only [List.map_append, List.map_cons, List.map_nil, hpm, hme]
  have hAw : ∀ a ∈ psx ++ [imge], LevelsWF tcx.Us.length a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hpw a h
    · rw [List.mem_singleton.1 h]; exact hlve
  refine tok_weaken (tok_projImg hM hI hT hch (key := (S, i, 0)) (Or.inl ⟨rfl, st, hst, rfl⟩) st.needsProof
    (psx ++ [imge]) lsE hlt hAs hAw hfw hls) ?_
  rintro j ts' hT' hE' ⟨hj, htm, A, hA, hpf⟩
  have hw : LevelsWF tcx.Us.length (appBeta ((st.fn i).instL lsE) (psx ++ [imge])) :=
    levelsWF_appBeta _ _ hfw hAw
  refine ⟨projImage st i lsE psx imge, ?_, hj, htm, hw⟩
  have hA' : tcx.genv.HasType tcx.Us.length Γ (projImage st i lsE psx imge) A :=
    hasType_exact hM.ordered hl hon hw (by rw [htm] at hA; exact hA)
  have hlen1 : lsE.length = st.uvars := by
    have := h1.2.1; rw [hls, List.length_map] at this; exact this
  have hlen2 : psx.length = st.nparams := by
    have := congrArg List.length hpm; simp only [List.length_map] at this; rw [← this]; exact h1.2.2
  exact .proj hx (inferG hT.hle hinf) (whnfG hT.hle hwh) hTT hsp hst h1.1 hlen1 hlen2 hhas hA' fun hn => hasType_ctx hM.ordered hl hon (hpf hn)

theorem tok_projSite2 (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr} {s : MSite}
    (hx : TrKt tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg) (hso : siteOf tcx.kv.core tcx.recs S = none)
    (hst : siteOfAll tcx.kv.core tcx.recs S = some (.inr s))
    (he' : e' < ts.u.s.size) (hme : ts.u.s.tm e' = normLvE imge) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size) (hpm : ps.map ts.u.s.tm = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk env tcx (TM.projSite tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt tcx Γk Γ (.proj S i xE) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
        LevelsWF tcx.Us.length img) := by
  subst henv
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.projSite, hso, hst]
  refine tok_ite_throw _ _ fun h1 => tok_ite_throw _ _ fun h2 => ?_
  have hfw : LevelsWF tcx.Us.length ((s.fn i).instL lsE) := levelsWFB_sound (by simpa using h2)
  have hlt : ∀ a ∈ ps ++ [e'], a < ts.u.s.size := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hps a h
    · rw [List.mem_singleton.1 h]; exact he'
  have hAs : (ps ++ [e']).map ts.u.s.tm = (psx ++ [imge]).map normLvE := by
    simp only [List.map_append, List.map_cons, List.map_nil, hpm, hme]
  have hAw : ∀ a ∈ psx ++ [imge], LevelsWF tcx.Us.length a := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hpw a h
    · rw [List.mem_singleton.1 h]; exact hlve
  refine tok_weaken (tok_projImg hM hI hT hch (key := (S, i, 1)) (Or.inr ⟨rfl, s, hst, rfl⟩) s.needsProof
    (psx ++ [imge]) lsE hlt hAs hAw hfw hls) ?_
  rintro j ts' hT' hE' ⟨hj, htm, A, hA, hpf⟩
  have hw : LevelsWF tcx.Us.length (appBeta ((s.fn i).instL lsE) (psx ++ [imge])) :=
    levelsWF_appBeta _ _ hfw hAw
  have hlen2 : psx.length = s.nparams + s.nidx := by
    have := congrArg List.length hpm; simp only [List.length_map] at this; rw [← this]; exact h1.2.2
  have himg : mImage s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge =
      appBeta ((s.fn i).instL lsE) (psx ++ [imge]) := by
    unfold mImage; rw [List.take_append_drop]
  refine ⟨mImage s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge, ?_, hj, by rw [himg]; exact htm, by rw [himg]; exact hw⟩
  have hA' : tcx.genv.HasType tcx.Us.length Γ (mImage s i lsE (psx.take s.nparams) (psx.drop s.nparams) imge) A :=
    hasType_exact hM.ordered hl hon (by rw [himg]; exact hw) (by rw [himg, ← htm]; exact hA)
  have hlen1 : lsE.length = s.uvars := by
    have := h1.2.1; rw [hls, List.length_map] at this; exact this
  exact .projM hx (inferG hT.hle hinf) (whnfG hT.hle hwh) hTT hsp hst h1.1 hlen1 hlen2 hhas hA' fun hn => hasType_ctx hM.ordered hl hon (hpf hn)

theorem tok_projSite (hM : MetaK env) (hI : ProjInj env tcx.u) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    {S : Name} {i e' : Nat} {ls lsE : List VLevel} {ps : List Nat} {xE : Expr} {imge Timg : VExpr} {Tk T : Expr}
    {psx : List VExpr}
    (hx : TrKt tcx Γk Γ xE imge)
    (hinf : inferK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk xE = some Tk)
    (hwh : whnfK tcx.look tcx.kv (typeOfEnvV tcx.kv.small tcx.env) (siteInfo tcx.kv.core tcx.recs) TM.projFuel Γk Tk = some T)
    (hTT : TrKt tcx Γk Γ T Timg) (hsp : spineV Timg = (.const S lsE, psx))
    (hhas : env.HasType tcx.Us.length Γ imge Timg)
    (he' : e' < ts.u.s.size) (hme : ts.u.s.tm e' = normLvE imge) (hlve : LevelsWF tcx.Us.length imge)
    (hps : ∀ p ∈ ps, p < ts.u.s.size) (hpm : ps.map ts.u.s.tm = psx.map normLvE)
    (hpw : ∀ x ∈ psx, LevelsWF tcx.Us.length x) (hls : ls = lsE.map Soulgem.SpecK.NatOps.lnorm) :
    TOk env tcx (TM.projSite tcx S c i e' ls ps lsE) ts (fun j ts' => ∃ img,
      TrKt tcx Γk Γ (.proj S i xE) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
        LevelsWF tcx.Us.length img) := by
  rcases hso : siteOf tcx.kv.core tcx.recs S with _ | st
  · rcases hsa : siteOfAll tcx.kv.core tcx.recs S with _ | (st' | s)
    · subst henv; simp only [TM.projSite, hso, hsa]; exact tok_throw _ _ _
    · subst henv; simp only [TM.projSite, hso, hsa]; exact tok_throw _ _ _
    · exact tok_projSite2 hM hI hT hch henv hx hinf hwh hTT hsp hhas hso hsa he' hme hlve hps hpm hpw hls
  · exact tok_projSite1 hM hI hT hch henv hx hinf hwh hTT hsp hhas hso he' hme hlve hps hpm hpw hls

theorem spine_store_facts {img : VExpr} {cT S' : Name} {lsX ls : List VLevel} {psx : List VExpr} {ps : List Nat}
    {s : Store} {h Timg : Nat} (hsp : spineV img = (.const cT lsX, psx)) (hh : s.tm h = .const S' ls)
    (happ : s.tmApps (s.tm h) ps = s.tm Timg) (htm : s.tm Timg = normLvE img) :
    S' = cT ∧ ls = lsX.map Soulgem.SpecK.NatOps.lnorm ∧ ps.map s.tm = psx.map normLvE := by
  rw [tmApps_eq_appN, htm, hh] at happ
  have h1 : spineV (appN (.const S' ls) (ps.map s.tm)) = (.const S' ls, ps.map s.tm) :=
    spineV_foldl _ (fun f a h => by cases h) _
  rw [happ, spineV_normLvE, hsp] at h1
  simp only [normLvE, Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  simp only [VExpr.const.injEq] at h2
  exact ⟨h2.1.symm, h2.2.symm, h3.symm⟩

theorem map_tm_ext {ts ts' : TSt} (hE : TExt ts ts') {ps : List Nat} (hl : ∀ p ∈ ps, p < ts.u.s.size) :
    ps.map ts'.u.s.tm = ps.map ts.u.s.tm := List.map_congr_left fun p hp => hE.tm (hl p hp)

theorem tok_proj {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} {S : Name} {i x : Nat}
    (he : e < ts.src.size) (hx : ts.src.nodes[e]? = some (.proj S i x)) (henv : tcx.genv = env)
    {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec) :
    TOk env tcx (TM.trCase tcx rec t c (.proj S i x)) ts (TrPost tcx ts Γk Γ e) := by
  subst henv
  have hsrc : ts.src.tm e = .proj S i (ts.src.tm x) := by rw [src_tm_node hT hx]; rfl
  have hbel : x < e := src_children hT hx
  have hxs : x < ts.src.size := Nat.lt_trans hbel he
  obtain ⟨hc, hΓ, hon, hl⟩ := hT.ctx hch
  simp only [TM.trCase]
  refine tok_bind _ (hrec hT hch hxs) ?_
  intro e' ts1 hT1 hE1 hPx
  obtain ⟨imge, hTrx, hje, hme, hwe⟩ := hPx
  have hch1 := hch.ext hE1
  refine tok_bind _ (tok_gk hT1 hch1) ?_
  rintro Γk' ts2 hT2 hE2 ⟨hΓk, hts2⟩
  subst hΓk; subst hts2
  refine tok_bind _ (tok_get hT1) ?_
  rintro s ts3 hT3 hE3 ⟨hs, hts3⟩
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
      obtain ⟨imgT, hTrT, hjTi, hmT, hwT⟩ := hPT
      have hTjT : ts4.src.tm jT = T := by rw [hts4]; exact htmT
      rw [hTjT] at hTrT
      split
      · rename_i cT usT hf
        split
        · rename_i usE hus
          refine tok_bind _ (tok_u hT5 (ok_spine hT5.hu hjTi)) ?_
          rintro ⟨h, ps⟩ ts6 hT6 hE6 ⟨st6, hts6, hEu6, hhl, hpl, happ⟩
          have hu6 : ts6.u = st6 := by rw [hts6]
          have hh6 : h < ts6.u.s.size := by rw [hu6]; exact hhl
          refine tok_bind _ (tok_u hT6 (ok_node hT6.hu (i := h))) ?_
          rintro nd ts7 hT7 hE7 ⟨st7, hts7, hEu7, hnode⟩
          have hu7 : ts7.u = st7 := by rw [hts7]
          have hE567 : TExt ts5 ts7 := hE6.trans hE7
          have hnb := hT7.hu.store.node h nd (by rw [hu7]; exact hnode)
          cases nd with
          | const S' ls =>
            have hhtm : ts7.u.s.tm h = .const S' ls := by
              rw [hnb.2]; rfl
            have hTimgtm : ts6.u.s.tm Timg = normLvE imgT := by rw [hE6.tm hjTi, hmT]
            have happ' : ts6.u.s.tmApps (ts6.u.s.tm h) ps = ts6.u.s.tm Timg := by rw [hu6]; exact happ
            have hhtm6 : ts6.u.s.tm h = .const S' ls := by rw [← hE7.tm hh6]; exact hhtm
            obtain ⟨us', psx, hus', hsp⟩ := trK_spine_head hTrT hf
            have hus2 : us' = usE := by rw [hus'] at hus; exact Option.some.inj hus
            subst hus2
            obtain ⟨hcT, hls, hpsm⟩ := spine_store_facts (s := ts6.u.s) hsp hhtm6 happ' hTimgtm
            subst hcT
            refine tok_ite_throw _ _ fun hS => ?_
            subst hS
            have hEa : TExt ts ts7 := hE1.trans (hE4.trans (hE5.trans (hE6.trans hE7)))
            have hTjlt6 : Timg < ts6.u.s.size := hE6.lt hjTi
            have hTm7 : ts7.u.s.tm Timg = normLvE imgT := by rw [hE7.tm hTjlt6, hTimgtm]
            have hTjlt7 : Timg < ts7.u.s.size := hE7.lt hTjlt6
            refine tok_bind _ (tok_checkSort hM hI hT7 (hch.ext hEa) hTjlt7
              (by rw [hTm7]; exact levelsWF_normLvE hwT)) ?_
            rintro u8 ts8 hT8 hE8 ⟨st8, hts8, hcs⟩
            have hu8 : ts8.u = st8 := by rw [hts8]
            have hEb : TExt ts ts8 := hEa.trans hE8
            have he'7 : e' < ts7.u.s.size := hE7.lt (hE6.lt (hE5.lt (hE4.lt hje)))
            have hme7 : ts7.u.s.tm e' = normLvE imge := by
              rw [hE7.tm (hE6.lt (hE5.lt (hE4.lt hje))), hE6.tm (hE5.lt (hE4.lt hje)), hE5.tm (hE4.lt hje),
                hE4.tm hje, hme]
            have hcs' : tcx.genv.HasType tcx.Us.length (Γ.map normLvE) (normLvE imgT) (.sort u8) := by
              rw [← hTm7]; exact hcs
            refine tok_bind _ (tok_hasType hM hI hT8 (hch.ext hEb) (hE8.lt he'7) (hE8.lt hTjlt7)
              (by rw [hE8.tm he'7, hme7]; exact levelsWF_normLvE hwe)
              ⟨u8, by rw [hE8.tm hTjlt7, hTm7]; exact hcs'⟩) ?_
            rintro b ts9 hT9 hE9 ⟨st9, hts9, hbb⟩
            refine tok_ite_throw _ _ fun hb => ?_
            have hht := hbb hb
            rw [hE8.tm he'7, hE8.tm hTjlt7, hme7, hTm7] at hht
            have hhas : tcx.genv.HasType tcx.Us.length Γ imge imgT :=
              back_hasType hM.ordered hl hon hwe hwT hcs' hht
            have hE79 : TExt ts7 ts9 := hE8.trans hE9
            have hlv_head : psx.foldl .app (.const S' (padL tcx.kv.small S' .zero us')) = imgT := by
              have := foldl_spineV imgT; rw [hsp] at this; exact this
            have hpw : ∀ a ∈ psx, LevelsWF tcx.Us.length a := by
              intro a ha
              refine LevelsWF.apps_args psx (.const S' (padL tcx.kv.small S' .zero us')) ?_ a ha
              rw [hlv_head]; exact hwT
            have hpl6 : ∀ p ∈ ps, p < ts6.u.s.size := fun p hp => by rw [hu6]; exact hpl p hp
            have hE69 : TExt ts6 ts9 := hE7.trans hE79
            have hpl9 : ∀ p ∈ ps, p < ts9.u.s.size := fun p hp => hE69.lt (hpl6 p hp)
            have hpm9 : ps.map ts9.u.s.tm = psx.map normLvE := by
              rw [map_tm_ext hE69 hpl6, hpsm]
            have hme9 : ts9.u.s.tm e' = normLvE imge := by rw [hE79.tm he'7, hme7]
            refine tok_weaken (tok_projSite hM hI hT9 (hch.ext (hEb.trans hE9)) rfl hTrx hinf hwh hTrT hsp hhas
              (hE79.lt he'7) hme9 hwe hpl9 hpm9 hpw hls) ?_
            rintro j ts' hT' hE' ⟨img, hTrI, hj, htm, hw⟩
            exact ⟨img, by rw [hsrc]; exact hTrI, hj, htm, hw⟩
          | bvar _ | sort _ | app _ _ | lam _ _ | pi _ _ => exact tok_throw _ _ _
        · exact tok_throw _ _ _
      · exact tok_throw _ _ _
    · exact tok_throw _ _ _
  · exact tok_throw _ _ _

/-- The state after `tr` records an image. -/
abbrev memoState (ts : TSt) (t e j : Nat) : TSt := { ts with memo := ts.memo.insert (t, e) j }

theorem TOK.insMemo {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr} {Γ : List VExpr}
    (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e j : Nat} (he : e < ts.src.size) (hj : j < ts.u.s.size)
    {img : VExpr} (hTr : TrKt tcx Γk Γ (ts.src.tm e) img) (hm : ts.u.s.tm j = normLvE img)
    (hw : LevelsWF tcx.Us.length img) : TOK env tcx (memoState ts t e j) where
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
      exact ⟨he, hj, img, hTr, hm, hw⟩
    · exact hT.memo hm' h'

/-! ### The pure translator (`TM.trP`): images without premises, typed once in the asking context -/

theorem lookup_getElem? : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr}, Lookup Γ i A → ∃ B, Γ[i]? = some B := by
  intro Γ i A h
  induction h with
  | zero => exact ⟨_, rfl⟩
  | succ _ ih => simpa using ih

/-- `TrK` from `TrP` and the image's typing: each premise `TrP` drops is read off the typing by inversion
(`HasType.app_inv`, `lam_inv`, `forallE_inv`, `bvar_inv`), in the store's `normLvE` forms as the checker answers. -/
theorem TrP.trK (hO : tcx.genv.Ordered) {e : Expr} {img : VExpr} (h : TrP tcx e img) :
    ∀ {Γk : List Expr} {Γ : List VExpr}, (∀ A ∈ Γ, LevelsWF tcx.Us.length A) →
      OnCtx (Γ.map normLvE) (tcx.genv.IsType tcx.Us.length) → LevelsWF tcx.Us.length img →
      VExpr.WF tcx.genv tcx.Us.length (Γ.map normLvE) (normLvE img) → TrKt tcx Γk Γ e img := by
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

theorem TrKt.sort_any {Γk : List Expr} {Γ : List VExpr} {u : Level} {img : VExpr}
    (h : TrKt tcx Γk Γ (.sort u) img) (Γk' : List Expr) (Γ' : List VExpr) : TrKt tcx Γk' Γ' (.sort u) img := by
  cases h with
  | sort h1 => exact .sort h1

theorem TrKt.const_any {Γk : List Expr} {Γ : List VExpr} {k : Name} {us : List Level} {img : VExpr}
    (h : TrKt tcx Γk Γ (.const k us) img) (Γk' : List Expr) (Γ' : List VExpr) :
    TrKt tcx Γk' Γ' (.const k us) img := by
  cases h with
  | const h1 h2 h3 => exact .const h1 h2 h3

theorem TrKt.lit_any {Γk : List Expr} {Γ : List VExpr} {l : Literal} {img : VExpr}
    (h : TrKt tcx Γk Γ (.lit l) img) (Γk' : List Expr) (Γ' : List VExpr) : TrKt tcx Γk' Γ' (.lit l) img := by
  cases h with
  | litNat h1 => exact .litNat h1
  | litStr h1 => exact .litStr h1
  | litStrQ h1 h2 => exact .litStrQ h1 h2
  | litStrV h1 h2 h3 => exact .litStrV h1 h2 h3

/-- What `trP` delivers: a `TrP` image of source id `e` (read in `ts`), its store id in `ts'`. -/
def PureImg (tcx : TCx) (ts : TSt) (e j : Nat) (ts' : TSt) : Prop :=
  ∃ img, TrP tcx (ts.src.tm e) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧ LevelsWF tcx.Us.length img

theorem PureImg.mono {ts ts1 ts2 : TSt} (hE : TExt ts1 ts2) {e j : Nat} (h : PureImg tcx ts e j ts1) :
    PureImg tcx ts e j ts2 := by
  obtain ⟨img, h1, h2, h3, h4⟩ := h
  exact ⟨img, h1, hE.lt h2, by rw [hE.tm h2]; exact h3, h4⟩

/-- `trP`'s recursive calls' contract. -/
def PRecSpec (env : VEnv) (tcx : TCx) (rec : Nat → TM (Option Nat)) : Prop :=
  ∀ {ts : TSt}, TOK env tcx ts → ∀ {e : Nat}, e < ts.src.size →
    TOk env tcx (rec e) ts (fun r ts' => ∀ j, r = some j → PureImg tcx ts e j ts')

abbrev pmState (ts : TSt) (e j : Nat) : TSt := { ts with pm := ts.pm.insert e j }

theorem TOK.insPm {ts : TSt} (hT : TOK env tcx ts) {e j : Nat} (h : PureImg tcx ts e j ts) (he : e < ts.src.size) :
    TOK env tcx (pmState ts e j) where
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
      obtain ⟨img, h1, h2, h3, h4⟩ := h
      exact ⟨he, h2, img, h1, h3, h4⟩
    · exact hT.pm hp

theorem tok_trPNode (henv : tcx.genv = env) (hN : tcx.natRec = true → NatRec tcx.recs)
    {rec : Nat → TM (Option Nat)} (hrec : PRecSpec env tcx rec) {ts : TSt} (hT : TOK env tcx ts) {e : Nat}
    (he : e < ts.src.size) {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    TOk env tcx (TM.trPNode tcx rec x) ts (fun r ts' => ∀ j, r = some j → PureImg tcx ts e j ts') := by
  have leaf : ∀ (P : TM Nat), TOk env tcx P ts (TrPost tcx ts [] [] e) → (∀ img, TrKt tcx [] [] (ts.src.tm e) img →
      ∀ Γk Γ, TrKt tcx Γk Γ (ts.src.tm e) img) →
      TOk env tcx (do return some (← P)) ts (fun r ts' => ∀ j, r = some j → PureImg tcx ts e j ts') := by
    intro P hP hany
    refine tok_bind _ hP fun j ts1 hT1 _ hj => tok_pure _ hT1 fun j' h => ?_
    cases h
    obtain ⟨img, h1, h2, h3, h4⟩ := hj
    exact ⟨img, .leaf (hany img h1), h2, h3, h4⟩
  cases x with
  | bvar i =>
    have hsrc : ts.src.tm e = .bvar i := by rw [src_tm_node hT hx]; rfl
    simp only [TM.trPNode]
    refine tok_bind _ (tok_u hT (ok_intern hT.hu (x := .bvar i) trivial)) ?_
    rintro j ts1 hT1 _ ⟨st, rfl, hEu, hj, htm⟩
    refine tok_pure _ hT1 fun j' h => ?_
    cases h
    exact ⟨.bvar i, by rw [hsrc]; exact .bvar, hj, by rw [htm]; rfl, trivial⟩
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
      obtain ⟨imgf, hTrf, hjf, hmf, hwf⟩ := (hP1 f' rfl).mono hE2
      obtain ⟨imga, hTra, hja, hma, hwa⟩ := hP2 a' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTra
      refine tok_bind _ (tok_u hT2 (ok_intern hT2.hu (x := .app f' a') ⟨hjf, hja⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.app imgf imga, by rw [hsrc]; exact .app hTrf hTra, hj, ?_, ⟨hwf, hwa⟩⟩
      rw [htm]; show VExpr.app (ts2.u.s.tm f') (ts2.u.s.tm a') = _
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
      obtain ⟨imgT, hTrT, hjT, hmT, hwT⟩ := (hP1 t' rfl).mono hE2
      obtain ⟨imgB, hTrB, hjB, hmB, hwB⟩ := hP2 b' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTrB
      refine tok_bind _ (tok_u hT2 (ok_intern hT2.hu (x := .lam t' b') ⟨hjT, hjB⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.lam imgT imgB, by rw [hsrc]; exact .lam hTrT hTrB, hj, ?_, ⟨hwT, hwB⟩⟩
      rw [htm]; show VExpr.lam (ts2.u.s.tm t') (ts2.u.s.tm b') = _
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
      obtain ⟨imgT, hTrT, hjT, hmT, hwT⟩ := (hP1 t' rfl).mono hE2
      obtain ⟨imgB, hTrB, hjB, hmB, hwB⟩ := hP2 b' rfl
      rw [hE1.srcTm (Nat.lt_trans hbel.2 he)] at hTrB
      refine tok_bind _ (tok_u hT2 (ok_intern hT2.hu (x := .pi t' b') ⟨hjT, hjB⟩)) ?_
      rintro j ts3 hT3 _ ⟨st, rfl, hEu, hj, htm⟩
      refine tok_pure _ hT3 fun j' h => ?_
      cases h
      refine ⟨.forallE imgT imgB, by rw [hsrc]; exact .forallE hTrT hTrB, hj, ?_, ⟨hwT, hwB⟩⟩
      rw [htm]; show VExpr.forallE (ts2.u.s.tm t') (ts2.u.s.tm b') = _
      rw [hmT, hmB]; rfl
    · exact tok_pure _ hT2 fun _ h => by cases h

/-- `TM.trP` meets its contract at every fuel. -/
theorem tok_trP (henv : tcx.genv = env) (hN : tcx.natRec = true → NatRec tcx.recs) :
    ∀ n, PRecSpec env tcx (TM.trP tcx n)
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
      obtain ⟨-, hjs, img, hP, hm, hw⟩ := hT.pm hj
      exact tok_pure _ hT fun j' h => by cases h; exact ⟨img, hP, hjs, hm, hw⟩
    · refine tok_bind _ (tok_get hT) ?_
      rintro s ts1 hT1 hE1 ⟨hs, hts⟩
      subst hs; subst hts
      split
      · exact tok_pure _ hT fun _ h => by cases h
      have hx := TArr.getElem?_eq_getElem he
      refine tok_bind _ (tok_snode hT hx) ?_
      rintro x ts2 hT2 hE2 ⟨hx', hts2⟩
      subst x ts2
      refine tok_bind _ (tok_trPNode henv hN (tok_trP henv hN n) hT he hx) ?_
      intro r ts3 hT3 hE3 hr
      split
      · rename_i j
        have hP := hr j rfl
        have he3 : e < ts3.src.size := hE3.srcLt he
        have hP3 : PureImg tcx ts3 e j ts3 := by
          obtain ⟨img, h1, h2, h3, h4⟩ := hP
          exact ⟨img, by rw [hE3.srcTm he]; exact h1, h2, h3, h4⟩
        have hmodify : TOk env tcx (modify fun st : TSt => let m := st.pm; let st := { st with pm := {} };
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
      · have hmodify : TOk env tcx (modify fun st : TSt => let p := st.pn; let st := { st with pn := {} };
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

theorem tok_trCase {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec)
    {e : Nat} (he : e < ts.src.size) {x : SNode} (hx : ts.src.nodes[e]? = some x) :
    TOk env tcx (TM.trCase tcx rec t c x) ts (TrPost tcx ts Γk Γ e) := by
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
  | proj S i y => exact tok_proj hM hI hT hch he hx henv hrec

/-- `trNode`: a pure node's image (`trP`) typed by one `check` in the context, `TrK` by `TrP.trK`; any other node by
`trCase`. -/
theorem tok_trNode {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec)
    {e : Nat} (he : e < ts.src.size) : TOk env tcx (TM.trNode tcx rec t e) ts (TrPost tcx ts Γk Γ e) := by
  unfold TM.trNode
  refine tok_bind _ (tok_ucx hT hch) ?_
  rintro c' ts1 hT1 hE1 ⟨hc', hts1⟩
  subst c' ts1
  refine tok_bind _ (tok_trP henv hN M.depth hT he) ?_
  intro o ts2 hT2 hE2 ho
  split
  · rename_i j
    obtain ⟨img, hP, hj, hm, hw⟩ := ho j rfl
    have hlv : LevelsWF tcx.Us.length (ts2.u.s.tm j) := by rw [hm]; exact levelsWF_normLvE hw
    refine tok_bind _ (tok_check hM hI hT2 (hch.ext hE2) hj hlv) ?_
    rintro T ts3 hT3 hE3 ⟨st3, rfl, -, hty⟩
    obtain ⟨-, -, hon, hl⟩ := hT.ctx hch
    refine tok_pure j hT3 ⟨img, ?_, hE3.lt hj, by rw [hE3.tm hj]; exact hm, hw⟩
    subst henv
    rw [hm] at hty
    exact hP.trK hM.ordered hl hon hw ⟨_, hty⟩
  · have he2 : e < ts2.src.size := hE2.srcLt he
    have hx2 : ts2.src.nodes[e]? = some ts2.src.nodes[e] := TArr.getElem?_eq_getElem he2
    refine tok_bind _ (tok_snode hT2 hx2) ?_
    rintro x ts3 hT3 hE3 ⟨hx', hts3⟩
    subst x ts3
    refine tok_weaken (tok_trCase hM hI hT2 (hch.ext hE2) henv hN hrec he2 hx2) ?_
    intro j ts4 _ _ hP
    exact hP.ext hE2 he

/-! ### Class T: a node translated one context out and lifted (`trLow`) -/

theorem tok_smask {ts : TSt} (hT : TOK env tcx ts) (e : Nat) :
    TOk env tcx (TM.smask e) ts (fun _ _ => True) := by
  intro a ts' h
  have e1 : TM.smask e ts = .ok ((TM.smaskGo ts.src e).run ts.msk).1
      { ts with msk := ((TM.smaskGo ts.src e).run ts.msk).2, pn := ts.pn } := rfl
  rw [e1] at h; cases h
  exact ⟨hT.setAux _ _, TExt.aux _ _ _, trivial⟩

theorem levelsWF_liftN_of {U : Nat} : ∀ {e : VExpr} {n k : Nat}, LevelsWF U e → LevelsWF U (e.liftN n k)
  | .bvar _, _, _, _ => trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app _ _, _, _, h => ⟨levelsWF_liftN_of h.1, levelsWF_liftN_of h.2⟩
  | .lam _ _, _, _, h => ⟨levelsWF_liftN_of h.1, levelsWF_liftN_of h.2⟩
  | .forallE _ _, _, _, h => ⟨levelsWF_liftN_of h.1, levelsWF_liftN_of h.2⟩

/-- `parentOf`: the context `k` binders out, whose chain is a suffix of `t`'s. -/
theorem parentOf_tch {tc : Array (Nat × Nat × Nat)} {src : SStore} :
    ∀ (k t to : Nat), TM.parentOf tc k t = some to → ∀ {c : Nat} {Γk : List Expr} {Γ : List VExpr},
      TCh tcx tc src t c Γk Γ → ∃ (c' : Nat) (Γk' : List Expr) (Γ' : List VExpr) (Δk : List Expr) (Δ : List VExpr), TCh tcx tc src to c' Γk' Γ' ∧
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

theorem tok_lowerT {ts : TSt} (hT : TOK env tcx ts) {k e : Nat} (he : e < ts.src.size) :
    TOk env tcx (TM.lowerT k e) ts (fun o ts' => ∀ j, o = some j → j < ts'.src.size ∧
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

/-- `trLow`'s answer is a `TrK` image: the lowered term's image one context out (`rec`), lifted (`trK_weakN`). -/
theorem tok_trLow (hO : tcx.genv.Ordered)
    (hC : LookClosed tcx.look ∧ IotaClosed tcx.kv ∧ SiteClosed tcx.kv.core tcx.recs) {ts : TSt} (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec)
    {e : Nat} (he : e < ts.src.size) :
    TOk env tcx (TM.trLow rec t e) ts (fun o ts' => ∀ r, o = some r → TrPost tcx ts Γk Γ e r ts') := by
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
        rintro img ts4 hT4 hE4 ⟨img0, hTr0, hi4, hm4, hw4⟩
        refine tok_bind _ (tok_u hT4 (ok_lift hT4.hu hi4)) ?_
        rintro r ts5 hT5 hE5 ⟨st5, rfl, -, hr5, ht5⟩
        refine tok_pure _ hT5 fun r' hr' => ?_
        cases hr'
        refine ⟨img0.liftN (Hx.tz (m >>> 1)) 0, ?_, hr5, ?_, levelsWF_liftN_of hw4⟩
        · have hTr := trK_weakK hO hC.1 hC.2.1 hC.2.2 hTr0 (Ctx.LiftN.zero Δ hlen) (KLiftN.zero Δk hlenk)
          rw [← hE1.srcTm he, hte, hΓ, hΓk]
          exact hTr
        · rw [ht5, hm4, normLvE_liftN]
      · exact tok_pure _ hT3 fun _ h => by cases h
    · exact tok_pure _ hT2 fun _ h => by cases h
  · exact tok_pure _ hT1 fun _ h => by cases h

theorem tok_trOne {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (hT : TOK env tcx ts) {t c : Nat}
    {Γk : List Expr} {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {rec : Nat → Nat → TM Nat} (hrec : RecSpec env tcx rec)
    {e : Nat} (he : e < ts.src.size) : TOk env tcx (TM.trOne tcx rec t e) ts (TrPost tcx ts Γk Γ e) := by
  unfold TM.trOne
  have hlow : TOk env tcx (if tcx.cl then TM.trLow rec t e else pure none) ts
      (fun o ts' => ∀ r, o = some r → TrPost tcx ts Γk Γ e r ts') := by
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

/-- `TM.tr` meets its contract at every fuel. -/
theorem tr_ok (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) : ∀ n, RecSpec env tcx (TM.tr tcx n)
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
      obtain ⟨hes, hjs, img, hTr, hm, hw⟩ := hT.memo hj hch
      exact tok_pure j hT ⟨img, hTr, hjs, hm, hw⟩
    · refine tok_bind _ (tok_trOne hM hI hT hch henv hN (tr_ok hM hI henv hN n) he) ?_
      intro j ts2 hT2 hE2 hP
      obtain ⟨img, hTr, hj, hm, hw⟩ := hP
      have hch2 := hch.ext hE2
      have hTr2 : TrKt tcx Γk Γ (ts2.src.tm e) img := by rw [hE2.srcTm he]; exact hTr
      have hmodify : TOk env tcx (modify fun st : TSt => let m := st.memo; let st := { st with memo := {} };
          { st with memo := m.insert (t, e) j } : TM Unit) ts2 (fun _ ts' => ts' = memoState ts2 t e j) := by
        intro a ts' h
        have e1 : (modify fun st : TSt => let m := st.memo; let st := { st with memo := {} };
            { st with memo := m.insert (t, e) j } : TM Unit) ts2 = .ok () (memoState ts2 t e j) := rfl
        rw [e1] at h; cases h
        exact ⟨hT2.insMemo hch2 (hE2.srcLt he) hj hTr2 hm hw, ⟨.refl _, .refl _, ⟨Nat.le_refl _, fun _ _ => rfl⟩,
          ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩, rfl⟩
      refine tok_bind _ hmodify ?_
      rintro _ ts3 hT3 hE3 hts3
      subst hts3
      exact tok_pure j hT3 ⟨img, hTr, hj, hm, hw⟩

/-- c34u item 3: a successful translation of source id `e` in translation context `t` returns an id whose store term is
`normLvE` of a `TrK` image, and the state keeps its meaning. -/
theorem TM.tr_sound {ts : TSt} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) (hT : TOK env tcx ts) {t c : Nat} {Γk : List Expr}
    {Γ : List VExpr} (hch : TCh tcx ts.tc ts.src t c Γk Γ) {e : Nat} (he : e < ts.src.size) (n : Nat)
    {j : Nat} {ts' : TSt} (h : TM.tr tcx n t e ts = .ok j ts') :
    TOK env tcx ts' ∧ TExt ts ts' ∧ ∃ img, TrKt tcx Γk Γ (ts.src.tm e) img ∧ j < ts'.u.s.size ∧
      ts'.u.s.tm j = normLvE img ∧ LevelsWF tcx.Us.length img :=
  tr_ok hM hI henv hN n hT hch he j ts' h
end

end Sgcheck.U
