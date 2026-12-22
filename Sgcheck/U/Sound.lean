module

public meta import Sgcheck.U.Inst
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

/-! # Soundness of the untyped checker: the move-by-move obligations -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem
set_option maxErrors 5000

/-- `st'` extends `st`: the store only grows, the numeral ids stay. -/
structure St.Ext (st st' : St) : Prop where
  store : st.s.Le st'.s
  zero : st'.zero = st.zero
  succ : st'.succ = st.succ
  btrue : st'.btrue = st.btrue
  dbl : st'.dbl = st.dbl

/-- A successful run of `m` from `st` keeps the state's meaning and extends it, and meets `Q`. -/
def Ok (env : VEnv) (U : Nat) {α : Type} (m : M α) (st : St) (Q : α → St → Prop) : Prop :=
  ∀ a st', m st = .ok a st' → StOK env U st' ∧ st.Ext st' ∧ Q a st'

/-! ## The Ok calculus and the state's growth -/

theorem St.Ext.refl (st : St) : st.Ext st := ⟨Store.Le.refl _, rfl, rfl, rfl, rfl⟩

theorem St.Ext.lt {st st' : St} (h : st.Ext st') {i : Nat} (hi : i < st.s.size) : i < st'.s.size :=
  Nat.lt_of_lt_of_le hi h.store.size

theorem St.Ext.trans {a b c : St} (h₁ : a.Ext b) (h₂ : b.Ext c) : a.Ext c :=
  ⟨h₁.store.trans h₂.store, h₂.zero.trans h₁.zero, h₂.succ.trans h₁.succ, h₂.btrue.trans h₁.btrue, h₂.dbl.trans h₁.dbl⟩

section
variable {env : VEnv} {U : Nat}

theorem ok_throw {α : Type} (e : String) (st : St) (Q : α → St → Prop) : Ok env U (throw e) st Q := by
  intro a st' h; cases h

theorem ok_pure {α : Type} {st : St} {Q : α → St → Prop} (a : α) (hS : StOK env U st) (hQ : Q a st) :
    Ok env U (pure a) st Q := by
  intro a' st' h; cases h; exact ⟨hS, .refl _, hQ⟩

theorem ok_bind {α β : Type} {st : St} {m : M α} {f : α → M β} {Q : β → St → Prop} (P : α → St → Prop)
    (hm : Ok env U m st P)
    (hf : ∀ a st', StOK env U st' → st.Ext st' → P a st' → Ok env U (f a) st' Q) :
    Ok env U (m >>= f) st Q := by
  intro b st'' h
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a st' hma
    obtain ⟨hS', hE', hP'⟩ := hm a st' hma
    obtain ⟨hS'', hE'', hQ''⟩ := hf a st' hS' hE' hP' b st'' h
    exact ⟨hS'', hE'.trans hE'', hQ''⟩
  · cases h

theorem ok_weaken {α : Type} {st : St} {m : M α} {P Q : α → St → Prop} (hm : Ok env U m st P)
    (hPQ : ∀ a st', StOK env U st' → st.Ext st' → P a st' → Q a st') : Ok env U m st Q := by
  intro a st' h
  obtain ⟨hS', hE', hP'⟩ := hm a st' h
  exact ⟨hS', hE', hPQ a st' hS' hE' hP'⟩



/-! ### Embeddings (Meta.lean): a meaning holds in every context its own embeds into (`Ctx.Lift'`) -/

theorem lift'_foldl_app (l : Lift) : ∀ (as : List VExpr) (f : VExpr),
    (as.foldl .app f).lift' l = (as.map (·.lift' l)).foldl .app (f.lift' l)
  | [], _ => rfl
  | a :: as, f => lift'_foldl_app l as (.app f a)

theorem Ctx.Lift'.skipN_append : ∀ (Ξ Γ : List VExpr), Ctx.Lift' (Lift.skipN .refl Ξ.length) Γ (Ξ ++ Γ)
  | [], _ => .refl
  | _ :: Ξ, Γ => .skip (Ctx.Lift'.skipN_append Ξ Γ)

theorem lift'_skipN (j : Nat) (e : VExpr) : e.lift' (Lift.skipN .refl j) = e.liftN j 0 :=
  VExpr.lift'_consN_skipN (k := 0)

theorem consN_liftVar_lt (ρ : Lift) : ∀ {k i : Nat}, i < k → (Lift.consN ρ k).liftVar i = i
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, h => by
    show (Lift.consN ρ k).liftVar i + 1 = i + 1
    rw [consN_liftVar_lt ρ (Nat.lt_of_succ_lt_succ h)]

theorem consN_liftVar_ge (ρ : Lift) : ∀ {k i : Nat}, k ≤ i → (Lift.consN ρ k).liftVar i = ρ.liftVar (i - k) + k
  | 0, i, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, i + 1, h => by
    show (Lift.consN ρ k).liftVar i + 1 = _
    rw [consN_liftVar_ge ρ (Nat.le_of_succ_le_succ h), Nat.add_sub_add_right, Nat.add_assoc]

theorem fixes_consN (ρ : Lift) : ∀ k : Nat, Lift.Fixes k (Lift.consN ρ k)
  | 0 => Lift.Fixes.zero
  | k + 1 => fixes_consN ρ k

theorem refl_comp' : ∀ l : Lift, Lift.refl.comp l = l
  | .refl => rfl
  | .skip l => congrArg Lift.skip (refl_comp' l)
  | .cons _ => rfl

theorem lift'_liftN_consN (ρ : Lift) (a : VExpr) (k : Nat) :
    (a.liftN k 0).lift' (Lift.consN ρ k) = (a.lift' ρ).liftN k 0 := by
  rw [← VExpr.lift'_consN_skipN (k := 0), ← VExpr.lift'_consN_skipN (k := 0), ← VExpr.lift'_comp,
    ← VExpr.lift'_comp]
  show a.lift' ((Lift.skipN .refl k).comp (Lift.consN ρ k)) = a.lift' (ρ.comp (Lift.skipN .refl k))
  rw [Lift.skipN_comp_consN, Lift.comp_skipN, refl_comp']
  rfl

theorem lift'_inst_consN (ρ : Lift) (a : VExpr) : ∀ (e : VExpr) (k : Nat),
    (e.inst a k).lift' (Lift.consN ρ k) = (e.lift' (Lift.consN ρ (k + 1))).inst (a.lift' ρ) k
  | .bvar i, k => by
    simp only [VExpr.inst, VExpr.instVar, VExpr.lift']
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · rw [if_pos h, consN_liftVar_lt ρ (Nat.lt_succ_of_lt h)]
      simp only [VExpr.lift', VExpr.inst, VExpr.instVar, consN_liftVar_lt ρ h, if_pos h]
    · rw [if_neg (Nat.lt_irrefl _), if_pos rfl, consN_liftVar_lt ρ (Nat.lt_succ_self _)]
      simp only [VExpr.inst, VExpr.instVar, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact lift'_liftN_consN ρ a i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hkj : k ≤ j := Nat.le_of_lt_succ h
      have R : (Lift.consN ρ (k + 1)).liftVar (j + 1) = (ρ.liftVar (j - k) + k) + 1 := by
        rw [consN_liftVar_ge ρ (Nat.succ_le_succ hkj), Nat.succ_sub_succ]; rfl
      rw [if_neg (by omega), if_neg (by omega), R, if_neg (by omega), if_neg (by omega)]
      simp only [VExpr.lift', Nat.add_sub_cancel, consN_liftVar_ge ρ hkj]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f x, k => by
    simp only [VExpr.inst, VExpr.lift', lift'_inst_consN ρ a f k, lift'_inst_consN ρ a x k]
  | .lam A b, k => by
    simp only [VExpr.inst, VExpr.lift']
    rw [lift'_inst_consN ρ a A k]
    exact congrArg _ (lift'_inst_consN ρ a b (k + 1))
  | .forallE A b, k => by
    simp only [VExpr.inst, VExpr.lift']
    rw [lift'_inst_consN ρ a A k]
    exact congrArg _ (lift'_inst_consN ρ a b (k + 1))

theorem lift'_instSeq (ρ : Lift) : ∀ (as : List VExpr) (e : VExpr),
    (instSeq e as 0).lift' ρ = instSeq (e.lift' (Lift.consN ρ as.length)) (as.map (·.lift' ρ)) 0
  | [], _ => rfl
  | a :: as, e => by
    show (instSeq (e.inst a (0 + as.length)) as 0).lift' ρ =
      instSeq ((e.lift' (Lift.consN ρ (as.length + 1))).inst (a.lift' ρ) (0 + (as.map (·.lift' ρ)).length))
        (as.map (·.lift' ρ)) 0
    rw [lift'_instSeq ρ as, Nat.zero_add, Nat.zero_add, List.length_map, lift'_inst_consN]

theorem lift'_instSeq_closed {e : VExpr} {as : List VExpr} (h : e.ClosedN as.length) (ρ : Lift) :
    (instSeq e as 0).lift' ρ = instSeq e (as.map (·.lift' ρ)) 0 := by
  rw [lift'_instSeq, h.lift'_eq (fixes_consN ρ _)]

theorem closedN_lamTel_body : ∀ (Ds : List VExpr) {b : VExpr} {k : Nat}, (lamTel Ds b).ClosedN k →
    b.ClosedN (k + Ds.length)
  | [], _, _, h => h
  | _ :: Ds, _, k, h => by
    have := closedN_lamTel_body Ds h.2
    have e : k + (Ds.length + 1) = k + 1 + Ds.length := by omega
    rw [List.length_cons, e]; exact this





/-! Each postcondition, stated about a context of the table and ids of the store, survives the state's growth. -/

theorem fits_single {s : Store} {Γ : List VExpr} {e : Nat} (h : s.Fits Γ e) : ∀ y ∈ [e], s.Fits Γ y :=
  fun _ hy => (List.mem_singleton.1 hy) ▸ h

theorem RedQ.ext {st st' : St} {e r : Nat} (hS : StOK env U st) (h : st.Ext st') (he : e < st.s.size)
    (hq : RedQ env U e r st) : RedQ env U e r st' := by
  obtain ⟨hr, hq⟩ := hq
  have hle := h.store
  refine ⟨Nat.lt_of_lt_of_le hr hle.size, fun he0 => ?_⟩
  rw [hle.rng _ he] at he0
  obtain ⟨h1, h2, h3⟩ := hq he0
  refine ⟨by rw [hle.rng _ hr]; exact h1, h2.le hS.store hle hr (by simp [he]),
    fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  rw [hle.lvl _ he] at hlen
  rw [hle.tm _ he] at hw ⊢; rw [hle.tm _ hr]
  exact h3 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle he).1 hf) hl hΓ hw

theorem InferQ.ext {st st' : St} {e t : Nat} (hS : StOK env U st) (h : st.Ext st') (he : e < st.s.size)
    (hq : InferQ env U e t st) : InferQ env U e t st' := by
  obtain ⟨hr, hq⟩ := hq
  have hle := h.store
  refine ⟨Nat.lt_of_lt_of_le hr hle.size, fun he0 => ?_⟩
  rw [hle.rng _ he] at he0
  obtain ⟨h1, h2, h3⟩ := hq he0
  refine ⟨by rw [hle.rng _ hr]; exact h1, h2.le hS.store hle hr (by simp [he]),
    fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  rw [hle.lvl _ he] at hlen
  rw [hle.tm _ he] at hw ⊢; rw [hle.tm _ hr]
  exact h3 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle he).1 hf) hl hΓ hw

theorem CheckQ.ext {st st' : St} {e t : Nat} (hS : StOK env U st) (h : st.Ext st') (he : e < st.s.size)
    (hq : CheckQ env U e t st) : CheckQ env U e t st' := by
  obtain ⟨hr, hq⟩ := hq
  have hle := h.store
  refine ⟨Nat.lt_of_lt_of_le hr hle.size, fun he0 => ?_⟩
  rw [hle.rng _ he] at he0
  obtain ⟨h1, h2, h3⟩ := hq he0
  refine ⟨by rw [hle.rng _ hr]; exact h1, h2.le hS.store hle hr (by simp [he]),
    fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  rw [hle.lvl _ he] at hlen
  rw [hle.tm _ he] at hw ⊢; rw [hle.tm _ hr]
  exact h3 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle he).1 hf) hl hΓ hw

theorem EqQ.ext {st st' : St} {t s : Nat} {b : Bool} (hS : StOK env U st) (h : st.Ext st') (ht : t < st.s.size)
    (hs : s < st.s.size) (hq : EqQ env U t s b st) : EqQ env U t s b st' := by
  intro hb h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ hwt hws
  have hle := h.store
  rw [hle.rng _ ht] at h0t; rw [hle.rng _ hs] at h0s
  rw [hle.lvl _ ht, hle.lvl _ hs] at hlen
  rw [hle.tm _ ht] at hwt ⊢; rw [hle.tm _ hs] at hws ⊢
  exact hq hb h0t h0s Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle ht).1 hft)
    ((Store.Fits.le_iff hS.store hle hs).1 hfs) hl hΓ hwt hws

theorem CxOK.litF {cx : Cx} {st : St} (hx : CxOK env cx st) (h : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true) :
    Soulgem.SpecK.NatOps.LitFacts env := hx.fams Soulgem.SpecK.NatOps.NumFam.lit (List.contains_iff_mem.1 h)

theorem etaDs_some {cx : Cx} {k : Name} {x : Nat × Nat × Nat} (h : etaDs cx k = some x) : cx.ds (Search.etaKey k) = some x := by
  unfold etaDs at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h

theorem CxOK.ext {cx : Cx} {st st' : St} (hx : CxOK env cx st) (h : st.Ext st') : CxOK env cx st' where
  cty hc := let ⟨ht, ci, h1, h2, h3⟩ := hx.cty hc
    ⟨Nat.lt_of_lt_of_le ht h.store.size, ci, h1, h2, (h.store.tm _ ht).trans h3⟩
  ds hd := let ⟨hl, hr, df, h1, h2, h3, h4⟩ := hx.ds hd
    ⟨Nat.lt_of_lt_of_le hl h.store.size, Nat.lt_of_lt_of_le hr h.store.size, df, h1, h2,
      (h.store.tm _ hl).trans h3, (h.store.tm _ hr).trans h4⟩
  iota hd := let ⟨hl, hr, _⟩ := hx.ds hd; let ⟨df, h1, h2, h3, h4, h5⟩ := hx.iota hd
    ⟨df, h1, h2, (h.store.tm _ hl).trans h3, (h.store.tm _ hr).trans h4, h5⟩
  projs hp f hf := let ⟨hlt, fe, Cs, h1, h2, h3, h4⟩ := hx.projs hp f hf
    ⟨Nat.lt_of_lt_of_le hlt h.store.size, fe, Cs, (h.store.tm _ hlt).trans h1, by rw [h.store.tm _ hlt]; exact h2, h3, h4⟩
  fams := hx.fams
  zero := h.zero ▸ ⟨Nat.lt_of_lt_of_le hx.zero.1 h.store.size, (h.store.tm _ hx.zero.1).trans hx.zero.2⟩
  succ := h.succ ▸ ⟨Nat.lt_of_lt_of_le hx.succ.1 h.store.size, (h.store.tm _ hx.succ.1).trans hx.succ.2⟩
  btrue := h.btrue ▸ ⟨Nat.lt_of_lt_of_le hx.btrue.1 h.store.size, (h.store.tm _ hx.btrue.1).trans hx.btrue.2⟩
  dbl := h.dbl ▸ ⟨Nat.lt_of_lt_of_le hx.dbl.1 h.store.size, (h.store.tm _ hx.dbl.1).trans hx.dbl.2⟩

theorem StOK.of_ext {st st' : St} (hS : StOK env U st) (h : st.Ext st') (hinv : st'.s.Inv)
    (hwc : st'.wc = st.wc) (hwh : st'.wh = st.wh) (hinf : st'.inf = st.inf) (hchk : st'.chk = st.chk)
    (heqv : st'.eqv = st.eqv) (hil : st'.il = st.il) (hnat : st'.nat = st.nat) (hlit : st'.lit = st.lit) : StOK env U st' := by
  refine ⟨hinv, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_,
    fun hr => ?_⟩
  · rw [hwc] at hr; obtain ⟨he, hq⟩ := hS.wc hr; exact ⟨h.lt he, hq.ext hS h he⟩
  · rw [hwh] at hr; obtain ⟨he, hq⟩ := hS.wh hr; exact ⟨h.lt he, hq.ext hS h he⟩
  · rw [hinf] at hr; obtain ⟨he, hq⟩ := hS.inf hr; exact ⟨h.lt he, hq.ext hS h he⟩
  · rw [hchk] at hr; obtain ⟨he, hq⟩ := hS.chk hr; exact ⟨h.lt he, hq.ext hS h he⟩
  · rw [heqv] at hr; obtain ⟨ha, hb, hq⟩ := hS.eqv hr; exact ⟨h.lt ha, h.lt hb, hq.ext hS h ha hb⟩
  · rw [hil] at hr; obtain ⟨hi, hj, hq⟩ := hS.il hr
    refine ⟨h.lt hi, h.lt hj, ?_⟩
    rcases hq with hq | ⟨he, hq⟩
    · exact .inl hq
    · exact .inr ⟨he, hq.mono h.store hi⟩
  · rw [hnat] at hr; obtain ⟨hi, ht, hl, hg⟩ := hS.nat hr
    exact ⟨h.lt hi, fun L k => by rw [h.store.tm _ hi]; exact ht L k, by rw [h.store.lvl _ hi]; exact hl,
      by rw [h.store.rng _ hi]; exact hg⟩
  · rw [hlit] at hr; obtain ⟨hi, ht, hl, hg⟩ := hS.lit hr
    exact ⟨h.lt hi, fun L k => by rw [h.store.tm _ hi]; exact ht L k, by rw [h.store.lvl _ hi]; exact hl,
      by rw [h.store.rng _ hi]; exact hg⟩

/-! ### The primitives of `Check.lean` -/

theorem ok_same {α : Type} {st : St} {m : M α} {Q : α → St → Prop} (hS : StOK env U st)
    (h : ∀ a st', m st = .ok a st' → st' = st ∧ Q a st) : Ok env U m st Q := by
  intro a st' hm
  obtain ⟨rfl, hq⟩ := h a st' hm
  exact ⟨hS, .refl _, hq⟩

theorem ok_tick {st : St} {cx : Cx} (hS : StOK env U st) : Ok env U (M.tick cx) st (fun _ _ => True) := by
  intro a st' h
  have e : M.tick cx st = if st.steps ≥ cx.cap then .error "fuel" { st with steps := st.steps + 1 }
      else .ok () { st with steps := st.steps + 1 } := by
    simp only [M.tick, bind, EStateM.bind, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    split <;> rfl
  rw [e] at h
  split at h
  · cases h
  · cases h
    exact ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem ok_node {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.node i) st (fun x st' => st'.s.nodes[i]? = some x) := by
  refine ok_same hS fun a st' h => ?_
  cases hx : st.s.nodes[i]? with
  | none =>
    have e : M.node i st = .error s!"no node {i}" st := by
      simp only [M.node, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hx]; rfl
    rw [e] at h; cases h
  | some x =>
    have e : M.node i st = .ok x st := by
      simp only [M.node, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hx]; rfl
    rw [e] at h; cases h; exact ⟨rfl, rfl⟩

/-- Each of `xs` is in `e`'s loose range and takes its context variables from `e`. -/
def Parts (s : Store) (e : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, s.rng x ≤ s.rng e ∧ s.FvFrom x [e]

theorem parts_of_spine {s : Store} {e h : Nat} {as : List Nat} (hh : s.Reach e h) (has : ∀ a ∈ as, s.Reach e a)
    (hrh : s.rng h ≤ s.rng e) (hra : ∀ a ∈ as, s.rng a ≤ s.rng e) : Parts s e (h :: as) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hrh, Store.FvFrom.of_reach hh⟩
  · exact ⟨hra x hx, Store.FvFrom.of_reach (has x hx)⟩

theorem ok_spine {st : St} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.spine i) st (fun r st' => r.1 < st'.s.size ∧ (∀ a ∈ r.2, a < st'.s.size) ∧
      (∀ L k, st'.s.tmApps (st'.s.tm r.1 L k) r.2 L k = st'.s.tm i L k) ∧ Parts st'.s i (r.1 :: r.2)) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.spine i st = .ok (st.s.spine i) st := rfl
  rw [e] at h; cases h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spine_spec hS.store hi
  exact ⟨rfl, h1, h2, h3, parts_of_spine h4 h5 h6 h7⟩

theorem ok_rng {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.rng i) st (fun r st' => r = st'.s.rng i) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.rng i st = .ok (st.s.rng i) st := rfl
  rw [e] at h; cases h; exact ⟨rfl, rfl⟩

theorem ok_onStore {α : Type} {st : St} {f : Store → α × Store} {Q : α → St → Prop} {p : α × Store}
    (hS : StOK env U st) (hp : f st.s = p) (hinv : p.2.Inv) (hle : st.s.Le p.2)
    (hQ : ∀ st' : St, st'.s = p.2 → Q p.1 st') : Ok env U (M.onStore f) st Q := by
  intro a st' h
  have e : M.onStore f st = .ok p.1 { st with s := p.2 } := by
    simp only [M.onStore, hp]
  rw [e] at h
  cases h
  have hE : st.Ext { st with s := p.2 } := ⟨hle, rfl, rfl, rfl, rfl⟩
  exact ⟨hS.of_ext hE hinv rfl rfl rfl rfl rfl rfl rfl rfl, hE, hQ _ rfl⟩

theorem ok_intern {st : St} {x : Node} (hS : StOK env U st) (hx : x.Below st.s.size) :
    Ok env U (M.intern x) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = x.normLv.denote st.s.v) := by
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hS.store hx
  exact ok_onStore hS (p := ((st.s.intern x).2, (st.s.intern x).1)) (by cases st.s.intern x; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4⟩

theorem ok_apps {st : St} {f : Nat} {as : List Nat} (hS : StOK env U st) (hf : f < st.s.size)
    (has : ∀ a ∈ as, a < st.s.size) :
    Ok env U (M.apps f as) st (fun j st' => j < st'.s.size ∧
      (∀ L k, st'.s.tm j L k = st.s.tmApps (st.s.tm f L k) as L k) ∧
      (∀ n, st.s.rng f ≤ n → (∀ a ∈ as, st.s.rng a ≤ n) → st'.s.rng j ≤ n) ∧ st'.s.FvFrom j (f :: as)) := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := mkApps_spec hS.store hf has
  exact ok_onStore hS (p := ((st.s.mkApps f as).2, (st.s.mkApps f as).1)) (by cases st.s.mkApps f as; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4, h6, h7⟩

theorem ok_storeOp {st : St} {w : String} {f : Store → Option Nat × Store} {P : Nat → Store → Prop}
    (hS : StOK env U st) (hf : ∀ j t, f st.s = (some j, t) → t.Inv ∧ st.s.Le t ∧ P j t) :
    Ok env U (M.storeOp w f) st (fun j st' => P j st'.s) := by
  intro a st' h
  rcases hp : f st.s with ⟨o, t⟩
  cases o with
  | none =>
    have e : M.storeOp w f st = .error s!"store {w}" { st with s := t } := by
      simp only [M.storeOp, M.onStore, bind, EStateM.bind, hp]; rfl
    rw [e] at h; cases h
  | some j =>
    have e : M.storeOp w f st = .ok j { st with s := t } := by
      simp only [M.storeOp, M.onStore, bind, EStateM.bind, hp]; rfl
    rw [e] at h; injection h with ha hs; subst ha hs
    obtain ⟨hinv, hle, hP⟩ := hf _ t hp
    have hE : st.Ext { st with s := t } := ⟨hle, rfl, rfl, rfl, rfl⟩
    exact ⟨hS.of_ext hE hinv rfl rfl rfl rfl rfl rfl rfl rfl, hE, hP⟩



/-- A split of `t` and `s` into heads `f`, `g` and paired arguments. -/
def SplitQ (t s : Nat) (r : Option (Nat × Nat × List (Nat × Nat))) (st' : St) : Prop :=
  ∀ f g ps, r = some (f, g, ps) →
    f < st'.s.size ∧ g < st'.s.size ∧ ∃ as bs : List Nat, as.length = bs.length ∧ ps = as.zip bs ∧
      (∀ a ∈ as, a < st'.s.size) ∧ (∀ b ∈ bs, b < st'.s.size) ∧
      (∀ L k, st'.s.tmApps (st'.s.tm f L k) as L k = st'.s.tm t L k) ∧
      (∀ L k, st'.s.tmApps (st'.s.tm g L k) bs L k = st'.s.tm s L k) ∧
      Parts st'.s t (f :: as) ∧ Parts st'.s s (g :: bs)

theorem ok_argPairs {st : St} {t s : Nat} (hS : StOK env U st) (ht : t < st.s.size) (hs : s < st.s.size) :
    Ok env U (M.argPairs t s) st (SplitQ t s) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.argPairs t s st = .ok (if ((st.s.spine t).2.length == (st.s.spine s).2.length) = true then
      some ((st.s.spine t).1, (st.s.spine s).1, (st.s.spine t).2.zip (st.s.spine s).2) else none) st := rfl
  rw [e] at h; cases h
  refine ⟨rfl, fun f g ps hr => ?_⟩
  split at hr
  · rename_i hl
    cases hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spine_spec hS.store ht
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := spine_spec hS.store hs
    exact ⟨h1, g1, _, _, beq_iff_eq.1 hl, rfl, h2, g2, h3, g3, parts_of_spine h4 h5 h6 h7,
      parts_of_spine g4 g5 g6 g7⟩
  · cases hr

theorem Store.tmApps_append (s : Store) (f : VExpr) (l₁ l₂ : List Nat) (L k : Nat) :
    s.tmApps f (l₁ ++ l₂) L k = s.tmApps (s.tmApps f l₁ L k) l₂ L k := by
  simp only [Store.tmApps, List.foldl_append]

theorem Parts.le {s t : Store} (hs : s.Inv) (hle : s.Le t) {e : Nat} {xs : List Nat} (he : e < s.size)
    (hxs : ∀ x ∈ xs, x < s.size) (h : Parts s e xs) : Parts t e xs := fun x hx => by
  obtain ⟨h1, h2⟩ := h x hx
  exact ⟨by rw [hle.rng _ (hxs x hx), hle.rng _ he]; exact h1, h2.le hs hle (hxs x hx) (by simp [he])⟩

theorem parts_apps {s t : Store} (hs : s.Inv) (hle : s.Le t) {e h f n : Nat} {as : List Nat}
    (he : e < s.size) (hh : h < s.size) (has : ∀ a ∈ as, a < s.size) (hP : Parts s e (h :: as))
    (hrf : ∀ m, s.rng h ≤ m → (∀ a ∈ as.take n, s.rng a ≤ m) → t.rng f ≤ m)
    (hff : t.FvFrom f (h :: as.take n)) : Parts t e (f :: as.drop n) := by
  have hx : ∀ x ∈ h :: as, x < s.size := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hh
    · exact has x hx
  have P := Parts.le hs hle he hx hP
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · refine ⟨?_, hff.trans fun y hy => ?_⟩
    · rw [hle.rng _ he]
      exact hrf _ (hP _ (List.mem_cons_self ..)).1 fun a ha =>
        (hP a (List.mem_cons_of_mem _ (List.mem_of_mem_take ha))).1
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact (P _ (List.mem_cons_self ..)).2
      · exact (P y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy))).2
  · exact P x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx))

theorem ok_projSplit {st : St} {t s : Nat} (hS : StOK env U st) (ht : t < st.s.size) (hs : s < st.s.size) :
    Ok env U (M.projSplit cx t s) st (SplitQ t s) := by
  unfold M.projSplit
  refine ok_bind _ (ok_spine hS ht) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm, hpt⟩ := hsp
  dsimp only at hh has htm hpt
  refine ok_bind _ (ok_spine hS₁ (hE₁.lt hs)) fun sp st₂ hS₂ hE₂ hsp => ?_
  obtain ⟨h', bs⟩ := sp
  obtain ⟨hh', hbs, hsm, hps⟩ := hsp
  dsimp only at hh' hbs hsm hps ⊢
  refine ok_bind _ (ok_node hS₂) fun nd st₃ hS₃ hE₃ _ => ?_
  have hnone : Ok env U (pure none : M (Option (Nat × Nat × List (Nat × Nat)))) st₃ (SplitQ t s) :=
    ok_pure _ hS₃ fun _ _ _ h => nomatch h
  split
  rotate_left
  · exact hnone
  rename_i rec _ _
  rcases hr : cx.recs rec with _ | sh
  · simp only [hr]; exact hnone
  simp only [hr]
  split
  · exact hnone
  split
  · exact hnone
  rename_i hcond
  have hlen : as.length = bs.length := Classical.byContradiction fun hh => hcond (by simp [hh])
  have E13 : st₁.Ext st₃ := hE₂.trans hE₃
  have hhas : ∀ a ∈ as.take (sh.nPre + 1), a < st₃.s.size := fun a ha => E13.lt (has a (List.mem_of_mem_take ha))
  refine ok_bind _ (ok_apps hS₃ (E13.lt hh) hhas) fun f st₄ hS₄ hE₄ hf => ?_
  have hhbs : ∀ b ∈ bs.take (sh.nPre + 1), b < st₄.s.size :=
    fun b ha => (hE₃.trans hE₄).lt (hbs b (List.mem_of_mem_take ha))
  refine ok_bind _ (ok_apps hS₄ ((hE₃.trans hE₄).lt hh') hhbs) fun g st₅ hS₅ hE₅ hg => ?_
  refine ok_pure _ hS₅ fun f' g' ps hr => ?_
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  have E15 : st₁.Ext st₅ := E13.trans (hE₄.trans hE₅)
  have E25 : st₂.Ext st₅ := hE₃.trans (hE₄.trans hE₅)
  have E24 : st₂.Ext st₄ := hE₃.trans hE₄
  have ht1 : t < st₁.s.size := hE₁.lt ht
  have hs2 : s < st₂.s.size := (hE₁.trans hE₂).lt hs
  refine ⟨hE₅.lt hf.1, hg.1, as.drop (sh.nPre + 1), bs.drop (sh.nPre + 1), by simp [hlen], rfl,
    fun a ha => E15.lt (has a (List.mem_of_mem_drop ha)), fun b hb => E25.lt (hbs b (List.mem_of_mem_drop hb)),
    fun L k => ?_, fun L k => ?_, ?_, ?_⟩
  · rw [hE₅.store.tm f hf.1, hf.2.1 L k, E13.store.tm h hh,
      Store.tmApps_le E13.store (fun a ha => has a (List.mem_of_mem_take ha)),
      Store.tmApps_le E15.store (fun a ha => has a (List.mem_of_mem_drop ha)), ← Store.tmApps_append,
      List.take_append_drop, htm L k, E15.store.tm t ht1]
  · rw [hg.2.1 L k, E24.store.tm h' hh',
      Store.tmApps_le E24.store (fun a ha => hbs a (List.mem_of_mem_take ha)),
      Store.tmApps_le E25.store (fun a ha => hbs a (List.mem_of_mem_drop ha)), ← Store.tmApps_append,
      List.take_append_drop, hsm L k, E25.store.tm s hs2]
  · have P3 := Parts.le hS₁.store E13.store ht1 (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hh
      · exact has x hx) hpt
    have P4 := parts_apps hS₃.store hE₄.store (E13.lt ht1) (E13.lt hh) (fun a ha => E13.lt (has a ha)) P3
      hf.2.2.1 hf.2.2.2
    exact Parts.le hS₄.store hE₅.store (hE₄.lt (E13.lt ht1)) (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hf.1
      · exact hE₄.lt (E13.lt (has x (List.mem_of_mem_drop hx)))) P4
  · have P4 := Parts.le hS₂.store E24.store hs2 (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hh'
      · exact hbs x hx) hps
    exact parts_apps hS₄.store hE₅.store (E24.lt hs2) (E24.lt hh') (fun a ha => E24.lt (hbs a ha)) P4
      hg.2.2.1 hg.2.2.2




theorem ok_get {st : St} (hS : StOK env U st) : Ok env U (get : M St) st (fun a st' => a = st') :=
  ok_same hS fun a st' h => by cases h; exact ⟨rfl, rfl⟩




theorem ok_insert_eqv {st : St} {t s : Nat} (hS : StOK env U st) (ht : t < st.s.size) (hs : s < st.s.size)
    (hq : EqQ env U t s true st) :
    Ok env U (modify fun st : St => let m := st.eqv; let st := { st with eqv := {} }; { st with eqv := m.insert (t, s) })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, fun hm => ?_, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rcases Std.HashSet.mem_insert.1 hm with he | hm
  · obtain ⟨rfl, rfl⟩ : (t, s) = _ := beq_iff_eq.1 he
    exact ⟨ht, hs, hq⟩
  · exact hS.eqv hm

theorem IsDefEqU.toSort (hM : MetaK env) {Γ : List VExpr} {T T' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hT : env.IsType U Γ T) (h : env.IsDefEqU U Γ T T') : ∃ u, env.IsDefEq U Γ T T' (.sort u) := by
  obtain ⟨u, hu⟩ := hT
  obtain ⟨A, hA⟩ := h
  obtain ⟨_, hw⟩ := hM.uniq hΓ hu hA
  exact ⟨u, .defeqDF hw.symm hA⟩

theorem IsDefEqU.app_congr (hM : MetaK env) {Γ : List VExpr} {f g a b : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hfa : VExpr.WF env U Γ (.app f a)) (hf : env.IsDefEqU U Γ f g) (ha : env.IsDefEqU U Γ a b) :
    env.IsDefEqU U Γ (.app f a) (.app g b) := by
  obtain ⟨_, _, hfT, haT⟩ := hfa.app_inv hM.ordered hΓ
  obtain ⟨_, hX⟩ := hf
  obtain ⟨_, h1⟩ := hM.uniq hΓ hfT hX
  obtain ⟨_, hY⟩ := ha
  obtain ⟨_, h2⟩ := hM.uniq hΓ haT hY
  exact ⟨_, .appDF (.defeqDF h1.symm hX) (.defeqDF h2.symm hY)⟩

theorem IsDefEqU.apps_congr (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {as bs : List VExpr} {f g : VExpr}, as.length = bs.length → VExpr.WF env U Γ (as.foldl .app f) →
      env.IsDefEqU U Γ f g → (∀ p ∈ as.zip bs, env.IsDefEqU U Γ p.1 p.2) →
      env.IsDefEqU U Γ (as.foldl .app f) (bs.foldl .app g)
  | [], [], _, _, _, _, hfg, _ => hfg
  | a :: as, b :: bs, f, g, hl, hw, hfg, hp => by
    have hfa := (VExpr.WF.apps_inv hM hΓ (as := as) (f := .app f a) hw).1
    exact IsDefEqU.apps_congr hM hΓ (as := as) (bs := bs) (f := .app f a) (g := .app g b) (Nat.succ.inj hl) hw
      (IsDefEqU.app_congr hM hΓ hfa hfg (hp (a, b) (List.mem_cons_self ..)))
      (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))

theorem IsDefEqU.lam_congr (hM : MetaK env) {Γ : List VExpr} {A b A' b' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hw : VExpr.WF env U Γ (.lam A b)) (hw' : VExpr.WF env U Γ (.lam A' b'))
    (hA : A = A' ∨ (VExpr.WF env U Γ A → VExpr.WF env U Γ A' → env.IsDefEqU U Γ A A'))
    (hb : OnCtx (A :: Γ) (env.IsType U) → VExpr.WF env U (A :: Γ) b → VExpr.WF env U (A :: Γ) b' →
      env.IsDefEqU U (A :: Γ) b b') :
    env.IsDefEqU U Γ (.lam A b) (.lam A' b') := by
  obtain ⟨hAt, hbw⟩ := hw.lam_inv hM.ordered hΓ
  obtain ⟨hA't, hb'w⟩ := hw'.lam_inv hM.ordered hΓ
  obtain ⟨u, hAA⟩ : ∃ u, env.IsDefEq U Γ A A' (.sort u) := by
    rcases hA with rfl | hA
    · obtain ⟨u, h⟩ := hAt; exact ⟨u, h⟩
    · exact IsDefEqU.toSort hM hΓ hAt
        (hA (let ⟨_, h⟩ := hAt; ⟨_, h⟩) (let ⟨_, h⟩ := hA't; ⟨_, h⟩))
  have hb'w' : VExpr.WF env U (A :: Γ) b' := hb'w.defeqDFC hM.ordered (.succ .zero hAA.symm)
  have hΓ' : OnCtx (A :: Γ) (env.IsType U) := ⟨hΓ, hAt⟩
  obtain ⟨X, hX⟩ := hb hΓ' hbw hb'w'
  obtain ⟨B, hbB⟩ := hbw
  obtain ⟨_, hBX⟩ := hM.uniq hΓ' hbB hX
  exact ⟨_, .lamDF hAA (.defeqDF hBX.symm hX)⟩

theorem IsDefEqU.forallE_congr (hM : MetaK env) {Γ : List VExpr} {A b A' b' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hw : VExpr.WF env U Γ (.forallE A b)) (hw' : VExpr.WF env U Γ (.forallE A' b'))
    (hA : A = A' ∨ (VExpr.WF env U Γ A → VExpr.WF env U Γ A' → env.IsDefEqU U Γ A A'))
    (hb : OnCtx (A :: Γ) (env.IsType U) → VExpr.WF env U (A :: Γ) b → VExpr.WF env U (A :: Γ) b' →
      env.IsDefEqU U (A :: Γ) b b') :
    env.IsDefEqU U Γ (.forallE A b) (.forallE A' b') := by
  obtain ⟨_, hw⟩ := hw
  obtain ⟨_, hw'⟩ := hw'
  obtain ⟨hAt, hbt⟩ := VEnv.HasType.forallE_inv hM.ordered hw
  obtain ⟨hA't, hb't⟩ := VEnv.HasType.forallE_inv hM.ordered hw'
  obtain ⟨u, hAA⟩ : ∃ u, env.IsDefEq U Γ A A' (.sort u) := by
    rcases hA with rfl | hA
    · obtain ⟨u, h⟩ := hAt; exact ⟨u, h⟩
    · exact IsDefEqU.toSort hM hΓ hAt
        (hA (let ⟨_, h⟩ := hAt; ⟨_, h⟩) (let ⟨_, h⟩ := hA't; ⟨_, h⟩))
  have hb't' : env.IsType U (A :: Γ) b' := hb't.defeqDFC hM.ordered (.succ .zero hAA.symm)
  have hΓ' : OnCtx (A :: Γ) (env.IsType U) := ⟨hΓ, hAt⟩
  have hbw : VExpr.WF env U (A :: Γ) b := let ⟨_, h⟩ := hbt; ⟨_, h⟩
  have hb'w : VExpr.WF env U (A :: Γ) b' := let ⟨_, h⟩ := hb't'; ⟨_, h⟩
  obtain ⟨_, hbb⟩ := IsDefEqU.toSort hM hΓ' hbt (hb hΓ' hbw hb'w)
  exact ⟨_, .forallEDF hAA hbb⟩

theorem Store.tmApps_eq' (s : Store) (f : VExpr) (as : List Nat) (L k : Nat) :
    s.tmApps f as L k = (as.map fun a => s.tm a L k).foldl .app f := by
  simp only [Store.tmApps, List.foldl_map]

end

section
variable (env : VEnv) (U : Nat)


/-- `e` is a type in sort `u`, checked. -/
def CheckSortQ (e : Nat) (u : VLevel) (st : St) : Prop :=
  st.s.rng e = 0 → ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl e → st.s.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' →
    OnCtx Γ' (env.IsType U) → LevelsWF U (st.s.tm e Γ0.length 0) →
      env.HasType U Γ' ((st.s.tm e Γ0.length 0).lift' l) (.sort u)

/-- Well-typed `e` is a type in sort `u`. -/
def SortOfQ (e : Nat) (u : VLevel) (st : St) : Prop :=
  st.s.rng e = 0 → ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl e → st.s.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' →
    OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((st.s.tm e Γ0.length 0).lift' l) →
      env.HasType U Γ' ((st.s.tm e Γ0.length 0).lift' l) (.sort u)

/-- `some true` means equal, as `EqQ`; `some false` and `none` claim nothing. -/
def EqOQ (t s : Nat) (b : Option Bool) (st : St) : Prop := EqQ env U t s (b == some true) st

/-- Every pair is equal when both sides are well typed. -/
def ArgsQ (ps : List (Nat × Nat)) (b : Bool) (st : St) : Prop :=
  b = true → ∀ p ∈ ps, EqQ env U p.1 p.2 true st

/-- `true` means well-typed `T` is a proposition. -/
def PropQ (T : Nat) (b : Bool) (st : St) : Prop :=
  b = true → st.s.rng T = 0 → ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl T → st.s.Fits Γ0 T →
    Ctx.Lift' l Γ0 Γ' → OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((st.s.tm T Γ0.length 0).lift' l) →
      env.HasType U Γ' ((st.s.tm T Γ0.length 0).lift' l) (.sort .zero)

/-- Any two inhabitants of a substitution instance of `T` are convertible. -/
def ULv (Γ : List VExpr) (T : VExpr) : Prop :=
  ∀ Γ₀ σ, OnCtx Γ₀ (env.IsType U) → VEnv.Ctx.SubstEq env U Γ₀ σ σ Γ → ∀ a b,
    env.HasType U Γ₀ a (T.subst σ) → env.HasType U Γ₀ b (T.subst σ) → env.IsDefEq U Γ₀ a b (T.subst σ)

def TelV (Γ : List VExpr) (F : VExpr) (k : Nat) : Prop :=
  ∀ Γ₀ σ, OnCtx Γ₀ (env.IsType U) → VEnv.Ctx.SubstEq env U Γ₀ σ σ Γ → ∀ h h' (as bs : List VExpr),
    as.length = k → bs.length = k → env.IsDefEq U Γ₀ h h' (F.subst σ) →
    VExpr.WF env U Γ₀ (as.foldl .app h) → VExpr.WF env U Γ₀ (bs.foldl .app h') →
    env.IsDefEqU U Γ₀ (as.foldl .app h) (bs.foldl .app h')

/-- `P` holds of `T`'s reading at every lift of a context fitting `T` at its level where that reading is a type. -/
def SemQ (P : List VExpr → VExpr → Prop) (T : Nat) (st : St) : Prop :=
  T < st.s.size ∧ (st.s.rng T = 0 → ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl T → st.s.Fits Γ0 T →
    Ctx.Lift' l Γ0 Γ' → OnCtx Γ' (env.IsType U) → env.IsType U Γ' ((st.s.tm T Γ0.length 0).lift' l) →
      P Γ' ((st.s.tm T Γ0.length 0).lift' l))

/-- Every id a memo marks `true` is unit-like. -/
def MemoQ (m : Std.HashMap Nat Bool) (st : St) : Prop := ∀ T, m[T]? = some true → SemQ env U (ULv env U) T st

/-- The term an id spine denotes at depth `L`. -/
abbrev appsTm (st : St) (f : VExpr) (args : List Nat) (L : Nat) : VExpr := st.s.tmApps f args L 0

/-- `some r`: the recursor application reduces to `r`, in every context fitting the arguments. -/
def RecQ (rec : Name) (ls : List VLevel) (args : List Nat) (r : Option Nat) (st : St) : Prop :=
  ∀ x, r = some x → x < st.s.size ∧ ((∀ a ∈ args, st.s.rng a = 0) → st.s.rng x = 0 ∧ st.s.FvFrom x args ∧
    ∀ (Γ1 : List VExpr) l Γ', (∀ a ∈ args, st.s.Fits Γ1 a) → Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
      VExpr.WF env U Γ' ((appsTm st (.const rec ls) args Γ1.length).lift' l) →
        env.IsDefEqU U Γ' ((appsTm st (.const rec ls) args Γ1.length).lift' l) ((st.s.tm x Γ1.length 0).lift' l))

/-- `lazyDelta`'s answer: a decided pair is sound, and both returned sides are reducts of the given ones. -/
def LazyQ (t s : Nat) (r : Option Bool × Nat × Nat) (st : St) : Prop :=
  EqOQ env U t s r.1 st ∧ RedQ env U t r.2.1 st ∧ RedQ env U s r.2.2 st

end

/-! ## The moves. Hypotheses common to all: `MetaK env`, `StOK`, `CxOK`, the context in the table. -/

section
variable {env : VEnv} {U : Nat} {cx : Cx}

theorem ArgsQ.ext {st st' : St} {ps : List (Nat × Nat)} {b : Bool} (hS : StOK env U st) (h : st.Ext st')
    (hps : ∀ p ∈ ps, p.1 < st.s.size ∧ p.2 < st.s.size) (hq : ArgsQ env U ps b st) : ArgsQ env U ps b st' :=
  fun hb p hp => (hq hb p hp).ext hS h (hps p hp).1 (hps p hp).2

theorem eqQ_apps (hM : MetaK env) {st : St} (hst : st.s.Inv) {t s f g : Nat} {as bs : List Nat} (hl : as.length = bs.length)
    (htm : ∀ L k, st.s.tmApps (st.s.tm f L k) as L k = st.s.tm t L k)
    (hsm : ∀ L k, st.s.tmApps (st.s.tm g L k) bs L k = st.s.tm s L k)
    (hpt : Parts st.s t (f :: as)) (hps : Parts st.s s (g :: bs))
    (hfg : EqQ env U f g true st) (hp : ∀ p ∈ as.zip bs, EqQ env U p.1 p.2 true st) :
    EqQ env U t s true st := by
  intro _ h0t h0s Γ0 l Γ' hlen hft hfs hL hΓ hwt hws
  have pt : ∀ x ∈ f :: as, st.s.rng x = 0 ∧ st.s.Fits Γ0 x := fun x hx => by
    obtain ⟨h1, h2⟩ := hpt x hx
    refine ⟨by omega, Store.Fits.of_from (fits_single hft) ?_ h2⟩
    have := Store.lvl_le_of_from hst h2; have := hft.1; omega
  have ps : ∀ x ∈ g :: bs, st.s.rng x = 0 ∧ st.s.Fits Γ0 x := fun x hx => by
    obtain ⟨h1, h2⟩ := hps x hx
    refine ⟨by omega, Store.Fits.of_from (fits_single hfs) ?_ h2⟩
    have := Store.lvl_le_of_from hst h2; have := hfs.1; omega
  rw [← htm, Store.tmApps_eq', lift'_foldl_app, List.map_map] at hwt ⊢
  rw [← hsm, Store.tmApps_eq', lift'_foldl_app, List.map_map] at hws ⊢
  obtain ⟨hwf, hwa⟩ := VExpr.WF.apps_inv hM hΓ hwt
  obtain ⟨hwg, hwb⟩ := VExpr.WF.apps_inv hM hΓ hws
  have pf := pt f (List.mem_cons_self ..)
  have pg := ps g (List.mem_cons_self ..)
  refine IsDefEqU.apps_congr hM hΓ (by simp only [List.length_map, hl]) hwt
    (EqQ.hit hst hfg pf.1 pg.1 pf.2 pg.2 hL hΓ hwf hwg) fun p hp' => ?_
  rw [List.zip_map, List.mem_map] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  have hq' := List.of_mem_zip hq
  have p1 := pt q.1 (List.mem_cons_of_mem _ hq'.1)
  have p2 := ps q.2 (List.mem_cons_of_mem _ hq'.2)
  exact EqQ.hit hst (hp q hq) p1.1 p2.1 p1.2 p2.2 hL hΓ (hwa _ (List.mem_map_of_mem hq'.1))
    (hwb _ (List.mem_map_of_mem hq'.2))

theorem ok_litOf {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.litOf? i) st (fun _ _ => True) :=
  ok_same hS fun a st' h => by cases h; exact ⟨rfl, trivial⟩

/-! ### The store's instance of an equation -/

def storeSide (ls : List VLevel) (e : VExpr) : VExpr :=
  if ls.isEmpty then normLvE e else normLvE ((normLvE e).instL ls)

theorem closedN_normLvE : ∀ {e : VExpr} {k : Nat}, e.ClosedN k → (normLvE e).ClosedN k
  | .bvar _, _, h => h
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app _ _, _, h => ⟨closedN_normLvE h.1, closedN_normLvE h.2⟩
  | .lam _ _, _, h => ⟨closedN_normLvE h.1, closedN_normLvE h.2⟩
  | .forallE _ _, _, h => ⟨closedN_normLvE h.1, closedN_normLvE h.2⟩

theorem closedN_storeSide {ls : List VLevel} {e : VExpr} {k : Nat} (h : e.ClosedN k) : (storeSide ls e).ClosedN k := by
  unfold storeSide; split
  · exact closedN_normLvE h
  · exact closedN_normLvE (closedN_normLvE h).instL

theorem lift'_closed {e : VExpr} (h : e.ClosedN) (l : Lift) : e.lift' l = e := h.lift'_eq Lift.Fixes.zero

theorem storeSide_lhs_lift' (hM : MetaK env) {df : VDefEq} (hd : env.defeqs df) (ls : List VLevel) (l : Lift) :
    (storeSide ls df.lhs).lift' l = storeSide ls df.lhs :=
  lift'_closed (closedN_storeSide (hM.ordered.closed.2 hd).1.1) l

theorem storeSide_rhs_lift' (hM : MetaK env) {df : VDefEq} (hd : env.defeqs df) (ls : List VLevel) (l : Lift) :
    (storeSide ls df.rhs).lift' l = storeSide ls df.rhs :=
  lift'_closed (closedN_storeSide (hM.ordered.closed.2 hd).2.1) l

theorem IsDefEq.atU_of_zero {e1 e2 A : VExpr} (h : env.IsDefEq 0 [] e1 e2 A) : env.IsDefEq U [] e1 e2 A := by
  have hw := h.levelWF (W := trivial)
  have := h.instL (ls := []) (U' := U) (fun _ h => nomatch h)
  have e : ∀ {e : VExpr}, e.LevelWF 0 → e.instL [] = e := fun h => h.instL_id
  rwa [e hw.1, e hw.2.1, e hw.2.2] at this

theorem defeq_normLvE (hO : env.Ordered) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) : env.IsDefEq U Γ (normLvE e1) (normLvE e2) A := by
  have hw := h.levelWF (onCtx_levelWF hΓ)
  have h2 := VEnv.IsDefEq.eqUpToLevels hO hΓ h (eqUpToLevels_normLvE hw.2.1)
  exact (VEnv.IsDefEq.eqUpToLevels hO hΓ h2.symm (eqUpToLevels_normLvE hw.1)).symm

theorem storeSide_defeq (hO : env.Ordered) {df : VDefEq} {ls : List VLevel} (hd : env.defeqs df)
    (hls : ∀ l ∈ ls, l.WF U) (hn : ls.length = df.uvars) :
    ∃ T, env.IsDefEq U [] (storeSide ls df.lhs) (storeSide ls df.rhs) T := by
  have h0 : OnCtx ([] : List VExpr) (env.IsType df.uvars) := trivial
  have hx := defeq_normLvE hO h0 (VEnv.IsDefEq.extra0 hd (hO.defEqWF hd))
  unfold storeSide
  split
  · rename_i he
    have : df.uvars = 0 := by rw [← hn]; simpa using he
    rw [this] at hx
    exact ⟨_, IsDefEq.atU_of_zero hx⟩
  · have hU : OnCtx ([] : List VExpr) (env.IsType U) := trivial
    exact ⟨_, defeq_normLvE hO hU (hx.instL hls)⟩

theorem storeSide_lamTel (ls : List VLevel) (Cs : List VExpr) (b : VExpr) :
    storeSide ls (lamTel Cs b) = lamTel (Cs.map (storeSide ls)) (storeSide ls b) := by
  unfold storeSide
  split
  · exact lamTel_normLvE Cs b
  · rw [lamTel_normLvE, lamTel_instL, lamTel_normLvE]; simp only [List.map_map]; rfl

theorem Occ.atU_of_zero {t x D : VExpr} (h : Occ env 0 t x D) : Occ env U t x D :=
  let ⟨h, T, qs, rest, hh, hs, hd⟩ := h; ⟨h, T, qs, rest, IsDefEq.atU_of_zero hh, hs, hd⟩

theorem Det.storeSide (hO : env.Ordered) {uv : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U)
    (hn : ls.length = uv) {Cs : List VExpr} {b : VExpr} (h : Det env uv Cs b) :
    Det env U (Cs.map (Sgcheck.U.storeSide ls)) (Sgcheck.U.storeSide ls b) := by
  by_cases he : ls.isEmpty
  · have : uv = 0 := by rw [← hn]; simpa using he
    subst this
    have h' := h.normLvE hO
    intro i hi
    have := (h' i (by simpa using hi)).atU_of_zero (U := U)
    simpa [Sgcheck.U.storeSide, he] using this
  · have h' := ((h.normLvE hO).instL hls).normLvE hO
    intro i hi
    have := h' i (by simpa using hi)
    simpa [Sgcheck.U.storeSide, he] using this

/-! ### Projection templates -/

/-- What the store holds for a (normalized) term instantiated at `ls` (`ok_instL`). -/
def stI (ls : List VLevel) (y : VExpr) : VExpr := if ls.isEmpty then y else normLvE (y.instL ls)

theorem storeSide_eq_stI (ls : List VLevel) (e : VExpr) : storeSide ls e = stI ls (normLvE e) := rfl

theorem seqB_eq_instSeq : ∀ {Cs : List VExpr} {b : VExpr} {as : List VExpr}, as.length = Cs.length →
    seqB Cs b as = instSeq b as 0
  | [], b, [], _ => rfl
  | [], _, _ :: _, hl => by simp at hl
  | _ :: _, _, [], hl => by simp at hl
  | _ :: Cs, b, a :: as, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [seqB, instSeq, Nat.zero_add]
    rw [seqB_eq_instSeq (by simp [instTel_length, hl]), ← hl]

theorem lamTel_eq_nonlam : ∀ {Ds Cs : List VExpr} {b c : VExpr}, lamTel Ds b = lamTel Cs c →
    (∀ A x, b ≠ .lam A x) → (∀ A x, c ≠ .lam A x) → Ds = Cs ∧ b = c
  | [], [], _, _, h, _, _ => ⟨rfl, h⟩
  | [], C :: Cs, b, c, h, hb, _ => absurd (by simpa [lamTel] using h : b = .lam C (lamTel Cs c)) (hb C _)
  | D :: Ds, [], b, c, h, _, hc => absurd (by simpa [lamTel] using h.symm : c = .lam D (lamTel Ds b)) (hc D _)
  | D :: Ds, C :: Cs, b, c, h, hb, hc => by
    simp only [lamTel, VExpr.lam.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := lamTel_eq_nonlam h2 hb hc
    exact ⟨by rw [this.1], this.2⟩

theorem storeSide_nonlam (ls : List VLevel) {B : VExpr} (h : ∀ A x, B ≠ .lam A x) :
    ∀ A x, storeSide ls B ≠ .lam A x := by
  intro A x
  unfold storeSide
  split <;> cases B <;> first | exact absurd rfl (h _ _) | simp [normLvE, VExpr.instL]

theorem stI_hasType (hO : env.Ordered) {ls : List VLevel} {uv : Nat} (hls : ∀ l ∈ ls, l.WF U)
    (hn : ls.length = uv) {e T : VExpr} (h : env.HasType uv [] e T) : ∃ T', env.HasType U [] (stI ls e) T' := by
  unfold stI
  split
  · rename_i he
    have : uv = 0 := by rw [← hn]; simpa using he
    subst this
    exact ⟨T, IsDefEq.atU_of_zero h⟩
  · have hU : OnCtx ([] : List VExpr) (env.IsType U) := trivial
    exact ⟨_, (HasType.normLvE hO hU (h.instL hls))⟩

theorem hasType_conv (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {x x' D D' : VExpr}
    (hx : env.HasType U Γ x D) (hx' : env.HasType U Γ x' D') (h : env.IsDefEqU U Γ x x') :
    ∃ u, env.IsDefEq U Γ D D' (.sort u) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h1⟩ := hM.uniq hΓ hx h
  exact hM.uniq hΓ (.defeqDF h1.symm h) hx'

theorem storeSide_apps_wf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {df : VDefEq}
    {ls : List VLevel} {as : List VExpr} (hd : env.defeqs df)
    (hD : Det env df.uvars (lamSplit df.lhs).1 (lamSplit df.lhs).2)
    (hls : ∀ l ∈ ls, l.WF U) (hn : ls.length = df.uvars) (hl : as.length = (lamSplit df.lhs).1.length)
    (hw : VExpr.WF env U Γ (seqB ((lamSplit df.lhs).1.map (storeSide ls)) (storeSide ls (lamSplit df.lhs).2) as)) :
    VExpr.WF env U Γ (as.foldl .app (storeSide ls df.lhs)) := by
  obtain ⟨_, hx⟩ := storeSide_defeq hM.ordered hd hls hn
  have hlam : VExpr.WF env U Γ (storeSide ls df.lhs) := ⟨_, (hx.trans hx.symm).weak0 hM.ordered⟩
  rw [← lamTel_lamSplit df.lhs, storeSide_lamTel] at hlam ⊢
  exact lamTel_apps_wf hM hΓ (by simpa using hl) (hD.storeSide hM.ordered hls hn) hlam hw

theorem apps_defeq_of_closed (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {X Y T0 T : VExpr} {as : List VExpr} (hx : env.IsDefEq U [] X Y T0)
    (ht : env.HasType U Γ (as.foldl .app X) T) :
    env.IsDefEq U Γ (as.foldl .app X) (as.foldl .app Y) T := by
  have hw := VExpr.WF.apps_inv hM hΓ ⟨_, ht⟩
  obtain ⟨_, he⟩ := IsDefEqU.apps_congr hM hΓ rfl ⟨_, ht⟩ ⟨_, hx.weak0 hM.ordered⟩ fun p hp => by
    obtain ⟨a, b⟩ := p
    obtain rfl := mem_zip_self hp
    obtain ⟨_, haT⟩ := hw.2 a (List.of_mem_zip hp).1
    exact ⟨_, haT⟩
  obtain ⟨_, hTT⟩ := hM.uniq hΓ ht he
  exact .defeqDF hTT.symm he

end

/-! ## The obligations, one per function of the mutual block, at fuel `n` -/

def WhnfCoreOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.whnfCore cx n c e) st (RedQ env U e)

def ReduceRecOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c rec ls args st, StOK env U st → CxOK env cx st → (∀ a ∈ args, a < st.s.size) →
    Ok env U (M.reduceRec cx n c rec ls args) st (RecQ env U rec ls args)

def ToCtorWhenKOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c sh major st, StOK env U st → CxOK env cx st → major < st.s.size →
    Ok env U (M.toCtorWhenK cx n c sh major) st (RedQ env U major)

def ToCtorWhenStructureOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c sh ls args major st, StOK env U st → CxOK env cx st → major < st.s.size →
    Ok env U (M.toCtorWhenStructure cx n c sh ls args major) st
    (fun r st' => ∀ x, r = some x → RedQ env U major x st')

def WhnfOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.whnf cx n c e) st (RedQ env U e)

def ReduceNatOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.reduceNat cx n c e) st (fun r st' => ∀ x, r = some x → RedQ env U e x st')

def InferOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.infer cx n c e) st (InferQ env U e)

def SortOfOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.sortOf cx n c e) st (SortOfQ env U e)

def CheckOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.check cx n c e) st (CheckQ env U e)

def CheckSortOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.checkSort cx n c e) st (CheckSortQ env U e)

def IsPropOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c T st, StOK env U st → CxOK env cx st → T < st.s.size →
    Ok env U (M.isProp cx n c T) st (PropQ env U T)

def DefeqOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.defeq cx n c t s) st (EqQ env U t s)

def QuickOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.quick cx n c t s) st (EqOQ env U t s)

def DefeqCoreOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.defeqCore cx n c t s) st (EqQ env U t s)

def ProofIrrelOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.proofIrrel cx n c t s) st (EqOQ env U t s)

def DefeqArgsOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c ps st, StOK env U st → CxOK env cx st → (∀ p ∈ ps, p.1 < st.s.size ∧ p.2 < st.s.size) →
    Ok env U (M.defeqArgs cx n c ps) st (ArgsQ env U ps)

def DefeqAppOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.defeqApp cx n c t s) st (EqQ env U t s)

def ProjEqOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.projEq cx n c t s) st (EqQ env U t s)

def OffsetOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.offset cx n c t s) st (EqOQ env U t s)

def LazyDeltaOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.lazyDelta cx n c t s) st (LazyQ env U t s)

def EtaExpOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.etaExp cx n c t s) st (EqQ env U t s)

def EtaStructOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.etaStruct cx n c t s) st (EqQ env U t s)

/-- `EqQ` for pairs that share a type. -/
def EqTQ (env : VEnv) (U : Nat) (t s : Nat) (st : St) : Prop :=
  st.s.rng t = 0 → st.s.rng s = 0 →
    ∀ (Γ0 : List VExpr) l Γ', Γ0.length = max (st.s.lvl t) (st.s.lvl s) → st.s.Fits Γ0 t → st.s.Fits Γ0 s →
      Ctx.Lift' l Γ0 Γ' → OnCtx Γ' (env.IsType U) → ∀ T,
        env.HasType U Γ' ((st.s.tm t Γ0.length 0).lift' l) T → env.HasType U Γ' ((st.s.tm s Γ0.length 0).lift' l) T →
          env.IsDefEqU U Γ' ((st.s.tm t Γ0.length 0).lift' l) ((st.s.tm s Γ0.length 0).lift' l)

/-- `some (t', s')`: `t'`, `s'` are `t`, `s` applied to common fresh variables. -/
def SatQ (env : VEnv) (U : Nat) (t s : Nat) (o : Option (Nat × Nat)) (st : St) : Prop :=
  ∀ p, o = some p → p.1 < st.s.size ∧ p.2 < st.s.size ∧
    ∀ st', StOK env U st' → st.Ext st' → st'.s.rng t = 0 → st'.s.rng s = 0 →
      st'.s.rng p.1 = 0 ∧ st'.s.rng p.2 = 0 ∧ (EqQ env U p.1 p.2 true st' → EqTQ env U t s st')

def EtaSatOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s k st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.etaSat cx n c t s k) st (SatQ env U t s)

def UnitLikeOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → t < st.s.size → s < st.s.size →
    Ok env U (M.unitLike cx n c t s) st (EqQ env U t s)

def IsUnitLikeOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c T m st, StOK env U st → CxOK env cx st → T < st.s.size → MemoQ env U m st →
    Ok env U (M.isUnitLike cx n c T m) st
      (fun r st' => MemoQ env U r.2 st' ∧ (r.1 = true → SemQ env U (ULv env U) T st'))

def UlStructOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c I m st, StOK env U st → CxOK env cx st → I < st.s.size → MemoQ env U m st →
    Ok env U (M.ulStruct cx n c I m) st
      (fun r st' => MemoQ env U r.2 st' ∧ (r.1 = true → SemQ env U (ULv env U) I st'))

def UlFieldsOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c F k m st, StOK env U st → CxOK env cx st → F < st.s.size → MemoQ env U m st →
    Ok env U (M.ulFields cx n c F k m) st
      (fun r st' => MemoQ env U r.2 st' ∧ (r.1 = true → SemQ env U (fun Γ X => TelV env U Γ X k) F st'))

/-- `some T` means `T` is `e`'s checked type. -/
def CheckProjOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → e < st.s.size →
    Ok env U (M.checkProj cx n c e) st (fun o st' => ∀ T, o = some T → CheckQ env U e T st')

/-- The whole mutual block at fuel `n`: every function's run meets its postcondition. -/
structure ChecksOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop where
  whnfCore : WhnfCoreOK env U cx n
  reduceRec : ReduceRecOK env U cx n
  toCtorWhenK : ToCtorWhenKOK env U cx n
  toCtorWhenStructure : ToCtorWhenStructureOK env U cx n
  whnf : WhnfOK env U cx n
  reduceNat : ReduceNatOK env U cx n
  infer : InferOK env U cx n
  sortOf : SortOfOK env U cx n
  check : CheckOK env U cx n
  checkProj : CheckProjOK env U cx n
  checkSort : CheckSortOK env U cx n
  isProp : IsPropOK env U cx n
  defeq : DefeqOK env U cx n
  quick : QuickOK env U cx n
  defeqCore : DefeqCoreOK env U cx n
  proofIrrel : ProofIrrelOK env U cx n
  defeqArgs : DefeqArgsOK env U cx n
  defeqApp : DefeqAppOK env U cx n
  projEq : ProjEqOK env U cx n
  offset : OffsetOK env U cx n
  lazyDelta : LazyDeltaOK env U cx n
  etaExp : EtaExpOK env U cx n
  etaStruct : EtaStructOK env U cx n
  etaSat : EtaSatOK env U cx n
  unitLike : UnitLikeOK env U cx n
  isUnitLike : IsUnitLikeOK env U cx n
  ulStruct : UlStructOK env U cx n
  ulFields : UlFieldsOK env U cx n
  inj : ProjInj env cx

/-! ## One fuel step, move by move: each function at `n + 1` from the block at `n` -/

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}


/-! ## Head β on the store -/

/-- Head β-reduction of a spine, any number of steps. -/
inductive BetaStar : VExpr → VExpr → Prop
  | refl (e : VExpr) : BetaStar e e
  | step {A b a e : VExpr} {rest : List VExpr} : BetaStar (rest.foldl .app (b.inst a)) e →
      BetaStar ((a :: rest).foldl .app (.lam A b)) e

theorem IsDefEqU.beta (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {A b a : VExpr}
    (h : VExpr.WF env U Γ (.app (.lam A b) a)) : env.IsDefEqU U Γ (.app (.lam A b) a) (b.inst a) := by
  obtain ⟨A', B, hf, ha⟩ := h.app_inv hM.ordered hΓ
  obtain ⟨⟨u, hA⟩, B', hb⟩ := hf.lam_inv hM.ordered hΓ
  have hl : env.HasType U Γ (.lam A b) (.forallE A B') := .lamDF hA hb
  obtain ⟨v, hv⟩ := hM.uniq hΓ hl hf
  obtain ⟨⟨w, hAA⟩, -⟩ := hM.forallE_inv hΓ ⟨_, hv⟩
  exact ⟨_, .beta hb (.defeqDF hAA.symm ha)⟩

theorem IsDefEqU.trans (hM : MetaK env) {Γ : List VExpr} {a b c : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (h1 : env.IsDefEqU U Γ a b) (h2 : env.IsDefEqU U Γ b c) : env.IsDefEqU U Γ a c :=
  let ⟨_, h1⟩ := h1; let ⟨_, h2⟩ := h2; let ⟨_, hu⟩ := hM.uniq hΓ h1 h2; ⟨_, h1.trans (.defeqDF hu.symm h2)⟩

theorem IsDefEqU.betaStar (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {e e' : VExpr}, BetaStar e e' → VExpr.WF env U Γ e → env.IsDefEqU U Γ e e'
  | _, _, .refl _, h => let ⟨_, h⟩ := h; ⟨_, h⟩
  | _, _, .step (A := A) (b := b) (a := a) (rest := rest) hs, h => by
    have hw := VExpr.WF.apps_inv hM hΓ (as := rest) (f := .app (.lam A b) a) h
    have h1 := IsDefEqU.apps_congr hM hΓ (as := rest) (bs := rest) rfl h (IsDefEqU.beta hM hΓ hw.1)
      fun p hp => by
        obtain ⟨x, y⟩ := p
        obtain rfl := mem_zip_self hp
        obtain ⟨_, hx⟩ := hw.2 x (List.of_mem_zip hp).1
        exact ⟨_, hx⟩
    obtain ⟨_, h1'⟩ := h1
    exact IsDefEqU.trans hM hΓ ⟨_, h1'⟩ (IsDefEqU.betaStar hM hΓ hs ⟨_, h1'.hasType.2⟩)

theorem lift_lift'_cons (e : VExpr) (l : Lift) : e.lift.lift' (.cons l) = (e.lift' l).lift := by
  rw [VExpr.lift_eq_lift', VExpr.lift_eq_lift', ← VExpr.lift'_comp, ← VExpr.lift'_comp]
  simp only [Lift.comp, Lift.refl_comp]

theorem lift'_foldl_const (l : Lift) (as : List VExpr) (c : Name) (ls : List VLevel) :
    (as.foldl VExpr.app (VExpr.const c ls)).lift' l = (as.map (·.lift' l)).foldl VExpr.app (VExpr.const c ls) :=
  lift'_foldl_app l as _

theorem BetaStar.lift' (l : Lift) : ∀ {e e' : VExpr}, BetaStar e e' → BetaStar (e.lift' l) (e'.lift' l)
  | _, _, .refl _ => .refl _
  | _, _, .step (A := A) (b := b) (a := a) (rest := rest) h => by
    have ih := BetaStar.lift' l h
    rw [lift'_foldl_app, VExpr.lift'_inst_hi] at ih
    rw [lift'_foldl_app, List.map_cons]
    exact .step ih

theorem ok_inst {st : St} {i a k : Nat} (hS : StOK env U st) (hi : i < st.s.size) (ha : a < st.s.size) :
    Ok env U (M.inst i a k) st (fun j st' => IR a st'.s i k j) := by
  unfold M.inst
  exact ok_storeOp (P := fun j t => IR a t i k j) hS fun _ _ h => Store.inst_spec hS.store hi ha h

theorem ok_instMany {st : St} {i : Nat} {rs : Array Nat} (hS : StOK env U st) (hi : i < st.s.size)
    (hr : ∀ r ∈ rs, r < st.s.size) : Ok env U (M.instMany i rs) st (fun j st' => IMR rs st'.s i 0 j) := by
  unfold M.instMany
  exact ok_storeOp (P := fun j t => IMR rs t i 0 j) hS fun _ _ h => Store.instMany_spec hS.store hi hr h

theorem ok_lamPeel : ∀ (m : Nat) {st : St} {h : Nat}, StOK env U st → h < st.s.size →
    Ok env U (M.lamPeel m h) st (fun r st' => r.1 ≤ m ∧ r.2 < st'.s.size ∧
      (∀ L k, ∃ Ds : List VExpr, Ds.length = r.1 ∧ st'.s.tm h L k = lamTel Ds (st'.s.tm r.2 L (k + r.1))) ∧
      (r.1 < m → ∀ L k A b, st'.s.tm r.2 L k ≠ .lam A b) ∧ st'.s.Reach h r.2 ∧ st'.s.rng r.2 ≤ st'.s.rng h + r.1) 
  | 0, _, _, hS, hh => by
    rw [M.lamPeel.eq_1]
    exact ok_pure _ hS ⟨Nat.le_refl _, hh, fun _ _ => ⟨[], rfl, rfl⟩, fun h => absurd h (Nat.not_lt_zero _),
      .refl _, Nat.le_refl _⟩
  | m + 1, st, h, hS, hh => by
    rw [M.lamPeel.eq_2]
    refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hx => ?_
    have hh1 : h < st₁.s.size := hE₁.lt hh
    split
    · rename_i A b
      have hb1 : b < st₁.s.size := by
        have := (hS₁.store.node h _ hx).1; simp only [Node.Below] at this; omega
      refine ok_bind _ (ok_lamPeel m hS₁ hb1) fun r st₂ hS₂ hE₂ hr => ?_
      obtain ⟨c, body⟩ := r
      obtain ⟨hc, hrb, hD, hnl, hre, hrg⟩ := hr
      dsimp only at hc hrb hD hnl hre hrg ⊢
      have hx2 : st₂.s.nodes[h]? = some (.lam A b) := by rw [hE₂.store.nodes _ hh1]; exact hx
      refine ok_pure _ hS₂ ⟨Nat.succ_le_succ hc, hrb, fun L k => ?_, fun hlt => hnl (Nat.lt_of_succ_lt_succ hlt),
        .lamB hx2 hre, ?_⟩
      · obtain ⟨Ds, hl, ht⟩ := hD L (k + 1)
        refine ⟨st₂.s.tm A L k :: Ds, by simp [hl], ?_⟩
        rw [Store.tm_node hS₂.store hx2 L k]
        show VExpr.lam (st₂.s.tm A L k) (st₂.s.tm b L (k + 1)) = _
        rw [ht, show k + 1 + c = k + (c + 1) by omega]; rfl
      · have h0 := hS₂.store.r_eq h _ hx2; simp only [Node.range] at h0
        simp only [Store.rng] at h0 hrg ⊢; omega
    · rename_i hnl
      refine ok_pure _ hS₁ ⟨Nat.zero_le _, hh1, fun _ _ => ⟨[], rfl, rfl⟩, fun _ L k A b hb => ?_, .refl _,
        Nat.le_refl _⟩
      rw [Store.tm_node hS₁.store hx] at hb
      cases x <;> simp only [Node.denote] at hb <;>
        first | exact (hnl _ _ rfl).elim | exact (natB_ne_lam _ hb).elim | cases hb

theorem lamTel_inst (a : VExpr) : ∀ (Ds : List VExpr) (b : VExpr) (k : Nat), ∃ Ds' : List VExpr,
    Ds'.length = Ds.length ∧ (lamTel Ds b).inst a k = lamTel Ds' (b.inst a (k + Ds.length))
  | [], _, _ => ⟨[], rfl, rfl⟩
  | D :: Ds, b, k => by
    obtain ⟨Ds', hl, he⟩ := lamTel_inst a Ds b (k + 1)
    refine ⟨D.inst a k :: Ds', by simp [hl], ?_⟩
    show VExpr.lam (D.inst a k) ((lamTel Ds b).inst a (k + 1)) = _
    rw [he, show k + 1 + Ds.length = k + (D :: Ds).length by simp; omega]; rfl

theorem betaStar_lamTel : ∀ (as : List VExpr) {Ds : List VExpr} {b : VExpr} {rest : List VExpr} {e : VExpr},
    Ds.length = as.length → BetaStar (rest.foldl .app (instSeq b as 0)) e →
    BetaStar ((as ++ rest).foldl .app (lamTel Ds b)) e
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, _, hl, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, hl, _ => absurd hl (by simp)
  | a :: as, D :: Ds, b, rest, e, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    refine .step (A := D) ?_
    obtain ⟨Ds', hl', heq⟩ := lamTel_inst a Ds b 0
    show BetaStar ((as ++ rest).foldl .app ((lamTel Ds b).inst a 0)) e
    rw [heq]
    exact betaStar_lamTel as (hl'.trans hl) (by rw [hl]; exact h)

theorem ManyArgs_take (s : Store) (args : List Nat) (m L : Nat) :
    ManyArgs s (args.take m).reverse.toArray L = (args.take m).map fun a => s.tm a L 0 := by
  simp [ManyArgs, List.map_reverse]

theorem ok_betaGo : ∀ (n : Nat) {st : St} {i : Nat}, StOK env U st → i < st.s.size →
    Ok env U (M.betaGo n i) st (fun j st' => j < st'.s.size ∧ (∀ L, BetaStar (st.s.tm i L 0) (st'.s.tm j L 0)) ∧
      (st.s.rng i = 0 → st'.s.rng j = 0) ∧ st'.s.FvFrom j [i]) 
  | 0, _, _, _, _ => by rw [M.betaGo.eq_1]; exact ok_throw _ _ _
  | n + 1, st, i, hS, hi => by
    rw [M.betaGo.eq_2]
    refine ok_bind _ (ok_spine hS hi) fun r st₁ hS₁ hE₁ hr => ?_
    obtain ⟨h, args⟩ := r
    obtain ⟨hh, hargs, htm, hpt⟩ := hr
    dsimp only at hh hargs htm hpt
    refine ok_bind _ (ok_lamPeel _ hS₁ hh) fun p st₂ hS₂ hE₂ hp => ?_
    obtain ⟨m, b⟩ := p
    obtain ⟨hm, hb, hhD, -, hre, hrb⟩ := hp
    dsimp only at hm hb hhD hre hrb ⊢
    have E2 := hE₁.trans hE₂
    have hi1 : i < st₁.s.size := hE₁.lt hi
    have hi2 : i < st₂.s.size := hE₂.lt hi1
    have hx1 : ∀ x ∈ h :: args, x < st₁.s.size := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hh
      · exact hargs x hx
    have P2 := Parts.le hS₁.store hE₂.store hi1 hx1 hpt
    split
    · exact ok_pure _ hS₂ ⟨hi2, fun L => by rw [E2.store.tm i hi]; exact .refl _,
        fun h0 => by rw [E2.store.rng i hi]; exact h0, Store.FvFrom.self (List.mem_singleton_self _)⟩
    · have hargs2 : ∀ a ∈ args, a < st₂.s.size := fun a ha => hE₂.lt (hargs a ha)
      have hrs : ∀ r ∈ (args.take m).reverse.toArray, r < st₂.s.size := by
        intro r hr
        simp only [List.mem_toArray, List.mem_reverse] at hr
        exact hargs2 r (List.mem_of_mem_take hr)
      have hsz : (args.take m).reverse.toArray.size = m := by simp [Nat.min_eq_left hm]
      refine ok_bind _ (ok_instMany hS₂ hb hrs) fun j st₃ hS₃ hE₃ hj => ?_
      have hdrop : ∀ y ∈ args.drop m, y < st₂.s.size := fun y hy => hargs2 y (List.mem_of_mem_drop hy)
      refine ok_bind _ (ok_apps hS₃ hj.1 fun y hy => hE₃.lt (hdrop y hy)) fun k st₄ hS₄ hE₄ hk => ?_
      refine ok_weaken (ok_betaGo n hS₄ hk.1) fun j' st₅ hS₅ hE₅ hq => ⟨hq.1, fun L => ?_, fun h0 => ?_, ?_⟩
      · have e2 : ∀ l : List Nat, (∀ y ∈ l, y < st₂.s.size) →
            l.map (fun a => st₃.s.tm a L 0) = l.map fun a => st₂.s.tm a L 0 :=
          fun l hl => List.map_congr_left fun y hy => by rw [hE₃.store.tm y (hl y hy)]
        have hk' : st₄.s.tm k L 0 =
            ((args.drop m).map fun a => st₂.s.tm a L 0).foldl .app
              (instSeq (st₂.s.tm b L m) ((args.take m).map fun a => st₂.s.tm a L 0) 0) := by
          rw [hk.2.1 L 0, Store.tmApps_eq', hj.2.1 L, hsz, Nat.zero_add, ManyArgs_take, hE₃.store.tm b hb,
            e2 _ hdrop, e2 _ fun y hy => hargs2 y (List.mem_of_mem_take hy)]
        obtain ⟨Ds, hDs, hD⟩ := hhD L 0
        rw [Nat.zero_add] at hD
        have hi1' : st.s.tm i L 0 = ((args.take m).map (fun a => st₂.s.tm a L 0) ++
            (args.drop m).map fun a => st₂.s.tm a L 0).foldl .app (lamTel Ds (st₂.s.tm b L m)) := by
          rw [← List.map_append, List.take_append_drop, ← hE₁.store.tm i hi, ← htm L 0,
            ← Store.tmApps_le hE₂.store hargs, ← hE₂.store.tm h hh, hD, Store.tmApps_eq']
        have hq' := hq.2.1 L
        rw [hk'] at hq'
        rw [hi1']
        exact betaStar_lamTel _ (by rw [List.length_map, List.length_take, hDs]; omega) hq'
      · apply hq.2.2.1
        have hri : st₂.s.rng i = 0 := by rw [E2.store.rng i hi]; exact h0
        have hrh := (P2 h (List.mem_cons_self ..)).1
        have hrj : st₃.s.rng j = 0 := by
          have := hj.2.2.1; rw [hE₃.store.rng b hb, hsz] at this; omega
        have := hk.2.2.1 0 (by omega) fun a ha => by
          rw [hE₃.store.rng a (hdrop a ha)]
          have := (P2 a (List.mem_cons_of_mem _ (List.mem_of_mem_drop ha))).1; omega
        omega
      · have E25 : st₂.Ext st₅ := hE₃.trans (hE₄.trans hE₅)
        have E35 : st₃.Ext st₅ := hE₄.trans hE₅
        have Fa : ∀ a ∈ args, st₅.s.FvFrom a [i] := fun a ha =>
          Store.FvFrom.le hS₂.store E25.store (hargs2 a ha) (by simp [hi2]) (P2 a (List.mem_cons_of_mem _ ha)).2
        have Fb : st₅.s.FvFrom b [i] := Store.FvFrom.le hS₂.store E25.store hb (by simp [hi2])
          (Store.FvFrom.trans (Store.FvFrom.of_reach hre) fun y hy =>
            (List.mem_singleton.1 hy) ▸ (P2 h (List.mem_cons_self ..)).2)
        have hsrc3 : ∀ y ∈ b :: (args.take m).reverse.toArray.toList, y < st₃.s.size := fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hE₃.lt hb
          · exact hE₃.lt (hrs y (Array.mem_toList_iff.1 hy))
        have Fj : st₅.s.FvFrom j [i] :=
          Store.FvFrom.trans (Store.FvFrom.le hS₃.store E35.store hj.1 hsrc3 hj.2.2.2.2) fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Fb
          · rw [Array.mem_toList_iff, List.mem_toArray, List.mem_reverse] at hy
            exact Fa y (List.mem_of_mem_take hy)
        have hsrc4 : ∀ y ∈ j :: args.drop m, y < st₄.s.size := fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hE₄.lt hj.1
          · exact hE₄.lt (hE₃.lt (hdrop y hy))
        have Fk : st₅.s.FvFrom k [i] :=
          Store.FvFrom.trans (Store.FvFrom.le hS₄.store hE₅.store hk.1 hsrc4 hk.2.2.2) fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Fj
          · exact Fa y (List.mem_of_mem_drop hy)
        apply Store.FvFrom.trans hq.2.2.2
        intro y hy
        rw [List.mem_singleton.1 hy]; exact Fk

theorem ok_betaHead {st : St} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.betaHead i) st (fun j st' => j < st'.s.size ∧ (∀ L, BetaStar (st.s.tm i L 0) (st'.s.tm j L 0)) ∧
      (st.s.rng i = 0 → st'.s.rng j = 0) ∧ st'.s.FvFrom j [i]) := by
  exact ok_betaGo _ hS hi

theorem ok_betaExact {st : St} {f : Nat} {as : List Nat} (hS : StOK env U st) (hf : f < st.s.size)
    (has : ∀ a ∈ as, a < st.s.size) :
    Ok env U (M.betaExact f as) st (fun r st' => ∀ j, r = some j → j < st'.s.size ∧
      (∀ L, ∃ (Ds : List VExpr) (b : VExpr), Ds.length = as.length ∧ st.s.tm f L 0 = lamTel Ds b ∧
        (∀ A c, b ≠ .lam A c) ∧ st'.s.tm j L 0 = instSeq b (as.map fun a => st.s.tm a L 0) 0) ∧
      ((∀ a ∈ f :: as, st.s.rng a = 0) → st'.s.rng j = 0) ∧ st'.s.FvFrom j (f :: as)) := by
  unfold M.betaExact
  refine ok_bind _ (ok_lamPeel _ hS hf) fun p st₁ hS₁ hE₁ hp => ?_
  obtain ⟨k, b⟩ := p
  obtain ⟨hk, hb, hfD, hnl, hre, hrb⟩ := hp
  dsimp only at hk hb hfD hnl hre hrb ⊢
  split
  · exact ok_pure _ hS₁ fun j hj => absurd hj (by simp)
  · rename_i hne
    have hke : k = as.length := by simpa using hne
    subst hke
    have has1 : ∀ r ∈ as.reverse.toArray, r < st₁.s.size := fun r hr => by
      simp only [List.mem_toArray, List.mem_reverse] at hr; exact hE₁.lt (has r hr)
    have hsz : as.reverse.toArray.size = as.length := by simp
    refine ok_bind _ (ok_instMany hS₁ hb has1) fun j st₂ hS₂ hE₂ hj => ?_
    refine ok_pure _ hS₂ fun j' hj' => ?_
    obtain rfl : j = j' := by simpa using hj'
    have hm := ManyArgs_take st₂.s as as.length
    rw [List.take_length] at hm
    refine ⟨hj.1, fun L => ?_, fun h0 => ?_, ?_⟩
    · obtain ⟨Ds, hDs, hD⟩ := hfD L 0
      rw [Nat.zero_add] at hD
      refine ⟨Ds, st₁.s.tm b L as.length, hDs, by rw [← hE₁.store.tm f hf]; exact hD,
        fun A c => hnl (by omega) L as.length A c, ?_⟩
      rw [hj.2.1 L, hsz, Nat.zero_add, hm, hE₂.store.tm b hb]
      congr 1
      exact List.map_congr_left fun y hy => by rw [(hE₁.trans hE₂).store.tm y (has y hy)]
    · have hf0 := h0 f (List.mem_cons_self ..)
      have := hj.2.2.1
      rw [hE₂.store.rng b hb, hsz] at this
      rw [hE₁.store.rng f hf] at hrb
      omega
    · have hsrc : ∀ y ∈ b :: as.reverse.toArray.toList, y < st₁.s.size := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact has1 y (Array.mem_toList_iff.1 hy)
      apply Store.FvFrom.trans hj.2.2.2.2
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Store.FvFrom.le hS₁.store hE₂.store hb
          (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hE₁.lt hf) fun hz => hE₁.lt (has z hz))
          (Store.FvFrom.trans (Store.FvFrom.of_reach hre) fun z hz =>
            Store.FvFrom.self ((List.mem_singleton.1 hz) ▸ List.mem_cons_self ..))
      · rw [Array.mem_toList_iff, List.mem_toArray, List.mem_reverse] at hy
        exact Store.FvFrom.self (List.mem_cons_of_mem _ hy)

theorem tm_node {st st' : St} (hS : StOK env U st) (h : st.Ext st') {i : Nat} {x : Node}
    (hx : st.s.nodes[i]? = some x) : x.Below i ∧ i < st.s.size ∧ st'.s.tm i = x.denote st.s.v := by
  have hi : i < st.s.size := CArr.lt_size_of_getElem? hx
  obtain ⟨hb, ht⟩ := hS.store.node i x hx
  exact ⟨hb, hi, (h.store.tm i hi).trans ht⟩



theorem RedQ.refl {st : St} {e : Nat} (he : e < st.s.size) : RedQ env U e e st := by
  exact ⟨he, fun h0 => ⟨h0, Store.FvFrom.self (List.mem_singleton_self _), fun _ _ _ _ _ _ _ hw =>
    let ⟨_, h⟩ := hw; ⟨_, h⟩⟩⟩

theorem RedQ.trans (hM : MetaK env) {st : St} (hst : st.s.Inv) {e m r : Nat} (h1 : RedQ env U e m st)
    (h2 : RedQ env U m r st) : RedQ env U e r st := by
  refine ⟨h2.1, fun he0 => ?_⟩
  obtain ⟨hm0, hfm, P1⟩ := h1.2 he0
  obtain ⟨hr0, hfr, -⟩ := h2.2 hm0
  refine ⟨hr0, hfr.trans fun y hy => (List.mem_singleton.1 hy) ▸ hfm, fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
  have h := P1 Γ0 l Γ' hlen hf hl hΓ hw
  have hlm : st.s.lvl m ≤ Γ0.length := by have := Store.lvl_le_of_from hst hfm; omega
  have hfm' : st.s.Fits Γ0 m := Store.Fits.of_from (fits_single hf) hlm hfm
  exact IsDefEqU.trans hM hΓ h (RedQ.hit hst h2 hm0 hfm' hl hΓ (let ⟨_, h'⟩ := h; ⟨_, h'.hasType.2⟩))

/-! ### Lowering -/

theorem onCtx_append_right {P : List VExpr → VExpr → Prop} :
    ∀ {Ξ Γ : List VExpr}, OnCtx (Ξ ++ Γ) P → OnCtx Γ P
  | [], _, h => h
  | _ :: _, _, h => onCtx_append_right h.1









theorem ok_instManyAt {st : St} {i k : Nat} {rs : Array Nat} (hS : StOK env U st) (hi : i < st.s.size)
    (hr : ∀ r ∈ rs, r < st.s.size) : Ok env U (M.instManyAt i rs k) st (fun j st' => IMR rs st'.s i k j) := by
  unfold M.instManyAt
  exact ok_storeOp (P := fun j t => IMR rs t i k j) hS fun _ _ h => Store.instManyAt_spec hS.store hi hr h

theorem ok_openAt {st : St} {b A d : Nat} (hS : StOK env U st) (hb : b < st.s.size) (hA : A < st.s.size) :
    Ok env U (M.openAt b A d) st (fun x st' => ∃ v, st'.s.nodes[v]? = some (.fvar d A) ∧ IR v st'.s b 0 x) := by
  unfold M.openAt
  refine ok_bind (fun v st₁ => v < st₁.s.size ∧ st₁.s.nodes[v]? = some (.fvar d A)) ?_
    fun v st₁ hS₁ hE₁ hv => ?_
  · obtain ⟨h1, h2, h3, -⟩ := Store.intern_spec hS.store (x := .fvar d A) hA
    exact ok_onStore hS (p := ((st.s.intern (.fvar d A)).2, (st.s.intern (.fvar d A)).1))
      (by cases st.s.intern (.fvar d A); rfl) h1 h2 fun st' hs => by rw [hs]; exact ⟨h3, Store.intern_node _⟩
  · refine ok_weaken (ok_inst hS₁ (hE₁.lt hb) hv.1) fun x st₂ _ hE₂ hx => ⟨v, ?_, hx⟩
    rw [hE₂.store.nodes _ hv.1]; exact hv.2

theorem ok_absAt {st : St} {T d : Nat} (hS : StOK env U st) (hT : T < st.s.size) :
    Ok env U (M.absAt T d) st (fun j st' => AbsR d st'.s T 0 j) := by
  unfold M.absAt
  refine ok_storeOp (P := fun j t => AbsR d t T 0 j) hS fun j t h => ?_
  unfold Store.abs Store.runOp EStateM.run at h
  cases hr : absGo d T 0 (st.s, {}, {}) with
  | ok j' st' =>
    obtain ⟨s', m', l'⟩ := st'
    rw [hr] at h; cases h
    obtain ⟨h1, h2, -, -, h5⟩ :=
      absGo_spec d T 0 (st.s, {}, {}) hS.store (fun _ _ _ _ _ he => by simp at he) hT _ _ hr
    exact ⟨h1, h2, h5⟩
  | error e st' => rw [hr] at h; cases h





theorem ok_insert_wc {st : St} {e r : Nat} (hS : StOK env U st) (he : e < st.s.size) (hq : RedQ env U e r st) :
    Ok env U (modify fun st : St => let m := st.wc; let st := { st with wc := {} }; { st with wc := m.insert e r })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, fun hm => ?_, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    obtain rfl := beq_iff_eq.1 heq
    cases hm; exact ⟨he, hq⟩
  · exact hS.wc hm

theorem hasType_sort_of_red (hM : MetaK env) {Γ : List VExpr} {e T : VExpr} {u : VLevel} (hΓ : OnCtx Γ (env.IsType U))
    (he : env.HasType U Γ e T) (hr : VExpr.WF env U Γ T → env.IsDefEqU U Γ T (.sort u)) :
    env.HasType U Γ e (.sort u) := by
  have hT := VEnv.IsDefEq.isType hM.ordered hΓ he
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ hT (hr (let ⟨_, h⟩ := hT; ⟨_, h⟩))
  exact .defeqDF hv he

theorem hasType_of_red (hM : MetaK env) {Γ : List VExpr} {e T T' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (he : env.HasType U Γ e T) (hr : VExpr.WF env U Γ T → env.IsDefEqU U Γ T T') : env.HasType U Γ e T' := by
  have hT := VEnv.IsDefEq.isType hM.ordered hΓ he
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ hT (hr (let ⟨_, h⟩ := hT; ⟨_, h⟩))
  exact .defeqDF hv he

theorem IsDefEqU.trans_defEq (hM : MetaK env) {Γ : List VExpr} {a b c X : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (h1 : env.IsDefEqU U Γ a b) (h2 : env.IsDefEq U Γ b c X) : env.IsDefEqU U Γ a c := by
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, hu⟩ := hM.uniq hΓ h1 h2
  exact ⟨_, .trans (.defeqDF hu h1) h2⟩

theorem ok_insert_inf {st : St} {e t : Nat} (hS : StOK env U st) (he : e < st.s.size) (hq : InferQ env U e t st) :
    Ok env U (modify fun st : St => let m := st.inf; let st := { st with inf := {} }; { st with inf := m.insert e t })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, hS.wh, fun hm => ?_, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    obtain rfl := beq_iff_eq.1 heq
    cases hm; exact ⟨he, hq⟩
  · exact hS.inf hm

theorem ok_instL {st : St} {ls : List VLevel} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.instL ls i) st (fun j st' => j < st'.s.size ∧
      (ls.isEmpty ∧ j = i ∨ ¬ls.isEmpty ∧ LLR ls st'.s i j)) := by
  unfold M.instL
  refine ok_storeOp (P := fun j t => j < t.size ∧ (ls.isEmpty ∧ j = i ∨ ¬ls.isEmpty ∧ LLR ls t i j)) hS
    fun j t h => ?_
  by_cases he : ls.isEmpty = true
  · have e : st.s.instL ls i = (some i, st.s) := by unfold Store.instL; rw [if_pos he]
    rw [e] at h; cases h; exact ⟨hS.store, .refl _, hi, .inl ⟨he, rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := Store.instL_spec hS.store hi h
    rcases h3 with ⟨he', -, -⟩ | h3
    · exact absurd he' he
    · exact ⟨h1, h2, h3.1, .inr ⟨he, h3⟩⟩

theorem ok_insert_il {st : St} {i j : Nat} {ls : List VLevel} (hS : StOK env U st) (hi : i < st.s.size)
    (hj : j < st.s.size) (ht : ls.isEmpty ∧ j = i ∨ ¬ls.isEmpty ∧ LLR ls st.s i j) :
    Ok env U (modify fun st : St => let m := st.il; let st := { st with il := {} }; { st with il := m.insert (i, ls) j })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, fun hm => ?_, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hi, hj, ht⟩
  · exact hS.il hm

theorem ok_instLC {st : St} {ls : List VLevel} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.instLC ls i) st (fun j st' => j < st'.s.size ∧
      (ls.isEmpty ∧ j = i ∨ ¬ls.isEmpty ∧ LLR ls st'.s i j)) := by
  unfold M.instLC
  refine ok_bind _ (ok_get hS) fun a st₁ hS₁ hE₁ ha => ?_
  subst ha
  split
  · rename_i j hj
    obtain ⟨-, hj', ht⟩ := hS₁.il hj
    exact ok_pure _ hS₁ ⟨hj', ht⟩
  · refine ok_bind _ (ok_instL hS₁ (hE₁.lt hi)) fun j st₂ hS₂ hE₂ hj => ?_
    have hi₂ := hE₂.lt (hE₁.lt hi)
    refine ok_bind _ (ok_insert_il hS₂ hi₂ hj.1 hj.2) fun _ st₃ hS₃ hE₃ _ => ?_
    refine ok_pure _ hS₃ ⟨hE₃.lt hj.1, ?_⟩
    rcases hj.2 with hq | ⟨he, hq⟩
    · exact .inl hq
    · exact .inr ⟨he, hq.mono hE₃.store hi₂⟩

theorem forall₂_equiv_refl : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons rfl (forall₂_equiv_refl ls)

theorem hasType_const_storeSide (hM : MetaK env) {Γ : List VExpr} {nm : Name} {ls : List VLevel} {ci : VConstant}
    (hci : env.constants nm = some ci) (hls : ∀ l ∈ ls, l.WF U) (hn : ls.length = ci.uvars) :
    env.HasType U Γ (.const nm ls) (storeSide ls ci.type) := by
  have hc : env.HasType U Γ (.const nm ls) (ci.type.instL ls) := .constDF hci hls hls hn (forall₂_equiv_refl ls)
  obtain ⟨u, hT⟩ := hM.ordered.constWF hci
  have h0 : OnCtx ([] : List VExpr) (env.IsType ci.uvars) := trivial
  have hN := VEnv.IsDefEq.eqUpToLevels hM.ordered h0 hT (eqUpToLevels_normLvE (hT.levelWF (W := trivial)).1)
  unfold storeSide
  split
  · rename_i he
    have h00 : ci.uvars = 0 := by rw [← hn]; simpa using he
    rw [h00] at hN hT
    have hl0 := (hT.levelWF (W := trivial)).1
    have hls0 : ls = [] := by simpa using he
    subst hls0
    have e0 : ∀ {e : VExpr}, e.LevelWF 0 → e.instL [] = e := fun h => h.instL_id
    rw [e0 hl0] at hc
    exact .defeqDF ((IsDefEq.atU_of_zero hN).weak0 hM.ordered) hc
  · have hU : OnCtx ([] : List VExpr) (env.IsType U) := trivial
    have hI := hN.instL hls
    have hI2 := VEnv.IsDefEq.eqUpToLevels hM.ordered hU hI (eqUpToLevels_normLvE (hI.levelWF (W := trivial)).2.1)
    exact .defeqDF (hI2.weak0 hM.ordered) hc

theorem hasType_app_of_pi (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {f a A B : VExpr}
    (hf : env.HasType U Γ f (.forallE A B)) (hw : VExpr.WF env U Γ (.app f a)) :
    env.HasType U Γ (.app f a) (B.inst a) := by
  obtain ⟨A0, B0, hf0, ha0⟩ := hw.app_inv hM.ordered hΓ
  obtain ⟨_, hu⟩ := hM.uniq hΓ hf0 hf
  obtain ⟨⟨_, hAA⟩, -⟩ := hM.forallE_inv hΓ ⟨_, hu⟩
  exact .appDF hf (.defeqDF hAA ha0)

theorem drop_cons_take {α : Type} {l : List α} {k : Nat} {a : α} {rest : List α} (h : l.drop k = a :: rest) :
    rest = l.drop (k + 1) ∧ l.take (k + 1) = l.take k ++ [a] := by
  have hk : k < l.length := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [List.drop_eq_nil_of_le hc] at h; cases h
  rw [List.drop_eq_getElem_cons hk] at h
  injection h with h1 h2
  exact ⟨h2.symm, by rw [List.take_add_one, List.getElem?_eq_getElem hk, h1]; rfl⟩

theorem ok_throw_bind {α β : Type} (e : String) (f : α → M β) (st : St) (Q : β → St → Prop) :
    Ok env U (throw e >>= f) st Q := by
  intro a st' h; cases h

theorem ok_forIn {α β : Type} {f : α → β → M (ForInStep β)} (P : List α → β → St → Prop)
    (hstep : ∀ a as b st, StOK env U st → P (a :: as) b st →
       Ok env U (f a b) st (fun r st' => ∃ b', r = .yield b' ∧ P as b' st')) :
    ∀ (as : List α) (b : β) (st : St), StOK env U st → P as b st →
    Ok env U (forIn as b f) st (fun b' st' => P [] b' st')
  | [], b, st, hS, hP => by rw [List.forIn_nil]; exact ok_pure _ hS hP
  | a :: as, b, st, hS, hP => by
    rw [List.forIn_cons]
    refine ok_bind _ (hstep a as b st hS hP) fun r st₁ hS₁ _ hr => ?_
    obtain ⟨b', rfl, hP'⟩ := hr
    exact ok_forIn P hstep as b' st₁ hS₁ hP'

/-! ### δ and `whnf` -/

open Soulgem.SpecK.NatOps (lnorm)

theorem isOwnLevels_eq : ∀ (lps : List VLevel) (k : Nat), M.isOwnLevels lps k = true →
    lps = (List.range' k lps.length).map .param
  | [], _, _ => rfl
  | .param i :: ls, k, h => by
    simp only [M.isOwnLevels, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.length_cons, List.range'_succ, List.map_cons]
    rw [← isOwnLevels_eq ls (i + 1) h]
  | .zero :: _, _, h | .succ _ :: _, _, h | .max .. :: _, _, h | .imax .. :: _, _, h => by
    simp [M.isOwnLevels] at h

theorem isOwnLevels_params {lps : List VLevel} (h : M.isOwnLevels lps 0 = true) :
    lps = VLevel.params lps.length := by
  rw [VLevel.params, List.range_eq_range']; exact isOwnLevels_eq lps 0 h

theorem lnorm_param (i : Nat) : lnorm (.param i) = .param i := rfl

theorem storeSide_own {df : VDefEq} {nm : Name} {ls : List VLevel} (hn : ls.length = df.uvars)
    (hl : normLvE df.lhs = .const nm (VLevel.params df.uvars)) :
    storeSide ls df.lhs = .const nm (ls.map lnorm) := by
  unfold storeSide
  split
  · rename_i he
    have : ls = [] := by simpa using he
    subst this
    rw [hl]; simp at hn; rw [← hn]; rfl
  · rw [hl]
    show normLvE (.const nm ((VLevel.params df.uvars).map (VLevel.inst ls))) = _
    rw [VLevel.inst_map_id hn]; rfl

theorem delta_apps (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {df : VDefEq} {nm : Name}
    {ls : List VLevel} {args : List VExpr} (hd : env.defeqs df) (hn : ls.length = df.uvars)
    (hl : normLvE df.lhs = .const nm (VLevel.params df.uvars))
    (hw : VExpr.WF env U Γ (args.foldl .app (.const nm ls))) :
    env.IsDefEqU U Γ (args.foldl .app (.const nm ls)) (args.foldl .app (storeSide ls df.rhs)) := by
  have hwa := VExpr.WF.apps_inv hM hΓ hw
  obtain ⟨ci, hci, hls, hlen⟩ := hwa.1.const_inv hM.ordered hΓ
  have hls' : ∀ l ∈ ls.map lnorm, l.WF U := by
    intro l hl'; obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl'; exact lnorm_wf (hls l0 h0)
  have hc : env.IsDefEqU U Γ (.const nm ls) (.const nm (ls.map lnorm)) :=
    ⟨_, .constDF hci hls hls' hlen (forall₂_lnorm ls)⟩
  have hAB := IsDefEqU.apps_congr hM hΓ (as := args) (bs := args) rfl hw hc fun p hp => by
    obtain ⟨a, b⟩ := p
    obtain rfl := mem_zip_self hp
    obtain ⟨_, ha⟩ := hwa.2 a (List.of_mem_zip hp).1
    exact ⟨_, ha⟩
  obtain ⟨_, hx⟩ := storeSide_defeq hM.ordered hd hls hn
  rw [storeSide_own hn hl] at hx
  obtain ⟨_, hAB'⟩ := hAB
  exact IsDefEqU.trans hM hΓ ⟨_, hAB'⟩ ⟨_, apps_defeq_of_closed hM hΓ hx hAB'.hasType.2⟩

theorem ok_forIn_inv {α β : Type} {f : α → β → M (ForInStep β)} (P : β → St → Prop)
    (hstep : ∀ a b st, StOK env U st → P b st → Ok env U (f a b) st (fun r st' => P r.value st')) :
    ∀ (as : List α) (b : β) (st : St), StOK env U st → P b st → Ok env U (forIn as b f) st P
  | [], b, st, hS, hP => by rw [List.forIn_nil]; exact ok_pure _ hS hP
  | a :: as, b, st, hS, hP => by
    rw [List.forIn_cons]
    refine ok_bind _ (hstep a b st hS hP) fun r st₁ hS₁ _ hr => ?_
    cases r with
    | done b' => exact ok_pure _ hS₁ hr
    | yield b' => exact ok_forIn_inv P hstep as b' st₁ hS₁ hr

theorem ok_insert_wh {st : St} {e r : Nat} (hS : StOK env U st) (he : e < st.s.size) (hq : RedQ env U e r st) :
    Ok env U (modify fun st : St => let m := st.wh; let st := { st with wh := {} }; { st with wh := m.insert e r })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, fun hm => ?_, hS.inf, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    obtain rfl := beq_iff_eq.1 heq
    cases hm; exact ⟨he, hq⟩
  · exact hS.wh hm

theorem LevelsWF.of_levelWF : ∀ {e : VExpr}, e.LevelWF U → LevelsWF U e
  | .bvar _, _ => trivial
  | .sort _, h => h
  | .const _ _, h => h
  | .app _ _, h => ⟨LevelsWF.of_levelWF h.1, LevelsWF.of_levelWF h.2⟩
  | .lam _ _, h => ⟨LevelsWF.of_levelWF h.1, LevelsWF.of_levelWF h.2⟩
  | .forallE _ _, h => ⟨LevelsWF.of_levelWF h.1, LevelsWF.of_levelWF h.2⟩

theorem levelsWF_of_wf {Γ : List VExpr} {e : VExpr} (hΓ : OnCtx Γ (env.IsType U)) (hw : VExpr.WF env U Γ e) :
    LevelsWF U e :=
  let ⟨_, h⟩ := hw; LevelsWF.of_levelWF (h.levelWF (onCtx_levelWF hΓ)).1

theorem levelsWF_of_lift' : ∀ {e : VExpr} {l : Lift}, LevelsWF U (e.lift' l) → LevelsWF U e
  | .bvar _, _, _ => trivial
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app _ _, _, h => ⟨levelsWF_of_lift' h.1, levelsWF_of_lift' h.2⟩
  | .lam _ _, _, h => ⟨levelsWF_of_lift' h.1, levelsWF_of_lift' h.2⟩
  | .forallE _ _, _, h => ⟨levelsWF_of_lift' h.1, levelsWF_of_lift' h.2⟩

theorem levelsWF_lift' : ∀ {e : VExpr} {l : Lift}, LevelsWF U e → LevelsWF U (e.lift' l)
  | .bvar _, _, _ => trivial
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app _ _, _, h => ⟨levelsWF_lift' h.1, levelsWF_lift' h.2⟩
  | .lam _ _, _, h => ⟨levelsWF_lift' h.1, levelsWF_lift' h.2⟩
  | .forallE _ _, _, h => ⟨levelsWF_lift' h.1, levelsWF_lift' h.2⟩

theorem instSeq_snoc : ∀ (as : List VExpr) (e a : VExpr), (instSeq e as 1).inst a 0 = instSeq e (as ++ [a]) 0
  | [], e, a => rfl
  | x :: xs, e, a => by
    show (instSeq (e.inst x (1 + xs.length)) xs 1).inst a 0 = instSeq (e.inst x (0 + (xs ++ [a]).length)) (xs ++ [a]) 0
    rw [List.length_append, List.length_singleton, Nat.zero_add, Nat.add_comm xs.length 1]
    exact instSeq_snoc xs _ a

theorem ok_insert_chk {st : St} {e t : Nat} (hS : StOK env U st) (he : e < st.s.size) (hq : CheckQ env U e t st) :
    Ok env U (modify fun st : St => let m := st.chk; let st := { st with chk := {} }; { st with chk := m.insert e t })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, fun hm => ?_, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    obtain rfl := beq_iff_eq.1 heq
    cases hm; exact ⟨he, hq⟩
  · exact hS.chk hm

theorem CxOK.eager {st : St} (hx : CxOK env cx st) : CxOK env { cx with eager := true } st :=
  ⟨hx.cty, hx.ds, hx.iota, hx.projs, hx.fams, hx.zero, hx.succ, hx.btrue, hx.dbl⟩

theorem ok_isEagerReduce {st : St} {a : Nat} (hS : StOK env U st) (ha : a < st.s.size) :
    Ok env U (M.isEagerReduce a) st (fun _ _ => True) := by
  unfold M.isEagerReduce
  refine ok_bind _ (ok_spine hS ha) fun p st₁ hS₁ _ _ => ?_
  obtain ⟨h, args⟩ := p
  dsimp (config := { zeta := false }) only
  exact ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ _ _ => ok_pure _ hS₂ trivial

theorem ok_headName {st : St} {i : Nat} (hS : StOK env U st) : Ok env U (M.headName i) st (fun _ _ => True) := by
  unfold M.headName
  refine ok_bind (fun _ _ => True) (ok_same hS fun a st' h => ?_) fun p st₁ hS₁ _ _ => ?_
  · have e : M.spine i st = .ok (st.s.spine i) st := rfl
    rw [e] at h; cases h; exact ⟨rfl, trivial⟩
  · obtain ⟨h, _⟩ := p
    dsimp (config := { zeta := false }) only
    exact ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ _ _ => ok_pure _ hS₂ trivial

theorem ok_insert_neg {st : St} {k : Nat × Nat} (hS : StOK env U st) :
    Ok env U (modify fun st : St => let m := st.neg; let st := { st with neg := {} }; { st with neg := m.insert k }) st
      (fun _ _ => True) := by
  intro a st' h
  cases h
  exact ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem IsDefEqU.wf_right {Γ : List VExpr} {a b : VExpr} (h : env.IsDefEqU U Γ a b) : VExpr.WF env U Γ b :=
  let ⟨_, h⟩ := h; ⟨_, h.hasType.2⟩

theorem EqQ.symm {st : St} {t s : Nat} {b : Bool} (h : EqQ env U t s b st) : EqQ env U s t b st := by
  exact fun hb h1 h2 Γ0 l Γ' hlen hf1 hf2 hl hΓ hw1 hw2 =>
    (h hb h2 h1 Γ0 l Γ' (by rw [hlen, Nat.max_comm]) hf2 hf1 hl hΓ hw2 hw1).symm

theorem EqQ.of_red (hM : MetaK env) {st : St} (hst : st.s.Inv) {t s tn sn : Nat} {b : Bool} (ht : RedQ env U t tn st)
    (hs : RedQ env U s sn st) (h : EqQ env U tn sn b st) : EqQ env U t s b st := by
  intro hb; subst hb
  intro h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ hwt hws
  obtain ⟨htn0, hftn, -⟩ := ht.2 h0t
  obtain ⟨hsn0, hfsn, -⟩ := hs.2 h0s
  have h1 := RedQ.hit hst ht h0t hft hl hΓ hwt
  have h2 := RedQ.hit hst hs h0s hfs hl hΓ hws
  have hltn := Store.lvl_le_of_from hst hftn
  have hlsn := Store.lvl_le_of_from hst hfsn
  have hftn' : st.s.Fits Γ0 tn := Store.Fits.of_from (fits_single hft) (by omega) hftn
  have hfsn' : st.s.Fits Γ0 sn := Store.Fits.of_from (fits_single hfs) (by omega) hfsn
  have h3 := EqQ.hit hst h htn0 hsn0 hftn' hfsn' hl hΓ (IsDefEqU.wf_right h1) (IsDefEqU.wf_right h2)
  exact IsDefEqU.trans hM hΓ (IsDefEqU.trans hM hΓ h1 h3) h2.symm

theorem EqOQ.some' {st : St} {t s : Nat} {r : Bool} (h : EqOQ env U t s (some r) st) :
    EqQ env U t s r st := by
  cases r <;> simpa [EqOQ] using h

theorem levelsEq_forall₂ : ∀ {la lb : List VLevel}, M.levelsEq la lb = true → List.Forall₂ (· ≈ ·) la lb
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [M.levelsEq, Bool.and_eq_true] at h
    exact .cons (levelEqU_sound h.1) (levelsEq_forall₂ h.2)
  | [], _ :: _, h => by simp [M.levelsEq] at h
  | _ :: _, [], h => by simp [M.levelsEq] at h

theorem IsDefEqU.const_congr (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {a : Name}
    {la lb : List VLevel} (hw : VExpr.WF env U Γ (.const a la)) (hw' : VExpr.WF env U Γ (.const a lb))
    (h : List.Forall₂ (· ≈ ·) la lb) : env.IsDefEqU U Γ (.const a la) (.const a lb) := by
  obtain ⟨ci, hci, hl, hlen⟩ := hw.const_inv hM.ordered hΓ
  obtain ⟨_, _, hl', _⟩ := hw'.const_inv hM.ordered hΓ
  exact ⟨_, .constDF hci hl hl' hlen h⟩

theorem wf_of_hasType (hM : MetaK env) {Γ : List VExpr} {e T : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (h : env.HasType U Γ e T) : VExpr.WF env U Γ T :=
  let ⟨_, h'⟩ := VEnv.IsDefEq.isType hM.ordered hΓ h; ⟨_, h'⟩

theorem eqQ_split (hM : MetaK env) {st st' : St} (hS : StOK env U st) (hS' : StOK env U st') (hE : st.Ext st')
    {t s f g : Nat} {as bs : List Nat} (hl : as.length = bs.length) (ht : t < st.s.size) (hs : s < st.s.size)
    (hf : f < st.s.size) (hg : g < st.s.size) (has : ∀ a ∈ as, a < st.s.size) (hbs : ∀ b ∈ bs, b < st.s.size)
    (htm : ∀ L k, st.s.tmApps (st.s.tm f L k) as L k = st.s.tm t L k)
    (hsm : ∀ L k, st.s.tmApps (st.s.tm g L k) bs L k = st.s.tm s L k)
    (hpt : Parts st.s t (f :: as)) (hps : Parts st.s s (g :: bs))
    (hfg : EqQ env U f g true st') (hp : ∀ p ∈ as.zip bs, EqQ env U p.1 p.2 true st') : EqQ env U t s true st' := by
  have mem : ∀ {x : Nat} {xs : List Nat}, x < st.s.size → (∀ a ∈ xs, a < st.s.size) → ∀ y ∈ x :: xs, y < st.s.size :=
    fun hx hxs y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (hxs y)
  refine eqQ_apps hM hS'.store hl (fun L k => ?_) (fun L k => ?_) (Parts.le hS.store hE.store ht (mem hf has) hpt)
    (Parts.le hS.store hE.store hs (mem hg hbs) hps) hfg hp
  · rw [Store.tmApps_le hE.store has, hE.store.tm f hf, hE.store.tm t ht]; exact htm L k
  · rw [Store.tmApps_le hE.store hbs, hE.store.tm g hg, hE.store.tm s hs]; exact hsm L k

theorem defeqApp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqAppOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.defeqApp.eq_2]
  refine ok_bind _ (ok_node hS) fun _ st₁ hS₁ hE₁ _ => ?_
  split
  · refine ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ hE₂ _ => ?_
    have hE₂' := hE₁.trans hE₂
    split
    · have whole : ∀ st₂ : St, StOK env U st₂ → st.Ext st₂ → Ok env U (do
          let some (f, g, ps) ← M.argPairs t s | return false
          unless ← M.defeq cx n c f g do return false
          M.defeqArgs cx n c ps) st₂ (EqQ env U t s) := by
        intro st₂ hS₂ hE₂'
        refine ok_bind _ (ok_argPairs hS₂ (hE₂'.lt ht) (hE₂'.lt hs)) fun r st₃ hS₃ hE₃ hr => ?_
        have hE₃' := hE₂'.trans hE₃
        split
        · rename_i f g ps
          obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm, hpt, hps⟩ := hr f g ps rfl
          refine ok_bind _ (ih.defeq c f g st₃ hS₃ (hx.ext hE₃') hf hg) fun r st₄ hS₄ hE₄ hq => ?_
          split
          · rename_i hr'
            have hzip : ∀ p ∈ as.zip bs, p.1 < st₄.s.size ∧ p.2 < st₄.s.size := fun p hp =>
              let hq := List.of_mem_zip hp; ⟨hE₄.lt (has _ hq.1), hE₄.lt (hbs _ hq.2)⟩
            refine ok_weaken (ih.defeqArgs c (as.zip bs) st₄ hS₄ (hx.ext (hE₃'.trans hE₄)) hzip)
              fun r' st₅ hS₅ hE₅ hq' hr'' => ?_
            subst hr''
            exact eqQ_split hM hS₃ hS₅ (hE₄.trans hE₅) hl (hE₃'.lt ht) (hE₃'.lt hs) hf hg has hbs htm hsm hpt hps
              ((hr' ▸ hq).ext hS₄ hE₅ (hE₄.lt hf) (hE₄.lt hg)) (hq' rfl) rfl
          · exact ok_pure _ hS₄ fun h => absurd h Bool.false_ne_true
        · exact ok_pure _ hS₃ fun h => absurd h Bool.false_ne_true
      refine ok_bind _ (ok_projSplit hS₂ (hE₂'.lt ht) (hE₂'.lt hs)) fun r st₃ hS₃ hE₃ hr => ?_
      have hE₃' := hE₂'.trans hE₃
      split
      · rename_i f g ps
        obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm, hpt, hps⟩ := hr f g ps rfl
        refine ok_bind _ (ih.projEq c f g st₃ hS₃ (hx.ext hE₃') hf hg) fun b st₄ hS₄ hE₄ hq => ?_
        have hE₄' := hE₃'.trans hE₄
        split
        · rename_i hb
          have hzip : ∀ p ∈ as.zip bs, p.1 < st₄.s.size ∧ p.2 < st₄.s.size := fun p hp =>
            let hq := List.of_mem_zip hp; ⟨hE₄.lt (has _ hq.1), hE₄.lt (hbs _ hq.2)⟩
          refine ok_bind _ (ih.defeqArgs c (as.zip bs) st₄ hS₄ (hx.ext hE₄') hzip)
            fun b' st₅ hS₅ hE₅ hq' => ?_
          split
          · rename_i hb'
            exact ok_pure _ hS₅ (eqQ_split hM hS₃ hS₅ (hE₄.trans hE₅) hl (hE₃'.lt ht) (hE₃'.lt hs) hf hg has hbs htm
              hsm hpt hps ((hb ▸ hq).ext hS₄ hE₅ (hE₄.lt hf) (hE₄.lt hg)) (hq' hb'))
          · exact whole st₅ hS₅ (hE₄'.trans hE₅)
        · exact whole st₄ hS₄ hE₄'
      · exact whole st₃ hS₃ hE₃'
    · exact ok_pure _ hS₂ fun h => absurd h Bool.false_ne_true
  · exact ok_pure _ hS₁ fun h => absurd h Bool.false_ne_true

theorem ok_isDelta {st : St} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.isDelta cx i) st (fun _ _ => True) := by
  unfold M.isDelta
  refine ok_bind _ (ok_spine hS hi) fun p st₁ hS₁ _ _ => ?_
  obtain ⟨h, args⟩ := p
  dsimp only
  refine ok_bind _ (ok_node hS₁) fun x st₂ hS₂ _ _ => ?_
  split
  · refine ok_bind _ (ok_litOf hS₂) fun _ st₃ hS₃ _ _ => ?_
    split <;> exact ok_pure _ hS₃ trivial
  · exact ok_pure _ hS₂ trivial

theorem ok_insert_fail {st : St} {k : Nat × Nat} (hS : StOK env U st) :
    Ok env U (modify fun st : St => let m := st.fail; let st := { st with fail := {} }; { st with fail := m.insert k })
      st (fun _ _ => True) := by
  intro a st' h
  cases h
  exact ⟨⟨hS.store, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.nat, hS.lit⟩, ⟨.refl _, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem LazyQ.of_red (hM : MetaK env) {st : St} (hst : st.s.Inv) {t s t' s' : Nat} {r : Option Bool × Nat × Nat}
    (ht : RedQ env U t t' st) (hs : RedQ env U s s' st) (h : LazyQ env U t' s' r st) :
    LazyQ env U t s r st := by
  exact ⟨EqQ.of_red hM hst ht hs h.1, ht.trans hM hst h.2.1, hs.trans hM hst h.2.2⟩

theorem LazyQ.ext {st st' : St} {t s : Nat} {r : Option Bool × Nat × Nat} (hS : StOK env U st) (h : st.Ext st')
    (ht : t < st.s.size) (hs : s < st.s.size) (hq : LazyQ env U t s r st) :
    LazyQ env U t s r st' := by
  exact ⟨EqQ.ext hS h ht hs hq.1, hq.2.1.ext hS h ht, hq.2.2.ext hS h hs⟩

/-! ## η and K instances typed from the major's type -/

theorem varsL_length : ∀ n, (varsL n).length = n
  | 0 => rfl
  | n + 1 => by simp [varsL, varsL_length n]

theorem instTel_append (a : VExpr) (Cs Ds : List VExpr) :
    instTel a (Cs ++ Ds) = instTel a Cs ++ Ds.mapIdx fun j D => D.inst a (j + Cs.length) := by
  simp [instTel, List.mapIdx_append]

theorem domTel_append_lt : ∀ {Cs Ds as bs : List VExpr} {i : Nat}, as.length = Cs.length → i < Cs.length →
    domTel (Cs ++ Ds) (as ++ bs) i = domTel Cs as i
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _, _ :: _, _, 0, _, _ => rfl
  | _ :: Cs, Ds, a :: as, bs, i + 1, hl, hi => by
    simp only [List.cons_append, domTel]
    rw [instTel_append]
    exact domTel_append_lt (by simp [instTel_length] at hl ⊢; omega) (by simp [instTel_length] at hi ⊢; omega)

theorem domTel_append_last : ∀ {Cs as : List VExpr} {X x : VExpr}, as.length = Cs.length →
    domTel (Cs ++ [X]) (as ++ [x]) Cs.length = seqB Cs X as
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | C :: Cs, a :: as, X, x, hl => by
    simp only [List.cons_append, List.length_cons, domTel, seqB]
    rw [instTel_append]
    have := domTel_append_last (Cs := instTel a Cs) (as := as) (X := X.inst a Cs.length) (x := x)
      (by simp [instTel_length] at hl ⊢; omega)
    rw [instTel_length] at this
    simpa using this

theorem bvar_inst_lt {j k : Nat} (a : VExpr) (h : j < k) : (VExpr.bvar j).inst a k = .bvar j := by
  simp [VExpr.inst, VExpr.instVar, h]

theorem bvar_inst_self (a : VExpr) (k : Nat) : (VExpr.bvar k).inst a k = a.liftN k := by
  simp [VExpr.inst, VExpr.instVar]

theorem varsL_inst (a : VExpr) {k : Nat} : ∀ {m : Nat}, m ≤ k → (varsL m).map (·.inst a k) = varsL m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [varsL, List.map_cons]
    rw [bvar_inst_lt a (by omega), varsL_inst a (by omega)]

theorem inst_liftN_hi (a : VExpr) (n : Nat) : ∀ (e : VExpr) (k : Nat),
    (e.liftN (n + 1) k).inst a (k + n) = e.liftN n k
  | .bvar i, k => by
    simp only [VExpr.liftN, liftVar, VExpr.inst, VExpr.instVar]
    by_cases h : i < k
    · simp [h, show i < k + n by omega]
    · simp only [h, ite_false, show ¬ n + 1 + i < k + n by omega, show n + 1 + i ≠ k + n by omega]
      congr 1; omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f x, k => by simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi a n f k, inst_liftN_hi a n x k]
  | .lam A b, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi a n A k]
    rw [show k + n + 1 = (k + 1) + n by omega, inst_liftN_hi a n b (k + 1)]
  | .forallE A b, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_hi a n A k]
    rw [show k + n + 1 = (k + 1) + n by omega, inst_liftN_hi a n b (k + 1)]

theorem seqB_vars (c : Name) (ls : List VLevel) : ∀ {Cs as bs : List VExpr}, as.length = Cs.length →
    seqB Cs ((varsL Cs.length).foldl .app ((bs.map (·.liftN Cs.length)).foldl .app (.const c ls))) as =
      (bs ++ as).foldl .app (.const c ls)
  | [], [], bs, _ => by simp [seqB, varsL, VExpr.liftN_zero]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | C :: Cs, a :: as, bs, hl => by
    simp only [List.length_cons, varsL, List.foldl_cons, seqB]
    rw [apps_inst, varsL_inst a (Nat.le_refl _)]
    have e1 : (VExpr.app ((bs.map (·.liftN (Cs.length + 1))).foldl .app (.const c ls)) (.bvar Cs.length)).inst a
        Cs.length = ((bs ++ [a]).map (·.liftN Cs.length)).foldl .app (.const c ls) := by
      show VExpr.app _ _ = _
      rw [bvar_inst_self, apps_inst]
      have hm : (bs.map (·.liftN (Cs.length + 1))).map (·.inst a Cs.length) = bs.map (·.liftN Cs.length) := by
        rw [List.map_map]; exact List.map_congr_left fun b _ => by simpa using inst_liftN_hi a Cs.length b 0
      rw [hm]
      simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [e1]
    have := seqB_vars c ls (Cs := instTel a Cs) (as := as) (bs := bs ++ [a]) (by simp [instTel_length] at hl ⊢; omega)
    rw [instTel_length] at this
    simpa [List.foldl_append] using this


theorem forallTel_instL (ls : List VLevel) : ∀ (Cs : List VExpr) (B : VExpr),
    (forallTel Cs B).instL ls = forallTel (Cs.map (·.instL ls)) (B.instL ls)
  | [], _ => rfl
  | C :: Cs, B => by simp only [forallTel, VExpr.instL, List.map_cons, forallTel_instL ls Cs B]

theorem forallTel_normLvE : ∀ (Cs : List VExpr) (B : VExpr),
    normLvE (forallTel Cs B) = forallTel (Cs.map normLvE) (normLvE B)
  | [], _ => rfl
  | C :: Cs, B => by simp only [forallTel, normLvE, List.map_cons, forallTel_normLvE Cs B]

theorem stI_lamTel (ls : List VLevel) (Cs : List VExpr) (b : VExpr) :
    stI ls (lamTel Cs b) = lamTel (Cs.map (stI ls)) (stI ls b) := by
  unfold stI; split
  · simp
  · rw [lamTel_instL, lamTel_normLvE]; simp only [List.map_map]; rfl

theorem stI_forallTel (ls : List VLevel) (Cs : List VExpr) (B : VExpr) :
    stI ls (forallTel Cs B) = forallTel (Cs.map (stI ls)) (stI ls B) := by
  unfold stI; split
  · simp
  · rw [forallTel_instL, forallTel_normLvE]; simp only [List.map_map]; rfl

theorem stI_apps (ls : List VLevel) (as : List VExpr) (f : VExpr) :
    stI ls (as.foldl .app f) = (as.map (stI ls)).foldl .app (stI ls f) := by
  unfold stI; split
  · simp
  · rw [apps_instL, apps_normLvE]; simp only [List.map_map]; rfl

theorem stI_varsL (ls : List VLevel) : ∀ m, (varsL m).map (stI ls) = varsL m
  | 0 => rfl
  | m + 1 => by
    simp only [varsL, List.map_cons, stI_varsL ls m]
    unfold stI; split <;> rfl

theorem own_inst (ls : List VLevel) : ∀ {k : Nat} {m : Nat}, k + m = ls.length →
    ((List.range' k m).map VLevel.param).map (·.inst ls) = ls.drop k
  | k, 0, h => by simp [← h]
  | k, m + 1, h => by
    simp only [List.range'_succ, List.map_cons]
    rw [own_inst ls (k := k + 1) (m := m) (by omega)]
    have hk : k < ls.length := by omega
    show ls.getD k .zero :: ls.drop (k + 1) = ls.drop k
    rw [List.drop_eq_getElem_cons hk]; simp [List.getD, hk]

theorem stI_const_own {c : Name} {lv ls : List VLevel} (h : M.isOwnLevels lv 0 = true) (hn : lv.length = ls.length) :
    stI ls (.const c lv) = .const c (ls.map SpecK.NatOps.lnorm) := by
  have e := isOwnLevels_eq lv 0 h
  unfold stI; split
  · rename_i he; have : ls = [] := List.isEmpty_iff.1 he
    subst this; rw [List.length_eq_zero_iff.1 hn]; rfl
  · show VExpr.const c ((lv.map (·.inst ls)).map _) = _
    rw [e, own_inst ls (k := 0) (by simpa using hn)]; rfl

section
variable {env : VEnv} {U : Nat}

theorem eta_core (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {L Rr T0 : VExpr}
    (hLR : env.IsDefEq U [] L Rr T0) {Cs : List VExpr} {b : VExpr} {c : Name} {ls : List VLevel}
    (hL : L = lamTel (Cs ++ [(varsL Cs.length).foldl VExpr.app (VExpr.const c ls)]) b)
    {R : VExpr} (hh : env.HasType U Γ (.const c ls) (forallTel Cs R))
    {ps : List VExpr} (hpl : ps.length = Cs.length) {x : VExpr}
    (hT : VExpr.WF env U Γ (ps.foldl .app (.const c ls)))
    (hx : env.HasType U Γ x (ps.foldl .app (.const c ls))) :
    env.IsDefEqU U Γ ((ps ++ [x]).foldl .app L) ((ps ++ [x]).foldl .app Rr) := by
  have hLw : VExpr.WF env U Γ L := ⟨_, (hLR.trans hLR.symm).weak0 hM.ordered⟩
  rw [hL] at hLw
  obtain ⟨B, hB⟩ := lamTel_typed hM hΓ hLw
  have hlen : (ps ++ [x]).length = (Cs ++ [(varsL Cs.length).foldl VExpr.app (VExpr.const c ls)]).length := by
    simp [hpl]
  have hw := apps_wf_of_dom hB fun i hi => by
    refine ⟨_, domAt_forallTel hlen hi, ?_⟩
    by_cases hin : i < Cs.length
    · rw [domTel_append_lt hpl hin, List.getElem_append_left (by omega)]
      have hpre : VExpr.WF env U Γ ((ps.take i ++ [ps[i]]).foldl .app (.const c ls)) := by
        have e : ps = (ps.take i ++ [ps[i]]) ++ ps.drop (i + 1) := by
          rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
        rw [e, List.foldl_append] at hT
        exact (VExpr.WF.apps_inv hM hΓ hT).1
      exact spine_arg_typed hM hΓ hh (domAt_forallTel hpl (by omega)) hpre
    · have hi' : i = Cs.length := by simp at hi; omega
      subst hi'
      rw [domTel_append_last hpl, List.getElem_append_right (by omega)]
      have := seqB_vars c ls (Cs := Cs) (as := ps) (bs := []) hpl
      simp only [List.map_nil, List.foldl_nil, List.nil_append] at this
      rw [this]; simpa [hpl] using hx
  rw [← hL] at hw
  obtain ⟨_, hT'⟩ := hw
  exact ⟨_, apps_defeq_of_closed hM hΓ hLR hT'⟩

end

section
variable {env : VEnv} {U : Nat}

theorem eta_store (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {df : VDefEq}
    (hd : env.defeqs df) {ls : List VLevel} (hn : ls.length = df.uvars) (hN : ls.map SpecK.NatOps.lnorm = ls)
    {BsV : List VExpr} {bdV : VExpr} {I : Name} {lv : List VLevel}
    (hL0 : normLvE df.lhs = lamTel (BsV ++ [(varsL BsV.length).foldl .app (.const I lv)]) bdV)
    (hown : M.isOwnLevels lv 0 = true) (hlv : lv.length = df.uvars)
    {ci : VConstant} (hci : env.constants I = some ci) (hcu : ci.uvars = df.uvars) {rV : VExpr}
    (hty : normLvE ci.type = forallTel BsV rV)
    {ps : List VExpr} (hpl : ps.length = BsV.length) {x : VExpr}
    (hT : VExpr.WF env U Γ (ps.foldl .app (.const I ls)))
    (hx : env.HasType U Γ x (ps.foldl .app (.const I ls))) :
    env.IsDefEqU U Γ ((ps ++ [x]).foldl .app (storeSide ls df.lhs)) ((ps ++ [x]).foldl .app (storeSide ls df.rhs)) := by
  obtain ⟨ci', hci', hls, _⟩ := (VExpr.WF.apps_inv hM hΓ hT).1.const_inv hM.ordered hΓ
  obtain ⟨_, hLR⟩ := storeSide_defeq hM.ordered hd hls hn
  have hhead : stI ls (VExpr.const I lv) = .const I ls := by
    rw [stI_const_own hown (by rw [hlv, hn]), hN]
  have hL : storeSide ls df.lhs = lamTel (BsV.map (stI ls) ++ [(varsL (BsV.map (stI ls)).length).foldl .app
      (.const I ls)]) (stI ls bdV) := by
    rw [storeSide_eq_stI, hL0, stI_lamTel, List.map_append, List.map_singleton, stI_apps, stI_varsL, hhead,
      List.length_map]
  have hh : env.HasType U Γ (.const I ls) (forallTel (BsV.map (stI ls)) (stI ls rV)) := by
    have := hasType_const_storeSide hM (Γ := Γ) hci hls (by rw [hcu, hn])
    rwa [storeSide_eq_stI, hty, stI_forallTel] at this
  exact eta_core hM hΓ hLR hL hh (by simpa using hpl) hT hx

theorem ctorApp_wf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {I k : Name} {ls : List VLevel}
    {ciI cik : VConstant} (hI : env.constants I = some ciI) (hk : env.constants k = some cik)
    (hls : ∀ l ∈ ls, l.WF U) (hnI : ls.length = ciI.uvars) (hnk : ls.length = cik.uvars)
    {Cs : List VExpr} {RI Rk : VExpr} (hTI : normLvE ciI.type = forallTel Cs RI)
    (hTk : normLvE cik.type = forallTel Cs Rk) {ps : List VExpr} (hpl : ps.length = Cs.length)
    (hT : VExpr.WF env U Γ (ps.foldl .app (.const I ls))) : VExpr.WF env U Γ (ps.foldl .app (.const k ls)) := by
  have hhI : env.HasType U Γ (.const I ls) (forallTel (Cs.map (stI ls)) (stI ls RI)) := by
    have := hasType_const_storeSide hM (Γ := Γ) hI hls hnI
    rwa [storeSide_eq_stI, hTI, stI_forallTel] at this
  have hhk : env.HasType U Γ (.const k ls) (forallTel (Cs.map (stI ls)) (stI ls Rk)) := by
    have := hasType_const_storeSide hM (Γ := Γ) hk hls hnk
    rwa [storeSide_eq_stI, hTk, stI_forallTel] at this
  have hpl' : (ps.map id).length = (Cs.map (stI ls)).length := by simp [hpl]
  refine apps_wf_of_dom hhk fun i hi => ?_
  have hd := domAt_forallTel (B := stI ls Rk) (Cs := Cs.map (stI ls)) (as := ps) (by simpa using hpl) hi
  refine ⟨_, hd, ?_⟩
  have hpre : VExpr.WF env U Γ ((ps.take i ++ [ps[i]]).foldl .app (.const I ls)) := by
    have e : ps = (ps.take i ++ [ps[i]]) ++ ps.drop (i + 1) := by
      rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
    rw [e, List.foldl_append] at hT
    exact (VExpr.WF.apps_inv hM hΓ hT).1
  exact spine_arg_typed hM hΓ hhI (domAt_forallTel (B := stI ls RI) (by simpa using hpl) hi) hpre

/-- `some R`: `x ≡ R` when `T` is well typed and `x : T`, in every context fitting both. -/
def EtaQ (env : VEnv) (U : Nat) (T x : Nat) (r : Option Nat) (st : St) : Prop :=
  ∀ R, r = some R → R < st.s.size ∧ (st.s.rng T = 0 → st.s.rng x = 0 → st.s.rng R = 0 ∧ st.s.FvFrom R [T, x] ∧
    ∀ (Γ1 : List VExpr) l Γ', st.s.Fits Γ1 T → st.s.Fits Γ1 x → Ctx.Lift' l Γ1 Γ' → OnCtx Γ' (env.IsType U) →
      VExpr.WF env U Γ' ((st.s.tm T Γ1.length 0).lift' l) →
      env.HasType U Γ' ((st.s.tm x Γ1.length 0).lift' l) ((st.s.tm T Γ1.length 0).lift' l) →
        env.IsDefEqU U Γ' ((st.s.tm x Γ1.length 0).lift' l) ((st.s.tm R Γ1.length 0).lift' l))

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem typed_of_inferWhnf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {x T₀ T : VExpr}
    (hx : env.HasType U Γ x T₀) (hr : VExpr.WF env U Γ T₀ → env.IsDefEqU U Γ T₀ T) :
    env.HasType U Γ x T ∧ VExpr.WF env U Γ T := by
  have h := hasType_of_red hM hΓ hx hr
  exact ⟨h, let ⟨_, h'⟩ := VEnv.IsDefEq.isType hM.ordered hΓ h; ⟨_, h'⟩⟩

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem EtaQ.ext {st st' : St} {T x : Nat} {r : Option Nat} (hS : StOK env U st) (h : st.Ext st')
    (hT : T < st.s.size) (hx : x < st.s.size) (hq : EtaQ env U T x r st) :
    EtaQ env U T x r st' := by
  intro R hR
  obtain ⟨hRl, hq⟩ := hq R hR
  have hle := h.store
  refine ⟨h.lt hRl, fun h0T h0x => ?_⟩
  rw [hle.rng _ hT] at h0T; rw [hle.rng _ hx] at h0x
  obtain ⟨h1, h2, h3⟩ := hq h0T h0x
  refine ⟨by rw [hle.rng _ hRl]; exact h1, h2.le hS.store hle hRl (mem_pair_lt hT hx),
    fun Γ1 l Γ' hfT hfx hl hΓ hw hty => ?_⟩
  rw [hle.tm _ hT] at hw hty; rw [hle.tm _ hx] at hty ⊢; rw [hle.tm _ hRl]
  exact h3 Γ1 l Γ' ((Store.Fits.le_iff hS.store hle hT).1 hfT) ((Store.Fits.le_iff hS.store hle hx).1 hfx) hl hΓ hw
    hty

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem ok_isSelector {st : St} {nf i : Nat} (hS : StOK env U st) :
    Ok env U (M.isSelector nf i) st (fun _ _ => True) := by
  unfold M.isSelector
  exact ok_bind _ (ok_get hS) fun _ _ hS' _ _ => ok_pure _ hS' trivial

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

end

/-! ## Literals: the offset view and native Nat steps (`offset`, `reduceNat`) -/

section
open SpecK.NatOps

theorem ok_ofV {st : St} (hS : StOK env U st) (e : VExpr) :
    Ok env U (M.ofV e) st (fun j st' => j < st'.s.size ∧ (∀ L k, st'.s.tm j L k = normLvE e) ∧ st'.s.lvl j = 0 ∧
      ∀ n, e.ClosedN n → st'.s.rng j ≤ n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Store.ofV_spec hS.store e
  exact ok_onStore hS (p := ((st.s.ofV e).2, (st.s.ofV e).1)) (by cases st.s.ofV e; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4, h5, h6⟩

theorem natB_succ_defeq (hM : MetaK env) (hL : LitFacts env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (k : Nat) : env.IsDefEqU U Γ (Soulgem.Spec.natB (k + 1)) (.app (.const ``Nat.succ []) (Soulgem.Spec.natB k)) := by
  have h1 : env.IsDefEq U Γ (Soulgem.Spec.natB (k + 1)) (natSucc (unary k)) natTy := hL (k + 1)
  have h2 : env.IsDefEq U Γ (Soulgem.Spec.natB k) (unary k) natTy := hL k
  have hw : VExpr.WF env U Γ (.app (.const ``Nat.succ []) (unary k)) := ⟨_, h1.hasType.2⟩
  obtain ⟨_, _, hf, _⟩ := hw.app_inv hM.ordered hΓ
  have h3 := IsDefEqU.app_congr hM hΓ hw (VEnv.IsDefEqU.refl ⟨_, hf⟩) ⟨_, h2.symm⟩
  exact IsDefEqU.trans hM hΓ ⟨_, h1⟩ h3

theorem lhsB_ofOpB {opn : Name} {a b : Nat} {q : NatStep} (h : NatStep.ofOpB? opn a b = some q) :
    q.lhsB = .app (.app (.const opn []) (Soulgem.Spec.natB a)) (Soulgem.Spec.natB b) := by
  by_cases h0 : opn = ``Nat.add
  · subst h0; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h1 : opn = ``Nat.mul
  · subst h1; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h2 : opn = ``Nat.sub
  · subst h2; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h3 : opn = ``Nat.div
  · subst h3; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h4 : opn = ``Nat.mod
  · subst h4; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h5 : opn = ``Nat.ble
  · subst h5; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h6 : opn = ``Nat.beq
  · subst h6; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h7 : opn = ``Nat.pow
  · subst h7; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h8 : opn = ``Nat.shiftLeft
  · subst h8; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h9 : opn = ``Nat.shiftRight
  · subst h9; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h10 : opn = ``Nat.land
  · subst h10; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h11 : opn = ``Nat.lor
  · subst h11; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h12 : opn = ``Nat.xor
  · subst h12; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  by_cases h13 : opn = ``Nat.gcd
  · subst h13; simp (config := { decide := true }) only [NatStep.ofOpB?] at h
    repeat' split at h
    all_goals first | (cases h; first | rfl | (exfalso; simp_all (config := { decide := true }))) | (exfalso; simp_all (config := { decide := true })) | cases h
  simp [NatStep.ofOpB?, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h

theorem normLvE_rhsB (q : NatStep) : normLvE q.rhsB = q.rhsB := by
  cases q <;> simp only [NatStep.rhsB] <;> first | exact normLvE_natB _ | rfl |
    (show VExpr.app _ (normLvE _) = _; rw [normLvE_natB]; rfl) | (cases ‹Bool› <;> rfl) | skip

theorem rhsB_lift' (q : NatStep) (l : Lift) : q.rhsB.lift' l = q.rhsB := by
  cases q <;> simp only [NatStep.rhsB] <;> first
    | exact lift'_closed (Soulgem.SpecK.natB_closed _) l
    | (show VExpr.app _ ((Soulgem.Spec.natB _).lift' l) = _; rw [lift'_closed (Soulgem.SpecK.natB_closed _)]; rfl)
    | rfl

theorem natSucc_red (hM : MetaK env) (hL : LitFacts env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {Y : VExpr} {v : Nat} (hw : VExpr.WF env U Γ (.app (.const ``Nat.succ []) Y))
    (hY : VExpr.WF env U Γ Y → env.IsDefEqU U Γ Y (Soulgem.Spec.natB v)) :
    env.IsDefEqU U Γ (.app (.const ``Nat.succ []) Y) (Soulgem.Spec.natB (v + 1)) := by
  obtain ⟨_, _, hf, ha⟩ := hw.app_inv hM.ordered hΓ
  have h1 := IsDefEqU.app_congr hM hΓ hw (VEnv.IsDefEqU.refl ⟨_, hf⟩) (hY ⟨_, ha⟩)
  exact IsDefEqU.trans hM hΓ h1 (natB_succ_defeq hM hL hΓ v).symm

theorem natOp_red (hM : MetaK env) (hL : LitFacts env) {fams : List NumFam} (hF : ∀ f ∈ fams, f.Facts env)
    {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {opn : Name} {X Y : VExpr} {a b : Nat} {q : NatStep}
    (hq : NatStep.ofOpB? opn a b = some q) (hc : certified fams q = true)
    (hw : VExpr.WF env U Γ (.app (.app (.const opn []) X) Y))
    (hX : VExpr.WF env U Γ X → env.IsDefEqU U Γ X (Soulgem.Spec.natB a))
    (hY : VExpr.WF env U Γ Y → env.IsDefEqU U Γ Y (Soulgem.Spec.natB b)) :
    env.IsDefEqU U Γ (.app (.app (.const opn []) X) Y) q.rhsB := by
  have hwa := VExpr.WF.apps_inv hM hΓ (as := [X, Y]) (f := .const opn []) hw
  have h1 := IsDefEqU.apps_congr hM hΓ (as := [X, Y]) (bs := [Soulgem.Spec.natB a, Soulgem.Spec.natB b])
    (f := .const opn []) (g := .const opn []) rfl hw (VEnv.IsDefEqU.refl hwa.1) fun p hp => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact hX (hwa.2 X (by simp))
      · exact hY (hwa.2 Y (by simp))
  have h2 : env.IsDefEq U Γ q.lhsB q.rhsB q.ty := certified_soundL hL hF hc
  rw [lhsB_ofOpB hq] at h2
  exact IsDefEqU.trans_defEq hM hΓ h1 h2

end

end

theorem LevelsWF.apps_head : ∀ (xs : List VExpr) (e : VExpr), LevelsWF U (xs.foldl .app e) → LevelsWF U e
  | [], _, h => h
  | _ :: xs, e, h => (LevelsWF.apps_head xs _ h).1

theorem LevelsWF.to_levelWF : ∀ {e : VExpr}, LevelsWF U e → e.LevelWF U
  | .bvar _, _ => trivial
  | .sort _, h => h
  | .const _ _, h => h
  | .app _ _, h => ⟨LevelsWF.to_levelWF h.1, LevelsWF.to_levelWF h.2⟩
  | .lam _ _, h => ⟨LevelsWF.to_levelWF h.1, LevelsWF.to_levelWF h.2⟩
  | .forallE _ _, h => ⟨LevelsWF.to_levelWF h.1, LevelsWF.to_levelWF h.2⟩

theorem LevelsWF.instSeq : ∀ (as : List VExpr) {e : VExpr} {k : Nat}, LevelsWF U e → (∀ a ∈ as, LevelsWF U a) →
    LevelsWF U (instSeq e as k)
  | [], _, _, he, _ => he
  | a :: as, e, k, he, ha => by
    refine LevelsWF.instSeq as (LevelsWF.of_levelWF ?_) fun x hx => ha x (List.mem_cons_of_mem _ hx)
    exact VExpr.LevelWF.inst (LevelsWF.to_levelWF he) (LevelsWF.to_levelWF (ha a (List.mem_cons_self ..)))

theorem LevelsWF.apps_args : ∀ (xs : List VExpr) (e : VExpr), LevelsWF U (xs.foldl .app e) → ∀ a ∈ xs, LevelsWF U a
  | [], _, _, a, ha => nomatch ha
  | x :: xs, e, h, a, ha => by
    have := LevelsWF.apps_args xs (.app e x) h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (LevelsWF.apps_head xs _ h).2
    · exact this a ha

theorem LevelsWF.lamTel_body : ∀ (Ds : List VExpr) (b : VExpr), LevelsWF U (lamTel Ds b) → LevelsWF U b
  | [], _, h => h
  | _ :: Ds, b, h => LevelsWF.lamTel_body Ds b h.2

theorem lamSplit_nonlam : ∀ (e : VExpr) (A x : VExpr), (lamSplit e).2 ≠ .lam A x
  | .lam _ b, A, x => by simpa only [lamSplit] using lamSplit_nonlam b A x
  | .bvar _, _, _ | .sort _, _, _ | .const .., _, _ | .app .., _, _ | .forallE .., _, _ => by
    simp [lamSplit]

theorem normLvE_varsApp (e : VExpr) : ∀ n, normLvE ((varsL n).foldl .app e) = (varsL n).foldl .app (normLvE e)
  | 0 => rfl
  | n + 1 => by
    simp only [varsL, List.foldl_cons]
    rw [normLvE_varsApp (.app e (.bvar n)) n]; rfl

theorem instL_varsApp (ls : List VLevel) (e : VExpr) :
    ∀ n, ((varsL n).foldl .app e).instL ls = (varsL n).foldl .app (e.instL ls)
  | 0 => rfl
  | n + 1 => by
    simp only [varsL, List.foldl_cons]
    rw [instL_varsApp ls (.app e (.bvar n)) n]; rfl

theorem storeSide_varsApp (ls : List VLevel) (e : VExpr) (n : Nat) :
    storeSide ls ((varsL n).foldl .app e) = (varsL n).foldl .app (storeSide ls e) := by
  unfold storeSide
  split
  · exact normLvE_varsApp e n
  · rw [normLvE_varsApp, instL_varsApp, normLvE_varsApp]

theorem storeSide_const (ls : List VLevel) (c : Name) (ps : List VLevel) : ∃ Ls, storeSide ls (.const c ps) = .const c Ls := by
  unfold storeSide; split <;> exact ⟨_, rfl⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} : ∀ {as bs cs ds : List _}, List.Forall₂ R as bs →
    List.Forall₂ R cs ds → List.Forall₂ R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h2 => .cons h (forall₂_append t h2)

theorem forall₂_zip {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
    ∀ p ∈ as.zip bs, R p.1 p.2
  | _, _, .nil, p, hp => by simp at hp
  | _, _, .cons h t, p, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact forall₂_zip t p hp

theorem projEq_core (hM : MetaK env) {S : Name} (hI : InjAt env S) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {uv : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) (hn : ls.length = uv)
    {fe : VExpr} {Cs : List VExpr} {T : VExpr} (hT : env.HasType uv [] (normLvE fe) T)
    (hCs : (lamSplit fe).1 = Cs ++ [(varsL Cs.length).foldl .app (.const S ((List.range uv).map .param))])
    (hD : Det env uv (lamSplit fe).1 (lamSplit fe).2)
    {Ds : List VExpr} {b : VExpr} (hfl : storeSide ls fe = lamTel Ds b) (hnl : ∀ A c, b ≠ .lam A c)
    {ps ps' : List VExpr} {x x' : VExpr} (hlD : Ds.length = ps.length + 1) (hlD' : Ds.length = ps'.length + 1)
    (hwt : VExpr.WF env U Γ (instSeq b (ps ++ [x]) 0)) (hws : VExpr.WF env U Γ (instSeq b (ps' ++ [x']) 0))
    (hxx : VExpr.WF env U Γ x → VExpr.WF env U Γ x' → env.IsDefEqU U Γ x x') :
    env.IsDefEqU U Γ (instSeq b (ps ++ [x]) 0) (instSeq b (ps' ++ [x']) 0) := by
  obtain ⟨hDs, hb⟩ : Ds = (lamSplit fe).1.map (storeSide ls) ∧ b = storeSide ls (lamSplit fe).2 :=
    lamTel_eq_nonlam (Cs := (lamSplit fe).1.map (storeSide ls)) (c := storeSide ls (lamSplit fe).2)
      (by rw [← storeSide_lamTel, lamTel_lamSplit]; exact hfl.symm) hnl (storeSide_nonlam ls (lamSplit_nonlam fe))
  have hDet : Det env U Ds b := by rw [hDs, hb]; exact hD.storeSide hM.ordered hls hn
  have hlam : VExpr.WF env U Γ (lamTel Ds b) := by
    rw [← hfl, storeSide_eq_stI]
    obtain ⟨T', h⟩ := stI_hasType hM.ordered hls hn hT
    exact ⟨T', h.weak0 hM.ordered⟩
  obtain ⟨Ls, hLs⟩ := storeSide_const ls S ((List.range uv).map .param)
  have hl : ps.length = Cs.length := by
    have := congrArg List.length hDs; simp [hCs] at this; omega
  have hl' : ps'.length = Cs.length := by omega
  have hDs' : Ds = Cs.map (storeSide ls) ++ [(varsL Cs.length).foldl .app (.const S Ls)] := by
    rw [hDs, hCs, List.map_append, List.map_singleton, storeSide_varsApp, hLs]
  have key : ∀ (qs : List VExpr) (y : VExpr), qs.length = Cs.length →
      VExpr.WF env U Γ (instSeq b (qs ++ [y]) 0) →
      VExpr.WF env U Γ ((qs ++ [y]).foldl .app (lamTel Ds b)) ∧
      env.HasType U Γ y (qs.foldl .app (.const S Ls)) := by
    intro qs y hq hw
    have hlen : (qs ++ [y]).length = Ds.length := by simp [hDs', hq]
    have hseq : seqB Ds b (qs ++ [y]) = instSeq b (qs ++ [y]) 0 := seqB_eq_instSeq hlen
    rw [← hseq] at hw
    refine ⟨lamTel_apps_wf hM hΓ hlen hDet hlam hw, ?_⟩
    have hocc := Det.occ hM.ordered hlen hDet qs.length (by simp)
    have hty := Occ.typed hM hΓ hocc hw
    have hqs : qs.length = (Cs.map (storeSide ls)).length := by simp [hq]
    have e1 := domTel_append_last (Cs := Cs.map (storeSide ls)) (as := qs)
      (X := (varsL Cs.length).foldl .app (.const S Ls)) (x := y) hqs
    rw [← hqs] at e1
    have hy : (qs ++ [y])[qs.length]'(by simp) = y := by simp
    rw [hDs', e1, hy] at hty
    have e := seqB_vars S Ls (Cs := Cs.map (storeSide ls)) (as := qs) (bs := []) hqs
    simp only [List.length_map, List.map_nil, List.foldl_nil, List.nil_append] at e
    rwa [e] at hty
  obtain ⟨hA, hx⟩ := key ps x hl hwt
  obtain ⟨hA', hx'⟩ := key ps' x' hl' hws
  have hxx := hxx ⟨_, hx⟩ ⟨_, hx'⟩
  obtain ⟨u, hu⟩ := hasType_conv hM hΓ hx hx' hxx
  have hF := hI hΓ hu
  have hlenD : (ps ++ [x]).length = Ds.length := by simp [hDs', hl]
  have hcong := IsDefEqU.apps_congr hM hΓ (as := ps ++ [x]) (bs := ps' ++ [x']) (f := lamTel Ds b) (g := lamTel Ds b)
    (by simp [hl, hl']) hA hlam
    (forall₂_zip (forall₂_append hF (.cons hxx .nil)))
  have b1 : BetaStar ((ps ++ [x]).foldl .app (lamTel Ds b)) (instSeq b (ps ++ [x]) 0) :=
    by simpa using betaStar_lamTel (ps ++ [x]) (rest := []) (e := instSeq b (ps ++ [x]) 0) hlenD.symm (.refl _)
  have hlenD' : (ps' ++ [x']).length = Ds.length := by simp [hDs', hl']
  have b2 : BetaStar ((ps' ++ [x']).foldl .app (lamTel Ds b)) (instSeq b (ps' ++ [x']) 0) :=
    by simpa using betaStar_lamTel (ps' ++ [x']) (rest := []) (e := instSeq b (ps' ++ [x']) 0) hlenD'.symm (.refl _)
  exact IsDefEqU.trans hM hΓ (IsDefEqU.trans hM hΓ (IsDefEqU.betaStar hM hΓ b1 hA).symm hcong)
    (IsDefEqU.betaStar hM hΓ b2 hA')

theorem ok_selIdx {st : St} {nf i : Nat} (hS : StOK env U st) : Ok env U (M.selIdx nf i) st (fun _ _ => True) := by
  unfold M.selIdx
  exact ok_bind _ (ok_get hS) fun _ st₁ hS₁ _ _ => ok_pure _ hS₁ trivial

/-! ### Projection images at equivalent level lists -/

theorem forall₂_equiv_symm : ∀ {la lb : List VLevel}, List.Forall₂ (· ≈ ·) la lb → List.Forall₂ (· ≈ ·) lb la
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons (VLevel.equiv_def'.2 (VLevel.equiv_def'.1 h).symm) (forall₂_equiv_symm t)

theorem forall₂_equiv_trans : ∀ {la lb lc : List VLevel}, List.Forall₂ (· ≈ ·) la lb →
    List.Forall₂ (· ≈ ·) lb lc → List.Forall₂ (· ≈ ·) la lc
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons h' t' =>
    .cons (VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h).trans (VLevel.equiv_def'.1 h'))) (forall₂_equiv_trans t t')

theorem forall₂_equiv_rfl : ∀ (ls : List VLevel), List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons (VLevel.equiv_def'.2 rfl) (forall₂_equiv_rfl ls)

theorem forall₂_drop {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {as : List α} {bs : List β},
    List.Forall₂ R as bs → List.Forall₂ R (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ t => forall₂_drop n t

theorem eqUpTo_symm {e e' : VExpr} (h : VEnv.EqUpToLevels U e e') : VEnv.EqUpToLevels U e' e := by
  induction h with
  | bvar => exact .bvar
  | const h1 h2 h3 => exact .const h2 h1 (forall₂_equiv_symm h3)
  | sort h1 h2 h3 => exact .sort h2 h1 (VLevel.equiv_def'.2 (VLevel.equiv_def'.1 h3).symm)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2

theorem eqUpTo_trans {e₁ e₂ e₃ : VExpr} (h : VEnv.EqUpToLevels U e₁ e₂) (h' : VEnv.EqUpToLevels U e₂ e₃) :
    VEnv.EqUpToLevels U e₁ e₃ := by
  induction h generalizing e₃ with
  | bvar => exact h'
  | const h1 _ h3 =>
    cases h' with
    | const _ h2' h3' => exact .const h1 h2' (forall₂_equiv_trans h3 h3')
  | sort h1 _ h3 =>
    cases h' with
    | sort _ h2' h3' =>
      exact .sort h1 h2' (VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h3).trans (VLevel.equiv_def'.1 h3')))
  | app _ _ ih1 ih2 => cases h' with | app h1' h2' => exact .app (ih1 h1') (ih2 h2')
  | lam _ _ ih1 ih2 => cases h' with | lam h1' h2' => exact .lam (ih1 h1') (ih2 h2')
  | forallE _ _ ih1 ih2 => cases h' with | forallE h1' h2' => exact .forallE (ih1 h1') (ih2 h2')

theorem eqUpTo_rfl : ∀ {e : VExpr}, LevelsWF U e → VEnv.EqUpToLevels U e e
  | .bvar _, _ => .bvar
  | .sort _, h => .sort h h (VLevel.equiv_def'.2 rfl)
  | .const _ ls, h => .const h h (forall₂_equiv_rfl ls)
  | .app _ _, h => .app (eqUpTo_rfl h.1) (eqUpTo_rfl h.2)
  | .lam _ _, h => .lam (eqUpTo_rfl h.1) (eqUpTo_rfl h.2)
  | .forallE _ _, h => .forallE (eqUpTo_rfl h.1) (eqUpTo_rfl h.2)

theorem levelsWF_instL' {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) : ∀ e : VExpr, LevelsWF U (e.instL ls)
  | .bvar _ => trivial
  | .sort _ => VLevel.WF.inst hls
  | .const _ _ => List.forall_mem_map.2 fun _ _ => VLevel.WF.inst hls
  | .app f a => ⟨levelsWF_instL' hls f, levelsWF_instL' hls a⟩
  | .lam A b => ⟨levelsWF_instL' hls A, levelsWF_instL' hls b⟩
  | .forallE A b => ⟨levelsWF_instL' hls A, levelsWF_instL' hls b⟩

theorem eqUpTo_instL {ls ls' : List VLevel} (hls : ∀ l ∈ ls, l.WF U) (hls' : ∀ l ∈ ls', l.WF U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') : ∀ e : VExpr, VEnv.EqUpToLevels U (e.instL ls) (e.instL ls')
  | .bvar _ => .bvar
  | .sort _ => .sort (VLevel.WF.inst hls) (VLevel.WF.inst hls') (VLevel.inst_congr (VLevel.equiv_def'.2 rfl) heq)
  | .const _ _ => .const (List.forall_mem_map.2 fun _ _ => VLevel.WF.inst hls)
      (List.forall_mem_map.2 fun _ _ => VLevel.WF.inst hls')
      (List.forall₂_map_left_iff.2 <| List.forall₂_map_right_iff.2 <|
        .rfl fun _ _ => VLevel.inst_congr (VLevel.equiv_def'.2 rfl) heq)
  | .app f a => .app (eqUpTo_instL hls hls' heq f) (eqUpTo_instL hls hls' heq a)
  | .lam A b => .lam (eqUpTo_instL hls hls' heq A) (eqUpTo_instL hls hls' heq b)
  | .forallE A b => .forallE (eqUpTo_instL hls hls' heq A) (eqUpTo_instL hls hls' heq b)

theorem eqUpTo_storeSide {ls ls' : List VLevel} (hls : ∀ l ∈ ls, l.WF U) (hls' : ∀ l ∈ ls', l.WF U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') {e : VExpr} (hw : LevelsWF U (storeSide ls e)) :
    VEnv.EqUpToLevels U (storeSide ls e) (storeSide ls' e) := by
  cases heq with
  | nil => exact eqUpTo_rfl hw
  | cons h t =>
    simp only [storeSide, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact eqUpTo_trans (eqUpTo_symm (eqUpToLevels_normLvE (LevelsWF.to_levelWF (levelsWF_instL' hls _))))
      (eqUpTo_trans (eqUpTo_instL hls hls' (.cons h t) _)
        (eqUpToLevels_normLvE (LevelsWF.to_levelWF (levelsWF_instL' hls' _))))

theorem eqUpTo_lamTel_body : ∀ {Cs Cs' : List VExpr} {b b' : VExpr}, Cs.length = Cs'.length →
    VEnv.EqUpToLevels U (lamTel Cs b) (lamTel Cs' b') → VEnv.EqUpToLevels U b b'
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, hl, h => by
    simp only [lamTel] at h
    cases h with
    | lam _ h2 => exact eqUpTo_lamTel_body (by simpa using hl) h2

theorem eqUpTo_instSeq : ∀ (as : List VExpr) {e e' : VExpr} {k : Nat}, VEnv.EqUpToLevels U e e' →
    (∀ a ∈ as, LevelsWF U a) → VEnv.EqUpToLevels U (instSeq e as k) (instSeq e' as k)
  | [], _, _, _, h, _ => h
  | a :: as, _, _, _, h, ha => by
    simp only [instSeq]
    exact eqUpTo_instSeq as (VEnv.EqUpToLevels.instN (eqUpTo_rfl (ha a (List.mem_cons_self ..))) h)
      fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-! ## ι reduction: `reduceRec` (majors paired at the constructor's spine) -/

section
variable {env : VEnv} {U : Nat}

theorem spine_replace (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {f : VExpr}
    (pre post : List VExpr) {a a' : VExpr} (hw : VExpr.WF env U Γ ((pre ++ a :: post).foldl .app f))
    (h : env.IsDefEqU U Γ a a') :
    env.IsDefEqU U Γ ((pre ++ a :: post).foldl .app f) ((pre ++ a' :: post).foldl .app f) := by
  obtain ⟨_, hargs⟩ := VExpr.WF.apps_inv hM hΓ hw
  refine IsDefEqU.apps_congr hM hΓ (by simp) hw (VEnv.IsDefEqU.refl (VExpr.WF.apps_inv hM hΓ hw).1) fun p hp => ?_
  rw [List.zip_append rfl] at hp
  simp only [List.zip_cons_cons, List.mem_append, List.mem_cons] at hp
  rcases hp with hp | rfl | hp
  · obtain ⟨x, y⟩ := p
    obtain rfl := mem_zip_self hp
    exact VEnv.IsDefEqU.refl (hargs x (by simp [(List.of_mem_zip hp).1]))
  · exact h
  · obtain ⟨x, y⟩ := p
    obtain rfl := mem_zip_self hp
    exact VEnv.IsDefEqU.refl (hargs x (by simp [(List.of_mem_zip hp).1]))



theorem apps_refl_congr (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {f g : VExpr} (xs : List VExpr)
    (hw : VExpr.WF env U Γ (xs.foldl .app f)) (h : env.IsDefEqU U Γ f g) :
    env.IsDefEqU U Γ (xs.foldl .app f) (xs.foldl .app g) :=
  IsDefEqU.apps_congr hM hΓ rfl hw h fun p hp => by
    obtain ⟨x, y⟩ := p
    obtain rfl := mem_zip_self hp
    exact VEnv.IsDefEqU.refl ((VExpr.WF.apps_inv hM hΓ hw).2 x (List.of_mem_zip hp).1)

theorem H_core (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {R R' X : VExpr} {pre post : List VExpr}
    {Mt : VExpr} (hRR : env.IsDefEqU U Γ R R') (hw : VExpr.WF env U Γ ((pre ++ Mt :: post).foldl .app R))
    (hX : (pre ++ [Mt]).foldl .app R' = X) :
    env.IsDefEqU U Γ ((pre ++ Mt :: post).foldl .app R) (post.foldl .app X) := by
  have e1 : (pre ++ Mt :: post).foldl .app R = post.foldl .app ((pre ++ [Mt]).foldl .app R) := by
    simp [List.foldl_append]
  rw [e1] at hw ⊢
  rw [← hX]
  have hw1 := (VExpr.WF.apps_inv hM hΓ hw).1
  exact apps_refl_congr hM hΓ post hw (apps_refl_congr hM hΓ (pre ++ [Mt]) hw1 hRR)

theorem pairs_core (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {f k k' a mL : VExpr}
    {pre pre' as₂ bs₂ : List VExpr} (hl : pre.length = pre'.length) (hl2 : as₂.length = bs₂.length)
    (hw : VExpr.WF env U Γ ((pre ++ [a]).foldl .app f)) (ha : a = as₂.foldl .app k) (hmL : mL = bs₂.foldl .app k')
    (hpre : ∀ p ∈ pre.zip pre', env.IsDefEqU U Γ p.1 p.2) (hk : env.IsDefEqU U Γ k k')
    (hkps : ∀ p ∈ as₂.zip bs₂, env.IsDefEqU U Γ p.1 p.2) :
    env.IsDefEqU U Γ ((pre ++ [a]).foldl .app f) ((pre' ++ [mL]).foldl .app f) := by
  obtain ⟨hf, hargs⟩ := VExpr.WF.apps_inv hM hΓ hw
  have haw : VExpr.WF env U Γ a := hargs a (by simp)
  have hmaj : env.IsDefEqU U Γ a mL := by
    rw [hmL]; rw [ha] at haw ⊢
    exact IsDefEqU.apps_congr hM hΓ hl2 haw hk hkps
  refine IsDefEqU.apps_congr hM hΓ (by simp [hl]) hw (VEnv.IsDefEqU.refl hf) fun p hp => ?_
  rw [List.zip_append hl] at hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hpre p hp
  · exact hmaj

theorem iota_core (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {df : VDefEq} {ls : List VLevel}
    (hd : env.defeqs df) (hD : Det env df.uvars (lamSplit df.lhs).1 (lamSplit df.lhs).2)
    (hls : ∀ l ∈ ls, l.WF U) (hn : ls.length = df.uvars)
    {Ds : List VExpr} {b : VExpr} (hfl : storeSide ls df.lhs = lamTel Ds b) (hnl : ∀ A c, b ≠ .lam A c)
    {as rest : List VExpr} (hlD : Ds.length = as.length)
    (hw : VExpr.WF env U Γ (rest.foldl .app (instSeq b as 0))) :
    env.IsDefEqU U Γ (rest.foldl .app (instSeq b as 0)) ((as ++ rest).foldl .app (storeSide ls df.rhs)) := by
  obtain ⟨hDs, hb⟩ : Ds = (lamSplit df.lhs).1.map (storeSide ls) ∧ b = storeSide ls (lamSplit df.lhs).2 :=
    lamTel_eq_nonlam (Cs := (lamSplit df.lhs).1.map (storeSide ls)) (c := storeSide ls (lamSplit df.lhs).2)
      (by rw [← storeSide_lamTel, lamTel_lamSplit]; exact hfl.symm) hnl (storeSide_nonlam ls (lamSplit_nonlam df.lhs))
  obtain ⟨hLb, hrest⟩ := VExpr.WF.apps_inv hM hΓ hw
  have hl : as.length = (lamSplit df.lhs).1.length := by
    have := congrArg List.length hDs; simp at this; omega
  have hseq : seqB ((lamSplit df.lhs).1.map (storeSide ls)) (storeSide ls (lamSplit df.lhs).2) as = instSeq b as 0 := by
    rw [hb]; exact seqB_eq_instSeq (by simp [hl])
  have hX := storeSide_apps_wf hM hΓ hd hD hls hn hl (by rw [hseq]; exact hLb)
  rw [hfl] at hX
  have b1 : BetaStar ((as ++ []).foldl .app (lamTel Ds b)) (instSeq b as 0) :=
    by simpa using betaStar_lamTel as (rest := []) (e := instSeq b as 0) hlD (.refl _)
  have hd1 := IsDefEqU.betaStar hM hΓ b1 (by simpa using hX)
  have hcg : env.IsDefEqU U Γ (rest.foldl .app (instSeq b as 0)) (rest.foldl .app (as.foldl .app (lamTel Ds b))) :=
    IsDefEqU.apps_congr hM hΓ rfl hw (by simpa using hd1.symm) fun p hp => by
      obtain ⟨x, y⟩ := p
      obtain rfl := mem_zip_self hp
      exact VEnv.IsDefEqU.refl (hrest x (List.of_mem_zip hp).1)
  obtain ⟨T, hxy⟩ := storeSide_defeq hM.ordered hd hls hn
  rw [hfl] at hxy
  obtain ⟨T1, hT1⟩ := hX
  have h2 := apps_defeq_of_closed hM hΓ hxy hT1
  have hw2 := IsDefEqU.wf_right hcg
  have hcg2 : env.IsDefEqU U Γ (rest.foldl .app (as.foldl .app (lamTel Ds b)))
      (rest.foldl .app (as.foldl .app (storeSide ls df.rhs))) :=
    IsDefEqU.apps_congr hM hΓ rfl hw2 ⟨_, h2⟩ fun p hp => by
      obtain ⟨x, y⟩ := p
      obtain rfl := mem_zip_self hp
      exact VEnv.IsDefEqU.refl ((VExpr.WF.apps_inv hM hΓ hw2).2 x (List.of_mem_zip hp).1)
  rw [List.foldl_append]
  exact IsDefEqU.trans hM hΓ hcg hcg2

open Soulgem.SpecK.NatOps (lnorm) in
theorem const_lnorm_defeq (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {nm : Name} {ls : List VLevel}
    {args : List VExpr} (hw : VExpr.WF env U Γ (args.foldl .app (.const nm ls))) :
    env.IsDefEqU U Γ (.const nm ls) (.const nm (ls.map lnorm)) := by
  have hwa := VExpr.WF.apps_inv hM hΓ hw
  obtain ⟨ci, hci, hls, hlen⟩ := hwa.1.const_inv hM.ordered hΓ
  have hls' : ∀ l ∈ ls.map lnorm, l.WF U := by
    intro l hl'; obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl'; exact lnorm_wf (hls l0 h0)
  exact ⟨_, .constDF hci hls hls' hlen (forall₂_lnorm ls)⟩

theorem H_from_maj (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {R R' X Mt : VExpr}
    {Tas : List VExpr} {m : Nat} (hmaj : env.IsDefEqU U Γ (Tas.foldl .app R) ((Tas.take m ++ Mt :: Tas.drop (m + 1)).foldl .app R))
    (hRR : env.IsDefEqU U Γ R R') (hX : (Tas.take m ++ [Mt]).foldl .app R' = X) :
    env.IsDefEqU U Γ (Tas.foldl .app R) ((Tas.drop (m + 1)).foldl .app X) :=
  IsDefEqU.trans hM hΓ hmaj (H_core hM hΓ hRR (IsDefEqU.wf_right hmaj) hX)

theorem zip_getLast {α β : Type} {as : List α} {bs : List β} {a : α} {b : β} (hl : as.length = bs.length)
    (h : (as.zip bs).getLast? = some (a, b)) :
    ∃ pre pre', as = pre ++ [a] ∧ bs = pre' ++ [b] ∧ pre.length = pre'.length ∧ (as.zip bs).dropLast = pre.zip pre' := by
  rcases List.eq_nil_or_concat as with rfl | ⟨pre, x, rfl⟩
  · simp at h
  rcases List.eq_nil_or_concat bs with rfl | ⟨pre', y, rfl⟩
  · simp at hl
  simp only [List.concat_eq_append] at hl h ⊢
  have hl' : pre.length = pre'.length := by simpa using hl
  rw [List.zip_append hl'] at h ⊢
  simp only [List.zip_cons_cons, List.zip_nil_right, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨pre, pre', rfl, rfl, hl', by simp⟩

theorem B_core (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {R R' fT kT k'T X LbT Mt : VExpr}
    {Tas pre pre' as₂ bs₂ : List VExpr} {m : Nat} {aT mLT : VExpr}
    (hmaj : env.IsDefEqU U Γ (Tas.foldl .app R) ((Tas.take m ++ Mt :: Tas.drop (m + 1)).foldl .app R))
    (hRR : env.IsDefEqU U Γ R R') (hX : (Tas.take m ++ [Mt]).foldl .app R' = X)
    (hXs : X = (pre ++ [aT]).foldl .app fT) (hLb : LbT = (pre' ++ [mLT]).foldl .app fT)
    (hl : pre.length = pre'.length) (hl2 : as₂.length = bs₂.length)
    (ha : aT = as₂.foldl .app kT) (hmL : mLT = bs₂.foldl .app k'T)
    (hpre : ∀ p ∈ pre.zip pre', env.IsDefEqU U Γ p.1 p.2) (hk : env.IsDefEqU U Γ kT k'T)
    (hkps : ∀ p ∈ as₂.zip bs₂, env.IsDefEqU U Γ p.1 p.2) :
    env.IsDefEqU U Γ (Tas.foldl .app R) ((Tas.drop (m + 1)).foldl .app LbT) := by
  have h1 := H_from_maj hM hΓ hmaj hRR hX
  have hwX := IsDefEqU.wf_right h1
  have hwX' := (VExpr.WF.apps_inv hM hΓ hwX).1
  rw [hXs] at hwX'
  have h2 := pairs_core hM hΓ hl hl2 hwX' ha hmL hpre hk hkps
  rw [← hXs, ← hLb] at h2
  exact IsDefEqU.trans hM hΓ h1 (apps_refl_congr hM hΓ _ hwX h2)

theorem ok_checkLoop {cx : Cx} {n : Nat} (ih : ChecksOK env U cx n) {st₀ : St} {c : Nat} (hS : StOK env U st₀)
    (hx : CxOK env cx st₀) (ex : List Nat) (qs : List (Nat × Nat))
    (hb : ∀ p ∈ qs, p.1 < st₀.s.size ∧ p.2 < st₀.s.size) :
    Ok env U (forIn qs PUnit.unit fun x __s => if (x.fst != x.snd && !ex.contains x.snd) = true then do
        let _ ← M.check cx n c x.snd
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : M PUnit) st₀
      (fun _ st' => st₀.Ext st' ∧ ∀ p ∈ qs, p.1 ≠ p.2 → p.2 ∉ ex → ∃ t, CheckQ env U p.2 t st') := by
  let P : List (Nat × Nat) → PUnit → St → Prop := fun rem _ st' => st₀.Ext st' ∧
    (∀ p ∈ rem, p.1 < st'.s.size ∧ p.2 < st'.s.size) ∧
    (∀ p ∈ qs, p ∉ rem → p.1 ≠ p.2 → p.2 ∉ ex → ∃ t, CheckQ env U p.2 t st')
  refine ok_weaken (P := fun _ st' => P [] PUnit.unit st') (ok_forIn P ?_ qs PUnit.unit st₀ hS
    ⟨St.Ext.refl _, hb, fun p hp hn => absurd hp hn⟩) fun _ st' _ _ hP =>
      ⟨hP.1, fun p hp hne hex => hP.2.2 p hp (by simp) hne hex⟩
  intro a as b st hS' ⟨hE, hbd, hch⟩
  obtain ⟨a1, a2⟩ := a
  dsimp only
  have hmem : (a1, a2) ∈ (a1, a2) :: as := List.mem_cons_self ..
  have hn' : ∀ p, p ≠ (a1, a2) → p ∉ as → p ∉ (a1, a2) :: as := fun p hpa hpn h => by
    rcases List.mem_cons.1 h with h | h
    · exact hpa h
    · exact hpn h
  split
  · refine ok_bind _ (ih.check c a2 st hS' (hx.ext hE) (hbd _ hmem).2) fun t st' hS'' hE' hq => ?_
    refine ok_pure _ hS'' ⟨(), rfl, hE.trans hE', fun p hp => ?_, fun p hp hpn hne' hex' => ?_⟩
    · exact ⟨hE'.lt (hbd p (List.mem_cons_of_mem _ hp)).1, hE'.lt (hbd p (List.mem_cons_of_mem _ hp)).2⟩
    · by_cases hpa : p = (a1, a2)
      · subst hpa; exact ⟨t, hq⟩
      · obtain ⟨t, ht⟩ := hch p hp (hn' p hpa hpn) hne' hex'
        exact ⟨t, ht.ext hS' hE' (hE.lt (hb p hp).2)⟩
  · rename_i hne
    refine ok_pure _ hS' ⟨(), rfl, hE, fun p hp => hbd p (List.mem_cons_of_mem _ hp),
      fun p hp hpn hne' hex' => ?_⟩
    by_cases hpa : p = (a1, a2)
    · subst hpa; exact absurd (by simpa [hex'] using hne) hne'
    · exact hch p hp (hn' p hpa hpn) hne' hex'

theorem ok_isCtorAux {st : St} {x : Nat} {rules : List (Name × Nat × Nat)} (hS : StOK env U st) (hx : x < st.s.size) :
    Ok env U (do
      let __x ← M.spine x
      match __x with
        | (h, _) => do
          let __do_lift ← M.node h
          match __do_lift with
            | Node.const k _ => pure (rules.any fun x => x.fst == k)
            | _ => pure false : M Bool) st (fun _ _ => True) := by
  refine ok_bind _ (ok_spine hS hx) fun p st₁ hS₁ hE₁ hp => ?_
  obtain ⟨h, args⟩ := p
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ _ => ?_
  split
  · exact ok_pure _ hS₂ trivial
  · exact ok_pure _ hS₂ trivial

/-! ### A structure recursor's major constructor parameters, by typing -/

/-- `X` is `S` applied to the variables `#(d-1), …, #(d-np)`, then any arguments (levels unread). -/
def HeadVars (S : Name) (np d : Nat) (X : VExpr) : Prop :=
  np ≤ d ∧ ∃ L rest, X = ((varsL d).take np ++ rest).foldl .app (.const S L)

/-- A recursor type binding its `d+1`-th variable (the major) at `S` applied to the first `np` variables. -/
def RecMajShape (S : Name) (np d : Nat) (T : VExpr) : Prop :=
  ∃ Bs D B, T = forallTel Bs (.forallE D B) ∧ Bs.length = d ∧ HeadVars S np d D

/-- A constructor type of `d` binders ending in `S` applied to the first `np` variables. -/
def CtorResShape (S : Name) (np d : Nat) (T : VExpr) : Prop :=
  ∃ Cs R, T = forallTel Cs R ∧ Cs.length = d ∧ HeadVars S np d R

theorem normLvE_apps_const_inv {S : Name} {L : List VLevel} : ∀ (n : Nat) (ys : List VExpr) (X : VExpr),
    ys.length = n → normLvE X = ys.foldl .app (.const S L) →
    ∃ (xs : List VExpr) (L' : List VLevel), X = xs.foldl .app (.const S L') ∧ xs.map normLvE = ys := by
  intro n
  induction n with
  | zero =>
    intro ys X hl h
    rw [List.length_eq_zero_iff.1 hl] at h ⊢
    cases X with
    | const c us =>
      simp only [normLvE, List.foldl_nil, VExpr.const.injEq] at h
      exact ⟨[], us, by rw [h.1]; rfl, rfl⟩
    | _ => simp [normLvE] at h
  | succ n ih =>
    intro ys X hl h
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y, rfl⟩
    · simp at hl
    simp only [List.concat_eq_append] at hl h ⊢
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases X with
    | app f a =>
      simp only [normLvE, VExpr.app.injEq] at h
      obtain ⟨xs, L', rfl, hxs⟩ := ih ys' f hl h.1
      exact ⟨xs ++ [a], L', by simp, by simp [hxs, h.2]⟩
    | _ => simp [normLvE] at h

theorem normLvE_eq_bvar {x : VExpr} {i : Nat} (h : normLvE x = .bvar i) : x = .bvar i := by
  cases x <;> simp [normLvE] at h ⊢
  exact h

theorem mem_varsL_bvar : ∀ {n : Nat} {v : VExpr}, v ∈ varsL n → ∃ i, v = .bvar i
  | 0, _, h => nomatch h
  | n + 1, v, h => by
    simp only [varsL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, rfl⟩
    · exact mem_varsL_bvar h

theorem map_normLvE_bvars : ∀ {xs vs : List VExpr}, (∀ v ∈ vs, ∃ i, v = .bvar i) → xs.map normLvE = vs → xs = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, v :: vs, hv, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨i, rfl⟩ := hv v (List.mem_cons_self ..)
    rw [normLvE_eq_bvar h.1, map_normLvE_bvars (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2]

theorem HeadVars.of_normLvE {S : Name} {np d : Nat} {X : VExpr} (h : HeadVars S np d (normLvE X)) :
    HeadVars S np d X := by
  obtain ⟨hnp, L, rest, he⟩ := h
  obtain ⟨xs, L', rfl, hxs⟩ := normLvE_apps_const_inv _ _ X rfl he
  have hl : ((varsL d).take np).length = np := by simp [varsL_length]; omega
  have h1 : (xs.take np).map normLvE = (varsL d).take np := by
    rw [List.map_take, hxs, List.take_left' hl]
  refine ⟨hnp, L', xs.drop np, ?_⟩
  rw [← map_normLvE_bvars (fun v hv => mem_varsL_bvar (List.mem_of_mem_take hv)) h1, List.take_append_drop]

theorem normLvE_forallTel_inv : ∀ (Bs : List VExpr) (X Y : VExpr), normLvE X = forallTel Bs Y →
    ∃ Bs' Y', X = forallTel Bs' Y' ∧ Bs'.length = Bs.length ∧ normLvE Y' = Y
  | [], X, _, h => ⟨[], X, rfl, rfl, h⟩
  | _ :: Bs, X, Y, h => by
    cases X with
    | forallE A b =>
      simp only [normLvE, forallTel, VExpr.forallE.injEq] at h
      obtain ⟨Bs', Y', rfl, hl, hY⟩ := normLvE_forallTel_inv Bs b Y h.2
      exact ⟨A :: Bs', Y', rfl, by simp [hl], hY⟩
    | _ => simp [normLvE, forallTel] at h

theorem RecMajShape.of_normLvE {S : Name} {np d : Nat} {T : VExpr} (h : RecMajShape S np d (normLvE T)) :
    RecMajShape S np d T := by
  obtain ⟨Bs, D, B, he, hl, hD⟩ := h
  obtain ⟨Bs', Y, rfl, hl', hY⟩ := normLvE_forallTel_inv Bs T _ he
  cases Y with
  | forallE A b =>
    simp only [normLvE, VExpr.forallE.injEq] at hY
    exact ⟨Bs', A, b, rfl, by omega, HeadVars.of_normLvE (hY.1 ▸ hD)⟩
  | _ => simp [normLvE] at hY

theorem CtorResShape.of_normLvE {S : Name} {np d : Nat} {T : VExpr} (h : CtorResShape S np d (normLvE T)) :
    CtorResShape S np d T := by
  obtain ⟨Cs, R, he, hl, hR⟩ := h
  obtain ⟨Cs', R', rfl, hl', hY⟩ := normLvE_forallTel_inv Cs T _ he
  exact ⟨Cs', R', rfl, by omega, HeadVars.of_normLvE (hY ▸ hR)⟩

theorem varsL_instL (ls : List VLevel) : ∀ n, (varsL n).map (VExpr.instL ls) = varsL n
  | 0 => rfl
  | n + 1 => by simp only [varsL, List.map_cons, varsL_instL ls n]; rfl

theorem HeadVars.instL {S : Name} {np d : Nat} {X : VExpr} (ls : List VLevel) (h : HeadVars S np d X) :
    HeadVars S np d (X.instL ls) := by
  obtain ⟨hnp, L, rest, rfl⟩ := h
  refine ⟨hnp, L.map (·.inst ls), rest.map (VExpr.instL ls), ?_⟩
  rw [apps_instL, List.map_append, List.map_take, varsL_instL]; rfl

theorem RecMajShape.instL {S : Name} {np d : Nat} {T : VExpr} (ls : List VLevel) (h : RecMajShape S np d T) :
    RecMajShape S np d (T.instL ls) := by
  obtain ⟨Bs, D, B, rfl, hl, hD⟩ := h
  exact ⟨Bs.map (VExpr.instL ls), D.instL ls, B.instL ls, by rw [forallTel_instL]; rfl, by simp [hl], hD.instL ls⟩

theorem CtorResShape.instL {S : Name} {np d : Nat} {T : VExpr} (ls : List VLevel) (h : CtorResShape S np d T) :
    CtorResShape S np d (T.instL ls) := by
  obtain ⟨Cs, R, rfl, hl, hR⟩ := h
  exact ⟨Cs.map (VExpr.instL ls), R.instL ls, forallTel_instL ls Cs R, by simp [hl], hR.instL ls⟩

theorem forallTel_snoc : ∀ (Bs : List VExpr) (D B : VExpr), forallTel Bs (.forallE D B) = forallTel (Bs ++ [D]) B
  | [], _, _ => rfl
  | C :: Bs, D, B => by simp only [forallTel, List.cons_append, forallTel_snoc Bs D B]

theorem instSeq_apps (xs : List VExpr) (k : Nat) : ∀ (as : List VExpr) (h : VExpr),
    instSeq (as.foldl .app h) xs k = (as.map (instSeq · xs k)).foldl .app (instSeq h xs k)
  | [], _ => rfl
  | a :: as, h => by simp only [List.foldl_cons, List.map_cons]; rw [instSeq_apps xs k as (.app h a), instSeq_app]

theorem varsL_instSeq : ∀ as : List VExpr, (varsL as.length).map (instSeq · as 0) = as
  | [] => rfl
  | a :: as => by
    have e : ∀ x : VExpr, instSeq x (a :: as) 0 = instSeq (x.inst a as.length) as 0 := fun x => by
      simp [instSeq]
    simp only [List.length_cons, varsL, List.map_cons, e]
    congr 1
    · rw [bvar_inst_self, show as.length = 0 + as.length by omega, instSeq_liftN as a 0, VExpr.liftN_zero]
    · have h2 := congrArg (List.map (instSeq · as 0)) (varsL_inst a (k := as.length) (Nat.le_refl as.length))
      rw [List.map_map, varsL_instSeq as] at h2
      exact h2

theorem HeadVars.eval {S : Name} {np : Nat} {X : VExpr} {as : List VExpr} (h : HeadVars S np as.length X) :
    ∃ L rest, instSeq X as 0 = (as.take np ++ rest).foldl .app (.const S L) := by
  obtain ⟨-, L, rest, rfl⟩ := h
  refine ⟨L, rest.map (instSeq · as 0), ?_⟩
  rw [instSeq_apps, instSeq_closed as (e := .const S L) trivial, List.map_append, List.map_take, varsL_instSeq]

theorem apps_hasType_seqB (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {Cs as : List VExpr} {f R : VExpr}, env.HasType U Γ f (forallTel Cs R) → as.length = Cs.length →
      VExpr.WF env U Γ (as.foldl .app f) → env.HasType U Γ (as.foldl .app f) (seqB Cs R as)
  | [], [], _, _, hf, _, _ => hf
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | C :: Cs, a :: as, f, R, hf, hl, hw => by
    have hfa : VExpr.WF env U Γ (.app f a) := (VExpr.WF.apps_inv hM hΓ (as := as) hw).1
    obtain ⟨_, _, hfT, haT⟩ := VExpr.WF.app_inv hM.ordered hΓ hfa
    obtain ⟨_, hTT⟩ := hM.uniq hΓ hf hfT
    obtain ⟨⟨_, hAA⟩, _⟩ := hM.forallE_inv hΓ ⟨_, hTT⟩
    have h1 : env.HasType U Γ (.app f a) ((forallTel Cs R).inst a) := .appDF hf (.defeqDF hAA.symm haT)
    rw [forallTel_inst0] at h1
    exact apps_hasType_seqB hM hΓ (Cs := instTel a Cs) (as := as) (f := .app f a) (R := R.inst a Cs.length) h1
      (by simpa [instTel_length] using hl) hw

theorem forall₂_of_append {α β : Type} {R : α → β → Prop} : ∀ {a1 : List α} {a2 : List β} {b1 : List α}
    {b2 : List β}, a1.length = a2.length → List.Forall₂ R (a1 ++ b1) (a2 ++ b2) → List.Forall₂ R a1 a2
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, _, hl, .cons h t => .cons h (forall₂_of_append (by simpa using hl) t)

theorem take_zip' {α β : Type} (l : List α) (l' : List β) (i : Nat) : (l.zip l').take i = (l.take i).zip (l'.take i) := by
  rw [List.zip_eq_zipWith, List.take_zipWith, ← List.zip_eq_zipWith]

theorem params_defeq_of_typed (hM : MetaK env) {S : Name} (hI : InjAt env S) {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) {r kn : Name} {Lr Lk : List VLevel} {cr ck : VConstant}
    (hcr : env.constants r = some cr) (hck : env.constants kn = some ck) {np : Nat} {qs ms : List VExpr}
    (hR : RecMajShape S np qs.length cr.type) (hK : CtorResShape S np ms.length ck.type)
    (hw : VExpr.WF env U Γ ((qs ++ [ms.foldl VExpr.app (VExpr.const kn Lk)]).foldl VExpr.app (VExpr.const r Lr))) :
    List.Forall₂ (env.IsDefEqU U Γ) (ms.take np) (qs.take np) := by
  have hwa := VExpr.WF.apps_inv hM hΓ hw
  obtain ⟨cr', hcr', hLr, hlenr⟩ := hwa.1.const_inv hM.ordered hΓ
  rw [hcr] at hcr'
  cases hcr'
  obtain ⟨Bs, D, B, hT, hBl, hD⟩ := hR.instL Lr
  have hfr : env.HasType U Γ (.const r Lr) (forallTel (Bs ++ [D]) B) := by
    rw [← forallTel_snoc, ← hT]; exact .const hcr hLr hlenr
  have hdom : domAt (forallTel (Bs ++ [D]) B) qs = some (instSeq D qs 0) := by
    have := domAt_forallTel (Cs := Bs ++ [D]) (as := qs ++ [ms.foldl .app (.const kn Lk)]) (B := B)
      (i := qs.length) (by simp [hBl]) (by simp)
    rw [List.take_left, ← hBl, domTel_append_last (by omega), seqB_eq_instSeq (by omega)] at this
    exact this
  have hM1 := spine_arg_typed hM hΓ hfr hdom hw
  have hwM : VExpr.WF env U Γ (ms.foldl .app (.const kn Lk)) := hwa.2 _ (by simp)
  obtain ⟨ck', hck', hLk, hlenk⟩ := (VExpr.WF.apps_inv hM hΓ hwM).1.const_inv hM.ordered hΓ
  rw [hck] at hck'
  cases hck'
  obtain ⟨Cs, R, hT2, hCl, hR2⟩ := hK.instL Lk
  have hfk : env.HasType U Γ (.const kn Lk) (forallTel Cs R) := by rw [← hT2]; exact .const hck hLk hlenk
  have hM2 := apps_hasType_seqB hM hΓ hfk hCl.symm hwM
  rw [seqB_eq_instSeq hCl.symm] at hM2
  obtain ⟨L1, rest1, e1⟩ := hD.eval
  obtain ⟨L2, rest2, e2⟩ := hR2.eval
  rw [e1] at hM1
  rw [e2] at hM2
  obtain ⟨_, hTT⟩ := hM.uniq hΓ hM2 hM1
  have hnq : np ≤ qs.length := hD.1
  have hnm : np ≤ ms.length := hR2.1
  exact forall₂_of_append (by simp; omega) (hI hΓ hTT)

/-! The store-side reading of `paramsSkip`. -/

end

end Sgcheck.U
