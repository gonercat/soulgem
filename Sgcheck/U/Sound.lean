import Sgcheck.U.Inst

/-! # Soundness of the untyped checker: the move-by-move obligations

Every function of the mutual block (`Check.lean`) gets a postcondition `…Q`, stated for the context `c` under any
outer binders `Δ` (`Γx`). The quantifier over `Δ` is what makes `ctxFor` sound without a strengthening lemma: a
question about a closed term is asked in the empty context, and its answer, proved for every `Δ`, covers the context
it came from. Postconditions read only `CxOK` and `StOK`, which do not mention `Δ`, so one successful run serves every
context it is later reused in (the caches).

The obligations are listed in the order of `Check.lean`; `checksOK` is the one induction on the structural fuel
that combines them, and `checkValue_sound` (the end of this file) follows from it. The hypothesis is
`PiInjK` (through `MetaK env`), never an axiom.

Two obligations are not moves of the algorithm and are stated on their own:
* `storeSide_defeq` and `apps_defeq_of_closed`: the store's instance of an equation of `env` (δ, ι, η), applied to
  arguments, equates its two sides once the left application is well typed. The untyped algorithm never types the
  arguments; for ι, `storeSide_apps_wf` (Inst.lean) derives that typing from the typing of the reduct the
  checker compares with the term, for every rule `detB` accepts. This is the one place where Spec_K's rule shapes
  enter.
* store terms keep levels in `lnorm` form, so a term and its image agree up to `EqUpToLevels` (Strong.lean,
  `IsDefEq.eqUpToLevels` under `Ordered`). -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem

/-- `st'` extends `st`: the store and the context table only grow, the numeral ids stay. -/
structure St.Ext (st st' : St) : Prop where
  store : st.s.Le st'.s
  cxSize : st.cx.size ≤ st'.cx.size
  cx : ∀ c, c < st.cx.size → st'.cx[c]? = st.cx[c]?
  zero : st'.zero = st.zero
  succ : st'.succ = st.succ
  btrue : st'.btrue = st.btrue
  dbl : st'.dbl = st.dbl

/-- A successful run of `m` from `st` keeps the state's meaning and extends it, and meets `Q`. -/
def Ok (env : VEnv) (U : Nat) {α : Type} (m : M α) (st : St) (Q : α → St → Prop) : Prop :=
  ∀ a st', m st = .ok a st' → StOK env U st' ∧ st.Ext st' ∧ Q a st'

/-! ## The Ok calculus and the state's growth -/

theorem St.Ext.refl (st : St) : st.Ext st := ⟨Store.Le.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem St.Ext.lt {st st' : St} (h : st.Ext st') {i : Nat} (hi : i < st.s.size) : i < st'.s.size :=
  Nat.lt_of_lt_of_le hi h.store.size

theorem St.Ext.clt {st st' : St} (h : st.Ext st') {c : Nat} (hc : c < st.cx.size) : c < st'.cx.size :=
  Nat.lt_of_lt_of_le hc h.cxSize

theorem St.Ext.trans {a b c : St} (h₁ : a.Ext b) (h₂ : b.Ext c) : a.Ext c :=
  ⟨h₁.store.trans h₂.store, Nat.le_trans h₁.cxSize h₂.cxSize,
    fun i hi => (h₂.cx i (Nat.lt_of_lt_of_le hi h₁.cxSize)).trans (h₁.cx i hi),
    h₂.zero.trans h₁.zero, h₂.succ.trans h₁.succ, h₂.btrue.trans h₁.btrue, h₂.dbl.trans h₁.dbl⟩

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

/-- A context of the table means the same terms after the state grows. -/
theorem ctxOf_ext {st st' : St} (hS : StOK env U st) (h : st.Ext st') :
    ∀ c, c < st.cx.size → ctxOf st'.cx st'.s c = ctxOf st.cx st.s c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc
    cases c with
    | zero => rw [ctxOf.eq_def, ctxOf.eq_def (cs := st.cx)]
    | succ k =>
      rw [ctxOf.eq_def, ctxOf.eq_def (cs := st.cx), h.cx _ hc]
      cases hk : st.cx[k + 1]? with
      | none => rfl
      | some q =>
        obtain ⟨A, p⟩ := q
        obtain ⟨hA, hp⟩ := hS.ctx hk (Nat.succ_pos _)
        simp only [hp, ite_true]
        rw [h.store.tm A hA, ih p hp (Nat.lt_trans hp hc)]

theorem Γx_ext {st st' : St} (hS : StOK env U st) (h : st.Ext st') {c : Nat} (hc : c < st.cx.size)
    (Δ : List VExpr) : Γx st' c Δ = Γx st c Δ := by
  simp only [Γx, ctxOf_ext hS h c hc]

/-! ### Embeddings (Meta.lean): a meaning holds in every context its own embeds into (`Ctx.Lift'`) -/

theorem lift'_foldl_app (l : Lift) : ∀ (as : List VExpr) (f : VExpr),
    (as.foldl .app f).lift' l = (as.map (·.lift' l)).foldl .app (f.lift' l)
  | [], _ => rfl
  | a :: as, f => lift'_foldl_app l as (.app f a)

/-- Entries `Ξ` pushed on top of `Γ` embed `Γ` by `j = Ξ.length` skips; a term is carried by `liftN j · 0`. -/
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

/-- Substitution at depth `k` commutes with an embedding pushed under `k` binders. -/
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

/-- A body closed over its telescope: the embedding acts on the arguments only. -/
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

/-- The computing context itself (`l = .refl`): the meanings at the context the question was computed in. -/
theorem RedQ.base {st : St} {c e r : Nat} (h : RedQ env U c e r st) (Δ : List VExpr)
    (hΓ : OnCtx (Γx st c Δ) (env.IsType U)) (hw : VExpr.WF env U (Γx st c Δ) (st.s.tm e)) :
    env.IsDefEqU U (Γx st c Δ) (st.s.tm e) (st.s.tm r) := by
  simpa only [VExpr.lift'_refl] using h.2 Δ .refl _ .refl hΓ (by simpa only [VExpr.lift'_refl] using hw)

theorem InferQ.base {st : St} {c e t : Nat} (h : InferQ env U c e t st) (Δ : List VExpr)
    (hΓ : OnCtx (Γx st c Δ) (env.IsType U)) (hw : VExpr.WF env U (Γx st c Δ) (st.s.tm e)) :
    env.HasType U (Γx st c Δ) (st.s.tm e) (st.s.tm t) := by
  simpa only [VExpr.lift'_refl] using h.2 Δ .refl _ .refl hΓ (by simpa only [VExpr.lift'_refl] using hw)

theorem CheckQ.base {st : St} {c e t : Nat} (h : CheckQ env U c e t st) (Δ : List VExpr)
    (hΓ : OnCtx (Γx st c Δ) (env.IsType U)) (hl : LevelsWF U (st.s.tm e)) :
    env.HasType U (Γx st c Δ) (st.s.tm e) (st.s.tm t) := by
  simpa only [VExpr.lift'_refl] using h.2 Δ .refl _ .refl hΓ hl

theorem EqQ.base {st : St} {c t s : Nat} (h : EqQ env U c t s true st) (Δ : List VExpr)
    (hΓ : OnCtx (Γx st c Δ) (env.IsType U)) (hwt : VExpr.WF env U (Γx st c Δ) (st.s.tm t))
    (hws : VExpr.WF env U (Γx st c Δ) (st.s.tm s)) : env.IsDefEqU U (Γx st c Δ) (st.s.tm t) (st.s.tm s) := by
  simpa only [VExpr.lift'_refl] using h rfl Δ .refl _ .refl hΓ (by simpa only [VExpr.lift'_refl] using hwt)
    (by simpa only [VExpr.lift'_refl] using hws)

/-! Each postcondition, stated about a context of the table and ids of the store, survives the state's growth. -/

theorem RedQ.ext {st st' : St} {c e r : Nat} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (he : e < st.s.size) (hq : RedQ env U c e r st) : RedQ env U c e r st' := by
  obtain ⟨hr, hq⟩ := hq
  refine ⟨Nat.lt_of_lt_of_le hr h.store.size, fun Δ => ?_⟩
  rw [Γx_ext hS h hc, h.store.tm e he, h.store.tm r hr]; exact hq Δ

theorem InferQ.ext {st st' : St} {c e t : Nat} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (he : e < st.s.size) (hq : InferQ env U c e t st) : InferQ env U c e t st' := by
  obtain ⟨ht, hq⟩ := hq
  refine ⟨Nat.lt_of_lt_of_le ht h.store.size, fun Δ => ?_⟩
  rw [Γx_ext hS h hc, h.store.tm e he, h.store.tm t ht]; exact hq Δ

theorem CheckQ.ext {st st' : St} {c e t : Nat} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (he : e < st.s.size) (hq : CheckQ env U c e t st) : CheckQ env U c e t st' := by
  obtain ⟨ht, hq⟩ := hq
  refine ⟨Nat.lt_of_lt_of_le ht h.store.size, fun Δ => ?_⟩
  rw [Γx_ext hS h hc, h.store.tm e he, h.store.tm t ht]; exact hq Δ

theorem EqQ.ext {st st' : St} {c t s : Nat} {b : Bool} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (ht : t < st.s.size) (hs : s < st.s.size) (hq : EqQ env U c t s b st) : EqQ env U c t s b st' := by
  intro hb Δ
  rw [Γx_ext hS h hc, h.store.tm t ht, h.store.tm s hs]; exact hq hb Δ

/-- The literal facts, once the `lit` family is offered (the checker reads literals only then). -/
theorem CxOK.litF {cx : Cx} {st : St} (hx : CxOK env cx st) (h : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true) :
    Soulgem.SpecK.NatOps.LitFacts env := hx.fams Soulgem.SpecK.NatOps.NumFam.lit (List.contains_iff_mem.1 h)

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
    (hctx : ∀ {c A p}, st'.cx[c]? = some (A, p) → 0 < c → A < st'.s.size ∧ p < c)
    (hwc : st'.wc = st.wc) (hwh : st'.wh = st.wh) (hinf : st'.inf = st.inf) (hchk : st'.chk = st.chk)
    (heqv : st'.eqv = st.eqv) (hil : st'.il = st.il) (hlm : LiftMemoOK st'.s st'.lm) : StOK env U st' where
  store := hinv
  cx0 := Nat.lt_of_lt_of_le hS.cx0 h.cxSize
  ctx := hctx
  wc hr := by
    rw [hwc] at hr; obtain ⟨hc, he, hq⟩ := hS.wc hr
    exact ⟨Nat.lt_of_lt_of_le hc h.cxSize, Nat.lt_of_lt_of_le he h.store.size, hq.ext hS h hc he⟩
  wh hr := by
    rw [hwh] at hr; obtain ⟨hc, he, hq⟩ := hS.wh hr
    exact ⟨Nat.lt_of_lt_of_le hc h.cxSize, Nat.lt_of_lt_of_le he h.store.size, hq.ext hS h hc he⟩
  inf hr := by
    rw [hinf] at hr; obtain ⟨hc, he, hq⟩ := hS.inf hr
    exact ⟨Nat.lt_of_lt_of_le hc h.cxSize, Nat.lt_of_lt_of_le he h.store.size, hq.ext hS h hc he⟩
  chk hr := by
    rw [hchk] at hr; obtain ⟨hc, he, hq⟩ := hS.chk hr
    exact ⟨Nat.lt_of_lt_of_le hc h.cxSize, Nat.lt_of_lt_of_le he h.store.size, hq.ext hS h hc he⟩
  eqv hr := by
    rw [heqv] at hr; obtain ⟨hc, ha, hb, hq⟩ := hS.eqv hr
    exact ⟨Nat.lt_of_lt_of_le hc h.cxSize, Nat.lt_of_lt_of_le ha h.store.size, Nat.lt_of_lt_of_le hb h.store.size,
      hq.ext hS h hc ha hb⟩
  il hr := by
    rw [hil] at hr; obtain ⟨hi, hj, ht⟩ := hS.il hr
    exact ⟨Nat.lt_of_lt_of_le hi h.store.size, Nat.lt_of_lt_of_le hj h.store.size,
      (h.store.tm _ hj).trans (ht.trans (by rw [h.store.tm _ hi]))⟩
  lm := hlm

/-! ### The primitives of `Check.lean` -/

/-- A run that leaves the state as it is. -/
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
    exact ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
      ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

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

theorem ok_spine {st : St} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.spine i) st (fun r st' => r.1 < st'.s.size ∧ (∀ a ∈ r.2, a < st'.s.size) ∧
      st'.s.tmApps (st'.s.tm r.1) r.2 = st'.s.tm i) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.spine i st = .ok (st.s.spine i) st := rfl
  rw [e] at h; cases h; exact ⟨rfl, spine_spec hS.store hi⟩

theorem ok_rng {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.rng i) st (fun r st' => r = st'.s.rng i) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.rng i st = .ok (st.s.rng i) st := rfl
  rw [e] at h; cases h; exact ⟨rfl, rfl⟩

/-- A store change that keeps the store's invariant and extends it. -/
theorem ok_onStore {α : Type} {st : St} {f : Store → α × Store} {Q : α → St → Prop} {p : α × Store}
    (hS : StOK env U st) (hp : f st.s = p) (hinv : p.2.Inv) (hle : st.s.Le p.2)
    (hQ : ∀ st' : St, st'.s = p.2 → Q p.1 st') : Ok env U (M.onStore f) st Q := by
  intro a st' h
  have e : M.onStore f st = .ok p.1 { st with s := p.2 } := by
    simp only [M.onStore, hp]
  rw [e] at h
  cases h
  have hE : st.Ext { st with s := p.2 } := ⟨hle, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hS.of_ext hE hinv (fun hc h0 => ?_) rfl rfl rfl rfl rfl rfl (hS.lm.mono hE.store), hE, hQ _ rfl⟩
  obtain ⟨hA, hp⟩ := hS.ctx hc h0
  exact ⟨Nat.lt_of_lt_of_le hA hle.size, hp⟩

theorem ok_intern {st : St} {x : Node} (hS : StOK env U st) (hx : x.Below st.s.size) :
    Ok env U (M.intern x) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = x.normLv.denote st.s.v) := by
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hS.store hx
  exact ok_onStore hS (p := ((st.s.intern x).2, (st.s.intern x).1)) (by cases st.s.intern x; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4⟩

theorem ok_apps {st : St} {f : Nat} {as : List Nat} (hS : StOK env U st) (hf : f < st.s.size)
    (has : ∀ a ∈ as, a < st.s.size) :
    Ok env U (M.apps f as) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = st.s.tmApps (st.s.tm f) as) := by
  obtain ⟨h1, h2, h3, h4⟩ := mkApps_spec hS.store hf has
  exact ok_onStore hS (p := ((st.s.mkApps f as).2, (st.s.mkApps f as).1)) (by cases st.s.mkApps f as; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4⟩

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
    have hE : st.Ext { st with s := t } := ⟨hle, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS.of_ext hE hinv (fun hc h0 => ?_) rfl rfl rfl rfl rfl rfl (hS.lm.mono hE.store), hE, hP⟩
    obtain ⟨hA, hp⟩ := hS.ctx hc h0
    exact ⟨Nat.lt_of_lt_of_le hA hle.size, hp⟩

theorem ok_storeOpL {st : St} {w : String}
    {f : Store → Std.HashMap (Nat × Nat × Nat) Nat → Option Nat × Store × Std.HashMap (Nat × Nat × Nat) Nat}
    {P : Nat → Store → Prop} (hS : StOK env U st)
    (hf : ∀ j t l', f st.s st.lm = (some j, t, l') → t.Inv ∧ st.s.Le t ∧ LiftMemoOK t l' ∧ P j t) :
    Ok env U (M.storeOpL w f) st (fun j st' => P j st'.s) := by
  intro a st' h
  rcases hp : f st.s st.lm with ⟨o, t, l'⟩
  cases o with
  | none =>
    have e : M.storeOpL w f st = .error s!"store {w}" { st with s := t, lm := l' } := by
      simp only [M.storeOpL, hp]
    rw [e] at h; cases h
  | some j =>
    have e : M.storeOpL w f st = .ok j { st with s := t, lm := l' } := by
      simp only [M.storeOpL, hp]
    rw [e] at h; injection h with ha hs; subst ha hs
    obtain ⟨hinv, hle, hl, hP⟩ := hf _ t l' hp
    have hE : st.Ext { st with s := t, lm := l' } := ⟨hle, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS.of_ext hE hinv (fun hc h0 => ?_) rfl rfl rfl rfl rfl rfl hl, hE, hP⟩
    obtain ⟨hA, hp⟩ := hS.ctx hc h0
    exact ⟨Nat.lt_of_lt_of_le hA hle.size, hp⟩

theorem ok_lift {st : St} {n i k : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.lift n i k) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = (st.s.tm i).liftN n k) := by
  unfold M.lift
  exact ok_storeOpL (P := fun j t => j < t.size ∧ t.tm j = (st.s.tm i).liftN n k) hS
    fun _ _ _ h => let ⟨a, b, c, d, e⟩ := Store.liftL_spec hS.store hS.lm hi h; ⟨a, b, c, d, e⟩

theorem ok_argPairs {st : St} {t s : Nat} (hS : StOK env U st) (ht : t < st.s.size) (hs : s < st.s.size) :
    Ok env U (M.argPairs t s) st (fun r st' => ∀ f g ps, r = some (f, g, ps) →
      f < st'.s.size ∧ g < st'.s.size ∧ ∃ as bs : List Nat, as.length = bs.length ∧ ps = as.zip bs ∧
        (∀ a ∈ as, a < st'.s.size) ∧ (∀ b ∈ bs, b < st'.s.size) ∧
        st'.s.tmApps (st'.s.tm f) as = st'.s.tm t ∧ st'.s.tmApps (st'.s.tm g) bs = st'.s.tm s) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.argPairs t s st = .ok (if ((st.s.spine t).2.length == (st.s.spine s).2.length) = true then
      some ((st.s.spine t).1, (st.s.spine s).1, (st.s.spine t).2.zip (st.s.spine s).2) else none) st := rfl
  rw [e] at h; cases h
  refine ⟨rfl, fun f g ps hr => ?_⟩
  split at hr
  · rename_i hl
    cases hr
    obtain ⟨h1, h2, h3⟩ := spine_spec hS.store ht
    obtain ⟨h4, h5, h6⟩ := spine_spec hS.store hs
    exact ⟨h1, h4, _, _, beq_iff_eq.1 hl, rfl, h2, h5, h3, h6⟩
  · cases hr

theorem Store.tmApps_append (s : Store) (f : VExpr) (l₁ l₂ : List Nat) :
    s.tmApps f (l₁ ++ l₂) = s.tmApps (s.tmApps f l₁) l₂ := by
  simp only [Store.tmApps, List.foldl_append]

/-- `projSplit`'s answer, as `argPairs`'s: the prefixes applied to the paired rests are `t` and `s`. -/
theorem ok_projSplit {st : St} {t s : Nat} (hS : StOK env U st) (ht : t < st.s.size) (hs : s < st.s.size) :
    Ok env U (M.projSplit cx t s) st (fun r st' => ∀ f g ps, r = some (f, g, ps) →
      f < st'.s.size ∧ g < st'.s.size ∧ ∃ as bs : List Nat, as.length = bs.length ∧ ps = as.zip bs ∧
        (∀ a ∈ as, a < st'.s.size) ∧ (∀ b ∈ bs, b < st'.s.size) ∧
        st'.s.tmApps (st'.s.tm f) as = st'.s.tm t ∧ st'.s.tmApps (st'.s.tm g) bs = st'.s.tm s) := by
  unfold M.projSplit
  refine ok_bind _ (ok_spine hS ht) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm⟩ := hsp
  dsimp only at hh has htm
  refine ok_bind _ (ok_spine hS₁ (hE₁.lt hs)) fun sp st₂ hS₂ hE₂ hsp => ?_
  obtain ⟨h', bs⟩ := sp
  obtain ⟨hh', hbs, hsm⟩ := hsp
  dsimp only at hh' hbs hsm ⊢
  refine ok_bind _ (ok_node hS₂) fun nd st₃ hS₃ hE₃ _ => ?_
  have hnone : Ok env U (pure none : M (Option (Nat × Nat × List (Nat × Nat)))) st₃ (fun r st' => ∀ f g ps,
      r = some (f, g, ps) → f < st'.s.size ∧ g < st'.s.size ∧ ∃ as bs : List Nat, as.length = bs.length ∧
        ps = as.zip bs ∧ (∀ a ∈ as, a < st'.s.size) ∧ (∀ b ∈ bs, b < st'.s.size) ∧
        st'.s.tmApps (st'.s.tm f) as = st'.s.tm t ∧ st'.s.tmApps (st'.s.tm g) bs = st'.s.tm s) :=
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
  have hlen : as.length = bs.length := by
    refine Classical.byContradiction fun hh => hcond (by simp [hh])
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
  refine ⟨hE₅.lt hf.1, hg.1, as.drop (sh.nPre + 1), bs.drop (sh.nPre + 1), by simp [hlen], rfl,
    fun a ha => E15.lt (has a (List.mem_of_mem_drop ha)), fun b hb => E25.lt (hbs b (List.mem_of_mem_drop hb)), ?_, ?_⟩
  · rw [hE₅.store.tm f hf.1, hf.2, E13.store.tm h hh,
      Store.tmApps_le E13.store (fun a ha => has a (List.mem_of_mem_take ha)),
      Store.tmApps_le E15.store (fun a ha => has a (List.mem_of_mem_drop ha)), ← Store.tmApps_append,
      List.take_append_drop, htm, E15.store.tm t (hE₁.lt ht)]
  · have E24 : st₂.Ext st₄ := hE₃.trans hE₄
    rw [hg.2, E24.store.tm h' hh',
      Store.tmApps_le E24.store (fun a ha => hbs a (List.mem_of_mem_take ha)),
      Store.tmApps_le E25.store (fun a ha => hbs a (List.mem_of_mem_drop ha)), ← Store.tmApps_append,
      List.take_append_drop, hsm, E25.store.tm s ((hE₁.trans hE₂).lt hs)]

theorem Γx_zero (st : St) (Δ : List VExpr) : Γx st 0 Δ = Δ := by
  simp only [Γx, ctxOf.eq_def, List.nil_append]

theorem ctxOf_cons {cs : Array (Nat × Nat)} {s : Store} {j c A : Nat} (h0 : j ≠ 0) (hj : cs[j]? = some (A, c))
    (hcj : c < j) : ctxOf cs s j = s.tm A :: ctxOf cs s c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [ctxOf.eq_def]; simp only [hj, hcj, ite_true]

theorem ok_push {st : St} {c A : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (hA : A < st.s.size) :
    Ok env U (M.push c A) st (fun j st' => j < st'.cx.size ∧ ∀ Δ, Γx st' j Δ = st'.s.tm A :: Γx st' c Δ) := by
  have hnew : Ok env U (EStateM.modifyGet fun st : St => (st.cx.size,
      { st with cx := st.cx.push (A, c), cxIds := st.cxIds.insert (A, c) st.cx.size })) st
      (fun j st' => j < st'.cx.size ∧ ∀ Δ, Γx st' j Δ = st'.s.tm A :: Γx st' c Δ) := by
    intro a st' h
    simp only [EStateM.modifyGet] at h
    cases h
    have hpush : ∀ i, i < st.cx.size → (st.cx.push (A, c))[i]? = st.cx[i]? := fun i hi => by
      rw [Array.getElem?_push]; simp only [Nat.ne_of_lt hi, ite_false]
    have hE : st.Ext { st with cx := st.cx.push (A, c), cxIds := st.cxIds.insert (A, c) st.cx.size } :=
      ⟨.refl _, by simp only [Array.size_push]; exact Nat.le_succ _, hpush, rfl, rfl, rfl, rfl⟩
    have hlast : (st.cx.push (A, c))[st.cx.size]? = some (A, c) := by simp only [Array.getElem?_push, ite_true]
    refine ⟨hS.of_ext hE hS.store (fun {i A' p} hi h0 => ?_) rfl rfl rfl rfl rfl rfl (hS.lm.mono hE.store), hE, ?_, fun Δ => ?_⟩
    · rw [Array.getElem?_push] at hi
      split at hi
      · rename_i hi'; cases hi; subst hi'; exact ⟨hA, hc⟩
      · exact hS.ctx hi h0
    · simp only [Array.size_push]; exact Nat.lt_succ_self _
    · simp only [Γx]
      rw [ctxOf_cons (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le c) hc)) hlast hc]; rfl
  intro a st' h
  cases hk : st.cxIds[(A, c)]? with
  | none =>
    have e : M.push c A st = EStateM.modifyGet (fun st : St => (st.cx.size,
        { st with cx := st.cx.push (A, c), cxIds := st.cxIds.insert (A, c) st.cx.size })) st := by
      simp only [M.push, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, modifyGet,
        MonadStateOf.modifyGet, hk]
    rw [e] at h; exact hnew a st' h
  | some j =>
    by_cases hj : j ≠ 0 ∧ st.cx[j]? = some (A, c)
    · have e : M.push c A st = .ok j st := by
        simp only [M.push, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, modifyGet,
          MonadStateOf.modifyGet, hk]
        rw [if_pos hj]; rfl
      rw [e] at h; cases h
      obtain ⟨h0, hj⟩ := hj
      have hcj := (hS.ctx hj (Nat.pos_of_ne_zero h0)).2
      refine ⟨hS, .refl _, ?_, fun Δ => ?_⟩
      · exact (Array.getElem?_eq_some_iff.1 hj).1
      · simp only [Γx]; rw [ctxOf_cons h0 hj hcj]; rfl
    · have e : M.push c A st = EStateM.modifyGet (fun st : St => (st.cx.size,
          { st with cx := st.cx.push (A, c), cxIds := st.cxIds.insert (A, c) st.cx.size })) st := by
        simp only [M.push, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, modifyGet,
          MonadStateOf.modifyGet, hk]
        rw [ite_cond_eq_false _ _ (eq_false hj)]
      rw [e] at h; exact hnew a st' h

theorem ok_get {st : St} (hS : StOK env U st) : Ok env U (get : M St) st (fun a st' => a = st') :=
  ok_same hS fun a st' h => by cases h; exact ⟨rfl, rfl⟩

theorem ok_ctxFor2 {st : St} {c t s : Nat} (hS : StOK env U st) :
    Ok env U (M.ctxFor2 c t s) st (fun c' _ => c' = 0 ∨ c' = c) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.ctxFor2 c t s st =
      .ok (if c = 0 then 0 else if (st.s.rng t = 0 && st.s.rng s = 0) = true then 0 else c) st := by
    simp only [M.ctxFor2, M.rng]; split <;> rfl
  rw [e] at h; cases h
  refine ⟨rfl, ?_⟩
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

theorem ok_ctxFor {st : St} {c e : Nat} (hS : StOK env U st) :
    Ok env U (M.ctxFor c e) st (fun c' _ => c' = 0 ∨ c' = c) := by
  refine ok_same hS fun a st' h => ?_
  have e' : M.ctxFor c e st = .ok (if c = 0 then 0 else if st.s.rng e = 0 then 0 else c) st := by
    simp only [M.ctxFor, M.rng]; split <;> rfl
  rw [e'] at h; cases h
  refine ⟨rfl, ?_⟩
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- `ctxFor`'s choice: an answer in the empty context covers every context (its outer binders are any `Δ`). -/
theorem EqQ.of_ctxFor {st : St} {c c' t s : Nat} {b : Bool} (h : c' = 0 ∨ c' = c) (hq : EqQ env U c' t s b st) :
    EqQ env U c t s b st := by
  rcases h with rfl | rfl
  · intro hb Δ; have := hq hb (Γx st c Δ); rwa [Γx_zero] at this
  · exact hq

theorem ok_insert_eqv {st : St} {c t s : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (ht : t < st.s.size)
    (hs : s < st.s.size) (hq : EqQ env U c t s true st) :
    Ok env U (modify fun st : St => { st with eqv := st.eqv.insert (c, t, s) }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, fun hm => ?_, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rcases Std.HashSet.mem_insert.1 hm with he | hm
  · obtain ⟨rfl, rfl, rfl⟩ : (c, t, s) = _ := beq_iff_eq.1 he
    exact ⟨hc, ht, hs, hq⟩
  · exact hS.eqv hm

/-- By uniqueness of typing, an untyped equality whose left side is a type holds at a sort. -/
theorem IsDefEqU.toSort (hM : MetaK env) {Γ : List VExpr} {T T' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hT : env.IsType U Γ T) (h : env.IsDefEqU U Γ T T') : ∃ u, env.IsDefEq U Γ T T' (.sort u) := by
  obtain ⟨u, hu⟩ := hT
  obtain ⟨A, hA⟩ := h
  obtain ⟨_, hw⟩ := hM.uniq hΓ hu hA
  exact ⟨u, .defeqDF hw.symm hA⟩

/-- Application congruence from uniqueness of typing: `f ≡ g` and `a ≡ b` hold at `f`'s and `a`'s types. -/
theorem IsDefEqU.app_congr (hM : MetaK env) {Γ : List VExpr} {f g a b : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hfa : VExpr.WF env U Γ (.app f a)) (hf : env.IsDefEqU U Γ f g) (ha : env.IsDefEqU U Γ a b) :
    env.IsDefEqU U Γ (.app f a) (.app g b) := by
  obtain ⟨_, _, hfT, haT⟩ := hfa.app_inv hM.ordered hΓ
  obtain ⟨_, hX⟩ := hf
  obtain ⟨_, h1⟩ := hM.uniq hΓ hfT hX
  obtain ⟨_, hY⟩ := ha
  obtain ⟨_, h2⟩ := hM.uniq hΓ haT hY
  exact ⟨_, .appDF (.defeqDF h1.symm hX) (.defeqDF h2.symm hY)⟩

/-- Spine congruence: equal heads applied to pairwise equal arguments. -/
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

/-- λ congruence: equal binder types (or the same one) and bodies equal under the left binder. The right body is
typed under its own binder, so it is moved to the left one by context conversion. -/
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

/-- Π congruence, as `lam_congr`; the bodies are types, so their equality holds at a sort. -/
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

theorem Store.tmApps_eq' (s : Store) (f : VExpr) (as : List Nat) : s.tmApps f as = (as.map s.tm).foldl .app f := by
  simp only [Store.tmApps, List.foldl_map]

end

section
variable (env : VEnv) (U : Nat)

/-- Context `c` is in the table. -/
def CtxIn (st : St) (c : Nat) : Prop := c < st.cx.size

/-- `e` is a type in sort `u`, checked. -/
def CheckSortQ (c e : Nat) (u : VLevel) (st : St) : Prop :=
  ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    LevelsWF U (st.s.tm e) → env.HasType U Γ' ((st.s.tm e).lift' l) (.sort u)

variable {env U} in
theorem CheckSortQ.base {st : St} {c e : Nat} {u : VLevel} (h : CheckSortQ env U c e u st) (Δ : List VExpr)
    (hΓ : OnCtx (Γx st c Δ) (env.IsType U)) (hl : LevelsWF U (st.s.tm e)) :
    env.HasType U (Γx st c Δ) (st.s.tm e) (.sort u) := by
  simpa only [VExpr.lift'_refl] using h Δ .refl _ .refl hΓ hl

/-- Well-typed `e` is a type in sort `u`. -/
def SortOfQ (c e : Nat) (u : VLevel) (st : St) : Prop :=
  ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm e).lift' l) → env.HasType U Γ' ((st.s.tm e).lift' l) (.sort u)

/-- `some true` means equal, as `EqQ`; `some false` and `none` claim nothing. -/
def EqOQ (c t s : Nat) (b : Option Bool) (st : St) : Prop := EqQ env U c t s (b == some true) st

/-- Every pair is equal when both sides are well typed. -/
def ArgsQ (c : Nat) (ps : List (Nat × Nat)) (b : Bool) (st : St) : Prop :=
  b = true → ∀ p ∈ ps, EqQ env U c p.1 p.2 true st

/-- `true` means well-typed `T` is a proposition. -/
def PropQ (c T : Nat) (b : Bool) (st : St) : Prop :=
  b = true → ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm T).lift' l) → env.HasType U Γ' ((st.s.tm T).lift' l) (.sort .zero)

/-- The term an id spine denotes. -/
abbrev appsTm (st : St) (f : VExpr) (args : List Nat) : VExpr := st.s.tmApps f args

/-- `some r`: the recursor application reduces to `r`. -/
def RecQ (c : Nat) (rec : Name) (ls : List VLevel) (args : List Nat) (r : Option Nat) (st : St) : Prop :=
  ∀ x, r = some x → x < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((appsTm st (.const rec ls) args).lift' l) →
      env.IsDefEqU U Γ' ((appsTm st (.const rec ls) args).lift' l) ((st.s.tm x).lift' l)

/-- `lazyDelta`'s answer: a decided pair is sound, and both returned sides are reducts of the given ones. -/
def LazyQ (c t s : Nat) (r : Option Bool × Nat × Nat) (st : St) : Prop :=
  EqOQ env U c t s r.1 st ∧ RedQ env U c t r.2.1 st ∧ RedQ env U c s r.2.2 st

end

/-! ## The moves. Hypotheses common to all: `MetaK env`, `StOK`, `CxOK`, the context in the table. -/

section
variable {env : VEnv} {U : Nat} {cx : Cx}

theorem ArgsQ.ext {st st' : St} {c : Nat} {ps : List (Nat × Nat)} {b : Bool} (hS : StOK env U st) (h : st.Ext st')
    (hc : c < st.cx.size) (hps : ∀ p ∈ ps, p.1 < st.s.size ∧ p.2 < st.s.size) (hq : ArgsQ env U c ps b st) :
    ArgsQ env U c ps b st' := fun hb p hp =>
  (hq hb p hp).ext hS h hc (hps p hp).1 (hps p hp).2

/-- A spine equality from its heads' and its arguments' (`IsDefEqU.apps_congr` on store terms). -/
theorem eqQ_apps (hM : MetaK env) {st : St} {c t s f g : Nat} {as bs : List Nat} (hl : as.length = bs.length)
    (htm : st.s.tmApps (st.s.tm f) as = st.s.tm t) (hsm : st.s.tmApps (st.s.tm g) bs = st.s.tm s)
    (hfg : EqQ env U c f g true st) (hp : ∀ p ∈ as.zip bs, EqQ env U c p.1 p.2 true st) :
    EqQ env U c t s true st := by
  intro _ Δ l Γ' W hΓ hwt hws
  rw [← htm, Store.tmApps_eq', lift'_foldl_app, List.map_map] at hwt ⊢
  rw [← hsm, Store.tmApps_eq', lift'_foldl_app, List.map_map] at hws ⊢
  obtain ⟨hwf, hwa⟩ := VExpr.WF.apps_inv hM hΓ hwt
  obtain ⟨hwg, hwb⟩ := VExpr.WF.apps_inv hM hΓ hws
  refine IsDefEqU.apps_congr hM hΓ (by simp only [List.length_map, hl]) hwt (hfg rfl Δ l Γ' W hΓ hwf hwg) fun p hp' => ?_
  rw [List.zip_map, List.mem_map] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  have hq' := List.of_mem_zip hq
  exact hp q hq rfl Δ l Γ' W hΓ (hwa _ (List.mem_map_of_mem hq'.1)) (hwb _ (List.mem_map_of_mem hq'.2))

theorem ok_litOf {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.litOf? i) st (fun _ _ => True) :=
  ok_same hS fun a st' h => by cases h; exact ⟨rfl, trivial⟩

/-! ### The store's instance of an equation -/

/-- What the store holds for side `e` of an equation instantiated at `ls` (`Store.instL`'s spec over a side kept as
`normLvE e`): the side itself when `ls` is empty, else the normalized instance. -/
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

/-- A closed term is fixed by every embedding. -/
theorem lift'_closed {e : VExpr} (h : e.ClosedN) (l : Lift) : e.lift' l = e := h.lift'_eq Lift.Fixes.zero

theorem storeSide_lhs_lift' (hM : MetaK env) {df : VDefEq} (hd : env.defeqs df) (ls : List VLevel) (l : Lift) :
    (storeSide ls df.lhs).lift' l = storeSide ls df.lhs :=
  lift'_closed (closedN_storeSide (hM.ordered.closed.2 hd).1.1) l

/-- An equation side of the environment, as the store holds it, is closed (`Ordered`). -/
theorem storeSide_rhs_lift' (hM : MetaK env) {df : VDefEq} (hd : env.defeqs df) (ls : List VLevel) (l : Lift) :
    (storeSide ls df.rhs).lift' l = storeSide ls df.rhs :=
  lift'_closed (closedN_storeSide (hM.ordered.closed.2 hd).2.1) l

/-- A judgment at zero universes holds at any: its levels are closed, so `instL []` fixes it. -/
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

/-- The store's two sides of an environment equation are equal, closed, at some type. -/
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

/-- The store's level instance of a closed typed term is typed (the instance at `ls` of a term at `uv` universes). -/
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

/-- Two terms of types `D`, `D'` that are equal have equal types, at a sort. -/
theorem hasType_conv (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {x x' D D' : VExpr}
    (hx : env.HasType U Γ x D) (hx' : env.HasType U Γ x' D') (h : env.IsDefEqU U Γ x x') :
    ∃ u, env.IsDefEq U Γ D D' (.sort u) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h1⟩ := hM.uniq hΓ hx h
  exact hM.uniq hΓ (.defeqDF h1.symm h) hx'

/-- The store form: an application of the store's instance of an equation whose variables occur
determinately (`Det`, from `detB_sound` at table build) is well typed when the β-reduct the checker compares with the
term is. -/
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

/-- A closed equation applied to arguments, when the left application is well typed, holds at its type
(`appDF` along the spine, `uniq` for the types). -/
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
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.whnfCore cx n c e) st (RedQ env U c e)

def ReduceRecOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c rec ls args st, StOK env U st → CxOK env cx st → CtxIn st c → (∀ a ∈ args, a < st.s.size) →
    Ok env U (M.reduceRec cx n c rec ls args) st (RecQ env U c rec ls args)

def ToCtorWhenKOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c sh major st, StOK env U st → CxOK env cx st → CtxIn st c → major < st.s.size →
    Ok env U (M.toCtorWhenK cx n c sh major) st (RedQ env U c major)

def ToCtorWhenStructureOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c sh ls args major st, StOK env U st → CxOK env cx st → CtxIn st c → major < st.s.size →
    Ok env U (M.toCtorWhenStructure cx n c sh ls args major) st
    (fun r st' => ∀ x, r = some x → RedQ env U c major x st')

def WhnfOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.whnf cx n c e) st (RedQ env U c e)

def ReduceNatOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.reduceNat cx n c e) st (fun r st' => ∀ x, r = some x → RedQ env U c e x st')

def InferOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.infer cx n c e) st (InferQ env U c e)

def SortOfOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.sortOf cx n c e) st (SortOfQ env U c e)

def CheckOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.check cx n c e) st (CheckQ env U c e)

def CheckSortOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.checkSort cx n c e) st (CheckSortQ env U c e)

def IsPropOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c T st, StOK env U st → CxOK env cx st → CtxIn st c → T < st.s.size →
    Ok env U (M.isProp cx n c T) st (PropQ env U c T)

def DefeqOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.defeq cx n c t s) st (EqQ env U c t s)

def QuickOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.quick cx n c t s) st (EqOQ env U c t s)

def DefeqCoreOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.defeqCore cx n c t s) st (EqQ env U c t s)

def ProofIrrelOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.proofIrrel cx n c t s) st (EqOQ env U c t s)

def DefeqArgsOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c ps st, StOK env U st → CxOK env cx st → CtxIn st c → (∀ p ∈ ps, p.1 < st.s.size ∧ p.2 < st.s.size) →
    Ok env U (M.defeqArgs cx n c ps) st (ArgsQ env U c ps)

def DefeqAppOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.defeqApp cx n c t s) st (EqQ env U c t s)

def ProjEqOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.projEq cx n c t s) st (EqQ env U c t s)

def OffsetOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.offset cx n c t s) st (EqOQ env U c t s)

def LazyDeltaOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.lazyDelta cx n c t s) st (LazyQ env U c t s)

def EtaExpOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.etaExp cx n c t s) st (EqQ env U c t s)

def EtaStructOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.etaStruct cx n c t s) st (EqQ env U c t s)

def UnitLikeOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c t s st, StOK env U st → CxOK env cx st → CtxIn st c → t < st.s.size → s < st.s.size →
    Ok env U (M.unitLike cx n c t s) st (EqQ env U c t s)

/-- `some T` means `T` is `e`'s checked type. -/
def CheckProjOK (env : VEnv) (U : Nat) (cx : Cx) (n : Nat) : Prop :=
  ∀ c e st, StOK env U st → CxOK env cx st → CtxIn st c → e < st.s.size →
    Ok env U (M.checkProj cx n c e) st (fun o st' => ∀ T, o = some T → CheckQ env U c e T st')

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
  unitLike : UnitLikeOK env U cx n
  /-- The formers of `cx`'s projection templates are injective (`projEq` reads it). -/
  inj : ProjInj env cx

/-! ## One fuel step, move by move: each function at `n + 1` from the block at `n` -/

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

/-- A binary node's term (`app`, `lam`, `pi`), read at any later state. -/
theorem tm_bin {st st' : St} (hS : StOK env U st) (h : st.Ext st') {i A b : Nat} {mk : Nat → Nat → Node}
    {mkV : VExpr → VExpr → VExpr} (hmk : ∀ v, (mk A b).denote v = mkV (tmOf v A) (tmOf v b))
    (hb : (mk A b).Below i → A < i ∧ b < i)
    (hx : st.s.nodes[i]? = some (mk A b)) :
    i < st.s.size ∧ A < st.s.size ∧ b < st.s.size ∧ st'.s.tm i = mkV (st'.s.tm A) (st'.s.tm b) := by
  have hi : i < st.s.size := TArr.lt_size_of_getElem? hx
  obtain ⟨hB, ht⟩ := hS.store.node i _ hx
  have hAb := hb hB
  have hA := Nat.lt_trans hAb.1 hi
  have hb' := Nat.lt_trans hAb.2 hi
  refine ⟨hi, hA, hb', ?_⟩
  rw [h.store.tm i hi, ht, hmk, h.store.tm A hA, h.store.tm b hb']; rfl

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

/-- A well-typed term is definitionally equal to its head β-reducts. -/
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
    Ok env U (M.inst i a k) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = (st.s.tm i).inst (st.s.tm a) k) := by
  unfold M.inst
  exact ok_storeOpL (P := fun j t => j < t.size ∧ t.tm j = (st.s.tm i).inst (st.s.tm a) k) hS
    fun _ _ _ h => let ⟨a, b, c, d, e⟩ := Store.instLm_spec hS.store hS.lm hi ha h; ⟨a, b, c, d, e⟩

theorem ok_instMany {st : St} {i : Nat} {rs : Array Nat} (hS : StOK env U st) (hi : i < st.s.size)
    (hr : ∀ r ∈ rs, r < st.s.size) :
    Ok env U (M.instMany i rs) st
      (fun j st' => j < st'.s.size ∧ st'.s.tm j = instSeq (st.s.tm i) (ManyArgs st.s rs) 0) := by
  unfold M.instMany
  exact ok_storeOpL (P := fun j t => j < t.size ∧ t.tm j = instSeq (st.s.tm i) (ManyArgs st.s rs) 0) hS
    fun _ _ _ h => let ⟨a, b, c, d, e⟩ := Store.instManyL_spec hS.store hS.lm hi hr h; ⟨a, b, c, d, e⟩

theorem ok_lamPeel : ∀ (m : Nat) {st : St} {h : Nat}, StOK env U st → h < st.s.size →
    Ok env U (M.lamPeel m h) st (fun r st' => r.1 ≤ m ∧ r.2 < st'.s.size ∧
      (∃ Ds : List VExpr, Ds.length = r.1 ∧ st'.s.tm h = lamTel Ds (st'.s.tm r.2)) ∧
      (r.1 < m → ∀ A b, st'.s.tm r.2 ≠ .lam A b))
  | 0, _, _, hS, hh => by
    rw [M.lamPeel.eq_1]; exact ok_pure _ hS ⟨Nat.le_refl _, hh, ⟨[], rfl, rfl⟩, fun h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, st, h, hS, hh => by
    rw [M.lamPeel.eq_2]
    refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hx => ?_
    have hh1 : h < st₁.s.size := hE₁.lt hh
    split
    · rename_i A b
      obtain ⟨-, hA, hb, hhm⟩ := tm_bin (mk := .lam) (mkV := .lam) hS₁ (.refl _) (fun _ => rfl) id hx
      refine ok_bind _ (ok_lamPeel m hS₁ hb) fun r st₂ hS₂ hE₂ hr => ?_
      obtain ⟨hc, hrb, ⟨Ds, hl, ht⟩, hnl⟩ := hr
      refine ok_pure _ hS₂ ⟨Nat.succ_le_succ hc, hrb, ⟨st₁.s.tm A :: Ds, by simp [hl], ?_⟩,
        fun hlt => hnl (Nat.lt_of_succ_lt_succ hlt)⟩
      rw [hE₂.store.tm h hh1, hhm, ← hE₂.store.tm b hb, ht]; rfl
    · rename_i hnl
      refine ok_pure _ hS₁ ⟨Nat.zero_le _, hh1, ⟨[], rfl, rfl⟩, fun _ A b hb => ?_⟩
      have hd := (hS₁.store.node h x hx).2
      cases x <;> simp only [Node.denote] at hd <;> first | exact absurd rfl (hnl _ _) | cases hd.symm.trans hb

theorem lamTel_inst (a : VExpr) : ∀ (Ds : List VExpr) (b : VExpr) (k : Nat), ∃ Ds' : List VExpr,
    Ds'.length = Ds.length ∧ (lamTel Ds b).inst a k = lamTel Ds' (b.inst a (k + Ds.length))
  | [], _, _ => ⟨[], rfl, rfl⟩
  | D :: Ds, b, k => by
    obtain ⟨Ds', hl, he⟩ := lamTel_inst a Ds b (k + 1)
    refine ⟨D.inst a k :: Ds', by simp [hl], ?_⟩
    show VExpr.lam (D.inst a k) ((lamTel Ds b).inst a (k + 1)) = _
    rw [he, show k + 1 + Ds.length = k + (D :: Ds).length by simp; omega]; rfl

/-- A telescope's one-pass substitution is the one-argument steps in order. -/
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

theorem ManyArgs_take (s : Store) (args : List Nat) (m : Nat) :
    ManyArgs s (args.take m).reverse.toArray = (args.take m).map s.tm := by
  simp [ManyArgs, List.map_reverse]

theorem ok_betaGo : ∀ (n : Nat) {st : St} {i : Nat}, StOK env U st → i < st.s.size →
    Ok env U (M.betaGo n i) st (fun j st' => j < st'.s.size ∧ BetaStar (st.s.tm i) (st'.s.tm j))
  | 0, _, _, _, _ => by rw [M.betaGo.eq_1]; exact ok_throw _ _ _
  | n + 1, st, i, hS, hi => by
    rw [M.betaGo.eq_2]
    refine ok_bind _ (ok_spine hS hi) fun r st₁ hS₁ hE₁ hr => ?_
    obtain ⟨h, args⟩ := r
    obtain ⟨hh, hargs, htm⟩ := hr
    refine ok_bind _ (ok_lamPeel _ hS₁ hh) fun p st₂ hS₂ hE₂ hp => ?_
    obtain ⟨m, b⟩ := p
    obtain ⟨hm, hb, ⟨Ds, hDs, hhD⟩, -⟩ := hp
    have E2 := hE₁.trans hE₂
    have hi2 : st₂.s.tm i = st.s.tm i := E2.store.tm i hi
    dsimp only
    split
    · exact ok_pure _ hS₂ ⟨E2.lt hi, by rw [hi2]; exact .refl _⟩
    · have hargs2 : ∀ a ∈ args, a < st₂.s.size := fun a ha => hE₂.lt (hargs a ha)
      have hrs : ∀ r ∈ (args.take m).reverse.toArray, r < st₂.s.size := by
        intro r hr
        simp only [List.mem_toArray, List.mem_reverse] at hr
        exact hargs2 r (List.mem_of_mem_take hr)
      refine ok_bind _ (ok_instMany hS₂ hb hrs) fun j st₃ hS₃ hE₃ hj => ?_
      have hdrop : ∀ y ∈ args.drop m, y < st₂.s.size := fun y hy => hargs2 y (List.mem_of_mem_drop hy)
      refine ok_bind _ (ok_apps hS₃ hj.1 fun y hy => hE₃.lt (hdrop y hy)) fun k st₄ hS₄ hE₄ hk => ?_
      refine ok_weaken (ok_betaGo n hS₄ hk.1) fun j' st₅ _ _ hq => ⟨hq.1, ?_⟩
      have hk' : st₄.s.tm k =
          ((args.drop m).map st₂.s.tm).foldl .app (instSeq (st₂.s.tm b) ((args.take m).map st₂.s.tm) 0) := by
        rw [hk.2, Store.tmApps_eq', hj.2, ManyArgs_take]
        congr 1
        exact List.map_congr_left fun y hy => hE₃.store.tm y (hdrop y hy)
      rw [hk'] at hq
      have hi1 : st.s.tm i =
          ((args.take m).map st₂.s.tm ++ (args.drop m).map st₂.s.tm).foldl .app (lamTel Ds (st₂.s.tm b)) := by
        rw [← List.map_append, List.take_append_drop, ← hi2, hE₂.store.tm i (hE₁.lt hi), ← htm,
          ← Store.tmApps_le hE₂.store hargs, ← hE₂.store.tm h hh, hhD, Store.tmApps_eq']
      rw [hi1]
      exact betaStar_lamTel _ (by rw [List.length_map, List.length_take, hDs]; omega) hq.2

theorem ok_betaHead {st : St} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.betaHead i) st (fun j st' => j < st'.s.size ∧ BetaStar (st.s.tm i) (st'.s.tm j)) :=
  ok_betaGo _ hS hi

theorem ok_betaExact {st : St} {f : Nat} {as : List Nat} (hS : StOK env U st) (hf : f < st.s.size)
    (has : ∀ a ∈ as, a < st.s.size) :
    Ok env U (M.betaExact f as) st (fun r st' => ∀ j, r = some j → j < st'.s.size ∧
      ∃ (Ds : List VExpr) (b : VExpr), Ds.length = as.length ∧ st.s.tm f = lamTel Ds b ∧ (∀ A c, b ≠ .lam A c) ∧
        st'.s.tm j = instSeq b (as.map st.s.tm) 0) := by
  unfold M.betaExact
  refine ok_bind _ (ok_lamPeel _ hS hf) fun p st₁ hS₁ hE₁ hp => ?_
  obtain ⟨k, b⟩ := p
  obtain ⟨hk, hb, ⟨Ds, hDs, hfD⟩, hnl⟩ := hp
  dsimp only at hk hb hDs hfD hnl ⊢
  split
  · exact ok_pure _ hS₁ fun j hj => absurd hj (by simp)
  · rename_i hne
    have hke : k = as.length := by simpa using hne
    have has1 : ∀ r ∈ as.reverse.toArray, r < st₁.s.size := fun r hr => by
      simp only [List.mem_toArray, List.mem_reverse] at hr; exact hE₁.lt (has r hr)
    refine ok_bind _ (ok_instMany hS₁ hb has1) fun j st₂ hS₂ hE₂ hj => ?_
    refine ok_pure _ hS₂ fun j' hj' => ?_
    obtain rfl : j = j' := by simpa using hj'
    refine ⟨hj.1, Ds, st₁.s.tm b, hDs.trans hke, by rw [← hE₁.store.tm f hf]; exact hfD,
      fun A c => hnl (by omega) A c, ?_⟩
    have hm := ManyArgs_take st₁.s as as.length
    rw [List.take_length] at hm
    rw [hj.2, hm, List.map_congr_left fun y hy => hE₁.store.tm y (has y hy)]

/-- A node's term, read at any later state: its children are below it. -/
theorem tm_node {st st' : St} (hS : StOK env U st) (h : st.Ext st') {i : Nat} {x : Node}
    (hx : st.s.nodes[i]? = some x) : x.Below i ∧ i < st.s.size ∧ st'.s.tm i = x.denote st.s.v := by
  have hi : i < st.s.size := TArr.lt_size_of_getElem? hx
  obtain ⟨hb, ht⟩ := hS.store.node i x hx
  exact ⟨hb, hi, (h.store.tm i hi).trans ht⟩

/-- The λ and Π cases of `quick`: binder types equal (or the same id), then bodies under the left binder. The
congruence lemma of the binder (`IsDefEqU.lam_congr`, `forallE_congr`) is the parameter. -/
theorem ok_binderEq (ih : ChecksOK env U cx n) {mkV : VExpr → VExpr → VExpr}
    (hcongr : ∀ {Γ A b A' b'}, OnCtx Γ (env.IsType U) → VExpr.WF env U Γ (mkV A b) → VExpr.WF env U Γ (mkV A' b') →
      (A = A' ∨ (VExpr.WF env U Γ A → VExpr.WF env U Γ A' → env.IsDefEqU U Γ A A')) →
      (OnCtx (A :: Γ) (env.IsType U) → VExpr.WF env U (A :: Γ) b → VExpr.WF env U (A :: Γ) b' →
        env.IsDefEqU U (A :: Γ) b b') → env.IsDefEqU U Γ (mkV A b) (mkV A' b'))
    {st : St} {c t s A b A' b' : Nat} (hS : StOK env U st) (hx : CxOK env cx st) (hc : c < st.cx.size)
    (ht : t < st.s.size) (hs : s < st.s.size) (hA : A < st.s.size) (hb : b < st.s.size) (hA' : A' < st.s.size)
    (hb' : b' < st.s.size)
    (htm : st.s.tm t = mkV (st.s.tm A) (st.s.tm b)) (hsm : st.s.tm s = mkV (st.s.tm A') (st.s.tm b'))
    (hmk : ∀ A b l, (mkV A b).lift' l = mkV (A.lift' l) (b.lift' (.cons l))) :
    Ok env U (do
      let r ← M.defeq cx n c A A'
      if (decide (A = A') || r) = true then do
          let j ← M.push c A
          let r' ← M.defeq cx n j b b'
          pure (some r')
        else pure (some false)) st (EqOQ env U c t s) := by
  refine ok_bind _ (ih.defeq c A A' st hS hx hc hA hA') fun r st₁ hS₁ hE₁ hq => ?_
  split
  · rename_i hcond
    refine ok_bind _ (ok_push hS₁ (hE₁.clt hc) (hE₁.lt hA)) fun j st₂ hS₂ hE₂ hj => ?_
    have hE₁₂ := hE₁.trans hE₂
    refine ok_bind _ (ih.defeq j b b' st₂ hS₂ (hx.ext hE₁₂) hj.1 (hE₁₂.lt hb) (hE₁₂.lt hb'))
      fun r' st₃ hS₃ hE₃ hq' => ?_
    refine ok_pure _ hS₃ ?_
    have hE := hE₁₂.trans hE₃
    intro hr' Δ l Γ' W hΓ hwt hws
    have hr'' : r' = true := by simpa using hr'
    rw [hE.store.tm t ht, htm, hmk] at hwt ⊢
    rw [hE.store.tm s hs, hsm, hmk] at hws ⊢
    rw [Γx_ext hS hE hc Δ] at W
    refine hcongr hΓ hwt hws ?_ fun hΓ' hw1 hw2 => ?_
    · rcases Bool.or_eq_true_iff.1 hcond with h | h
      · exact .inl (by rw [of_decide_eq_true h])
      · refine .inr fun hw1 hw2 => ?_
        have := hq h Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm A hA])
          (by rwa [hE₁.store.tm A' hA'])
        rwa [hE₁.store.tm A hA, hE₁.store.tm A' hA'] at this
    · have hj' : Γx st₃ j Δ = st.s.tm A :: Γx st c Δ := by
        rw [Γx_ext hS₂ hE₃ hj.1, hj.2 Δ, hE₁₂.store.tm A hA, Γx_ext hS hE₁₂ hc]
      have W' : Ctx.Lift' (.cons l) (Γx st₃ j Δ) ((st.s.tm A).lift' l :: Γ') := by rw [hj']; exact .cons W
      have := hq' hr'' Δ _ _ W' hΓ' (by rw [hE.store.tm b hb]; exact hw1) (by rw [hE.store.tm b' hb']; exact hw2)
      rwa [hE.store.tm b hb, hE.store.tm b' hb'] at this
  · exact ok_pure _ hS₁ fun h => absurd h (by decide)

theorem RedQ.of_ctxFor {st : St} {c c' e r : Nat} (h : c' = 0 ∨ c' = c) (hq : RedQ env U c' e r st) :
    RedQ env U c e r st := by
  rcases h with rfl | rfl
  · refine ⟨hq.1, fun Δ => ?_⟩; have := hq.2 (Γx st c Δ); rwa [Γx_zero] at this
  · exact hq

theorem RedQ.refl {st : St} {c e : Nat} (he : e < st.s.size) : RedQ env U c e e st :=
  ⟨he, fun _ _ _ _ _ hw => let ⟨_, h⟩ := hw; ⟨_, h⟩⟩

theorem RedQ.trans (hM : MetaK env) {st : St} {c e m r : Nat} (h1 : RedQ env U c e m st)
    (h2 : RedQ env U c m r st) : RedQ env U c e r st :=
  ⟨h2.1, fun Δ l Γ' W hΓ hw => let h := h1.2 Δ l Γ' W hΓ hw; IsDefEqU.trans hM hΓ h (h2.2 Δ l Γ' W hΓ (let ⟨_, h'⟩ := h; ⟨_, h'.hasType.2⟩))⟩

/-! ### Lowering

A question in context `c` about terms that mention none of `c`'s innermost `j` binders is answered in the context `co`
those binders sit on, about the terms lowered. The answer moves back by weakening (`IsDefEqU.weakN`,
at `Ctx.LiftN.zero`). Its premises do not move back by themselves: `WF` of a lifted term gives `WF` of
the term only by strengthening, so `defeq` first types the lowered terms with `check`, whose premises (`OnCtx`,
`LevelsWF`) do move. -/

theorem onCtx_append_right {P : List VExpr → VExpr → Prop} :
    ∀ {Ξ Γ : List VExpr}, OnCtx (Ξ ++ Γ) P → OnCtx Γ P
  | [], _, h => h
  | _ :: _, _, h => onCtx_append_right h.1

theorem levelsWF_of_liftN : ∀ {e : VExpr} {n k : Nat}, LevelsWF U (e.liftN n k) → LevelsWF U e
  | .bvar _, _, _, _ => trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app _ _, _, _, h => ⟨levelsWF_of_liftN h.1, levelsWF_of_liftN h.2⟩
  | .lam _ _, _, _, h => ⟨levelsWF_of_liftN h.1, levelsWF_of_liftN h.2⟩
  | .forallE _ _, _, _, h => ⟨levelsWF_of_liftN h.1, levelsWF_of_liftN h.2⟩

/-- Context `c` is context `co` under `j` more binders. -/
def LowCx (st : St) (j c co : Nat) : Prop := ∃ Ξ : List VExpr, Ξ.length = j ∧ ∀ Δ, Γx st c Δ = Ξ ++ Γx st co Δ

theorem LowCx.ext {st st' : St} {j c co : Nat} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (hco : co < st.cx.size) (hl : LowCx st j c co) : LowCx st' j c co := by
  obtain ⟨Ξ, hlen, hΓ⟩ := hl
  exact ⟨Ξ, hlen, fun Δ => by rw [Γx_ext hS h hc, Γx_ext hS h hco]; exact hΓ Δ⟩

theorem tm_liftN_ext {st st' : St} (h : st.Ext st') {t t' j : Nat} (ht : t < st.s.size) (ht' : t' < st.s.size)
    (heq : st.s.tm t = (st.s.tm t').liftN j 0) : st'.s.tm t = (st'.s.tm t').liftN j 0 := by
  rw [h.store.tm t ht, h.store.tm t' ht']; exact heq

/-- Context `c` is `co` with `j` entries inserted `k` entries in, the inner entries lifted: `co` embeds in
`c` by `consN (skipN j) k`, a term by `liftN j · k`. -/
def LowCxAt (st : St) (j k c co : Nat) : Prop :=
  ∀ Δ, Ctx.Lift' (Lift.consN (Lift.skipN .refl j) k) (Γx st co Δ) (Γx st c Δ)

theorem LowCxAt.ext {st st' : St} {j k c co : Nat} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (hco : co < st.cx.size) (hl : LowCxAt st j k c co) : LowCxAt st' j k c co := fun Δ => by
  rw [Γx_ext hS h hc, Γx_ext hS h hco]; exact hl Δ

theorem LowCx.lowCxAt {st : St} {j c co : Nat} (hl : LowCx st j c co) : LowCxAt st j 0 c co := fun Δ => by
  obtain ⟨Ξ, hlen, hΓ⟩ := hl
  rw [hΓ Δ, ← hlen]; exact Ctx.Lift'.skipN_append Ξ _

theorem tm_liftNk_ext {st st' : St} (h : st.Ext st') {t t' j k : Nat} (ht : t < st.s.size) (ht' : t' < st.s.size)
    (heq : st.s.tm t = (st.s.tm t').liftN j k) : st'.s.tm t = (st'.s.tm t').liftN j k := by
  rw [h.store.tm t ht, h.store.tm t' ht']; exact heq

/-- A conversion answered in the context without the gap holds in `c`. -/
theorem EqQ.of_lowerAt {st : St} {j k c co t t' s s' : Nat} {b : Bool} (hl : LowCxAt st j k c co)
    (ht : st.s.tm t = (st.s.tm t').liftN j k) (hs : st.s.tm s = (st.s.tm s').liftN j k)
    (hq : EqQ env U co t' s' b st) : EqQ env U c t s b st := by
  intro hb Δ l Γ' W hΓ hwt hws
  have W' := (hl Δ).comp W
  rw [ht, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp] at hwt ⊢
  rw [hs, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp] at hws ⊢
  exact hq hb Δ _ _ W' hΓ hwt hws

theorem CheckQ.of_lowerAt {st : St} {j k c co e e' t t' : Nat} (hl : LowCxAt st j k c co)
    (he : st.s.tm e = (st.s.tm e').liftN j k) (ht : st.s.tm t = (st.s.tm t').liftN j k) (htlt : t < st.s.size)
    (hq : CheckQ env U co e' t' st) : CheckQ env U c e t st := by
  refine ⟨htlt, fun Δ l Γ' W hΓ hlv => ?_⟩
  have W' := (hl Δ).comp W
  have hlv' : LevelsWF U (st.s.tm e') := levelsWF_of_liftN (he ▸ hlv)
  rw [he, ht, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp, ← VExpr.lift'_comp]
  exact hq.2 Δ _ _ W' hΓ hlv'

theorem RedQ.of_lowerAt {st : St} {j k c co e e' r r' : Nat} (hl : LowCxAt st j k c co)
    (he : st.s.tm e = (st.s.tm e').liftN j k) (hr : st.s.tm r = (st.s.tm r').liftN j k) (hrlt : r < st.s.size)
    (hq : RedQ env U co e' r' st) : RedQ env U c e r st := by
  refine ⟨hrlt, fun Δ l Γ' W hΓ hw => ?_⟩
  have W' := (hl Δ).comp W
  rw [he, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp] at hw
  rw [he, hr, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp, ← VExpr.lift'_comp]
  exact hq.2 Δ _ _ W' hΓ hw

theorem InferQ.of_lowerAt {st : St} {j k c co e e' t t' : Nat} (hl : LowCxAt st j k c co)
    (he : st.s.tm e = (st.s.tm e').liftN j k) (ht : st.s.tm t = (st.s.tm t').liftN j k) (htlt : t < st.s.size)
    (hq : InferQ env U co e' t' st) : InferQ env U c e t st := by
  refine ⟨htlt, fun Δ l Γ' W hΓ hw => ?_⟩
  have W' := (hl Δ).comp W
  rw [he, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp] at hw
  rw [he, ht, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_consN_skipN, ← VExpr.lift'_comp, ← VExpr.lift'_comp]
  exact hq.2 Δ _ _ W' hΓ hw

theorem ok_onHx {α : Type} {st : St} (f : Store → Hx → α × Hx) (hS : StOK env U st) :
    Ok env U (M.onHx f) st (fun _ _ => True) := by
  intro a st' h
  simp only [M.onHx] at h
  cases h
  exact ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem ok_parentN : ∀ (j : Nat) {st : St} {c : Nat}, StOK env U st → c < st.cx.size →
    Ok env U (M.parentN j c) st (fun r st' => ∀ co, r = some co → co < st'.cx.size ∧ LowCx st' j c co)
  | 0, st, c, hS, hc => by
    rw [M.parentN.eq_1]
    exact ok_pure _ hS fun co h => by cases h; exact ⟨hc, [], rfl, fun _ => rfl⟩
  | j + 1, st, c, hS, hc => by
    rw [M.parentN.eq_2]
    split
    · exact ok_pure _ hS fun _ h => by cases h
    rename_i hc0
    refine ok_bind _ (ok_get hS) fun a st₁ hS₁ hE₁ ha => ?_
    subst ha
    have hc₁ := hE₁.clt hc
    split
    · rename_i A p hcp
      split
      · rename_i hpc
        have hp₁ := Nat.lt_trans hpc hc₁
        refine ok_weaken (ok_parentN j hS₁ hp₁) fun r st₂ hS₂ hE₂ hr co hco => ?_
        obtain ⟨hco', Ξ, hlen, hΓ⟩ := hr co hco
        refine ⟨hco', a.s.tm A :: Ξ, by simp [hlen], fun Δ => ?_⟩
        have hcons : Γx a c Δ = a.s.tm A :: Γx a p Δ := by
          simp only [Γx, ctxOf_cons hc0 hcp hpc, List.cons_append]
        rw [Γx_ext hS₁ hE₂ hc₁, hcons, ← Γx_ext hS₁ hE₂ hp₁, hΓ, List.cons_append]
      · exact ok_pure _ hS₁ fun _ h => by cases h
    · exact ok_pure _ hS₁ fun _ h => by cases h

theorem ok_instDummyN (j : Nat) {st : St} {t : Nat} (hS : StOK env U st) (hb : st.btrue < st.s.size)
    (ht : t < st.s.size) : Ok env U (M.instDummyN j t) st (fun _ _ => True) := by
  unfold M.instDummyN
  split
  · exact ok_pure _ hS trivial
  refine ok_bind _ (ok_get hS) fun a st₁ hS₁ hE₁ ha => ?_
  subst ha
  have hb₁ : a.btrue < a.s.size := by rw [hE₁.btrue]; exact hE₁.lt hb
  refine ok_weaken (ok_instMany hS₁ (hE₁.lt ht) fun r hr => ?_) fun _ _ _ _ _ => trivial
  rw [(Array.mem_replicate.1 hr).2]; exact hb₁

theorem ok_lowerRaw {st : St} {j e : Nat} (hS : StOK env U st) (hb : st.btrue < st.s.size) (he : e < st.s.size) :
    Ok env U (M.lowerRaw j e) st (fun _ _ => True) := by
  unfold M.lowerRaw
  refine ok_bind _ (ok_onHx _ hS) fun o st₁ hS₁ hE₁ _ => ?_
  split
  · exact ok_pure _ hS₁ trivial
  · refine ok_bind _ (ok_instDummyN j hS₁ (by rw [hE₁.btrue]; exact hE₁.lt hb) (hE₁.lt he))
      fun x st₂ hS₂ hE₂ _ => ?_
    refine ok_bind _ (ok_onHx _ hS₂) fun _ st₃ hS₃ _ _ => ?_
    exact ok_pure _ hS₃ trivial

theorem ok_instManyAt {st : St} {i k : Nat} {rs : Array Nat} (hS : StOK env U st) (hi : i < st.s.size)
    (hr : ∀ r ∈ rs, r < st.s.size) : Ok env U (M.instManyAt i rs k) st (fun j st' => j < st'.s.size) := by
  unfold M.instManyAt
  exact ok_storeOpL (P := fun j t => j < t.size) hS
    fun _ _ _ h => let ⟨a, b, c, d⟩ := Store.instManyAtL_spec hS.store hS.lm hi hr h; ⟨a, b, c, d⟩

theorem ok_lowerAtRaw {st : St} {j k e : Nat} (hS : StOK env U st) :
    Ok env U (M.lowerAtRaw j k e) st (fun _ _ => True) := by
  unfold M.lowerAtRaw
  refine ok_bind _ (ok_get hS) fun a st₁ hS₁ _ ha => ?_
  subst ha
  split
  · exact ok_pure _ hS₁ trivial
  rename_i hsz
  have hsz : e < a.s.size ∧ a.btrue < a.s.size := Classical.not_not.1 hsz
  split
  · exact ok_lowerRaw hS₁ hsz.2 hsz.1
  rename_i k'
  refine ok_bind _ (ok_onHx _ hS₁) fun o st₂ hS₂ hE₂ _ => ?_
  split
  · exact ok_pure _ hS₂ trivial
  refine ok_bind _ (ok_get hS₂) fun a2 st₃ hS₃ hE₃ ha2 => ?_
  subst ha2
  have E3 := hE₂.trans hE₃
  refine ok_bind _ (ok_instManyAt hS₃ (E3.lt hsz.1) fun r hr => by
    rw [(Array.mem_replicate.1 hr).2, E3.btrue]; exact E3.lt hsz.2) fun x st₄ hS₄ _ _ => ?_
  refine ok_bind _ (ok_onHx _ hS₄) fun _ st₅ hS₅ _ _ => ?_
  exact ok_pure _ hS₅ trivial

theorem ok_pushLowered (j : Nat) : ∀ (co d : Nat) (As : List Nat) {st : St}, StOK env U st →
    Ok env U (M.pushLowered j co d As) st (fun _ _ => True)
  | co, d, [], st, hS => by rw [M.pushLowered.eq_1]; exact ok_pure _ hS trivial
  | co, d, A :: As, st, hS => by
    rw [M.pushLowered.eq_2]
    refine ok_bind _ (ok_lowerAtRaw hS) fun A' st₁ hS₁ _ _ => ?_
    refine ok_bind _ (ok_get hS₁) fun a st₂ hS₂ _ ha => ?_
    subst ha
    split
    · rename_i h
      exact ok_bind _ (ok_push hS₂ h.1 h.2) fun c' st₃ hS₃ _ _ => ok_pushLowered j c' (d + 1) As hS₃
    · exact ok_pure _ hS₂ trivial

theorem ok_gapCtx {st : St} {c m : Nat} (hS : StOK env U st) : Ok env U (M.gapCtx c m) st (fun _ _ => True) := by
  unfold M.gapCtx
  refine ok_bind _ (ok_onHx _ hS) fun o0 st₀ hS₀ _ _ => ?_
  split
  · exact ok_pure _ hS₀ trivial
  refine ok_bind _ (ok_get hS₀) fun a st₁ hS₁ _ ha => ?_
  subst ha
  refine ok_bind _ (ok_onHx _ hS₁) fun o st₂ hS₂ _ _ => ?_
  split
  · exact ok_pure _ hS₂ trivial
  · refine ok_bind _ (ok_pushLowered _ _ _ _ hS₂) fun _ st₃ hS₃ _ _ => ?_
    refine ok_bind _ (ok_onHx _ hS₃) fun _ st₄ hS₄ _ _ => ?_
    exact ok_pure _ hS₄ trivial

theorem ok_lowerPairRaw {st : St} {c t s : Nat} (hS : StOK env U st) (hc : c < st.cx.size) :
    Ok env U (M.lowerPairRaw c t s) st (fun _ _ => True) := by
  unfold M.lowerPairRaw
  split
  · exact ok_pure _ hS trivial
  refine ok_bind _ (ok_onHx _ hS) fun _ st₁ hS₁ hE₁ _ => ?_
  refine ok_bind _ (ok_onHx _ hS₁) fun _ st₂ hS₂ hE₂ _ => ?_
  have E2 := hE₁.trans hE₂
  extract_lets m
  split
  · exact ok_pure _ hS₂ trivial
  split
  · refine ok_bind _ (ok_parentN _ hS₂ (E2.clt hc)) fun o st₃ hS₃ _ _ => ?_
    split
    · refine ok_bind _ (ok_lowerAtRaw hS₃) fun _ st₆ hS₆ _ _ => ?_
      refine ok_bind _ (ok_lowerAtRaw hS₆) fun _ st₇ hS₇ _ _ => ?_
      exact ok_pure _ hS₇ trivial
    · exact ok_pure _ hS₃ trivial
  · refine ok_bind _ (ok_get hS₂) fun _ st₂' hS₂' _ _ => ?_
    split
    · exact ok_pure _ hS₂' trivial
    refine ok_bind _ (ok_gapCtx hS₂') fun o st₃ hS₃ _ _ => ?_
    split
    · refine ok_bind _ (ok_lowerAtRaw hS₃) fun _ st₆ hS₆ _ _ => ?_
      refine ok_bind _ (ok_lowerAtRaw hS₆) fun _ st₇ hS₇ _ _ => ?_
      exact ok_pure _ hS₇ trivial
    · exact ok_pure _ hS₃ trivial

theorem Γx_cons {st : St} {c A p : Nat} (h0 : c ≠ 0) (hj : st.cx[c]? = some (A, p)) (hpc : p < c)
    (Δ : List VExpr) : Γx st c Δ = st.s.tm A :: Γx st p Δ := by
  simp only [Γx, ctxOf_cons h0 hj hpc, List.cons_append]

theorem ok_lowCxAt (j : Nat) : ∀ (k : Nat) {st : St} {c co : Nat}, StOK env U st → c < st.cx.size →
    Ok env U (M.lowCxAt j k c co) st (fun b st' => b = true → co < st'.cx.size ∧ LowCxAt st' j k c co)
  | 0, st, c, co, hS, hc => by
    rw [M.lowCxAt.eq_1]
    refine ok_bind _ (ok_parentN j hS hc) fun o st₁ hS₁ hE₁ ho => ?_
    refine ok_pure _ hS₁ fun hb => ?_
    have hoe : o = some co := by simpa using hb
    obtain ⟨hco, hl⟩ := ho co hoe
    exact ⟨hco, hl.lowCxAt⟩
  | k + 1, st, c, co, hS, hc => by
    rw [M.lowCxAt.eq_2]
    refine ok_bind _ (ok_get hS) fun a2 st₂ hS₂ _ ha => ?_
    subst ha
    split
    · rename_i A p A' p' hcA hcoA
      have hc : c < a2.cx.size := (Array.getElem?_eq_some_iff.1 hcA).1
      split
      · rename_i hcnd
        obtain ⟨hc0, hco0, hpc, hpco, hA'⟩ := hcnd
        have hAlt := (hS₂.ctx hcA (Nat.pos_of_ne_zero hc0)).1
        have hcolt : co < a2.cx.size := (Array.getElem?_eq_some_iff.1 hcoA).1
        have hplt : p < a2.cx.size := Nat.lt_trans hpc hc
        have hp'lt : p' < a2.cx.size := Nat.lt_trans hpco hcolt
        refine ok_bind _ (ok_lift hS₂ hA') fun r st₃ hS₃ hE₃ hr => ?_
        split
        · rename_i hrA
          refine ok_weaken (ok_lowCxAt j k hS₃ (hE₃.clt hplt)) fun b st₄ hS₄ hE₄ hb hbt => ?_
          obtain ⟨-, hl⟩ := hb hbt
          have G := hE₃.trans hE₄
          refine ⟨G.clt hcolt, fun Δ => ?_⟩
          have hl' := hl Δ
          rw [Γx_ext hS₂ G hplt, Γx_ext hS₂ G hp'lt] at hl'
          rw [Γx_ext hS₂ G hc, Γx_ext hS₂ G hcolt, Γx_cons hc0 hcA hpc, Γx_cons hco0 hcoA hpco]
          have hAeq : a2.s.tm A = (a2.s.tm A').lift' (Lift.consN (Lift.skipN .refl j) k) := by
            rw [VExpr.lift'_consN_skipN, ← hE₃.store.tm A hAlt, ← hrA, hr.2]
          rw [hAeq]
          exact Ctx.Lift'.cons hl'
        · exact ok_pure _ hS₃ fun h => absurd h Bool.false_ne_true
      · exact ok_pure _ hS₂ fun h => absurd h Bool.false_ne_true
    · exact ok_pure _ hS₂ fun h => absurd h Bool.false_ne_true

/-- `lowerPair`'s answer is checked: the context relation by `lowCxAt`, the terms by `lift`. -/
theorem ok_lowerPair {st : St} {c t s : Nat} (hS : StOK env U st) (hb : st.btrue < st.s.size)
    (ht : t < st.s.size) (hs : s < st.s.size) (hc : c < st.cx.size) :
    Ok env U (M.lowerPair c t s) st (fun r st' => ∀ j k co t' s', r = some (j, k, co, t', s') →
      co < st'.cx.size ∧ t' < st'.s.size ∧ s' < st'.s.size ∧ LowCxAt st' j k c co ∧
        st'.s.tm t = (st'.s.tm t').liftN j k ∧ st'.s.tm s = (st'.s.tm s').liftN j k) := by
  unfold M.lowerPair
  refine ok_bind _ (ok_lowerPairRaw hS hc) fun o st₁ hS₁ hE₁ _ => ?_
  split
  · rename_i j k co t' s'
    refine ok_bind _ (ok_get hS₁) fun a st₃ hS₃ hE₃ ha => ?_
    subst ha
    split
    · exact ok_pure _ hS₃ fun _ _ _ _ _ h => by cases h
    rename_i hsz
    have hsz : t' < a.s.size ∧ s' < a.s.size ∧ co < a.cx.size := Classical.not_not.1 hsz
    refine ok_bind _ (ok_lift hS₃ hsz.1) fun r1 st₄ hS₄ hE₄ hr1 => ?_
    split
    · exact ok_pure _ hS₄ fun _ _ _ _ _ h => by cases h
    rename_i hr1e
    have hr1e : r1 = t := Classical.not_not.1 hr1e
    subst hr1e
    refine ok_bind _ (ok_lift hS₄ (hE₄.lt hsz.2.1)) fun r2 st₅ hS₅ hE₅ hr2 => ?_
    split
    · exact ok_pure _ hS₅ fun _ _ _ _ _ h => by cases h
    rename_i hr2e
    have hr2e : r2 = s := Classical.not_not.1 hr2e
    subst hr2e
    have E45 := hE₄.trans hE₅
    refine ok_bind _ (ok_lowCxAt j k hS₅ (E45.clt (hE₃.clt (hE₁.clt hc)))) fun b st₆ hS₆ hE₆ hb => ?_
    split
    rotate_left
    · exact ok_pure _ hS₆ fun _ _ _ _ _ h => by cases h
    rename_i hbt
    obtain ⟨hco6, hl6⟩ := hb (by simpa using hbt)
    refine ok_pure _ hS₆ fun j2 k2 co2 t2 s2 h => ?_
    cases h
    have E46 := E45.trans hE₆
    have E56 := hE₅.trans hE₆
    refine ⟨hco6, E46.lt hsz.1, E46.lt hsz.2.1, hl6, ?_, ?_⟩
    · rw [E56.store.tm _ hr1.1, hr1.2, E46.store.tm _ hsz.1]
    · rw [hE₆.store.tm _ hr2.1, hr2.2, hE₄.store.tm _ hsz.2.1, E46.store.tm _ hsz.2.1]
  · exact ok_pure _ hS₁ fun _ _ _ _ _ h => by cases h

theorem ok_insert_wc {st : St} {c e r : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (he : e < st.s.size)
    (hq : RedQ env U c e r st) :
    Ok env U (modify fun st : St => { st with wc := st.wc.insert (c, e) r }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, fun hm => ?_, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hc, he, hq⟩
  · exact hS.wc hm

theorem whnfCore_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : WhnfCoreOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.whnfCore.eq_2]
  refine ok_bind _ (ok_ctxFor hS) fun c' st₁ hS₁ hE₁ hc' => ?_
  refine ok_weaken (P := RedQ env U c' e) ?_ fun r _ _ _ hq => RedQ.of_ctxFor hc' hq
  have hc₁ : c' < st₁.cx.size := by
    rcases hc' with rfl | rfl
    · exact hS₁.cx0
    · exact hE₁.clt hc
  have he₁ := hE₁.lt he
  refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ hy => ?_
  split
  · refine ok_bind _ (ok_litOf hS₂) fun v st₃ hS₃ hE₃ _ => ?_
    have E3 := hE₂.trans hE₃
    split
    · exact ok_pure _ hS₃ (RedQ.refl (E3.lt he₁))
    refine ok_bind _ (ok_get hS₃) fun a st₄ hS₄ hE₄ ha => ?_
    subst ha
    split
    · rename_i r hr; exact ok_pure _ hS₄ (hS₄.wc hr).2.2
    have E4 := E3.trans hE₄
    have hc₄ := E4.clt hc₁
    have he₄ := E4.lt he₁
    refine ok_bind _ (ok_lowerPair hS₄ (by rw [(hE₁.trans E4).btrue]; exact (hE₁.trans E4).lt hx.btrue.1) he₄ he₄
      hc₄) fun o stL hSL hEL ho => ?_
    rcases o with _ | ⟨j, k, co, e', s'⟩
    rotate_left
    · -- the outer reduct, lifted, with no witness (RedQ.of_lowerAt)
      obtain ⟨hco, he', -, hlow, htm, -⟩ := ho j k co e' s' rfl
      dsimp only
      refine ok_bind _ (ih.whnfCore co e' stL hSL (hx.ext ((hE₁.trans E4).trans hEL)) hco he')
        fun r' st₅ hS₅ hE₅ hr' => ?_
      refine ok_bind _ (ok_lift hS₅ hr'.1) fun r st₆ hS₆ hE₆ hr => ?_
      have G6 : stL.Ext st₆ := hE₅.trans hE₆
      have hq : RedQ env U c' e r st₆ :=
        RedQ.of_lowerAt (hlow.ext hSL G6 (hEL.clt hc₄) hco) (tm_liftNk_ext G6 (hEL.lt he₄) he' htm)
          (by rw [hr.2, hE₆.store.tm r' hr'.1]) hr.1 (hr'.ext hS₅ hE₆ (hE₅.clt hco) (hE₅.lt he'))
      have F6 := hEL.trans G6
      refine ok_bind _ (ok_insert_wc hS₆ (F6.clt hc₄) (F6.lt he₄) hq) fun _ st₇ hS₇ hE₇ _ => ?_
      exact ok_pure _ hS₇ (hq.ext hS₆ hE₇ (F6.clt hc₄) (F6.lt he₄))
    dsimp (config := { zeta := false }) only
    refine ok_bind _ (ok_tick hSL) fun _ st₅ hS₅ hE₅ _ => ?_
    have E5 := E3.trans (hE₄.trans (hEL.trans hE₅))
    refine ok_bind _ (ok_spine hS₅ (E5.lt he₁)) fun p st₆ hS₆ hE₆ hp => ?_
    obtain ⟨h, args⟩ := p
    obtain ⟨hh, hargs, htm⟩ := hp
    have E6 := E5.trans hE₆
    have hc₆ := E6.clt hc₁
    have he₆ := E6.lt he₁
    dsimp (config := { zeta := false }) only
    extract_lets jp
    have hjp : ∀ r st', StOK env U st' → st₆.Ext st' → RedQ env U c' e r st' →
        Ok env U (jp r) st' (RedQ env U c' e) := by
      intro r st' hS' hE' hq
      simp only [jp]
      refine ok_bind _ (ok_insert_wc hS' (hE'.clt hc₆) (hE'.lt he₆) hq) fun _ st'' hS'' hE'' _ => ?_
      exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.clt hc₆) (hE'.lt he₆))
    refine ok_bind _ (ok_node hS₆) fun z st₇ hS₇ hE₇ hz => ?_
    have F7 := hE₁.trans (E6.trans hE₇)
    have he₇ := hE₇.lt he₆
    split
    · refine ok_bind _ (ok_betaHead hS₇ he₇) fun j st₈ hS₈ hE₈ hj => ?_
      have F8 := F7.trans hE₈
      refine ok_bind _ (ih.whnfCore c' j st₈ hS₈ (hx.ext F8) ((E6.trans (hE₇.trans hE₈)).clt hc₁) hj.1)
        fun r st₉ hS₉ hE₉ hr => ?_
      refine hjp r st₉ hS₉ (hE₇.trans (hE₈.trans hE₉)) ?_
      have hb : RedQ env U c' e j st₈ := ⟨hj.1, fun Δ l Γ' W hΓ hw => by
        have hbs := hj.2
        rw [← hE₈.store.tm e he₇] at hbs
        exact IsDefEqU.betaStar hM hΓ (hbs.lift' l) hw⟩
      exact (hb.ext hS₈ hE₉ ((E6.trans (hE₇.trans hE₈)).clt hc₁) (hE₈.lt he₇)).trans hM hr
    · rename_i nm ls
      have hargs₇ : ∀ a ∈ args, a < st₇.s.size := fun a ha => hE₇.lt (hargs a ha)
      refine ok_bind _ (ih.reduceRec c' nm ls args st₇ hS₇ (hx.ext F7) (hE₇.clt hc₆) hargs₇)
        fun o st₈ hS₈ hE₈ ho => ?_
      have F8 := F7.trans hE₈
      have hc₈ := (hE₇.trans hE₈).clt hc₆
      have he₈ := hE₈.lt he₇
      have happ : appsTm st₈ (.const nm ls) args = st₈.s.tm e := by
        have hh8 : st₈.s.tm h = .const nm ls := by
          rw [(hE₇.trans hE₈).store.tm h hh, ← hE₇.store.tm h hh, tm_of_node hS₇.store hz]; rfl
        rw [← hh8, appsTm, Store.tmApps_le (hE₇.trans hE₈).store hargs, (hE₇.trans hE₈).store.tm h hh,
          (hE₇.trans hE₈).store.tm e he₆]
        exact htm
      split
      · rename_i r
        obtain ⟨hr8, hq⟩ := ho r rfl
        refine ok_bind _ (ih.whnfCore c' r st₈ hS₈ (hx.ext F8) hc₈ hr8) fun r' st₉ hS₉ hE₉ hr' => ?_
        refine hjp r' st₉ hS₉ (hE₇.trans (hE₈.trans hE₉)) ?_
        have hb : RedQ env U c' e r st₈ := ⟨hr8, fun Δ l Γ' W hΓ hw => by
          have := hq Δ l Γ' W hΓ (by rw [happ]; exact hw)
          rwa [happ] at this⟩
        exact (hb.ext hS₈ hE₉ hc₈ he₈).trans hM hr'
      · exact hjp e st₈ hS₈ (hE₇.trans hE₈) (RedQ.refl he₈)
    · exact hjp e st₇ hS₇ hE₇ (RedQ.refl he₇)
  · exact ok_pure _ hS₂ (RedQ.refl (hE₂.lt he₁))





/-- A term of type `T`, where `T` (a type, being a type's type) is untyped-equal to `sort u`, has type `sort u`. -/
theorem hasType_sort_of_red (hM : MetaK env) {Γ : List VExpr} {e T : VExpr} {u : VLevel} (hΓ : OnCtx Γ (env.IsType U))
    (he : env.HasType U Γ e T) (hr : VExpr.WF env U Γ T → env.IsDefEqU U Γ T (.sort u)) :
    env.HasType U Γ e (.sort u) := by
  have hT := VEnv.IsDefEq.isType hM.ordered hΓ he
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ hT (hr (let ⟨_, h⟩ := hT; ⟨_, h⟩))
  exact .defeqDF hv he

/-- A term of type `T`, where `T` is untyped-equal to `T'`, has type `T'`. -/
theorem hasType_of_red (hM : MetaK env) {Γ : List VExpr} {e T T' : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (he : env.HasType U Γ e T) (hr : VExpr.WF env U Γ T → env.IsDefEqU U Γ T T') : env.HasType U Γ e T' := by
  have hT := VEnv.IsDefEq.isType hM.ordered hΓ he
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ hT (hr (let ⟨_, h⟩ := hT; ⟨_, h⟩))
  exact .defeqDF hv he

/-- Untyped equality followed by a typed one is untyped equality (uniqueness of typing joins the two types). -/
theorem IsDefEqU.trans_defEq (hM : MetaK env) {Γ : List VExpr} {a b c X : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (h1 : env.IsDefEqU U Γ a b) (h2 : env.IsDefEq U Γ b c X) : env.IsDefEqU U Γ a c := by
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, hu⟩ := hM.uniq hΓ h1 h2
  exact ⟨_, .trans (.defeqDF hu h1) h2⟩

/-- The shared tail of `sortOf`, `checkSort` and `isProp`: `e` has type `t` (at `st₁`), `r` is `t`'s whnf (at `st₂`)
and denotes `sort u`. -/
theorem hasType_sort_of_whnf (hM : MetaK env) {st st₁ st₂ : St} {c e t r : Nat} {u : VLevel}
    (hS : StOK env U st) (hc : c < st.cx.size) (hE₁ : st.Ext st₁) (hE₂ : st₁.Ext st₂)
    (ht : t < st₁.s.size) (hq₂ : RedQ env U c t r st₂) (hrm : st₂.s.tm r = .sort u)
    {Δ : List VExpr} {l : Lift} {Γ' : List VExpr} (W : Ctx.Lift' l (Γx st c Δ) Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hi : env.HasType U Γ' ((st.s.tm e).lift' l) ((st₁.s.tm t).lift' l)) :
    env.HasType U Γ' ((st.s.tm e).lift' l) (.sort u) := by
  refine hasType_sort_of_red hM hΓ hi fun hwT => ?_
  have hΓ₂ : Γx st₂ c Δ = Γx st c Δ := Γx_ext hS (hE₁.trans hE₂) hc Δ
  have := hq₂.2 Δ l Γ' (by rwa [hΓ₂]) hΓ (by rwa [hE₂.store.tm t ht])
  rwa [hE₂.store.tm t ht, hrm] at this

theorem sortOf_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : SortOfOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.sortOf.eq_2]
  refine ok_bind _ (ih.infer c e st hS hx hc he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · rename_i u
    have hrm : st₂.s.tm r = .sort u :=
      (hE₃.store.tm r hq₂.1).symm.trans (tm_node hS₃ (.refl _) hnx).2.2
    refine ok_pure _ hS₃ fun Δ l Γ' W hΓ hw => ?_
    have hE := hE₁.trans (hE₂.trans hE₃)
    rw [Γx_ext hS hE hc] at W
    rw [hE.store.tm e he] at hw ⊢
    have hi := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm e he])
    rw [hE₁.store.tm e he] at hi
    exact hasType_sort_of_whnf hM hS hc hE₁ hE₂ hq₁.1 hq₂ hrm W hΓ hi
  · exact ok_throw _ _ _

theorem InferQ.of_ctxFor {st : St} {c c' e t : Nat} (h : c' = 0 ∨ c' = c) (hq : InferQ env U c' e t st) :
    InferQ env U c e t st := by
  rcases h with rfl | rfl
  · refine ⟨hq.1, fun Δ => ?_⟩; have := hq.2 (Γx st c Δ); rwa [Γx_zero] at this
  · exact hq

theorem CheckQ.of_ctxFor {st : St} {c c' e t : Nat} (h : c' = 0 ∨ c' = c) (hq : CheckQ env U c' e t st) :
    CheckQ env U c e t st := by
  rcases h with rfl | rfl
  · refine ⟨hq.1, fun Δ => ?_⟩; have := hq.2 (Γx st c Δ); rwa [Γx_zero] at this
  · exact hq

theorem ok_insert_inf {st : St} {c e t : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (he : e < st.s.size)
    (hq : InferQ env U c e t st) :
    Ok env U (modify fun st : St => { st with inf := st.inf.insert (c, e) t }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, fun hm => ?_, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hc, he, hq⟩
  · exact hS.inf hm

theorem ok_instL {st : St} {ls : List VLevel} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.instL ls i) st (fun j st' => j < st'.s.size ∧
      st'.s.tm j = if ls.isEmpty then st.s.tm i else normLvE ((st.s.tm i).instL ls)) := by
  unfold M.instL
  exact ok_storeOp (P := fun j t => j < t.size ∧
      t.tm j = if ls.isEmpty then st.s.tm i else normLvE ((st.s.tm i).instL ls)) hS
    fun _ _ h => let ⟨a, b, c, d⟩ := Store.instL_spec hS.store hi h; ⟨a, b, c, d⟩

theorem ok_insert_il {st : St} {i j : Nat} {ls : List VLevel} (hS : StOK env U st) (hi : i < st.s.size)
    (hj : j < st.s.size)
    (ht : st.s.tm j = if ls.isEmpty then st.s.tm i else normLvE ((st.s.tm i).instL ls)) :
    Ok env U (modify fun st : St => { st with il := st.il.insert (i, ls) j }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, fun hm => ?_, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hi, hj, ht⟩
  · exact hS.il hm

theorem ok_instLC {st : St} {ls : List VLevel} {i : Nat} (hS : StOK env U st) (hi : i < st.s.size) :
    Ok env U (M.instLC ls i) st (fun j st' => j < st'.s.size ∧
      st'.s.tm j = if ls.isEmpty then st.s.tm i else normLvE ((st.s.tm i).instL ls)) := by
  unfold M.instLC
  refine ok_bind _ (ok_get hS) fun a st₁ hS₁ hE₁ ha => ?_
  subst ha
  split
  · rename_i j hj
    obtain ⟨-, hj', ht⟩ := hS₁.il hj
    exact ok_pure _ hS₁ ⟨hj', by rw [ht, hE₁.store.tm i hi]⟩
  · refine ok_bind _ (ok_instL hS₁ (hE₁.lt hi)) fun j st₂ hS₂ hE₂ hj => ?_
    have hi₂ := hE₂.lt (hE₁.lt hi)
    refine ok_bind _ (ok_insert_il hS₂ hi₂ hj.1 (by rw [hj.2, hE₂.store.tm i (hE₁.lt hi)]))
      fun _ st₃ hS₃ hE₃ _ => ?_
    exact ok_pure _ hS₃ ⟨hE₃.lt hj.1, by rw [hE₃.store.tm j hj.1, hj.2, hE₁.store.tm i hi]⟩

theorem forall₂_equiv_refl : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons rfl (forall₂_equiv_refl ls)

/-- A constant at well-formed levels has the store's instance of its type. -/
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

/-- An application of a function of Π type is typed by the codomain at the argument. -/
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

theorem bvarTy_go_spec {st : St} (hS : StOK env U st) : ∀ (i c : Nat) {A : Nat}, c < st.cx.size →
    M.bvarTy.go st c i = some A → A < st.s.size ∧ ∀ Δ, Lookup (Γx st c Δ) i ((st.s.tm A).liftN (i + 1))
  | 0, c, A, hc, h => by
    simp only [M.bvarTy.go] at h
    split at h
    · cases h
    rename_i hc0
    cases hk : st.cx[c]? with
    | none => rw [hk] at h; cases h
    | some q =>
      obtain ⟨A', p⟩ := q
      rw [hk] at h; cases h
      obtain ⟨hA, hp⟩ := hS.ctx hk (Nat.pos_of_ne_zero hc0)
      refine ⟨hA, fun Δ => ?_⟩
      simp only [Γx, ctxOf_cons hc0 hk hp, List.cons_append]
      exact .zero
  | i + 1, c, A, hc, h => by
    simp only [M.bvarTy.go] at h
    split at h
    · cases h
    rename_i hc0
    cases hk : st.cx[c]? with
    | none => rw [hk] at h; cases h
    | some q =>
      obtain ⟨A', p⟩ := q
      rw [hk] at h
      obtain ⟨hA', hp⟩ := hS.ctx hk (Nat.pos_of_ne_zero hc0)
      obtain ⟨hA, hL⟩ := bvarTy_go_spec hS i p (Nat.lt_trans hp hc) h
      refine ⟨hA, fun Δ => ?_⟩
      simp only [Γx, ctxOf_cons hc0 hk hp, List.cons_append]
      rw [VExpr.liftN_succ]
      exact .succ (hL Δ)

theorem ok_bvarTy {st : St} {c i : Nat} (hS : StOK env U st) (hc : c < st.cx.size) :
    Ok env U (M.bvarTy c i) st (fun j st' => j < st'.s.size ∧ ∀ Δ, Lookup (Γx st c Δ) i (st'.s.tm j)) := by
  unfold M.bvarTy
  refine ok_bind _ (ok_get hS) fun a st₁ hS₁ hE₁ ha => ?_
  subst ha
  split
  · rename_i A hA
    obtain ⟨hAs, hL⟩ := bvarTy_go_spec hS₁ i c (hE₁.clt hc) hA
    refine ok_weaken (ok_lift hS₁ hAs) fun j st' _ _ hj => ⟨hj.1, fun Δ => ?_⟩
    rw [hj.2, ← Γx_ext hS hE₁ hc]; exact hL Δ
  · exact ok_throw _ _ _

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

/-- The store's instance of a δ equation's left side `n` at its own levels is `n` at the normalized levels. -/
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

/-- δ on a spine: the head constant at well-formed levels, then the store's equation instance. -/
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

theorem storeSide_rhs {st : St} {ls : List VLevel} {r : Nat} {e : VExpr} (h : st.s.tm r = normLvE e) :
    (if ls.isEmpty then st.s.tm r else normLvE ((st.s.tm r).instL ls)) = storeSide ls e := by
  rw [h]; rfl

/-- δ: the head constant's equation (its left side checked to be the constant at its own levels), instantiated and
applied to the spine, is a reduct of a well-typed term. -/
theorem ok_unfold (hM : MetaK env) {st : St} {c i : Nat} (hS : StOK env U st) (hx : CxOK env cx st)
    (hi : i < st.s.size) :
    Ok env U (M.unfold cx i) st (fun o st' => ∀ x, o = some x → RedQ env U c i x st') := by
  unfold M.unfold
  refine ok_bind _ (ok_spine hS hi) fun p st₁ hS₁ hE₁ hp => ?_
  obtain ⟨h, args⟩ := p
  obtain ⟨hh, hargs, htm⟩ := hp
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
          rw [← htl, (tm_node hS₄ (.refl _) hz).2.2, hdu, ← hlps]; rfl
        have hargs4 : ∀ a ∈ args, a < st₄.s.size := fun a ha => (hE₂.trans (hE₃.trans hE₄)).lt (hargs a ha)
        refine ok_bind _ (ok_instLC hS₄ hr) fun j st₅ hS₅ hE₅ hj => ?_
        refine ok_bind _ (ok_apps hS₅ hj.1 fun a ha => hE₅.lt (hargs4 a ha)) fun k st₆ hS₆ hE₆ hk => ?_
        refine ok_pure _ hS₆ fun x hxk => ?_
        cases hxk
        refine ⟨hk.1, fun Δ l Γ' W hΓ hw => ?_⟩
        have E6 := E14.trans (hE₅.trans hE₆)
        have hlsn : ls.length = df.uvars := by rw [hdu]; exact huv.symm
        have hi6 : st₆.s.tm i = (args.map st₆.s.tm).foldl .app (.const n' ls) := by
          rw [E6.store.tm i hi, ← hE₁.store.tm i hi, ← htm, Store.tmApps_eq']
          have h2 : st₁.s.tm h = .const n' ls := by
            rw [← hE₂.store.tm h hh]; exact (tm_node hS₂ (.refl _) hy).2.2
          rw [h2]
          congr 1
          exact List.map_congr_left fun a ha => ((hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans hE₆)))).store.tm a
            (hargs a ha)).symm
        have hk6 : st₆.s.tm k = (args.map st₆.s.tm).foldl .app (storeSide ls df.rhs) := by
          rw [hk.2, Store.tmApps_eq', hj.2, storeSide_rhs htr]
          congr 1
          exact List.map_congr_left fun a ha => (hE₆.store.tm a (hE₅.lt (hargs4 a ha))).symm
        rw [hi6, lift'_foldl_app] at hw ⊢
        rw [hk6, lift'_foldl_app, storeSide_rhs_lift' hM hd]
        exact delta_apps hM hΓ hd hlsn hlhs hw
      · exact ok_pure _ hS₄ fun _ h => nomatch h
    · exact ok_pure _ hS₃ fun _ h => nomatch h
  · exact ok_pure _ hS₂ fun _ h => nomatch h

/-- A loop whose every step keeps an invariant of its state (a `break` included). -/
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

theorem ok_insert_wh {st : St} {c e r : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (he : e < st.s.size)
    (hq : RedQ env U c e r st) :
    Ok env U (modify fun st : St => { st with wh := st.wh.insert (c, e) r }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, fun hm => ?_, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hc, he, hq⟩
  · exact hS.wh hm

theorem whnf_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : WhnfOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.whnf.eq_2]
  refine ok_bind _ (ok_ctxFor hS) fun c' st₁ hS₁ hE₁ hc' => ?_
  refine ok_weaken (P := RedQ env U c' e) ?_ fun r _ _ _ hq => RedQ.of_ctxFor hc' hq
  have hc₁ : c' < st₁.cx.size := by
    rcases hc' with rfl | rfl
    · exact hS₁.cx0
    · exact hE₁.clt hc
  have he₁ := hE₁.lt he
  refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ hy => ?_
  split <;> try exact ok_pure _ hS₂ (RedQ.refl (hE₂.lt he₁))
  refine ok_bind _ (ok_litOf hS₂) fun v st₃ hS₃ hE₃ _ => ?_
  have E3 := hE₂.trans hE₃
  split
  · exact ok_pure _ hS₃ (RedQ.refl (E3.lt he₁))
  refine ok_bind _ (ok_get hS₃) fun st₄ st₄' hS₄ hE₄ ha => ?_
  subst ha
  have E4 := E3.trans hE₄
  have hc₄ := E4.clt hc₁
  have he₄ := E4.lt he₁
  split
  · rename_i r hr; exact ok_pure _ hS₄ (hS₄.wh hr).2.2
  refine ok_bind _ (ok_lowerPair hS₄ (by rw [(hE₁.trans E4).btrue]; exact (hE₁.trans E4).lt hx.btrue.1) he₄ he₄
    hc₄) fun o stL hSL hEL ho => ?_
  rcases o with _ | ⟨j, k, co, e', s'⟩
  rotate_left
  · -- the outer reduct, lifted, with no witness (RedQ.of_lowerAt)
    obtain ⟨hco, he', -, hlow, htm, -⟩ := ho j k co e' s' rfl
    dsimp only
    refine ok_bind _ (ih.whnf co e' stL hSL (hx.ext ((hE₁.trans E4).trans hEL)) hco he')
      fun r' st₅ hS₅ hE₅ hr' => ?_
    refine ok_bind _ (ok_lift hS₅ hr'.1) fun r st₆ hS₆ hE₆ hr => ?_
    have G6 : stL.Ext st₆ := hE₅.trans hE₆
    have hq : RedQ env U c' e r st₆ :=
      RedQ.of_lowerAt (hlow.ext hSL G6 (hEL.clt hc₄) hco) (tm_liftNk_ext G6 (hEL.lt he₄) he' htm)
        (by rw [hr.2, hE₆.store.tm r' hr'.1]) hr.1 (hr'.ext hS₅ hE₆ (hE₅.clt hco) (hE₅.lt he'))
    have F6 := hEL.trans G6
    refine ok_bind _ (ok_insert_wh hS₆ (F6.clt hc₄) (F6.lt he₄) hq) fun _ st₇ hS₇ hE₇ _ => ?_
    exact ok_pure _ hS₇ (hq.ext hS₆ hE₇ (F6.clt hc₄) (F6.lt he₄))
  dsimp only
  have E4 := E4.trans hEL
  have hc₄ := hEL.clt hc₄
  have he₄ := hEL.lt he₄
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  -- the loop's invariant: both of its terms are reducts of `e`
  let P : Nat × Nat × Bool → St → Prop := fun b st' =>
    stL.Ext st' ∧ RedQ env U c' e b.1 st' ∧ RedQ env U c' e b.2.1 st'
  have hstep : ∀ (a : Nat) (b : Nat × Nat × Bool) (stA : St), StOK env U stA → P b stA →
      Ok env U (do
        M.tick cx
        let t1 ← M.whnfCore cx n c' b.fst
        let __do_lift ← M.reduceNat cx n c' t1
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
    refine ok_bind _ (ih.whnfCore c' b.1 stB hSB (hx.ext (hE₁.trans (GA.trans hEB))) (GB.clt hc₄)
      (hEB.lt ht.1)) fun t1 stC hSC hEC ht1 => ?_
    have GC := GB.trans hEC
    have hcA := hEA.clt hc₄
    have heA := hEA.lt he₄
    have ht1' : RedQ env U c' e t1 stC := (ht.ext hSA (hEB.trans hEC) hcA heA).trans hM ht1
    refine ok_bind _ (ih.reduceNat c' t1 stC hSC (hx.ext (hE₁.trans (E4.trans GC))) (GC.clt hc₄) ht1.1)
      fun o stD hSD hED ho => ?_
    have GD := GC.trans hED
    split
    · rename_i v
      exact ok_pure _ hSD ⟨GD, ht.ext hSA (hEB.trans (hEC.trans hED)) hcA heA,
        (ht1'.ext hSC hED (hEB.trans hEC |>.clt hcA) ((hEB.trans hEC).lt heA)).trans hM (ho v rfl)⟩
    · refine ok_bind _ (ok_unfold (c := c') hM hSD (hx.ext (hE₁.trans (E4.trans GD))) (hED.lt ht1.1))
        fun o2 stE hSE hEE ho2 => ?_
      have GE := GD.trans hEE
      split
      · rename_i t2
        exact ok_pure _ hSE ⟨GE, (ht1'.ext hSC (hED.trans hEE) (hEB.trans hEC |>.clt hcA)
          ((hEB.trans hEC).lt heA)).trans hM (ho2 t2 rfl), hr.ext hSA (hEB.trans (hEC.trans (hED.trans hEE))) hcA heA⟩
      · exact ok_pure _ hSE ⟨GE, ht.ext hSA (hEB.trans (hEC.trans (hED.trans hEE))) hcA heA,
          ht1'.ext hSC (hED.trans hEE) (hEB.trans hEC |>.clt hcA) ((hEB.trans hEC).lt heA)⟩
  refine ok_bind P (ok_forIn_inv P hstep _ _ _ hSL ⟨.refl _, RedQ.refl he₄, RedQ.refl he₄⟩)
    fun b st₅ hS₅ hE₅ hb => ?_
  obtain ⟨-, -, hr⟩ := hb
  split
  · refine ok_bind _ (ok_insert_wh hS₅ (hE₅.clt hc₄) (hE₅.lt he₄) hr) fun _ st₆ hS₆ hE₆ _ => ?_
    exact ok_pure _ hS₆ (hr.ext hS₅ hE₆ (hE₅.clt hc₄) (hE₅.lt he₄))
  · exact ok_throw_bind _ _ _ _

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

/-- A leaf's type holds with only its levels known well formed. -/
theorem ok_leafTy (hM : MetaK env) {st : St} {c e : Nat} (hS : StOK env U st) (hx : CxOK env cx st)
    (hc : c < st.cx.size) (he : e < st.s.size) :
    Ok env U (M.leafTy cx c e) st (fun r st' => ∀ t, r = some t → CheckQ env U c e t st') := by
  unfold M.leafTy
  refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hnx => ?_
  have hc₁ := hE₁.clt hc
  split
  · rename_i i
    refine ok_bind _ (ok_bvarTy hS₁ hc₁) fun j st₂ hS₂ hE₂ hj => ok_pure _ hS₂ fun t ht => ?_
    cases ht
    refine ⟨hj.1, fun Δ l Γ' W hΓ _ => ?_⟩
    rw [Γx_ext hS₁ hE₂ hc₁] at W
    rw [(tm_node hS₁ hE₂ hnx).2.2]
    exact .bvar (Lookup.weak' W (hj.2 Δ))
  · rename_i l
    refine ok_bind _ (ok_intern hS₁ (x := .sort l.succ) trivial) fun j st₂ hS₂ hE₂ hj =>
      ok_pure _ hS₂ fun t ht => ?_
    cases ht
    refine ⟨hj.1, fun Δ ρ Γ' W hΓ hl => ?_⟩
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
        refine ok_bind _ (ok_instLC hS₁ hty) fun j st₂ hS₂ hE₂ hj => ok_pure _ hS₂ fun t ht => ?_
        cases ht
        refine ⟨hj.1, fun Δ ρ Γ' W hΓ hl => ?_⟩
        rw [(tm_node hS₁ hE₂ hnx).2.2] at hl ⊢
        rw [hj.2, htmty]
        have hls : ∀ l ∈ ls, l.WF U := hl
        have hlen : ls.length = ci.uvars := by rw [hcu]; exact (beq_iff_eq.1 huv).symm
        show env.HasType U Γ' _ ((storeSide ls ci.type).lift' ρ)
        rw [lift'_closed (closedN_storeSide (hM.ordered.closedC hci)) ρ]
        exact hasType_const_storeSide hM (Γ := Γ') hci hls hlen
      · exact ok_throw _ _ _
    · exact ok_throw _ _ _
  · exact ok_pure _ hS₁ fun t ht => nomatch ht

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

theorem infer_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : InferOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.infer.eq_2]
  refine ok_bind _ (ok_ctxFor hS) fun c' st₁ hS₁ hE₁ hc' => ?_
  refine ok_weaken (P := InferQ env U c' e) ?_ fun r _ _ _ hq => InferQ.of_ctxFor hc' hq
  have hc₁ : c' < st₁.cx.size := by
    rcases hc' with rfl | rfl
    · exact hS₁.cx0
    · exact hE₁.clt hc
  refine ok_bind _ (ok_leafTy hM hS₁ (hx.ext hE₁) hc₁ (hE₁.lt he)) fun o st₂ hS₂ hE₂ ho => ?_
  have E2 := hE₁.trans hE₂
  have hc₂ := hE₂.clt hc₁
  have he₂ := E2.lt he
  split
  · rename_i t
    have hq := ho t rfl
    exact ok_pure _ hS₂ ⟨hq.1, fun Δ l Γ' W hΓ hw => hq.2 Δ l Γ' W hΓ (levelsWF_of_lift' (levelsWF_of_wf hΓ hw))⟩
  extract_lets fin
  have hfin : ∀ r st', StOK env U st' → st₂.Ext st' → InferQ env U c' e r st' →
      Ok env U (fin r) st' (InferQ env U c' e) := by
    intro r st' hS' hE' hq
    simp only [fin]
    refine ok_bind _ (ok_insert_inf hS' (hE'.clt hc₂) (hE'.lt he₂) hq) fun _ st'' hS'' hE'' _ => ?_
    exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.clt hc₂) (hE'.lt he₂))
  refine ok_bind _ (ok_get hS₂) fun a st₃ hS₃ hE₃ ha => ?_
  subst ha
  split
  · rename_i r hr; exact ok_pure _ hS₃ (hS₃.inf hr).2.2
  have hc₃ := hE₃.clt hc₂
  have he₃ := hE₃.lt he₂
  refine ok_bind _ (ok_lowerPair hS₃ (by rw [(E2.trans hE₃).btrue]; exact (E2.trans hE₃).lt hx.btrue.1) he₃ he₃ hc₃)
    fun o stL hSL hEL ho => ?_
  rcases o with _ | ⟨j, k, co, e', s'⟩
  rotate_left
  · -- the outer type, lifted, with no witness (InferQ.of_lowerAt)
    obtain ⟨hco, he', -, hlow, htm, -⟩ := ho j k co e' s' rfl
    dsimp only
    refine ok_bind _ (ih.infer co e' stL hSL (hx.ext ((E2.trans hE₃).trans hEL)) hco he')
      fun r' st₅ hS₅ hE₅ hr' => ?_
    refine ok_bind _ (ok_lift hS₅ hr'.1) fun r st₆ hS₆ hE₆ hr => ?_
    have G6 : stL.Ext st₆ := hE₅.trans hE₆
    exact hfin r st₆ hS₆ (hE₃.trans (hEL.trans G6))
      (InferQ.of_lowerAt (hlow.ext hSL G6 (hEL.clt hc₃) hco) (tm_liftNk_ext G6 (hEL.lt he₃) he' htm)
        (by rw [hr.2, hE₆.store.tm r' hr'.1]) hr.1 (hr'.ext hS₅ hE₆ (hE₅.clt hco) (hE₅.lt he')))
  dsimp (config := { zeta := false }) only
  have hE₃ := hE₃.trans hEL
  refine ok_bind _ (ok_tick hSL) fun _ st₄ hS₄ hE₄ _ => ?_
  refine ok_bind _ (ok_node hS₄) fun y st₅ hS₅ hE₅ hny => ?_
  have E5 := hE₃.trans (hE₄.trans hE₅)
  have G5 := hE₃.trans (hE₄.trans hE₅)
  split
  · rename_i f0 a0
    refine ok_bind _ (ok_spine hS₅ (G5.lt he₂)) fun p st₆ hS₆ hE₆ hp => ?_
    obtain ⟨f, args⟩ := p
    obtain ⟨hf, hargs, htm⟩ := hp
    dsimp (config := { zeta := false }) only
    have G6 := G5.trans hE₆
    refine ok_bind _ (ih.infer c' f st₆ hS₆ (hx.ext (E2.trans G6)) (G6.clt hc₂) hf) fun ty st₇ hS₇ hE₇ hty => ?_
    -- the loop's invariant: `t0` is the body of `f`'s type under the Π's walked so far, whose arguments `pend`
    -- (innermost first) are not yet substituted; the substituted type types the spine's first `k` arguments
    let PS : St → List Nat → List VExpr := fun stA pend => (pend.map stA.s.tm).reverse
    let P : List Nat → Nat × List Nat → St → Prop := fun rem p stA => ∃ k, rem = args.drop k ∧ st₆.Ext stA ∧
      p.1 < stA.s.size ∧ (∀ x ∈ p.2, x < stA.s.size) ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx stA c' Δ) Γ' →
        OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((stA.s.tm e).lift' l) →
        env.HasType U Γ' ((stA.s.tmApps (stA.s.tm f) (args.take k)).lift' l)
          ((instSeq (stA.s.tm p.1) (PS stA p.2) 0).lift' l)
    have hspine : ∀ stA : St, st₆.Ext stA → stA.s.tmApps (stA.s.tm f) args = stA.s.tm e := fun stA h => by
      rw [Store.tmApps_le h.store hargs, h.store.tm f hf, h.store.tm e (G6.lt he₂)]; exact htm
    have hinit : P args (ty, []) st₇ := ⟨0, rfl, hE₇, hty.1, fun x hx => by simp at hx,
      fun Δ l Γ' W hΓ hw => by
        rw [← hspine st₇ hE₇, Store.tmApps_eq', lift'_foldl_app] at hw
        exact hty.2 Δ l Γ' W hΓ (VExpr.WF.apps_inv hM hΓ hw).1⟩
    have hPS : ∀ (stX stY : St) (pend : List Nat), stX.s.Le stY.s → (∀ x ∈ pend, x < stX.s.size) →
        PS stY pend = PS stX pend := fun stX stY pend hle hp => by
      simp only [PS]; rw [List.map_congr_left (fun x hx => hle.tm x (hp x hx))]
    -- the pending arguments substituted in one pass
    have hflush : ∀ (stA : St) (t0 : Nat) (pend : List Nat), StOK env U stA → t0 < stA.s.size →
        (∀ x ∈ pend, x < stA.s.size) → Ok env U (M.flushInst t0 pend) stA
          (fun j st' => j < st'.s.size ∧ st'.s.tm j = instSeq (stA.s.tm t0) (PS stA pend) 0) := by
      intro stA t0 pend hSA ht hp
      unfold M.flushInst
      split
      · rename_i h
        obtain rfl := List.isEmpty_iff.1 h
        exact ok_pure _ hSA ⟨ht, rfl⟩
      · intro j st' h
        obtain ⟨hS', hE, hj, htj⟩ := ok_instMany hSA ht (fun r hr => hp r (by simpa using hr)) j st' h
        exact ⟨hS', hE, hj, by rw [htj]; simp [ManyArgs, PS]⟩
    refine ok_bind _ (ok_forIn P ?step args (ty, []) st₇ hS₇ hinit) fun r st₈ hS₈ hE₈ hr => ?_
    · intro a rem p stA hSA hPA
      obtain ⟨t0, pend⟩ := p
      obtain ⟨k, hk, hEA, hb, hpd, hP⟩ := hPA
      dsimp only at hb hpd hP ⊢
      obtain ⟨hrem, htake⟩ := drop_cons_take hk.symm
      have ha : a < st₆.s.size := hargs a (List.mem_of_mem_take (by rw [htake]; simp))
      have GA := G6.trans hEA
      have haA : a < stA.s.size := hEA.lt ha
      refine ok_bind _ (ok_node hSA) fun z stB hSB hEB hz => ?_
      have GB := GA.trans hEB
      have hΓB : ∀ Δ, Γx stB c' Δ = Γx stA c' Δ := fun Δ => Γx_ext hSA hEB (GA.clt hc₂) Δ
      have hpdB : ∀ x ∈ pend, x < stB.s.size := fun x hx => hEB.lt (hpd x hx)
      have haB : a < stB.s.size := hEB.lt haA
      have hPSB : (pend.map stB.s.tm).reverse = PS stA pend := hPS stA stB pend hEB.store hpd
      -- a Π type of the first `k` arguments applies to `a`
      have happ : ∀ stX : St, stA.Ext stX → ∀ Δ l Γ', Ctx.Lift' l (Γx stA c' Δ) Γ' → OnCtx Γ' (env.IsType U) →
          VExpr.WF env U Γ' ((stA.s.tm e).lift' l) →
          ∀ A' B', env.HasType U Γ' ((stA.s.tmApps (stA.s.tm f) (args.take k)).lift' l) (.forallE A' B') →
            env.HasType U Γ' ((stX.s.tmApps (stX.s.tm f) (args.take (k + 1))).lift' l)
              (B'.inst ((stX.s.tm a).lift' l)) := by
        intro stX hEX Δ l Γ' W hΓ hw A' B' hpi'
        have hfA : stX.s.tm f = stA.s.tm f := hEX.store.tm f (hEA.lt hf)
        have hargsA : ∀ x ∈ args.take k, x < stA.s.size := fun x hx => hEA.lt (hargs x (List.mem_of_mem_take hx))
        rw [htake, Store.tmApps_le hEX.store (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hargsA x hx
          · simp at hx; subst hx; exact haA), hfA, Store.tmApps_eq', List.map_append, List.foldl_append]
        have hwk : VExpr.WF env U Γ' (.app (((List.map stA.s.tm (args.take k)).foldl .app (stA.s.tm f)).lift' l)
            ((stA.s.tm a).lift' l)) := by
          rw [← hspine stA hEA, Store.tmApps_eq'] at hw
          have h2 : args = args.take (k + 1) ++ args.drop (k + 1) := (List.take_append_drop _ _).symm
          rw [h2, htake, List.map_append, List.map_append, List.foldl_append, List.foldl_append,
            lift'_foldl_app] at hw
          exact (VExpr.WF.apps_inv hM hΓ hw).1
        rw [Store.tmApps_eq'] at hpi'
        have := hasType_app_of_pi hM hΓ hpi' hwk
        rw [hEX.store.tm a haA]
        simpa using this
      split
      · -- the body is a Π: its codomain, with `a` pending
        rename_i A B
        obtain ⟨-, hA, hB, hpi⟩ := tm_bin (mk := .pi) (mkV := .forallE) hSB (.refl _) (fun _ => rfl) id hz
        refine ok_pure _ hSB ⟨(B, a :: pend), rfl, k + 1, hrem, hEA.trans hEB, hB, ?_, fun Δ l Γ' W hΓ hw => ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact haB
          · exact hpdB x hx
        · rw [hΓB] at W
          rw [hEB.store.tm e (GA.lt he₂)] at hw
          have hpre := hP Δ l Γ' W hΓ hw
          rw [← hEB.store.tm t0 hb, hpi, instSeq_forallE] at hpre
          have hpre' := happ stB hEB Δ l Γ' W hΓ hw _ _ hpre
          show env.HasType U _ _ ((instSeq (stB.s.tm B) ((a :: pend).map stB.s.tm).reverse 0).lift' l)
          rw [List.map_cons, List.reverse_cons, hPSB, ← instSeq_snoc, VExpr.lift'_inst_hi]
          exact hpre'
      · -- another body: substitute the pending arguments, `whnf`, and the result must be a Π
        refine ok_bind _ (hflush stB t0 pend hSB (hEB.lt hb) hpdB) fun b stC hSC hEC hbq => ?_
        have GC := GB.trans hEC
        refine ok_bind _ (ih.whnf c' b stC hSC (hx.ext (E2.trans GC)) (GC.clt hc₂) hbq.1)
          fun ty' stD hSD hED hred => ?_
        have GD := GC.trans hED
        refine ok_bind _ (ok_node hSD) fun z2 stE hSE hEE hz2 => ?_
        have GE := GD.trans hEE
        have hEAE : stA.Ext stE := hEB.trans (hEC.trans (hED.trans hEE))
        split
        · rename_i A B
          obtain ⟨-, hA, hB, hpi⟩ := tm_bin (mk := .pi) (mkV := .forallE) hSE (.refl _) (fun _ => rfl) id hz2
          refine ok_pure _ hSE ⟨(B, [a]), rfl, k + 1, hrem, hEA.trans (hEB.trans (hEC.trans (hED.trans hEE))),
            hB, ?_, fun Δ l Γ' W hΓ hw => ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx; subst hx
            exact hEAE.lt haA
          · have hΓE : Γx stE c' Δ = Γx stA c' Δ := Γx_ext hSA hEAE (GA.clt hc₂) Δ
            rw [hΓE] at W
            rw [hEAE.store.tm e (GA.lt he₂)] at hw
            have hpre := hP Δ l Γ' W hΓ hw
            have hCD : stD.s.tm b = stC.s.tm b := hED.store.tm b hbq.1
            have hbA : stC.s.tm b = instSeq (stA.s.tm t0) (PS stA pend) 0 := by
              rw [hbq.2, hEB.store.tm t0 hb]
              exact congrArg (fun L => instSeq (stA.s.tm t0) L 0) hPSB
            have hpi' : env.HasType U Γ' ((stA.s.tmApps (stA.s.tm f) (args.take k)).lift' l)
                (.forallE ((stE.s.tm A).lift' l) ((stE.s.tm B).lift' (.cons l))) := by
              refine hasType_of_red hM hΓ hpre fun hwT => ?_
              have hΓD : Γx stD c' Δ = Γx stA c' Δ := Γx_ext hSA (hEB.trans (hEC.trans hED)) (GA.clt hc₂) Δ
              have := hred.2 Δ l Γ' (by rwa [hΓD]) hΓ (by rw [hCD, hbA]; exact hwT)
              rw [hCD, hbA, ← hEE.store.tm ty' hred.1, hpi] at this
              exact this
            have hpre' := happ stE hEAE Δ l Γ' W hΓ hw _ _ hpi'
            show env.HasType U _ _ (((stE.s.tm B).inst (stE.s.tm a)).lift' l)
            rw [VExpr.lift'_inst_hi]
            exact hpre'
        · exact ok_throw_bind _ _ _ _
    · obtain ⟨k, hk, hE68, hr1, hr2, hr3⟩ := hr
      have htk : args.take k = args := List.take_of_length_le (List.drop_eq_nil_iff.1 hk.symm)
      refine ok_bind _ (hflush st₈ r.1 r.2 hS₈ hr1 hr2) fun j st₉ hS₉ hE₉ hj => ?_
      have G8 := G6.trans hE68
      refine hfin j st₉ hS₉ (G8.trans hE₉) ⟨hj.1, fun Δ l Γ' W hΓ hw => ?_⟩
      have hΓ9 : Γx st₉ c' Δ = Γx st₈ c' Δ := Γx_ext hS₈ hE₉ (G8.clt hc₂) Δ
      rw [hΓ9] at W
      rw [hE₉.store.tm e (G8.lt he₂)] at hw
      have := hr3 Δ l Γ' W hΓ hw
      rw [htk, hspine st₈ hE68] at this
      rw [hj.2, hE₉.store.tm e (G8.lt he₂)]
      exact this
  · rename_i A b
    obtain ⟨-, hA, hb, htm⟩ := tm_bin (mk := .lam) (mkV := .lam) hS₅ (.refl _) (fun _ => rfl) id hny
    refine ok_bind _ (ok_push hS₅ (G5.clt hc₂) hA) fun j st₆ hS₆ hE₆ hj => ?_
    have G6 := G5.trans hE₆
    refine ok_bind _ (ih.infer j b st₆ hS₆ (hx.ext (E2.trans G6)) hj.1 (hE₆.lt hb)) fun T st₇ hS₇ hE₇ hT => ?_
    have G7 := G6.trans hE₇
    refine ok_bind _ (ok_intern hS₇ (x := .pi A T) ⟨(hE₆.trans hE₇).lt hA, hT.1⟩) fun r st₈ hS₈ hE₈ hr => ?_
    refine hfin r st₈ hS₈ (G7.trans hE₈) ⟨hr.1, fun Δ l Γ' W hΓ hw => ?_⟩
    have G8 := G7.trans hE₈
    have hΓ8 : Γx st₈ c' Δ = Γx st₂ c' Δ := Γx_ext hS₂ G8 hc₂ Δ
    have hj7 : Γx st₇ j Δ = st₅.s.tm A :: Γx st₂ c' Δ := by
      rw [Γx_ext hS₆ hE₇ hj.1, hj.2 Δ, Γx_ext hS₂ G6 hc₂, hE₆.store.tm A hA]
    have F7 := hE₆.trans hE₇
    have F8 := F7.trans hE₈
    rw [hΓ8] at W
    rw [F8.store.tm e (G5.lt he₂), htm] at hw ⊢
    rw [hr.2]
    show env.HasType U _ _ ((VExpr.forallE (st₇.s.tm A) (st₇.s.tm T)).lift' l)
    rw [F7.store.tm A hA]
    simp only [VExpr.lift'] at hw ⊢
    obtain ⟨⟨u, hAu⟩, hbw⟩ := hw.lam_inv hM.ordered hΓ
    have W7 : Ctx.Lift' (.cons l) (Γx st₇ j Δ) ((st₅.s.tm A).lift' l :: Γ') := by rw [hj7]; exact .cons W
    have hbT := hT.2 Δ _ _ W7 ⟨hΓ, _, hAu⟩ (by rw [F7.store.tm b hb]; exact hbw)
    rw [F7.store.tm b hb] at hbT
    exact .lamDF hAu hbT
  · rename_i A B
    obtain ⟨-, hA, hB, htm⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₅ (.refl _) (fun _ => rfl) id hny
    refine ok_bind _ (ih.sortOf c' A st₅ hS₅ (hx.ext (E2.trans G5)) (G5.clt hc₂) hA) fun u st₆ hS₆ hE₆ hu => ?_
    have G6 := G5.trans hE₆
    refine ok_bind _ (ok_push hS₆ (G6.clt hc₂) (hE₆.lt hA)) fun j st₇ hS₇ hE₇ hj => ?_
    have G7 := G6.trans hE₇
    have F7 := hE₆.trans hE₇
    refine ok_bind _ (ih.sortOf j B st₇ hS₇ (hx.ext (E2.trans G7)) hj.1 (F7.lt hB)) fun v st₈ hS₈ hE₈ hv => ?_
    have G8 := G7.trans hE₈
    have F8 := F7.trans hE₈
    refine ok_bind _ (ok_intern hS₈ (x := .sort (u.imax v)) trivial) fun r st₉ hS₉ hE₉ hr => ?_
    have G9 := G8.trans hE₉
    have F9 := F8.trans hE₉
    refine hfin r st₉ hS₉ G9 ⟨hr.1, fun Δ l Γ' W hΓ hw => ?_⟩
    rw [Γx_ext hS₂ G9 hc₂] at W
    rw [F9.store.tm e (G5.lt he₂), htm] at hw ⊢
    rw [hr.2]
    show env.HasType U _ _ (.sort (SpecK.NatOps.lnorm (u.imax v)))
    simp only [VExpr.lift'] at hw ⊢
    obtain ⟨_, hw⟩ := hw
    obtain ⟨hAt, hBt⟩ := VEnv.HasType.forallE_inv hM.ordered hw
    have hΓ6 := Γx_ext hS₂ G6 hc₂ Δ
    have hAu := hu Δ l Γ' (by rwa [hΓ6]) hΓ (by rw [hE₆.store.tm A hA]; exact let ⟨_, h⟩ := hAt; ⟨_, h⟩)
    rw [hE₆.store.tm A hA] at hAu
    have hj8 : Γx st₈ j Δ = st₅.s.tm A :: Γx st₂ c' Δ := by
      rw [Γx_ext hS₇ hE₈ hj.1, hj.2 Δ, Γx_ext hS₂ G7 hc₂, F7.store.tm A hA]
    have W8 : Ctx.Lift' (.cons l) (Γx st₈ j Δ) ((st₅.s.tm A).lift' l :: Γ') := by rw [hj8]; exact .cons W
    have hBv := hv Δ _ _ W8 ⟨hΓ, hAt⟩ (by rw [F8.store.tm B hB]; exact let ⟨_, h⟩ := hBt; ⟨_, h⟩)
    rw [F8.store.tm B hB] at hBv
    have hu' : u.WF U := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hAu; VEnv.HasType.sort_inv hM.ordered h
    have hv' : v.WF U :=
      let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered (Γ := (st₅.s.tm A).lift' l :: Γ') ⟨hΓ, hAt⟩ hBv; VEnv.HasType.sort_inv hM.ordered h
    exact .defeqDF (.sortDF (l := u.imax v) ⟨hu', hv'⟩ (lnorm_wf (l := u.imax v) ⟨hu', hv'⟩) (equiv_lnorm _))
      (.forallEDF hAu hBv)
  · exact ok_throw _ _ _
theorem ok_insert_chk {st : St} {c e t : Nat} (hS : StOK env U st) (hc : c < st.cx.size) (he : e < st.s.size)
    (hq : CheckQ env U c e t st) :
    Ok env U (modify fun st : St => { st with chk := st.chk.insert (c, e) t }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  refine ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, fun hm => ?_, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  rw [Std.HashMap.getElem?_insert] at hm
  split at hm
  · rename_i heq
    simp only [beq_iff_eq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hm; exact ⟨hc, he, hq⟩
  · exact hS.chk hm

/-- The eager flag chooses moves only: the checker's reading of the environment is the same. -/
theorem CxOK.eager {st : St} (hx : CxOK env cx st) : CxOK env { cx with eager := true } st :=
  ⟨hx.cty, hx.ds, hx.iota, hx.projs, hx.fams, hx.zero, hx.succ, hx.btrue, hx.dbl⟩

theorem ok_isEagerReduce {st : St} {a : Nat} (hS : StOK env U st) (ha : a < st.s.size) :
    Ok env U (M.isEagerReduce a) st (fun _ _ => True) := by
  unfold M.isEagerReduce
  refine ok_bind _ (ok_spine hS ha) fun p st₁ hS₁ _ _ => ?_
  obtain ⟨h, args⟩ := p
  dsimp (config := { zeta := false }) only
  exact ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ _ _ => ok_pure _ hS₂ trivial

/-- `headName` builds an error message: it reads the state and changes nothing. -/
theorem ok_headName {st : St} {i : Nat} (hS : StOK env U st) : Ok env U (M.headName i) st (fun _ _ => True) := by
  unfold M.headName
  refine ok_bind (fun _ _ => True) (ok_same hS fun a st' h => ?_) fun p st₁ hS₁ _ _ => ?_
  · have e : M.spine i st = .ok (st.s.spine i) st := rfl
    rw [e] at h; cases h; exact ⟨rfl, trivial⟩
  · obtain ⟨h, _⟩ := p
    dsimp (config := { zeta := false }) only
    exact ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ _ _ => ok_pure _ hS₂ trivial

theorem check_succ (hM : MetaK env) (hI : ProjInj env cx) (ih : ∀ cx', ProjInj env cx' → ChecksOK env U cx' n) :
    CheckOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.check.eq_2]
  refine ok_bind _ (ok_ctxFor hS) fun c' st₁ hS₁ hE₁ hc' => ?_
  refine ok_weaken (P := CheckQ env U c' e) ?_ fun r _ _ _ hq => CheckQ.of_ctxFor hc' hq
  have hc₁ : c' < st₁.cx.size := by
    rcases hc' with rfl | rfl
    · exact hS₁.cx0
    · exact hE₁.clt hc
  refine ok_bind _ (ok_leafTy hM hS₁ (hx.ext hE₁) hc₁ (hE₁.lt he)) fun o st₂ hS₂ hE₂ ho => ?_
  have E2 := hE₁.trans hE₂
  have hc₂ := hE₂.clt hc₁
  have he₂ := E2.lt he
  split
  · rename_i t
    exact ok_pure _ hS₂ (ho t rfl)
  extract_lets fin
  have hfin : ∀ r st', StOK env U st' → st₂.Ext st' → CheckQ env U c' e r st' →
      Ok env U (fin r) st' (CheckQ env U c' e) := by
    intro r st' hS' hE' hq
    simp only [fin]
    refine ok_bind _ (ok_insert_chk hS' (hE'.clt hc₂) (hE'.lt he₂) hq) fun _ st'' hS'' hE'' _ => ?_
    exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.clt hc₂) (hE'.lt he₂))
  refine ok_bind _ (ok_get hS₂) fun a st₃ hS₃ hE₃ ha => ?_
  subst ha
  split
  · rename_i r hr; exact ok_pure _ hS₃ (hS₃.chk hr).2.2
  have hc₃ := hE₃.clt hc₂
  have he₃ := hE₃.lt he₂
  refine ok_bind _ (ok_lowerPair hS₃ (by rw [(E2.trans hE₃).btrue]; exact (E2.trans hE₃).lt hx.btrue.1) he₃ he₃ hc₃)
    fun o stL hSL hEL ho => ?_
  rcases o with _ | ⟨j, k, co, e', s'⟩
  rotate_left
  · -- the outer check, lifted, with no witness (CheckQ.of_lowerAt)
    obtain ⟨hco, he', -, hlow, htm, -⟩ := ho j k co e' s' rfl
    dsimp only
    refine ok_bind _ ((ih cx hI).check co e' stL hSL (hx.ext ((E2.trans hE₃).trans hEL)) hco he')
      fun r' st₅ hS₅ hE₅ hr' => ?_
    refine ok_bind _ (ok_lift hS₅ hr'.1) fun r st₆ hS₆ hE₆ hr => ?_
    have G6 : stL.Ext st₆ := hE₅.trans hE₆
    have hq : CheckQ env U c' e r st₆ :=
      CheckQ.of_lowerAt (hlow.ext hSL G6 (hEL.clt hc₃) hco) (tm_liftNk_ext G6 (hEL.lt he₃) he' htm)
        (by rw [hr.2, hE₆.store.tm r' hr'.1]) hr.1 (hr'.ext hS₅ hE₆ (hE₅.clt hco) (hE₅.lt he'))
    have F6 := hEL.trans G6
    refine ok_bind _ (ok_insert_chk hS₆ (F6.clt hc₃) (F6.lt he₃) hq) fun _ st₇ hS₇ hE₇ _ => ?_
    exact ok_pure _ hS₇ (hq.ext hS₆ hE₇ (F6.clt hc₃) (F6.lt he₃))
  dsimp (config := { zeta := false }) only
  have hE₃ := hE₃.trans hEL
  refine ok_bind _ (ok_tick hSL) fun _ st₄₀ hS₄₀ hE₄₀ _ => ?_
  refine ok_bind _ ((ih cx hI).checkProj c' e st₄₀ hS₄₀ (hx.ext (E2.trans (hE₃.trans hE₄₀)))
    ((hE₃.trans hE₄₀).clt hc₂) ((hE₃.trans hE₄₀).lt he₂)) fun o st₄ hS₄ hE₄' ho => ?_
  have hE₄ := hE₄₀.trans hE₄'
  refine ok_bind _ (ok_node hS₄) fun y st₅ hS₅ hE₅ hny => ?_
  have G5 := hE₃.trans (hE₄.trans hE₅)
  split
  · rename_i _ T
    exact hfin T st₅ hS₅ G5 ((ho T rfl).ext hS₄ hE₅ ((hE₃.trans hE₄).clt hc₂) ((hE₃.trans hE₄).lt he₂))
  · rename_i f a
    obtain ⟨-, hf, ha, htm⟩ := tm_bin (mk := .app) (mkV := .app) hS₅ (.refl _) (fun _ => rfl) id hny
    refine ok_bind _ ((ih cx hI).check c' f st₅ hS₅ (hx.ext (E2.trans G5)) (G5.clt hc₂) hf)
      fun fT st₆ hS₆ hE₆ hfT => ?_
    have G6 := G5.trans hE₆
    extract_lets jp
    have hjp : ∀ fT' st₇, StOK env U st₇ → st₆.Ext st₇ → RedQ env U c' fT fT' st₇ →
        Ok env U (jp fT') st₇ (CheckQ env U c' e) := by
      intro fT' st₇ hS₇ hE₇ hred
      simp only [jp]
      have G7 := G6.trans hE₇
      refine ok_bind _ (ok_node hS₇) fun z st₈ hS₈ hE₈ hz => ?_
      have G8 := G7.trans hE₈
      split
      · rename_i A B
        obtain ⟨-, hA, hB, hpi⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₈ (.refl _) (fun _ => rfl) id hz
        have F8 := hE₆.trans (hE₇.trans hE₈)
        have ha₈ := F8.lt ha
        refine ok_bind _ ((ih cx hI).check c' a st₈ hS₈ (hx.ext (E2.trans G8)) (G8.clt hc₂) ha₈)
          fun aT st₉ hS₉ hE₉ haT => ?_
        have G9 := G8.trans hE₉
        refine ok_bind _ (ok_isEagerReduce hS₉ (hE₉.lt ha₈)) fun ea st₁₀ hS₁₀ hE₁₀ _ => ?_
        have G10 := G9.trans hE₁₀
        have hxA : CxOK env (if ea = true then { cx with eager := true } else cx) st₁₀ := by
          split
          · exact (hx.ext (E2.trans G10)).eager
          · exact hx.ext (E2.trans G10)
        refine ok_bind _ ((ih (if ea = true then { cx with eager := true } else cx) (by split <;> exact hI)).defeq c' A aT st₁₀ hS₁₀ hxA (G10.clt hc₂) ((hE₉.trans hE₁₀).lt hA)
          (hE₁₀.lt haT.1)) fun b st₁₁ hS₁₁ hE₁₁ hb => ?_
        split
        · rename_i hbt
          have M11 : st₈.Ext st₁₁ := hE₉.trans (hE₁₀.trans hE₁₁)
          refine ok_bind _ (ok_inst hS₁₁ (M11.lt hB) ((F8.trans M11).lt ha)) fun j st₁₂ hS₁₂ hE₁₂ hj => ?_
          have G12 := G10.trans (hE₁₁.trans hE₁₂)
          refine hfin j st₁₂ hS₁₂ G12 ⟨hj.1, fun Δ l Γ' W hΓ hl => ?_⟩
          have hΓe : ∀ (s' : St), st₂.Ext s' → Γx s' c' Δ = Γx st₂ c' Δ := fun s' h => Γx_ext hS₂ h hc₂ Δ
          rw [hΓe _ G12] at W
          rw [(F8.trans (M11.trans hE₁₂)).store.tm e (G5.lt he₂), htm] at hl ⊢
          rw [hj.2, M11.store.tm B hB, (F8.trans M11).store.tm a ha, VExpr.lift'_inst_hi]
          simp only [VExpr.lift']
          have hf' := hfT.2 Δ l Γ' (by rw [hΓe _ G6]; exact W) hΓ (by rw [hE₆.store.tm f hf]; exact hl.1)
          rw [hE₆.store.tm f hf] at hf'
          have hfpi : env.HasType U Γ' ((st₅.s.tm f).lift' l)
              (.forallE ((st₈.s.tm A).lift' l) ((st₈.s.tm B).lift' (.cons l))) := by
            refine hasType_of_red hM hΓ hf' fun hwT => ?_
            have := hred.2 Δ l Γ' (by rw [hΓe _ G7]; exact W) hΓ (by rw [hE₇.store.tm fT hfT.1]; exact hwT)
            rw [hE₇.store.tm fT hfT.1, ← hE₈.store.tm fT' hred.1, hpi] at this
            exact this
          have haTy := haT.2 Δ l Γ' (by rw [hΓe _ G9]; exact W) hΓ (by rw [(F8.trans hE₉).store.tm a ha]; exact hl.2)
          rw [(F8.trans hE₉).store.tm a ha] at haTy
          obtain ⟨_, hw⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hfpi
          obtain ⟨hAt, -⟩ := VEnv.HasType.forallE_inv hM.ordered hw
          have haTt := VEnv.IsDefEq.isType hM.ordered hΓ haTy
          have G11 := G10.trans hE₁₁
          have heq := hb hbt Δ l Γ' (by rw [hΓe _ G11]; exact W) hΓ
            (by rw [M11.store.tm A hA]; exact let ⟨_, h⟩ := hAt; ⟨_, h⟩)
            (by rw [(hE₁₀.trans hE₁₁).store.tm aT haT.1]; exact let ⟨_, h⟩ := haTt; ⟨_, h⟩)
          rw [M11.store.tm A hA, (hE₁₀.trans hE₁₁).store.tm aT haT.1] at heq
          obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hΓ hAt heq
          exact .appDF hfpi (.defeqDF hd.symm haTy)
        · exact ok_bind _ (ok_headName hS₁₁) fun _ _ h1 _ _ => ok_bind _ (ok_headName h1) fun _ _ h2 _ _ =>
            ok_bind _ (ok_headName h2) fun _ _ _ _ _ => ok_throw_bind _ _ _ _
      · exact ok_bind _ (ok_headName hS₈) fun _ _ _ _ _ => ok_throw_bind _ _ _ _
    refine ok_bind _ (ok_node hS₆) fun z stB hSB hEB hz => ?_
    split
    · exact hjp fT stB hSB hEB ⟨hEB.lt hfT.1, fun _ _ _ _ _ hw => VEnv.IsDefEqU.refl hw⟩
    · exact ok_bind _ ((ih cx hI).whnf c' fT stB hSB (hx.ext (E2.trans (G6.trans hEB))) ((G6.trans hEB).clt hc₂)
        (hEB.lt hfT.1)) fun fT' stC hSC hEC hred => hjp fT' stC hSC (hEB.trans hEC) hred
  · rename_i A b
    obtain ⟨-, hA, hb, htm⟩ := tm_bin (mk := .lam) (mkV := .lam) hS₅ (.refl _) (fun _ => rfl) id hny
    refine ok_bind _ ((ih cx hI).checkSort c' A st₅ hS₅ (hx.ext (E2.trans G5)) (G5.clt hc₂) hA)
      fun u st₆ hS₆ hE₆ hu => ?_
    have G6 := G5.trans hE₆
    refine ok_bind _ (ok_push hS₆ (G6.clt hc₂) (hE₆.lt hA)) fun j st₇ hS₇ hE₇ hj => ?_
    have G7 := G6.trans hE₇
    have F7 := hE₆.trans hE₇
    refine ok_bind _ ((ih cx hI).check j b st₇ hS₇ (hx.ext (E2.trans G7)) hj.1 (F7.lt hb)) fun T st₈ hS₈ hE₈ hT => ?_
    have G8 := G7.trans hE₈
    have F8 := F7.trans hE₈
    refine ok_bind _ (ok_intern hS₈ (x := .pi A T) ⟨F8.lt hA, hT.1⟩) fun r st₉ hS₉ hE₉ hr => ?_
    have G9 := G8.trans hE₉
    refine hfin r st₉ hS₉ G9 ⟨hr.1, fun Δ l Γ' W hΓ hl => ?_⟩
    rw [Γx_ext hS₂ G9 hc₂] at W
    rw [(F8.trans hE₉).store.tm e (G5.lt he₂), htm] at hl ⊢
    rw [hr.2]
    show env.HasType U _ _ ((VExpr.forallE (st₈.s.tm A) (st₈.s.tm T)).lift' l)
    rw [F8.store.tm A hA]
    simp only [VExpr.lift']
    have hΓ6 := Γx_ext hS₂ G6 hc₂ Δ
    have hAu := hu Δ l Γ' (by rwa [hΓ6]) hΓ (by rw [hE₆.store.tm A hA]; exact hl.1)
    rw [hE₆.store.tm A hA] at hAu
    have hj8 : Γx st₈ j Δ = st₅.s.tm A :: Γx st₂ c' Δ := by
      rw [Γx_ext hS₇ hE₈ hj.1, hj.2 Δ, Γx_ext hS₂ G7 hc₂, F7.store.tm A hA]
    have W8 : Ctx.Lift' (.cons l) (Γx st₈ j Δ) ((st₅.s.tm A).lift' l :: Γ') := by rw [hj8]; exact .cons W
    have hbT := hT.2 Δ _ _ W8 ⟨hΓ, _, hAu⟩ (by rw [F8.store.tm b hb]; exact hl.2)
    rw [F8.store.tm b hb] at hbT
    exact .lamDF hAu hbT
  · rename_i A B
    obtain ⟨-, hA, hB, htm⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₅ (.refl _) (fun _ => rfl) id hny
    refine ok_bind _ ((ih cx hI).checkSort c' A st₅ hS₅ (hx.ext (E2.trans G5)) (G5.clt hc₂) hA)
      fun u st₆ hS₆ hE₆ hu => ?_
    have G6 := G5.trans hE₆
    refine ok_bind _ (ok_push hS₆ (G6.clt hc₂) (hE₆.lt hA)) fun j st₇ hS₇ hE₇ hj => ?_
    have G7 := G6.trans hE₇
    have F7 := hE₆.trans hE₇
    refine ok_bind _ ((ih cx hI).checkSort j B st₇ hS₇ (hx.ext (E2.trans G7)) hj.1 (F7.lt hB))
      fun v st₈ hS₈ hE₈ hv => ?_
    have G8 := G7.trans hE₈
    have F8 := F7.trans hE₈
    refine ok_bind _ (ok_intern hS₈ (x := .sort (u.imax v)) trivial) fun r st₉ hS₉ hE₉ hr => ?_
    have G9 := G8.trans hE₉
    refine hfin r st₉ hS₉ G9 ⟨hr.1, fun Δ l Γ' W hΓ hl => ?_⟩
    rw [Γx_ext hS₂ G9 hc₂] at W
    rw [(F8.trans hE₉).store.tm e (G5.lt he₂), htm] at hl ⊢
    rw [hr.2]
    show env.HasType U _ _ (.sort (SpecK.NatOps.lnorm (u.imax v)))
    simp only [VExpr.lift']
    have hΓ6 := Γx_ext hS₂ G6 hc₂ Δ
    have hAu := hu Δ l Γ' (by rwa [hΓ6]) hΓ (by rw [hE₆.store.tm A hA]; exact hl.1)
    rw [hE₆.store.tm A hA] at hAu
    have hj8 : Γx st₈ j Δ = st₅.s.tm A :: Γx st₂ c' Δ := by
      rw [Γx_ext hS₇ hE₈ hj.1, hj.2 Δ, Γx_ext hS₂ G7 hc₂, F7.store.tm A hA]
    have W8 : Ctx.Lift' (.cons l) (Γx st₈ j Δ) ((st₅.s.tm A).lift' l :: Γ') := by rw [hj8]; exact .cons W
    have hBv := hv Δ _ _ W8 ⟨hΓ, _, hAu⟩ (by rw [F8.store.tm B hB]; exact hl.2)
    rw [F8.store.tm B hB] at hBv
    have hu' : u.WF U := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hAu; VEnv.HasType.sort_inv hM.ordered h
    have hv' : v.WF U :=
      let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered (Γ := (st₅.s.tm A).lift' l :: Γ') ⟨hΓ, _, hAu⟩ hBv
      VEnv.HasType.sort_inv hM.ordered h
    exact .defeqDF (.sortDF (l := u.imax v) ⟨hu', hv'⟩ (lnorm_wf (l := u.imax v) ⟨hu', hv'⟩) (equiv_lnorm _))
      (.forallEDF hAu hBv)
  · exact ok_throw _ _ _

theorem checkSort_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : CheckSortOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.checkSort.eq_2]
  refine ok_bind _ (ih.check c e st hS hx hc he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · rename_i u
    have hrm : st₂.s.tm r = .sort u :=
      (hE₃.store.tm r hq₂.1).symm.trans (tm_node hS₃ (.refl _) hnx).2.2
    refine ok_pure _ hS₃ fun Δ l Γ' W hΓ hl => ?_
    have hE := hE₁.trans (hE₂.trans hE₃)
    rw [Γx_ext hS hE hc] at W
    rw [hE.store.tm e he] at hl ⊢
    have hi := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm e he])
    rw [hE₁.store.tm e he] at hi
    exact hasType_sort_of_whnf hM hS hc hE₁ hE₂ hq₁.1 hq₂ hrm W hΓ hi
  · exact ok_throw _ _ _

theorem isProp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : IsPropOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.isProp.eq_2]
  refine ok_bind _ (ih.infer c e st hS hx hc he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · rename_i u
    have hrm : st₂.s.tm r = .sort u :=
      (hE₃.store.tm r hq₂.1).symm.trans (tm_node hS₃ (.refl _) hnx).2.2
    refine ok_pure _ hS₃ fun hb Δ l Γ' W hΓ hw => ?_
    have hE := hE₁.trans (hE₂.trans hE₃)
    rw [Γx_ext hS hE hc] at W
    rw [hE.store.tm e he] at hw ⊢
    have hi := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm e he])
    rw [hE₁.store.tm e he] at hi
    have hu := hasType_sort_of_whnf hM hS hc hE₁ hE₂ hq₁.1 hq₂ hrm W hΓ hi
    obtain ⟨_, hsu⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hu
    have hl : u.WF U := VEnv.HasType.sort_inv hM.ordered hsu
    exact .defeqDF (.sortDF hl trivial (SpecK.NatOps.levelEqB_sound hb)) hu
  · exact ok_pure _ hS₃ fun h => absurd h (by decide)

theorem ok_insert_neg {st : St} {k : Nat × Nat × Nat} (hS : StOK env U st) :
    Ok env U (modify fun st : St => let m := st.neg; let st := { st with neg := {} }; { st with neg := m.insert k }) st
      (fun _ _ => True) := by
  intro a st' h
  cases h
  exact ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem defeq_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.defeq.eq_2]
  refine ok_bind _ (ok_ctxFor2 hS) fun c' st₁ hS₁ hE₁ hc' => ?_
  refine ok_weaken (P := EqQ env U c' t s) ?_ fun r _ _ _ hq => EqQ.of_ctxFor hc' hq
  have hc₁ : c' < st₁.cx.size := by
    rcases hc' with rfl | rfl
    · exact hS₁.cx0
    · exact Nat.lt_of_lt_of_le hc hE₁.cxSize
  have ht₁ := Nat.lt_of_lt_of_le ht hE₁.store.size
  have hs₁ := Nat.lt_of_lt_of_le hs hE₁.store.size
  split
  · rename_i hts; subst hts
    exact ok_pure _ hS₁ fun _ _ _ _ _ _ hw _ => hw
  refine ok_bind _ (ok_get hS₁) fun a st₂ hS₂ hE₂ ha => ?_
  subst ha
  split
  · rename_i hm
    obtain ⟨-, -, -, hq⟩ := hS₂.eqv (Std.HashSet.contains_iff_mem.1 hm)
    exact ok_pure _ hS₂ hq
  refine ok_bind _ (ok_get hS₂) fun a st₂n hS₂n hE₂n ha => ?_
  subst ha
  split
  · exact ok_pure _ hS₂n fun h => absurd h Bool.false_ne_true
  have hE₂ := hE₂.trans hE₂n
  have hS₂ := hS₂n
  have hc₂ := hE₂.clt hc₁
  have ht₂ := hE₂.lt ht₁
  have hs₂ := hE₂.lt hs₁
  refine ok_bind _ (ok_lowerPair hS₂ (by rw [(hE₁.trans hE₂).btrue]; exact (hE₁.trans hE₂).lt hx.btrue.1)
    ht₂ hs₂ hc₂) fun o st₂' hS₂' hE₂' ho => ?_
  split
  · rename_i _ j k co t' s'
    obtain ⟨hco, ht', hs', hlow, htm, hsm⟩ := ho j k co t' s' rfl
    have G2 := hE₁.trans (hE₂.trans hE₂')
    refine ok_bind _ (ih.defeq co t' s' st₂' hS₂' (hx.ext G2) hco ht' hs')
      fun r st₅ hS₅ hE₅ hq => ?_
    have F5 := hE₅
    have H2 := hE₂.trans hE₂'
    have hq' : EqQ env U c' t s r st₅ :=
      EqQ.of_lowerAt (hlow.ext hS₂' F5 (H2.clt hc₁) hco) (tm_liftNk_ext F5 (hE₂'.lt ht₂) ht' htm)
        (tm_liftNk_ext F5 (hE₂'.lt hs₂) hs' hsm) hq
    have H5 := H2.trans F5
    split
    · rename_i hr
      refine ok_bind _ (ok_insert_eqv hS₅ (H5.clt hc₁) (H5.lt ht₁) (H5.lt hs₁) (hr ▸ hq')) fun _ st₆ hS₆ hE₆ _ => ?_
      exact ok_pure _ hS₆ (hq'.ext hS₅ hE₆ (H5.clt hc₁) (H5.lt ht₁) (H5.lt hs₁))
    · exact ok_pure _ hS₅ hq'
  have hS₂ := hS₂'
  have hE₂ := hE₂.trans hE₂'
  refine ok_bind _ (ok_tick hS₂) fun _ st₃ hS₃ hE₃ _ => ?_
  have hE₁₃ := hE₂.trans hE₃
  refine ok_bind _ (ih.defeqCore c' t s st₃ hS₃ (hx.ext (hE₁.trans hE₁₃)) (Nat.lt_of_lt_of_le hc₁ hE₁₃.cxSize)
    (Nat.lt_of_lt_of_le ht₁ hE₁₃.store.size) (Nat.lt_of_lt_of_le hs₁ hE₁₃.store.size)) fun r st₄ hS₄ hE₄ hq => ?_
  have hE₁₄ := hE₁₃.trans hE₄
  split
  · rename_i hr
    refine ok_bind _ (ok_insert_eqv hS₄ (Nat.lt_of_lt_of_le hc₁ hE₁₄.cxSize) (Nat.lt_of_lt_of_le ht₁ hE₁₄.store.size)
      (Nat.lt_of_lt_of_le hs₁ hE₁₄.store.size) (hr ▸ hq)) fun _ st₅ hS₅ hE₅ _ => ?_
    exact ok_pure _ hS₅ (hq.ext hS₄ hE₅ (Nat.lt_of_lt_of_le hc₁ hE₁₄.cxSize) (Nat.lt_of_lt_of_le ht₁ hE₁₄.store.size)
      (Nat.lt_of_lt_of_le hs₁ hE₁₄.store.size))
  · rename_i hr
    refine ok_bind _ (ok_insert_neg hS₄) fun _ st₅ hS₅ _ _ => ?_
    exact ok_pure _ hS₅ fun h => absurd h hr

theorem quick_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : QuickOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.quick.eq_2]
  split
  · rename_i hts; subst hts; exact ok_pure _ hS fun _ _ _ _ _ _ hw _ => hw
  refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hnx => ?_
  refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ hny => ?_
  have hE := hE₁.trans hE₂
  have hc₂ := hE.clt hc
  have ht₂ := hE.lt ht
  have hs₂ := hE.lt hs
  have hx₂ := hx.ext hE
  split
  · obtain ⟨-, hA, hb, htm⟩ := tm_bin (mk := .lam) (mkV := .lam) hS₁ hE₂ (fun _ => rfl) id hnx
    obtain ⟨-, hA', hb', hsm⟩ := tm_bin (mk := .lam) (mkV := .lam) hS₂ (.refl _) (fun _ => rfl) id hny
    exact ok_binderEq ih (IsDefEqU.lam_congr hM) hS₂ hx₂ hc₂ ht₂ hs₂ (hE₂.lt hA) (hE₂.lt hb) hA' hb' htm hsm fun _ _ _ => rfl
  · obtain ⟨-, hA, hb, htm⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₁ hE₂ (fun _ => rfl) id hnx
    obtain ⟨-, hA', hb', hsm⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₂ (.refl _) (fun _ => rfl) id hny
    exact ok_binderEq ih (IsDefEqU.forallE_congr hM) hS₂ hx₂ hc₂ ht₂ hs₂ (hE₂.lt hA) (hE₂.lt hb) hA' hb' htm hsm fun _ _ _ => rfl
  · rename_i u v
    have htm := (tm_node hS₁ hE₂ hnx).2.2
    have hsm := (tm_node hS₂ (.refl _) hny).2.2
    refine ok_pure _ hS₂ fun hr Δ l Γ' W hΓ hwt hws => ?_
    have hr' : levelEqU u v = true := by simpa using hr
    rw [htm] at hwt ⊢
    rw [hsm] at hws ⊢
    obtain ⟨_, hw⟩ := hwt
    obtain ⟨_, hw'⟩ := hws
    exact ⟨_, .sortDF (VEnv.HasType.sort_inv hM.ordered hw) (VEnv.HasType.sort_inv hM.ordered hw')
      (levelEqU_sound hr')⟩
  · refine ok_bind _ (ok_litOf hS₂) fun _ st₃ hS₃ _ _ => ?_
    refine ok_bind _ (ok_litOf hS₃) fun _ st₄ hS₄ _ _ => ?_
    split
    · exact ok_pure _ hS₄ fun h => absurd h (by decide)
    · exact ok_pure _ hS₄ fun h => absurd h (by decide)

theorem IsDefEqU.wf_right {Γ : List VExpr} {a b : VExpr} (h : env.IsDefEqU U Γ a b) : VExpr.WF env U Γ b :=
  let ⟨_, h⟩ := h; ⟨_, h.hasType.2⟩

theorem EqQ.symm {st : St} {c t s : Nat} {b : Bool} (h : EqQ env U c t s b st) : EqQ env U c s t b st :=
  fun hb Δ l Γ' W hΓ hws hwt => (h hb Δ l Γ' W hΓ hwt hws).symm

/-- An equality of reducts is an equality of the terms. -/
theorem EqQ.of_red (hM : MetaK env) {st : St} {c t s tn sn : Nat} {b : Bool} (ht : RedQ env U c t tn st)
    (hs : RedQ env U c s sn st) (h : EqQ env U c tn sn b st) : EqQ env U c t s b st := by
  intro hb Δ l Γ' W hΓ hwt hws
  have h1 := ht.2 Δ l Γ' W hΓ hwt
  have h2 := hs.2 Δ l Γ' W hΓ hws
  exact IsDefEqU.trans hM hΓ (IsDefEqU.trans hM hΓ h1 (h hb Δ l Γ' W hΓ (IsDefEqU.wf_right h1) (IsDefEqU.wf_right h2))) h2.symm

theorem EqOQ.some' {st : St} {c t s : Nat} {r : Bool} (h : EqOQ env U c t s (some r) st) :
    EqQ env U c t s r st := by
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

theorem defeqCore_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqCoreOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.defeqCore.eq_2]
  refine ok_bind _ (ih.quick c t s st hS hx hc ht hs) fun q st₁ hS₁ hE₁ hq => ?_
  split
  · exact ok_pure _ hS₁ (EqOQ.some' hq)
  refine ok_bind _ (ok_get hS₁) fun a st₂ hS₂ hE₂ ha => ?_
  subst ha
  extract_lets jp
  -- everything after the `Bool.true` shortcut, from any later state
  have hjp : ∀ st', StOK env U st' → st.Ext st' → Ok env U (jp ()) st' (EqQ env U c t s) := by
    intro st₃ hS₃ hE₃
    simp (config := { zeta := false }) only [jp]
    refine ok_bind _ (ih.whnfCore c t st₃ hS₃ (hx.ext hE₃) (hE₃.clt hc) (hE₃.lt ht)) fun tn st₄ hS₄ hE₄ htn => ?_
    have E4 := hE₃.trans hE₄
    refine ok_bind _ (ih.whnfCore c s st₄ hS₄ (hx.ext E4) (E4.clt hc) (E4.lt hs)) fun sn st₅ hS₅ hE₅ hsn => ?_
    have E5 := E4.trans hE₅
    have htn5 := htn.ext hS₄ hE₅ (E4.clt hc) (E4.lt ht)
    have fin : ∀ st' b, st₅.Ext st' → EqQ env U c tn sn b st' → EqQ env U c t s b st' := fun st' b h hq =>
      EqQ.of_red hM (htn5.ext hS₅ h (E5.clt hc) (E5.lt ht)) (hsn.ext hS₅ h (E5.clt hc) (E5.lt hs)) hq
    extract_lets jp2
    have hjp2 : ∀ st', StOK env U st' → st₅.Ext st' → Ok env U (jp2 ()) st' (EqQ env U c t s) := by
      intro st₆ hS₆ hE₆
      simp (config := { zeta := false }) only [jp2]
      have E6 := E5.trans hE₆
      refine ok_bind _ (ih.proofIrrel c tn sn st₆ hS₆ (hx.ext E6) (E6.clt hc) (hE₆.lt htn5.1) (hE₆.lt hsn.1))
        fun p st₇ hS₇ hE₇ hp => ?_
      have E57 := hE₆.trans hE₇
      split
      · exact ok_pure _ hS₇ (fin _ _ E57 (EqOQ.some' hp))
      refine ok_bind _ (ih.lazyDelta c tn sn st₇ hS₇ (hx.ext (E6.trans hE₇)) ((E6.trans hE₇).clt hc)
        (E57.lt htn5.1) (E57.lt hsn.1)) fun l st₈ hS₈ hE₈ hl => ?_
      rcases l with ⟨r, tn', sn'⟩
      obtain ⟨hr, htn', hsn'⟩ := hl
      have E58 := E57.trans hE₈
      have E8 := E6.trans (hE₇.trans hE₈)
      have fin2 : ∀ st' b, st₈.Ext st' → EqQ env U c tn' sn' b st' → EqQ env U c t s b st' := fun st' b h hq =>
        fin st' b (E58.trans h) (EqQ.of_red hM (htn'.ext hS₈ h (E8.clt hc) (E58.lt htn5.1))
          (hsn'.ext hS₈ h (E8.clt hc) (E58.lt hsn.1)) hq)
      dsimp (config := { zeta := false }) only at hr htn' hsn' ⊢
      split
      · exact ok_pure _ hS₈ (fin _ _ (E58) (EqOQ.some' hr))
      refine ok_bind _ (ok_node hS₈) fun x st₉ hS₉ hE₉ hnx => ?_
      refine ok_bind _ (ok_node hS₉) fun y st₁₀ hS₁₀ hE₁₀ hny => ?_
      have E810 := hE₉.trans hE₁₀
      have E10 := E8.trans E810
      have ht10 : tn' < st₁₀.s.size := E810.lt htn'.1
      have hs10 : sn' < st₁₀.s.size := E810.lt hsn'.1
      extract_lets jp3
      have hjp3 : ∀ st', StOK env U st' → st₁₀.Ext st' → Ok env U (jp3 ()) st' (EqQ env U c t s) := by
        intro st₀ hS₀ hE₀
        simp (config := { zeta := false }) only [jp3]
        have F0 := E810.trans hE₀
        have G0 := E10.trans hE₀
        refine ok_bind _ (ih.projEq c tn' sn' st₀ hS₀ (hx.ext G0) (G0.clt hc) (hE₀.lt ht10) (hE₀.lt hs10))
          fun bp st₁₁ hS₁₁ hE₁₁p hbp => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₁ (fin2 _ _ (F0.trans hE₁₁p) (h ▸ hbp))
        have hE₁₁ := hE₀.trans hE₁₁p
        have F := E810.trans hE₁₁
        have G := E10.trans hE₁₁
        refine ok_bind _ (ih.defeqApp c tn' sn' st₁₁ hS₁₁ (hx.ext G) (G.clt hc) (hE₁₁.lt ht10) (hE₁₁.lt hs10))
          fun b st₁₂ hS₁₂ hE₁₂ hb => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₂ (fin2 _ _ (F.trans hE₁₂) (h ▸ hb))
        have G2 := G.trans hE₁₂
        have F2 := hE₁₁.trans hE₁₂
        refine ok_bind _ (ih.etaExp c tn' sn' st₁₂ hS₁₂ (hx.ext G2) (G2.clt hc) (F2.lt ht10) (F2.lt hs10))
          fun b st₁₃ hS₁₃ hE₁₃ hb => ?_
        split
        · rename_i h; exact ok_pure _ hS₁₃ (fin2 _ _ ((F.trans hE₁₂).trans hE₁₃) (h ▸ hb))
        have G3 := G2.trans hE₁₃
        have F3 := F2.trans hE₁₃
        refine ok_bind _ (ih.etaExp c sn' tn' st₁₃ hS₁₃ (hx.ext G3) (G3.clt hc) (F3.lt hs10) (F3.lt ht10))
          fun b st₁₄ hS₁₄ hE₁₄ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₄ (fin2 _ _ (((F.trans hE₁₂).trans hE₁₃).trans hE₁₄) (EqQ.symm (h ▸ hb)))
        have G4 := G3.trans hE₁₄
        have F4 := F3.trans hE₁₄
        refine ok_bind _ (ih.etaStruct c tn' sn' st₁₄ hS₁₄ (hx.ext G4) (G4.clt hc) (F4.lt ht10) (F4.lt hs10))
          fun b st₁₅ hS₁₅ hE₁₅ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₅ (fin2 _ _ ((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅) (h ▸ hb))
        have G5 := G4.trans hE₁₅
        have F5 := F4.trans hE₁₅
        refine ok_bind _ (ih.etaStruct c sn' tn' st₁₅ hS₁₅ (hx.ext G5) (G5.clt hc) (F5.lt hs10) (F5.lt ht10))
          fun b st₁₆ hS₁₆ hE₁₆ hb => ?_
        split
        · rename_i h
          exact ok_pure _ hS₁₆
            (fin2 _ _ (((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅).trans hE₁₆) (EqQ.symm (h ▸ hb)))
        have G6 := G5.trans hE₁₆
        have F6 := F5.trans hE₁₆
        exact ok_weaken (ih.unitLike c tn' sn' st₁₆ hS₁₆ (hx.ext G6) (G6.clt hc) (F6.lt ht10) (F6.lt hs10))
          fun b st' _ hE hq => fin2 _ _ ((((((F.trans hE₁₂).trans hE₁₃).trans hE₁₄).trans hE₁₅).trans hE₁₆).trans hE) hq
      split
      · rename_i a la b lb
        split
        · rename_i hab
          refine ok_pure _ hS₁₀ (fin2 _ _ E810 ?_)
          intro _ Δ l Γ' W hΓ hwt hws
          rw [(tm_node hS₉ hE₁₀ hnx).2.2] at hwt ⊢
          rw [(tm_node hS₁₀ (.refl _) hny).2.2] at hws ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hab
          obtain ⟨rfl, hl⟩ := hab
          exact IsDefEqU.const_congr hM hΓ hwt hws (levelsEq_forall₂ hl)
        · exact hjp3 _ hS₁₀ (.refl _)
      · rename_i i j
        split
        · rename_i hij
          refine ok_pure _ hS₁₀ (fin2 _ _ E810 ?_)
          intro _ Δ l Γ' W hΓ hwt hws
          rw [(tm_node hS₉ hE₁₀ hnx).2.2] at hwt ⊢
          rw [(tm_node hS₁₀ (.refl _) hny).2.2]
          simp only [beq_iff_eq] at hij
          subst hij
          exact VEnv.IsDefEqU.refl hwt
        · exact hjp3 _ hS₁₀ (.refl _)
      · exact hjp3 _ hS₁₀ (.refl _)
    split
    · refine ok_bind _ (ih.quick c tn sn st₅ hS₅ (hx.ext E5) (E5.clt hc) htn5.1 hsn.1) fun q st₆ hS₆ hE₆ hq => ?_
      split
      · exact ok_pure _ hS₆ (fin _ _ hE₆ (EqOQ.some' hq))
      · exact hjp2 _ hS₆ hE₆
    · exact hjp2 _ hS₅ (.refl _)
  split
  · refine ok_bind _ (ok_rng hS₂) fun _ st₃ hS₃ hE₃ _ => ?_
    split
    · refine ok_bind _ (ih.whnf c t st₃ hS₃ (hx.ext (hE₁.trans (hE₂.trans hE₃)))
        ((hE₁.trans (hE₂.trans hE₃)).clt hc) ((hE₁.trans (hE₂.trans hE₃)).lt ht)) fun w st₄ hS₄ hE₄ hw => ?_
      split
      · rename_i hws; subst hws
        exact ok_pure _ hS₄ fun _ Δ l Γ' W hΓ hwt _ => hw.2 Δ l Γ' W hΓ hwt
      · exact hjp _ hS₄ (hE₁.trans (hE₂.trans (hE₃.trans hE₄)))
    · exact hjp _ hS₃ (hE₁.trans (hE₂.trans hE₃))
  · exact hjp _ hS₂ (hE₁.trans hE₂)

/-- A term's type is a type: well-formed. -/
theorem wf_of_hasType (hM : MetaK env) {Γ : List VExpr} {e T : VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (h : env.HasType U Γ e T) : VExpr.WF env U Γ T :=
  let ⟨_, h'⟩ := VEnv.IsDefEq.isType hM.ordered hΓ h; ⟨_, h'⟩

theorem proofIrrel_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ProofIrrelOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.proofIrrel.eq_2]
  refine ok_bind _ (ih.infer c t st hS hx hc ht) fun tT st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.isProp c tT st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun b st₂ hS₂ hE₂ hq₂ => ?_
  have E12 := hE₁.trans hE₂
  split
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  rename_i hb
  have hb' : b = true := by simpa using hb
  refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E12) (E12.clt hc) (E12.lt hs)) fun sT st₃ hS₃ hE₃ hq₃ => ?_
  have E13 := E12.trans hE₃
  have E23 := hE₂.trans hE₃
  refine ok_bind _ (ih.defeq c tT sT st₃ hS₃ (hx.ext E13) (E13.clt hc) (E23.lt hq₁.1) hq₃.1)
    fun r st₄ hS₄ hE₄ hq₄ => ?_
  refine ok_pure _ hS₄ fun hr Δ l Γ' W hΓ hwt hws => ?_
  have hr' : r = true := by simpa using hr
  have E := E13.trans hE₄
  rw [Γx_ext hS E hc] at W
  rw [E.store.tm t ht] at hwt ⊢
  rw [E.store.tm s hs] at hws ⊢
  have h1 := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm t ht])
  rw [hE₁.store.tm t ht] at h1
  have h2 := hq₂ hb' Δ l Γ' (by rwa [Γx_ext hS E12 hc]) hΓ (by rw [hE₂.store.tm tT hq₁.1]; exact wf_of_hasType hM hΓ h1)
  rw [hE₂.store.tm tT hq₁.1] at h2
  have h3 := hq₃.2 Δ l Γ' (by rwa [Γx_ext hS E13 hc]) hΓ (by rwa [E13.store.tm s hs])
  rw [E13.store.tm s hs] at h3
  have E24 := E23.trans hE₄
  have h4 := hq₄ hr' Δ l Γ' (by rwa [Γx_ext hS E hc]) hΓ
    (by rw [E24.store.tm tT hq₁.1]; exact wf_of_hasType hM hΓ h1)
    (by rw [hE₄.store.tm sT hq₃.1]; exact wf_of_hasType hM hΓ h3)
  rw [E24.store.tm tT hq₁.1, hE₄.store.tm sT hq₃.1] at h4
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ (VEnv.IsDefEq.isType hM.ordered hΓ h1) h4
  exact ⟨_, .proofIrrel h2 h1 (.defeqDF hv.symm h3)⟩

theorem defeqArgs_succ (ih : ChecksOK env U cx n) : DefeqArgsOK env U cx (n + 1) := by
  intro c ps st hS hx hc hps
  match ps with
  | [] => rw [M.defeqArgs.eq_2]; exact ok_pure _ hS fun _ p hp => nomatch hp
  | (a, b) :: ps =>
    rw [M.defeqArgs.eq_3]
    have hab := hps (a, b) (List.mem_cons_self ..)
    refine ok_bind _ (ih.defeq c a b st hS hx hc hab.1 hab.2) fun r st₁ hS₁ hE₁ hq => ?_
    split
    · rename_i hr
      have hps₁ : ∀ p ∈ ps, p.1 < st₁.s.size ∧ p.2 < st₁.s.size := fun p hp =>
        let h := hps p (List.mem_cons_of_mem _ hp); ⟨hE₁.lt h.1, hE₁.lt h.2⟩
      refine ok_weaken (ih.defeqArgs c ps st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hps₁)
        fun r' st₂ _ hE₂ hq' hr' p hp => ?_
      rcases List.mem_cons.1 hp with rfl | hp
      · exact (hr ▸ hq).ext hS₁ hE₂ (hE₁.clt hc) (hE₁.lt hab.1) (hE₁.lt hab.2)
      · exact hq' hr' p hp
    · exact ok_pure _ hS₁ fun h => absurd h Bool.false_ne_true

theorem defeqApp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqAppOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.defeqApp.eq_2]
  refine ok_bind _ (ok_node hS) fun _ st₁ hS₁ hE₁ _ => ?_
  split
  · refine ok_bind _ (ok_node hS₁) fun _ st₂ hS₂ hE₂ _ => ?_
    have hE₂' := hE₁.trans hE₂
    split
    · -- the whole spines, from any later state
      have whole : ∀ st₂ : St, StOK env U st₂ → st.Ext st₂ → Ok env U (do
          let some (f, g, ps) ← M.argPairs t s | return false
          unless ← M.defeq cx n c f g do return false
          M.defeqArgs cx n c ps) st₂ (EqQ env U c t s) := by
        intro st₂ hS₂ hE₂'
        refine ok_bind _ (ok_argPairs hS₂ (hE₂'.lt ht) (hE₂'.lt hs)) fun r st₃ hS₃ hE₃ hr => ?_
        have hE₃' := hE₂'.trans hE₃
        split
        · rename_i f g ps
          obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm⟩ := hr f g ps rfl
          refine ok_bind _ (ih.defeq c f g st₃ hS₃ (hx.ext hE₃') (hE₃'.clt hc) hf hg) fun r st₄ hS₄ hE₄ hq => ?_
          split
          · rename_i hr'
            have hps : ∀ p ∈ as.zip bs, p.1 < st₄.s.size ∧ p.2 < st₄.s.size := fun p hp =>
              let hq := List.of_mem_zip hp; ⟨hE₄.lt (has _ hq.1), hE₄.lt (hbs _ hq.2)⟩
            refine ok_weaken (ih.defeqArgs c (as.zip bs) st₄ hS₄ (hx.ext (hE₃'.trans hE₄)) ((hE₃'.trans hE₄).clt hc)
              hps) fun r' st₅ _ hE₅ hq' hr'' => ?_
            have hE := hE₄.trans hE₅
            subst hr''
            refine eqQ_apps hM hl ?_ ?_ ((hr' ▸ hq).ext hS₄ hE₅ ((hE₃'.trans hE₄).clt hc) (hE₄.lt hf) (hE₄.lt hg))
              (hq' rfl) rfl
            · rw [Store.tmApps_le hE.store has, hE.store.tm f hf, hE.store.tm t (hE₃'.lt ht)]; exact htm
            · rw [Store.tmApps_le hE.store hbs, hE.store.tm g hg, hE.store.tm s (hE₃'.lt hs)]; exact hsm
          · exact ok_pure _ hS₄ fun h => absurd h Bool.false_ne_true
        · exact ok_pure _ hS₃ fun h => absurd h Bool.false_ne_true
      -- a projection applied past its template: the prefixes by `projEq`, the rests pairwise
      refine ok_bind _ (ok_projSplit hS₂ (hE₂'.lt ht) (hE₂'.lt hs)) fun r st₃ hS₃ hE₃ hr => ?_
      have hE₃' := hE₂'.trans hE₃
      split
      · rename_i f g ps
        obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm⟩ := hr f g ps rfl
        refine ok_bind _ (ih.projEq c f g st₃ hS₃ (hx.ext hE₃') (hE₃'.clt hc) hf hg) fun b st₄ hS₄ hE₄ hq => ?_
        have hE₄' := hE₃'.trans hE₄
        split
        · rename_i hb
          have hps : ∀ p ∈ as.zip bs, p.1 < st₄.s.size ∧ p.2 < st₄.s.size := fun p hp =>
            let hq := List.of_mem_zip hp; ⟨hE₄.lt (has _ hq.1), hE₄.lt (hbs _ hq.2)⟩
          refine ok_bind _ (ih.defeqArgs c (as.zip bs) st₄ hS₄ (hx.ext hE₄') (hE₄'.clt hc) hps)
            fun b' st₅ hS₅ hE₅ hq' => ?_
          split
          · rename_i hb'
            have hE := hE₄.trans hE₅
            refine ok_pure _ hS₅ ?_
            refine eqQ_apps hM hl ?_ ?_ ((hb ▸ hq).ext hS₄ hE₅ (hE₄'.clt hc) (hE₄.lt hf) (hE₄.lt hg)) (hq' hb')
            · rw [Store.tmApps_le hE.store has, hE.store.tm f hf, hE.store.tm t (hE₃'.lt ht)]; exact htm
            · rw [Store.tmApps_le hE.store hbs, hE.store.tm g hg, hE.store.tm s (hE₃'.lt hs)]; exact hsm
          · exact whole st₅ hS₅ (hE₄'.trans hE₅)
        · exact whole st₄ hS₄ hE₄'
      · exact whole st₃ hS₃ hE₃'
    · exact ok_pure _ hS₂ fun h => absurd h Bool.false_ne_true
  · exact ok_pure _ hS₁ fun h => absurd h Bool.false_ne_true

/-- The projection comparison: its proof takes `InjAt env S` for the template's former from `FormerInjK` at a plain
block of the walk, since `CxOK` does not carry it. -/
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

theorem ok_insert_fail {st : St} {k : Nat × Nat × Nat} (hS : StOK env U st) :
    Ok env U (modify fun st : St => { st with fail := st.fail.insert k }) st (fun _ _ => True) := by
  intro a st' h
  cases h
  exact ⟨⟨hS.store, hS.cx0, hS.ctx, hS.wc, hS.wh, hS.inf, hS.chk, hS.eqv, hS.il, hS.lm⟩,
    ⟨.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

theorem LazyQ.of_red (hM : MetaK env) {st : St} {c t s t' s' : Nat} {r : Option Bool × Nat × Nat}
    (ht : RedQ env U c t t' st) (hs : RedQ env U c s s' st) (h : LazyQ env U c t' s' r st) :
    LazyQ env U c t s r st :=
  ⟨EqQ.of_red hM ht hs h.1, ht.trans hM h.2.1, hs.trans hM h.2.2⟩

theorem LazyQ.ext {st st' : St} {c t s : Nat} {r : Option Bool × Nat × Nat} (hS : StOK env U st) (h : st.Ext st')
    (hc : c < st.cx.size) (ht : t < st.s.size) (hs : s < st.s.size) (hq : LazyQ env U c t s r st) :
    LazyQ env U c t s r st' :=
  ⟨hq.1.ext hS h hc ht hs, hq.2.1.ext hS h hc ht, hq.2.2.ext hS h hc hs⟩

theorem lazyDelta_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : LazyDeltaOK env U cx (n + 1) := by
  intro c t s st hS hx hc hts hss
  rw [M.lazyDelta.eq_2]
  extract_lets delta cont jpD jpF jpM
  have hdelta : ∀ e stA, StOK env U stA → st.Ext stA → e < stA.s.size →
      Ok env U (delta e) stA (fun r st' => RedQ env U c e r st') := by
    intro e stA hSA hEA he
    simp only [delta]
    refine ok_bind _ (ok_unfold (c := c) hM hSA (hx.ext hEA) he) fun o stB hSB hEB ho => ?_
    split
    · rename_i e'
      have hq := ho e' rfl
      have GB := hEA.trans hEB
      exact ok_weaken (ih.whnfCore c e' stB hSB (hx.ext GB) (GB.clt hc) hq.1) fun r st' _ hE hr =>
        (hq.ext hSB hE (GB.clt hc) (hEB.lt he)).trans hM hr
    · exact ok_throw _ _ _
  have hcont : ∀ t' s' stA, StOK env U stA → st.Ext stA → t' < stA.s.size → s' < stA.s.size →
      Ok env U (cont t' s') stA (LazyQ env U c t' s') := by
    intro t' s' stA hSA hEA ht' hs'
    simp only [cont]
    refine ok_bind _ (ih.quick c t' s' stA hSA (hx.ext hEA) (hEA.clt hc) ht' hs') fun q stB hSB hEB hq => ?_
    split
    · exact ok_pure _ hSB ⟨hq, RedQ.refl (hEB.lt ht'), RedQ.refl (hEB.lt hs')⟩
    · exact ih.lazyDelta c t' s' stB hSB (hx.ext (hEA.trans hEB)) ((hEA.trans hEB).clt hc) (hEB.lt ht') (hEB.lt hs')
  -- delta on the left side, then `cont`
  have hL : ∀ stA, StOK env U stA → st.Ext stA →
      Ok env U (do let x ← delta t; cont x s) stA (LazyQ env U c t s) := by
    intro stA hSA hEA
    refine ok_bind _ (hdelta t stA hSA hEA (hEA.lt hts)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    exact ok_weaken (hcont x s stB hSB GB hq.1 (GB.lt hss)) fun r st' _ hE hr =>
      LazyQ.of_red hM (hq.ext hSB hE (GB.clt hc) (hEB.lt (hEA.lt hts))) (RedQ.refl ((GB.trans hE).lt hss)) hr
  have hR : ∀ stA, StOK env U stA → st.Ext stA →
      Ok env U (do let x ← delta s; cont t x) stA (LazyQ env U c t s) := by
    intro stA hSA hEA
    refine ok_bind _ (hdelta s stA hSA hEA (hEA.lt hss)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    exact ok_weaken (hcont t x stB hSB GB (GB.lt hts) hq.1) fun r st' _ hE hr =>
      LazyQ.of_red hM (RedQ.refl ((GB.trans hE).lt hts)) (hq.ext hSB hE (GB.clt hc) (hEB.lt (hEA.lt hss))) hr
  have hjpD : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpD ()) stA (LazyQ env U c t s) := by
    intro stA hSA hEA
    simp only [jpD]
    refine ok_bind _ (hdelta t stA hSA hEA (hEA.lt hts)) fun x stB hSB hEB hq => ?_
    have GB := hEA.trans hEB
    refine ok_bind _ (hdelta s stB hSB GB (GB.lt hss)) fun y stC hSC hEC hq' => ?_
    have GC := GB.trans hEC
    exact ok_weaken (hcont x y stC hSC GC (hEC.lt hq.1) hq'.1) fun r st' _ hE hr =>
      LazyQ.of_red hM (hq.ext hSB (hEC.trans hE) (GB.clt hc) (hEB.lt (hEA.lt hts)))
        (hq'.ext hSC hE (GC.clt hc) (hEC.lt (GB.lt hss))) hr
  have hjpF : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpF ()) stA (LazyQ env U c t s) := by
    intro stA hSA hEA
    simp only [jpF]
    exact ok_bind _ (ok_insert_fail hSA) fun _ stB hSB hEB _ => hjpD stB hSB (hEA.trans hEB)
  have hjpM : ∀ stA, StOK env U stA → st.Ext stA → Ok env U (jpM ()) stA (LazyQ env U c t s) := by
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
          obtain ⟨hf, hg, as, bs, hl, rfl, has, hbs, htm, hsm⟩ := hpr f g ps rfl
          refine ok_bind _ (ok_node hSE) fun x stF hSF hEF hxn => ?_
          refine ok_bind _ (ok_node hSF) fun y stG hSG hEG hyn => ?_
          have GG := GE.trans (hEF.trans hEG)
          have FG := hEF.trans hEG
          split
          · split
            · rename_i a la b lb heq hcnd
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              refine ok_bind _ (ih.defeqArgs c (as.zip bs) stG hSG (hx.ext GG) (GG.clt hc) fun p hp =>
                let hq := List.of_mem_zip hp; ⟨FG.lt (has _ hq.1), FG.lt (hbs _ hq.2)⟩) fun r stH hSH hEH hr => ?_
              split
              · rename_i hrt
                have HG := FG.trans hEH
                have hfm := (tm_node hSF (hEG.trans hEH) hxn).2.2
                have hgm := (tm_node hSG hEH hyn).2.2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcnd
                obtain ⟨⟨hab, hle⟩, -⟩ := hcnd
                subst hab
                have X : EqQ env U c t s true stH := by
                  refine eqQ_apps (f := f) (g := g) hM hl ?_ ?_ ?_ (hr hrt)
                  · rw [Store.tmApps_le HG.store has, HG.store.tm f hf, HG.store.tm t (GE.lt hts)]; exact htm
                  · rw [Store.tmApps_le HG.store hbs, HG.store.tm g hg, HG.store.tm s (GE.lt hss)]; exact hsm
                  · intro _ Δ l Γ' W hΓ hw1 hw2
                    rw [hfm] at hw1 ⊢; rw [hgm] at hw2 ⊢
                    exact IsDefEqU.const_congr hM hΓ hw1 hw2 (levelsEq_forall₂ hle)
                exact ok_pure _ hSH ⟨by simpa [EqOQ] using X, RedQ.refl ((GG.trans hEH).lt hts),
                  RedQ.refl ((GG.trans hEH).lt hss)⟩
              · exact hjpF stH hSH (GG.trans hEH)
            · exact hjpF stG hSG GG
          · exact hjpF stG hSG GG
        · exact hjpF stE hSE GE
      · exact hjpD stD hSD GD
  refine ok_bind _ (ok_tick hS) fun _ st₁ hS₁ hE₁ _ => ?_
  refine ok_bind _ (ih.offset c t s st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) (hE₁.lt hts) (hE₁.lt hss))
    fun o st₂ hS₂ hE₂ ho => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i r
    exact ok_pure _ hS₂ ⟨ho, RedQ.refl (E2.lt hts), RedQ.refl (E2.lt hss)⟩
  refine ok_bind _ (ok_rng hS₂) fun _ st₃ hS₃ hE₃ _ => ?_
  refine ok_bind _ (ok_rng hS₃) fun _ st₄ hS₄ hE₄ _ => ?_
  have E4 := E2.trans (hE₃.trans hE₄)
  split
  · refine ok_bind _ (ih.reduceNat c t st₄ hS₄ (hx.ext E4) (E4.clt hc) (E4.lt hts)) fun o st₅ hS₅ hE₅ ho => ?_
    have E5 := E4.trans hE₅
    split
    · rename_i t'
      have hq := ho t' rfl
      refine ok_bind _ (ih.defeqCore c t' s st₅ hS₅ (hx.ext E5) (E5.clt hc) hq.1 (E5.lt hss))
        fun r st₆ hS₆ hE₆ hr => ?_
      have E6 := E5.trans hE₆
      refine ok_pure _ hS₆ ⟨?_, RedQ.refl (E6.lt hts), RedQ.refl (E6.lt hss)⟩
      exact EqQ.of_red hM (hq.ext hS₅ hE₆ (E5.clt hc) (E5.lt hts) |>.ext hS₆ (.refl _) (E6.clt hc) (E6.lt hts))
        (RedQ.refl (E6.lt hss)) (by simpa [EqOQ] using hr)
    · refine ok_bind _ (ih.reduceNat c s st₅ hS₅ (hx.ext E5) (E5.clt hc) (E5.lt hss)) fun o st₆ hS₆ hE₆ ho => ?_
      have E6 := E5.trans hE₆
      split
      · rename_i s'
        have hq := ho s' rfl
        refine ok_bind _ (ih.defeqCore c t s' st₆ hS₆ (hx.ext E6) (E6.clt hc) (E6.lt hts) hq.1)
          fun r st₇ hS₇ hE₇ hr => ?_
        have E7 := E6.trans hE₇
        refine ok_pure _ hS₇ ⟨?_, RedQ.refl (E7.lt hts), RedQ.refl (E7.lt hss)⟩
        exact EqQ.of_red hM (RedQ.refl (E7.lt hts)) (hq.ext hS₆ hE₇ (E6.clt hc) (E6.lt hss))
          (by simpa [EqOQ] using hr)
      · exact hjpM st₆ hS₆ E6
  · exact hjpM st₄ hS₄ E4

theorem etaExp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : EtaExpOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.etaExp.eq_2]
  refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ _ => ?_
  split
  · refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ _ => ?_
    have E2 := hE₁.trans hE₂
    split
    · exact ok_pure _ hS₂ fun h => absurd h (by decide)
    refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E2) (E2.clt hc) (E2.lt hs)) fun T st₃ hS₃ hE₃ hq₃ => ?_
    have E3 := E2.trans hE₃
    refine ok_bind _ (ih.whnf c T st₃ hS₃ (hx.ext E3) (E3.clt hc) hq₃.1) fun r st₄ hS₄ hE₄ hq₄ => ?_
    have E4 := E3.trans hE₄
    refine ok_bind _ (ok_node hS₄) fun z st₅ hS₅ hE₅ hz => ?_
    have E5 := E4.trans hE₅
    split
    · rename_i A B
      obtain ⟨-, hA, hB, hrm⟩ := tm_bin (mk := .pi) (mkV := .forallE) hS₅ (.refl _) (fun _ => rfl) id hz
      refine ok_bind _ (ok_lift hS₅ (E5.lt hs)) fun l st₆ hS₆ hE₆ hl => ?_
      refine ok_bind _ (ok_intern hS₆ trivial) fun b0 st₇ hS₇ hE₇ hb0 => ?_
      refine ok_bind _ (ok_intern hS₇ (x := .app l b0) ⟨hE₇.lt hl.1, hb0.1⟩) fun ap st₈ hS₈ hE₈ hap => ?_
      have E58 := hE₆.trans (hE₇.trans hE₈)
      refine ok_bind _ (ok_intern hS₈ (x := .lam A ap) ⟨E58.lt hA, hap.1⟩) fun ex st₉ hS₉ hE₉ hex => ?_
      have E9 := E5.trans (E58.trans hE₉)
      refine ok_weaken (ih.defeq c t ex st₉ hS₉ (hx.ext E9) (E9.clt hc) (E9.lt ht) hex.1)
        fun r' st₁₀ hS₁₀ hE₁₀ hq => ?_
      intro hr Δ ρ Γ' W hΓ hwt hws
      have E := E9.trans hE₁₀
      -- the terms, read at the original state
      have hexm : st₉.s.tm ex = .lam (st₅.s.tm A) (.app (st.s.tm s).lift (.bvar 0)) := by
        rw [hex.2]
        show VExpr.lam (st₈.s.tm A) (st₈.s.tm ap) = _
        rw [E58.store.tm A hA, hap.2]
        show VExpr.lam (st₅.s.tm A) (VExpr.app (st₇.s.tm l) (st₇.s.tm b0)) = _
        rw [hb0.2, hE₇.store.tm l hl.1, hl.2, E5.store.tm s hs]; rfl
      have hΓ5 := Γx_ext hS E5 hc Δ
      have hΓ9 := Γx_ext hS E9 hc Δ
      rw [Γx_ext hS E hc] at W
      rw [E.store.tm t ht] at hwt ⊢
      rw [E.store.tm s hs] at hws ⊢
      have h3 := hq₃.2 Δ ρ Γ' (by rwa [Γx_ext hS E3 hc]) hΓ (by rwa [E3.store.tm s hs])
      rw [E3.store.tm s hs] at h3
      have hpi : env.HasType U Γ' ((st.s.tm s).lift' ρ)
          (.forallE ((st₅.s.tm A).lift' ρ) ((st₅.s.tm B).lift' (.cons ρ))) := by
        refine hasType_of_red hM hΓ h3 fun hwT => ?_
        have := hq₄.2 Δ ρ Γ' (by rwa [Γx_ext hS E4 hc]) hΓ (by rwa [hE₄.store.tm T hq₃.1])
        rw [hE₄.store.tm T hq₃.1, ← hE₅.store.tm r hq₄.1, hrm] at this
        exact this
      have heta := VEnv.IsDefEq.eta hpi
      have hexl : (st₉.s.tm ex).lift' ρ =
          .lam ((st₅.s.tm A).lift' ρ) (.app ((st.s.tm s).lift' ρ).lift (.bvar 0)) := by
        rw [hexm]; simp only [VExpr.lift', Lift.liftVar, lift_lift'_cons]
      have hq' := hq (by simpa using hr) Δ ρ Γ' (by rwa [Γx_ext hS E hc]) hΓ
        (by rw [E.store.tm t ht]; exact hwt)
        (by rw [hE₁₀.store.tm ex hex.1, hexl]; exact ⟨_, heta.hasType.1⟩)
      rw [E.store.tm t ht, hE₁₀.store.tm ex hex.1, hexl] at hq'
      exact IsDefEqU.trans_defEq hM hΓ hq' heta
    · exact ok_pure _ hS₅ fun h => absurd h (by decide)
  · exact ok_pure _ hS₁ fun h => absurd h (by decide)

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

/-- β-substituting a telescope's variables into `c` applied to them gives `c` applied to the arguments. -/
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

/-- The store's instance of `c` at its own levels. -/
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

/-- For η: a closed equation whose left side is a λ telescope binding `Cs`, then `c ls` applied to the
telescope's variables, applied to `ps ++ [x]` where `c ls : forallTel Cs R` and `x : c ls ps`, is a defeq. -/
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

theorem peelLam_spec {s : Store} (hs : s.Inv) : ∀ {n i : Nat} {Bs : List Nat} {b : Nat}, i < s.size →
    M.peelLam s n i = some (Bs, b) →
    Bs.length = n ∧ (∀ B ∈ Bs, B < s.size) ∧ b < s.size ∧ s.tm i = lamTel (Bs.map s.tm) (s.tm b)
  | 0, i, Bs, b, hi, h => by
    simp only [M.peelLam, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hi, rfl⟩
  | n + 1, i, Bs, b, hi, h => by
    unfold M.peelLam at h
    split at h
    · rename_i A b0 hx
      obtain ⟨⟨Bs', b'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hB : A < i ∧ b0 < i := (hs.node i _ hx).1
      obtain ⟨l, hBs, hb, ht⟩ := peelLam_spec hs (Nat.lt_trans hB.2 hi) h'
      refine ⟨by simp [l], fun B hB' => ?_, hb, ?_⟩
      · rcases List.mem_cons.1 hB' with rfl | hB'
        · exact Nat.lt_trans hB.1 hi
        · exact hBs B hB'
      · rw [tm_of_node hs hx]; show VExpr.lam (s.tm A) (s.tm b0) = _; rw [ht]; rfl
    · cases h

theorem peelPi_spec {s : Store} (hs : s.Inv) : ∀ {n i : Nat} {Bs : List Nat} {b : Nat}, i < s.size →
    M.peelPi s n i = some (Bs, b) →
    Bs.length = n ∧ (∀ B ∈ Bs, B < s.size) ∧ b < s.size ∧ s.tm i = forallTel (Bs.map s.tm) (s.tm b)
  | 0, i, Bs, b, hi, h => by
    simp only [M.peelPi, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hi, rfl⟩
  | n + 1, i, Bs, b, hi, h => by
    unfold M.peelPi at h
    split at h
    · rename_i A b0 hx
      obtain ⟨⟨Bs', b'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hB : A < i ∧ b0 < i := (hs.node i _ hx).1
      obtain ⟨l, hBs, hb, ht⟩ := peelPi_spec hs (Nat.lt_trans hB.2 hi) h'
      refine ⟨by simp [l], fun B hB' => ?_, hb, ?_⟩
      · rcases List.mem_cons.1 hB' with rfl | hB'
        · exact Nat.lt_trans hB.1 hi
        · exact hBs B hB'
      · rw [tm_of_node hs hx]; show VExpr.forallE (s.tm A) (s.tm b0) = _; rw [ht]; rfl
    · cases h

theorem isVars_spec {s : Store} (hs : s.Inv) : ∀ {xs : List Nat}, M.isVars s xs = true →
    xs.map s.tm = varsL xs.length
  | [], _ => rfl
  | x :: xs, h => by
    simp only [M.isVars, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.length_cons, varsL, isVars_spec hs h.2]
    rw [tm_of_node hs h.1]; rfl

theorem etaHead_spec {s : Store} (hs : s.Inv) {cx : Cx} {uv lhs n Xh : Nat} (hl : lhs < s.size)
    (hty : ∀ {I u t}, cx.cty I = some (u, t) → t < s.size) (h : M.etaHead cx s uv lhs n = some Xh) :
    ∃ (Bs : List Nat) (bd : Nat) (I : Name) (lv : List VLevel) (tI r : Nat),
      Bs.length = n ∧ (∀ B ∈ Bs, B < s.size) ∧
      s.tm lhs = lamTel (Bs.map s.tm ++ [(varsL n).foldl .app (.const I lv)]) (s.tm bd) ∧
      Xh < s.size ∧ s.tm Xh = .const I lv ∧ M.isOwnLevels lv 0 = true ∧ lv.length = uv ∧
      cx.cty I = some (uv, tI) ∧ s.tm tI = forallTel (Bs.map s.tm) (s.tm r) := by
  unfold M.etaHead at h
  split at h
  · rename_i Bs' bd hp
    obtain ⟨hlen, hBs, hbd, htl⟩ := peelLam_spec hs hl hp
    split at h
    · rename_i X hX
      have hXlt : n < Bs'.length := by rw [hlen]; omega
      have hXe : Bs'[n] = X := by rw [List.getElem?_eq_getElem hXlt] at hX; exact Option.some.inj hX
      have hXs : X < s.size := hBs X (hXe ▸ List.getElem_mem hXlt)
      obtain ⟨hsp1, hsp2, hsp3⟩ := spine_spec hs hXs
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
                obtain ⟨-, -, -, htI⟩ := peelPi_spec hs (hty hc) hq
                have hXh : s.tm (s.spine X).1 = .const I lv := by rw [tm_of_node hs hnode]; rfl
                refine ⟨Bs'.take n, bd, I, lv, tI, r, by simp [hlen], fun B hB => hBs B (List.mem_of_mem_take hB),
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
variable {env : VEnv} {U : Nat}

/-- `eta_core` at the store's instance of an η equation whose left side `etaHead` accepted. -/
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

/-- K's constructor application: `k` and `I` bind the same parameter types `Cs`, and `I ls ps` is well typed, so
`k ls ps` is. -/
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

/-- `some R`: `x ≡ R` when `T` is well typed and `x : T`. -/
def EtaQ (env : VEnv) (U : Nat) (c T x : Nat) (r : Option Nat) (st : St) : Prop :=
  ∀ R, r = some R → R < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm T).lift' l) → env.HasType U Γ' ((st.s.tm x).lift' l) ((st.s.tm T).lift' l) →
      env.IsDefEqU U Γ' ((st.s.tm x).lift' l) ((st.s.tm R).lift' l)

theorem ok_etaRule (hM : MetaK env) {cx : Cx} {st : St} {c : Nat} {k : Name} {T x : Nat} (hS : StOK env U st)
    (hx : CxOK env cx st) (hc : CtxIn st c) (hT : T < st.s.size) (hxs : x < st.s.size) :
    Ok env U (M.etaRule cx k T x) st (EtaQ env U c T x) := by
  unfold M.etaRule
  split
  rotate_left
  · exact ok_pure _ hS fun _ h => nomatch h
  rename_i uv lhs rhs hds
  obtain ⟨hl, hr, df, hdf, hdu, htl, htr⟩ := hx.ds hds
  refine ok_bind _ (ok_spine hS hT) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨Th, ps⟩ := sp
  obtain ⟨hTh, hps, hspe⟩ := hsp
  dsimp only at hTh hps hspe
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ hnd => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i I' ls
    have hThtm : st₂.s.tm Th = .const I' ls := by rw [(tm_node hS₂ (.refl _) hnd).2.2]; rfl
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
    have hx₃ := hx.ext (E2.trans hE₃)
    obtain ⟨Bs, bd, I, lv, tI, r, hBl, hBs, htlhs, hXhs, hXtm, hown, hlv, hcty, htI⟩ :=
      etaHead_spec hS₃.store ((E2.trans hE₃).lt hl) (fun h => (hx₃.cty h).1) hXh
    obtain ⟨-, ci, hci, hcu, htIci⟩ := hx₃.cty hcty
    refine ok_bind _ (ok_instLC hS₃ hXhs) fun j st₄ hS₄ hE₄ hj => ?_
    split
    · exact ok_pure _ hS₄ fun _ h => nomatch h
    rename_i hjTh
    have hjTh' : j = Th := by simpa using hjTh
    subst hjTh'
    have E4 := (E2.trans hE₃).trans hE₄
    have hps4 : ∀ a ∈ ps ++ [x], a < st₄.s.size := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact ((hE₂.trans hE₃).trans hE₄).lt (hps a ha)
      · rw [List.mem_singleton.1 ha]; exact E4.lt hxs
    refine ok_bind _ (ok_instLC hS₄ (E4.lt hl)) fun l' st₅ hS₅ hE₅ hl' => ?_
    refine ok_bind _ (ok_apps hS₅ hl'.1 fun a ha => hE₅.lt (hps4 a ha)) fun a st₆ hS₆ hE₆ ha => ?_
    refine ok_bind _ (ok_betaHead hS₆ ha.1) fun Lb st₇ hS₇ hE₇ hLb => ?_
    split
    · exact ok_pure _ hS₇ fun _ h => nomatch h
    rename_i hLbx
    have hLbx' : Lb = x := by simpa using hLbx
    have E7 := ((E4.trans hE₅).trans hE₆).trans hE₇
    refine ok_bind _ (ok_instLC hS₇ (E7.lt hr)) fun r' st₈ hS₈ hE₈ hr' => ?_
    have F48 := ((hE₅.trans hE₆).trans hE₇).trans hE₈
    refine ok_bind _ (ok_apps hS₈ hr'.1 fun a ha => F48.lt (hps4 a ha)) fun a2 st₉ hS₉ hE₉ ha2 => ?_
    refine ok_bind _ (ok_betaHead hS₉ ha2.1) fun R st₁₀ hS₁₀ hE₁₀ hR => ?_
    refine ok_pure _ hS₁₀ fun R' hR' => ?_
    cases hR'
    refine ⟨hR.1, fun Δ ρ Γ' W hΓ hWT hxT => ?_⟩
    -- every id's term, read in the final state
    have G4 : st₄.Ext st₁₀ := (((((hE₅.trans hE₆).trans hE₇).trans hE₈).trans hE₉).trans hE₁₀)
    have G0 : st.Ext st₁₀ := E4.trans G4
    have hΓ' := hΓ
    -- the head: `T`'s head is `I ls`, `ls` normalized
    have hj4 : st₄.s.tm j = stI ls (st₃.s.tm Xh) := hj.2
    rw [hXtm, stI_const_own hown (by rw [hlv, ← huv'])] at hj4
    have hTh2 : st₄.s.tm j = st₂.s.tm j := (hE₃.trans hE₄).store.tm j (hE₂.lt hTh)
    rw [hTh2, hThtm] at hj4
    injection hj4 with hI hN
    subst hI
    have G1 : st₁.Ext st₁₀ := ((hE₂.trans hE₃).trans hE₄).trans G4
    have hpsE : ps.map st₁₀.s.tm = ps.map st₁.s.tm := List.map_congr_left fun p hp => G1.store.tm p (hps p hp)
    have hTtm : st₁₀.s.tm T = (ps.map st₁₀.s.tm).foldl .app (.const I' ls) := by
      rw [G1.store.tm T (hE₁.lt hT), ← hspe, Store.tmApps_eq', hpsE, ← hE₂.store.tm j hTh, hThtm]
    have G5 : st₅.Ext st₁₀ := ((((hE₆.trans hE₇).trans hE₈).trans hE₉).trans hE₁₀)
    have G8 : st₈.Ext st₁₀ := hE₉.trans hE₁₀
    have hmap5 : (ps ++ [x]).map st₅.s.tm = (ps ++ [x]).map st₁₀.s.tm :=
      List.map_congr_left fun p hp => (G5.store.tm p (hE₅.lt (hps4 p hp))).symm
    have hmap8 : (ps ++ [x]).map st₈.s.tm = (ps ++ [x]).map st₁₀.s.tm :=
      List.map_congr_left fun p hp => (G8.store.tm p (F48.lt (hps4 p hp))).symm
    have hl5 : st₅.s.tm l' = storeSide ls df.lhs := by
      rw [storeSide_eq_stI, ← htl, ← E4.store.tm lhs hl]; exact hl'.2
    have hr8 : st₈.s.tm r' = storeSide ls df.rhs := by
      rw [storeSide_eq_stI, ← htr, ← E7.store.tm rhs hr]; exact hr'.2
    have ha10 : st₆.s.tm a = ((ps ++ [x]).map st₁₀.s.tm).foldl .app (storeSide ls df.lhs) := by
      rw [ha.2, Store.tmApps_eq', hmap5, hl5]
    have ha2' : st₉.s.tm a2 = ((ps ++ [x]).map st₁₀.s.tm).foldl .app (storeSide ls df.rhs) := by
      rw [ha2.2, Store.tmApps_eq', hmap8, hr8]
    -- the η instance
    have hL0 : normLvE df.lhs = lamTel (Bs.map st₃.s.tm ++ [(varsL (Bs.map st₃.s.tm).length).foldl .app
        (.const I' lv)]) (st₃.s.tm bd) := by
      rw [← htl, ← (E2.trans hE₃).store.tm lhs hl, htlhs, List.length_map, hBl]
    have hx10 : st₁₀.s.tm x = st.s.tm x := G0.store.tm x hxs
    rw [hTtm, lift'_foldl_app] at hWT hxT
    simp only [VExpr.lift'] at hWT hxT
    have key := eta_store hM hΓ' hdf (by rw [hdu, huv']) hN.symm hL0 hown (by rw [hlv, hdu]) hci (by rw [hcu, hdu])
      (by rw [← htIci, htI]) (ps := (ps.map st₁₀.s.tm).map (·.lift' ρ)) (by simp [hBl]) hWT
      (x := (st₁₀.s.tm x).lift' ρ) hxT
    rw [List.map_append, List.map_singleton] at ha10 ha2'
    have ha10' : (st₆.s.tm a).lift' ρ =
        ((ps.map st₁₀.s.tm).map (·.lift' ρ) ++ [(st₁₀.s.tm x).lift' ρ]).foldl .app (storeSide ls df.lhs) := by
      rw [ha10, lift'_foldl_app, storeSide_lhs_lift' hM hdf, List.map_append, List.map_singleton]
    have ha2'' : (st₉.s.tm a2).lift' ρ =
        ((ps.map st₁₀.s.tm).map (·.lift' ρ) ++ [(st₁₀.s.tm x).lift' ρ]).foldl .app (storeSide ls df.rhs) := by
      rw [ha2', lift'_foldl_app, storeSide_rhs_lift' hM hdf, List.map_append, List.map_singleton]
    rw [← ha10', ← ha2''] at key
    obtain ⟨_, hk⟩ := key
    have hb1 := IsDefEqU.betaStar hM hΓ' (hLb.2.lift' ρ) ⟨_, hk.hasType.1⟩
    have hb2 := IsDefEqU.betaStar hM hΓ' (hR.2.lift' ρ) ⟨_, hk.hasType.2⟩
    have e7 : st₇.s.tm Lb = st₁₀.s.tm x := by
      rw [hLbx', (((hE₈.trans hE₉).trans hE₁₀)).store.tm x (E7.lt hxs)]
    rw [e7] at hb1
    obtain ⟨_, h1⟩ := hb1
    exact IsDefEqU.trans hM hΓ' ⟨_, h1.symm⟩ (IsDefEqU.trans hM hΓ' ⟨_, hk⟩ hb2)

  · exact ok_pure _ hS₂ fun _ h => nomatch h

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

/-- `x : T` and `T` well typed, from `x : T₀`, `T₀ ⇝ T` (whnf) at the original state. -/
theorem typed_of_inferWhnf (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {x T₀ T : VExpr}
    (hx : env.HasType U Γ x T₀) (hr : VExpr.WF env U Γ T₀ → env.IsDefEqU U Γ T₀ T) :
    env.HasType U Γ x T ∧ VExpr.WF env U Γ T := by
  have h := hasType_of_red hM hΓ hx hr
  exact ⟨h, let ⟨_, h'⟩ := VEnv.IsDefEq.isType hM.ordered hΓ h; ⟨_, h'⟩⟩

theorem unitLike_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : UnitLikeOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.unitLike.eq_2]
  refine ok_bind _ (ih.infer c t st hS hx hc ht) fun tT st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c tT st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun T st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ok_spine hS₂ hq₂.1) fun sp st₃ hS₃ hE₃ _ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ok_node hS₃) fun nd st₄ hS₄ hE₄ _ => ?_
  have E4 := E3.trans hE₄
  repeat' (first | (exact ok_pure _ hS₄ fun h => absurd h (by decide)) | split)
  refine ok_bind _ (ih.infer c s st₄ hS₄ (hx.ext E4) (E4.clt hc) (E4.lt hs)) fun sT st₅ hS₅ hE₅ hq₅ => ?_
  have E5 := E4.trans hE₅
  have hT5 : T < st₅.s.size := (hE₃.trans (hE₄.trans hE₅)).lt hq₂.1
  refine ok_bind _ (ih.defeq c T sT st₅ hS₅ (hx.ext E5) (E5.clt hc) hT5 hq₅.1) fun b st₆ hS₆ hE₆ hq₆ => ?_
  have E6 := E5.trans hE₆
  split
  rotate_left
  · exact ok_pure _ hS₆ fun h => absurd h (by decide)
  rename_i hb
  refine ok_bind _ (ok_etaRule hM hS₆ (hx.ext E6) (E6.clt hc) (hE₆.lt hT5) (E6.lt ht)) fun ot st₇ hS₇ hE₇ hq₇ => ?_
  have E7 := E6.trans hE₇
  split
  rotate_left
  · exact ok_pure _ hS₇ fun h => absurd h (by decide)
  rename_i rt
  refine ok_bind _ (ok_etaRule hM hS₇ (hx.ext E7) (E7.clt hc) ((hE₆.trans hE₇).lt hT5) (E7.lt hs))
    fun os st₈ hS₈ hE₈ hq₈ => ?_
  have E8 := E7.trans hE₈
  split
  rotate_left
  · exact ok_pure _ hS₈ fun h => absurd h (by decide)
  rename_i rs
  refine ok_pure _ hS₈ fun he Δ l Γ' W hΓ hwt hws => ?_
  have hrr : rt = rs := of_decide_eq_true (by simpa using he)
  subst hrr
  have hbt : b = true := by simpa using hb
  subst hbt
  -- everything in the context of the original state
  rw [Γx_ext hS E8 hc] at W
  rw [E8.store.tm t ht] at hwt ⊢
  rw [E8.store.tm s hs] at hws ⊢
  have G2 : st₂.Ext st₈ := (hE₃.trans (hE₄.trans hE₅)).trans (hE₆.trans (hE₇.trans hE₈))
  have h1 := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm t ht])
  rw [hE₁.store.tm t ht] at h1
  obtain ⟨htT, hTw⟩ := typed_of_inferWhnf hM hΓ h1 fun hw => by
    have := hq₂.2 Δ l Γ' (by rwa [Γx_ext hS E2 hc]) hΓ (by rwa [hE₂.store.tm tT hq₁.1])
    rwa [hE₂.store.tm tT hq₁.1] at this
  have h5 := hq₅.2 Δ l Γ' (by rwa [Γx_ext hS E5 hc]) hΓ (by rwa [E5.store.tm s hs])
  rw [E5.store.tm s hs] at h5
  have hsTw : VExpr.WF env U Γ' ((st₅.s.tm sT).lift' l) := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ h5; ⟨_, h⟩
  have h6 := hq₆ rfl Δ l Γ' (by rwa [Γx_ext hS E6 hc]) hΓ
    (by rwa [hE₆.store.tm T hT5, (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1])
    (by rwa [hE₆.store.tm sT hq₅.1])
  rw [hE₆.store.tm T hT5, (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1,
    hE₆.store.tm sT hq₅.1] at h6
  have hsT : env.HasType U Γ' ((st.s.tm s).lift' l) ((st₂.s.tm T).lift' l) :=
    hasType_of_red hM hΓ h5 fun _ => let ⟨_, h⟩ := h6; ⟨_, h.symm⟩
  have e7 := (hq₇ rt rfl).2 Δ l Γ' (by rwa [Γx_ext hS E7 hc]) hΓ
    (by rwa [(hE₆.trans hE₇).store.tm T hT5, (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1])
    (by rwa [(hE₆.trans hE₇).store.tm T hT5, (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1,
      E7.store.tm t ht])
  rw [E7.store.tm t ht] at e7
  have e8 := (hq₈ rt rfl).2 Δ l Γ' (by rwa [Γx_ext hS E8 hc]) hΓ
    (by rwa [((hE₆.trans hE₇).trans hE₈).store.tm T hT5,
      (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1])
    (by rwa [((hE₆.trans hE₇).trans hE₈).store.tm T hT5,
      (hE₃.trans (hE₄.trans hE₅)).store.tm T hq₂.1, E8.store.tm s hs])
  rw [E8.store.tm s hs, hE₈.store.tm rt (hq₇ rt rfl).1] at e8
  obtain ⟨_, h8⟩ := e8
  exact IsDefEqU.trans hM hΓ e7 ⟨_, h8.symm⟩

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem EtaQ.ext {st st' : St} {c T x : Nat} {r : Option Nat} (hS : StOK env U st) (h : st.Ext st')
    (hc : c < st.cx.size) (hT : T < st.s.size) (hx : x < st.s.size) (hq : EtaQ env U c T x r st) :
    EtaQ env U c T x r st' := fun R hR => by
  obtain ⟨hRl, hq⟩ := hq R hR
  refine ⟨h.lt hRl, fun Δ => ?_⟩
  rw [Γx_ext hS h hc, h.store.tm T hT, h.store.tm x hx, h.store.tm R hRl]; exact hq Δ

theorem etaStruct_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : EtaStructOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.etaStruct.eq_2]
  refine ok_bind _ (ok_spine hS hs) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, args⟩ := sp
  obtain ⟨hh, hargs, hsm⟩ := hsp
  dsimp only at hh hargs hsm
  refine ok_bind _ (ok_node hS₁) fun nd st₂ hS₂ hE₂ _ => ?_
  have E2 := hE₁.trans hE₂
  repeat' (first | (exact ok_pure _ hS₂ fun h => absurd h (by decide)) | split)
  refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E2) (E2.clt hc) (E2.lt hs)) fun sT st₃ hS₃ hE₃ hq₃ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ih.infer c t st₃ hS₃ (hx.ext E3) (E3.clt hc) (E3.lt ht)) fun tT st₄ hS₄ hE₄ hq₄ => ?_
  have E4 := E3.trans hE₄
  refine ok_bind _ (ih.defeq c tT sT st₄ hS₄ (hx.ext E4) (E4.clt hc) hq₄.1 (hE₄.lt hq₃.1))
    fun b st₅ hS₅ hE₅ hq₅ => ?_
  have E5 := E4.trans hE₅
  split
  rotate_left
  · exact ok_pure _ hS₅ fun h => absurd h (by decide)
  rename_i hb
  have hbt : b = true := by simpa using hb
  subst hbt
  have hsT5 : sT < st₅.s.size := (hE₄.trans hE₅).lt hq₃.1
  refine ok_bind _ (ih.whnf c sT st₅ hS₅ (hx.ext E5) (E5.clt hc) hsT5) fun T st₆ hS₆ hE₆ hq₆ => ?_
  have E6 := E5.trans hE₆
  refine ok_bind _ (ok_etaRule hM hS₆ (hx.ext E6) (E6.clt hc) hq₆.1 (E6.lt ht)) fun o st₇ hS₇ hE₇ hq₇ => ?_
  have E7 := E6.trans hE₇
  split
  rotate_left
  · exact ok_pure _ hS₇ fun h => absurd h (by decide)
  rename_i r
  have hr7 := (hq₇ r rfl).1
  refine ok_bind _ (ok_spine hS₇ hr7) fun sp2 st₈ hS₈ hE₈ hsp2 => ?_
  obtain ⟨rh, fs⟩ := sp2
  obtain ⟨hrh, hfs, hrm⟩ := hsp2
  dsimp only at hrh hfs hrm ⊢
  have E8 := E7.trans hE₈
  split
  · exact ok_pure _ hS₈ fun h => absurd h (by decide)
  rename_i hlen
  have hlen' : fs.length = args.length := by simpa using hlen
  have hargs8 : ∀ a ∈ args, a < st₈.s.size := fun a ha =>
    ((((((hE₂.trans hE₃).trans hE₄).trans hE₅).trans hE₆).trans hE₇).trans hE₈).lt (hargs a ha)
  have hzip : ∀ p ∈ fs.zip args, p.1 < st₈.s.size ∧ p.2 < st₈.s.size := fun p hp =>
    ⟨hfs _ (List.of_mem_zip hp).1, hargs8 _ (List.of_mem_zip hp).2⟩
  refine ok_bind _ (ih.defeqArgs c (fs.zip args) st₈ hS₈ (hx.ext E8) (E8.clt hc) hzip)
    fun b2 st₉ hS₉ hE₉ hq₉ => ?_
  split
  rotate_left
  · exact ok_pure _ hS₉ fun h => absurd h (by decide)
  rename_i hb2
  have hb2t : b2 = true := by simpa using hb2
  subst hb2t
  have E9 := E8.trans hE₉
  have hh9 : h < st₉.s.size := (((((((hE₂.trans hE₃).trans hE₄).trans hE₅).trans hE₆).trans hE₇).trans hE₈).trans
    hE₉).lt hh
  refine ok_weaken (ih.defeq c rh h st₉ hS₉ (hx.ext E9) (E9.clt hc) (hE₉.lt hrh) hh9) fun b3 st₁₀ hS₁₀ hE₁₀ hq₁₀ => ?_
  -- everything at the final state
  have E10 := E9.trans hE₁₀
  have F1 : st₁.Ext st₁₀ := ((((((((hE₂.trans hE₃).trans hE₄).trans hE₅).trans hE₆).trans hE₇).trans hE₈).trans
    hE₉).trans hE₁₀)
  have F7 : st₇.Ext st₁₀ := (hE₈.trans hE₉).trans hE₁₀
  have hc1 := hE₁.clt hc
  intro hb3 Δ l Γ' W hΓ hwt hws
  subst hb3
  -- r ≡ s
  have hrs : EqQ env U c r s true st₁₀ := by
    refine eqQ_apps hM (f := rh) (g := h) (as := fs) (bs := args) hlen' ?_ ?_ ?_ ?_
    · rw [Store.tmApps_eq', (hE₉.trans hE₁₀).store.tm r (hE₈.lt hr7), ← hrm, Store.tmApps_eq']
      congr 1 <;> first
        | exact List.map_congr_left fun p hp => (hE₉.trans hE₁₀).store.tm p (hfs p hp)
        | exact (hE₉.trans hE₁₀).store.tm rh hrh
    · rw [Store.tmApps_eq', F1.store.tm s (hE₁.lt hs), ← hsm, Store.tmApps_eq']
      congr 1 <;> first
        | exact List.map_congr_left fun p hp => F1.store.tm p (hargs p hp)
        | exact F1.store.tm h hh
    · exact hq₁₀
    · exact (hq₉.ext hS₉ hE₁₀ (E9.clt hc) fun p hp => ⟨hE₉.lt (hzip p hp).1, hE₉.lt (hzip p hp).2⟩) rfl
  have q3 := hq₃.ext hS₃ (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans F7)))) (E3.clt hc) (E3.lt hs)
  have q4 := hq₄.ext hS₄ (hE₅.trans (hE₆.trans (hE₇.trans F7))) (E4.clt hc) (E4.lt ht)
  have q5 := hq₅.ext hS₅ (hE₆.trans (hE₇.trans F7)) (E5.clt hc) (hE₅.lt hq₄.1) hsT5
  have q6 := hq₆.ext hS₆ (hE₇.trans F7) (E6.clt hc) (hE₆.lt hsT5)
  have q7 := hq₇.ext hS₇ F7 (E7.clt hc) (hE₇.lt hq₆.1) (E7.lt ht)
  have hsS := q3.2 Δ l Γ' W hΓ hws
  have htT := q4.2 Δ l Γ' W hΓ hwt
  have hsTw : VExpr.WF env U _ ((st₁₀.s.tm sT).lift' l) := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hsS; ⟨_, h⟩
  have htTw : VExpr.WF env U _ ((st₁₀.s.tm tT).lift' l) := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ htT; ⟨_, h⟩
  have htsT := hasType_of_red hM hΓ htT fun _ => q5 rfl Δ l Γ' W hΓ htTw hsTw
  obtain ⟨htT', hTw⟩ := typed_of_inferWhnf hM hΓ htsT (q6.2 Δ l Γ' W hΓ)
  have htr := (q7 r rfl).2 Δ l Γ' W hΓ hTw htT'
  obtain ⟨_, htr'⟩ := htr
  exact IsDefEqU.trans hM hΓ ⟨_, htr'⟩ (hrs rfl Δ l Γ' W hΓ ⟨_, htr'.hasType.2⟩ hws)

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem ok_isSelector {st : St} {nf i : Nat} (hS : StOK env U st) :
    Ok env U (M.isSelector nf i) st (fun _ _ => True) := by
  unfold M.isSelector
  exact ok_bind _ (ok_get hS) fun _ _ hS' _ _ => ok_pure _ hS' trivial

theorem toCtorWhenStructure_succ (hM : MetaK env) (ih : ChecksOK env U cx n) :
    ToCtorWhenStructureOK env U cx (n + 1) := by
  intro c sh ls args major st hS hx hc hm
  rw [M.toCtorWhenStructure.eq_2]
  repeat' (first | (exact ok_pure _ hS fun _ h => nomatch h) | split)
  all_goals refine ok_bind _ (ok_isSelector hS) fun b st₁ hS₁ hE₁ _ => ?_
  all_goals repeat' (first | (exact ok_pure _ hS₁ fun _ h => nomatch h) | split)
  refine ok_bind _ (ih.infer c major st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) (hE₁.lt hm)) fun mT st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  refine ok_bind _ (ih.whnf c mT st₂ hS₂ (hx.ext E2) (E2.clt hc) hq₂.1) fun T st₃ hS₃ hE₃ hq₃ => ?_
  have E3 := E2.trans hE₃
  refine ok_bind _ (ok_spine hS₃ hq₃.1) fun sp st₄ hS₄ hE₄ _ => ?_
  have E4 := E3.trans hE₄
  obtain ⟨h, targs⟩ := sp
  dsimp only
  refine ok_bind _ (ok_node hS₄) fun nd st₅ hS₅ hE₅ _ => ?_
  have E5 := E4.trans hE₅
  repeat' (first | (exact ok_pure _ hS₅ fun _ h => nomatch h) | split)
  have hT5 : T < st₅.s.size := (hE₄.trans hE₅).lt hq₃.1
  refine ok_bind _ (ih.isProp c T st₅ hS₅ (hx.ext E5) (E5.clt hc) hT5) fun bp st₆ hS₆ hE₆ _ => ?_
  have E6 := E5.trans hE₆
  split
  · exact ok_pure _ hS₆ fun _ h => nomatch h
  refine ok_weaken (ok_etaRule hM hS₆ (hx.ext E6) (E6.clt hc) (hE₆.lt hT5) (E6.lt hm))
    fun o st₇ hS₇ hE₇ hq₇ x hox => ?_
  subst hox
  obtain ⟨hxl, hq⟩ := hq₇ x rfl
  refine ⟨hxl, fun Δ l Γ' W hΓ hw => ?_⟩
  have F2 : st₂.Ext st₇ := hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇)))
  have q2 := hq₂.ext hS₂ F2 (E2.clt hc) (E2.lt hm)
  have q3 := hq₃.ext hS₃ (hE₄.trans (hE₅.trans (hE₆.trans hE₇))) (E3.clt hc) (hE₃.lt hq₂.1)
  obtain ⟨hmT, hTw⟩ := typed_of_inferWhnf hM hΓ (q2.2 Δ l Γ' W hΓ hw) (q3.2 Δ l Γ' W hΓ)
  exact hq Δ l Γ' W hΓ hTw hmT

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem toCtorWhenK_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ToCtorWhenKOK env U cx (n + 1) := by
  intro c sh major st hS hx hc hm
  have bail : ∀ st' : St, StOK env U st' → major < st'.s.size →
      Ok env U (pure major : M Nat) st' (RedQ env U c major) := fun st' h hm' => ok_pure _ h (RedQ.refl hm')
  rw [M.toCtorWhenK.eq_2]
  repeat' (first | exact bail _ hS hm | split)
  rename_i _ k np hrules _ cv hfind _ uk tk hctyk
  refine ok_bind _ (ih.infer c major st hS hx hc hm) fun mT st₁ hS₁ hE₁ hq₁ => ?_
  have hm1 := hE₁.lt hm
  refine ok_bind _ (ih.whnf c mT st₁ hS₁ (hx.ext hE₁) (hE₁.clt hc) hq₁.1) fun T st₂ hS₂ hE₂ hq₂ => ?_
  have E2 := hE₁.trans hE₂
  have hm2 := hE₂.lt hm1
  refine ok_bind _ (ok_spine hS₂ hq₂.1) fun sp st₃ hS₃ hE₃ hsp => ?_
  have E3 := E2.trans hE₃
  have hm3 := hE₃.lt hm2
  obtain ⟨h, targs⟩ := sp
  obtain ⟨hh, htargs, hspe⟩ := hsp
  dsimp only at hh htargs hspe ⊢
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
  refine ok_bind _ (ih.isProp c T st₅ hS₅ (hx.ext (E4.trans hE₅)) ((E4.trans hE₅).clt hc) hT5)
    fun b st₆ hS₆ hE₆ hq₆ => ?_
  have hm6 := hE₆.lt hm5
  split
  rotate_left
  · exact bail _ hS₆ hm6
  rename_i hb
  have E5 := E4.trans hE₅
  have E6 := E5.trans hE₆
  refine ok_bind _ (ok_intern hS₆ (x := .const k lsI) trivial) fun j st₇ hS₇ hE₇ hj => ?_
  have E7 := E6.trans hE₇
  have hts7 : ∀ a ∈ List.take np targs, a < st₇.s.size := fun a ha =>
    (hE₄.trans (hE₅.trans (hE₆.trans hE₇))).lt (htargs a (List.mem_of_mem_take ha))
  refine ok_bind _ (ok_apps hS₇ hj.1 hts7) fun ca st₈ hS₈ hE₈ hca => ?_
  have E8 := E7.trans hE₈
  refine ok_bind _ (ih.infer c ca st₈ hS₈ (hx.ext E8) (E8.clt hc) hca.1) fun ity st₉ hS₉ hE₉ hq₉ => ?_
  have E9 := E8.trans hE₉
  have F39 : st₃.Ext st₉ := hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₈.trans hE₉))))
  have hT9 : T < st₉.s.size := (hE₃.trans F39).lt hq₂.1
  refine ok_bind _ (ih.defeq c T ity st₉ hS₉ (hx.ext E9) (E9.clt hc) hT9 hq₉.1) fun r st₁₀ hS₁₀ hE₁₀ hq₁₀ => ?_
  split
  rotate_left
  · exact bail _ hS₁₀ ((E9.trans hE₁₀).lt hm)
  rename_i hr
  have hr' : r = true := by simpa using hr
  refine ok_pure _ hS₁₀ ⟨(hE₉.trans hE₁₀).lt hca.1, fun Δ l Γ' W hΓ hw => ?_⟩
  have G0 : st.Ext st₁₀ := E9.trans hE₁₀
  rw [Γx_ext hS G0 hc] at W
  rw [G0.store.tm major hm] at hw ⊢
  -- `major : T`
  have h1 := hq₁.2 Δ l Γ' (by rwa [Γx_ext hS hE₁ hc]) hΓ (by rwa [hE₁.store.tm major hm])
  rw [hE₁.store.tm major hm] at h1
  have h2 := hq₂.2 Δ l Γ' (by rwa [Γx_ext hS E2 hc]) hΓ
    (by rw [hE₂.store.tm mT hq₁.1]; exact wf_of_hasType hM hΓ h1)
  rw [hE₂.store.tm mT hq₁.1] at h2
  obtain ⟨hmajT, hTw⟩ := typed_of_inferWhnf hM hΓ h1 (fun _ => h2)
  -- `T = I lsI ps`
  have hth3 : st₃.s.tm h = .const I lsI := by
    have := (tm_node hS₄ (.refl _) hnd).2.2
    rw [hE₄.store.tm h hh] at this; exact this
  have hst : st₃.s.tm T = st₂.s.tm T := hE₃.store.tm T hq₂.1
  have hT3 : st₂.s.tm T = (targs.map st₃.s.tm).foldl .app (.const I lsI) := by
    rw [← hst, ← hspe, Store.tmApps_eq', hth3]
  have hTwA := hTw
  rw [hT3, lift'_foldl_const] at hTwA
  -- the constants `I` and `k`
  obtain ⟨ci', hci', hls, -⟩ := (VExpr.WF.apps_inv hM hΓ hTwA).1.const_inv hM.ordered hΓ
  obtain ⟨htIlt, ciI, hciI, hcuI, htI'⟩ := hx.cty hctyI
  obtain ⟨htklt, cik, hcik, hcuk, htk'⟩ := hx.cty hctyk
  have hciI' : ciI = ci' := Option.some.inj (hciI.symm.trans hci')
  subst hciI'
  have hu : uk = lsI.length ∧ uI = uk := by simpa [bne_iff_ne] using hlev
  have hAk' : Ak = AI := by simpa using hAk
  have hN' : lsI.map lnorm = lsI := by simpa using hN
  obtain ⟨hAl, -, -, hktm⟩ := peelPi_spec hS₅.store (E5.lt htklt) hpk
  obtain ⟨-, -, -, hItm⟩ := peelPi_spec hS₅.store (E5.lt htIlt) hpI
  rw [← hAk'] at hItm
  have hTk : normLvE cik.type = forallTel (Ak.map st₅.s.tm) (st₅.s.tm sk) := by
    rw [← htk', ← hktm]; exact (E5.store.tm tk htklt).symm
  have hTI : normLvE ciI.type = forallTel (Ak.map st₅.s.tm) (st₅.s.tm sI) := by
    rw [← htI', ← hItm]; exact (E5.store.tm tI htIlt).symm
  have hpl : (((targs.take np).map st₃.s.tm).map (·.lift' l)).length = (Ak.map st₅.s.tm).length := by
    simp only [List.length_map, List.length_take, hAl]; omega
  have hpre : VExpr.WF env U Γ' ((((targs.take np).map st₃.s.tm).map (·.lift' l)).foldl .app (.const I lsI)) := by
    have e : targs = targs.take np ++ targs.drop np := (List.take_append_drop _ _).symm
    rw [e, List.map_append, List.map_append, List.foldl_append] at hTwA
    exact (VExpr.WF.apps_inv hM hΓ hTwA).1
  have hwfk := ctorApp_wf hM hΓ hciI hcik hls (by omega) (by omega) hTI hTk hpl hpre
  -- the constructor application in the final state
  have F37 : st₃.Ext st₇ := hE₄.trans (hE₅.trans (hE₆.trans hE₇))
  have hjtm : st₇.s.tm j = .const k lsI := by
    have : st₇.s.tm j = .const k (lsI.map lnorm) := hj.2
    rw [hN'] at this; exact this
  have hmap7 : (List.take np targs).map st₇.s.tm = (List.take np targs).map st₃.s.tm :=
    List.map_congr_left fun x hx => F37.store.tm x (htargs x (List.mem_of_mem_take hx))
  have hca8 : st₈.s.tm ca = ((targs.take np).map st₃.s.tm).foldl .app (.const k lsI) := by
    rw [hca.2, Store.tmApps_eq', hjtm, hmap7]
  have hca9 : st₉.s.tm ca = ((targs.take np).map st₃.s.tm).foldl .app (.const k lsI) := by
    rw [hE₉.store.tm ca hca.1, hca8]
  have hca10 : st₁₀.s.tm ca = ((targs.take np).map st₃.s.tm).foldl .app (.const k lsI) := by
    rw [hE₁₀.store.tm ca (hE₉.lt hca.1), hca9]
  -- `ca : ity` and `T ≡ ity`
  have h3 := hq₉.2 Δ l Γ' (by rwa [Γx_ext hS E9 hc]) hΓ (by rw [hca9, lift'_foldl_const]; exact hwfk)
  rw [hca9, lift'_foldl_const] at h3
  have G2 : st₂.Ext st₁₀ := hE₃.trans (F39.trans hE₁₀)
  have hT10 : st₁₀.s.tm T = st₂.s.tm T := G2.store.tm T hq₂.1
  have hity10 : st₁₀.s.tm ity = st₉.s.tm ity := hE₁₀.store.tm ity hq₉.1
  have h4 := hq₁₀ hr' Δ l Γ' (by rwa [Γx_ext hS G0 hc]) hΓ (by rw [hT10]; exact hTw)
    (by rw [hity10]; exact wf_of_hasType hM hΓ h3)
  rw [hT10, hity10] at h4
  have hctorT : env.HasType U Γ' ((((targs.take np).map st₃.s.tm).map (·.lift' l)).foldl .app (.const k lsI))
      ((st₂.s.tm T).lift' l) :=
    hasType_of_red hM hΓ h3 fun _ => let ⟨_, hh⟩ := h4; ⟨_, hh.symm⟩
  have hprop := hq₆ hb Δ l Γ' (by rwa [Γx_ext hS E6 hc]) hΓ
    (by rw [(hE₃.trans (hE₄.trans (hE₅.trans hE₆))).store.tm T hq₂.1]; exact hTw)
  rw [(hE₃.trans (hE₄.trans (hE₅.trans hE₆))).store.tm T hq₂.1] at hprop
  rw [hca10, lift'_foldl_const]
  exact ⟨_, .proofIrrel hprop hmajT hctorT⟩

end

/-! ## Literals: the offset view and native Nat steps (`offset`, `reduceNat`) -/

section
open SpecK.NatOps

theorem normLvE_dblV : normLvE Soulgem.Spec.dblV = Soulgem.Spec.dblV := by decide

theorem normLvE_repeat (k : Nat) :
    normLvE (Nat.repeat Soulgem.Spec.natSuccV k Soulgem.Spec.natZeroV) =
      Nat.repeat Soulgem.Spec.natSuccV k Soulgem.Spec.natZeroV := by
  induction k with
  | zero => rfl
  | succ k ih => show VExpr.app _ (normLvE _) = _; rw [ih]; rfl

theorem normLvE_natB (k : Nat) : normLvE (Soulgem.Spec.natB k) = Soulgem.Spec.natB k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < Soulgem.Spec.natUnaryBelow
    · rw [Soulgem.SpecK.natB_lt h, normLvE_repeat]
    · have hk : k / 2 < k := by unfold Soulgem.Spec.natUnaryBelow at h; omega
      rw [Soulgem.SpecK.natB_ge (by omega)]
      split
      · show VExpr.app (normLvE _) (normLvE _) = _; rw [normLvE_dblV, ih _ hk]
      · show VExpr.app _ (VExpr.app (normLvE _) (normLvE _)) = _; rw [normLvE_dblV, ih _ hk]; rfl

/-- `litOf?`'s walk: a numeral it reads is the canonical image `natB k`. -/
theorem litOf_go_spec {st : St} (hS : StOK env U st) (hx : CxOK env cx st) :
    ∀ f i k, M.litOf?.go st f i = some k → i < st.s.size ∧ st.s.tm i = Soulgem.Spec.natB k
  | 0, _, _, h => by simp [M.litOf?.go] at h
  | f + 1, i, k, h => by
    simp only [M.litOf?.go] at h
    split at h
    · rename_i hi; cases h; subst hi; exact ⟨hx.zero.1, by rw [hx.zero.2]; rfl⟩
    split at h
    · rename_i g x hgx
      refine ⟨TArr.lt_size_of_getElem? hgx, ?_⟩
      have hti : st.s.tm i = .app (st.s.tm g) (st.s.tm x) := (tm_node hS (.refl _) hgx).2.2
      split at h
      · rename_i hg
        subst hg
        cases hk : M.litOf?.go st f x with
        | none => rw [hk] at h; cases h
        | some k' =>
          rw [hk] at h
          have ih := (litOf_go_spec hS hx f x k' hk).2
          simp only [Option.bind_some] at h
          rw [hti, hx.succ.2, ih]
          split at h
          · rename_i hc
            cases h
            rcases Bool.or_eq_true_iff.1 hc with hc | hc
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
            have ih := (litOf_go_spec hS hx f x k' hk).2
            simp only [Option.bind_some] at h
            rw [hti, hx.dbl.2, ih, normLvE_dblV]
            split at h
            · rename_i hc
              cases h
              rw [Soulgem.SpecK.natB_ge (n := 2 * k') (by simpa using hc)]
              simp only [show 2 * k' % 2 = 0 by omega, ite_true, show 2 * k' / 2 = k' by omega]
            · cases h
        · cases h
    · cases h

theorem ok_ofV {st : St} (hS : StOK env U st) (e : VExpr) :
    Ok env U (M.ofV e) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = normLvE e) := by
  obtain ⟨h1, h2, h3, h4⟩ := Store.ofV_spec hS.store e
  exact ok_onStore hS (p := ((st.s.ofV e).2, (st.s.ofV e).1)) (by cases st.s.ofV e; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4⟩

theorem ok_litOf' {st : St} {i : Nat} (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (M.litOf? i) st (fun o st' => ∀ k, o = some k → i < st'.s.size ∧ st'.s.tm i = Soulgem.Spec.natB k) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.litOf? i st = .ok (M.litOf?.go st (i + 1) i) st := rfl
  rw [e] at h; cases h
  exact ⟨rfl, fun k hk => litOf_go_spec hS hx (i + 1) i k hk⟩

/-- `litOf?` behind the checker's literal guard: a literal is read only when the `lit` family is offered. -/
theorem ok_litOfG {st : St} {i : Nat} (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (if cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true then M.litOf? i else pure none) st
      (fun o st' => ∀ k, o = some k → cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true ∧
        i < st'.s.size ∧ st'.s.tm i = Soulgem.Spec.natB k) := by
  by_cases hl : cx.fams.contains Soulgem.SpecK.NatOps.NumFam.lit = true
  · rw [if_pos hl]
    exact ok_weaken (ok_litOf' hS hx) fun o st' _ _ h k hk => ⟨hl, h k hk⟩
  · rw [if_neg hl]
    exact ok_pure _ hS fun _ h => nomatch h

/-- A literal's successor form, from the literal facts (`natB k ≡ succᵏ zero`). -/
theorem natB_succ_defeq (hM : MetaK env) (hL : LitFacts env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (k : Nat) : env.IsDefEqU U Γ (Soulgem.Spec.natB (k + 1)) (.app (.const ``Nat.succ []) (Soulgem.Spec.natB k)) := by
  have h1 : env.IsDefEq U Γ (Soulgem.Spec.natB (k + 1)) (natSucc (unary k)) natTy := hL (k + 1)
  have h2 : env.IsDefEq U Γ (Soulgem.Spec.natB k) (unary k) natTy := hL k
  have hw : VExpr.WF env U Γ (.app (.const ``Nat.succ []) (unary k)) := ⟨_, h1.hasType.2⟩
  obtain ⟨_, _, hf, _⟩ := hw.app_inv hM.ordered hΓ
  have h3 := IsDefEqU.app_congr hM hΓ hw (VEnv.IsDefEqU.refl ⟨_, hf⟩) ⟨_, h2.symm⟩
  exact IsDefEqU.trans hM hΓ ⟨_, h1⟩ h3

/-- `succOf? i = some x`: `i` is `succ x` up to the literal facts. -/
theorem ok_succOf {st : St} {i : Nat} (hM : MetaK env) (hS : StOK env U st) (hx : CxOK env cx st) :
    Ok env U (M.succOf? cx i) st (fun o st' => ∀ x, o = some x → x < st'.s.size ∧ ∀ (l : Lift) Γ, OnCtx Γ (env.IsType U) →
      VExpr.WF env U Γ ((st'.s.tm i).lift' l) →
        env.IsDefEqU U Γ ((st'.s.tm i).lift' l) (.app (.const ``Nat.succ []) ((st'.s.tm x).lift' l))) := by
  unfold M.succOf?
  refine ok_bind _ (ok_get hS) fun st₁ st₁' hS₁ hE₁ ha => ?_
  subst ha
  have hE := hE₁
  extract_lets jp
  have hjp : Ok env U (jp ()) st₁ (fun o st' => ∀ x, o = some x → x < st'.s.size ∧ ∀ (l : Lift) Γ, OnCtx Γ (env.IsType U) →
      VExpr.WF env U Γ ((st'.s.tm i).lift' l) →
        env.IsDefEqU U Γ ((st'.s.tm i).lift' l) (.app (.const ``Nat.succ []) ((st'.s.tm x).lift' l))) := by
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
      refine ok_bind _ (ok_ofV hS₂ (Soulgem.Spec.natB k)) fun j st₃ hS₃ hE₃ hj => ?_
      refine ok_pure _ hS₃ fun x hxj => ?_
      cases hxj
      refine ⟨hj.1, fun l Γ hΓ _ => ?_⟩
      rw [hE₃.store.tm i hk.1, hk.2, hj.2, normLvE_natB, lift'_closed (Soulgem.SpecK.natB_closed _),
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
      obtain ⟨-, -, hx'', htm⟩ := tm_bin (mk := .app) (mkV := .app) hS₁ (.refl _) (fun _ => rfl) id hnx
      refine ⟨hx'', fun l Γ hΓ hw => ?_⟩
      rw [htm, (hx.ext hE₁).succ.2] at hw ⊢
      exact VEnv.IsDefEqU.refl hw
    · exact hjp
  · exact hjp

theorem offset_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : OffsetOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.offset.eq_2]
  refine ok_bind _ (ok_litOf' (i := t) hS hx) fun o1 st₁ hS₁ hE₁ ho1 => ?_
  refine ok_bind _ (ok_litOf' (i := s) hS₁ (hx.ext hE₁)) fun o2 st₂ hS₂ hE₂ ho2 => ?_
  have E2 := hE₁.trans hE₂
  split
  · rename_i hcnd
    simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
    obtain ⟨rfl, rfl⟩ := hcnd
    refine ok_pure _ hS₂ fun _ Δ _ _ _ _ hwt _ => ?_
    have h1 := ho1 0 rfl
    have e1 : st₂.s.tm t = Soulgem.Spec.natB 0 := (hE₂.store.tm t h1.1).trans h1.2
    rw [e1] at hwt; rw [e1, (ho2 0 rfl).2]
    exact VEnv.IsDefEqU.refl hwt
  refine ok_bind _ (ok_succOf (i := t) hM hS₂ (hx.ext E2)) fun p1 st₃ hS₃ hE₃ hp1 => ?_
  refine ok_bind _ (ok_succOf (i := s) hM hS₃ (hx.ext (E2.trans hE₃))) fun p2 st₄ hS₄ hE₄ hp2 => ?_
  have E4 := E2.trans (hE₃.trans hE₄)
  split
  · rename_i t' s'
    obtain ⟨ht', hT⟩ := hp1 t' rfl
    obtain ⟨hs', hS'⟩ := hp2 s' rfl
    refine ok_bind _ (ih.defeqCore c t' s' st₄ hS₄ (hx.ext E4) (E4.clt hc) (hE₄.lt ht') hs')
      fun r st₅ hS₅ hE₅ hr => ?_
    refine ok_pure _ hS₅ fun hb Δ l Γ' W hΓ hwt hws => ?_
    have hr' : r = true := by simpa using hb
    have E5 := E4.trans hE₅
    have F35 := hE₄.trans hE₅
    rw [E5.store.tm t ht] at hwt ⊢
    rw [E5.store.tm s hs] at hws ⊢
    rw [Γx_ext hS E5 hc] at W
    have e3 : st₃.s.tm t = st.s.tm t := (E2.trans hE₃).store.tm t ht
    have e4 : st₄.s.tm s = st.s.tm s := E4.store.tm s hs
    have hT' := hT l Γ' hΓ (by rw [e3]; exact hwt)
    have hS'' := hS' l Γ' hΓ (by rw [e4]; exact hws)
    rw [e3] at hT'
    rw [e4] at hS''
    obtain ⟨_, _, _, hwt'⟩ := (IsDefEqU.wf_right hT').app_inv hM.ordered hΓ
    obtain ⟨_, _, hsucc, hws'⟩ := (IsDefEqU.wf_right hS'').app_inv hM.ordered hΓ
    have heq := hr hr' Δ l Γ' (by rw [Γx_ext hS E5 hc]; exact W) hΓ
      (by rw [hE₅.store.tm t' (hE₄.lt ht')]; exact ⟨_, by rw [hE₄.store.tm t' ht']; exact hwt'⟩)
      (by rw [hE₅.store.tm s' hs']; exact ⟨_, hws'⟩)
    rw [hE₅.store.tm t' (hE₄.lt ht'), hE₄.store.tm t' ht', hE₅.store.tm s' hs'] at heq
    have hc' := IsDefEqU.app_congr hM hΓ (IsDefEqU.wf_right hT') (VEnv.IsDefEqU.refl ⟨_, hsucc⟩) heq
    exact IsDefEqU.trans hM hΓ hT' (IsDefEqU.trans hM hΓ hc' hS''.symm)
  · exact ok_pure _ hS₄ fun h => absurd h (by decide)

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

theorem reduceNat_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ReduceNatOK env U cx (n + 1) := by
  intro c e st hS hx hc he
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
    obtain ⟨-, hg, hy, htm⟩ := tm_bin (mk := .app) (mkV := .app) hS₃ (.refl _) (fun _ => rfl) id hy0
    split
    · rename_i hgs
      split
      · exact ok_pure _ hS₃ fun _ h => nomatch h
      refine ok_bind _ (ih.whnf c y st₃ hS₃ (hx.ext E3) (E3.clt hc) hy) fun y' st₄ hS₄ hE₄ hy' => ?_
      have E4 := E3.trans hE₄
      refine ok_bind _ (ok_litOf' (i := y') hS₄ (hx.ext E4)) fun o st₅ hS₅ hE₅ ho => ?_
      have E5 := E4.trans hE₅
      split
      · rename_i v
        refine ok_bind _ (ok_ofV hS₅ (Soulgem.Spec.natB (v + 1))) fun j st₆ hS₆ hE₆ hj => ?_
        refine ok_pure _ hS₆ fun x hxj => ?_
        cases hxj
        refine ⟨hj.1, fun Δ l Γ' W hΓ hw => ?_⟩
        have F := hE₄.trans (hE₅.trans hE₆)
        have hsc := (hx.ext E2).succ
        have he6 : st₆.s.tm e = .app (.const ``Nat.succ []) (st₃.s.tm y) := by
          rw [F.store.tm e he₃, htm, hgs, hE₃.store.tm _ hsc.1, hsc.2]
        rw [he6] at hw ⊢
        rw [hj.2, normLvE_natB, lift'_closed (Soulgem.SpecK.natB_closed _)]
        simp only [VExpr.lift'] at hw ⊢
        have hΓ4 : Γx st₆ c Δ = Γx st₄ c Δ := Γx_ext hS₄ (hE₅.trans hE₆) (E4.clt hc) Δ
        rw [hΓ4] at W
        refine natSucc_red hM ((hx.ext E4).litF hl) hΓ hw fun hwy => ?_
        have hv := ho v rfl
        have := hy'.2 Δ l Γ' W hΓ (by rw [hE₄.store.tm y hy]; exact hwy)
        rwa [hE₄.store.tm y hy, ← hE₅.store.tm y' hy'.1, hv.2, lift'_closed (Soulgem.SpecK.natB_closed _)] at this
      · exact ok_pure _ hS₅ fun _ h => nomatch h
    · refine ok_bind _ (ok_node hS₃) fun z st₄ hS₄ hE₄ hz => ?_
      have E4 := E3.trans hE₄
      split
      · rename_i op x
        obtain ⟨-, hop, hx0, htmg⟩ := tm_bin (mk := .app) (mkV := .app) hS₄ (.refl _) (fun _ => rfl) id hz
        refine ok_bind _ (ok_node hS₄) fun w st₅ hS₅ hE₅ hw0 => ?_
        have E5 := E4.trans hE₅
        split
        · rename_i opn
          have hopm := (tm_node hS₅ (.refl _) hw0).2.2
          split
          · rename_i q0 hq0
            split
            · exact ok_pure _ hS₅ fun _ h => nomatch h
            refine ok_bind _ (ih.whnf c x st₅ hS₅ (hx.ext E5) (E5.clt hc) (hE₅.lt hx0))
              fun x' st₆ hS₆ hE₆ hx' => ?_
            have E6 := E5.trans hE₆
            refine ok_bind _ (ok_litOf' (i := x') hS₆ (hx.ext E6)) fun oa st₇ hS₇ hE₇ hoa => ?_
            have E7 := E6.trans hE₇
            split
            · rename_i a
              refine ok_bind _ (ih.whnf c y st₇ hS₇ (hx.ext E7) (E7.clt hc) ((hE₄.trans (hE₅.trans (hE₆.trans hE₇))).lt hy))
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
                  refine ok_bind _ (ok_ofV hS₉ q.rhsB) fun j st₁₀ hS₁₀ hE₁₀ hj => ?_
                  refine ok_pure _ hS₁₀ fun r hr => ?_
                  cases hr
                  refine ⟨hj.1, fun Δ l Γ' W hΓ hw => ?_⟩
                  have F := hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀)))))
                  have he10 : st₁₀.s.tm e = .app (.app (.const opn []) (st₄.s.tm x)) (st₃.s.tm y) := by
                    rw [F.store.tm e he₃, htm, ← hE₄.store.tm g hg, htmg, ← hE₅.store.tm op hop, hopm]
                    rfl
                  rw [he10] at hw ⊢
                  rw [hj.2, normLvE_rhsB, rhsB_lift']
                  simp only [VExpr.lift'] at hw ⊢
                  have hcf : certified cx.fams q = true := by simpa using hcert
                  refine natOp_red hM ((hx.ext E9).litF hl) (hx.ext E9).fams hΓ hq hcf hw (fun hwx => ?_) (fun hwy => ?_)
                  · have G := hE₅.trans hE₆
                    have hΓ6 : Γx st₁₀ c Δ = Γx st₆ c Δ := Γx_ext hS₆ (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))) (E6.clt hc) Δ
                    rw [hΓ6] at W
                    have := hx'.2 Δ l Γ' W hΓ (by rw [G.store.tm x hx0]; exact hwx)
                    rwa [G.store.tm x hx0, ← hE₇.store.tm x' hx'.1, (hoa a rfl).2, lift'_closed (Soulgem.SpecK.natB_closed _)] at this
                  · have G := hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans hE₈)))
                    have hy4 : y < st₃.s.size := hy
                    have hΓ8 : Γx st₁₀ c Δ = Γx st₈ c Δ := Γx_ext hS₈ (hE₉.trans hE₁₀) (E8.clt hc) Δ
                    rw [hΓ8] at W
                    have := hy'.2 Δ l Γ' W hΓ (by rw [G.store.tm y hy4]; exact hwy)
                    rwa [G.store.tm y hy4, ← hE₉.store.tm y' hy'.1, (hob b rfl).2, lift'_closed (Soulgem.SpecK.natB_closed _)] at this
                · exact ok_pure _ hS₉ fun _ h => nomatch h
              · exact ok_pure _ hS₉ fun _ h => nomatch h
            · exact ok_pure _ hS₇ fun _ h => nomatch h
          · exact ok_pure _ hS₅ fun _ h => nomatch h
        · exact ok_pure _ hS₅ fun _ h => nomatch h
      · exact ok_pure _ hS₄ fun _ h => nomatch h
  · exact ok_pure _ hS₃ fun _ h => nomatch h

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

/-- The projection comparison's core: two β-instances of one template at parameters `ps`, `ps'`
and majors `x`, `x'` are equal when the majors are, given the former's injectivity. -/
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

/-! ### Projection images at equivalent level lists

The store keeps levels in `lnorm` form, which does not order `max`, so a term can hold
`Ring.toSemiring.{max u1 u0}` and `Ring.toSemiring.{max u0 u1}` side by side. `projEq` accepts two images whose level
lists are equivalent (`levelsEq`), each recognized at its own levels; the image at `ls'` equals the template instance at
`ls` up to levels (`EqUpToLevels`), so `projEq_core` applies to that instance. -/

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

/-- A template's store side at two equivalent level lists, equal up to levels. -/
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

theorem projEq_succ (hM : MetaK env) (ih : ChecksOK env U cx n) :
    ProjEqOK env U cx (n + 1) := by
  intro c t s st hS hx hc ht hs
  rw [M.projEq.eq_2]
  refine ok_bind _ (ok_spine hS ht) fun sp st₁ hS₁ hE₁ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm⟩ := hsp
  dsimp only at hh has htm
  refine ok_bind _ (ok_spine hS₁ (hE₁.lt hs)) fun sp st₂ hS₂ hE₂ hsp => ?_
  obtain ⟨h', bs⟩ := sp
  obtain ⟨hh', hbs, hsm⟩ := hsp
  dsimp only at hh' hbs hsm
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
      Ok env U (pure false : M Bool) st' (EqQ env U c t s) := fun hS' => ok_pure _ hS' fun h => absurd h (by decide)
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
  refine ok_bind _ (ok_instLC hS₅ hfsz) fun fl st₆ hS₆ hE₆ hfl => ?_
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
  refine ok_bind _ (ok_instLC hS₇ hfsz7) fun fl' st₇' hS₇' hE₇' hfl' => ?_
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
  refine ok_weaken (ih.defeq c x x' st₈ hS₈ (hx.ext E8) (E8.clt hc) hxlt hx'lt) fun b st₉ hS₉ hE₉ hq => ?_
  have F1 : st₁.Ext st₉ :=
    hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans (hE₈.trans hE₉)))))))
  have F2 : st₂.Ext st₉ := hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans (hE₈.trans hE₉))))))
  have F6 : st₆.Ext st₉ := hE₇.trans (hE₇'.trans (hE₈.trans hE₉))
  have F7 : st₇'.Ext st₉ := hE₈.trans hE₉
  have htlt : t < st₁.s.size := hE₁.lt ht
  have hslt : s < st₂.s.size := (hE₁.trans hE₂).lt hs
  intro hb Δ l Γ' W hΓ hwt hws
  obtain ⟨-, Ds, b₁, hDsl, hflD, hnl, hbt1⟩ := hbe1 t1 rfl
  obtain ⟨-, Ds₂, b₂, hDsl₂, hflD₂, hnl₂, hbt2⟩ := hbe2 s1 rfl
  rw [beq_iff_eq.1 ht1] at hbt1
  rw [beq_iff_eq.1 hs1] at hbt2
  -- the heads' levels, from `t` and `s` being well formed
  have hnode : st₃.s.tm h = .const rec ls := by
    have := (hS₃.store.node h _ hnd).2; simpa [Node.denote] using this
  have hnode' : st₄.s.tm h' = .const rec' ls' := by
    have := (hS₄.store.node h' _ hnd').2; simpa [Node.denote] using this
  have htm9 : st₉.s.tm t = (as.map st₉.s.tm).foldl .app (.const rec ls) := by
    rw [F1.store.tm t htlt, ← htm, Store.tmApps_eq', ← (hE₂.trans hE₃).store.tm h hh, hnode,
      List.map_congr_left fun a ha => F1.store.tm a (has a ha)]
  have hsm9 : st₉.s.tm s = (bs.map st₉.s.tm).foldl .app (.const rec' ls') := by
    rw [F2.store.tm s hslt, ← hsm, Store.tmApps_eq', ← (hE₃.trans hE₄).store.tm h' hh', hnode',
      List.map_congr_left fun a ha => F2.store.tm a (hbs a ha)]
  have hlsAll : ∀ l ∈ ls, l.WF U := by
    have := levelsWF_of_lift' (levelsWF_of_wf hΓ hwt)
    rw [htm9] at this
    exact LevelsWF.apps_head _ _ this
  have hlsAll' : ∀ l ∈ ls', l.WF U := by
    have := levelsWF_of_lift' (levelsWF_of_wf hΓ hws)
    rw [hsm9] at this
    exact LevelsWF.apps_head _ _ this
  have hargsW : ∀ a ∈ (bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm, LevelsWF U a := by
    have hall := LevelsWF.apps_args (bs.map st₉.s.tm) (.const rec' ls') (by rw [← hsm9]; exact levelsWF_of_lift' (levelsWF_of_wf hΓ hws))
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
  have hT' : env.HasType uv [] (normLvE fe) T := hfe ▸ hT
  have hflS : st₆.s.tm fl = storeSide (ls.drop (ls.length - uv)) fe := by
    rw [hfl.2, hfe]; rfl
  have hflS' : st₇'.s.tm fl' = storeSide (ls'.drop (ls'.length - uv)) fe := by
    rw [hfl'.2, (hE₆.trans hE₇).store.tm f hfsz, hfe]; rfl
  rw [hflS] at hflD
  rw [hflS'] at hflD₂
  have hsplit : ∀ L, storeSide L fe = lamTel ((lamSplit fe).1.map (storeSide L)) (storeSide L (lamSplit fe).2) := by
    intro L; rw [← storeSide_lamTel, lamTel_lamSplit]
  obtain ⟨-, hb1⟩ := lamTel_eq_nonlam ((hsplit _).symm.trans hflD) (storeSide_nonlam _ (lamSplit_nonlam fe)) hnl
  obtain ⟨-, hb2⟩ := lamTel_eq_nonlam ((hsplit _).symm.trans hflD₂) (storeSide_nonlam _ (lamSplit_nonlam fe)) hnl₂
  -- the `s` side's template at `ls'` is the one at `ls` up to levels, and so are their bodies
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
  have hT9 : st₉.s.tm t = instSeq b₁ ((as.take (sh.nPre - 2) ++ [x]).map st₉.s.tm) 0 := by
    rw [(hE₇'.trans F7).store.tm t ((hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))).lt htlt), hbt1,
      List.map_congr_left fun a ha => (F6.store.tm a (hargs1 a ha)).symm]
  have hS9 : st₉.s.tm s = instSeq b₂ ((bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm) 0 := by
    rw [hE₉.store.tm s ((hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans (hE₇.trans (hE₇'.trans hE₈)))))).lt hslt), hbt2,
      List.map_congr_left fun a ha => (F7.store.tm a (hargs2 a ha)).symm]
  have hlD : Ds.length = ((as.take (sh.nPre - 2)).map st₉.s.tm).length + 1 := by simp [hDsl, hasl]
  have hlD' : Ds.length = ((bs.take (sh.nPre - 2)).map st₉.s.tm).length + 1 := by simp [hDsl, hasl, hbsl]
  -- the bodies are closed over their telescopes, so the embedding reaches the arguments only
  have hclS : ∀ {L : List VLevel} {Es : List VExpr} {bb : VExpr}, (∀ l ∈ L, l.WF U) →
      L.length = uv → storeSide L fe = lamTel Es bb → bb.ClosedN Es.length := by
    intro L Es bb hL hLn he
    have : (storeSide L fe).ClosedN := by
      rw [storeSide_eq_stI]
      obtain ⟨T', h⟩ := stI_hasType hM.ordered hL hLn hT'
      exact h.closedN hM.ordered trivial
    rw [he] at this
    simpa using closedN_lamTel_body Es this
  have hcl1 : b₁.ClosedN ((as.take (sh.nPre - 2) ++ [x]).map st₉.s.tm).length := by
    have := hclS hls' hn hflD
    simpa [hDsl, hasl] using this
  have hcl2 : b₂.ClosedN ((bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm).length := by
    have := hclS hlsS hnS hflD₂
    simpa [hDsl₂, hasl, hbsl] using this
  have hargsW' : ∀ a ∈ ((bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm).map (·.lift' l), LevelsWF U a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact levelsWF_lift' (hargsW y hy)
  have hEqS := eqUpTo_instSeq (((bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm).map (·.lift' l)) (k := 0) hEqB hargsW'
  rw [hT9, lift'_instSeq_closed hcl1] at hwt
  rw [hS9, lift'_instSeq_closed hcl2] at hws
  rw [hT9, hS9, lift'_instSeq_closed hcl1, lift'_instSeq_closed hcl2]
  obtain ⟨A, hA⟩ := hws
  have hA' := VEnv.IsDefEq.eqUpToLevels hM.ordered hΓ hA hEqS
  have hws'' : VExpr.WF env U Γ'
      (instSeq b₁ (((bs.take (sh.nPre - 2) ++ [x']).map st₉.s.tm).map (·.lift' l)) 0) :=
    ⟨A, hA'.symm.trans hA'⟩
  simp only [List.map_append, List.map_singleton, List.map_map] at hwt hws'' hA' ⊢
  have core := projEq_core hM (ih.inj hp) hΓ hls' hn hT' hCs hD hflD hnl
    (ps := (as.take (sh.nPre - 2)).map ((·.lift' l) ∘ st₉.s.tm))
    (ps' := (bs.take (sh.nPre - 2)).map ((·.lift' l) ∘ st₉.s.tm))
    (by simp [hDsl, hasl]) (by simp [hDsl, hasl, hbsl]) hwt hws''
    (fun hw hw' => hq hb Δ l Γ' W hΓ hw hw')
  exact IsDefEqU.trans hM hΓ core ⟨A, hA'.symm⟩



/-! ## ι reduction: `reduceRec` -/

section
variable {env : VEnv} {U : Nat}

/-- Replacing one argument of a well-typed spine by an equal one. -/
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

/-- The recursor spine with the major slot (index `m`) replaced by `x`: reachable from the original by equalities. -/
def MajQ (env : VEnv) (U : Nat) (c : Nat) (R : VExpr) (Tas : List VExpr) (m : Nat) (x : Nat) (st : St) : Prop :=
  x < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((Tas.foldl .app R).lift' l) →
    env.IsDefEqU U Γ' ((Tas.foldl .app R).lift' l) (((Tas.take m ++ st.s.tm x :: Tas.drop (m + 1)).foldl .app R).lift' l)

theorem MajQ.ext {R Tas m c x} {st st' : St} (hS : StOK env U st) (h : st.Ext st') (hc : c < st.cx.size)
    (hq : MajQ env U c R Tas m x st) : MajQ env U c R Tas m x st' := by
  obtain ⟨hx, hq⟩ := hq
  refine ⟨Nat.lt_of_lt_of_le hx h.store.size, fun Δ => ?_⟩
  rw [Γx_ext hS h hc, h.store.tm x hx]; exact hq Δ

theorem MajQ.step (hM : MetaK env) {R Tas m c x y} {st : St} (hq : MajQ env U c R Tas m x st) (hr : RedQ env U c x y st) :
    MajQ env U c R Tas m y st := by
  refine ⟨hr.1, fun Δ l Γ' W hΓ hw => ?_⟩
  have h1 := hq.2 Δ l Γ' W hΓ hw
  simp only [lift'_foldl_app, List.map_append, List.map_cons] at h1 ⊢
  have hw1 := IsDefEqU.wf_right h1
  have hwx : VExpr.WF env U Γ' ((st.s.tm x).lift' l) :=
    (VExpr.WF.apps_inv hM hΓ hw1).2 _ (by simp)
  exact IsDefEqU.trans hM hΓ h1 (spine_replace hM hΓ _ _ hw1 (hr.2 Δ l Γ' W hΓ hwx))

theorem MajQ.init (hM : MetaK env) {R Tas m c} {st : St} {x : Nat} (hx : x < st.s.size) (hm : m < Tas.length)
    (htm : st.s.tm x = Tas[m]) : MajQ env U c R Tas m x st := by
  refine ⟨hx, fun Δ l Γ' W hΓ hw => ?_⟩
  rw [htm, ← List.drop_eq_getElem_cons hm, List.take_append_drop]
  exact VEnv.IsDefEqU.refl hw

theorem apps_refl_congr (hM : MetaK env) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {f g : VExpr} (xs : List VExpr)
    (hw : VExpr.WF env U Γ (xs.foldl .app f)) (h : env.IsDefEqU U Γ f g) :
    env.IsDefEqU U Γ (xs.foldl .app f) (xs.foldl .app g) :=
  IsDefEqU.apps_congr hM hΓ rfl hw h fun p hp => by
    obtain ⟨x, y⟩ := p
    obtain rfl := mem_zip_self hp
    exact VEnv.IsDefEqU.refl ((VExpr.WF.apps_inv hM hΓ hw).2 x (List.of_mem_zip hp).1)

/-- `H`: from the major-replaced spine at `R` to the rest applied to `e0'`'s term. -/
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

theorem ok_iotaTail (hM : MetaK env) {st : St} {c : Nat} {rec : Name} {ls : List VLevel} {args asI rest : List Nat}
    {uv rhs : Nat} {df : VDefEq} {Ds : List VExpr} {b : VExpr} (hS : StOK env U st)
    (hc : c < st.cx.size) (hargs : ∀ a ∈ args, a < st.s.size) (hasI : ∀ a ∈ asI, a < st.s.size)
    (hrest : ∀ a ∈ rest, a < st.s.size) (hrr : rhs < st.s.size) (hrtm : st.s.tm rhs = normLvE df.rhs)
    (hdf : env.defeqs df) (hdfu : df.uvars = uv) (hDet : Det env uv (lamSplit df.lhs).1 (lamSplit df.lhs).2)
    (hlen : uv = ls.length) (hfl : storeSide ls df.lhs = lamTel Ds b) (hnl : ∀ A c, b ≠ .lam A c)
    (hlD : Ds.length = asI.length)
    (H : ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
      VExpr.WF env U Γ' ((appsTm st (.const rec ls) args).lift' l) →
      env.IsDefEqU U Γ' ((appsTm st (.const rec ls) args).lift' l)
        (((rest.map st.s.tm).foldl .app (instSeq b (asI.map st.s.tm) 0)).lift' l)) :
    Ok env U (do
      let j ← M.instLC ls rhs
      let j ← M.apps j asI
      let j ← M.apps j rest
      pure (some j) : M (Option Nat)) st (RecQ env U c rec ls args) := by
  refine ok_bind _ (ok_instLC hS hrr) fun j1 st₁ hS₁ hE₁ hj1 => ?_
  have has1 : ∀ a ∈ asI, a < st₁.s.size := fun a ha => hE₁.lt (hasI a ha)
  refine ok_bind _ (ok_apps hS₁ hj1.1 has1) fun j2 st₂ hS₂ hE₂ hj2 => ?_
  have hre2 : ∀ a ∈ rest, a < st₂.s.size := fun a ha => (hE₁.trans hE₂).lt (hrest a ha)
  refine ok_bind _ (ok_apps hS₂ hj2.1 hre2) fun j3 st₃ hS₃ hE₃ hj3 => ?_
  have F3 := hE₁.trans (hE₂.trans hE₃)
  refine ok_pure _ hS₃ fun x hx' => ?_
  cases hx'
  refine ⟨hj3.1, fun Δ l Γ' W hΓ hw => ?_⟩
  rw [Γx_ext hS F3 hc] at W
  have hA : appsTm st₃ (.const rec ls) args = appsTm st (.const rec ls) args := Store.tmApps_le F3.store hargs
  rw [hA] at hw ⊢
  have hH := H Δ l Γ' W hΓ hw
  -- the left side's body is closed over its telescope: the embedding reaches the arguments only
  have hbcl : b.ClosedN (asI.map st.s.tm).length := by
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
    (rest := (rest.map st.s.tm).map (·.lift' l)) (as := (asI.map st.s.tm).map (·.lift' l))
    (by simpa using hlD) hLbw
  have e3 : st₃.s.tm j3 = ((asI.map st.s.tm ++ rest.map st.s.tm).foldl .app (storeSide ls df.rhs)) := by
    have hm1 : asI.map st₁.s.tm = asI.map st.s.tm := List.map_congr_left fun a ha => hE₁.store.tm a (hasI a ha)
    have hm2 : rest.map st₂.s.tm = rest.map st.s.tm :=
      List.map_congr_left fun a ha => (hE₁.trans hE₂).store.tm a (hrest a ha)
    rw [hj3.2, hj2.2, hj1.2, Store.tmApps_eq', Store.tmApps_eq', hm1, hm2, List.foldl_append]
    simp only [storeSide, hrtm]
  rw [e3, lift'_foldl_app, storeSide_rhs_lift' hM hdf, List.map_append]
  exact IsDefEqU.trans hM hΓ hH hic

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

theorem pair_defeq {c x y : Nat} {st : St} {Δ : List VExpr} {l : Lift} {Γ' : List VExpr}
    (W : Ctx.Lift' l (Γx st c Δ) Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hq : EqQ env U c x y true st) (hwy : x ≠ y → VExpr.WF env U Γ' ((st.s.tm y).lift' l))
    (hwx : VExpr.WF env U Γ' ((st.s.tm x).lift' l)) :
    env.IsDefEqU U Γ' ((st.s.tm x).lift' l) ((st.s.tm y).lift' l) := by
  by_cases hxy : x = y
  · subst hxy; exact VEnv.IsDefEqU.refl hwx
  · exact hq rfl Δ l Γ' W hΓ hwx (hwy hxy)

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

/-- The checking loop: every right side whose id differs from its left side and is not in `ex` is `check`ed. -/
theorem ok_checkLoop {cx : Cx} {n : Nat} (ih : ChecksOK env U cx n) {st₀ : St} {c : Nat} (hS : StOK env U st₀)
    (hx : CxOK env cx st₀) (hc : c < st₀.cx.size) (ex : List Nat) (qs : List (Nat × Nat))
    (hb : ∀ p ∈ qs, p.1 < st₀.s.size ∧ p.2 < st₀.s.size) :
    Ok env U (forIn qs PUnit.unit fun x __s => if (x.fst != x.snd && !ex.contains x.snd) = true then do
        let _ ← M.check cx n c x.snd
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : M PUnit) st₀
      (fun _ st' => st₀.Ext st' ∧ ∀ p ∈ qs, p.1 ≠ p.2 → p.2 ∉ ex → ∃ t, CheckQ env U c p.2 t st') := by
  let P : List (Nat × Nat) → PUnit → St → Prop := fun rem _ st' => st₀.Ext st' ∧
    (∀ p ∈ rem, p.1 < st'.s.size ∧ p.2 < st'.s.size) ∧
    (∀ p ∈ qs, p ∉ rem → p.1 ≠ p.2 → p.2 ∉ ex → ∃ t, CheckQ env U c p.2 t st')
  refine ok_weaken (P := fun _ st' => P [] PUnit.unit st') (ok_forIn P ?_ qs PUnit.unit st₀ hS
    ⟨St.Ext.refl _, hb, fun p hp hn => absurd hp hn⟩) fun _ st' _ _ hP =>
      ⟨hP.1, fun p hp hne hex => hP.2.2 p hp (by simp) hne hex⟩
  intro a as b st hS' ⟨hE, hbd, hch⟩
  obtain ⟨a1, a2⟩ := a
  dsimp only
  have hmem : (a1, a2) ∈ (a1, a2) :: as := List.mem_cons_self ..
  split
  · rename_i hne
    refine ok_bind _ (ih.check c a2 st hS' (hx.ext hE) (hE.clt hc) (hbd _ hmem).2) fun t st' hS'' hE' hq => ?_
    refine ok_pure _ hS'' ⟨(), rfl, hE.trans hE', fun p hp => ?_, fun p hp hpn hne' hex' => ?_⟩
    · exact ⟨hE'.lt (hbd p (List.mem_cons_of_mem _ hp)).1, hE'.lt (hbd p (List.mem_cons_of_mem _ hp)).2⟩
    · by_cases hpa : p = (a1, a2)
      · subst hpa; exact ⟨t, hq⟩
      · have hn' : p ∉ (a1, a2) :: as := by
          intro h; rcases List.mem_cons.1 h with h | h
          · exact hpa h
          · exact hpn h
        obtain ⟨t, ht⟩ := hch p hp hn' hne' hex'
        exact ⟨t, ht.ext hS' hE' (hE.clt hc) (hE.lt (hb p hp).2)⟩
  · rename_i hne
    refine ok_pure _ hS' ⟨(), rfl, hE, fun p hp => hbd p (List.mem_cons_of_mem _ hp),
      fun p hp hpn hne' hex' => ?_⟩
    by_cases hpa : p = (a1, a2)
    · subst hpa; exact absurd (by simpa [hex'] using hne) hne'
    · have hn' : p ∉ (a1, a2) :: as := by
        intro h; rcases List.mem_cons.1 h with h | h
        · exact hpa h
        · exact hpn h
      exact hch p hp hn' hne' hex'

theorem tmApps_lift {st st' : St} (h : st.Ext st') {f i : Nat} {as : List Nat} (hf : f < st.s.size) (hi : i < st.s.size)
    (has : ∀ a ∈ as, a < st.s.size) (e : st.s.tmApps (st.s.tm f) as = st.s.tm i) :
    st'.s.tmApps (st'.s.tm f) as = st'.s.tm i := by
  rw [Store.tmApps_eq'] at e ⊢
  rw [h.store.tm f hf, h.store.tm i hi, List.map_congr_left (fun a ha => h.store.tm a (has a ha))]
  exact e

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

/-! ### Route D: a structure recursor's major constructor parameters, by typing

`reduceRec` compares `e0' = r pre M`, `M = k ms`, with the ι rule's instance pair by pair. When `r`'s type binds the
major at `S` applied to its first `np` variables and `k`'s type ends in `S` applied to its first `np` variables, `M`
has the types `S pre[..np] …` and `S ms[..np] …`; uniqueness of typing and `InjAt env S` make the first `np` pairs
convertible, so `paramsSkip` drops them. The shapes are read from the store's `normLvE` types; levels are unread. -/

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

/-- A full application of a head typed by a Π telescope has the telescope's body at the arguments. -/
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

/-- In a well-typed `r qs (k ms)` whose recursor and constructor have the shapes above, `ms`'s
first `np` arguments are convertible to `qs`'s. -/
theorem params_defeq_of_typed (hM : MetaK env) {S : Name} (hI : InjAt env S) {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) {r kn : Name} {Lr Lk : List VLevel} {cr ck : VConstant}
    (hcr : env.constants r = some cr) (hck : env.constants kn = some ck) {np : Nat} {qs ms : List VExpr}
    (hR : RecMajShape S np qs.length cr.type) (hK : CtorResShape S np ms.length ck.type)
    (hw : VExpr.WF env U Γ ((qs ++ [ms.foldl VExpr.app (VExpr.const kn Lk)]).foldl VExpr.app (VExpr.const r Lr))) :
    List.Forall₂ (env.IsDefEqU U Γ) (ms.take np) (qs.take np) := by
  have hwa := VExpr.WF.apps_inv hM hΓ hw
  -- the recursor's side: the major has type `S qs[..np] …`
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
  -- the constructor's side: the major has type `S ms[..np] …`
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

theorem isVarsAbove_spec {s : Store} (hs : s.Inv) {k : Nat} : ∀ {xs : List Nat}, M.isVarsAbove s k xs = true →
    xs.map s.tm = (varsL (xs.length + k)).take xs.length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [M.isVarsAbove, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, tm_of_node hs h.1, isVarsAbove_spec hs h.2, List.length_cons,
      show xs.length + 1 + k = (xs.length + k) + 1 by omega, varsL, List.take_succ_cons]
    rfl

theorem headVarsB_spec {s : Store} (hs : s.Inv) {S : Name} {np d X : Nat} (hX : X < s.size)
    (h : M.headVarsB s S np d X = true) : HeadVars S np d (s.tm X) := by
  unfold M.headVarsB at h
  obtain ⟨-, -, hsp⟩ := spine_spec hs hX
  generalize s.spine X = p at h hsp
  obtain ⟨hd, xs⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhead, hnl⟩, hnd⟩, hv⟩ := h
  split at hhead
  · rename_i S' lv hn
    have hS : S' = S := by simpa using hhead
    subst hS
    have hv' := isVarsAbove_spec hs hv
    rw [List.length_take, Nat.min_eq_left hnl, Nat.add_sub_cancel' hnd] at hv'
    refine ⟨hnd, lv, (xs.drop np).map s.tm, ?_⟩
    rw [← hsp, Store.tmApps_eq', tm_of_node hs hn, ← hv', ← List.map_append, List.take_append_drop]
    rfl
  · simp at hhead

theorem recMajB_spec {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {r S : Name} {np d : Nat}
    (h : M.recMajB cx st.s r S np d = true) : ∃ cr, env.constants r = some cr ∧ RecMajShape S np d cr.type := by
  unfold M.recMajB at h
  split at h
  · rename_i u tR hc
    obtain ⟨htR, ci, hci, -, htm⟩ := hx.cty hc
    split at h
    · rename_i Bs b1 hp
      obtain ⟨hBl, -, hb1, hpt⟩ := peelPi_spec hS.store htR hp
      split at h
      · rename_i D B hn
        have hDB := (hS.store.node b1 _ hn).1
        have hHV := headVarsB_spec hS.store (Nat.lt_trans hDB.1 hb1) h
        refine ⟨ci, hci, RecMajShape.of_normLvE ?_⟩
        rw [← htm, hpt, tm_of_node hS.store hn]
        exact ⟨Bs.map st.s.tm, st.s.tm D, st.s.tm B, rfl, by simp [hBl], hHV⟩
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
      obtain ⟨hCl, -, hR, hpt⟩ := peelPi_spec hS.store htK hp
      refine ⟨ci, hci, CtorResShape.of_normLvE ?_⟩
      rw [← htm, hpt]
      exact ⟨Cs.map st.s.tm, st.s.tm R, rfl, by simp [hCl], headVarsB_spec hS.store hR h⟩
    · simp at h
  · simp at h

theorem paramsSkip_spec {cx : Cx} {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {f k : Nat}
    {pre ms bs : List Nat} {np : Nat} (hf : f < st.s.size) (hk : k < st.s.size)
    (h : M.paramsSkip cx st.s f k pre ms bs np = true) :
    ∃ r Lr kn Lk cr ck, st.s.tm f = .const r Lr ∧ st.s.tm k = .const kn Lk ∧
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
    exact ⟨r, lr, kn, lk, cr, ck, tm_of_node hS.store hfn, tm_of_node hS.store hkn, ⟨u, fns, hpj⟩, hcr, hck,
      hRs, hKs, hbs⟩
  · simp at h

theorem reduceRec_succ (hM : MetaK env) {cx : Cx} {n : Nat} (hI : ProjInj env cx) (ih : ChecksOK env U cx n) :
    ReduceRecOK env U cx (n + 1) := by
  intro c rec ls args st hS hx hc hargs
  rw [M.reduceRec.eq_2]
  have none_ok : ∀ st' : St, StOK env U st' → Ok env U (pure none : M (Option Nat)) st' (RecQ env U c rec ls args) :=
    fun st' h => ok_pure _ h fun _ h => nomatch h
  split <;> try exact none_ok _ hS
  rename_i sh hsh
  extract_lets m
  split <;> try exact none_ok _ hS
  rename_i major0 hmaj0
  rename_i _ isCtor rest jp3 jp2 jp1 _
  have hm : m < args.length := (List.getElem?_eq_some_iff.1 hmaj0).1
  have hmaj0lt : major0 < st.s.size := hargs _ (List.mem_of_getElem? hmaj0)
  let Tas := args.map st.s.tm
  have hTas : ∀ st' : St, st.Ext st' → args.map st'.s.tm = Tas := fun st' h =>
    List.map_congr_left fun a ha => h.store.tm a (hargs a ha)
  -- the three join points
  have hjp3 : ∀ major st₁, StOK env U st₁ → st.Ext st₁ → MajQ env U c (.const rec ls) Tas m major st₁ →
      Ok env U (jp3 () major) st₁ (RecQ env U c rec ls args) := by
    intro major st₁ hS₁ hE₁ hq
    have hc₁ := hE₁.clt hc
    have hmj := hq.1
    simp only [jp3]
    refine ok_bind _ (ok_spine hS₁ hmj) fun p st₂ hS₂ hE₂ hp => ?_
    obtain ⟨h, margs⟩ := p
    obtain ⟨hh, hmargs, hmtm⟩ := hp
    dsimp only at hh hmargs hmtm ⊢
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
    refine ok_bind _ (ok_apps hS₄ hic.1 hid4) fun e0 st₅ hS₅ hE₅ he0 => ?_
    have F5 := F4.trans hE₅
    have hx5 := hx.ext F5
    obtain ⟨hlL, hrL, -⟩ := hx5.ds hds
    obtain ⟨df, hdf, hdfu, hltm, hrtm, hDet⟩ := hx5.iota hds
    refine ok_bind _ (ok_instLC hS₅ hlL) fun fl st₆ hS₆ hE₆ hfl => ?_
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
    generalize hasI : List.take sh.nPre args ++ List.drop (margs.length - sh.rules[q]!.2.snd) margs = asI at hid6 hbo ⊢
    obtain ⟨hLb, Ds, b, hDsl, hflD, hnl, hbt⟩ := hbo Lb rfl
    have hlen' : uv = ls.length := by simpa using hlen
    have hflS : storeSide ls df.lhs = lamTel Ds b := by rw [← hflD, hfl.2, hltm]; rfl
    have hApp : ∀ stK : St, st.Ext stK → appsTm stK (.const rec ls) args = Tas.foldl .app (.const rec ls) :=
      fun stK h => by rw [appsTm, Store.tmApps_eq', hTas stK h]
    have hXq : ∀ stK : St, st₅.Ext stK → stK.s.tm e0 = (Tas.take m ++ [stK.s.tm major]).foldl .app
        (.const rec (ls.map SpecK.NatOps.lnorm)) := by
      intro stK hF
      rw [hF.store.tm e0 he0.1, he0.2, Store.tmApps_eq', hic.2]
      have hl : (List.take m args ++ [major]).map st₄.s.tm = Tas.take m ++ [stK.s.tm major] := by
        rw [List.map_append, List.map_take, hTas st₄ F4]
        simp only [List.map_cons, List.map_nil]
        rw [(hE₅.trans hF).store.tm major hmj4]
      rw [hl]; rfl
    have hrest : ∀ stK : St, st.Ext stK → rest.map stK.s.tm = Tas.drop (m + 1) := by
      intro stK h
      rw [← hTas stK h]; simp [rest, List.map_drop]
    split
    · rename_i hne
      have he07 : e0 < st₇.s.size := (hE₆.trans hE₇).lt he0.1
      have G7 : st₁.Ext st₇ := hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))
      refine ok_bind _ (ok_argPairs hS₇ he07 hLb) fun r st₈ hS₈ hE₈ hr => ?_
      rcases r with _ | ⟨f, g, ps⟩
      · exact none_ok _ hS₈
      obtain ⟨hf8, hg8, as₁, bs₁, hl₁, hps, has₁, hbs₁, htm₁, htm₁'⟩ := hr f g ps rfl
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
      obtain ⟨hk9, hk'9, as₂, bs₂, hl₂, hkps, has₂, hbs₂, htm₂, htm₂'⟩ := hr₂ k k' kps rfl
      subst hkps
      dsimp only
      refine ok_bind _ (ok_get hS₉) fun gs st₉g hS₉g hEg hgs => ?_
      have F8 : st₇.Ext st₈ := hE₈
      -- the constructor-parameter pairs `paramsSkip` drops are convertible by typing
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
      refine ok_bind _ (ok_checkLoop ih hS₉g (hx.ext F9) (F9.clt hc) asI _ hqsb) fun _ st₁₀ hS₁₀ hE₁₀ hL => ?_
      have F10 : st.Ext st₁₀ := F9.trans hE₁₀
      refine ok_bind _ (ih.defeqArgs c _ st₁₀ hS₁₀ (hx.ext F10) (F10.clt hc)
        (fun p hp => ⟨hE₁₀.lt (hqsb p hp).1, hE₁₀.lt (hqsb p hp).2⟩)) fun bq st₁₁ hS₁₁ hE₁₁ hA => ?_
      have F11 : st.Ext st₁₁ := F10.trans hE₁₁
      split
      · rename_i hbq
        have K11 : st₆.Ext st₁₁ := hE₇.trans (hE₈.trans (hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁))))
        have K5 : st₅.Ext st₁₁ := hE₆.trans K11
        have K7 : st₇.Ext st₁₁ := hE₈.trans (hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁)))
        have K8 : st₈.Ext st₁₁ := hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁))
        have K9 : st₉.Ext st₁₁ := hEg.trans (hE₁₀.trans hE₁₁)
        have hrr11 : rhs < st₁₁.s.size := K5.lt hrL
        have hLbT : st₁₁.s.tm Lb = instSeq b (asI.map st₁₁.s.tm) 0 := by
          rw [K7.store.tm Lb hLb, hbt]
          congr 1
          exact List.map_congr_left fun a ha => (K11.store.tm a (hid6 a ha)).symm
        refine ok_iotaTail hM hS₁₁ (F11.clt hc) (fun a ha => F11.lt (hargs a ha))
          (fun a ha => K11.lt (hid6 a ha)) (fun a ha => F11.lt (hargs a (List.mem_of_mem_drop ha))) hrr11
          (by rw [K5.store.tm rhs hrL]; exact hrtm) hdf hdfu hDet hlen' hflS hnl (by simpa using hDsl) ?_
        intro Δ l Γ' W hΓ hw
        rw [hApp st₁₁ F11] at hw ⊢
        have hq11 := hq.ext hS₁ (G7.trans (hE₈.trans (hE₉.trans (hEg.trans (hE₁₀.trans hE₁₁))))) hc₁
        have hmaj := hq11.2 Δ l Γ' W hΓ hw
        rw [lift'_foldl_const] at hw ⊢
        rw [lift'_foldl_const, lift'_foldl_const, List.map_append, List.map_cons, List.map_take, List.map_drop] at hmaj
        have hRR := const_lnorm_defeq hM hΓ hw
        have hXe : ((Tas.map (·.lift' l)).take m ++ [(st₁₁.s.tm major).lift' l]).foldl .app
            (.const rec (ls.map SpecK.NatOps.lnorm)) = (st₁₁.s.tm e0).lift' l := by
          rw [hXq st₁₁ (hE₆.trans K11), lift'_foldl_const, List.map_append, List.map_take]; rfl
        have h1 := H_from_maj hM hΓ hmaj hRR hXe
        have hwX0 := (VExpr.WF.apps_inv hM hΓ (IsDefEqU.wf_right h1)).1
        have hwMt : VExpr.WF env U Γ' ((st₁₁.s.tm major).lift' l) :=
          (VExpr.WF.apps_inv hM hΓ (IsDefEqU.wf_right hmaj)).2 _ (by simp)
        have hwTas : ∀ a ∈ args, VExpr.WF env U Γ' ((st₁₁.s.tm a).lift' l) := fun a ha => by
          rw [F11.store.tm a (hargs a ha)]
          exact (VExpr.WF.apps_inv hM hΓ hw).2 _ (List.mem_map_of_mem (List.mem_map_of_mem ha))
        have hlsAll : ∀ l ∈ ls, l.WF U := by
          have := levelsWF_of_wf hΓ hw
          exact LevelsWF.apps_head _ _ this
        obtain ⟨T, hxT⟩ := storeSide_defeq hM.ordered hdf hlsAll (by omega : ls.length = df.uvars)
        rw [hflS] at hxT
        have hLevb : LevelsWF U b :=
          LevelsWF.lamTel_body Ds b (LevelsWF.of_levelWF (hxT.levelWF (W := trivial)).1)
        have hmaj12 : st₁₁.s.tmApps (st₁₁.s.tm h) margs = st₁₁.s.tm major :=
          tmApps_lift (hE₃.trans (hE₄.trans (hE₅.trans K5))) hh (hE₂.lt hmj) hmargs hmtm
        have hmargsW : ∀ a ∈ margs, VExpr.WF env U Γ' ((st₁₁.s.tm a).lift' l) := by
          have hm := congrArg (·.lift' l) hmaj12
          simp only [Store.tmApps_eq', lift'_foldl_app, List.map_map] at hm
          have := (VExpr.WF.apps_inv hM hΓ (f := (st₁₁.s.tm h).lift' l) (as := margs.map ((·.lift' l) ∘ st₁₁.s.tm))
            (by rw [hm]; exact hwMt)).2
          intro a ha; exact this _ (List.mem_map_of_mem ha)
        have hLevAs : ∀ x ∈ asI.map st₁₁.s.tm, LevelsWF U x := by
          intro x hx0
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx0
          rw [← hasI] at ha
          rcases List.mem_append.1 ha with ha | ha
          · exact levelsWF_of_lift' (levelsWF_of_wf hΓ (hwTas a (List.mem_of_mem_take ha)))
          · exact levelsWF_of_lift' (levelsWF_of_wf hΓ (hmargsW a (List.mem_of_mem_drop ha)))
        have hLevLb : LevelsWF U (st₁₁.s.tm Lb) := by
          rw [hLbT]; exact LevelsWF.instSeq _ hLevb hLevAs
        have hXs : st₁₁.s.tm e0 = (pre.map st₁₁.s.tm ++ [st₁₁.s.tm aL]).foldl .app (st₁₁.s.tm f) := by
          have := tmApps_lift K8 hf8 (hE₈.lt he07) has₁ htm₁
          rw [Store.tmApps_eq', hpre1, List.map_append] at this
          simpa using this.symm
        have hLbs : st₁₁.s.tm Lb = (pre'.map st₁₁.s.tm ++ [st₁₁.s.tm mL]).foldl .app (st₁₁.s.tm f) := by
          have := tmApps_lift K8 hg8 (hE₈.lt hLb) hbs₁ htm₁'
          rw [Store.tmApps_eq', hpre2, List.map_append] at this
          simpa using this.symm
        have ha2 : st₁₁.s.tm aL = (as₂.map st₁₁.s.tm).foldl .app (st₁₁.s.tm k) := by
          have := tmApps_lift K9 hk9 (hE₉.lt haL) has₂ htm₂
          rw [Store.tmApps_eq'] at this
          exact this.symm
        have hmL2 : st₁₁.s.tm mL = (bs₂.map st₁₁.s.tm).foldl .app (st₁₁.s.tm k') := by
          have := tmApps_lift K9 hk'9 (hE₉.lt hmL) hbs₂ htm₂'
          rw [Store.tmApps_eq'] at this
          exact this.symm
        have hLevs' := LevelsWF.apps_args _ _ (hLbs ▸ hLevLb)
        have hLevmL : LevelsWF U (st₁₁.s.tm mL) := hLevs' _ (by simp)
        have hLevmL' := hmL2 ▸ hLevmL
        have hLevk' : LevelsWF U (st₁₁.s.tm k') := LevelsWF.apps_head _ _ hLevmL'
        have hLevbs : ∀ a ∈ bs₂, LevelsWF U (st₁₁.s.tm a) := fun a ha =>
          LevelsWF.apps_args _ _ hLevmL' _ (List.mem_map_of_mem ha)
        have hLevpre' : ∀ a ∈ pre', LevelsWF U (st₁₁.s.tm a) := fun a ha =>
          hLevs' _ (List.mem_append_left _ (List.mem_map_of_mem ha))
        -- the same spines carried into `Γ'`
        have hXsL : (st₁₁.s.tm e0).lift' l = (pre.map ((·.lift' l) ∘ st₁₁.s.tm) ++ [(st₁₁.s.tm aL).lift' l]).foldl .app ((st₁₁.s.tm f).lift' l) := by
          rw [hXs, lift'_foldl_app, List.map_append, List.map_map]; rfl
        have hLbsL : (st₁₁.s.tm Lb).lift' l = (pre'.map ((·.lift' l) ∘ st₁₁.s.tm) ++ [(st₁₁.s.tm mL).lift' l]).foldl .app ((st₁₁.s.tm f).lift' l) := by
          rw [hLbs, lift'_foldl_app, List.map_append, List.map_map]; rfl
        have ha2L : (st₁₁.s.tm aL).lift' l = (as₂.map ((·.lift' l) ∘ st₁₁.s.tm)).foldl .app ((st₁₁.s.tm k).lift' l) := by
          rw [ha2, lift'_foldl_app, List.map_map]
        have hmL2L : (st₁₁.s.tm mL).lift' l = (bs₂.map ((·.lift' l) ∘ st₁₁.s.tm)).foldl .app ((st₁₁.s.tm k').lift' l) := by
          rw [hmL2, lift'_foldl_app, List.map_map]
        have hwXs := hXsL ▸ hwX0
        obtain ⟨_, hargsX⟩ := VExpr.WF.apps_inv hM hΓ hwXs
        have hwaL : VExpr.WF env U Γ' ((st₁₁.s.tm aL).lift' l) := hargsX _ (by simp)
        obtain ⟨hwk, hwas₂⟩ := VExpr.WF.apps_inv hM hΓ (ha2L ▸ hwaL)
        -- a right side outside `asI` was checked; one inside is an argument of `e0` or a field of the major, typed already
        have hch11 : ∀ p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq, p.1 ≠ p.2 →
            LevelsWF U (st₁₁.s.tm p.2) → VExpr.WF env U Γ' ((st₁₁.s.tm p.2).lift' l) := fun p hp hne hlev => by
          by_cases hin : p.2 ∈ asI
          · rw [← hasI] at hin
            rcases List.mem_append.1 hin with ha | ha
            · exact hwTas _ (List.mem_of_mem_take ha)
            · exact hmargsW _ (List.mem_of_mem_drop ha)
          · obtain ⟨t, ht⟩ := hL.2 p hp hne hin
            exact ⟨_, (ht.ext hS₁₀ hE₁₁ (F10.clt hc) (hE₁₀.lt (hqsb p hp).2)).2 Δ l Γ' W hΓ hlev⟩
        have hqm1 : ∀ p ∈ pre.zip pre', p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq := fun p hp =>
          List.mem_append_left _ (by rw [hdl]; exact hp)
        have hqm2 : (k, k') ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq :=
          List.mem_append_right _ (List.mem_cons_self ..)
        have hqm3 : ∀ p ∈ kq, p ∈ (as₁.zip bs₁).dropLast ++ (k, k') :: kq := fun p hp =>
          List.mem_append_right _ (List.mem_cons_of_mem _ hp)
        have hpre : ∀ p ∈ (pre.map ((·.lift' l) ∘ st₁₁.s.tm)).zip (pre'.map ((·.lift' l) ∘ st₁₁.s.tm)), env.IsDefEqU U Γ' p.1 p.2 := by
          intro p hp
          rw [List.zip_map, List.mem_map] at hp
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
          have hx := List.of_mem_zip hxy
          exact pair_defeq W hΓ (hA hbq _ (hqm1 _ hxy)) (fun hne => hch11 _ (hqm1 _ hxy) hne (hLevpre' y hx.2))
            (hargsX _ (List.mem_append_left _ (List.mem_map_of_mem hx.1)))
        have hk : env.IsDefEqU U Γ' ((st₁₁.s.tm k).lift' l) ((st₁₁.s.tm k').lift' l) :=
          pair_defeq W hΓ (hA hbq _ hqm2) (fun hne => hch11 _ hqm2 hne hLevk') hwk
        have hkps : ∀ p ∈ (as₂.map ((·.lift' l) ∘ st₁₁.s.tm)).zip (bs₂.map ((·.lift' l) ∘ st₁₁.s.tm)), env.IsDefEqU U Γ' p.1 p.2 := by
          intro p hp
          rw [List.zip_map, List.mem_map] at hp
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
          have hxm := List.of_mem_zip hxy
          by_cases hin : (x, y) ∈ kq
          · exact pair_defeq W hΓ (hA hbq _ (hqm3 _ hin)) (fun hne => hch11 _ (hqm3 _ hin) hne (hLevbs y hxm.2))
              (hwas₂ _ (List.mem_map_of_mem hxm.1))
          -- a dropped pair: `paramsSkip` held, and the pair is a constructor parameter against the recursor's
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
            have G9 : st₈.Ext st₉g := hE₉.trans hEg
            obtain ⟨r, Lr, kn, Lk, cr, ck, hfr, hkr, ⟨u, fns, hpj⟩, hcr, hck, hRs, hKs, hbs⟩ :=
              paramsSkip_spec hS₉g (hx.ext F9) (G9.lt hf8) (hEg.lt hk9) hsk
            have K9g : st₉g.Ext st₁₁ := hE₁₀.trans hE₁₁
            have hf11 : st₁₁.s.tm f = .const r Lr := by rw [K9g.store.tm f (G9.lt hf8)]; exact hfr
            have hk11 : st₁₁.s.tm k = .const kn Lk := by rw [K9g.store.tm k (hEg.lt hk9)]; exact hkr
            have hw0 := hwXs
            rw [ha2L, hf11, hk11] at hw0
            simp only [VExpr.lift'] at hw0
            have core := params_defeq_of_typed hM (hI hpj) hΓ hcr hck
              (qs := pre.map ((·.lift' l) ∘ st₁₁.s.tm)) (ms := as₂.map ((·.lift' l) ∘ st₁₁.s.tm)) (by simpa using hRs) (by simpa using hKs) hw0
            refine forall₂_zip core ((st₁₁.s.tm x).lift' l, (st₁₁.s.tm y).lift' l) ?_
            rw [← List.map_take, ← List.map_take, List.zip_map, ← hbs, ← take_zip']
            exact List.mem_map_of_mem htk
        have key := B_core hM hΓ (R := .const rec ls) (R' := .const rec (ls.map SpecK.NatOps.lnorm)) (fT := (st₁₁.s.tm f).lift' l)
          (kT := (st₁₁.s.tm k).lift' l) (k'T := (st₁₁.s.tm k').lift' l) (Tas := Tas.map (·.lift' l)) (m := m) hmaj hRR hXe hXsL hLbsL
          (by simp [hlp]) (by simp [hl₂]) ha2L hmL2L hpre hk hkps
        rw [← hLbT, hrest st₁₁ F11, lift'_foldl_app, List.map_drop]
        exact key
      · exact none_ok _ hS₁₁
    · rename_i hne
      have heq : e0 = Lb := by simpa using hne
      subst heq
      have hrr7 : rhs < st₇.s.size := (hE₆.trans hE₇).lt hrL
      refine ok_iotaTail hM hS₇ (F7.clt hc) (fun a ha => F7.lt (hargs a ha))
        (fun a ha => ?_) (fun a ha => F7.lt (hargs a (List.mem_of_mem_drop ha))) hrr7
        (by rw [(hE₆.trans hE₇).store.tm rhs hrL]; exact hrtm) hdf hdfu hDet hlen' hflS hnl
        (by simpa using hDsl) ?_
      · exact (hE₇.lt (hid6 a ha))
      · intro Δ l Γ' W hΓ hw
        have hq7 := hq.ext hS₁ (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans (hE₆.trans hE₇))))) hc₁
        rw [hApp st₇ F7] at hw ⊢
        have hmaj := hq7.2 Δ l Γ' W hΓ hw
        rw [lift'_foldl_const] at hw ⊢
        rw [lift'_foldl_const, lift'_foldl_const, List.map_append, List.map_cons, List.map_take, List.map_drop] at hmaj
        have hh := H_from_maj hM hΓ hmaj (const_lnorm_defeq hM hΓ hw) (X := (st₇.s.tm e0).lift' l)
          (by rw [hXq st₇ (hE₆.trans hE₇), lift'_foldl_const, List.map_append, List.map_take]; rfl)
        have has7 : asI.map st₇.s.tm = asI.map st₆.s.tm :=
          List.map_congr_left fun a ha => hE₇.store.tm a (hid6 a ha)
        rw [hrest st₇ F7, has7, ← hbt, lift'_foldl_app, List.map_drop]
        exact hh
  have hjp2 : ∀ major st', StOK env U st' → st.Ext st' → MajQ env U c (.const rec ls) Tas m major st' →
      Ok env U (jp2 () major) st' (RecQ env U c rec ls args) := by
    intro major st₁ hS₁ hE₁ hq
    have hc₁ := hE₁.clt hc
    have hmj := hq.1
    simp only [jp2]
    refine ok_bind _ (ok_isCtorAux (rules := sh.rules) hS₁ hmj) fun b st₂ hS₂ hE₂ _ => ?_
    have F2 := hE₁.trans hE₂
    have hmj2 := hE₂.lt hmj
    split
    · refine ok_bind _ (ih.toCtorWhenStructure c sh ls args major st₂ hS₂ (hx.ext F2) (F2.clt hc) hmj2)
        fun o st₃ hS₃ hE₃ ho => ?_
      have F3 := F2.trans hE₃
      rcases o with _ | x
      · exact hjp3 major st₃ hS₃ F3 (hq.ext hS₁ (hE₂.trans hE₃) hc₁)
      · exact hjp3 x st₃ hS₃ F3 ((hq.ext hS₁ (hE₂.trans hE₃) hc₁).step hM (ho x rfl))
    · exact hjp3 major st₂ hS₂ F2 (hq.ext hS₁ hE₂ hc₁)
  have hjp1 : ∀ major1 st', StOK env U st' → st.Ext st' → MajQ env U c (.const rec ls) Tas m major1 st' →
      Ok env U (jp1 major1) st' (RecQ env U c rec ls args) := by
    intro major1 st₁ hS₁ hE₁ hq
    have hc₁ := hE₁.clt hc
    simp only [jp1]
    refine ok_bind _ (ih.whnf c major1 st₁ hS₁ (hx.ext hE₁) hc₁ hq.1) fun major st₂ hS₂ hE₂ hr => ?_
    have F2 := hE₁.trans hE₂
    have hq2 := (hq.ext hS₁ hE₂ hc₁).step hM hr
    refine ok_bind _ (ok_litOfG (cx := cx) hS₂ (hx.ext F2)) fun o st₃ hS₃ hE₃ ho => ?_
    have F3 := F2.trans hE₃
    have hq3 := hq2.ext hS₂ hE₃ (F2.clt hc)
    rcases o with _ | v
    · exact hjp2 _ st₃ hS₃ F3 hq3
    dsimp only
    split
    · rename_i hv
      refine ok_bind _ (ok_ofV hS₃ (Soulgem.Spec.natB (v - 1))) fun j st₄ hS₄ hE₄ hj => ?_
      refine ok_bind _ (ok_get hS₄) fun a st₅ hS₅ hE₅ ha => ?_
      subst ha
      have F5 := F3.trans (hE₄.trans hE₅)
      have hsucc := (hx.ext F5).succ
      refine ok_bind _ (ok_apps hS₅ hsucc.1 (by simpa using hE₅.lt hj.1)) fun r st₆ hS₆ hE₆ hr6 => ?_
      have F6 := F5.trans hE₆
      obtain ⟨hlF, hmaj3⟩ := ho v rfl
      have hvv : v = (v - 1) + 1 := by
        have : 256 ≤ v := hv
        omega
      refine hjp2 r st₆ hS₆ F6 ((hq3.ext hS₃ (hE₄.trans (hE₅.trans hE₆)) (F3.clt hc)).step hM ?_)
      refine ⟨hr6.1, fun Δ l Γ' W hΓ _ => ?_⟩
      rw [(hE₄.trans (hE₅.trans hE₆)).store.tm _ hmaj3.1, hmaj3.2, hr6.2, Store.tmApps_eq', hsucc.2]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [hE₅.store.tm j hj.1, hj.2, normLvE_natB]
      simp only [VExpr.lift']
      rw [lift'_closed (Soulgem.SpecK.natB_closed _), lift'_closed (Soulgem.SpecK.natB_closed _)]
      have := natB_succ_defeq hM ((hx.ext F6).litF hlF) hΓ (v - 1)
      rwa [← hvv] at this
    · exact hjp2 _ st₃ hS₃ F3 hq3
  have hq0 : MajQ env U c (.const rec ls) Tas m major0 st := by
    refine MajQ.init hM hmaj0lt (by simpa [Tas] using hm) ?_
    obtain ⟨_, hh⟩ := List.getElem?_eq_some_iff.1 hmaj0
    simp only [Tas, List.getElem_map, hh]
  simp only [isCtor]
  refine ok_bind _ (ok_isCtorAux (rules := sh.rules) hS hmaj0lt) fun b st₁ hS₁ hE₁ _ => ?_
  have hc₁ := hE₁.clt hc
  have hq1 := hq0.ext hS hE₁ hc
  split
  · refine ok_bind _ (ih.toCtorWhenK c sh major0 st₁ hS₁ (hx.ext hE₁) hc₁ (hE₁.lt hmaj0lt))
      fun major1 st₂ hS₂ hE₂ hr => ?_
    exact hjp1 major1 st₂ hS₂ (hE₁.trans hE₂) ((hq1.ext hS₁ hE₂ hc₁).step hM hr)
  · refine ok_bind _ (ok_pure (Q := fun r _ => r = major0) major0 hS₁ rfl) fun major1 st₂ hS₂ hE₂ hr => ?_
    subst hr
    exact hjp1 major1 st₂ hS₂ (hE₁.trans hE₂) (hq1.ext hS₁ hE₂ hc₁)

end

/-- A projection's image typed from its closed template: the template's inferred type, walked over the
parameters and the major with each argument checked against its domain, types the β-redex `fl ps x`, and the image is
its β-reduct (`betaExact`), so it has the same type. Only `CxOK.projs`' typing of the template is read. -/
theorem checkProj_succ {env : VEnv} {U : Nat} {cx : Cx} {n : Nat} (hM : MetaK env) (ih : ChecksOK env U cx n) :
    CheckProjOK env U cx (n + 1) := by
  intro c e st hS hx hc he
  rw [M.checkProj.eq_2]
  have hnone : ∀ {st' : St}, StOK env U st' →
      Ok env U (pure none : M (Option Nat)) st' (fun o st'' => ∀ T, o = some T → CheckQ env U c e T st'') :=
    fun hS' => ok_pure _ hS' fun T h => nomatch h
  refine ok_bind _ (ok_node hS) fun nd st₁ hS₁ hE₁ hnd => ?_
  split
  rotate_left
  · exact hnone hS₁
  rename_i f _
  refine ok_bind _ (ok_ctxFor hS₁) fun cf st₂ hS₂ hE₂ _ => ?_
  refine ok_bind _ (ok_get hS₂) fun g st₃ hS₃ hE₃ hg => ?_
  subst hg
  split
  · exact hnone hS₃
  have E3 := hE₁.trans (hE₂.trans hE₃)
  refine ok_bind _ (ok_spine hS₃ (E3.lt he)) fun sp st₄ hS₄ hE₄ hsp => ?_
  obtain ⟨h, as⟩ := sp
  obtain ⟨hh, has, htm⟩ := hsp
  dsimp only at hh has htm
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
  have hxas : x ∈ as := List.mem_of_getElem? hxa
  refine ok_bind _ (ok_instLC hS₆ hfsz) fun fl st₇ hS₇ hE₇ hfl => ?_
  have F47 : st₄.Ext st₇ := hE₅.trans (hE₆.trans hE₇)
  -- the arguments the template is applied to: the parameters and the major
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
  obtain ⟨ht1lt, Ds, b, hDsl, hflD, -, hbt⟩ := hbe t1 rfl
  have ht1e : t1 = e := beq_iff_eq.1 ht1
  subst ht1e
  have E8 : st.Ext st₈ := E6.trans (hE₇.trans hE₈)
  refine ok_bind _ (ih.infer 0 fl st₈ hS₈ (hx.ext E8) hS₈.cx0 (hE₈.lt hfl.1)) fun ty0 st₉ hS₉ hE₉ hty0 => ?_
  have E9 : st.Ext st₉ := E8.trans hE₉
  have F79 : st₇.Ext st₉ := hE₈.trans hE₉
  -- the image's levels are well formed, so the template's instance is well typed in every context
  have hnode : st₅.s.tm h = .const rec ls := by
    have := (hS₅.store.node h _ hnd').2; simpa [Node.denote] using this
  have he4 : t1 < st₄.s.size := (E3.trans hE₄).lt he
  have hetm : ∀ stA : St, st₄.Ext stA → stA.s.tm t1 = (as.map stA.s.tm).foldl .app (.const rec ls) := by
    intro stA hA
    rw [hA.store.tm t1 he4, ← htm, Store.tmApps_eq', ← hE₅.store.tm h hh, hnode,
      List.map_congr_left fun a ha => hA.store.tm a (has a ha)]
  have hlsOf : ∀ stA : St, st₄.Ext stA → LevelsWF U (stA.s.tm t1) → ∀ l ∈ ls, l.WF U := by
    intro stA hA hl
    rw [hetm stA hA] at hl
    exact LevelsWF.apps_head _ _ hl
  have hargLv : ∀ stA : St, st₄.Ext stA → LevelsWF U (stA.s.tm t1) → ∀ a ∈ args, LevelsWF U (stA.s.tm a) := by
    intro stA hA hl a ha
    rw [hetm stA hA] at hl
    exact LevelsWF.apps_args _ _ hl _ (List.mem_map_of_mem (hargsAs a ha))
  have hn : (ls.drop (ls.length - uv)).length = uv := by
    have : ¬ uv > ls.length := fun h' => hcond (by simp [h'])
    simp; omega
  have hflS : st₇.s.tm fl = storeSide (ls.drop (ls.length - uv)) fe := by
    rw [hfl.2, hfe]; rfl
  have hwfl : ∀ Γ, OnCtx Γ (env.IsType U) → (∀ l ∈ ls, l.WF U) → VExpr.WF env U Γ (st₇.s.tm fl) := by
    intro Γ hΓ hlsAll
    have hls' : ∀ l ∈ ls.drop (ls.length - uv), l.WF U := fun l hl => hlsAll l (List.mem_of_mem_drop hl)
    rw [hflS, storeSide_eq_stI]
    have hT' : env.HasType uv [] (normLvE fe) T0 := hfe ▸ hT0
    obtain ⟨T', h'⟩ := stI_hasType hM.ordered hls' hn hT'
    exact ⟨T', h'.weak0 hM.ordered⟩
  have hflcl : (∀ l ∈ ls, l.WF U) → (st₇.s.tm fl).ClosedN := fun hlsAll =>
    VExpr.WF.closedN hM.ordered (hwfl [] trivial hlsAll) trivial
  have hc9 : c < st₉.cx.size := E9.clt hc
  -- the loop's invariant: the template applied to the first `k` arguments has type `r`
  let P : List Nat → Option Nat → St → Prop := fun rem r stA => ∃ k, rem = args.drop k ∧ st₉.Ext stA ∧
    ∀ T, r = some T → T < stA.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx stA c Δ) Γ' → OnCtx Γ' (env.IsType U) →
      LevelsWF U (stA.s.tm t1) →
      env.HasType U Γ' ((stA.s.tmApps (stA.s.tm fl) (args.take k)).lift' l) ((stA.s.tm T).lift' l)
  have hinit : P args (some ty0) st₉ := ⟨0, rfl, .refl _, fun T hT => by
    cases hT
    refine ⟨hty0.1, fun Δ l Γ' W hΓ hl => ?_⟩
    have hfl9 : st₉.s.tm fl = st₇.s.tm fl := by rw [hE₉.store.tm fl (hE₈.lt hfl.1), hE₈.store.tm fl hfl.1]
    have hlsAll := hlsOf st₉ (F47.trans F79) hl
    have := hty0.2 (Γx st₉ c Δ) l Γ' (by rw [Γx_zero]; exact W) hΓ (by
      rw [hfl9, lift'_closed (hflcl hlsAll)]
      exact hwfl _ hΓ hlsAll)
    simpa [Store.tmApps_eq'] using this⟩
  refine ok_bind _ (ok_forIn P ?step args (some ty0) st₉ hS₉ hinit) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
  · intro a rem r stA hSA hPA
    obtain ⟨k, hk, hEA, hPr⟩ := hPA
    obtain ⟨hrem, htake⟩ := drop_cons_take hk.symm
    have ha : a ∈ args := List.mem_of_mem_drop (by rw [← hk]; simp)
    have GA : st₄.Ext stA := (F47.trans F79).trans hEA
    have haA : a < stA.s.size := (F79.trans hEA).lt (hargs a ha)
    have hcA : c < stA.cx.size := hEA.clt hc9
    have hsome : ∀ r' stB, StOK env U stB → stA.Ext stB → (∀ T, r' = some T → T < stB.s.size ∧
        ∀ Δ l Γ', Ctx.Lift' l (Γx stB c Δ) Γ' → OnCtx Γ' (env.IsType U) → LevelsWF U (stB.s.tm t1) →
          env.HasType U Γ' ((stB.s.tmApps (stB.s.tm fl) (args.take (k + 1))).lift' l) ((stB.s.tm T).lift' l)) →
        Ok env U (pure (ForInStep.yield r') : M (ForInStep (Option Nat))) stB
          (fun res st' => ∃ b', res = .yield b' ∧ P rem b' st') :=
      fun r' stB hSB hEB hB => ok_pure _ hSB ⟨r', rfl, k + 1, hrem, hEA.trans hEB, hB⟩
    rcases r with _ | ty
    · simp only [pure_bind]
      exact hsome none stA hSA (.refl _) fun T h => nomatch h
    obtain ⟨hty, hP⟩ := hPr ty rfl
    dsimp only
    refine ok_bind _ (ih.whnf c ty stA hSA (hx.ext (E9.trans hEA)) hcA hty) fun ty' stB hSB hEB hred' => ?_
    refine ok_bind _ (ok_node hSB) fun z stC hSC hEC hz => ?_
    have FC : stA.Ext stC := hEB.trans hEC
    split
    rotate_left
    · simp only [pure_bind]
      exact hsome none stC hSC FC fun T h => nomatch h
    rename_i A B
    obtain ⟨-, hA, hB, hpi⟩ := tm_bin (mk := .pi) (mkV := .forallE) hSC (.refl _) (fun _ => rfl) id hz
    refine ok_bind _ (ih.check c a stC hSC (hx.ext (E9.trans (hEA.trans FC))) (FC.clt hcA) (FC.lt haA))
      fun aT stD hSD hED haT => ?_
    refine ok_bind _ (ih.defeq c A aT stD hSD (hx.ext (E9.trans (hEA.trans (FC.trans hED))))
      ((FC.trans hED).clt hcA) (hED.lt hA) haT.1) fun bq stE hSE hEE hbq => ?_
    split
    rotate_left
    · simp only [pure_bind]
      exact hsome none stE hSE (FC.trans (hED.trans hEE)) fun T h => nomatch h
    rename_i hbt
    have FE : stC.Ext stE := hED.trans hEE
    refine ok_bind _ (ok_inst hSE (FE.lt hB) ((FC.trans FE).lt haA)) fun jj stF hSF hEF hjj => ?_
    have FF : stA.Ext stF := FC.trans (FE.trans hEF)
    simp only [pure_bind]
    refine hsome (some jj) stF hSF FF fun T hT => ?_
    cases hT
    refine ⟨hjj.1, fun Δ l Γ' W hΓ hl => ?_⟩
    have hΓA : Γx stF c Δ = Γx stA c Δ := Γx_ext hSA FF hcA Δ
    rw [hΓA] at W
    have hlA : LevelsWF U (stA.s.tm t1) := by rwa [← FF.store.tm t1 ((GA).lt he4)]
    have hpre := hP Δ l Γ' W hΓ hlA
    have hΓC : ∀ stX : St, stA.Ext stX → Γx stX c Δ = Γx stA c Δ := fun stX h => Γx_ext hSA h hcA Δ
    -- the type reduces to `Π A B`
    have hfpi : env.HasType U Γ' ((stA.s.tmApps (stA.s.tm fl) (args.take k)).lift' l)
        (.forallE ((stC.s.tm A).lift' l) ((stC.s.tm B).lift' l.cons)) := by
      refine hasType_of_red hM hΓ hpre fun hwT => ?_
      have := hred'.2 Δ l Γ' (by rw [hΓC stB hEB]; exact W) hΓ (by rw [hEB.store.tm ty hty]; exact hwT)
      rwa [hEB.store.tm ty hty, ← hEC.store.tm ty' hred'.1, hpi] at this
    have haTy := haT.2 Δ l Γ' (by rw [hΓC stD (FC.trans hED)]; exact W) hΓ (by
      rw [(FC.trans hED).store.tm a haA]; exact hargLv stA GA hlA a ha)
    rw [(FC.trans hED).store.tm a haA] at haTy
    obtain ⟨_, hw⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hfpi
    obtain ⟨hAt, -⟩ := VEnv.HasType.forallE_inv hM.ordered hw
    have haTt := VEnv.IsDefEq.isType hM.ordered hΓ haTy
    have heq := hbq hbt Δ l Γ' (by rw [hΓC stE (FC.trans FE)]; exact W) hΓ
      (by rw [FE.store.tm A hA]; exact let ⟨_, h⟩ := hAt; ⟨_, h⟩)
      (by rw [hEE.store.tm aT haT.1]; exact let ⟨_, h⟩ := haTt; ⟨_, h⟩)
    rw [FE.store.tm A hA, hEE.store.tm aT haT.1] at heq
    obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hΓ hAt heq
    have happ := VEnv.IsDefEq.appDF hfpi (.defeqDF hd.symm haTy)
    have hflA : stF.s.tm fl = stA.s.tm fl := FF.store.tm fl ((F79.trans hEA).lt hfl.1)
    have hargsTA : ∀ y ∈ args.take k, y < stA.s.size := fun y hy =>
      (F79.trans hEA).lt (hargs y (List.mem_of_mem_take hy))
    have hgoal : stF.s.tmApps (stF.s.tm fl) (args.take (k + 1)) =
        .app (stA.s.tmApps (stA.s.tm fl) (args.take k)) (stA.s.tm a) := by
      rw [htake, Store.tmApps_eq', Store.tmApps_eq', hflA, List.map_append, List.foldl_append,
        List.map_congr_left fun y hy => FF.store.tm y (hargsTA y hy)]
      simp [FF.store.tm a haA]
    rw [hgoal, hjj.2, FE.store.tm B hB, (FC.trans FE).store.tm a haA, VExpr.lift'_inst_hi]
    exact happ
  -- after the loop: the redex `fl args` has type `T`, and the image is its β-reduct
  refine ok_pure _ hS₁₀ fun T hT => ?_
  obtain ⟨k, hk, hE10, hPT⟩ := hr
  obtain ⟨hTlt, hPT⟩ := hPT T hT
  have hkl : args.length ≤ k := by
    have := congrArg List.length hk
    simp only [List.length_nil, List.length_drop] at this; omega
  rw [List.take_of_length_le hkl] at hPT
  have G4 : st₄.Ext st₁₀ := (F47.trans F79).trans hE10
  have hc10 : c < st₁₀.cx.size := hE10.clt hc9
  refine ⟨hTlt, fun Δ l Γ' W hΓ hl => ?_⟩
  have hred := hPT Δ l Γ' W hΓ hl
  have hfl10 : st₁₀.s.tm fl = lamTel Ds b := by rw [(F79.trans hE10).store.tm fl hfl.1]; exact hflD
  have he10 : st₁₀.s.tm t1 = instSeq b (args.map st₁₀.s.tm) 0 := by
    rw [(hE₉.trans hE10).store.tm t1 ht1lt, hbt,
      List.map_congr_left fun y hy => (F79.trans hE10).store.tm y (hargs y hy)]
  -- the template is closed, so the embedding reaches the arguments only
  have hLcl : (lamTel Ds b).ClosedN := by
    rw [← hflD]; exact hflcl (hlsOf st₁₀ G4 hl)
  have hbcl : b.ClosedN (args.map st₁₀.s.tm).length := by
    simpa [hDsl] using closedN_lamTel_body Ds hLcl
  rw [Store.tmApps_eq', hfl10, lift'_foldl_app, lift'_closed hLcl] at hred
  have hlen : ((args.map st₁₀.s.tm).map (·.lift' l)).length = Ds.length := by simp [hDsl]
  have b1 : BetaStar (((args.map st₁₀.s.tm).map (·.lift' l)).foldl .app (lamTel Ds b))
      (instSeq b ((args.map st₁₀.s.tm).map (·.lift' l)) 0) := by
    simpa using betaStar_lamTel ((args.map st₁₀.s.tm).map (·.lift' l)) (rest := [])
      (e := instSeq b ((args.map st₁₀.s.tm).map (·.lift' l)) 0) hlen.symm (.refl _)
  obtain ⟨_, hd⟩ := IsDefEqU.betaStar hM hΓ b1 ⟨_, hred⟩
  obtain ⟨_, hu⟩ := hM.uniq hΓ hd.symm hred
  rw [he10, lift'_instSeq_closed hbcl]
  exact (VEnv.IsDefEq.defeqDF hu hd).hasType.2

/-- One fuel step: if every function is sound at fuel `n`, each is sound at `n + 1` (one lemma per move). -/
theorem checksOK_succ {env : VEnv} {U : Nat} {cx : Cx} {n : Nat} (hM : MetaK env)
    (hI : ProjInj env cx) (ihA : ∀ cx', ProjInj env cx' → ChecksOK env U cx' n) : ChecksOK env U cx (n + 1) :=
  have ih := ihA cx hI
  ⟨whnfCore_succ hM ih, reduceRec_succ hM hI ih, toCtorWhenK_succ hM ih, toCtorWhenStructure_succ hM ih, whnf_succ hM ih, reduceNat_succ hM ih,
   infer_succ hM ih, sortOf_succ hM ih, check_succ hM hI ihA, checkProj_succ hM ih, checkSort_succ hM ih, isProp_succ hM ih, defeq_succ hM ih,
   quick_succ hM ih, defeqCore_succ hM ih, proofIrrel_succ hM ih, defeqArgs_succ ih, defeqApp_succ hM ih,
   projEq_succ hM ih, offset_succ hM ih, lazyDelta_succ hM ih, etaExp_succ hM ih, etaStruct_succ hM ih, unitLike_succ hM ih,
   hI⟩

/-- At fuel zero every function throws. -/
theorem checksOK_zero {env : VEnv} {U : Nat} {cx : Cx} (hI : ProjInj env cx) : ChecksOK env U cx 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI⟩ <;>
    simp only [WhnfCoreOK, ReduceRecOK, ToCtorWhenKOK, ToCtorWhenStructureOK, WhnfOK, ReduceNatOK, InferOK,
      SortOfOK, CheckOK, CheckProjOK, CheckSortOK, IsPropOK, DefeqOK, QuickOK, DefeqCoreOK, ProofIrrelOK,
      DefeqArgsOK, DefeqAppOK, ProjEqOK, OffsetOK, LazyDeltaOK, EtaExpOK, EtaStructOK, UnitLikeOK] <;>
    intros <;>
    simp only [M.whnfCore.eq_1, M.reduceRec.eq_1, M.toCtorWhenK.eq_1, M.toCtorWhenStructure.eq_1, M.whnf.eq_1,
      M.reduceNat.eq_1, M.infer.eq_1, M.sortOf.eq_1, M.check.eq_1, M.checkProj.eq_1, M.checkSort.eq_1, M.isProp.eq_1, M.defeq.eq_1,
      M.quick.eq_1, M.defeqCore.eq_1, M.proofIrrel.eq_1, M.defeqArgs.eq_1, M.defeqApp.eq_1, M.projEq.eq_1, M.offset.eq_1,
      M.lazyDelta.eq_1, M.etaExp.eq_1, M.etaStruct.eq_1, M.unitLike.eq_1] <;>
    exact ok_throw _ _ _

/-- By induction on the fuel over every `Cx`: `check` compares an `eagerReduce` argument's type under
`{cx with eager := true}`. -/
theorem checksOK {env : VEnv} {U : Nat} (hM : MetaK env) :
    ∀ n cx, ProjInj env cx → ChecksOK env U cx n
  | 0, _, hI => checksOK_zero hI
  | n + 1, _, hI => checksOK_succ hM hI (checksOK hM n)

/-! ## The checker's answer -/

/-- `checkValue cx ty val` succeeding from a meaningful state means the closed value has the closed type, which is a
type: under `MetaK` (from `PiInjK`, for the environments Spec_K checks in), with only the levels taken on trust. -/
theorem checkValue_ok {env : VEnv} {U : Nat} {cx : Cx} {st : St} {ty val : Nat} (hM : MetaK env)
    (hI : ProjInj env cx) (hx : CxOK env cx st) (hS : StOK env U st) (ht : ty < st.s.size) (hv : val < st.s.size)
    (hlt : LevelsWF U (st.s.tm ty)) (hlv : LevelsWF U (st.s.tm val)) :
    Ok env U (M.checkValue cx ty val) st
      (fun _ _ => env.HasType U [] (st.s.tm val) (st.s.tm ty) ∧ env.IsType U [] (st.s.tm ty)) := by
  simp only [M.checkValue]
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort 0 ty st hS hx hS.cx0 ht) ?_
  intro u st₁ hS₁ hE₁ hq₁
  have hty : env.HasType U [] (st.s.tm ty) (.sort u) := by
    have := hq₁ [] .refl [] (by rw [Γx_zero]; exact .refl) trivial (by rw [hE₁.store.tm ty ht]; exact hlt)
    rwa [VExpr.lift'_refl, hE₁.store.tm ty ht] at this
  have hv₁ := Nat.lt_of_lt_of_le hv hE₁.store.size
  refine ok_bind _ ((checksOK hM M.depth cx hI).check 0 val st₁ hS₁ (hx.ext hE₁) hS₁.cx0 hv₁) ?_
  intro vT st₂ hS₂ hE₂ hq₂
  have hE := hE₁.trans hE₂
  have hval : env.HasType U [] (st.s.tm val) (st₂.s.tm vT) := by
    have := hq₂.2 [] .refl [] (by rw [Γx_zero]; exact .refl) trivial (by rw [hE.store.tm val hv]; exact hlv)
    rwa [VExpr.lift'_refl, VExpr.lift'_refl, hE.store.tm val hv] at this
  refine ok_bind _ ((checksOK hM M.depth cx hI).defeq 0 vT ty st₂ hS₂ (hx.ext hE) hS₂.cx0 hq₂.1
    (Nat.lt_of_lt_of_le ht hE.store.size)) ?_
  intro b st₃ hS₃ hE₃ hq₃
  split
  · rename_i hb
    refine ok_pure () hS₃ ?_
    have hvT : env.IsType U [] (st₂.s.tm vT) := VEnv.IsDefEq.isType hM.ordered trivial hval
    have heq : env.IsDefEqU U [] (st₂.s.tm vT) (st.s.tm ty) := by
      have := hq₃ hb [] .refl [] (by rw [Γx_zero]; exact .refl) trivial
        (by rw [VExpr.lift'_refl, hE₃.store.tm vT hq₂.1]; exact let ⟨_, h⟩ := hvT; ⟨_, h⟩)
        (by rw [VExpr.lift'_refl, (hE.trans hE₃).store.tm ty ht]; exact ⟨_, hty⟩)
      rwa [VExpr.lift'_refl, VExpr.lift'_refl, hE₃.store.tm vT hq₂.1, (hE.trans hE₃).store.tm ty ht] at this
    obtain ⟨_, hd⟩ := IsDefEqU.toSort (Γ := []) hM trivial hvT heq
    exact ⟨.defeqDF hd hval, _, hty⟩
  · exact ok_throw _ _ _

theorem checkValue_sound {env : VEnv} {U : Nat} {cx : Cx} {st st' : St} {ty val : Nat}
    (hP : PiInjK) (hE : CheckEnvK env) (hI : ProjInj env cx) (hx : CxOK env cx st) (hS : StOK env U st)
    (ht : ty < st.s.size) (hv : val < st.s.size)
    (hlt : LevelsWF U (st.s.tm ty)) (hlv : LevelsWF U (st.s.tm val))
    (h : M.checkValue cx ty val st = .ok () st') :
    env.HasType U [] (st.s.tm val) (st.s.tm ty) ∧ env.IsType U [] (st.s.tm ty) :=
  (checkValue_ok (hP.1 env hE) hI hx hS ht hv hlt hlv () st' h).2.2

end Sgcheck.U
