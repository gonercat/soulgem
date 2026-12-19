module

public import Sgcheck.U.SoundWhnf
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

@[expose] public section

namespace Sgcheck.U
open Lean Lean4Lean Soulgem
set_option maxErrors 5000

section
variable {env : VEnv} {U : Nat}

theorem sortOf_core (hM : MetaK env) {st : St} (hs : st.s.Inv) {e t r : Nat} {u : VLevel}
    (h1 : InferQ env U e t st) (h2 : RedQ env U t r st) (hr : st.s.nodes[r]? = some (.sort u)) :
    SortOfQ env U e u st := by
  intro he0 Γ0 l Γ' hlen hf hl hΓ hw
  obtain ⟨ht0, hft, hq⟩ := h1.2 he0
  have hi := hq Γ0 l Γ' hlen hf hl hΓ hw
  have hred := RedQ.hit hs h2 ht0 (hf.sub hs hft) hl hΓ
  rw [Store.tm_node hs hr] at hred
  exact hasType_sort_of_red hM hΓ hi hred

theorem checkSort_core (hM : MetaK env) {st : St} (hs : st.s.Inv) {e t r : Nat} {u : VLevel}
    (h1 : CheckQ env U e t st) (h2 : RedQ env U t r st) (hr : st.s.nodes[r]? = some (.sort u)) :
    CheckSortQ env U e u st := by
  intro he0 Γ0 l Γ' hlen hf hl hΓ hw
  obtain ⟨ht0, hft, hq⟩ := h1.2 he0
  have hi := hq Γ0 l Γ' hlen hf hl hΓ hw
  have hred := RedQ.hit hs h2 ht0 (hf.sub hs hft) hl hΓ
  rw [Store.tm_node hs hr] at hred
  exact hasType_sort_of_red hM hΓ hi hred

theorem PropQ.ext {st st' : St} {T : Nat} {b : Bool} (hS : StOK env U st) (h : st.Ext st') (hT : T < st.s.size)
    (hq : PropQ env U T b st) : PropQ env U T b st' := by
  intro hb h0 Γ0 l Γ' hlen hf hl hΓ hw
  have hle := h.store
  rw [hle.rng _ hT] at h0; rw [hle.lvl _ hT] at hlen; rw [hle.tm _ hT] at hw ⊢
  exact hq hb h0 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle hT).1 hf) hl hΓ hw

theorem SortOfQ.ext {st st' : St} {e : Nat} {u : VLevel} (hS : StOK env U st) (h : st.Ext st')
    (he : e < st.s.size) (hq : SortOfQ env U e u st) : SortOfQ env U e u st' := by
  intro h0 Γ0 l Γ' hlen hf hl hΓ hw
  have hle := h.store
  rw [hle.rng _ he] at h0; rw [hle.lvl _ he] at hlen; rw [hle.tm _ he] at hw ⊢
  exact hq h0 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle he).1 hf) hl hΓ hw

theorem CheckSortQ.ext {st st' : St} {e : Nat} {u : VLevel} (hS : StOK env U st) (h : st.Ext st')
    (he : e < st.s.size) (hq : CheckSortQ env U e u st) : CheckSortQ env U e u st' := by
  intro h0 Γ0 l Γ' hlen hf hl hΓ hw
  have hle := h.store
  rw [hle.rng _ he] at h0; rw [hle.lvl _ he] at hlen; rw [hle.tm _ he] at hw ⊢
  exact hq h0 Γ0 l Γ' hlen ((Store.Fits.le_iff hS.store hle he).1 hf) hl hΓ hw

theorem Store.lam_parts {s : Store} (hs : s.Inv) {t A b : Nat} (h : s.nodes[t]? = some (.lam A b)) :
    (∀ L k, s.tm t L k = .lam (s.tm A L k) (s.tm b L (k + 1))) ∧ s.rng t = max (s.rng A) (s.rng b - 1) ∧
      s.lvl t = max (s.lvl A) (s.lvl b) ∧ s.FvFrom A [t] ∧ s.FvFrom b [t] ∧ A < t ∧ b < t :=
  ⟨fun L k => Store.tm_node hs h L k, hs.r_eq t _ h, hs.lv_eq t _ h,
    Store.FvFrom.of_reach (.lamA h (.refl _)), Store.FvFrom.of_reach (.lamB h (.refl _)),
    (hs.node t _ h).1.1, (hs.node t _ h).1.2⟩

theorem Store.pi_parts {s : Store} (hs : s.Inv) {t A b : Nat} (h : s.nodes[t]? = some (.pi A b)) :
    (∀ L k, s.tm t L k = .forallE (s.tm A L k) (s.tm b L (k + 1))) ∧ s.rng t = max (s.rng A) (s.rng b - 1) ∧
      s.lvl t = max (s.lvl A) (s.lvl b) ∧ s.FvFrom A [t] ∧ s.FvFrom b [t] ∧ A < t ∧ b < t :=
  ⟨fun L k => Store.tm_node hs h L k, hs.r_eq t _ h, hs.lv_eq t _ h,
    Store.FvFrom.of_reach (.piA h (.refl _)), Store.FvFrom.of_reach (.piB h (.refl _)),
    (hs.node t _ h).1.1, (hs.node t _ h).1.2⟩

/-- `o` is `b` opened at level `d` with annotation `A`: read one entry deeper it is `b` under its binder. -/
def OpenQ (s : Store) (b A d o : Nat) : Prop :=
  o < s.size ∧ s.lvl o ≤ d + 1 ∧ (s.rng b ≤ 1 → s.rng o = 0 ∧ s.tm o (d + 1) 0 = s.tm b d 1) ∧
    (∀ Γ : List VExpr, Γ.length = d → s.Fits Γ b → s.Fits Γ A → s.Fits (s.tm A d 0 :: Γ) o) ∧
    ∀ {i l A'}, Store.Reach s o i → s.nodes[i]? = some (.fvar l A') → l < d →
      ∃ e ∈ [b, A], ∃ j, Store.Reach s e j ∧ s.nodes[j]? = some (.fvar l A')

theorem OpenQ.mono {s t : Store} (hs : s.Inv) (hle : s.Le t) {b A d o : Nat} (hb : b < s.size)
    (hA : A < s.size) (h : OpenQ s b A d o) : OpenQ t b A d o := by
  obtain ⟨ho, hl, hr, hf, hv⟩ := h
  refine ⟨Nat.lt_of_lt_of_le ho hle.size, by rw [hle.lvl _ ho]; exact hl, fun h1 => ?_, fun Γ hΓ h1 h2 => ?_,
    fun hr' hn hlt => ?_⟩
  · rw [hle.rng _ hb] at h1
    obtain ⟨h3, h4⟩ := hr h1
    exact ⟨by rw [hle.rng _ ho]; exact h3, by rw [hle.tm _ ho, hle.tm _ hb]; exact h4⟩
  · rw [hle.tm _ hA, Store.Fits.le_iff hs hle ho]
    exact hf Γ hΓ ((Store.Fits.le_iff hs hle hb).1 h1) ((Store.Fits.le_iff hs hle hA).1 h2)
  · have hr0 := hr'.of_le hs hle ho
    rw [hle.nodes _ (hr0.lt hs ho)] at hn
    obtain ⟨e, he, j, hj, hjn⟩ := hv hr0 hn hlt
    have hes : e < s.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption
    exact ⟨e, he, j, hj.le hs hle hes, by rw [hle.nodes _ (hj.lt hs hes)]; exact hjn⟩

theorem ok_lvlOf {st : St} {i : Nat} (hS : StOK env U st) :
    Ok env U (M.lvlOf i) st (fun r st' => r = st'.s.lvl i) := by
  refine ok_same hS fun a st' h => ?_
  have e : M.lvlOf i st = .ok (st.s.lvl i) st := rfl
  rw [e] at h; cases h; exact ⟨rfl, rfl⟩

theorem ok_open {st : St} {b A d : Nat} (hS : StOK env U st) (hb : b < st.s.size) (hA : A < st.s.size)
    (hbl : st.s.lvl b ≤ d) (hAl : st.s.lvl A ≤ d) :
    Ok env U (M.openAt b A d) st (fun o st' => OpenQ st'.s b A d o) := by
  refine ok_weaken (ok_openAt hS hb hA) fun o st' hS' hE hv => ?_
  obtain ⟨v, hv, ho, htm, hro, hlo, hfo⟩ := hv
  have hs := hS'.store
  have hle := hE.store
  rw [← hle.lvl _ hb] at hbl; rw [← hle.lvl _ hA] at hAl
  have hvl : st'.s.lvl v = max (d + 1) (st'.s.lvl A) := hs.lv_eq v _ hv
  refine ⟨ho, by omega, fun h1 => ⟨by omega, ?_⟩, fun Γ hΓ h1 h2 => ?_, fun {i l A'} hr hn hlt => ?_⟩
  · rw [htm, Store.tm_node hs hv]
    simp only [Node.denote, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
    exact Store.tm_open hs d b 0 hbl (by omega)
  · exact Store.Fits.open hs hΓ h1 h2 hv (by omega) hfo
  · obtain ⟨e, he, j, hj, hjn⟩ := hfo hr hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨e, by simp, j, hj, hjn⟩
    · cases hj with
      | refl => rw [hv] at hjn; cases hjn; omega
      | ann hx hA' => rw [hv] at hx; cases hx; exact ⟨A, by simp, j, hA', hjn⟩
      | appF hx _ | appA hx _ | lamA hx _ | lamB hx _ | piA hx _ | piB hx _ => rw [hv] at hx; cases hx

theorem binderEq_sem {mkV : VExpr → VExpr → VExpr}
    (hcongr : ∀ {Γ A b A' b'}, OnCtx Γ (env.IsType U) → VExpr.WF env U Γ (mkV A b) → VExpr.WF env U Γ (mkV A' b') →
      (A = A' ∨ (VExpr.WF env U Γ A → VExpr.WF env U Γ A' → env.IsDefEqU U Γ A A')) →
      (OnCtx (A :: Γ) (env.IsType U) → VExpr.WF env U (A :: Γ) b → VExpr.WF env U (A :: Γ) b' →
        env.IsDefEqU U (A :: Γ) b b') → env.IsDefEqU U Γ (mkV A b) (mkV A' b'))
    (hmk : ∀ A b l, (mkV A b).lift' l = mkV (A.lift' l) (b.lift' (.cons l)))
    {st : St} (hs : st.s.Inv) {t u A b A' b' o o' : Nat}
    (htm : ∀ L k, st.s.tm t L k = mkV (st.s.tm A L k) (st.s.tm b L (k + 1)))
    (hum : ∀ L k, st.s.tm u L k = mkV (st.s.tm A' L k) (st.s.tm b' L (k + 1)))
    (hrt : st.s.rng t = max (st.s.rng A) (st.s.rng b - 1)) (hru : st.s.rng u = max (st.s.rng A') (st.s.rng b' - 1))
    (hfA : st.s.FvFrom A [t]) (hfb : st.s.FvFrom b [t]) (hfA' : st.s.FvFrom A' [u]) (hfb' : st.s.FvFrom b' [u])
    (hA : A = A' ∨ EqQ env U A A' true st)
    (ho : OpenQ st.s b A (max (st.s.lvl t) (st.s.lvl u)) o) (ho' : OpenQ st.s b' A (max (st.s.lvl t) (st.s.lvl u)) o')
    (hq : EqQ env U o o' true st) : EqQ env U t u true st := by
  intro _ h0t h0u Γ0 l Γ' hlen hft hfu hl hΓ hwt hwu
  have hrA : st.s.rng A = 0 := by omega
  have hrA' : st.s.rng A' = 0 := by omega
  obtain ⟨-, -, hro, hfo, -⟩ := ho
  obtain ⟨-, -, hro', hfo', -⟩ := ho'
  obtain ⟨hro, hto⟩ := hro (by omega)
  obtain ⟨hro', hto'⟩ := hro' (by omega)
  have FA := hft.sub hs hfA
  have Fb := hft.sub hs hfb
  have FA' := hfu.sub hs hfA'
  have Fb' := hfu.sub hs hfb'
  rw [htm, hmk] at hwt ⊢
  rw [hum, hmk] at hwu ⊢
  refine hcongr hΓ hwt hwu ?_ fun hΓ' w1 w2 => ?_
  · rcases hA with rfl | hA
    · exact .inl rfl
    · exact .inr fun w1 w2 => EqQ.hit hs hA hrA hrA' FA FA' hl hΓ w1 w2
  · have F1 := hfo Γ0 hlen Fb FA
    have F2 := hfo' Γ0 hlen Fb' FA
    have hl' : Ctx.Lift' (.cons l) (st.s.tm A Γ0.length 0 :: Γ0) ((st.s.tm A Γ0.length 0).lift' l :: Γ') := .cons hl
    rw [← hlen] at F1 F2
    have h := EqQ.hit hs hq hro hro' F1 F2 hl' hΓ'
    simp only [List.length_cons] at h
    rw [hlen, hto, hto', ← hlen] at h
    exact h w1 w2

theorem InferQ.of_check {st : St} {e t : Nat} (hq : CheckQ env U e t st) : InferQ env U e t st :=
  ⟨hq.1, fun he0 => let ⟨a, b, c⟩ := hq.2 he0
    ⟨a, b, fun Γ0 l Γ' hlen hf hl hΓ hw => c Γ0 l Γ' hlen hf hl hΓ (levelsWF_of_lift' (levelsWF_of_wf hΓ hw))⟩⟩

theorem Store.FvFrom.of_pi {s : Store} {r A j : Nat} {srcs : List Nat} (h : s.nodes[r]? = some (.pi A j))
    (hA : s.FvFrom A srcs) (hj : s.FvFrom j srcs) : s.FvFrom r srcs := by
  intro i l A' hr hn
  cases hr with
  | refl => rw [h] at hn; cases hn
  | piA hx hr => rw [h] at hx; cases hx; exact hA hr hn
  | piB hx hr => rw [h] at hx; cases hx; exact hj hr hn
  | appF hx _ | appA hx _ | lamA hx _ | lamB hx _ | ann hx _ => rw [h] at hx; cases hx

theorem OpenQ.from_abs {s : Store} (hs : s.Inv) {b A d o T j : Nat} (ho : OpenQ s b A d o)
    (hT : s.FvFrom T [o]) (hj : s.FvFrom j [T]) (hjl : s.lvl j ≤ d) : s.FvFrom j [b, A] := by
  intro i l A' hr hn
  have hl := Store.reach_lvl hs hr hn
  obtain ⟨_, h1, k, hk, hkn⟩ := hj hr hn
  simp only [List.mem_singleton] at h1; subst h1
  obtain ⟨_, h2, m, hm, hmn⟩ := hT hk hkn
  simp only [List.mem_singleton] at h2; subst h2
  exact ho.2.2.2.2 hm hmn (by omega)

theorem ok_internN {st : St} {x : Node} (hS : StOK env U st) (hx : x.Below st.s.size) :
    Ok env U (M.intern x) st (fun j st' => j < st'.s.size ∧ st'.s.tm j = x.normLv.denote st.s.v ∧
      st'.s.nodes[j]? = some x.normLv) := by
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hS.store hx
  exact ok_onStore hS (p := ((st.s.intern x).2, (st.s.intern x).1)) (by cases st.s.intern x; rfl) h1 h2
    fun st' hs => by rw [hs]; exact ⟨h3, h4, Store.intern_node x⟩

theorem Store.FvFrom.of_sort {s : Store} {r : Nat} {u : VLevel} {srcs : List Nat}
    (h : s.nodes[r]? = some (.sort u)) : s.FvFrom r srcs := by
  intro i l A' hr hn
  cases hr with
  | refl => rw [h] at hn; cases hn
  | appF hx _ | appA hx _ | lamA hx _ | lamB hx _ | piA hx _ | piB hx _ | ann hx _ => rw [h] at hx; cases hx

theorem SortOfQ.hit {st : St} (hs : st.s.Inv) {e : Nat} {u : VLevel} (hq : SortOfQ env U e u st)
    (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 e)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U)) (hw : VExpr.WF env U Γ' ((st.s.tm e Γ1.length 0).lift' l)) :
    env.HasType U Γ' ((st.s.tm e Γ1.length 0).lift' l) (.sort u) := by
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl e)).length = st.s.lvl e := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq hre _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm e (Nat.le_refl _) hre] at h
  exact h hw

def AppTyQ (env : VEnv) (U : Nat) (s0 : Store) (e f : Nat) (args : List Nat) (k : Nat) (s : Store) (ty : Nat)
    (pend : List Nat) : Prop :=
  ∀ Γ0 l Γ', Γ0.length = s0.lvl e → s0.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((s0.tm e Γ0.length 0).lift' l) →
    env.HasType U Γ' ((s0.tmApps (s0.tm f Γ0.length 0) (args.take k) Γ0.length 0).lift' l)
      ((instSeq (s.tm ty Γ0.length pend.length) (ManyArgs s0 pend.toArray Γ0.length) 0).lift' l)

theorem AppTyQ.mono {s0 s t : Store} (hle : s.Le t) {e f : Nat} {args : List Nat} {k ty : Nat} {pend : List Nat}
    (hty : ty < s.size) (h : AppTyQ env U s0 e f args k s ty pend) : AppTyQ env U s0 e f args k t ty pend := by
  intro Γ0 l Γ' hlen hf hl hΓ hw
  rw [hle.tm _ hty]; exact h Γ0 l Γ' hlen hf hl hΓ hw

theorem apps_step_wf (hM : MetaK env) {s0 : Store} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {e f : Nat}
    {args rest : List Nat} {k a L : Nat} {l : Lift} (hspine : s0.tmApps (s0.tm f L 0) args L 0 = s0.tm e L 0)
    (hk : args.drop k = a :: rest) (hw : VExpr.WF env U Γ ((s0.tm e L 0).lift' l)) :
    s0.tmApps (s0.tm f L 0) (args.take (k + 1)) L 0 = .app (s0.tmApps (s0.tm f L 0) (args.take k) L 0) (s0.tm a L 0) ∧
      VExpr.WF env U Γ (.app ((s0.tmApps (s0.tm f L 0) (args.take k) L 0).lift' l) ((s0.tm a L 0).lift' l)) := by
  obtain ⟨-, htake⟩ := drop_cons_take hk
  have e1 : s0.tmApps (s0.tm f L 0) (args.take (k + 1)) L 0 =
      .app (s0.tmApps (s0.tm f L 0) (args.take k) L 0) (s0.tm a L 0) := by
    rw [htake, Store.tmApps_append]; rfl
  refine ⟨e1, ?_⟩
  rw [← hspine, ← List.take_append_drop (k + 1) args, Store.tmApps_append, e1, Store.tmApps_eq',
    lift'_foldl_app] at hw
  exact (VExpr.WF.apps_inv hM hΓ hw).1

theorem ManyArgs_cons (s : Store) (a : Nat) (pend : List Nat) (L : Nat) :
    ManyArgs s (a :: pend).toArray L = ManyArgs s pend.toArray L ++ [s.tm a L 0] := by
  simp [ManyArgs]

theorem AppTyQ.pi (hM : MetaK env) {s0 s : Store} (hs : s.Inv) {e f : Nat} {args rest : List Nat}
    (hspine : ∀ L, s0.tmApps (s0.tm f L 0) args L 0 = s0.tm e L 0) {k ty A B a : Nat} {pend : List Nat}
    (hk : args.drop k = a :: rest) (hq : AppTyQ env U s0 e f args k s ty pend)
    (hn : s.nodes[ty]? = some (.pi A B)) : AppTyQ env U s0 e f args (k + 1) s B (a :: pend) := by
  intro Γ0 l Γ' hlen hf hl hΓ hw
  have h := hq Γ0 l Γ' hlen hf hl hΓ hw
  rw [Store.tm_node hs hn] at h
  simp only [Node.denote, instSeq_forallE, VExpr.lift'] at h
  obtain ⟨e1, hwk⟩ := apps_step_wf hM hΓ (hspine Γ0.length) hk hw
  have h2 := hasType_app_of_pi hM hΓ h hwk
  rw [e1, ManyArgs_cons, ← instSeq_snoc, List.length_cons]
  simp only [VExpr.lift'] at h2 ⊢
  rw [VExpr.lift'_inst_hi]
  exact h2

theorem AppTyQ.whnf (hM : MetaK env) {s0 : Store} {st : St} (hle : s0.Le st.s) (hs : st.s.Inv) {e f : Nat}
    {args rest : List Nat} (hspine : ∀ L, s0.tmApps (s0.tm f L 0) args L 0 = s0.tm e L 0) (he : e < s0.size)
    (hs0 : s0.Inv) {k ty j ty' A B a : Nat} {pend : List Nat} (hpend : ∀ x ∈ pend, x < s0.size)
    (hk : args.drop k = a :: rest) (hq : AppTyQ env U s0 e f args k st.s ty pend)
    (hj : IMR pend.toArray st.s ty 0 j) (hrj : st.s.rng j = 0) (hfj : st.s.FvFrom j [e])
    (hred : RedQ env U j ty' st) (hn : st.s.nodes[ty']? = some (.pi A B)) :
    AppTyQ env U s0 e f args (k + 1) st.s B [a] := by
  intro Γ0 l Γ' hlen hf hl hΓ hw
  have h := hq Γ0 l Γ' hlen hf hl hΓ hw
  have htj := hj.2.1 Γ0.length
  rw [ManyArgs.le hle (fun r hr => hpend r (by simpa using hr)), Nat.zero_add, List.size_toArray] at htj
  rw [← htj] at h
  have hfe : st.s.Fits Γ0 e := (Store.Fits.le_iff hs0 hle he).2 hf
  have hr := RedQ.hit hs hred hrj (hfe.sub hs hfj) hl hΓ
  have h1 := hasType_of_red hM hΓ h hr
  rw [Store.tm_node hs hn] at h1
  simp only [Node.denote, VExpr.lift'] at h1
  obtain ⟨e1, hwk⟩ := apps_step_wf hM hΓ (hspine Γ0.length) hk hw
  have h2 := hasType_app_of_pi hM hΓ h1 hwk
  have hm : ManyArgs s0 [a].toArray Γ0.length = [] ++ [s0.tm a Γ0.length 0] := by simp [ManyArgs]
  rw [e1, hm, ← instSeq_snoc, List.length_singleton]
  simp only [VExpr.lift', instSeq] at h2 ⊢
  rw [VExpr.lift'_inst_hi]
  exact h2

theorem IMR.nil {s : Store} {i : Nat} (hi : i < s.size) : IMR #[] s i 0 i :=
  ⟨hi, fun _ => rfl, by simp, fun _ h _ => h, Store.FvFrom.self (List.mem_cons_self ..)⟩

theorem ok_flushInst {st : St} {i : Nat} {pend : List Nat} (hS : StOK env U st) (hi : i < st.s.size)
    (hp : ∀ x ∈ pend, x < st.s.size) :
    Ok env U (M.flushInst i pend) st (fun j st' => IMR pend.toArray st'.s i 0 j) := by
  unfold M.flushInst
  split
  · rename_i h
    obtain rfl := List.isEmpty_iff.1 h
    exact ok_pure _ hS (IMR.nil hi)
  · exact ok_instMany hS hi fun r hr => hp r (by simpa using hr)

theorem Store.FvFrom.trans1 {s : Store} {x y : Nat} {zs : List Nat} (h : s.FvFrom x [y]) (h2 : s.FvFrom y zs) :
    s.FvFrom x zs := by
  intro i l A hr hn
  obtain ⟨_, h1, k, hk, hkn⟩ := h hr hn
  simp only [List.mem_singleton] at h1; subst h1
  exact h2 hk hkn

theorem Store.FvFrom.of_srcs {s : Store} {j e : Nat} {srcs : List Nat} (h : s.FvFrom j srcs)
    (h2 : ∀ y ∈ srcs, s.FvFrom y [e]) : s.FvFrom j [e] := by
  intro i l A hr hn
  obtain ⟨y, hy, k, hk, hkn⟩ := h hr hn
  exact h2 y hy hk hkn

end

section
variable {env : VEnv} {U : Nat} {cx : Cx} {n : Nat}

theorem sortOf_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : SortOfOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.sortOf.eq_2]
  refine ok_bind _ (ih.infer c e st hS hx he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · exact ok_pure _ hS₃ (sortOf_core hM hS₃.store (hq₁.ext hS₁ (hE₂.trans hE₃) (hE₁.lt he))
      (hq₂.ext hS₂ hE₃ (hE₂.lt hq₁.1)) hnx)
  · exact ok_throw _ _ _

theorem checkSort_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : CheckSortOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.checkSort.eq_2]
  refine ok_bind _ (ih.check c e st hS hx he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · exact ok_pure _ hS₃ (checkSort_core hM hS₃.store (hq₁.ext hS₁ (hE₂.trans hE₃) (hE₁.lt he))
      (hq₂.ext hS₂ hE₃ (hE₂.lt hq₁.1)) hnx)
  · exact ok_throw _ _ _

theorem isProp_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : IsPropOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.isProp.eq_2]
  refine ok_bind _ (ih.infer c e st hS hx he) fun t st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.whnf c t st₁ hS₁ (hx.ext hE₁) hq₁.1) fun r st₂ hS₂ hE₂ hq₂ => ?_
  refine ok_bind _ (ok_node hS₂) fun x st₃ hS₃ hE₃ hnx => ?_
  split
  · rename_i u
    have hq := sortOf_core hM hS₃.store (hq₁.ext hS₁ (hE₂.trans hE₃) (hE₁.lt he)) (hq₂.ext hS₂ hE₃ (hE₂.lt hq₁.1)) hnx
    refine ok_pure _ hS₃ fun hb he0 Γ0 l Γ' hlen hf hl hΓ hw => ?_
    have hu := hq he0 Γ0 l Γ' hlen hf hl hΓ hw
    obtain ⟨_, hsu⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hu
    exact .defeqDF (.sortDF (VEnv.HasType.sort_inv hM.ordered hsu) trivial (isZeroU_sound hb)) hu
  · exact ok_pure _ hS₃ fun h => absurd h (by decide)

theorem defeq_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : DefeqOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.defeq.eq_2]
  split
  · rename_i hts; subst hts
    exact ok_pure _ hS fun _ _ _ _ _ _ _ _ _ _ _ hw _ => let ⟨_, h⟩ := hw; ⟨_, h⟩
  refine ok_bind _ (eqvC_ok hM n t s st hS ht hs) fun r st₂ hS₂ hE₂ hr => ?_
  split
  · rename_i hm
    exact ok_pure _ hS₂ (by simpa using hm ▸ hr)
  refine ok_bind _ (ok_get hS₂) fun a st₃ hS₃ hE₃ ha => ?_
  subst ha
  split
  · exact ok_pure _ hS₃ fun h => absurd h Bool.false_ne_true
  refine ok_bind _ (ok_tick hS₃) fun _ st₄ hS₄ hE₄ _ => ?_
  have E := hE₂.trans (hE₃.trans hE₄)
  refine ok_bind _ (ih.defeqCore c t s st₄ hS₄ (hx.ext E) (E.lt ht) (E.lt hs)) fun r st₅ hS₅ hE₅ hq => ?_
  have E5 := E.trans hE₅
  split
  · rename_i hr
    refine ok_bind _ (ok_insert_eqv hS₅ (E5.lt ht) (E5.lt hs) (hr ▸ hq)) fun _ st₆ hS₆ hE₆ _ => ?_
    exact ok_pure _ hS₆ (hq.ext hS₅ hE₆ (E5.lt ht) (E5.lt hs))
  · rename_i hr
    refine ok_bind _ (ok_insert_neg hS₅) fun _ st₆ hS₆ _ _ => ?_
    exact ok_pure _ hS₆ fun h => absurd h hr

theorem defeqArgs_succ (ih : ChecksOK env U cx n) : DefeqArgsOK env U cx (n + 1) := by
  intro c ps st hS hx hps
  match ps with
  | [] => rw [M.defeqArgs.eq_2]; exact ok_pure _ hS fun _ p hp => nomatch hp
  | (a, b) :: ps =>
    rw [M.defeqArgs.eq_3]
    have hab := hps (a, b) (List.mem_cons_self ..)
    refine ok_bind _ (ih.defeq c a b st hS hx hab.1 hab.2) fun r st₁ hS₁ hE₁ hq => ?_
    split
    · rename_i hr
      have hps₁ : ∀ p ∈ ps, p.1 < st₁.s.size ∧ p.2 < st₁.s.size := fun p hp =>
        let h := hps p (List.mem_cons_of_mem _ hp); ⟨hE₁.lt h.1, hE₁.lt h.2⟩
      refine ok_weaken (ih.defeqArgs c ps st₁ hS₁ (hx.ext hE₁) hps₁) fun r' st₂ _ hE₂ hq' hr' p hp => ?_
      rcases List.mem_cons.1 hp with rfl | hp
      · exact (hr ▸ hq).ext hS₁ hE₂ (hE₁.lt hab.1) (hE₁.lt hab.2)
      · exact hq' hr' p hp
    · exact ok_pure _ hS₁ fun h => absurd h Bool.false_ne_true

theorem proofIrrel_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : ProofIrrelOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.proofIrrel.eq_2]
  refine ok_bind _ (ih.infer c t st hS hx ht) fun tT st₁ hS₁ hE₁ hq₁ => ?_
  refine ok_bind _ (ih.isProp c tT st₁ hS₁ (hx.ext hE₁) hq₁.1) fun b st₂ hS₂ hE₂ hq₂ => ?_
  have E12 := hE₁.trans hE₂
  split
  · exact ok_pure _ hS₂ fun h => absurd h (by decide)
  rename_i hb
  have hb' : b = true := by simpa using hb
  subst hb'
  refine ok_bind _ (ih.infer c s st₂ hS₂ (hx.ext E12) (E12.lt hs)) fun sT st₃ hS₃ hE₃ hq₃ => ?_
  have E13 := E12.trans hE₃
  have E23 := hE₂.trans hE₃
  refine ok_bind _ (ih.defeq c tT sT st₃ hS₃ (hx.ext E13) (E23.lt hq₁.1) hq₃.1) fun r st₄ hS₄ hE₄ hq₄ => ?_
  have E := E13.trans hE₄
  have hs4 := hS₄.store
  have q1 := hq₁.ext hS₁ (E23.trans hE₄) (hE₁.lt ht)
  have q2 := hq₂.ext hS₂ (hE₃.trans hE₄) (hE₂.lt hq₁.1)
  have q3 := hq₃.ext hS₃ hE₄ (E13.lt hs)
  refine ok_pure _ hS₄ fun hr h0t h0s Γ0 l Γ' hlen hft hfs hl hΓ hwt hws => ?_
  have hr' : r = true := by simpa using hr
  subst hr'
  obtain ⟨hT0, hfT, -⟩ := q1.2 h0t
  obtain ⟨hS0, hfS, -⟩ := q3.2 h0s
  have h1 := InferQ.hit hs4 q1 h0t hft hl hΓ hwt
  have h2 := PropQ.hit hs4 q2 rfl hT0 (hft.sub hs4 hfT) hl hΓ (wf_of_hasType hM hΓ h1)
  have h3 := InferQ.hit hs4 q3 h0s hfs hl hΓ hws
  have h4 := EqQ.hit hs4 hq₄ hT0 hS0 (hft.sub hs4 hfT) (hfs.sub hs4 hfS) hl hΓ (wf_of_hasType hM hΓ h1)
    (wf_of_hasType hM hΓ h3)
  obtain ⟨v, hv⟩ := IsDefEqU.toSort hM hΓ (VEnv.IsDefEq.isType hM.ordered hΓ h1) h4
  exact ⟨_, .proofIrrel h2 h1 (.defeqDF hv.symm h3)⟩

theorem ok_binderEq (ih : ChecksOK env U cx n) {mkN : Nat → Nat → Node} {mkV : VExpr → VExpr → VExpr}
    (hcongr : ∀ {Γ A b A' b'}, OnCtx Γ (env.IsType U) → VExpr.WF env U Γ (mkV A b) → VExpr.WF env U Γ (mkV A' b') →
      (A = A' ∨ (VExpr.WF env U Γ A → VExpr.WF env U Γ A' → env.IsDefEqU U Γ A A')) →
      (OnCtx (A :: Γ) (env.IsType U) → VExpr.WF env U (A :: Γ) b → VExpr.WF env U (A :: Γ) b' →
        env.IsDefEqU U (A :: Γ) b b') → env.IsDefEqU U Γ (mkV A b) (mkV A' b'))
    (hmk : ∀ A b l, (mkV A b).lift' l = mkV (A.lift' l) (b.lift' (.cons l)))
    (hparts : ∀ {s : Store}, s.Inv → ∀ {t A b : Nat}, s.nodes[t]? = some (mkN A b) →
      (∀ L k, s.tm t L k = mkV (s.tm A L k) (s.tm b L (k + 1))) ∧ s.rng t = max (s.rng A) (s.rng b - 1) ∧
      s.lvl t = max (s.lvl A) (s.lvl b) ∧ s.FvFrom A [t] ∧ s.FvFrom b [t] ∧ A < t ∧ b < t)
    {st : St} {c t s A b A' b' : Nat} (hS : StOK env U st) (hx : CxOK env cx st) (ht : t < st.s.size)
    (hs : s < st.s.size) (hnt : st.s.nodes[t]? = some (mkN A b)) (hns : st.s.nodes[s]? = some (mkN A' b')) :
    Ok env U (do
      unless A = A' || (← M.defeq cx n c A A') do return some false
      let d := max (← M.lvlOf t) (← M.lvlOf s)
      return some (← M.defeq cx n c (← M.openAt b A d) (← M.openAt b' A d)) : M (Option Bool)) st
      (EqOQ env U t s) := by
  obtain ⟨-, -, hlt, -, -, hA, hb⟩ := hparts hS.store hnt
  obtain ⟨-, -, hls, -, -, hA', hb'⟩ := hparts hS.store hns
  refine ok_bind _ (ih.defeq c A A' st hS hx (by omega) (by omega)) fun r st₁ hS₁ hE₁ hq => ?_
  split
  · rename_i hcond
    refine ok_bind _ (ok_lvlOf hS₁) fun a st₂ hS₂ hE₂ ha => ?_
    refine ok_bind _ (ok_lvlOf hS₂) fun a' st₃ hS₃ hE₃ ha' => ?_
    subst ha ha'
    have E3 := hE₁.trans (hE₂.trans hE₃)
    have hd3 : max (st₂.s.lvl t) (st₃.s.lvl s) = max (st.s.lvl t) (st.s.lvl s) := by
      rw [(hE₁.trans hE₂).store.lvl t ht, E3.store.lvl s hs]
    refine ok_bind _ (ok_open hS₃ (E3.lt (show b < st.s.size by omega)) (E3.lt (show A < st.s.size by omega))
      (by rw [hd3, E3.store.lvl b (by omega)]; omega) (by rw [hd3, E3.store.lvl A (by omega)]; omega))
      fun o st₄ hS₄ hE₄ ho => ?_
    have E4 := E3.trans hE₄
    refine ok_bind _ (ok_open hS₄ (E4.lt (show b' < st.s.size by omega)) (E4.lt (show A < st.s.size by omega))
      (by rw [hd3, E4.store.lvl b' (by omega)]; omega) (by rw [hd3, E4.store.lvl A (by omega)]; omega))
      fun o' st₅ hS₅ hE₅ ho' => ?_
    have E5 := E4.trans hE₅
    have ho5 := ho.mono hS₄.store hE₅.store (E4.lt (show b < st.s.size by omega)) (E4.lt (show A < st.s.size by omega))
    refine ok_bind _ (ih.defeq c o o' st₅ hS₅ (hx.ext E5) ho5.1 ho'.1) fun r' st₆ hS₆ hE₆ hq' => ?_
    have E6 := E5.trans hE₆
    have hs6 := hS₆.store
    have hle := E6.store
    refine ok_pure _ hS₆ ?_
    have hnt6 : st₆.s.nodes[t]? = some (mkN A b) := by rw [hle.nodes _ ht]; exact hnt
    have hns6 : st₆.s.nodes[s]? = some (mkN A' b') := by rw [hle.nodes _ hs]; exact hns
    obtain ⟨htm, hrt, -, hfA, hfb, -⟩ := hparts hs6 hnt6
    obtain ⟨hsm, hrs, -, hfA', hfb', -⟩ := hparts hs6 hns6
    have hd6 : max (st₂.s.lvl t) (st₃.s.lvl s) = max (st₆.s.lvl t) (st₆.s.lvl s) := by
      rw [hd3, hle.lvl t ht, hle.lvl s hs]
    have ho6 := ho5.mono hS₅.store hE₆.store (E5.lt (show b < st.s.size by omega))
      (E5.lt (show A < st.s.size by omega))
    have ho6' := ho'.mono hS₅.store hE₆.store (E5.lt (show b' < st.s.size by omega))
      (E5.lt (show A < st.s.size by omega))
    rw [hd6] at ho6 ho6'
    have hAq : A = A' ∨ EqQ env U A A' true st₆ := by
      rcases Bool.or_eq_true_iff.1 hcond with h | h
      · exact .inl (of_decide_eq_true h)
      · exact .inr ((h ▸ hq).ext hS₁ (hE₂.trans (hE₃.trans (hE₄.trans (hE₅.trans hE₆))))
          (hE₁.lt (show A < st.s.size by omega)) (hE₁.lt (show A' < st.s.size by omega)))
    intro hr
    have hr' : r' = true := by simpa using hr
    subst hr'
    exact binderEq_sem hcongr hmk hs6 htm hsm hrt hrs hfA hfb hfA' hfb' hAq ho6 ho6' hq' rfl
  · exact ok_pure _ hS₁ fun h => absurd h (by decide)

theorem quick_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : QuickOK env U cx (n + 1) := by
  intro c t s st hS hx ht hs
  rw [M.quick.eq_2]
  split
  · rename_i hts; subst hts; exact ok_pure _ hS fun _ _ _ _ _ _ _ _ _ _ _ hw _ => let ⟨_, h⟩ := hw; ⟨_, h⟩
  refine ok_bind _ (ok_node hS) fun x st₁ hS₁ hE₁ hnx => ?_
  refine ok_bind _ (ok_node hS₁) fun y st₂ hS₂ hE₂ hny => ?_
  have hE := hE₁.trans hE₂
  have ht₂ := hE.lt ht
  have hs₂ := hE.lt hs
  have hx₂ := hx.ext hE
  rw [← hE₂.store.nodes _ (hE₁.lt ht)] at hnx
  split
  · exact ok_binderEq ih (IsDefEqU.lam_congr hM) (fun _ _ _ => rfl) (fun hs => Store.lam_parts hs) hS₂ hx₂
      ht₂ hs₂ hnx hny
  · exact ok_binderEq ih (IsDefEqU.forallE_congr hM) (fun _ _ _ => rfl) (fun hs => Store.pi_parts hs) hS₂ hx₂
      ht₂ hs₂ hnx hny
  · rename_i u v
    have htm := Store.tm_node hS₂.store hnx
    have hsm := Store.tm_node hS₂.store hny
    refine ok_pure _ hS₂ fun hr _ _ Γ0 l Γ' _ _ _ _ hΓ hwt hws => ?_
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

theorem infer_succ (hM : MetaK env) (ih : ChecksOK env U cx n) : InferOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.infer.eq_2]
  refine ok_bind _ (ok_leafTy hM hS hx he) fun o st₂ hS₂ hE₂ ho => ?_
  have he₂ := hE₂.lt he
  split
  · rename_i t
    exact ok_pure _ hS₂ (InferQ.of_check (ho t rfl))
  extract_lets fin
  have hfin : ∀ r st', StOK env U st' → st₂.Ext st' → InferQ env U e r st' →
      Ok env U (fin r) st' (InferQ env U e) := by
    intro r st' hS' hE' hq
    simp only [fin]
    refine ok_bind _ (ok_insert_inf hS' (hE'.lt he₂) hq) fun _ st'' hS'' hE'' _ => ?_
    exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.lt he₂))
  refine ok_bind _ (ok_get hS₂) fun a st₃ hS₃ hE₃ ha => ?_
  subst ha
  split
  · rename_i r hr; exact ok_pure _ hS₃ (hS₃.inf hr).2
  refine ok_bind _ (ok_tick hS₃) fun _ st₄ hS₄ hE₄ _ => ?_
  refine ok_bind _ (ok_node hS₄) fun y st₅ hS₅ hE₅ hny => ?_
  have E5 := hE₃.trans (hE₄.trans hE₅)
  have he₅ := E5.lt he₂
  have hx₅ := hx.ext (hE₂.trans E5)
  split
  · refine ok_bind _ (ok_spine hS₅ he₅) fun p st₆ hS₆ hE₆ hp => ?_
    obtain ⟨f, args⟩ := p
    obtain ⟨hf, hargs, htm6, hparts⟩ := hp
    dsimp (config := { zeta := false }) only at hf hargs htm6 hparts ⊢
    have he₆ := hE₆.lt he₅
    have hs6 := hS₆.store
    have hspine : ∀ L, st₆.s.tmApps (st₆.s.tm f L 0) args L 0 = st₆.s.tm e L 0 := fun L => htm6 L 0
    have hpa : ∀ x ∈ args, st₆.s.rng x ≤ st₆.s.rng e ∧ st₆.s.FvFrom x [e] := fun x hx =>
      hparts x (List.mem_cons_of_mem _ hx)
    refine ok_bind _ (ih.infer c f st₆ hS₆ (hx₅.ext hE₆) hf) fun ty st₇ hS₇ hE₇ hty => ?_
    let P : List Nat → Nat × List Nat → St → Prop := fun rem p stA => ∃ k, rem = args.drop k ∧ st₆.Ext stA ∧
      p.1 < stA.s.size ∧ (∀ x ∈ p.2, x ∈ args) ∧ (st₆.s.rng e = 0 → stA.s.rng p.1 ≤ p.2.length ∧
        stA.s.FvFrom p.1 [e] ∧ AppTyQ env U st₆.s e f args k stA.s p.1 p.2)
    have hinit : P args (ty, []) st₇ := by
      refine ⟨0, rfl, hE₇, hty.1, by simp, fun h0 => ?_⟩
      have hrf : st₆.s.rng f = 0 := by have := (hparts f (List.mem_cons_self ..)).1; omega
      have hff : st₆.s.FvFrom f [e] := (hparts f (List.mem_cons_self ..)).2
      have hrf7 : st₇.s.rng f = 0 := by rw [hE₇.store.rng f hf]; exact hrf
      obtain ⟨hrt, hft, -⟩ := hty.2 hrf7
      refine ⟨by simp [hrt], Store.FvFrom.trans1 hft (hff.le hs6 hE₇.store hf (by simpa using he₆)), ?_⟩
      intro Γ0 l Γ' hlen hfe hl hΓ hw
      have hwf : VExpr.WF env U Γ' ((st₆.s.tm f Γ0.length 0).lift' l) := by
        rw [← hspine, Store.tmApps_eq', lift'_foldl_app] at hw
        exact (VExpr.WF.apps_inv hM hΓ hw).1
      have hff7 : st₇.s.Fits Γ0 f := (Store.Fits.le_iff hs6 hE₇.store hf).2 (hfe.sub hs6 hff)
      have h := InferQ.hit hS₇.store hty hrf7 hff7 hl hΓ (by rw [hE₇.store.tm f hf]; exact hwf)
      rw [hE₇.store.tm f hf] at h
      simpa [ManyArgs, Store.tmApps, instSeq] using h
    refine ok_bind _ (ok_forIn P ?step args (ty, []) st₇ hS₇ hinit) fun r st₈ hS₈ hE₈ hr => ?_
    · intro a rem p stA hSA hPA
      obtain ⟨t0, pend⟩ := p
      obtain ⟨k, hk, hEA, hb, hpd, hQ⟩ := hPA
      dsimp only at hb hpd hQ ⊢
      have hrem := (drop_cons_take hk.symm).1
      have ha : a ∈ args := List.mem_of_mem_drop (hk ▸ List.mem_cons_self ..)
      have haA : a < stA.s.size := hEA.lt (hargs a ha)
      refine ok_bind _ (ok_node hSA) fun z stB hSB hEB hz => ?_
      have hsB := hSB.store
      have GB := hEA.trans hEB
      split
      · rename_i A B
        obtain ⟨-, hrt, -, -, hfB, -, hB⟩ := Store.pi_parts hsB hz
        have := hEB.lt hb
        refine ok_pure _ hSB ⟨(B, a :: pend), rfl, k + 1, hrem, GB, by omega, ?_, fun h0 => ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ha
          · exact hpd x hx
        obtain ⟨h1, h2, h3⟩ := hQ h0
        rw [← hEB.store.rng _ hb] at h1
        refine ⟨by simp only [List.length_cons]; omega,
          Store.FvFrom.trans1 hfB (h2.le hSA.store hEB.store hb (by simpa using hEA.lt he₆)), ?_⟩
        exact AppTyQ.pi hM hsB hspine hk.symm (h3.mono hEB.store hb) hz
      · refine ok_bind _ (ok_flushInst hSB (hEB.lt hb) fun x hx => GB.lt (hargs x (hpd x hx)))
          fun j stC hSC hEC hj => ?_
        have GC := GB.trans hEC
        refine ok_bind _ (ih.whnf c j stC hSC (hx₅.ext (hE₆.trans GC)) hj.1) fun ty' stD hSD hED hred => ?_
        refine ok_bind _ (ok_node hSD) fun z2 stE hSE hEE hz2 => ?_
        have GE := GC.trans (hED.trans hEE)
        have hsE := hSE.store
        split
        · rename_i A B
          have FE := hEB.trans (hEC.trans (hED.trans hEE))
          have hz2' : stE.s.nodes[ty']? = some (.pi A B) := hz2
          obtain ⟨-, hrt', -, -, hfB, -, hB⟩ := Store.pi_parts hsE hz2'
          have := hEE.lt hred.1
          refine ok_pure _ hSE ⟨(B, [a]), rfl, k + 1, hrem, GE, by omega, by simpa using ha, fun h0 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hQ h0
          have hjE := hj.mono hSC.store (hED.trans hEE).store ((hEB.trans hEC).lt hb)
            fun x hx => GC.lt (hargs x (hpd x (by simpa using hx)))
          have hrj : stE.s.rng j = 0 := by
            have := hjE.2.2.1; rw [FE.store.rng _ hb] at this; simp at this; omega
          have hfj : stE.s.FvFrom j [e] := by
            refine Store.FvFrom.of_srcs hjE.2.2.2.2 fun y hy => ?_
            rcases List.mem_cons.1 hy with rfl | hy
            · exact h2.le hSA.store FE.store hb (by simpa using hEA.lt he₆)
            · have hy' := hpd y (by simpa using hy)
              have hfy : st₆.s.FvFrom y [e] := (hpa y hy').2
              intro i l A' hr' hn'
              exact hfy.le hs6 (hEA.trans FE).store (hargs y hy') (by simpa using he₆) hr' hn'
          have hredE := hred.ext hSD hEE (hED.lt hj.1)
          obtain ⟨hrt0, hft', -⟩ := hredE.2 hrj
          refine ⟨by simp only [List.length_singleton]; omega, Store.FvFrom.trans1 hfB (Store.FvFrom.trans1 hft' hfj), ?_⟩
          exact AppTyQ.whnf hM GE.store hsE hspine he₆ hs6
            (fun x hx => hargs x (hpd x hx)) hk.symm (h3.mono FE.store hb) hjE hrj hfj hredE hz2'
        · exact ok_throw_bind _ _ _ _
    · obtain ⟨k, hk, hE68, hr1, hr2, hr3⟩ := hr
      have htk : args.take k = args := List.take_of_length_le (List.drop_eq_nil_iff.1 hk.symm)
      refine ok_bind _ (ok_flushInst hS₈ hr1 fun x hx => hE68.lt (hargs x (hr2 x hx))) fun j st₉ hS₉ hE₉ hj => ?_
      have G9 := hE68.trans hE₉
      refine hfin j st₉ hS₉ (E5.trans (hE₆.trans G9)) ⟨hj.1, fun he0 => ?_⟩
      have hle := G9.store
      rw [hle.rng _ he₆] at he0
      obtain ⟨h1, h2, h3⟩ := hr3 he0
      have hrj : st₉.s.rng j = 0 := by
        have := hj.2.2.1; rw [hE₉.store.rng _ hr1] at this; simp at this; omega
      refine ⟨hrj, Store.FvFrom.of_srcs hj.2.2.2.2 fun y hy => ?_, fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact h2.le hS₈.store hE₉.store hr1 (by simpa using hE68.lt he₆)
        · have hy' := hr2 y (by simpa using hy)
          have hfy : st₆.s.FvFrom y [e] := (hpa y hy').2
          intro i l A' hr' hn'
          exact hfy.le hs6 hle (hargs y hy') (by simpa using he₆) hr' hn'
      rw [hle.lvl _ he₆] at hlen
      rw [Store.Fits.le_iff hs6 hle he₆] at hf
      rw [hle.tm _ he₆] at hw ⊢
      have h := h3 Γ0 l Γ' hlen hf hl hΓ hw
      rw [htk, hspine] at h
      rw [hj.2.1, ManyArgs.le hle (fun x hx => hargs x (hr2 x (by simpa using hx))), hE₉.store.tm _ hr1]
      simpa using h
  · rename_i A b
    obtain ⟨-, -, hle5, -, -, hA, hb⟩ := Store.lam_parts hS₅.store hny
    refine ok_bind _ (ok_lvlOf hS₅) fun d st₆ hS₆ hE₆ hd => ?_
    subst hd
    have hA5 : A < st₅.s.size := by omega
    have hb5 : b < st₅.s.size := by omega
    refine ok_bind _ (ok_open hS₆ (hE₆.lt hb5) (hE₆.lt hA5) (by rw [hE₆.store.lvl b hb5, hE₆.store.lvl e he₅]; omega)
      (by rw [hE₆.store.lvl A hA5, hE₆.store.lvl e he₅]; omega)) fun o st₇ hS₇ hE₇ ho => ?_
    refine ok_bind _ (ih.infer c o st₇ hS₇ (hx₅.ext (hE₆.trans hE₇)) ho.1) fun T st₈ hS₈ hE₈ hT => ?_
    refine ok_bind _ (ok_absAt hS₈ hT.1) fun j st₉ hS₉ hE₉ hj => ?_
    have F9 := hE₆.trans (hE₇.trans (hE₈.trans hE₉))
    refine ok_bind _ (ok_internN hS₉ (x := .pi A j) ⟨F9.lt hA5, hj.1⟩) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
    have F10 := F9.trans hE₁₀
    refine hfin r st₁₀ hS₁₀ (E5.trans F10) ⟨hr.1, fun he0 => ?_⟩
    have hs := hS₁₀.store
    have hle := F10.store
    have hnr : st₁₀.s.nodes[r]? = some (.pi A j) := hr.2.2
    have hne : st₁₀.s.nodes[e]? = some (.lam A b) := by rw [hle.nodes _ he₅]; exact hny
    obtain ⟨htm, hre, hlte, hfA, hfb, -⟩ := Store.lam_parts hs hne
    obtain ⟨hrm, hrr, -, -, -, -⟩ := Store.pi_parts hs hnr
    have hd : st₆.s.lvl e = st₁₀.s.lvl e := ((hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))).store.lvl e (hE₆.lt he₅)).symm
    have ho10 := ho.mono hS₇.store (hE₈.trans (hE₉.trans hE₁₀)).store ((hE₆.trans hE₇).lt hb5)
      ((hE₆.trans hE₇).lt hA5)
    rw [hd] at ho10
    have hT10 := hT.ext hS₈ (hE₉.trans hE₁₀) (hE₈.lt ho.1)
    have hj10 := hj.mono hS₉.store hE₁₀.store (hE₉.lt hT.1)
    rw [hd] at hj10
    have ⟨_, hlo, hro, hfo, _⟩ := ho10
    obtain ⟨hro, hto⟩ := hro (by omega)
    obtain ⟨hrT, hfT, hqT⟩ := hT10.2 hro
    obtain ⟨-, htj, hlj, hrj, hfj⟩ := hj10
    have hfj' : st₁₀.s.FvFrom j [e] := by
      have h1 : st₁₀.s.FvFrom j [b, A] := OpenQ.from_abs hs ho10 hfT hfj hlj
      intro i l A' hr' hn'
      obtain ⟨y, hy, k, hk, hkn⟩ := h1 hr' hn'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hfb hk hkn
      · exact hfA hk hkn
    refine ⟨by omega, Store.FvFrom.of_pi hnr hfA hfj', fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
    rw [htm] at hw
    rw [htm, hrm]
    simp only [VExpr.lift'] at hw ⊢
    obtain ⟨⟨u, hAu⟩, hbw⟩ := hw.lam_inv hM.ordered hΓ
    have F := hfo Γ0 hlen (hf.sub hs hfb) (hf.sub hs hfA)
    have hl' : Ctx.Lift' (.cons l) (st₁₀.s.tm A (st₁₀.s.lvl e) 0 :: Γ0)
        ((st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') := by rw [← hlen]; exact .cons hl
    have h := InferQ.hit hs hT10 hro F hl' ⟨hΓ, u, hAu⟩
    simp only [List.length_cons] at h
    rw [hlen, hto, ← htj, ← hlen] at h
    exact .lamDF hAu (h hbw)
  · rename_i A B
    obtain ⟨-, -, hle5, -, -, hA, hB⟩ := Store.pi_parts hS₅.store hny
    have hA5 : A < st₅.s.size := by omega
    have hB5 : B < st₅.s.size := by omega
    refine ok_bind _ (ih.sortOf c A st₅ hS₅ hx₅ hA5) fun u st₆ hS₆ hE₆ hu => ?_
    refine ok_bind _ (ok_lvlOf hS₆) fun d st₇ hS₇ hE₇ hd => ?_
    subst hd
    have F7 := hE₆.trans hE₇
    have hl7 : st₇.s.lvl e = st₅.s.lvl e := by rw [hE₇.store.lvl e (hE₆.lt he₅), hE₆.store.lvl e he₅]
    have hB7 : st₇.s.lvl B ≤ st₇.s.lvl e := by rw [hl7, F7.store.lvl B hB5]; omega
    have hA7 : st₇.s.lvl A ≤ st₇.s.lvl e := by rw [hl7, F7.store.lvl A hA5]; omega
    refine ok_bind _ (ok_open hS₇ (F7.lt hB5) (F7.lt hA5) hB7 hA7) fun o st₈ hS₈ hE₈ ho => ?_
    refine ok_bind _ (ih.sortOf c o st₈ hS₈ (hx₅.ext (F7.trans hE₈)) ho.1) fun v st₉ hS₉ hE₉ hv => ?_
    refine ok_bind _ (ok_internN hS₉ (x := .sort (u.imax v)) trivial) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
    have F10 := F7.trans (hE₈.trans (hE₉.trans hE₁₀))
    refine hfin r st₁₀ hS₁₀ (E5.trans F10) ⟨hr.1, fun he0 => ?_⟩
    have hs := hS₁₀.store
    have hle := F10.store
    have hnr : st₁₀.s.nodes[r]? = some (.sort (SpecK.NatOps.lnorm (u.imax v))) := hr.2.2
    have hne : st₁₀.s.nodes[e]? = some (.pi A B) := by rw [hle.nodes _ he₅]; exact hny
    obtain ⟨htm, hre, hlte, hfA, hfB, -⟩ := Store.pi_parts hs hne
    have hd : st₇.s.lvl e = st₁₀.s.lvl e := ((hE₈.trans (hE₉.trans hE₁₀)).store.lvl e (F7.lt he₅)).symm
    have ho10 := ho.mono hS₈.store (hE₉.trans hE₁₀).store ((F7.trans hE₈).lt hB5) ((F7.trans hE₈).lt hA5)
    rw [hd] at ho10
    have hu10 := hu.ext hS₆ (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))) (hE₆.lt hA5)
    have hv10 := hv.ext hS₉ hE₁₀ (hE₉.lt ho.1)
    have ⟨_, hlo, hro, hfo, _⟩ := ho10
    obtain ⟨hro, hto⟩ := hro (by omega)
    refine ⟨by rw [hs.r_eq r _ hnr]; rfl, Store.FvFrom.of_sort hnr, fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
    rw [htm] at hw
    rw [htm, Store.tm_node hs hnr]
    simp only [VExpr.lift', Node.denote] at hw ⊢
    obtain ⟨_, hw⟩ := hw
    obtain ⟨hAt, hBt⟩ := VEnv.HasType.forallE_inv hM.ordered hw
    have hrA : st₁₀.s.rng A = 0 := by omega
    have hAu := SortOfQ.hit hs hu10 hrA (hf.sub hs hfA) hl hΓ (let ⟨_, h⟩ := hAt; ⟨_, h⟩)
    have F := hfo Γ0 hlen (hf.sub hs hfB) (hf.sub hs hfA)
    have hl' : Ctx.Lift' (.cons l) (st₁₀.s.tm A (st₁₀.s.lvl e) 0 :: Γ0)
        ((st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') := by rw [← hlen]; exact .cons hl
    have h := SortOfQ.hit hs hv10 hro F hl' ⟨hΓ, hAt⟩
    simp only [List.length_cons] at h
    rw [hlen, hto, ← hlen] at h
    have hBv := h (let ⟨_, h⟩ := hBt; ⟨_, h⟩)
    have hu' : u.WF U := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hAu; VEnv.HasType.sort_inv hM.ordered h
    have hv' : v.WF U := by
      obtain ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered (Γ := (st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') ⟨hΓ, hAt⟩ hBv
      exact VEnv.HasType.sort_inv hM.ordered h
    exact .defeqDF (.sortDF (l := u.imax v) ⟨hu', hv'⟩ (lnorm_wf (l := u.imax v) ⟨hu', hv'⟩) (equiv_lnorm _))
      (.forallEDF hAu hBv)
  · exact ok_throw _ _ _

theorem Store.app_parts {s : Store} (hs : s.Inv) {t f a : Nat} (h : s.nodes[t]? = some (.app f a)) :
    (∀ L k, s.tm t L k = .app (s.tm f L k) (s.tm a L k)) ∧ s.rng t = max (s.rng f) (s.rng a) ∧
      s.lvl t = max (s.lvl f) (s.lvl a) ∧ s.FvFrom f [t] ∧ s.FvFrom a [t] ∧ f < t ∧ a < t :=
  ⟨fun L k => Store.tm_node hs h L k, hs.r_eq t _ h, hs.lv_eq t _ h,
    Store.FvFrom.of_reach (.appF h (.refl _)), Store.FvFrom.of_reach (.appA h (.refl _)),
    (hs.node t _ h).1.1, (hs.node t _ h).1.2⟩

theorem CheckSortQ.hit {st : St} (hs : st.s.Inv) {e : Nat} {u : VLevel} (hq : CheckSortQ env U e u st)
    (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 e)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U)) (hw : LevelsWF U (st.s.tm e Γ1.length 0)) :
    env.HasType U Γ' ((st.s.tm e Γ1.length 0).lift' l) (.sort u) := by
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl e)).length = st.s.lvl e := by
    simp only [List.length_drop]; have := hf.1; omega
  have hw' : LevelsWF U (st.s.tm e (st.s.lvl e) 0) := by
    have h2 := Store.tm_weak hs (Γ1.length - st.s.lvl e) e (st.s.lvl e) 0 (Nat.le_refl _) (by omega)
    rw [Nat.add_sub_cancel' hf.1] at h2
    rw [h2] at hw; exact (levelsWF_liftN _ _ _).1 hw
  have h := hq hre _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm e (Nat.le_refl _) hre] at h
  exact h hw'

theorem check_succ (hM : MetaK env) (hI : ProjInj env cx) (ih : ∀ cx', ProjInj env cx' → ChecksOK env U cx' n) :
    CheckOK env U cx (n + 1) := by
  intro c e st hS hx he
  rw [M.check.eq_2]
  refine ok_bind _ (ok_leafTy hM hS hx he) fun o st₂ hS₂ hE₂ ho => ?_
  have he₂ := hE₂.lt he
  split
  · rename_i t
    exact ok_pure _ hS₂ (ho t rfl)
  extract_lets fin
  have hfin : ∀ r st', StOK env U st' → st₂.Ext st' → CheckQ env U e r st' →
      Ok env U (fin r) st' (CheckQ env U e) := by
    intro r st' hS' hE' hq
    simp only [fin]
    refine ok_bind _ (ok_insert_chk hS' (hE'.lt he₂) hq) fun _ st'' hS'' hE'' _ => ?_
    exact ok_pure _ hS'' (hq.ext hS' hE'' (hE'.lt he₂))
  refine ok_bind _ (ok_get hS₂) fun a st₃ hS₃ hE₃ ha => ?_
  subst ha
  split
  · rename_i r hr; exact ok_pure _ hS₃ (hS₃.chk hr).2
  refine ok_bind _ (ok_tick hS₃) fun _ st₄₀ hS₄₀ hE₄₀ _ => ?_
  have E40 := hE₃.trans hE₄₀
  refine ok_bind _ ((ih cx hI).checkProj c e st₄₀ hS₄₀ (hx.ext (hE₂.trans E40)) (E40.lt he₂))
    fun o st₄ hS₄ hE₄ ho => ?_
  refine ok_bind _ (ok_node hS₄) fun y st₅ hS₅ hE₅ hny => ?_
  have E5 := E40.trans (hE₄.trans hE₅)
  have he₅ := E5.lt he₂
  have hx₅ := hx.ext (hE₂.trans E5)
  split
  · rename_i T
    exact hfin T st₅ hS₅ E5 ((ho T rfl).ext hS₄ hE₅ ((E40.trans hE₄).lt he₂))
  · rename_i f a
    obtain ⟨-, -, -, -, -, hf5, ha5⟩ := Store.app_parts hS₅.store hny
    have hf5 : f < st₅.s.size := by omega
    have ha5 : a < st₅.s.size := by omega
    refine ok_bind _ ((ih cx hI).check c f st₅ hS₅ hx₅ hf5) fun fT st₆ hS₆ hE₆ hfT => ?_
    extract_lets jp
    have hjp : ∀ fT' st₇, StOK env U st₇ → st₆.Ext st₇ → RedQ env U fT fT' st₇ →
        Ok env U (jp fT') st₇ (CheckQ env U e) := by
      intro fT' st₇ hS₇ hE₇ hred
      simp only [jp]
      refine ok_bind _ (ok_node hS₇) fun z st₈ hS₈ hE₈ hz => ?_
      split
      · rename_i A B
        have F8 := hE₆.trans (hE₇.trans hE₈)
        obtain ⟨-, -, -, -, -, hAf, hBf⟩ := Store.pi_parts hS₈.store hz
        have hfT8 : fT' < st₈.s.size := hE₈.lt hred.1
        have hA8 : A < st₈.s.size := by omega
        have hB8 : B < st₈.s.size := by omega
        refine ok_bind _ ((ih cx hI).check c a st₈ hS₈ (hx₅.ext F8) (F8.lt ha5)) fun aT st₉ hS₉ hE₉ haT => ?_
        refine ok_bind _ (ok_isEagerReduce hS₉ (hE₉.lt (F8.lt ha5))) fun ea st₁₀ hS₁₀ hE₁₀ _ => ?_
        have F10 := F8.trans (hE₉.trans hE₁₀)
        have hxA : CxOK env (if ea = true then { cx with eager := true } else cx) st₁₀ := by
          split
          · exact (hx₅.ext F10).eager
          · exact hx₅.ext F10
        refine ok_bind _ ((ih _ (by split <;> exact hI)).defeq c A aT st₁₀ hS₁₀ hxA
          ((hE₉.trans hE₁₀).lt hA8) (hE₁₀.lt haT.1)) fun b st₁₁ hS₁₁ hE₁₁ hb => ?_
        split
        · rename_i hbt
          have M11 : st₈.Ext st₁₁ := hE₉.trans (hE₁₀.trans hE₁₁)
          refine ok_bind _ (ok_inst hS₁₁ (M11.lt hB8) ((F8.trans M11).lt ha5)) fun j st₁₂ hS₁₂ hE₁₂ hj => ?_
          have M12 := M11.trans hE₁₂
          have G6 := hE₇.trans (hE₈.trans M12)
          refine hfin j st₁₂ hS₁₂ (E5.trans (hE₆.trans G6)) ⟨hj.1, fun he0 => ?_⟩
          have hs := hS₁₂.store
          have hle := (hE₆.trans G6).store
          have hfT' := hfT.ext hS₆ G6 (hE₆.lt hf5)
          have hred' := hred.ext hS₇ (hE₈.trans M12) (hE₇.lt hfT.1)
          have haT' := haT.ext hS₉ (hE₁₀.trans (hE₁₁.trans hE₁₂)) (hE₉.lt (F8.lt ha5))
          have hb' := hb.ext hS₁₁ hE₁₂ ((hE₉.trans (hE₁₀.trans hE₁₁)).lt hA8) ((hE₁₀.trans hE₁₁).lt haT.1)
          have hz' : st₁₂.s.nodes[fT']? = some (.pi A B) := by rw [M12.store.nodes _ hfT8]; exact hz
          have hne : st₁₂.s.nodes[e]? = some (.app f a) := by rw [hle.nodes _ he₅]; exact hny
          obtain ⟨htm, hre, -, hfe, hae, -⟩ := Store.app_parts hs hne
          obtain ⟨htp, hrp, -, hAp, hBp, -⟩ := Store.pi_parts hs hz'
          obtain ⟨hrfT, hffT, -⟩ := hfT'.2 (by omega)
          obtain ⟨hrfT', hffT', -⟩ := hred'.2 hrfT
          obtain ⟨hraT, hfaT, -⟩ := haT'.2 (by omega)
          have hBe : st₁₂.s.FvFrom B [e] :=
            Store.FvFrom.trans1 hBp (Store.FvFrom.trans1 hffT' (Store.FvFrom.trans1 hffT hfe))
          have hAe : st₁₂.s.FvFrom A [e] :=
            Store.FvFrom.trans1 hAp (Store.FvFrom.trans1 hffT' (Store.FvFrom.trans1 hffT hfe))
          obtain ⟨-, hjt, hjr, -, hjf⟩ := hj
          refine ⟨by omega, Store.FvFrom.of_srcs hjf fun y hy => ?_, fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hBe
            · exact hae
          rw [htm] at hw
          rw [htm, hjt, VExpr.lift'_inst_hi]
          simp only [VExpr.lift']
          have hfty := CheckQ.hit hs hfT' (by omega) (hf.sub hs hfe) hl hΓ hw.1
          have hfpi : env.HasType U Γ' ((st₁₂.s.tm f Γ0.length 0).lift' l)
              (.forallE ((st₁₂.s.tm A Γ0.length 0).lift' l) ((st₁₂.s.tm B Γ0.length 1).lift' (.cons l))) := by
            refine hasType_of_red hM hΓ hfty fun hwT => ?_
            have h := RedQ.hit hs hred' hrfT (hf.sub hs (Store.FvFrom.trans1 hffT hfe)) hl hΓ hwT
            rw [htp] at h
            exact h
          have haTy := CheckQ.hit hs haT' (by omega) (hf.sub hs hae) hl hΓ hw.2
          obtain ⟨_, hwp⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hfpi
          obtain ⟨hAt, -⟩ := VEnv.HasType.forallE_inv hM.ordered hwp
          have haTt := VEnv.IsDefEq.isType hM.ordered hΓ haTy
          subst hbt
          have heq := EqQ.hit hs hb' (by omega) hraT (hf.sub hs hAe)
            (hf.sub hs (Store.FvFrom.trans1 hfaT hae)) hl hΓ
            (let ⟨_, h⟩ := hAt; ⟨_, h⟩) (let ⟨_, h⟩ := haTt; ⟨_, h⟩)
          obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hΓ hAt heq
          exact .appDF hfpi (.defeqDF hd.symm haTy)
        · exact ok_bind _ (ok_headName hS₁₁) fun _ _ h1 _ _ => ok_bind _ (ok_headName h1) fun _ _ h2 _ _ =>
            ok_bind _ (ok_headName h2) fun _ _ _ _ _ => ok_throw_bind _ _ _ _
      · exact ok_bind _ (ok_headName hS₈) fun _ _ _ _ _ => ok_throw_bind _ _ _ _
    refine ok_bind _ (ok_node hS₆) fun z stB hSB hEB hz => ?_
    split
    · exact hjp fT stB hSB hEB (RedQ.refl (env := env) (U := U) (hEB.lt hfT.1))
    · exact ok_bind _ ((ih cx hI).whnf c fT stB hSB (hx₅.ext (hE₆.trans hEB)) (hEB.lt hfT.1))
        fun fT' stC hSC hEC hred => hjp fT' stC hSC (hEB.trans hEC) hred
  · rename_i A b
    obtain ⟨-, -, hle5, -, -, hA, hb⟩ := Store.lam_parts hS₅.store hny
    have hA5 : A < st₅.s.size := by omega
    have hb5 : b < st₅.s.size := by omega
    refine ok_bind _ ((ih cx hI).checkSort c A st₅ hS₅ hx₅ hA5) fun u stU hSU hEU hu => ?_
    refine ok_bind _ (ok_lvlOf hSU) fun d st₆ hS₆ hE₆' hd => ?_
    subst hd
    have hE₆ := hEU.trans hE₆'
    refine ok_bind _ (ok_open hS₆ (hE₆.lt hb5) (hE₆.lt hA5) (by rw [hE₆.store.lvl b hb5, hE₆.store.lvl e he₅]; omega)
      (by rw [hE₆.store.lvl A hA5, hE₆.store.lvl e he₅]; omega)) fun o st₇ hS₇ hE₇ ho => ?_
    refine ok_bind _ ((ih cx hI).check c o st₇ hS₇ (hx₅.ext (hE₆.trans hE₇)) ho.1) fun T st₈ hS₈ hE₈ hT => ?_
    refine ok_bind _ (ok_absAt hS₈ hT.1) fun j st₉ hS₉ hE₉ hj => ?_
    have F9 := hE₆.trans (hE₇.trans (hE₈.trans hE₉))
    refine ok_bind _ (ok_internN hS₉ (x := .pi A j) ⟨F9.lt hA5, hj.1⟩) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
    have F10 := F9.trans hE₁₀
    refine hfin r st₁₀ hS₁₀ (E5.trans F10) ⟨hr.1, fun he0 => ?_⟩
    have hs := hS₁₀.store
    have hle := F10.store
    have hnr : st₁₀.s.nodes[r]? = some (.pi A j) := hr.2.2
    have hne : st₁₀.s.nodes[e]? = some (.lam A b) := by rw [hle.nodes _ he₅]; exact hny
    obtain ⟨htm, hre, hlte, hfA, hfb, -⟩ := Store.lam_parts hs hne
    obtain ⟨hrm, hrr, -, -, -, -⟩ := Store.pi_parts hs hnr
    have hd : st₆.s.lvl e = st₁₀.s.lvl e := ((hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))).store.lvl e (hE₆.lt he₅)).symm
    have ho10 := ho.mono hS₇.store (hE₈.trans (hE₉.trans hE₁₀)).store ((hE₆.trans hE₇).lt hb5)
      ((hE₆.trans hE₇).lt hA5)
    rw [hd] at ho10
    have hT10 := hT.ext hS₈ (hE₉.trans hE₁₀) (hE₈.lt ho.1)
    have hj10 := hj.mono hS₉.store hE₁₀.store (hE₉.lt hT.1)
    rw [hd] at hj10
    have hu10 := hu.ext hSU (hE₆'.trans (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀)))) (hEU.lt hA5)
    have ⟨_, hlo, hro, hfo, _⟩ := ho10
    obtain ⟨hro, hto⟩ := hro (by omega)
    obtain ⟨hrT, hfT, hqT⟩ := hT10.2 hro
    obtain ⟨-, htj, hlj, hrj, hfj⟩ := hj10
    have hfj' : st₁₀.s.FvFrom j [e] := by
      have h1 : st₁₀.s.FvFrom j [b, A] := OpenQ.from_abs hs ho10 hfT hfj hlj
      intro i l A' hr' hn'
      obtain ⟨y, hy, k, hk, hkn⟩ := h1 hr' hn'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hfb hk hkn
      · exact hfA hk hkn
    refine ⟨by omega, Store.FvFrom.of_pi hnr hfA hfj', fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
    rw [htm] at hw
    rw [htm, hrm]
    simp only [VExpr.lift']
    have hAu := CheckSortQ.hit hs hu10 (by omega) (hf.sub hs hfA) hl hΓ hw.1
    have F := hfo Γ0 hlen (hf.sub hs hfb) (hf.sub hs hfA)
    have hl' : Ctx.Lift' (.cons l) (st₁₀.s.tm A (st₁₀.s.lvl e) 0 :: Γ0)
        ((st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') := by rw [← hlen]; exact .cons hl
    have h := CheckQ.hit hs hT10 hro F hl' ⟨hΓ, _, hAu⟩
    simp only [List.length_cons] at h
    rw [hlen, hto, ← htj, ← hlen] at h
    exact .lamDF hAu (h hw.2)
  · rename_i A B
    obtain ⟨-, -, hle5, -, -, hA, hB⟩ := Store.pi_parts hS₅.store hny
    have hA5 : A < st₅.s.size := by omega
    have hB5 : B < st₅.s.size := by omega
    refine ok_bind _ ((ih cx hI).checkSort c A st₅ hS₅ hx₅ hA5) fun u st₆ hS₆ hE₆ hu => ?_
    refine ok_bind _ (ok_lvlOf hS₆) fun d st₇ hS₇ hE₇ hd => ?_
    subst hd
    have F7 := hE₆.trans hE₇
    have hl7 : st₇.s.lvl e = st₅.s.lvl e := by rw [hE₇.store.lvl e (hE₆.lt he₅), hE₆.store.lvl e he₅]
    have hB7 : st₇.s.lvl B ≤ st₇.s.lvl e := by rw [hl7, F7.store.lvl B hB5]; omega
    have hA7 : st₇.s.lvl A ≤ st₇.s.lvl e := by rw [hl7, F7.store.lvl A hA5]; omega
    refine ok_bind _ (ok_open hS₇ (F7.lt hB5) (F7.lt hA5) hB7 hA7) fun o st₈ hS₈ hE₈ ho => ?_
    refine ok_bind _ ((ih cx hI).checkSort c o st₈ hS₈ (hx₅.ext (F7.trans hE₈)) ho.1) fun v st₉ hS₉ hE₉ hv => ?_
    refine ok_bind _ (ok_internN hS₉ (x := .sort (u.imax v)) trivial) fun r st₁₀ hS₁₀ hE₁₀ hr => ?_
    have F10 := F7.trans (hE₈.trans (hE₉.trans hE₁₀))
    refine hfin r st₁₀ hS₁₀ (E5.trans F10) ⟨hr.1, fun he0 => ?_⟩
    have hs := hS₁₀.store
    have hle := F10.store
    have hnr : st₁₀.s.nodes[r]? = some (.sort (SpecK.NatOps.lnorm (u.imax v))) := hr.2.2
    have hne : st₁₀.s.nodes[e]? = some (.pi A B) := by rw [hle.nodes _ he₅]; exact hny
    obtain ⟨htm, hre, hlte, hfA, hfB, -⟩ := Store.pi_parts hs hne
    have hd : st₇.s.lvl e = st₁₀.s.lvl e := ((hE₈.trans (hE₉.trans hE₁₀)).store.lvl e (F7.lt he₅)).symm
    have ho10 := ho.mono hS₈.store (hE₉.trans hE₁₀).store ((F7.trans hE₈).lt hB5) ((F7.trans hE₈).lt hA5)
    rw [hd] at ho10
    have hu10 := hu.ext hS₆ (hE₇.trans (hE₈.trans (hE₉.trans hE₁₀))) (hE₆.lt hA5)
    have hv10 := hv.ext hS₉ hE₁₀ (hE₉.lt ho.1)
    have ⟨_, hlo, hro, hfo, _⟩ := ho10
    obtain ⟨hro, hto⟩ := hro (by omega)
    refine ⟨by rw [hs.r_eq r _ hnr]; rfl, Store.FvFrom.of_sort hnr, fun Γ0 l Γ' hlen hf hl hΓ hw => ?_⟩
    rw [htm] at hw
    rw [htm, Store.tm_node hs hnr]
    simp only [VExpr.lift', Node.denote]
    have hAu := CheckSortQ.hit hs hu10 (by omega) (hf.sub hs hfA) hl hΓ hw.1
    have F := hfo Γ0 hlen (hf.sub hs hfB) (hf.sub hs hfA)
    have hl' : Ctx.Lift' (.cons l) (st₁₀.s.tm A (st₁₀.s.lvl e) 0 :: Γ0)
        ((st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') := by rw [← hlen]; exact .cons hl
    have h := CheckSortQ.hit hs hv10 hro F hl' ⟨hΓ, _, hAu⟩
    simp only [List.length_cons] at h
    rw [hlen, hto, ← hlen] at h
    have hBv := h hw.2
    have hu' : u.WF U := let ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered hΓ hAu; VEnv.HasType.sort_inv hM.ordered h
    have hv' : v.WF U := by
      obtain ⟨_, h⟩ := VEnv.IsDefEq.isType hM.ordered (Γ := (st₁₀.s.tm A Γ0.length 0).lift' l :: Γ') ⟨hΓ, _, hAu⟩ hBv
      exact VEnv.HasType.sort_inv hM.ordered h
    exact .defeqDF (.sortDF (l := u.imax v) ⟨hu', hv'⟩ (lnorm_wf (l := u.imax v) ⟨hu', hv'⟩) (equiv_lnorm _))
      (.forallEDF hAu hBv)
  · exact ok_throw _ _ _

end

end Sgcheck.U
