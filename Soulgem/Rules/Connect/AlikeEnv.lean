module

public import Soulgem.Rules.Connect.Alike

/-! The environments of two alike blocks judge the same. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Inj (J)

variable {o : Bool}

theorem tyIn {H : Name → Nat} {V : LeanRules.Env} {c : Name} (h : IsTyCon V c) : ∃ T, Inj.TyIn H V T ∧ T.name = c := by
  rcases h with ⟨B, hB, f, hf, rfl⟩ | ⟨q, hq, rfl⟩
  · exact ⟨_, .inl ⟨B, hB, f, hf, rfl⟩, rfl⟩
  · exact ⟨_, .inr ⟨q, hq, rfl⟩, rfl⟩

/-- Function types that end in sorts have equal binders and equal sorts. -/
theorem pis_sorts {X : Inj.Sig} {Con : Inj.TyD → Prop} (R : TE.Ready X Con) {n : Nat} {l l' : Level} : ∀ {Δ Δ' : Tele} {Γ : Ctx} {k : Level}, Inj.CtxOK X n Γ →
    J X n Γ (pis Δ (.sort l)) (pis Δ' (.sort l')) (.sort k) → NTel X n Γ Δ Δ' ∧ LevelsEquiv [l] [l']
  | [], [], _, _, hΓ, e => ⟨⟨rfl, nofun⟩, R.inj.sort hΓ e⟩
  | [], _ :: _, _, _, hΓ, e => (R.inj.pi_sort hΓ (.symmS e)).elim
  | _ :: _, [], _, _, hΓ, e => (R.inj.pi_sort hΓ e).elim
  | A :: Δ, A' :: Δ', Γ, _, hΓ, e => by
    obtain ⟨⟨_, e1⟩, _, e2⟩ := R.inj.pi hΓ e
    obtain ⟨⟨h1, h2⟩, h3⟩ := pis_sorts R (Δ := Δ) (Δ' := Δ') (Γ := A :: Γ) ⟨⟨_, (e1.regular R.cl hΓ).2.1⟩, hΓ⟩ e2
    refine ⟨⟨congrArg (· + 1) h1, fun i B B' hB hB' => ?_⟩, h3⟩
    cases i with
    | zero => cases hB; cases hB'; exact .conv ⟨_, e1⟩
    | succ i => simpa using h2 i B B' hB hB'

theorem sorts_alike {V : LeanRules.Env} (hV : Env.WF o V) {n : Nat} {Γ : Ctx} (hΓ : CtxOK V n Γ) {Δ Δ' : Tele} {l l' : Level} (h : DefEq V n Γ (pis Δ (.sort l)) (pis Δ' (.sort l')))
    (ht : IsType V n Γ (pis Δ (.sort l))) : Δ.length = Δ'.length ∧ LevelsEquiv [l] [l'] := by
  obtain ⟨H, hS, hT, hK⟩ := _root_.Main.data hV
  obtain ⟨m, hm⟩ := _root_.Main.eqv_large hS hT hΓ h ht.choose_spec
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  obtain ⟨h3, h4⟩ := pis_sorts (Inj.ready hS hT) h1 h2
  exact ⟨h3.1, h4⟩

theorem recs_pts {P : Nat × Tele × Nat × List Term → Nat × Tele × Nat × List Term → Prop} : ∀ {l l' : List Field} {q : Nat}, l.length = l'.length →
    (∀ (p : Nat) a a', l[p]? = some a → l'[p]? = some a' → a.recur = none ∧ a'.recur = none ∨ ∃ x x', a.recur = some x ∧ a'.recur = some x' ∧ P (q + p, x) (q + p, x')) →
    Pts P ((l.zipIdx q).filterMap fun (a, p) => a.recur.map (p, ·)) ((l'.zipIdx q).filterMap fun (a, p) => a.recur.map (p, ·))
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | a :: l, a' :: l', q, h, h1 => by
    have ih := recs_pts (P := P) (l := l) (l' := l') (q := q + 1) (Nat.succ.inj h) fun p b b' hb hb' => by
      have := h1 (p + 1) b b' hb hb'
      rwa [show q + (p + 1) = q + 1 + p by omega] at this
    simp only [List.zipIdx_cons, List.filterMap_cons]
    rcases h1 0 a a' rfl rfl with ⟨e, e'⟩ | ⟨x, x', e, e', h2⟩
    · simpa only [e, e', Option.map_none] using ih
    · simp only [e, e', Option.map_some]; exact .cons h2 ih

theorem at_apps {f : Family} {B : Block} {a : Name} : ∃ ls Ds, f.at B a = apps (.const a ls) Ds := by
  unfold Family.at; split <;> exact ⟨_, _, rfl⟩

/-- Every family is a declared type at arguments. -/
theorem fam_tycon {E V : LeanRules.Env} {B : Block} (hB : Block.OK o E B) (hs : ∀ d ∈ E, d ∈ V) (hV : .induct B ∈ V) (hE : Env.WF o E) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    IsTyCon V f.name := by
  by_cases hp : j < B.own.length
  · replace hf : (B.own ++ B.nested)[j]? = some f := hf
    rw [List.getElem?_append_left hp] at hf
    exact .inl ⟨B, hV, f, List.mem_of_getElem? hf, rfl⟩
  · replace hf : (B.own ++ B.nested)[j]? = some f := hf
    rw [List.getElem?_append_right (by omega)] at hf
    obtain ⟨ls, Ds, B₀, g, ho, h1⟩ := hB.nested _ f hf
    obtain ⟨_, _, _, h2⟩ := wf_ok hE h1.outer.1
    exact .inl ⟨B₀, hs _ h1.outer.1, g, h1.outer.2, (inst_own (h2.own g h1.outer.2) ho h1.inst).1.symm⟩

section
variable {E : LeanRules.Env} {B B' : Block} (A : Alike E B B') (hV : Env.WF o (.induct B :: E)) (hB' : Forms E B')
include A hV hB'

theorem blockNear_large {H : Name → Nat} (hS : TE.Steps H (.induct B :: E)) (hT : TE.TypedEnv H (.induct B :: E)) (hK : TE.Keys H (.induct B :: E)) :
    Large fun m => BlockNear (TE.sg H (m + 2) (.induct B :: E)) B B' := by
  obtain ⟨hE, hB⟩ : Env.WF o E ∧ Block.OK o E B := by cases hV with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K, R, I⟩ := whole _ hV
  have s : Sub E (.induct B :: E) := Sub.of fun d hd => .tail _ hd
  have hm : .induct B ∈ (.induct B :: E : LeanRules.Env) := .head _
  have hu := recUnivs_le (B := B)
  have hP : CtxOK (.induct B :: E) B.univs B.params.reverse := by
    have := isTele_ctx .nil (tele_up s hB.params); rwa [List.append_nil] at this
  have lsc {Γ : Ctx} {t T : Term} (hΓ : CtxOK (.induct B :: E) B.univs Γ) (h : HasType (.induct B :: E) B.univs Γ t T) : t.LScoped B.recUnivs :=
    Port.LScoped_mono (hasType_cnt K.levels (ctxOK_cnt K.levels hΓ) h).1.scoped hu
  have fams : Large fun m => ∀ (j : Nat) f, B.fams[j]? = some f → ∀ f', B'.fams[j]? = some f' → FamNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B B' f f' := by
    refine Large.all_getElem? (P := fun j f m => ∀ f', B'.fams[j]? = some f' → FamNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B B' f f') fun j f hf => ?_
    obtain ⟨f', hf'⟩ : ∃ f', B'.fams[j]? = some f' := ⟨_, List.getElem?_eq_getElem (A.fams.1 ▸ (List.getElem?_eq_some_iff.1 hf).1)⟩
    have F := A.fams.2 j f f' hf hf'
    have hty : IsType (.induct B :: E) B.univs B.params.reverse (B.famType f) :=
      isType_pis (tele_up s (hB.indices f (List.mem_of_getElem? hf))) ⟨_, .sort hB.level⟩
    have h1 : Large fun m => NTel (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B.params.reverse f.indices f'.indices := by
      obtain ⟨l, hl⟩ := hty
      refine (_root_.Main.eqv_large hS hT (ctxOK_univs K.levels hu hP) (defEq_univs K.levels hu (ctxOK_cnt K.levels hP) (defEq_mono s F.type)) (hasType_univs K.levels hu (ctxOK_cnt K.levels hP) hl)).mono
        fun m ⟨h1, h2⟩ => (pis_sorts (Inj.ready hS hT) h1 h2).1
    have h2 : Large fun m => ∀ (i : Nat) c, f.ctors[i]? = some c → ∀ c', f'.ctors[i]? = some c' → CtorNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B B' c c' := by
      refine Large.all_getElem? (P := fun i c m => ∀ c', f'.ctors[i]? = some c' → CtorNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B B' c c') fun i c hc => ?_
      obtain ⟨c', hc'⟩ : ∃ c', f'.ctors[i]? = some c' := ⟨_, List.getElem?_eq_getElem (F.ctors.1 ▸ (List.getElem?_eq_some_iff.1 hc).1)⟩
      have C := F.ctors.2 i c c' hc hc'
      have mc := List.mem_of_getElem? hc
      have mc' := List.mem_of_getElem? hc'
      have ht := closed_tele K hm hf mc
      have hTele : IsTele (.induct B :: E) B.univs B.params.reverse (B.types c) := isTele_of ht.get
      have hlen : (B.types c).length = c.fields.length := by simp [Block.types]
      have h3 : Large fun m => ∀ (p : Nat) a, c.fields[p]? = some a → ∀ a', c'.fields[p]? = some a' →
          a.recur = none ∧ a'.recur = none ∨ ∃ x x', a.recur = some x ∧ a'.recur = some x' ∧ RecNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B.params (B.types c) (0 + p, x) (0 + p, x') := by
        refine Large.all_getElem? (P := fun p (a : Field) m => ∀ a', c'.fields[p]? = some a' → a.recur = none ∧ a'.recur = none ∨ ∃ x x', a.recur = some x ∧ a'.recur = some x' ∧
          RecNear (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs B.params (B.types c) (0 + p, x) (0 + p, x')) fun p a ha => ?_
        obtain ⟨a', ha'⟩ : ∃ a', c'.fields[p]? = some a' := ⟨_, List.getElem?_eq_getElem (C.length ▸ (List.getElem?_eq_some_iff.1 ha).1)⟩
        have hp := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
        rcases recur_alike A.toAlikeFams hE hB hB' hf hf' mc mc' C ha ha' with h | ⟨γ, γ', k, is, is', e, e', hk, h3, h4⟩
        · exact .of_all fun m b hb => by cases ha'.symm.trans hb; exact .inl h
        · have hσ : Maps (.induct B :: E) B.univs (B.ctorCtx c p) (((B.types c).take p).reverse ++ B.params.reverse) (upn p (TE.clo B)) := by
            have h5 := maps_ups K.closed (Δ := (c.fields.map (·.type)).take p) (fam_maps K hm (fun d hd => .tail _ hd) hB c)
            rw [List.length_take, List.length_map, Nat.min_eq_left hp] at h5
            have e1 : ((c.fields.map (·.type)).take p).reverse ++ B.ctorCtx c 0 = B.ctorCtx c p := by simp [Block.ctorCtx, List.map_take]
            have e2 : Tele.sub ((c.fields.map (·.type)).take p) (TE.clo B) = (B.types c).take p := by
              rw [types_sub]
              refine List.ext_getElem? fun q => ?_
              simp only [Tele.sub, List.getElem?_mapIdx, List.getElem?_take]
              split <;> simp
            rwa [e1, e2] at h5
          have hΘ := isTele_ctx hP (isTele_take p hTele)
          have h5 := hasType_subst K.closed.sig hσ (hasType_mono s h3)
          have h6 := defEq_subst K.closed.sig hσ (defEq_mono s h4)
          have hg := List.getElem?_eq_getElem hk
          rw [← close_ups, close_occurrence hg] at h5
          rw [← close_ups, ← close_ups, close_occurrence hg, close_occurrence hg] at h6
          obtain ⟨T, hT₀, eT⟩ := tyIn (H := H) (fam_tycon hB (fun d hd => .tail _ hd) hm hE hg)
          obtain ⟨ls, Ds, eD⟩ := at_apps (f := B.fams[k]) (B := B) (a := B.fams[k].name)
          rw [eD, shift_apps, ← apps_append] at h5
          rw [eD, shift_apps, shift_apps, ← apps_append, ← apps_append] at h6
          refine (_root_.Main.eqv_large hS hT (ctxOK_univs K.levels hu hΘ) (defEq_univs K.levels hu (ctxOK_cnt K.levels hΘ) h6) (hasType_univs K.levels hu (ctxOK_cnt K.levels hΘ) h5)).mono
            fun m ⟨g1, g2⟩ b hb => ?_
          cases ha'.symm.trans hb
          obtain ⟨g3, g4, g5⟩ := pis_inj (Inj.ready hS hT) hT₀ (D1 := Ds.map (·.shift (p + γ.length) 0)) (D2 := Ds.map (·.shift (p + γ'.length) 0)) g1 (by simp) (by rw [eT]; exact g2)
          refine .inr ⟨_, _, e, e', ⟨rfl, by simp only [Nat.zero_add, hlen]; exact hp, rfl, ⟨g3, fun q Z Z' hZ hZ' => ?_⟩, ?_⟩⟩
          · simpa using g4 q Z Z' hZ hZ'
          · simpa using g5
      refine h3.mono fun m h3 d hd => ?_
      cases hc'.symm.trans hd
      have target := (hB.ctors j f hf c mc).target
      have hΓ : CtxOK E B.univs (B.ctorCtx c c.fields.length) :=
        ctorCtx_ok (whole _ hE).1.closed hB.level hB.params hB.indices (fun q a hq => ((hB.ctors j f hf c mc).fields q a hq).typed) _
      refine ⟨C.name, ?_, ?_, recs_pts C.length.symm fun p a a' ha ha' => h3 p a ha a' ha'⟩
      · rw [A.types C]
        refine .refl fun X hX => .refl ?_
        obtain ⟨q, hq⟩ := List.getElem?_of_mem hX
        obtain ⟨l, hl⟩ := ht.get q X hq
        exact lsc (isTele_ctx hP (isTele_take q hTele)) hl
      · rw [C.indices]
        have K₀ := (whole _ hE).1
        have := lscoped_occurrence.1 (hasType_cnt K₀.levels (ctxOK_cnt K₀.levels hΓ) target).1.scoped
        exact .refl fun X hX => .refl (Port.LScoped_mono (this.2 X hX) hu)
    refine (h1.and h2).mono fun m ⟨h1, h2⟩ g hg => ?_
    cases hf'.symm.trans hg
    refine ⟨F.name, A.at_ F, fun a => ?_, h1, F.ctors.1, fun i c c' hc hc' => h2 i c hc c' hc'⟩
    have h4 := lsc hP (fam_typed K hm (fun d hd => .tail _ hd) hB hf)
    unfold Family.at at h4 ⊢
    split at h4 <;> exact all_apps.2 ⟨(all_apps.1 h4).1, (all_apps.1 h4).2⟩
  refine fams.mono fun m h => ⟨A.univs, A.large, A.params, fun X hX => ?_, ?_, A.fams.1, fun j f f' hf hf' => h j f hf f' hf'⟩
  · obtain ⟨q, hq⟩ := List.getElem?_of_mem hX
    have h1 := tele_up s hB.params
    have h2 := (isTele_ctx .nil h1)
    have : ∀ {Δ : Tele} {Γ : Ctx}, CtxOK (.induct B :: E) B.univs Γ → IsTele (.induct B :: E) B.univs Γ Δ → ∀ X ∈ Δ, X.LScoped B.recUnivs := by
      intro Δ
      induction Δ with
      | nil => intro _ _ _ X hX; cases hX
      | cons Z Δ ih =>
        intro Γ hΓ h X hX
        rcases List.mem_cons.1 hX with rfl | hX
        · exact lsc hΓ h.1.choose_spec
        · exact ih (hΓ.cons h.1) h.2 X hX
    exact this .nil h1 X hX
  · refine List.ext_getElem? fun j => ?_
    simp only [Block.names, List.getElem?_map]
    by_cases hj : j < B.own.length
    · have hj' : j < B'.own.length := A.own.1 ▸ hj
      have e1 : B.fams[j]? = some B.own[j] := by rw [Block.fams, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      have e2 : B'.fams[j]? = some B'.own[j] := by rw [Block.fams, List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
      exact congrArg some (A.fams.2 j _ _ e1 e2).name
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), List.getElem?_eq_none (A.own.1 ▸ Nat.le_of_not_lt hj)]

end

/-- The left side of a rule, before its levels are numbered anew. -/
def ruleLhs (B : Block) (j : Nat) (f : Family) (C : LeanRules.Ctor) : Term :=
  let N := B.fams.length + B.minors.length
  let K := C.fields.length
  lams (B.recPrefix ++ Tele.shift (B.types C) N 0) <| apps (.const (B.recName j) B.recLevels) (vars (B.params.length + N) K ++
    (C.indices.map (·.shift N K) ++ [apps ((f.at B C.name).shift (N + K) 0) (vars K 0)]))

theorem lhs_near {X : Inj.Sig} {B B' : Block} (N : BlockNear X B B') (K : Inj.ClosedEnv X) {j : Nat} {f f' : Family} {C C' : LeanRules.Ctor} (F : FamNear X B.recUnivs B B' f f')
    (hC : CtorNear X B.recUnivs B B' C C') : Near X B.recUnivs ([]) (ruleLhs B j f C) (ruleLhs B' j f' C') := by
  obtain ⟨h1, h2, h3⟩ := prefix_near N K
  obtain ⟨-, -, -, h4, h5⟩ := level_near N
  have hK : C.fields.length = (B.types C).length := by simp [Block.types]
  have hK' : C'.fields.length = (B.types C).length := by rw [hC.types.1]; simp [Block.types]
  simp only [ruleLhs, h2, N.nfams, hK, hK', h4, N.params, recName_near N, F.at_, hC.name]
  rw [show ∀ (Δ Θ : Tele) t, lams (Δ ++ Θ) t = lams Δ (lams Θ t) from fun Δ Θ t => List.foldr_append, show ∀ (Δ Θ : Tele) t, lams (Δ ++ Θ) t = lams Δ (lams Θ t) from fun Δ Θ t => List.foldr_append]
  refine near_lams h1 h3 (near_lams (hC.types.tele).1 (fun i A A' hA hA' => (hC.types.tele.2 i A A' hA hA').near) ?_)
  refine near_apps (Near.refl h5) (.append (.refl fun t ht => .refl (lscoped_vars N t ht)) (.append (hC.indices.map fun a a' h => (Lev.shift h).near) (.refl fun t ht => .refl ?_)))
  rw [List.mem_singleton.1 ht]; exact all_apps.2 ⟨All.shift (F.lsc _), (lscoped_vars N)⟩

/--⟩ The same declaration after environments that judge the same. -/
theorem swaps_cons {S E : LeanRules.Env} {d : LeanRules.Decl} (s : Swaps S E) (hV : Env.WF o (d :: E)) : Swaps (d :: S) (d :: E) := by
  obtain ⟨K, R, I⟩ := whole _ hV
  have t : Sub E (d :: E) := Sub.of fun d hd => .tail _ hd
  refine ⟨fun c hc => ?_, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [Env.consts, List.flatMap_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · have hc : c ∈ Env.consts (d :: E) := by rw [Env.consts, List.flatMap_cons]; exact List.mem_append_left _ hc
      have h1 := HasType.const (Γ := []) hc (ls := Level.params c.univs) (by simp [Level.params]) TE.scoped_params
      obtain ⟨l, h2⟩ := R .nil h1
      rw [Port.instL_id] at h2
      exact ⟨c, hc, rfl, rfl, .refl h2⟩
    · obtain ⟨c', h1, h2, h3, h4⟩ := s.consts c hc
      exact ⟨c', t.consts _ h1, h2, h3, defEq_mono t h4⟩
  · rw [Env.eqns, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq
    · have hq : q ∈ Env.eqns (d :: E) := by rw [Env.eqns, List.flatMap_cons]; exact List.mem_append_left _ hq
      have := DefEq.eqn (Γ := []) hq (ls := Level.params q.univs) (by simp [Level.params]) TE.scoped_params
      rwa [Port.instL_id, Port.instL_id] at this
    · exact defEq_mono t (s.eqns q hq)
  · rw [Env.projections, List.flatMap_cons] at hp ⊢
    exact (List.mem_append.1 hp).elim (List.mem_append_left _) fun h => List.mem_append_right _ (s.projections p h)
  · rw [Env.proofProjections, List.flatMap_cons] at hp ⊢
    rcases List.mem_append.1 hp with h | h
    · exact ⟨p, List.mem_append_left _ h, rfl, fun _ h => h⟩
    · obtain ⟨p', h1, h2⟩ := s.proofProjections p h
      exact ⟨p', List.mem_append_right _ h1, h2⟩

theorem _root_.LeanRules.Pts.mem' {α : Type} {P : α → α → Prop} {l l' : List α} (h : Pts P l l') {a' : α} (ha : a' ∈ l') : ∃ a ∈ l, P a a' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  have hj := List.getElem?_eq_getElem (l := l) (i := i) (h.1 ▸ (List.getElem?_eq_some_iff.1 hi).1)
  exact ⟨_, List.mem_of_getElem? hj, h.2 i _ _ hj hi⟩

section
variable {E : LeanRules.Env} {B B' : Block} (A : Alike E B B')
include A

theorem Alike.owns : Pts (fun f f' => AlikeFam E B B' f f' ∧ f'.hasProj = f.hasProj ∧ f'.hasEta = f.hasEta) B.own B'.own :=
  ⟨A.own.1, fun j f f' hf hf' => ⟨A.fams.2 j f f' (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1, hf])
    (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf').1, hf']), A.own.2 j f f' hf hf'⟩⟩

theorem flatMap_alike {β : Type} {g g' : Family → List β} (h : ∀ f f', AlikeFam E B B' f f' → f'.hasProj = f.hasProj → f'.hasEta = f.hasEta → g' f' = g f) : B'.own.flatMap g' = B.own.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem? fun j => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  cases h1 : B.own[j]? with
  | none =>
    have : B'.own[j]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [← A.own.1]; exact h1
    rw [this]; rfl
  | some f =>
    obtain ⟨f', h2⟩ : ∃ f', B'.own[j]? = some f' := ⟨_, List.getElem?_eq_getElem (A.own.1 ▸ (List.getElem?_eq_some_iff.1 h1).1)⟩
    obtain ⟨F, h3, h4⟩ := A.owns.2 j f f' h1 h2
    rw [h2]; exact congrArg some (h f f' F h3 h4)

omit A in
theorem ctors_map {β : Type} {f f' : Family} {g g' : LeanRules.Ctor → β} (h : Pts AlikeCtor f.ctors f'.ctors) (hg : ∀ c c', AlikeCtor c c' → g' c' = g c) : f'.ctors.map g' = f.ctors.map g := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases h1 : f.ctors[j]? with
  | none =>
    have : f'.ctors[j]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [← h.1]; exact h1
    rw [this]; rfl
  | some c =>
    obtain ⟨c', h2⟩ : ∃ c', f'.ctors[j]? = some c' := ⟨_, List.getElem?_eq_getElem (h.1 ▸ (List.getElem?_eq_some_iff.1 h1).1)⟩
    rw [h2]; exact congrArg some (hg c c' (h.2 j c c' h1 h2))

theorem Alike.ctorConsts : B'.ctorConsts = B.ctorConsts :=
  flatMap_alike A fun f f' F _ _ => ctors_map F.ctors fun c c' C => by
    simp only [Block.ctorType, C.name, A.univs, A.params, A.types C, A.at_ F, F.name, C.length, C.indices]

theorem Alike.projections : B'.projections = B.projections :=
  flatMap_alike A fun f f' F h _ => by
    rw [h]; split
    · rfl
    · rw [List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (ctors_map F.ctors fun c c' C => by simp only [A.types C, F.name, A.univs, A.params, A.at_ F])

theorem Alike.projEqns : B'.projEqns = B.projEqns :=
  flatMap_alike A fun f f' F h _ => by
    rw [h]; split
    · rfl
    · rw [List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (ctors_map F.ctors fun c c' C => by simp only [A.types C, F.name, A.univs, A.params, A.at_ F, C.length, C.name])

theorem Alike.etaEqns : B'.etaEqns = B.etaEqns :=
  flatMap_alike A fun f f' F _ h => by
    rw [h]; split
    · rfl
    · exact ctors_map F.ctors fun c c' C => by simp only [F.name, A.univs, A.params, A.at_ F, C.length, C.name]

variable (hV : Env.WF o (.induct B :: E)) (hB' : Forms E B')
include hV hB'

/-- The numbers and names of the recursors. -/
theorem counts_alike : B'.minors.length = B.minors.length ∧ (∀ j, B'.recName j = B.recName j) ∧
    Pts (fun (x x' : Nat × Family × LeanRules.Ctor) => x'.1 = x.1 ∧ B.fams[x.1]? = some x.2.1 ∧ x'.2.2.name = x.2.2.name) B.allCtors B'.allCtors := by
  obtain ⟨H, hS, hT, hK⟩ := _root_.Main.data hV
  obtain ⟨M, hM⟩ := blockNear_large A hV hB' hS hT hK
  have N := hM M (Nat.le_refl _)
  have R : TE.Ready (TE.sg H (M + 2) (.induct B :: E)) (Inj.TyIn H (.induct B :: E)) := Inj.ready hS hT
  exact ⟨(prefix_near N R.cl).2.1, recName_near N, (ctors_near N).1, fun i x x' h h' => by
    obtain ⟨h1, h2, -, -, h3⟩ := (ctors_near N).2 i x x' h h'
    exact ⟨h1, h2, h3.name⟩⟩

/-- The rules of the recursors are equal. -/
theorem iota_alike {i : Nat} {q q' : Eqn} (hq : B.iotaEqns[i]? = some q) (hq' : B'.iotaEqns[i]? = some q') :
    q'.univs = q.univs ∧ DefEq (.induct B :: E) q.univs ([]) q.lhs q'.lhs ∧ DefEq (.induct B :: E) q.univs ([]) q.rhs q'.rhs ∧ DefEq (.induct B :: E) q.univs ([]) q.lhs q.rhs := by
  obtain ⟨K, R, I⟩ := whole _ hV
  obtain ⟨H, hS, hT, hK⟩ := _root_.Main.data hV
  obtain ⟨M, hM⟩ := blockNear_large A hV hB' hS hT hK
  have N (m : Nat) (h : M ≤ m) := hM m h
  have Rd (m : Nat) : TE.Ready (TE.sg H (m + 2) (.induct B :: E)) (Inj.TyIn H (.induct B :: E)) := Inj.ready hS hT
  have first {t t' T : Term} (h : ∀ m, M ≤ m → Near (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs ([]) t t') (ht : HasType (.induct B :: E) B.recUnivs ([]) (B.motiveFirst t) T) :
      DefEq (.induct B :: E) B.recUnivs ([]) (B.motiveFirst t) (B.motiveFirst t') := by
    obtain ⟨m, hm⟩ := (Large.ge M).and (_root_.Main.eqv_large hS hT .nil (.refl ht) ht)
    obtain ⟨h1, -, h2⟩ := hm m (Nat.le_refl _)
    obtain ⟨_, h3⟩ := first_eq (Rd m) (h m h1) h2
    exact (_root_.Main.back (hT.at _).closed hK h3).2
  have hmf (t : Term) : B'.motiveFirst t = B.motiveFirst t := by unfold Block.motiveFirst; rw [A.large, A.univs]
  have hru : B'.recUnivs = B.recUnivs := by unfold Block.recUnivs; rw [A.large, A.univs]
  simp only [Block.iotaEqns, List.getElem?_mapIdx, Option.map_eq_some_iff] at hq'
  obtain ⟨⟨j', f', c'⟩, h1, rfl⟩ := hq'
  have near (m) (hm : M ≤ m) := ctors_near (N m hm)
  obtain ⟨⟨j, f, c⟩, h2⟩ : ∃ x, B.allCtors[i]? = some x := ⟨_, List.getElem?_eq_getElem ((near M (Nat.le_refl _)).1 ▸ (List.getElem?_eq_some_iff.1 h1).1)⟩
  cases (show j' = j from ((near M (Nat.le_refl _)).2 i _ _ h2 h1).1)
  have h0 : B.iotaEqns[i]? = some ⟨B.recUnivs, B.motiveFirst (ruleLhs B j' f c), B.motiveFirst (ruleRhs B i c)⟩ := by simp only [Block.iotaEqns, List.getElem?_mapIdx, h2]; rfl
  cases hq.symm.trans h0
  have h3 : DefEq (.induct B :: E) B.recUnivs ([]) (B.motiveFirst (ruleLhs B j' f c)) (B.motiveFirst (ruleRhs B i c)) := by
    have := DefEq.eqn (E := .induct B :: E) (Γ := []) (ls := Level.params B.recUnivs) (n := B.recUnivs)
      (by rw [Env.eqns, List.flatMap_cons]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hq)))) (by simp [Level.params]) TE.scoped_params
    rwa [Port.instL_id, Port.instL_id] at this
  obtain ⟨T, h4, h5⟩ := common K R I .nil h3
  have h6 := first (fun m hm => lhs_near (j := j') (N m hm) (Rd m).cl ((near m hm).2 i _ _ h2 h1).2.2.2.1 ((near m hm).2 i _ _ h2 h1).2.2.2.2) h4
  have h7 := first (fun m hm => rule_near (N m hm) (Rd m).cl (q := i) ((near m hm).2 i _ _ h2 h1).2.2.2.2) h5
  rw [← hmf (ruleLhs B' _ _ _)] at h6
  rw [← hmf (ruleRhs B' _ _)] at h7
  exact ⟨hru, h6, h7, h3⟩

/-- **The environment with one block judges what the one with the other does.** -/
theorem swaps {E' : LeanRules.Env} (s' : Swaps E' E) : Swaps (.induct B' :: E') (.induct B :: E) := by
  obtain ⟨hE, hB⟩ : Env.WF o E ∧ Block.OK o E B := by cases hV with | cons h h' _ => exact ⟨h, h'⟩
  obtain ⟨K, R, I⟩ := whole _ hV
  obtain ⟨H, hS, hT, hK⟩ := _root_.Main.data hV
  have s : Sub E (.induct B :: E) := Sub.of fun d hd => .tail _ hd
  obtain ⟨M, hM⟩ := blockNear_large A hV hB' hS hT hK
  have N (m : Nat) (h : M ≤ m) := hM m h
  have Rd (m : Nat) : TE.Ready (TE.sg H (m + 2) (.induct B :: E)) (Inj.TyIn H (.induct B :: E)) := Inj.ready hS hT
  have first {t t' T : Term} (h : ∀ m, M ≤ m → Near (TE.sg H (m + 2) (.induct B :: E)) B.recUnivs ([]) t t') (ht : HasType (.induct B :: E) B.recUnivs ([]) (B.motiveFirst t) T) :
      DefEq (.induct B :: E) B.recUnivs ([]) (B.motiveFirst t) (B.motiveFirst t') := by
    obtain ⟨m, hm⟩ := (Large.ge M).and (_root_.Main.eqv_large hS hT .nil (.refl ht) ht)
    obtain ⟨h1, -, h2⟩ := hm m (Nat.le_refl _)
    obtain ⟨_, h3⟩ := first_eq (Rd m) (h m h1) h2
    exact (_root_.Main.back (hT.at _).closed hK h3).2
  have hmf (t : Term) : B'.motiveFirst t = B.motiveFirst t := by unfold Block.motiveFirst; rw [A.large, A.univs]
  have hru : B'.recUnivs = B.recUnivs := by unfold Block.recUnivs; rw [A.large, A.univs]
  refine ⟨fun c hc => ?_, fun q hq => ?_, fun p hp => ?_, s'.proofProjections⟩
  · rw [Env.consts, List.flatMap_cons, List.mem_append] at hc
    have old {c : LeanRules.Const} (hc : c ∈ Env.consts (.induct B :: E)) : ∃ c' ∈ Env.consts (.induct B :: E), c'.name = c.name ∧ c'.univs = c.univs ∧ DefEq (.induct B :: E) c.univs ([]) c'.type c.type := by
      have h1 := HasType.const (Γ := []) hc (ls := Level.params c.univs) (by simp [Level.params]) TE.scoped_params
      obtain ⟨l, h2⟩ := R .nil h1
      rw [Port.instL_id] at h2
      exact ⟨c, hc, rfl, rfl, .refl h2⟩
    rcases hc with hc | hc
    · have mem {c : LeanRules.Const} (hc : c ∈ (LeanRules.Decl.induct B).consts) : c ∈ Env.consts (.induct B :: E) := by
        rw [Env.consts, List.flatMap_cons]; exact List.mem_append_left _ hc
      simp only [LeanRules.Decl.consts, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hc
        obtain ⟨f, hf, F, -⟩ := A.owns.mem' hf'
        refine ⟨_, own_const (.head _) hf, F.name.symm, A.univs.symm, ?_⟩
        rw [A.univs, A.params]
        have h1 := tele_up s hB.params
        refine defEq_pis h1 ?_ (by simpa using defEq_mono s F.type)
        rw [List.append_nil]
        exact isType_pis (tele_up s (hB.indices f (List.mem_append_left _ hf))) ⟨_, HasType.sort hB.level⟩
      · rw [A.ctorConsts] at hc
        exact old (mem (List.mem_append_left _ (List.mem_append_right _ hc)))
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
        simp only [Block.recConsts, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
        obtain ⟨f', hf', rfl⟩ := hj
        obtain ⟨f, hf⟩ : ∃ f, B.fams[j]? = some f := ⟨_, List.getElem?_eq_getElem (A.fams.1 ▸ (List.getElem?_eq_some_iff.1 hf').1)⟩
        have h1 : _ ∈ B.recConsts := List.mem_of_getElem? (i := j) (by simp only [Block.recConsts, List.getElem?_mapIdx, hf]; rfl)
        have h2 := mem (List.mem_append_right _ h1)
        refine ⟨_, h2, (recName_near (N M (Nat.le_refl _)) j).symm, hru.symm, ?_⟩
        obtain ⟨_, h3, -, -, h4⟩ := old h2
        obtain ⟨T, h5, -⟩ := common K R I .nil (DefEq.trans (.symm h4) h4)
        simp only [hru, hmf]
        exact first (fun m hm => recType_near (N m hm) (Rd m).cl hf hf') h5
    · obtain ⟨c', h1, h2, h3, h4⟩ := s'.consts c hc
      exact ⟨c', s.consts _ h1, h2, h3, defEq_mono s h4⟩
  · have old {q : Eqn} (hq : q ∈ Env.eqns (.induct B :: E)) : DefEq (.induct B :: E) q.univs ([]) q.lhs q.rhs := by
      have := DefEq.eqn (Γ := []) hq (ls := Level.params q.univs) (by simp [Level.params]) TE.scoped_params
      rwa [Port.instL_id, Port.instL_id] at this
    have mem {q : Eqn} (hq : q ∈ (LeanRules.Decl.induct B).eqns) : q ∈ Env.eqns (.induct B :: E) := by
      rw [Env.eqns, List.flatMap_cons]; exact List.mem_append_left _ hq
    rw [Env.eqns, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [LeanRules.Decl.eqns, List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
        obtain ⟨q₀, h1⟩ : ∃ q₀, B.iotaEqns[i]? = some q₀ := by
          have := (List.getElem?_eq_some_iff.1 hi).1
          simp only [Block.iotaEqns, List.length_mapIdx, ← (ctors_near (N M (Nat.le_refl _))).1] at this
          exact ⟨_, List.getElem?_eq_getElem (by simpa [Block.iotaEqns] using this)⟩
        obtain ⟨h2, h3, h4, h5⟩ := iota_alike A hV hB' h1 hi
        rw [h2]; exact .trans (.symm h3) (.trans h5 h4)
      · rw [A.projEqns] at hq
        exact old (mem (List.mem_append_left _ (List.mem_append_right _ hq)))
      · rw [A.etaEqns] at hq
        exact old (mem (List.mem_append_right _ hq))
    · exact defEq_mono s (s'.eqns q hq)
  · rw [Env.projections, List.flatMap_cons, LeanRules.Decl.projections, A.projections] at hp
    rw [Env.projections, List.flatMap_cons]
    exact (List.mem_append.1 hp).elim (List.mem_append_left _) fun h => List.mem_append_right _ (s'.projections p h)

end

end Soulgem.Conn
