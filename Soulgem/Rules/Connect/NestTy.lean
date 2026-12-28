module

public import Soulgem.Rules.Connect.Nested

/-! Typing, indices and constructors of a nested family. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put0 tm_apps)

theorem instMany_instMany {X : Term} {Ds σ : List Term} (h : X.Below Ds.length) : (X.instMany Ds).instMany σ = X.instMany (Ds.map (·.instMany σ)) := by
  simp only [instMany, subst_subst]
  refine h.congr fun i hi => ?_
  rw [List.getElem?_eq_getElem (by simpa using hi), ← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
  rfl

theorem pis_instMany {Δ : Tele} {ls : List Level} {Ds : List Term} : ∃ (Θ : Tele) (σ : Nat → Term), ∀ X, ((pis Δ X).instL ls).instMany Ds = pis Θ ((X.instL ls).subst σ) :=
  ⟨_, _, fun X => by rw [instL_pis, instMany, subst_pis]⟩

theorem isTele_shifts {E : LeanRules.Env} {n : Nat} (K : ClosedEnv E) : ∀ {l : List Term} {Γ : Ctx}, (∀ A ∈ l, IsType E n Γ A) → IsTele E n Γ (l.mapIdx fun j A => A.shift j 0)
  | [], _, _ => trivial
  | A :: l, Γ, h => by
    rw [List.mapIdx_cons, Term.shift_zero]
    refine ⟨h A (.head _), ?_⟩
    have := isTele_shifts K (l := l.map (·.shift 1 0)) (Γ := A :: Γ) fun B hB => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hB
      obtain ⟨u, hu⟩ := h C (.tail _ hC)
      exact ⟨u, hasType_shift K hu⟩
    refine (congrArg (IsTele E n (A :: Γ)) ?_).mp this
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    refine congrArg (Option.map · _) (funext fun B => ?_)
    simp only [Function.comp_apply, shift_eq_subst, subst_subst, Nat.not_lt_zero, ite_false, Term.subst]
    exact subst_congr fun i => by congr 1; omega
termination_by l => l.length
decreasing_by simp

theorem tele_of {E : LeanRules.Env} {n : Nat} {ps : List Name} : ∀ {As Γ : List Tree},
    (∀ (i : Nat) A, As[i]? = some A → IsType E n (ctxOf ps (Γ ++ As.take i)) (tm ps A)) → IsTele E n (ctxOf ps Γ) (As.map (tm ps))
  | [], _, _ => trivial
  | A :: As, Γ, h => ⟨by simpa using h 0 A rfl, by
      rw [← ctxOf_snoc]
      exact tele_of fun i B hB => by simpa using h (i + 1) B hB⟩

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

theorem tele_params : IsTele E r.params.length ([]) (blockOf Φ r S F).params := by
  have := tele_of (E := E) (n := r.params.length) (ps := r.params) (As := S.params.map Prod.fst) (Γ := []) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h1, rfl⟩ := hA
    exact ⟨_, H.facts.typing.params i B l h1⟩
  simpa [blockOf, ctxOf, Function.comp_def] using this

theorem tele_indices {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsTele E r.params.length (blockOf Φ r S F).params.reverse f.indices := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hf
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get H hp
  obtain ⟨ix, h2, -⟩ := ix_get H (p := p) (by rw [H.flat.count]; exact (List.getElem?_eq_some_iff.1 h1).1)
  have := tele_of (E := E) (n := r.params.length) (ps := r.params) (As := ix.map Prod.fst) (Γ := F.params.map Prod.fst) fun i A hA => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨⟨B, l⟩, h3, rfl⟩ := hA
    exact ⟨_, (H.flatTyping.indices p ix i B l h2 h3).1⟩
  simpa [blockOf, famOf, ctxOf, h2, Function.comp_def, H.flat.params, List.getD_eq_getElem?_getD] using this

theorem ownCtx_eq : Own.ownCtx (blockOf Φ r S F) = (S.base.map Prod.fst |>.map (tm r.params)).reverse := by
  rw [Own.ownCtx]
  congr 1
  have e : S.base.map Prod.fst = S.params.map Prod.fst ++ (S.own.zipIdx.map fun x => x.1.lift x.2 0) := by
    simp [DSkel.base, DSkel.paramCxt, Cxt.types, Function.comp_def]
  rw [e, List.map_append]
  congr 1
  · simp [blockOf]
  · refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
    cases h : (blockOf Φ r S F).own[j]? with
    | none =>
      have : S.own[j]? = none := by
        rw [List.getElem?_eq_none_iff] at h ⊢
        simpa [blockOf, ownFams, ← H.facts.record.ntypes] using h
      simp [this]
    | some f =>
      have hj : j < r.types.length := by simpa [blockOf, ownFams] using (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨A, h1, h2⟩ := famType_eq H (p := j) (f := f) (by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h)
      rw [H.flat.own j hj] at h1
      simp [h1, h2, tm_lift]

variable (T : Built Φ E D)
include T

theorem fam_type {f : Family} (hf : f ∈ (blockOf Φ r S F).fams) : IsType E r.params.length (blockOf Φ r S F).params.reverse ((blockOf Φ r S F).famType f) :=
  isType_pis (by simpa using tele_indices H hf) ⟨_, .sort (Port.lv_scoped (level_in T.books H))⟩

theorem ownCtx_ok : CtxOK E r.params.length (Own.ownCtx (blockOf Φ r S F)) := by
  have h1 := isTele_ctx .nil (tele_params H)
  rw [List.append_nil] at h1
  have h2 := isTele_shifts T.books.closed (n := r.params.length) (l := (blockOf Φ r S F).own.map ((blockOf Φ r S F).famType ·)) (Γ := (blockOf Φ r S F).params.reverse) fun A hA => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact fam_type H T (List.mem_append_left _ hf)
  have h3 := isTele_ctx h1 h2
  rw [Own.ownCtx, List.reverse_append]
  convert h3 using 3
  refine List.ext_getElem? fun j => ?_
  simp [List.getElem?_mapIdx, Function.comp_def]

/-- The type of a nested family, before the declared types stand for their variables. -/
theorem nest_type {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) :
    (blockOf Φ r S F).famType f = (tm r.params A).instMany (selves r S) ∧ ((blockOf Φ r S F).famType f).shift r.types.length 0 = tm r.params A := by
  obtain ⟨A', h1, h2⟩ := famType_eq H hf
  rw [H.flat.types p g s J A hk hJ P.own] at h1
  cases h1
  rw [tm_ownPut H] at h2
  refine ⟨h2, ?_⟩
  rw [h2, instMany, shift_eq_subst, subst_subst]
  refine tm_fix fun i hi => ?_
  obtain ⟨-, h3⟩ := (H.facts.groups.insts g J hJ).2.1.fixed A (List.mem_of_getElem? P.own)
  obtain ⟨ρ, h4, h5⟩ := h3 i hi
  have hl : S.own.length = r.types.length := H.facts.record.ntypes.symm
  have h6 : ¬ i < r.types.length := fun h6 => by
    rw [DSkel.base, role_append, show (Cxt.types 0 S.own).length = r.types.length by simp [Cxt.types, hl], ite_eq_left h6] at h4
    simp only [Cxt.role, Option.map_eq_some_iff] at h4
    obtain ⟨x, h7, rfl⟩ := h4
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_getElem? h7))
    exact h5
  rw [List.getElem?_eq_none (by simpa [selves] using h6), Option.getD_none]
  simp only [Term.subst, Nat.not_lt_zero, ite_false, selves, List.length_map]
  congr 1; omega

theorem fam_closed {B₀ : Block} (hB : .induct B₀ ∈ E) {gF : Family} (hg : gF ∈ B₀.own) : (B₀.famType gF).Below B₀.params.length := by
  have := (below_pis.1 (T.books.closed.const _ (own_const hB hg))).2
  rwa [Nat.zero_add] at this

theorem nest_indices {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) :
    (pis f.indices (.sort .zero)).EqUpToLevels (((pis gF.indices (.sort .zero)).instL (J.levels.map (lv r.params))).instMany
      ((J.params.map (tm r.params)).map (·.instMany (blockOf Φ r S F).ownTypes))) := by
  have h1 := eqL_instMany (Ds := selves r S) P.spelt
  rw [← (nest_type H T hf hk hJ P).1, instMany_instMany (by rw [below_instL, List.length_map, P.nparams]; exact fam_closed H T P.block (List.mem_of_getElem? P.fam)),
    ← ownTypes_eq H] at h1
  obtain ⟨Θ, σ, h2⟩ := pis_instMany (Δ := gF.indices) (ls := J.levels.map (lv r.params)) (Ds := (J.params.map (tm r.params)).map (·.instMany (blockOf Φ r S F).ownTypes))
  rw [Block.famType, Block.famType, h2] at h1
  rw [h2]
  exact (eqL_ends h1 LeanRules.Term.eqUp_refl).1

theorem nest_typed {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) :
    HasType E r.params.length (Own.ownCtx (blockOf Φ r S F)) (apps (.const gF.name (J.levels.map (lv r.params))) (J.params.map (tm r.params)))
      (((blockOf Φ r S F).famType f).shift (blockOf Φ r S F).own.length 0) := by
  obtain ⟨s₀, C₀, h1, X, h2⟩ := (H.facts.groups.insts g J hJ).2.1.typed
  rw [DSkel.former, hJ, Option.bind_some, P.decl] at h1
  dsimp only at h1
  have hΓ := ownCtx_ok H T
  have hu : (J.levels.map (lv r.params)).length = B₀.univs := by rw [List.length_map, P.nlevels]
  have hs : ∀ l ∈ J.levels.map (lv r.params), l.Scoped r.params.length := fun l hl => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact Port.lv_scoped ((H.facts.instLevels J (List.mem_of_getElem? hJ)).2 u hu)
  have head {g' : Family} (hg : g' ∈ B₀.own) : HasType E r.params.length (Own.ownCtx (blockOf Φ r S F)) (.const g'.name (J.levels.map (lv r.params)))
      ((pis (B₀.params.map (·.instL (J.levels.map (lv r.params)))) ((B₀.famType g').instL (J.levels.map (lv r.params)))).subst .var) := by
    rw [subst_var, ← instL_pis]
    exact .const (own_const P.block hg) hu hs
  obtain ⟨g₀, hg₀, e₀⟩ : ∃ g₀ ∈ B₀.own, C₀ = .const g₀.name J.levels := by
    cases h3 : b'.types[s₀]? with
    | none => simp [h3] at h1
    | some t₀ =>
      have h4 := List.getElem?_eq_getElem (l := B₀.own) (i := s₀) (by rw [P.body.ntypes]; exact (List.getElem?_eq_some_iff.1 h3).1)
      refine ⟨_, List.mem_of_getElem? h4, ?_⟩
      rw [(P.body.type s₀ t₀ _ h3 h4).1]
      simpa [h3] using h1.symm
  subst e₀
  rw [tm_apps, tm, ← ownCtx_eq H] at h2
  have h3 := retype T.books T.regular T.inj hΓ (by simp [P.nparams]) (head hg₀) (head (List.mem_of_getElem? P.fam)) h2
  rw [subst_ext_var] at h3
  have hl : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have h4 := (nest_type H T hf hk hJ P).2
  have h5 : (((blockOf Φ r S F).famType f).shift r.types.length 0).LScoped r.params.length := by
    obtain ⟨u, hu⟩ := fam_type H T (List.mem_of_getElem? hf)
    have h6 := isTele_ctx .nil (tele_params H)
    rw [List.append_nil] at h6
    exact (hasType_cnt T.books.levels (ctxOK_cnt T.books.levels h6) hu).1.scoped.shift
  rw [hl]
  obtain ⟨u, h6⟩ := T.regular hΓ h3
  have e := P.spelt
  rw [← h4] at e
  exact .conv h3 (_root_.Main.levels_typed T.books.wf.choose_spec hΓ h6 (eqL_symm e) h5).2

omit T in
/-- The constructors of a nested family are the container's, at the arguments of the occurrence. -/
theorem nest_ctors {p g s : Nat} {J : DInst} {b' : RawBlock} {B₀ : Block} {gF : Family} {t : IndType} {A : Tree} {o : Option (List Level × List Term)} {a e : Bool}
    (hf : (blockOf Φ r S F).fams[p]? = some (famOf Φ r S F o a e p (g + 1, s)))
    (hk : (S.classes Φ r)[p]? = some (g + 1, s)) (hJ : S.insts[g]? = some J) (P : Place E Φ D r S g s J b' B₀ gF t A) :
    (famOf Φ r S F o a e p (g + 1, s)).ctors.map (·.name) = gF.ctors.map (·.name) ∧
      ∀ (i : Nat) (C C' : LeanRules.Ctor), (famOf Φ r S F o a e p (g + 1, s)).ctors[i]? = some C → gF.ctors[i]? = some C' →
        ((blockOf Φ r S F).ctorType (famOf Φ r S F o a e p (g + 1, s)) C).EqUpToLevels (((B₀.ctorType gF C').instL (J.levels.map (lv r.params))).instMany
          ((J.params.map (tm r.params)).map (·.instMany (blockOf Φ r S F).ownTypes))) := by
  have hrec : S.record Φ r (g + 1) = b' := by simp [DSkel.record, hJ, P.record]
  have hc : S.ctorsAt Φ r (g + 1, s) = b'.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, hrec, P.type]
  have hn := P.body.nctors s t gF P.type P.fam
  refine ⟨?_, fun i C C' hC hC' => ?_⟩
  · refine List.ext_getElem? fun i => ?_
    simp only [famOf, List.getElem?_map, List.getElem?_mapIdx, hc, Option.map_map]
    cases h1 : (b'.ctorsOf t.name)[i]? with
    | none =>
      have : gF.ctors[i]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
      simp [this]
    | some q =>
      have h2 := List.getElem?_eq_getElem (l := gF.ctors) (i := i) (by rw [hn]; exact (List.getElem?_eq_some_iff.1 h1).1)
      rw [h2]
      simp only [Option.map_some, Function.comp_apply, ctorOf, (P.body.ctor s i t gF q _ P.type P.fam h1 h2).1]
  · simp only [famOf, List.getElem?_mapIdx, hc, Option.map_eq_some_iff] at hC
    obtain ⟨q, hq, rfl⟩ := hC
    obtain ⟨-, h1⟩ := P.body.ctor s i t gF q C' P.type P.fam hq hC'
    obtain ⟨Cs, h2, h3⟩ := H.flat.nctors p _ hk
    have h4 : i < Cs.length := by rw [h3, hc]; exact (List.getElem?_eq_some_iff.1 hq).1
    have hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp [DGroup.ctor, h2, h4]
    have hK : (S.nests Φ r)[g]? = some ⟨recordOf Φ r J.head, J.levels, J.params.map (·.put (ownPut r.typeNames r.params S.np) 0)⟩ := by simp [DSkel.nests, hJ]
    rw [hG, Option.getD_some, ctorType_eq H hf hG, ← H.texts.nest p g s i _ q _ hk hK (hc ▸ hq) hG, Nest.rest]
    simp only [P.record]
    obtain ⟨-, lin⟩ := ctor_levels P.body.levels (List.mem_filter.1 (List.mem_of_getElem? hq)).1
    have hql : J.levels.length = q.params.length := by
      rw [P.body.uniform s t P.type q (List.mem_of_getElem? hq), P.nlevels, P.body.univs]
    have h5 := spelt_eqL (ps := r.params) (Tree.putL_spelt q.params J.levels (b'.rest q.type))
    rw [Port.tm_instL (rest := []) hql lin, List.append_nil] at h5
    have h6 := eqL_trans h5 (eqL_instL (eqL_symm h1))
    refine (congrArg (EqUpToLevels · _) ?_).mpr (eqL_instMany (Ds := (J.params.map (tm r.params)).map (·.instMany (blockOf Φ r S F).ownTypes)) h6)
    rw [tm_put0, instMany]
    refine tm_agree fun i hi => ?_
    have h7 := H.records.record (g + 1)
    rw [hrec] at h7
    have h8 : i < J.params.length := by
      rw [P.nparams, P.body.nparams]
      exact (h7.ctor t (List.mem_of_getElem? P.type) q (List.mem_of_getElem? hq)).2.1 i (Tree.reads_putL.1 hi)
    rw [ownTypes_eq H, List.getD_eq_getElem?_getD, ← List.map_reverse, ← List.map_reverse, ← List.map_reverse]
    simp only [List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa using h8)]
    simp only [Option.map_some, Option.getD_some, tm_ownPut H]

end

end Soulgem.Conn
