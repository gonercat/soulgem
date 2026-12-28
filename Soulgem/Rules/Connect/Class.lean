module

public import Soulgem.Rules.Connect.Two

/-! Two forms of one field agree on whether it is recursive and on its family. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

/-- The names of the types of `bare B M`, for `m` families. -/
def Bared (m M : Nat) (c : Name) : Prop := ∃ j < m, c = bareName M j

/-- An environment with two bare blocks for `B`. -/
structure Bed (E Y : LeanRules.Env) (B : Block) (M M' : Nat) : Prop where
  wf : ∃ o, Env.WF o Y
  sub : ∀ d ∈ E, d ∈ Y
  left : .induct (bare B M) ∈ Y
  right : .induct (bare B M') ∈ Y
  lt : M < M'
  proj : ∀ p ∈ Y.projections, IsTyCon Y p.typeName ∧ depth p.typeName ≤ M
  prf : ∀ p ∈ Y.proofProjections, IsTyCon Y p.typeName ∧ depth p.typeName ≤ M

theorem bare_projections {B : Block} {M : Nat} : (bare B M).projections = [] := by
  refine List.flatMap_eq_nil_iff.2 fun f hf => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hf; rfl

theorem projection_type {E : LeanRules.Env} {p : Projection} (hp : p ∈ E.projections) : IsTyCon E p.typeName ∧ ∃ c ∈ E.consts, c.name = p.typeName := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 hp
  cases d with
  | induct B =>
    obtain ⟨-, h2⟩ := Laws.mem_projections h
    obtain ⟨f, hf, e⟩ := List.mem_map.1 h2
    exact ⟨.inl ⟨B, hd, f, hf, e⟩, _, own_const hd hf, e⟩
  | _ => cases h

theorem proof_type {o : Bool} {E : LeanRules.Env} (hE : Env.WF o E) {p : ProofProjection} (hp : p ∈ E.proofProjections) : IsTyCon E p.typeName ∧ ∃ c ∈ E.consts, c.name = p.typeName := by
  obtain ⟨_, hS, hT, -⟩ := _root_.Main.data hE
  obtain ⟨B, -, hB, hp⟩ := Inj.prf_block hS hT hp
  obtain ⟨f, hf, -, -, c, -, i, A, -, rfl⟩ := TE.prf_mem hp
  exact ⟨.inl ⟨B, hB, f, hf, rfl⟩, _, own_const hB hf, rfl⟩

theorem bed_of {E : LeanRules.Env} (hE : Env.WF o E) {B : Block} (h : Block.OK o E B) : ∃ Y M M', Bed E Y B M M' := by
  obtain ⟨M, hM⟩ := deep_enough E.consts
  have h1 := bare_wf hE hM h.level h.params h.nonempty h.indices
  obtain ⟨M₀, hM₀⟩ := deep_enough (Env.consts (.induct (bare B M) :: E))
  have s := Sub.of (S := E) (E := .induct (bare B M) :: E) fun d hd => .tail _ hd
  have h2 := bare_wf (M := max M₀ (M + 1)) h1 (fun c hc => Nat.le_trans (hM₀ c hc) (Nat.le_max_left ..)) h.level (tele_up s h.params) h.nonempty fun f hf => tele_up s (h.indices f hf)
  refine ⟨_, M, _, ⟨_, h2⟩, fun d hd => .tail _ (.tail _ hd), .tail _ (.head _), .head _, Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_max_right M₀ _), fun p hp => ?_, fun p hp => ?_⟩
  rotate_left
  · have h3 := (proof_type h2 hp).1
    obtain ⟨-, c, hc, e⟩ := proof_type hE (show p ∈ E.proofProjections from hp)
    exact ⟨h3, e ▸ hM c hc⟩
  have h3 := (projection_type hp).1
  have hp : p ∈ E.projections := by simpa [Env.projections, LeanRules.Decl.projections, bare_projections] using hp
  obtain ⟨-, c, hc, e⟩ := projection_type hp
  exact ⟨h3, e ▸ hM c hc⟩

section
variable {E Y : LeanRules.Env} {B : Block} {M M' : Nat} (D : Bed E Y B M M')
include D

theorem Bed.tycon {c : Name} (h : Bared B.fams.length M c ∨ Bared B.fams.length M' c) : IsTyCon Y c := by
  have key {M : Nat} (hm : .induct (bare B M) ∈ Y) (h : Bared B.fams.length M c) : IsTyCon Y c := by
    obtain ⟨j, hj, rfl⟩ := h
    exact .inl ⟨_, hm, _, List.mem_of_getElem? (i := j) (by simp only [bare, List.getElem?_mapIdx, List.getElem?_eq_getElem hj]; rfl), rfl⟩
  exact h.elim (key D.left) (key D.right)

theorem Bed.apart {c : Name} (h : Bared B.fams.length M c) : ¬ Bared B.fams.length M' c := by
  rintro ⟨j, -, e⟩
  obtain ⟨i, -, rfl⟩ := h
  have := congrArg depth e
  simp only [bareName, depth, depth_deep] at this
  have := D.lt; omega

theorem Bed.projs (p) (hp : p ∈ Y.projections) : IsTyCon Y p.typeName ∧ ¬ Bared B.fams.length M p.typeName := by
  obtain ⟨h1, h2⟩ := D.proj p hp
  refine ⟨h1, ?_⟩
  rintro ⟨i, -, e⟩
  rw [e] at h2
  simp only [bareName, depth, depth_deep] at h2
  omega

theorem Bed.prfs (p) (hp : p ∈ Y.proofProjections) : IsTyCon Y p.typeName ∧ ¬ Bared B.fams.length M p.typeName := by
  obtain ⟨h1, h2⟩ := D.prf p hp
  refine ⟨h1, ?_⟩
  rintro ⟨i, -, e⟩
  rw [e] at h2
  simp only [bareName, depth, depth_deep] at h2
  omega

end

/-- The variables of the families below `p` fields. -/
def FamVar (m p v : Nat) : Prop := p ≤ v ∧ v < p + m

/-- What stands for the families: the types of `bare B M`. -/
def Heads (M m p : Nat) (σ : Nat → Term) : Prop := ∀ j < m, ∃ ls as, σ (p + (m - 1 - j)) = apps (.const (bareName M j) ls) as

theorem Heads.up {M m p : Nat} {σ τ : Nat → Term} {d : Nat} (h : Heads M m p σ) (e : ∀ v, τ (v + 1) = (σ v).shift d 0) : Heads M m (p + 1) τ := fun j hj => by
  obtain ⟨ls, as, h⟩ := h j hj
  rw [show p + 1 + (m - 1 - j) = p + (m - 1 - j) + 1 by omega, e, h, shift_apps]
  exact ⟨ls, _, rfl⟩

theorem Heads.occurrence {B : Block} {M p j : Nat} {σ : Nat → Term} (h : Heads M B.fams.length p σ) (hj : j < B.fams.length) (γ : Tele) (is : List Term) :
    ∃ γ' ls as, γ'.length = γ.length ∧ (B.occurrence p γ j is).subst σ = pis γ' (apps (.const (bareName M j) ls) as) := by
  obtain ⟨ls, as, h⟩ := h j hj
  rw [Block.occurrence, subst_pis, subst_apps]
  have e : (Term.var (γ.length + p + (B.fams.length - 1 - j))).subst (upn (Tele.shift γ B.fams.length p).length σ) = apps (.const (bareName M j) ls) (as.map (·.shift γ.length 0)) := by
    rw [show (Tele.shift γ B.fams.length p).length = γ.length by simp [Tele.shift], Nat.add_assoc]
    show upn _ _ _ = _
    rw [ups_at, h, shift_apps]; rfl
  rw [e, ← apps_append]
  exact ⟨_, ls, _, by simp [Tele.shift], rfl⟩

section
variable {E Y : LeanRules.Env} {B : Block} {M M' : Nat} (D : Bed E Y B M M') (hB : Block.OK o E B)
include D hB

/-- The two readings of the context of a field. -/
theorem two_at {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : LeanRules.Ctor} (hc : c ∈ f.ctors) : ∀ p ≤ c.fields.length, ∃ Θ σ σ' P,
    Two Y B.univs (Bared B.fams.length M) (Bared B.fams.length M') (B.ctorCtx c p) Θ σ σ' P (FamVar B.fams.length p) ∧ Heads M B.fams.length p σ ∧ Heads M' B.fams.length p σ' := by
  obtain ⟨K, R, I⟩ := whole _ D.wf.choose_spec
  have s : Sub E Y := Sub.of D.sub
  have tyN (c) (h : Bared B.fams.length M c) := D.tycon (.inl h)
  have tyN' (c) (h : Bared B.fams.length M' c) := D.tycon (.inr h)
  intro p
  induction p with
  | zero =>
    intro _
    have base {M : Nat} (hm : .induct (bare B M) ∈ Y) : Maps Y B.univs (B.ctorCtx c 0) B.params.reverse (TE.clo (bare B M)) ∧ Heads M B.fams.length 0 (TE.clo (bare B M)) := by
      obtain ⟨E₀, -, h1, h2⟩ := wf_ok D.wf.choose_spec hm
      constructor
      · refine fam_maps_at bare_length (fun j f f' hf hf' => ?_) c
        have h3 := fam_typed K hm h1 h2 hf'
        cases (bare_get hf).symm.trans hf'
        exact h3
      · intro j hj
        have h3 := bare_get (M := M) (List.getElem?_eq_getElem hj)
        have h4 : TE.clo (bare B M) (0 + (B.fams.length - 1 - j)) = Family.at { name := bareName M j, indices := B.fams[j].indices, ctors := [] } (bare B M) (bareName M j) := by
          rw [TE.clo, bare_length, show B.fams.length - 1 - (0 + (B.fams.length - 1 - j)) = j by omega, h3]
          simp only [show 0 + (B.fams.length - 1 - j) < B.fams.length by omega, ite_true]
        rw [h4]; exact ⟨_, _, rfl⟩
    obtain ⟨h1, h2⟩ := base D.left
    obtain ⟨h3, h4⟩ := base D.right
    refine ⟨_, _, _, fun v => B.fams.length ≤ v, ⟨?_, h1, h3, fun v hv => ?_, fun v A _ h h' => (h' ⟨Nat.zero_le _, by omega⟩).elim⟩, h2, h4⟩
    · have := isTele_ctx .nil (tele_up s hB.params); rwa [List.append_nil] at this
    · have e {M : Nat} : TE.clo (bare B M) v = .var (v - B.fams.length) := by
        simp only [TE.clo, bare_length, Nat.not_lt.2 hv, ite_false]; split <;> rfl
      rw [e, e]
  | succ p ih =>
    intro hp
    obtain ⟨Θ, σ, σ', P, T, H, H'⟩ := ih (Nat.le_of_succ_le hp)
    obtain ⟨a, ha⟩ : ∃ a, c.fields[p]? = some a := ⟨_, List.getElem?_eq_getElem hp⟩
    have hw := (hB.ctors j f hf c hc).fields p a ha
    have eΓ : B.ctorCtx c (p + 1) = a.type :: B.ctorCtx c p := by simp [Block.ctorCtx, List.take_add_one, ha]
    have hA := hasType_mono s hw.typed
    have eF : under False (FamVar B.fams.length p) = FamVar B.fams.length (p + 1) := by
      funext v; cases v with
      | zero => simp [under, FamVar]
      | succ v => simp only [under, FamVar]; exact propext (by omega)
    rw [eΓ]
    have pos := hw.positive
    cases hr : a.recur with
    | none =>
      rw [hr] at pos
      obtain ⟨A₀, e⟩ := pos
      have e := defEq_mono s e
      have hΓA : IsType Y B.univs Θ ((A₀.shift B.fams.length p).subst σ) :=
        eq_type D.wf.choose_spec T.ctx ⟨_, hasType_subst K.closed.sig T.left hA⟩ (defEq_subst K.closed.sig T.left e)
      obtain ⟨A₁, h1, h2⟩ : ∃ A₁, HasType Y B.univs (B.ctorCtx c p) (A₀.shift B.fams.length p) A₁ ∧ DefEq Y B.univs (B.ctorCtx c p) A₁ (.sort a.level) := by
        have hΓ : CtxOK Y B.univs (B.ctorCtx c p) := by
          refine ctorCtx_ok K.closed hB.level (tele_up s hB.params) (fun f hf => tele_up s (hB.indices f hf)) (fun q b hq => ?_) p
          exact hasType_mono s ((hB.ctors j f hf c hc).fields q b hq).typed
        obtain ⟨X, h1, h2⟩ := common K R I hΓ e
        exact ⟨X, h2, K.uniq hΓ h1 hA⟩
      have h3 : HasType Y B.univs (B.ctorCtx c p) (A₀.shift B.fams.length p) (.sort a.level) := .conv h1 h2
      rcases Two.reads D.wf.choose_spec tyN tyN' (fun _ => D.apart) D.projs D.prfs h3 T (fun v hv => by
        rcases hasVar_shift hv with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [FamVar] <;> omega) with h4 | ⟨h4, -⟩
      · have e1 := LeanRules.Term.subst_agree fun i hi => T.same i (h4 i hi)
        have e2 := defEq_subst K.closed.sig T.left e
        have e3 := defEq_subst K.closed.sig T.right e
        rw [← e1] at e3
        exact ⟨_, _, _, _, eF ▸ T.push K.closed ⟨_, hA⟩ (.trans e2 (.symm e3)), H.up fun _ => rfl, H'.up fun _ => rfl⟩
      · exact (ends_sort D.wf.choose_spec tyN T.ctx h4).elim
    | some x =>
      obtain ⟨γ, k, is⟩ := x
      rw [hr] at pos
      obtain ⟨hk, e⟩ := pos
      have e := defEq_mono s e
      have ends {τ : Nat → Term} {M : Nat} (hτ : Maps Y B.univs (B.ctorCtx c p) Θ τ) (H : Heads M B.fams.length p τ) : Ends Y B.univs Θ (Bared B.fams.length M) (a.type.subst τ) := by
        have h1 := defEq_subst K.closed.sig hτ e
        obtain ⟨γ', ls, as, -, h2⟩ := H.occurrence hk γ is
        exact ⟨γ', _, ls, as, ⟨k, hk, rfl⟩, h2 ▸ h1⟩
      exact ⟨_, _, _, _, eF ▸ T.split K.closed ⟨_, hA⟩ (ends T.left H) (ends T.right H'), H.up fun _ => (Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _)), H'.up fun _ => (Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _))⟩

end

section
variable {E : LeanRules.Env} (hE : Env.WF o E) {B : Block} (hB : Block.OK o E B) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : LeanRules.Ctor} (hc : c ∈ f.ctors)
  {p : Nat} (hp : p ≤ c.fields.length) {t : Term} {l : Level} (ht : HasType E B.univs (B.ctorCtx c p) t (.sort l))
include hE hB hf hc hp ht

/-- A type equal to an occurrence of a family equals none without families. -/
theorem not_both {A : Term} {γ : Tele} {k : Nat} {is : List Term} (h : DefEq E B.univs (B.ctorCtx c p) t (A.shift B.fams.length p)) (hk : k < B.fams.length)
    (h' : DefEq E B.univs (B.ctorCtx c p) t (B.occurrence p γ k is)) : False := by
  obtain ⟨Y, M, M', D⟩ := bed_of hE hB
  obtain ⟨K, R, I⟩ := whole _ D.wf.choose_spec
  obtain ⟨K₀, R₀, I₀⟩ := whole _ hE
  have s : Sub E Y := Sub.of D.sub
  have tyN (c) (h : Bared B.fams.length M c) := D.tycon (.inl h)
  have tyN' (c) (h : Bared B.fams.length M' c) := D.tycon (.inr h)
  obtain ⟨Θ, σ, σ', P, T, H, H'⟩ := two_at D hB hf hc p hp
  have hΓ : CtxOK E B.univs (B.ctorCtx c p) :=
    ctorCtx_ok K₀.closed hB.level hB.params hB.indices (fun q a hq => ((hB.ctors j f hf c hc).fields q a hq).typed) p
  obtain ⟨X, h1, h2⟩ := common K₀ R₀ I₀ hΓ h
  have h3 := hasType_mono s (HasType.conv h2 (K₀.uniq hΓ h1 ht))
  rcases Two.reads D.wf.choose_spec tyN tyN' (fun _ => D.apart) D.projs D.prfs h3 T (fun v hv => by
    rcases hasVar_shift hv with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [FamVar] <;> omega) with h4 | ⟨h4, -⟩
  · have e1 := LeanRules.Term.subst_agree fun i hi => T.same i (h4 i hi)
    have e := defEq_mono s (DefEq.trans (.symm h) h')
    have ends {τ : Nat → Term} {M : Nat} (hτ : Maps Y B.univs (B.ctorCtx c p) Θ τ) (H : Heads M B.fams.length p τ) : Ends Y B.univs Θ (Bared B.fams.length M) ((A.shift B.fams.length p).subst τ) := by
      have h1 := defEq_subst K.closed.sig hτ e
      obtain ⟨γ', ls, as, -, h2⟩ := H.occurrence hk γ is
      exact ⟨γ', _, ls, as, ⟨k, hk, rfl⟩, h2 ▸ h1⟩
    have h5 := hasType_subst K.closed.sig T.left h3
    exact ends_apart D.wf.choose_spec tyN tyN' (fun _ => D.apart) T.ctx ⟨_, h5⟩ (ends T.left H) (ends T.right H') (e1 ▸ .refl h5)
  · exact (ends_sort D.wf.choose_spec tyN T.ctx h4).elim

theorem same_class {γ γ' : Tele} {k k' : Nat} {is is' : List Term} (hk : k < B.fams.length) (hk' : k' < B.fams.length)
    (h : DefEq E B.univs (B.ctorCtx c p) t (B.occurrence p γ k is)) (h' : DefEq E B.univs (B.ctorCtx c p) t (B.occurrence p γ' k' is')) : k = k' := by
  obtain ⟨Y, M, M', D⟩ := bed_of hE hB
  have K := (whole _ D.wf.choose_spec).1.closed
  have s : Sub E Y := Sub.of D.sub
  obtain ⟨Θ, σ, σ', P, T, H, H'⟩ := two_at D hB hf hc p hp
  obtain ⟨_, _, _, -, h1⟩ := H.occurrence hk γ is
  obtain ⟨_, _, _, -, h2⟩ := H.occurrence hk' γ' is'
  have e1 := defEq_subst K.sig T.left (defEq_mono s h)
  have e2 := defEq_subst K.sig T.left (defEq_mono s h')
  rw [h1] at e1
  rw [h2] at e2
  have := pis_head D.wf.choose_spec (D.tycon (.inl ⟨k, hk, rfl⟩)) (D.tycon (.inl ⟨k', hk', rfl⟩)) T.ctx (eq_type D.wf.choose_spec T.ctx ⟨_, hasType_subst K.sig T.left (hasType_mono s ht)⟩ e1) (.trans (.symm e1) e2)
  simpa [bareName] using this

end

end Soulgem.Conn
