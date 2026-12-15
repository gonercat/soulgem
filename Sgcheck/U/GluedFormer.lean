import Sgcheck.U.GluedWalk

/-! # Injectivity of a walk's type formers

`FormerInjK` (Meta.lean) asks, for each type former `S` of a block that a `plain` step of the
walk added: two applications of `S`, convertible at a sort, have pairwise convertible arguments (`InjAt`). In the
walk's model the former's row observes `ind S l args` at the entries of its telescope. The left application observes
it at its own arguments; the conversion moves it to the right application's observations, where `Ent.ind` finds an
`ind` token of the right side's row whose arguments agree with the left ones (`ArgsEq`), and the row's entries are the
right arguments. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Core

/-- A spine at a sort over a head typed at a Π-telescope ending in a sort applies the head to the whole telescope. -/
theorem appN_sort_arity {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as tel : List VExpr) (f : VExpr) (l : VLevel) (σ : Subst) {u : VLevel},
    env.HasType U Γ (appN f as) (.sort u) → env.HasType U Γ f ((forallTel tel (.sort l)).subst σ) →
    as.length = tel.length
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h, hf => by
    obtain ⟨_, e⟩ := hI.uniq henv hΓ h hf
    exact (hI.sort_forallE_inv' henv hΓ ⟨_, e⟩).elim
  | _ :: as, [], f, _, _, _, h, hf => by
    obtain ⟨_, hT⟩ := appN_head_typed henv hΓ as (.app f _) h
    obtain ⟨_, _, hf', -⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨_, e⟩ := hI.uniq henv hΓ hf hf'
    exact (hI.sort_forallE_inv' henv hΓ ⟨_, e⟩).elim
  | a :: as, A :: tel, f, l, σ, _, h, hf => by
    obtain ⟨_, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨_, _, hf', ha⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨_, e⟩ := hI.uniq henv hΓ hf hf'
    obtain ⟨⟨_, eA⟩, -⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have ha' : env.HasType U Γ a (A.subst σ) := .defeqDF eA.symm ha
    have hfa : env.HasType U Γ (.app f a) ((forallTel tel (.sort l)).subst (σ.cons a)) := by
      have := IsDefEq.appDF hf ha'; rwa [inst_subst_lift] at this
    simpa using appN_sort_arity hI henv hΓ as tel (.app f a) l (σ.cons a) h hfa

/-- Two terms each equal or convertible to a middle one are convertible, at some type. -/
theorem defeqU_of_tmEq {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) {t m t' D D' T : VExpr} (ht : env.HasType U Γ t T)
    (h1 : t = m ∨ env.IsDefEq U Γ t m D) (h2 : m = t' ∨ env.IsDefEq U Γ m t' D') : env.IsDefEqU U Γ t t' := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact ⟨_, ht⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h1⟩
  · exact ⟨_, h1.trans (hI.retype henv hΓ h2 h1.hasType.2)⟩

theorem forall₂_self_map {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, R x (f x)) → List.Forall₂ R l (l.map f)
  | [], _ => .nil
  | _ :: _, H => .cons (H _ (.head _)) (forall₂_self_map fun x hx => H x (.tail _ hx))

open Soulgem.Spec in
/-- Member `d`'s type former, typed at its declared telescope, at well-formed levels: the former applied to `as` at
a sort has `as` typed at the telescope's binders. -/
theorem former_head {env : VEnv} (henv : env.Ordered) {U : Nat} {Γ : List VExpr} {b : SBlock} {d : Nat}
    (hc : env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (htys : DefEqTy env b.uvars [] (b.types[d]!).type
      (Spec.forallTel (b.params ++ (b.types[d]!).indices) (.sort b.level)))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = b.uvars) :
    env.HasType U Γ (.const (b.types[d]!).name ls)
      ((Soulgem.forallTel ((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls)) (.sort (b.level.inst ls))).subst
        .id) := by
  obtain ⟨_, h⟩ := htys
  have h' := h.instL hls
  rw [spec_forallTel_eq, instL_forallTel] at h'
  rw [VExpr.subst_id]
  exact .defeqDF (h'.weak0 henv) (.constDF hc hls hls hlen (lvs_refl ls))

open Soulgem.Spec in
/-- Former injectivity in a walk: for a former whose rows in the table are its `typeRow`, two
applications convertible at a sort have pairwise convertible arguments. -/
theorem injAt_of_staged {tbl : List Kind} {env : VEnv} (h : OrdS (RuleAt tbl) env) (ht : TableOK tbl env)
    {k : Kind} (hk : k ∈ tbl) {b : SBlock} {d : Nat} (hS : (b.types[d]!).name ∈ k.names)
    (hrow : ∀ K O ls, k.rows K O (b.types[d]!).name ls = typeRow K b d O ls)
    (hc : env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (htys : DefEqTy env b.uvars [] (b.types[d]!).type
      (Spec.forallTel (b.params ++ (b.types[d]!).indices) (.sort b.level)))
    {U : Nat} {Γ : List VExpr} {ls ls' : List VLevel} {as as' : List VExpr} {u : VLevel}
    (hΓ : OnCtx Γ (env.IsType U))
    (hX : env.IsDefEq U Γ (as.foldl .app (.const (b.types[d]!).name ls))
      (as'.foldl .app (.const (b.types[d]!).name ls')) (.sort u)) :
    List.Forall₂ (env.IsDefEqU U Γ) as as' := by
  have hS' := h.strong ht
  have henv := h.ordered
  have hI := injChain_strong hS' ht
  have hv := valid_staged (U := U) (Γ := Γ) henv hΓ ht h.base_le hS' .rfl
  have hP := tblRows_mono tbl (tblBase tbl env U Γ)
  have hT : ∀ O ls, tblRows tbl (tblBase tbl env U Γ) O (b.types[d]!).name ls = typeRow _ b d O ls :=
    fun O ls => (tblRows_kind ht hk hS O ls).trans (hrow _ O ls)
  -- Both sides are spines of the former over its whole telescope, at well-formed levels.
  have spine : ∀ {ls : List VLevel} {as : List VExpr},
      env.HasType U Γ (appN (.const (b.types[d]!).name ls) as) (.sort u) →
      (∀ l ∈ ls, l.WF U) ∧ ls.length = b.uvars ∧
        as.length = ((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls)).length ∧
        ∀ p (hp : p < as.length) (hq : p < ((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls)).length),
          env.HasType U Γ (as[p]'hp)
            ((((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls))[p]'hq).subst (tσ .id (as.take p))) := by
    intro ls as hX
    obtain ⟨_, hf⟩ := appN_head_typed henv hΓ as _ hX
    obtain ⟨ci, hci, hls, hlen⟩ := HasType.const_inv henv hΓ hf
    rw [hc] at hci; cases hci
    have hh := former_head (Γ := Γ) henv hc htys hls hlen
    have har := appN_sort_arity hI henv hΓ as _ _ _ _ hX hh
    exact ⟨hls, hlen, har, hasType_appN_inv hI henv hΓ as _ _ _ _ (Nat.le_of_eq har) hX hh⟩
  obtain ⟨hls, hlen, har, hty⟩ := spine hX.hasType.1
  obtain ⟨-, -, har', -⟩ := spine hX.hasType.2
  -- The left side observes the former's `ind` token at its own arguments.
  obtain ⟨es, ρ', htel, hent, hx⟩ := telRaw_of_types (K := tblBase tbl env U Γ)
    (O := rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ))) _ as .id ρnil har fun k h1 h2 => hty k h2 h1
  have hrowX := typeRow_ind (K := tblBase tbl env U Γ) henv hΓ hP hT hc henv hv htys hls hlen htel
  have hrawX : Raw (tblBase tbl env U Γ) (rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ)))
      (appN (.const (b.types[d]!).name ls) as) .id ρnil
      (.ind (b.types[d]!).name (b.level.inst ls) (es.map fun e => (e.1, e.2.1))) := by
    refine (raw_appN as _ _).2 ⟨es, hrowX, ?_⟩
    rw [← hent]
    exact forall₂_self_map fun e he => ⟨Or.inl VExpr.subst_id.symm, fun t ht => by rw [hx e he] at ht; cases ht⟩
  -- The conversion moves it to the right side's observations.
  have fits : Fits (tblBase tbl env U Γ) (rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ))) Γ .id .id ρnil :=
    ⟨Ctx.SubstEq.id henv hΓ, Ctx.SubstEq.id henv hΓ, fun _ _ hb => hb.elim⟩
  have hobs := ((sound (K := tblBase tbl env U Γ) henv hΓ hv (hX.strong henv hΓ) _ _ _ fits).1 _).1
    (Down.self hrawX)
  obtain ⟨x, hxr, hE⟩ := hobs
  cases hE with
  | ind hm _ hargs =>
    -- The right side's `ind` token comes from the former's row at the right arguments.
    obtain ⟨es', hf', hF'⟩ := (raw_appN as' _ _).1 (hxr _ hm)
    obtain ⟨⟨ls0, -, -, hp⟩, -⟩ := (rowO_fix hP _ _ _).1 hf'
    rw [hT] at hp
    obtain ⟨esP, esI, e, heq, hlP, hlI, -, he⟩ := hp
    have hl' : es'.length = (esP ++ esI).length := by
      rw [forall₂_length hF', har', List.length_map, List.length_append, List.length_append, hlP, hlI]
      simp [SBlock.nparams]
    obtain ⟨rfl, rfl⟩ := lamN_inj heq hl'
    rcases he with he | ⟨_, _, _, _, _, _, _, he, _⟩
    · injection he with _ _ he
      subst he
      have hlen1 : as.length = es.length := by rw [← hent]; simp [entArgs]
      have hl2 := forall₂_length hF'
      refine forall₂_of_get (by rw [har, har']; simp) fun i h1 h2 => ?_
      have hi : i < es.length := by omega
      have hi' : i < (esP ++ esI).length := by omega
      have a1 := forall₂_getElem hargs i (by simpa using hi) (by simpa using hi')
      have a2 := forall₂_getElem hF' i hi' h2
      simp only [List.getElem_map] at a1
      have ha : as[i] = es[i].2.1 := by
        have := List.getElem_of_eq hent.symm (by simpa [entArgs] using h1)
        simpa [entArgs] using this
      rw [VExpr.subst_id] at a2
      have hti := hty i h1 (by omega)
      rw [ha] at hti ⊢
      exact defeqU_of_tmEq hI henv hΓ hti a1.2 a2.1
    · cases he
