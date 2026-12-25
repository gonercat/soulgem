module

public import Soulgem.Theory.Blocks.Cut
public import Soulgem.Theory.Blocks.OwnTyped
public import Soulgem.Theory.Blocks.BlockLaws
public import Soulgem.Theory.Blocks.Check

/-! The types and the constructors of a record have the types that the record says. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₁ ζ₂ : Sigs} {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig}

theorem TeleEq.map {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {Γ : Ctx ζ₁ ℓ 0 n} {Δ₁ Δ₂ : Ctx ζ₁ ℓ n m}
    (h : TeleEq E₁ Γ Δ₁ Δ₂) : TeleEq E₂ (Γ.map pre.sigs) (Δ₁.map pre.sigs) (Δ₂.map pre.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .snoc ih ⟨u, by simpa using h.map pre⟩

theorem closed_member {B : Blocks Φ} {E : Env ζ} {pl : Place} {ps : List Name} {t : Tree} (h : ps.length = ℓ)
    (hi : t.levelsIn ps ∧ ps.Nodup) {A x : Expr ζ ℓ 0} (hg : go (interp B E pl (levelAt ps)) noVal ([]) t = some A)
    (hx : E[.nil] ⊢ x : A) : ∃ t' A', (⟨ℓ, x⟩ : Σ nl, Expr ζ nl 0) = ⟨ps.length, t'⟩ ∧
      trClosed B E pl ps t = some A' ∧ E[.nil] ⊢ t' : A' := by
  subst h
  exact ⟨x, A, rfl, by rw [trClosed, ite_eq_left hi]; exact hg, hx⟩

theorem Tree.cut_rest_atoms : ∀ {k : Nat} {t f r : Tree}, t.cut k = some (f, r) → t.atoms = ∅ → r.atoms = ∅
  | 0, t, f, r, h, ha => by cases h; exact ha
  | k + 1, .pi A b, f, r, h, ha => by
    obtain ⟨⟨f', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact cut_rest_atoms h1 (Set.union_empty_iff.mp ha).2

def SameParams (Φ : Table) (E : Env ζ) (pl : Place) (I : Inductive ζ ι) (ps : List Name) (t : Tree) : Prop :=
  ∃ f r Θ, t.cut ι.nparams = some (f, r) ∧ readAt Φ E pl ps noVal ([]) f = some (Θ.pi .prop) ∧ TeleEq E .nil I.params Θ

theorem readAt_go {E : Env ζ} {pl : Place} {ps : List Name} {v : Val ζ ℓ n} {bv t e} (h : readAt Φ E pl ps v bv t = some e) :
    t.levelsIn ps ∧ go (interp (blockTerms Φ) E pl (levelAt ps)) v bv t = some e := by
  unfold readAt at h
  split at h
  · next hi => exact ⟨hi.1, h⟩
  · cases h

section
variable {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j)
  (hE₁ : EnvWF E₁) (hE : EnvWF E₂) {I : Inductive ζ₁ ι} (hI : InductiveWF E₁ I) {η : Head ζ₂ (.inductive ι)}
  (hη : (E₂.get η).block = I.map pre.sigs) {b : RawBlock} (hx : Exact Φ E₁ pl₁ b I)
include hp hE₁ hE hI hη hx

theorem Exact.type_member {s : Fin ι.nsorts} {t : IndType} (ht : b.types[s.val]? = some t)
    (hs : SameParams Φ E₁ pl₁ I t.params t.type) :
    ∃ A, go (interp (blockTerms Φ) E₂ pl₂ (levelAt t.params)) noVal ([]) t.type = some A ∧ E₂[.nil] ⊢ η.formerTerm E₂ s : A := by
  obtain ⟨f, r, A, hc, h1, hA⟩ := hx.types s t ht
  obtain ⟨u, hA⟩ := TypeEq.defeq hE₁ hI.paramTele.ctxWF hA
  obtain ⟨f', r', Θ, hc', h2, hΘ⟩ := hs
  rw [hc] at hc'; cases hc'
  have T := interp_longer (blockTerms_lawful (Φ := Φ)) pre hp (levelAt t.params : Name → Level ι.nlevels)
  have g1 := go_later T (readAt_go h1).2
  have g2 := go_later T (readAt_go h2).2
  have hbv : (paramVars ι.nparams 0 : List (Expr ζ₁ ι.nlevels _)).map (·.map pre.sigs) = paramVars ι.nparams 0 := by
    simp [paramVars, List.map_ofFn, Function.comp_def]
  rw [hbv] at g1
  rw [Ctx.map_pi] at g2
  refine ⟨_, go_closed_binders _ hc g2 g1, ?_⟩
  have h3 := η.formerTerm_typed hE s
  rw [Head.formerCtx, Ctx.pi_append', hη] at h3
  have h4 := hA.map pre
  rw [Ctx.map_pi] at h4
  have h5 : TeleEq E₂ .nil (I.map pre.sigs).params (Θ.map pre.sigs) := TeleEq.map pre hΘ
  obtain ⟨v, h6⟩ := h5.pi (u := u) (by rw [Tele.nil_append]; exact h4.symm)
  exact .defeqDF h6 h3

omit hE₁ hI in
theorem Exact.ctor_member {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {t : IndType} {k : Ctor} (ht : b.types[s.val]? = some t)
    (hk : (b.ctorsOf t.name)[c.val]? = some k) (hs : SameParams Φ E₁ pl₁ I k.params k.type)
    (hn : b.types.length = ι.nsorts) (ha : k.type.atoms = ∅)
    (hS : ∀ (s' : Fin ι.nsorts) t', b.types[s'.val]? = some t' →
      (interp (blockTerms Φ) E₂ pl₂ (levelAt k.params)).const t'.name (k.params.map fun u => levelAt k.params u) =
        some (η.formerTerm E₂ s')) :
    ∃ A, go (interp (blockTerms Φ) E₂ pl₂ (levelAt k.params)) noVal ([]) k.type = some A ∧ E₂[.nil] ⊢ η.ctorTerm E₂ s c : A := by
  obtain ⟨f, r, _, hc, -, h1⟩ := hx.ctors s c t k ht hk
  obtain ⟨f', r', Θ, hc', h2, hΘ⟩ := hs
  rw [hc] at hc'; cases hc'
  have hr : r.atoms = ∅ := Tree.cut_rest_atoms hc ha
  have T := interp_longer (blockTerms_lawful (Φ := Φ)) pre hp (levelAt k.params : Name → Level ι.nlevels)
  have g2 := go_later T (readAt_go h2).2
  rw [Ctx.map_pi] at g2
  have g1 : go (interp (blockTerms Φ) E₂ pl₂ (levelAt k.params)) noVal (paramVars ι.nparams 0) r =
      some (later pre.sigs (Fin.append Subst.id (η.applied E₂)) (I.ctorBody s c)) := by
    refine go_longer_own T r ?_ le_rfl ?_ ?_ (readAt_go h1).2
    · exact hr
    · intro i a h
      obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.mp h
      simp only [paramVars, List.length_ofFn] at h3
      rw [List.getElem?_eq_getElem (by simpa [paramVars] using h3)]
      simp only [paramVars, List.getElem_ofFn, later, Expr.map, Expr.subst]
      congr 1
      exact (Fin.append_left Subst.id (η.applied E₂) ⟨ι.nparams - 1 - i, by omega⟩).symm
    · intro i hi a h
      rw [List.length_map, hn] at hi
      simp only [ownVal, hi, dite_true, Option.some.injEq] at h
      subst h
      have h4 : i < b.types.length := hn ▸ hi
      have h5 := hS ⟨i, hi⟩ _ (List.getElem?_eq_getElem h4)
      have h6 : (b.types.map (·.name)).getD i .anonymous = b.types[i].name := by simp [h4]
      rw [h6, Tree.ownApp, apps_go _ _ _ (t' := (η.formerTerm E₂ ⟨i, hi⟩).wkClosed) (as' := List.ofFn (Subst.id : Subst ζ₂ ι.nlevels ι.nparams _))]
      · rw [appL_eq_apps _ _ (List.length_ofFn)]
        simp only [later, Expr.map, Expr.subst]
        refine congrArg some (Eq.trans ?_ (Fin.append_right Subst.id (η.applied E₂) ⟨i, hi⟩).symm)
        unfold Head.applied
        congr 1
        funext j
        exact congrFun (toFn_ofFn _) j
      · simp only [go, List.map_map]
        have : (k.params.map ((·.eval (levelAt k.params : Name → Level ι.nlevels)) ∘ RawLevel.param)) =
            k.params.map fun u => levelAt k.params u := rfl
        have h7 : (interp (blockTerms Φ) E₂ pl₂ (levelAt k.params : Name → Level ι.nlevels)).lv = levelAt k.params := rfl
        rw [h7, this, h5]; rfl
      · refine List.forall₂_iff_get.mpr ⟨by simp, fun j h1 h2 => ?_⟩
        have hj : j < ι.nparams := by simpa using h2
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn, go, paramVars]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
        refine congrArg (fun v => some (Expr.var v)) ?_
        exact Fin.ext (by simp; omega)
  refine ⟨_, go_closed_binders _ hc g2 g1, ?_⟩
  have h3 := η.ctorTerm_typed hE s c
  have h4 : η.ctorType E₂ s c = (I.map pre.sigs).params.pi (((η.own .param).fieldTele E₂ s c).pi
      (((η.own .param).subst (Subst.wkN _)).ind s (((η.own .param).subst (Subst.wkN _)).target E₂ s c (Expr.boundVars _ _ 0)))) := by
    unfold Head.ctorType Head.ctorCtx
    rw [Ctx.pi_append', hη]
  obtain ⟨u, h5⟩ := η.ctorType_eq hE s c
  have h6 : TeleEq E₂ .nil (I.map pre.sigs).params (Θ.map pre.sigs) := TeleEq.map pre hΘ
  have h7 : later pre.sigs (Fin.append Subst.id (η.applied E₂)) (I.ctorBody s c) =
      ((E₂.get η).block.ctorBody s c).subst (Fin.append Subst.id (η.applied E₂)) := by
    rw [hη]
    unfold later Inductive.ctorBody
    congr 1
    rw [Ctx.map_pi, Expr.map_apps]
    unfold Group.tele
    rw [Ctx.ofEntries_map]
    rfl
  rw [h7]
  rw [hη] at h5 ⊢
  obtain ⟨v, h8⟩ := h6.pi (u := u) (by rw [Tele.nil_append]; exact h5.symm)
  rw [h4] at h3
  exact .defeqDF h8 h3

end

end Soulgem
