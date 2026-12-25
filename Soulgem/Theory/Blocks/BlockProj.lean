module

public import Soulgem.Theory.Blocks.BlockStruct
public import Soulgem.Theory.Blocks.Placed
public import Metalean.SubjectReduction

/-! Projecting the next constructor argument, also in a proposition with few projectable fields. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem Defeq.lam_next (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {Θ : Ctx ζ ℓ 0 m} {e : Expr ζ ℓ m} {as : List (Expr ζ ℓ n)} {X}
    {xs : Subst ζ ℓ m n} (hl : as.length < m) (hx : ∀ i (h : i < as.length), as[i] = xs ⟨i, Nat.lt_trans h hl⟩)
    (h : E[Γ] ⊢ appL (Θ.lam e).wkClosed as : X) :
    ∃ C, E[Γ] ⊢ X ≡ .forallE ((Θ.get ⟨as.length, hl⟩).subst xs) C typ := by
  induction Θ with
  | nil => cases hl
  | @snoc m Θ A ih =>
    have pre : ∀ B : Expr ζ ℓ m, B.wk.subst xs = B.subst fun i => xs i.castSucc := fun B => by
      conv_lhs => rw [← Subst.extend_wk_comp xs]
      exact Expr.wk_subst_extend _ _ _
    by_cases hm : as.length = m
    · subst hm
      rw [appL_eq_apps _ _ rfl] at h
      obtain ⟨C, _, _, hπ⟩ := (h.lam_use hE hΓ (e := .lam A e)).2.right.lam_inv
      refine ⟨C, ?_⟩
      rw [show (⟨as.length, hl⟩ : Fin (as.length + 1)) = Fin.last _ from rfl, Ctx.get_last, pre,
        show (fun i : Fin as.length => xs i.castSucc) = toFn as rfl from funext fun i => (hx i.val i.isLt).symm]
      exact hπ
    · obtain ⟨C, h1⟩ := ih (e := .lam A e) (xs := fun i => xs i.castSucc) (by omega) hx h
      refine ⟨C, ?_⟩
      rw [Ctx.get_snoc Θ A _ hm, pre]
      exact h1

variable {η : Head ζ (.inductive ι)} {us : Param ι.nlevels → Level ℓ} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ps : Subst ζ ℓ ι.nparams n}

theorem Head.ctorCtx_field (fs : Subst ζ ℓ (ι.nfields s c) n) (f : Fin (ι.nfields s c)) :
    (Ctx.get (f.natAdd ι.nparams) ((η.ctorCtx E s c){us})).subst (Fin.append ps fs) =
      (⟨η, us, ps⟩ : IndArgs ζ ℓ n ι).fieldType E s c fs f := by
  rw [Head.ctorCtx_instL, IndArgs.get_fieldTele, IndArgs.fieldType_subst, IndArgs.subst_subst, Subst.wkN_comp_append]
  congr 1
  funext i
  exact Fin.append_right ps fs i

theorem Expr.chain_list (M a : Expr ζ ℓ n) (ps : Subst ζ ℓ ι.nparams n) (i : Nat) :
    (M.apps ps).chain a i = appL M (List.ofFn ps ++ (List.range i).map fun j => .proj j a) := by
  induction i with
  | zero =>
    simp only [chain, List.range_zero, List.map_nil, List.append_nil]
    exact ((appL_eq_apps M (List.ofFn ps) List.length_ofFn).trans
      (congrArg M.apps (funext fun i => by simp [toFn]))).symm
  | succ i ih => rw [chain, ih, List.range_succ, List.map_append, ← List.append_assoc]; exact (appL_append M _ (.cons (.proj i a) .nil)).symm

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem Defeq.proj_allowed {a t : Expr ζ ℓ n} (h : Projectible ι s c) {f : Fin (ι.nfields s c)}
    (ha : E[Γ] ⊢ a : .ind η s us ps h.indices) (ht : E[Γ] ⊢ .proj f.val a : t) :
    (E.get η).block.ProjAllowed s c f us := by
  obtain ⟨ι', b, s', c', h', f', hf, hw, -, hm, -⟩ := ht.proj_typed hE
  have e := Defeq.uniqTy hE hΓ hm ha
  obtain ⟨rfl, -, hs⟩ := TypeEq.ind_head (a₂ := ⟨η, us, ps⟩) hE hΓ e
  obtain rfl := eq_of_heq hs
  obtain rfl := h.ctor_unique c'
  obtain rfl := Fin.ext hf
  obtain ⟨hh, hl, -⟩ := (TypeEq.ind_inj (a₂ := ⟨η, us, ps⟩) hE hΓ e).1
  cases b; cases hh; cases hl
  exact hw

omit hE hΓ in
theorem Head.chain_down {M a : Expr ζ ℓ n} : ∀ k {i X}, E[Γ] ⊢ M.chain a (i + 1 + k) : X →
    ∃ D C, E[Γ] ⊢ M.chain a i : .forallE D C ∧ E[Γ] ⊢ .proj i a : D
  | 0, _, _, h => let ⟨D, C, h1, h2, _⟩ := Defeq.app_inv h; ⟨D, C, h1, h2⟩
  | k + 1, _, _, h => let ⟨_, _, h1, _⟩ := Defeq.app_inv h; Head.chain_down k h1

theorem Head.chain_next {T : Expr ζ ι.nlevels 0} (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType us ps p)
    (hT : E[.nil] ⊢ η.ctorTerm E s c : T) (h : Projectible ι s c) {a : Expr ζ ℓ n}
    (ha : E[Γ] ⊢ a : .ind η s us ps h.indices) {i : Nat} {D C}
    (hi : E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a i : .forallE D C)
    (hw : (∀ f, (E.get η).block.ProjAllowed s c f us) ∨ (∃ t, E[Γ] ⊢ .proj i a : t) ∨ E[Γ] ⊢ D : .prop) :
    i < ι.nfields s c ∧ E[Γ] ⊢ .proj i a : D := by
  have below : ∀ f : Fin (ι.nfields s c), f.val < i → (E.get η).block.ProjAllowed s c f us := fun f hf => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hf)
    obtain ⟨_, _, -, h2⟩ := Head.chain_down k hi
    exact Defeq.proj_allowed hE hΓ h ha h2
  by_cases hlt : i < ι.nfields s c
  swap
  · exact Head.chain_field hE hΓ hp hT h (fun f => below f (by omega)) ha hi
  let f : Fin (ι.nfields s c) := ⟨i, hlt⟩
  let b : IndArgs ζ ℓ n ι := ⟨η, us, ps⟩
  have hb : IndArgsEq E Γ b b := ⟨rfl, rfl, hp⟩
  have hty : E[Γ] ⊢ D ≡ b.projType E s c a f typ := by
    have h1 := hi
    rw [Expr.chain_list, ctorTerm, Ctx.lam_instL] at h1
    obtain ⟨C', h2⟩ := h1.lam_next hE hΓ (xs := Fin.append ps fun j => .proj j.val a) (by simp; omega) fun j hj => by
      by_cases hj' : j < ι.nparams
      · rw [List.getElem_append_left (by simpa using hj'), List.getElem_ofFn]
        exact (Fin.append_left ps _ ⟨j, hj'⟩).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj')
        rw [List.getElem_append_right (by simp)]
        have hk : k < ι.nfields s c := by simp at hj; omega
        exact .trans (by simp) (Fin.append_right ps (fun j : Fin (ι.nfields s c) => Expr.proj j.val a) ⟨k, hk⟩).symm
    have h3 := (h2.forallE_inj hE hΓ).1
    rw [show (⟨_, _⟩ : Fin (ι.nparams + ι.nfields s c)) = f.natAdd ι.nparams from Fin.ext (by simp [f]), Head.ctorCtx_field] at h3
    exact h3
  have hs : E[Γ] ⊢ b.projType E s c a f : .sort ((E.get η).block.types.fieldLevel s c f){us} :=
    hb.fieldType hE f fun g hg => hb.proj hE h g (below g hg) ha
  have hf : (E.get η).block.ProjAllowed s c f us := by
    rcases hw with hw | ⟨t, hw⟩ | hw
    · exact hw f
    · exact Defeq.proj_allowed (f := f) hE hΓ h ha hw
    · intro hz g hg
      rcases Nat.lt_or_eq_of_le (show g.val ≤ i from hg) with hg | hg
      · exact below g hg hz g (Nat.le_refl _)
      · obtain rfl : g = f := Fin.ext hg
        exact (TypeEq.level_eq hE hΓ hty hw hs).symm
  exact ⟨hlt, hty.symm.conv (hb.proj hE h f hf ha)⟩

end Metalean
