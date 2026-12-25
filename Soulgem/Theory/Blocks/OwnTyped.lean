module

public import Soulgem.Theory.Blocks.Transfer
public import Soulgem.Theory.Blocks.Typed
public import Soulgem.Theory.Blocks.TheBlocks
public import Soulgem.Theory.Blocks.ClosedStruct

/-! The types of the members of a record against those that the block gives them. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} (hE : EnvWF E) (η : Head ζ (.inductive ι))

theorem Defeq.castTy' {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} (h : E[Γ] ⊢ a ≡ b : A) (e : A = B) :
    E[Γ] ⊢ a ≡ b : B := e ▸ h

theorem Ctx.pi_append' {ℓ a b k : Nat} (Θ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b (b + k)) (e : Expr ζ ℓ (b + k)) :
    (Θ ++ Δ).pi e = Θ.pi (Δ.pi e) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih => exact ih (.forallE A e)

theorem Defeq.closed_apps {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ 0 m} {f : Expr ζ ℓ 0} {B : Expr ζ ℓ m}
    {xs : Subst ζ ℓ m n} (h : E[.nil] ⊢ f : Θ.pi B) (hx : E[Γ] ⊢ xs ⊣ Θ) : E[Γ] ⊢ f.wkClosed.apps xs : B.subst xs := by
  induction Θ with
  | nil =>
    have := h.wkClosed (Γ := Γ)
    rw [Expr.apps_zero]
    exact this.castTy' (Expr.subst_closed ..).symm
  | snoc Θ A ih =>
    have h1 := ih (B := .forallE A B) (xs := fun i => xs i.castSucc) h hx.init
    have h2 := hx (Fin.last _)
    rw [Expr.apps_last]
    rw [Ctx.get_last, Expr.wk_subst] at h2
    refine (Defeq.app h1 h2).castTy' ?_
    rw [Expr.inst_subst_lift]
    exact congrArg B.subst (Subst.extend_wk_comp xs)

theorem Ctx.get_castAdd {ℓ n k : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k)) (v : Var n) :
    (Γ ++ Δ).get (v.castAdd k) = (Γ.get v).wkN k := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih => exact (Ctx.get_castSucc (Γ ++ Δ) t (v.castAdd k)).trans (congrArg Expr.wk ih)

def Inductive.ctorBody (J : Inductive ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Expr ζ ι.nlevels (ι.nparams + ι.nsorts) :=
  (J.types.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (J.types.target s c))

theorem InductiveWF.result {J : Inductive ζ ι} (h : InductiveWF E J) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[J.ctx ++ J.types.tele s c _ le_rfl] ⊢ (Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (J.types.target s c) :
      .sort J.types.level := by
  have hΓ : E[J.ctx ++ J.types.tele s c _ le_rfl] ⊢ ok := (h.tele s c _ le_rfl).appendCtxWF h.ctxWF
  have hv := CtxWF.var ((s.natAdd ι.nparams).castAdd (ι.nfields s c)) hΓ
  have e : (J.ctx ++ J.types.tele s c _ le_rfl).get ((s.natAdd ι.nparams).castAdd (ι.nfields s c)) =
      ((J.types.indices s).pi (.sort J.types.level)).subst (fun v => .var ((v.castAdd _).castAdd _)) := by
    rw [Ctx.get_castAdd, Inductive.ctx, Group.fams, Ctx.get_append_ofTypes, Expr.wkN_eq_rename, Expr.wkN_eq_rename,
      Expr.rename_rename, ← Expr.subst_vars]
    rfl
  rw [e] at hv
  have := Ctx.pi_applyFamily (xs₁ := J.types.target s c) (xs₂ := J.types.target s c) hv fun i => h.targets s c i
  simpa using this

theorem InductiveWF.ctorBody {J : Inductive ζ ι} (h : InductiveWF E J) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[J.ctx] ⊢ J.ctorBody s c typ :=
  let ⟨u, hu⟩ := Ctx.pi_isType ((h.tele s c _ le_rfl).appendCtxWF h.ctxWF) (h.result s c)
  ⟨u, hu⟩

def Head.applied (E : Env ζ) (s : Fin ι.nsorts) : Expr ζ ι.nlevels ι.nparams :=
  (η.formerTerm E s).wkClosed.apps Subst.id

include hE

theorem Head.applied_eq (s : Fin ι.nsorts) :
    E[(E.get η).block.params] ⊢ η.applied E s ≡ (η.own .param).former E s :
      ((E.get η).block.indices s).pi (.sort (E.get η).block.level) := by
  have hB := η.blockWF hE
  have hΓ : E[(E.get η).block.params] ⊢ ok := hB.paramTele.ctxWF
  have h1 := η.formerTerm_typed hE s
  rw [Head.formerCtx, Ctx.pi_append'] at h1
  have h2 : E[(E.get η).block.params] ⊢ η.applied E s : ((E.get η).block.indices s).pi (.sort (E.get η).block.level) :=
    (h1.closed_apps (SubstWF.id hΓ)).castTy' (Expr.subst_id _)
  have h3 : η.formerTerm E s = (E.get η).block.params.lam (((E.get η).block.indices s).lam
      (((η.own .param).subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0))) := by
    rw [Head.formerTerm, Head.formerCtx, Ctx.lam_append]
  have h4 := h2
  unfold Head.applied at h4 ⊢
  rw [h3] at h4 ⊢
  have h5 := (h4.lam_use hE hΓ).2
  rw [Expr.subst_id] at h5
  have e : (η.own .param).former E s = ((E.get η).block.indices s).lam
      (((η.own .param).subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0)) := by
    unfold IndArgs.former Inductive.indexTele
    rw [Ctx.instL_param]
    erw [Ctx.substN_id]
  rw [e]
  exact h5

theorem Head.applied_base : E[(E.get η).block.params] ⊢ Fin.append Subst.id (η.applied E) ≡ (η.own .param).base E ⊣
    (E.get η).block.ctx := by
  have hB := η.blockWF hE
  unfold Inductive.ctx IndArgs.base
  refine SubstEq.extendFamily (SubstWF.id hB.paramTele.ctxWF) fun s => ?_
  have := η.applied_eq hE s
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst] using this

theorem Head.ctorType_eq (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, E[(E.get η).block.params] ⊢ ((E.get η).block.ctorBody s c).subst (Fin.append Subst.id (η.applied E)) ≡
      ((η.own .param).fieldTele E s c).pi
        (((η.own .param).subst (Subst.wkN _)).ind s (((η.own .param).subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))) : .sort u := by
  have hB := η.blockWF hE
  have hΓ : E[(E.get η).block.params] ⊢ ok := hB.paramTele.ctxWF
  obtain ⟨u, hu⟩ := hB.ctorBody s c
  have h1 := hu.substitution_congr hB.ctxWF (η.applied_base hE)
  let a := η.own (.param : Fin ι.nlevels → Level ι.nlevels)
  have ha : IndArgsEq E (E.get η).block.params a a := by
    have := η.own_args hE (.param : Fin ι.nlevels → Level ι.nlevels)
    rwa [Ctx.instL_param] at this
  have e : ((E.get η).block.ctorBody s c).subst (a.base E) = (a.fieldTele E s c).pi
      (((a.subst (Subst.wkN _)).former E s).apps ((a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))) := by
    unfold Inductive.ctorBody
    rw [Ctx.pi_subst]
    congr 1
    · rw [Expr.subst_apps]
      congr 1
      · rw [← IndArgs.former_subst]
        simp only [Expr.subst, IndArgs.base, Subst.liftN_castAdd, Fin.append_right]
        exact Expr.wkN_eq_subst _ _
      · funext i
        simp only [IndArgs.target, IndArgs.block, a, Expr.instL_param]
        congr 1
        funext v
        cases v using Fin.addCases with
        | left v =>
          simp only [Subst.liftN_castAdd, Fin.append_left]
          exact (Expr.wkN_eq_subst _ _).trans (congrFun (IndArgs.base_subst (E := E) (a := a) (σ := Subst.wkN _)) v)
        | right v => simp [Expr.boundVars]
    · unfold IndArgs.fieldTele Group.tele
      rw [Ctx.ofEntries_substN]
      congr 1
      funext f
      simp [IndArgs.block, a]
  have hf := (ha.fieldTele hE s c)
  have hΓ' := hf.left.appendCtxWF hΓ
  have ha' := ha.wkN (a.fieldTele E s c)
  have h3 := (a.subst (Subst.wkN _)).former_apps hE hΓ' (s := s) (is := (a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))
    ha'.params (ha'.target hE (ha.fieldVars hE s c hΓ))
  obtain ⟨v, hv⟩ := hf.pi h3
  rw [← e] at hv
  exact ⟨u, h1.trans (hv.retype hE hΓ h1.right)⟩

end Metalean
