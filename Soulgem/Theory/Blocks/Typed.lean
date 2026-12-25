module

public import Soulgem.Theory.Blocks.Closed

/-! The constants of a well-formed block, as closed terms, have the types that the block gives. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} (hE : EnvWF E) (η : Head ζ (.inductive ι))
include hE

theorem Head.blockWF : InductiveWF E (E.get η).block := (hE.entryWF η).block

variable (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)

theorem Head.own_args : IndArgsEq E (E.get η).block.params{ls} (η.own ls) (η.own ls) :=
  ⟨rfl, rfl, ((E.get η).block.forall_paramSubst ls (Defeq E _)).mp (SubstWF.id ((η.blockWF hE).paramClosedWF ls))⟩

theorem Head.formerCtx_ok (s : Fin ι.nsorts) : E[η.formerCtx E s] ⊢ ok :=
  ((η.blockWF hE).indicesTele s).appendCtxWF (η.blockWF hE).paramTele.ctxWF

theorem Head.formerTerm_typed (s : Fin ι.nsorts) :
    E[.nil] ⊢ η.formerTerm E s : (η.formerCtx E s).pi (.sort (E.get η).block.level) := by
  have h := η.own_args hE (.param : Fin ι.nlevels → Level ι.nlevels)
  have hi := (η.blockWF hE).indexVars s h.params
  have hx := Defeq.indDF (a₁ := (η.own .param).subst (Subst.wkN _)) (a₂ := (η.own .param).subst (Subst.wkN _))
    (s := s) rfl rfl (Defeq.params_wkN h.params) hi
  simp only [Inductive.indexTele, Ctx.instL_param] at hx
  erw [Ctx.substN_id] at hx
  have := (CtxWF.teleWF (η.formerCtx_ok hE s))
  refine Ctx.lam_congr this ?_
  rw [Tele.nil_append]
  refine (congrArg (Defeq E _ _ _) (congrArg Expr.sort ?_)).mp hx
  simp [IndArgs.block]

theorem Head.ctorCtx_ok (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : E[η.ctorCtx E s c] ⊢ ok := by
  have h := η.own_args hE (.param : Fin ι.nlevels → Level ι.nlevels)
  have hΓ := (η.blockWF hE).paramClosedWF (.param : Fin ι.nlevels → Level ι.nlevels)
  have := (h.fieldTele hE s c).left.appendCtxWF hΓ
  rwa [Ctx.instL_param] at this

def Head.ctorType (E : Env ζ) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ ι.nlevels 0 :=
  let a := (η.own .param).subst (Subst.wkN _)
  (η.ctorCtx E s c).pi (a.ind s (a.target E s c (Expr.boundVars _ _ 0)))

theorem Head.ctorTerm_typed (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[.nil] ⊢ η.ctorTerm E s c : η.ctorType E s c := by
  have h := η.own_args hE (.param : Fin ι.nlevels → Level ι.nlevels)
  have hΓ := (η.blockWF hE).paramClosedWF (.param : Fin ι.nlevels → Level ι.nlevels)
  have hx := (h.wkN ((η.own .param).fieldTele E s c)).ctor hE (h.fieldVars hE s c hΓ)
  simp only [Ctx.instL_param] at hx
  exact Ctx.lam_congr (CtxWF.teleWF (η.ctorCtx_ok hE s c)) (by rw [Tele.nil_append]; exact hx)

theorem Head.motives_ok : E[η.motiveCtx E ls u] ⊢ ok ∧ MotivesEq E (η.motiveCtx E ls u) (η.motives ls u) (η.motives ls u) := by
  have h := η.own_args hE ls
  have hΓ := (η.blockWF hE).paramClosedWF ls
  have hm (k : ι.Cls) := (h.grp hE k.1).majorPi hE k.2 u
  have ht : TeleWF E (fun _ => True) (E.get η).block.params{ls} (Ctx.ofTypes fun i : Fin ι.nmotives =>
      ((η.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u) :=
    .ofTypes fun i => have ⟨v, hv⟩ := (hm ι.classes[i.val]).left; ⟨v, trivial, hv⟩
  have hok := ht.appendCtxWF hΓ
  refine ⟨hok, h.wkN _, rfl, fun k => ?_⟩
  have hv := CtxWF.var ((ι.classPos k).natAdd ι.nparams) hok
  rw [Ctx.get_append_ofTypes, Expr.wkN_eq_subst, IndArgs.majorPi_subst, IndArgs.grp_subst] at hv
  rw [IndSig.classes_classPos] at hv
  exact hv

theorem Head.elim_ok (hu : (E.get η).block.RecAllowed u) :
    E[η.elimCtx E ls u] ⊢ ok ∧ EliminatorEq E (η.elimCtx E ls u) (η.elim ls u) (η.elim ls u) := by
  obtain ⟨hok, hm⟩ := η.motives_ok hE ls u
  have ht : TeleWF E (fun _ => True) (η.motiveCtx E ls u) (Ctx.ofTypes fun i : Fin ι.nminors =>
      (η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2) :=
    .ofTypes fun i => have ⟨v, hv⟩ := (hm.minorType hE hok ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2).left
      ⟨v, trivial, hv⟩
  have hok' := ht.appendCtxWF hok
  have hm' : MotivesEq E (η.elimCtx E ls u) (η.elim ls u) (η.elim ls u) :=
    ⟨hm.args.wkN _, rfl, (hm.subst (SubstWF.wkN hok (Ctx.ofTypes fun i : Fin ι.nminors =>
      (η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2))).motives⟩
  refine ⟨hok', hm', hu, fun g s c => ?_⟩
  have hv := CtxWF.var ((ι.minorPos ⟨⟨g, s⟩, c⟩).natAdd _) hok'
  rw [Ctx.get_append_ofTypes, Expr.wkN_eq_subst, Eliminator.minorType_subst] at hv
  rw [IndSig.minors_minorPos] at hv
  exact hv

def Head.recType (E : Env ζ) (k : ι.Cls) : Expr ζ ℓ 0 :=
  (η.recCtx E ls u k).pi (Inductive.motiveResult (((η.elim ls u).subst (Subst.wkN (ι.ar k + 1))).motive k)
    (fun i => .var ((i.natAdd _).castSucc)) (.var (Fin.last _)))

theorem Head.recTerm_typed (hu : (E.get η).block.RecAllowed u) (k : ι.Cls) :
    E[.nil] ⊢ η.recTerm E ls u k : η.recType ls u E k := by
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE k.1
  have hc : E[η.recCtx E ls u k] ⊢ ok := (ha.majorTele hE k.2).left.appendCtxWF hok
  have hF := he.subst (σ := Subst.wkN (ι.ar k + 1)) (Δ := η.recCtx E ls u k)
    (SubstWF.wkN (k := ι.ar k + 1) hok (((((η.elim ls u).args.grp E k.1).block E).indexTele
      ((η.elim ls u).args.grp E k.1).levels k.2 ((η.elim ls u).args.grp E k.1).params).snoc
      ((((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))))
  refine Ctx.lam_congr (CtxWF.teleWF hc) ?_
  rw [Tele.nil_append]
  have hg : ((η.elim ls u).subst (Subst.wkN (ι.ar k + 1))).args.grp E k.1 =
      ((η.elim ls u).args.grp E k.1).subst (Subst.wkN (ι.ar k + 1)) := (IndArgs.grp_subst ..).symm
  have hw (e : Expr ζ ℓ ι.nbefore) : (e.subst (Subst.wkN (ι.ar k))).subst Subst.wk = e.subst (Subst.wkN (ι.ar k + 1)) := by
    rw [Expr.subst_subst]; rfl
  have hp : ((((η.elim ls u).args.grp E k.1).params.comp (Subst.wkN (ι.ar k))).comp Subst.wk) =
      ((η.elim ls u).args.grp E k.1).params.comp (Subst.wkN (ι.ar k + 1)) := funext fun p => hw _
  refine Defeq.recr hF.args rfl hF.allowed hF.motives hF.minors (fun i => ?_) ?_
  · have := ((hE.entryWF ((η.elim ls u).args.grp E k.1).head).block.indexVars k.2 (Γ := η.elimCtx E ls u) ha.params i).wk
      ((((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))
    rw [← Expr.subst_wk, ← Expr.subst_wk, Inductive.indexType_subst] at this
    rw [hg]
    exact (congrArg (fun q => E[η.recCtx E ls u k] ⊢ .var ((i.natAdd ι.nbefore).castSucc) :
      (((η.elim ls u).args.grp E k.1).block E).indexType ((η.elim ls u).args.grp E k.1).levels k.2 q
        (fun i => .var ((i.natAdd ι.nbefore).castSucc)) i) hp).mp this
  · have := CtxWF.varLast (t := (((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0)) hc
    rw [← Expr.subst_wk, IndArgs.ind_subst] at this
    rw [hg]
    exact (congrArg (fun q => E[η.recCtx E ls u k] ⊢ .var (Fin.last _) :
      .ind ((η.elim ls u).args.grp E k.1).head k.2 ((η.elim ls u).args.grp E k.1).levels q
        (fun i => .var ((i.natAdd ι.nbefore).castSucc))) hp).mp this

def Head.ruleType (E : Env ζ) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) : Expr ζ ℓ 0 :=
  (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c).pi
    (((η.elim ls u).subst (Subst.wkN _)).iotaType E g s c (Expr.boundVars _ _ 0))

theorem Head.ruleTerm_typed (hu : (E.get η).block.RecAllowed u) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts)
    (c : Fin ((ι.sigOf g).nctors s)) : E[.nil] ⊢ η.ruleTerm E ls u g s c : η.ruleType ls u E g s c := by
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE g
  have hc := (ha.fieldTele hE s c).left.appendCtxWF hok
  have hF := he.subst (SubstWF.wkN hok (((η.elim ls u).args.grp E g).fieldTele E s c))
  refine Ctx.lam_congr (CtxWF.teleWF hc) ?_
  rw [Tele.nil_append]
  refine hF.iotaRhs hE hc ?_
  have := ha.fieldVars hE s c hok
  rwa [IndArgs.grp_subst] at this

end Metalean
