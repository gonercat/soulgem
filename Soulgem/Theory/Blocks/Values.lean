module

public import Soulgem.Theory.Blocks.Typed

/-! A typed member of a block is the closed term of its constant, applied to the arguments. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem Defeq.value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} {Θ : Ctx ζ ℓ' 0 m} {e : Expr ζ ℓ' m} {T : Expr ζ ℓ' 0}
    (us : Param ℓ' → Level ℓ) {xs : Subst ζ ℓ m n} {v X : Expr ζ ℓ n} (h : E[.nil] ⊢ Θ.lam e : T)
    (hx : E[Γ] ⊢ xs ⊣ Θ{us}) (hv : e{us}.subst xs = v) (ht : E[Γ] ⊢ v : X) :
    E[Γ] ⊢ (Θ.lam e){us}.wkClosed.apps xs ≡ v : X := by
  have h1 := h.instLevel us
  rw [Ctx.lam_instL] at h1 ⊢
  obtain ⟨Y, h2⟩ := h1.lam_value hE hΓ hx
  rw [hv] at h2
  exact (h2.symm.retype hE hΓ ht).symm

theorem Head.ind_value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {us : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {is X} (h : E[Γ] ⊢ .ind η s us ps is : X) :
    E[Γ] ⊢ (η.formerTerm E s){us}.wkClosed.apps (Fin.append ps is) ≡ .ind η s us ps is : X := by
  obtain ⟨ha, hi⟩ := Defeq.ind_inj (a₁ := ⟨η, us, ps⟩) (a₂ := ⟨η, us, ps⟩) hE hΓ h
  refine (η.formerTerm_typed hE s).value hE hΓ us (Inductive.indexSubstEq ha.params hi) ?_ h
  simp [IndArgs.ind, funext_iff, Subst.wkN, Expr.boundVars, Subst.comp]

theorem Head.ctor_value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {us : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {fs X}
    (h : E[Γ] ⊢ .ctor η s c us ps fs : X) :
    E[Γ] ⊢ (η.ctorTerm E s c){us}.wkClosed.apps (Fin.append ps fs) ≡ .ctor η s c us ps fs : X := by
  have hr := Defeq.ctor_result (a₂ := ⟨η, us, ps⟩) h
  have ha := ((hr.symm.trans hr).ind_inj hE hΓ).1
  have hf := (Defeq.ctor_typed (a := ⟨η, us, ps⟩) hE h).2
  refine (η.ctorTerm_typed hE s c).value hE hΓ us ?_ ?_ h
  · rw [ctorCtx, Ctx.instL_append]
    erw [IndArgs.fieldTele_instL]
    refine SubstEq.extendFamily (Inductive.paramSubstEq ha.params) fun f => ?_
    have := hf f
    simp only [IndArgs.fieldTele, IndArgs.fieldType, Ctx.proj_ofEntries, Expr.subst_subst, Subst.liftN_comp_append,
      IndArgs.base_subst] at this ⊢
    exact this
  · simp [IndArgs.ctor, funext_iff, Subst.wkN, Expr.boundVars, Subst.comp]

def Eliminator.before (F : Eliminator ζ ℓ n ι) : Subst ζ ℓ ι.nbefore n :=
  Fin.append (Fin.append F.args.params fun i => F.motive ι.classes[i.val])
    fun i => F.minor ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2

theorem Head.elimAt_before {η : Head ζ (.inductive ι)} {F : Eliminator ζ ℓ n ι} {ls : Fin ι.nlevels → Level ℓ'}
    {u : Level ℓ'} {us : Param ℓ' → Level ℓ} (hη : F.args.head = η) (hl : F.args.levels = fun i => (ls i){us})
    (hu : F.level = u{us}) : η.elimAt ls u us F.before = F := by
  obtain ⟨⟨hd, lv, ps⟩, l, mo, mi⟩ := F
  dsimp only at hη hl hu
  subst hη hl hu
  have e1 : ((hd.elim ls u){us}.subst (Eliminator.before ⟨⟨hd, fun i => (ls i){us}, ps⟩, u{us}, mo, mi⟩)).args =
      ⟨hd, fun i => (ls i){us}, ps⟩ := by
    refine congrArg (IndArgs.mk hd _) (funext fun p => ?_)
    have := (Fin.append_left (Fin.append ps fun i => mo ι.classes[i.val])
      (fun i => mi ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2) (p.castAdd _)).trans (Fin.append_left ps _ p)
    exact this
  have e2 : ((hd.elim ls u){us}.subst (Eliminator.before ⟨⟨hd, fun i => (ls i){us}, ps⟩, u{us}, mo, mi⟩)).motive = mo := by
    funext k
    have := ((Fin.append_left (Fin.append ps fun i => mo ι.classes[i.val])
      (fun i => mi ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2) ((ι.classPos k).natAdd _)).trans
      (Fin.append_right ps _ (ι.classPos k))).trans (congrArg mo (ι.classes_classPos k))
    exact this
  have e3 : ((hd.elim ls u){us}.subst (Eliminator.before ⟨⟨hd, fun i => (ls i){us}, ps⟩, u{us}, mo, mi⟩)).minor = mi := by
    funext g s c
    have := (Fin.append_right (Fin.append ps fun i => mo ι.classes[i.val])
      (fun i => mi ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2) (ι.minorPos ⟨⟨g, s⟩, c⟩)).trans
      (congrArg (fun m : ι.Minor => mi m.1.1 m.1.2 m.2) (ι.minors_minorPos ⟨⟨g, s⟩, c⟩))
    exact this
  exact congr (congr (congrArg (fun a => Eliminator.mk a u{us}) e1) e2) e3

theorem EliminatorEq.before_ok (hE : EnvWF E) {F : Eliminator ζ ℓ n ι} (h : EliminatorEq E Γ F F)
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ'}
    {u : Level ℓ'} {us : Param ℓ' → Level ℓ} (hη : F.args.head = η) (hl : F.args.levels = fun i => (ls i){us})
    (hu : F.level = u{us}) : E[Γ] ⊢ F.before ⊣ (η.elimCtx E ls u){us} := by
  obtain ⟨⟨hd, lv, ps⟩, l, mo, mi⟩ := F
  dsimp only at hη hl hu
  subst hη hl hu
  have ha : ((hd.own ls){us}).subst ps = ⟨hd, fun i => (ls i){us}, ps⟩ := rfl
  have h0 : E[Γ] ⊢ ps ⊣ (E.get hd).block.params{ls}{us} := by
    rw [Ctx.instL_instL]; exact Inductive.paramSubstEq h.args.params
  have h1 : E[Γ] ⊢ Fin.append ps (fun i => mo ι.classes[i.val]) ⊣ (hd.motiveCtx E ls u){us} := by
    rw [Head.motiveCtx, Ctx.instL_append]
    refine SubstEq.extendFamily h0 fun i => ?_
    rw [Ctx.ofTypes_instL, Ctx.ofTypes, Ctx.proj_ofEntries, Expr.wkN_subst_append]
    change E[Γ] ⊢ _ : ((((hd.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u){us}).subst ps
    rw [IndArgs.majorPi_instL, IndArgs.majorPi_subst, IndArgs.grp_instL, IndArgs.grp_subst, ha]
    exact h.motives ι.classes[i.val]
  rw [Head.elimCtx, Ctx.instL_append]
  refine SubstEq.extendFamily h1 fun i => ?_
  rw [Ctx.ofTypes_instL, Ctx.ofTypes, Ctx.proj_ofEntries, Expr.wkN_subst_append]
  change E[Γ] ⊢ _ : (((hd.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2){us}).subst
    (Fin.append ps fun i => mo ι.classes[i.val])
  have e2 : ((hd.motives ls u){us}.subst (Fin.append ps fun i => mo ι.classes[i.val])).motive = mo := funext fun k =>
    (Fin.append_right ps (fun i => mo ι.classes[i.val]) (ι.classPos k)).trans (congrArg mo (ι.classes_classPos k))
  have e1 : ((hd.motives ls u){us}.subst (Fin.append ps fun i => mo ι.classes[i.val])).args =
      ⟨hd, fun i => (ls i){us}, ps⟩ :=
    congrArg (IndArgs.mk hd _) (funext fun p => Fin.append_left ps (fun i => mo ι.classes[i.val]) p)
  have e : (hd.motives ls u){us}.subst (Fin.append ps fun i => mo ι.classes[i.val]) =
      ⟨⟨hd, fun i => (ls i){us}, ps⟩, u{us}, mo, fun _ _ _ => .prop⟩ :=
    congrArg₂ (fun a m => Eliminator.mk a u{us} m fun _ _ _ => .prop) e1 e2
  rw [Eliminator.minorType_instL, Eliminator.minorType_subst, e]
  exact h.minors _ _ _

theorem Head.recr_value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {F : Eliminator ζ ℓ n ι}
    {ls : Fin ι.nlevels → Level ℓ'} {u : Level ℓ'} {us : Param ℓ' → Level ℓ} (hη : F.args.head = η)
    (hl : F.args.levels = fun i => (ls i){us}) (hu : F.level = u{us}) (ha : (E.get η).block.RecAllowed u)
    {k : ι.Cls} {is maj X} (h : E[Γ] ⊢ F.apply k is maj : X) :
    E[Γ] ⊢ .app ((η.recTerm E ls u k){us}.wkClosed.apps (Fin.append F.before is)) maj ≡ F.apply k is maj : X := by
  obtain ⟨hF, hi, hm⟩ := h.recr_typed hE hΓ
  have hβ := hF.before_ok hE hη hl hu
  have hf := Head.elimAt_before (η := η) (ls := ls) (u := u) (us := us) hη hl hu
  have hg : ((((η.elim ls u).args.grp E k.1)){us}).subst F.before = F.args.grp E k.1 := by
    rw [IndArgs.grp_instL, IndArgs.grp_subst]
    exact congrArg (fun G => G.args.grp E k.1) hf
  have e : ∀ f : Expr ζ ℓ n, .app (f.apps (Fin.append F.before is)) maj =
      f.apps (Subst.extend (Fin.append F.before is) maj) := fun f => by
    simp [Expr.apps_last]
  rw [e]
  refine (η.recTerm_typed hE ls u ha k).value hE hΓ us ?_ ?_ h
  · rw [Head.recCtx, Ctx.inst_snoc, Ctx.instL_append]
    refine SubstEq.extend ?_ (SubstEq.extendFamily hβ fun i => ?_)
    · rw [IndArgs.ind_instL, IndArgs.ind_subst, IndArgs.instL_subst, Subst.wkN_instL, IndArgs.subst_subst,
        Subst.wkN_comp_append]
      erw [hg]
      convert hm using 2
      funext i
      exact Fin.append_right F.before is i
    · rw [Inductive.indexTele_instL, Inductive.indexTele, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append]
      have := hi i
      rw [← hg] at this
      rw [Ctx.proj_instL]
      exact this
  · rw [Eliminator.apply_instL, Eliminator.apply_subst, Eliminator.instL_subst, Subst.wkN_instL, Eliminator.subst_subst]
    have e1 : (Subst.wkN (ι.ar k + 1) : Subst ζ ℓ _ _).comp (Subst.extend (Fin.append F.before is) maj) = F.before := by
      funext v
      exact (Fin.snoc_castSucc (α := Expr ζ ℓ n) (Fin.append F.before is) maj (v.castAdd _)).trans
        (Fin.append_left F.before is v)
    erw [e1]
    rw [show (Eliminator.subst F.before ((η.elim ls u){us})) = F from hf]
    congr 1
    · funext i
      exact ((Fin.snoc_castSucc (α := Expr ζ ℓ n) (Fin.append F.before is) maj (i.natAdd _)).trans
        (Fin.append_right F.before is i))
    · exact (Fin.snoc_last (α := Expr ζ ℓ n) (Fin.append F.before is) maj)

end Metalean
