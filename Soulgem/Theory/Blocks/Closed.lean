module

public import Soulgem.Theory.Typing.Basics

public import Metalean.SubjectReduction
public import Metalean.Injectivity.Inversion
import Metalean.Injectivity.Identity
public import Metalean.Typing.Inductive.Hypotheses

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n m k : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- A closed function of `m` arguments that is typed on `xs` has the value of its body at `xs`. -/
theorem Defeq.lam_use (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {Θ : Ctx ζ ℓ 0 m} {e : Expr ζ ℓ m}
    {xs : Subst ζ ℓ m n} {X : Expr ζ ℓ n} (h : E[Γ] ⊢ (Θ.lam e).wkClosed.apps xs : X) :
    E[Γ] ⊢ xs ⊣ Θ ∧ E[Γ] ⊢ (Θ.lam e).wkClosed.apps xs ≡ e.subst xs : X := by
  induction Θ generalizing X with
  | nil =>
    refine ⟨fun v => v.elim0, ?_⟩
    rw [Expr.apps_zero] at h ⊢
    rw [show e.subst xs = e.wkClosed from Expr.subst_closed ..]
    exact h
  | @snoc m Θ A ih =>
    rw [Expr.apps_last] at h ⊢
    obtain ⟨D, C, hf, ha, ht⟩ := h.app_inv
    obtain ⟨hxs, heq⟩ := ih (e := .lam A e) hf
    obtain ⟨t', _, _, hπ⟩ := heq.right.lam_inv
    have ha' := (hπ.forallE_inj hE hΓ).1.conv ha
    refine ⟨fun v => ?_, ?_⟩
    · cases v using Fin.lastCases with
      | last =>
        rw [Ctx.get_last]
        have : A.wk.subst xs = A.subst fun i => xs i.castSucc := by
          conv_lhs => rw [← Subst.extend_wk_comp xs]
          exact Expr.wk_subst_extend _ _ _
        rw [this]; exact ha'
      | cast v =>
        rw [Ctx.get_snoc Θ A v.castSucc (Nat.ne_of_lt v.isLt)]
        have : ∀ B : Expr ζ ℓ m, B.wk.subst xs = B.subst fun i => xs i.castSucc := fun B => by
          conv_lhs => rw [← Subst.extend_wk_comp xs]
          exact Expr.wk_subst_extend _ _ _
        exact this _ ▸ hxs v
    · have h1 := heq.app ha
      have h2 := WHRed.beta_defeq hE hΓ h1.right
      have h3 : (e.subst (Subst.lift fun i => xs i.castSucc)).inst (xs (Fin.last m)) = e.subst xs := by
        rw [Expr.inst_subst_lift]
        exact congrArg e.subst (Subst.extend_wk_comp xs)
      rw [h3] at h2
      exact ht.symm.conv (h1.trans h2)

theorem SubstWF.init {Θ : Ctx ζ ℓ 0 m} {A : Expr ζ ℓ m} {xs : Subst ζ ℓ (m + 1) n} (h : E[Γ] ⊢ xs ⊣ Θ.snoc A) :
    E[Γ] ⊢ (fun i => xs i.castSucc) ⊣ Θ := fun v => by
  have := h v.castSucc
  rw [Ctx.get_snoc Θ A v.castSucc (Nat.ne_of_lt v.isLt)] at this
  have e : ∀ B : Expr ζ ℓ m, B.wk.subst xs = B.subst fun i => xs i.castSucc := fun B => by
    conv_lhs => rw [← Subst.extend_wk_comp xs]
    exact Expr.wk_subst_extend _ _ _
  exact e _ ▸ this

theorem SubstWF.append_left {Θ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ m (m + k)} {xs : Subst ζ ℓ m n} {ys : Subst ζ ℓ k n}
    (h : E[Γ] ⊢ (Fin.append xs ys) ⊣ Θ ++ Δ) : E[Γ] ⊢ xs ⊣ Θ := by
  induction Δ using Tele.addInduction with
  | nil => simpa using! h
  | snoc k Δ A ih =>
    refine ih (ys := fun i => ys i.castSucc) ?_
    have := SubstWF.init (Θ := Θ ++ Δ) h
    convert this using 1
    funext v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · exact (Fin.append_left ..).trans (Fin.append_left xs ys i).symm
    · exact (Fin.append_right ..).trans (Fin.append_right xs ys i.castSucc).symm

theorem Defeq.apps_head (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {f f' T X : Expr ζ ℓ n} {xs : Fin k → Expr ζ ℓ n}
    (h : E[Γ] ⊢ f ≡ f' : T) (hX : E[Γ] ⊢ f.apps xs : X) : E[Γ] ⊢ f.apps xs ≡ f'.apps xs : X := by
  induction k generalizing X with
  | zero => exact h.retype hE hΓ hX
  | succ k ih =>
    rw [Expr.apps_last] at hX ⊢
    rw [Expr.apps_last f']
    obtain ⟨_, _, hf, ha, ht⟩ := hX.app_inv
    exact ht.symm.conv ((ih hf).app ha)

theorem TypeEq.pi_ne_ind (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {A : Expr ζ ℓ n} {C} {a : IndArgs ζ ℓ n ι} {s is}
    (h : E[Γ] ⊢ .forallE A C ≡ a.ind s is typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [IndArgs.ind, value, eval_pi, pi, eval_eq E Γ (.ind ..), evaluate, inductiveCode] at e

def appL (f : Expr ζ ℓ n) (as : List (Expr ζ ℓ n)) : Expr ζ ℓ n := as.foldl .app f

def toFn (as : List (Expr ζ ℓ n)) (h : as.length = m) : Subst ζ ℓ m n := fun i => as[i.val]

theorem appL_append (f : Expr ζ ℓ n) (as bs) : appL f (as ++ bs) = appL (appL f as) bs := List.foldl_append

theorem appL_eq_apps (f : Expr ζ ℓ n) (as) (h : as.length = m) : appL f as = f.apps (toFn as h) := by
  induction as using List.reverseRecOn generalizing m with
  | nil => subst h; rfl
  | append_singleton as a ih =>
    obtain rfl : m = as.length + 1 := by simpa using h.symm
    rw [appL_append, ih rfl, Expr.apps_last]
    refine congrArg₂ Expr.app (congrArg f.apps (funext fun i => ?_)) ?_
    · exact (List.getElem_append_left (bs := [a]) i.isLt).symm
    · exact (List.getElem_concat_length rfl _).symm

theorem toFn_append (as bs : List (Expr ζ ℓ n)) (h : as.length = m) (h' : bs.length = k)
    (e : (as ++ bs).length = m + k) : toFn (as ++ bs) e = Fin.append (toFn as h) (toFn bs h') := by
  subst h h'
  refine funext fun v => Fin.addCases (fun i => ?_) (fun i => ?_) v
  · rw [Fin.append_left]; exact List.getElem_append_left i.isLt
  · rw [Fin.append_right]
    exact (List.getElem_append_right (Nat.le_add_right _ _)).trans (by simp [toFn])

theorem appL_append_eq (f : Expr ζ ℓ n) (as bs) (h : as.length = m) (h' : bs.length = k) :
    appL f (as ++ bs) = f.apps (Fin.append (toFn as h) (toFn bs h')) := by
  have e : (as ++ bs).length = m + k := by rw [List.length_append, h, h']
  rw [appL_eq_apps f _ e, toFn_append as bs h h']

theorem Defeq.appL_head {f X : Expr ζ ℓ n} {as} (h : E[Γ] ⊢ appL f as : X) : ∃ Y, E[Γ] ⊢ f : Y := by
  induction as generalizing f with
  | nil => exact ⟨X, h⟩
  | cons a as ih =>
    obtain ⟨_, h1⟩ := ih h
    obtain ⟨_, _, h2, _⟩ := h1.app_inv
    exact ⟨_, h2⟩

theorem Defeq.lam_short (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {Θ : Ctx ζ ℓ 0 m} {e : Expr ζ ℓ m}
    {as : List (Expr ζ ℓ n)} {X} (hl : as.length < m) (h : E[Γ] ⊢ appL (Θ.lam e).wkClosed as : X) :
    ∃ A C, E[Γ] ⊢ X ≡ .forallE A C typ := by
  induction Θ with
  | nil => cases hl
  | @snoc m Θ A ih =>
    by_cases hm : as.length = m
    · rw [appL_eq_apps _ _ hm] at h
      obtain ⟨_, _, _, hπ⟩ := (h.lam_use hE hΓ (e := .lam A e)).2.right.lam_inv
      exact ⟨_, _, hπ⟩
    · exact ih (by omega) h

theorem Defeq.lam_value (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {Θ : Ctx ζ ℓ 0 m} {e : Expr ζ ℓ m}
    {xs : Subst ζ ℓ m n} {T : Expr ζ ℓ 0} (h : E[.nil] ⊢ Θ.lam e : T) (hx : E[Γ] ⊢ xs ⊣ Θ) :
    ∃ X, E[Γ] ⊢ (Θ.lam e).wkClosed.apps xs ≡ e.subst xs : X := by
  suffices ∃ X, E[Γ] ⊢ (Θ.lam e).wkClosed.apps xs : X from
    let ⟨X, h⟩ := this
    ⟨X, (h.lam_use hE hΓ).2⟩
  induction Θ generalizing T with
  | nil => exact ⟨_, by rw [Expr.apps_zero]; exact h.wkClosed⟩
  | @snoc m Θ A ih =>
    have pre : ∀ B : Expr ζ ℓ m, B.wk.subst xs = B.subst fun i => xs i.castSucc := fun B => by
      conv_lhs => rw [← Subst.extend_wk_comp xs]
      exact Expr.wk_subst_extend _ _ _
    obtain ⟨X, h1⟩ := ih (e := .lam A e) (xs := fun i => xs i.castSucc) h fun v => by
      have := hx v.castSucc
      rwa [Ctx.get_snoc Θ A v.castSucc (Nat.ne_of_lt v.isLt), show v.castSucc.castLT _ = v from rfl, pre] at this
    obtain ⟨_, h2⟩ := h1.lam_use hE hΓ
    obtain ⟨t', _, _, hπ⟩ := h2.right.lam_inv
    have ha := hx (Fin.last m)
    rw [Ctx.get_last, pre] at ha
    exact ⟨_, by rw [Expr.apps_last]; exact (hπ.conv h1).app ha⟩

namespace IndSig

variable (ι : IndSig)

def classes : List ι.Cls := (none :: (List.finRange ι.ninsts).map some).sigma fun _ => List.finRange _

abbrev Minor := (k : ι.Cls) × Fin ((ι.sigOf k.1).nctors k.2)

def minors : List ι.Minor := ι.classes.sigma fun _ => List.finRange _

theorem classes_nodup : ι.classes.Nodup :=
  .sigma (List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange _).map (Option.some_injective _)⟩)
    fun _ => List.nodup_finRange _

theorem mem_classes (k : ι.Cls) : k ∈ ι.classes := by
  obtain ⟨g, s⟩ := k
  exact List.mem_sigma.2 ⟨by cases g <;> simp, List.mem_finRange _⟩

theorem minors_nodup : ι.minors.Nodup := .sigma ι.classes_nodup fun _ => List.nodup_finRange _

theorem mem_minors (c : ι.Minor) : c ∈ ι.minors :=
  List.mem_sigma.2 ⟨ι.mem_classes _, List.mem_finRange _⟩

abbrev nmotives : Nat := ι.classes.length
abbrev nminors : Nat := ι.minors.length

def classPos (k : ι.Cls) : Fin ι.nmotives := ⟨ι.classes.idxOf k, List.idxOf_lt_length_of_mem (ι.mem_classes k)⟩
def minorPos (c : ι.Minor) : Fin ι.nminors := ⟨ι.minors.idxOf c, List.idxOf_lt_length_of_mem (ι.mem_minors c)⟩

@[simp] theorem classes_classPos (k : ι.Cls) : ι.classes[(ι.classPos k).val] = k := List.getElem_idxOf _
@[simp] theorem minors_minorPos (c : ι.Minor) : ι.minors[(ι.minorPos c).val] = c := List.getElem_idxOf _

abbrev nbefore : Nat := ι.nparams + ι.nmotives + ι.nminors

end IndSig

variable {ι : IndSig} (E) (η : Head ζ (.inductive ι))

abbrev Head.own (ls : Fin ι.nlevels → Level ℓ) : IndArgs ζ ℓ ι.nparams ι := ⟨η, ls, Subst.id⟩

def Head.formerCtx (s : Fin ι.nsorts) : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  (E.get η).block.params ++ (E.get η).block.indices s

def Head.formerTerm (s : Fin ι.nsorts) : Expr ζ ι.nlevels 0 :=
  (η.formerCtx E s).lam (((η.own .param).subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0))

def Head.ctorCtx (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Ctx ζ ι.nlevels 0 (ι.nparams + ι.nfields s c) :=
  (E.get η).block.params ++ (η.own .param).fieldTele E s c

def Head.ctorTerm (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ ι.nlevels 0 :=
  (η.ctorCtx E s c).lam (((η.own .param).subst (Subst.wkN _)).ctor s c (Expr.boundVars _ _ 0))

section
variable (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)

def Head.motiveCtx : Ctx ζ ℓ 0 (ι.nparams + ι.nmotives) :=
  (E.get η).block.params{ls} ++ Ctx.ofTypes fun i : Fin ι.nmotives =>
    ((η.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u

def Head.motives : Eliminator ζ ℓ (ι.nparams + ι.nmotives) ι where
  args := (η.own ls).subst (Subst.wkN _)
  level := u
  motive k := .var ((ι.classPos k).natAdd _)
  minor _ _ _ := .prop

def Head.elimCtx : Ctx ζ ℓ 0 ι.nbefore :=
  η.motiveCtx E ls u ++ Ctx.ofTypes fun i : Fin ι.nminors =>
    (η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2

def Head.elim : Eliminator ζ ℓ ι.nbefore ι where
  args := ((η.own ls).subst (Subst.wkN _)).subst (Subst.wkN _)
  level := u
  motive k := .var (((ι.classPos k).natAdd _).castAdd _)
  minor g s c := .var ((ι.minorPos ⟨⟨g, s⟩, c⟩).natAdd _)

def Head.recCtx (k : ι.Cls) : Ctx ζ ℓ 0 (ι.nbefore + ι.ar k + 1) :=
  let a := (η.elim ls u).args.grp E k.1
  (η.elimCtx E ls u ++ (a.block E).indexTele a.levels k.2 a.params).snoc
    ((a.subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))

def Head.recTerm (k : ι.Cls) : Expr ζ ℓ 0 :=
  (η.recCtx E ls u k).lam (((η.elim ls u).subst (Subst.wkN (ι.ar k + 1))).apply k
    (fun i => .var ((i.natAdd _).castSucc)) (.var (Fin.last _)))

def Head.ruleTerm (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) : Expr ζ ℓ 0 :=
  (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c).lam
    (((η.elim ls u).subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars _ _ 0))

end

def Head.grp (E : Env ζ) (η : Head ζ (.inductive ι)) : (g : ι.Grp) → Head ζ (.inductive (ι.sigOf g))
  | none => η
  | some g => ((E.get η).block.inst g).head

theorem IndArgs.grp_head (a : IndArgs ζ ℓ n ι) (g : ι.Grp) : (a.grp E g).head = a.head.grp E g := by
  cases g <;> rfl

section
variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) (η : Head ζ₁ (.inductive ι))

theorem Head.block_map : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
  rw [Env.get_map pre, Entry.block_map]

theorem Head.grp_map (g : ι.Grp) : (η.map pre.sigs).grp E₂ g = (η.grp E₁ g).map pre.sigs := by
  cases g with
  | none => rfl
  | some g => simp only [grp, block_map]; rfl

theorem Head.formerTerm_map (s : Fin ι.nsorts) :
    (η.formerTerm E₁ s).map pre.sigs = (η.map pre.sigs).formerTerm E₂ s := by
  simp only [formerTerm, formerCtx, Ctx.map_lam, Ctx.map_append, block_map]
  rfl

theorem Head.ctorTerm_map (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (η.ctorTerm E₁ s c).map pre.sigs = (η.map pre.sigs).ctorTerm E₂ s c := by
  simp only [ctorTerm, ctorCtx, Ctx.map_lam, Ctx.map_append, block_map, IndArgs.fieldTele_map _ pre]
  rfl

variable (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)

theorem Head.elimCtx_map : (η.elimCtx E₁ ls u).map pre.sigs = (η.map pre.sigs).elimCtx E₂ ls u := by
  simp only [elimCtx, motiveCtx, Ctx.map_append, Ctx.ofTypes_map, Eliminator.minorType_map _ pre,
    IndArgs.majorPi_map _ pre, IndArgs.grp_map _ pre, Ctx.map_instL, block_map]
  rfl

theorem Head.recCtx_map (k : ι.Cls) : (η.recCtx E₁ ls u k).map pre.sigs = (η.map pre.sigs).recCtx E₂ ls u k := by
  refine (?_ : Tele.snoc (Ctx.map pre.sigs _) (Expr.map pre.sigs _) = Tele.snoc _ _)
  have h : (((η.elim ls u).args.grp E₁ k.1).map pre.sigs) = ((η.map pre.sigs).elim ls u).args.grp E₂ k.1 :=
    IndArgs.grp_map _ pre k.1
  rw [Ctx.map_append, elimCtx_map pre, Inductive.indexTele_map, ← IndArgs.block_map _ pre, ← h]
  refine congrArg₂ Tele.snoc rfl ?_
  rw [IndArgs.ind_map, IndArgs.map_subst]
  rfl

theorem Head.recTerm_map (k : ι.Cls) :
    (η.recTerm E₁ ls u k).map pre.sigs = (η.map pre.sigs).recTerm E₂ ls u k := by
  rw [recTerm, Ctx.map_lam, recCtx_map pre]
  rfl

theorem Head.ruleTerm_map (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    (η.ruleTerm E₁ ls u g s c).map pre.sigs = (η.map pre.sigs).ruleTerm E₂ ls u g s c := by
  simp only [ruleTerm, Ctx.map_lam, Ctx.map_append, elimCtx_map pre, IndArgs.fieldTele_map _ pre,
    IndArgs.grp_map _ pre, Eliminator.iotaRhs_map _ pre]
  rfl

end

variable {E η} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (us : Param ι.nlevels → Level ℓ)
include hE hΓ

theorem Head.former_use {s : Fin ι.nsorts} {ps : Subst ζ ℓ ι.nparams n} {is : Subst ζ ℓ (ι.nindices s) n} {X}
    (h : E[Γ] ⊢ (η.formerTerm E s){us}.wkClosed.apps (Fin.append ps is) : X) :
    E[Γ] ⊢ (η.formerTerm E s){us}.wkClosed.apps (Fin.append ps is) ≡ .ind η s us ps is : X := by
  rw [formerTerm, Ctx.lam_instL] at h ⊢
  convert (h.lam_use hE hΓ).2 using 1
  simp [IndArgs.ind, funext_iff, Subst.wkN, Expr.boundVars, Subst.comp]

theorem Head.ctor_use {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ps : Subst ζ ℓ ι.nparams n}
    {fs : Subst ζ ℓ (ι.nfields s c) n} {X}
    (h : E[Γ] ⊢ (η.ctorTerm E s c){us}.wkClosed.apps (Fin.append ps fs) : X) :
    E[Γ] ⊢ (η.ctorTerm E s c){us}.wkClosed.apps (Fin.append ps fs) ≡ .ctor η s c us ps fs : X := by
  rw [ctorTerm, Ctx.lam_instL] at h ⊢
  convert (h.lam_use hE hΓ).2 using 1
  simp [IndArgs.ctor, funext_iff, Subst.wkN, Expr.boundVars, Subst.comp]

omit hE hΓ in
theorem split_long {α : Type _} {as : List α} {k : Nat} (h : k < as.length) : ∃ as₁ a₀ as₂, as = as₁ ++ a₀ :: as₂ ∧ as₁.length = k :=
  ⟨as.take k, as[k], as.drop (k + 1), by rw [List.getElem_cons_drop, List.take_append_drop], List.length_take_of_le h.le⟩

theorem Head.ctor_length {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {as : List (Expr ζ ℓ n)}
    {ι' : IndSig} {a : IndArgs ζ ℓ n ι'} {s' is}
    (h : E[Γ] ⊢ appL (η.ctorTerm E s c){us}.wkClosed as : a.ind s' is) :
    as.length = ι.nparams + ι.nfields s c := by
  rcases Nat.lt_trichotomy as.length (ι.nparams + ι.nfields s c) with hl | hl | hl
  · rw [ctorTerm, Ctx.lam_instL] at h
    obtain ⟨_, _, hπ⟩ := h.lam_short hE hΓ hl
    exact (hπ.symm.pi_ne_ind hE hΓ).elim
  · exact hl
  · exfalso
    obtain ⟨as₁, a₀, as₂, rfl, h1⟩ := split_long hl
    rw [appL_append] at h
    obtain ⟨_, h2⟩ := Defeq.appL_head (f := .app _ a₀) (as := as₂) h
    obtain ⟨_, _, h3, _⟩ := h2.app_inv
    have e : toFn as₁ h1 = Fin.append (fun i => toFn as₁ h1 (i.castAdd _)) fun i => toFn as₁ h1 (i.natAdd _) :=
      (Fin.append_castAdd_natAdd (f := toFn as₁ h1)).symm
    rw [appL_eq_apps _ _ h1, e] at h3
    have h4 := (Head.ctor_use hE hΓ us h3).right
    exact (Defeq.ctor_result (a₂ := ⟨η, us, _⟩) h4).pi_ne_ind hE hΓ

abbrev Head.elimAt (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (us : Param ℓ → Level ℓ') (β : Subst ζ ℓ' ι.nbefore n) : Eliminator ζ ℓ' n ι :=
  ((η.elim ls u){us}).subst β

theorem Head.rec_use' {ls : Fin ι.nlevels → Level ℓ'} {u : Level ℓ'} (us : Param ℓ' → Level ℓ) {k : ι.Cls}
    {β : Subst ζ ℓ ι.nbefore n} {is : Subst ζ ℓ (ι.ar k) n} {maj X}
    (h : E[Γ] ⊢ .app ((η.recTerm E ls u k){us}.wkClosed.apps (Fin.append β is)) maj : X) :
    E[Γ] ⊢ .app ((η.recTerm E ls u k){us}.wkClosed.apps (Fin.append β is)) maj ≡
      (η.elimAt ls u us β).apply k is maj : X ∧ E[Γ] ⊢ β ⊣ (η.elimCtx E ls u){us} := by
  have e : ∀ f : Expr ζ ℓ n, .app (f.apps (Fin.append β is)) maj =
      f.apps (Fin.snoc (Fin.append β is) maj : Subst ζ ℓ _ n) := fun f => by simp [Expr.apps_last]
  rw [e, recTerm, Ctx.lam_instL] at h
  rw [e, recTerm, Ctx.lam_instL]
  obtain ⟨h0, h1⟩ := h.lam_use hE hΓ
  refine ⟨?_, ?_⟩
  rotate_left
  · have h2 := SubstWF.init h0
    refine SubstWF.append_left (ys := is) (Δ := (((((η.elim ls u).args.grp E k.1).block E).indexTele
      ((η.elim ls u).args.grp E k.1).levels k.2 ((η.elim ls u).args.grp E k.1).params)){us}) ?_
    rw [← Ctx.instL_append]
    have hx : (fun i => (Fin.snoc (Fin.append β is) maj : Subst ζ ℓ _ n) i.castSucc) = Fin.append β is :=
      funext fun v => Fin.snoc_castSucc (α := Expr ζ ℓ n) (Fin.append β is) maj v
    exact hx ▸ h2
  convert h1 using 1
  rw [Eliminator.apply_instL, Eliminator.apply_subst]
  have e1 : (Subst.wkN (ι.ar k + 1) : Subst ζ ℓ _ _).comp (Fin.snoc (Fin.append β is) maj) = β := by
    funext v
    exact (Fin.snoc_castSucc (α := Expr ζ ℓ n) (Fin.append β is) maj (v.castAdd _)).trans
      (Fin.append_left β is v)
  rw [Eliminator.instL_subst, Subst.wkN_instL, Eliminator.subst_subst]
  erw [e1]
  congr 1
  · funext i
    exact ((Fin.snoc_castSucc (α := Expr ζ ℓ n) (Fin.append β is) maj (i.natAdd _)).trans
      (Fin.append_right β is i)).symm
  · exact (Fin.snoc_last (α := Expr ζ ℓ n) (Fin.append β is) maj).symm

/-- A recursor on a constructor has the value of the right side of the rule. -/
theorem Head.iota_use {ls : Fin ι.nlevels → Level ℓ'} {u : Level ℓ'} (us : Param ℓ' → Level ℓ) {g : ι.Grp}
    {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
    {β : Subst ζ ℓ ι.nbefore n} {is : Subst ζ ℓ (ι.ar ⟨g, s⟩) n}
    {vs : Param (ι.sigOf g).nlevels → Level ℓ} {ps : Subst ζ ℓ (ι.sigOf g).nparams n}
    {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} {X} {r : Expr ζ ℓ' 0} {R : Expr ζ ℓ' 0}
    (hr : E[.nil] ⊢ r ≡ η.ruleTerm E ls u g s c : R)
    (h : E[Γ] ⊢ .app ((η.recTerm E ls u ⟨g, s⟩){us}.wkClosed.apps (Fin.append β is))
      (((η.grp E g).ctorTerm E s c){vs}.wkClosed.apps (Fin.append ps fs)) : X) :
    E[Γ] ⊢ .app ((η.recTerm E ls u ⟨g, s⟩){us}.wkClosed.apps (Fin.append β is))
      (((η.grp E g).ctorTerm E s c){vs}.wkClosed.apps (Fin.append ps fs)) ≡
      r{us}.wkClosed.apps (Fin.append β fs) : X := by
  obtain ⟨_, _, hf, ha, ht⟩ := h.app_inv
  have h1 := ht.symm.conv (hf.app (Head.ctor_use hE hΓ vs ha))
  obtain ⟨h2, hβ⟩ := Head.rec_use' hE hΓ us h1.right
  have h2 := h1.trans h2
  have hd : ((η.elimAt ls u us β).args.grp E g).head = η.grp E g := IndArgs.grp_head E _ g
  rw [← hd] at h2
  have h3 := h2.trans (WHRed.iota_defeq hE hΓ h2.right)
  rw [hd] at h3
  refine h3.trans ?_
  obtain ⟨-, -, hm⟩ := h2.right.recr_typed hE hΓ
  have hba := (Defeq.ctor_result (a₂ := ⟨_, vs, ps⟩) hm).symm.ind_inj hE hΓ |>.1
  have hfs := (Defeq.ctor_typed (a := ⟨_, vs, ps⟩) hE hm).2
  have hfs' f := (hba.fieldType hE f fun g _ => hfs g).defeqDF (hfs f)
  have hx : E[Γ] ⊢ Fin.append β fs ⊣ (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c){us} := by
    rw [Ctx.instL_append]
    erw [IndArgs.fieldTele_instL, IndArgs.grp_instL]
    refine SubstEq.extendFamily hβ fun f => ?_
    have := hfs' f
    simp only [IndArgs.fieldTele, IndArgs.fieldType, elimAt, Ctx.proj_ofEntries,
      Expr.subst_subst, Subst.liftN_comp_append, IndArgs.base_subst, IndArgs.grp_subst] at this ⊢
    cases g <;> exact this
  have hr' := (hr.instLevel us)
  have hv := Defeq.lam_value (Θ := (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c){us})
    hE hΓ (by simpa only [ruleTerm, Ctx.lam_instL] using! hr'.right) hx
  obtain ⟨Y, hv⟩ := hv
  have hv' : (((η.elim ls u).subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars _ _ 0)){us}.subst
      (Fin.append β fs) = (η.elimAt ls u us β).iotaRhs E g s c fs := by
    rw [Eliminator.iotaRhs_instL, Eliminator.iotaRhs_subst, Eliminator.instL_subst, Subst.wkN_instL,
      Eliminator.subst_subst, Subst.wkN_comp_append]
    congr 1
    funext i
    exact Fin.append_right β fs i
  rw [hv', ← Ctx.lam_instL] at hv
  have h5 := hv.symm.retype hE hΓ h3.right
  have h6 := hr'.wkClosed (Γ := Γ)
  refine h5.trans ?_
  exact h6.symm.apps_head hE hΓ h5.right

end Metalean
