import Soulgem.Statement.OneForm
import Soulgem.Statement.RulesIff

/-! Two environments whose blocks differ in the spelling of the indices and in the forms alone have the same judgements. -/

namespace Soulgem.Respell

open Metalean Metalean.Inductive
open Soulgem.Short hiding Defeq

variable {ζ : Sigs} {E E' : Env ζ} {ι : IndSig} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- `I'` is `I` with equal index telescopes and other forms, whose fields recurse into the same classes. -/
structure SameBlk (E : Env ζ) (I I' : Inductive ζ ι) : Prop where
  params : I'.params = I.params
  types : I'.types = { I.types with indices := I'.types.indices }
  indices : ∀ s, TeleEq E I.params (I.indices s) (I'.indices s)
  inst : I'.inst = I.inst
  cls : ∀ g s c f, (I'.forms g s c f).cls = (I.forms g s c f).cls
  wf : InductiveWF E I'

structure SameEnv (E E' : Env ζ) : Prop where
  const : ∀ {k n} (η : Head ζ (.const k n)), E'.get η = E.get η
  quot : ∀ (η : Head ζ .init_quot), E'.get η = E.get η
  block : ∀ {ι} (η : Head ζ (.inductive ι)), SameBlk E (E.get η).block (E'.get η).block

theorem tele_instL {ℓ' m : Nat} {Δ Δ' : Ctx ζ ℓ n m} (h : TeleEq E Γ Δ Δ') (ls : Metalean.Param ℓ → Level ℓ') :
    TeleEq E Γ{ls} Δ{ls} Δ'{ls} := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .snoc ih ⟨u{ls}, by simpa using! h.instLevel ls⟩

theorem tele_subst {m : Nat} {Γ₀ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ m n} (hσ : E[Γ] ⊢ σ ⊣ Γ₀) :
    ∀ {k : Nat} {Δ Δ' : Ctx ζ ℓ m (m + k)}, TeleEq E Γ₀ Δ Δ' → TeleEq E Γ (Δ.substN σ k) (Δ'.substN σ k) := by
  intro k
  induction k with
  | zero => exact fun _ => .nil
  | succ k ih =>
    intro Δ Δ' h
    match Δ, Δ', h with
    | .snoc Δ A, .snoc Δ' A', .snoc h h' =>
      obtain ⟨u, h'⟩ := h'
      exact .snoc (ih h) ⟨u, h'.substitution (hσ.liftN (TeleEq.left h))⟩

section
variable (hE : EnvWF E) (S : SameEnv E E') {a : IndArgs ζ ℓ n ι}

include S in
theorem same_paramType (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n) (p) :
    (a.block E').paramType ls ps p = (a.block E).paramType ls ps p := by
  simp only [paramType, IndArgs.block, (S.block a.head).params]

include S in
theorem same_level : (a.block E').level = (a.block E).level := by
  exact congrArg (·.level) (S.block a.head).types

include S in
theorem same_fieldLevel (s c f) : (a.block E').types.fieldLevel s c f = (a.block E).types.fieldLevel s c f := by
  exact congrArg (·.fieldLevel s c f) (S.block a.head).types

include S in
theorem same_ctorType (s c f) : (a.block E').types.type s c f = (a.block E).types.type s c f := by
  exact congrArg (·.type s c f) (S.block a.head).types

include S in
theorem same_target (s c i) : (a.block E').types.target s c i = (a.block E).types.target s c i := by
  exact congrArg (·.target s c i) (S.block a.head).types

variable (ha : IndArgsEq E Γ a a)
include hE S ha

omit hE in
theorem same_indexTele (s) : TeleEq E Γ ((a.block E).indexTele a.levels s a.params) ((a.block E').indexTele a.levels s a.params) :=
  tele_subst (paramSubstEq ha.params) (tele_instL ((S.block a.head).indices s) a.levels)

theorem same_index {s : Fin ι.nsorts} {xs ys : Subst ζ ℓ (ι.nindices s) n}
    (h : ∀ i, E[Γ] ⊢ xs i ≡ ys i : (a.block E').indexType a.levels s a.params xs i) (i) :
    E[Γ] ⊢ xs i ≡ ys i : (a.block E).indexType a.levels s a.params xs i := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have ht := tele_symm (hB.paramClosedWF a.levels) (tele_instL ((S.block a.head).indices s) a.levels)
  have h1 := typed_along (hB.paramClosedWF a.levels) ht (paramSubstEq ha.params) (xs := xs) (ys := ys) (fun i => by
    simpa [indexType] using! h i) i
  simpa [indexType] using! h1

theorem same_former (s) : E[Γ] ⊢ a.former E s ≡ a.former E' s :
    ((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  exact (same_indexTele S ha s).lam (.indDF (a₁ := a.subst (Subst.wkN _)) (a₂ := a.subst (Subst.wkN _)) rfl rfl
    (Defeq.params_wkN ha.params) (hB.indexVars s ha.params))

theorem same_base : E[Γ] ⊢ a.base E ≡ a.base E' ⊣ (a.block E).ctx{a.levels} := by
  rw [Inductive.ctx, Ctx.instL_append]
  apply SubstEq.extendFamily (paramSubstEq ha.params)
  intro s
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele] using same_former hE S ha s

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem same_fieldType {fs : Subst ζ ℓ (ι.nfields s c) n} (f : Fin (ι.nfields s c))
    (hf : ∀ g, g < f → E[Γ] ⊢ fs g : a.fieldType E s c fs g) :
    E[Γ] ⊢ a.fieldType E s c fs f ≡ a.fieldType E' s c fs f : .sort ((a.block E).types.fieldLevel s c f){a.levels} := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have hσ : E[Γ] ⊢ Fin.append (a.base E) (fun j => fs (j.castLE f.isLt.le)) ≡ Fin.append (a.base E') (fun j => fs (j.castLE f.isLt.le)) ⊣
      ((a.block E).ctx ++ (a.block E).types.tele s c f.val f.isLt.le){a.levels} := by
    rw [Ctx.instL_append]
    apply SubstEq.extendFamily (same_base hE S ha)
    intro g
    simpa [Group.tele, IndArgs.fieldType] using! hf (g.castLE f.isLt.le) g.isLt
  have ht := ((hB.fields s c f).instLevel a.levels).substitution_congr (((hB.tele s c f.val f.isLt.le).appendCtxWF hB.ctxWF).instLevel _) hσ
  simpa only [IndArgs.fieldType, same_ctorType S] using! ht

theorem same_fields {fs gs : Subst ζ ℓ (ι.nfields s c) n} (h : ∀ f, E[Γ] ⊢ fs f ≡ gs f : a.fieldType E' s c fs f) (f) :
    E[Γ] ⊢ fs f ≡ gs f : a.fieldType E s c fs f := by
  obtain ⟨k, hk⟩ := f
  induction k using Nat.strongRecOn with
  | ind k ih => exact .defeqDF (same_fieldType hE S ha ⟨k, hk⟩ fun g hg => (ih g.val hg g.isLt).left).symm (h ⟨k, hk⟩)

theorem same_targets {fs : Subst ζ ℓ (ι.nfields s c) n} (hf : ∀ f, E[Γ] ⊢ fs f : a.fieldType E s c fs f) (i) :
    E[Γ] ⊢ a.target E s c fs i ≡ a.target E' s c fs i : (a.block E).indexType a.levels s a.params (a.target E s c fs) i := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have hσ : E[Γ] ⊢ Fin.append (a.base E) fs ≡ Fin.append (a.base E') fs ⊣
      ((a.block E).ctx ++ (a.block E).types.tele s c _ le_rfl){a.levels} := by
    rw [Ctx.instL_append]
    apply SubstEq.extendFamily (same_base hE S ha)
    intro g
    simpa [Group.tele, IndArgs.fieldType] using! hf g
  have ht := ((hB.targets s c i).instLevel a.levels).substitution_congr (((hB.tele s c _ le_rfl).appendCtxWF hB.ctxWF).instLevel _) hσ
  have hps : Subst.comp (fun p : Fin ι.nparams => .var ((p.castAdd ι.types.nsorts).castAdd (ι.types.nfields s c)))
      (Fin.append (a.base E) fs) = a.params := by
    funext p
    simp [IndArgs.base, Subst.comp, Expr.subst]
  simp at ht
  rw [hps] at ht
  simpa only [IndArgs.target, same_target S] using! ht

theorem same_fieldTele (s c) : TeleEq E Γ (a.fieldTele E s c) (a.fieldTele E' s c) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF _).block
  have ht := ((hB.tele s c _ le_rfl).instLevel (Q := fun _ => True) a.levels fun _ => trivial).substN_congr
    (hB.ctxWF.instLevel _) (same_base hE S ha)
  simpa [IndArgs.fieldTele, Group.tele, Ctx.ofEntries_substN, same_ctorType S] using! ht

theorem same_majorPi (s l) : E[Γ] ⊢ a.majorPi E s l ≡ a.majorPi E' s l typ := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h : TeleEq E Γ (((a.block E).indexTele a.levels s a.params).snoc ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0)))
      (((a.block E').indexTele a.levels s a.params).snoc ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))) :=
    .snoc (same_indexTele S ha s) ⟨_, .indDF (a₁ := a.subst (Subst.wkN _)) (a₂ := a.subst (Subst.wkN _)) rfl rfl
      (Defeq.params_wkN ha.params) (hB.indexVars s ha.params)⟩
  have ⟨_, ht⟩ := h.pi (.sortDF (l := l))
  exact .ofDefEq ht

end

theorem tele_trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} {Δ₁ Δ₂ Δ₃ : Ctx ζ ℓ n m} (h : TeleEq E Γ Δ₁ Δ₂) : TeleEq E Γ Δ₂ Δ₃ → TeleEq E Γ Δ₁ Δ₃ := by
  induction h with
  | nil => intro h; exact h
  | @snoc _ Δ₁ Δ₂ A B h h1 ih =>
    intro h'
    cases h' with
    | snoc h' h2 =>
      obtain ⟨u, h1⟩ := h1
      obtain ⟨v, h2⟩ := h2
      have hi := (TeleEq.append_id h (.id hΓ) (.id hΓ)).1
      have h2 := h2.substitution hi
      simp only [Expr.subst_id] at h2
      have hc := (TeleEq.left h).appendCtxWF hΓ
      exact .snoc (ih h') (((TypeEq.ofDefEq h1).trans (.ofDefEq h2)).sort_uniq hE hc)

theorem index_move (hE : EnvWF E) {a₁ a₂ : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a₁ a₂) {s : Fin ι.nsorts} {xs ys : Subst ζ ℓ (ι.nindices s) n}
    (hx : ∀ i, E[Γ] ⊢ xs i ≡ ys i : (a₁.block E).indexType a₁.levels s a₁.params xs i) (i) :
    E[Γ] ⊢ xs i ≡ ys i : (a₂.block E).indexType a₂.levels s a₂.params xs i := by
  obtain ⟨η, us, ps⟩ := a₁
  obtain ⟨η', us', ps'⟩ := a₂
  obtain ⟨h₁, h₂, hp⟩ := h
  dsimp only at h₁ h₂ hp
  subst h₁ h₂
  exact (indexType_congr (hE.entryWF η).block i hp fun i => (hx i).left).conv (hx i)

theorem field_move (hE : EnvWF E) {a₁ a₂ : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a₁ a₂) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fs gs : Subst ζ ℓ (ι.nfields s c) n} (hx : ∀ f, E[Γ] ⊢ fs f ≡ gs f : a₁.fieldType E s c fs f) (f) :
    E[Γ] ⊢ fs f ≡ gs f : a₂.fieldType E s c fs f :=
  .defeqDF (h.fieldType hE f fun g _ => (hx g).left) (hx f)

section
variable (hE : EnvWF E) (S : SameEnv E E') {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a)
include hE S ha

theorem same_grp (g : ι.Grp) : IndArgsEq E Γ (a.grp E g) (a.grp E' g) := by
  cases g with
  | none => exact ha
  | some g =>
    have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
    change IndArgsEq E Γ (((a.block E).inst g){a.levels}.subst (a.base E)) (((a.block E').inst g){a.levels}.subst (a.base E'))
    rw [(S.block a.head).inst]
    refine ⟨rfl, rfl, fun p => ?_⟩
    have hi := (((hB.insts g).params p).instLevel a.levels).substitution_congr (hB.ctxWF.instLevel a.levels) (same_base hE S ha)
    simpa using! hi

theorem same_grp' (g : ι.Grp) : IndArgsEq E Γ (a.grp E' g) (a.grp E' g) :=
  ⟨rfl, rfl, fun p => (((same_grp hE S ha g).symm hE).params p).left⟩

variable {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts}

theorem grp_index {xs ys : Subst ζ ℓ ((ι.sigOf g).nindices s) n}
    (h : ∀ i, E[Γ] ⊢ xs i ≡ ys i : ((a.grp E' g).block E').indexType (a.grp E' g).levels s (a.grp E' g).params xs i) (i) :
    E[Γ] ⊢ xs i ≡ ys i : ((a.grp E g).block E).indexType (a.grp E g).levels s (a.grp E g).params xs i :=
  index_move hE ((same_grp hE S ha g).symm hE) (same_index hE S (same_grp' hE S ha g) h) i

theorem grp_indexTele (hΓ : E[Γ] ⊢ ok) (s) : TeleEq E Γ (((a.grp E g).block E).indexTele (a.grp E g).levels s (a.grp E g).params)
    (((a.grp E' g).block E').indexTele (a.grp E' g).levels s (a.grp E' g).params) :=
  tele_trans hE hΓ ((same_grp hE S ha g).indices hE s) (same_indexTele S (same_grp' hE S ha g) s)

theorem grp_majorPi (s l) : E[Γ] ⊢ (a.grp E g).majorPi E s l ≡ (a.grp E' g).majorPi E' s l typ :=
  ((same_grp hE S ha g).majorPi hE s l).trans (same_majorPi hE S (same_grp' hE S ha g) s l)

variable {c : Fin ((ι.sigOf g).nctors s)}

theorem grp_fields {fs gs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} (h : ∀ f, E[Γ] ⊢ fs f ≡ gs f : (a.grp E' g).fieldType E' s c fs f) (f) :
    E[Γ] ⊢ fs f ≡ gs f : (a.grp E g).fieldType E s c fs f :=
  field_move hE ((same_grp hE S ha g).symm hE) (same_fields hE S (same_grp' hE S ha g) h) f

theorem grp_targets {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} (hf : ∀ f, E[Γ] ⊢ fs f : (a.grp E g).fieldType E s c fs f) (i) :
    E[Γ] ⊢ (a.grp E g).target E s c fs i ≡ (a.grp E' g).target E' s c fs i :
      ((a.grp E g).block E).indexType (a.grp E g).levels s (a.grp E g).params ((a.grp E g).target E s c fs) i := by
  have hg := same_grp hE S ha g
  have h1 := hg.target hE hf
  have h2 := index_move hE (hg.symm hE) (same_targets hE S (same_grp' hE S ha g) (field_move hE hg hf)) i
  exact (h1 i).trans ((TypeEq.symm (indexType_congr (hE.entryWF _).block i (ha.grp hE g).params h1)).conv h2)

theorem grp_fieldTele (hΓ : E[Γ] ⊢ ok) (s c) : TeleEq E Γ ((a.grp E g).fieldTele E s c) ((a.grp E' g).fieldTele E' s c) :=
  tele_trans hE hΓ ((same_grp hE S ha g).fieldTele hE s c) (same_fieldTele hE S (same_grp' hE S ha g) s c)

end

theorem recurs_subst {K : Type} {α : K → Nat} {m : Nat} {φ : Form ζ ℓ α n} : ∀ {σ : Subst ζ ℓ n m}, (φ.subst σ).Recurs ↔ φ.Recurs := by
  induction φ generalizing m with
  | const => exact Iff.rfl
  | pi A φ ih => exact ih
  | recur => exact Iff.rfl

theorem recurs_instL {K : Type} {α : K → Nat} {ℓ' : Nat} {φ : Form ζ ℓ α n} {ls : Metalean.Param ℓ → Level ℓ'} : (φ{ls}).Recurs ↔ φ.Recurs := by
  induction φ with
  | const => exact Iff.rfl
  | pi A φ ih => exact ih
  | recur => exact Iff.rfl

theorem no_type {K : Type} {α : K → Nat} {φ : Form ζ ℓ α n} : ¬ φ.Recurs → ∀ C x, φ.ihType C x = none := by
  induction φ with
  | const => exact fun _ _ _ => rfl
  | pi A φ ih => intro h C x; simp only [Form.ihType, ih h, Option.map_none]
  | recur => exact fun h => (h trivial).elim

theorem no_term {K : Type} {α : K → Nat} {φ : Form ζ ℓ α n} : ¬ φ.Recurs → ∀ (r : Recs ζ ℓ α n) x, φ.ihTerm r x = none := by
  induction φ with
  | const => exact fun _ _ _ => rfl
  | pi A φ ih => intro h r x; simp only [Form.ihTerm, ih h, Option.map_none]
  | recur => exact fun h => (h trivial).elim

theorem hyp_move {a : IndArgs ζ ℓ n ι} {t φ₁ φ₂} (h : HypEq (typing E) E Γ a t φ₁ φ₂) :
    ∀ {Γ' : Ctx ζ ℓ 0 n}, E[Γ'] ⊢ Subst.id ⊣ Γ → HypEq (typing E) E Γ' a t φ₁ φ₂ := by
  have mv {k : Nat} {Γ Γ' : Ctx ζ ℓ 0 k} (hi : E[Γ'] ⊢ Subst.id ⊣ Γ) {a b c} (h : E[Γ] ⊢ a ≡ b : c) : E[Γ'] ⊢ a ≡ b : c := by
    simpa using h.substitution hi
  induction h with
  | const => exact fun _ => .const
  | pi ht h₁ h₂ hb _ ih => exact fun hi => .pi (mv hi ht) (mv hi h₁) (mv hi h₂) (mv (hi.snoc_id ⟨_, h₁.left⟩) hb) (ih (hi.snoc_id ⟨_, h₁.left⟩))
  | recur ht h => exact fun hi => .recur (ht.mono fun _ _ ⟨u, h⟩ => ⟨u, mv hi h⟩) fun i => mv hi (h i)

theorem recurs_cls {K : Type} {α : K → Nat} {φ : Form ζ ℓ α n} : φ.Recurs ↔ φ.cls ≠ none := by
  induction φ with
  | const => exact ⟨False.elim, fun h => h rfl⟩
  | pi A φ ih => exact ih
  | recur => exact ⟨fun _ => nofun, fun _ => trivial⟩

theorem cls_subst {K : Type} {α : K → Nat} {m : Nat} {φ : Form ζ ℓ α n} : ∀ {σ : Subst ζ ℓ n m}, (φ.subst σ).cls = φ.cls := by
  induction φ generalizing m with
  | const => exact rfl
  | pi A φ ih => exact ih
  | recur => exact rfl

theorem cls_instL {K : Type} {α : K → Nat} {ℓ' : Nat} {φ : Form ζ ℓ α n} {ls : Metalean.Param ℓ → Level ℓ'} : (φ{ls}).cls = φ.cls := by
  induction φ with
  | const => exact rfl
  | pi A φ ih => exact ih
  | recur => exact rfl

theorem cls_map {ζ' : Sigs} (pre : Sigs.Prefix ζ ζ') {K : Type} {α : K → Nat} {φ : Form ζ ℓ α n} : (φ.map pre).cls = φ.cls := by
  induction φ with
  | const => exact rfl
  | pi A φ ih => exact ih
  | recur => exact rfl

theorem pi_ne_ind (hE : EnvWF E) {k : Nat} {Δ : Ctx ζ ℓ 0 k} (hΔ : E[Δ] ⊢ ok) {A B} {κ : IndSig} {b : IndArgs ζ ℓ k κ} {s is}
    (h : E[Δ] ⊢ .forallE A B ≡ b.ind s is typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [IndArgs.ind, value, eval_pi, pi, eval_eq E Δ (.ind ..), evaluate, inductiveCode] at e

theorem hyp_join (hE : EnvWF E) {a : IndArgs ζ ℓ n ι} {t φ₁ φ₁'} (h : HypEq (typing E) E Γ a t φ₁ φ₁') :
    ∀ {t' φ₂ φ₂'}, HypEq (typing E) E Γ a t' φ₂ φ₂' → E[Γ] ⊢ t ≡ t' typ → E[Γ] ⊢ ok → φ₁.Recurs → φ₁.cls = φ₂.cls →
      HypEq (typing E) E Γ a t φ₁ φ₂' := by
  induction h with
  | const => exact fun _ _ _ h => h.elim
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ u v w ht h₁ h₂ hb h ih =>
    intro t' ψ₁ ψ₂ h' e hΓ r hc
    cases h' with
    | const => exact (recurs_cls.mp r hc).elim
    | @pi _ _ _ _ A' A₁' A₂' b' ψ₁ ψ₂ u' v' w' ht' h₁' h₂' hb' h' =>
      have e := ((TypeEq.ofDefEq ht).symm.trans e).trans (.ofDefEq ht')
      obtain ⟨e1, e2, _⟩ := e.forallE_inj hE hΓ
      have hu := e1.sortEq hE hΓ h₁.left
      have hi : E[Γ.snoc A] ⊢ Subst.id ⊣ Γ.snoc A' := (SubstWF.snoc_congr_id (.id hΓ) (.id hΓ) hu).1
      exact .pi ht h₁ (hu.trans ((Defeq.uniqTy hE hΓ h₂'.left hu.right).conv h₂')) hb
        (ih (hyp_move h' hi) e2 (.snoc hΓ ⟨_, h₁.left⟩) r hc)
    | recur ht' h' =>
      have ht' : E[Γ] ⊢ _ ≡ (a.grp E _).ind _ _ typ := ht'
      exact (pi_ne_ind hE hΓ (((TypeEq.ofDefEq ht).symm.trans e).trans ht')).elim
  | @recur n Γ a t k is₁ is₂ ht hi =>
    intro t' ψ₁ ψ₂ h' e hΓ r hc
    have ht₀ : E[Γ] ⊢ _ ≡ (a.grp E _).ind _ _ typ := ht
    cases h' with
    | const => cases hc
    | pi ht' => exact (pi_ne_ind hE hΓ (((TypeEq.ofDefEq ht').symm.trans e.symm).trans ht₀)).elim
    | @recur _ _ _ _ k' is₁' is₂' ht' hi' =>
      cases hc
      have ht' : E[Γ] ⊢ _ ≡ (a.grp E k.1).ind k.2 is₁' typ := ht'
      obtain ⟨hp, hj⟩ := TypeEq.ind_inj hE hΓ ((TypeEq.symm ht₀).trans (e.trans ht'))
      exact .recur ht fun i => (hj i).trans (TypeEq.conv (Inductive.indexType_congr (hE.entryWF (a.grp E k.1).head).block i hp.params hj).symm (hi' i))

/-- Without containers the type of a field shows its class. -/
theorem hyp_cls (hE : EnvWF E) (h0 : ι.ninsts = 0) {a : IndArgs ζ ℓ n ι} {t φ₁ φ₁'} (h : HypEq (typing E) E Γ a t φ₁ φ₁') :
    ∀ {t' φ₂ φ₂'}, HypEq (typing E) E Γ a t' φ₂ φ₂' → E[Γ] ⊢ t ≡ t' typ → E[Γ] ⊢ ok → φ₁.Recurs → φ₂.Recurs → φ₁.cls = φ₂.cls := by
  induction h with
  | const => exact fun _ _ _ h => h.elim
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ u v w ht h₁ h₂ hb h ih =>
    intro t' ψ₁ ψ₂ h' e hΓ r₁ r₂
    cases h' with
    | const => exact r₂.elim
    | @pi _ _ _ _ A' A₁' A₂' b' ψ₁ ψ₂ u' v' w' ht' h₁' h₂' hb' h' =>
      obtain ⟨e1, e2, _⟩ := (((TypeEq.ofDefEq ht).symm.trans e).trans (.ofDefEq ht')).forallE_inj hE hΓ
      have hi : E[Γ.snoc A] ⊢ Subst.id ⊣ Γ.snoc A' := (SubstWF.snoc_congr_id (.id hΓ) (.id hΓ) (e1.sortEq hE hΓ h₁.left)).1
      exact ih (hyp_move h' hi) e2 (.snoc hΓ ⟨_, h₁.left⟩) r₁ r₂
    | recur ht' h' =>
      have ht' : E[Γ] ⊢ _ ≡ (a.grp E _).ind _ _ typ := ht'
      exact (pi_ne_ind hE hΓ (((TypeEq.ofDefEq ht).symm.trans e).trans ht')).elim
  | @recur n Γ a t k is₁ is₂ ht hi =>
    intro t' ψ₁ ψ₂ h' e hΓ r₁ r₂
    have ht₀ : E[Γ] ⊢ _ ≡ (a.grp E _).ind _ _ typ := ht
    cases h' with
    | const => exact r₂.elim
    | pi ht' => exact (pi_ne_ind hE hΓ (((TypeEq.ofDefEq ht').symm.trans e.symm).trans ht₀)).elim
    | @recur _ _ _ _ k' is₁' is₂' ht' hi' =>
      obtain ⟨g, s⟩ := k
      obtain ⟨g', s'⟩ := k'
      cases g with
      | some g => exact (h0 ▸ g).elim0
      | none =>
      cases g' with
      | some g => exact (h0 ▸ g).elim0
      | none =>
        have ht' : E[Γ] ⊢ _ ≡ (a.grp E none).ind s' is₁' typ := ht'
        obtain ⟨_, _, hs⟩ := TypeEq.ind_head hE hΓ ((TypeEq.symm ht₀).trans (e.trans ht'))
        cases hs
        rfl

section
variable (hE : EnvWF E) (S : SameEnv E E')

include S in
theorem same_group (a : IndArgs ζ ℓ n ι) (g : Fin ι.ninsts) : (a.block E').group E (some g) = (a.block E).group E (some g) := by
  simp only [group, IndArgs.block, (S.block a.head).inst]

include S in
theorem same_group_type (a : IndArgs ζ ℓ n ι) (g : ι.Grp) (s c f) : ((a.block E').group E g).type s c f = ((a.block E).group E g).type s c f := by
  cases g with
  | none => exact same_ctorType S s c f
  | some g => rw [same_group S]

include S in
theorem same_classFormer (a : IndArgs ζ ℓ n ι) (k : ι.Cls) : (a.block E').former E k = (a.block E).former E k := by
  obtain ⟨_ | g, s⟩ := k
  · rfl
  · simp only [Inductive.former, IndArgs.block, (S.block a.head).inst]

include hE S

theorem other_base {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a) : E[Γ] ⊢ a.base E ⊣ (a.block E').ctx{a.levels} := by
  rw [Inductive.ctx, Ctx.instL_append, (S.block a.head).params]
  apply SubstEq.extendFamily (paramSubstEq ha.params)
  intro s
  obtain ⟨v, h⟩ := (same_indexTele S ha s).pi (.sortDF (l := (a.block E).level{a.levels}))
  have hf := Defeq.defeqDF h (same_former hE S ha s).left
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele, same_level S] using! hf

theorem other_grpBase {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a) (g : ι.Grp) :
    E[Γ] ⊢ a.grpBase E g ⊣ ((a.block E').ambCtx g ++ ((a.block E').group E g).fams){a.levels} := by
  cases g with
  | none => exact other_base hE S ha
  | some g =>
    rw [Ctx.instL_append, same_group S]
    apply SubstEq.extendFamily (other_base hE S ha)
    intro s
    have hf := (ha.grp hE (some g)).former hE s
    have e : ((((a.block E).group E (some g)).fams){a.levels}.proj s).subst
        (Fin.append (a.base E) fun j => (a.grp E (some g)).former E (j.castLE s.isLt.le)) =
        (((a.grp E (some g)).block E).indexTele (a.grp E (some g)).levels s (a.grp E (some g)).params).pi
          (.sort ((a.grp E (some g)).block E).level{(a.grp E (some g)).levels}) := by
      simp [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele, group, Group.inst, IndArgs.grp, Expr.subst]
      rfl
    exact e ▸ hf

theorem other_index {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a) {k : ι.Cls} {m : Nat} {τ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) m}
    {σ : Subst ζ ℓ m n} (h : Subst.comp τ{a.levels} σ = a.base E) {is : Subst ζ ι.nlevels (ι.ar k) m} {ys : Subst ζ ℓ (ι.ar k) n}
    (hx : ∀ i, E[Γ] ⊢ Subst.comp is{a.levels} σ i ≡ ys i : ((a.block E').classIndexType E τ k is i){a.levels}.subst σ) (i) :
    E[Γ] ⊢ Subst.comp is{a.levels} σ i ≡ ys i :
      ((a.grp E k.1).block E).indexType (a.grp E k.1).levels k.2 (a.grp E k.1).params (Subst.comp is{a.levels} σ) i := by
  obtain ⟨_ | g, s⟩ := k
  · refine same_index hE S ha (fun i => ?_) i
    have e : ((a.block E').classIndexType E τ ⟨none, s⟩ is i){a.levels}.subst σ =
        (a.block E').indexType a.levels s a.params (Subst.comp is{a.levels} σ) i := by
      rw [classIndexType, Expr.instL_subst, Expr.subst_subst]
      simp only [indexType, group]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v =>
        have h := congrFun h (v.castAdd _)
        have h' : a.base E (v.castAdd _) = a.params v := Fin.append_left _ _ v
        rw [h'] at h
        simpa [Subst.comp] using! h
      | right j => simp [Subst.comp]
    exact e ▸ hx i
  · have e : (a.block E').classIndexType E τ ⟨some g, s⟩ is = (a.block E).classIndexType E τ ⟨some g, s⟩ is := by
      funext i
      simp only [classIndexType, same_group S]
    have hx := hx i
    rw [e, a.classIndexType_eq E rfl h] at hx
    exact hx

theorem pos_hyp {I' : Inductive ζ ι} {us : Fin ι.nlevels → Level ℓ} {m : Nat} {Θ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m} {t u φ}
    (hI : E[I'.ctx] ⊢ ok) (h : I'.Pos E (typing E) Θ R t u φ) :
    ∀ {φ' τ}, I'.FormEq E (typing E) Θ τ φ φ' → E[Θ] ⊢ ok →
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : IndArgs ζ ℓ n ι} {σ : Subst ζ ℓ m n}, a.block E' = I' → a.levels = us →
      IndArgsEq E Γ a a → E[Γ] ⊢ ok → E[Γ] ⊢ σ ⊣ Θ{us} → Subst.comp τ{us} σ = a.base E → R.OK E a σ →
      HypEq (typing E) E Γ a (t{us}.subst σ) (φ'{us}.subst σ) (φ'{us}.subst σ) := by
  have T := transfers (ℓ := ℓ) hE us
  induction h using Pos.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | const e h ho =>
    intro φ' τ hf _ n Γ a σ _ _ _ _ _ _ _
    cases hf
    exact .const
  | @pi m Θ S t φ A b v w ht hA ho hb' ih =>
    intro φ' τ hf hΘ n Γ a σ hb hl ha hΓ hσ hτ hS
    cases hf with | pi hA' hf =>
    have hA₀ := T.subst hΘ hA hσ
    have hΓ' : E[Γ.snoc (A{us}.subst σ)] ⊢ ok := .snoc hΓ ⟨_, hA₀⟩
    have hσ' : ∀ v, E[Γ.snoc (A{us}.subst σ)] ⊢ σ.lift v : (((Θ.snoc A){us}.get v).subst σ.lift) := by
      intro v
      cases v using Fin.lastCases with
      | last => simpa [Expr.wk_subst, ← Expr.subst_wk] using! T.last hΓ'
      | cast v => simpa [Expr.wk_subst, ← Expr.subst_wk] using! T.wk (A := A{us}.subst σ) (hσ v)
    have ⟨e, he⟩ := hb'.typed
    have hB := T.subst (T.snoc hΘ hA) he hσ'
    have ha' : IndArgsEq E (Γ.snoc (A{us}.subst σ)) (a.subst Subst.wk) (a.subst Subst.wk) :=
      ⟨rfl, rfl, fun p => by simpa using! (ha.params p).substitution (SubstWF.wk (A{us}.subst σ) hΓ)⟩
    refine .pi (T.subst hΘ ht hσ) (T.subst hΘ hA' hσ) (T.subst hΘ hA' hσ) (hB.trans hB.symm) ?_
    refine ih hf (T.snoc hΘ hA) hb hl ha' hΓ' hσ' ?_ ?_
    · rw [Subst.instL_comp, Subst.wk_instL, ← IndArgs.base_subst, ← hτ, Subst.comp_assoc, Subst.comp_assoc]
      congr 1
      funext v
      simp [Subst.comp, Expr.subst_wk]
    · intro v
      cases v using Fin.lastCases with
      | last => simp only [Roles.snoc, Fin.snoc_last]
      | cast v =>
        have h := hS v
        simp only [Roles.snoc, Fin.snoc_castSucc]
        cases hv : S v with
        | param w =>
          rw [hv] at h
          simp only [Role.subst]
          simp [h, Subst.comp, Expr.subst_wk]
        | type k =>
          rw [hv] at h
          simp only [Role.subst]
          simp [h, ← IndArgs.grp_subst, ← IndArgs.former_subst, Expr.subst_wk]
        | field φ => trivial
  | @type m Θ R t u x k is ht hx ho =>
    intro φ' τ hf hΘ n Γ a σ hb hl ha hΓ hσ hτ hS
    cases hf with | recur hi =>
    subst hb hl
    have h₁ := other_index hE S ha hτ fun i => T.subst hΘ (hi i) hσ
    have hq := (ha.grp hE k.1).params
    refine .recur ?_ fun i => (indexType_congr (hE.entryWF _).block i hq h₁).conv ((h₁ i).symm.trans (h₁ i))
    have hr : σ x = (a.grp E k.1).former E k.2 := by
      have hr := hS x
      rwa [hx] at hr
    have ht := T.subst hΘ ht hσ
    rw [Expr.instL_apps, Expr.subst_apps] at ht
    change E[Γ] ⊢ _ ≡ (σ x).apps _ : _ at ht
    rw [hr] at ht
    exact .tail (.tail (.single ⟨_, ht⟩)
      ⟨_, T.former trivial hΓ hq fun i => (h₁ i).left⟩) ⟨_, T.ind trivial rfl rfl hq h₁⟩
  | @nest m Θ R t m₀ Γ₀ R₀ ρ g a₀ s is ht h2 ho hr hcl heq _ _ =>
    intro φ' τ hf hΘ n Γ a σ hb hl ha hΓ hσ hτ hS
    cases hf with | recur hi =>
    subst hb hl
    have h₁ := other_index hE S ha hτ fun i => T.subst hΘ (hi i) hσ
    have hq := (ha.grp hE (some g)).params
    refine .recur (k := ⟨some g, s⟩) ?_ fun i => (indexType_congr (hE.entryWF _).block i hq h₁).conv ((h₁ i).symm.trans (h₁ i))
    have ht := T.subst hΘ ht hσ
    have hs : Subst.comp (fun v => .var (ρ v)) σ = Subst.comp ((a.block E').close E R₀){a.levels} (a.base E) := by
      funext v
      have h₁ := hr.roles v
      have h₂ := hS (ρ v)
      change σ (ρ v) = ((a.block E').close E R₀ v){a.levels}.subst (a.base E)
      cases hv : R₀ v with
      | param w =>
        rw [hv] at h₁
        rw [h₁] at h₂
        simp only [close, hv]
        exact h₂.trans (Fin.append_left _ _ w).symm
      | type k =>
        rw [hv] at h₁
        rw [h₁] at h₂
        simp only [close, hv, same_classFormer S]
        exact h₂.trans (a.former_base E k).symm
      | field φ => rw [hv] at h₁; exact h₁.elim
    have he p : ((a₀.params p).subst fun v => .var (ρ v)){a.levels}.subst σ =
        (a₀.params p){a.levels}.subst (Subst.comp ((a.block E').close E R₀){a.levels} (a.base E)) := by
      rw [Expr.instL_subst, Expr.subst_subst, ← hs]
      rfl
    have heq : ArgsEq (typing E) E (a.block E').ctx (a₀.subst ((a.block E').close E R₀)) ((a.block E).inst g) := (S.block a.head).inst ▸ heq
    let b₀ : IndArgs ζ ℓ n (ι.insts g) := ⟨a₀.head, a₀.levels{a.levels},
        fun p => ((a₀.params p).subst fun v => .var (ρ v)){a.levels}.subst σ⟩
    have h₀ : b₀.head = (a.grp E (some g)).head := heq.head
    have hpar : ∀ p, E[Γ] ⊢ b₀.params p ≡ (a.grp E (some g)).params p : ((b₀.block E).paramType b₀.levels b₀.params p) := by
      intro p
      have h := T.subst hI (heq.params p) (other_base hE S ha)
      simp only [paramType_instL, paramType_subst] at h
      simp only [b₀, he]
      simpa [Subst.comp, IndArgs.grp] using! h
    have hl₀ : b₀.levels = (a.grp E (some g)).levels := congrArg (·{a.levels}) heq.levels
    have hrev := (IndArgsEq.symm hE (⟨h₀, hl₀, hpar⟩ : IndArgsEq E Γ b₀ (a.grp E (some g)))).params
    exact .tail (.tail (.single ⟨_, ht⟩) ⟨_, (T.ind trivial h₀.symm hl₀.symm hrev fun i => (h₁ i).left).symm⟩)
      ⟨_, T.ind trivial rfl rfl hq h₁⟩
  | mk => trivial

end

section
variable (hE : EnvWF E) (S : SameEnv E E') (hΓ : E[Γ] ⊢ ok) {F : Eliminator ζ ℓ n ι} (ha : IndArgsEq E Γ F.args F.args)
  {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
  (hf : ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f)
include hE S hΓ ha hf

theorem other_hyp (f) : HypEq (typing E) E Γ F.args ((F.args.grp E g).fieldType E s c fs f) (F.form E' g s c fs f) (F.form E' g s c fs f) := by
  have hw : InductiveWF E (F.args.block E') := (S.block F.args.head).wf
  cases hw.positive g with | mk φ hp _ hfe =>
  have hfe := hfe s c f
  rw [Subst.liftN_id, Subst.liftN_id, Form.subst_id] at hfe
  have hσ : E[Γ] ⊢ Fin.append (F.args.grpBase E g) (fun j : Fin f.val => fs (j.castLE f.isLt.le)) ⊣
      ((F.args.block E').ambCtx g ++ ((F.args.block E').group E g).fams ++ ((F.args.block E').group E g).tele s c f.val f.isLt.le){F.args.levels} := by
    rw [Ctx.instL_append]
    apply SubstEq.extendFamily (other_grpBase hE S ha g)
    intro j
    have h := hf (j.castLE f.isLt.le)
    rw [← F.args.type_group] at h
    simpa [Group.tele, same_group_type S] using h
  have hh := pos_hyp hE S hw.ctxWF (hp s c f) hfe (hw.groupTele hE g s c f.val f.isLt.le) rfl rfl ha hΓ hσ ?_ ?_
  · rw [same_group_type S, F.args.type_group E g s c f fs] at hh
    have e : ((F.args.block E').groupForm g s c f){F.args.levels}.subst
        (Fin.append (F.args.grpBase E g) fun j => fs (j.castLE f.isLt.le)) = F.form E' g s c fs f := by
      simp only [groupForm, Eliminator.form, Form.instL_subst, Form.subst_subst]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v =>
        cases g with
        | none => simp [Subst.comp, Expr.subst, IndArgs.grpBase, IndArgs.amb]
        | some g => simp [Subst.comp, Expr.subst, IndArgs.grpBase, IndArgs.amb, IndArgs.base]
      | right j => simp [Subst.comp, Expr.subst]
    rw [e] at hh
    exact hh
  · funext v
    cases g with
    | none =>
      simp [Subst.comp, embed, Expr.subst, IndArgs.grpBase, IndArgs.amb, IndArgs.base]
      rfl
    | some g => simp [Subst.comp, embed, Expr.subst, IndArgs.grpBase, IndArgs.amb]
  · intro v
    cases v using Fin.addCases with
    | right j => simp only [Roles.fields, Fin.append_right]
    | left v =>
      cases v using Fin.addCases with
      | right s =>
        simp only [Roles.fields, Roles.bind, Fin.append_left, Fin.append_right, Role.subst]
        exact Fin.append_right _ _ s
      | left v =>
        simp only [Roles.fields, Roles.bind, Fin.append_left]
        cases g with
        | none =>
          simp only [ambRoles, Role.subst]
          exact Fin.append_left _ _ v
        | some g =>
          cases v using Fin.addCases with
          | left w =>
            simp only [ambRoles, Roles.bind, Fin.append_left, Role.subst]
            exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ w)
          | right t =>
            simp only [ambRoles, Roles.bind, Fin.append_right, Role.subst]
            exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ t)

theorem same_form (f) : HypEq (typing E) E Γ F.args ((F.args.grp E g).fieldType E s c fs f) (F.form E g s c fs f) (F.form E' g s c fs f) ∨
    ¬ (F.form E g s c fs f).Recurs ∧ ¬ (F.form E' g s c fs f).Recurs := by
  have h₁ := ha.hypEq hE hΓ hf f
  have hc : (F.form E g s c fs f).cls = (F.form E' g s c fs f).cls := by
    simp only [Eliminator.form, cls_subst, cls_instL]
    exact ((S.block F.args.head).cls g s c f).symm
  by_cases hr : (F.form E g s c fs f).Recurs
  · obtain ⟨_, ht⟩ := (TypeEq.ofDefEq ((ha.grp hE g).fieldType hE f fun j _ => hf j)).left
    exact .inl (hyp_join hE h₁ (other_hyp hE S hΓ ha hf f) (.ofDefEq ht) hΓ hr hc)
  · exact .inr ⟨hr, fun h => hr (recurs_cls.mpr (hc ▸ recurs_cls.mp h))⟩

theorem same_ihTypes (hF : MotivesEq E Γ F F) :
    List.Forall₂ (fun A B => E[Γ] ⊢ A ≡ B typ) (F.ihTypes E g s c fs) (F.ihTypes E' g s c fs) :=
  OptRel.filterMap (fun f => by
    rcases same_form hE S hΓ ha hf f with h | ⟨h, h'⟩
    · exact h.types hE rfl hF hΓ (hf f)
    · rw [no_type h, no_type h']; exact .none) _

theorem same_ihTerms (hF : EliminatorEq E Γ F F) : ListEq E Γ (F.ihTypes E g s c fs) (F.ihTerms E g s c fs) (F.ihTerms E' g s c fs) := by
  unfold Eliminator.ihTypes Eliminator.ihTerms
  induction List.finRange ((ι.sigOf g).nfields s c) with
  | nil => exact .nil
  | cons f l ih =>
    simp only [List.filterMap_cons]
    rcases same_form hE S hΓ ha hf f with h | ⟨h, h'⟩
    · obtain ⟨e₁, e₂, e₃⟩ | ⟨A, b₁, b₂, e₁, e₂, e₃, he⟩ := h.terms hE rfl hF hΓ (hf f)
      · rw [e₁, e₂, e₃]
        exact ih
      · rw [e₁, e₂, e₃]
        exact .cons he ih
    · rw [no_type h, no_term h, no_term h']
      exact ih

omit hΓ in
theorem same_iotaType (hF : MotivesEq E Γ F F) : E[Γ] ⊢ F.iotaType E g s c fs ≡ F.iotaType E' g s c fs : .sort F.level := by
  exact motiveResult_congr (F := F) (k := ⟨g, s⟩) (hF.motives ⟨g, s⟩) (grp_targets hE S ha hf) ((same_grp hE S ha g).ctor hE hf)

theorem same_iotaRhs (hF : EliminatorEq E Γ F F) : E[Γ] ⊢ F.iotaRhs E g s c fs ≡ F.iotaRhs E' g s c fs : F.iotaType E g s c fs := by
  refine (same_ihTerms hE S hΓ ha hf hF).appList ?_
  have hm := hF.minors g s c
  rw [Eliminator.minorType, ← Expr.subst_id (Ctx.pi ..)] at hm
  have ha := Ctx.pi_applyFamily hm (xs₁ := fs) (xs₂ := fs) fun f => by
    simpa [IndArgs.fieldTele, IndArgs.fieldType, Subst.liftN_comp_append] using hf f
  have hs : Subst.comp (Expr.boundVars n ((ι.sigOf g).nfields s c) 0) (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs) = fs := by
    funext i
    simp [Subst.comp, Expr.boundVars, Expr.subst]
  simpa [Eliminator.ihTypes_subst, hs] using! ha

end

section
variable (hE : EnvWF E) (S : SameEnv E E') {F : Eliminator ζ ℓ n ι} (ha : IndArgsEq E Γ F.args F.args)
include hE S ha

theorem same_motiveType (k : ι.Cls) : E[Γ] ⊢ F.motiveType E k ≡ F.motiveType E' k typ :=
  grp_majorPi hE S ha k.2 F.level

theorem same_minorType (hΓ : E[Γ] ⊢ ok) (hF : MotivesEq E Γ F F) (g s c) : E[Γ] ⊢ F.minorType E g s c ≡ F.minorType E' g s c typ := by
  have hg := ha.grp hE g
  have ht := grp_fieldTele hE S ha hΓ s c (g := g)
  have hΓ' := (TeleEq.left ht).appendCtxWF hΓ
  have hr := hF.subst (SubstWF.wkN hΓ ((F.args.grp E g).fieldTele E s c))
  have hv := IndArgsEq.fieldVars hE hg s c hΓ
  rw [IndArgs.grp_subst] at hv
  exact ht.pi_typ (.arrows (same_ihTypes hE S hΓ' hr.args hv hr) hΓ' (.ofDefEq (same_iotaType hE S hr.args hv hr)))

end

section
variable (S : SameEnv E E') {a : IndArgs ζ ℓ n ι}
include S

theorem same_projAllowed {s c f} {ls : Fin ι.nlevels → Level ℓ} : (a.block E').ProjAllowed s c f ls ↔ (a.block E).ProjAllowed s c f ls := by
  simp only [ProjAllowed, same_level S, same_fieldLevel S]

theorem same_largeElim : (a.block E').LargeElim ↔ (a.block E).LargeElim := by
  simp only [LargeElim, same_level S, same_fieldLevel S, same_target S]

theorem same_recAllowed {l : Level ℓ} : (a.block E').RecAllowed l ↔ (a.block E).RecAllowed l := by
  simp only [RecAllowed, same_largeElim S]

theorem same_projType (hE : EnvWF E) (ha : IndArgsEq E Γ a a) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : Projectible ι s c) {maj f}
    (h0 : (a.block E).ProjAllowed s c f a.levels) (hm : E[Γ] ⊢ maj : a.ind s h.indices) :
    E[Γ] ⊢ a.projType E s c maj f ≡ a.projType E' s c maj f : .sort ((a.block E).types.fieldLevel s c f){a.levels} :=
  same_fieldType hE S ha f fun g hg => (Short.Defeq.proj (f := g) h (fun hz i hi => h0 hz i (hi.trans hg.le)) rfl rfl
    (fun p => .of_long (ha.params p)) (.of_long hm)).long hE

end

/-- What is typed over `E'` is typed over `E`. -/
theorem respell (hE : EnvWF E) (S : SameEnv E E') {e₁ e₂ t : Expr ζ ℓ n} (h : Short.Defeq E' Γ e₁ e₂ t) : E[Γ] ⊢ ok → E[Γ] ⊢ e₁ ≡ e₂ : t := by
  have args {m : Nat} {Δ : Ctx ζ ℓ 0 m} {κ : IndSig} {a b : IndArgs ζ ℓ m κ} (h1 : a.head = b.head) (h2 : a.levels = b.levels)
      (h : ∀ p, E[Δ] ⊢ a.params p ≡ b.params p : (a.block E').paramType a.levels a.params p) : IndArgsEq E Δ a b ∧ IndArgsEq E Δ a a := by
    simp only [same_paramType S] at h
    exact ⟨⟨h1, h2, h⟩, ⟨rfl, rfl, fun p => (h p).left⟩⟩
  have long {m : Nat} {Δ : Ctx ζ ℓ 0 m} {a b t : Expr ζ ℓ m} (h : Short.Defeq E Δ a b t) : E[Δ] ⊢ a ≡ b : t := h.long hE
  have short {m : Nat} {Δ : Ctx ζ ℓ 0 m} {a b t : Expr ζ ℓ m} (h : E[Δ] ⊢ a ≡ b : t) : Short.Defeq E Δ a b t := .of_long h
  induction h with
  | var _ ih => exact fun hΓ => .var (ih hΓ)
  | symm _ ih => exact fun hΓ => (ih hΓ).symm
  | trans _ _ ih₁ ih₂ => exact fun hΓ => (ih₁ hΓ).trans (ih₂ hΓ)
  | sort => exact fun _ => .sortDF
  | @const _ _ _ _ η => intro _; rw [S.const η]; exact long .const
  | ind h1 h2 _ _ hp hi =>
    intro hΓ
    obtain ⟨h, ha⟩ := args h1 h2 fun p => hp p hΓ
    rw [same_level S]
    exact .indDF h1 h2 h.params (same_index hE S ha fun i => hi i hΓ)
  | ctor h1 h2 _ _ hp hf =>
    intro hΓ
    obtain ⟨h, ha⟩ := args h1 h2 fun p => hp p hΓ
    have hf := same_fields hE S ha fun f => hf f hΓ
    have ht := same_targets hE S ha fun f => (hf f).left
    exact .defeqDF (.indDF rfl rfl ha.params ht) (h.ctor hE hf)
  | proj h h0 h1 h2 _ _ hp hm =>
    intro hΓ
    obtain ⟨hh, ha⟩ := args h1 h2 fun p => hp p hΓ
    have h0 := (same_projAllowed S).mp h0
    exact .defeqDF (same_projType S hE ha h h0 (hm hΓ).left) (long (.proj h h0 h1 h2 (fun p => short (hh.params p)) (short (hm hΓ))))
  | @projCtor _ _ _ a s c f fs h h0 _ _ hp hf =>
    intro hΓ
    obtain ⟨_, ha⟩ := args rfl rfl fun p => hp p hΓ
    have h0 := (same_projAllowed S).mp h0
    have hf := same_fields hE S ha fun f => hf f hΓ
    have e : a.target E s c fs = h.indices := funext fun i => (h.no_indices i).elim
    have hm : E[_] ⊢ a.ctor s c fs : a.ind s h.indices := e ▸ ha.ctor hE hf
    exact .defeqDF (same_projType S hE ha h h0 hm) (long (.projCtor h h0 (fun p => short (ha.params p)) fun f => short (hf f)))
  | @recr _ _ _ F₁ F₂ k is₁ is₂ _ _ h1 h2 _ hu hr _ _ _ _ hp hm hc hi hx =>
    intro hΓ
    obtain ⟨hh, ha⟩ := args h1 h2 fun p => hp p hΓ
    have hm k := TypeEq.conv (same_motiveType hE S ha k).symm (hm k hΓ)
    have hF : MotivesEq E _ F₁ F₁ := ⟨ha, rfl, fun k => (hm k).left⟩
    have hc g s c := TypeEq.conv (same_minorType hE S ha hΓ hF g s c).symm (hc g s c hΓ)
    have hi := fun i => hi i hΓ
    have hx := hx hΓ
    have hi := grp_index hE S ha hi
    have hg := (same_grp hE S ha k.1).symm hE
    have hx := Defeq.defeqDF (.indDF hg.head hg.levels hg.params (index_move hE (same_grp hE S ha k.1) fun i => (hi i).left)) hx
    exact Defeq.recr hh hu ((same_recAllowed S).mp hr) hm hc hi hx
  | app _ _ ih₁ ih₂ => exact fun hΓ => long (.app (short (ih₁ hΓ)) (short (ih₂ hΓ)))
  | lam _ _ ih₁ ih₂ => exact fun hΓ => long (.lam (short (ih₁ hΓ)) (short (ih₂ (.snoc hΓ ⟨_, (ih₁ hΓ).left⟩))))
  | forallE _ _ ih₁ ih₂ => exact fun hΓ => long (.forallE (short (ih₁ hΓ)) (short (ih₂ (.snoc hΓ ⟨_, (ih₁ hΓ).left⟩))))
  | conv _ _ ih₁ ih₂ => exact fun hΓ => .defeqDF (ih₁ hΓ) (ih₂ hΓ)
  | beta _ _ ih₁ ih₂ => exact fun hΓ => long (.beta (short (ih₁ (.snoc hΓ (Defeq.regular (ih₂ hΓ))))) (short (ih₂ hΓ)))
  | zeta _ _ ih₁ ih₂ => exact fun hΓ => long (.zeta (short (ih₁ hΓ)) (short (ih₂ hΓ)))
  | eta _ ih => exact fun hΓ => long (.eta (short (ih hΓ)))
  | etaStruct h _ _ hp hm =>
    intro hΓ
    obtain ⟨_, ha⟩ := args rfl rfl fun p => hp p hΓ
    exact long (.etaStruct h (fun p => short (ha.params p)) (short (hm hΓ)))
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact fun hΓ => .proofIrrel (ih₁ hΓ) (ih₂ hΓ) (ih₃ hΓ)
  | @iota _ Δ _ F g s c fs hl _ _ _ _ _ hp hm hc hf _ =>
    intro hΓ
    obtain ⟨_, ha⟩ := args rfl rfl fun p => hp p hΓ
    have hl := (same_largeElim S).mp hl
    have hm k := TypeEq.conv (same_motiveType hE S ha k).symm (hm k hΓ)
    have hF : MotivesEq E _ F F := ⟨ha, rfl, hm⟩
    have hc g s c := TypeEq.conv (same_minorType hE S ha hΓ hF g s c).symm (hc g s c hΓ)
    have hG : EliminatorEq E _ F F := ⟨hF, .inl hl, hc⟩
    have hg := ha.grp hE g
    have hf := fun f => hf f hΓ
    have hf := grp_fields hE S ha hf
    have hr := hG.iotaRhs hE hΓ hf
    have h := long (.iota hl (fun p => short (ha.params p)) (fun k => short (hm k)) (fun g s c => short (hc g s c)) (fun f => short (hf f)) (short hr))
    have h1 : E[Δ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaLhs E' g s c fs : F.iotaType E g s c fs := by
      exact Defeq.recr (k := ⟨g, s⟩) ha rfl hG.allowed hm hc (grp_targets hE S ha hf) ((same_grp hE S ha g).ctor hE hf)
    exact .defeqDF (same_iotaType hE S ha hf hF) (h1.symm.trans (h.trans (same_iotaRhs hE S hΓ ha hf hG)))
  | @quot _ _ η _ _ _ _ _ _ _ ih₁ ih₂ => intro hΓ; rw [S.quot η]; exact long (.quot (short (ih₁ hΓ)) (short (ih₂ hΓ)))
  | quotMk _ _ _ ih₁ ih₂ ih₃ => exact fun hΓ => long (.quotMk (short (ih₁ hΓ)) (short (ih₂ hΓ)) (short (ih₃ hΓ)))
  | @quotLift _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    intro hΓ
    have h5 := ih₅ hΓ
    rw [S.quot η] at h5
    exact long (.quotLift (short (ih₁ hΓ)) (short (ih₂ hΓ)) (short (ih₃ hΓ)) (short (ih₄ hΓ)) (short h5) (short (ih₆ hΓ)))
  | quotInd _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    exact fun hΓ => long (.quotInd (short (ih₁ hΓ)) (short (ih₂ hΓ)) (short (ih₃ hΓ)) (short (ih₄ hΓ)) (short (ih₅ hΓ)))
  | @quotIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    intro hΓ
    have h5 := ih₅ hΓ
    rw [S.quot η] at h5
    exact long (.quotIota (short (ih₁ hΓ)) (short (ih₂ hΓ)) (short (ih₃ hΓ)) (short (ih₄ hΓ)) (short h5) (short (ih₆ hΓ)))
  | @delta _ _ _ η => intro _; rw [S.const η]; exact long .delta

theorem lam_typed {m : Nat} {Δ : Ctx ζ ℓ n m} : ∀ {t : Expr ζ ℓ m} {X : Expr ζ ℓ n}, E[Γ] ⊢ Δ.lam t : X → ∃ T, E[Γ ++ Δ] ⊢ t : T := by
  induction Δ with
  | nil => exact fun h => ⟨_, h⟩
  | snoc Δ A ih =>
    intro t X h
    obtain ⟨T, h⟩ := ih h
    cases h.generation with
    | lam _ _ h => exact ⟨_, h⟩

theorem lam_ok {m : Nat} {Δ : Ctx ζ ℓ n m} (hΓ : E[Γ] ⊢ ok) : ∀ {t : Expr ζ ℓ m} {X : Expr ζ ℓ n}, E[Γ] ⊢ Δ.lam t : X → E[Γ ++ Δ] ⊢ ok := by
  induction Δ with
  | nil => exact fun _ => hΓ
  | snoc Δ A ih =>
    intro t X h
    obtain ⟨T, h'⟩ := lam_typed (Δ := Δ) (t := .lam A t) h
    cases h'.generation with
    | lam _ hA _ => exact .snoc (ih h) hA

section
variable (hE : EnvWF E) (S : SameEnv E E') (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
include hE S

theorem same_motiveCtx : TeleEq E .nil (η.motiveCtx E ls u) (η.motiveCtx E' ls u) := by
  have h := η.own_args hE ls
  have hP := (η.blockWF hE).paramClosedWF ls
  rw [Head.motiveCtx, Head.motiveCtx, (S.block η).params]
  refine TeleEq.append (TeleWF.refl_eq hP.teleWF) ?_
  rw [Tele.nil_append]
  refine TeleEq.ofTypes fun i => ?_
  exact TypeEq.sort_uniq hE hP (grp_majorPi hE S h _ u)

theorem same_elimCtx : TeleEq E .nil (η.elimCtx E ls u) (η.elimCtx E' ls u) := by
  obtain ⟨hok, hm⟩ := η.motives_ok hE ls u
  refine TeleEq.append (same_motiveCtx hE S η ls u) ?_
  rw [Tele.nil_append]
  exact TeleEq.ofTypes fun i => TypeEq.sort_uniq hE hok (same_minorType hE S hm.args hok hm _ _ _)

variable (hu : (E.get η).block.RecAllowed u)
include hu

theorem same_recTerm (k : ι.Cls) : ∃ T, E[.nil] ⊢ η.recTerm E ls u k ≡ η.recTerm E' ls u k : T := by
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE k.1
  have h := η.recTerm_typed hE ls u hu k
  rw [Head.recTerm] at h
  obtain ⟨T, h⟩ := lam_typed h
  refine ⟨_, TeleEq.lam ?_ h⟩
  have hg := same_grp hE S he.args k.1
  refine .snoc (TeleEq.append (same_elimCtx hE S η ls u) ?_) ?_
  · rw [Tele.nil_append]; exact grp_indexTele hE S he.args hok k.2
  · rw [Tele.nil_append]
    exact ⟨_, .indDF (a₂ := ((η.elim ls u).args.grp E' k.1).subst (Subst.wkN _)) hg.head hg.levels (Defeq.params_wkN hg.params)
      ((hE.entryWF _).block.indexVars k.2 fun p => (hg.params p).left)⟩

theorem same_ruleTerm (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    ∃ T, E[.nil] ⊢ η.ruleTerm E ls u g s c ≡ η.ruleTerm E' ls u g s c : T := by
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE g
  have hc := (ha.fieldTele hE s c).left.appendCtxWF hok
  have hF := he.subst (SubstWF.wkN hok (((η.elim ls u).args.grp E g).fieldTele E s c))
  have hv := ha.fieldVars hE s c hok
  rw [IndArgs.grp_subst] at hv
  refine ⟨_, TeleEq.lam (t := ((η.elim ls u).subst (Subst.wkN _)).iotaType E g s c (Expr.boundVars _ _ 0))
    (TeleEq.append (same_elimCtx hE S η ls u) ?_) ?_⟩
  · rw [Tele.nil_append]; exact grp_fieldTele hE S he.args hok s c
  · rw [Tele.nil_append]; exact same_iotaRhs hE S hc hF.args hv hF

end

theorem tele_map {ζ' : Sigs} {E₁ : Env ζ'} (pre : Env.Prefix E E₁) {m : Nat} {Δ Δ' : Ctx ζ ℓ n m} (h : TeleEq E Γ Δ Δ') :
    TeleEq E₁ (Γ.map pre.sigs) (Δ.map pre.sigs) (Δ'.map pre.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .snoc ih ⟨u, by simpa using! h.map pre⟩

variable {I I' : Inductive ζ ι}

theorem SameBlk.refl (h : InductiveWF E I) : SameBlk E I I := ⟨rfl, rfl, fun s => TeleWF.refl_eq (h.indicesTele s), rfl, fun _ _ _ _ => rfl, h⟩

theorem SameBlk.map {ζ' : Sigs} {E₁ : Env ζ'} (pre : Env.Prefix E E₁) (h : SameBlk E I I') : SameBlk E₁ (I.map pre.sigs) (I'.map pre.sigs) where
  params := congrArg (Ctx.map pre.sigs) h.params
  types := by
    have h1 := congrArg (Group.map pre.sigs) h.types
    exact h1
  indices s := tele_map pre (h.indices s)
  inst := funext fun g => congrArg (IndArgs.map pre.sigs) (congrFun h.inst g)
  cls g s c f := (cls_map pre.sigs).trans ((h.cls g s c f).trans (cls_map pre.sigs).symm)
  wf := h.wf.map pre

theorem env_snoc (hE : EnvWF E) (h : SameBlk E I I') : SameEnv (E.snoc (.inductive I)) (E.snoc (.inductive I')) := by
  have pre : Env.Prefix E (E.snoc (.inductive I)) := .step .refl
  have there {sig : Sig} {p : Nat} (v : Sigs.At sig ζ p) (J : Inductive ζ ι) :
      (E.snoc (.inductive J)).get ⟨p, .there v⟩ = (E.get ⟨p, v⟩).map (.step .refl) := Env.get_there E (.inductive J) ⟨p, v⟩
  have here (J : Inductive ζ ι) : (E.snoc (.inductive J)).get ⟨ζ.length, .here⟩ = .inductive (J.map (.step .refl)) := Env.get_here E (.inductive J)
  constructor
  · rintro k n ⟨p, v⟩
    cases v with
    | there v => rw [there v I, there v I']
  · rintro ⟨p, v⟩
    cases v with
    | there v => rw [there v I, there v I']
  · rintro κ ⟨p, v⟩
    cases v with
    | here => rw [here, here]; exact h.map (.step .refl)
    | there v =>
      rw [there v I, there v I', Entry.block_map]
      exact (SameBlk.refl (hE.entryWF ⟨p, v⟩).block).map (.step .refl)

theorem respell_ctx (hE : EnvWF E) (S : SameEnv E E') : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E'[Γ] ⊢ ok → E[Γ] ⊢ ok := by
  intro n Γ h
  induction h with
  | nil => exact .nil
  | snoc _ h ih => exact .snoc ih (h.imp fun _ h => respell hE S (.of_long h) ih)

theorem tele_of_pi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} {Δ : Ctx ζ ℓ n m} : ∀ {Δ' : Ctx ζ ℓ n m} {A A'}, E[Γ] ⊢ Δ.pi A ≡ Δ'.pi A' typ →
    TeleEq E Γ Δ Δ' ∧ E[Γ ++ Δ] ⊢ A ≡ A' typ := by
  induction Δ with
  | nil =>
    intro Δ' A A' h
    cases Δ' with
    | nil => exact ⟨.nil, h⟩
    | snoc Δ B => exact absurd (Tele.le Δ) (by omega)
  | snoc Δ B ih =>
    intro Δ' A A' h
    cases Δ' with
    | nil => exact absurd (Tele.le Δ) (by omega)
    | snoc Δ' B' =>
      obtain ⟨h1, h2⟩ := ih h
      have hc := (TeleEq.left h1).appendCtxWF hΓ
      obtain ⟨h3, h4, _⟩ := h2.forallE_inj hE hc
      exact ⟨.snoc h1 (h3.sort_uniq hE hc), h4⟩

end Soulgem.Respell
