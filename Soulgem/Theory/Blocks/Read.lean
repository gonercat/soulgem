module

public import Soulgem.Theory.Blocks.Major

/-! The types and constructors of a record at any levels and parameters, in later environments. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : IndArgs ζ ℓ n ι}

theorem instL_var' {ℓ' m : Nat} (us : Param ℓ' → Level ℓ) (v : Var m) : (Expr.var v : Expr ζ ℓ' m){us} = .var v := rfl

def IndArgs.applied (E : Env ζ) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) : Expr ζ ℓ n :=
  (a.head.formerTerm E s){a.levels}.wkClosed.apps a.params

theorem IndArgs.applied_base (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) :
    E[Γ] ⊢ Fin.append a.params (a.applied E) ≡ a.base E ⊣ (a.block E).ctx{a.levels} := by
  unfold Inductive.ctx IndArgs.base
  rw [Ctx.instL_append]
  refine SubstEq.extendFamily (Inductive.paramSubstEq ha.params) fun s => ?_
  have := IndArgs.former_value hE hΓ ha s
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, Ctx.pi_instL, Inductive.indexTele, IndArgs.applied] using this

theorem IndArgs.ctorBody_base (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (((a.block E).ctorBody s c){a.levels}).subst (a.base E) = (a.fieldTele E s c).pi
      (((a.subst (Subst.wkN _)).former E s).apps ((a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))) := by
  unfold Inductive.ctorBody
  rw [Ctx.pi_instL, Ctx.pi_subst]
  congr 1
  · rw [Expr.instL_apps, Expr.subst_apps]
    congr 1
    · rw [← IndArgs.former_subst]
      simp only [instL_var', Expr.subst, IndArgs.base, Subst.liftN_castAdd, Fin.append_right]
      exact Expr.wkN_eq_subst _ _
    · funext i
      simp only [IndArgs.target, IndArgs.block]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v =>
        simp only [Subst.liftN_castAdd, Fin.append_left]
        exact (Expr.wkN_eq_subst _ _).trans (congrFun (IndArgs.base_subst (E := E) (a := a) (σ := Subst.wkN _)) v)
      | right v => simp [Expr.boundVars]
  · unfold IndArgs.fieldTele Group.tele
    simp only [Ctx.ofEntries_instL]
    rw [Ctx.ofEntries_substN]
    rfl

def IndArgs.ctorTele (E : Env ζ) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ ℓ n :=
  (a.fieldTele E s c).pi ((a.subst (Subst.wkN _)).ind s ((a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0)))

theorem IndArgs.ctorBody_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, E[Γ] ⊢ (((a.block E).ctorBody s c){a.levels}).subst (a.base E) ≡ a.ctorTele E s c : .sort u := by
  have hf := (ha.fieldTele hE s c)
  have hΓ' := hf.left.appendCtxWF hΓ
  have ha' := ha.wkN (a.fieldTele E s c)
  have h3 := (a.subst (Subst.wkN _)).former_apps hE hΓ' (s := s) (is := (a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))
    ha'.params (ha'.target hE (ha.fieldVars hE s c hΓ))
  obtain ⟨v, hv⟩ := hf.pi h3
  rw [IndArgs.ctorBody_base]
  exact ⟨_, hv⟩

theorem IndArgs.ctorType_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ u, E[Γ] ⊢ (((a.block E).ctorBody s c){a.levels}).subst (Fin.append a.params (a.applied E)) ≡
      (a.fieldTele E s c).pi
        ((a.subst (Subst.wkN _)).ind s ((a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))) : .sort u := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  obtain ⟨u, hu⟩ := hB.ctorBody s c
  have h1 := (hu.instLevel a.levels).substitution_congr (hB.ctxWF.instLevel _) (IndArgs.applied_base hE hΓ ha)
  obtain ⟨_, h2⟩ := IndArgs.ctorBody_eq hE hΓ ha s c
  exact ⟨_, h1.trans (h2.retype hE hΓ h1.right)⟩

theorem IndArgsEq.left {a a' : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a') : IndArgsEq E Γ a a :=
  ⟨rfl, rfl, fun p => (h.params p).left⟩

theorem IndArgsEq.ctorTele (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a' : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a') (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) : ∃ u, E[Γ] ⊢ a.ctorTele E s c ≡ a'.ctorTele E s c : .sort u := by
  obtain ⟨_, h1⟩ := IndArgs.ctorBody_eq hE hΓ (a := a) h.left s c
  obtain ⟨_, h2⟩ := IndArgs.ctorBody_eq hE hΓ (a := a') (h.symm hE).left s c
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  obtain ⟨u, hu⟩ := hB.ctorBody s c
  have h3 := (hu.instLevel a.levels).substitution_congr (hB.ctxWF.instLevel _) (h.base hE)
  obtain ⟨η, us, ps⟩ := a
  obtain ⟨η', us', ps'⟩ := a'
  obtain ⟨h4, h5, _⟩ := h
  dsimp only at h4 h5
  subst h4 h5
  exact ⟨_, (h1.symm.trans (h3.retype hE hΓ h1.left)).trans (h2.retype hE hΓ (h3.retype hE hΓ h1.left).right)⟩

end Metalean

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

def restAt (np : Nat) (ps : List Name) (ls : List RawLevel) (Ds : List Tree) (t : Tree) : Tree :=
  (((t.cut np).map Prod.snd).getD (.sort .zero)).fill ps ls (fun _ => none) Ds.reverse 0

theorem levelsOf_eq {lv : Name → Level ℓ} {ls : List RawLevel} {k : Nat} {s : Param k → Level ℓ}
    (h : ls.map (·.eval lv) = List.ofFn s) : levelsOf lv ls k = s := by
  funext i
  have h1 := congrArg (fun l => l[i.val]?) h
  have h2 : ls.length = k := by simpa using congrArg List.length h
  have h3 : i.val < ls.length := by omega
  simpa [levelsOf, h3] using h1

theorem go_opened' {ζ₁ ζ₂ : Sigs} {ℓ₁ ℓ₂ m : Nat} {B : Blocks Φ} (hB : B.Lawful) {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    {pl₁ pl₂ : Place} (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) {Ss ps : List Name} {ls : List RawLevel} (hl : ls.length = ps.length)
    (hn : ps.Nodup) (h : ps.length = ℓ₁) {np ns : Nat} (hs : Ss.length = ns) {lv : Name → Level ℓ₂} {v : Val ζ₂ ℓ₂ m} {r : Tree}
    (hr : r.atoms = ∅) {e : Expr ζ₁ ℓ₁ (np + ns)} (hi : (r.own Ss ps np np).levelsIn ps)
    (hg : go (interp B E₁ pl₁ (levelAt ps)) (ownVal np ns) (paramVars np ns) (r.own Ss ps np np) = some e)
    {Ds : List Tree} {p : Subst ζ₂ ℓ₂ np m}
    (hD : List.Forall₂ (fun t e => go (interp B E₂ pl₂ lv) v ([]) t = some e) Ds (List.ofFn p)) {S : Subst ζ₂ ℓ₂ ns m}
    (hS : ∀ i : Fin ns, go (interp B E₂ pl₂ lv) v ([]) ((Tree.const (Ss.getD i.val .anonymous) ls).apps Ds) = some (S i)) :
    go (interp B E₂ pl₂ lv) v ([]) (r.fill ps ls (fun _ => none) Ds.reverse 0) =
      some (carry pre.sigs (levelsOf lv ls ℓ₁) (Fin.append p S) e) := by
  subst hs
  exact go_opened hB pre hp hl hn h hr hi hg hD fun i => by simpa using hS i

section

variable {E₀ : Env ζ₀} {pl₀ : Place} {b : RawBlock} {I : Inductive ζ₀ ι} (hx : Exact Φ E₀ pl₀ b I)
  {E : Env ζ} (hE : EnvWF E) (pre : E₀.Prefix E) {pl : Place} (hp : ∀ a j, pl₀ a = some j → pl a = some j)
  {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {v : Val ζ ℓ n} {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a)
  (hη : (E.get a.head).block = I.map pre.sigs) {lv : Name → Level ℓ} {ls : List RawLevel}
  (hl : ls.map (·.eval lv) = List.ofFn a.levels) {Ds : List Tree}
  (hD : List.Forall₂ (fun t e => go (interp (blockTerms Φ) E pl lv) v ([]) t = some e) Ds (List.ofFn a.params))
include hx hE hp hΓ ha hη hl hD

theorem Exact.inst_read (hE₀ : EnvWF E₀) (hI : InductiveWF E₀ I) {s : Fin ι.nsorts} {t : IndType} (ht : b.types[s.val]? = some t)
    (hJ : (interp (blockTerms Φ) E pl lv).const t.name (ls.map (·.eval lv)) = some (a.head.formerTerm E s){a.levels}) :
    InstRead E (interp (blockTerms Φ) E pl lv) Γ v a s t.name ls Ds (restAt ι.nparams t.params ls Ds t.type) := by
  obtain ⟨f, r, A, hc, h1, hA⟩ := hx.types s t ht
  have hlen : Ds.length = ι.nparams := by simpa using hD.length_eq
  have h2 : go (interp (blockTerms Φ) E pl lv) v ([]) (r.fill t.params ls (fun _ => none) Ds.reverse 0) =
      some (carry pre.sigs a.levels a.params A) := by
    refine readAt_fill pre hp hl (fun x a h => by cases h) (fun i a' h => ?_) h1
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have hi' : i < ι.nparams := by simpa [paramVars] using hi
    have h3 := hD.get (i := ι.nparams - 1 - i) (by omega) (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h3
    refine ⟨Ds[ι.nparams - 1 - i], ?_, ?_⟩
    · rw [List.getElem?_reverse (by omega)]
      exact List.getElem?_eq_some_iff.mpr ⟨by omega, by simp only [hlen]⟩
    · refine Eq.trans h3 ?_
      simp only [paramVars, List.getElem_ofFn, carry, Expr.map, instL_var', Expr.subst]
  refine ⟨hJ, ?_, ?_⟩
  · exact List.forall₂_iff_get.mpr ⟨hD.length_eq, fun i h3 h4 => by
      have h5 := hD.get h3 h4
      have h6 := ha.params ⟨i, by simpa using h4⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn] at h5 ⊢
      exact .of_go h5 h6⟩
  · obtain ⟨u, hu⟩ := TypeEq.defeq hE₀ hI.paramTele.ctxWF hA
    have h3 := ((hu.map pre).instLevel a.levels).substitution_congr
      (by have := (hE.entryWF a.head).block.paramTele.ctxWF.instLevel a.levels; rw [hη] at this; exact this)
      (by have := Inductive.paramSubstEq ha.params; rw [IndArgs.block, hη] at this; exact this)
    have e : ((((I.indices s).pi (.sort I.level)).map pre.sigs){a.levels}).subst a.params =
        ((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}) := by
      rw [IndArgs.block, hη]
      simp [Inductive.indexTele, Ctx.map_pi, Ctx.pi_instL, Ctx.pi_subst]
      rfl
    rw [e] at h3
    exact ⟨_, _, by rw [restAt, hc]; exact h2, h3⟩

theorem Exact.ctor_read (hn : b.types.length = ι.nsorts) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {t : IndType} {k : Ctor}
    (ht : b.types[s.val]? = some t) (hk : (b.ctorsOf t.name)[c.val]? = some k) (hat : k.type.atoms = ∅)
    (hS : ∀ (s' : Fin ι.nsorts) t', b.types[s'.val]? = some t' →
      (interp (blockTerms Φ) E pl lv).const t'.name (ls.map (·.eval lv)) = some (a.head.formerTerm E s'){a.levels})
    (hC : (interp (blockTerms Φ) E pl lv).const k.name (ls.map (·.eval lv)) = some (a.head.ctorTerm E s c){a.levels}) :
    CtorRead E (interp (blockTerms Φ) E pl lv) Γ v a s c k.name ls (restAt ι.nparams k.params ls Ds k.type) := by
  obtain ⟨f, r, _, hc, -, h1⟩ := hx.ctors s c t k ht hk
  have hlen : Ds.length = ι.nparams := by simpa using hD.length_eq
  have hr : r.atoms = ∅ := Tree.cut_rest_atoms hc hat
  unfold readAt at h1
  split at h1
  swap; · cases h1
  next hi =>
  obtain ⟨hi1, hi2, hi3⟩ := hi
  have hll : ls.length = k.params.length := by
    rw [hi3]; simpa using congrArg List.length hl
  have hb : (b.types.map (·.name)).length = ι.nsorts := by simpa using hn
  have h2 := go_opened' (blockTerms_lawful (Φ := Φ)) pre hp hll hi2 hi3 hb hr hi1 h1 hD (S := a.applied E) (lv := lv) (v := v)
    (fun i => by
      have h4 : i.val < b.types.length := by rw [hn]; exact i.isLt
      have h5 := hS i _ (List.getElem?_eq_getElem h4)
      have h6 : (b.types.map (·.name)).getD i.val .anonymous = b.types[i.val].name := by simp [h4]
      rw [h6, apps_go _ _ _ (t' := ((a.head.formerTerm E i){a.levels}).wkClosed) (as' := List.ofFn a.params)]
      · rw [appL_eq_apps _ _ (List.length_ofFn)]
        unfold IndArgs.applied
        congr 2
        funext j
        exact congrFun (toFn_ofFn _) j
      · simp only [go]
        exact congrArg (Option.map _) h5
      · exact hD)
  rw [levelsOf_eq hl] at h2
  obtain ⟨u, h3⟩ := IndArgs.ctorType_eq hE hΓ ha s c
  have e : carry pre.sigs a.levels (Fin.append a.params (a.applied E)) (I.ctorBody s c) =
      (((a.block E).ctorBody s c){a.levels}).subst (Fin.append a.params (a.applied E)) := by
    rw [IndArgs.block, hη]
    unfold carry
    congr 2
    unfold Inductive.ctorBody
    rw [Ctx.map_pi, Expr.map_apps]
    unfold Group.tele
    rw [Ctx.ofEntries_map]
    rfl
  rw [← e] at h3
  exact ⟨hC, _, _, by rw [restAt, hc]; exact h2, h3⟩

end

end Soulgem
