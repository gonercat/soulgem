module

public import Soulgem.Rules.TStage

/-! Projections, eta, and the projection equations: stage (c) and the rest of stage (e). -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits)

theorem prjs_length {T : Name} {s : Term} {i : Nat} : (prjs T s i).length = i := by simp [prjs]
theorem prjs_succ {T : Name} {s : Term} {i : Nat} : prjs T s (i + 1) = prjs T s i ++ [.proj T i s] := by simp [prjs, List.range_succ]

theorem prjs_lst {T : Name} {s : Term} {i : Nat} {ρ : Nat → Term} : pushes ρ (prjs T s i) = fun v => if v < i then .proj T (i - 1 - v) s else ρ (v - i) := by
  have h : prjs T s i = lst (fun v => if v < i then .proj T (i - 1 - v) s else ρ (v - i)) i := by
    refine List.ext_getElem (by simp [prjs, lst]) fun j h h' => ?_
    have hj : j < i := by simpa [prjs] using h
    simp only [prjs, lst, List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
    rw [ite_eq_left (by omega)]; congr 1; omega
  rw [h]
  have := pushes_lst (k := i) (τ := fun v => if v < i then .proj T (i - 1 - v) s else ρ (v - i))
  simp only [show ∀ v, (v + i < i) = False from fun v => eq_false (by omega), ite_false, Nat.add_sub_cancel] at this
  exact this

theorem prjs_subst {T : Name} {s : Term} {i : Nat} {τ : Nat → Term} : (prjs T s i).map (·.subst τ) = prjs T (s.subst τ) i := by
  simp only [prjs, List.map_map]; rfl

section
variable {E : Sig} {n : Nat}

theorem _root_.Inj.Args.left {Γ : Ctx} (hE : ClosedEnv E) (hΓ : CtxOK E n Γ) {Δ : Tele} {as as' : List Term} : ∀ {σ : Nat → Term}, Args E n Γ σ Δ as as' → Args E n Γ σ Δ as as := by
  induction Δ generalizing as as' with
  | nil => intro σ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as <;> cases as' <;> first | exact h.elim | exact ⟨(h.1.regular hE hΓ).2.1, ih h.2⟩

/-- Equal arguments give equal substitutions. -/
theorem _root_.Inj.SubEq.pushes₂ {Γ : Ctx} {Δ : Tele} {as as' : List Term} : ∀ {σ σ' : Nat → Term} {Θ : Ctx}, SubEq E n Γ Θ σ σ' → Args E n Γ σ Δ as as → Args E n Γ σ' Δ as' as' →
    Args E n Γ σ Δ as as' → SubEq E n Γ (Δ.reverse ++ Θ) (pushes σ as) (pushes σ' as') := by
  induction Δ generalizing as as' with
  | nil => intro σ σ' Θ h _ _ h'; cases as <;> cases as' <;> first | exact h | exact h'.elim
  | cons A Δ ih =>
    intro σ σ' Θ h h1 h2 h3
    cases as <;> cases as' <;> first | exact h3.elim | skip
    rw [rev_cons]
    exact ih (σ := push _ σ) (σ' := push _ σ') (h.snoc h1.1 h2.1 h3.1) h1.2 h2.2 h3.2
end

variable {B : Block}

/-- The type of field `i` over the parameters and an element of the structure. -/
def fam (f : Family) (c : Ctor) (i : Nat) (A : Term) : Term := A.subst (pushes (wk 1) (prjs f.name (.var 0) i))

def pj (B : Block) (f : Family) (c : Ctor) (i : Nat) (A : Term) : Projection :=
  ⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (fam f c i A)⟩

def pjs (B : Block) (f : Family) (c : Ctor) : List Projection := (B.types c).mapIdx (pj B f c)

theorem mem_pjs {f : Family} {c : Ctor} {p : Projection} : p ∈ pjs B f c ↔ ∃ i A, (B.types c)[i]? = some A ∧ p = pj B f c i A := by grind [pjs]

theorem mem_projections {p : Projection} : p ∈ B.projections ↔ ∃ f ∈ B.own, f.hasProj ∧ ∃ c ∈ f.ctors, ∃ i A, (B.types c)[i]? = some A ∧ p = pj B f c i A := by
  have e : B.projections = B.own.flatMap fun f => if !f.hasProj then [] else f.ctors.flatMap (pjs B f) := by
    unfold Block.projections pjs pj fam
    congr 1; funext f; split
    · rfl
    · congr 1; funext c; congr 1; funext i A
      simp only [prjs_lst, wk]
  rw [e]; grind [pjs]

/-- A signature with the first projections of a structure. -/
def addPj (E : Sig) (ps : List Projection) : Sig := { E with projections := ps ++ E.projections }

theorem le_addPj {E : Sig} {ps : List Projection} : E.Le (addPj E ps) := ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_append_right _ h, fun _ h => h, rfl, Nat.le_refl _⟩

theorem ok_addPj {E : Sig} (hE : SigOK E) {ps : List Projection} (h : ∀ p ∈ ps, E.Has p.typeName ∧ ∃ C, J E p.univs [] p.type p.type C) : SigOK (addPj E ps) where
  closed := ⟨hE.closed.const, hE.closed.eqn, fun p hp ls => (List.mem_append.1 hp).elim (fun hp => (below_instL.2 ((h p hp).2.choose_spec.free hE.closed).1).closed) fun hp => hE.closed.proj p hp ls, hE.closed.prf⟩
  lev := ⟨hE.lev.const, hE.lev.eqn, fun p hp => (List.mem_append.1 hp).elim (fun hp => (h p hp).2.choose_spec.levels.1) (hE.lev.proj p)⟩
  const c hc := SigOK.uses_mono le_addPj (hE.const c hc)
  eqn q hq := ⟨SigOK.uses_mono le_addPj (hE.eqn q hq).1, SigOK.uses_mono le_addPj (hE.eqn q hq).2⟩
  proj p hp := (List.mem_append.1 hp).elim (fun hp => ⟨.mono le_addPj (h p hp).1, SigOK.uses_mono le_addPj ((h p hp).2.choose_spec.uses).1⟩)
    fun hp => ⟨.mono le_addPj (hE.proj p hp).1, SigOK.uses_mono le_addPj (hE.proj p hp).2⟩

/-- A sort that types a type of the budget is typed. -/
theorem srt_ty {E : Sig} {n : Nat} {Γ : Ctx} {l : Level} (h : l.Scoped n) (h' : Within l E.M) : ∃ k, J E n Γ (.sort l) (.sort l) (.sort k) := ⟨_, .sort h h .rfl h'⟩

/-- A structure: a declared type with one constructor and no indices, over a signature with its type. -/
structure Struct (E : Sig) (B : Block) (f : Family) (c : Ctor) : Prop where
  wf : SigOK E
  ht : ∀ i A, ∃ k, k ≤ E.M ∧ E.H.p (pj B f c i A) k
  params : IsTel E B.univs [] B.params
  own : f.outer = none
  ty : J E B.univs B.params.reverse (f.at B f.name) (f.at B f.name) (.sort B.level)
  tele : IsTel E B.univs B.params.reverse (B.types c)
  lev : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∃ A, (B.types c)[p]? = some A ∧
    Within a.level E.M ∧ J E B.univs (((B.types c).take p).reverse ++ B.params.reverse) A A (.sort a.level)

theorem Struct.mono {E E' : Sig} {f : Family} {c : Ctor} (hs : E.Le E') (hE' : SigOK E') (h : Struct E B f c) : Struct E' B f c :=
  ⟨hE', fun i A => let ⟨k, h1, h2⟩ := h.ht i A; ⟨k, Nat.le_trans h1 hs.bud, hs.ht ▸ h2⟩, h.params.mono hs, h.own, h.ty.mono hs, h.tele.mono hs, fun p a ha => (h.lev p a ha).imp fun _ h => ⟨h.1, h.2.1.mono hs.bud, h.2.2.mono hs⟩⟩

section
variable {E : Sig} {f : Family} {c : Ctor} (hS : Struct E B f c)
include hS

theorem Struct.pctx : CtxOK E B.univs B.params.reverse := by have := hS.params.ctx (Γ := []) trivial; simpa using this

theorem Struct.dom : IsTel E B.univs [] (B.params ++ [f.at B f.name]) := IsTel.append.2 ⟨hS.params, ⟨_, by simpa using hS.ty⟩, trivial⟩

theorem Struct.at_eq {ρ : Nat → Term} : (f.at B f.name).subst ρ = apps (.const f.name (Level.params B.univs)) (lst ρ B.params.length) := by
  rw [own_at hS.own, subst_apps, lst_subst]; rfl

/-- The type of a projection of `s`. -/
theorem at_beta {i : Nat} {A : Term} {l : Level} (hl : Within l E.M) (hC : J E B.univs (f.at B f.name :: B.params.reverse) (fam f c i A) (fam f c i A) (.sort l))
    {Γ : Ctx} {ρ : Nat → Term} (hρ : SubEq E B.univs Γ B.params.reverse ρ ρ) {s : Term} (hs : J E B.univs Γ s s ((f.at B f.name).subst ρ)) :
    J E B.univs Γ (Projection.at (pj B f c i A) (Level.params B.univs) (lst ρ B.params.length) s) (A.subst (pushes ρ (prjs f.name s i))) (.sort l) := by
  have hE := hS.wf.closed
  have hnil : SubEq E B.univs Γ [] (fun i => ρ (i + B.params.length)) (fun i => ρ (i + B.params.length)) := ⟨hρ.1, nofun, nofun, nofun⟩
  have h1 : Args E B.univs Γ (fun i => ρ (i + B.params.length)) (B.params ++ [f.at B f.name]) (lst ρ B.params.length ++ [s]) (lst ρ B.params.length ++ [s]) := by
    have := SubEq.args (Δ := B.params) (Θ := []) (τ := ρ) (by simpa using hρ)
    exact this.append (.one (by rw [pushes_lst]; exact hs))
  have hb : J E B.univs ((B.params ++ [f.at B f.name]).reverse ++ []) (fam f c i A) (fam f c i A) (.sort l) := by simpa using hC
  have h2 := lams_beta hE hnil hS.dom (srt_ty hC.levels.2.2 hl) hb h1
  have hcl := ((lams_ty (Γ := []) hS.dom (srt_ty hC.levels.2.2 hl) hb).free hE).1
  rw [Below.closed hcl, pushes_append, pushes_lst] at h2
  have e : (fam f c i A).subst (pushes ρ [s]) = A.subst (pushes ρ (prjs f.name s i)) := by
    rw [fam, subst_cmp, pushes_cmp, prjs_subst]; rfl
  rw [e] at h2
  simp only [Projection.at, pj, instL_params]; exact h2

/-- A projection of an element of the structure. -/
theorem proj_ty {i : Nat} {A : Term} {l : Level} (hp : pj B f c i A ∈ E.projections) (hl : Within l E.M) (hC : J E B.univs (f.at B f.name :: B.params.reverse) (fam f c i A) (fam f c i A) (.sort l))
    {Γ : Ctx} {ρ : Nat → Term} (hρ : SubEq E B.univs Γ B.params.reverse ρ ρ) {s s' : Term} (hs : J E B.univs Γ s s' ((f.at B f.name).subst ρ)) :
    J E B.univs Γ (.proj f.name i s) (.proj f.name i s') (A.subst (pushes ρ (prjs f.name s i))) := by
  have hE := hS.wf.closed
  have h1 := hS.ty.subst hE hρ
  have hΓ' : CtxOK E B.univs ((f.at B f.name).subst ρ :: Γ) := .cons ⟨_, h1⟩ hρ.1
  have hw := SubEq.wk hE (Δ := [(f.at B f.name).subst ρ]) (Γ := Γ) hΓ'
  have hv : J E B.univs ((f.at B f.name).subst ρ :: Γ) (.var 0) (.var 0) ((f.at B f.name).subst (cmp ρ (wk 1))) := by
    have := (SubEq.id hE hΓ').left 0 _ rfl
    rwa [subst_var, shift_wk, subst_cmp] at this
  have h2 := at_beta hS hl hC (hρ.cmp hE hw) hv
  have hsr := (hs.regular hE hρ.1).2.1
  have h3 := at_beta hS hl hC hρ hsr
  have h0 : J E B.univs Γ (apps (.const f.name (Level.params B.univs)) (lst ρ B.params.length)) (apps (.const f.name (Level.params B.univs)) (lst ρ B.params.length)) (.sort B.level) := by
    rw [← hS.at_eq]; exact h1
  refine .conv (.proj (p := pj B f c i A) (l' := l) hp (by simp [pj, Level.params]) (let ⟨k, h1, h2⟩ := hS.ht i A; ⟨k, h2, params_fit h1⟩) h0 (by show J _ _ _ _ _ (apps (.const f.name _) _); rw [← hS.at_eq]; exact hs) ?_) h3
  have h4 := (h2.regular hE hΓ').2.1
  rw [hS.at_eq] at h4
  rw [Projection.over, show (lst ρ B.params.length).map (·.shift 1 0) = lst (cmp ρ (wk 1)) B.params.length from by
    rw [← lst_subst]; exact List.map_congr_left fun a _ => shift_wk]
  exact h4

/-- All fields before `i` have typed projections. -/
def Flds (E : Sig) (B : Block) (f : Family) (c : Ctor) (i : Nat) : Prop := ∀ j, j < i → ∀ A, (B.types c)[j]? = some A →
  pj B f c j A ∈ E.projections ∧ ∃ l, Within l E.M ∧ J E B.univs (f.at B f.name :: B.params.reverse) (fam f c j A) (fam f c j A) (.sort l)

theorem prjs_args {i : Nat} (hi : i ≤ c.fields.length) (hb : Flds E B f c i) {Γ : Ctx} {ρ : Nat → Term} (hρ : SubEq E B.univs Γ B.params.reverse ρ ρ) {s : Term}
    (hs : J E B.univs Γ s s ((f.at B f.name).subst ρ)) : Args E B.univs Γ ρ ((B.types c).take i) (prjs f.name s i) (prjs f.name s i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    obtain ⟨A, hA⟩ : ∃ A, (B.types c)[i]? = some A := ⟨_, List.getElem?_eq_getElem (by rw [types_length]; omega)⟩
    rw [List.take_add_one, hA, prjs_succ]
    obtain ⟨hp, l, hl, hC⟩ := hb i (Nat.lt_succ_self _) A hA
    exact (ih (by omega) fun j hj => hb j (by omega)).append (.one (proj_ty hS hp hl hC hρ hs))

/-- The type of field `i` over an element, from the projections before it. -/
theorem fam_typed {i : Nat} {a : Field} (ha : c.fields[i]? = some a) (hb : Flds E B f c i) : ∃ A, (B.types c)[i]? = some A ∧
    Within a.level E.M ∧ J E B.univs (f.at B f.name :: B.params.reverse) (fam f c i A) (fam f c i A) (.sort a.level) := by
  have hE := hS.wf.closed
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨A, hA, hl, h⟩ := hS.lev i a ha
  have hΓ : CtxOK E B.univs (f.at B f.name :: B.params.reverse) := .cons ⟨_, hS.ty⟩ hS.pctx
  have hw := SubEq.wk hE (Δ := [f.at B f.name]) (Γ := B.params.reverse) hΓ
  have hv := (SubEq.id hE hΓ).left 0 _ rfl
  rw [subst_var, shift_wk] at hv
  exact ⟨A, hA, hl, h.subst hE (hw.pushes (prjs_args hS (Nat.le_of_lt hi) hb hw hv))⟩

/-- (c): projection `i` over the constants and the projections before it; and the signature with them is well formed. -/
theorem stage_c : ∀ i, i ≤ c.fields.length → SigOK (addPj E ((pjs B f c).take i)) ∧ Flds (addPj E ((pjs B f c).take i)) B f c i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have : addPj E ((pjs B f c).take 0) = E := rfl
    rw [this]; exact hS.wf
  | succ i ih =>
    intro hi
    obtain ⟨hw, hb⟩ := ih (by omega)
    obtain ⟨a, ha⟩ : ∃ a, c.fields[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨A, hA, hl, h⟩ := fam_typed (hS.mono le_addPj hw) ha hb
    have hle : (addPj E ((pjs B f c).take i)).Le (addPj E ((pjs B f c).take (i + 1))) := ⟨fun _ h => h, fun _ h => h, fun p hp => by
      simp only [addPj, List.mem_append, List.take_add_one] at hp ⊢; exact hp.imp_left .inl, fun _ h => h, rfl, Nat.le_refl _⟩
    have hp : (pjs B f c)[i]? = some (pj B f c i A) := by simp [pjs, hA]
    have hS' := hS.mono le_addPj hw
    have ht := lams_ty (Γ := []) hS'.dom (srt_ty h.levels.2.2 hl) (by simpa using h)
    have hn := (head_lv (c := f.name) (d := f.name) (by have := hS'.ty; rw [own_at hS.own] at this; exact this)).1
    have hq := ok_addPj hw (ps := [pj B f c i A]) fun p hp => by cases List.mem_singleton.1 hp; exact ⟨let ⟨k, h1, h2, _⟩ := hn; ⟨k, h1, h2⟩, _, ht⟩
    have hsm (p : Projection) : p ∈ [pj B f c i A] ++ ((pjs B f c).take i ++ E.projections) ↔ p ∈ (pjs B f c).take (i + 1) ++ E.projections := by
      simp only [List.take_add_one, hp, Option.toList, List.mem_append, List.mem_singleton]; grind
    refine ⟨hq.same ⟨⟨fun _ h => h, fun _ h => h, fun p h => (hsm p).1 h, fun _ h => h, rfl, Nat.le_refl _⟩, fun _ h => h, fun _ h => h, fun p h => (hsm p).2 h, fun _ h => h, rfl, Nat.le_refl _⟩, fun j hj A' hA' => ?_⟩
    · by_cases hji : j < i
      · obtain ⟨h1, l, hl, h2⟩ := hb j hji A' hA'
        exact ⟨hle.proj _ h1, l, hl, h2.mono hle⟩
      · obtain rfl : j = i := by omega
        cases hA.symm.trans hA'
        refine ⟨?_, _, hl, h.mono hle⟩
        simp [addPj, List.take_add_one, hp]
end

/-! ### Eta and the projection equations -/

/-- The constructor at the variables for its fields. -/
def mkv (B : Block) (f : Family) (c : Ctor) : Term := apps ((f.at B c.name).shift c.fields.length 0) (vars c.fields.length 0)

def pjEqn (B : Block) (f : Family) (c : Ctor) (i : Nat) : Eqn :=
  ⟨B.univs, lams (B.params ++ B.types c) (.proj f.name i (mkv B f c)), lams (B.params ++ B.types c) (.var (c.fields.length - 1 - i))⟩

/-- A structure with its projections and its constructor. -/
structure Full (E : Sig) (B : Block) (f : Family) (c : Ctor) : Prop extends Struct E B f c where
  below : Flds E B f c c.fields.length
  qht : ∀ i, i < c.fields.length → ∃ k, k ≤ E.M ∧ E.H.q (pjEqn B f c i) k
  con : J E B.univs B.params.reverse (f.at B c.name) (f.at B c.name) (pis (B.types c) ((f.at B f.name).subst (wk c.fields.length)))

theorem Full.mono {E E' : Sig} {f : Family} {c : Ctor} (hs : E.Le E') (hE' : SigOK E') (h : Full E B f c) : Full E' B f c :=
  ⟨h.toStruct.mono hs hE', fun j hj A hA => let ⟨h1, l, hl, h2⟩ := h.below j hj A hA; ⟨hs.proj _ h1, l, hl.mono hs.bud, h2.mono hs⟩,
    fun i hi => let ⟨k, h1, h2⟩ := h.qht i hi; ⟨k, Nat.le_trans h1 hs.bud, hs.ht ▸ h2⟩, h.con.mono hs⟩


def etaEqn (B : Block) (f : Family) (c : Ctor) : Eqn :=
  ⟨B.univs, lams (B.params ++ [f.at B f.name]) (.var 0), lams (B.params ++ [f.at B f.name]) (apps ((f.at B c.name).shift 1 0) (prjs f.name (.var 0) c.fields.length))⟩

theorem mem_etaEqns {q : Eqn} : q ∈ B.etaEqns ↔ ∃ f ∈ B.own, f.hasEta ∧ ∃ c ∈ f.ctors, q = etaEqn B f c := by
  rw [show B.etaEqns = B.own.flatMap fun f => if !f.hasEta then [] else f.ctors.map (etaEqn B f) from rfl]; grind
theorem mem_projEqns {q : Eqn} : q ∈ B.projEqns ↔ ∃ f ∈ B.own, f.hasProj ∧ ∃ c ∈ f.ctors, ∃ i, i < c.fields.length ∧ q = pjEqn B f c i := by
  rw [show B.projEqns = B.own.flatMap fun f => if !f.hasProj then [] else f.ctors.flatMap fun c => (List.range c.fields.length).map (pjEqn B f c) from rfl]; grind

section
variable {E : Sig} {f : Family} {c : Ctor} (hF : Full E B f c)
include hF

theorem eta_typed : EqnTele E (etaEqn B f c) := by
  have hE := hF.wf.closed
  have hΓ : CtxOK E B.univs (f.at B f.name :: B.params.reverse) := .cons ⟨_, hF.ty⟩ hF.pctx
  have hw := SubEq.wk hE (Δ := [f.at B f.name]) (Γ := B.params.reverse) hΓ
  have hv := (SubEq.id hE hΓ).left 0 _ rfl
  rw [subst_var, shift_wk] at hv
  have hr : (B.params ++ [f.at B f.name]).reverse = f.at B f.name :: B.params.reverse := by simp
  refine ⟨_, _, _, (f.at B f.name).subst (wk 1), rfl, rfl, hF.dom, ⟨B.level, by rw [hr]; exact hF.ty.subst hE hw⟩, ?_, ?_, .var 0 rfl⟩
  · rw [hr]; exact hv
  · rw [hr]
    have h1 := hF.con.subst hE hw
    have h2 := prjs_args hF.toStruct (Nat.le_refl _) hF.below hw hv
    rw [List.take_of_length_le (by rw [types_length]; exact Nat.le_refl _)] at h2
    have h3 := apps_ty hE hΓ h1 h2
    have e : ((f.at B f.name).subst (wk c.fields.length)).subst (pushes (wk 1) (prjs f.name (.var 0) c.fields.length)) = (f.at B f.name).subst (wk 1) := by
      have := wk_pushes (as := prjs f.name (.var 0) c.fields.length) (σ := wk 1)
      rw [prjs_length] at this
      rw [subst_cmp, this]
    rw [shift_wk]; exact e ▸ h3

theorem fld_ctx : CtxOK E B.univs ((B.types c).reverse ++ B.params.reverse) := hF.tele.ctx hF.pctx

theorem mkv_ty : J E B.univs ((B.types c).reverse ++ B.params.reverse) (mkv B f c) (mkv B f c) ((f.at B f.name).subst (wk c.fields.length)) := by
  have hE := hF.wf.closed
  have hΓ := fld_ctx hF
  have hw := SubEq.wk hE hΓ
  rw [List.length_reverse, types_length] at hw
  have h1 := apps_lst hE (SubEq.id hE hΓ) (f := (f.at B c.name).subst (wk c.fields.length)) (B := (f.at B f.name).subst (wk c.fields.length)) (by
    rw [types_length]; exact hF.con.subst hE hw)
  rw [types_length, subst_var] at h1
  rw [mkv, shift_wk]; exact h1

/-- The equation, opened at its own variables. -/
theorem eqn_open {i : Nat} {A : Term} (hi : i < c.fields.length) (hT : ∃ a, J E B.univs ((B.types c).reverse ++ B.params.reverse) (A.subst (wk (c.fields.length - i))) (A.subst (wk (c.fields.length - i))) (.sort a)) (hq : pjEqn B f c i ∈ E.eqns) (hA : (B.types c)[i]? = some A)
    (hl : J E B.univs ((B.types c).reverse ++ B.params.reverse) (.proj f.name i (mkv B f c)) (.proj f.name i (mkv B f c)) (A.subst (wk (c.fields.length - i))))
    (hr : J E B.univs ((B.types c).reverse ++ B.params.reverse) (.var (c.fields.length - 1 - i)) (.var (c.fields.length - 1 - i)) (A.subst (wk (c.fields.length - i)))) :
    J E B.univs ((B.types c).reverse ++ B.params.reverse) (.proj f.name i (mkv B f c)) (.var (c.fields.length - 1 - i)) (A.subst (wk (c.fields.length - i))) := by
  have hE := hF.wf.closed
  have hΓ := fld_ctx hF
  have hΘ : IsTel E B.univs [] (B.params ++ B.types c) := IsTel.append.2 ⟨hF.params, by simpa using hF.tele⟩
  have hc : (B.params ++ B.types c).reverse ++ [] = (B.types c).reverse ++ B.params.reverse := by simp
  have hT' : ∃ a, J E B.univs ((B.params ++ B.types c).reverse ++ []) (A.subst (wk (c.fields.length - i))) (A.subst (wk (c.fields.length - i))) (.sort a) := by rw [hc]; exact hT
  have h1 := lams_ty (Γ := []) hΘ hT' (by rw [hc]; exact hl)
  have h2 := lams_ty (Γ := []) hΘ hT' (by rw [hc]; exact hr)
  have h3 : J E B.univs [] (lams (B.params ++ B.types c) (.proj f.name i (mkv B f c))) (lams (B.params ++ B.types c) (.var (c.fields.length - 1 - i))) (pis (B.params ++ B.types c) (A.subst (wk (c.fields.length - i)))) := by
    have := J.eqn (Γ := []) (A := pis (B.params ++ B.types c) (A.subst (wk (c.fields.length - i)))) hq (ls := Level.params B.univs) (by simp [pjEqn, Level.params]) Level.params_scoped (let ⟨k, h1, h2⟩ := hF.qht i hi; ⟨k, h2, params_fit h1⟩)
      (by rw [instL_params]; exact h1) (by rw [instL_params]; exact h2)
    simp only [instL_params] at this; exact this
  have hid : SubEq E B.univs ((B.types c).reverse ++ B.params.reverse) ((B.params ++ B.types c).reverse ++ []) .var .var := by rw [hc]; exact SubEq.id hE hΓ
  have hnil : SubEq E B.univs ((B.types c).reverse ++ B.params.reverse) [] (fun i => .var (i + (B.params ++ B.types c).length)) (fun i => .var (i + (B.params ++ B.types c).length)) :=
    ⟨hΓ, nofun, nofun, nofun⟩
  have ha := hid.args
  have b1 := lams_beta hE hnil hΘ hT' (by rw [hc]; exact hl) ha
  have b2 := lams_beta hE hnil hΘ hT' (by rw [hc]; exact hr) ha
  rw [pushes_lst (τ := .var), subst_var, subst_var, Below.closed (h1.free hE).1] at b1
  rw [pushes_lst (τ := .var), subst_var, subst_var, Below.closed (h2.free hE).1] at b2
  have h4 := apps_ty hE hΓ (σ := fun i => .var (i + (B.params ++ B.types c).length)) (by rw [Below.closed (h1.free hE).2.2]; exact h3.of_nil hE) ha
  rw [pushes_lst (τ := .var), subst_var] at h4
  exact .trans (b1.symm' (.inl hT)) (.trans h4 b2)

/-- Projection equation `i`, from the equations before it. -/
theorem pjEqn_typed : ∀ i, i < c.fields.length → (∀ j, j < i → pjEqn B f c j ∈ E.eqns) → ∃ A, (B.types c)[i]? = some A ∧ (∃ a, J E B.univs ((B.types c).reverse ++ B.params.reverse) (A.subst (wk (c.fields.length - i))) (A.subst (wk (c.fields.length - i))) (.sort a)) ∧
    J E B.univs ((B.types c).reverse ++ B.params.reverse) (.proj f.name i (mkv B f c)) (.proj f.name i (mkv B f c)) (A.subst (wk (c.fields.length - i))) ∧
    J E B.univs ((B.types c).reverse ++ B.params.reverse) (.var (c.fields.length - 1 - i)) (.var (c.fields.length - 1 - i)) (A.subst (wk (c.fields.length - i))) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hq
    have hE := hF.wf.closed
    have hΓ := fld_ctx hF
    have hw := SubEq.wk hE hΓ
    rw [List.length_reverse, types_length] at hw
    have hm := mkv_ty hF
    obtain ⟨a, ha⟩ : ∃ a, c.fields[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨A, hA, _, hAt⟩ := hF.lev i a ha
    have hvar {j : Nat} {A : Term} (hj : (B.types c)[j]? = some A) :
        J E B.univs ((B.types c).reverse ++ B.params.reverse) (.var (c.fields.length - 1 - j)) (.var (c.fields.length - 1 - j)) (A.subst (wk (c.fields.length - j))) := by
      have := var_ty hE hΓ hj; rwa [types_length] at this
    -- the first `k` fields as variables
    have hls : ∀ k, k ≤ i → Args E B.univs ((B.types c).reverse ++ B.params.reverse) (wk c.fields.length) ((B.types c).take k) (lst (wk (c.fields.length - k)) k) (lst (wk (c.fields.length - k)) k) ∧
        Args E B.univs ((B.types c).reverse ++ B.params.reverse) (wk c.fields.length) ((B.types c).take k) (prjs f.name (mkv B f c) k) (lst (wk (c.fields.length - k)) k) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨trivial, trivial⟩
      | succ k ihk =>
        intro hk
        obtain ⟨i1, i2⟩ := ihk (by omega)
        obtain ⟨A', hA', h0, h1, h2⟩ := ih k hk (by omega) fun j hj => hq j (by omega)
        have h3 := eqn_open hF (by omega) h0 (hq k hk) hA' h1 h2
        have hb : Flds E B f c k := fun j hj => hF.below j (by omega)
        obtain ⟨hp, l, hl, hC⟩ := hF.below k (by omega) A' hA'
        have h4 := proj_ty hF.toStruct hp hl hC hw hm
        have e : lst (wk (c.fields.length - (k + 1))) (k + 1) = lst (wk (c.fields.length - k)) k ++ [.var (c.fields.length - 1 - k)] := by
          rw [lst_add (m := 1)]
          congr 1
          · refine lst_congr fun v _ => ?_
            simp only [wk]; congr 1; omega
          grind [lst, wk]
        have ev : pushes (wk c.fields.length) (lst (wk (c.fields.length - k)) k) = wk (c.fields.length - k) := by
          have := pushes_lst (k := k) (τ := wk (c.fields.length - k))
          rwa [show (fun v => wk (c.fields.length - k) (v + k)) = wk c.fields.length from funext fun v => by simp only [wk]; congr 1; omega] at this
        rw [List.take_add_one, hA', e, prjs_succ]
        obtain ⟨a', ha'⟩ : ∃ a', c.fields[k]? = some a' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨A'', hA'', _, hl'⟩ := hF.lev k a' ha'
        cases hA'.symm.trans hA''
        have hse := (hw.pushes₂ (i2.left hE hΓ) i1 i2)
        have h5 := hl'.subst_eq hE hse
        rw [ev] at h5
        refine ⟨i1.append (Args.one (A := A') (by rw [ev]; exact h2)), i2.append (Args.one (A := A') ?_)⟩
        exact .conv h3 (.symmS h5)
    obtain ⟨i1, i2⟩ := hls i (Nat.le_refl _)
    have ev : pushes (wk c.fields.length) (lst (wk (c.fields.length - i)) i) = wk (c.fields.length - i) := by
      have := pushes_lst (k := i) (τ := wk (c.fields.length - i))
      rwa [show (fun v => wk (c.fields.length - i) (v + i)) = wk c.fields.length from funext fun v => by simp only [wk]; congr 1; omega] at this
    have h5 := hAt.subst_eq hE (hw.pushes₂ (i2.left hE hΓ) i1 i2)
    rw [ev] at h5
    obtain ⟨hp, l, hl, hC⟩ := hF.below i hi A hA
    exact ⟨A, hA, ⟨_, (h5.regular hE hΓ).2.2⟩, .conv (proj_ty hF.toStruct hp hl hC hw hm) h5, hvar hA⟩

theorem pjEqn_tele {i : Nat} (hi : i < c.fields.length) (hq : ∀ j, j < i → pjEqn B f c j ∈ E.eqns) : EqnTele E (pjEqn B f c i) := by
  obtain ⟨A, _, h0, h1, h2⟩ := pjEqn_typed hF i hi hq
  have hc : (B.params ++ B.types c).reverse = (B.types c).reverse ++ B.params.reverse := by simp
  have ht : IsTel E B.univs [] (B.params ++ B.types c) := IsTel.append.2 ⟨hF.params, by simpa using hF.tele⟩
  exact ⟨_, _, _, _, rfl, rfl, ht, by rw [hc]; exact h0, by rw [hc]; exact h1, by rw [hc]; exact h2, .proj _ _ _ rfl⟩
end
end TE
