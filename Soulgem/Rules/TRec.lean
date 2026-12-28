module

public import Soulgem.Rules.TBlock

/-! Motives, minor premises and recursor types, as terms over a typed substitution for the parameters. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits)

/-! ### Substitutions -/

theorem wk_zero : wk 0 = .var := rfl
theorem cmp_var {σ : Nat → Term} : cmp σ .var = σ := funext fun _ => subst_var
theorem wk_wk {a b : Nat} : cmp (wk a) (wk b) = wk (a + b) := funext fun i => congrArg Term.var (Nat.add_assoc i a b)

theorem upn_wk_ge {k i : Nat} {σ : Nat → Term} : upn k σ (i + k) = (σ i).subst (wk k) := by rw [upn_ge, shift_wk]

theorem wk_upn {k : Nat} {σ : Nat → Term} : cmp (wk k) (upn k σ) = cmp σ (wk k) := funext fun _ => upn_wk_ge

theorem cmp_assoc {ρ σ τ : Nat → Term} : cmp (cmp ρ σ) τ = cmp ρ (cmp σ τ) := funext fun _ => subst_cmp

theorem cmp_upn {k : Nat} {σ τ : Nat → Term} : cmp (upn k σ) (upn k τ) = upn k (cmp σ τ) := by
  refine (upn_ext (fun i hi => ?_) fun i => ?_).symm
  · simp only [cmp, upn_lt hi, Term.subst]
  · simp only [cmp, upn_wk_ge, shift_wk]; rw [subst_cmp, wk_upn, ← subst_cmp]

theorem wk_pushes {as : List Term} {σ : Nat → Term} : cmp (wk as.length) (pushes σ as) = σ := funext fun _ => pushes_add

theorem cmp_push {σ τ : Nat → Term} {a : Term} : cmp (up σ) (push a τ) = push a (cmp σ τ) := funext fun i => by
  cases i with
  | zero => rfl
  | succ i => simp only [cmp, up, shift0_subst]; rfl

theorem push_cmp {σ τ : Nat → Term} {a : Term} : cmp (push a σ) τ = push (a.subst τ) (cmp σ τ) := funext fun i => by cases i <;> rfl

theorem pushes_base {as : List Term} : ∀ {σ τ : Nat → Term} {i : Nat}, i < as.length → pushes σ as i = pushes τ as i := by
  induction as with
  | nil => intro σ τ i h; cases h
  | cons a as ih =>
    intro σ τ i h
    by_cases h1 : i < as.length
    · exact ih h1
    · obtain rfl : i = 0 + as.length := by simp at h; omega
      show pushes (push a σ) as _ = pushes (push a τ) as _
      rw [pushes_add, pushes_add]; rfl

theorem upn_pushes {as : List Term} {ρ σ : Nat → Term} : cmp (upn as.length ρ) (pushes σ as) = pushes (cmp ρ σ) as := by
  funext i
  by_cases hi : i < as.length
  · simp only [cmp, upn_lt hi, Term.subst]; exact pushes_base hi
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + as.length := ⟨i - as.length, by omega⟩
    rw [cmp, upn_wk_ge, subst_cmp, wk_pushes, pushes_add]; rfl

/-- Independent types as a telescope. -/
def nd (k : Nat) (As : List Term) : Tele := As.mapIdx fun j A => A.subst (wk (j + k))

theorem nd_cons {k : Nat} {A : Term} {As : List Term} : nd k (A :: As) = A.subst (wk k) :: nd (k + 1) As := by
  simp only [nd, List.mapIdx_cons, Nat.zero_add]
  congr 1; congr 1; funext j A; congr 2; omega

theorem nd_subst {As : List Term} : ∀ {k : Nat} {σ : Nat → Term}, telS (upn k σ) (nd k As) = nd k (As.map (·.subst σ)) := by
  induction As with
  | nil => intros; rfl
  | cons A As ih =>
    intro k σ
    rw [nd_cons, List.map_cons, nd_cons, telS, subst_cmp, wk_upn, ← subst_cmp]
    exact congrArg _ (ih (k := k + 1))

section
variable {E : Sig} {n : Nat}

theorem nd_ty (hE : ClosedEnv E) {As : List Term} : ∀ {Ξ Γ : Ctx}, CtxOK E n (Ξ ++ Γ) → (∀ A ∈ As, ∃ l, J E n Γ A A (.sort l)) → IsTel E n (Ξ ++ Γ) (nd Ξ.length As) := by
  induction As with
  | nil => intros; trivial
  | cons A As ih =>
    intro Ξ Γ h h'
    rw [nd_cons]
    obtain ⟨l, h1⟩ := h' A (.head _)
    have h2 := h1.subst hE (SubEq.wk hE h)
    exact ⟨⟨l, h2⟩, ih (Ξ := _ :: Ξ) (.cons ⟨l, h2⟩ h) fun B hB => h' B (.tail _ hB)⟩

theorem nd_args {Γ : Ctx} {As as : List Term} : ∀ {k : Nat} {τ : Nat → Term}, as.length = As.length →
    (∀ (i : Nat) (a A : Term), as[i]? = some a → As[i]? = some A → J E n Γ a a (A.subst (cmp (wk k) τ))) → Args E n Γ τ (nd k As) as as := by
  induction As generalizing as with
  | nil => intro k τ h _; cases as <;> first | trivial | cases h
  | cons A As ih =>
    intro k τ h h'
    cases as with
    | nil => cases h
    | cons a as =>
      rw [nd_cons]
      refine ⟨by rw [subst_cmp]; exact h' 0 a A rfl rfl, ih (Nat.succ.inj h) fun i b B hb hB => ?_⟩
      exact h' (i + 1) b B hb hB

theorem _root_.Inj.Args.telS {Γ : Ctx} {Δ : Tele} {as as' : List Term} : ∀ {ρ σ : Nat → Term}, Args E n Γ (cmp ρ σ) Δ as as' → Args E n Γ σ (TE.telS ρ Δ) as as' := by
  induction Δ generalizing as as' with
  | nil => intro ρ σ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro ρ σ h
    cases as <;> cases as' <;> first | exact h.elim | skip
    refine ⟨by rw [subst_cmp]; exact h.1, ih ?_⟩
    rw [cmp_push]; exact h.2

theorem _root_.Inj.Args.subst (hE : ClosedEnv E) {Γ Γ' : Ctx} {τ : Nat → Term} (hτ : SubEq E n Γ' Γ τ τ) {Δ : Tele} {as as' : List Term} : ∀ {σ : Nat → Term},
    Args E n Γ σ Δ as as' → Args E n Γ' (cmp σ τ) Δ (as.map (·.subst τ)) (as'.map (·.subst τ)) := by
  induction Δ generalizing as as' with
  | nil => intro σ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as <;> cases as' <;> first | exact h.elim | skip
    refine ⟨by rw [← subst_cmp]; exact h.1.subst hE hτ, ?_⟩
    rw [← push_cmp]; exact ih h.2

/-- The variable of an entry of a telescope. -/
theorem var_ty (hE : ClosedEnv E) {Γ : Ctx} {Δ : Tele} (h : CtxOK E n (Δ.reverse ++ Γ)) {j : Nat} {A : Term} (hA : Δ[j]? = some A) :
    J E n (Δ.reverse ++ Γ) (.var (Δ.length - 1 - j)) (.var (Δ.length - 1 - j)) (A.subst (wk (Δ.length - j))) := by
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  have h1 := (SubEq.id hE h).left (Δ.length - 1 - j) A (by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), show Δ.length - 1 - (Δ.length - 1 - j) = j by omega, hA])
  rwa [subst_var, shift_wk, show Δ.length - 1 - j + 1 = Δ.length - j by omega] at h1

/-! ### Levels -/

theorem _root_.Inj.Args.lift (hE : SigOK E) {m k : Nat} (hm : n ≤ m) (hk : k ≤ E.M) {Γ : Ctx} (hΓ : CtxOK (E.at k) n Γ) {Δ : Tele} {as as' : List Term} : ∀ {σ : Nat → Term}, Args (E.at k) n Γ σ Δ as as' → Args E m Γ σ Δ as as' := by
  induction Δ generalizing as as' with
  | nil => intro σ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as <;> cases as' <;> first | exact h.elim | exact ⟨h.1.lift hE.closed hE.lev hm hk hΓ, ih h.2⟩
end

/-! ### The parts of a recursor -/

section
variable (B : Block)

/-- The type of the major premise over the parameters and the indices. -/
def maj (f : Family) : Term := apps ((f.at B f.name).subst (wk f.indices.length)) (lst .var f.indices.length)

def mot (f : Family) : Term := pis (f.indices ++ [maj B f]) (.sort B.motiveLevel)

/-- From the first `p` fields to all `K` fields. -/
def fld (K p : Nat) (ρ : Nat → Term) : Nat → Term := fun i => upn K ρ (i + (K - p))

/-- A field of type `∀ γ, F is` applied to the variables `γ`. -/
def fapp (K p g : Nat) : Term := apps (.var (g + (K - 1 - p))) (lst .var g)

def hyp (ρ : Nat → Term) (C : Nat → Term) (K : Nat) : Nat × Tele × Nat × List Term → Term
  | (p, γ, j', is) => pis (telS (fld K p ρ) γ) (apps ((C j').subst (wk (K + γ.length))) (is.map (·.subst (upn γ.length (fld K p ρ))) ++ [fapp K p γ.length]))

/-- The type of the result for the constructor `c` over its fields. -/
def res (ρ : Nat → Term) (C : Nat → Term) (j : Nat) (f : Family) (c : Ctor) : Term :=
  let K := c.fields.length
  apps ((C j).subst (wk K)) (c.indices.map (·.subst (upn K ρ)) ++ [apps (((f.at B c.name).subst ρ).subst (wk K)) (lst .var K)])

def minT (ρ : Nat → Term) (C : Nat → Term) (j : Nat) (f : Family) (c : Ctor) : Term :=
  pis (telS ρ (B.types c)) <| pis (nd 0 (c.recs.map (hyp ρ C c.fields.length))) ((res B ρ C j f c).subst (wk c.recs.length))

/-- The type of a recursor after parameters, motives and minor premises. -/
def recT (ρ : Nat → Term) (C : Nat → Term) (j : Nat) (f : Family) : Term :=
  pis (telS ρ f.indices ++ [(maj B f).subst (upn f.indices.length ρ)]) (apps ((C j).subst (wk (f.indices.length + 1))) (lst .var (f.indices.length + 1)))
end

variable {B : Block}

theorem lst_wk {k m : Nat} : (lst .var k).map (·.subst (wk m)) = vars k m := lst_subst

theorem lst_upn {k : Nat} {σ : Nat → Term} : (lst .var k).map (·.subst (upn k σ)) = lst .var k := by
  rw [lst_subst]; exact lst_congr fun i hi => upn_lt hi

theorem maj_pushes {f : Family} {as : List Term} (h : as.length = f.indices.length) {σ : Nat → Term} : (maj B f).subst (pushes σ as) = apps ((f.at B f.name).subst σ) as := by
  rw [maj, subst_apps, subst_cmp, ← h, wk_pushes, lst_subst]
  congr 1; exact lst_pushes

theorem fld_cmp {K p : Nat} {ρ τ : Nat → Term} : cmp (fld K p ρ) (upn K τ) = fld K p (cmp ρ τ) := by
  funext i; exact congrFun (cmp_upn (k := K) (σ := ρ) (τ := τ)) (i + (K - p))

theorem fapp_subst {K p g : Nat} {τ : Nat → Term} (hp : p < K) : (fapp K p g).subst (upn g (upn K τ)) = fapp K p g := by
  rw [fapp, subst_apps, lst_upn]
  congr 1
  show upn g (upn K τ) _ = _
  rw [Nat.add_comm, upn_ge, upn_lt (by omega)]; simp [Term.shift]

theorem hyp_subst {ρ τ : Nat → Term} {C : Nat → Term} {K : Nat} : ∀ {r : Nat × Tele × Nat × List Term}, r.1 < K →
    (hyp ρ C K r).subst (upn K τ) = hyp (cmp ρ τ) (fun j => (C j).subst τ) K r
  | (p, γ, j', is), hp => by
    have e : cmp (wk (K + γ.length)) (upn γ.length (upn K τ)) = cmp τ (wk (K + γ.length)) := by
      rw [← wk_wk, cmp_assoc, wk_upn, ← cmp_assoc, wk_upn, cmp_assoc]
    simp only [hyp]
    rw [pis_subst, telS_telS, fld_cmp, telS_length, subst_apps, List.map_append, List.map_cons, List.map_nil, fapp_subst hp, List.map_map]
    simp only [subst_cmp, e]
    congr 3
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, subst_cmp, cmp_upn, fld_cmp]

theorem res_subst {ρ τ : Nat → Term} {C : Nat → Term} {j : Nat} {f : Family} {c : Ctor} :
    (res B ρ C j f c).subst (upn c.fields.length τ) = res B (cmp ρ τ) (fun j => (C j).subst τ) j f c := by
  simp only [res]
  rw [subst_apps, List.map_append, List.map_cons, List.map_nil, subst_apps, lst_upn, List.map_map]
  simp only [subst_cmp, cmp_assoc, wk_upn]
  congr 2
  exact List.map_congr_left fun a _ => by simp only [Function.comp, subst_cmp, cmp_upn]

theorem recs_lt {c : Ctor} {r : Nat × Tele × Nat × List Term} (h : r ∈ c.recs) : ∃ a, c.fields[r.1]? = some a ∧ a.recur = some r.2 := by
  obtain ⟨⟨a, p⟩, h1, h2⟩ := List.mem_filterMap.1 h
  have h3 := List.mem_zipIdx_iff_getElem?.1 h1
  cases ha : a.recur with
  | none => simp [ha] at h2
  | some s => simp only [ha, Option.map_some, Option.some.injEq] at h2; subst h2; exact ⟨a, h3, ha⟩

theorem recs_lt' {c : Ctor} {r : Nat × Tele × Nat × List Term} (h : r ∈ c.recs) : r.1 < c.fields.length :=
  let ⟨_, h, _⟩ := recs_lt h; (List.getElem?_eq_some_iff.1 h).1

theorem minT_subst {ρ τ : Nat → Term} {C : Nat → Term} {j : Nat} {f : Family} {c : Ctor} :
    (minT B ρ C j f c).subst τ = minT B (cmp ρ τ) (fun j => (C j).subst τ) j f c := by
  simp only [minT]
  rw [pis_subst, telS_telS, telS_length, types_length, pis_subst]
  have h1 : (nd 0 (c.recs.map (hyp ρ C c.fields.length))).length = c.recs.length := by simp [nd]
  rw [h1, show telS (upn c.fields.length τ) (nd 0 (c.recs.map (hyp ρ C c.fields.length))) = _ from nd_subst (k := 0), List.map_map, subst_cmp, wk_upn, ← subst_cmp, res_subst]
  congr 3
  exact List.map_congr_left fun r hr => hyp_subst (recs_lt' hr)

theorem recT_subst {ρ τ : Nat → Term} {C : Nat → Term} {j : Nat} {f : Family} : (recT B ρ C j f).subst τ = recT B (cmp ρ τ) (fun j => (C j).subst τ) j f := by
  simp only [recT]
  have h : (telS ρ f.indices ++ [(maj B f).subst (upn f.indices.length ρ)]).length = f.indices.length + 1 := by simp [telS_length]
  rw [pis_subst, h, telS_append, telS_telS, telS_length, subst_apps, lst_upn, subst_cmp, wk_upn, ← subst_cmp]
  simp only [telS, subst_cmp, cmp_upn]

/-! ### Typing over a context for parameters and motives -/

/-- A block over a larger signature at `n` level parameters. -/
structure Data (E : Sig) (B : Block) (n : Nat) : Prop where
  ok : SigOK E
  lev : B.motiveLevel.Scoped n
  wl : Within B.motiveLevel E.M
  params : IsTel E n [] B.params
  fam : ∀ f ∈ B.fams, J E n B.params.reverse (f.at B f.name) (f.at B f.name) (B.famType f)
  indices : ∀ f ∈ B.fams, IsTel E n B.params.reverse f.indices
  ctor : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorF E B n f c ∧ J E n B.params.reverse (f.at B c.name) (f.at B c.name) (B.ctorType f c)

/-- Terms for the parameters and the motives. -/
structure Alg (E : Sig) (B : Block) (n : Nat) (Ξ : Ctx) (ρ : Nat → Term) (C : Nat → Term) : Prop where
  par : SubEq E n Ξ B.params.reverse ρ ρ
  mot : ∀ (j : Nat) f, B.fams[j]? = some f → J E n Ξ (C j) (C j) ((mot B f).subst ρ)

section
variable {E : Sig} {n : Nat} (hD : Data E B n)
include hD

theorem Data.pctx : CtxOK E n B.params.reverse := by have := hD.params.ctx (Γ := []) trivial; simpa using this

theorem maj_ty {f : Family} (hf : f ∈ B.fams) : J E n (f.indices.reverse ++ B.params.reverse) (maj B f) (maj B f) (.sort B.level) := by
  have hE := hD.ok.closed
  have hΓ := (hD.indices f hf).ctx hD.pctx
  have h1 := (hD.fam f hf).subst hE (SubEq.wk hE hΓ)
  rw [List.length_reverse] at h1
  have h2 := apps_lst hE (SubEq.id hE hΓ) (B := .sort B.level) h1
  exact h2

theorem mot_ty {f : Family} (hf : f ∈ B.fams) : ∃ l, J E n B.params.reverse (mot B f) (mot B f) (.sort l) :=
  IsTel.pis (l := .succ B.motiveLevel) (IsTel.append.2 ⟨hD.indices f hf, ⟨_, maj_ty hD hf⟩, trivial⟩) (.sort hD.lev hD.lev .rfl hD.wl)

theorem Alg.subst {Ξ Ξ' : Ctx} {ρ τ : Nat → Term} {C : Nat → Term} (h : Alg E B n Ξ ρ C) (hτ : SubEq E n Ξ' Ξ τ τ) : Alg E B n Ξ' (cmp ρ τ) (fun j => (C j).subst τ) :=
  ⟨h.par.cmp hD.ok.closed hτ, fun j f hf => by rw [← subst_cmp]; exact (h.mot j f hf).subst hD.ok.closed hτ⟩

variable {Ξ : Ctx} {ρ C : Nat → Term} (hA : Alg E B n Ξ ρ C)
include hA

/-- A motive applied to indices and an element. -/
theorem mot_app {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {as : List Term} {x : Term} (h : Args E n Ξ ρ f.indices as as)
    (hx : J E n Ξ x x (apps ((f.at B f.name).subst ρ) as)) : J E n Ξ (apps (C j) (as ++ [x])) (apps (C j) (as ++ [x])) (.sort B.motiveLevel) := by
  have h1 := hA.mot j f hf
  have := apps_ty hD.ok.closed hA.par.1 h1 (h.append (.one (by rw [maj_pushes h.length.1]; exact hx)))
  exact this

/-- A recursor applied to indices and an element. -/
theorem rec_app {j : Nat} {f : Family} {r : Term} (hr : J E n Ξ r r (recT B ρ C j f)) {as : List Term} {x : Term} (h : Args E n Ξ ρ f.indices as as)
    (hx : J E n Ξ x x (apps ((f.at B f.name).subst ρ) as)) : J E n Ξ (apps r (as ++ [x])) (apps r (as ++ [x])) (apps (C j) (as ++ [x])) := by
  have hl := h.length.1
  have h0 : Args E n Ξ .var (telS ρ f.indices) as as := Args.telS (by rwa [cmp_var])
  have h1 := apps_ty hD.ok.closed hA.par.1 (σ := .var) (by rw [subst_var]; exact hr) (h0.append (.one (a := x) (by
    rw [subst_cmp]
    have : cmp (upn f.indices.length ρ) (pushes .var as) = pushes ρ as := by rw [← hl, upn_pushes, cmp_var]
    rw [this, maj_pushes hl]; exact hx)))
  have hl2 : (as ++ [x]).length = f.indices.length + 1 := by simp [hl]
  rw [subst_apps, subst_cmp, ← hl2, wk_pushes, subst_var, lst_subst] at h1
  have h2 : lst (cmp .var (pushes .var (as ++ [x]))) (as ++ [x]).length = as ++ [x] := lst_pushes
  rwa [h2] at h1

theorem recT_ty {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : ∃ l, J E n Ξ (recT B ρ C j f) (recT B ρ C j f) (.sort l) := by
  have hE := hD.ok.closed
  have hf' := List.mem_of_getElem? hf
  have h1 := hA.par.upn hE (Δ := f.indices ++ [maj B f]) (IsTel.append.2 ⟨hD.indices f hf', ⟨_, maj_ty hD hf'⟩, trivial⟩)
  rw [telS_append] at h1
  refine IsTel.pis (l := B.motiveLevel) h1.1 ?_
  have h2 := SubEq.wk hE h1.2.1
  have hl : (telS ρ f.indices ++ telS (upn f.indices.length ρ) [maj B f]).reverse.length = f.indices.length + 1 := by simp [telS_length, telS]
  rw [hl] at h2
  have h3 := (hA.mot j f hf).subst hE h2
  rw [subst_cmp] at h3
  have h4 := apps_lst hE h1.2 (f := (C j).subst (wk (f.indices.length + 1))) (B := .sort B.motiveLevel) (by
    rw [show (f.indices ++ [maj B f]).length = f.indices.length + 1 by simp]
    rw [show (fun i => upn (f.indices.length + 1) ρ (i + (f.indices.length + 1))) = cmp ρ (wk (f.indices.length + 1)) from funext fun i => upn_wk_ge]
    exact h3)
  rw [show (f.indices ++ [maj B f]).length = f.indices.length + 1 by simp, show lst (upn (f.indices.length + 1) ρ) (f.indices.length + 1) = lst .var (f.indices.length + 1) from
    lst_congr fun i hi => upn_lt hi] at h4
  exact h4

/-! ### Constructors -/

variable {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : Ctor} (hc : c ∈ f.ctors)
include hf hc

theorem flds_ctx : SubEq E n ((telS ρ (B.types c)).reverse ++ Ξ) ((B.types c).reverse ++ B.params.reverse) (upn c.fields.length ρ) (upn c.fields.length ρ) := by
  have := (hA.par.upn hD.ok.closed (hD.ctor j f hf c hc).1.tele).2; rwa [types_length] at this

theorem flds_wk : SubEq E n ((telS ρ (B.types c)).reverse ++ Ξ) Ξ (wk c.fields.length) (wk c.fields.length) := by
  have := SubEq.wk hD.ok.closed (flds_ctx hD hA hf hc).1; rwa [List.length_reverse, telS_length, types_length] at this

/-- The constructor applied to its fields. -/
theorem con_ty : J E n ((telS ρ (B.types c)).reverse ++ Ξ) (apps (((f.at B c.name).subst ρ).subst (wk c.fields.length)) (lst .var c.fields.length))
    (apps (((f.at B c.name).subst ρ).subst (wk c.fields.length)) (lst .var c.fields.length))
    (apps ((f.at B f.name).subst (cmp ρ (wk c.fields.length))) (c.indices.map (·.subst (upn c.fields.length ρ)))) := by
  have hE := hD.ok.closed
  have h1 := (((hD.ctor j f hf c hc).2).subst hE hA.par).subst hE (flds_wk hD hA hf hc)
  have h2 := apps_lst hE (flds_ctx hD hA hf hc) (f := ((f.at B c.name).subst ρ).subst (wk c.fields.length)) (B := apps ((f.at B f.name).shift c.fields.length 0) c.indices) (by
    rw [types_length, show (fun i => upn c.fields.length ρ (i + c.fields.length)) = cmp ρ (wk c.fields.length) from funext fun i => upn_wk_ge, ← subst_cmp]
    exact h1)
  rw [types_length, lst_congr (σ := .var) fun i hi => upn_lt hi, subst_apps, shift_wk, subst_cmp (σ := wk _), wk_upn] at h2
  exact h2

theorem idx_args : Args E n ((telS ρ (B.types c)).reverse ++ Ξ) (cmp ρ (wk c.fields.length)) f.indices (c.indices.map (·.subst (upn c.fields.length ρ)))
    (c.indices.map (·.subst (upn c.fields.length ρ))) := by
  have := ((hD.ctor j f hf c hc).1.args).subst hD.ok.closed (flds_ctx hD hA hf hc); rwa [wk_upn] at this

theorem res_ty : J E n ((telS ρ (B.types c)).reverse ++ Ξ) (res B ρ C j f c) (res B ρ C j f c) (.sort B.motiveLevel) :=
  mot_app hD (hA.subst hD (flds_wk hD hA hf hc)) hf (idx_args hD hA hf hc) (con_ty hD hA hf hc)

/-- A recursive field over all fields: its telescope, its indices, and the field at the variables of the telescope. -/
theorem rec_field {p : Nat} {γ : Tele} {j' : Nat} {is : List Term} (hr : (p, γ, j', is) ∈ c.recs) : ∃ f', B.fams[j']? = some f' ∧
    let K := c.fields.length
    let Ω := (telS (fld K p ρ) γ).reverse ++ ((telS ρ (B.types c)).reverse ++ Ξ)
    IsTel E n ((telS ρ (B.types c)).reverse ++ Ξ) (telS (fld K p ρ) γ) ∧ SubEq E n Ω Ξ (wk (K + γ.length)) (wk (K + γ.length)) ∧
    Args E n Ω (cmp ρ (wk (K + γ.length))) f'.indices (is.map (·.subst (upn γ.length (fld K p ρ)))) (is.map (·.subst (upn γ.length (fld K p ρ)))) ∧
    J E n Ω (fapp K p γ.length) (fapp K p γ.length) (apps ((f'.at B f'.name).subst (cmp ρ (wk (K + γ.length)))) (is.map (·.subst (upn γ.length (fld K p ρ))))) := by
  have hE := hD.ok.closed
  obtain ⟨a, ha, hr⟩ := recs_lt hr
  have hC := (hD.ctor j f hf c hc).1
  obtain ⟨f', hf', hR⟩ := hC.recur p a γ j' is ha hr
  have hp := hR.lt
  refine ⟨f', hf', ?_⟩
  have hs := flds_ctx hD hA hf hc
  have hΘ : SubEq E n ((telS ρ (B.types c)).reverse ++ Ξ) (((B.types c).take p).reverse ++ B.params.reverse) (fld c.fields.length p ρ) (fld c.fields.length p ρ) := by
    have h1 : (B.types c).reverse ++ B.params.reverse = ((B.types c).drop p).reverse ++ (((B.types c).take p).reverse ++ B.params.reverse) := by
      rw [← List.append_assoc, ← List.reverse_append (as := (B.types c).take p), List.take_append_drop]
    rw [h1] at hs
    have := hs.drop
    rwa [List.length_reverse, List.length_drop, types_length] at this
  have hγ := hΘ.upn hE hR.tele
  have hw : SubEq E n ((telS (fld c.fields.length p ρ) γ).reverse ++ ((telS ρ (B.types c)).reverse ++ Ξ)) Ξ (wk (c.fields.length + γ.length)) (wk (c.fields.length + γ.length)) := by
    have := SubEq.wk hE (Δ := (telS (fld c.fields.length p ρ) γ).reverse ++ (telS ρ (B.types c)).reverse) (Γ := Ξ) (by rw [List.append_assoc]; exact hγ.2.1)
    rwa [List.append_assoc, List.length_append, List.length_reverse, List.length_reverse, telS_length, telS_length, types_length, Nat.add_comm] at this
  have e : cmp (wk (p + γ.length)) (upn γ.length (fld c.fields.length p ρ)) = cmp ρ (wk (c.fields.length + γ.length)) := by
    rw [← wk_wk, cmp_assoc, wk_upn, ← cmp_assoc, ← wk_wk, ← cmp_assoc]
    congr 1
    funext i
    show upn _ ρ (i + p + (c.fields.length - p)) = _
    rw [show i + p + (c.fields.length - p) = i + c.fields.length by omega, upn_wk_ge]; rfl
  refine ⟨hγ.1, hw, ?_, ?_⟩
  · have := hR.args.subst hE hγ.2; rwa [e] at this
  · obtain ⟨A, hAp⟩ : ∃ A, (B.types c)[p]? = some A := ⟨_, List.getElem?_eq_getElem (by rw [types_length]; exact hp)⟩
    obtain ⟨l, h1⟩ := hR.conv A hAp
    have h2 := h1.subst hE hΘ
    have h3 : J E n ((telS ρ (B.types c)).reverse ++ Ξ) (.var (c.fields.length - 1 - p)) (.var (c.fields.length - 1 - p)) (A.subst (fld c.fields.length p ρ)) := by
      have := hs.left (c.fields.length - 1 - p) A (by
        rw [List.getElem?_append_left (by simp [types_length]; omega), List.getElem?_reverse (by rw [types_length]; omega), types_length,
          show c.fields.length - 1 - (c.fields.length - 1 - p) = p by omega, hAp])
      rw [upn_lt (by omega), shift0_subst, show c.fields.length - 1 - p + 1 = c.fields.length - p by omega] at this
      exact this
    have h4 := (h3.conv h2).subst hE (σ := wk γ.length) (Γ := (telS (fld c.fields.length p ρ) γ).reverse ++ ((telS ρ (B.types c)).reverse ++ Ξ)) (by
      have := SubEq.wk hE hγ.2.1; rwa [List.length_reverse, telS_length] at this)
    rw [subst_cmp] at h4
    have h5 := apps_lst hE hγ.2 (f := .var (c.fields.length - 1 - p + γ.length)) (B := apps ((f'.at B f'.name).shift (p + γ.length) 0) is) (by
      rw [show (fun i => upn γ.length (fld c.fields.length p ρ) (i + γ.length)) = cmp (fld c.fields.length p ρ) (wk γ.length) from funext fun i => upn_wk_ge]
      exact h4)
    rw [lst_congr (σ := .var) fun i hi => upn_lt hi, subst_apps, shift_wk, subst_cmp, e] at h5
    rw [fapp, Nat.add_comm]; exact h5

theorem hyp_ty {r : Nat × Tele × Nat × List Term} (hr : r ∈ c.recs) : ∃ l, J E n ((telS ρ (B.types c)).reverse ++ Ξ) (hyp ρ C c.fields.length r) (hyp ρ C c.fields.length r) (.sort l) := by
  obtain ⟨p, γ, j', is⟩ := r
  obtain ⟨f', hf', h1, h2, h3, h4⟩ := rec_field hD hA hf hc hr
  exact IsTel.pis h1 (mot_app hD (hA.subst hD h2) hf' h3 h4)

theorem minT_ty : ∃ l, J E n Ξ (minT B ρ C j f c) (minT B ρ C j f c) (.sort l) := by
  have hE := hD.ok.closed
  have hs := hA.par.upn hE (hD.ctor j f hf c hc).1.tele
  have h1 : IsTel E n ((telS ρ (B.types c)).reverse ++ Ξ) (nd 0 (c.recs.map (hyp ρ C c.fields.length))) :=
    nd_ty hE (Ξ := []) hs.2.1 fun A hA' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA'; exact hyp_ty hD hA hf hc hr
  have h2 := SubEq.wk hE (h1.ctx hs.2.1)
  rw [List.length_reverse, show (nd 0 (c.recs.map (hyp ρ C c.fields.length))).length = c.recs.length by simp [nd]] at h2
  obtain ⟨l, h3⟩ := IsTel.pis h1 ((res_ty hD hA hf hc).subst hE h2)
  exact IsTel.pis hs.1 h3

/-- The recursor under the telescope of a recursive field. -/
def ihv (ρ : Nat → Term) (r : Nat → Term) (K : Nat) : Nat × Tele × Nat × List Term → Term
  | (p, γ, j', is) => lams (telS (fld K p ρ) γ) (apps ((r j').subst (wk (K + γ.length))) (is.map (·.subst (upn γ.length (fld K p ρ))) ++ [fapp K p γ.length]))

theorem ihv_ty {r : Nat → Term} (hr : ∀ (j : Nat) f, B.fams[j]? = some f → J E n Ξ (r j) (r j) (recT B ρ C j f)) {s : Nat × Tele × Nat × List Term} (hs : s ∈ c.recs) :
    J E n ((telS ρ (B.types c)).reverse ++ Ξ) (ihv ρ r c.fields.length s) (ihv ρ r c.fields.length s) (hyp ρ C c.fields.length s) := by
  obtain ⟨p, γ, j', is⟩ := s
  obtain ⟨f', hf', h1, h2, h3, h4⟩ := rec_field hD hA hf hc hs
  have h5 := (hr j' f' hf').subst hD.ok.closed h2
  rw [recT_subst] at h5
  exact lams_ty h1 ⟨_, mot_app hD (hA.subst hD h2) hf' h3 h4⟩ (rec_app hD (hA.subst hD h2) h5 h3 h4)

/-- Both sides of the computation rule have the type `res`. -/
theorem iota_ty {r : Nat → Term} (hr : ∀ (j : Nat) f, B.fams[j]? = some f → J E n Ξ (r j) (r j) (recT B ρ C j f)) {m : Term} (hm : J E n Ξ m m (minT B ρ C j f c)) :
    let K := c.fields.length
    let l := apps ((r j).subst (wk K)) (c.indices.map (·.subst (upn K ρ)) ++ [apps (((f.at B c.name).subst ρ).subst (wk K)) (lst .var K)])
    let s := apps (m.subst (wk K)) (lst .var K ++ c.recs.map (ihv ρ r K))
    J E n ((telS ρ (B.types c)).reverse ++ Ξ) l l (res B ρ C j f c) ∧ J E n ((telS ρ (B.types c)).reverse ++ Ξ) s s (res B ρ C j f c) := by
  have hE := hD.ok.closed
  have hw := flds_wk hD hA hf hc
  constructor
  · have h5 := (hr j f hf).subst hE hw
    rw [recT_subst] at h5
    exact rec_app hD (hA.subst hD hw) h5 (idx_args hD hA hf hc) (con_ty hD hA hf hc)
  · have h1 := hm.subst hE hw
    have h2 := apps_lst hE (Θ := Ξ) (Δ := telS ρ (B.types c)) (SubEq.id hE hw.1) (by rw [telS_length, types_length]; exact h1)
    rw [telS_length, types_length] at h2
    have hl : (c.recs.map (ihv ρ r c.fields.length)).length = c.recs.length := by simp
    have h3 := apps_ty hE hw.1 h2 (nd_args (as := c.recs.map (ihv ρ r c.fields.length)) (As := c.recs.map (hyp ρ C c.fields.length)) (k := 0) (τ := .var) (by simp) fun i a A ha hA' => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hA'
      obtain ⟨s, hs, rfl⟩ := ha
      obtain ⟨s', hs', rfl⟩ := hA'
      obtain rfl := Option.some.inj (hs.symm.trans hs')
      show J _ _ _ _ _ (Term.subst .var _)
      rw [subst_var]; exact ihv_ty hD hA hf hc hr (List.mem_of_getElem? hs))
    rw [subst_cmp, ← hl, wk_pushes, subst_var, ← apps_append] at h3
    exact h3
end
end TE
