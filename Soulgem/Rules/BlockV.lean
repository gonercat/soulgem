module

public import Soulgem.Rules.Old

/-! Values for a whole block, from typed facts about its parts. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- The equation of projection `i` of `C`. -/
def CtD.prjEqn (C : CtD) (i : Nat) : Eqn :=
  ⟨C.T.univs, lams C.tele (.proj C.T.name i (apps (.const C.name (Level.params C.T.univs)) (vars C.tele.length 0))), lams C.tele (.var (C.fields.length - 1 - i))⟩

def CtD.etaR (C : CtD) : Term := apps (.const C.name (Level.params C.T.univs)) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length)

/-- The equation of eta for `C`. -/
def CtD.etaEqn (C : CtD) : Eqn :=
  ⟨C.T.univs, lams (C.T.params ++ [C.T.over (Level.params C.T.univs)]) (.var 0), lams (C.T.params ++ [C.T.over (Level.params C.T.univs)]) C.etaR⟩

section
variable {E₀ E E₁ E₂ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {C : CtD} {K : Itp}

/-- Only the variables of the telescope matter: the environment is given by lists. -/
theorem EnvOK.lists {E : Sig} {I : Itp} {L : Literal → D} (hE : ClosedEnv E) {Δ : Tele} (hΔ : IsTel E n [] Δ) {ρ : Nat → D} {σ : Nat → Term} (h : EnvOK S I L v Δ.reverse ρ σ σ) :
    ∃ (xs : List D) (us : List Term), xs.length = Δ.length ∧ us.length = Δ.length ∧ EnvOK S I L v Δ.reverse (pushes (fun _ => bot) xs) (pushes .var us) (pushes .var us) ∧
      (∀ i, i < Δ.length → ρ i = pushes (fun _ => bot) xs i) ∧ ∀ i, i < Δ.length → σ i = pushes .var us i := by
  have h1 : ∀ i, i < Δ.length → ρ i = pushes (fun _ => bot) ((List.range Δ.length).reverse.map ρ) i := fun i hi => (range_get hi).symm
  have h2 : ∀ i, i < Δ.length → σ i = pushes .var ((List.range Δ.length).reverse.map σ) i := fun i hi => (range_get hi).symm
  exact ⟨_, _, by simp, by simp, h.congr hE hΔ h1 h2, h1, h2⟩

theorem CtS.prj_eqnC (h : CtS E E₁ E₂ S v K C) {Fs : Tele} (hF : C.T.fields = some Fs) {i : Nat} (hi : i < C.fields.length) (hk : ∀ j, E₂.H.q (C.prjEqn i) j → j = E₂.H.c C.name) : EqnC E₂ S v K (litV S K v) (C.prjEqn i) := by
  have hE := h.sig
  have ht : IsTel (E₂.at (E₂.H.c C.name)) C.T.univs [] C.tele := by rw [← h.le.ht]; exact h.ct.tel.mono (h.le.at (Nat.le_refl _))
  refine EqnC.lams (h.ty.cl.mono h.le₁) h.ok hE rfl rfl hk ht fun ls hlen hsc hft hLv ρ σ hρ => ?_
  have hl : LvOK E n C.const ls := ⟨hlen, hsc, by rw [h.le.ht, ← h.bud]; exact hft⟩
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  have h0 := (ht.instL hE.closed hE.lev hl.1 hl.2 hl.2 .rfl hft .nil).1.tel
  have hA := (SubEq.id hE.closed (h0.ctx (Γ := []) trivial)).args
  rw [List.append_nil, show (Tele.instL C.tele ls).length = C.tele.length by simp] at hA
  have h1 := h.prj_eq hl hF (hf ▸ hi) hρ hA
  have e : (Term.proj C.T.name i (apps (.const C.name (Level.params C.T.univs)) (vars C.tele.length 0))).instL ls = .proj C.T.name i (apps (.const C.name ls) (vars C.tele.length 0)) := by
    show Term.proj _ _ ((apps _ _).instL ls) = _
    rw [instL_apps, vars_instL]; exact congrArg (fun us => Term.proj C.T.name i (apps (.const C.name us) (vars C.tele.length 0))) (params_inst hlen)
  rw [e, h1, hf]; rfl

theorem CtS.eta_eqnC (h : CtS E E₁ E₂ S v K C) {Fs : Tele} (hF : C.T.fields = some Fs) (hk : ∀ j, E₂.H.q (C.etaEqn) j → j = E₂.H.c C.name) (hΘ : IsTel (E₂.at (E₂.H.c C.name)) C.T.univs [] (C.T.params ++ [C.T.over (Level.params C.T.univs)]))
    (hA : Args (E₂.at (E₂.H.c C.name)) C.T.univs (C.T.over (Level.params C.T.univs) :: C.T.params.reverse) (fun i => .var (i + (C.T.params.length + 1))) C.tele (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length)) :
    EqnC E₂ S v K (litV S K v) C.etaEqn := by
  have hE := h.sig
  refine EqnC.lams (h.ty.cl.mono h.le₁) h.ok hE rfl rfl hk hΘ fun ls hlen hsc hft hLv ρ σ hρ => ?_
  have hl : LvOK E n C.const ls := ⟨hlen, hsc, by rw [h.le.ht, ← h.bud]; exact hft⟩
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  have hr : ∀ {m : Nat} {us : List Level}, (vars m 1 ++ prjs C.T.name (.var 0) C.fields.length).map (·.instL us) = vars m 1 ++ prjs C.T.name (.var 0) C.fields.length := by
    intro m us; rw [List.map_append, vars_instL]; simp only [prjs, List.map_map]; rfl
  have e : C.etaR.instL ls = apps (.const C.name ls) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length) := by
    rw [CtD.etaR, instL_apps, hr]; exact congrArg (fun us => apps (.const C.name us) _) (params_inst hlen)
  have eΘ : (Tele.instL (C.T.params ++ [C.T.over (Level.params C.T.univs)]) ls).reverse = C.T.over ls :: (Tele.instL C.T.params ls).reverse := by
    simp only [Tele.instL, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, over_instL hlen]
  have hA' := hA.instL hE hl.1 hl.2 hft (by simpa [eΘ] using hLv)
  rw [hr, over_instL hlen] at hA'
  obtain ⟨xs, us, h1, h2, h3, h4, h5⟩ := hρ.lists hE.closed (hΘ.instL hE.closed hE.lev hl.1 hl.2 hl.2 .rfl hft .nil).1.tel
  rw [eΘ] at h3
  simp only [List.length_map, List.length_append, List.length_singleton] at h1 h2 h4 h5
  obtain ⟨xs, x, rfl⟩ : ∃ xs' x, xs = xs' ++ [x] := (List.eq_nil_or_concat xs).elim (fun h => by subst h; simp at h1) fun ⟨a, b, h⟩ => ⟨a, b, by simpa using h⟩
  obtain ⟨us, u, rfl⟩ : ∃ us' u, us = us' ++ [u] := (List.eq_nil_or_concat us).elim (fun h => by subst h; simp at h2) fun ⟨a, b, h⟩ => ⟨a, b, by simpa using h⟩
  have h6 := h.eta_eq hl hF (xs := xs) (us := us) (by simpa using h1) (by simpa using h2) (by rw [pushes_concat]; rfl) (by rw [pushes_concat]; rfl) h3 (hf ▸ hA')
  rw [← hf, pushes_concat, pushes_concat] at h6
  rw [e]
  have hb : Below (C.T.params.length + 1) (apps (.const C.name ls) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length)) := by
    refine below_apps.2 ⟨trivial, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      have : i < C.T.params.length := by simpa using hi
      show i + 1 < _; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
      exact Nat.succ_pos _
  rw [val_below hb h4 h5, pushes_concat, pushes_concat, h6]
  show ρ 0 = _
  rw [h4 0 (Nat.succ_pos _), pushes_concat]
end

/-- The parts of a block. -/
structure Parts where
  types : List TyD
  ctors : List CtD
  recs : List RecD
  projs : List Projection
  eqns : List Eqn

namespace Parts
variable (B : Parts) (E : Sig)

def recC (R : RecD) : Const := ⟨R.name, R.univs, pis R.tele R.res⟩
def ctC (C : CtD) : Const := ⟨C.name, C.T.univs, pis C.tele C.res⟩
abbrev s₁ : Sig := E.add (B.types.map TyD.const)
abbrev s₂ : Sig := (B.s₁ E).add (B.ctors.map ctC)
abbrev s₃ : Sig := (B.s₂ E).add (B.recs.map recC)
abbrev s₄ : Sig := (B.s₃ E).addProjs B.projs
abbrev s₅ : Sig := (B.s₄ E).addEqns B.eqns
end Parts

/-- A constructor declared in `E`, with the typed facts about it over `E₁`. -/
structure CtIn (E₁ E : Sig) (C : CtD) : Prop where
  ex : ∃ E', SigOK E' ∧ E'.Le E ∧ E'.M = E₁.M ∧ TyOK E' C.T ∧ CtOK E' C
  mem : Parts.ctC C ∈ E.consts
  projs : ∀ p ∈ C.T.projs, p ∈ E₁.projections
  prj : PrjEq E₁ C

variable {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (v : Nat → Nat) in
/-- The values of a constructor and of its type. -/
def CtVals (K : Itp) (C : CtD) : Prop := TyVal S v K C.T ∧ DVal S v K (C.dc S v)

/-- The typed facts about the parts of a block after `E`: with its types `F₁`, constructors `F₂`, recursors `F₃` and projections `F₄`, in the environment `E₁`.
`Old` has the constructors of earlier types that nested families use. -/
structure Parts.OK (B : Parts) (E F₁ F₂ F₃ F₄ E₁ : Sig) (Old : CtD → Prop) : Prop where
  sig : SigOK E
  bud : E.M = E₁.M
  sig₁ : SigOK E₁
  sig₄ : SigOK F₄
  le : (B.s₅ E).Le E₁
  new₁ : New E (B.types.map TyD.const)
  new₂ : New F₁ (B.ctors.map ctC)
  new₃ : New F₂ (B.recs.map recC)
  utypes : ∀ T ∈ B.types, ∀ T' ∈ B.types, T.name = T'.name → T = T'
  uctors : ∀ C ∈ B.ctors, ∀ C' ∈ B.ctors, C.name = C'.name → C = C'
  urecs : ∀ R ∈ B.recs, ∀ R' ∈ B.recs, R.name = R'.name → R = R'
  types : ∀ T ∈ B.types, TyOK F₁ T ∧ ∀ p ∈ T.projs, p ∈ E₁.projections
  ctors : ∀ C ∈ B.ctors, C.T ∈ B.types ∧ CtOK F₁ C ∧ PrjEq E₁ C
  old : ∀ C, Old C → CtIn E₁ E C
  recs : ∀ {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (v : Nat → Nat), ∀ R ∈ B.recs, RecOK F₂ F₃ E₁ S v R
  projs : ∀ p ∈ B.projs, ∃ T ∈ B.types, p ∈ T.projs
  eqns : ∀ q ∈ B.eqns, (∃ R ∈ B.recs, ∃ r, q = r.eqn R ∧ (r.C ∈ B.ctors ∨ Old r.C) ∧ ∀ v, RuleOK F₂ F₃ E₁ E₁.M v R r) ∨
    ∃ C ∈ B.ctors, C.T.fields.isSome ∧ (∀ j, E₁.H.q q j → j = E₁.H.c C.name) ∧ ((∃ i, i < C.fields.length ∧ q = C.prjEqn i) ∨ q = C.etaEqn ∧
      IsTel (F₄.at (F₄.H.c C.name)) C.T.univs [] (C.T.params ++ [C.T.over (Level.params C.T.univs)]) ∧
      Args (F₄.at (F₄.H.c C.name)) C.T.univs (C.T.over (Level.params C.T.univs) :: C.T.params.reverse) (fun i => .var (i + (C.T.params.length + 1))) C.tele (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length))

/-- Two signatures with the same members. -/
def Sig.Same (E E' : Sig) : Prop := E.Le E' ∧ E'.Le E

theorem Sig.Has.mono {E E' : Sig} (h : E.Le E') {c : Name} : E.Has c → E'.Has c := fun ⟨d, h1, h2⟩ => ⟨d, h.consts _ h1, h2⟩

theorem SigOK.same {E E' : Sig} (h : SigOK E) (hs : E.Same E') : SigOK E' where
  closed := ⟨fun c hc => h.closed.const c (hs.2.consts _ hc), fun q hq => h.closed.eqn q (hs.2.eqns _ hq), fun p hp => h.closed.proj p (hs.2.projections _ hp), fun p hp => h.closed.prf p (hs.2.prf _ hp)⟩
  lev := ⟨fun c hc => h.lev.const c (hs.2.consts _ hc), fun q hq => h.lev.eqn q (hs.2.eqns _ hq), fun p hp => h.lev.proj p (hs.2.projections _ hp)⟩
  const c hc := Uses.mono (fun _ => .mono hs.1) (h.const c (hs.2.consts _ hc))
  eqn q hq := ⟨Uses.mono (fun _ => .mono hs.1) (h.eqn q (hs.2.eqns _ hq)).1, Uses.mono (fun _ => .mono hs.1) (h.eqn q (hs.2.eqns _ hq)).2⟩
  proj p hp := ⟨.mono hs.1 (h.proj p (hs.2.projections _ hp)).1, Uses.mono (fun _ => .mono hs.1) (h.proj p (hs.2.projections _ hp)).2⟩

theorem New.same {E E' : Sig} {cs : List Const} (h : New E cs) (hs : E.Same E') : New E' cs :=
  ⟨fun c hc h1 => h.new c hc (.mono hs.2 h1), h.uniq, fun c hc => let ⟨l, h1⟩ := h.ty c hc; ⟨l, by rw [← hs.1.ht]; exact h1.mono (hs.1.at (Nat.le_refl _))⟩⟩

theorem TyOK.mono {E E' : Sig} {T : TyD} (h : TyOK E T) (hs : E.Le E') : TyOK E' T where
  mem := hs.consts _ h.mem
  tel := by rw [← hs.ht]; exact h.tel.mono (hs.at (Nat.le_refl _))
  lvl := h.lvl
  wl := by rw [← hs.ht]; exact h.wl
  le := by rw [← hs.ht]; exact h.le
  hp := by rw [← hs.ht]; exact h.hp
  idx := h.idx
  fields Fs hF := (h.fields Fs hF).mono (hs.at (Nat.le_refl _))
  field Fs i A hF hA :=
    let ⟨a, h1, hw, h2, h3⟩ := h.field Fs i A hF hA
    ⟨a, h1.mono (hs.at (Nat.le_refl _)), hw, h2.mono (E := (T.stage E i).at T.ph) (E' := (T.stage E' i).at T.ph)
      ⟨hs.consts, hs.eqns, fun p hp => (List.mem_append.1 hp).elim (fun h => List.mem_append_left _ (hs.projections _ h)) fun h => List.mem_append_right _ h, hs.prf, hs.ht, Nat.le_refl _⟩, h3⟩

theorem CtOK.mono {E E' : Sig} {C : CtD} (h : CtOK E C) (hs : E.Le E') : CtOK E' C where
  tel := by rw [← hs.ht]; exact h.tel.mono (hs.at (Nat.le_refl _))
  res := let ⟨l, h1⟩ := h.res; ⟨l, by rw [← hs.ht]; exact h1.mono (hs.at (Nat.le_refl _))⟩
  fields := h.fields
  args := by rw [← hs.ht]; exact h.args.mono (hs.at (Nat.le_refl _))
  le := by rw [← hs.ht]; exact h.le
  ph := by rw [← hs.ht]; exact h.ph

theorem RecOK.mono {E₀ E₂ E₃ F₂ F₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD} (h : RecOK E₂ E₃ E₁ S v R) (h₂ : E₂.Le F₂) (h₃ : E₃.Le F₃) (hb : F₂.M ≤ E₂.M) : RecOK F₂ F₃ E₁ S v R where
  tel := by rw [← h₂.ht]; exact h.tel.mono (h₂.at (Nat.le_refl _))
  res := let ⟨l, h1⟩ := h.res; ⟨l, by rw [← h₂.ht]; exact h1.mono (h₂.at (Nat.le_refl _))⟩
  F r hr := by rw [← h₂.ht]; exact (h.F r hr).mono (h₂.at (Nat.le_refl _))
  b r hr := let ⟨C, h1⟩ := h.b r hr; ⟨C, by rw [← h₂.ht]; exact h1.mono (h₃.at (Nat.le_refl _))⟩
  uniq := h.uniq
  one := h.one
  prj := by rw [← h₂.ht]; exact h.prj
  prf ls h0 h1 h2 h3 r hr i A hA hi := (h.prf ls ⟨h0.1, h0.2, h₂.ht ▸ h0.3.mono hb⟩ h1 h2 h3 r hr i A hA hi).mono h₂
  lsc := h.lsc

theorem RuleOK.mono {E₂ E₃ F₂ F₃ E₁ : Sig} {M : Nat} {v : Nat → Nat} {R : RecD} {r : RuleD} (h : RuleOK E₂ E₃ E₁ M v R r) (h₂ : E₂.Le F₂) (h₃ : E₃.Le F₃) : RuleOK F₂ F₃ E₁ M v R r :=
  { h with
    con := let ⟨τ, h1⟩ := h.con; ⟨τ, by rw [← h₂.ht]; exact h1.mono (h₂.at (Nat.le_refl _))⟩
    fld := by rw [← h₂.ht]; exact h.fld
    args := let ⟨τ, h1⟩ := h.args; ⟨τ, by rw [← h₂.ht]; exact h1.mono (h₃.at (Nat.le_refl _))⟩
    res := by rw [← h₂.ht]; exact h.res.mono (h₃.at (Nat.le_refl _))
    b := by rw [← h₂.ht]; exact h.b.mono (h₃.at (Nat.le_refl _))
    eqn := by rw [← h₂.ht]; exact h.eqn
    lfit := by rw [← h₂.ht]; exact h.lfit
    hq := by rw [← h₂.ht]; exact h.hq }

theorem Parts.OK.same {B : Parts} {E F₁ F₂ F₃ F₄ F₁' F₂' F₃' F₄' E₁ : Sig} {Old : CtD → Prop} (h : B.OK E F₁ F₂ F₃ F₄ E₁ Old) (h₁ : F₁.Same F₁') (h₂ : F₂.Same F₂') (h₃ : F₃.Same F₃') (h₄ : F₄.Same F₄') :
    B.OK E F₁' F₂' F₃' F₄' E₁ Old :=
  { h with
    sig₄ := h.sig₄.same h₄
    new₂ := h.new₂.same h₁
    new₃ := h.new₃.same h₂
    types := fun T hT => ⟨(h.types T hT).1.mono h₁.1, (h.types T hT).2⟩
    ctors := fun C hC => ⟨(h.ctors C hC).1, (h.ctors C hC).2.1.mono h₁.1, (h.ctors C hC).2.2⟩
    recs := fun S v R hR => (h.recs S v R hR).mono h₂.1 h₃.1 h₂.2.bud
    eqns := fun q hq => (h.eqns q hq).imp (fun ⟨R, hR, r, h1, h2, h3⟩ => ⟨R, hR, r, h1, h2, fun v => (h3 v).mono h₂.1 h₃.1⟩)
      fun ⟨C, hC, h1, hk, h2⟩ => ⟨C, hC, h1, hk, h2.imp id fun ⟨h3, h4, h5⟩ => ⟨h3, by rw [← h₄.1.ht]; exact h4.mono (h₄.1.at (Nat.le_refl _)), by rw [← h₄.1.ht]; exact h5.mono (h₄.1.at (Nat.le_refl _))⟩⟩ }

theorem Sig.Le.refl {E : Sig} : E.Le E := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩

section
variable {E E₁ : Sig} {n : Nat} {S : Sys E₁ n} {v : Nat → Nat} {K K' : Itp} {C : CtD}

theorem CtVals.old (h : CtVals S v K C) (hC : CtIn E₁ E C) (hE : SigOK E) (hK : ∀ c, E.Has c → K c = K' c) : CtVals S v K' C := by
  obtain ⟨E', h1, h2, hM, h3, h4⟩ := hC.ex
  exact ⟨h.1.old h3 h1 fun c hc => hK c (hc.mono h2), h4.old h.2 h1 hE h2 hC.mem hK⟩

theorem CtIn.mono {E' : Sig} (hC : CtIn E₁ E C) (h : E.Le E') : CtIn E₁ E' C := by
  obtain ⟨E₂, h1, h2, hM, h3, h4⟩ := hC.ex
  exact ⟨⟨E₂, h1, h2.trans h, hM, h3, h4⟩, h.consts _ hC.mem, hC.projs, hC.prj⟩

theorem CtIn.cts (hC : CtIn E₁ E C) (h : CtVals S v K C) (hE : SigOK E) (hE₁ : SigOK E₁) (hle : E.Le E₁) (hEM : E.M = E₁.M) (hS : Closed E₁ S) (hI : IOK E S K (litV S K v) v) : ∃ E', CtS E' E₁ E S v K C := by
  obtain ⟨E', h1, h2, hM, h3, h4⟩ := hC.ex
  exact ⟨E', h4, ⟨h1, hE₁, h2.trans hle, h3, hC.projs, hC.projs, hS, hM⟩, hC.prj, hC.mem, hE, h2, hle, hI, h.1, h.2, hEM.trans hM.symm⟩

theorem block_step₀ {B : Parts} {Old : CtD → Prop} (hB : B.OK E (B.s₁ E) (B.s₂ E) (B.s₃ E) (B.s₄ E) E₁ Old) (hS : Closed E₁ S) {I : Itp} (hI : IOK E S I (litV S I v) v) (hO : ∀ C, Old C → CtVals S v I C) :
    ∃ K, (∀ c, E.Has c → K c = I c) ∧ IOK (B.s₅ E) S K (litV S K v) v ∧ (∀ T ∈ B.types, TyVal S v K T) ∧ ∀ C ∈ B.ctors, CtVals S v K C := by
  have l₁ : E.Le (B.s₁ E) := Sig.le_add
  have l₂ : (B.s₁ E).Le (B.s₂ E) := Sig.le_add
  have l₃ : (B.s₂ E).Le (B.s₃ E) := Sig.le_add
  have l₄ : (B.s₃ E).Le (B.s₄ E) := Sig.le_addProjs
  have m₄ : (B.s₄ E).Le E₁ := Sig.le_addEqns.trans hB.le
  have m₃ := l₄.trans m₄
  have m₂ := l₃.trans m₃
  have m₁ := l₂.trans m₂
  have g₁ := hB.sig.add hB.new₁
  have g₂ := g₁.add hB.new₂
  have g₃ := g₂.add hB.new₃
  have hT (T : TyD) (h : T ∈ B.types) : TyS (B.s₁ E) E₁ S T := ⟨g₁, hB.sig₁, m₁, (hB.types T h).1, (hB.types T h).2, (hB.types T h).2, hS, hB.bud⟩
  have hin (C : CtD) (h : C ∈ B.ctors) : CtIn E₁ (B.s₂ E) C :=
    have ⟨h1, h2, h3⟩ := hB.ctors C h
    ⟨⟨_, g₁, l₂, hB.bud, (hB.types _ h1).1, h2⟩, List.mem_append_right _ (List.mem_map_of_mem h), (hB.types _ h1).2, h3⟩
  obtain ⟨K₁, a1, a2, a3⟩ := types_extend hB.sig hB.new₁ hB.utypes (hS.mono m₁) (fun T h => ⟨E₁, hT T h⟩) hI
  have e₂ : (B.ctors.map fun C => C.dc S v).map DC.const = B.ctors.map Parts.ctC := by rw [List.map_map]; rfl
  have e₃ : (B.recs.map fun R => R.dc S v).map DC.const = B.recs.map Parts.recC := by rw [List.map_map]; rfl
  obtain ⟨K₂, b1, b2, b3⟩ := defs_extend (ds := B.ctors.map fun C => C.dc S v) g₁ (by rw [e₂]; exact hB.new₂) (fun d h d' h' e => by
      obtain ⟨C, m, rfl⟩ := List.mem_map.1 h; obtain ⟨C', m', rfl⟩ := List.mem_map.1 h'; rw [hB.uctors C m C' m' e]) (by rw [e₂]; exact hS.mono m₂) a2
    (fun d h => by obtain ⟨C, m, rfl⟩ := List.mem_map.1 h; exact (hB.ctors C m).2.1.dcok g₁ (hS.mono m₁) _)
  rw [e₂] at b2
  obtain ⟨K₃, c1, c2, c3⟩ := defs_extend (ds := B.recs.map fun R => R.dc S v) g₂ (by rw [e₃]; exact hB.new₃) (fun d h d' h' e => by
      obtain ⟨R, m, rfl⟩ := List.mem_map.1 h; obtain ⟨R', m', rfl⟩ := List.mem_map.1 h'; rw [hB.urecs R m R' m' e]) (by rw [e₃]; exact hS.mono m₃) b2
    (fun d h => by
      obtain ⟨R, m, rfl⟩ := List.mem_map.1 h
      exact (hB.recs S v R m).dcok g₂ g₃ hB.sig₁ l₃ m₃ hS fun K hK => by have := hK.2; rwa [e₃] at this)
  rw [e₃] at c2
  have k0 (c : Name) (h : E.Has c) : K₃ c = I c := (c1 c (h.mono (l₁.trans l₂))).trans ((b1 c (h.mono l₁)).trans (a1 c h))
  have ht (T : TyD) (h : T ∈ B.types) : TyVal S v K₃ T := (a3 T h).old (hB.types T h).1 g₁ fun c hc => ((c1 c (hc.mono l₂)).trans (b1 c hc)).symm
  have hc (C : CtD) (h : C ∈ B.ctors) : CtVals S v K₃ C :=
    ⟨ht _ (hB.ctors C h).1, (hB.ctors C h).2.1.old (b3 _ (List.mem_map_of_mem h)) g₁ g₂ l₂ (hin C h).mem fun c hc => (c1 c hc).symm⟩
  have hp : IOK (B.s₄ E) S K₃ (litV S K₃ v) v := c2.addProjs fun p h => by
    obtain ⟨T, h1, h2⟩ := hB.projs p h
    cases hF : T.fields with
    | none => simp [TyD.projs, hF] at h2
    | some Fs => exact (hT T h1).projs_ok hF (c2.mono (l₂.trans l₃)) (ht T h1) p h2
  refine ⟨K₃, k0, hp.addEqns fun q hq => ?_, ht, hc⟩
  rcases hB.eqns q hq with ⟨R, hR, r, rfl, hC, hr⟩ | ⟨C, hC, hF, hk, h⟩
  · have h1 : CtIn E₁ (B.s₃ E) r.C ∧ CtVals S v K₃ r.C := by
      rcases hC with hC | hC
      · exact ⟨(hin _ hC).mono l₃, hc _ hC⟩
      · exact ⟨(hB.old _ hC).mono (l₁.trans (l₂.trans l₃)), (hO _ hC).old (hB.old _ hC) hB.sig fun c h => (k0 c h).symm⟩
    obtain ⟨E', h2⟩ := h1.1.cts h1.2 g₃ hB.sig₁ m₃ hB.bud hS c2
    exact (hr v).eqnC (hB.recs S v R hR) h2.ty.sig g₂ g₃ hB.sig₁ l₃ m₃ hS h2 (c3 _ (List.mem_map_of_mem hR)) (List.mem_append_right _ (List.mem_map_of_mem hR)) rfl
  · obtain ⟨Fs, hF⟩ := Option.isSome_iff_exists.1 hF
    obtain ⟨E', h2⟩ := ((hin C hC).mono (l₃.trans l₄)).cts (hc C hC) hB.sig₄ hB.sig₁ m₄ hB.bud hS hp
    have hk' : ∀ j, (B.s₄ E).H.q q j → j = (B.s₄ E).H.c C.name := by rw [m₄.ht]; exact hk
    rcases h with ⟨i, hi, rfl⟩ | ⟨rfl, h3, h4⟩
    · exact h2.prj_eqnC hF hi hk'
    · exact h2.eta_eqnC hF hk' h3 h4

/-- The constants of a block have values, given values for the constants before it. The signatures are given up to their members. -/
theorem block_step {B : Parts} {F₁ F₂ F₃ F₄ F₅ : Sig} {Old : CtD → Prop} (hB : B.OK E F₁ F₂ F₃ F₄ E₁ Old) (h₁ : F₁.Same (B.s₁ E)) (h₂ : F₂.Same (B.s₂ E)) (h₃ : F₃.Same (B.s₃ E)) (h₄ : F₄.Same (B.s₄ E))
    (h₅ : F₅.Le (B.s₅ E)) (hS : Closed E₁ S) {I : Itp} (hI : IOK E S I (litV S I v) v) (hO : ∀ C, Old C → CtVals S v I C) :
    ∃ K, (∀ c, E.Has c → K c = I c) ∧ IOK F₅ S K (litV S K v) v ∧ (∀ T ∈ B.types, TyVal S v K T) ∧ ∀ C ∈ B.ctors, CtVals S v K C := by
  obtain ⟨K, h1, h2, h3⟩ := block_step₀ (hB.same h₁ h₂ h₃ h₄) hS hI hO
  exact ⟨K, h1, h2.mono h₅, h3⟩
end
end Inj

