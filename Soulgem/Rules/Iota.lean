module

public import Soulgem.Rules.RecD

/-! The rules of recursors: typed facts at a list of levels. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat}

/-- Only the variables of the context matter. -/
theorem EnvOK.congr (hE : ClosedEnv E) {Δ : Tele} (hΔ : IsTel E n [] Δ) {ρ ρ' : Nat → D} {σ σ' : Nat → Term} (h1 : ∀ i, i < Δ.length → ρ i = ρ' i) (h2 : ∀ i, i < Δ.length → σ i = σ' i)
    (h : EnvOK S I L v Δ.reverse ρ σ σ) : EnvOK S I L v Δ.reverse ρ' σ' σ' := by
  have key {i : Nat} {A : Term} (hA : Δ.reverse[i]? = some A) : i < Δ.length ∧ (A.shift (i + 1) 0).subst σ = (A.shift (i + 1) 0).subst σ' ∧
      val S I L v (A.shift (i + 1) 0) ρ σ = val S I L v (A.shift (i + 1) 0) ρ' σ' := by
    have hi : i < Δ.length := by simpa using (List.getElem?_eq_some_iff.1 hA).1
    rw [List.getElem?_reverse hi] at hA
    have hb := hΔ.below hE hA
    refine ⟨hi, ?_, ?_⟩
    · rw [shift0_subst, shift0_subst]; exact Below.congr hb fun j hj => h2 _ (by omega)
    · rw [val_shift0, val_shift0]; exact val_below hb (fun j hj => h1 _ (by omega)) fun j hj => h2 _ (by omega)
  have hs : ∀ (i : Nat) (A : Term), Δ.reverse[i]? = some A → S.Eq (σ' i) (σ' i) ((A.shift (i + 1) 0).subst σ') := fun i A hA => by
    obtain ⟨hi, h3, _⟩ := key hA; rw [← h2 i hi, ← h3]; exact h.left i A hA
  refine ⟨⟨hs, hs, hs⟩, fun i A hA => ?_, fun i A hA => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ <;> obtain ⟨hi, h3, h4⟩ := key hA
  · rw [← h1 i hi]; exact h.coh i A hA
  · rw [← h1 i hi, ← h2 i hi, ← h3, ← h4]; exact h.ok i A hA

theorem range_get {α : Type} {f : Nat → α} {k i : Nat} {d : Nat → α} (hi : i < k) : pushes d ((List.range k).reverse.map f) i = f i := by
  rw [pushes_get, ← List.map_reverse, List.reverse_reverse, List.getElem?_map, List.getElem?_range hi]; rfl
end

namespace RuleD

/-- The arguments of the constructor, over the prefix and the fields. -/
def cargs (R : RecD) (r : RuleD) : List Term := R.Ds.map (·.shift r.F.length 0) ++ vars r.F.length 0
/-- The arguments of the recursor on the left side. -/
def rargs (R : RecD) (r : RuleD) : List Term := vars R.pre.length r.F.length ++ (r.cidx ++ [apps (.const r.C.name R.lsT) (r.cargs R)])
def eqn (R : RecD) (r : RuleD) : Eqn :=
  ⟨R.univs, lams (R.pre ++ r.F) (apps (.const R.name (Level.params R.univs)) (r.rargs R)), lams (R.pre ++ r.F) r.b⟩
end RuleD

/-- A typed rule: `C` is the constructor's type telescope over its own levels. -/
structure RuleOK (E₂ E₃ E₁ : Sig) (M : Nat) (v : Nat → Nat) (R : RecD) (r : RuleD) : Prop where
  mem : r ∈ R.rules
  T : r.C.T = R.T
  len : r.F.length = r.C.fields.length
  Dlen : R.Ds.length = R.T.params.length
  llen : R.lsT.length = R.T.univs
  clen : r.cidx.length = R.idx.length
  con : ∃ τ, Args (E₂.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) τ (Tele.instL r.C.tele R.lsT) (r.cargs R) (r.cargs R)
  fld : ∀ (i : Nat) (A B : Term), r.F[i]? = some A → r.C.fields[i]? = some B →
    ∃ l, J (E₁.at (E₂.H.c R.name)) R.univs ((r.F.take i).reverse ++ R.pre.reverse) A ((B.instL R.lsT).subst (pushes .var (R.Ds.map (·.shift i 0) ++ vars i 0))) (.sort l)
  args : ∃ τ, Args (E₃.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) τ R.tele (r.rargs R) (r.rargs R)
  res : J (E₃.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) (R.res.subst (pushes .var (r.rargs R))) (R.res.subst (pushes .var (r.rargs R))) (.sort R.ml)
  b : J (E₃.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) r.b r.b (R.res.subst (pushes .var (r.rargs R)))
  eqn : J (E₁.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) (apps (.const R.name (Level.params R.univs)) (r.rargs R)) r.b (R.res.subst (pushes .var (r.rargs R)))
  lfit : Fits (E₂.H.c r.C.name) (E₂.H.c R.name) R.lsT
  hq : ∀ j, E₁.H.q (r.eqn R) j → j = E₂.H.c R.name

theorem pushes_instL {as : List Term} {ls : List Level} : (fun i => (pushes .var as i).instL ls) = pushes .var (as.map (·.instL ls)) := pushes_map (f := fun t : Term => t.instL ls)

theorem IsTel.levels {E : Sig} {m : Nat} {Δ : Tele} : ∀ {Γ : Ctx}, IsTel E m Γ Δ → ∀ A ∈ Δ, LScoped m A := by
  induction Δ with
  | nil => exact fun _ _ h => nomatch h
  | cons B Δ ih =>
    intro Γ ⟨⟨_, h⟩, h'⟩ A hA
    cases hA with
    | head => exact h.levels.1
    | tail _ hA => exact ih h' A hA

section
variable (R : RecD) (r : RuleD) (ls : List Level)

/-- The arguments of the constructor and of the recursor at the levels `ls`. -/
def RuleD.cargsL : List Term := (R.Ds.map (·.instL ls)).map (·.shift r.F.length 0) ++ vars r.F.length 0
def RuleD.rargsL : List Term := vars R.pre.length r.F.length ++ (r.cidx.map (·.instL ls) ++ [apps (.const r.C.name (R.lv ls)) (r.cargsL R ls)])

/-- The typed facts about a rule at the levels `ls`. -/
structure RuleAt (v : Nat → Nat) (M : Nat) (E E₂ E₃ E₁ : Sig) (n : Nat) : Prop where
  lsT : LvOK E n r.C.const (R.lv ls)
  tel : IsTel E₂ n [] (Tele.instL R.pre ls ++ Tele.instL r.F ls)
  con : ∃ τ, Args E₂ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) τ (Tele.instL r.C.tele (R.lv ls)) (r.cargsL R ls) (r.cargsL R ls)
  fld : ∀ (i : Nat) (A B : Term), r.F[i]? = some A → r.C.fields[i]? = some B → Below (r.C.T.params.length + i) B ∧
    ∃ l, J E₁ n ((Tele.instL (r.F.take i) ls).reverse ++ (Tele.instL R.pre ls).reverse) (A.instL ls) ((B.instL (R.lv ls)).subst (pushes .var ((R.Ds.map (·.instL ls)).map (·.shift i 0) ++ vars i 0))) (.sort l)
  args : ∃ τ, Args E₃ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) τ (Tele.instL R.tele ls) (r.rargsL R ls) (r.rargsL R ls)
  res : J E₃ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) ((R.res.instL ls).subst (pushes .var (r.rargsL R ls))) ((R.res.instL ls).subst (pushes .var (r.rargsL R ls))) (.sort (R.ml.inst ls))
  b : J E₃ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) (r.b.instL ls) (r.b.instL ls) ((R.res.instL ls).subst (pushes .var (r.rargsL R ls)))
  eqn : J E₁ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) (apps (.const R.name ls) (r.rargsL R ls)) (r.b.instL ls) ((R.res.instL ls).subst (pushes .var (r.rargsL R ls)))
end

variable {E₀ E E₂ E₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD} {r : RuleD}

theorem cargs_instL {ls : List Level} : (r.cargs R).map (·.instL ls) = r.cargsL R ls := by
  simp only [RuleD.cargs, RuleD.cargsL, List.map_append, vars_instL, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => instL_shift

theorem rargs_instL {ls : List Level} : (r.rargs R).map (·.instL ls) = r.rargsL R ls := by
  simp only [RuleD.rargs, RuleD.rargsL, List.map_append, vars_instL, List.map_cons, List.map_nil, instL_apps, cargs_instL]
  rfl

theorem RuleOK.at (h : RuleOK E₂ E₃ E₁ E₀.M v R r) (hR : RecOK E₂ E₃ E₁ S v R) (hC : CtOK E r.C) (hE : SigOK E) (hE₂ : SigOK E₂) (hE₃ : SigOK E₃) (hE₁ : SigOK E₁) (h₂₃ : E₂.Le E₃) (h₃₁ : E₃.Le E₁)
    (hS : Closed E₁ S) (hEH : E.H = E₂.H) (hEM : E₂.M = E.M) {ls : List Level} (hl : LvOK E₂ n (R.dc S v).const ls) : RuleAt R r ls v E₀.M E E₂ E₃ E₁ n := by
  have h₂₁ : E₂.Le E₁ := h₂₃.trans h₃₁
  have hp := hR.pre_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl
  have hF := hR.F_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl h.mem
  have hup {E' : Sig} (hE' : E₂.Le E') {Θ Γ : Ctx} (h : LvCtx E₂ n Θ Γ ls ls) : LvCtx E' n Θ Γ ls ls := ⟨CtxOK.mono hE' h.ctx, fun i A hA => ⟨(h.var i A hA).1.mono hE', (h.var i A hA).2.mono hE'⟩⟩
  have hu : r.C.T.univs = R.lsT.length := by rw [h.T, h.llen]
  have hlT : LvOK E n r.C.const (R.lv ls) := ⟨by show _ = r.C.T.univs; rw [hu]; simp [RecD.lv], fun l hl' => by
    obtain ⟨l', h1, rfl⟩ := List.mem_map.1 hl'; exact Level.inst_scoped (hR.lsc.1 l' h1) hl.1 hl.2, by
    rw [hEH, ← hEM]; exact Fits.inst (hf := hl.3) (h := hR.lsc.1) hl.1 h.lfit⟩
  have hf₃ := hl.3.mono h₂₃.bud
  have hf₁ := hl.3.mono h₂₁.bud
  have hct := hC.tel.levels
  have hee {m : Nat} {T : Term} (hT : LScoped r.C.T.univs T) : (T.instL R.lsT).instL ls = T.instL (R.lv ls) := instL_instL (hu ▸ hT)
  have hre : ((R.res.subst (pushes .var (r.rargs R))).instL ls) = (R.res.instL ls).subst (pushes .var (r.rargsL R ls)) := by
    rw [instL_subst, pushes_instL, rargs_instL]
  refine ⟨hlT, IsTel.append.2 ⟨hp.1.tel, by simpa using hF.1.tel⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨τ, h1⟩ := h.con
    have h2 := h1.instL hE₂ hl.1 hl.2 hl.3 hF.2
    rw [cargs_instL, show Tele.instL (Tele.instL r.C.tele R.lsT) ls = Tele.instL r.C.tele (R.lv ls) from by
      simp only [Tele.instL, List.map_map]; exact List.map_congr_left fun T hT => hee (m := 0) (hct T hT)] at h2
    exact ⟨_, h2⟩
  · intro i A B hA hB
    have hB' : r.C.tele[r.C.T.params.length + i]? = some B := by rw [CtD.tele, List.getElem?_append_right (by omega)]; simpa using hB
    refine ⟨hC.tel.below hE.closed.at hB', ?_⟩
    obtain ⟨l, h1⟩ := h.fld i A B hA hB
    have h2 := ((IsTel.append (Δ := r.F.take i) (Δ' := r.F.drop i)).1 (by rw [List.take_append_drop]; exact hR.F r h.mem)).1.instL hE₂.closed hE₂.lev hl.1 hl.2 hl.2 .rfl hl.3 hp.2
    have h3 := h1.instL hE₁.closed hE₁.lev hl.1 hl.2 hl.2 .rfl hf₁ (hup h₂₁ h2.2).ctx (hup h₂₁ h2.2).var
    rw [instL_subst, pushes_instL, hee (m := 0) (hct B (List.mem_of_getElem? hB')), List.map_append, vars_instL,
      show (R.Ds.map (·.shift i 0)).map (·.instL ls) = (R.Ds.map (·.instL ls)).map (·.shift i 0) from by
        simp only [List.map_map]; exact List.map_congr_left fun t _ => instL_shift] at h3
    exact ⟨_, h3⟩
  · obtain ⟨τ, h1⟩ := h.args
    have h2 := h1.instL hE₃ hl.1 hl.2 hf₃ (hup h₂₃ hF.2)
    rw [rargs_instL] at h2
    exact ⟨_, h2⟩
  · have := h.res.instL hE₃.closed hE₃.lev hl.1 hl.2 hl.2 .rfl hf₃ (hup h₂₃ hF.2).ctx (hup h₂₃ hF.2).var
    rwa [hre] at this
  · have := h.b.instL hE₃.closed hE₃.lev hl.1 hl.2 hl.2 .rfl hf₃ (hup h₂₃ hF.2).ctx (hup h₂₃ hF.2).var
    rwa [hre] at this
  · have := h.eqn.instL hE₁.closed hE₁.lev hl.1 hl.2 hl.2 .rfl hf₁ (hup h₂₁ hF.2).ctx (hup h₂₁ hF.2).var
    rwa [hre, instL_apps, rargs_instL, show (Term.const R.name (Level.params R.univs)).instL ls = .const R.name ls from by
      exact congrArg (Term.const R.name) (params_inst hl.1)] at this
end Inj

