module

public import Soulgem.Rules.Iota

/-! The rules of recursors hold for the values. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem vars_last {α : Type} {f : Term → α} {m : Nat} {σ : Nat → α} {as bs : List α} (hf : ∀ i, f (.var i) = pushes σ (as ++ bs) i) (h : bs.length = m) : (vars m 0).map f = bs := by
  subst h
  have : (vars bs.length 0).map f = (List.range bs.length).reverse.map (pushes (pushes σ as) bs) := by
    simp only [vars, List.map_map, List.map_reverse]
    congr 1
    exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.add_zero, hf, pushes_append]
  rw [this, range_pushes]

theorem pushes_mid {α : Type} {d : Nat → α} {as bs : List α} {c a : α} {j k : Nat} (h : bs[j]? = some a) (hk : bs.length = k) : pushes d (as ++ (bs ++ [c])) (k - j) = a := by
  have hj := (List.getElem?_eq_some_iff.1 h).1
  have := pushes_at (σ := d) (as := as ++ (bs ++ [c])) (j := as.length + j) (a := a) (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj]; exact h)
  rwa [show (as ++ (bs ++ [c])).length - 1 - (as.length + j) = k - j by simp; omega] at this

theorem inst_sub {t a : Term} {σ : Nat → Term} : (t.inst a).subst σ = t.subst (push (a.subst σ) σ) := by
  rw [inst_push, subst_subst]; exact subst_congr fun i => by cases i <;> rfl

theorem push_sub {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {Γ : Ctx} {A u : Term} {σ : Nat → Term} (hσ : SubE S Γ σ σ) (hu : S.Eq u u (A.subst σ)) : SubE S (A :: Γ) (push u σ) (push u σ) := by
  have h : ∀ (i : Nat) (B : Term), (A :: Γ)[i]? = some B → S.Eq (push u σ i) (push u σ i) ((B.shift (i + 1) 0).subst (push u σ)) := fun i B hB => by
    rw [shift0_subst]
    cases i with
    | zero => cases hB; exact hu
    | succ i => have := hσ.left i B hB; rw [shift0_subst] at this; exact this
  exact ⟨h, h, h⟩

/-- In a typed equality with a variable on one side, the type has the same equal elements as the type of the variable. -/
theorem var_same {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} (hS : Closed E S) {Γ : Ctx} {e e' T : Term} (h : J E n Γ e e' T) : ∀ {σ : Nat → Term}, SubE S Γ σ σ →
    (∀ k, e = .var k → ∃ A, Γ[k]? = some A ∧ Same S ((A.shift (k + 1) 0).subst σ) (T.subst σ)) ∧
    (∀ k, e' = .var k → ∃ A, Γ[k]? = some A ∧ Same S ((A.shift (k + 1) 0).subst σ) (T.subst σ)) := by
  induction h with
  | var hA _ _ => exact fun _ => ⟨fun k e => by cases e; exact ⟨_, hA, fun _ _ => .rfl⟩, fun k e => by cases e; exact ⟨_, hA, fun _ _ => .rfl⟩⟩
  | sort | const | app | lam | pi | proj | projP => exact fun _ => ⟨nofun, nofun⟩
  | symm _ _ _ ih => exact fun hσ => (ih hσ).symm
  | symmS _ ih => exact fun hσ => (ih hσ).symm
  | trans _ _ i1 i2 => exact fun hσ => ⟨(i1 hσ).1, (i2 hσ).2⟩
  | conv _ h2 i1 _ =>
    intro σ hσ
    have h3 := Same.of (hS.sub h2 hσ)
    exact ⟨fun k e => ((i1 hσ).1 k e).imp fun _ h => ⟨h.1, h.2.trans h3⟩, fun k e => ((i1 hσ).2 k e).imp fun _ h => ⟨h.1, h.2.trans h3⟩⟩
  | @sortc _ _ _ l l' h1 h2 hq i1 =>
    intro σ hσ
    have h3 (hl : l.Scoped n) : Same S (.sort l) (.sort l') := fun _ _ => ⟨fun h => hS.srt h h2 hq, fun h => hS.srt h hl hq.symm⟩
    have hl : l.Scoped n := h1.levels.2.2
    exact ⟨fun k e => ((i1 hσ).1 k e).imp fun _ h => ⟨h.1, h.2.trans (h3 hl)⟩, fun k e => ((i1 hσ).2 k e).imp fun _ h => ⟨h.1, h.2.trans (h3 hl)⟩⟩
  | @beta Γ A b B a _ _ _ _ _ ha _ _ i3 i4 =>
    intro σ hσ
    refine ⟨nofun, fun k e => ?_⟩
    have hu := hS.sub ha hσ
    have hτ : SubE S (A :: Γ) (push (a.subst σ) σ) (push (a.subst σ) σ) := push_sub hσ hu
    have eB : (B.inst a).subst σ = B.subst (push (a.subst σ) σ) := inst_sub
    have eT {C : Term} {j : Nat} : (C.shift (j + 1 + 1) 0).subst (push (a.subst σ) σ) = (C.shift (j + 1) 0).subst σ := by
      rw [shift0_subst, shift0_subst]; rfl
    rw [eB]
    cases b with
    | var j =>
      obtain ⟨C, hC, h5⟩ := (i3 hτ).1 j rfl
      cases j with
      | zero =>
        cases hC
        obtain ⟨D, hD, h6⟩ := (i4 hσ).1 k (by rw [inst_push] at e; exact e)
        have e0 : (A.shift (0 + 1) 0).subst (push (a.subst σ) σ) = A.subst σ := by rw [shift0_subst]; rfl
        rw [e0] at h5
        exact ⟨D, hD, h6.trans h5⟩
      | succ j =>
        have : j = k := by rw [inst_push] at e; exact Term.var.inj e
        subst this
        rw [eT] at h5
        exact ⟨C, hC, h5⟩
    | _ => simp [inst_push, Term.subst] at e
  | eta _ _ _ _ _ i3 => exact fun hσ => ⟨nofun, (i3 hσ).2⟩
  | proofIrrel _ _ _ _ i2 i3 => exact fun hσ => ⟨(i2 hσ).1, (i3 hσ).2⟩
  | zeta _ _ _ _ _ i3 => exact fun hσ => ⟨nofun, (i3 hσ).2⟩
  | lit _ i1 => exact fun hσ => ⟨nofun, (i1 hσ).2⟩
  | eqn _ _ _ _ _ _ i1 i2 => exact fun hσ => ⟨(i1 hσ).1, (i2 hσ).2⟩

theorem Args.get {E : Sig} {n : Nat} {Γ : Ctx} {Δ : Tele} : ∀ {τ : Nat → Term} {bs : List Term}, Args E n Γ τ Δ bs bs → ∀ {j : Nat} {A b : Term}, Δ[j]? = some A → bs[j]? = some b →
    J E n Γ b b (A.subst (pushes τ (bs.take j))) := by
  induction Δ with
  | nil => intro _ _ _ _ _ _ h; simp at h
  | cons B Δ ih =>
    intro τ bs h j A b hA hb
    cases bs with
    | nil => simp at hb
    | cons c bs =>
      cases j with
      | zero => cases hA; cases hb; exact h.1
      | succ j => exact ih h.2 (by simpa using hA) (by simpa using hb)

section
variable {E₀ E E₁ E₃ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {C : CtD} {K : Itp}

/-- The environment of a constructor at typed arguments. -/
theorem CtS.env (h : CtS E E₁ E₃ S v K C) {ls : List Level} (hl : LvOK E n C.const ls) {Γ : Ctx} {τ : Nat → Term} {bs : List Term} (hA : Args E₃ n Γ τ (Tele.instL C.tele ls) bs bs)
    {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S K (litV S K v) v Γ ρ σ σ) :
    EnvOK S K (litV S K v) v (Tele.instL C.tele ls).reverse (pushes (fun _ => bot) (bs.map fun b => Inj.val S K (litV S K v) v b ρ σ)) (pushes .var (bs.map (·.subst σ))) (pushes .var (bs.map (·.subst σ))) := by
  have hS : Closed E₃ S := h.ty.cl.mono h.le₁
  have h0 := (h.ct.tel.mono (h.le.at (Nat.le_refl _))).instL h.sig.closed h.sig.lev hl.1 hl.2 hl.2 .rfl (hl.3.mono h.le.bud) .nil
  obtain ⟨h1, h2, h3, h4⟩ := hA.good₀ hS h.ok h.sig.closed h0.1.tel hρ
  have hd := h.ct.dcok h.ty.sig h.ty.cl' (v := v) (fun _ => True)
  have h5 := (h.cval.app hd trivial h.sig hS h.ok h.mem h.le hl h2 (by show _ = C.tele.length; simpa using h1) h3).1
  have h4' : ret S K (litV S K v) v (Tele.instL (C.dc S v).tele ls) (fun _ => bot) .var (bs.map fun b => (Inj.val S K (litV S K v) v b ρ σ, b.subst σ)) = _ := h4
  rw [h4'] at h5
  exact h5

/-- The projections of a constructor application are its fields. -/
theorem CtS.prj_arg (h : CtS E E₁ E₃ S v K C) {ls : List Level} (hl : LvOK E n C.const ls) {Fs : Tele} (hF : C.T.fields = some Fs) {Ds U : List Term} (hU : U.length = C.fields.length)
    (hs : SubE S (Tele.instL C.tele ls).reverse (pushes .var (Ds ++ U)) (pushes .var (Ds ++ U))) (hD : (Ds ++ U).length = C.tele.length) {j : Nat} {B u : Term} (hB : C.fields[j]? = some B) (hu : U[j]? = some u) :
    S.Eq (.proj C.T.name j (apps (.const C.name ls) (Ds ++ U))) u ((B.instL ls).subst (pushes .var (Ds ++ U.take j))) := by
  obtain ⟨hf, _⟩ := h.ct.fields Fs hF
  have h0 := (h.ct.lev h.ty hl).2
  have hle : E.Le E₁ := h.ty.le
  have h1 := (h.prj Fs j B hF (hf ▸ hB)).instL h.ty.sig₁.closed h.ty.sig₁.lev hl.1 hl.2 hl.2 .rfl (hl.le hle).3 (CtxOK.mono hle h0.ctx) fun i A hA => ⟨(h0.var i A hA).1.mono hle, (h0.var i A hA).2.mono hle⟩
  have h2 := h.ty.cl.sub h1 hs
  have hj : j < U.length := (List.getElem?_eq_some_iff.1 hu).1
  have e1 : ((Term.proj C.T.name j (apps (.const C.name (Level.params C.T.univs)) (vars C.tele.length 0))).instL ls).subst (pushes .var (Ds ++ U)) = .proj C.T.name j (apps (.const C.name ls) (Ds ++ U)) := by
    show Term.proj _ _ (((apps _ _).instL ls).subst _) = _
    rw [instL_apps, vars_instL, subst_apps, ← hD, vars_pushes]
    exact congrArg (fun us => Term.proj C.T.name j (apps (.const C.name us) (Ds ++ U))) (params_inst hl.1)
  have e2 : ((Term.var (Fs.length - 1 - j)).instL ls).subst (pushes .var (Ds ++ U)) = u := by
    show pushes _ _ _ = _
    rw [pushes_append, ← hf, ← hU]; exact pushes_at hu
  have e3 : ((B.shift (Fs.length - j) 0).instL ls).subst (pushes .var (Ds ++ U)) = (B.instL ls).subst (pushes .var (Ds ++ U.take j)) := by
    rw [instL_shift, shift0_subst, pushes_append]
    congr 1; funext i
    rw [pushes_append, ← hf, ← hU]; exact pushes_drop (by omega)
  rwa [e1, e2, e3] at h2
end

section
variable {E₀ E E₂ E₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD} {r : RuleD} {ls : List Level} {K : Itp}
variable (h : RuleAt R r ls v E₀.M E E₂ E₃ E₁ n) (hS : Closed E₁ S) {PX UX : List D} {P U : List Term} (hPX : PX.length = R.pre.length) (hUX : UX.length = r.F.length)
  (hP : P.length = R.pre.length) (hU : U.length = r.F.length)
  (hρ : EnvOK S K (litV S K v) v ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) (pushes (fun _ => bot) (PX ++ UX)) (pushes .var (P ++ U)) (pushes .var (P ++ U)))
include h hS hP hU hρ

/-- The type of a field in the rule is the type in the constructor. -/
theorem RuleAt.fld_eq {i : Nat} {A B : Term} (hA : r.F[i]? = some A) (hB : r.C.fields[i]? = some B) (hD : R.Ds.length = r.C.T.params.length) :
    ∃ l, S.Eq ((A.instL ls).subst (pushes (pushes .var P) (U.take i)))
      ((B.instL (R.lv ls)).subst (pushes .var (((R.Ds.map (·.instL ls)).map (·.subst (pushes .var P))) ++ U.take i))) (.sort l) := by
  obtain ⟨hb, l, h1⟩ := h.fld i A B hA hB
  have hi : i < r.F.length := (List.getElem?_eq_some_iff.1 hA).1
  have hs := SubE.entry (Δ := Tele.instL r.F ls) hρ.1 (j := i) (by simp; omega)
  have e : (fun j => pushes Term.var (P ++ U) (j + ((Tele.instL r.F ls).length - i))) = pushes (pushes .var P) (U.take i) := funext fun j => by
    rw [pushes_append, show (Tele.instL r.F ls).length = U.length by simp [hU]]; exact pushes_drop (by omega)
  rw [e, show (Tele.instL r.F ls).take i = Tele.instL (r.F.take i) ls from (List.map_take ..).symm] at hs
  have h2 := hS.sub h1 hs
  refine ⟨l, ?_⟩
  rw [subst_subst] at h2
  have hUi : (U.take i).length = i := by simp; omega
  have e2 : ((R.Ds.map (·.instL ls)).map (·.shift i 0) ++ vars i 0).map (·.subst (pushes (pushes .var P) (U.take i))) = ((R.Ds.map (·.instL ls)).map (·.subst (pushes .var P))) ++ U.take i := by
    rw [List.map_append]
    congr 1
    · rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      show (t.shift i 0).subst _ = _
      rw [shift0_subst]; congr 1; funext j
      have := pushes_add (σ := pushes Term.var P) (as := U.take i) (i := j)
      rwa [hUi] at this
    · exact vars_last (σ := .var) (as := P) (fun j => by rw [pushes_append]; rfl) hUi
  rwa [Below.congr (below_instL.2 hb) (τ := pushes .var (((R.Ds.map (·.instL ls)).map (·.subst (pushes .var P))) ++ U.take i)) fun j hj => by
    have h3 := congrFun (pushes_map (as := (R.Ds.map (·.instL ls)).map (·.shift i 0) ++ vars i 0) (f := fun t : Term => t.subst (pushes (pushes .var P) (U.take i))) (σ := .var)) j
    refine Eq.trans h3 ?_
    rw [e2]
    exact pushes_base (by simp [hUi, hD]; omega)] at h2

variable (hR : RecOK E₂ E₃ E₁ S v R) (hE₂ : SigOK E₂) (hE₃ : SigOK E₃) (hE₁ : SigOK E₁) (h₂₃ : E₂.Le E₃) (h₃₁ : E₃.Le E₁) (hr : r ∈ R.rules)
  (hT : r.C.T = R.T) (hn : r.F.length = r.C.fields.length) (hD : R.Ds.length = r.C.T.params.length) (hx : r.cidx.length = R.idx.length)
  (hc : CtS E E₁ E₃ S v K r.C) (hl : LvOK E₂ n (R.dc S v).const ls) (hV : DVal S v K (R.dc S v)) (hm : (R.dc S v).const ∈ E₃.consts)
include hPX hUX hR hE₂ hE₃ hE₁ h₂₃ h₃₁ hr hT hn hD hx hc hl hV hm

theorem RuleAt.iota : val S K (litV S K v) v (apps (.const R.name ls) (r.rargsL R ls)) (pushes (fun _ => bot) (PX ++ UX)) (pushes .var (P ++ U)) =
    val S K (litV S K v) v (r.b.instL ls) (pushes (fun _ => bot) (PX ++ UX)) (pushes .var (P ++ U)) := by
  have hS₃ : Closed E₃ S := hS.mono h₃₁
  have hI := hc.ok
  generalize hρ' : pushes (fun _ => (bot : D)) (PX ++ UX) = ρ' at *
  generalize hσ' : pushes Term.var (P ++ U) = σ' at *
  have a1 : (vars R.pre.length r.F.length).map (fun t => val S K (litV S K v) v t ρ' σ') = PX := vars_map (σ := fun _ => bot) (bs := UX) (fun i => by rw [hρ']; rfl) hPX hUX
  have a2 : (vars R.pre.length r.F.length).map (·.subst σ') = P := vars_map (σ := .var) (bs := U) (fun i => by rw [hσ']; rfl) hP hU
  have a3 : (vars r.F.length 0).map (fun t => val S K (litV S K v) v t ρ' σ') = UX := vars_last (σ := fun _ => bot) (as := PX) (fun i => by rw [hρ']; rfl) hUX
  have a4 : (vars r.F.length 0).map (·.subst σ') = U := vars_last (σ := .var) (as := P) (fun i => by rw [hσ']; rfl) hU
  have o1 : (fun i => ρ' (i + r.F.length)) = pushes (fun _ => bot) PX := funext fun i => by rw [← hρ', pushes_append, ← hUX]; exact pushes_add
  have o2 : (fun i => σ' (i + r.F.length)) = pushes .var P := funext fun i => by rw [← hσ', pushes_append, ← hU]; exact pushes_add
  obtain ⟨Dσ, hDσ⟩ : ∃ Dσ, Dσ = (R.Ds.map (·.instL ls)).map (·.subst (pushes .var P)) := ⟨_, rfl⟩
  obtain ⟨DX, hDX⟩ : ∃ DX, DX = (R.Ds.map (·.instL ls)).map (fun t => val S K (litV S K v) v t (pushes (fun _ => bot) PX) (pushes .var P)) := ⟨_, rfl⟩
  have c1 : (r.cargsL R ls).map (fun t => val S K (litV S K v) v t ρ' σ') = DX ++ UX := by
    rw [RuleD.cargsL, List.map_append, a3, hDX, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    show val S K (litV S K v) v (t.shift _ 0) ρ' σ' = _
    rw [val_shift0, o1, o2]
  have c2 : (r.cargsL R ls).map (·.subst σ') = Dσ ++ U := by
    rw [RuleD.cargsL, List.map_append, a4, hDσ, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    show (t.shift _ 0).subst σ' = _
    rw [shift0_subst, o2]
  have hDl : Dσ.length = r.C.T.params.length := by rw [hDσ]; simp [hD]
  have hDXl : DX.length = r.C.T.params.length := by rw [hDX]; simp [hD]
  have hUt : U.length = r.C.fields.length := hU.trans hn
  have hUXt : UX.length = r.C.fields.length := hUX.trans hn
  obtain ⟨τ, hcon⟩ := h.con
  have hcon := hcon.mono h₂₃
  have hval := hc.val h.lsT hcon hρ
  have henv := hc.env h.lsT hcon hρ
  rw [c1, c2] at hval henv
  generalize hM : val S K (litV S K v) v (apps (.const r.C.name (R.lv ls)) (r.cargsL R ls)) ρ' σ' = m at hval
  have hMs : (apps (.const r.C.name (R.lv ls)) (r.cargsL R ls)).subst σ' = apps (.const r.C.name (R.lv ls)) (Dσ ++ U) := by rw [subst_apps, c2]; rfl
  obtain ⟨IX, hIX⟩ : ∃ IX, IX = (r.cidx.map (·.instL ls)).map (fun t => val S K (litV S K v) v t ρ' σ') := ⟨_, rfl⟩
  obtain ⟨Iσ, hIσ⟩ : ∃ Iσ, Iσ = (r.cidx.map (·.instL ls)).map (·.subst σ') := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = apps (.const r.C.name (R.lv ls)) (Dσ ++ U) := ⟨_, rfl⟩
  have r1 : (r.rargsL R ls).map (fun t => val S K (litV S K v) v t ρ' σ') = PX ++ (IX ++ [m]) := by
    rw [RuleD.rargsL, List.map_append, List.map_append, a1, hIX, List.map_cons, hM]; rfl
  have r2 : (r.rargsL R ls).map (·.subst σ') = P ++ (Iσ ++ [s]) := by
    rw [RuleD.rargsL, List.map_append, List.map_append, a2, hIσ, List.map_cons, hMs, hs]; rfl
  have hIXl : (IX ++ [m]).length = R.idx.length + 1 := by rw [hIX]; simp [hx]
  have hIσl : (Iσ ++ [s]).length = R.idx.length + 1 := by rw [hIσ]; simp [hx]
  have htl : R.tele.length = R.pre.length + (R.idx.length + 1) := by simp [RecD.tele]
  obtain ⟨τ', hargs⟩ := h.args
  have htel := ((hR.tel.mono (h₂₃.at (Nat.le_refl _))).instL hE₃.closed hE₃.lev hl.1 hl.2 hl.2 .rfl (hl.3.mono h₂₃.bud) .nil).1.tel
  obtain ⟨h1, h2, h3, h4⟩ := hargs.good₀ hS₃ hI hE₃.closed htel hρ
  have hd := hR.dcok hE₂ hE₃ hE₁ h₂₃ h₃₁ hS (P := fun K => IOK E₃ S K (litV S K v) v) (fun _ h => h)
  obtain ⟨h5, h6⟩ := hV.app hd hI hE₃ hS₃ hI hm h₂₃ hl h2 (by show _ = R.tele.length; simpa using h1) h3
  have h4' : ret S K (litV S K v) v (Tele.instL (R.dc S v).tele ls) (fun _ => bot) .var ((r.rargsL R ls).map fun b => (val S K (litV S K v) v b ρ' σ', b.subst σ')) = _ := h4
  rw [h4', r1, r2] at h5 h6
  rw [List.map_map, show ((fun x : D × Term => x.2) ∘ fun b => (val S K (litV S K v) v b ρ' σ', b.subst σ')) = fun b => b.subst σ' from rfl, r2] at h6
  rw [val_apps]
  refine Eq.trans h6 ?_
  have h5 : EnvOK S K (litV S K v) v (Tele.instL R.tele ls).reverse (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) (pushes .var (P ++ (Iσ ++ [s]))) (pushes .var (P ++ (Iσ ++ [s]))) := h5
  have hbR : Below R.tele.length (R.res.instL ls) := by
    obtain ⟨_, h⟩ := hR.res
    have := (h.free hE₂.closed.at).1
    rw [List.append_nil, List.length_reverse] at this
    exact below_instL.2 this
  have t1 : val S K (litV S K v) v ((R.res.instL ls).subst (pushes .var (r.rargsL R ls))) ρ' σ' =
      val S K (litV S K v) v (R.res.instL ls) (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) (pushes .var (P ++ (Iσ ++ [s]))) := by
    rw [val_subst]
    refine val_below hbR (fun i hi => ?_) fun i hi => ?_
    · refine (congrFun (pushes_map (as := r.rargsL R ls) (f := fun t => val S K (litV S K v) v t ρ' σ') (σ := .var)) i).trans ?_
      rw [r1]; exact pushes_base (by rw [List.length_append, hIXl, hPX]; omega)
    · refine (congrFun (pushes_map (as := r.rargsL R ls) (f := fun t : Term => t.subst σ') (σ := .var)) i).trans ?_
      rw [r2]; exact pushes_base (by rw [List.length_append, hIσl, hP]; omega)
  have t2 : ((R.res.instL ls).subst (pushes .var (r.rargsL R ls))).subst σ' = (R.res.instL ls).subst (pushes .var (P ++ (Iσ ++ [s]))) := by
    rw [subst_subst]
    refine Below.congr hbR fun i hi => ?_
    refine (congrFun (pushes_map (as := r.rargsL R ls) (f := fun t : Term => t.subst σ') (σ := .var)) i).trans ?_
    rw [r2]; exact pushes_base (by rw [List.length_append, hIσl, hP]; omega)
  have sb := (sound hS₃ hI hE₃.closed h.b hρ).ret
  have sr := (sound hS₃ hI hE₃.closed h.res hρ).ret
  have se := hS.sub h.eqn hρ.1
  rw [t1, t2] at sb
  rw [t1] at sr
  rw [t2, subst_apps, r2] at se
  have hcl : S.cls ((R.res.instL ls).subst (pushes .var (P ++ (Iσ ++ [s])))) (apps (.const R.name ls) (P ++ (Iσ ++ [s]))) = S.cls ((R.res.instL ls).subst (pushes .var (P ++ (Iσ ++ [s])))) ((r.b.instL ls).subst σ') := Sys.cls_eq se
  show Inj.R S.ops (val S K (litV S K v) v (R.res.instL ls) (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) (pushes .var (P ++ (Iσ ++ [s]))))
    (R.body S v K ls (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) (pushes .var (P ++ (Iσ ++ [s]))))
    (S.cls ((R.res.instL ls).subst (pushes .var (P ++ (Iσ ++ [s])))) (apps (.const R.name ls) (P ++ (Iσ ++ [s])))) = _
  by_cases h0 : (R.ml.inst ls).eval v = 0
  · simp only [val, R_srtC, h0] at sr
    rw [R_prop (lev_ok sr)] at sb ⊢
    exact sb
  · suffices hb : R.body S v K ls (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) (pushes .var (P ++ (Iσ ++ [s]))) = val S K (litV S K v) v (r.b.instL ls) ρ' σ' by
      rw [hb, hcl]; exact sb
    have o3 : R.out (pushes (fun _ => (bot : D)) (PX ++ (IX ++ [m]))) = pushes (fun _ => bot) PX := funext fun i => by
      show pushes _ _ (i + (R.idx.length + 1)) = _
      rw [pushes_append, ← hIXl]; exact pushes_add
    have o4 : R.out (pushes Term.var (P ++ (Iσ ++ [s]))) = pushes .var P := funext fun i => by
      show pushes _ _ (i + (R.idx.length + 1)) = _
      rw [pushes_append, ← hIσl]; exact pushes_add
    have o5 : pushes (fun _ => (bot : D)) (PX ++ (IX ++ [m])) 0 = m := by rw [← List.append_assoc, pushes_concat]; rfl
    have o6 : pushes Term.var (P ++ (Iσ ++ [s])) 0 = s := by rw [← List.append_assoc, pushes_concat]; rfl
    have hixv {i j : Nat} (hj : r.pos i = some j) (hi : i < r.F.length) : pushes (fun _ => (bot : D)) (PX ++ (IX ++ [m])) (R.idx.length - j) = UX[i]'(by omega) ∧
        pushes Term.var (P ++ (Iσ ++ [s])) (R.idx.length - j) = U[i]'(by omega) := by
      have h7 := r.pos_some hj
      constructor
      · refine pushes_mid ?_ (by rw [hIX]; simp [hx])
        rw [hIX, List.getElem?_map, List.getElem?_map, h7]
        refine congrArg some ?_
        show ρ' (r.F.length - 1 - i) = _
        rw [← hρ', pushes_append, ← hUX]; exact pushes_at (List.getElem?_eq_getElem _)
      · refine pushes_mid ?_ (by rw [hIσ]; simp [hx])
        rw [hIσ, List.getElem?_map, List.getElem?_map, h7]
        refine congrArg some ?_
        show σ' (r.F.length - 1 - i) = _
        rw [← hσ', pushes_append, ← hU]; exact pushes_at (List.getElem?_eq_getElem _)
    have hfl : R.flds E₀.M v r ls (pushes (fun _ => bot) (PX ++ (IX ++ [m]))) = UX := by
      unfold RecD.flds
      split
      · rename_i hk
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < r.F.length
        · rw [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (by omega)]
          refine congrArg some ?_
          cases hj : r.pos i with
          | some j => simp only [RecD.ix, hj, Option.map_some]; exact (hixv hj hi).1
          | none =>
            simp only [RecD.ix, hj, Option.map_none]
            have hA : r.F[i]? = some r.F[i] := List.getElem?_eq_getElem hi
            have h7 := hR.prf ls ⟨hl.1, hl.2, hl.3⟩ h0 hk.1 hk.2 r hr i _ hA hj
            have h8e := hρ
            rw [← hρ', ← hσ', pushes_append, pushes_append] at h8e
            have h8 := h8e.arg (by simp [hUX]) (by simp [hU]) (j := i) (A := (r.F[i]).instL ls) (by simp [Tele.instL, hA]) (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
            have hen : EnvOK S K (litV S K v) v ((Tele.instL (r.F.take i) ls).reverse ++ (Tele.instL R.pre ls).reverse) (pushes (pushes (fun _ => bot) PX) (UX.take i)) (pushes (pushes .var P) (U.take i)) (pushes (pushes .var P) (U.take i)) := by
              have h7 : EnvOK S K (litV S K v) v ((Tele.instL (r.F.drop i) ls).reverse ++ ((Tele.instL (r.F.take i) ls).reverse ++ (Tele.instL R.pre ls).reverse)) ρ' σ' σ' := by
                rw [← List.append_assoc, ← List.reverse_append, ← show Tele.instL r.F ls = Tele.instL (r.F.take i) ls ++ Tele.instL (r.F.drop i) ls by
                  simp only [Tele.instL]; rw [← List.map_append, List.take_append_drop]]
                exact hρ
              have h7 := h7.drop
              rw [show (Tele.instL (r.F.drop i) ls).reverse.length = r.F.length - i by simp] at h7
              rwa [show (fun j => ρ' (j + (r.F.length - i))) = pushes (pushes (fun _ => bot) PX) (UX.take i) from funext fun j => by
                  rw [← hρ', pushes_append, ← hUX]; exact pushes_drop (by omega),
                show (fun j => σ' (j + (r.F.length - i))) = pushes (pushes .var P) (U.take i) from funext fun j => by
                  rw [← hσ', pushes_append, ← hU]; exact pushes_drop (by omega)] at h7
            have h9 := (sound (hS.mono (h₂₃.trans h₃₁)) (hI.mono h₂₃) hE₂.closed h7 hen).ret
            have h9 : Inj.R S.ops (val S K (litV S K v) v (.sort .zero) (pushes (pushes (fun _ => bot) PX) (UX.take i)) (pushes (pushes .var P) (U.take i))) _ _ = _ := h9
            simp only [val, R_srtC, Level.eval] at h9
            have h8 := h8.2
            rw [R_prop (lev_ok h9)] at h8
            exact h8
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      rename_i hnk
      rw [o5]
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < r.F.length
      · have hi' : i < UX.length := by omega
        have e : pushes (fun _ => (bot : D)) (DX ++ UX) (r.C.fields.length - 1 - i) = UX[i] := by
          rw [pushes_append, ← hUXt]; exact pushes_at (List.getElem?_eq_getElem hi')
        rw [List.getElem?_eq_getElem hi', flds', List.getElem?_map, List.getElem?_range hi]
        refine congrArg some ?_
        rw [hval, ← e]
        unfold CtD.body
        split
        · rename_i hk
          cases hF : r.C.T.fields with
          | none =>
            exact absurd ⟨by rw [← hT, hk]; exact nofun, hT ▸ hF⟩ hnk
          | some Fs =>
            have hz : (r.C.T.level.inst (R.lv ls)).eval v = 0 := by
              unfold TyD.kind at hk
              split at hk
              · assumption
              · split at hk <;> cases hk
            have hf := (hc.ct.fields Fs hF).1
            have := hc.fld_bot h.lsT hz hF henv (i := i) (by rw [← hf]; omega)
            rw [hf, this]; rfl
        · exact fldC_vals (by omega)
        · refine Eq.trans (D.ext fun t => ?_) (fldC_vals (C := r.C) (ρ := pushes (fun _ => bot) (DX ++ UX)) (i := i) (by omega))
          constructor
          · rintro (h | h | ⟨_, _, _, h⟩)
            · cases h
            · exact h
            · cases h
          · exact fun h => .inr (.inl h)
      · rw [List.getElem?_eq_none (by simp only [flds', List.length_map, List.length_range]; omega), List.getElem?_eq_none (by omega)]
    have hret : ret S K (litV S K v) v (Tele.instL r.F ls) (pushes (fun _ => bot) PX) (pushes .var P) (UX.zip U) = (ρ', σ') := by
      have h7 := hρ
      rw [← hρ', ← hσ', pushes_append, pushes_append] at h7
      have := h7.ret_fix (by simp [hUX]) (by simp [hU])
      rw [this, ← hρ', ← hσ', pushes_append, pushes_append]
    have hsP : SubE S (Tele.instL R.pre ls).reverse (pushes .var P) (pushes .var P) := by
      have := hρ.1.drop
      simp only [List.length_reverse, Tele.instL, List.length_map, o2] at this
      exact this
    have hUg {i : Nat} {A u : Term} (hA : r.F[i]? = some A) (hu : U[i]? = some u) : S.Eq u u ((A.instL ls).subst (pushes (pushes .var P) (U.take i))) := by
      have h7 := hρ.1
      rw [← hσ', pushes_append] at h7
      exact h7.arg (by simp [hU]) (by simp [hA]) hu
    have hfe {i : Nat} {A B : Term} (hA : r.F[i]? = some A) (hB : r.C.fields[i]? = some B) : ∃ l, S.Eq ((A.instL ls).subst (pushes (pushes .var P) (U.take i)))
        ((B.instL (R.lv ls)).subst (pushes .var (Dσ ++ U.take i))) (.sort l) := hDσ ▸ h.fld_eq (K := K) (PX := PX) (UX := UX) hS hP hU (by rw [hρ', hσ']; exact hρ) hA hB hD
    by_cases hk : R.T.kind v E₀.M (R.lv ls) = .data
    · have hsel : R.Sel S v r ls (pushes (fun _ => bot) (PX ++ (IX ++ [m])) 0) (pushes .var (P ++ (Iσ ++ [s]))) U := by
        unfold RecD.Sel
        rw [ite_eq_left hk, o4, o5, hval]
        have hk' : r.C.T.kind v E₀.M (R.lv ls) = .data := hT ▸ hk
        refine ⟨by simp [CtD.body, hk'], hU, fun i A u hA hu => ⟨hUg hA hu, ?_⟩⟩
        have hi := (List.getElem?_eq_some_iff.1 hA).1
        have hB : r.C.fields[i]? = some (r.C.fields[i]'(by omega)) := List.getElem?_eq_getElem _
        obtain ⟨l, hq⟩ := hfe hA hB
        simp only [CtD.body, hk']
        refine .inr (.inr ⟨i, _, hB, congrArg (Tok.fldLab i) ?_⟩)
        rw [Sys.cls_conv hq, CtD.lab]
        have e1 : (fun j => pushes Term.var (Dσ ++ U) (j + (r.C.fields.length - i))) = pushes .var (Dσ ++ U.take i) := funext fun j => by
          rw [pushes_append, pushes_append, ← hUt]; exact pushes_drop (by omega)
        have e2 : pushes Term.var (Dσ ++ U) (r.C.fields.length - 1 - i) = u := by rw [pushes_append, ← hUt]; exact pushes_at hu
        rw [e1, e2]
      have := hR.body_at hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hI h5 h0 hr hsel
      rw [o3, o4, hfl, hret] at this
      exact this
    by_cases hkf : R.T.fields = none
    · have hsel : R.Sel S v r ls (pushes (fun _ => bot) (PX ++ (IX ++ [m])) 0) (pushes .var (P ++ (Iσ ++ [s]))) U := by
        unfold RecD.Sel
        rw [ite_eq_right hk, ite_eq_left hkf, o4]
        refine ⟨hU, fun i A u hA hu => ⟨hUg hA hu, fun k hk' => ?_⟩⟩
        have hi := (List.getElem?_eq_some_iff.1 hA).1
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hk'
        obtain ⟨B, hB, _⟩ := hR.ix_get hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hr hk'
        have hu' : U[i]'(by omega) = u := (List.getElem?_eq_some_iff.1 hu).2
        rw [(hixv hj hi).2, hu']
        refine ⟨hUg hA hu, ?_⟩
        have hlt : R.idx.length - j < R.tele.length := by omega
        have hBb : Below (R.tele.length - 1 - (R.idx.length - j)) (B.instL ls) := below_instL.2 (hR.tel.below hE₂.closed.at (by rw [← List.getElem?_reverse hlt]; exact hB))
        have e1 : ((A.instL ls).shift (r.F.length - i) 0).subst σ' = (A.instL ls).subst (pushes (pushes .var P) (U.take i)) := by
          rw [shift0_subst]; congr 1; funext t
          rw [← hσ', pushes_append, ← hU]; exact pushes_drop (by omega)
        have hj1 := (List.getElem?_eq_some_iff.1 (r.pos_some hj)).1
        have hB' : (Tele.instL R.tele ls)[R.pre.length + j]? = some (B.instL ls) := by
          rw [List.getElem?_reverse hlt, show R.tele.length - 1 - (R.idx.length - j) = R.pre.length + j by omega] at hB
          simp [Tele.instL, hB]
        have hb' : (r.rargsL R ls)[R.pre.length + j]? = some (.var (r.F.length - 1 - i)) := by
          rw [RuleD.rargsL, List.getElem?_append_right (by simp [vars]), show R.pre.length + j - (vars R.pre.length r.F.length).length = j by simp [vars],
            List.getElem?_append_left (by simpa using hj1), List.getElem?_map, r.pos_some hj]; rfl
        obtain ⟨A', hA', h8⟩ := (var_same hS₃ (hargs.get hB' hb') hρ.1).1 _ rfl
        have hAF : A' = A.instL ls := by
          have h9 : ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse)[r.F.length - 1 - i]? = some (A.instL ls) := by
            rw [List.getElem?_append_left (by simp [Tele.instL]; omega), List.getElem?_reverse (by simp [Tele.instL]; omega)]
            simp only [Tele.instL, List.length_map, List.getElem?_map]
            rw [show r.F.length - 1 - (r.F.length - 1 - i) = i by omega, hA]; rfl
          exact Option.some.inj (hA'.symm.trans h9)
        have e2 : ((B.instL ls).subst (pushes τ' ((r.rargsL R ls).take (R.pre.length + j)))).subst σ' = R.argTy ls (R.idx.length - j) (pushes .var (P ++ (Iσ ++ [s]))) := by
          have hrl : (P ++ (Iσ ++ [s])).length = R.pre.length + (R.idx.length + 1) := by rw [List.length_append, hIσl, hP]
          unfold RecD.argTy
          rw [hB, Option.getD_some, subst_subst, shift0_subst]
          refine Below.congr hBb fun t ht => ?_
          refine (congrFun (pushes_map (as := (r.rargsL R ls).take (R.pre.length + j)) (f := fun t : Term => t.subst σ') (σ := τ')) _).trans ?_
          rw [List.map_take, r2, show t + (R.idx.length - j + 1) = t + ((P ++ (Iσ ++ [s])).length - (R.pre.length + j)) by omega, pushes_drop (by omega)]
          exact pushes_base (by rw [List.length_take]; omega)
        subst hAF
        rw [show r.F.length - 1 - i + 1 = r.F.length - i by omega, e1, e2] at h8
        exact h8
      have := hR.body_at hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hI h5 h0 hr hsel
      rw [o3, o4, hfl, hret] at this
      exact this
    · have hsel : R.Sel S v r ls (pushes (fun _ => bot) (PX ++ (IX ++ [m])) 0) (pushes .var (P ++ (Iσ ++ [s]))) (prjs R.T.name s r.F.length) := by
        unfold RecD.Sel
        rw [ite_eq_right hk, ite_eq_right hkf, o6]
      have hg : Good2 S (Tele.instL r.F ls) (R.out (pushes .var (P ++ (Iσ ++ [s])))) (R.out (pushes .var (P ++ (Iσ ++ [s])))) U (prjs R.T.name s r.F.length) := by
        rw [o4]
        refine hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hr hsP hU (by simp [prjs]) fun i A u w hA hu hw _ => ?_
        obtain ⟨hi, rfl⟩ := prjs_get hw
        have hB : r.C.fields[i]? = some (r.C.fields[i]'(by omega)) := List.getElem?_eq_getElem _
        obtain ⟨l, hq⟩ := hfe hA hB
        cases hF : r.C.T.fields with
        | none => exact absurd (hT ▸ hF) hkf
        | some Fs =>
          have h7 := hc.prj_arg h.lsT hF hUt henv.1 (by rw [List.length_append, hDl, hUt]; simp [CtD.tele]) hB hu
          rw [hT, ← hs] at h7
          exact S.conv (S.symm h7) (S.symm hq)
      have h8 := hR.body_at hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hI h5 h0 hr hsel
      have h9 := (hR.rhs_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI h5 hr hg).1
      refine h8.trans (h9.symm.trans ?_)
      simp only [o3, o4, hfl, hret]
end

section
variable {E₀ E E₂ E₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD} {r : RuleD} {K : Itp}

/-- The equation of a rule holds for the values. -/
theorem RuleOK.eqnC (h : RuleOK E₂ E₃ E₁ E₀.M v R r) (hR : RecOK E₂ E₃ E₁ S v R) (hE : SigOK E) (hE₂ : SigOK E₂) (hE₃ : SigOK E₃) (hE₁ : SigOK E₁) (h₂₃ : E₂.Le E₃) (h₃₁ : E₃.Le E₁)
    (hS : Closed E₁ S) (hc : CtS E E₁ E₃ S v K r.C) (hV : DVal S v K (R.dc S v)) (hm : (R.dc S v).const ∈ E₃.consts) (hM : E₂.M = E₃.M) : EqnC E₃ S v K (litV S K v) (r.eqn R) := by
  have hΘ : IsTel (E₂.at (E₂.H.c R.name)) R.univs [] (R.pre ++ r.F) := IsTel.append.2 ⟨(IsTel.append.1 hR.tel).1, by simpa using hR.F r h.mem⟩
  refine EqnC.lams (hS.mono h₃₁) hc.ok hE₃ rfl rfl (fun j hj => h.hq j (h₃₁.ht ▸ hj)) (hΘ.mono (h₂₃.at (Nat.le_refl _))) fun ls hlen hsc hf _ ρ σ hρ => ?_
  have hl : LvOK E₂ n (R.dc S v).const ls := ⟨hlen, hsc, hM ▸ hf⟩
  have ha := h.at hR hc.ct hE hE₂ hE₃ hE₁ h₂₃ h₃₁ hS (hc.le.ht.trans h₂₃.ht.symm) (hM.trans hc.bud) hl
  have hlen' : (Tele.instL (R.pre ++ r.F) ls).length = R.pre.length + r.F.length := by simp
  have hi {α : Type} (d f : Nat → α) (i : Nat) (hi : i < R.pre.length + r.F.length) :
      f i = pushes d ((List.range R.pre.length).reverse.map (fun j => f (j + r.F.length)) ++ (List.range r.F.length).reverse.map f) i := by
    rw [pushes_append]
    by_cases h : i < r.F.length
    · exact (range_get h).symm
    · have e := pushes_add (σ := pushes d ((List.range R.pre.length).reverse.map fun j => f (j + r.F.length))) (as := (List.range r.F.length).reverse.map f) (i := i - r.F.length)
      rw [show ((List.range r.F.length).reverse.map f).length = r.F.length by simp, show i - r.F.length + r.F.length = i by omega] at e
      rw [e, range_get (by omega)]
      exact congrArg f (by omega)
  have hρ' := hρ.congr hE₂.closed (hΘ.instL hE₂.closed hE₂.lev hl.1 hl.2 hl.2 .rfl hl.3 .nil).1.tel (fun i h => hi (fun _ => bot) ρ i (hlen' ▸ h)) fun i h => hi .var σ i (hlen' ▸ h)
  rw [show (Tele.instL (R.pre ++ r.F) ls).reverse = (Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse by simp [Tele.instL]] at hρ'
  have h1 := ha.iota hS (by simp) (by simp) (by simp) (by simp) hρ' hR hE₂ hE₃ hE₁ h₂₃ h₃₁ h.mem h.T h.len (h.T ▸ h.Dlen) h.clen hc hl hV hm
  have hf := ha.eqn.free hE₁.closed
  have hk : ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse).length = R.pre.length + r.F.length := by simp; omega
  rw [hk] at hf
  have e : (apps (.const R.name (Level.params R.univs)) (r.rargs R)).instL ls = apps (.const R.name ls) (r.rargsL R ls) := by
    rw [instL_apps, rargs_instL]; exact congrArg (fun us => apps (.const R.name us) (r.rargsL R ls)) (params_inst hlen)
  rw [e, val_below hf.1 (hi (fun _ => bot) ρ) (hi .var σ), val_below hf.2.1 (hi (fun _ => bot) ρ) (hi .var σ)]
  exact h1
end
end Inj

