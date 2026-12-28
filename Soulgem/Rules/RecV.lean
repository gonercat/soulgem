module

public import Soulgem.Rules.Eqs

/-! Values of recursors. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- The rule of a recursor for the constructor `C`: its fields and the right side, over the prefix. -/
structure RuleD where
  C : CtD
  F : Tele
  b : Term
  cidx : List Term

open Classical in
/-- The index of the result in which the field `i` stands. -/
noncomputable def RuleD.pos (r : RuleD) (i : Nat) : Option Nat :=
  if h : ∃ j, r.cidx[j]? = some (.var (r.F.length - 1 - i)) then some h.choose else none

theorem RuleD.pos_some {r : RuleD} {i j : Nat} (h : r.pos i = some j) : r.cidx[j]? = some (.var (r.F.length - 1 - i)) := by
  unfold RuleD.pos at h
  split at h
  · rename_i h1; cases h; exact h1.choose_spec
  · cases h

/-- A recursor: prefix, indices, the type `T.{lsT} Ds` of the major premise, the level of the motive, the result type and the rules. -/
structure RecD where
  name : Name
  univs : Nat
  pre : Tele
  idx : Tele
  T : TyD
  lsT : List Level
  Ds : List Term
  ml : Level
  res : Term
  rules : List RuleD

/-- `A` and `B` have the same equal elements. -/
def Same {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (A B : Term) : Prop := ∀ a b, S.Eq a b A ↔ S.Eq a b B

theorem Same.of {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {A B : Term} {l : Level} (h : S.Eq A B (.sort l)) : Same S A B :=
  fun _ _ => ⟨fun h1 => S.conv h1 h, fun h1 => S.conv h1 (S.symm h)⟩

theorem Same.symm {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {A B : Term} (h : Same S A B) : Same S B A := fun a b => (h a b).symm
theorem Same.trans {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {A B C : Term} (h : Same S A B) (h' : Same S B C) : Same S A C := fun a b => (h a b).trans (h' a b)

namespace RecD
variable (R : RecD)

def maj : Term := apps (.const R.T.name R.lsT) (R.Ds.map (·.shift R.idx.length 0) ++ vars R.idx.length 0)
def tele : Tele := R.pre ++ (R.idx ++ [R.maj])
def lv (ls : List Level) : List Level := R.lsT.map (·.inst ls)

/-- The arguments before the indices. -/
def out {α : Type} (R : RecD) (ρ : Nat → α) : Nat → α := fun i => ρ (i + (R.idx.length + 1))

section
variable {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (v : Nat → Nat)

/-- The argument that gives the field `i`, for a constructor whose data stand in the indices. -/
noncomputable def ix (r : RuleD) (i : Nat) : Option Nat := (r.pos i).map (R.idx.length - ·)

/-- The type of the argument `m`. -/
def argTy (ls : List Level) (m : Nat) (σ : Nat → Term) : Term := ((((R.tele.reverse[m]?).getD (.sort .zero)).instL ls).shift (m + 1) 0).subst σ

/-- `us` are closing terms of the fields of the element `x`: read off `x`, off the indices, or the projections. -/
def Sel (r : RuleD) (ls : List Level) (x : D) (σ : Nat → Term) (us : List Term) : Prop :=
  if R.T.kind v E₀.M (R.lv ls) = .data then x (.tag r.C.name) ∧ us.length = r.F.length ∧ ∀ (i : Nat) (A u : Term), r.F[i]? = some A → us[i]? = some u →
    S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ x (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u))
  else if R.T.fields = none then us.length = r.F.length ∧ ∀ (i : Nat) (A u : Term), r.F[i]? = some A → us[i]? = some u →
    S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ ∀ m, R.ix r i = some m →
      S.Eq u (σ m) ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ Same S ((A.instL ls).subst (pushes (R.out σ) (us.take i))) (R.argTy ls m σ)
  else us = prjs R.T.name (σ 0) r.F.length

/-- The values of the fields. -/
noncomputable def flds (M : Nat) (v : Nat → Nat) (r : RuleD) (ls : List Level) (ρ : Nat → D) : List D :=
  if R.T.kind v M (R.lv ls) ≠ .data ∧ R.T.fields = none then (List.range r.F.length).map fun i => match R.ix r i with | some m => ρ m | none => bot
  else flds' (ρ 0) r.F.length

noncomputable def body (K : Itp) (ls : List Level) : Bdy := fun ρ σ t => (R.ml.inst ls).eval v ≠ 0 ∧ ∃ r us, r ∈ R.rules ∧ R.Sel S v r ls (ρ 0) σ us ∧
  let e := ret S K (litV S K v) v (Tele.instL r.F ls) (R.out ρ) (R.out σ) ((R.flds E₀.M v r ls ρ).zip us)
  val S K (litV S K v) v (r.b.instL ls) e.1 e.2 t

noncomputable def dc : DC := ⟨R.name, R.univs, R.tele, R.res, fun K ls => R.body S v K ls⟩
end
end RecD

/-- A typed recursor. `E₂` has the types and constructors, `E₃` the recursors too, `E₁` everything. -/
structure RecOK {E₀ : Sig} {n : Nat} (E₂ E₃ E₁ : Sig) (S : Sys E₀ n) (v : Nat → Nat) (R : RecD) : Prop where
  tel : IsTel (E₂.at (E₂.H.c R.name)) R.univs [] R.tele
  res : ∃ l, J (E₂.at (E₂.H.c R.name)) R.univs (R.tele.reverse ++ []) R.res R.res (.sort l)
  F : ∀ r ∈ R.rules, IsTel (E₂.at (E₂.H.c R.name)) R.univs R.pre.reverse r.F
  b : ∀ r ∈ R.rules, ∃ C, J (E₃.at (E₂.H.c R.name)) R.univs (r.F.reverse ++ R.pre.reverse) r.b r.b C
  uniq : ∀ r ∈ R.rules, ∀ r' ∈ R.rules, r.C.name = r'.C.name → r = r'
  one : ∀ ls, (R.ml.inst ls).eval v ≠ 0 → R.T.kind v E₀.M (R.lv ls) ≠ .data → ∀ r ∈ R.rules, ∀ r' ∈ R.rules, r = r'
  prj : ∀ ls, (R.ml.inst ls).eval v ≠ 0 → R.T.kind v E₀.M (R.lv ls) ≠ .data → R.T.fields ≠ none → ∀ r ∈ R.rules,
    Args (E₁.at (E₂.H.c R.name)) R.univs (R.maj :: (R.idx.reverse ++ R.pre.reverse)) (fun i => .var (i + (R.idx.length + 1))) r.F (prjs R.T.name (.var 0) r.F.length) (prjs R.T.name (.var 0) r.F.length)
  prf : ∀ ls, LvOK E₂ n ⟨R.name, R.univs, .sort .zero⟩ ls → (R.ml.inst ls).eval v ≠ 0 → R.T.kind v E₀.M (R.lv ls) ≠ .data → R.T.fields = none → ∀ r ∈ R.rules,
    ∀ i A, r.F[i]? = some A → r.pos i = none → J E₂ n ((Tele.instL (r.F.take i) ls).reverse ++ (Tele.instL R.pre ls).reverse) (A.instL ls) (A.instL ls) (.sort .zero)
  lsc : (∀ l ∈ R.lsT, l.Scoped R.univs) ∧ R.ml.Scoped R.univs

section
variable {E₀ E₂ E₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD}

theorem Good2.sub {Δ : Tele} : ∀ {Γ : Ctx} {σ σ' : Nat → Term} {as bs : List Term} {Δ' : Tele}, Closed E₂ S → TelEq E₂ n Γ Δ Δ' → SubE S Γ σ σ' → Good2 S Δ σ σ' as bs →
    SubE S (Δ.reverse ++ Γ) (pushes σ as) (pushes σ' bs) := by
  induction Δ with
  | nil => intro Γ σ σ' as bs Δ' _ _ h h1; cases as <;> cases bs <;> first | exact h | exact h1.elim
  | cons A Δ ih =>
    intro Γ σ σ' as bs Δ' hS hΔ h h1
    cases Δ' with
    | nil => exact hΔ.elim
    | cons A' Δ' =>
    cases as with
    | nil => exact h1.elim
    | cons a as =>
    cases bs with
    | nil => exact h1.elim
    | cons b bs =>
      obtain ⟨⟨l, hA, _⟩, hΔ⟩ := hΔ
      rw [rev_cons]
      exact ih (σ := push a σ) (σ' := push b σ') hS hΔ (h.snoc (S.trans h1.1 (S.symm h1.1)) (S.conv (S.trans (S.symm h1.1) h1.1) (hS.sub hA h)) h1.1) h1.2

theorem Good2.snoc {Δ : Tele} {A a b : Term} : ∀ {σ σ' : Nat → Term} {as bs : List Term}, Good2 S Δ σ σ' as bs → S.Eq a b (A.subst (pushes σ as)) → Good2 S (Δ ++ [A]) σ σ' (as ++ [a]) (bs ++ [b]) := by
  induction Δ with
  | nil => intro σ σ' as bs h h1; cases as <;> cases bs <;> first | exact ⟨h1, trivial⟩ | exact h.elim
  | cons B Δ ih =>
    intro σ σ' as bs h h1
    cases as <;> cases bs <;> first | exact h.elim | exact ⟨h.1, ih h.2 h1⟩

theorem Good2.take' {Δ : Tele} : ∀ {σ σ' : Nat → Term} {as bs : List Term} (i : Nat), Good2 S Δ σ σ' as bs → Good2 S (Δ.take i) σ σ' (as.take i) (bs.take i) := by
  induction Δ with
  | nil => intro σ σ' as bs i h; cases as <;> cases bs <;> first | (simp only [List.take_nil]; trivial) | exact h.elim
  | cons B Δ ih =>
    intro σ σ' as bs i h
    cases as <;> cases bs <;> first | exact h.elim | skip
    cases i with
    | zero => trivial
    | succ i => exact ⟨h.1, ih i h.2⟩

variable (hR : RecOK E₂ E₃ E₁ S v R) (hE₂ : SigOK E₂) (hE₃ : SigOK E₃) (hE₁ : SigOK E₁) (h₂₃ : E₂.Le E₃) (h₃₁ : E₃.Le E₁) (hS : Closed E₁ S)
include hR hE₂ hE₃ hE₁ h₂₃ h₃₁ hS

section
variable {ls ls' : List Level} (hl : LvOK E₂ n (R.dc S v).const ls) (hl' : LvOK E₂ n (R.dc S v).const ls') (hq : LevelsEquiv ls ls')
include hl hl' hq

theorem RecOK.pre_lev : TelEq E₂ n [] (Tele.instL R.pre ls) (Tele.instL R.pre ls') ∧ LvCtx E₂ n (Tele.instL R.pre ls).reverse R.pre.reverse ls ls' := by
  have := (IsTel.append.1 hR.tel).1.instL hE₂.closed hE₂.lev hl.1 hl.2 hl'.2 hq hl.3 .nil
  simpa using this

theorem RecOK.F_lev {r : RuleD} (hr : r ∈ R.rules) : TelEq E₂ n (Tele.instL R.pre ls).reverse (Tele.instL r.F ls) (Tele.instL r.F ls') ∧
    LvCtx E₂ n ((Tele.instL r.F ls).reverse ++ (Tele.instL R.pre ls).reverse) (r.F.reverse ++ R.pre.reverse) ls ls' :=
  (hR.F r hr).instL hE₂.closed hE₂.lev hl.1 hl.2 hl'.2 hq hl.3 (hR.pre_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq).2

theorem RecOK.kind_eq : R.T.kind v E₀.M (R.lv ls) = R.T.kind v E₀.M (R.lv ls') := TyD.kind_equiv v (LevelsEquiv.inst (us := R.lsT) .rfl hq)

/-- The types of a field over equal closing terms. -/
theorem RecOK.F_eq {r : RuleD} (hr : r ∈ R.rules) {σ σ' : Nat → Term} (hσ : SubE S (Tele.instL R.pre ls).reverse σ σ') {i : Nat} {A : Term} (hA : r.F[i]? = some A) {as bs : List Term}
    (h : Good2 S ((Tele.instL r.F ls).take i) σ σ' as bs) : ∃ l, S.Eq ((A.instL ls).subst (pushes σ as)) ((A.instL ls').subst (pushes σ' bs)) (.sort l) := by
  have h1 := (hR.F_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr).1
  obtain ⟨l, h2⟩ := h1.get (i := i) (A := A.instL ls) (A' := A.instL ls') (by simp [Tele.instL, hA]) (by simp [Tele.instL, hA])
  have hS₂ : Closed E₂ S := hS.mono (h₂₃.trans h₃₁)
  exact ⟨l, hS₂.sub h2 (h.sub hS₂ (h1.take i) hσ)⟩

/-- Pointwise equal closing terms of the fields. -/
theorem RecOK.good2 {r : RuleD} (hr : r ∈ R.rules) {σ σ' : Nat → Term} (hσ : SubE S (Tele.instL R.pre ls).reverse σ σ') {as bs : List Term} (ha : as.length = r.F.length) (hb : bs.length = r.F.length)
    (h : ∀ (i : Nat) (A a b : Term), r.F[i]? = some A → as[i]? = some a → bs[i]? = some b → (∃ l, S.Eq ((A.instL ls).subst (pushes σ (as.take i))) ((A.instL ls').subst (pushes σ' (bs.take i))) (.sort l)) →
      S.Eq a b ((A.instL ls).subst (pushes σ (as.take i)))) : Good2 S (Tele.instL r.F ls) σ σ' as bs := by
  have key : ∀ i, i ≤ r.F.length → Good2 S ((Tele.instL r.F ls).take i) σ σ' (as.take i) (bs.take i) := by
    intro i
    induction i with
    | zero => intro _; trivial
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hA : r.F[i]? = some r.F[i] := List.getElem?_eq_getElem hi
      have ha' : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
      have hb' : bs[i]? = some bs[i] := List.getElem?_eq_getElem (by omega)
      have h2 := h i _ _ _ hA ha' hb' (hR.F_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr hσ hA h1)
      rw [List.take_add_one, List.take_add_one, List.take_add_one, ha', hb', Tele.instL, List.getElem?_map, hA]
      exact h1.snoc h2
  have := key r.F.length (Nat.le_refl _)
  rwa [List.take_of_length_le (by simp), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this

theorem RecOK.flds_lev {r : RuleD} {ρ : Nat → D} : R.flds E₀.M v r ls ρ = R.flds E₀.M v r ls' ρ := by
  unfold RecD.flds; rw [hR.kind_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq]

omit hl hl' hq in
theorem RecOK.ix_get {r : RuleD} (hr : r ∈ R.rules) {i m : Nat} (h : R.ix r i = some m) : ∃ B, R.tele.reverse[m]? = some B ∧ m ≤ R.idx.length := by
  obtain ⟨j, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm : R.idx.length - j < R.tele.reverse.length := by simp [RecD.tele]; omega
  exact ⟨_, List.getElem?_eq_getElem hm, by omega⟩

/-- Equal arguments of equal types. -/
theorem RecOK.arg_eq {σ σ' : Nat → Term} (hρ : SubE S (Tele.instL R.tele ls).reverse σ σ') {m : Nat} {B : Term} (hB : R.tele.reverse[m]? = some B) :
    S.Eq (σ m) (σ' m) (R.argTy ls m σ) ∧ Same S (R.argTy ls m σ) (R.argTy ls' m σ') := by
  have hm : (Tele.instL R.tele ls).reverse[m]? = some (B.instL ls) := by simp only [Tele.instL, ← List.map_reverse, List.getElem?_map, hB]; rfl
  refine ⟨by unfold RecD.argTy; rw [hB]; exact hρ.eq m _ hm, ?_⟩
  have h1 := hR.tel.instL hE₂.closed hE₂.lev hl.1 hl.2 hl'.2 hq hl.3 .nil
  have hS₂ : Closed E₂ S := hS.mono (h₂₃.trans h₃₁)
  have hlt : m < R.tele.length := by simpa using (List.getElem?_eq_some_iff.1 hB).1
  rw [List.getElem?_reverse hlt] at hB
  obtain ⟨l, h2⟩ := h1.1.get (i := R.tele.length - 1 - m) (A := B.instL ls) (A' := B.instL ls') (by simp [Tele.instL, hB]) (by simp [Tele.instL, hB])
  have h3 := SubE.entry (Δ := Tele.instL R.tele ls) (Γ := []) (by rw [List.append_nil]; exact hρ) (j := R.tele.length - 1 - m) (by simp; omega)
  have h4 := hS₂.sub h2 h3
  have e : (Tele.instL R.tele ls).length - (R.tele.length - 1 - m) = m + 1 := by simp; omega
  rw [e] at h4
  unfold RecD.argTy
  rw [List.getElem?_reverse hlt, hB]
  refine .of (l := l) ?_
  rw [Option.getD_some, shift0_subst, shift0_subst]; exact h4

omit hl hl' hq in
/-- Two elements of a proposition are equal. -/
theorem RecOK.irrel {Δ : Ctx} {A u u' : Term} {σ : Nat → Term} (h : J E₂ n Δ A A (.sort .zero)) (hs : SubE S Δ σ σ) (h1 : S.Eq u u (A.subst σ)) (h2 : S.Eq u' u' (A.subst σ)) : S.Eq u u' (A.subst σ) := by
  have hS₂ : Closed E₂ S := hS.mono (h₂₃.trans h₃₁)
  have a1 : J E₂ n (A :: Δ) (A.shift 1 0) (A.shift 1 0) (.sort .zero) := h.weaken hE₂.closed
  have a2 : J E₂ n (A.shift 1 0 :: A :: Δ) (A.shift 2 0) (A.shift 2 0) (.sort .zero) := by
    have := a1.weaken hE₂.closed (B := A.shift 1 0)
    rwa [shift_shift (Nat.le_refl _) (Nat.zero_le _)] at this
  have a3 : J E₂ n (A.shift 1 0 :: A :: Δ) (.var 1) (.var 1) (A.shift 2 0) := .var rfl a2
  have a4 : J E₂ n (A.shift 1 0 :: A :: Δ) (.var 0) (.var 0) (A.shift 2 0) := by
    have := J.var (E := E₂) (n := n) (Γ := A.shift 1 0 :: A :: Δ) (i := 0) (A := A.shift 1 0) (l := .zero) rfl (by rw [shift_shift (Nat.le_refl _) (Nat.zero_le _)]; exact a2)
    rwa [shift_shift (Nat.le_refl _) (Nat.zero_le _)] at this
  have e : (A.shift 1 0).subst (push u σ) = A.subst σ := by rw [shift0_subst]; rfl
  have e2 : (A.shift 2 0).subst (push u' (push u σ)) = A.subst σ := by rw [shift0_subst]; rfl
  have h3 := hS₂.sub (.proofIrrel a2 a3 a4) ((hs.snoc h1 h1 h1).snoc (a := u') (a' := u') (by rw [e]; exact h2) (by rw [e]; exact h2) (by rw [e]; exact h2))
  rw [e2] at h3
  exact h3

variable {ρ : Nat → D} {σ σ' : Nat → Term} {K : Itp} (hI : IOK E₃ S K (litV S K v) v)
  (hρ : EnvOK S K (litV S K v) v (Tele.instL R.tele ls).reverse ρ σ σ')
include hI hρ

theorem RecOK.out_ok : EnvOK S K (litV S K v) v (Tele.instL R.pre ls).reverse (R.out ρ) (R.out σ) (R.out σ') := by
  have h : (Tele.instL R.tele ls).reverse = (Tele.instL (R.idx ++ [R.maj]) ls).reverse ++ (Tele.instL R.pre ls).reverse := by
    simp only [RecD.tele, Tele.instL, List.map_append, List.reverse_append]
  have := (h ▸ hρ).drop
  simp only [Tele.instL, List.length_reverse, List.length_map, List.length_append, List.length_singleton] at this
  exact this

theorem RecOK.maj_coh : Coh (ρ 0) := hρ.coh 0 (R.maj.instL ls) (by simp [RecD.tele, Tele.instL])

theorem RecOK.flds_coh {r : RuleD} (hr : r ∈ R.rules) : (R.flds E₀.M v r ls ρ).length = r.F.length ∧ ∀ x ∈ R.flds E₀.M v r ls ρ, Coh x := by
  unfold RecD.flds
  split
  · refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    split
    · rename_i m hm
      obtain ⟨B, hB, _⟩ := hR.ix_get hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hr hm
      exact hρ.coh m (B.instL ls) (by simp only [Tele.instL, ← List.map_reverse, List.getElem?_map, hB]; rfl)
    · exact nofun
  · refine ⟨by simp [flds'], fun x hx => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact coh_fldC (hR.maj_coh hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ)

/-- Closing terms selected for equal majors are equal. -/
theorem RecOK.sel_good (h0 : (R.ml.inst ls).eval v ≠ 0) {r : RuleD} (hr : r ∈ R.rules) {us us' : List Term} (h : R.Sel S v r ls (ρ 0) σ us)
    (h' : R.Sel S v r ls' (ρ 0) σ' us') : Good2 S (Tele.instL r.F ls) (R.out σ) (R.out σ') us us' := by
  have ho := hR.out_ok hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ
  have hk := hR.kind_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq
  unfold RecD.Sel at h h'
  rw [← hk] at h'
  by_cases hd : R.T.kind v E₀.M (R.lv ls) = .data
  · rw [ite_eq_left hd] at h h'
    refine hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 h.2.1 h'.2.1 fun i A a b hA ha hb ⟨l, he⟩ => ?_
    have h1 := h.2.2 i A a hA ha
    have h2 := h'.2.2 i A b hA hb
    have h3 := hR.maj_coh hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ h1.2 h2.2
    simp only [Co] at h3
    have h3 := h3 trivial
    rw [← Sys.cls_conv he] at h3
    have h4 : S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) b a := h3 ▸ h1.1
    exact h4
  · rw [ite_eq_right hd] at h h'
    by_cases hf : R.T.fields = none
    · rw [ite_eq_left hf] at h h'
      have hs := hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hr ho.1.refl_left h.1 h.1 fun i A a b hA ha hb _ => by cases ha.symm.trans hb; exact (h.2 i A a hA ha).1
      refine hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 h.1 h'.1 fun i A a b hA ha hb ⟨l, he⟩ => ?_
      have h1 := h.2 i A a hA ha
      have h2 := h'.2 i A b hA hb
      cases hx : R.ix r i with
      | some m =>
        obtain ⟨B, hB, _⟩ := hR.ix_get hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hr hx
        have h3 := h1.2 m hx
        have h4 := h2.2 m hx
        exact S.trans h3.1 (S.trans ((h3.2 _ _).2 (hR.arg_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hρ.1 hB).1) (S.conv (S.symm h4.1) (S.symm he)))
      | none =>
        have h4 := hR.prf ls ⟨hl.1, hl.2, hl.3⟩ h0 hd hf r hr i A hA (Option.map_eq_none_iff.1 hx)
        have hF := hR.F_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hr
        have hS₂ : Closed E₂ S := hS.mono (h₂₃.trans h₃₁)
        have hsub := (hs.take' i).sub hS₂ (hF.1.take i) ho.1.refl_left
        rw [show Tele.instL (r.F.take i) ls = (Tele.instL r.F ls).take i from List.map_take ..] at h4
        exact hR.irrel hE₂ hE₃ hE₁ h₂₃ h₃₁ hS h4 hsub h1.1 (S.conv h2.1 (S.symm he))
    rw [ite_eq_right hf] at h h'
    subst h h'
    have h1 := hR.prj ls h0 hd hf r hr
    have hc := (hR.tel.mono ((h₂₃.trans h₃₁).at (Nat.le_refl _))).instL hE₁.closed hE₁.lev hl.1 hl.2 hl'.2 hq (hl.3.mono (h₂₃.trans h₃₁).bud) .nil
    have e : R.tele.reverse ++ [] = R.maj :: (R.idx.reverse ++ R.pre.reverse) := by simp [RecD.tele]
    have key : ∀ {Δ : Tele} {τ : Nat → Term} {bs : List Term}, Args (E₁.at (E₂.H.c R.name)) R.univs (R.maj :: (R.idx.reverse ++ R.pre.reverse)) τ Δ bs bs →
        Good2 S (Tele.instL Δ ls) (fun i => ((τ i).instL ls).subst σ) (fun i => ((τ i).instL ls').subst σ') (bs.map fun b => (b.instL ls).subst σ) (bs.map fun b => (b.instL ls').subst σ') := by
      intro Δ
      induction Δ with
      | nil => intro τ bs h; cases bs with | nil => trivial | cons => exact h.elim
      | cons B Δ ih =>
        intro τ bs h
        cases bs with
        | nil => exact h.elim
        | cons b bs =>
          have h1 := h.1.instL hE₁.closed hE₁.lev hl.1 hl.2 hl'.2 hq (hl.3.mono (h₂₃.trans h₃₁).bud) hc.2.ctx (e ▸ hc.2.var)
          have h2 := hS.sub h1 (by rw [List.append_nil]; exact hρ.1)
          rw [instL_subst, subst_subst] at h2
          have h3 := ih h.2
          refine ⟨h2, ?_⟩
          rw [show (fun i => ((push b τ i).instL ls).subst σ) = push ((b.instL ls).subst σ) fun i => ((τ i).instL ls).subst σ from funext fun i => by cases i <;> rfl,
            show (fun i => ((push b τ i).instL ls').subst σ') = push ((b.instL ls').subst σ') fun i => ((τ i).instL ls').subst σ' from funext fun i => by cases i <;> rfl] at h3
          exact h3
    have h2 := key h1
    simp only [prjs, List.map_map] at h2 ⊢
    exact h2

theorem RecOK.sel_move {r : RuleD} (hr : r ∈ R.rules) : (∃ us, R.Sel S v r ls (ρ 0) σ us) ↔ ∃ us, R.Sel S v r ls' (ρ 0) σ' us := by
  have ho := hR.out_ok hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ
  have hk := hR.kind_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq
  unfold RecD.Sel
  rw [← hk]
  by_cases hd : R.T.kind v E₀.M (R.lv ls) = .data
  · simp only [hd, ite_true]
    refine exists_congr fun us => and_congr_right fun _ => and_congr_right fun hu => ?_
    have tk {i : Nat} (h : Good2 S (Tele.instL r.F ls) (R.out σ) (R.out σ') us us) := h.take' i
    constructor
    · intro h i A u hA hu'
      have h1 := hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hu hu fun i A a b hA ha hb _ => by cases ha.symm.trans hb; exact (h i A a hA ha).1
      obtain ⟨l, h2⟩ := hR.F_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hA (tk h1)
      have h3 := h i A u hA hu'
      exact ⟨S.conv h3.1 h2, Sys.cls_conv h2 ▸ h3.2⟩
    · intro h i A u hA hu'
      have h1 := hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hu hu fun i A a b hA ha hb ⟨l, he⟩ => by cases ha.symm.trans hb; exact S.conv (h i A a hA ha).1 (S.symm he)
      obtain ⟨l, h2⟩ := hR.F_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hA (tk h1)
      have h3 := h i A u hA hu'
      exact ⟨S.conv h3.1 (S.symm h2), (Sys.cls_conv h2).symm ▸ h3.2⟩
  · by_cases hf : R.T.fields = none
    · simp only [hd, hf, ite_false, ite_true]
      refine exists_congr fun us => and_congr_right fun hu => ?_
      have tk {i : Nat} (h : Good2 S (Tele.instL r.F ls) (R.out σ) (R.out σ') us us) := h.take' i
      constructor
      · intro h i A u hA hu'
        have h1 := hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hu hu fun i A a b hA ha hb _ => by cases ha.symm.trans hb; exact (h i A a hA ha).1
        obtain ⟨l, h2⟩ := hR.F_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hA (tk h1)
        have h3 := h i A u hA hu'
        refine ⟨S.conv h3.1 h2, fun m hm => ?_⟩
        obtain ⟨B, hB, _⟩ := hR.ix_get hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hr hm
        obtain ⟨h4, h5⟩ := h3.2 m hm
        obtain ⟨h6, h7⟩ := hR.arg_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hρ.1 hB
        exact ⟨S.conv (S.trans h4 ((h5 _ _).2 h6)) h2, (Same.of h2).symm.trans (h5.trans h7)⟩
      · intro h i A u hA hu'
        have h1 := hR.good2 hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hu hu fun i A a b hA ha hb ⟨l, he⟩ => by cases ha.symm.trans hb; exact S.conv (h i A a hA ha).1 (S.symm he)
        obtain ⟨l, h2⟩ := hR.F_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr ho.1 hA (tk h1)
        have h3 := h i A u hA hu'
        refine ⟨S.conv h3.1 (S.symm h2), fun m hm => ?_⟩
        obtain ⟨B, hB, _⟩ := hR.ix_get hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hr hm
        obtain ⟨h4, h5⟩ := h3.2 m hm
        obtain ⟨h6, h7⟩ := hR.arg_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hρ.1 hB
        have h8 := (Same.of h2).trans (h5.trans h7.symm)
        exact ⟨S.trans (S.conv h4 (S.symm h2)) (S.symm ((h8 _ _).2 h6)), h8⟩
    · simp only [hd, hf, ite_false]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-- The value of the right side does not depend on the choice of closing terms. -/
theorem RecOK.rhs_eq {r : RuleD} (hr : r ∈ R.rules) {us us' : List Term} (h : Good2 S (Tele.instL r.F ls) (R.out σ) (R.out σ') us us') :
    let e := ret S K (litV S K v) v (Tele.instL r.F ls) (R.out ρ) (R.out σ) ((R.flds E₀.M v r ls ρ).zip us)
    let e' := ret S K (litV S K v) v (Tele.instL r.F ls') (R.out ρ) (R.out σ') ((R.flds E₀.M v r ls' ρ).zip us')
    val S K (litV S K v) v (r.b.instL ls) e.1 e.2 = val S K (litV S K v) v (r.b.instL ls') e'.1 e'.2 ∧ Coh (val S K (litV S K v) v (r.b.instL ls) e.1 e.2) := by
  have ho := hR.out_ok hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ
  have hS₃ : Closed E₃ S := hS.mono h₃₁
  have hF := hR.F_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hr
  have hc := hR.flds_coh hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ hr
  rw [← hR.flds_lev hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq]
  have h1 := ret_ok2 (xs := R.flds E₀.M v r ls ρ) (hS₃.mono h₂₃) (hI.mono h₂₃) hE₂.closed hF.1 ho (by simp [hc.1]) hc.2 h
  obtain ⟨C, hb⟩ := hR.b r hr
  have h2 := hb.instL hE₃.closed hE₃.lev hl.1 hl.2 hl'.2 hq (hl.3.mono h₂₃.bud) (CtxOK.mono h₂₃ hF.2.ctx) fun i A hA => ⟨(hF.2.var i A hA).1.mono h₂₃, (hF.2.var i A hA).2.mono h₂₃⟩
  have h3 := sound hS₃ hI hE₃.closed h2 h1.2
  exact ⟨h3.eq.trans (congrArg (fun ρ => val S K (litV S K v) v (r.b.instL ls') ρ _) h1.1), h3.coh⟩

theorem RecOK.body_eq : R.body S v K ls ρ σ = R.body S v K ls' ρ σ' := by
  have he : (R.ml.inst ls).eval v = (R.ml.inst ls').eval v := by rw [Level.eval_inst, Level.eval_inst, funext fun i => LevelsEquiv.get hq i v]
  refine D.ext fun t => ?_
  unfold RecD.body
  rw [← he]
  refine and_congr_right fun h0 => exists_congr fun r => ?_
  constructor
  · rintro ⟨us, hr, hs, ht⟩
    obtain ⟨us', hs'⟩ := (hR.sel_move hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ hr).1 ⟨us, hs⟩
    refine ⟨us', hr, hs', ?_⟩
    have := (hR.rhs_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ hr (hR.sel_good hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ h0 hr hs hs')).1
    exact (congrFun this t).mp ht
  · rintro ⟨us', hr, hs', ht⟩
    obtain ⟨us, hs⟩ := (hR.sel_move hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ hr).2 ⟨us', hs'⟩
    refine ⟨us, hr, hs, ?_⟩
    have := (hR.rhs_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ hr (hR.sel_good hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq hI hρ h0 hr hs hs')).1
    exact (congrFun this t).mpr ht
end

section
variable {ls : List Level} (hl : LvOK E₂ n (R.dc S v).const ls) {ρ : Nat → D} {σ : Nat → Term} {K : Itp} (hI : IOK E₃ S K (litV S K v) v)
  (hρ : EnvOK S K (litV S K v) v (Tele.instL R.tele ls).reverse ρ σ σ)
include hl hI hρ

/-- The value of a recursor from one rule. -/
theorem RecOK.body_at (h0 : (R.ml.inst ls).eval v ≠ 0) {r : RuleD} (hr : r ∈ R.rules) {us : List Term} (hs : R.Sel S v r ls (ρ 0) σ us) :
    let e := ret S K (litV S K v) v (Tele.instL r.F ls) (R.out ρ) (R.out σ) ((R.flds E₀.M v r ls ρ).zip us)
    R.body S v K ls ρ σ = val S K (litV S K v) v (r.b.instL ls) e.1 e.2 := by
  refine D.ext fun t => ⟨?_, fun h => ⟨h0, r, us, hr, hs, h⟩⟩
  rintro ⟨_, r', us', hr', hs', ht⟩
  obtain rfl : r' = r := by
    by_cases hd : R.T.kind v E₀.M (R.lv ls) = .data
    · unfold RecD.Sel at hs hs'
      rw [ite_eq_left hd] at hs hs'
      have := hR.maj_coh hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI hρ hs'.1 hs.1
      simp only [Co] at this
      exact hR.uniq _ hr' _ hr this
    · exact hR.one ls h0 hd _ hr' _ hr
  have := (hR.rhs_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI hρ hr (hR.sel_good hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI hρ h0 hr hs' hs)).1
  exact (congrFun this t).mp ht

theorem RecOK.body_coh : Coh (R.body S v K ls ρ σ) := by
  by_cases h : ∃ t, R.body S v K ls ρ σ t
  · obtain ⟨_, h0, r, us, hr, hs, _⟩ := h
    rw [hR.body_at hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hI hρ h0 hr hs]
    exact (hR.rhs_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI hρ hr (hR.sel_good hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl .rfl hI hρ h0 hr hs hs)).2
  · exact fun t _ ht => (h ⟨t, ht⟩).elim
end
end
end Inj

