module

public import Soulgem.Rules.Eqs

/-! The two systems of labels: one label for everything, with levels; and the classes of equal terms over a context. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- What typed constants and projections give. -/
structure TypedSig (E : Sig) : Prop where
  sig : SigOK E
  const : ∀ c ∈ E.consts, ∃ l, J (E.at (E.H.c c.name)) c.univs [] c.type c.type (.sort l)
  names : ∀ c ∈ E.consts, ∀ d ∈ E.consts, c.name = d.name → c = d
  prj : ∀ p ∈ E.projections, ∀ q ∈ E.projections, p.typeName = q.typeName → p.index = q.index → p = q
  fam : ∀ p ∈ E.projections, ∃ c ∈ E.consts, ∃ D u a, c.name = p.typeName ∧ c.univs = p.univs ∧ c.type = pis D (.sort u) ∧
    ∀ k, E.H.p p k → J (E.at k) p.univs [] p.type p.type (pis (D ++ [apps (.const c.name (Level.params p.univs)) (vars D.length 0)]) (.sort a))

theorem pis_sort_inj {D : Tele} {l : Level} : ∀ {D' : Tele} {l' : Level}, pis D (.sort l) = pis D' (.sort l') → D = D' ∧ l = l' := by
  induction D with
  | nil => intro D' l' h; cases D' with | nil => cases h; exact ⟨rfl, rfl⟩ | cons => cases h
  | cons A D ih =>
    intro D' l' h
    cases D' with
    | nil => cases h
    | cons A' D' =>
      have h' : Term.pi A (pis D (.sort l)) = .pi A' (pis D' (.sort l')) := h
      injection h' with h1 h2
      obtain ⟨rfl, rfl⟩ := ih h2
      exact ⟨h1 ▸ rfl, rfl⟩

section
variable {E : Sig} {n : Nat}

variable (hE : ClosedEnv E)
include hE

theorem SubEq.push2 {Γ Δ : Ctx} {σ σ' : Nat → Term} (h : SubEq E n Γ Δ σ σ') {A A' a b : Term} {l : Level} (hA : J E n Δ A A' (.sort l)) (ha : J E n Γ a b (A.subst σ)) :
    SubEq E n Γ (A :: Δ) (push a σ) (push b σ') ∧ J E n Γ a b (A'.subst σ') ∧ J E n Γ b a (A'.subst σ') := by
  obtain ⟨_, h1, h2⟩ := ha.regular hE h.ctx
  have h3 := hA.subst_eq hE h
  have h6 : J E n Γ (A.subst σ) (A.subst σ') (.sort l) := .trans h3 (.symmS (hA.subst_eq hE h.refl_right))
  have h4 := h.snoc h1 (.conv h2 h6) ha
  have h5 : J E n Γ a b (A'.subst σ') := .conv ha h3
  exact ⟨h4, h5, h5.symm' (h5.regular hE h.ctx).1⟩

theorem Args.symm {Γ : Ctx} {Δ : Tele} : ∀ {Δ' : Tele} {Θ : Ctx} {σ σ' : Nat → Term} {as bs : List Term}, TelEq E n Θ Δ Δ' → SubEq E n Γ Θ σ σ' → Args E n Γ σ Δ as bs → Args E n Γ σ' Δ' bs as := by
  induction Δ with
  | nil => intro Δ' Θ σ σ' as bs h _ h1; cases Δ' <;> cases as <;> cases bs <;> first | trivial | exact h.elim | exact h1.elim
  | cons A Δ ih =>
    intro Δ' Θ σ σ' as bs h hs h1
    cases Δ' <;> cases as <;> cases bs <;> first | exact h.elim | exact h1.elim | skip
    obtain ⟨⟨l, _, hA⟩, hΔ⟩ := h
    obtain ⟨h2, _, h3⟩ := hs.push2 hE hA h1.1
    exact ⟨h3, ih hΔ h2 h1.2⟩

theorem Args.trans {Γ : Ctx} {Δ : Tele} : ∀ {Δ' : Tele} {Θ : Ctx} {σ σ' : Nat → Term} {as bs cs : List Term}, TelEq E n Θ Δ Δ' → SubEq E n Γ Θ σ σ' → Args E n Γ σ Δ as bs → Args E n Γ σ' Δ' bs cs →
    Args E n Γ σ Δ as cs := by
  induction Δ with
  | nil => intro Δ' Θ σ σ' as bs cs h _ h1 h2; cases Δ' <;> cases as <;> cases bs <;> cases cs <;> first | trivial | exact h.elim | exact h1.elim | exact h2.elim
  | cons A Δ ih =>
    intro Δ' Θ σ σ' as bs cs h hs h1 h2
    cases Δ' <;> cases as <;> cases bs <;> cases cs <;> first | exact h.elim | exact h1.elim | exact h2.elim | skip
    obtain ⟨⟨l, _, hA⟩, hΔ⟩ := h
    obtain ⟨h3, _⟩ := hs.push2 hE hA h1.1
    have h4 := hA.subst_eq hE hs
    exact ⟨.trans h1.1 (.conv h2.1 (.symmS h4)), ih hΔ h3 h1.2 h2.2⟩

theorem IsTel.of_pis {D : Tele} {l : Level} : ∀ {Γ : Ctx} {T : Term}, CtxOK E n Γ → J E n Γ (Term.pis D (.sort l)) (Term.pis D (.sort l)) T → IsTel E n Γ D ∧ l.Scoped n ∧ Within l E.M := by
  induction D with
  | nil => exact fun hΓ h => ⟨trivial, h.sort_inv hE hΓ⟩
  | cons A D ih =>
    intro Γ T hΓ h
    obtain ⟨a, b, h1, h2⟩ := J.pi_inv hE hΓ (show J E n Γ (.pi A (Term.pis D (.sort l))) _ T from h)
    have h3 := ih (show CtxOK E n (A :: Γ) from ⟨⟨a, h1⟩, hΓ⟩) h2
    exact ⟨⟨⟨a, h1⟩, h3.1⟩, h3.2⟩

end

/-! ### The classes of equal terms -/

section
variable {E : Sig} {n : Nat}

/-- Equality of pairs of a type and a type over it. -/
inductive Pairs (E : Sig) (n : Nat) (Γ : Ctx) : Term → Term → Term → Term → Prop
  | step {A A' B B' l l'} : J E n Γ A A' (.sort l) → J E n (A :: Γ) B B' (.sort l') → Pairs E n Γ A B A' B'
  | symm {A A' B B'} : Pairs E n Γ A B A' B' → Pairs E n Γ A' B' A B
  | trans {A A' A'' B B' B''} : Pairs E n Γ A B A' B' → Pairs E n Γ A' B' A'' B'' → Pairs E n Γ A B A'' B''

/-- Applications of one type constructor at equal levels and arguments. -/
def ArgEq (E : Sig) (n : Nat) (Γ : Ctx) (c : Name) (ls : List Level) (Ps : List Term) (ls' : List Level) (Ps' : List Term) : Prop :=
  ∃ d ∈ E.consts, ∃ D l, d.name = c ∧ d.type = pis D (.sort l) ∧ LvOK E n d ls ∧ LvOK E n d ls' ∧ LevelsEquiv ls ls' ∧ Args E n Γ .var (Tele.instL D ls) Ps Ps'

def PrjOK (E : Sig) (n : Nat) (Γ : Ctx) (p : Projection) (ls : List Level) (Ps : List Term) : Prop :=
  ls.length = p.univs ∧ FitsIn (E.H.p p) E.M ls ∧ (∃ l, J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l)) ∧
    ∃ l, J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p ls Ps) (Projection.over p ls Ps) (.sort l)

variable (hT : TypedSig E) {Γ : Ctx} (hΓ : CtxOK E n Γ)
include hT hΓ

theorem Pairs.move {A B A' B' : Term} (h : Pairs E n Γ A B A' B') : (∀ {a b}, J E n Γ a b A ↔ J E n Γ a b A') ∧
    ∀ {a x y}, J E n Γ a a A → (J E n Γ x y (B.inst a) ↔ J E n Γ x y (B'.inst a)) := by
  have hE := hT.sig.closed
  induction h with
  | step h h' =>
    refine ⟨⟨fun h2 => .conv h2 h, fun h2 => .conv h2 (.symmS h)⟩, fun ha => ?_⟩
    have h3 := h'.inst_congr hE hΓ ha
    exact ⟨fun h2 => .conv h2 h3, fun h2 => .conv h2 (.symmS h3)⟩
  | symm _ ih => exact ⟨ih.1.symm, fun ha => (ih.2 (ih.1.2 ha)).symm⟩
  | trans _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun ha => (i1.2 ha).trans (i2.2 (i1.1.1 ha))⟩

theorem ArgEq.tel {d : Const} (hd : d ∈ E.consts) {D : Tele} {l : Level} (h : d.type = pis D (.sort l)) {ls ls' : List Level} (h1 : LvOK E n d ls) (h2 : LvOK E n d ls') (h3 : LevelsEquiv ls ls') :
    TelEq E n [] (Tele.instL D ls) (Tele.instL D ls') := by
  obtain ⟨_, h4⟩ := hT.const d hd
  rw [h] at h4
  exact ((IsTel.of_pis hT.sig.closed.at (Γ := []) trivial h4).1.instL hT.sig.closed hT.sig.lev h1.1 h1.2 h2.2 h3 h1.3 .nil).1

theorem ArgEq.symm {c : Name} {ls ls' : List Level} {Ps Ps' : List Term} (h : ArgEq E n Γ c ls Ps ls' Ps') : ArgEq E n Γ c ls' Ps' ls Ps := by
  obtain ⟨d, hd, D, l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨d, hd, D, l, h1, h2, h4, h3, h5.symm, h6.symm hT.sig.closed (ArgEq.tel hT hΓ hd h2 h3 h4 h5) (.nil hΓ)⟩

theorem ArgEq.trans {c : Name} {ls ls' ls'' : List Level} {Ps Ps' Ps'' : List Term} (h : ArgEq E n Γ c ls Ps ls' Ps') (h' : ArgEq E n Γ c ls' Ps' ls'' Ps'') : ArgEq E n Γ c ls Ps ls'' Ps'' := by
  obtain ⟨d, hd, D, l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨d', hd', D', l', h1', h2', h3', h4', h5', h6'⟩ := h'
  obtain rfl := hT.names d hd d' hd' (h1.trans h1'.symm)
  obtain ⟨rfl, rfl⟩ := pis_sort_inj (h2.symm.trans h2')
  exact ⟨d, hd, D, l, h1, h2, h3, h4', h5.trans h5', h6.trans hT.sig.closed (ArgEq.tel hT hΓ hd h2 h3 h4 h5) (.nil hΓ) h6'⟩

/-- The type of a projection at equal arguments of the structure type. -/
theorem ArgEq.at {p : Projection} (hp : p ∈ E.projections) {ls ls' : List Level} {Ps Ps' : List Term} (hf : FitsIn (E.H.p p) E.M ls) (h : ArgEq E n Γ p.typeName ls Ps ls' Ps') {u : Term} (hu : J E n Γ u u (apps (.const p.typeName ls) Ps)) :
    ∃ a, J E n Γ (Projection.at p ls Ps u) (Projection.at p ls' Ps' u) (.sort a) := by
  have hE := hT.sig.closed
  obtain ⟨d, hd, D, l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k, hk, hf⟩ := hf
  obtain ⟨c, hc, D', l', a, h1', h2', h3', h4'⟩ := hT.fam p hp
  have h4' := h4' k hk
  obtain rfl := hT.names d hd c hc (h1.trans h1'.symm)
  obtain ⟨rfl, rfl⟩ := pis_sort_inj (h2.symm.trans h3')
  have e1 : ls.length = p.univs := h3.1.trans h2'
  have h7 := h4'.instL (n := n) hE hT.sig.lev e1 h3.2 h4.2 h5 hf (Θ := []) trivial nofun
  rw [pis_instL] at h7
  obtain ⟨h9, hl, hw⟩ : IsTel E n [] (Tele.instL (D ++ [apps (.const d.name (Level.params p.univs)) (vars D.length 0)]) ls) ∧ (a.inst ls).Scoped n ∧ Within (a.inst ls) E.M := by
    rcases (h7.regular hE trivial).1 with ⟨_, h8⟩ | ⟨_, h8⟩
    · exact IsTel.of_pis hE trivial h8
    · cases D <;> cases h8
  have h10 : Args E n Γ .var (Tele.instL (D ++ [apps (.const d.name (Level.params p.univs)) (vars D.length 0)]) ls) (Ps ++ [u]) (Ps' ++ [u]) := by
    rw [Tele.instL, List.map_append]
    refine h6.append (.one ?_)
    have h11 : Ps.length = D.length := h6.length.1.trans (by simp)
    have h12 : ((apps (.const d.name (Level.params p.univs)) (vars D.length 0)).instL ls).subst (pushes .var Ps) = apps (.const p.typeName ls) Ps := by
      rw [instL_apps, vars_instL, subst_apps, ← h11, vars_pushes, ← h1']
      exact congrArg (fun us => apps (.const d.name us) Ps) (params_inst e1)
    show J E n Γ u u (((apps (.const d.name (Level.params p.univs)) (vars D.length 0)).instL ls).subst (pushes .var Ps))
    rw [h12]; exact hu
  exact ⟨_, apps_ty hE hΓ (B := .sort (a.inst ls)) (by rw [subst_var]; exact h7.anywhere hE) h10⟩

/-- The labels are classes of equal terms over `Γ`. -/
def Sys.terms : Sys E n where
  Eq := J E n Γ
  Pair := Pairs E n Γ
  Arg := ArgEq E n Γ
  Prj := PrjOK E n Γ
  lv := false
  symm h := h.symm' (h.regular hT.sig.closed hΓ).1
  trans h h' := .trans h h'
  conv h h' := .conv h h'
  psymm := .symm
  ptrans := .trans
  asymm := ArgEq.symm hT hΓ
  atrans := ArgEq.trans hT hΓ
  inhab := nofun
  app hf ha := by
    rcases (hf.regular hT.sig.closed hΓ).1 with ⟨_, h1⟩ | ⟨_, h1⟩
    · obtain ⟨_, _, hA, hB⟩ := h1.pi_inv hT.sig.closed hΓ
      exact ⟨.app hA hB hf ha, _, hB.inst_congr hT.sig.closed hΓ ha⟩
    · cases h1
  inst h ha := ((h.move hT hΓ).2 ha).2
  uniq hp hq := hT.prj _ hp _ hq
  proj hp h hu := by
    obtain ⟨h1, hf, ⟨_, h2⟩, _, h3⟩ := h
    have h6 := h3.inst_congr hT.sig.closed hΓ hu
    rw [over_inst hT.sig.closed hp, over_inst hT.sig.closed hp] at h6
    exact ⟨.proj hp h1 hf h2 hu h3, _, h6⟩
  args hp hQ h hu hx := by
    obtain ⟨_, h1⟩ := h.at hT hΓ hp hQ.2.1 hu
    exact .conv hx (.symmS h1)

theorem closed_terms : Closed E (Sys.terms hT hΓ) := by
  have hE := hT.sig.closed
  have key {Δ : Ctx} {σ σ' : Nat → Term} (h : SubE (Sys.terms hT hΓ) Δ σ σ') : SubEq E n Γ Δ σ σ' := ⟨hΓ, h.left, h.right, h.eq⟩
  refine ⟨fun h hs => h.subst_eq hE (key hs), fun hA hAA hB hs => ?_, fun {Δ A b B l l' σ u} hA hB hb hs hu => ?_, fun h h1 h2 => .sortc h h1 h2, fun {c Δ l ls ls' σ σ'} hc ht hl h2 hq hs => ?_, fun {Δ p ls Ps l l' σ} hp hl hf h1 h2 hs => ?_⟩
  · have hs := key hs
    exact .step (hAA.subst_eq hE hs) (hB.subst_eq hE (hs.up hE (hA.subst hE hs.refl_left) (hA.subst_eq hE hs)))
  · have hs := key hs
    have h1 := hA.subst hE hs
    have h2 := hs.up hE h1 h1
    exact .beta h1 (hB.subst hE h2) (hb.subst hE h2) hu
  · refine ⟨c, hc, Δ, l, rfl, ht, hl, ⟨hq.len.symm.trans hl.1, h2, hl.3.equiv hq⟩, hq, .of (by simp [vars_length]) (by simp [vars_length]) fun j A a b hA ha hb => ?_⟩
    have htel : IsTel E n [] (Tele.instL Δ ls) := (ArgEq.tel hT hΓ hc ht hl hl .rfl).tel
    have hj : j < Δ.length := by simpa using (List.getElem?_eq_some_iff.1 hA).1
    rw [List.getElem?_map, vars_get hj] at ha hb
    cases ha; cases hb
    have h3 := hs.eq (Δ.length - 1 - j) A (by
      rw [show (Δ.map (·.instL ls)).reverse = (Tele.instL Δ ls).reverse from rfl, List.getElem?_reverse (by simp; omega), ← hA]; congr 1; simp; omega)
    rw [shift0_subst] at h3
    rw [Below.congr (htel.below hE hA) (τ := fun i => σ (i + (Δ.length - 1 - j + 1)))]
    · exact h3
    · intro i hi
      rw [pushes_get, List.getElem?_reverse (by simp [vars_length]; omega), List.getElem?_take_of_lt (by simp [vars_length]; omega), List.getElem?_map]
      simp only [List.length_take, List.length_map, vars_length, Nat.min_eq_left (Nat.le_of_lt hj)]
      rw [vars_get (by omega)]
      show σ _ = σ _
      congr 1; omega
  · have hs := key hs
    have h3 := h1.subst hE hs
    have h4 := h2.subst hE (hs.up hE h3 h3)
    rw [subst_apps] at h3 h4
    rw [over_up hE hp] at h4
    exact ⟨hl, hf, ⟨_, h3⟩, _, h4⟩
end

/-! ### One label -/

/-- All labels are equal, and values know their levels. -/
def Sys.all {E : Sig} (hT : TypedSig E) (n : Nat) : Sys E n where
  Eq _ _ _ := True
  Pair _ _ _ _ := True
  Arg _ _ _ _ _ := True
  Prj _ _ _ := True
  lv := true
  symm _ := trivial
  trans _ _ := trivial
  conv _ _ := trivial
  psymm _ := trivial
  ptrans _ _ := trivial
  asymm _ := trivial
  atrans _ _ := trivial
  inhab _ _ := ⟨.var 0, trivial⟩
  app _ _ := ⟨trivial, .zero, trivial⟩
  inst _ _ _ := trivial
  uniq hp hq := hT.prj _ hp _ hq
  proj _ _ _ := ⟨trivial, .zero, trivial⟩
  args _ _ _ _ _ := trivial

theorem closed_all {E : Sig} (hT : TypedSig E) {n : Nat} : Closed E (Sys.all hT n) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
end Inj
