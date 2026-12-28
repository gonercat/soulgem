module

public import Soulgem.Rules.TMain
public import Soulgem.Rules.Statement

/-! What a well-formed environment adds is typed, closed, and refers to what the environment has, in the terms of the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Main

open LeanRules LeanRules.Term
open Lean (Name)
open Inj OwnTheory

section
variable {E : Env} {n : Nat}

/-- A typed term, what it equals and its type refer to what the environment has. -/
theorem refs {H : Name → Nat} {M : Nat} {Γ : Ctx} {e e' A : Term} (h : J (TE.sg H M E) n Γ e e' A) : e.Cnt E n ∧ e'.Cnt E n ∧ A.Cnt E n :=
  h.all (Q := cntLeaf E n) {
    sort := fun h h' _ _ => ⟨h, h', h⟩
    const := fun hc hl h h' hq _ => ⟨⟨⟨_, hc, rfl, hl⟩, h⟩, ⟨_, hc, rfl, hq.len.symm.trans hl⟩, h'⟩
    imax := fun h h' => ⟨h, h'⟩
    equiv := fun _ h _ => h }

/-- `t` has no free variables and refers to what the environment has. -/
def ClosedIn (E : Env) (n : Nat) (t : Term) : Prop := Below 0 t ∧ t.Cnt E n

theorem closedIn {H : Name → Nat} {M : Nat} (hE : SigOK (TE.sg H M E)) {e A : Term} (h : J (TE.sg H M E) n [] e e A) : ClosedIn E n e := ⟨(h.free hE.closed).1, (refs h).1⟩

theorem data {o : Bool} {E : Env} (hE : Env.WF o E) : ∃ H, TE.Steps H E ∧ TE.TypedEnv H E ∧ TE.Keys H E :=
  let ⟨H, h, h'⟩ := Costs.exists hE
  have ⟨h1, h2⟩ := TE.typed_of_wf Inj.model hE h h'
  ⟨H, h1, h2, h1.keys⟩

/-- The types of constants, both sides of equations and the types of projections are closed in an accepted environment, at their own number of level parameters. -/
theorem adds_closed {o : Bool} (hE : Env.WF o E) : (∀ c ∈ E.consts, ClosedIn E c.univs c.type) ∧ (∀ q ∈ E.eqns, ClosedIn E q.univs q.lhs ∧ ClosedIn E q.univs q.rhs) ∧
    ∀ p ∈ E.projections, ClosedIn E p.univs p.type := by
  obtain ⟨H, hS, hT, _⟩ := data hE
  refine ⟨fun c hc => ?_, fun q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨_, h⟩ := hT.const c hc; exact closedIn (H := H) (hT.at _) h
  · obtain ⟨_, _, _, h1, h2⟩ := (hT.eqn q hq).typed (hT.at _).closed
    exact ⟨closedIn (hT.at _) h1, closedIn (hT.at _) h2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := proj_type hS hT hp; exact closedIn (hT.at _) h

/-! ### Types of constants, equations and projections -/

theorem spine_apps {f : Term} (hf : f.spine = (f, [])) {ts : List Term} : (apps f ts).spine = (f, ts) := by
  rw [LeanRules.Term.spine_apps, hf]; rfl

section
variable {H : Name → Nat} {m : Nat} (hE : ClosedEnv (TE.sg H m E)) (hK : TE.Keys H E)
include hE hK

theorem back {Γ : Ctx} {e e' A : Term} (h : J (TE.sg H m E) n Γ e e' A) : HasType E n Γ e A ∧ DefEq E n Γ e e' :=
  have h := h.back hE hK; ⟨h.1.toHasType, h.2.2.toDefEq⟩

theorem tele_back {Δ : Tele} : ∀ {Γ : Ctx}, IsTel (TE.sg H m E) n Γ Δ → IsTele E n Γ Δ := by
  induction Δ with
  | nil => exact fun _ => trivial
  | cons A Δ ih => exact fun h => ⟨h.1.imp fun _ h => (back hE hK h).1, ih h.2⟩

theorem args_back {Γ : Ctx} {Δ : Tele} {B : Term} {as : List Term} : ∀ {σ : Nat → Term}, Args (TE.sg H m E) n Γ σ Δ as as →
    LeanRules.Args E n Γ ((pis Δ B).subst σ) as (B.subst (pushes σ as)) := by
  induction Δ generalizing as with
  | nil => intro σ h; cases as <;> first | exact .nil | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as with
    | nil => exact h.elim
    | cons a as =>
      refine .cons (back hE hK h.1).1 ?_
      have := ih h.2
      rwa [← up_inst] at this
end

/-- A typed term keeps its types, and stays equal, when its levels are spelled differently. -/
theorem levels_typed {o : Bool} (hE : Env.WF o E) {Γ : Ctx} (hΓ : Needs.CtxOK E n Γ) {t u T : Term} (h : HasType E n Γ t T) (e : t.EqUpToLevels u) (hu : u.LScoped n) :
    HasType E n Γ u T ∧ DefEq E n Γ t u := by
  obtain ⟨H, hS, hT, hK⟩ := data hE
  obtain ⟨m, hm⟩ := eqv_large hS hT hΓ (.refl h) h
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  have R := ready (M := m + 2) hS hT
  have h3 := (h2.gen R h1).levels R h1 e hu
  have cl := (hT.at (m + 2)).closed
  exact ⟨(back cl hK (h3.regular R.cl h1).2.2).1, (back cl hK h3).2⟩

/-- Every declaration that the rules accept adds typed constants, equations and projections. -/
theorem addsTyped : AddsTyped := fun _ E hE => by
  obtain ⟨H, hS, hT, hK⟩ := data hE
  have hG (m : Nat) : TE.Good (TE.sg H (m + 2) E) := (ready hS hT).good
  have hc (m : Nat) := (hT.at m).closed
  refine ⟨fun c h => (hT.const c h).imp fun _ h => (back (hc _) hK h).1, fun c h n ls ls' h1 _ h3 h4 h5 => ?_, fun q hq => ?_, fun B hB p hp => ?_⟩
  · obtain ⟨_, h⟩ := hT.const c h
    obtain ⟨M, hM⟩ := Large.fits (H c.name + 2) ls
    exact (back (hc M) hK (J.lv (E := TE.sg H M E) (hc M) (hT.at M).lev h1 h3 h4 h5 (hM M (Nat.le_refl _)) (Γ := []) trivial h)).2
  · obtain ⟨Θ, l, r, R, h⟩ := hT.eqn q hq
    have plain (h1 : ∀ A b, l ≠ .lam A b) (h2 : ∀ c ls ts, l ≠ apps (.const c ls) ts) : LeanRules.EqnTyped E q :=
      ⟨Θ, l, r, R, h.lhs, h.rhs, h1, tele_back (hc _) hK h.tele, h.ty.imp fun _ h => (back (hc _) hK h).1, (back (hc _) hK h.left).1, (back (hc _) hK h.right).1, fun c _ ls ts e => absurd e (h2 _ _ _)⟩
    cases h.shape with
    | var i e => subst e; exact plain nofun fun c ls ts e => by have := congrArg (·.spine.1) e; rw [spine_apps rfl] at this; cases this
    | proj S i s e => subst e; exact plain nofun fun c ls ts e => by have := congrArg (·.spine.1) e; rw [spine_apps rfl] at this; cases this
    | const c ls ts Ξ S hcE e e1 e2 =>
      subst e
      obtain ⟨M, hM⟩ := (Large.fits (H c.name + 2) ls).and (.ge (H (TE.eqnName q)))
      obtain ⟨hf, hM⟩ := hM M (Nat.le_refl _)
      have hf : Fits (H c.name + 2) (M + 2) ls := hf.mono (Nat.le_add_right _ _)
      have h := TE.Sides.mono (E := TE.sg H (H (TE.eqnName q) + 2) E) (E' := TE.sg H (M + 2) E) ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.add_le_add_right hM 2⟩ h
      have hE' := hc (M + 2)
      have hΓ : CtxOK (TE.sg H (M + 2) E) q.univs Θ.reverse := by simpa using h.tele.ctx (Γ := []) trivial
      have b {e e' A : Term} (h : J (TE.sg H (M + 2) E) q.univs Θ.reverse e e' A) := back hE' hK h
      obtain ⟨_, h0⟩ := apps_head hE' hΓ h.left
      obtain ⟨hls, hl⟩ : (∀ l ∈ ls, l.Scoped q.univs) ∧ ls.length = c.univs := by
        obtain ⟨⟨_, h1, e, h2⟩, h3⟩ := (refs h0).1
        exact ⟨h3, TE.name_inj' hS.names h1 hcE e ▸ h2⟩
      have h1 := J.cst (Γ := Θ.reverse) (hG M).ok hcE ((hG M).typed _ hcE) hl hls hf
      rw [e1, Inj.pis_instL] at h1
      have h2 := (hG M).args_of hΓ (σ := .var) (Δ := Ξ.map (·.instL ls)) (B := S.instL ls) (by rw [LeanRules.Term.subst_var]; exact h1) h.left (.inl <| by simpa using e2.symm)
      have h3 := apps_ty hE' hΓ (σ := .var) (Δ := Ξ.map (·.instL ls)) (B := S.instL ls) (by rw [LeanRules.Term.subst_var]; exact h1) h2
      have h4 := (hG M).uniq hΓ h.left h3
      refine ⟨Θ, _, r, (S.instL ls).subst (pushes .var ts), h.lhs, h.rhs, fun A b e => ?_, tele_back hE' hK h.tele, ?_, (b h3).1, (b (h.right.convT h4)).1, ?_⟩
      · have := congrArg (·.spine.1) e; rw [spine_apps rfl] at this; cases this
      · rcases (h3.regular hE' hΓ).1 with ⟨_, h5⟩ | ⟨l, h5⟩
        · exact ⟨_, (b h5).1⟩
        · rw [h5]; have := h3.levels.2.2; rw [h5] at this; exact ⟨_, .sort this⟩
      · intro d hd ls' ts' e
        have e := congrArg Term.spine e
        rw [spine_apps rfl, spine_apps rfl] at e
        simp only [Prod.mk.injEq, Term.const.injEq] at e
        obtain ⟨⟨en, rfl⟩, rfl⟩ := e
        obtain rfl := TE.name_inj' hS.names hcE hd en
        refine ⟨hl, hls, ⟨Ξ, S, e1, e2⟩, ?_⟩
        have := args_back hE' hK (B := S.instL ls) h2
        rwa [LeanRules.Term.subst_var, ← Inj.pis_instL, ← e1] at this
  · obtain ⟨f, C, l, hp⟩ := hT.proj B hB p hp
    refine ⟨_, C, l, hp.type, by simp, tele_back (hc _) hK hp.tele, (back (hc _) hK hp.typed).1, hp.level.1, fun n ls ls' l1 _ s1 s2 he => ?_⟩
    have hΓ := hp.tele.ctx (Γ := []) trivial
    rw [List.append_nil] at hΓ
    obtain ⟨M, hM⟩ := Large.fits (TE.pjH H p.typeName) ls
    have := (back (hc M) hK (J.lv (E := TE.sg H M E) (hc M) (hT.at M).lev l1 s1 s2 he (hM M (Nat.le_refl _)) hΓ hp.typed)).2
    rwa [List.map_reverse] at this
end

end Main

