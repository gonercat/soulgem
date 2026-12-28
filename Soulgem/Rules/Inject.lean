module

public import Soulgem.Rules.Terms
public import Soulgem.Rules.OldInj

/-! Sorts, function types and type constructors are injective for typed equality, when constants have values.
The method, types acting on values as idempotent maps, is that of Coquand and Huber, "An Adequacy Theorem for Dependent Type Theory" (2018), and of Carneiro, Coquand,
Frabetti Mathieu, Lennon-Bertrand, Melliès and Weirich, "Definitional Inversion, without Normalisation" (arXiv 2607.13662).
metalean (github.com/intgrah/metalean) proves injectivity by the same method in Lean. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- `T` is a type constructor declared in `E`. -/
def Declared (E : Sig) (T : TyD) : Prop := ∃ E', SigOK E' ∧ E'.Le E ∧ E'.M = E.M ∧ TyOK E' T ∧ ∀ p ∈ T.projs, p ∈ E.projections

/-- For all labels, the constants have values, and those of the type constructors in `Con` are their codes. -/
def Values (E : Sig) (Con : TyD → Prop) : Prop :=
  ∀ (n : Nat) (S : Sys E n), Closed E S → ∀ v, (∀ i, 0 < v i) → ∃ K, IOK E S K (litV S K v) v ∧ ∀ T, Con T → TyVal S v K T

theorem SubE.tail {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {Δ : Ctx} {A : Term} {σ : Nat → Term} (h : SubE S (A :: Δ) σ σ) : SubE S Δ (fun i => σ (i + 1)) (fun i => σ (i + 1)) := h.drop (Δ := [A])

theorem push_eta {α : Type} {σ : Nat → α} : push (σ 0) (fun i => σ (i + 1)) = σ := by funext i; cases i <;> rfl

theorem exists_env {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Itp} {L : Literal → D} {v : Nat → Nat} (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E) {Δ : Ctx} :
    ∀ {σ : Nat → Term}, CtxOK E n Δ → SubE S Δ σ σ → ∃ ρ, EnvOK S I L v Δ ρ σ σ := by
  induction Δ with
  | nil => exact fun _ h => ⟨fun _ => bot, h, nofun, nofun, nofun, nofun⟩
  | cons A Δ ih =>
    intro σ ⟨⟨l, hA⟩, hΔ⟩ h
    obtain ⟨ρ, h1⟩ := ih hΔ h.tail
    have hc := (sound hS hI hE hA h1).coh
    have := h1.snoc (A := A) (x := R S.ops (val S I L v A ρ fun i => σ (i + 1)) bot (S.cls (A.subst fun i => σ (i + 1)) (σ 0))) (a := σ 0) (a' := σ 0) (by rw [push_eta]; exact h)
      (coh_R hc coh_bot) (R_idem hc coh_bot) rfl rfl
    rw [push_eta] at this
    exact ⟨_, this⟩

theorem apps_const_inv {c : Name} {ls : List Level} {Ps : List Term} : (Ps = [] ∧ apps (.const c ls) Ps = .const c ls) ∨ ∃ Ps' a, Ps = Ps' ++ [a] ∧ apps (.const c ls) Ps = .app (apps (.const c ls) Ps') a := by
  rcases List.eq_nil_or_concat Ps with rfl | ⟨Ps', a, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨Ps', a, by simp, by simp [apps]⟩

/-- The constant at the head of a typed term is declared, and has the right number of levels. -/
theorem head_const {E : Sig} {n : Nat} {Δ : Ctx} {e e' T : Term} (h : J E n Δ e e' T) : ∀ {σ : Nat → Term},
    let P (t : Term) : Prop := ∀ c ls Ps, t = apps (.const c ls) Ps → ∃ d ∈ E.consts, d.name = c ∧ LvOK E n d ls
    (∀ i A, Δ[i]? = some A → P (σ i)) → P (e.subst σ) ∧ P (e'.subst σ) := by
  have no {t : Term} (h1 : ∀ c ls, t ≠ .const c ls) (h2 : ∀ f a, t ≠ .app f a) : ∀ c ls Ps, t = apps (.const c ls) Ps → ∃ d ∈ E.consts, d.name = c ∧ LvOK E n d ls := by
    rintro c ls Ps rfl
    rcases apps_const_inv (c := c) (ls := ls) (Ps := Ps) with ⟨_, h⟩ | ⟨_, _, _, h⟩
    · exact (h1 _ _ h).elim
    · exact (h2 _ _ h).elim
  have ap {f a : Term} (h : ∀ c ls Ps, f = apps (.const c ls) Ps → ∃ d ∈ E.consts, d.name = c ∧ LvOK E n d ls) :
      ∀ c ls Ps, .app f a = apps (.const c ls) Ps → ∃ d ∈ E.consts, d.name = c ∧ LvOK E n d ls := by
    intro c ls Ps e
    rcases apps_const_inv (c := c) (ls := ls) (Ps := Ps) with ⟨_, h1⟩ | ⟨Ps', _, _, h1⟩
    · rw [h1] at e; cases e
    · rw [h1] at e; injection e with e1 _; exact h c ls Ps' e1
  have ct {c : Const} {ls : List Level} (hc : c ∈ E.consts) (hl : LvOK E n c ls) : ∀ c' ls' Ps, .const c.name ls = apps (.const c' ls') Ps → ∃ d ∈ E.consts, d.name = c' ∧ LvOK E n d ls' := by
    intro c' ls' Ps e
    rcases apps_const_inv (c := c') (ls := ls') (Ps := Ps) with ⟨_, h1⟩ | ⟨Ps', _, _, h1⟩
    · rw [h1] at e; injection e with e1 e2; subst e1 e2; exact ⟨c, hc, rfl, hl⟩
    · rw [h1] at e; cases e
  induction h with
  | var hA _ _ => exact fun hP => ⟨hP _ _ hA, hP _ _ hA⟩
  | sort => exact fun _ => ⟨no nofun nofun, no nofun nofun⟩
  | const hc hl h1 h2 hq hf _ _ => exact fun _ => ⟨ct hc ⟨hl, h1, hf⟩, ct hc ⟨hq.len.symm.trans hl, h2, hf.equiv hq⟩⟩
  | app _ _ _ _ _ _ i3 _ => exact fun hP => ⟨ap (i3 hP).1, ap (i3 hP).2⟩
  | lam | pi | proj | projP => exact fun _ => ⟨no nofun nofun, no nofun nofun⟩
  | symm _ _ _ i2 => exact fun hP => (i2 hP).symm
  | symmS _ i1 => exact fun hP => (i1 hP).symm
  | trans _ _ i1 i2 => exact fun hP => ⟨(i1 hP).1, (i2 hP).2⟩
  | sortc _ _ _ i1 => exact fun hP => i1 hP
  | conv _ _ i1 _ => exact fun hP => i1 hP
  | beta _ _ _ _ _ _ i3 i4 =>
    intro σ _ hP
    refine ⟨ap (no nofun nofun), ?_⟩
    rw [inst_subst, up_inst]
    refine (i3 fun i A hA => ?_).1
    cases i with
    | zero => exact (i4 hP).1
    | succ i => exact hP i A hA
  | eta _ _ _ _ _ i3 => exact fun hP => ⟨no nofun nofun, (i3 hP).1⟩
  | proofIrrel _ _ _ _ i2 i3 => exact fun hP => ⟨(i2 hP).1, (i3 hP).1⟩
  | zeta _ _ _ _ _ i2 => exact fun hP => ⟨no nofun nofun, (i2 hP).1⟩
  | lit _ ih => exact fun hP => ⟨no nofun nofun, (ih hP).1⟩
  | eqn _ _ _ _ _ _ i1 i2 => exact fun hP => ⟨(i1 hP).1, (i2 hP).1⟩

theorem head_lv {E : Sig} {n : Nat} {Γ : Ctx} {c d : Name} {ls ls' : List Level} {Ps Ps' : List Term} {T : Term} (h : J E n Γ (apps (.const c ls) Ps) (apps (.const d ls') Ps') T) :
    (∃ k ∈ E.consts, k.name = c ∧ LvOK E n k ls) ∧ ∃ k ∈ E.consts, k.name = d ∧ LvOK E n k ls' := by
  have h1 := head_const h (σ := .var) fun i A _ c ls Ps e => by
    rcases apps_const_inv (c := c) (ls := ls) (Ps := Ps) with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;> rw [h1] at e <;> cases e
  rw [subst_var, subst_var] at h1
  exact ⟨h1.1 _ _ _ rfl, h1.2 _ _ _ rfl⟩

section
variable {E : Sig} (hT : TypedSig E) {Con : TyD → Prop} (hV : Values E Con) {n : Nat} {Γ : Ctx} (hΓ : CtxOK E n Γ)
include hT hV hΓ

theorem sort_pos {l l' : Level} {T : Term} (h : J E n Γ (.sort l) (.sort l') T) {v : Nat → Nat} (hv : ∀ i, 0 < v i) : l.eval v = l'.eval v := by
  obtain ⟨K, hI, _⟩ := hV n _ (closed_all hT) v hv
  obtain ⟨ρ, h1⟩ := exists_env (closed_all hT) hI hT.sig.closed hΓ (σ := .var) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  have h2 := congrFun (sound (closed_all hT) hI hT.sig.closed h h1).eq (.srt (l.eval v))
  have h3 : srtC (l'.eval v) ((Sys.all hT n).θ (l'.eval v + 1)) (.srt (l.eval v)) := (Iff.of_eq h2).1 (.inl rfl)
  rcases h3 with h3 | h3
  · exact Tok.srt.inj h3
  · cases h3

theorem sort_inj {l l' : Level} {T : Term} (h : J E n Γ (.sort l) (.sort l') T) : LevelsEquiv [l] [l'] := by
  intro v
  obtain ⟨c1, c2⟩ := CtxOK.instL hT.sig posLevels_length (posLevels_scoped (v := v)) posLevels_fit hΓ
  have := sort_pos hT hV c1 (h.instL hT.sig.closed hT.sig.lev posLevels_length posLevels_scoped posLevels_scoped .rfl posLevels_fit c1 c2) (posVal_pos (v := v))
  rw [posLevels_eval h.levels.1, posLevels_eval h.levels.2.1] at this
  exact congrArg (fun x => [x]) this

/-- A type has one level. -/
theorem level_unique {A A' A'' : Term} {l l' : Level} (h : J E n Γ A A' (.sort l)) (h' : J E n Γ A A'' (.sort l')) : LevelsEquiv [l] [l'] := by
  refine level_of_pos hT.sig (fun {Γ A A' A'' l l'} hΓ h h' v hv => ?_) hΓ h h'
  obtain ⟨K, hI, _⟩ := hV n _ (closed_all hT) v hv
  obtain ⟨ρ, h1⟩ := exists_env (closed_all hT) hI hT.sig.closed hΓ (σ := .var) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  have h2 := (sound (closed_all hT) hI hT.sig.closed h h1).ret
  have h3 := (sound (closed_all hT) hI hT.sig.closed h' h1).ret
  simp only [val, R_srtC] at h2 h3
  exact (lev_tok h3).1 ((lev_tok h2).2 rfl)

/-- Two equalities of types with a common side compose. -/
theorem J.trans_type {A A' A'' : Term} {l l' : Level} (h : J E n Γ A A' (.sort l)) (h' : J E n Γ A' A'' (.sort l')) : J E n Γ A A'' (.sort l) := by
  exact .trans h (.sortc h' h.levels.2.2 (level_unique hT hV hΓ h' (.symmS h)))

theorem Pairs.read {A A' B B' : Term} (h : Pairs E n Γ A B A' B') : ∃ l l', J E n Γ A A' (.sort l) ∧ J E n (A :: Γ) B B' (.sort l') := by
  have hE := hT.sig.closed
  induction h with
  | step h h' => exact ⟨_, _, h, h'⟩
  | symm _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ih
    exact ⟨_, _, .symmS h1, J.ctx hE hΓ h1 (.symmS h2)⟩
  | trans _ _ i1 i2 =>
    obtain ⟨_, _, h1, h2⟩ := i1
    obtain ⟨_, _, h3, h4⟩ := i2
    have h6 := (h1.regular hE hΓ).2.1
    exact ⟨_, _, h1.trans_type hT hV hΓ h3, h2.trans_type hT hV (show CtxOK E n (_ :: Γ) from ⟨⟨_, h6⟩, hΓ⟩) (J.ctx hE hΓ (.symmS h1) h4)⟩

/-- An environment for the labels of terms over `Γ`. -/
theorem terms_env {v : Nat → Nat} (hv : ∀ i, 0 < v i) : ∃ K ρ, IOK E (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K v) v ∧ (∀ T, Con T → TyVal (Sys.terms hT hΓ) v K T) ∧
    EnvOK (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K v) v Γ ρ .var .var := by
  obtain ⟨K, hI, hK⟩ := hV n _ (closed_terms hT hΓ) v hv
  have hid := SubEq.id hT.sig.closed hΓ
  obtain ⟨ρ, h1⟩ := exists_env (closed_terms hT hΓ) hI hT.sig.closed hΓ (σ := .var) ⟨hid.2, hid.3, hid.4⟩
  exact ⟨K, ρ, hI, hK, h1⟩

/-- Equal function types have equal domains and, over the first domain, equal codomains. -/
theorem pi_inj {A A' B B' T : Term} (h : J E n Γ (.pi A B) (.pi A' B') T) : ∃ l l', J E n Γ A A' (.sort l) ∧ J E n (A :: Γ) B B' (.sort l') := by
  have hE := hT.sig.closed
  obtain ⟨K, ρ, hI, _, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have h2 := congrFun (sound (closed_terms hT hΓ) hI hE h h1).eq (.pi (Pairs E n Γ A B))
  have h3 : (Pairs E n Γ A B = Pairs E n Γ (A.subst .var) (B.subst (up .var))) = (Pairs E n Γ A B = Pairs E n Γ (A'.subst .var) (B'.subst (up .var))) := h2
  simp only [up_var, subst_var] at h3
  have h3 := h3.mp trivial
  obtain ⟨_, _, h5, h6⟩ := (h.regular hE hΓ).2.2.pi_inv hE hΓ
  exact Pairs.read hT hV hΓ (by rw [h3]; exact .step h5 h6)

theorem pi_ne_sort {A B T : Term} {l : Level} : ¬ J E n Γ (.pi A B) (.sort l) T := fun h => by
  obtain ⟨K, ρ, hI, _, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have h2 := congrFun (sound (closed_terms hT hΓ) hI hT.sig.closed h h1).eq (.pi (Pairs E n Γ (A.subst .var) (B.subst (up .var))))
  have h3 : srtC (l.eval fun _ => 1) _ (.pi (Pairs E n Γ (A.subst .var) (B.subst (up .var)))) := (Iff.of_eq h2).1 rfl
  rcases h3 with h3 | h3 <;> cases h3

omit hV in
/-- The value of an application of a type constructor, when it has a level token: its arguments fit, and its token carries them. -/
theorem tycon_val {T : TyD} (hD : Declared E T) {K : Itp} (hI : IOK E (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1)) (hKT : TyVal (Sys.terms hT hΓ) (fun _ => 1) K T) {ρ : Nat → D}
    {ls : List Level} {Ps : List Term} (hl : LvOK E n T.const ls) (hsp : Sp (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var) {m : Nat} (h3 : val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var (.lvl m)) :
    ArgEq E n Γ T.name ls Ps ls Ps ∧ ∀ M, val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var (.ind (T.kind (fun _ => 1) E.M ls) T.name M) ↔ M = ArgEq E n Γ T.name ls Ps := by
  obtain ⟨E', hE', hle, hM, hTy, hpj⟩ := hD
  have hS := closed_terms hT hΓ
  have hm : T.const ∈ E.consts := hle.consts _ hTy.mem
  have hs : TyS E' E (Sys.terms hT hΓ) T := ⟨hE', hT.sig, hle, hTy, hpj, hpj, hS, hM⟩
  have hc := (Sp.args hsp).2
  rw [val_apps] at h3 ⊢
  have hc' : ∀ a ∈ Ps.map fun a => (val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) a ρ .var, a.subst .var), Coh a.1 := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hc b hb
  have hsnd : (Ps.map fun a => (val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) a ρ .var, a.subst .var)).map (·.2) = Ps := by
    rw [List.map_map]; exact (List.map_congr_left fun a _ => subst_var).trans (List.map_id _)
  by_cases hg : (Ps.map fun a => (val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) a ρ .var, a.subst .var)).length = T.tele.length ∧
      Good (Sys.terms hT hΓ) (Tele.instL T.tele ls) .var (Ps.map fun a => (val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) a ρ .var, a.subst .var))
  · obtain ⟨h4, h5⟩ := hs.app_code ⟨hl.1, hl.2, hle.ht ▸ hM ▸ hl.3⟩ (hI.mono hle) hKT hc' hg.1 hg.2
    have h6 := ret_snd (S := Sys.terms hT hΓ) (I := K) (L := litV (Sys.terms hT hΓ) K fun _ => 1) (v := fun _ => 1) (Δ := Tele.instL T.tele ls) (ρ := fun _ => bot) (σ := .var) (as := Ps.map fun a => (val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) a ρ .var, a.subst .var)) (by simpa using hg.1)
    rw [hsnd] at h6
    have h7 : (vars T.tele.length 0).map (·.subst (pushes .var Ps)) = Ps := by
      rw [← show Ps.length = T.tele.length by simpa using hg.1]; exact vars_pushes
    have h8 := hS.arg (c := T.const) (Δ := T.tele) (l := T.level) hm rfl hl hl.2 .rfl h4.1
    rw [h6, h7] at h8
    refine ⟨h8, fun M => ?_⟩
    show appD _ (K T.name ls) _ _ ↔ _
    rw [h5, h6]
    show _ ∧ _ ∧ M = ArgEq E n Γ T.name ls ((vars T.tele.length 0).map (·.subst (pushes .var Ps))) ↔ _
    rw [h7]
    exact ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩
  · obtain ⟨_, _, _, h4⟩ := hs.app_fn ⟨hl.1, hl.2, hle.ht ▸ hM ▸ hl.3⟩ (hI.mono hle) hKT hc' hg _ h3
    cases h4

omit hV hΓ in
theorem Declared.lv {T : TyD} (hD : Declared E T) {ls : List Level} (h : ∃ k ∈ E.consts, k.name = T.name ∧ LvOK E n k ls) : LvOK E n T.const ls := by
  obtain ⟨E', _, hle, _, hTy, _⟩ := hD
  obtain ⟨k, hk, h2, h3⟩ := h; exact hT.names k hk _ (hle.consts _ hTy.mem) h2 ▸ h3

omit hV in
theorem head_lv₁ {c : Name} {ls : List Level} {Ps : List Term} {t A : Term} (h : J E n Γ (apps (.const c ls) Ps) t A) : ∃ k ∈ E.consts, k.name = c ∧ LvOK E n k ls :=
  (head_lv (h.regular hT.sig.closed hΓ).2.1).1

/-- An application of a type constructor equals no sort. -/
theorem tycon_ne_sort {T : TyD} (hC : Con T) (hD : Declared E T) {ls : List Level} {Ps : List Term} {l : Level} {A : Term} : ¬ J E n Γ (apps (.const T.name ls) Ps) (.sort l) A := fun h => by
  obtain ⟨K, ρ, hI, hK, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have hs := sound (closed_terms hT hΓ) hI hT.sig.closed h h1
  have h3 : val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var (.lvl 0) := by rw [hs.eq]; exact .inr rfl
  have h4 := ((tycon_val hT hΓ hD hI (hK T hC) (hD.lv hT (head_lv₁ hT hΓ h)) hs.sp h3).2 _).2 rfl
  rw [hs.eq] at h4
  rcases h4 with h4 | h4 <;> cases h4

/-- An application of a type constructor equals no function type. -/
theorem tycon_ne_pi {T : TyD} (hC : Con T) (hD : Declared E T) {ls : List Level} {Ps : List Term} {B C A : Term} : ¬ J E n Γ (apps (.const T.name ls) Ps) (.pi B C) A := fun h => by
  obtain ⟨K, ρ, hI, hK, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have hs := sound (closed_terms hT hΓ) hI hT.sig.closed h h1
  have h3 : val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var (.lvl 0) := by rw [hs.eq]; exact (rfl : 0 = 0)
  have h4 := ((tycon_val hT hΓ hD hI (hK T hC) (hD.lv hT (head_lv₁ hT hΓ h)) hs.sp h3).2 _).2 rfl
  rw [hs.eq] at h4
  exact h4.elim

/-- Equal applications of type constructors have one type constructor. -/
theorem tycon_head {T T' : TyD} (hC : Con T) (hD : Declared E T) (hC' : Con T') (hD' : Declared E T') {ls ls' : List Level} {Ps Ps' : List Term} {l : Level}
    (h : J E n Γ (apps (.const T.name ls) Ps) (apps (.const T'.name ls') Ps') (.sort l)) : T.name = T'.name := by
  have hE := hT.sig.closed
  have hS := closed_terms hT hΓ
  obtain ⟨K, ρ, hI, hK, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have key {T : TyD} (hC : Con T) (hD : Declared E T) {ls : List Level} {Ps : List Term} (h : J E n Γ (apps (.const T.name ls) Ps) (apps (.const T.name ls) Ps) (.sort l)) :=
    have h0 := sound hS hI hE h h1
    have h2 : lev (Sys.terms hT hΓ).ops.θ (l.eval fun _ => 1) _ = val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var := by have h2 := h0.ret; simp only [val, R_srtC] at h2; exact h2
    tycon_val hT hΓ hD hI (hK T hC) (hD.lv hT (head_lv₁ hT hΓ h)) h0.sp ((lev_tok h2).2 rfl)
  have h4 := ((key hC hD (h.regular hE hΓ).2.1).2 _).2 rfl
  rw [(sound hS hI hE h h1).eq] at h4
  have hv := sound hS hI hE (h.regular hE hΓ).2.2 h1
  have h5 := hv.coh h4 (((key hC' hD' (h.regular hE hΓ).2.2).2 _).2 rfl)
  simp only [Co] at h5
  exact h5.2.1

/-- Equal types with the same type constructor have equal levels and equal arguments, one by one, indices included. -/
theorem tycon_inj {T : TyD} (hC : Con T) (hD : Declared E T) {ls ls' : List Level} {Ps Ps' : List Term} {l : Level} (h : J E n Γ (apps (.const T.name ls) Ps) (apps (.const T.name ls') Ps') (.sort l)) :
    LevelsEquiv ls ls' ∧ Args E n Γ .var (Tele.instL T.tele ls) Ps Ps' := by
  have hE := hT.sig.closed
  have hS := closed_terms hT hΓ
  obtain ⟨K, ρ, hI, hK, h1⟩ := terms_env hT hV hΓ (v := fun _ => 1) fun _ => Nat.one_pos
  have hm : T.const ∈ E.consts := let ⟨_, _, hle, _, hTy, _⟩ := hD; hle.consts _ hTy.mem
  have key {ls : List Level} {Ps : List Term} (hl : LvOK E n T.const ls) (h : VP (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) (apps (.const T.name ls) Ps) (.sort l) ρ .var .var) :=
    have h2 : lev (Sys.terms hT hΓ).ops.θ (l.eval fun _ => 1) _ = val (Sys.terms hT hΓ) K (litV (Sys.terms hT hΓ) K fun _ => 1) (fun _ => 1) (apps (.const T.name ls) Ps) ρ .var := by have h2 := h.ret; simp only [val, R_srtC] at h2; exact h2
    tycon_val hT hΓ hD hI (hK T hC) hl h.sp ((lev_tok h2).2 rfl)
  obtain ⟨h2, h3⟩ := head_lv h
  have hs1 := sound hS hI hE h h1
  obtain ⟨a1, a2⟩ := key (hD.lv hT h2) (sound hS hI hE (h.regular hE hΓ).2.1 h1)
  obtain ⟨b1, b2⟩ := key (hD.lv hT h3) (sound hS hI hE (h.regular hE hΓ).2.2 h1)
  have h4 := (a2 _).2 rfl
  rw [hs1.eq] at h4
  have hv := sound hS hI hE (h.regular hE hΓ).2.2 h1
  have h5 := hv.coh h4 ((b2 _).2 rfl)
  simp only [Co] at h5
  have h6 : ArgEq E n Γ T.name ls Ps ls' Ps' := h5.2.2 ▸ b1
  obtain ⟨d, hd, D, l', e1, e2, _, _, h7, h8⟩ := h6
  obtain rfl := hT.names d hd _ hm e1
  obtain ⟨rfl, _⟩ := pis_sort_inj (show pis T.tele (.sort T.level) = _ from e2)
  exact ⟨h7, h8⟩
end

/-- Injectivity in typed equality. `struct` is the case of `tycon` that typed environments need. -/
structure Inject (E : Sig) (Con : TyD → Prop) : Prop where
  level : ∀ {n Γ A A' A'' l l'}, CtxOK E n Γ → J E n Γ A A' (.sort l) → J E n Γ A A'' (.sort l') → LevelsEquiv [l] [l']
  pi : ∀ {n Γ A B A' B' T}, CtxOK E n Γ → J E n Γ (.pi A B) (.pi A' B') T → (∃ l, J E n Γ A A' (.sort l)) ∧ ∃ l, J E n (A :: Γ) B B' (.sort l)
  pi_sort : ∀ {n Γ A B l T}, CtxOK E n Γ → ¬ J E n Γ (.pi A B) (.sort l) T
  sort : ∀ {n Γ l l' T}, CtxOK E n Γ → J E n Γ (.sort l) (.sort l') T → LevelsEquiv [l] [l']
  tycon : ∀ {n Γ T ls ls' Ps Ps' l}, CtxOK E n Γ → Con T → J E n Γ (apps (.const T.name ls) Ps) (apps (.const T.name ls') Ps') (.sort l) →
    LevelsEquiv ls ls' ∧ Args E n Γ .var (Tele.instL T.tele ls) Ps Ps'
  tycon_head : ∀ {n Γ T T' ls ls' Ps Ps' l}, CtxOK E n Γ → Con T → Con T' → J E n Γ (apps (.const T.name ls) Ps) (apps (.const T'.name ls') Ps') (.sort l) → T.name = T'.name
  tycon_sort : ∀ {n Γ T ls Ps l A}, CtxOK E n Γ → Con T → ¬ J E n Γ (apps (.const T.name ls) Ps) (.sort l) A
  tycon_pi : ∀ {n Γ T ls Ps B C A}, CtxOK E n Γ → Con T → ¬ J E n Γ (apps (.const T.name ls) Ps) (.pi B C) A

theorem inject {E : Sig} {Con : TyD → Prop} (hT : TypedSig E) (hD : ∀ T, Con T → Declared E T) (hV : Values E Con) : Inject E Con where
  level hΓ h h' := level_unique hT hV hΓ h h'
  pi hΓ h := let ⟨_, _, h1, h2⟩ := pi_inj hT hV hΓ h; ⟨⟨_, h1⟩, _, h2⟩
  pi_sort hΓ := pi_ne_sort hT hV hΓ
  sort hΓ h := sort_inj hT hV hΓ h
  tycon hΓ hC h := tycon_inj hT hV hΓ hC (hD _ hC) h
  tycon_head hΓ hC hC' h := tycon_head hT hV hΓ hC (hD _ hC) hC' (hD _ hC') h
  tycon_sort hΓ hC := tycon_ne_sort hT hV hΓ hC (hD _ hC)
  tycon_pi hΓ hC := tycon_ne_pi hT hV hΓ hC (hD _ hC)

/-- The case of `tycon` for the types that have projections, for the constant as it is declared. -/
theorem Inject.struct {E : Sig} {Con : TyD → Prop} (h : Inject E Con) (hT : TypedSig E) (hC : ∀ p ∈ E.projections, ∃ T, Con T ∧ T.name = p.typeName ∧ T.const ∈ E.consts)
    {n : Nat} {Γ : Ctx} {p : Projection} {c : Const} {D : Tele} {u : Level} {ls ls' : List Level} {Ps Ps' : List Term} {l : Level} (hΓ : CtxOK E n Γ) (hp : p ∈ E.projections) (hc : c ∈ E.consts)
    (hn : c.name = p.typeName) (ht : c.type = pis D (.sort u)) (hJ : J E n Γ (apps (.const c.name ls) Ps) (apps (.const c.name ls') Ps') (.sort l)) :
    LevelsEquiv ls ls' ∧ Args E n Γ .var (D.map (·.instL ls)) Ps Ps' := by
  obtain ⟨T, h1, h2, h3⟩ := hC p hp
  obtain rfl := hT.names c hc _ h3 (hn.trans h2.symm)
  obtain ⟨rfl, _⟩ := pis_sort_inj (show pis T.tele (.sort T.level) = _ from ht)
  exact h.tycon hΓ h1 hJ

/-! ### The empty environment -/

end Inj
