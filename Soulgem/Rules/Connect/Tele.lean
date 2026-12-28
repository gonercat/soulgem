module

public import Soulgem.Rules.Connect.Walks
public import Soulgem.Rules.Connect.Fresh

/-! Telescopes with the levels of their entries. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

variable {o : Bool}

variable {E : LeanRules.Env} {n : Nat}

def TeleAt (E : LeanRules.Env) (n : Nat) : Ctx → Tele → List Level → Prop
  | _, [], ls => ls = []
  | _, _ :: _, [] => False
  | Γ, A :: Δ, l :: ls => HasType E n Γ A (.sort l) ∧ TeleAt E n (A :: Γ) Δ ls

theorem teleAt_of : ∀ {Δ : Tele} {ls : List Level} {Γ : Ctx}, Δ.length = ls.length →
    (∀ (j : Nat) A l, Δ[j]? = some A → ls[j]? = some l → HasType E n ((Δ.take j).reverse ++ Γ) A (.sort l)) → TeleAt E n Γ Δ ls
  | [], ls, _, h, _ => List.eq_nil_of_length_eq_zero h.symm
  | _ :: _, [], _, h, _ => by cases h
  | A :: Δ, l :: ls, Γ, h, h1 => ⟨by simpa using h1 0 A l rfl rfl, teleAt_of (by simpa using h) fun j B m hB hm => by simpa using h1 (j + 1) B m hB hm⟩

def Tele.sub (Δ : Tele) (σ : Nat → Term) : Tele := Δ.mapIdx fun i A => A.subst (upn i σ)

theorem sub_cons {A : Term} {Δ : Tele} {σ : Nat → Term} : Tele.sub (A :: Δ) σ = A.subst σ :: Tele.sub Δ (Term.up σ) := by
  simp only [Tele.sub, List.mapIdx_cons, upn_zero, up_upn]

theorem TeleAt.sub (K : ClosedEnv E) : ∀ {Δ : Tele} {ls : List Level} {Γ Γ' : Ctx} {σ : Nat → Term}, Maps E n Γ Γ' σ → TeleAt E n Γ Δ ls → TeleAt E n Γ' (Tele.sub Δ σ) ls
  | [], _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, _, h => h.elim
  | A :: Δ, l :: ls, Γ, Γ', σ, hσ, h => by
    rw [sub_cons]
    exact ⟨hasType_subst K.sig hσ h.1, TeleAt.sub K (hσ.up K A) h.2⟩

theorem TeleAt.instL (hE : ScopedEnv E) {m : Nat} {us : List Level} (hn : us.length = n) (hs : ∀ u ∈ us, u.Scoped m) : ∀ {Δ : Tele} {ls : List Level} {Γ : Ctx}, CtxCnt E n Γ →
    TeleAt E n Γ Δ ls → TeleAt E m (Γ.map (·.instL us)) (Δ.map (·.instL us)) (ls.map (·.inst us))
  | [], _, _, _, h => by rw [show _ = _ from h]; rfl
  | _ :: _, [], _, _, h => h.elim
  | A :: Δ, l :: ls, Γ, hΓ, h => ⟨hasType_instL hE hn hs hΓ h.1, TeleAt.instL hE hn hs (hΓ.cons (hasType_cnt hE hΓ h.1).1) h.2⟩

section
variable (K : Books E) (R : Regular E) (I : Injective E)
include K R I

/-- Two telescopes that differ in the spelling of levels have entries of equal levels. -/
theorem tele_levels {X X' : Term} (hX : ∀ A b, X' ≠ .pi A b) : ∀ {Δ Δ' : Tele} {ls ls' : List Level} {Γ : Ctx}, CtxOK E n Γ → TeleAt E n Γ Δ ls → TeleAt E n Γ Δ' ls' →
    (pis Δ X).EqUpToLevels (pis Δ' X') → ∀ (i : Nat) l, ls[i]? = some l → ∃ l', ls'[i]? = some l' ∧ LevelsEquiv ([l]) ([l']) := by
  intro Δ
  induction hk : Δ.length generalizing Δ with
  | zero =>
    intro Δ' ls ls' Γ hΓ h _ _ i l hl
    cases List.eq_nil_of_length_eq_zero hk
    cases h; cases hl
  | succ k ih =>
    intro Δ' ls ls' Γ hΓ h h' e i l hl
    match Δ, Δ', ls, ls', h, h' with
    | [], _, _, _, _, _ => cases hk
    | A :: Δ, [], _, _, _, _ =>
      cases X' <;> first | exact absurd rfl (hX _ _) | exact (show False from e).elim
    | A :: Δ, A' :: Δ', l₀ :: ls, l₀' :: ls', h, h' =>
      have e : A.EqUpToLevels A' ∧ (pis Δ X).EqUpToLevels (pis Δ' X') := e
      have hs := (hasType_cnt K.levels (ctxOK_cnt K.levels hΓ) h'.1).1.scoped
      have ⟨h1, h2⟩ := _root_.Main.levels_typed K.wf.choose_spec hΓ h.1 e.1 hs
      have hΓ' : CtxOK E n (A :: Γ) := hΓ.cons ⟨_, h.1⟩
      cases i with
      | zero =>
        cases hl
        exact ⟨_, rfl, I.sort hΓ (K.uniq hΓ h1 h'.1)⟩
      | succ i =>
        refine ih (Δ := Δ) (Nat.succ.inj hk) (ls := ls) (ls' := ls') (Δ' := Δ') hΓ' h.2 ?_ e.2 i l hl
        have := TeleAt.sub K.closed (Γ := A' :: Γ) (Γ' := A :: Γ) (σ := .var) (fun i C hC => by
          rw [subst_var]
          cases i with
          | zero => cases hC; exact .conv (.var rfl) (defEq_shift' K.closed h2)
          | succ i => exact .var hC) h'.2
        have e0 : Tele.sub Δ' .var = Δ' := by
          refine List.ext_getElem? fun i => ?_
          have : upn i Term.var = .var := by funext j; simp only [upn_eq]; split
                                             · rfl
                                             · simp [Term.shift]; omega
          simp [Tele.sub, this, subst_var]
        rwa [e0] at this

/-- The arguments of an application stand for the variables of the binders. -/
theorem args_maps {Γ : Ctx} (hΓ : CtxOK E n Γ) {Q : Term} : ∀ {P : Tele} {as : List Term} {ρ : Nat → Term} {Γ₀ : Ctx} {f X : Term}, as.length = P.length → Maps E n Γ₀ Γ ρ →
    HasType E n Γ f ((pis P Q).subst ρ) → HasType E n Γ (apps f as) X → Maps E n (P.reverse ++ Γ₀) Γ (Laws.ext ρ as)
  | [], [], _, _, _, _, _, h, _, _ => h
  | A :: P, a :: as, ρ, Γ₀, f, X, hl, hρ, hf, h => by
    have hf : HasType E n Γ f (.pi (A.subst ρ) ((pis P Q).subst (Term.up ρ))) := hf
    obtain ⟨_, h1⟩ := head_ty (g := .app f a) h
    obtain ⟨A', B', h2, h3, -⟩ := app_ty h1 rfl
    have h4 : HasType E n Γ a (A.subst ρ) := .conv h3 (.symm (_root_.Laws.A.domain K R I hΓ hf h2))
    have h5 := HasType.app hf h4
    rw [up_inst] at h5
    have := args_maps hΓ (P := P) (as := as) (ρ := Laws.cons a ρ) (Γ₀ := A :: Γ₀) (f := .app f a) (by simpa using hl) (fun i C hC => by
      cases i with
      | zero =>
        cases hC
        have : (A.shift (0 + 1) 0).subst (Laws.cons a ρ) = A.subst ρ := by
          rw [shift_eq_subst, subst_subst]; exact subst_congr fun i => rfl
        rw [this]; exact h4
      | succ i =>
        have h6 := hρ i C hC
        refine (congrArg (HasType E n Γ (ρ i)) ?_).mp h6
        rw [shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]; exact subst_congr fun j => rfl) h5 h
    rw [List.reverse_cons, List.append_assoc]; exact this

end

/-! ### The constructors of a block of the environment -/

theorem close_ups {B : Block} {p : Nat} {t : Term} : B.close p t = t.subst (upn p (TE.clo B)) := by
  unfold Block.close
  refine subst_congr fun v => ?_
  simp only [upn_eq, TE.clo]
  split
  · rfl
  · rename_i hv
    cases hh : B.fams[B.fams.length - 1 - (v - p)]? with
    | none => have := List.getElem?_eq_none_iff.1 hh; simp only [Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega
    | some f =>
      simp only
      by_cases h : v < p + B.fams.length
      · simp only [h, ite_true, show v - p < B.fams.length by omega]
      · simp only [h, ite_false, show ¬ v - p < B.fams.length by omega, Term.shift, Nat.not_lt_zero]; congr 1; omega

/-- A family of a block of the environment has the type that the block states. -/
theorem fam_typed (K : Books E) {B : Block} (hB : .induct B ∈ E) {E₀ : LeanRules.Env} (hs : ∀ d ∈ E₀, d ∈ E) (h : Block.OK o E₀ B) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    HasType E B.univs B.params.reverse (f.at B f.name) (B.famType f) := by
  have s : Sub (typesEnv E₀ B) E := by
    have s₀ := Sub.of hs
    constructor
    · intro k hk
      obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hk
      rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨k', h3, rfl⟩ := List.mem_map.1 h1
        cases List.mem_singleton.1 h2
        exact List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_left _ h3)⟩
      · exact s₀.consts _ (List.mem_flatMap.2 ⟨d, h1, h2⟩)
    · intro k hk
      obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hk
      rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨k', h3, rfl⟩ := List.mem_map.1 h1; cases h2
      · exact s₀.eqns _ (List.mem_flatMap.2 ⟨d, h1, h2⟩)
    · intro k hk
      obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hk
      rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨k', h3, rfl⟩ := List.mem_map.1 h1; cases h2
      · exact s₀.projections _ (List.mem_flatMap.2 ⟨d, h1, h2⟩)
    · intro k hk
      obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hk
      rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨k', h3, rfl⟩ := List.mem_map.1 h1; cases h2
      · exact s₀.proofProjections _ (List.mem_flatMap.2 ⟨d, h1, h2⟩)
  by_cases hp : j < B.own.length
  · replace hf : (B.own ++ B.nested)[j]? = some f := hf
    rw [List.getElem?_append_left hp] at hf
    have hf := List.mem_of_getElem? hf
    have h1 := HasType.const (E := E) (n := B.univs) (Γ := []) (own_const hB hf) (ls := Level.params B.univs) (by simp [Level.params]) (by simp [Level.params, Level.Scoped])
    rw [Port.instL_id] at h1
    have h2 := Own.hasType_vars_apps K.closed h1
    simpa only [Family.at, h.own f hf, Term.shift, List.append_nil] using h2
  · replace hf : (B.own ++ B.nested)[j]? = some f := hf
    rw [List.getElem?_append_right (by omega)] at hf
    obtain ⟨ls, Ds, B₀, g, -, h1⟩ := h.nested _ f hf
    exact hasType_mono s h1.typed

/-- Terms at the types of the families stand for the variables of a block. -/
theorem fam_maps_at {B B' : Block} (hl : B'.fams.length = B.fams.length)
    (h : ∀ (j : Nat) f f', B.fams[j]? = some f → B'.fams[j]? = some f' → HasType E B.univs B.params.reverse (f'.at B' f'.name) (B.famType f)) (c : LeanRules.Ctor) :
    Maps E B.univs (B.ctorCtx c 0) B.params.reverse (TE.clo B') := by
  intro i A hA
  simp only [Block.ctorCtx, List.take_zero, List.map_nil, List.append_nil, List.reverse_append] at hA
  have out {k : Nat} (hk : k = B.fams.length) {X : Term} : (X.shift k 0).subst (TE.clo B') = X := by
    subst hk
    rw [shift_eq_subst, subst_subst]
    refine (subst_congr fun j => ?_).trans subst_var
    simp only [Nat.not_lt_zero, ite_false, Term.subst, TE.clo, hl, show ¬ j + B.fams.length < B.fams.length by omega, Nat.add_sub_cancel]
    split <;> rfl
  by_cases hi : i < B.fams.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi)] at hA
    simp only [List.length_mapIdx, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
    obtain ⟨f, hf, rfl⟩ := hA
    have e : (((B.famType f).shift (B.fams.length - 1 - i) 0).shift (i + 1) 0).subst (TE.clo B') = B.famType f := by
      refine Eq.trans (congrArg (Term.subst (TE.clo B')) ?_) (out (k := B.fams.length) rfl)
      rw [shift_eq_subst, shift_eq_subst, subst_subst, shift_eq_subst]
      refine subst_congr fun j => ?_
      simp only [Nat.not_lt_zero, ite_false, Term.subst]; congr 1; omega
    rw [e]
    have hf' := List.getElem?_eq_getElem (l := B'.fams) (i := B.fams.length - 1 - i) (by omega)
    simp only [TE.clo, hl, hf', hi, ite_true]
    exact h _ _ _ hf hf'
  · rw [List.getElem?_append_right (by simpa using hi)] at hA
    simp only [List.length_reverse, List.length_mapIdx] at hA
    have h1 := HasType.var (E := E) (n := B.univs) hA
    have e1 : TE.clo B' i = .var (i - B.fams.length) := by simp only [TE.clo, hl, hi, ite_false]; split <;> rfl
    rw [e1]
    refine (congrArg (HasType _ _ _ _) ?_).mpr h1
    refine Eq.trans (congrArg (Term.subst (TE.clo B')) ?_) (out (k := B.fams.length) rfl)
    rw [shift_eq_subst, shift_eq_subst, shift_eq_subst, subst_subst]
    refine subst_congr fun j => ?_
    simp only [Nat.not_lt_zero, ite_false, Term.subst]; congr 1; omega

theorem fam_maps (K : Books E) {B : Block} (hB : .induct B ∈ E) {E₀ : LeanRules.Env} (hs : ∀ d ∈ E₀, d ∈ E) (h : Block.OK o E₀ B) (c : LeanRules.Ctor) :
    Maps E B.univs (B.ctorCtx c 0) B.params.reverse (TE.clo B) :=
  fam_maps_at rfl (fun _ _ _ hf hf' => by cases hf.symm.trans hf'; exact fam_typed K hB hs h hf) c

/-- **The closed fields of a constructor in the environment, at the levels that the block states.** -/
theorem closed_tele (K : Books E) {B : Block} (hB : .induct B ∈ E) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : LeanRules.Ctor} (hc : c ∈ f.ctors) :
    TeleAt E B.univs B.params.reverse (B.types c) (c.fields.map (·.level)) := by
  obtain ⟨E₀, -, hs, h⟩ := wf_ok K.wf.choose_spec hB
  have h1 : TeleAt E B.univs (B.ctorCtx c 0) (c.fields.map (·.type)) (c.fields.map (·.level)) := teleAt_of (by simp) fun p A l hA hl => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hA hl
    obtain ⟨a, h1, rfl⟩ := hA
    obtain ⟨a', h2, rfl⟩ := hl
    cases h1.symm.trans h2
    have := ((h.ctors j f hf c hc).fields p a h1).typed
    refine (congrArg (HasType E B.univs · a.type (.sort a.level)) ?_).mp (hasType_mono (Sub.of hs) this)
    simp [Block.ctorCtx, List.map_take]
  have h2 := h1.sub K.closed (fam_maps K hB hs h c)
  have e : Tele.sub (c.fields.map (·.type)) (TE.clo B) = B.types c := by
    refine List.ext_getElem? fun i => ?_
    simp only [Tele.sub, Block.types, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    cases c.fields[i]? <;> simp [close_ups]
  rwa [e] at h2

end Soulgem.Conn
