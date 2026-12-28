module

public import Soulgem.Rules.TOwn

/-! Every family of a block is a declared type at arguments. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits blockKey)

variable {H : Name → Nat}

/-- An accepted block with what is known of its types, within its height. -/
structure Blk (H : Name → Nat) (E : Env) (B : Block) (t : Nat) (Con : TyD → Prop) : Prop where
  steps : Steps H E
  typed : TypedEnv H E
  ok : B.OK true E
  lvl : LevelD H (.induct B)
  bj : BlockJ E (bsg H E B) t B
  r₁ : Ready (E₁ (bsg H E B) B) Con
  nd : ((Env.consts (.induct B :: E)).map (·.name)).Nodup

theorem Steps.blk {E : Env} {B : Block} (h : Steps H (.induct B :: E)) : ∃ t Con, Blk H E B t Con := by
  cases h with
  | cons h h1 h2 h3 => obtain ⟨h4, h5, t, h6, Con, h7⟩ := h2; exact ⟨t, Con, h, h1, h4, h5, h6, h7, h3⟩

theorem Steps.mem {E : Env} (h : Steps H E) {B : Block} (hB : .induct B ∈ E) : ∃ E' t Con, Blk H E' B t Con ∧ ∀ M, (sg H M (.induct B :: E')).Le (sg H M E) := by
  induction h with
  | nil => cases hB
  | @cons E d h h1 h2 h3 ih =>
    cases hB with
    | head => obtain ⟨t, Con, hb⟩ := (Steps.cons h h1 h2 h3).blk; exact ⟨E, t, Con, hb, fun M => .refl⟩
    | tail _ hB => obtain ⟨E', t, Con, h7, h8⟩ := ih hB; exact ⟨E', t, Con, h7, fun M => (h8 M).trans le_cons⟩

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con)
include hB
theorem Blk.g₁ : Good (E₁ (bsg H E B) B) := hB.r₁.good
theorem Blk.n₁ : ((E₁ (bsg H E B) B).consts.map (·.name)).Nodup := types_nodup rfl hB.nd
end

/-! ### Telescopes -/

theorem apps_pi {f : Term} (hf : ∀ A B, f ≠ .pi A B) {as : List Term} : ∀ A B, apps f as ≠ .pi A B := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih nofun

/-- Telescopes whose entries are equal up to their levels. -/
def TelU : Tele → Tele → Prop
  | [], [] => True
  | A :: Δ, A' :: Δ' => A.EqUpToLevels A' ∧ TelU Δ Δ'
  | _, _ => False

theorem pis_eqv {Δ : Tele} : ∀ {Δ' : Tele} {A A' : Term}, (∀ B C, A ≠ .pi B C) → (∀ B C, A' ≠ .pi B C) → (pis Δ A).EqUpToLevels (pis Δ' A') → TelU Δ Δ' := by
  have no {A B C : Term} (h : ∀ B C, A ≠ .pi B C) : ¬ A.EqUpToLevels (.pi B C) ∧ ¬ (Term.pi B C).EqUpToLevels A := by
    cases A with
    | pi A A' => exact (h _ _ rfl).elim
    | _ => exact ⟨id, id⟩
  induction Δ with
  | nil =>
    intro Δ' A A' h h' e
    cases Δ' with
    | nil => trivial
    | cons B Δ' => exact ((no h).1 e).elim
  | cons B Δ ih =>
    intro Δ' A A' h h' e
    cases Δ' with
    | nil => exact ((no h').2 e).elim
    | cons B' Δ' => exact ⟨e.1, ih h h' e.2⟩

theorem levels_pis {n : Nat} {Δ : Tele} {A : Term} : LScoped n (pis Δ A) ↔ (∀ C ∈ Δ, LScoped n C) ∧ LScoped n A := by
  induction Δ with
  | nil => exact ⟨fun h => ⟨nofun, h⟩, fun h => h.2⟩
  | cons B Δ ih =>
    show LScoped n B ∧ LScoped n (pis Δ A) ↔ _
    rw [ih]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- A typed telescope equals one that differs from it in levels only. -/
theorem Good.telU {E : Sig} (hG : Good E) {n : Nat} {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, CtxOK E n Γ → IsTel E n Γ Δ → TelU Δ Δ' → (∀ C ∈ Δ', LScoped n C) → TelEq E n Γ Δ Δ' := by
  induction Δ with
  | nil => intro Δ' _ _ _ h _; cases Δ' with | nil => trivial | cons => exact h.elim
  | cons A Δ ih =>
    intro Δ' Γ hΓ ⟨⟨l, h1⟩, h2⟩ h hl
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' => exact ⟨⟨l, h1, hG.levels hΓ h1 h.1 (hl _ (.head _))⟩, ih (Γ := A :: Γ) ⟨⟨l, h1⟩, hΓ⟩ h2 h.2 fun C hC => hl C (.tail _ hC)⟩

theorem _root_.Inj.TelEq.length {E : Sig} {n : Nat} {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, TelEq E n Γ Δ Δ' → Δ.length = Δ'.length := by
  induction Δ with
  | nil => intro Δ' _ h; cases Δ' with | nil => rfl | cons => exact h.elim
  | cons A Δ ih => intro Δ' _ h; cases Δ' with | nil => exact h.elim | cons => exact congrArg (· + 1) (ih h.2)

/-- Arguments for a telescope and for an equal one. -/
theorem _root_.Inj.Args.telEq {E : Sig} (hE : ClosedEnv E) {n : Nat} {Γ : Ctx} {Δ : Tele} : ∀ {Δ' : Tele} {Θ : Ctx} {σ : Nat → Term} {as : List Term}, SubEq E n Γ Θ σ σ → TelEq E n Θ Δ Δ' →
    (Args E n Γ σ Δ as as ↔ Args E n Γ σ Δ' as as) := by
  induction Δ with
  | nil => intro Δ' Θ σ as _ h; cases Δ' with | nil => exact .rfl | cons => exact h.elim
  | cons A Δ ih =>
    intro Δ' Θ σ as hσ h
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' =>
      cases as with
      | nil => exact .rfl
      | cons a as =>
        obtain ⟨⟨l, _, h1⟩, h2⟩ := h
        have h3 := h1.subst hE hσ
        have h4 (ha : J E n Γ a a (A.subst σ)) := ih (hσ.snoc ha ha ha) h2 (as := as)
        exact ⟨fun h => ⟨.conv h.1 h3, (h4 h.1).1 h.2⟩, fun h => have ha := J.conv h.1 (.symmS h3); ⟨ha, (h4 ha).2 h.2⟩⟩

theorem telS_congr {E : Sig} {n : Nat} (hE : ClosedEnv E) {Δ : Tele} : ∀ {Γ : Ctx} {σ τ : Nat → Term}, IsTel E n Γ Δ → (∀ i, i < Γ.length → σ i = τ i) → telS σ Δ = telS τ Δ := by
  induction Δ with
  | nil => exact fun _ _ => rfl
  | cons A Δ ih =>
    intro Γ σ τ ⟨⟨l, h⟩, h'⟩ e
    simp only [telS]
    rw [(h.free hE).1.congr e, ih h' fun i hi => ?_]
    cases i with
    | zero => rfl
    | succ i => simp only [up, e i (Nat.lt_of_succ_lt_succ hi)]

theorem telS_id {Δ : Tele} : telS .var Δ = Δ := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => rw [telS, LeanRules.Term.subst_var, show up .var = Term.var from funext fun i => by cases i <;> rfl, ih]

theorem map_instL_params {Δ : List Term} {u : Nat} : Δ.map (·.instL (Level.params u)) = Δ := by
  exact (List.map_congr_left fun _ _ => instL_params).trans (List.map_id _)

theorem _root_.Inj.IsTel.eq {E : Sig} {n : Nat} {Δ : Tele} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → TelEq E n Γ Δ Δ := by
  induction Δ with
  | nil => exact fun _ => trivial
  | cons A Δ ih => exact fun h => ⟨h.1.imp fun _ h => ⟨h, h⟩, ih h.2⟩

/-! ### Hosts -/

/-- The family `f` of `B` is the type `g` of `B₀` at `ls`, `Ds`. -/
structure Host (H : Name → Nat) (E : Env) (B : Block) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : Prop where
  own : (f ∈ B.own ∧ B₀ = B ∧ g = f) ∨ (f ∈ B.nested ∧ .induct B₀ ∈ E)
  mem : g ∈ B₀.own
  name : g.name = f.name
  hat : ∀ x, f.at B x = apps (.const x ls) Ds
  len : ls.length = B₀.univs
  sc : ∀ l ∈ ls, l.Scoped B.univs
  con : (⟨g.name, B₀.univs, pis B₀.params (B₀.famType g)⟩ : Const) ∈ (E₁ (bsg H E B) B).consts
  fit : Fits (H g.name + 2) (H (blockKey B) + 2) ls
  cfit : ∀ c ∈ g.ctors, Fits (H (blockKey B₀) + 2) (H (blockKey B) + 2) ls
  args : Args (E₁ (bsg H E B) B) B.univs B.params.reverse .var (B₀.params.map (·.instL ls)) Ds Ds
  clen : f.ctors.length = g.ctors.length
  ctor : ∀ (i : Nat) (c c₀ : Ctor), f.ctors[i]? = some c → g.ctors[i]? = some c₀ → c.name = c₀.name ∧
    TelEq (E₁ (bsg H E B) B) B.univs B.params.reverse (B.types c) (telS (pushes .var Ds) ((B₀.types c₀).map (·.instL ls)))

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con)
include hB

theorem host_own {f : Family} (hf : f ∈ B.own) : Host H E B f (Level.params B.univs) (lst .var B.params.length) B f where
  own := .inl ⟨hf, rfl, rfl⟩
  mem := hf
  name := rfl
  hat _ := own_at (hB.bj.own f hf)
  len := params_length
  sc := scoped_params
  con := List.mem_append_left _ (List.mem_map_of_mem hf)
  fit := params_fit (hB.bj.types f hf).2
  cfit _ _ := params_fit (Nat.le_refl _)
  args := by
    have hE := hB.r₁.cl
    have hP := hB.bj.params.mono (hB.bj.up₁ (cs := B.typeConsts))
    have h1 := SubEq.args (Δ := B.params) (Θ := []) (τ := .var) (by simpa using SubEq.id hE (params_ctx hB.bj hB.g₁))
    rw [map_instL_params]
    exact h1.closed hE hP nofun
  clen := rfl
  ctor i c c₀ h h' := by
    cases h.symm.trans h'
    refine ⟨rfl, ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
    have h1 := (ctorF hB.bj hB.g₁ hj (List.mem_of_getElem? h)).tele
    rw [map_instL_params, telS_congr hB.r₁.cl h1 (τ := .var), telS_id]
    · exact h1.eq
    intro i hi
    rw [List.length_reverse] at hi
    have := congrFun (pushes_lst (k := B.params.length) (τ := .var)) i
    rw [← this]
    exact pushes_base (by rw [lst_length]; exact hi)

theorem host_nested {f : Family} (hf : f ∈ B.nested) : ∃ ls Ds B₀ g, Host H E B f ls Ds B₀ g := by
  obtain ⟨ls, Ds, B₀, g, h⟩ := hB.bj.nested f hf
  have hG₁ := hB.g₁
  have hat (x : Name) : f.at B x = apps (.const x ls) Ds := by simp only [Family.at, h.outer]
  obtain ⟨hd, hg, hgn, hl⟩ := h.decl
  have hΓ := params_ctx hB.bj hG₁
  have cg : ⟨g.name, B₀.univs, pis B₀.params (B₀.famType g)⟩ ∈ E.consts :=
    List.mem_flatMap.2 ⟨_, hd, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))⟩
  have cm : ⟨g.name, B₀.univs, pis B₀.params (B₀.famType g)⟩ ∈ (E₁ (bsg H E B) B).consts := List.mem_append_right _ cg
  have ht := h.typed
  rw [hat] at ht
  obtain ⟨T, h0⟩ := apps_head hB.r₁.cl hΓ ht
  obtain ⟨hl', hs, hft⟩ : ls.length = B₀.univs ∧ (∀ l ∈ ls, l.Scoped B.univs) ∧ Fits (H g.name + 2) (H (blockKey B) + 2) ls := by
    cases h0.gen hB.r₁ hΓ with | const hc' e h2 h3 h4 _ =>
      obtain rfl := hB.r₁.typed.names _ hc' _ cm (e.trans hgn.symm)
      exact ⟨h2, h3, h4⟩
  have h1 := J.cst (Γ := B.params.reverse) hG₁.ok cm (hG₁.typed _ cm) hl' hs hft
  rw [show (Const.mk g.name B₀.univs (pis B₀.params (B₀.famType g))).name = f.name from hgn] at h1
  have h2 := hG₁.args_of hΓ (σ := .var) (Δ := B₀.params.map (·.instL ls)) (B := (B₀.famType g).instL ls) (by rw [LeanRules.Term.subst_var, ← pis_instL]; exact h1) ht (.inl <| by simpa using hl)
  have hcl : f.ctors.length = g.ctors.length := by simpa using congrArg List.length h.inst.ctors.1
  obtain ⟨E', t', Con', hB₀, _⟩ := hB.steps.mem hd
  refine ⟨ls, Ds, B₀, g, .inr ⟨hf, hd⟩, hg, hgn, hat, hl', hs, cm, hft, fun c hc => ?_, h2, hcl, fun i c c₀ hc hc₀ => ?_⟩
  · have := h.fits c hc
    rwa [show (bsg H E B).H.c c.name = H (blockKey B₀) + 2 from congrArg (· + 2) (hB₀.lvl.con hg hc)] at this
  have h3 := congrArg (·[i]?) h.inst.ctors.1
  simp only [List.getElem?_map, hc, hc₀, Option.map_some, Option.some.injEq] at h3
  refine ⟨h3, ?_⟩
  have h4 := h.inst.ctors.2 i c c₀ hc hc₀
  rw [instMany_eq, Block.ctorType, Block.ctorType, pis_instL, pis_subst] at h4
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_right B.own hf)
  refine hG₁.telU hΓ (ctorF hB.bj hG₁ hj (List.mem_of_getElem? hc)).tele (pis_eqv ?_ ?_ h4) fun C hC => ?_
  · rw [hat, LeanRules.Term.shift_eq_subst, subst_apps, ← apps_append]; exact apps_pi (f := .const _ _) nofun
  · rw [own_at (hB₀.bj.own g hg), LeanRules.Term.shift_eq_subst, subst_apps, ← apps_append, instL_apps, subst_apps]; exact apps_pi (f := .const _ _) nofun
  · have hx : LScoped B₀.univs (pis B₀.params (B₀.ctorType g c₀)) := by
      obtain ⟨_, h5⟩ := ctors_typed hB₀.bj hB₀.g₁ ⟨c₀.name, B₀.univs, pis B₀.params (B₀.ctorType g c₀)⟩ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨c₀, List.mem_of_getElem? hc₀, rfl⟩⟩)
      exact h5.levels.1
    have h6 := (levels_pis.1 hx).2.instL hl' hs
    have hD : ∀ (as : List Term) (σ : Nat → Term), (∀ i, LScoped B.univs (σ i)) → (∀ a ∈ as, LScoped B.univs a) → ∀ i, LScoped B.univs (pushes σ as i) := by
      intro as
      induction as with
      | nil => exact fun _ h _ => h
      | cons a as ih => exact fun σ h h' => ih _ (fun i => by cases i with | zero => exact h' _ (.head _) | succ i => exact h i) fun b hb => h' b (.tail _ hb)
    have h7 := All.subst h6 (hD Ds .var (fun _ => trivial) (all_apps.1 ht.levels.1).2)
    rw [Block.ctorType, pis_instL, pis_subst] at h7
    exact (levels_pis.1 h7).1 C hC

theorem host {f : Family} (hf : f ∈ B.fams) : ∃ ls Ds B₀ g, Host H E B f ls Ds B₀ g :=
  (List.mem_append.1 hf).elim (fun h => ⟨_, _, _, _, host_own hB h⟩) (host_nested hB)

/-- The block of a host, and where its declarations are. -/
theorem Host.blk {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : Host H E B f ls Ds B₀ g) :
    ∃ E' t' Con', Blk H E' B₀ t' Con' ∧ ∀ M, (sg H M (.induct B₀ :: E')).Le (sg H M (.induct B :: E)) := by
  rcases h.own with ⟨_, rfl, _⟩ | ⟨_, h1⟩
  · exact ⟨E, _, _, hB, fun _ => .refl⟩
  · obtain ⟨E', t', Con', h2, h3⟩ := hB.steps.mem h1; exact ⟨E', t', Con', h2, fun M => (h3 M).trans le_cons⟩
end

/-! ### The level of a host -/

theorem sorts_eq {E : Sig} {Con : TyD → Prop} (hR : Ready E Con) {n : Nat} {a b : Level} {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, CtxOK E n Γ →
    TyEq E n Γ (pis Δ (.sort a)) (pis Δ' (.sort b)) → LevelsEquiv [a] [b] ∧ Δ.length = Δ'.length := by
  induction Δ with
  | nil =>
    intro Δ' Γ hΓ h
    cases Δ' with
    | nil =>
      rcases h with ⟨_, h⟩ | ⟨_, _, e, e', _, _, hq⟩
      · exact ⟨hR.inj.sort hΓ h, rfl⟩
      · cases e; cases e'; exact ⟨hq, rfl⟩
    | cons B Δ' =>
      rcases h.symm with ⟨_, h⟩ | ⟨_, _, e, _⟩
      · exact (hR.inj.pi_sort hΓ h).elim
      · cases e
  | cons A Δ ih =>
    intro Δ' Γ hΓ h
    cases Δ' with
    | nil =>
      rcases h with ⟨_, h⟩ | ⟨_, _, e, _⟩
      · exact (hR.inj.pi_sort hΓ h).elim
      · cases e
    | cons A' Δ' =>
      rcases h with ⟨_, h⟩ | ⟨_, _, e, _⟩
      · obtain ⟨⟨l1, h1⟩, _, h2⟩ := hR.inj.pi hΓ h
        exact (ih (Γ := A :: Γ) ⟨⟨_, (h1.regular hR.cl hΓ).2.1⟩, hΓ⟩ (.inl ⟨_, h2⟩)).imp id (congrArg (· + 1))
      · cases e

theorem Host.level {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con) {f : Family} (hf : f ∈ B.fams) {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (h : Host H E B f ls Ds B₀ g) :
    LevelsEquiv [B₀.level.inst ls] [B.level] ∧ g.indices.length = f.indices.length := by
  have hG₁ := hB.g₁
  have hΓ := params_ctx hB.bj hG₁
  have h1 := J.cst (Γ := B.params.reverse) hG₁.ok h.con (hG₁.typed _ h.con) h.len h.sc h.fit
  have h2 := apps_ty hB.r₁.cl hΓ (σ := .var) (Δ := B₀.params.map (·.instL ls)) (B := (B₀.famType g).instL ls) (by rw [LeanRules.Term.subst_var, ← pis_instL]; exact h1) h.args
  have h3 := fam_ty hB.bj hG₁ hf
  rw [h.hat] at h3
  have e : (Const.mk g.name B₀.univs (pis B₀.params (B₀.famType g))).name = f.name := h.name
  rw [e] at h2
  have h4 := hG₁.uniq hΓ h2 h3
  rw [Block.famType, pis_instL, pis_subst] at h4
  have h5 := sorts_eq hB.r₁ hΓ h4
  rwa [telS_length, List.length_map] at h5

/-! ### Large elimination of a type that may be a proposition -/

theorem mentions_shift {Ts : List Name} {t : Term} : ∀ {m k : Nat}, t.Mentions Ts → (t.shift m k).Mentions Ts := by
  induction t with
  | var | sort | lit => exact fun h => h.elim
  | const => exact fun h => h
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact fun h => h.imp i1 i2
  | letE _ _ _ i1 i2 i3 => exact fun h => h.imp i1 (·.imp i2 i3)
  | proj _ _ _ i => exact fun h => h.imp id i

theorem mentions_subst {Ts : List Name} {t : Term} : ∀ {v : Nat} {σ : Nat → Term}, t.hasVar v → (σ v).Mentions Ts → (t.subst σ).Mentions Ts := by
  induction t with
  | var j => intro v σ h h'; cases (beq_iff_eq.1 h : v = j); exact h'
  | sort | lit | const => intro v σ h; cases h
  | app _ _ i1 i2 => intro v σ h h'; exact ((Bool.or_eq_true _ _).mp h).imp (i1 · h') (i2 · h')
  | lam _ _ i1 i2 | pi _ _ i1 i2 => intro v σ h h'; exact ((Bool.or_eq_true _ _).mp h).imp (i1 · h') fun h => i2 (v := v + 1) h (mentions_shift h')
  | letE _ _ _ i1 i2 i3 =>
    intro v σ h h'
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ((Bool.or_eq_true _ _).mp h).elim (fun h => .inl (i1 h h')) fun h => .inr (.inl (i2 h h'))
    · exact .inr (.inr (i3 (v := v + 1) h (mentions_shift h')))
  | proj _ _ _ i => intro v σ h h'; exact .inr (i (v := v) h h')

theorem mentions_apps {Ts : List Name} {as : List Term} : ∀ {f : Term}, (apps f as).Mentions Ts ↔ f.Mentions Ts ∨ ∃ a ∈ as, a.Mentions Ts := by
  induction as with
  | nil => intro f; simp [apps]
  | cons a as ih => intro f; refine ih.trans ?_; simp [Term.Mentions, or_assoc]

/-- A family at its parameters mentions a type of the block. -/
theorem at_mentions {E : Env} {B : Block} (hB : B.OK true E) {f : Family} (hf : f ∈ B.fams) : (f.at B f.name).Mentions B.names := by
  rcases List.mem_append.1 hf with h | h
  · rw [own_at (hB.own f h)]; exact mentions_apps.2 (.inl (List.mem_map_of_mem h))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := hB.nested i f hi
    simp only [Family.at, h1]
    exact mentions_apps.2 (.inr h2.mentions)

theorem occurs_rec {E : Env} {B : Block} (hB : B.OK true E) {f f' : Family} {k : Nat} (hf : f ∈ B.fams) (hk : B.fams[k]? = some f') (h : B.occursIn k f) : B.Recursive ∧ ∃ c ∈ f.ctors, c.fields ≠ [] := by
  obtain ⟨c, hc, h1⟩ := List.any_eq_true.1 h
  obtain ⟨⟨a, p⟩, ha, h2⟩ := List.any_eq_true.1 h1
  have ha' : c.fields[p]? = some a := List.mem_zipIdx_iff_getElem?.1 ha
  refine ⟨⟨f, hf, c, hc, B.close p a.type, List.mem_of_getElem? (i := p) (by simp [Block.types, ha']), ?_⟩, c, hc, fun e => by simp [e] at ha'⟩
  rw [close_eq]
  refine mentions_subst h2 ?_
  rw [Nat.add_comm, upn_ge, clo_lt hk]
  exact mentions_shift (at_mentions hB (List.mem_of_getElem? hk))

/-- A proposition that goes into data is alone in its block, and its data stand in the indices. -/
theorem single {E : Env} {B : Block} (hB : B.OK true E) (h : B.largeElim) (hn : ¬ B.level.NeverProp) : ∃ f, B.own = [f] ∧ B.nested = [] ∧ (f.hasEta ∨ Block.DataInIndices f) := by
  rcases hB.largeElim h with (h0 | ⟨f, h1, h2⟩) | ⟨_, f, h1, h2, h3⟩
  · exact (hn h0).elim
  · refine ⟨f, h1, ?_, ?_⟩
    · cases h3 : B.nested with
      | nil => rfl
      | cons f' fs =>
        exfalso
        obtain ⟨ls, Ds, B₀, g, _, h4⟩ := hB.nested 0 f' (by rw [h3]; rfl)
        have h5 := h4.reached
        rw [h1] at h5
        obtain ⟨⟨f'', k⟩, hk, h6⟩ := List.any_eq_true.1 h5
        have hk' : B.fams[k]? = some f'' := List.mem_zipIdx_iff_getElem?.1 hk
        have h7 := (Bool.and_eq_true_iff.1 h6).2
        rw [show B.fams.take ([f].length + 0) = [f] by simp [Block.fams, h1]] at h7
        simp only [List.any_cons, List.any_nil, Bool.or_false] at h7
        obtain ⟨h8, c, hc, h9⟩ := occurs_rec hB (List.mem_append_left _ (h1 ▸ .head _)) hk' h7
        rcases h2 with h2 | h2 | ⟨_, c', h2, h10⟩
        · rw [h2] at hc; cases hc
        · exact (LeanRules.Block.eta_wide (hB.eta f (h1 ▸ .head _) h2)).2 h8
        · rw [h2] at hc; cases List.mem_singleton.1 hc; exact h9 h10
    · rcases h2 with h2 | h2 | ⟨_, c', h2, h10⟩
      · exact .inr ⟨by simp [h2], fun c hc => by simp [h2] at hc⟩
      · exact .inl h2
      · exact .inr ⟨by simp [h2], fun c hc p a ha => by rw [h2] at hc; cases List.mem_singleton.1 hc; simp [h10] at ha⟩
  · exact ⟨f, h1, h2, .inr h3⟩

end TE
