module

public import Soulgem.Rules.TShapes

/-! Values along the declarations of an environment, within a budget. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)
open TE (Ready)

variable {H : Name → Nat} {M : Nat}

/-- The height of the quotient constants. -/
abbrev qk (H : Name → Nat) : Nat := H `Quot + 2

/-- Values of the constants of `E`. The values of types and constructors are their codes. -/
structure Vals (H : Name → Nat) (M : Nat) {Ω : Sig} {n : Nat} (S : Sys Ω n) (v : Nat → Nat) (E : Env) (K : Itp) : Prop where
  ok : IOK (TE.sg H M E) S K (litV S K v) v
  ty : ∀ B, .induct B ∈ E → ∀ f ∈ B.own, TyVal S v K (tyD H B f)
  ct : ∀ B, .induct B ∈ E → ∀ f ∈ B.own, ∀ c ∈ f.ctors, DVal S v K ((ctD H B f c).dc S v)
  qt : ∀ o, .quot o ∈ E → TyVal S v K (Q.quotT o (qk H))

theorem quot_decl {o : Bool} {E : Env} (h : TE.Steps H E) (hq : .quot o ∈ E) : ∃ E', SigOK E' ∧ E'.Le (TE.sg H M E) ∧ E'.M = M ∧ TyOK E' (Q.quotT o (qk H)) := by
  induction h with
  | nil => cases hq
  | @cons E d h h1 h2 h3 ih =>
    cases hq with
    | head =>
      obtain ⟨h4, h5, h6⟩ := h2
      have hQ := Q.hq_of h5 h6
      have hE := TE.quot_known h1 h4 M
      have hn := TE.quot_new (H := H) (M := M) h3
      exact ⟨_, (Q.kA hQ hE hn).sig, (Sig.le_add.trans (Sig.le_add.trans Sig.le_addEqns)).trans (Q.sD_same (H := H) (M := M) (E := E)).2, rfl, Q.tyOK hQ hE hn⟩
    | tail _ hq => exact let ⟨E', a, b, c⟩ := ih hq; ⟨E', a, b.trans TE.le_cons, c⟩

section
variable {Ω : Sig} {n : Nat} {S : Sys Ω n} {v : Nat → Nat}

/-- Values stay values of an environment when constants are added. -/
theorem Vals.old {E : Env} (hE : TE.Steps H E) (hT : TE.TypedEnv H E) {K K' : Itp} (hV : Vals H M S v E K) (h : ∀ c, (TE.sg H M E).Has c → K c = K' c) :
    (∀ B, .induct B ∈ E → ∀ f ∈ B.own, TyVal S v K' (tyD H B f)) ∧ (∀ B, .induct B ∈ E → ∀ f ∈ B.own, ∀ c ∈ f.ctors, DVal S v K' ((ctD H B f c).dc S v)) ∧ (∀ o, .quot o ∈ E → TyVal S v K' (Q.quotT o (qk H))) := by
  have hs := hT.at M
  refine ⟨fun B hB f hf => ?_, fun B hB f hf c hc => ?_, fun o hq => ?_⟩
  · obtain ⟨E', _, _, hb, hle⟩ := hE.mem hB
    exact (hV.ty B hB f hf).old ((tyOK hb.lvl hb.bj hb.g₁ hb.n₁ hf).mono ((le₁ hb).trans (hle M))) hs h
  · obtain ⟨E', _, _, hb, hle⟩ := hE.mem hB
    have hm : ((ctD H B f c).dc S v).const ∈ (TE.sg H M E).consts := by
      show Parts.ctC (ctD H B f c) ∈ _
      rw [ctC_eq (hb.bj.own f hf)]
      exact ((le₂ hb).trans (hle M)).const _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc, rfl⟩⟩))
    exact (ctOK hb.lvl hb.bj hb.g₁ hf hc).old (hV.ct B hB f hf c hc) (ok₁ (M := M) hb) hs ((le₁ hb).trans (hle M)) hm h
  · obtain ⟨E', _, h2, _, h3⟩ := quot_decl (M := M) hE hq
    exact (hV.qt o hq).old (h3.mono h2) hs h

theorem Vals.nil : ∃ K, Vals H M S v [] K := ⟨fun _ _ => bot, ⟨nofun, nofun, nofun, litV_expand, nofun, nofun⟩, nofun, nofun, nofun⟩

variable (hΩ : SigOK Ω) (hM : Ω.M = M) (hS : Closed Ω S)
include hΩ hM hS

/-! ### Axioms, definitions, theorems -/

/-- A single constant with a value or without one. -/
theorem vals_one {E : Env} {d : Decl} {K : Itp} (hE : TE.Steps H E) (hT : TE.TypedEnv H E) (hle : (TE.sg H M (d :: E)).Le Ω) (hV : Vals H M S v E K) {c : Const}
    (hc : d.consts = [c]) (hp : d.projections = []) (hpp : d.proofProjections = []) (hd : ∀ B, d ≠ .induct B) (hd' : ∀ o, d ≠ .quot o) (hty : TE.ConstTyped (TE.sg H 0 E) c) (hN : ((Env.consts (d :: E)).map (·.name)).Nodup)
    (g : Itp → List Level → Bdy) (hg : DCOK (TE.sg H M E) S v (fun K' => (∀ c, (TE.sg H M E).Has c → K' c = K c) ∧ IOK ((TE.sg H M E).add [c]) S K' (litV S K' v) v) ⟨c.name, c.univs, [], c.type, g⟩)
    (hq : ∀ K', (∀ c, (TE.sg H M E).Has c → K' c = K c) → IOK ((TE.sg H M E).add [c]) S K' (litV S K' v) v → DVal S v K' ⟨c.name, c.univs, [], c.type, g⟩ → ∀ q ∈ d.eqns, EqnC ((TE.sg H M E).add [c]) S v K' (litV S K' v) q) :
    ∃ K', Vals H M S v (d :: E) K' := by
  have hs := hT.at M
  have hcs : ∀ x, x ∈ d.consts ++ E.consts ↔ x ∈ E.consts ++ [c] := fun x => by rw [hc, List.mem_append, List.mem_append, or_comm]
  have hnew : New (TE.sg H M E) [c] := new_of (by have : (TE.axs [c] (TE.sg H M E)).consts = Env.consts (d :: E) := (show c :: E.consts = d.consts ++ E.consts by rw [hc]; rfl)
                                                  rw [this]; exact hN) fun c' h => by cases List.mem_singleton.1 h; exact hty
  have hle' : ((TE.sg H M E).add [c]).Le Ω := Sig.Le.trans (E' := TE.sg H M (d :: E))
    ⟨fun x h => (hcs x).2 h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, rfl, Nat.le_refl _⟩ hle
  have hle₂ : (TE.sg H M (d :: E)).Le (((TE.sg H M E).add [c]).addEqns d.eqns) :=
    ⟨fun x h => (hcs x).1 h, fun _ h => List.mem_append.2 (List.mem_append.1 h).symm, fun p h => (List.mem_append.1 h).elim (fun h => by rw [hp] at h; cases h) id, fun p h => (List.mem_append.1 h).elim (fun h => by rw [hpp] at h; cases h) id, rfl, Nat.le_refl _⟩
  obtain ⟨K', h1, h2, h3⟩ := defs_extend (ds := [⟨c.name, c.univs, [], c.type, g⟩]) hs hnew (by simp) (hS.mono hle') hV.ok (fun d hd => by cases List.mem_singleton.1 hd; exact hg)
  have hold := hV.old hE hT fun c hc => (h1 c hc).symm
  have hm (B : Block) (h : .induct B ∈ d :: E) : .induct B ∈ E := by
    cases h with
    | head => exact (hd B rfl).elim
    | tail _ h => exact h
  exact ⟨K', ⟨(h2.addEqns (hq K' h1 h2 (h3 _ (.head _)))).mono hle₂, fun B hB => hold.1 B (hm B hB), fun B hB => hold.2.1 B (hm B hB), fun o hq => hold.2.2 o (by
    cases hq with
    | head => exact (hd' _ rfl).elim
    | tail _ h => exact h)⟩⟩

/-- A constant without a value. -/
theorem vals_none {E : Env} {d : Decl} {K : Itp} (hE : TE.Steps H E) (hT : TE.TypedEnv H E) (hle : (TE.sg H M (d :: E)).Le Ω) (hV : Vals H M S v E K) {c : Const}
    (hc : d.consts = [c]) (hp : d.projections = []) (hpp : d.proofProjections = []) (hq : d.eqns = []) (hd : ∀ B, d ≠ .induct B) (hd' : ∀ o, d ≠ .quot o) (hty : TE.ConstTyped (TE.sg H 0 E) c) (hN : ((Env.consts (d :: E)).map (·.name)).Nodup) :
    ∃ K', Vals H M S v (d :: E) K' := by
  refine vals_one hΩ hM hS hE hT hle hV hc hp hpp hd hd' hty hN (fun _ _ _ _ => bot) ⟨trivial, hty.imp fun _ h => h, fun _ _ _ _ _ _ => cont_const, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => coh_bot⟩ ?_
  intro _ _ _ _ q h; rw [hq] at h; cases h

/-- A definition has the value of its body. -/
theorem vals_def {E : Env} {K : Itp} (hE : TE.Steps H E) (hT : TE.TypedEnv H E) {c : Name} {m : Nat} {A e : Term} (hle : (TE.sg H M (.def c m A e :: E)).Le Ω) (hV : Vals H M S v E K)
    (hty : TE.ConstTyped (TE.sg H 0 E) ⟨c, m, A⟩) (he : J (TE.sg H (H c + 2) E) m [] e e A) (hN : ((Env.consts (.def c m A e :: E)).map (·.name)).Nodup) :
    ∃ K', Vals H M S v (.def c m A e :: E) K' := by
  have hs := hT.at M
  have hSE : Closed (TE.sg H M E) S := hS.mono ((TE.le_cons.trans hle))
  have hv₀ {ls ls' : List Level} (hl : ls.length = m) (h1 : ∀ l ∈ ls, l.Scoped n) (h2 : ∀ l ∈ ls', l.Scoped n) (hq : LevelsEquiv ls ls') (hf : Fits (H c + 2) M ls) : J (TE.sg H M E) n [] (e.instL ls) (e.instL ls') (A.instL ls) :=
    J.lv (E := TE.sg H M E) (k := H c + 2) hs.closed hs.lev hl h1 h2 hq hf (Γ := []) trivial he
  have hv {K' : Itp} (hI : IOK ((TE.sg H M E).add [⟨c, m, A⟩]) S K' (litV S K' v) v) {ls ls' : List Level} (hl : ls.length = m) (h1 : ∀ l ∈ ls, l.Scoped n) (h2 : ∀ l ∈ ls', l.Scoped n) (hq : LevelsEquiv ls ls')
      (hf : Fits (H c + 2) M ls) := sound hSE (hI.mono Sig.le_add) hs.closed (hv₀ hl h1 h2 hq hf) (EnvOK.nil (ρ := fun _ => bot) (σ := .var) (σ' := .var))
  refine vals_one hΩ hM hS hE hT hle hV (c := ⟨c, m, A⟩) rfl rfl rfl nofun nofun hty hN (fun K' ls _ _ => val S K' (litV S K' v) v (e.instL ls) (fun _ => bot) .var)
    ⟨trivial, hty.imp fun _ h => h, fun ls J ρ σ hJ hρ => contB_val hJ fun _ => cont_const, fun K' hK ls ls' hl hl' hq _ _ _ _ => (hv hK.2 hl.1 hl.2 hl'.2 hq hl.3).eq, fun K' hK ls hl _ _ _ => (hv hK.2 hl.1 hl.2 hl.2 .rfl hl.3).coh⟩ ?_
  intro K' h1 h2 h3 q hq ls hl hsc hft ρ σ
  cases List.mem_singleton.1 hq
  obtain ⟨k, hk, hft⟩ := hft
  have hk : k = H c + 2 := hk
  subst hk
  have hft : Fits (H c + 2) M ls := hft
  have e1 : (Term.const c (Level.params m)).instL ls = .const c ls := by simp only [instL]; rw [params_inst hl]
  have h4 := hv h2 hl hsc hsc .rfl hft
  have hcl : (e.instL ls).subst .var = e.instL ls := LeanRules.Term.subst_var
  have h5 : Inj.val S K' (litV S K' v) v (e.instL ls) ρ σ = Inj.val S K' (litV S K' v) v (e.instL ls) (fun _ => bot) .var :=
    val_closed (Below.closed (below_instL.2 (J.free hs.closed.at he).1))
  show Inj.val S K' (litV S K' v) v ((Term.const c (Level.params m)).instL ls) ρ σ = Inj.val S K' (litV S K' v) v (e.instL ls) ρ σ
  rw [e1, h5]
  refine (h3 ls).trans ?_
  have hle₁ : (TE.sg H M E).Le Ω := TE.le_cons.trans hle
  obtain ⟨l, hA⟩ := hty
  have hA : J (TE.sg H M E) n [] (A.instL ls) (A.instL ls) _ := J.lv (E := TE.sg H M E) (k := H c + 2) hs.closed hs.lev hl hsc hsc .rfl hft (Γ := []) trivial hA
  have hcm : (⟨c, m, A⟩ : Const) ∈ Ω.consts := hle.const _ (.head _)
  have hqm : (⟨m, .const c (Level.params m), e⟩ : Eqn) ∈ Ω.eqns := hle.eqn _ (.head _)
  have hf₁ : Fits (H c + 2) Ω.M ls := hM ▸ hft
  have h7 : J Ω n [] (.const c ls) (.const c ls) (A.instL ls) := .const (c := ⟨c, m, A⟩) hcm hl hsc hsc .rfl (hle.ht ▸ hf₁) (hA.mono hle₁)
  have h8 := (hv₀ hl hsc hsc .rfl hft).mono hle₁
  have h9 : J Ω n [] (.const c ls) (e.instL ls) (A.instL ls) := by
    have := J.eqn (q := ⟨m, .const c (Level.params m), e⟩) (ls := ls) hqm hl hsc ⟨H c + 2, by rw [← hle.ht]; exact rfl, hf₁⟩ (Γ := []) (A := A.instL ls) (e1.symm ▸ h7) h8
    rwa [e1] at this
  have h10 := Sys.cls_eq (hS.sub h9 (Δ := []) (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩)
  simp only [LeanRules.Term.subst_var] at h10
  have h11 := h4.ret
  simp only [LeanRules.Term.subst_var] at h11
  show R S.ops (Inj.val S K' (litV S K' v) v (A.instL ls) (fun _ => bot) .var) (Inj.val S K' (litV S K' v) v (e.instL ls) (fun _ => bot) .var) (S.cls (A.instL ls) (.const c ls)) = _
  rw [h10]; exact h11

/-! ### Blocks and quotients -/

theorem vals_block {E : Env} {B : Block} {K : Itp} (hE : TE.Steps H (.induct B :: E)) (hle : (TE.sg H M (.induct B :: E)).Le Ω) (hV : Vals H M S v E K) :
    ∃ K', Vals H M S v (.induct B :: E) K' := by
  obtain ⟨t, Con, hB⟩ := hE.blk
  obtain ⟨K', h1, h2, h3, h4⟩ := block_step (parts_ok hB hΩ hM hle) (same₁ hB) (same₂ hB) (same₃ hB) (same₄ hB) (same₅ hB).1 hS hV.ok (by
    rintro _ ⟨B', hB', f, hf, c, hc, rfl⟩
    exact ⟨hV.ty B' hB' f hf, hV.ct B' hB' f hf c hc⟩)
  have h5 := hV.old hB.steps hB.typed fun c hc => (h1 c hc).symm
  refine ⟨K', h2, fun B' hB' f hf => ?_, fun B' hB' f hf c hc => ?_, fun o hq => h5.2.2 o (by cases hq with | tail _ h => exact h)⟩
  · cases hB' with
    | head => exact h3 _ (List.mem_map_of_mem hf)
    | tail _ h => exact h5.1 B' h f hf
  · cases hB' with
    | head => exact (h4 _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hc⟩)).2
    | tail _ h => exact h5.2.1 B' h f hf c hc

theorem vals_quot {o : Bool} (hv : ∀ i, 0 < v i) {E : Env} {K : Itp} (hE : TE.Steps H E) (hT : TE.TypedEnv H E) (hd : TE.DeclJ H E (.quot o)) (hle : (TE.sg H M (.quot o :: E)).Le Ω) (hV : Vals H M S v E K)
    (hN : ((Env.consts (.quot o :: E)).map (·.name)).Nodup) : ∃ K', Vals H M S v (.quot o :: E) K' := by
  obtain ⟨h4, h5, h6⟩ := hd
  obtain ⟨K', h1, h2, h3, _⟩ := Q.quot_step (E := TE.sg H M E) (E₁ := Ω) (Q.hq_of h5 h6) (TE.quot_known hT h4 M) (TE.quot_new hN) hΩ (Q.sD_same.2.trans hle) hS hv hM.symm hV.ok
  have h5 := hV.old hE hT fun c hc => (h1 c hc).symm
  have hm (B : Block) (h : .induct B ∈ Decl.quot o :: E) : .induct B ∈ E := by cases h with | tail _ h => exact h
  refine ⟨K', h2.mono Q.sD_same.1, fun B hB => h5.1 B (hm B hB), fun B hB => h5.2.1 B (hm B hB), fun o' hq => ?_⟩
  cases hq with
  | head => exact h3
  | tail _ hq => exact h5.2.2 o' hq

/-- The constants of an accepted environment have values. -/
theorem vals_steps (hv : ∀ i, 0 < v i) {E : Env} (hE : TE.Steps H E) (hle : (TE.sg H M E).Le Ω) : ∃ K, Vals H M S v E K := by
  induction hE with
  | nil => exact Vals.nil
  | @cons E d h h1 h2 h3 ih =>
    obtain ⟨K, hV⟩ := ih (TE.le_cons.trans hle)
    cases d with
    | «axiom» c m A | «opaque» c m A e | «theorem» c m A e => exact vals_none hΩ hM hS h h1 hle hV rfl rfl rfl rfl nofun nofun h2 h3
    | «def» c m A e => exact vals_def hΩ hM hS h h1 hle hV h2.1 h2.2 h3
    | proofProjs B =>
      have hm (B' : Block) (h : .induct B' ∈ Decl.proofProjs B :: E) : .induct B' ∈ E := by cases h with | tail _ h => exact h
      have hq (o : Bool) (h : .quot o ∈ Decl.proofProjs B :: E) : .quot o ∈ E := by cases h with | tail _ h => exact h
      exact ⟨K, ⟨fun c hc ls ls' h => hV.ok.const_eq c hc ls ls' ⟨h.1, h.2, h.3⟩, fun c hc ls h => hV.ok.const_coh c hc ls ⟨h.1, h.2, h.3⟩, fun c hc ls h => hV.ok.const_ty c hc ls ⟨h.1, h.2, h.3⟩, hV.ok.lit, hV.ok.eqn, hV.ok.proj⟩, fun B h => hV.ty B (hm B h), fun B h => hV.ct B (hm B h), fun o h => hV.qt o (hq o h)⟩
    | quot o => exact vals_quot hΩ hM hS hv h h1 h2 hle hV h3
    | induct B => exact vals_block hΩ hM hS (.cons h h1 h2 h3) hle hV
end

/-! ### Injectivity -/

theorem levels_lams {n : Nat} {Δ : Tele} {b : Term} (h : ∀ C ∈ Δ, LScoped n C) (h' : LScoped n b) : LScoped n (lams Δ b) := by
  induction Δ with
  | nil => exact h'
  | cons B Δ ih => exact ⟨h B (.head _), ih fun C hC => h C (.tail _ hC)⟩

/-- The types of the blocks of `E`, and `Quot`. -/
def TyIn (H : Name → Nat) (E : Env) (T : TyD) : Prop := (∃ B, .induct B ∈ E ∧ ∃ f ∈ B.own, T = tyD H B f) ∨ ∃ o, .quot o ∈ E ∧ T = Q.quotT o (qk H)

section
variable {E : Env} (hE : TE.Steps H E) (hT : TE.TypedEnv H E)
include hE hT

theorem values : Values (TE.sg H M E) (TyIn H E) := fun n S hS v hv => by
  obtain ⟨K, h⟩ := vals_steps (M := M) (hT.at M) rfl hS (v := v) hv hE .refl
  exact ⟨K, h.ok, fun T hT => hT.elim (fun ⟨B, hB, f, hf, e⟩ => e ▸ h.ty B hB f hf) fun ⟨o, hq, e⟩ => e ▸ h.qt o hq⟩

theorem declared : ∀ T, TyIn H E T → Declared (TE.sg H M E) T := by
  rintro T (⟨B, hB, f, hf, rfl⟩ | ⟨o, hq, rfl⟩)
  · obtain ⟨E', _, _, hb, h1⟩ := hE.mem hB
    exact ⟨_, ok₁ (M := M) hb, (le₁ hb).trans (h1 M), rfl, tyOK hb.lvl hb.bj hb.g₁ hb.n₁ hf, projs_mem hb (hT.at M) (h1 M) hf⟩
  · obtain ⟨E', h1, h2, h3, h4⟩ := quot_decl (M := M) hE hq
    exact ⟨E', h1, h2, h3, h4, nofun⟩

theorem proj_type {p : Projection} (hp : p ∈ E.projections) : ∃ B, .induct B ∈ E ∧ ∃ f ∈ B.own, p.typeName = f.name ∧ (tyD H B f).const ∈ E.consts ∧ p.univs = B.univs ∧
    (tyD H B f).const.type = pis B.params (.sort B.level) ∧ ∃ l, J (TE.sg H (TE.pjH H p.typeName) E) p.univs [] p.type p.type (pis (B.params ++ [f.at B f.name]) (.sort l)) := by
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
  cases d with
  | induct B =>
    obtain ⟨f, C, l, h1⟩ := hT.proj B hd p hp
    refine ⟨B, hd, f, h1.own.1, h1.name, List.mem_flatMap.2 ⟨_, hd, List.mem_append_left _ (List.mem_append_left _ (by rw [tyD_const]; exact List.mem_map_of_mem h1.own.1))⟩, h1.univs, ?_, l, ?_⟩
    · rw [tyD_const]; simp only [Block.famType, h1.own.2.2]; rfl
    · rw [h1.type, h1.univs]
      have hl := h1.typed.levels.2.2
      exact lams_ty (B := .sort l) (Γ := []) h1.tele (TE.srt_ty hl h1.level.2) (by simpa using h1.typed)
  | _ => cases hp

/-- A projection is given by its type and its number. -/
theorem pj_uniq {p p' : Projection} (hp : p ∈ E.projections) (hp' : p' ∈ E.projections) (e : p.typeName = p'.typeName) (e' : p.index = p'.index) : p = p' := by
  clear hT
  induction hE with
  | nil => cases hp
  | @cons E d _ _ hd hN ih =>
    have hE {q : Projection} (hq : q ∈ Env.projections E) : q.typeName ∈ (Env.consts E).map (·.name) := by
      obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨c, hc, e⟩ := List.mem_map.1 (TE.pj_const hq)
      exact List.mem_map.2 ⟨c, List.mem_flatMap.2 ⟨d, hd, hc⟩, e⟩
    have hN' : ((d.consts ++ Env.consts E).map (·.name)).Nodup := hN
    rw [List.map_append] at hN'
    have hd' := (List.nodup_append.1 hN').2.2
    rcases List.mem_append.1 hp with h1 | h1 <;> rcases List.mem_append.1 hp' with h2 | h2
    · cases d <;> first | cases h1; done | skip
      rename_i B
      obtain ⟨f, hf, hh, c, hc, i, A, hA, rfl⟩ := TE.pj_mem h1
      obtain ⟨f', hf', _, c', hc', i', A', hA', rfl⟩ := TE.pj_mem h2
      have hO : (B.own.map (·.name)).Nodup := by
        have := (List.nodup_append.1 hN').1
        simp only [Decl.consts, List.map_append, Block.typeConsts, List.map_map, List.append_assoc] at this
        exact (List.nodup_append.1 this).1
      obtain rfl := TE.name_inj' hO hf hf' e
      obtain ⟨hl, _⟩ := hd.1.proj f hf hh
      obtain ⟨c₀, hc₀⟩ := List.length_eq_one_iff.1 hl
      rw [hc₀] at hc hc'
      cases List.mem_singleton.1 hc; cases List.mem_singleton.1 hc'
      obtain rfl : i = i' := e'
      cases hA.symm.trans hA'; rfl
    · exact (hd' _ (TE.pj_const h1) _ (hE h2) e).elim
    · exact (hd' _ (TE.pj_const h2) _ (hE h1) e.symm).elim
    · exact ih h1 h2

theorem typedSig : TypedSig (TE.sg H M E) where
  sig := hT.at M
  const c hc := (hT.const c hc).imp fun _ h => h
  names c hc d hd e := TE.name_inj' hE.names hc hd e
  prj p hp q hq e e' := pj_uniq hE hT hp hq e e'
  fam p hp := by
    obtain ⟨B, hB, f, hf, h1, h2, h3, h4, l, h5⟩ := proj_type hE hT hp
    refine ⟨_, h2, B.params, B.level, l, h1.symm, h3.symm, h4, fun k hk => ?_⟩
    have hk : k = TE.pjH H p.typeName := hk
    obtain ⟨E', _, _, hb, _⟩ := hE.mem hB
    rw [TE.own_at (hb.bj.own f hf), ← h3] at h5
    rw [hk]; exact h5

theorem prf_block {p : ProofProjection} (hp : p ∈ E.proofProjections) : ∃ B, B.level.AlwaysProp ∧ .induct B ∈ E ∧ p ∈ B.proofProjections := by
  clear hT
  induction hE with
  | nil => cases hp
  | @cons E d _ _ hd _ ih =>
    rcases List.mem_append.1 hp with h | h
    · cases d with
      | proofProjs B => exact ⟨B, hd.1, .tail _ hd.2.1, h⟩
      | _ => cases h
    · exact let ⟨B, h1, h2, h3⟩ := ih h; ⟨B, h1, .tail _ h2, h3⟩

/-- What the rule for projections to proofs needs of the environment. -/
theorem prf_ok {p : ProofProjection} (hp : p ∈ E.proofProjections) : PrfOK (TE.sg H M E) p ∧ ∃ T, TyIn H E T ∧ T.name = p.typeName ∧ T.const ∈ E.consts ∧ T.level.AlwaysProp := by
  obtain ⟨B, h0, hB, hp'⟩ := prf_block hE hT hp
  obtain ⟨f, hf, _, hi, c, hc, i, A, hA, rfl⟩ := TE.prf_mem hp'
  obtain ⟨E', _, _, hb, _⟩ := hE.mem hB
  have hcc : c ∈ f.ctors := hc ▸ .head _
  have hm : (tyD H B f).const ∈ E.consts := List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_left _ (by rw [tyD_const]; exact List.mem_map_of_mem hf))⟩
  have hm' : ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ ∈ E.consts :=
    List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hcc, rfl⟩⟩))⟩
  have ho := TE.own_at (B := B) (hb.bj.own f hf) (c := f.name)
  obtain ⟨_, h1⟩ := hT.const _ hm'
  obtain ⟨h2, h3⟩ := TE.levels_pis.1 h1.levels.1
  have h4 := (TE.levels_pis.1 h3).1 A (List.mem_of_getElem? hA)
  have hv {k : Nat} : ∀ a ∈ lst Term.var k, LScoped B.univs a := fun a ha => by
    simp only [lst, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; trivial
  have h5 : LScoped B.univs (f.at B f.name) := by rw [ho]; exact all_apps.2 ⟨Level.params_scoped, hv⟩
  have h6 : ∀ C ∈ B.params ++ [f.at B f.name], LScoped B.univs C := fun C hC => (List.mem_append.1 hC).elim (h2 C) fun h => List.mem_singleton.1 h ▸ h5
  have ht : (tyD H B f).const.type = pis B.params (.sort B.level) := by rw [tyD_const]; simp only [Block.famType, hi]; rfl
  refine ⟨⟨hp, ⟨levels_lams h6 (All.subst h4 fun v => ?_), TE.levels_pis.2 ⟨h6, trivial⟩, fun l hl => ?_⟩, _, hm, rfl, rfl, B.params, B.level, ht, by rw [ho]; rfl⟩,
    _, .inl ⟨B, hB, f, hf, rfl⟩, rfl, hm, h0⟩
  · rw [TE.prs_lst]; dsimp only; split <;> trivial
  · obtain ⟨⟨a, q⟩, ha, hl⟩ := List.mem_filterMap.1 hl
    dsimp only at hl
    split at hl <;> cases hl
    obtain ⟨j, hj⟩ := TE.mem_fams_get (List.mem_append_left _ hf)
    obtain ⟨_, _, h7⟩ := (TE.ctorF hb.bj hb.g₁ hj hcc).lev q a (List.mem_zipIdx_iff_getElem?.1 ha)
    exact h7.levels.2.2

/-- A family of an accepted environment is that of one block. -/
theorem fam_uniq {B B' : Block} (hB : .induct B ∈ E) (hB' : .induct B' ∈ E) {f f' : Family} (hf : f ∈ B.own) (hf' : f' ∈ B'.own) (e : f.name = f'.name) : B = B' ∧ f = f' := by
  clear hT
  induction hE with
  | nil => cases hB
  | @cons E d _ _ hd hN ih =>
    have mem {B : Block} {f : Family} (hf : f ∈ B.own) : f.name ∈ (Decl.consts (.induct B)).map (·.name) :=
      List.mem_map.2 ⟨⟨f.name, B.univs, pis B.params (B.famType f)⟩, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)), rfl⟩
    have up {B : Block} (hB : .induct B ∈ E) {f : Family} (hf : f ∈ B.own) : f.name ∈ (Env.consts E).map (·.name) := by
      obtain ⟨c, hc, e⟩ := List.mem_map.1 (mem hf); exact List.mem_map.2 ⟨c, List.mem_flatMap.2 ⟨_, hB, hc⟩, e⟩
    have hN' : ((d.consts ++ Env.consts E).map (·.name)).Nodup := hN
    rw [List.map_append] at hN'
    have hd' := (List.nodup_append.1 hN').2.2
    cases hB with
    | head => cases hB' with
      | head =>
        have hO : (B.own.map (·.name)).Nodup := by
          have := (List.nodup_append.1 hN').1
          simp only [Decl.consts, List.map_append, Block.typeConsts, List.map_map, List.append_assoc] at this
          exact (List.nodup_append.1 this).1
        exact ⟨rfl, TE.name_inj' hO hf hf' e⟩
      | tail _ hB' => exact (hd' _ (mem hf) _ (up hB' hf') e).elim
    | tail _ hB => cases hB' with
      | head => exact (hd' _ (mem hf') _ (up hB hf) e.symm).elim
      | tail _ hB' => exact ih hB hB'

theorem ready : Ready (TE.sg H M E) (TyIn H E) where
  typed := typedSig hE hT
  inj := inject (typedSig hE hT) (declared hE hT) (values hE hT)
  con p hp := by
    obtain ⟨B, hB, f, hf, h1, h2, _⟩ := proj_type hE hT hp
    exact ⟨_, .inl ⟨B, hB, f, hf, rfl⟩, h1.symm, h2⟩
  prf p hp := (prf_ok hE hT hp).1
  conP p hp := (prf_ok (M := M) hE hT hp).2
  prjP p hp q hq e e' := by
    obtain ⟨B, _, hB, hp⟩ := prf_block hE hT hp; obtain ⟨B', _, hB', hq⟩ := prf_block hE hT hq
    obtain ⟨f, hf, _, _, c, hc, i, A, hA, rfl⟩ := TE.prf_mem hp; obtain ⟨f', hf', _, _, c', hc', i', A', hA', rfl⟩ := TE.prf_mem hq
    obtain ⟨rfl, rfl⟩ := fam_uniq hE hT hB hB' hf hf' e
    obtain rfl : i = i' := e'
    cases hc.symm.trans hc'; cases hA.symm.trans hA'; rfl
  disj p hp q hq e e' := by
    obtain ⟨B', _, hB', hq⟩ := prf_block hE hT hq
    obtain ⟨f', hf', hn, _, _, _, _, _, _, rfl⟩ := TE.prf_mem hq
    obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
    cases d with
    | induct B =>
      obtain ⟨f, hf, hh, _, _, _, _, _, rfl⟩ := TE.pj_mem hp
      obtain ⟨rfl, rfl⟩ := fam_uniq hE hT hd hB' hf hf' e
      exact hn hh
    | _ => cases hp
end

/-- The model that the premises of the rules ask for. -/
theorem model : TE.Model H := fun _ hE hT _ => ⟨_, ready hE hT⟩
end Inj
