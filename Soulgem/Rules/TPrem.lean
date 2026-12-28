module

public import Soulgem.Rules.TSteps

/-! From the premises of the rules, with their costs, to typed equality. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (HTb DEb key blockKey Within Fits BlockCosts BlockCost DeclCosts Costs TeleB)

variable {H : Name → Nat}

/-- Typed declarations, one after the other. -/
inductive Steps (H : Name → Nat) : Env → Prop
  | nil : Steps H []
  | cons {E d} : Steps H E → TypedEnv H E → DeclJ H E d → ((Env.consts (d :: E)).map (·.name)).Nodup → Steps H (d :: E)

theorem DeclJ.level {E : Env} {d : Decl} (h : DeclJ H E d) : LevelD H d := by
  cases d with
  | induct B => exact h.2.1
  | quot => exact h.2.1
  | _ => trivial

theorem Steps.level {E : Env} (h : Steps H E) : Heights H E := by
  induction h with
  | nil => exact nofun
  | cons _ _ h _ ih => exact fun d hd => by cases hd with
    | head => exact h.level
    | tail _ hd => exact ih d hd

theorem Steps.keys {E : Env} (h : Steps H E) : Keys H E := h.level.keys fun B hB => by
  induction h with
  | nil => cases hB
  | cons _ _ h _ ih => cases hB with
    | head => exact .tail _ h.2.1
    | tail _ hB => exact .tail _ (ih hB)

theorem Steps.outer {E : Env} (h : Steps H E) {B : Block} (hB : .induct B ∈ E) {g : Family} (hg : g ∈ B.own) : g.outer = none := by
  induction h with
  | nil => cases hB
  | cons _ _ hd _ ih => cases hB with
    | head => exact hd.1.own g hg
    | tail _ hB => exact ih hB

theorem Steps.names {E : Env} (h : Steps H E) : (E.consts.map (·.name)).Nodup := by
  cases h with | nil => exact .nil | cons _ _ _ h => exact h

theorem sig_types {M : Nat} {E : Env} {B : Block} : sg H M (Block.typesEnv E B) = E₁ (sg H M E) B := by
  have h1 (cs : List Const) : Env.consts (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) = cs ++ E.consts ∧ Env.eqns (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) = E.eqns ∧
      Env.projections (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) = E.projections ∧ Env.proofProjections (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) = E.proofProjections := by
    induction cs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons c cs ih => exact ⟨congrArg (c :: ·) ih.1, ih.2.1, ih.2.2⟩
  obtain ⟨a, b, c, d⟩ := h1 B.typeConsts
  simp only [sg, axs, Block.typesEnv, a, b, c, d]

/-- What the model has to give: injectivity over an environment whose declarations are typed. -/
def Model (H : Name → Nat) : Prop := ∀ E, Steps H E → TypedEnv H E → ∀ M, ∃ Con, Ready (sg H M E) Con

theorem typed_types {E : Env} {B : Block} (hE : Steps H E) (hT : TypedEnv H E) (hJ : ∀ c ∈ B.typeConsts, ConstTyped (sg H 0 E) c)
    (hN : (((B.typeConsts ++ E.consts)).map (·.name)).Nodup) : Steps H (Block.typesEnv E B) ∧ TypedEnv H (Block.typesEnv E B) := by
  unfold Block.typesEnv
  revert hJ hN
  generalize B.typeConsts = cs
  intro hJ hN
  have : (Steps H (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) ∧ TypedEnv H (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E)) ∧
      (sg H 0 E).Le (sg H 0 (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E)) ∧ Env.consts (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) = cs ++ E.consts := by
    induction cs with
    | nil => exact ⟨⟨hE, hT⟩, .refl, rfl⟩
    | cons c cs ih =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (fun c hc => hJ c (.tail _ hc)) (List.nodup_cons.1 hN).2
      have h5 : ConstTyped _ c := (hJ c (.head _)).mono h3
      have h6 : Env.consts (Decl.axiom c.name c.univs c.type :: (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E)) = c :: cs ++ E.consts := congrArg (c :: ·) h4
      have h7 : DeclJ H (cs.map (fun c => Decl.axiom c.name c.univs c.type) ++ E) (Decl.axiom c.name c.univs c.type) := h5
      have h8 := (congrArg (fun l => (l.map Const.name).Nodup) h6).mpr hN
      exact ⟨⟨.cons h1 h2 h7 h8, h2.cons h7 h8⟩, h3.trans le_cons, h6⟩
  exact this.1

/-- The number of arguments. -/
def nargs : Term → Nat
  | .app f _ => nargs f + 1
  | _ => 0

theorem nargs_apps {as : List Term} : ∀ {f : Term}, nargs (apps f as) = nargs f + as.length := by
  induction as with
  | nil => exact rfl
  | cons a as ih => intro f; show nargs (apps (.app f a) as) = _; rw [ih]; simp only [nargs, List.length_cons]; omega

theorem nargs_eqv {t : Term} : ∀ {t' : Term}, t.EqUpToLevels t' → nargs t = nargs t' := by
  induction t with
  | app _ _ i _ => intro t' h; cases t' <;> first | exact h.elim | exact congrArg (· + 1) (i h.1)
  | _ => intro t' h; cases t' <;> first | rfl | exact h.elim

theorem Instance.nargs {B B₀ : Block} {ls : List Level} {Ds : List Term} {f g : Family} (hf : f.outer = some (ls, Ds)) (hg : g.outer = none) (h : B.Instance B₀ ls Ds f g) :
    Ds.length = B₀.params.length := by
  have h1 := nargs_eqv h.type
  rw [Family.at, hf, own_at hg, instL_apps, instMany_eq, subst_apps, nargs_apps, nargs_apps] at h1
  simpa [TE.nargs, Term.subst, Term.instL, lst_length] using h1

section
variable {E : Env} {n m : Nat} {Con : TyD → Prop} (hT : TypedEnv H E) (hK : Keys H E) (hR : Ready (sg H (m + 2) E) Con)
include hT hK hR

theorem tele_to {Δ : Tele} : ∀ {Γ : Ctx}, CtxOK (sg H (m + 2) E) n Γ → TeleB H m E n Γ Δ → IsTel (sg H (m + 2) E) n Γ Δ := by
  induction Δ with
  | nil => exact fun _ _ => trivial
  | cons A Δ ih =>
    intro Γ hΓ ⟨⟨l, h, _⟩, h'⟩
    have h1 := h.toJ hT hK hR hΓ
    exact ⟨⟨_, h1⟩, ih ⟨⟨_, h1⟩, hΓ⟩ h'⟩
end

/-- The premises of the rules for a block, in typed equality. -/
theorem block_to (hM : Model H) {E : Env} {B : Block} {t : Nat} (h : B.OK true E) (hc : BlockCosts H t E B) (hL : LevelD H (.induct B)) (hE : Steps H E) (hT : TypedEnv H E)
    (hN : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) : BlockJ E (bsg H E B) (t + 2) B ∧ ∃ Con, Ready (E₁ (bsg H E B) B) Con := by
  have hK := hE.keys
  obtain ⟨Con, hR⟩ := hM E hE hT (t + 2)
  have hP := tele_to hT hK hR (Γ := []) trivial hc.params
  have hΓ : CtxOK (sg H (t + 2) E) B.univs B.params.reverse := by simpa using hP.ctx (Γ := []) trivial
  have hI : ∀ f ∈ B.fams, IsTel (sg H (t + 2) E) B.univs B.params.reverse f.indices := fun f hf => by
    obtain ⟨j, hj⟩ := mem_fams_get hf; exact tele_to hT hK hR hΓ (hc.indices j f hj)
  have hw : Within B.level (t + 2) := hc.level.mono (Nat.le_succ _)
  have hs : (sg H (t + 2) E).Le (bsg H E B) := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.add_le_add_right hc.le 2⟩
  have hJ : ∀ c ∈ B.typeConsts, ConstTyped (sg H 0 E) c := fun c hc' => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨l, h1⟩ := IsTel.pis (hI f (List.mem_append_left _ hf)) (.sort h.level h.level .rfl hw)
    obtain ⟨l', h2⟩ := IsTel.pis (Γ := []) hP (by rw [List.append_nil]; exact h1)
    exact ⟨l', h2.mono (E := sg H (t + 2) E) (E' := sg H (H f.name + 2) E) ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.add_le_add_right (hc.types f hf) 2⟩⟩
  have hN₁ := types_nodup (S := bsg H E B) rfl hN
  obtain ⟨hE₁, hT₁⟩ := typed_types hE hT hJ hN₁
  obtain ⟨Con₁, hR₁⟩ := hM _ hE₁ hT₁ (H (blockKey B) + 2)
  have hK₁ := hE₁.keys
  have hctx : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ (k : Nat) c, f.ctors[k]? = some c → ∀ p, p ≤ c.fields.length → CtxOK (sg H (t + 2) E) B.univs (B.ctorCtx c p) := by
    intro j f hf k c hk
    have h0 : CtxOK (sg H (t + 2) E) B.univs (ctx₀ B) := by
      have h1 := (nd_ty (Ξ := []) hR.cl hΓ (As := B.fams.map B.famType) fun A hA => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
        exact IsTel.pis (hI f hf) (.sort h.level h.level .rfl hw)).ctx hΓ
      have e : nd 0 (B.fams.map B.famType) = B.fams.mapIdx fun j f => (B.famType f).shift j 0 :=
        List.ext_getElem (by simp [nd]) fun i _ _ => by simp [nd, shift_wk]
      rw [ctx₀_eq, ← e]; exact h1
    intro p
    induction p with
    | zero => intro _; rw [ctorCtx_eq]; exact h0
    | succ p ih =>
      intro hp
      have h1 := ih (by omega)
      have h2 := (hc.field j f hf k c hk p _ (List.getElem?_eq_getElem hp)).1.1.toJ hT hK hR h1
      have e : B.ctorCtx c (p + 1) = c.fields[p].type :: B.ctorCtx c p := by
        simp [ctorCtx_eq, List.take_add_one, List.getElem?_eq_getElem hp]
      rw [e]; exact ⟨⟨_, h2⟩, h1⟩
  refine ⟨⟨fun _ h => h, Nat.succ_pos _, Nat.add_le_add_right hc.le 2, fun f hf => ⟨Nat.add_le_add_right (hc.types f hf) 2, Nat.add_le_add_right (hL.1 f hf) 2⟩,
    fun c h => congrArg (· + 2) (hL.2 c h), fun q hq => congrArg (· + 2) (hL.eqn hq).symm, fun f hf _ p hp => ?_, h.level, hw, hP, hI, fun j f hf c hc' => ?_, h.own, fun f hf => ?_, h.proj, fun f hf hh => LeanRules.Block.eta_wide (h.eta f hf hh)⟩, Con₁, sig_types ▸ hR₁⟩
  · show H (blockKey B) + 2 = H (.str p.typeName "rec") + 2
    rw [hp, hL.rec hf]
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hc'
    have hC := h.ctors j f hf c hc'
    have hx := hctx j f hf k c hk
    have hb (p : Nat) (a : Field) (ha : c.fields[p]? = some a) := (hc.field j f hf k c hk p a ha).1.1.toJ hT hK hR (hx p (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1))
    refine ⟨fun p a ha => (hb p a ha).mono hs, fun a ha => ?_, fun p a γ j' is ha hr => ?_, ((hc.target j f hf k c hk).toJ hT hK hR (hx _ (Nat.le_refl _))).mono hs⟩
    · obtain ⟨p, hp⟩ := List.getElem?_of_mem ha
      exact ⟨(hC.fields p a hp).univ, (hc.field j f hf k c hk p a hp).1.2.mono (Nat.le_succ_of_le (Nat.succ_le_succ hc.le))⟩
    · have h1 := (hC.fields p a ha).positive
      rw [hr] at h1
      exact ⟨h1.1, _, (((hc.field j f hf k c hk p a ha).2.2 γ j' is hr).toJ hT hK hR (hx p (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1)) (hb p a ha)).mono hs⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := h.nested i f hi
    have hi' : B.fams[B.own.length + i]? = some f := by rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
    obtain ⟨h3, h4, _⟩ := hc.nested _ f hi' (Nat.le_add_right _ _) ls Ds h1
    have hg : g.outer = none := hE.outer h2.outer.1 h2.outer.2
    have en : f.name = g.name := h2.inst.name
    have h5 := (h3 B₀ h2.outer.1 (en ▸ List.mem_map_of_mem h2.outer.2)).2
    refine ⟨ls, Ds, B₀, g, h1, ⟨h2.outer.1, h2.outer.2, en.symm, Instance.nargs h1 hg h2.inst⟩, h2.inst, fun c hc' => ?_, ?_⟩
    · show Fits (H c.name + 2) _ ls
      rw [LevelD.con (hE.level _ h2.outer.1) h2.outer.2 hc']; exact fits_up.2 h5
    · have h6 := h4.toJ hT₁ hK₁ hR₁ (by rw [sig_types]; exact (hΓ.mono hs).mono le_axs)
      rwa [sig_types] at h6

theorem decl_to (hM : Model H) {o : Bool} {E : Env} {d : Decl} (h : d.OK o E) (hc : DeclCosts H E d) (hL : LevelD H d) (hE : Steps H E) (hT : TypedEnv H E)
    (hN : ((Env.consts (d :: E)).map (·.name)).Nodup) : DeclJ H E d := by
  have hK := hE.keys
  have ty {c : Name} {n : Nat} {A e : Term} (h : HTb H (H c) E n [] e A) : ConstTyped (sg H 0 E) ⟨c, n, A⟩ ∧ J (sg H (H c + 2) E) n [] e e A := by
    obtain ⟨_, hR⟩ := hM E hE hT (H c + 2)
    obtain ⟨h1, h2⟩ := to_ty hT hK hR h trivial
    exact ⟨h2, h1⟩
  cases d with
  | «axiom» c n A =>
    obtain ⟨_, hR⟩ := hM E hE hT (H c + 2)
    obtain ⟨⟨_, h1, _⟩, _⟩ := hc
    exact ⟨_, HTb.toJ hT hK hR (Γ := []) trivial h1⟩
  | «def» c n A e => exact ty hc
  | «opaque» c n A e | «theorem» c n A e => exact (ty hc).1
  | quot _ =>
    refine ⟨h.2, hL, Nat.le_trans ?_ (hc.1.eq h.2)⟩
    exact (hE.level _ h.2).1 _ (.head _)
  | proofProjs B => exact ⟨h.2.1, h.2.2, fun _ => hE.outer h.2.2⟩
  | induct B => obtain ⟨t, hc⟩ := hc; exact ⟨h.older_true, hL, _, block_to hM h.older_true hc hL hE hT hN⟩

/-- Every accepted environment is typed within the heights of its constants, given the model. -/
theorem typed_of_wf (hM : Model H) {o : Bool} {E : Env} (h : Env.WF o E) (hc : Costs H E) (hL : Heights H E) : Steps H E ∧ TypedEnv H E := by
  induction h with
  | nil => exact ⟨.nil, .nil⟩
  | cons _ hd hN ih =>
    obtain ⟨h1, h2⟩ := ih hc.2 fun d hd => hL d (.tail _ hd)
    have h3 := decl_to hM hd hc.1 (hL _ (.head _)) h1 h2 hN
    exact ⟨.cons h1 h2 h3 hN, h2.cons h3 hN⟩
end TE
