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
open OwnTheory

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
  obtain ⟨e1, e2, e3⟩ := OwnTheory.typesEnv_rest (E := E) (B := B)
  simp only [sg, axs, OwnTheory.typesEnv_consts, e1, e2, e3]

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

/-! ### Every accepted environment has heights -/

/-- Each declaration of `E` has its height under the name of a constant. -/
def Keyed (E : Env) : Prop := ∀ d ∈ E, ∃ c ∈ E.consts, c.name = key d

theorem rec_mem {B : Block} (hB : B.own ≠ []) : ∃ c ∈ B.recConsts, c.name = blockKey B := by
  have h0 : 0 < B.fams.length := by
    have := List.length_pos_iff.2 hB
    rw [Block.fams, List.length_append]; omega
  exact ⟨(B.recConsts)[0]'(by simpa only [Block.recConsts, List.length_mapIdx] using h0), List.getElem_mem _, by simp [Block.recConsts, blockKey]⟩

theorem Keyed.cons {E : Env} {d : Decl} (ih : Keyed E) (h : ∀ B, d = .induct B → B.own ≠ []) (h' : ∀ B, d = .proofProjs B → .induct B ∈ E) : Keyed (d :: E) := by
  have up {n : Name} (h : ∃ c ∈ E.consts, c.name = n) : ∃ c ∈ Env.consts (d :: E), c.name = n := h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩
  refine fun d' hd => (List.mem_cons.1 hd).elim (fun e => ?_) fun h => up (ih d' h)
  subst e
  cases d' with
  | induct B => exact (rec_mem (h B rfl)).imp fun _ h => ⟨name_mem (.head _) (List.mem_append_right _ h.1), h.2⟩
  | proofProjs B => exact up (ih (.induct B) (h' B rfl))
  | _ => exact ⟨_, name_mem (.head _) (.head _), rfl⟩

theorem Steps.key_mem {E : Env} (h : Steps H E) : Keyed E := by
  induction h with
  | nil => nofun
  | cons _ _ hd _ ih => exact ih.cons (fun B e => by subst e; exact hd.1.nonempty) fun B e => by subst e; exact hd.2.1

/-- What bounds every constant is above the three blocks. -/
theorem Keyed.three {E : Env} (h : Keyed E) {m : Nat} (hb : ∀ c ∈ E.consts, H c.name ≤ m) : Below H E m :=
  have k {B : Block} (hB : .induct B ∈ E) : H (blockKey B) ≤ m := have ⟨c, hc, e⟩ := h _ hB; (show c.name = blockKey B from e) ▸ hb c hc
  ⟨fun h => k h, fun ⟨_, h⟩ => k h, fun ⟨_, h⟩ => k h⟩

/-- `H` agrees with `H₀` on the constants `cs`. -/
def Agree (H₀ : Name → Nat) (cs : List Const) (H : Name → Nat) : Prop := ∀ c ∈ cs, H c.name = H₀ c.name

/-- The height `m` for the constants `ks`. -/
def raise (H₀ : Name → Nat) (ks : List Const) (m : Nat) : Name → Nat := fun c => if c ∈ ks.map (·.name) then m else H₀ c

theorem Agree.raise {H₀ : Name → Nat} {ks cs : List Const} {m : Nat} (hN : ((ks ++ cs).map (·.name)).Nodup) (h : Agree (raise H₀ ks m) (ks ++ cs) H) : (∀ c ∈ ks, H c.name = m) ∧ Agree H₀ cs H := by
  rw [List.map_append, List.nodup_append] at hN
  refine ⟨fun c hc => (h c (List.mem_append_left _ hc)).trans (ite_eq_left (List.mem_map_of_mem hc)), fun c hc => (h c (List.mem_append_right _ hc)).trans (ite_eq_right fun h' => ?_)⟩
  exact hN.2.2 _ h' _ (List.mem_map_of_mem hc) rfl

/-- The heights of a block: `m` for its constructors and recursors, and those before for its types. -/
theorem Agree.block {H₀ : Name → Nat} {B : Block} {E : Env} {m : Nat} (hB : B.own ≠ []) (hN : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) (h : Agree (TE.raise H₀ (B.ctorConsts ++ B.recConsts) m) (Env.consts (.induct B :: E)) H) :
    (∀ c ∈ B.ctorConsts ++ B.recConsts, H c.name = m) ∧ H (blockKey B) = m ∧ Agree H₀ (B.typeConsts ++ E.consts) H := by
  have hp : ((B.ctorConsts ++ B.recConsts) ++ (B.typeConsts ++ E.consts)).Perm (Env.consts (.induct B :: E)) := by
    rw [show Env.consts (.induct B :: E) = B.typeConsts ++ ((B.ctorConsts ++ B.recConsts) ++ E.consts) by simp only [Env.consts, List.flatMap_cons, Decl.consts, List.append_assoc], ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have ⟨h1, h2⟩ := Agree.raise (((hp.map _).nodup_iff).2 hN) fun c hc => h c (hp.mem_iff.1 hc)
  have ⟨c, hc, e⟩ := rec_mem hB
  exact ⟨h1, e ▸ h1 c (List.mem_append_right _ hc), h2⟩

/-- All heights that agree with `H₀` on the constants of `E` type it. -/
def Heighted (H₀ : Name → Nat) (E : Env) : Prop := ∀ H, Agree H₀ E.consts H → Steps H E ∧ TypedEnv H E

theorem Heighted.uniform (hM : ∀ H, Model H) {H₀ : Name → Nat} {E : Env} (h : Heighted H₀ E) : Uniform (Agree H₀ E.consts) H₀ E := by
  have key {H : Name → Nat} (hH : Agree H₀ E.consts H) {d : Decl} (hd : d ∈ E) : H (key d) = H₀ (key d) := by
    obtain ⟨c, hc, e⟩ := (h H hH).1.key_mem d hd; exact e ▸ hH c hc
  have K₀ := (h H₀ fun _ _ => rfl).1.keys
  refine ⟨fun H hH M => hM H E (h H hH).1 (h H hH).2 M, fun H hH => (h H hH).2, fun H hH => hH, fun H hH p hp => ?_, fun H hH p hp => ?_, fun H hH q hq => ?_⟩
  · obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp; exact ((h H hH).1.keys.proj d hd p hp).symm.trans ((key hH hd).trans (K₀.proj d hd p hp))
  · obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp; exact ((h H hH).1.keys.prf d hd p hp).symm.trans ((key hH hd).trans (K₀.prf d hd p hp))
  · obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq; exact ((h H hH).1.keys.eqn d hd q hq).symm.trans ((key hH hd).trans (K₀.eqn d hd q hq))

theorem ctorCtx_ok {E : Sig} {B : Block} {c : Ctor} {n : Nat} (h0 : CtxOK E n (ctx₀ B)) (h : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → CtxOK E n (B.ctorCtx c p) → ∃ l, J E n (B.ctorCtx c p) a.type a.type (.sort l)) :
    ∀ p, p ≤ c.fields.length → CtxOK E n (B.ctorCtx c p) := by
  intro p
  induction p with
  | zero => intro _; rw [ctorCtx_eq]; exact h0
  | succ p ih =>
    intro hp
    have h1 := ih (by omega)
    have e : B.ctorCtx c (p + 1) = c.fields[p].type :: B.ctorCtx c p := by simp [ctorCtx_eq, List.take_add_one, List.getElem?_eq_getElem (show p < c.fields.length by omega)]
    rw [e]; exact ⟨h p _ (List.getElem?_eq_getElem hp) h1, h1⟩

/-- The types and the constructors of a block over `S`. -/
def Formed (S : Sig) (B : Block) : Prop :=
  IsTel S B.univs [] B.params ∧ (∀ f ∈ B.fams, IsTel S B.univs B.params.reverse f.indices) ∧ Within B.level S.M ∧
    ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorJ S B j c

/-- The container `f` of a block within `M`, and the rule on recursion inside them. -/
def Contained (H : Name → Nat) (M : Nat) (E : Env) (B : Block) (f : Family) : Prop := ∃ ls Ds B₀ g,
  f.outer = some (ls, Ds) ∧ .induct B₀ ∈ E ∧ g ∈ B₀.own ∧ B.Instance B₀ ls Ds f g ∧ Fits (H (blockKey B₀) + 2) M ls ∧
    (CtxOK (sg H M (Block.typesEnv E B)) B.univs B.params.reverse → J (sg H M (Block.typesEnv E B)) B.univs B.params.reverse (f.at B f.name) (f.at B f.name) (B.famType f)) ∧
    ∃ B₁, .induct B₁ ∈ E ∧ f.name ∈ B₁.names ∧
      FollowsBy (fun Γ t t' => CtxOK (sg H M (Block.typesEnv E B)) B.univs Γ → ∀ T, J (sg H M (Block.typesEnv E B)) B.univs Γ t t T → J (sg H M (Block.typesEnv E B)) B.univs Γ t t' T) B B₁ ls Ds

theorem ctorJ_of {E : Env} {S : Sig} {B : Block} (hE : ClosedEnv S) (hB : B.OK true E) (hP : IsTel S B.univs [] B.params) (hI : ∀ f ∈ B.fams, IsTel S B.univs B.params.reverse f.indices) (hl : Within B.level S.M)
    {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : Ctor} (hc : c ∈ f.ctors)
    (h3 : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → CtxOK S B.univs (B.ctorCtx c p) → J S B.univs (B.ctorCtx c p) a.type a.type (.sort a.level) ∧ Within a.level S.M ∧
      (∀ γ j' is, a.recur = some (γ, j', is) → J S B.univs (B.ctorCtx c p) a.type (B.occurrence p γ j' is) (.sort a.level)) ∧ (a.recur = none → ∃ (A : Term) (T : Term), J S B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p) T))
    (h4 : CtxOK S B.univs (B.ctorCtx c c.fields.length) → J S B.univs (B.ctorCtx c c.fields.length) (B.occurrence c.fields.length [] j c.indices) (B.occurrence c.fields.length [] j c.indices) (.sort B.level)) : CtorJ S B j c := by
  have hO := hB.ctors j f hf c hc
  have hΓ := ctorCtx_ok (ctx₀_ok hE hP hI hB.level hl) fun p a ha hΓ => ⟨_, (h3 p a ha hΓ).1⟩
  have h3 {p : Nat} {a : Field} (ha : c.fields[p]? = some a) := h3 p a ha (hΓ p (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1))
  refine ⟨fun p a ha => (h3 ha).1, fun a ha => ?_, fun p a γ j' is ha hr => ⟨?_, _, (h3 ha).2.2.1 _ _ _ hr⟩, fun p a ha hr => (h3 ha).2.2.2 hr, h4 (hΓ _ (Nat.le_refl _))⟩
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem ha; exact ⟨(hO.fields p a hp).univ, (h3 hp).2.1⟩
  · have := (hO.fields p a ha).positive; rw [hr] at this; exact this.1

section
variable (hM : ∀ H, Model H) {H₀ : Name → Nat} {E : Env}

/-- The types of a block at the height `t`, over an environment with heights. -/
theorem types_heighted (h : Heighted H₀ E) {B : Block} (hB : B.OK true E) (hN : ((B.typeConsts ++ E.consts).map (·.name)).Nodup) {T t : Nat} (hT : T ≤ t + 2)
    (hF : ∀ H, Agree H₀ E.consts H → Formed (sg H T E) B) : Heighted (raise H₀ B.typeConsts t) (Block.typesEnv E B) := fun H hH => by
  rw [typesEnv_consts] at hH
  obtain ⟨h1, h2⟩ := hH.raise hN
  obtain ⟨hP, hI, hl, _⟩ := hF H h2
  refine typed_types (h H h2).1 (h H h2).2 (fun c hc => ?_) hN
  have e := h1 c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
  obtain ⟨l, h3⟩ := IsTel.pis (hI f (List.mem_append_left _ hf)) (.sort hB.level hB.level .rfl hl)
  obtain ⟨l', h4⟩ := IsTel.pis (Γ := []) hP (by rw [List.append_nil]; exact h3)
  exact ⟨l', h4.mono (E := sg H T E) (E' := sg H (H f.name + 2) E) (Sig.at_mono (E := sg H 0 E) (by rw [show H f.name = t from e]; exact hT))⟩

include hM
/-- A block with its types at the height `t` and its other constants at `m`. -/
theorem block_at (h : Heighted H₀ E) {B : Block} (hB : B.OK true E) (hN : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) {T t m : Nat} (pos : 1 ≤ T) (hT : T ≤ t + 2) (htm : t ≤ m)
    (hF : ∀ H, Agree H₀ E.consts H → Formed (sg H T E) B) (hC : ∀ H, Agree (raise H₀ B.typeConsts t) (Block.typesEnv E B).consts H → ∀ f ∈ B.nested, Contained H (m + 2) E B f) :
    ∀ H, Agree (raise (raise H₀ B.typeConsts t) (B.ctorConsts ++ B.recConsts) m) (Env.consts (.induct B :: E)) H → Agree H₀ E.consts H ∧ DeclJ H E (.induct B) := fun H hH => by
  have hN₁ : ((B.typeConsts ++ E.consts).map (·.name)).Nodup := types_nodup (S := bsg H₀ E B) rfl hN
  obtain ⟨hr, hk, hH⟩ := hH.block hB.nonempty hN
  obtain ⟨h1, h2⟩ := hH.raise hN₁
  rw [← typesEnv_consts] at hH
  obtain ⟨hE, hT'⟩ := h H h2
  have h1 : ∀ f ∈ B.own, H f.name = t := fun f hf => h1 _ (List.mem_map_of_mem hf)
  have hL : LevelD H (.induct B) := ⟨fun f hf => by rw [hk, h1 f hf]; exact htm, fun c hc => (hr c hc).trans hk.symm⟩
  obtain ⟨hP, hI, hl, hC'⟩ := hF H h2
  obtain ⟨Con₁, hR₁⟩ := ((types_heighted h hB hN₁ hT hF).uniform hM).ready H hH (H (blockKey B) + 2)
  have le : (sg H T E).Le (sg H (m + 2) (Block.typesEnv E B)) := by
    rw [sig_types]; exact (Sig.at_mono (E := sg H 0 E) (by omega)).trans le_axs
  have hΓ : CtxOK (sg H T E) B.univs B.params.reverse := by simpa using hP.ctx (Γ := []) trivial
  refine ⟨h2, hB, hL, T, ⟨fun _ h => h, pos, ?_, fun f hf => ⟨?_, Nat.add_le_add_right (hL.1 f hf) 2⟩, fun c h => congrArg (· + 2) (hL.2 c h), fun q hq => congrArg (· + 2) (hL.eqn hq).symm,
    fun f hf _ p hp => ?_, hB.level, hl, hP, hI, hC', hB.own, fun f hf' => ?_, hB.proj, hB.eta⟩, fun f hf' ls Ds ho => ?_, Con₁, sig_types ▸ hR₁⟩
  · show T ≤ H (blockKey B) + 2; omega
  · show T ≤ H f.name + 2; rw [h1 f hf]; exact hT
  · show H (blockKey B) + 2 = H (.str p.typeName "rec") + 2
    rw [hp, hL.rec hf]
  · obtain ⟨ls, Ds, B₀, g, h3, h4, h5, h6, h7, h8, _⟩ := hC H hH f hf'
    refine ⟨ls, Ds, B₀, g, h3, ⟨h4, h5, h6.name.symm, Instance.nargs h3 (hE.outer h4 h5) h6⟩, h6, fun c hc => ?_, ?_⟩
    · have e : H c = H (blockKey B₀) := hc.elim (congrArg H) fun hc => by obtain ⟨_, h, rfl⟩ := List.mem_map.1 hc; exact LevelD.con (hE.level _ h4) h5 h
      show Fits (H c + 2) (H (blockKey B) + 2) ls
      rw [e, hk]; exact h7
    · have := h8 (hΓ.mono le)
      rw [← hk, sig_types] at this; exact this
  · obtain ⟨_, _, _, _, h3, _, _, _, _, _, B₁, h4, h5, h8⟩ := hC H hH f hf'
    cases ho.symm.trans h3
    refine ⟨B₁, h4, h5, fun f₁ hf₁ g₁ hg₁ hi i c hc c₀ hc₀ p a ha a₀ ha₀ r hr' h' hh ho' => ?_⟩
    obtain ⟨γ₀, j₀, is₀, h₀, a1, a2, a3, a4⟩ := h8 f₁ hf₁ g₁ hg₁ hi i c hc c₀ hc₀ p a ha a₀ ha₀ r hr' h' hh ho'
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_right B.own hf₁)
    have hj := hC' j f₁ hj c (List.mem_of_getElem? hc)
    have hx := ctorCtx_ok (ctx₀_ok ((hT'.at T).closed) hP hI hB.level hl) (fun p a ha _ => ⟨_, hj.fields p a ha⟩) p (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1)
    have := a4 (hx.mono le) _ ((hj.fields p a ha).mono le)
    rw [← hk, sig_types] at this
    exact ⟨γ₀, j₀, is₀, h₀, a1, a2, a3, _, this⟩

theorem formed_large (h : Heighted H₀ E) {B : Block} (hB : B.OK true E) : Large fun m => ∀ H, Agree H₀ E.consts H → Formed (sg H m E) B := by
  have F := h.uniform hM
  have h1 := (hB.params.toJ F).and (Large.all_mem fun f hf => (hB.indices f hf).toJ F)
  have h2 := Large.all_getElem? fun j f hf => Large.all_mem fun c hc =>
    (Large.all_getElem? fun p a ha =>
      have hO := (hB.ctors j f hf c hc).fields p a ha
      have h3 : Large fun m => ∀ H, Agree H₀ E.consts H → CtxOK (sg H m E) B.univs (B.ctorCtx c p) → J (sg H m E) B.univs (B.ctorCtx c p) a.type a.type (.sort a.level) →
          (∀ γ j' is, a.recur = some (γ, j', is) → J (sg H m E) B.univs (B.ctorCtx c p) a.type (B.occurrence p γ j' is) (.sort a.level)) ∧
            (a.recur = none → ∃ (A : Term) (T : Term), J (sg H m E) B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p) T) := by
        have hpos := hO.positive
        cases hr : a.recur with
        | none => rw [hr] at hpos; exact (hpos.choose_spec.toJ F).mono fun _ h H hH hΓ ht => ⟨nofun, fun _ => ⟨_, _, h H hH hΓ _ ht⟩⟩
        | some r => obtain ⟨γ, j', is⟩ := r; rw [hr] at hpos; exact (hpos.2.toJ F).mono fun _ h H hH hΓ ht => ⟨fun _ _ _ e => by cases e; exact h H hH hΓ _ ht, nofun⟩
      ((hO.typed.toJ F).and h3).and (.level a.level)).and ((hB.ctors j f hf c hc).target.toJ F)
  refine ((h1.and (.level B.level)).and h2).mono fun m ⟨⟨⟨hP, hI⟩, hl⟩, hC⟩ H hH => ?_
  have hP := hP H hH trivial
  have hI := fun f hf => hI f hf H hH (by simpa using hP.ctx (Γ := []) trivial)
  exact ⟨hP, hI, hl, fun j f hf c hc => ctorJ_of ((h H hH).2.at m).closed hB hP hI hl hf hc
    (fun p a ha hΓ => have ⟨⟨h3, h4⟩, h5⟩ := (hC j f hf c hc).1 p a ha; have h3 := h3 H hH hΓ; ⟨h3, h5, h4 H hH hΓ h3⟩) ((hC j f hf c hc).2 H hH)⟩

/-- A block has heights over an environment that has them. -/
theorem block_heights (h : Heighted H₀ E) {B : Block} (hB : B.OK true E) (hN : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) :
    ∃ H₁, ∀ H, Agree H₁ (Env.consts (.induct B :: E)) H → Agree H₀ E.consts H ∧ DeclJ H E (.induct B) := by
  obtain ⟨t, ht⟩ := (formed_large hM h hB).and (.ge 1)
  obtain ⟨hF, pos⟩ := ht t (Nat.le_refl _)
  have hN₁ : ((B.typeConsts ++ E.consts).map (·.name)).Nodup := types_nodup (S := bsg H₀ E B) rfl hN
  have F := (types_heighted h hB hN₁ (Nat.le_add_right _ _) hF).uniform hM
  have hf : Large fun m => ∀ f ∈ B.nested, ∀ H, Agree (raise H₀ B.typeConsts t) (Block.typesEnv E B).consts H → Contained H m E B f := .all_mem fun f hf => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨ls, Ds, B₀, g, h1, h2⟩ := hB.nested i f hi
    obtain ⟨L, hL, hL'⟩ := (followsBy_iff.1 h2.follows).finite
    exact ((Large.fits (H₀ (blockKey B₀) + 2) ls).and ((h2.typed.toJ F).and (Large.all_mem fun x hx => (hL x hx).toJ F))).mono fun m ⟨h3, h4, h5⟩ H hH => by
      have hH' := hH; rw [typesEnv_consts] at hH'
      have h6 := (hH'.raise hN₁).2
      obtain ⟨c, hc, e⟩ := (h H h6).1.key_mem _ h2.outer.1
      exact ⟨ls, Ds, B₀, g, h1, h2.outer.1, h2.outer.2, h2.inst, by rw [show H (blockKey B₀) = _ from (show c.name = blockKey B₀ from e) ▸ h6 c hc]; exact h3, h4 H hH,
        B₀, h2.outer.1, h2.inst.name ▸ List.mem_map_of_mem h2.outer.2, hL' _ fun x hx => h5 x hx H hH⟩
  obtain ⟨m, hm⟩ := hf.and (.ge t)
  exact ⟨_, block_at hM h hB hN pos (Nat.le_add_right _ _) (hm m (Nat.le_refl _)).2 hF fun H hH f hf => (hm (m + 2) (Nat.le_add_right _ _)).1 f hf H hH⟩

/-- Every accepted environment is typed within some heights of its constants. -/
theorem heights {o : Bool} (hE : Env.WF o E) : ∃ H₀, Heighted H₀ E := by
  induction hE with
  | nil => exact ⟨fun _ => 0, fun _ _ => ⟨.nil, .nil⟩⟩
  | @cons E d hE hd hN ih =>
    obtain ⟨H₀, h⟩ := ih
    have F := h.uniform hM
    suffices ∃ H₁, ∀ H, Agree H₁ (Env.consts (d :: E)) H → Agree H₀ E.consts H ∧ DeclJ H E d from
      this.imp fun H₁ h₁ H hH => have ⟨h1, h2⟩ := h H (h₁ H hH).1; ⟨.cons h1 h2 (h₁ H hH).2 hN, h2.cons (h₁ H hH).2 hN⟩
    have one {P : (Name → Nat) → Nat → Prop} (hP : Large fun m => ∀ H, Agree H₀ E.consts H → P H m) :
        ∃ H₁, ∀ H, Agree H₁ (Env.consts (d :: E)) H → Agree H₀ E.consts H ∧ ∃ m, (∀ c ∈ d.consts, H c.name = m) ∧ P H (m + 2) ∧ P H m := by
      obtain ⟨m, hm⟩ := hP
      refine ⟨raise H₀ d.consts m, fun H hH => ?_⟩
      obtain ⟨h1, h2⟩ := hH.raise hN
      exact ⟨h2, m, h1, hm _ (Nat.le_add_right _ _) H h2, hm m (Nat.le_refl _) H h2⟩
    have val {c : Name} {n : Nat} {A e : Term} (hc : d.consts = [⟨c, n, A⟩]) (he : HasType E n [] e A) :
        ∃ H₁, ∀ H, Agree H₁ (Env.consts (d :: E)) H → Agree H₀ E.consts H ∧ ConstTyped (sg H 0 E) ⟨c, n, A⟩ ∧ J (sg H (H c + 2) E) n [] e e A :=
      (one (to_ty F he)).imp fun _ h H hH => have ⟨h1, m, h2, h3, _⟩ := h H hH; have e : H c = m := h2 ⟨c, n, A⟩ (by rw [hc]; exact .head _); have h3 := h3 trivial; ⟨h1, (by rw [← e] at h3; exact h3.2), (by rw [← e] at h3; exact h3.1)⟩
    cases d with
    | «axiom» c n A =>
      obtain ⟨l, hd⟩ := hd
      exact (one (hd.toJ F)).imp fun _ h H hH =>
        have ⟨h1, m, h2, h3, _⟩ := h H hH; have e : H c = m := h2 _ (.head _); ⟨h1, l, by have := h3 trivial; rw [← e] at this; exact this⟩
    | «def» c n A e | «opaque» c n A e | «theorem» c n A e => exact val rfl hd.2
    | quot o =>
      refine (one ((Large.ge (H₀ `Eq)).mono fun _ h H hH => (hH _ (eq_mem hd.2)).symm ▸ h : Large fun m => ∀ H, Agree H₀ E.consts H → H `Eq ≤ m)).imp fun _ h H hH => ?_
      obtain ⟨h1, m, h2, _, h4⟩ := h H hH
      have e : H `Quot = m := h2 ((Quot.consts o)[0]'(by cases o <;> decide)) (List.getElem_mem _)
      exact ⟨h1, hd.2, fun c hc => (h2 c hc).trans e.symm, e ▸ h4⟩
    | proofProjs B => exact ⟨H₀, fun H hH => ⟨fun c hc => hH c hc, hd.2.1, hd.2.2, fun _ => (h H fun c hc => hH c hc).1.outer hd.2.2⟩⟩
    | induct B => exact block_heights hM h hd.older_true hN
end
end TE
