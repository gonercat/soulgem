module

public import Soulgem.Rules.Connect.Leads
public import Soulgem.Rules.Connect.BlocksNear

/-! The clause `follows`: a field of a container's instance that leads to a family with a type of the container leads there in the container itself. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

local infix:50 " ≈L " => Term.EqUpToLevels

variable {Φ : Table} {o : Bool} {E : LeanRules.Env}

/-! ### Congruences -/

theorem pushes_eqL {Ds Ds' : List Term} (h : Pts EqUpToLevels Ds Ds') (i : Nat) : pushes .var Ds i ≈L pushes .var Ds' i := by
  have hl := h.1
  rw [pushes_get, pushes_get]
  by_cases hi : i < Ds.length
  · rw [List.getElem?_reverse hi, List.getElem?_reverse (by omega)]
    have h1 := List.getElem?_eq_getElem (l := Ds) (i := Ds.length - 1 - i) (by omega)
    have h2 := List.getElem?_eq_getElem (l := Ds') (i := Ds'.length - 1 - i) (by omega)
    rw [h1, h2]
    exact h.2 _ _ _ h1 (by rw [hl]; exact h2)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega), hl]
    exact rfl

theorem instAt_eq {ls : List Level} {Ds : List Term} {p : Nat} : Term.instAt ls Ds p = atArgs ls (pushes .var Ds) p := funext fun _ => Term.instAt_eq

theorem inst2_eqL {X : Term} {ls ls' : List Level} {Ds Ds' : List Term} (h : LevelsEquiv ls ls') (h' : Pts EqUpToLevels Ds Ds') : (X.instL ls).instMany Ds ≈L (X.instL ls').instMany Ds' := by
  rw [LeanRules.Term.instMany_eq, LeanRules.Term.instMany_eq]; exact eqL_subst (eqL_instL eqUp_refl h) (pushes_eqL h')

theorem eqL_pis_get {X Y A B : Term} : ∀ {Δ Θ : Tele} {p : Nat}, pis Δ X ≈L pis Θ Y → Δ[p]? = some A → Θ[p]? = some B → A ≈L B
  | [], _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | _ :: _, _ :: _, 0, h, h1, h2 => by cases h1; cases h2; exact h.1
  | _ :: _, _ :: _, p + 1, h, h1, h2 => eqL_pis_get h.2 h1 h2

theorem occurrence_eqL {B : Block} {p j : Nat} {γ γ' : Tele} {is is' : List Term} (h : Pts EqUpToLevels γ γ') (h' : Pts EqUpToLevels is is') : B.occurrence p γ j is ≈L B.occurrence p γ' j is' := by
  simp only [Block.occurrence, h.1]
  refine eqL_pis (eqL_apps (h'.map fun _ _ => eqL_shift_iff.2) LeanRules.Term.eqUp_refl) (h.mapIdx fun _ _ _ _ => eqL_shift_iff.2)

/-- The term with one variable that stands for `x` contains `x`. -/
theorem occL_of_inst {x s t : Term} (hv : s.hasVar 0) (h : t ≈L s.inst x) : OccL x 0 t := by
  have h1 : OccL x 0 (s.subst (upn 0 (push x .var))) := occ_subst (σ := push x .var) (i := 0) (.here (by rw [Term.shift_zero]; exact LeanRules.Term.eqUp_refl)) (d := 0) (by simpa using hv)
  rw [upn_zero, ← inst_eq] at h1
  exact h1.eqL (eqL_symm h)

/-- A type at variables contains no other type. -/
theorem occL_vars {n n' : Name} {us us' : List Level} {Ds : List Term} (hn : n ≠ n') : ∀ {as : List Term}, (∀ a ∈ as, ∃ i, a = .var i) → ¬ OccL (apps (.const n us) Ds) 0 (apps (.const n' us') as) := by
  have here {as : List Term} : ¬ apps (.const n' us') as ≈L (apps (.const n us) Ds).shift 0 0 := fun h => by
    rw [Term.shift_zero] at h; exact hn (eqL_consts h).1.symm
  intro as
  induction as using List.reverseRecOn with
  | nil => exact fun _ h => here (as := []) (Or.resolve_right h id)
  | append_singleton as a ih =>
    intro hv h
    obtain ⟨i, rfl⟩ := hv a (List.mem_append_right _ (.head _))
    have e : apps (.const n' us') (as ++ [.var i]) = .app (apps (.const n' us') as) (.var i) := apps_append
    rcases (e ▸ h : OccL _ _ (.app _ _)) with h | h | h
    · exact here (e ▸ h)
    · exact ih (fun b hb => hv b (List.mem_append_left _ hb)) h
    · have h := Term.shift_zero (t := apps (.const n us) Ds) ▸ Or.resolve_right h id
      obtain ⟨_, _, h7, -⟩ := eqL_const_inv (eqL_symm h)
      have := congrArg Term.spine h7
      simp [spine_apps, Term.spine] at this

/-- An instance of an instance. -/
theorem inst_twice {X : Term} {ls ls₂ : List Level} {Ds Ds₂ : List Term} (h : X.LScoped ls₂.length) (h' : X.Below Ds₂.length) :
    (((X.instL ls₂).instMany Ds₂).instL ls).instMany Ds = (X.instL (ls₂.map (·.inst ls))).instMany (Ds₂.map fun t => (t.instL ls).instMany Ds) := by
  have e : ((X.instL ls₂).instMany Ds₂).instL ls = ((X.instL ls₂).instL ls).instMany (Ds₂.map (·.instL ls)) := by
    simp only [instMany, instL_subst]
    refine subst_congr fun i => ?_
    rw [← List.map_reverse, List.getElem?_map, List.length_map]
    cases Ds₂.reverse[i]? <;> rfl
  rw [e, instL_instL (.inl h), instMany_instMany (by rw [below_instL, List.length_map]; exact h'), List.map_map]; rfl

theorem self_inst {X : Term} {n m : Nat} (hX : X.Below m) : (X.instL (Level.params n)).instMany (vars m 0) = X := by
  have e : X.instL (Level.params n) = X := by
    clear hX
    induction X with
    | var | lit => rfl
    | sort l => exact congrArg _ Level.inst_params
    | const c us => exact congrArg _ Level.insts_params
    | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Term.instL, h1, h2]
    | letE _ _ _ h1 h2 h3 => simp only [Term.instL, h1, h2, h3]
    | proj _ _ _ h1 => simp only [Term.instL, h1]
  rw [e]
  exact hX.id fun i hi => by simp [vars, hi]

theorem pis_end_vars {X Y : Term} (hY : ∀ k, Y.Below k) {Δ : Tele} {k : Nat} (h : (pis Δ X).Below k) : (pis Δ Y).Below k :=
  below_pis.2 ⟨(below_pis.1 h).1, hY _⟩

/-! ### Families of the environment -/

section
variable (hE : Env.WF o E)
include hE

theorem own_unique {B B' : Block} (hB : .induct B ∈ E) (hB' : .induct B' ∈ E) {f f' : Family} (hf : f ∈ B.own) (hf' : f' ∈ B'.own) (e : f.name = f'.name) : B = B' ∧ f = f' := by
  have mem {B : Block} {f : Family} (h : f ∈ B.own) : f.name ∈ (LeanRules.Decl.induct B).consts.map (·.name) := by
    grind [LeanRules.Decl.consts, typeConsts]
  have nd := hE.nodup
  rw [Env.consts, List.map_flatMap] at nd
  cases unique_mem (g := fun d : LeanRules.Decl => d.consts.map (·.name)) nd hB hB' (mem hf) (e ▸ mem hf')
  refine ⟨rfl, ?_⟩
  have h1 := nodup_mem nd hB
  simp only [LeanRules.Decl.consts, List.map_append, List.append_assoc] at h1
  have h2 := (List.nodup_append.1 h1).1
  simp only [Block.typeConsts, List.map_map] at h2
  exact unique_mem (g := fun f : Family => [f.name]) (by rw [← List.map_eq_flatMap]; exact h2) hf hf' (List.mem_singleton.2 rfl) (List.mem_singleton.2 e)

theorem ctor_const {B : Block} (hB : .induct B ∈ E) {f : Family} (hf : f ∈ B.own) {c : LeanRules.Ctor} (hc : c ∈ f.ctors) :
    (⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ : LeanRules.Const) ∈ E.consts :=
  List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hc⟩))⟩

theorem below {n : Nat} {Δ : Tele} {X : Term} {k : LeanRules.Const} (hk : k ∈ E.consts) (e : k.univs = n ∧ k.type = pis Δ X) : X.LScoped n ∧ X.Below Δ.length := by
  have h1 := (hE.const_cnt hk).scoped
  rw [e.1, e.2] at h1
  have h2 := hE.closed.const k hk
  rw [e.2] at h2
  exact ⟨(all_pis.1 h1).2, by simpa using (below_pis.1 h2).2⟩

end

/-! ### The clause -/

/-! ### Levels in range -/

theorem lscoped_occurrence {B : Block} {n p j : Nat} {γ : Tele} {is : List Term} : (B.occurrence p γ j is).LScoped n ↔ (∀ A ∈ γ, A.LScoped n) ∧ ∀ a ∈ is, a.LScoped n := by
  simp only [Block.occurrence, all_pis, all_apps, Tele.shift]
  refine ⟨fun h => ⟨fun A hA => ?_, fun a ha => all_shift.1 (h.2.2 _ (List.mem_map_of_mem ha))⟩, fun h => ⟨fun A hA => ?_, trivial, fun a ha => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    exact all_shift.1 (h.1 _ (List.mem_of_getElem? (i := i) (by rw [List.getElem?_mapIdx, hi]; rfl)))
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hA
    exact All.shift (h.1 _ (List.getElem_mem hi))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact All.shift (h.2 b hb)

/-- The context of a field is a context, once the fields before it have their types. -/
theorem ctorCtx_ok (K : ClosedEnv E) {B : Block} (hl : B.level.Scoped B.univs) (hp : IsTele E B.univs ([]) B.params) (hi : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices)
    {c : LeanRules.Ctor} (ht : ∀ (p : Nat) a, c.fields[p]? = some a → HasType E B.univs (B.ctorCtx c p) a.type (.sort a.level)) : ∀ p, CtxOK E B.univs (B.ctorCtx c p)
  | 0 => by
    have h1 := isTele_ctx .nil hp
    rw [List.append_nil] at h1
    have h2 := isTele_ctx h1 (isTele_shifts K (l := B.fams.map (B.famType ·)) fun A hA => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
      exact isType_pis (hi f hf) ⟨_, .sort hl⟩)
    simp only [Block.ctorCtx, List.take_zero, List.map_nil, List.append_nil, List.reverse_append]
    convert h2 using 3
    refine List.ext_getElem? fun j => ?_
    simp [List.getElem?_mapIdx, Function.comp_def]
  | p + 1 => by
    have ih := ctorCtx_ok K hl hp hi ht p
    cases h : c.fields[p]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at h
      rwa [Block.ctorCtx, List.take_of_length_le (by omega), ← List.take_of_length_le h, ← Block.ctorCtx]
    | some a =>
      have e : B.ctorCtx c (p + 1) = a.type :: B.ctorCtx c p := by
        simp [Block.ctorCtx, List.take_add_one, h]
      rw [e]; exact ih.cons ⟨_, ht p a h⟩

/-! ### The clause -/

theorem inst_own {B B₁ : Block} {ls : List Level} {Ds : List Term} {h g : Family} (hg : g.outer = none) (ho : h.outer = some (ls, Ds)) (I : B.Instance B₁ ls Ds h g) :
    h.name = g.name ∧ ls.length = B₁.univs ∧ Ds.length = B₁.params.length := by
  have h1 := I.type
  rw [Family.at, Family.at, ho, hg] at h1
  simp only [instMany, instL_apps, subst_apps, Term.instL, Term.subst] at h1
  obtain ⟨e1, e2, e3⟩ := eqL_consts h1
  refine ⟨e1, ?_, by simpa [vars] using e3.1⟩
  have := congrArg List.length (e2 fun _ => 0)
  simpa [Level.params] using this

/-- `Conv` relates each field that is recursive to what is spelled like its form. -/
def ConvForms (Conv : Ctx → Term → Term → Prop) (B : Block) : Prop := ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ c ∈ f.ctors, ∀ (p : Nat) (a : Field), c.fields[p]? = some a →
  ∀ γ j' is, a.recur = some (γ, j', is) → ∀ u : Term, B.occurrence p γ j' is ≈L u → u.LScoped B.univs → Conv (B.ctorCtx c p) a.type u

/-- **The clause `follows`**, from the ways of the fields. `new`: the types of `B` are new in `E`. -/
theorem follows_of (hE : Env.WF o E) {Conv : Ctx → Term → Term → Prop} {B B₀ : Block} (conv : ConvForms Conv B) (L : BlockLeads Φ B) (L₀ : BlockLeads Φ B₀) (hB₀ : .induct B₀ ∈ E)
    (plain : ∀ f ∈ B.own, f.outer = none) (nested : ∀ {i : Nat} {f : Family}, B.nested[i]? = some f → ∃ ls Ds B₀ g, f.outer = some (ls, Ds.map (·.instMany B.ownTypes)) ∧ Own.InstWalk E B (B.own.length + i) f ls Ds B₀ g)
    (new : ∀ f ∈ B.own, ∀ g ∈ B₀.own, g.name ≠ f.name) {ls : List Level} {Ds : List Term} (h1 : ls.length = B₀.univs) (h2 : Ds.length = B₀.params.length)
    (hs : ∀ l ∈ ls, l.Scoped B.univs) (hD : ∀ X ∈ Ds, X.LScoped B.univs) (hN : NotSelf B₀.names ls Ds) : FollowsBy Conv B B₀ ls Ds := by
  rintro f hf g hg I i c hc c₀ hc₀ p a ha a₀ ha₀ ⟨γ, j', is⟩ hr h hh own
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_right B.own hf)
  have l := L.field f (List.mem_of_getElem? hj) c (List.mem_of_getElem? hc) p a ha
  have l₀ := L₀.field g hg c₀ (List.mem_of_getElem? hc₀) p a₀ ha₀
  have q : atArgs ls (pushes .var Ds) p (a₀.type.subst (upn p (TE.clo B₀))) ≈L a.type.subst (upn p (TE.clo B)) := by
    have := I.ctors.2 i c c₀ hc hc₀
    simp only [Block.ctorType, instL_pis, LeanRules.Term.instMany_eq, subst_pis] at this
    refine eqL_symm (eqL_pis_get (p := p) this ?_ ?_)
    · simp [Block.types, List.getElem?_mapIdx, ha, TE.close_eq]
    · simp [Block.types, telS_get, List.getElem?_mapIdx, ha₀, TE.close_eq]; rfl
  obtain ⟨g₀, h3, s, h4, h5⟩ := own
  have occ := occL_of_inst h4 h5
  have hhn : h ∈ B.nested := by
    rcases List.mem_append.1 (List.mem_of_getElem? hh) with h6 | h6
    · rw [Family.at, plain h h6] at occ
      exact (occL_vars (new h h6 g₀ h3) (fun a ha => by simp only [vars, List.mem_map] at ha; obtain ⟨i, -, rfl⟩ := ha; exact ⟨_, rfl⟩) occ).elim
    · exact h6
  rcases sim L₀.closes L.closes l₀ l hr q with ⟨⟨γ₀, j₀, is₀⟩, e₀, s⟩ | hid
  case inr =>
    rw [← TE.clo_lt hh] at occ
    exact (not_hidden hN (List.mem_map_of_mem h3) occ hid).elim
  have hg' := List.getElem?_eq_getElem s.lt₀
  generalize B₀.fams[(γ₀, j₀, is₀).2.1]'_ = g' at hg'
  have st := s.type
  simp only at st hg'
  rw [TE.clo_lt hg', TE.clo_lt hh, atArgs, upn_zero] at st
  obtain ⟨E₁, -, hs₁, hB₀'⟩ := wf_ok hE hB₀
  refine ⟨γ₀, j₀, is₀, g', e₀, hg', ?_, ?_⟩
  case refine_2 =>
    have e : B.occurrence p γ j' is ≈L B.occurrence p (γ₀.mapIdx fun i => instAt ls Ds (p + i)) j' (is₀.map (instAt ls Ds (p + γ₀.length))) :=
      eqL_symm (occurrence_eqL (by simpa only [instAt_eq] using s.tele) (by simpa only [instAt_eq] using s.args))
    -- the recorded form has its levels in range
    have hsc : (B₀.occurrence p γ₀ j₀ is₀).LScoped B₀.univs := by
      obtain ⟨j₁, h9⟩ := List.getElem?_of_mem hg
      have hc' := hB₀'.ctors j₁ g h9 c₀ (List.mem_of_getElem? hc₀)
      have up := Into.of hs₁
      have h10 := ctorCtx_ok hE.closed hB₀'.level (tele_up up hB₀'.params) (fun f hf => tele_up up (hB₀'.indices f hf)) (fun p a ha => hasType_into up (hc'.fields p a ha).typed) p
      have h11 := (hc'.fields p a₀ ha₀).positive
      rw [e₀] at h11
      obtain ⟨_, -, h, -⟩ := hE.common h10 (defEq_into up h11.2)
      exact (hE.cnt h10 h).1.scoped
    have hat {t : Term} {k : Nat} (ht : t.LScoped B₀.univs) : (instAt ls Ds k t).LScoped B.univs := by
      rw [instAt_eq]
      refine All.subst (ht.instL h1 hs) fun i => ?_
      simp only [upn_eq]
      split
      · trivial
      · refine All.shift ?_
        rw [pushes_get]
        cases h12 : Ds.reverse[i - k]? with
        | none => trivial
        | some X => exact hD X (List.mem_reverse.1 (List.mem_of_getElem? h12))
    have hsc' := lscoped_occurrence.1 hsc
    refine conv j f hj c (List.mem_of_getElem? hc) p a ha γ j' is hr _ e (lscoped_occurrence.2 ⟨fun A hA => by obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hA; exact hat (hsc'.1 _ (List.getElem_mem hi)),
      fun t ht => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact hat (hsc'.2 u hu)⟩)
  obtain ⟨i₁, hi₁⟩ := List.getElem?_of_mem hhn
  obtain ⟨ls₁, Ds₁, B₁, g₁, o₁, W⟩ := nested hi₁
  have N₁ := W.inst o₁
  have m₁ := W.block.1
  have hg₁ := W.block.2.1
  generalize Ds₁.map (·.instMany B.ownTypes) = Ds₁ at o₁ N₁
  obtain ⟨n₁, len₁, dl₁⟩ := inst_own W.plain o₁ N₁
  have at₁ : h.at B h.name = apps (.const h.name ls₁) Ds₁ := by rw [Family.at, o₁]
  -- it is enough that the levels and arguments of `g'` in `B₀` are those of `h`
  have fin : ∀ (ls₂ : List Level) (Ds₂ : List Term), LevelsEquiv (ls₂.map (·.inst ls)) ls₁ → Pts EqUpToLevels (Ds₂.map fun t => (t.instL ls).instMany Ds) Ds₁ →
      (pis g'.indices (.sort .zero)) ≈L ((pis g₁.indices (.sort .zero)).instL ls₂).instMany Ds₂ → g'.ctors.map (·.name) = g₁.ctors.map (·.name) →
      (∀ (i : Nat) c c', g'.ctors[i]? = some c → g₁.ctors[i]? = some c' → B₀.ctorType g' c ≈L ((B₁.ctorType g₁ c').instL ls₂).instMany Ds₂) →
      B.Instance B₀ ls Ds h g' := by
    intro ls₂ Ds₂ e1 e2 e3 e4 e5
    have len₂ : ls₂.length = B₁.univs := by
      have := congrArg List.length (e1 fun _ => 0)
      grind
    have dl : Ds₂.length = B₁.params.length := by
      have := e2.1
      grind
    have key {X Y Z : Term} (hX : X.LScoped B₁.univs ∧ X.Below B₁.params.length) (hY : Y ≈L (X.instL ls₁).instMany Ds₁) (hZ : Z ≈L (X.instL ls₂).instMany Ds₂) :
        Y ≈L (Z.instL ls).instMany Ds := by
      refine eqL_trans hY (eqL_symm (eqL_trans (eqL_instMany (eqL_instL hZ .rfl)) ?_))
      grind [inst_twice, inst2_eqL]
    refine ⟨LeanRules.Term.instMany_eq ▸ eqL_symm st, ?_, N₁.ctors.1.trans e4.symm, fun i c c' hc hc' => ?_⟩
    · refine key ?_ N₁.indices e3
      have := below hE (own_const m₁ hg₁) ⟨rfl, rfl⟩
      exact ⟨all_pis.2 ⟨(all_pis.1 this.1).1, trivial⟩, pis_end_vars (Y := .sort .zero) (fun _ => trivial) this.2⟩
    · have hx : i < g₁.ctors.length := by
        have := congrArg List.length N₁.ctors.1
        grind
      have hx := List.getElem?_eq_getElem hx
      exact key (below hE (ctor_const hE m₁ hg₁ (List.mem_of_getElem? hx)) ⟨rfl, rfl⟩) (N₁.ctors.2 i c _ hc hx) (e5 i c' _ hc' hx)
  by_cases hown : j₀ < B₀.own.length
  · have hm : g' ∈ B₀.own := by
      grind [fams]
    have at₂ : g'.at B₀ g'.name = apps (.const g'.name (Level.params B₀.univs)) (vars B₀.params.length 0) := by rw [Family.at, hB₀'.own g' hm]
    simp only [at₁, at₂, instL_apps, subst_apps, Term.instL, Term.subst] at st
    obtain ⟨e1, e2, e3⟩ := eqL_consts st
    obtain ⟨rfl, rfl⟩ := own_unique hE m₁ hB₀ hg₁ hm (n₁.symm.trans e1.symm)
    refine fin (Level.params B₁.univs) (vars B₁.params.length 0) e2 (by simpa only [List.map_map, Function.comp_def, LeanRules.Term.instMany_eq] using e3) ?_ rfl fun i c c' hc hc' => ?_
    · have := below hE (own_const m₁ hm) ⟨rfl, rfl⟩
      rw [self_inst (pis_end_vars (Y := .sort .zero) (fun _ => trivial) this.2)]; exact LeanRules.Term.eqUp_refl
    · cases hc.symm.trans hc'
      rw [self_inst (below hE (ctor_const hE m₁ hm (List.mem_of_getElem? hc)) ⟨rfl, rfl⟩).2]; exact LeanRules.Term.eqUp_refl
  · have hm : B₀.nested[j₀ - B₀.own.length]? = some g' := by
      rwa [Block.fams, List.getElem?_append_right (by omega)] at hg'
    obtain ⟨ls₂, Ds₂, B₂, g₂, o₂, N₂⟩ := hB₀'.nested _ g' hm
    obtain ⟨n₂, -, -⟩ := inst_own (own_plain hE (hs₁ _ N₂.outer.1) N₂.outer.2) o₂ N₂.inst
    have at₂ : g'.at B₀ g'.name = apps (.const g'.name ls₂) Ds₂ := by rw [Family.at, o₂]
    simp only [at₁, at₂, instL_apps, subst_apps, Term.instL, Term.subst] at st
    obtain ⟨e1, e2, e3⟩ := eqL_consts st
    obtain ⟨rfl, rfl⟩ := own_unique hE m₁ (hs₁ _ N₂.outer.1) hg₁ N₂.outer.2 (n₁.symm.trans (e1.symm.trans n₂))
    exact fin ls₂ Ds₂ e2 (by simpa only [List.map_map, Function.comp_def, LeanRules.Term.instMany_eq] using e3) N₂.inst.indices N₂.inst.ctors.1 N₂.inst.ctors.2


end Soulgem.Conn
