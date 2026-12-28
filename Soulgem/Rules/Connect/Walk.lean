module

public import Soulgem.Rules.Connect.SameRecs
public import Soulgem.Rules.Connect.Deep
public import Soulgem.Rules.Connect.Flags

/-! `Block.OK` from one walk over a block whose families, nested ones included, are all variables. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open LeanRules LeanRules.Term

end Soulgem.Conn

namespace Own

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {o : Bool}

variable {E : Env} {n : Nat}

/-- `t`, below `d` binders after the `m` family variables, is `∀ γ, Fⱼ is`, one binder at a time. -/
inductive Meets (E : Env) (n m : Nat) : Nat → Ctx → Term → Tele → Nat → List Term → Prop
  | recur {d Γ t j is} : DefEq E n Γ t (apps (.var (d + (m - 1 - j))) (is.map (·.shift m d))) → Meets E n m d Γ t ([]) j is
  | pi {d Γ t G b γ j is} : DefEq E n Γ t (.pi (G.shift m d) b) → IsType E n Γ (.pi (G.shift m d) b) →
      Meets E n m (d + 1) (G.shift m d :: Γ) b γ j is → Meets E n m d Γ t (G :: γ) j is

theorem Meets.eq {m : Nat} {d Γ t γ j is} (h : Meets E n m d Γ t γ j is) :
    DefEq E n Γ t (pis (Tele.shift γ m d) (apps (.var (γ.length + d + (m - 1 - j))) (is.map (·.shift m (d + γ.length))))) := by
  induction h with
  | recur h => simpa [Tele.shift, pis] using h
  | @pi d Γ t G b γ j is h ht _ ih =>
    obtain ⟨⟨_, hG⟩, _, hb⟩ := ht.elim fun _ h => pi_inv' h rfl
    have e : pis (Tele.shift (G :: γ) m d) (apps (.var ((G :: γ).length + d + (m - 1 - j))) (is.map (·.shift m (d + (G :: γ).length)))) =
        .pi (G.shift m d) (pis (Tele.shift γ m (d + 1)) (apps (.var (γ.length + (d + 1) + (m - 1 - j))) (is.map (·.shift m (d + 1 + γ.length))))) := by
      simp only [Tele.shift, List.mapIdx_cons, List.length_cons, Nat.add_zero, pis, List.foldr_cons]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    rw [e]
    exact .trans h (.pi hG (.refl hG) hb ih)

/-- Constructor `c` of family `j`: its fields and its target below the parameters, all families and the earlier fields. -/
structure CtorWalk (E : Env) (B : Block) (j : Nat) (c : Ctor) : Prop where
  typed : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → HasType E B.univs (B.ctorCtx c p) a.type (.sort a.level)
  univ : ∀ a ∈ c.fields, B.level.AlwaysProp ∨ a.level.LE B.level
  replaced : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → a.type.replaced (containers E) B.fams.length B.nested.length p
  const : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → a.recur = none → ∃ A : Term, DefEq E B.univs (B.ctorCtx c p) a.type (A.shift B.fams.length p)
  recur : ∀ (p : Nat) (a : Field) (γ : Tele) (i : Nat) (is : List Term), c.fields[p]? = some a → a.recur = some (γ, i, is) →
    i < B.fams.length ∧ Meets E B.univs B.fams.length p (B.ctorCtx c p) a.type γ i is
  target : HasType E B.univs (B.ctorCtx c c.fields.length) (B.occurrence c.fields.length ([]) j c.indices) (.sort B.level)

theorem CtorWalk.ok {B : Block} {j : Nat} {c : Ctor} (h : CtorWalk E B j c) : CtorOK E B j c where
  fields p a ha := by
    refine ⟨h.typed p a ha, h.replaced p a ha, h.univ a (List.mem_of_getElem? ha), ?_⟩
    split
    · next e => exact h.const p a ha e
    · next γ i is e =>
      have := h.recur p a γ i is ha e
      exact ⟨this.1, this.2.eq⟩
  target := h.target

/-- The parameters and one variable for each type that the block declares. -/
def ownCtx (B : Block) : Ctx := (B.params ++ B.own.mapIdx fun j f => (B.famType f).shift j 0).reverse

/-- Nested family `j`: type `g` of `B₀` at the levels `ls` and the arguments `Ds`, which stand below the parameters and the declared types. -/
structure InstWalk (E : Env) (B : Block) (j : Nat) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : Prop where
  block : .induct B₀ ∈ E ∧ g ∈ B₀.own ∧ g.name = f.name ∧ Ds.length = B₀.params.length
  clean : ∀ D ∈ Ds, ¬ D.Mentions B.names ∧ ¬ D.LitMentions B.names
  reads : ∃ D ∈ Ds, ∃ i < B.own.length, D.hasVar i
  reached : B.reached B₀ j f
  together : B.together B₀ f
  levels : ls.length = B₀.univs
  plain : g.outer = none
  typed : HasType E B.univs (ownCtx B) (apps (.const f.name ls) Ds) ((B.famType f).shift B.own.length 0)
  indices : (pis f.indices (.sort .zero)).EqUpToLevels (((pis g.indices (.sort .zero)).instL ls).instMany (Ds.map (·.instMany B.ownTypes)))
  ctors : f.ctors.map (·.name) = g.ctors.map (·.name) ∧ ∀ (i : Nat) (c c' : Ctor), f.ctors[i]? = some c → g.ctors[i]? = some c' →
    (B.ctorType f c).EqUpToLevels (((B₀.ctorType g c').instL ls).instMany (Ds.map (·.instMany B.ownTypes)))

structure Walk (E : Env) (B : Block) : Prop where
  level : B.level.Scoped B.univs
  params : IsTele E B.univs ([]) B.params
  nonempty : B.own ≠ []
  indices : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices
  ctors : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorWalk E B j c
  own : ∀ f ∈ B.own, f.outer = none
  nested : ∀ (i : Nat) (f : Family), B.nested[i]? = some f → ∃ ls Ds B₀ g, f.outer = some (ls, Ds.map (·.instMany B.ownTypes)) ∧
    InstWalk E B (B.own.length + i) f ls Ds B₀ g

/-! ### Constants for the declared types -/

theorem vars_cons {k m : Nat} : vars (k + 1) m = .var (k + m) :: vars k m := by simp [vars, List.range_succ]

/-- A function at the variables of its own binders. -/
theorem hasType_vars_apps (K : ClosedEnv E) {R : Term} : ∀ {Θ : Tele} {Γ : Ctx} {f : Term}, HasType E n Γ f (pis Θ R) →
    HasType E n (Θ.reverse ++ Γ) (apps (f.shift Θ.length 0) (vars Θ.length 0)) R
  | [], Γ, f, h => by simpa [Term.shift_zero, vars, apps, pis] using h
  | A :: Θ, Γ, f, h => by
    have h1 := HasType.app (hasType_shift (B := A) K (show HasType E n Γ f (.pi A (pis Θ R)) from h)) (.var (i := 0) (A := A) rfl)
    have e : ((pis Θ R).shift 1 1).inst (.var 0) = pis Θ R := by
      rw [inst_eq, shift_eq_subst, subst_subst]
      refine (subst_congr fun i => ?_).trans subst_var
      match i with
      | 0 => rfl
      | i + 1 => simp [Term.subst, inst1]
    rw [e] at h1
    have h2 := hasType_vars_apps K h1
    have e2 : apps ((f.shift 1 0).app (.var 0) |>.shift Θ.length 0) (vars Θ.length 0) = apps (f.shift (A :: Θ).length 0) (vars (A :: Θ).length 0) := by
      rw [List.length_cons, vars_cons]
      simp only [apps, List.foldl_cons, Term.shift]
      congr 1
      simp only [shift_eq_subst, subst_subst]
      simp only [Nat.not_lt_zero, ite_false, Term.subst, Nat.add_right_comm _ 1, Nat.add_assoc, Nat.zero_add, Nat.add_zero]
    rw [e2] at h2
    simpa using h2

theorem mentions_apps {Ts : List Name} {as : List Term} : ∀ {f : Term}, f.Mentions Ts → (apps f as).Mentions Ts := by
  induction as with
  | nil => exact id
  | cons a as ih => exact fun h => ih (.inl h)

/-- A term mentions what stands for a variable that it reads. -/
theorem mentions_subst {Ts : List Name} {t : Term} : ∀ {i : Nat} {σ : Nat → Term}, t.hasVar i → (∀ k, ((σ i).shift k 0).Mentions Ts) → (t.subst σ).Mentions Ts := by
  have up {i : Nat} {σ : Nat → Term} (h : ∀ k, ((σ i).shift k 0).Mentions Ts) (k : Nat) : ((Term.up σ (i + 1)).shift k 0).Mentions Ts := by
    have := h (1 + k)
    simp only [Term.up, shift_eq_subst, subst_subst, Term.subst, Nat.not_lt_zero, ite_false] at this ⊢
    simpa [Nat.add_assoc] using this
  induction t with
  | var j => intro i σ h h'; simp only [hasVar, beq_iff_eq] at h; subst h; simpa [Term.subst, Term.shift_zero] using h' 0
  | sort | const | lit => intro _ _ h; cases h
  | app a b iha ihb =>
    intro i σ h h'; simp only [hasVar, Bool.or_eq_true] at h
    exact h.imp (iha · h') (ihb · h')
  | lam a b iha ihb | pi a b iha ihb =>
    intro i σ h h'; simp only [hasVar, Bool.or_eq_true] at h
    exact h.imp (iha · h') (ihb · (up h'))
  | letE a v b iha ihv ihb =>
    intro i σ h h'; simp only [hasVar, Bool.or_eq_true] at h
    exact h.elim (·.elim (fun h => .inl (iha h h')) fun h => .inr (.inl (ihv h h'))) fun h => .inr (.inr (ihb h (up h')))
  | proj _ _ s ih => intro i σ h h'; exact .inr (ih h h')

variable {B : Block}

theorem mem_typesEnv {d : Decl} (h : d ∈ E) : d ∈ typesEnv E B := List.mem_append_right _ h

theorem Walk.type_ok (h : Walk E B) {f : Family} (hf : f ∈ B.own) : IsType E B.univs ([]) (pis B.params (B.famType f)) :=
  isType_pis h.params (isType_pis (by simpa using h.indices f (List.mem_append_left _ hf)) ⟨_, .sort h.level⟩)

theorem Walk.type_closed (K : ClosedEnv E) (h : Walk E B) {f : Family} (hf : f ∈ B.own) : (pis B.params (B.famType f)).Below 0 :=
  have ⟨_, h1⟩ := h.type_ok hf
  hasType_closed K h1

theorem Walk.closed (K : ClosedEnv E) (h : Walk E B) : ClosedEnv (typesEnv E B) := by
  refine ⟨fun c hc => ?_, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_append.1 hd with hd | hd
    · simp only [typeConsts, List.map_map, List.mem_map] at hd
      obtain ⟨f, hf, rfl⟩ := hd
      cases List.mem_singleton.1 hc
      exact h.type_closed K hf
    · exact K.const c (List.mem_flatMap.2 ⟨d, hd, hc⟩)
  · obtain ⟨d, hd, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; cases hq
    · exact K.eqn q (List.mem_flatMap.2 ⟨d, hd, hq⟩)
  · obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; cases hp
    · exact K.proj p (List.mem_flatMap.2 ⟨d, hd, hp⟩)
  · obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; cases hp
    · exact K.prf p (List.mem_flatMap.2 ⟨d, hd, hp⟩)

/-- A declared type at the parameters. -/
theorem Walk.own_typed (K : ClosedEnv E) (h : Walk E B) {f : Family} (hf : f ∈ B.own) :
    HasType (typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f) := by
  have hc : (⟨f.name, B.univs, pis B.params (B.famType f)⟩ : Const) ∈ (typesEnv E B).consts :=
    List.mem_flatMap.2 ⟨.axiom f.name B.univs (pis B.params (B.famType f)), List.mem_append_left _ (by
      simp only [typeConsts, List.map_map, List.mem_map]; exact ⟨f, hf, rfl⟩), .head _⟩
  have h1 := HasType.const (E := typesEnv E B) (n := B.univs) (Γ := []) hc (ls := Level.params B.univs) (by simp [Level.params])
    (by simp [Level.params, Level.Scoped])
  rw [Port.instL_id] at h1
  have h2 := hasType_vars_apps (h.closed K) h1
  simpa only [Family.at, h.own f hf, Term.shift, List.append_nil] using h2

/-- The constants of the declared types stand for their variables. -/
theorem Walk.maps (K : ClosedEnv E) (h : Walk E B) :
    Maps (typesEnv E B) B.univs (ownCtx B) B.params.reverse fun i => B.ownTypes.reverse[i]?.getD (.var (i - B.ownTypes.length)) := by
  intro i A hA
  have hl : B.ownTypes.length = B.own.length := by simp [ownTypes]
  simp only [ownCtx, List.reverse_append] at hA
  by_cases hi : i < B.own.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi)] at hA
    have hj : B.own.length - 1 - i < B.own.length := by omega
    simp only [List.length_mapIdx, List.getElem?_mapIdx, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hA
    subst hA
    have h1 := h.own_typed K (List.getElem_mem hj)
    have e : B.ownTypes.reverse[i]? = some ((B.own[B.own.length - 1 - i]).at B (B.own[B.own.length - 1 - i]).name) := by
      rw [List.getElem?_reverse (by simpa [hl] using hi), hl]; simp [ownTypes, hj]
    change HasType _ _ _ (B.ownTypes.reverse[i]?.getD (.var (i - B.ownTypes.length))) _
    rw [e, Option.getD_some]
    refine (congrArg (HasType _ _ _ _) ?_).mpr h1
    rw [shift_eq_subst, shift_eq_subst, subst_subst, subst_subst]
    refine (subst_congr fun k => ?_).trans subst_var
    simp only [Nat.not_lt_zero, ite_false, Term.subst]
    rw [List.getElem?_eq_none (by simp [hl]; omega), Option.getD_none, hl]
    congr 1; omega
  · replace hi : B.own.length ≤ i := by omega
    rw [List.getElem?_append_right (by simpa using hi)] at hA
    simp only [List.length_reverse, List.length_mapIdx] at hA
    have h1 := HasType.var (E := typesEnv E B) (n := B.univs) hA
    change HasType _ _ _ (B.ownTypes.reverse[i]?.getD (.var (i - B.ownTypes.length))) _
    rw [List.getElem?_eq_none (by simp [hl]; omega), Option.getD_none, hl]
    refine (congrArg (HasType _ _ _ _) ?_).mpr h1
    rw [shift_eq_subst, shift_eq_subst, subst_subst]
    refine subst_congr fun k => ?_
    simp only [Nat.not_lt_zero, ite_false, Term.subst]
    rw [List.getElem?_eq_none (by simp [hl]; omega), Option.getD_none]
    congr 1; omega

/-- A type at its own parameters, at the levels `ls` and the arguments `Ds`. -/
theorem own_at {B₀ : Block} {g : Family} {ls : List Level} {Ds : List Term} (ho : g.outer = none) (h : ls.length = B₀.univs) (h' : Ds.length = B₀.params.length) :
    ((g.at B₀ g.name).instL ls).instMany Ds = apps (.const g.name ls) Ds := by
  rw [Family.at, ho]
  simp only [instMany, instL_apps, subst_apps, Term.instL, Term.subst, ← h, Inj.params_inst rfl]
  congr 1
  refine List.ext_getElem (by simp [vars, h']) fun i h1 h2 => ?_
  simp only [vars, List.map_map, List.getElem_map, List.getElem_reverse, List.getElem_range, Function.comp_apply, Term.instL, Term.subst, List.length_range, Nat.add_zero]
  rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]; congr 1; omega

theorem InstWalk.inst {j f ls Ds B₀ g} (ho : f.outer = some (ls, Ds.map (·.instMany B.ownTypes))) (H : InstWalk E B j f ls Ds B₀ g) :
    B.Instance B₀ ls (Ds.map (·.instMany B.ownTypes)) f g where
  type := by
    rw [own_at H.plain H.levels (by simpa using H.block.2.2.2), Family.at, ho, H.block.2.2.1]; exact LeanRules.Term.eqUp_refl
  indices := H.indices
  ctors := H.ctors

theorem InstWalk.ok (K : ClosedEnv E) (h : Walk E B) {j f ls Ds B₀ g} (ho : f.outer = some (ls, Ds.map (·.instMany B.ownTypes)))
    (hf : f ∈ B.nested) (H : InstWalk E B j f ls Ds B₀ g) (F : B.Follows E B₀ ls (Ds.map (·.instMany B.ownTypes))) : NestedOK E B j f ls (Ds.map (·.instMany B.ownTypes)) B₀ g where
  outer := ⟨H.block.1, H.block.2.1⟩
  inst := H.inst ho
  mentions := by
    obtain ⟨D, hD, i, hi, hv⟩ := H.reads
    refine ⟨_, List.mem_map_of_mem hD, mentions_subst hv fun k => ?_⟩
    have hj : B.own.length - 1 - i < B.own.length := by omega
    have e : B.ownTypes.reverse[i]? = some ((B.own[B.own.length - 1 - i]).at B (B.own[B.own.length - 1 - i]).name) := by
      rw [List.getElem?_reverse (by simpa [ownTypes] using hi)]; simp [ownTypes, hj]
    rw [e, Option.getD_some]
    simp only [Family.at, h.own _ (List.getElem_mem hj), shift_apps]
    exact mentions_apps (f := .const _ _) (List.mem_map_of_mem (f := (·.name)) (List.getElem_mem hj))
  uniform := ⟨Ds, H.clean, rfl⟩
  reached := H.reached
  together := H.together
  follows := F
  typed := by
    have h1 := hasType_subst (h.closed K).sig (h.maps K) (hasType_mono (Sub.of fun _ => mem_typesEnv) H.typed)
    have hl : B.ownTypes.length = B.own.length := by simp [ownTypes]
    rw [subst_apps, shift_eq_subst, subst_subst] at h1
    have e : ((B.famType f).subst fun i => (if i < 0 then Term.var i else .var (i + B.own.length)).subst
        fun i => B.ownTypes.reverse[i]?.getD (.var (i - B.ownTypes.length))) = B.famType f := by
      refine (subst_congr fun k => ?_).trans subst_var
      simp only [Nat.not_lt_zero, ite_false, Term.subst]
      rw [List.getElem?_eq_none (by simp [hl]), Option.getD_none, hl]
      congr 1; omega
    rw [e] at h1
    simpa [Family.at, ho, Term.subst, instMany] using h1

/-- Every nested family of `B` has the property that its container gives. -/
def Walk.Follow (E : Env) (B : Block) : Prop := ∀ f ∈ B.nested, ∀ ls Ds B₀ g, f.outer = some (ls, Ds.map (·.instMany B.ownTypes)) →
    (∃ j, InstWalk E B j f ls Ds B₀ g) → B.Follows E B₀ ls (Ds.map (·.instMany B.ownTypes))

theorem Walk.nestedOK (K : ClosedEnv E) (h : Walk E B) (W : Walk.Follow E B) (i : Nat) (f : Family) (hf : B.nested[i]? = some f) : ∃ ls Ds B₀ g, f.outer = some (ls, Ds) ∧
    NestedOK E B (B.own.length + i) f ls Ds B₀ g :=
  have ⟨ls, _, B₀, g, ho, H⟩ := h.nested i f hf
  ⟨ls, _, B₀, g, ho, H.ok K h ho (List.mem_of_getElem? hf) (W f (List.mem_of_getElem? hf) ls _ B₀ g ho ⟨_, H⟩)⟩

/-- **What the walk shows is `Block.OK`.** -/
theorem Walk.ok (K : ClosedEnv E) (h : Walk E B) (W : Walk.Follow E B) {i : Bool} (F : Port.FlagsOK o B i) : Block.OK o E B where
  level := h.level
  params := h.params
  nonempty := h.nonempty
  indices := h.indices
  ctors j f hf c hc := (h.ctors j f hf c hc).ok
  own := h.own
  nested := h.nestedOK K W
  proj := F.canProj
  eta := F.canEta (Port.firstReached (h.nestedOK K W))
  largeElim := F.canLargeElim

end Own
