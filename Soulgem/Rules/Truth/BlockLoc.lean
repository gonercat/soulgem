module

public import Soulgem.Rules.Truth.BlockSem
public import Soulgem.Rules.Connect.TermSub

/-! The constants and equations of a block are scoped. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)

universe u

variable {C : Name → Nat → Prop} {n : Nat}

theorem locTele_shift {Δ : Tele} {k m c : Nat} (hc : c ≤ k) :
    LocTele.{u} C n (k + m) (Tele.shift Δ m c) ↔ LocTele.{u} C n k Δ := by
  induction Δ generalizing k c with
  | nil => exact .rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine and_congr (loc_shift hc) ?_
    rw [Nat.add_right_comm]; exact ih (Nat.succ_le_succ hc)

theorem shift_length {Δ : Tele} {m c : Nat} : (Tele.shift Δ m c).length = Δ.length := by
  simp only [Tele.shift, List.length_mapIdx]

theorem LocTele.mono {C' : Name → Nat → Prop} (hC : ∀ c m, C c m → C' c m) {Δ : Tele} {k k' : Nat} (hk : k ≤ k')
    (h : LocTele.{u} C n k Δ) : LocTele.{u} C' n k' Δ := by
  induction Δ generalizing k k' with
  | nil => trivial
  | cons A Δ ih => exact ⟨h.1.mono hC hk, ih (Nat.succ_le_succ hk) h.2⟩

theorem locCtx_of_tele {Δ : Tele} {Γ : Ctx} (h : LocTele.{u} C n Γ.length Δ) (hΓ : LocCtx.{u} C n Γ) :
    LocCtx.{u} C n (Δ.reverse ++ Γ) := by
  induction Δ generalizing Γ with
  | nil => exact hΓ
  | cons A Δ ih =>
    have := ih (Γ := A :: Γ) h.2 ⟨h.1, hΓ⟩
    rwa [List.reverse_cons, List.append_assoc]

/-- Scoping of the parts of a block. `C'` also allows the types of the block. -/
structure BlockLoc (C C' : Name → Nat → Prop) (B : Block) : Prop where
  sub : ∀ c m, C c m → C' c m
  level : B.level.Scoped B.univs
  params : LocTele.{u} C B.univs 0 B.params
  indices : ∀ f ∈ B.fams, LocTele.{u} C B.univs B.params.length f.indices
  field : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ (p : Nat) (a : Field), c.fields[p]? = some a →
    Loc.{u} C B.univs (B.params.length + B.fams.length + p) a.type
  recur : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∀ γ j is,
    a.recur = some (γ, j, is) → j < B.fams.length ∧ LocTele.{u} C B.univs (B.params.length + p) γ ∧
      ∀ i ∈ is, Loc.{u} C B.univs (B.params.length + p + γ.length) i
  idx : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ i ∈ c.indices, Loc.{u} C B.univs (B.params.length + c.fields.length) i
  own : ∀ f ∈ B.own, f.outer = none ∧ C' f.name B.univs
  nested : ∀ f ∈ B.nested, ∃ ls Ds, f.outer = some (ls, Ds) ∧ C' f.name ls.length ∧ (∀ l ∈ ls, l.Scoped B.univs) ∧
    (∀ D ∈ Ds, Loc.{u} C' B.univs B.params.length D) ∧ ∀ c ∈ f.ctors, C c.name ls.length

section
variable {E : Env} (h : LocEnv.{u} E) {B : Block} {o : Bool} (hB : B.OK o E)
  (hfresh : ∀ f ∈ B.own, ∀ m, ¬ Names E f.name m)
include h hB

theorem famType_loc {f : Family} (hf : f ∈ B.fams) :
    LocTele.{u} (Names E) B.univs 0 B.params ∧ LocTele.{u} (Names E) B.univs B.params.length f.indices ∧
      Loc.{u} (Names E) B.univs B.params.length (B.famType f) := by
  obtain ⟨h1, h2⟩ := isTele_loc h hB.params (Γ := []) trivial
  have h3 := (isTele_loc h (hB.indices f hf) (by simpa using h2)).1
  rw [List.length_reverse] at h3
  exact ⟨h1, h3, loc_pis.2 ⟨h3, hB.level⟩⟩

include hfresh

theorem locEnv_types : LocEnv.{u} (Block.typesEnv E B) ∧ ∀ c m, Names E c m → Names (Block.typesEnv E B) c m := by
  have hc : (Block.typesEnv E B).consts = B.typeConsts ++ E.consts := by
    simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts]
    congr 1
    exact List.flatMap_singleton' B.typeConsts
  have he : (Block.typesEnv E B).eqns = E.eqns := by
    simp [Block.typesEnv, Env.eqns, List.flatMap_append, List.flatMap_map, Decl.eqns]
  have hp : (Block.typesEnv E B).projections = E.projections := by
    simp [Block.typesEnv, Env.projections, List.flatMap_append, List.flatMap_map, Decl.projections]
  have up : ∀ c m, Names E c m → Names (Block.typesEnv E B) c m := fun c m ⟨k, hk, e⟩ =>
    ⟨k, hc ▸ List.mem_append_right _ hk, e⟩
  refine ⟨⟨fun c h1 => ?_, fun q hq => ?_, fun p h1 => ?_, fun p h1 => up _ _ (h.arity p (hp ▸ h1)),
    fun B' hB' p h1 => (h.proof B' (typesEnv_old nofun hB') p h1).imp (·.mono up (Nat.le_refl _)) (up _ _),
    fun B' hB' => List.mem_append_right _ (h.declared B' (typesEnv_old nofun hB')), fun c m m' h1 h2 => ?_⟩, up⟩
  · rw [hc] at h1
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h1
      obtain ⟨h2, _, h3⟩ := famType_loc h hB (List.mem_append_left _ hf)
      exact (loc_pis.2 ⟨h2, by rwa [Nat.zero_add]⟩).mono up (Nat.le_refl _)
    · exact (h.const c h1).mono up (Nat.le_refl _)
  · rw [he] at hq
    exact ⟨(h.eqn q hq).1.mono up (Nat.le_refl _), (h.eqn q hq).2.mono up (Nat.le_refl _)⟩
  · exact (h.proj p (hp ▸ h1)).mono up (Nat.le_refl _)
  · have key {m : Nat} : Names (Block.typesEnv E B) c m → (∃ f ∈ B.own, f.name = c ∧ m = B.univs) ∨ Names E c m := fun ⟨k, hk, e1, e2⟩ => by
      rw [hc] at hk
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk; exact .inl ⟨f, hf, e1, e2.symm⟩
      · exact .inr ⟨k, hk, e1, e2⟩
    rcases key h1 with ⟨f, hf, e1, e2⟩ | h1 <;> rcases key h2 with ⟨f', hf', e3, e4⟩ | h2
    · exact e2.trans e4.symm
    · exact (hfresh f hf _ (e1 ▸ h2)).elim
    · exact (hfresh f' hf' _ (e3 ▸ h1)).elim
    · exact h.unique _ _ _ h1 h2

omit hfresh in
theorem ctorCtx_loc {j : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : c ∈ f.ctors) {p : Nat} (hp : p ≤ c.fields.length) :
    LocCtx.{u} (Names E) B.univs (B.ctorCtx c p) := by
  have hps := (isTele_loc h hB.params (Γ := []) trivial).1
  have hfam : LocCtx.{u} (Names E) B.univs ((famTele B).reverse ++ (B.params.reverse ++ [])) := by
    refine locCtx_of_tele (locTele_iff.2 fun j A hA => ?_) (locCtx_of_tele hps trivial)
    obtain ⟨f, hf, rfl⟩ := famTele_get hA
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]
    exact loc_shift0.2 (famType_loc h hB (List.mem_of_getElem? hf)).2.2
  induction p with
  | zero => rw [ctorCtx_eq]; exact hfam
  | succ p ih =>
    have ih := ih (by omega)
    have ha := List.getElem?_eq_getElem (show p < c.fields.length by omega)
    have h1 := (hasType_loc h ((hB.ctors j f hf c hc).fields p _ ha).typed ih).1
    have e : B.ctorCtx c (p + 1) = c.fields[p].type :: B.ctorCtx c p := by
      rw [ctorCtx_eq, ctorCtx_eq, List.take_succ_eq_append_getElem (by omega), List.map_append, List.reverse_append]
      rfl
    rw [e]; exact ⟨h1, ih⟩

theorem blockLoc (huniq : ∀ k ∈ E.consts, ∀ k' ∈ E.consts, k.name = k'.name → k = k') : BlockLoc.{u} (Names E) (Names (Block.typesEnv E B)) B := by
  obtain ⟨hT, up⟩ := locEnv_types h hB hfresh
  have hps := (isTele_loc h hB.params (Γ := []) trivial).1
  have hlen {c : Ctor} {p : Nat} (hp : p ≤ c.fields.length) :
      (B.ctorCtx c p).length = B.params.length + B.fams.length + p := by
    simp only [ctorCtx_eq, List.length_append, List.length_reverse, List.length_map, List.length_take,
      Nat.min_eq_left hp, famTele, List.length_mapIdx, List.length_nil]
    omega
  refine ⟨up, hB.level, hps, fun f hf => (famType_loc h hB hf).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf c hc p a ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    have hp := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
    rw [← hlen hp]
    exact (hasType_loc h ((hB.ctors j f hj c hc).fields p a ha).typed (ctorCtx_loc h hB hj hc hp)).1
  · intro f hf c hc p a ha γ j' is hr
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    have hp := Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1
    have hpos := ((hB.ctors j f hj c hc).fields p a ha).positive
    rw [hr] at hpos
    refine ⟨hpos.1, ?_⟩
    have h1 := (defEq_loc h hpos.2 (ctorCtx_loc h hB hj hc hp)).2
    rw [hlen hp, Block.occurrence, loc_pis, shift_length, loc_apps] at h1
    refine ⟨(locTele_shift (m := B.fams.length) (c := p) (Nat.le_add_left _ _)).1 ?_, fun i hi => ?_⟩
    · rw [Nat.add_right_comm]; exact h1.1
    · have h2 := h1.2.2 _ (List.mem_map_of_mem hi)
      rw [show B.params.length + B.fams.length + p + γ.length = (B.params.length + p + γ.length) + B.fams.length by omega,
        loc_shift (by omega)] at h2
      exact h2
  · intro f hf c hc i hi
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    have h1 := (hasType_loc h (hB.ctors j f hj c hc).target (ctorCtx_loc h hB hj hc (Nat.le_refl _))).1
    rw [hlen (Nat.le_refl _), Block.occurrence, loc_pis, loc_apps] at h1
    have h2 := h1.2.2 _ (List.mem_map_of_mem hi)
    simp only [Tele.shift, List.mapIdx_nil, List.length_nil, Nat.add_zero] at h2
    rw [show B.params.length + B.fams.length + c.fields.length = (B.params.length + c.fields.length) + B.fams.length by omega,
      loc_shift (by omega)] at h2
    exact h2
  · intro f hf
    refine ⟨hB.own f hf, ⟨⟨f.name, B.univs, Term.pis B.params (B.famType f)⟩, ?_, rfl, rfl⟩⟩
    simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hf, .head _⟩)
  · intro f hf
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨ls, Ds, B₀, g, ho, hN⟩ := hB.nested i f hi
    have hc₀ : LocCtx.{u} (Names (Block.typesEnv E B)) B.univs (B.params.reverse ++ []) :=
      locCtx_of_tele (hps.mono up (Nat.le_refl _)) trivial
    rw [List.append_nil] at hc₀
    have h1 := (hasType_loc hT hN.typed hc₀).1
    rw [Family.at, ho, List.length_reverse, loc_apps] at h1
    refine ⟨ls, Ds, ho, h1.1.1, h1.1.2, h1.2, fun c hc => ?_⟩
    have h2 : c.name ∈ g.ctors.map (·.name) := hN.inst.ctors.1 ▸ List.mem_map.2 ⟨c, hc, rfl⟩
    obtain ⟨c', hc', e⟩ := List.mem_map.1 h2
    have hm : ⟨c'.name, B₀.univs, Term.pis B₀.params (B₀.ctorType g c')⟩ ∈ E.consts :=
      List.mem_flatMap.2 ⟨_, hN.outer.1, List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨g, hN.outer.2, List.mem_map.2 ⟨c', hc', rfl⟩⟩))⟩
    have hg : ⟨g.name, B₀.univs, Term.pis B₀.params (B₀.famType g)⟩ ∈ E.consts :=
      List.mem_flatMap.2 ⟨_, hN.outer.1, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨g, hN.outer.2, rfl⟩))⟩
    obtain ⟨k, hk, e1, e2⟩ := h1.1.1
    simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts] at hk
    have hk : k ∈ E.consts := by
      refine (List.mem_append.1 hk).resolve_left fun hk => ?_
      obtain ⟨_, hk, h3⟩ := List.mem_flatMap.1 hk
      obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hk
      cases List.mem_singleton.1 h3
      exact hfresh f' hf' _ ⟨_, hg, hN.inst.name.symm.trans e1.symm, rfl⟩
    cases huniq _ hk _ hg (e1.trans hN.inst.name)
    exact ⟨_, hm, e, e2⟩

end

end OwnTheory
