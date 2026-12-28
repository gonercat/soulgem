module

public import Soulgem.Rules.Truth.BlockSem
public import Soulgem.Rules.TRecC

/-! The parts of a block are scoped. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Inj TE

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

theorem LocTele.mono {C' : Name → Nat → Prop} (hC : ∀ c m, C c m → C' c m) {Δ : Tele} {k k' : Nat} (hk : k ≤ k')
    (h : LocTele.{u} C n k Δ) : LocTele.{u} C' n k' Δ := by
  induction Δ generalizing k k' with
  | nil => trivial
  | cons A Δ ih => exact ⟨h.1.mono hC hk, ih (Nat.succ_le_succ hk) h.2⟩

theorem motives_length {B : Block} : B.motives.length = B.fams.length := by simp only [Block.motives, List.length_mapIdx]
theorem minors_length {B : Block} : B.minors.length = B.allCtors.length := by simp only [Block.minors, List.length_mapIdx]
theorem types_length {B : Block} {c : Ctor} : (B.types c).length = c.fields.length := by simp only [Block.types, List.length_mapIdx]

/-- Scoping of the parts of a block. `C'` also allows the types of the block. -/
structure BlockLoc (C C' : Name → Nat → Prop) (B : Block) : Prop where
  sub : ∀ c m, C c m → C' c m
  level : B.level.Scoped B.univs
  params : LocTele.{u} C B.univs 0 B.params
  indices : ∀ f ∈ B.fams, LocTele.{u} C B.univs B.params.length f.indices
  field : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ (p : Nat) (a : Field), c.fields[p]? = some a →
    Loc.{u} C B.univs (B.params.length + B.fams.length + p) a.type
  recur : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∀ γ j is,
    a.recur = some (γ, j, is) → LocTele.{u} C B.univs (B.params.length + p) γ ∧ ∀ i ∈ is, Loc.{u} C B.univs (B.params.length + p + γ.length) i
  idx : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ i ∈ c.indices, Loc.{u} C B.univs (B.params.length + c.fields.length) i
  types : ∀ f ∈ B.fams, ∀ c ∈ f.ctors, LocTele.{u} C' B.univs B.params.length (B.types c)

/-- The constants of `E`, the types and the constructors of `B`. -/
def CtorNamed (E : Env) (B : Block) (c : Name) (m : Nat) : Prop :=
  ∃ k ∈ B.typeConsts ++ B.ctorConsts ++ E.consts, k.name = c ∧ k.univs = m

section
variable {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hb : Blk H E B t Con)
include hb

theorem block_loc : BlockLoc.{u} (Names E) (Names (Block.typesEnv E B)) B := by
  have n0 : ∀ c ∈ E.consts, Names E c.name c.univs := fun c h => ⟨c, h, rfl, rfl⟩
  have n1 : ∀ c ∈ (E₁ (bsg H E B) B).consts, Names (Block.typesEnv E B) c.name c.univs := fun c h => ⟨c, typesEnv_consts ▸ h, rfl, rfl⟩
  have hS : Inj.ClosedEnv ((bsg H E B).at t) := (hb.typed.at t).closed
  have loc {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J ((bsg H E B).at t) n Γ e e' A) := loc_typed.{u} (C := Names E) n0 hS h
  have hlen {c : Ctor} {p : Nat} (hp : p ≤ c.fields.length) : (B.ctorCtx c p).length = B.params.length + B.fams.length + p := by
    simp only [ctorCtx_eq, List.length_append, List.length_reverse, List.length_map, List.length_take, Nat.min_eq_left hp, famTele, List.length_mapIdx, List.length_nil]
    omega
  refine ⟨fun c m ⟨k, hk, e⟩ => ⟨k, typesEnv_consts ▸ List.mem_append_right _ hk, e⟩, hb.bj.level, isTel_loc n0 hS hb.bj.params, fun f hf => ?_, fun f hf c hc p a ha => ?_, fun f hf c hc p a ha γ j' is hr => ?_,
    fun f hf c hc i hi => ?_, fun f hf c hc => ?_⟩
  · simpa using isTel_loc.{u} (C := Names E) n0 hS (hb.bj.indices f hf)
  all_goals obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  · rw [← hlen (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1)]
    exact (loc ((hb.bj.ctors j f hj c hc).fields p a ha)).1
  · obtain ⟨_, _, h1⟩ := (hb.bj.ctors j f hj c hc).recur p a _ _ _ ha hr
    have h1 := (loc h1).2.1
    rw [hlen (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ha).1), Block.occurrence, loc_pis, Term.shift_length, loc_apps] at h1
    refine ⟨(locTele_shift (m := B.fams.length) (c := p) (Nat.le_add_left _ _)).1 ?_, fun i hi => ?_⟩
    · rw [Nat.add_right_comm]; exact h1.1
    · have h2 := h1.2.2 _ (List.mem_map_of_mem hi)
      rwa [show B.params.length + B.fams.length + p + γ.length = (B.params.length + p + γ.length) + B.fams.length by omega, loc_shift (by omega)] at h2
  · have h1 := (loc (hb.bj.ctors j f hj c hc).target).1
    rw [hlen (Nat.le_refl _), Block.occurrence, loc_pis, loc_apps] at h1
    have h2 := h1.2.2 _ (List.mem_map_of_mem hi)
    simp only [Tele.shift, List.mapIdx_nil, List.length_nil, Nat.add_zero] at h2
    rwa [show B.params.length + B.fams.length + c.fields.length = (B.params.length + c.fields.length) + B.fams.length by omega, loc_shift (by omega)] at h2
  · simpa using isTel_loc.{u} n1 hb.r₁.cl (ctorF hb.bj hb.g₁ hj hc).tele

theorem rec_loc {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : LocTele.{u} (CtorNamed E B) B.recUnivs 0 (teleT B f) :=
  isTel_loc (fun c h => ⟨c, by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _), rfl, rfl⟩)
    (TE.data₂ hb.bj hb.g₁ hb.n₁).ok.closed (tele_ok (TE.data₂ hb.bj hb.g₁ hb.n₁) hf).1
end

end OwnTheory
