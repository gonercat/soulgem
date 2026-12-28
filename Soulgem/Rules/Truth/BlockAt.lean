module

public import Soulgem.Rules.Truth.Stage
public import Soulgem.Rules.Truth.FieldSem
public import Soulgem.Rules.Truth.Nested

/-! The meaning of a block, and the types that it declares. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

theorem mem_typesEnv {E : Env} {B : Block} {d : Decl} (hd : d ∈ Block.typesEnv E B) : (d.eqns = [] ∧ d.projections = []) ∨ d ∈ E := by
  rcases List.mem_append.1 hd with h | h
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨rfl, rfl⟩
  · exact .inr h

theorem typesEnv_eqns {E : Env} {B : Block} {d : Decl} {q : Eqn} (hd : d ∈ Block.typesEnv E B) (hq : q ∈ d.eqns) : d ∈ E :=
  (mem_typesEnv hd).resolve_left fun h => by rw [h.1] at hq; cases hq
theorem typesEnv_projs {E : Env} {B : Block} {d : Decl} {p : Projection} (hd : d ∈ Block.typesEnv E B) (hp : p ∈ d.projections) : d ∈ E :=
  (mem_typesEnv hd).resolve_left fun h => by rw [h.2] at hp; cases hp

variable [Bd]

/-- The block `B` has its meaning at the valuations with room for its height. -/
def BlockAt (𝓘 : Itps.{u}) (B : Block) : Prop := ∀ v : Nat → Nat, Room (Bd.H (blockKey B)) v → Ev fun M => ∀ ρ : Nat → M.V,
  TelTy (𝓘 M) v ρ B.params ∧ ∀ ps, TelSat (𝓘 M) v ρ B.params ps →
    BlockSem (𝓘 M) v B (ext ρ ps) ∧ AtOK (𝓘 M) v B (ext ρ ps)

section
variable {E : Env} {𝓘 : Itps.{u}} (hm : Models E 𝓘)
include hm

omit [Bd] hm in
theorem famVal_mem {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ)
    {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    famVal I v B ρ j f ∈ val I v (B.famType f) ρ ∧ Ty (val I v (B.famType f) ρ) := by
  have ht := famType_Ty h.height (h.idx j f hf)
  refine ⟨?_, ht⟩
  rw [Block.famType, val_pis] at ht ⊢
  exact lamT_mem (h.idx j f hf) (fun _ _ => U_Ty (k := B.level.eval v + 1) (by have := h.height; omega) (U_mem_U (by have := h.height; omega)))
    fun xs hx => (good_ind h j f hf xs hx).1

variable {B : Block} {o : Bool} (hB : B.OK o E) (hI : ∀ M, BlockItp (𝓘 M) B)
include hB hI

omit [Bd] hm hB in
/-- The declared types, applied to the parameters. -/
theorem own_fam {M : Model.{u}} {v : Nat → Nat} {ρ : Nat → M.V} (h1 : TelTy (𝓘 M) v ρ B.params)
    (h2 : ∀ ps, TelSat (𝓘 M) v ρ B.params ps → BlockSem (𝓘 M) v B (ext ρ ps)) {j : Nat} {f : Family} (hf : B.own[j]? = some f) :
    (𝓘 M f.name ((Level.params B.univs).map (·.eval v)) ∈ piT (𝓘 M) v ρ B.params (fun ps => val (𝓘 M) v (B.famType f) (ext ρ ps)) ∧
      Ty (piT (𝓘 M) v ρ B.params (fun ps => val (𝓘 M) v (B.famType f) (ext ρ ps)))) ∧
    ∀ ps, TelSat (𝓘 M) v ρ B.params ps → aps (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) ps =
      famVal (𝓘 M) v B (ext ρ ps) j f := by
  have h3 := fun ps hp => famVal_mem (h2 ps hp) (own_get hf)
  rw [(hI M).type j f hf v ρ]
  exact ⟨⟨lamT_mem h1 (fun ps hp => (h3 ps hp).2) fun ps hp => (h3 ps hp).1, piT_Ty h1 fun ps hp => (h3 ps hp).2⟩,
    fun ps hp => aps_lamT h1 (fun ps hp => .of_mem (h3 ps hp).1 (h3 ps hp).2.1) hp⟩

omit [Bd] hm hB in
theorem own_top {M : Model.{u}} {j : Nat} {f : Family} (hf : B.own[j]? = some f) (v : Nat → Nat) :
    Top (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) := by
  rw [(hI M).type j f hf v fun _ => empty]
  exact top_lamT fun _ => top_lamT fun _ => top_code _

omit hB in
theorem models_types {t : Nat} (ht : ∀ f ∈ B.own, t ≤ Bd.H f.name) (hsem : ∀ v : Nat → Nat, Room t v → Ev fun M => ∀ ρ : Nat → M.V, TelTy (𝓘 M) v ρ B.params ∧
    ∀ ps, TelSat (𝓘 M) v ρ B.params ps → BlockSem (𝓘 M) v B (ext ρ ps)) : Models (Block.typesEnv E B) 𝓘 := by
  have hc : (Block.typesEnv E B).consts = B.typeConsts ++ E.consts := by
    simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts]
    exact congrArg (· ++ _) (List.flatMap_singleton' B.typeConsts)
  refine ⟨fun c h1 v hv => ?_, fun d hd q hq => hm.eqn d (typesEnv_eqns hd hq) q hq, fun d hd p hp => hm.proj d (typesEnv_projs hd hp) p hp, fun B' hB' => hm.proofs B' (typesEnv_old nofun hB'), fun c h1 M us hu => ?_⟩ <;> rw [hc] at h1
  rcases List.mem_append.1 h1 with h1 | h1
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    refine (hsem v (hv.mono (ht f hf))).mono fun M hM ρ => ?_
    have := (own_fam hI (hM ρ).1 (hM ρ).2 hj).1
    show Ty (val (𝓘 M) v (Term.pis B.params (B.famType f)) ρ) ∧ _ ∈ val (𝓘 M) v (Term.pis B.params (B.famType f)) ρ
    rw [val_pis]
    exact this.symm
  · exact hm.const c h1 v hv
  rcases List.mem_append.1 h1 with h1 | h1
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    exact eq_params hu ▸ own_top hI hj _
  · exact hm.top c h1 M us hu

end

end OwnTheory
