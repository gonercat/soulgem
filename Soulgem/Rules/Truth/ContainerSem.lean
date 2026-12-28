module

public import Soulgem.Rules.Truth.Subst
public import Soulgem.Rules.Truth.BlockAt

/-! Real values of nested occurrences: a nested family is a type function of its container, at the container's level. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model
open Inj TE

universe u

section
variable {E : Env}

variable {B B₀ : Block} {j : Nat} {f g : Family} {ls : List Level} {Ds : List Term}

/-- What typing says about the value of a nested family `f = g.{ls} Ds`. -/
structure NestedSem {M : Model.{u}} (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (B₀ : Block) (ls : List Level) (Ds : List Term)
    (f : Family) : Prop where
  type : val I v (f.at B f.name) ρ ∈ piT I v ρ f.indices fun _ => U (B.level.eval v)
  live : B₀.level.eval (levelVal v ls) = B.level.eval v ∧
    BlockSem I (levelVal v ls) B₀ (pushes ρ (Ds.map (val I v · ρ))) ∧ AtOK I (levelVal v ls) B₀ (pushes ρ (Ds.map (val I v · ρ)))

theorem nestedSem [Bd] {t : Nat} {Con : TyD → Prop} {𝓘 : Itps.{u}} (hb : Blk Bd.base E B t Con) (hT : Models (Block.typesEnv E B) 𝓘) (hB₀ : BlockAt 𝓘 B₀)
    (hf : f ∈ B.fams) (hh : Host Bd.base E B f ls Ds B₀ g) (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) : Ev fun M => ∀ ρ : Nat → M.V,
      Sat (𝓘 M) v B.params.reverse ρ → NestedSem (𝓘 M) v B ρ B₀ ls Ds f := by
  have hK := keys_types (B := B) hb.steps.keys
  have h1 := hh.args
  have h2 := fam_ty hb.bj hb.g₁ hf
  rw [← sig_types] at h1 h2
  refine (((sound hT v hv hK h2).and (args_sound hT v hv hK h1)).and (hB₀ (levelVal v ls) (hv.inst hh.cfit))).mono fun M ⟨⟨h1, h2⟩, h3⟩ ρ hρ => ⟨?_, ?_, ?_⟩
  · have := (h1 ρ hρ).2.1; rwa [Block.famType, val_pis] at this
  · have := eval_of (hh.level hb hf).1 v; rwa [Level.eval_inst] at this
  · exact (h3 ρ).2 _ (telSat_instL.1 (h2 ρ hρ))
end
end OwnTheory
