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

universe u

section
variable {M : Model.{u}}

theorem Raw.no_two_cycle {x y : M.V} (hx : Raw.Top x) (h1 : x ∈ᵣ y) (h2 : y ∈ᵣ x) : False := by
  have ha : Acc (fun a b : M.V => a ∈ᵣ b) x := M.found hx
  revert y
  induction ha with
  | intro x _ ih => exact fun {y} h1 h2 => ih y h2 (.of_mem h2 hx) h2 h1

theorem not_mem_self {x : M.V} (hx : Top x) : ¬ x ∈ x := fun h =>
  have ⟨_, h1⟩ := (Raw.mem_El hx).1 h
  Raw.no_two_cycle hx ((Raw.mem_single hx).2 rfl) h1

theorem U_inj {a b : Nat} (ha : a ≤ M.N) (hb : b ≤ M.N) (h : (U a : M.V) = U b) : a = b := by
  have key {a b : Nat} (hb : b ≤ M.N) (hab : a < b) : (U a : M.V) ≠ U b := fun h => by
    have h1 : (U a : M.V) ∈ (U b : M.V) := U_mono hb hab (U_mem_U (by omega))
    have h2 : Top (U a : M.V) := .of_mem h1 (code_top (rawU_top hb))
    exact not_mem_self h2 (h ▸ h1 : (U a : M.V) ∈ (U a : M.V))
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · exact (key hb h1 h).elim
  · exact h1
  · exact (key ha h1 h.symm).elim

theorem Spine.trans {T T' T'' : M.V} {as bs : List M.V} (h : Spine T as T') (h' : Spine T' bs T'') : Spine T (as ++ bs) T'' := by
  induction h with
  | nil => exact h'
  | cons e ha _ ih => exact .cons e ha (ih h')

variable {I : Itp M} {v : Nat → Nat}

theorem Spine.of_telSat {Δ : Tele} {ρ : Nat → M.V} {C : List M.V → M.V} {xs : List M.V} (h : TelSat I v ρ Δ xs) :
    Spine (piT I v ρ Δ C) xs (C xs) := by
  induction Δ generalizing ρ C xs with
  | nil => cases h; exact .nil
  | cons A Δ ih => obtain ⟨x, ys, rfl, hx, hy⟩ := h; exact .cons rfl hx (ih (C := fun ys => C (x :: ys)) hy)
end

section
variable {E : Env} {n : Nat}


theorem type_mem {B₀ : Block} (h : .induct B₀ ∈ E) {g : Family} (hg : g ∈ B₀.own) :
    (⟨g.name, B₀.univs, .pis B₀.params (B₀.famType g)⟩ : Const) ∈ E.consts :=
  List.mem_flatMap.2 ⟨_, h, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))⟩

/-- The constants of an environment have different names. -/
def UniqueNames (E : Env) : Prop := ∀ k ∈ E.consts, ∀ k' ∈ E.consts, k.name = k'.name → k = k'

variable {B B₀ : Block} {j : Nat} {f g : Family} {ls : List Level} {Ds : List Term}

/-- What typing says about the value of a nested family `f = g.{ls} Ds`. -/
structure NestedSem {M : Model.{u}} (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (B₀ : Block) (ls : List Level) (Ds : List Term)
    (f : Family) : Prop where
  type : val I v (f.at B f.name) ρ ∈ piT I v ρ f.indices fun _ => U (B.level.eval v)
  live : (∃ xs, TelSat I v ρ f.indices xs) → B₀.level.eval (levelVal v ls) = B.level.eval v ∧
    BlockSem I (levelVal v ls) B₀ (ext ρ (Ds.map (val I v · ρ))) ∧ AtOK I (levelVal v ls) B₀ (ext ρ (Ds.map (val I v · ρ)))

theorem nestedSem [Bd] {m : Nat} {𝓘 : Itps.{u}} (hT : Models (Block.typesEnv E B) 𝓘) (hB₀ : BlockAt 𝓘 B₀)
    (hl : Within B.level (m + 1)) (hl₀ : Within B₀.level (Bd.H (blockKey B₀) + 1)) (hd : Fits (Bd.H (blockKey B₀)) m ls)
    (ht : HTb Bd.H m (Block.typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f)) (hu : UniqueNames (Block.typesEnv E B))
    (ho : f.outer = some (ls, Ds)) (hN : Block.NestedOK E B j f ls Ds B₀ g) (hdl : Ds.length = B₀.params.length) (v : Nat → Nat) (hv : Room m v) : Ev fun M => ∀ ρ : Nat → M.V,
      Sat (𝓘 M) v B.params.reverse ρ → NestedSem (𝓘 M) v B ρ B₀ ls Ds f := by
  have ht' := ht
  rw [Family.at, ho] at ht'
  obtain ⟨T₀, h1, h2⟩ := spine_of_typed hT v hv ht'
  obtain ⟨k, hk, h3, _, h4⟩ := const_inv h1
  cases hu k hk _ (typesEnv_consts ▸ List.mem_append_right _ (type_mem hN.outer.1 hN.outer.2)) (h3.trans hN.inst.name)
  refine (((h2.and (conv_val hT v hv h4)).and ((hasType_sound hT v hv ht).and (hasType_sound hT v hv h1))).and
    ((hB₀ (levelVal v ls) (hv.inst hd)).and ((Ev.height (hv.lvl0 hl)).and (Ev.height ((hv.inst hd).lvl0 hl₀))))).mono fun M hM ρ hρ => ?_
  obtain ⟨⟨⟨h5, h6⟩, h7, h8⟩, h9, hle, hle₀⟩ := hM
  change B₀.level.eval (levelVal v ls) + 2 ≤ M.N at hle₀
  have h5 := h5 ρ hρ
  have h7 := (h7 ρ hρ).2
  have h8 := (h8 ρ hρ).2
  rw [Block.famType, val_pis] at h7
  refine ⟨h7, fun ⟨xs, hx⟩ => ?_⟩
  rw [← h6 ρ hρ, val_instL] at h5 h8
  simp only [Block.famType, val_pis] at h5 h8
  have h10 := h5.trans (Spine.of_telSat hx)
  have e : (piT (𝓘 M) (levelVal v ls) ρ B₀.params fun ps => piT (𝓘 M) (levelVal v ls) (ext ρ ps) g.indices fun _ =>
      U (B₀.level.eval (levelVal v ls))) = piT (𝓘 M) (levelVal v ls) ρ (B₀.params ++ g.indices) fun _ => U (B₀.level.eval (levelVal v ls)) :=
    (piT_append (B := fun _ => U (B₀.level.eval (levelVal v ls)))).symm
  replace h10 := e ▸ (show Spine (piT (𝓘 M) (levelVal v ls) ρ B₀.params fun ps => piT (𝓘 M) (levelVal v ls) (ext ρ ps) g.indices fun _ =>
      U (B₀.level.eval (levelVal v ls))) _ (U (B.level.eval v)) from h10)
  replace h8 := e ▸ (show _ ∈ (piT (𝓘 M) (levelVal v ls) ρ B₀.params fun ps => piT (𝓘 M) (levelVal v ls) (ext ρ ps) g.indices fun _ =>
      U (B₀.level.eval (levelVal v ls))) from h8)
  have h11 := h10.telSat h8 (fun _ _ => one_mem_U (by omega)) (one_mem_U (by omega))
  obtain ⟨ds, ys, e, h12, _⟩ := telSat_append.1 h11.1
  have hl : (Ds.map (val (𝓘 M) v · ρ)).length = ds.length := by rw [List.length_map, hdl, h12.length]
  obtain ⟨rfl, _⟩ := List.append_inj e hl
  exact ⟨(U_inj (by omega) (by omega) h11.2).symm, (h9 ρ).2 _ h12⟩
end
end OwnTheory
