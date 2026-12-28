module

public import Soulgem.Rules.Truth.ContainerSem
public import Soulgem.Rules.Truth.Groups

/-! The values of the types that nested families stand for are closed under the constructors. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B B₁ : Block} {ρ : Nat → M.V} {ls : List Level} {Ds : List Term} {f g : Family} {k₁ : Nat}

/-- `Fs` are the values of the types that the families of `B` stand for. -/
def RealVals (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (Fs : List M.V) : Prop :=
  Fs.length = B.fams.length ∧ ∀ (j : Nat) (f : Family), B.fams[j]? = some f → Fs[j]? = some (val I v (f.at B f.name) ρ)

variable {Fs : List M.V} (hR : RealVals I v B ρ Fs) (hL : FamAt B B₁ ls Ds f g) (hg : B₁.fams[k₁]? = some g)
  (hS : BlockSem I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ)))) (hA : AtOK I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ))))
  {i : Nat} {c c₁ : Ctor} (hc : f.ctors[i]? = some c) (hc₁ : g.ctors[i]? = some c₁) {fs : List M.V}
include hL

theorem famAt_ctor (hc : f.ctors[i]? = some c) : ∃ c₁, g.ctors[i]? = some c₁ :=
  ⟨_, List.getElem?_eq_getElem (hL.ctors ▸ (List.getElem?_eq_some_iff.1 hc).1)⟩

include hR hA hc hc₁
theorem real_fields : FieldsSat I v ρ Fs c c.fields.length fs ↔
      FieldsSat I (levelVal v ls) (ext ρ (Ds.map (val I v · ρ))) (famVals I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ)))
        (Ind I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ))))) c₁ c₁.fields.length fs := by
  obtain ⟨_, _, h1, h2⟩ := hL.ctor i c c₁ hc hc₁
  rw [fieldsSat_iff (Nat.le_refl _), fieldsSat_iff (Nat.le_refl _), h1]
  refine and_congr_right fun hl' => forall_congr' fun p => ?_
  have key {a a₀ : Field} (ha : c.fields[p]? = some a) (ha₀ : c₁.fields[p]? = some a₀) :
      val I v a.type (ext (ext ρ Fs) (fs.take p)) = val I (levelVal v ls) a₀.type (ext (ext (ext ρ (Ds.map (val I v · ρ)))
        (famVals I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ))) (Ind I (levelVal v ls) B₁ (ext ρ (Ds.map (val I v · ρ)))))) (fs.take p)) := by
    have hp : p = (fs.take p).length := by
      rw [List.length_take]; have := (List.getElem?_eq_some_iff.1 ha₀).1; omega
    rw [← val_close_of hR.1 hR.2 hp, val_of_nf (h2 p a a₀ ha ha₀), val_instAt hp, val_close hA.fam hp]
  constructor
  · intro h3 a₀ x hp ha₀ hx
    have ha := List.getElem?_eq_getElem (h1.symm ▸ hp : p < c.fields.length)
    rw [← key ha ha₀]; exact h3 _ x hp ha hx
  · intro h3 a x hp ha hx
    have ha₀ := List.getElem?_eq_getElem hp
    rw [key ha ha₀]; exact h3 _ x hp ha₀ hx

include hg hS
theorem real_ctor (hlv : B₁.level.eval (levelVal v ls) = B.level.eval v) (hs : FieldsSat I v ρ Fs c c.fields.length fs) :
    ctorVal v B i fs ∈ aps (val I v (f.at B f.name) ρ) (c.indices.map (val I v · (ext ρ fs))) ∧
      aps (val I v (f.at B c.name) ρ) fs = ctorVal v B i fs := by
  have hl : fs.length = c.fields.length := ((fieldsSat_iff (Nat.le_refl _)).1 hs).1
  obtain ⟨h1, h2, h3, _⟩ := hL.ctor i c c₁ hc hc₁
  obtain ⟨hr, hx⟩ := mk_rule hS hg hc₁ ((real_fields hR hL hA hc hc₁).1 hs)
  have hv (c : Name) : val I v (f.at B c) ρ = val I (levelVal v ls) (g.at B₁ c) (ext ρ (Ds.map (val I v · ρ))) := by
    rw [val_of_nf (hL.inst c)]; exact val_instAt (ys := []) rfl
  have e : ctorVal v B i fs = ctorVal (levelVal v ls) B₁ i fs := by simp only [ctorVal, hlv]
  rw [link_idx h2 hl.symm, hv, hv, h1, e, hL.name, fam_app hS hA hg hx, mem_coll_ind hS hg hx]
  exact ⟨ind_intro hS hr, hA.ctor hr⟩
end
end OwnTheory
