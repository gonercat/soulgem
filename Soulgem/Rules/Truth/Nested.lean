module

public import Soulgem.Rules.Truth.Norm
public import Soulgem.Rules.Truth.ConstSem

/-! Terms of a container at the arguments of a nested occurrence. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open LeanRules.Term (instAt)
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

/-- Values of the levels `ls`. -/
def levelVal (v : Nat → Nat) (ls : List Level) (i : Nat) : Nat := (ls[i]?.getD (.param i)).eval v

theorem telSat_instL {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ls : List Level} {Δ : Tele} : ∀ {ρ : Nat → M.V} {xs : List M.V},
    TelSat I v ρ (Δ.map (·.instL ls)) xs ↔ TelSat I (levelVal v ls) ρ Δ xs := by
  induction Δ with
  | nil => exact .rfl
  | cons A Δ ih => intro ρ xs; simp only [List.map_cons, TelSat, val_instL, ih]; rfl

theorem val_args {Ds : List Term} {ρ : Nat → M.V} {i : Nat} : pushes ρ (Ds.map (val I v · ρ)) i =
    match Ds.reverse[i]? with
    | some D => val I v D ρ
    | none => ρ (i - Ds.length) := by
  by_cases hi : i < Ds.length
  · have hj := List.getElem?_eq_getElem (show Ds.length - 1 - i < Ds.length by omega)
    rw [List.getElem?_reverse hi, hj]
    exact val_var_get (I := I) (v := v) (ys := []) (xs := Ds.map (val I v · ρ)) (i := Ds.length - 1 - i)
      (by rw [List.getElem?_map, hj]; rfl) (by simp only [List.length_nil, List.length_map]; omega)
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + Ds.length := ⟨i - Ds.length, by omega⟩
    rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
    have := pushes_add (σ := ρ) (as := Ds.map (val I v · ρ)) (i := m)
    grind

theorem val_instAt {ls : List Level} {Ds : List Term} {t : Term} {ρ : Nat → M.V} {ys : List M.V} {p : Nat}
    (hp : p = ys.length) : val I v (instAt ls Ds p t) (pushes ρ ys) =
      val I (levelVal v ls) t (pushes (pushes ρ (Ds.map (val I v · ρ))) ys) := by
  subst hp
  rw [instAt, val_subst, val_instL]
  congr 1; funext i
  by_cases hi : i < ys.length
  · simp only [hi, ite_true]; exact pushes_base hi
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + ys.length := ⟨i - ys.length, by omega⟩
    simp only [hi, ite_false]
    rw [pushes_add, val_args, Nat.add_sub_cancel]
    cases hn : Ds.reverse[m]? with
    | some D => exact val_shift_ext0 rfl
    | none =>
      have := List.getElem?_eq_none_iff.1 hn
      rw [List.length_reverse] at this
      show pushes ρ ys _ = _
      rw [show m + ys.length - Ds.length = (m - Ds.length) + ys.length by omega, pushes_add]

theorem link_idx {ls : List Level} {Ds : List Term} {ρ : Nat → M.V} {c c₀ : Ctor} {fs : List M.V} (h : c.indices.map Term.nf = (c₀.indices.map (instAt ls Ds c.fields.length)).map Term.nf)
    (hl : c.fields.length = fs.length) : c.indices.map (val I v · (pushes ρ fs)) =
      c₀.indices.map (val I (levelVal v ls) · (pushes (pushes ρ (Ds.map (val I v · ρ))) fs)) := by
  have e (L : List Term) : L.map (val I v · (pushes ρ fs)) = (L.map Term.nf).map (val I v · (pushes ρ fs)) := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => val_nf.symm
  rw [e, h, ← e, List.map_map]
  exact List.map_congr_left fun i _ => val_instAt hl
end

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V}

theorem ctorCtx_sat (h : BlockSem I v B ρ) (hρ : Sat I v B.params.reverse ρ) {j k : Nat} {f : Family} {c : Ctor}
    (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) {Fs : List M.V} (hF : FamOK I v B ρ Fs) {p : Nat}
    (hp : p ≤ c.fields.length) {fs : List M.V} (hs : FieldsSat I v ρ Fs c p fs) :
    Sat I v (B.ctorCtx c p) (pushes (pushes ρ Fs) fs) := by
  rw [ctorCtx_eq, List.append_nil]
  refine (hρ.ext (famTele_ty h.height h.idx) (famTele_sat hF)).ext (telTy_iff.2 fun i A xs hA hx => ?_) hs
  have hi := (List.getElem?_eq_some_iff.1 hA).1
  simp only [List.length_map, List.length_take] at hi
  simp only [List.getElem?_map, List.getElem?_take, show i < p by omega, ite_true, Option.map_eq_some_iff] at hA
  obtain ⟨a, ha, rfl⟩ := hA
  rw [← List.map_take, List.take_take, Nat.min_eq_left (by omega)] at hx
  exact field_Ty h hf hc ha hF hx
end

end OwnTheory
