module

public import Soulgem.Checker.Blocks.InRenames

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

def formsAt (φs : List (List (List DForm))) (s c : Nat) : Option (List DForm) := (φs[s]?).bind (·[c]?)

def DGroup.ctor (o : DGroup) (s c : Nat) : Option DCtor := (o.ctors[s]?).bind (·[c]?)

structure Fine (Φ : Table) (D : Set Name) (Δ : Cxt) (g : Nat) (o : DGroup) (φs : List (List (List DForm))) : Prop where
  ctor : ∀ (s c : Nat) C, o.ctor s c = some C → ∃ φ, formsAt φs s c = some φ ∧ φ.length = C.fields.length ∧
    (∀ (f : Nat) ψ, φ[f]? = some ψ → ψ.Clean Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f)) ∧
    Cxt.Good Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length) ∧
    ∀ t ∈ C.targets, Cxt.Has Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length) t

theorem DSkel.Holds.fine {Y : Judgements Φ} {g o φs} (h : S.Holds Y D ps ls Δ g o φs) (hΔ : Δ.Good Φ D) (ho : ∀ A ∈ o.own, Δ.Has Φ D A) : Fine Φ D Δ g o φs := by
    refine ⟨fun s c C hC => ?_⟩
    obtain ⟨φ, h1, h2, h3, h4⟩ := h s c C hC
    refine ⟨φ, h1, h2, fun f ψ hψ => ?_, (hΔ.types ho).append fun f x hx => ?_, fun t ht => (h4 t ht).1⟩
    · have hf := (List.getElem?_eq_some_iff.mp hψ).1
      exact (h3 f _ ψ (List.getElem?_eq_getElem (h2 ▸ hf)) hψ).2.clean
    · have hf := (List.getElem?_eq_some_iff.mp hx).1
      rw [DCtor.fields_length h2, Nat.min_self] at hf
      have a1 := List.getElem?_eq_getElem hf
      have a2 := List.getElem?_eq_getElem (h2.symm ▸ hf : f < φ.length)
      rw [DCtor.fields_get hf a1 a2] at hx
      cases hx
      rw [DCtor.fields_take hf.le]
      exact (h3 f _ _ a1 a2).1

namespace DSkel

def openInst (S : DSkel) (ps : List Name) (ls : List RawLevel) (g : Nat) (J : DInst) : RInst :=
  ⟨J.head, J.levels.map (·.subst ps ls), J.params.map (·.inVars ps ls (2 * ·) S.base.trees),
    ctorsIn ps ls ((S.base ++ Cxt.types (g + 1) J.group.own).map Prod.fst) J.group J.forms⟩

theorem insts_get (g : Nat) : (S.skel ps ls qs).insts[g]? = (S.insts[g]?).map (S.openInst ps ls g) := by
  simp only [skel, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl

theorem base_trees (S : DSkel) : S.base.trees = S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees := by
  simp [base, paramCxt, Cxt.trees, List.map_map, Function.comp_def]

theorem paramCxt_trees (S : DSkel) : S.paramCxt.trees = S.params.map Prod.fst := by
  simp [paramCxt, Cxt.trees, List.map_map, Function.comp_def]

end DSkel

end Soulgem
