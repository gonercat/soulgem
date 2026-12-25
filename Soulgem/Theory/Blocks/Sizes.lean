module

public import Soulgem.Theory.Blocks.Arrow

/-! The numbers of a skeleton and those of a signature: classes and minor premises come in the same order. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ι : IndSig}

structure Sizes (S : DSkel) (Φ : Table) (b : RawBlock) (ι : IndSig) : Prop where
  nparams : ι.nparams = S.np
  ninsts : ι.ninsts = S.insts.length
  params : ∀ g : ι.Grp, (ι.sigOf g).nparams = (S.record Φ b (grpNo g)).nparams
  nsorts : ∀ g : ι.Grp, (ι.sigOf g).nsorts = (S.record Φ b (grpNo g)).types.length
  nindices : ∀ k : ι.Cls, ι.ar k = (S.typeAt Φ b (clsNo k)).nindices
  nctors : ∀ k : ι.Cls, (ι.sigOf k.1).nctors k.2 = (S.ctorsAt Φ b (clsNo k)).length
  nfields : ∀ (k : ι.Cls) (c : Fin ((ι.sigOf k.1).nctors k.2)), (ι.sigOf k.1).nfields k.2 c = ((S.ctorsAt Φ b (clsNo k)).getD c.val default).nfields

def minNo (m : ι.Minor) : (Nat × Nat) × Nat := (clsNo m.1, m.2.val)

theorem minNo_inj : Function.Injective (minNo (ι := ι)) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ h
  simp only [minNo, Prod.mk.injEq] at h
  obtain rfl := clsNo_inj h.1
  rw [Fin.ext h.2]

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem map_finRange_val {β : Type} (n : Nat) (f : Nat → β) : (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  rw [← map_val_finRange, List.map_map]; rfl

namespace Sizes

variable {S : DSkel} {b : RawBlock} (h : Sizes S Φ b ι)
include h

theorem classes : ι.classes.map clsNo = S.classes Φ b := by
  have h1 (g : ι.Grp) : (List.finRange (ι.sigOf g).nsorts).map (fun s => clsNo ⟨g, s⟩) =
      (List.range (S.record Φ b (grpNo g)).types.length).map (grpNo g, ·) := by
    rw [← h.nsorts g, ← map_finRange_val]
    exact List.map_congr_left fun s _ => clsNo_eq g s
  rw [DSkel.classes, IndSig.classes, List.sigma, List.map_flatMap, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
  simp only [List.map_map, List.flatMap_map]
  congr 1
  · exact h1 none
  · rw [← h.ninsts, List.flatMap_def, List.flatMap_def, ← map_finRange_val]
    congr 1
    exact List.map_congr_left fun g _ => h1 (some g)

theorem minors : ι.minors.map minNo = S.minors Φ b := by
  rw [DSkel.minors, IndSig.minors, List.sigma, List.map_flatMap, ← h.classes, List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
  rw [← h.nctors k, List.map_map, ← map_finRange_val]
  rfl

theorem nmotives : (S.classes Φ b).length = ι.nmotives := by rw [← h.classes, List.length_map]

theorem nminors : (S.minors Φ b).length = ι.nminors := by rw [← h.minors, List.length_map]

theorem class_get (i : Fin ι.nmotives) : (S.classes Φ b)[i.val]? = some (clsNo ι.classes[i.val]) := by
  rw [← h.classes, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl

theorem minor_get (i : Fin ι.nminors) : (S.minors Φ b)[i.val]? = some (minNo ι.minors[i.val]) := by
  rw [← h.minors, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl

theorem classIdx (k : ι.Cls) : (S.classes Φ b).idxOf (clsNo k) = (ι.classPos k).val := by
  have h1 := h.class_get (ι.classPos k)
  rw [IndSig.classes_classPos] at h1
  exact (idx_of (by rw [← h.classes]; exact ι.classes_nodup.map fun _ _ => clsNo_inj) h1).2

theorem minorIdx (m : ι.Minor) : (S.minors Φ b).idxOf (minNo m) = (ι.minorPos m).val := by
  have h1 := h.minor_get (ι.minorPos m)
  rw [IndSig.minors_minorPos] at h1
  exact (idx_of (by rw [← h.minors]; exact ι.minors_nodup.map minNo_inj) h1).2

end Sizes

end Soulgem
