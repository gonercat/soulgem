module

public import ConLeche.SetTheory.Derive.LfpFam
import ConLeche.SetTheory.Derive.Pt
public import ConLeche.SetTheory.Core
@[expose] public section

/-! # Recursion from induction: the recursor family's graph as a least fixed point -/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-- The graph's selector: the fibre's element (the point off the graph). -/
noncomputable def recSel (G : V) (i : V) : V :=
  open Classical in
  if h : ∃ v, v ∈ˢ app G i then Classical.choose h else pt

theorem recSel_mem {G i : V} (h : ∃ v, v ∈ˢ app G i) : recSel G i ∈ˢ app G i := by
  unfold recSel
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-! ## The graph -/

section Graph

variable {R : Type u} (ℓ : Nat) (U : V) (Dec : V → R → Prop) (pred : R → V) (B : V → V)
  (st : R → V → V)

noncomputable def gFibre (S u : V) : V :=
  sep (B u) fun v => ∃ d, Dec u d ∧ ∃ g, g ∈ˢ piSet (pred d) (fun j => app S j) ∧ v = st d g

/-- The graph functor on families over `U`. -/
noncomputable def gStep : V :=
  graph (fun S => graph (fun u => gFibre Dec pred B st S u) U) (famSpace ℓ U)

noncomputable def gGraph : V := lfpFamSet ℓ U (gStep ℓ U Dec pred B st)

variable {ℓ U Dec pred B st}

theorem app_gStep {S : V} (hS : S ∈ˢ famSpace ℓ U) :
    app (gStep ℓ U Dec pred B st) S = graph (fun u => gFibre Dec pred B st S u) U :=
  app_graph hS

theorem app_app_gStep {S u : V} (hS : S ∈ˢ famSpace ℓ U) (hu : u ∈ˢ U) :
    app (app (gStep ℓ U Dec pred B st) S) u = gFibre Dec pred B st S u := by
  rw [app_gStep hS, app_graph hu]

theorem mem_gFibre {S u v : V} :
    v ∈ˢ gFibre Dec pred B st S u ↔
      v ∈ˢ B u ∧ ∃ d, Dec u d ∧ ∃ g, g ∈ˢ piSet (pred d) (fun j => app S j) ∧ v = st d g :=
  mem_sep

theorem gStep_maps (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)) :
    MapsFam ℓ U (gStep ℓ U Dec pred B st) := by
  intro S hS
  rw [app_gStep hS]
  exact graph_mem_famSpace fun u hu => univ_sep_mem (hB u hu)

theorem gStep_mono (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) :
    MonoFam ℓ U (gStep ℓ U Dec pred B st) := by
  intro X Y hX hY hle u hu v hv
  rw [app_app_gStep hX hu] at hv
  rw [app_app_gStep hY hu]
  obtain ⟨hvB, d, hd, g, hg, rfl⟩ := mem_gFibre.mp hv
  refine mem_gFibre.mpr ⟨hvB, d, hd, g, ?_, rfl⟩
  obtain ⟨hsub, htot⟩ := mem_piSet.mp hg
  refine mem_piSet.mpr ⟨fun p hp => ?_, htot⟩
  obtain ⟨j, hj, y, hy, rfl⟩ := mem_sigmaPairs.mp (hsub p hp)
  exact mem_sigmaPairs.mpr ⟨j, hj, y, hle j (hpred u hu d hd j hj) y hy, rfl⟩

theorem gStep_closed (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)) :
    IsClosedFam ℓ U (gStep ℓ U Dec pred B st) (graph B U) := by
  refine ⟨graph_mem_famSpace hB, fun u hu v hv => ?_⟩
  rw [app_app_gStep (graph_mem_famSpace hB) hu] at hv
  rw [app_graph hu]
  exact (mem_gFibre.mp hv).1

theorem app_gGraph_eq (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V))
    (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) {u : V} (hu : u ∈ˢ U) :
    app (gGraph ℓ U Dec pred B st) u = gFibre Dec pred B st (gGraph ℓ U Dec pred B st) u := by
  unfold gGraph
  rw [← app_lfpFamSet_eq ⟨_, gStep_closed hB⟩ (gStep_mono hpred) (gStep_maps hB) hu,
    app_app_gStep (lfpFamSet_mem _ _ _) hu]

theorem gGraph_mem_B (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V))
    (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) {u v : V} (hu : u ∈ˢ U)
    (hv : v ∈ˢ app (gGraph ℓ U Dec pred B st) u) : v ∈ˢ B u := by
  rw [app_gGraph_eq hB hpred hu] at hv
  exact (mem_gFibre.mp hv).1

end Graph

def Single (G u : V) : Prop :=
  (∃ v, v ∈ˢ app G u) ∧ ∀ v v', v ∈ˢ app G u → v' ∈ˢ app G u → v = v'

/-! ## The kit -/

structure GraphRecKit (ℓ : Nat) (U : V) (R : Type u) where
  Dec : V → R → Prop
  pred : R → V
  B : V → V
  st : R → V → V
  hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U
  hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)
  hst : ∀ u, u ∈ˢ U → ∀ d, Dec u d → ∀ g,
    g ∈ˢ piSet (pred d) (fun j => app (gGraph ℓ U Dec pred B st) j) → st d g ∈ˢ B u
  huniq : ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
    d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v'
  ind : ∀ P : V → Prop,
    (∀ u, u ∈ˢ U → (∃ d, Dec u d ∧ ∀ j, j ∈ˢ pred d → P j) → P u) → ∀ u, u ∈ˢ U → P u

theorem huniq_of_dec {R : Type u} {U : V} {Dec : V → R → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' → d = d') :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu d d' hd hd' => Or.inl (h u hu d d' hd hd')

theorem huniq_of_prop {R : Type u} {U : V} {Dec : V → R → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → B u ∈ˢ (univ 0 : V)) :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu _ _ _ _ => Or.inr fun _ _ hv hv' =>
    (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv).trans
      (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv').symm

namespace GraphRecKit

variable {ℓ : Nat} {U : V} {R : Type u} (K : GraphRecKit ℓ U R)

noncomputable def G : V := gGraph ℓ U K.Dec K.pred K.B K.st

noncomputable def recAt (u : V) : V := recSel K.G u

theorem app_G_eq {u : V} (hu : u ∈ˢ U) :
    app K.G u = gFibre K.Dec K.pred K.B K.st K.G u :=
  app_gGraph_eq K.hB K.hpred hu

theorem graph_mem_B {u v : V} (hu : u ∈ˢ U) (hv : v ∈ˢ app K.G u) : v ∈ˢ K.B u :=
  gGraph_mem_B K.hB K.hpred hu hv

theorem exu : ∀ u, u ∈ˢ U → Single K.G u := by
  refine K.ind (fun u => Single K.G u) ?_
  intro u hu ⟨d, hd, hP⟩
  have hg : graph (fun j => recSel K.G j) (K.pred d)
      ∈ˢ piSet (K.pred d) (fun j => app K.G j) :=
    graph_mem_piSet fun j hj => recSel_mem (hP j hj).1
  constructor
  · refine ⟨K.st d (graph (fun j => recSel K.G j) (K.pred d)), ?_⟩
    rw [K.app_G_eq hu]
    exact mem_gFibre.mpr ⟨K.hst u hu d hd _ hg, d, hd, _, hg, rfl⟩
  · intro v v' hv hv'
    rw [K.app_G_eq hu] at hv hv'
    obtain ⟨hvB, d₁, hd₁, g₁, hg₁, rfl⟩ := mem_gFibre.mp hv
    obtain ⟨hvB', d₂, hd₂, g₂, hg₂, rfl⟩ := mem_gFibre.mp hv'
    rcases K.huniq u hu d d₁ hd hd₁ with rfl | hsub
    · rcases K.huniq u hu d d₂ hd hd₂ with rfl | hsub
      · congr 1
        exact eq_of_mem_piSet_app_eq hg₁ hg₂ fun j hj =>
          (hP j hj).2 _ _ (app_mem_of_mem_piSet hg₁ hj) (app_mem_of_mem_piSet hg₂ hj)
      · exact hsub _ _ hvB hvB'
    · exact hsub _ _ hvB hvB'

theorem rec_mem_G {u : V} (hu : u ∈ˢ U) : K.recAt u ∈ˢ app K.G u :=
  recSel_mem (K.exu u hu).1

theorem rec_mem_B {u : V} (hu : u ∈ˢ U) : K.recAt u ∈ˢ K.B u :=
  K.graph_mem_B hu (K.rec_mem_G hu)

theorem recGraph_mem_piSet {u : V} {d : R} (hu : u ∈ˢ U) (hd : K.Dec u d) :
    graph (fun j => K.recAt j) (K.pred d) ∈ˢ piSet (K.pred d) (fun j => app K.G j) :=
  graph_mem_piSet fun j hj => K.rec_mem_G (K.hpred u hu d hd j hj)

theorem rec_eq {u : V} {d : R} (hu : u ∈ˢ U) (hd : K.Dec u d) :
    K.recAt u = K.st d (graph (fun j => K.recAt j) (K.pred d)) := by
  have hv := K.rec_mem_G hu
  rw [K.app_G_eq hu] at hv
  obtain ⟨hvB, d₁, hd₁, g₁, hg₁, heq⟩ := mem_gFibre.mp hv
  rcases K.huniq u hu d d₁ hd hd₁ with rfl | hsub
  · rw [heq]
    congr 1
    refine eq_of_mem_piSet_app_eq hg₁ (K.recGraph_mem_piSet hu hd) fun j hj => ?_
    rw [app_graph hj]
    exact (K.exu j (K.hpred u hu d hd j hj)).2 _ _ (app_mem_of_mem_piSet hg₁ hj)
      (K.rec_mem_G (K.hpred u hu d hd j hj))
  · exact hsub _ _ hvB (K.hst u hu d hd _ (K.recGraph_mem_piSet hu hd))

end GraphRecKit

end ConLeche.SetTheory
