module

public import ConLeche.SetTheory.Derive.LfpTuple
public import ConLeche.SetModel.Iter
public import ConLeche.SetTheory.Core
public import ConLeche.SetTheory.Derive.Empty
public import ConLeche.SetTheory.Derive.Pair

@[expose] public section

/-! # (W) from ACCESSIBILITY, ordinal-free -/

namespace ConLeche.SetTheory

open ConLeche.SetTheory.Tower (natUnion mem_natUnion natUnion_mem_univ_pos)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The notion -/

/-- An occurrence `(m, i, y)` is an element of the tuple `X`. -/
def InTup (k : Nat) (Is X : Nat → V) (t : Nat × V × V) : Prop :=
  t.1 < k ∧ t.2.1 ∈ˢ Is t.1 ∧ t.2.2 ∈ˢ app (X t.1) t.2.1

def AccTuple (w kI : Nat) (IsI : Nat → V) (kO : Nat) (IsO : Nat → V)
    (Φ : (Nat → V) → Nat → V) (A : V) : Prop :=
  ∀ X, InTupleSpace w kI IsI X → ∀ m, m < kO → ∀ i, i ∈ˢ IsO m → ∀ x, x ∈ˢ app (Φ X m) i →
    ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧ (∀ a, a ∈ˢ B → InTup kI IsI X (g a)) ∧
      ∀ X', InTupleSpace w kI IsI X' → (∀ a, a ∈ˢ B → InTup kI IsI X' (g a)) →
        x ∈ˢ app (Φ X' m) i

/-! ## Paths over `A` -/

/-- Paths of length `n` over `A`: nested pairs, `pt` the empty path. -/
noncomputable def accPathsN (A : V) : Nat → V
  | 0 => unitSet
  | n + 1 => sigmaPairs A fun _ => accPathsN A n

/-- All finite paths over `A`. -/
noncomputable def accPaths (A : V) : V := natUnion (accPathsN A)

theorem pt_mem_accPaths (A : V) : (pt : V) ∈ˢ accPaths A :=
  mem_natUnion.mpr ⟨0, pt_mem_unitSet⟩

theorem kpair_mem_accPaths {A a p : V} (ha : a ∈ˢ A) (hp : p ∈ˢ accPaths A) :
    kpair a p ∈ˢ accPaths A := by
  obtain ⟨n, hn⟩ := mem_natUnion.mp hp
  exact mem_natUnion.mpr ⟨n + 1, mem_sigmaPairs.mpr ⟨a, ha, p, hn, rfl⟩⟩

theorem accPaths_mem {w : Nat} (hw : w ≠ 0) {A : V} (hA : A ∈ˢ (univ w : V)) :
    accPaths A ∈ˢ (univ w : V) := by
  have hU := univ_isTGUniverse (V := V) hw
  refine natUnion_mem_univ_pos hw fun n => ?_
  induction n with
  | zero => exact unitSet_mem_univ w
  | succ n ih => exact hU.sigmaPairs_mem hA fun _ _ => ih

/-! ## Brouwer trees and stages -/

/-- Lean-level Brouwer trees branching over `V`. -/
inductive BT (V : Type u) : Type u
  | leaf : BT V
  | node : (V → BT V) → BT V

namespace AccIter

section Iter

variable (w k : Nat) (Is : Nat → V) (Φ : (Nat → V) → Nat → V) (A : V)

/-- The empty tuple. -/
noncomputable def emptyTup : Nat → V := fun m => graph (fun _ => empty) (Is m)

/-- The fibrewise union of an `A`-indexed family of tuples. -/
noncomputable def unionTup (F : V → Nat → V) : Nat → V :=
  fun m => graph (fun i => sUnion (image (fun a => app (F a m) i) A)) (Is m)

/-- The stage at a tree: `Φ` of the union of the subtrees' stages. -/
noncomputable def stage : BT V → Nat → V
  | .leaf => emptyTup Is
  | .node f => Φ (unionTup Is A fun a => stage (f a))

/-- A tree's code: its set of `A`-paths. -/
noncomputable def code : BT V → V
  | .leaf => empty
  | .node f => binUnion unitSet (sUnion (image (fun a => image (kpair a) (code (f a))) A))

/-- The chosen tree of a code. -/
noncomputable def pick (c : V) : BT V :=
  open Classical in if h : ∃ T, code A T = c then Classical.choose h else .leaf

/-- **The limit tuple**: the union of the stages over all codes. -/
noncomputable def limTup : Nat → V :=
  fun m => graph (fun i => sUnion (image (fun c => app (stage Is Φ A (pick A c) m) i)
    (power (accPaths A)))) (Is m)

variable {w k Is Φ A}

theorem mem_code_node {f : V → BT V} {p : V} :
    p ∈ˢ code A (.node f) ↔ p = pt ∨ ∃ a, a ∈ˢ A ∧ ∃ q, q ∈ˢ code A (f a) ∧ p = kpair a q := by
  simp only [code]
  rw [mem_binUnion, mem_unitSet_iff, mem_sUnion]
  constructor
  · rintro (h | ⟨s, hs, hp⟩)
    · exact Or.inl h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact Or.inr ⟨a, ha, q, hq, rfl⟩
  · rintro (h | ⟨a, ha, q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, mem_image.mpr ⟨q, hq, rfl⟩⟩

theorem code_sub : ∀ T : BT V, code A T ⊆ˢ accPaths A
  | .leaf => by simp only [code]; exact empty_subset _
  | .node f => by
    intro p hp
    rcases mem_code_node.mp hp with rfl | ⟨a, ha, q, hq, rfl⟩
    · exact pt_mem_accPaths A
    · exact kpair_mem_accPaths ha (code_sub (f a) q hq)

theorem stage_eq_of_code : ∀ T T' : BT V, code A T = code A T' →
    stage Is Φ A T = stage Is Φ A T'
  | .leaf, .leaf, _ => rfl
  | .leaf, .node f, h => by
    exfalso
    have : (pt : V) ∈ˢ code A (.node f) := mem_code_node.mpr (Or.inl rfl)
    rw [← h] at this
    simp only [code] at this
    exact not_mem_empty _ this
  | .node f, .leaf, h => by
    exfalso
    have : (pt : V) ∈ˢ code A (.node f) := mem_code_node.mpr (Or.inl rfl)
    rw [h] at this
    simp only [code] at this
    exact not_mem_empty _ this
  | .node f, .node f', h => by
    have hsub : ∀ a, a ∈ˢ A → code A (f a) = code A (f' a) := by
      intro a ha
      apply Subset.antisymm
      · intro q hq
        have : kpair a q ∈ˢ code A (.node f') := h ▸ mem_code_node.mpr (Or.inr ⟨a, ha, q, hq, rfl⟩)
        rcases mem_code_node.mp this with h1 | ⟨a', _, q', hq', h2⟩
        · exact absurd h1.symm (pt_ne_kpair a q)
        · obtain ⟨rfl, rfl⟩ := kpair_inj h2; exact hq'
      · intro q hq
        have : kpair a q ∈ˢ code A (.node f) := h ▸ mem_code_node.mpr (Or.inr ⟨a, ha, q, hq, rfl⟩)
        rcases mem_code_node.mp this with h1 | ⟨a', _, q', hq', h2⟩
        · exact absurd h1.symm (pt_ne_kpair a q)
        · obtain ⟨rfl, rfl⟩ := kpair_inj h2; exact hq'
    simp only [stage]
    congr 1
    funext m
    unfold unionTup
    congr 1
    funext i
    congr 1
    exact image_congr fun a ha => by
      show app (stage Is Φ A (f a) m) i = app (stage Is Φ A (f' a) m) i
      rw [stage_eq_of_code (f a) (f' a) (hsub a ha)]

theorem emptyTup_mem : InTupleSpace w k Is (emptyTup Is) :=
  fun _ _ => graph_mem_famSpace fun _ _ => empty_mem_univ w

theorem stage_mem (hw : w ≠ 0) (hA : A ∈ˢ (univ w : V)) (hmaps : MapsTuple w k Is Φ) :
    ∀ T : BT V, InTupleSpace w k Is (stage Is Φ A T)
  | .leaf => emptyTup_mem
  | .node f => by
    simp only [stage]
    refine hmaps _ fun m hm => graph_mem_famSpace fun i hi => ?_
    exact (univ_isTGUniverse hw).famUnion_mem hA fun a _ =>
      famSpace_app (stage_mem hw hA hmaps (f a) m hm) hi

theorem mem_limTup {m : Nat} {i y : V} (hi : i ∈ˢ Is m) :
    y ∈ˢ app (limTup Is Φ A m) i ↔ ∃ T : BT V, y ∈ˢ app (stage Is Φ A T m) i := by
  unfold limTup
  rw [app_graph hi, mem_sUnion]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨c, -, rfl⟩ := mem_image.mp hs
    exact ⟨_, hy⟩
  · rintro ⟨T, hT⟩
    refine ⟨_, mem_image.mpr ⟨code A T, mem_power.mpr (code_sub T), rfl⟩, ?_⟩
    have hex : ∃ T', code A T' = code A T := ⟨T, rfl⟩
    have : pick A (code A T) = Classical.choose hex := by unfold pick; exact dite_eq_left hex
    rw [this, stage_eq_of_code _ _ (Classical.choose_spec hex)]
    exact hT

theorem limTup_mem (hw : w ≠ 0) (hA : A ∈ˢ (univ w : V)) (hmaps : MapsTuple w k Is Φ) :
    InTupleSpace w k Is (limTup Is Φ A) := by
  intro m hm
  refine graph_mem_famSpace fun i hi => ?_
  have hU := univ_isTGUniverse (V := V) hw
  exact hU.famUnion_mem (hU.power_mem (accPaths_mem hw hA)) fun c _ =>
    famSpace_app (stage_mem hw hA hmaps _ m hm) hi

theorem mem_unionTup {F : V → Nat → V} {m : Nat} {i y : V} (hi : i ∈ˢ Is m) :
    y ∈ˢ app (unionTup Is A F m) i ↔ ∃ a, a ∈ˢ A ∧ y ∈ˢ app (F a m) i := by
  unfold unionTup
  rw [app_graph hi, mem_sUnion]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    exact ⟨a, ha, hy⟩
  · rintro ⟨a, ha, hy⟩
    exact ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, hy⟩

theorem closed_of_acc (hw : w ≠ 0) (hA : A ∈ˢ (univ w : V)) (hmaps : MapsTuple w k Is Φ)
    (hacc : AccTuple w k Is k Is Φ A) : ∃ L, IsClosedTuple w k Is Φ L := by
  refine ⟨limTup Is Φ A, limTup_mem hw hA hmaps, ?_⟩
  intro m hm i hi x hx
  obtain ⟨B, g, hBA, hgL, hsupp⟩ := hacc _ (limTup_mem hw hA hmaps) m hm i hi x hx
  have hT : ∀ a, a ∈ˢ B → ∃ T : BT V, (g a).2.2 ∈ˢ app (stage Is Φ A T (g a).1) (g a).2.1 :=
    fun a ha => (mem_limTup (hgL a ha).2.1).mp (hgL a ha).2.2
  classical
  let f : V → BT V := fun a => if h : a ∈ˢ B then Classical.choose (hT a h) else .leaf
  have hstage : x ∈ˢ app (stage Is Φ A (.node f) m) i := by
    simp only [stage]
    refine hsupp _ (stage_mem hw hA hmaps (.node f) |> fun _ => ?_) ?_
    · intro m' hm'
      refine graph_mem_famSpace fun i' hi' => ?_
      exact (univ_isTGUniverse hw).famUnion_mem hA fun a _ =>
        famSpace_app (stage_mem hw hA hmaps (f a) m' hm') hi'
    · intro a ha
      refine ⟨(hgL a ha).1, (hgL a ha).2.1, (mem_unionTup (hgL a ha).2.1).mpr ⟨a, hBA a ha, ?_⟩⟩
      have : f a = Classical.choose (hT a ha) := dite_eq_left ha
      rw [this]
      exact Classical.choose_spec (hT a ha)
  exact (mem_limTup hi).mpr ⟨_, hstage⟩

end Iter

end AccIter

export AccIter (closed_of_acc)

theorem closedTuple_zero {k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V}
    (hmaps : MapsTuple 0 k Is Φ) : ∃ L, IsClosedTuple 0 k Is Φ L := by
  have htop : InTupleSpace 0 k Is (fun m => graph (fun _ => unitSet) (Is m)) := fun m _ =>
    graph_mem_famSpace fun _ _ => unitSet_mem_univ 0
  refine ⟨_, htop, fun m hm i hi x hx => ?_⟩
  show x ∈ˢ app (graph (fun _ => unitSet) (Is m)) i
  rw [app_graph hi]
  have := famSpace_app (hmaps _ htop m hm) hi
  rw [univ_zero] at this
  exact mem_univZero.mp this x hx

def AccW (w k : Nat) (Is : Nat → V) (Φ : (Nat → V) → Nat → V) : Prop :=
  ∃ A, (w ≠ 0 → A ∈ˢ (univ w : V)) ∧ AccTuple w k Is k Is Φ A

theorem AccW.closed {w k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V}
    (h : AccW w k Is Φ) (hmaps : MapsTuple w k Is Φ) : ∃ L, IsClosedTuple w k Is Φ L := by
  by_cases hw : w = 0
  · subst hw; exact closedTuple_zero hmaps
  · obtain ⟨A, hA, hacc⟩ := h
    exact closed_of_acc hw (hA hw) hmaps hacc

/-! ## Accessibility implies monotonicity -/

theorem AccTuple.monoTuple {w k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V} {A : V}
    (h : AccTuple w k Is k Is Φ A) : MonoTuple w k Is Φ := by
  intro X Y hX hY hXY m hm i hi x hx
  obtain ⟨B, g, -, hg, hs⟩ := h X hX m hm i hi x hx
  exact hs Y hY fun a ha => ⟨(hg a ha).1, (hg a ha).2.1, hXY _ (hg a ha).1 _ (hg a ha).2.1 _ (hg a ha).2.2⟩

theorem AccW.mono {w k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V} (h : AccW w k Is Φ) :
    MonoTuple w k Is Φ :=
  h.elim fun _ h => h.2.monoTuple

/-! ## Readings: accessibility of one fibre -/

/-- A READING `F` (a set depending on the tuple) is `A`-accessible. -/
def AccRead (w kI : Nat) (IsI : Nat → V) (F : (Nat → V) → V) (A : V) : Prop :=
  ∀ X, InTupleSpace w kI IsI X → ∀ x, x ∈ˢ F X →
    ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧ (∀ a, a ∈ˢ B → InTup kI IsI X (g a)) ∧
      ∀ X', InTupleSpace w kI IsI X' → (∀ a, a ∈ˢ B → InTup kI IsI X' (g a)) → x ∈ˢ F X'

section Readings

variable {w kI : Nat} {IsI : Nat → V}

theorem skolem_supp {S : V} {Q : V → V → (V → Nat × V × V) → Prop}
    (h : ∀ a, a ∈ˢ S → ∃ B g, Q a B g) :
    ∃ (Bf : V → V) (gf : V → V → Nat × V × V), ∀ a, a ∈ˢ S → Q a (Bf a) (gf a) := by
  classical
  refine ⟨fun a => if h' : a ∈ˢ S then Classical.choose (h a h') else empty,
    fun a => if h' : a ∈ˢ S then Classical.choose (Classical.choose_spec (h a h'))
      else fun _ => (0, empty, empty), fun a ha => ?_⟩
  simp only [dite_eq_left ha]
  exact Classical.choose_spec (Classical.choose_spec (h a ha))

theorem mem_glue {B0 : V} {Bf : V → V} {p : V} :
    p ∈ˢ sigmaPairs B0 Bf ↔ ∃ a, a ∈ˢ B0 ∧ ∃ q, q ∈ˢ Bf a ∧ p = kpair a q :=
  mem_sigmaPairs

theorem accRead_const (C A : V) : AccRead w kI IsI (fun _ => C) A := fun _ _ _ hx =>
  ⟨empty, fun _ => (0, empty, empty), empty_subset _, fun _ ha => absurd ha (not_mem_empty _),
    fun _ _ _ => hx⟩

theorem accRead_hole {m : Nat} (hm : m < kI) {e A : V} (he : e ∈ˢ IsI m) (hA : (pt : V) ∈ˢ A) :
    AccRead w kI IsI (fun X => app (X m) e) A := fun _ _ x hx =>
  ⟨unitSet, fun _ => (m, e, x), fun _ ha => (mem_unitSet_iff.mp ha) ▸ hA,
    fun _ _ => ⟨hm, he, hx⟩, fun _ _ h => (h pt pt_mem_unitSet).2.2⟩

theorem accRead_binUnion {A : V} {G H : (Nat → V) → V} (hG : AccRead w kI IsI G A) (hH : AccRead w kI IsI H A) :
    AccRead w kI IsI (fun X => binUnion (G X) (H X)) A := by
  intro X hX x hx
  rcases mem_binUnion.mp hx with h | h
  · obtain ⟨B, g, hB, hg, hs⟩ := hG X hX x h
    exact ⟨B, g, hB, hg, fun X' hX' h' => mem_binUnion.mpr (Or.inl (hs X' hX' h'))⟩
  · obtain ⟨B, g, hB, hg, hs⟩ := hH X hX x h
    exact ⟨B, g, hB, hg, fun X' hX' h' => mem_binUnion.mpr (Or.inr (hs X' hX' h'))⟩

theorem accRead_image {A : V} {G : (Nat → V) → V} (h : V → V) (hG : AccRead w kI IsI G A) :
    AccRead w kI IsI (fun X => image h (G X)) A := by
  intro X hX x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨B, g, hB, hg, hs⟩ := hG X hX y hy
  exact ⟨B, g, hB, hg, fun X' hX' h' => mem_image.mpr ⟨y, hs X' hX' h', rfl⟩⟩

theorem accRead_sigma {C A : V} {G : V → (Nat → V) → V} (hG : ∀ c, c ∈ˢ C → AccRead w kI IsI (G c) A) :
    AccRead w kI IsI (fun X => sigmaPairs C fun c => G c X) A := by
  intro X hX x hx
  obtain ⟨c, hc, y, hy, rfl⟩ := mem_sigmaPairs.mp hx
  obtain ⟨B, g, hB, hg, hs⟩ := hG c hc X hX y hy
  exact ⟨B, g, hB, hg, fun X' hX' h' => mem_sigmaPairs.mpr ⟨c, hc, y, hs X' hX' h', rfl⟩⟩

theorem accRead_pi {D A : V} {G : V → (Nat → V) → V} (hG : ∀ d, d ∈ˢ D → AccRead w kI IsI (G d) A) :
    AccRead w kI IsI (fun X => piSet D fun d => G d X) (sigmaPairs D fun _ => A) := by
  intro X hX f hf
  obtain ⟨Bf, gf, hsk⟩ := skolem_supp (S := D)
    (Q := fun d B g => B ⊆ˢ A ∧ (∀ a, a ∈ˢ B → InTup kI IsI X (g a)) ∧
      ∀ X', InTupleSpace w kI IsI X' → (∀ a, a ∈ˢ B → InTup kI IsI X' (g a)) → app f d ∈ˢ G d X')
    fun d hd => hG d hd X hX _ (app_mem_of_mem_piSet hf hd)
  refine ⟨sigmaPairs D Bf, fun p => gf (sfst p) (ssnd p), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨d, hd, q, hq, rfl⟩ := mem_glue.mp hp
    exact mem_sigmaPairs.mpr ⟨d, hd, q, (hsk d hd).1 q hq, rfl⟩
  · intro p hp
    obtain ⟨d, hd, q, hq, rfl⟩ := mem_glue.mp hp
    simp only [sfst_kpair, ssnd_kpair]
    exact (hsk d hd).2.1 q hq
  · intro X' hX' h'
    rw [← eq_graph_app_of_mem_piSet hf]
    refine graph_mem_piSet fun d hd => (hsk d hd).2.2 X' hX' fun q hq => ?_
    have := h' (kpair d q) (mem_sigmaPairs.mpr ⟨d, hd, q, hq, rfl⟩)
    simpa only [sfst_kpair, ssnd_kpair] using this

open Classical in
theorem accRead_prod {A1 A2 : V} {G H : (Nat → V) → V} (hG : AccRead w kI IsI G A1) (hH : AccRead w kI IsI H A2) :
    AccRead w kI IsI (fun X => sigmaPairs (G X) fun _ => H X)
      (sigmaPairs (upair empty pt) fun t => if t = empty then A1 else A2) := by
  classical
  intro X hX x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sigmaPairs.mp hx
  obtain ⟨B1, g1, hB1, hg1, hs1⟩ := hG X hX y hy
  obtain ⟨B2, g2, hB2, hg2, hs2⟩ := hH X hX z hz
  have hne : (pt : V) ≠ empty := pt_ne_empty
  refine ⟨sigmaPairs (upair empty pt) (fun t => if t = empty then B1 else B2),
    fun p => if sfst p = empty then g1 (ssnd p) else g2 (ssnd p), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, ht, q, hq, rfl⟩ := mem_sigmaPairs.mp hp
    refine mem_sigmaPairs.mpr ⟨t, ht, q, ?_, rfl⟩
    by_cases h : t = empty
    · simp only [h, ite_true] at hq ⊢; exact hB1 q hq
    · simp only [h, ite_false] at hq ⊢; exact hB2 q hq
  · intro p hp
    obtain ⟨t, ht, q, hq, rfl⟩ := mem_sigmaPairs.mp hp
    simp only [sfst_kpair, ssnd_kpair]
    by_cases h : t = empty
    · simp only [h, ite_true] at hq ⊢; exact hg1 q hq
    · simp only [h, ite_false] at hq ⊢; exact hg2 q hq
  · intro X' hX' h'
    refine mem_sigmaPairs.mpr ⟨y, hs1 X' hX' fun q hq => ?_, z, hs2 X' hX' fun q hq => ?_, rfl⟩
    · have := h' (kpair empty q) (mem_sigmaPairs.mpr ⟨empty, mem_upair_left _ _, q, by simpa using hq, rfl⟩)
      simpa only [sfst_kpair, ssnd_kpair, ite_true] using this
    · have := h' (kpair pt q) (mem_sigmaPairs.mpr ⟨pt, mem_upair.mpr (Or.inr rfl), q, by simpa [hne] using hq, rfl⟩)
      simpa only [sfst_kpair, ssnd_kpair, hne, ite_false] using this

theorem accRead_comp {kY : Nat} {IsY : Nat → V} {Ψ : (Nat → V) → Nat → V} {A1 A2 : V}
    {G : (Nat → V) → V}
    (hΨ : AccTuple w kI IsI kY IsY Ψ A1) (hmaps : ∀ X, InTupleSpace w kI IsI X → InTupleSpace w kY IsY (Ψ X))
    (hG : AccRead w kY IsY G A2) :
    AccRead w kI IsI (fun X => G (Ψ X)) (sigmaPairs A2 fun _ => A1) := by
  intro X hX x hx
  obtain ⟨B2, g2, hB2, hg2, hs2⟩ := hG (Ψ X) (hmaps X hX) x hx
  obtain ⟨Bf, gf, hsk⟩ := skolem_supp (S := B2)
    (Q := fun b B g => B ⊆ˢ A1 ∧ (∀ a, a ∈ˢ B → InTup kI IsI X (g a)) ∧
      ∀ X', InTupleSpace w kI IsI X' → (∀ a, a ∈ˢ B → InTup kI IsI X' (g a)) →
        (g2 b).2.2 ∈ˢ app (Ψ X' (g2 b).1) (g2 b).2.1)
    fun b hb => hΨ X hX _ (hg2 b hb).1 _ (hg2 b hb).2.1 _ (hg2 b hb).2.2
  refine ⟨sigmaPairs B2 Bf, fun p => gf (sfst p) (ssnd p), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨b, hb, q, hq, rfl⟩ := mem_glue.mp hp
    exact mem_sigmaPairs.mpr ⟨b, hB2 b hb, q, (hsk b hb).1 q hq, rfl⟩
  · intro p hp
    obtain ⟨b, hb, q, hq, rfl⟩ := mem_glue.mp hp
    simp only [sfst_kpair, ssnd_kpair]
    exact (hsk b hb).2.1 q hq
  · intro X' hX' h'
    refine hs2 (Ψ X') (hmaps X' hX') fun b hb => ⟨(hg2 b hb).1, (hg2 b hb).2.1, ?_⟩
    refine (hsk b hb).2.2 X' hX' fun q hq => ?_
    have := h' (kpair b q) (mem_sigmaPairs.mpr ⟨b, hb, q, hq, rfl⟩)
    simpa only [sfst_kpair, ssnd_kpair] using this

end Readings


/-! ## The least tuple in a parameter (the nested case) -/

/-- Concatenation of a `kX`-tuple and a tuple. -/
def catT (kX : Nat) (X Y : Nat → V) : Nat → V := fun i => if i < kX then X i else Y (i - kX)

section Param

variable {w kX kY : Nat} {IsX IsY : Nat → V}

theorem catT_mem {X Y : Nat → V} (hX : InTupleSpace w kX IsX X) (hY : InTupleSpace w kY IsY Y) :
    InTupleSpace w (kX + kY) (catT kX IsX IsY) (catT kX X Y) := by
  intro m hm
  unfold catT
  by_cases h : m < kX
  · simp only [h, ite_true]; exact hX m h
  · simp only [h, ite_false]; exact hY (m - kX) (by omega)

theorem inTup_catT {X Y : Nat → V} {t : Nat × V × V} :
    InTup (kX + kY) (catT kX IsX IsY) (catT kX X Y) t ↔
      (t.1 < kX ∧ InTup kX IsX X t) ∨ (kX ≤ t.1 ∧ InTup kY IsY Y (t.1 - kX, t.2.1, t.2.2)) := by
  obtain ⟨c, i, y⟩ := t
  unfold InTup catT
  by_cases h : c < kX
  · rw [ite_eq_left h, ite_eq_left h]
    constructor
    · rintro ⟨-, h2, h3⟩; exact Or.inl ⟨h, h, h2, h3⟩
    · rintro (⟨-, -, h2, h3⟩ | ⟨h1, -⟩)
      · exact ⟨by omega, h2, h3⟩
      · omega
  · rw [ite_eq_right h, ite_eq_right h]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact Or.inr ⟨by omega, by omega, h2, h3⟩
    · rintro (⟨h1, -⟩ | ⟨-, h1, h2, h3⟩)
      · omega
      · exact ⟨by omega, h2, h3⟩

variable (w kX kY IsX IsY) in
noncomputable def lfpP (Θ : (Nat → V) → Nat → V) (X : Nat → V) : Nat → V :=
  lfpTuple w kY IsY (fun Y => Θ (catT kX X Y))

theorem AccTuple.section {kO : Nat} {IsO : Nat → V} {Θ : (Nat → V) → Nat → V} {A : V}
    (h : AccTuple w (kX + kY) (catT kX IsX IsY) kO IsO Θ A) {X : Nat → V} (hX : InTupleSpace w kX IsX X) :
    AccTuple w kY IsY kO IsO (fun Y => Θ (catT kX X Y)) A := by
  intro Y hY m hm i hi x hx
  obtain ⟨B, g, hB, hg, hs⟩ := h _ (catT_mem hX hY) m hm i hi x hx
  refine ⟨sep B fun a => kX ≤ (g a).1, fun a => ((g a).1 - kX, (g a).2.1, (g a).2.2),
    Subset.trans sep_subset hB, ?_, ?_⟩
  · intro a ha
    obtain ⟨haB, hle⟩ := mem_sep.mp ha
    rcases inTup_catT.mp (hg a haB) with ⟨h1, -⟩ | ⟨-, h2⟩
    · omega
    · exact h2
  · intro Y' hY' h'
    refine hs _ (catT_mem hX hY') fun a ha => ?_
    rcases inTup_catT.mp (hg a ha) with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact inTup_catT.mpr (Or.inl ⟨h1, h2⟩)
    · exact inTup_catT.mpr (Or.inr ⟨h1, h' a (mem_sep.mpr ⟨ha, h1⟩)⟩)

theorem lfpP_acc {Θ : (Nat → V) → Nat → V} {A : V} (hA : w ≠ 0 → A ∈ˢ (univ w : V))
    (hmaps : ∀ X Y, InTupleSpace w kX IsX X → InTupleSpace w kY IsY Y →
      InTupleSpace w kY IsY (Θ (catT kX X Y)))
    (hacc : AccTuple w (kX + kY) (catT kX IsX IsY) kY IsY Θ A) :
    AccTuple w kX IsX kY IsY (lfpP w kX kY IsY Θ) (accPaths A) := by
  have hcl : ∀ X, InTupleSpace w kX IsX X → ∃ L, IsClosedTuple w kY IsY (fun Y => Θ (catT kX X Y)) L :=
    fun X hX => AccW.closed ⟨A, hA, hacc.section hX⟩ fun Y hY => hmaps X Y hX hY
  have hmono : ∀ X, InTupleSpace w kX IsX X → MonoTuple w kY IsY (fun Y => Θ (catT kX X Y)) :=
    fun X hX => (hacc.section hX).monoTuple
  intro X hX
  let P : Nat → V → V → Prop := fun m i y =>
    ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ accPaths A ∧ (∀ a, a ∈ˢ B → InTup kX IsX X (g a)) ∧
      ∀ X', InTupleSpace w kX IsX X' → (∀ a, a ∈ˢ B → InTup kX IsX X' (g a)) →
        y ∈ˢ app (lfpP w kX kY IsY Θ X' m) i
  have hind := lfpTuple_induction (hcl X hX) (hmono X hX) P ?_
  · intro m hm i hi y hy
    exact hind m hm i hi y hy
  intro m hm i hi y hy
  have hS := sepTuple_mem w kY IsY (fun Y => Θ (catT kX X Y)) P
  obtain ⟨B0, g0, hB0, hg0, hs0⟩ := hacc _ (catT_mem hX hS) m hm i hi y hy
  obtain ⟨Bf, gf, hsk⟩ := skolem_supp (S := B0)
    (Q := fun a B g => B ⊆ˢ accPaths A ∧ (∀ q, q ∈ˢ B → InTup kX IsX X (g q)) ∧
      ∀ X', InTupleSpace w kX IsX X' → (∀ q, q ∈ˢ B → InTup kX IsX X' (g q)) →
        InTup (kX + kY) (catT kX IsX IsY) (catT kX X' (lfpP w kX kY IsY Θ X')) (g0 a))
    (by
      intro a ha
      rcases inTup_catT.mp (hg0 a ha) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨unitSet, fun _ => g0 a, fun q hq => ?_, fun _ _ => h2, fun X' _ h' => ?_⟩
        · rw [mem_unitSet_iff.mp hq]; exact pt_mem_accPaths A
        · exact inTup_catT.mpr (Or.inl ⟨h1, h' pt pt_mem_unitSet⟩)
      · obtain ⟨h2a, h2b, h2c⟩ := h2
        have hmem := h2c
        simp only [sepTuple] at hmem
        rw [app_graph h2b, mem_sep] at hmem
        obtain ⟨B, g, hB, hg, hs⟩ := hmem.2
        exact ⟨B, g, hB, hg, fun X' hX' h' =>
          inTup_catT.mpr (Or.inr ⟨h1, h2a, h2b, hs X' hX' h'⟩)⟩)
  refine ⟨sigmaPairs B0 Bf, fun p => gf (sfst p) (ssnd p), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_glue.mp hp
    exact kpair_mem_accPaths (hB0 a ha) ((hsk a ha).1 q hq)
  · intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_glue.mp hp
    simp only [sfst_kpair, ssnd_kpair]
    exact (hsk a ha).2.1 q hq
  · intro X' hX' h'
    have hL' := lfpTuple_mem w kY IsY (fun Y => Θ (catT kX X' Y))
    refine lfpTuple_closed (hcl X' hX') (hmono X' hX') m hm i hi y ?_
    refine hs0 _ (catT_mem hX' hL') fun a ha => (hsk a ha).2.2 X' hX' fun q hq => ?_
    have := h' (kpair a q) (mem_sigmaPairs.mpr ⟨a, ha, q, hq, rfl⟩)
    simpa only [sfst_kpair, ssnd_kpair] using this

end Param

/-! ## The least tuple in an abstract parameter, on a group -/

section ParamGroup

def ItemIn {P O : Type _} (kY : Nat) (G : Nat → Prop) (HasP : P → O → Prop) (IsY : Nat → V)
    (p : P) (Y : Nat → V) : O ⊕ (Nat × V × V) → Prop
  | .inl o => HasP p o
  | .inr t => G t.1 ∧ InTup kY IsY Y t

def AccJointG {P O : Type _} (w kY : Nat) (IsY : P → Nat → V) (Sp : P → Prop)
    (Rp : P → P → Prop) (HasP : P → O → Prop) (G : Nat → Prop)
    (Θ : P → (Nat → V) → Nat → V) (A : P → V) : Prop :=
  ∀ p Y, Sp p → InTupleSpace w kY (IsY p) Y → ∀ m, m < kY → G m → ∀ i, i ∈ˢ IsY p m →
    ∀ x, x ∈ˢ app (Θ p Y m) i →
      ∃ (B : V) (g : V → O ⊕ (Nat × V × V)), B ⊆ˢ A p ∧
        (∀ b, b ∈ˢ B → ItemIn kY G HasP (IsY p) p Y (g b)) ∧
        ∀ p' Y', Rp p p' → Sp p' → InTupleSpace w kY (IsY p') Y' →
          (∀ b, b ∈ˢ B → ItemIn kY G HasP (IsY p') p' Y' (g b)) → x ∈ˢ app (Θ p' Y' m) i

theorem skolem_suppG {β : Type _} [Nonempty β] {S : V} {Q : V → V → (V → β) → Prop}
    (h : ∀ a, a ∈ˢ S → ∃ B g, Q a B g) :
    ∃ (Bf : V → V) (gf : V → V → β), ∀ a, a ∈ˢ S → Q a (Bf a) (gf a) := by
  classical
  refine ⟨fun a => if h' : a ∈ˢ S then Classical.choose (h a h') else empty,
    fun a => if h' : a ∈ˢ S then Classical.choose (Classical.choose_spec (h a h'))
      else fun _ => Classical.ofNonempty, fun a ha => ?_⟩
  simp only [dite_eq_left ha]
  exact Classical.choose_spec (Classical.choose_spec (h a ha))

theorem lfpP_acc_group {P O : Type _} [Nonempty O] {w kY : Nat} {IsY : P → Nat → V}
    {Sp : P → Prop} {Rp : P → P → Prop} {HasP : P → O → Prop} {G : Nat → Prop}
    {Θ : P → (Nat → V) → Nat → V} {A : P → V}
    (hIs : ∀ p p', Rp p p' → ∀ m, G m → IsY p m = IsY p' m)
    (hcl : ∀ p, Sp p → ∃ L, IsClosedTuple w kY (IsY p) (Θ p) L)
    (hsacc : ∀ p, Sp p → ∃ A', AccTuple w kY (IsY p) kY (IsY p) (Θ p) A')
    (hacc : AccJointG w kY IsY Sp Rp HasP G Θ A) :
    ∀ p, Sp p → ∀ m, m < kY → G m → ∀ i, i ∈ˢ IsY p m →
      ∀ x, x ∈ˢ app (lfpTuple w kY (IsY p) (Θ p) m) i →
        ∃ (B : V) (g : V → O), B ⊆ˢ accPaths (A p) ∧ (∀ b, b ∈ˢ B → HasP p (g b)) ∧
          ∀ p', Rp p p' → Sp p' → (∀ b, b ∈ˢ B → HasP p' (g b)) →
            x ∈ˢ app (lfpTuple w kY (IsY p') (Θ p') m) i := by
  have hmono : ∀ p, Sp p → MonoTuple w kY (IsY p) (Θ p) := fun p hp =>
    (hsacc p hp).elim fun _ h => h.monoTuple
  intro p hp
  let Q : Nat → V → V → Prop := fun m i y => G m →
    ∃ (B : V) (g : V → O), B ⊆ˢ accPaths (A p) ∧ (∀ b, b ∈ˢ B → HasP p (g b)) ∧
      ∀ p', Rp p p' → Sp p' → (∀ b, b ∈ˢ B → HasP p' (g b)) →
        y ∈ˢ app (lfpTuple w kY (IsY p') (Θ p') m) i
  have hind := lfpTuple_induction (hcl p hp) (hmono p hp) Q ?_
  · intro m hm hG i hi y hy
    exact hind m hm i hi y hy hG
  intro m hm i hi y hy hG
  have hS := sepTuple_mem w kY (IsY p) (Θ p) Q
  obtain ⟨B0, g0, hB0, hg0, hs0⟩ := hacc p _ hp hS m hm hG i hi y hy
  obtain ⟨Bf, gf, hsk⟩ := skolem_suppG (β := O) (S := B0)
    (Q := fun a B g => B ⊆ˢ accPaths (A p) ∧ (∀ q, q ∈ˢ B → HasP p (g q)) ∧
      ∀ p', Rp p p' → Sp p' → (∀ q, q ∈ˢ B → HasP p' (g q)) →
        ItemIn kY G HasP (IsY p') p' (lfpTuple w kY (IsY p') (Θ p')) (g0 a))
    (by
      intro a ha
      have h0 := hg0 a ha
      revert h0
      cases g0 a with
      | inl o =>
        intro h0
        refine ⟨unitSet, fun _ => o, fun q hq => ?_, fun _ _ => h0, fun p' _ _ h' => ?_⟩
        · rw [mem_unitSet_iff.mp hq]; exact pt_mem_accPaths (A p)
        · exact h' pt pt_mem_unitSet
      | inr t =>
        rintro ⟨hGt, h1, h2, h3⟩
        have hmem := h3
        simp only [sepTuple] at hmem
        rw [app_graph h2, mem_sep] at hmem
        obtain ⟨B, g, hB, hg, hs⟩ := hmem.2 hGt
        exact ⟨B, g, hB, hg, fun p' hR hp' h' =>
          ⟨hGt, h1, hIs p p' hR t.1 hGt ▸ h2, hs p' hR hp' h'⟩⟩)
  refine ⟨sigmaPairs B0 Bf, fun q => gf (sfst q) (ssnd q), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_glue.mp hr
    exact kpair_mem_accPaths (hB0 a ha) ((hsk a ha).1 q hq)
  · intro r hr
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_glue.mp hr
    simp only [sfst_kpair, ssnd_kpair]
    exact (hsk a ha).2.1 q hq
  · intro p' hR hp' h'
    have hL' := lfpTuple_mem w kY (IsY p') (Θ p')
    have hi' : i ∈ˢ IsY p' m := hIs p p' hR m hG ▸ hi
    refine lfpTuple_closed (hcl p' hp') (hmono p' hp') m hm i hi' y ?_
    refine hs0 p' _ hR hp' hL' fun a ha => (hsk a ha).2.2 p' hR hp' fun q hq => ?_
    have := h' (kpair a q) (mem_sigmaPairs.mpr ⟨a, ha, q, hq, rfl⟩)
    simpa only [sfst_kpair, ssnd_kpair] using this

end ParamGroup

/-! ## The group's section of a least tuple (Bekić at a group) -/

section MixGroup

open Classical in
noncomputable def mixT (G : Nat → Prop) (C Y : Nat → V) : Nat → V :=
  fun c => if G c then Y c else C c

variable {w k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V} {G : Nat → Prop}

omit [SetTheory V] in
theorem mixT_self (C : Nat → V) : mixT G C C = C := by
  funext c; unfold mixT; split <;> rfl

theorem mixT_mem {C Y : Nat → V} (hC : InTupleSpace w k Is C) (hY : InTupleSpace w k Is Y) :
    InTupleSpace w k Is (mixT G C Y) := by
  intro m hm; unfold mixT; split
  · exact hY m hm
  · exact hC m hm

theorem mixT_le {C Y Y' : Nat → V} (h : TupleLe k Is Y Y') :
    TupleLe k Is (mixT G C Y) (mixT G C Y') := by
  intro m hm; unfold mixT; split
  · exact h m hm
  · exact FamLe.refl _ _

theorem mixT_monoTuple (hmono : MonoTuple w k Is Φ) {C : Nat → V}
    (hC : InTupleSpace w k Is C) : MonoTuple w k Is (fun Y => Φ (mixT G C Y)) :=
  fun _ _ hX hY hXY => hmono _ _ (mixT_mem hC hX) (mixT_mem hC hY) (mixT_le hXY)

theorem accTuple_mixT {A : V} (h : AccTuple w k Is k Is Φ A) {C : Nat → V}
    (hC : InTupleSpace w k Is C) : AccTuple w k Is k Is (fun Y => Φ (mixT G C Y)) A := by
  classical
  intro Y hY m hm i hi x hx
  obtain ⟨B, g, hB, hg, hs⟩ := h _ (mixT_mem hC hY) m hm i hi x hx
  refine ⟨sep B fun a => G (g a).1, g, Subset.trans sep_subset hB, fun a ha => ?_,
    fun Y' hY' h' => hs _ (mixT_mem hC hY') fun a ha => ?_⟩
  · obtain ⟨haB, hG⟩ := mem_sep.mp ha
    have := hg a haB
    unfold InTup mixT at this
    rw [ite_eq_left hG] at this
    exact this
  · have hga := hg a ha
    unfold InTup mixT at hga ⊢
    by_cases hG : G (g a).1
    · rw [ite_eq_left hG]
      have := h' a (mem_sep.mpr ⟨ha, hG⟩)
      exact this
    · rw [ite_eq_right hG] at hga ⊢
      exact hga

theorem mixT_isClosed (h : ∃ L, IsClosedTuple w k Is Φ L) (hmono : MonoTuple w k Is Φ) :
    IsClosedTuple w k Is (fun Y => Φ (mixT G (lfpTuple w k Is Φ) Y)) (lfpTuple w k Is Φ) := by
  refine ⟨lfpTuple_mem w k Is Φ, ?_⟩
  show TupleLe k Is (Φ (mixT G (lfpTuple w k Is Φ) (lfpTuple w k Is Φ))) _
  rw [mixT_self]
  exact lfpTuple_closed h hmono

theorem lfpTuple_mixT (h : ∃ L, IsClosedTuple w k Is Φ L) (hmono : MonoTuple w k Is Φ) :
    ∀ m, m < k → G m →
      lfpTuple w k Is (fun Y => Φ (mixT G (lfpTuple w k Is Φ) Y)) m = lfpTuple w k Is Φ m := by
  intro m hm hG
  have hCmem : InTupleSpace w k Is (lfpTuple w k Is Φ) := lfpTuple_mem w k Is Φ
  have hcl := mixT_isClosed (G := G) h hmono
  have hmonoΘ := mixT_monoTuple (G := G) hmono hCmem
  have hLcl := lfpTuple_closed ⟨_, hcl⟩ hmonoΘ
  have hLC := lfpTuple_le hcl
  have hLmem := lfpTuple_mem w k Is (fun Y => Φ (mixT G (lfpTuple w k Is Φ) Y))
  have hCcl := lfpTuple_closed h hmono
  generalize lfpTuple w k Is (fun Y => Φ (mixT G (lfpTuple w k Is Φ) Y)) = L at hLcl hLC hLmem ⊢
  generalize hCe : lfpTuple w k Is Φ = C at hCmem hLcl hLC hCcl ⊢
  have hmix : IsClosedTuple w k Is Φ (mixT G C L) := by
    refine ⟨mixT_mem hCmem hLmem, fun c hc => ?_⟩
    by_cases hGc : G c
    · have e : mixT G C L c = L c := by unfold mixT; rw [ite_eq_left hGc]
      rw [e]; exact hLcl c hc
    · have e : mixT G C L c = C c := by unfold mixT; rw [ite_eq_right hGc]
      rw [e]
      have hle : TupleLe k Is (mixT G C L) C := by
        intro c' hc'; unfold mixT; split
        · exact hLC c' hc'
        · exact FamLe.refl _ _
      exact (hmono _ _ (mixT_mem hCmem hLmem) hCmem hle c hc).trans (hCcl c hc)
  have hCL : TupleLe k Is C (mixT G C L) := by
    have := lfpTuple_le hmix
    rw [hCe] at this
    exact this
  have e : mixT G C L m = L m := by unfold mixT; rw [ite_eq_left hG]
  refine famSpace_ext (hLmem m hm) (hCmem m hm) fun i hi => Subset.antisymm (hLC m hm i hi) ?_
  have := hCL m hm i hi
  rw [e] at this
  exact this

end MixGroup


end ConLeche.SetTheory

