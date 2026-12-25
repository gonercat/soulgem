module

public import Soulgem.Checker.Blocks.InGroup

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {B : Blocks Φ} {ps : List Name} {ls : List RawLevel} {r r' : Nat → Nat}

theorem RRole.Plain.fixed {ρ : RRole} (h : ρ.Plain) : ρ.Fixed := by cases ρ <;> first | trivial | exact h.elim

def DForm.Clean (Φ : Table) (D : Set Name) : Cxt → DForm → Prop
  | _, .const => True
  | Δ, .pi A φ => Δ.Has Φ D A ∧ Δ.Only RRole.Fixed A ∧ φ.Clean Φ D (Δ ++ [(A, .plain)])
  | Δ, .recur _ is => ∀ i ∈ is, Δ.Has Φ D i ∧ Δ.Only RRole.Fixed i

theorem DForm.Holds.clean {F opens} : ∀ {ψ : DForm} {e : Nat} {Δ : Cxt} {t : Tree}, ψ.Holds Φ D B ps ls F opens e Δ t → ψ.Clean Φ D Δ
  | .const, _, _, _, _ => trivial
  | .pi A φ, _, _, _, ⟨b, h1, h2, h3⟩ => ⟨⟨fun i hi => h1.has.reads i (.inl hi), (Set.union_empty_iff.mp h1.has.atoms).1,
      fun c hc => h1.has.consts (.inl hc)⟩, fun i hi => have ⟨ρ, a, b⟩ := h2 i hi; ⟨ρ, a, b.fixed⟩, h3.clean⟩
  | .recur k is, _, _, _, ⟨h1, h2⟩ => fun i hi => by
    refine ⟨?_, h1 i hi⟩
    rcases h2 with ⟨_, _, h4⟩ | ⟨_, _, _, _, _, _, _, h5⟩
    · exact h4.has.args i hi
    · exact h5.has.args i (List.mem_append_right _ hi)

theorem atomAt_depth (Γ : List Tree) {d : Nat} {A} (h : Γ[d]? = some A) :
    atomAt (cxtVars ps ls r Γ) (Γ.length - 1 - d) = .atom (r d) (A.inVars ps ls r (Γ.take d)) := by
  simp only [atomAt, vars_get Γ h]

def Moves (ps : List Name) (ls : List RawLevel) (r r' : Nat → Nat) (z : Nat × Tree → Option Tree) (e c : Nat) (Δ : Cxt) (Γ : List Tree) : Prop :=
  ∀ i ρ, Δ.role i = some ρ → ρ.Fixed →
    (atomAt (cxtVars ps ls r Δ.trees) i).swap z = atomAt (cxtVars ps ls r' Γ) (if i < c then i else i + e)

theorem Moves.tree {z e c} {Δ : Cxt} {Γ : List Tree} (h : Moves ps ls r r' z e c Δ Γ) {t : Tree} (ht : Δ.Has Φ D t)
    (hf : Δ.Only RRole.Fixed t) : (t.lift e c).inVars ps ls r' Γ = (t.inVars ps ls r Δ.trees).swap z := by
  have h1 := Tree.close_lift_at (ρ := atomAt (cxtVars ps ls r' Γ)) e c (t.instL ps ls) 0
  rw [Nat.zero_add] at h1
  rw [Tree.inVars, Tree.within, Tree.lift_instL, h1, Tree.inVars, Tree.within, Tree.swap_close _ (Tree.atoms_instL _ _ _ ht.atoms)]
  refine Tree.close_congr _ _ fun j hj => ?_
  rw [Nat.zero_add, Tree.reads_instL] at hj
  obtain ⟨ρ, h2, h3⟩ := hf j hj
  exact (h j ρ h2 h3).symm

theorem DForm.Clean.moves (hr : Function.Injective r) {e : Nat} : ∀ {ψ : DForm} {c z} {Δ : Cxt} {Γ : List Tree}, Moves ps ls r r' z e c Δ Γ →
    ψ.Clean Φ D Δ → (∀ j, r (Δ.length + j) = r' (Γ.length + j)) →
    (ψ.lift e c).inVars ps ls r' Γ = (ψ.inVars ps ls r Δ.trees).swap z
  | .const, _, _, _, _, _, _, _ => rfl
  | .recur k is, c, z, Δ, Γ, h, hc, _ => by
    simp only [lift, inVars, RForm.swap, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => h.tree (hc i hi).1 (hc i hi).2
  | .pi A φ, c, z, Δ, Γ, h, ⟨h1, h2, h3⟩, hn => by
    have h4 := h.tree h1 h2
    have h5 : r Δ.trees.length = r' Γ.length := by simpa [Cxt.trees] using hn 0
    simp only [lift, inVars, RForm.swap, h4, h5]
    congr 1
    have hm : Moves ps ls r r' (Function.update z (r Δ.trees.length, A.inVars ps ls r Δ.trees)
        (some (.atom (r Δ.trees.length) ((A.inVars ps ls r Δ.trees).swap z)))) e (c + 1) (Δ ++ [(A, .plain)]) (Γ ++ [A.lift e c]) := by
      intro i ρ hi hρ
      have e1 : (Δ ++ [(A, RRole.plain)] : Cxt).trees = Δ.trees ++ [A] := by simp [Cxt.trees]
      rw [e1, vars_snoc, vars_snoc, vars_length, vars_length]
      cases i with
      | zero =>
        have h5' : r Δ.length = r' Γ.length := hn 0
        simp [atomAt, Tree.swap, swapAt, h4, h5']
      | succ i =>
        have hi' : Δ.role i = some ρ := by
          simpa [Cxt.role, List.reverse_append] using hi
        have h6 := h i ρ hi' hρ
        obtain ⟨x, h7, h8⟩ := Cxt.atomAt_role (ps := ps) (ls := ls) (r := r) hi'
        have h9 : x ≠ (r Δ.trees.length, A.inVars ps ls r Δ.trees) := by
          rintro rfl
          exact Cxt.fresh hr (by simp [Cxt.trees]) _ ρ h7
        rw [h8] at h6
        have e2 : atomAt ((r Δ.trees.length, A.inVars ps ls r Δ.trees) :: cxtVars ps ls r Δ.trees) (i + 1) = .atom x.1 x.2 := h8
        have e3 : (if i + 1 < c + 1 then i + 1 else i + 1 + e) = (if i < c then i else i + e) + 1 := by split <;> split <;> omega
        rw [e2, e3]
        refine Eq.trans ?_ h6
        simp only [Tree.swap, swapAt]
        rw [Function.update_of_ne h9]
    have h6 := DForm.Clean.moves hr (ψ := φ) hm h3 fun j => by
      have := hn (1 + j)
      rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton, Nat.add_assoc, Nat.add_assoc]
      exact this
    have e1 : (Δ ++ [(A, RRole.plain)] : Cxt).trees = Δ.trees ++ [A] := by simp [Cxt.trees]
    rw [h6, e1, h5]

theorem DForm.nums_inVars {n : Nat} : ∀ {ψ : DForm} {Γ : List Tree} {j : Nat}, Γ.length = n + j →
    (ψ.inVars ps ls (evenOdd n) Γ).nums.Nodup ∧ ∀ k ∈ (ψ.inVars ps ls (evenOdd n) Γ).nums, ∃ m, j ≤ m ∧ k = 2 * m + 1
  | .const, _, _, _ | .recur _ _, _, _, _ => ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩
  | .pi A φ, Γ, j, h => by
    obtain ⟨h1, h2⟩ := DForm.nums_inVars (ψ := φ) (Γ := Γ ++ [A]) (j := j + 1) (n := n) (by simp [h]; omega)
    have e : evenOdd n Γ.length = 2 * j + 1 := by rw [h, split_add]
    simp only [inVars, RForm.nums, List.nodup_cons, List.mem_cons, e]
    refine ⟨⟨fun hm => ?_, h1⟩, ?_⟩
    · obtain ⟨m, a, b⟩ := h2 _ hm; omega
    · rintro k (rfl | hk)
      · exact ⟨j, le_rfl, rfl⟩
      · obtain ⟨m, a, b⟩ := h2 k hk; exact ⟨m, by omega, b⟩

theorem withLevels_fst (xs : List (Nat × Tree)) (us : List RawLevel) : (withLevels ps ls xs us).map Prod.fst = xs := by
  refine List.ext_getElem? fun i => ?_
  simp [withLevels, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

structure OverParams (P Δ : Cxt) : Prop where
  pre : ∃ Ε, Δ = P ++ Ε ∧ ∀ x ∈ Ε, ¬ x.2.Fixed

theorem Renames.of {S : Skel} {P ΔK ΔC : Cxt} (hS : S.params.map Prod.fst = newVars ps ls (2 * ·) ([]) P.trees)
    (hK : OverParams P ΔK) (hC : OverParams P ΔC) {e : Nat} (he : ΔC.length = ΔK.length + e) {K C : DCtor} {φ : List DForm}
    (hlK : φ.length = K.fields.length) (hlC : φ.length = C.fields.length) (hs : Scoped (ΔC.trees ++ C.fields))
    (hc : ∀ (f : Nat) ψ, φ[f]? = some ψ → ψ.Clean Φ D (ΔK ++ Cxt.fields K φ f)) :
    S.Renames (K.inVars ps ls ΔK.trees φ) (C.inVars ps ls ΔC.trees (φ.zipIdx.map fun x => x.1.lift e x.2)) := by
  obtain ⟨ΕK, rfl, hΕK⟩ := hK.pre
  obtain ⟨ΕC, rfl, hΕC⟩ := hC.pre
  classical
  let KF := newVars ps ls (2 * ·) (Cxt.trees (P ++ ΕK)) K.fields
  let CF := newVars ps ls (2 * ·) (Cxt.trees (P ++ ΕC)) C.fields
  let z (x : Nat × Tree) : Option Tree := if h : ∃ i : Nat, KF[i]? = some x then (CF[h.choose]?).map fun y : Nat × Tree => Tree.atom y.1 y.2 else none
  have hKF {i : Nat} {x} (h : KF[i]? = some x) : i < K.fields.length ∧ x.1 = 2 * ((P ++ ΕK).length + i) := by
    have hi : i < K.fields.length := by simpa [KF] using (List.getElem?_eq_some_iff.mp h).1
    have := newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) (Cxt.trees (P ++ ΕK)) K.fields (List.getElem?_eq_getElem hi)
    cases h.symm.trans this
    exact ⟨hi, by simp [Cxt.trees]⟩
  have hz {i : Nat} {x y} (h : KF[i]? = some x) (h' : CF[i]? = some y) : swapAt z x = .atom y.1 y.2 := by
    have hx : ∃ i : Nat, KF[i]? = some x := ⟨i, h⟩
    have h1 := (hKF hx.choose_spec).2
    rw [(hKF h).2] at h1
    have : hx.choose = i := by omega
    simp only [swapAt, z, dif_pos hx, this, h']; rfl
  have hz0 {x : Nat × Tree} (h : x.1 < 2 * (P ++ ΕK).length) : swapAt z x = .atom x.1 x.2 := by
    have : ¬ ∃ i : Nat, KF[i]? = some x := fun ⟨i, hi⟩ => by have := (hKF hi).2; omega
    simp only [swapAt, z, dif_neg this]; rfl
  have hP (x) (hx : x ∈ S.params) : ∃ (p : Nat) (A : Tree), P.trees[p]? = some A ∧ x.1 = (2 * p, A.inVars ps ls (2 * ·) (P.trees.take p)) := by
    have h1 : x.1 ∈ newVars ps ls (2 * ·) ([]) P.trees := hS ▸ List.mem_map_of_mem hx
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp h1
    have hp' : p < P.trees.length := by simpa using (List.getElem?_eq_some_iff.mp hp).1
    have h2 := newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) ([]) P.trees (List.getElem?_eq_getElem hp')
    exact ⟨p, _, List.getElem?_eq_getElem hp', by simpa using hp.symm.trans h2⟩
  have even (y : Nat × Tree) (hy : y ∈ S.params.map Prod.fst ++ CF) : ∀ u ∈ (Tree.atom y.1 y.2).atoms, ∃ k, u.1 = 2 * k := by
    have hv : y ∈ cxtVars ps ls (2 * ·) (Cxt.trees (P ++ ΕC) ++ C.fields) := by
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨p, A, h1, h2⟩ := hP x hx
        have hp := (List.getElem?_eq_some_iff.mp h1).1
        refine vars_mem.mpr ⟨p, A, ?_, ?_⟩
        · simp only [Cxt.trees, List.map_append, List.append_assoc] at h1 hp ⊢
          rw [List.getElem?_append_left hp]; exact h1
        · rw [h2]
          simp only [Cxt.trees, List.map_append, List.append_assoc] at hp ⊢
          rw [List.take_append_of_le_length hp.le]
      · rw [vars_append]; exact List.mem_append_left _ (List.mem_reverse.mpr hy)
    intro u hu
    have hu' : u ∈ cxtVars ps ls (2 * ·) (Cxt.trees (P ++ ΕC) ++ C.fields) := by
      obtain ⟨d, A, h1, rfl⟩ := vars_mem.mp hv
      rcases hu with rfl | hu
      · exact hv
      · exact vars_take_sub _ d (inVars_atoms (hs.take d) (hs d A h1).1 u hu)
    obtain ⟨d, _, _, rfl⟩ := vars_mem.mp hu'
    exact ⟨d, rfl⟩
  refine ⟨z, fun i x y h h' => hz h h', fun x hx => ?_, ?_, by simp [← hlK, hlC], by simp [hlK], ?_⟩
  · obtain ⟨p, A, h1, h2⟩ := hP x hx
    have hp := (List.getElem?_eq_some_iff.mp h1).1
    refine hz0 ?_
    rw [h2, List.length_append]
    simp [Cxt.trees] at hp ⊢; omega
  · refine List.ext_getElem? fun f => ?_
    rw [DCtor.forms_get, List.getElem?_map, List.getElem?_map, DCtor.forms_get, List.getElem?_zipIdx]
    cases hf : φ[f]? with
    | none => rfl
    | some ψ =>
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      simp only [Option.map_some, Nat.zero_add]
      congr 1
      have e1 : Cxt.trees (P ++ ΕK) ++ K.fields.take f = Cxt.trees (P ++ ΕK ++ Cxt.fields K φ f) := by
        rw [← DCtor.fields_trees hlK f]; simp [Cxt.trees]
      have hlf : (Cxt.fields K φ f).length = f := by rw [DCtor.fields_length hlK]; omega
      have l1 : (Cxt.trees (P ++ ΕK)).length = (P ++ ΕK).length := by simp [Cxt.trees]
      have l2 : (Cxt.trees (P ++ ΕC)).length = (P ++ ΕC).length := by simp [Cxt.trees]
      rw [e1]
      refine DForm.Clean.moves (split_inj _) (Γ := Cxt.trees (P ++ ΕC) ++ C.fields.take f) ?_ (hc f ψ hf) fun j => ?_
      · intro i ρ hi hρ
        have hil : i < (P ++ ΕK ++ Cxt.fields K φ f).length := by
          obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp hi
          have := (List.getElem?_eq_some_iff.mp hy).1
          rwa [List.length_reverse] at this
        rw [List.length_append, hlf] at hil
        have lC : (Cxt.trees (P ++ ΕC) ++ C.fields.take f).length = (P ++ ΕC).length + f := by
          rw [List.length_append, l2, List.length_take]; omega
        have lK : (Cxt.trees (P ++ ΕK ++ Cxt.fields K φ f)).length = (P ++ ΕK).length + f := by
          rw [← e1, List.length_append, l1, List.length_take]; omega
        by_cases hif : i < f
        · rw [if_pos hif]
          have a1 := List.getElem?_eq_getElem (show f - 1 - i < K.fields.length by omega)
          have a2 := List.getElem?_eq_getElem (show f - 1 - i < C.fields.length by omega)
          have b1 := newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) (Cxt.trees (P ++ ΕK)) K.fields a1
          have b2 := newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) (Cxt.trees (P ++ ΕC)) C.fields a2
          have c1 := atomAt_depth (ps := ps) (ls := ls) (r := evenOdd ((Cxt.trees (P ++ ΕK)).length + f)) (Cxt.trees (P ++ ΕK) ++ K.fields.take f)
            (d := (P ++ ΕK).length + (f - 1 - i)) (A := K.fields[f - 1 - i])
            (by rw [List.getElem?_append_right (by omega), List.getElem?_take, if_pos (by omega), l1, Nat.add_sub_cancel_left]; exact a1)
          have c2 := atomAt_depth (ps := ps) (ls := ls) (r := evenOdd ((Cxt.trees (P ++ ΕC)).length + f)) (Cxt.trees (P ++ ΕC) ++ C.fields.take f)
            (d := (P ++ ΕC).length + (f - 1 - i)) (A := C.fields[f - 1 - i])
            (by rw [List.getElem?_append_right (by omega), List.getElem?_take, if_pos (by omega), l2, Nat.add_sub_cancel_left]; exact a2)
          rw [lC, show (P ++ ΕC).length + f - 1 - ((P ++ ΕC).length + (f - 1 - i)) = i by omega] at c2
          rw [e1, lK, show (P ++ ΕK).length + f - 1 - ((P ++ ΕK).length + (f - 1 - i)) = i by omega] at c1
          rw [c1, c2]
          have tk (Δ : Cxt) (Fs : List Tree) (hF : f ≤ Fs.length) (A : Tree) (hl : Δ.trees.length = Δ.length) :
              (Nat.succ 0 = 1) ∧ (evenOdd (Δ.trees.length + f) (Δ.length + (f - 1 - i)),
                A.inVars ps ls (evenOdd (Δ.trees.length + f)) ((Δ.trees ++ Fs.take f).take (Δ.length + (f - 1 - i)))) =
              (2 * (Δ.trees.length + (f - 1 - i)), A.inVars ps ls (2 * ·) (Δ.trees ++ Fs.take (f - 1 - i))) := by
            refine ⟨rfl, Prod.ext ?_ ?_⟩
            · exact (split_lt (by omega)).trans (by rw [hl])
            · have : (Δ.trees ++ Fs.take f).take (Δ.length + (f - 1 - i)) = Δ.trees ++ Fs.take (f - 1 - i) := by
                rw [List.take_append, List.take_of_length_le (by omega), hl, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left (by omega)]
              rw [this]
              refine Tree.inVars_congr (fun d hd => split_lt ?_) A
              simp at hd; omega
          have d1 := (tk (P ++ ΕK) K.fields (by omega) K.fields[f - 1 - i] l1).2
          have d2 := (tk (P ++ ΕC) C.fields (by omega) C.fields[f - 1 - i] l2).2
          rw [e1] at d1
          have := hz b1 b2
          rw [← d1, ← d2] at this
          exact this
        · rw [if_neg hif]
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hi
          rw [List.getElem?_reverse (by rw [List.length_append, hlf]; exact hil), List.length_append, hlf,
            List.getElem?_append_left (by omega)] at hy
          have hd : (P ++ ΕK).length + f - 1 - i < P.length := by
            by_contra hn
            rw [List.getElem?_append_right (by omega)] at hy
            exact hΕK y (List.mem_of_getElem? hy) hρ
          rw [List.getElem?_append_left hd] at hy
          have at' (Δ : Cxt) (Fs : List Tree) (n : Nat) (hn : P.length ≤ n) :
              atomAt (cxtVars ps ls (evenOdd n) (Cxt.trees (P ++ Δ) ++ Fs)) ((Cxt.trees (P ++ Δ) ++ Fs).length - 1 - ((P ++ ΕK).length + f - 1 - i)) =
                .atom (2 * ((P ++ ΕK).length + f - 1 - i)) (y.1.inVars ps ls (2 * ·) (P.trees.take ((P ++ ΕK).length + f - 1 - i))) := by
            have hp : (P ++ ΕK).length + f - 1 - i < P.trees.length := by simpa [Cxt.trees] using hd
            rw [atomAt_depth (A := y.1) _ (by
              simp only [Cxt.trees, List.map_append, List.append_assoc] at hp ⊢
              rw [List.getElem?_append_left hp, List.getElem?_map, hy]; rfl)]
            rw [split_lt (by omega)]
            congr 1
            have : (Cxt.trees (P ++ Δ) ++ Fs).take ((P ++ ΕK).length + f - 1 - i) = P.trees.take ((P ++ ΕK).length + f - 1 - i) := by
              simp only [Cxt.trees, List.map_append, List.append_assoc] at hp ⊢
              rw [List.take_append_of_le_length hp.le]
            rw [this]
            exact Tree.inVars_congr (fun d hd => split_lt (by rw [List.length_take] at hd; omega)) _
          have c1 := at' ΕK (K.fields.take f) ((Cxt.trees (P ++ ΕK)).length + f) (by rw [l1, List.length_append]; omega)
          have c2 := at' ΕC (C.fields.take f) ((Cxt.trees (P ++ ΕC)).length + f) (by rw [l2, List.length_append]; omega)
          rw [e1, lK, show (P ++ ΕK).length + f - 1 - ((P ++ ΕK).length + f - 1 - i) = i by omega] at c1
          rw [lC, show (P ++ ΕC).length + f - 1 - ((P ++ ΕK).length + f - 1 - i) = i + e by omega] at c2
          rw [c1, c2]
          exact hz0 (x := (_, _)) (by simp only [List.length_append] at hd ⊢; omega)
      · have a1 : (P ++ ΕK ++ Cxt.fields K φ f).length = (Cxt.trees (P ++ ΕK)).length + f := by rw [List.length_append, hlf, l1]
        have a2 : (Cxt.trees (P ++ ΕC) ++ C.fields.take f).length = (Cxt.trees (P ++ ΕC)).length + f := by
          rw [List.length_append, List.length_take, show min f C.fields.length = f by omega]
        rw [a1, a2, split_add, split_add]
  · intro χ hχ
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hχ
    rw [DCtor.forms_get] at hf
    obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hfl := (List.getElem?_eq_some_iff.mp hψ).1
    obtain ⟨h1, h2⟩ := DForm.nums_inVars (ps := ps) (ls := ls) (ψ := ψ) (Γ := Cxt.trees (P ++ ΕK) ++ K.fields.take f) (j := 0)
      (n := (Cxt.trees (P ++ ΕK)).length + f) (by rw [List.length_append, List.length_take]; omega)
    refine ⟨h1, fun y hy u hu hm => ?_⟩
    obtain ⟨m, _, h3⟩ := h2 _ hm
    obtain ⟨k, h4⟩ := even y hy u hu
    omega

end Soulgem
