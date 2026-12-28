module

public import Soulgem.Rules.Truth.ConstSem

/-! The recursors have their types and satisfy their computation rules. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

/-- Elimination into a universe that may hold data is only for families whose elements determine their constructor
and fields. -/
def Det (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) : Prop :=
  B.motiveLevel.eval v = 0 ∨ ∀ {j k k' f f' c c' fs fs' xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t →
    Rule I v B ρ (Ind I v B ρ) j k' f' c' fs' xs t → k = k' ∧ fs = fs'

noncomputable def recBody (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (ms : List M.V) (j : Nat)
    (zs : List M.V) : M.V := recFn I v B ρ ms j zs.dropLast (zs.getLast?.getD empty)

def recIdx (B : Block) (f : Family) : Tele :=
  let X := B.fams.length + B.minors.length
  let ni := f.indices.length
  Tele.shift f.indices X 0 ++ [Term.apps ((f.at B f.name).shift (X + ni) 0) (vars ni 0)]

noncomputable def recVal (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (j : Nat) (f : Family) : M.V :=
  lamT I v ρ B.params fun ps => lamT I v (pushes ρ ps) B.motives fun Cs => lamT I v (pushes (pushes ρ ps) Cs) B.minors fun ms =>
    lamT I v (pushes (pushes (pushes ρ ps) Cs) ms) (recIdx B f) (recBody I v B (pushes ρ ps) ms j)

section
variable {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ) (hA : AtOK I v B ρ) (hN : B.motiveLevel.eval v + 2 ≤ M.N)
include h

theorem ind_sat {j xs t} (ht : Ind I v B ρ j xs t) : ∃ f, B.fams[j]? = some f ∧ TelSat I v ρ f.indices xs := by
  obtain ⟨k, f, c, fs, hr⟩ := ind_elim h ht
  exact ⟨f, hr.1, hr.4 ▸ (mk_rule h hr.1 hr.2 hr.3).2⟩

include hA

section
variable {Cs : List M.V} (hC : TelSat I v ρ B.motives Cs)
include hC

theorem motive_app {j xs t} (ht : Ind I v B ρ j xs t) : ∃ C, Cs[j]? = some C ∧ aps C (xs ++ [t]) ∈ U (B.motiveLevel.eval v) := by
  obtain ⟨f, hf, hx⟩ := ind_sat h ht
  obtain ⟨hl, h1⟩ := motives_sat h hA hC
  have hj := List.getElem?_eq_getElem (hl ▸ (List.getElem?_eq_some_iff.1 hf).1 : j < Cs.length)
  exact ⟨_, hj, h1 j f _ hf hj xs hx t ht⟩

theorem ih_ok {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {r : Nat × Tele × Nat × List Term}
    (hm : r ∈ c.recs) : TelTy I v (pushes ρ (fs.take r.1)) r.2.1 ∧ ∀ ys, TelSat I v (pushes ρ (fs.take r.1)) r.2.1 ys →
      aps (Cs[r.2.2.1]?.getD empty) (r.2.2.2.map (val I v · (pushes (pushes ρ (fs.take r.1)) ys)) ++ [aps (fs[r.1]?.getD empty) ys]) ∈
        U (B.motiveLevel.eval v) := by
  obtain ⟨p, γ, j', is⟩ := r
  obtain ⟨a, ha, hrec⟩ := mem_recs.1 hm
  have hp := (List.getElem?_eq_some_iff.1 ha).1
  have hx := List.getElem?_eq_getElem (show p < fs.length from (rule_length hr).symm ▸ hp)
  obtain ⟨h1, _, h2⟩ := rule_rec h hr ha hrec hx
  refine ⟨h1, fun ys hy => ?_⟩
  obtain ⟨C, hC', h3⟩ := motive_app h hA hC (h2 ys hy)
  simp only [hC', hx, Option.getD_some]
  exact h3

include hN in
theorem ihTele_ty {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {ms : List M.V} {q : Nat}
    (hq : ms.length = q) : TelTy I v (pushes (pushes ρ (Cs ++ ms)) fs) (ihTele B q c) := by
  refine telTy_iff.2 fun s A hs hA' hx => ?_
  have hs' := (List.getElem?_eq_some_iff.1 hA').1
  have hl := telSat_length_le hs' hx
  subst hl
  have hr' : hs.length < c.recs.length := by simpa only [ihTele, List.length_mapIdx] using hs'
  rw [ih_val h hA hC hr.1 hr.2 hq (rule_length hr) (List.getElem?_eq_getElem hr') hA']
  obtain ⟨h1, h2⟩ := ih_ok h hA hC hr (List.getElem_mem hr')
  exact piT_Ty h1 fun ys hy => U_Ty (by omega) (h2 ys hy)

include hN in
theorem minors_ty : TelTy I v (pushes ρ Cs) B.minors := by
  refine telTy_iff.2 fun q A ms hA' hx => ?_
  have hq := telSat_length_le (List.getElem?_eq_some_iff.1 hA').1 hx
  simp only [Block.minors, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA'
  obtain ⟨⟨j, f, c⟩, hq', rfl⟩ := hA'
  obtain ⟨hf, k, hc, _⟩ := allCtors_get.1 hq'
  rw [minor_val h hA hC hf hc hq]
  refine piT_Ty (types_ty h hA.fam hf hc) fun fs hs => ?_
  have hr := (mk_rule h hf hc ((types_sat hA.fam).1 hs)).1
  refine piT_Ty (ihTele_ty h hA hN hC hr hq) fun _ _ => ?_
  obtain ⟨C, hC', h3⟩ := motive_app h hA hC (ind_intro h hr)
  rw [hC']; exact U_Ty (by omega) h3

include hN in
theorem elim_of_sat (hd : Det I v B ρ) {ms : List M.V} (hm : TelSat I v (pushes ρ Cs) B.minors ms) :
    Elim I v B ρ Cs ms (B.motiveLevel.eval v) := by
  refine ⟨by omega, fun j xs t ht => motive_app h hA hC ht, hm.length.trans minors_length, ?_, hd⟩
  intro j k f c fs xs t hr m C hm' hC' g hg
  have hq := allCtors_get.2 ⟨hr.1, k, hr.2, rfl⟩
  have hq' := (List.getElem?_eq_some_iff.1 hm').1
  have h1 := (telSat_iff.1 hm).2 (pos B.fams j k) (B.minor (pos B.fams j k) j f c) m
    (by simp only [Block.minors, List.getElem?_mapIdx, hq, Option.map_some]) hm'
  have hl : (ms.take (pos B.fams j k)).length = pos B.fams j k := by rw [List.length_take]; omega
  rw [minor_val h hA hC hr.1 hr.2 hl, show Cs[j]?.getD empty = C by rw [hC']; rfl] at h1
  rw [aps_append (f := m), hr.4, hr.5]
  have h2 := aps_mem h1 ((types_sat hA.fam).2 hr.3)
  refine aps_mem h2 (telSat_iff.2 ⟨?_, fun s A x hA' hx => ?_⟩)
  · simp only [ihVals, ihTele, List.length_map, List.length_mapIdx]
  · have hs := (List.getElem?_eq_some_iff.1 hx).1
    have hs' : s < c.recs.length := by simpa only [ihVals, List.length_map] using hs
    have hl' : ((ihVals I v ρ c fs g).take s).length = s := by rw [List.length_take]; omega
    have e := ih_val h hA hC hr.1 hr.2 hl (rule_length hr) (hs := (ihVals I v ρ c fs g).take s) (r := c.recs[s])
      (by rw [hl']; exact List.getElem?_eq_getElem hs') (by rw [hl']; exact hA')
    rw [e]
    simp only [ihVals, List.getElem?_map, List.getElem?_eq_getElem hs', Option.map_some, Option.some.injEq] at hx
    subst hx
    have hmem := List.getElem_mem hs'
    generalize c.recs[s] = r at hmem ⊢
    obtain ⟨h3, h4⟩ := ih_ok h hA hC hr hmem
    obtain ⟨p, γ, j', is⟩ := r
    obtain ⟨a, ha, hrec⟩ := mem_recs.1 hmem
    have hp := (List.getElem?_eq_some_iff.1 ha).1
    have hx := List.getElem?_eq_getElem (show p < fs.length from (rule_length hr).symm ▸ hp)
    refine lamT_mem h3 (fun ys hy => U_Ty (by omega) (h4 ys hy)) fun ys hy => ?_
    obtain ⟨C', h5, _, h6⟩ := (hg p a γ j' is _ ha hrec hx).2 ys hy
    simp only [h5, hx, Option.getD_some]
    exact h6

section
variable {ms : List M.V} (hm : TelSat I v (pushes ρ Cs) B.minors ms)
include hm

theorem recIdx_sat {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {zs : List M.V} :
    TelSat I v (pushes (pushes ρ Cs) ms) (recIdx B f) zs ↔ ∃ xs t, zs = xs ++ [t] ∧ TelSat I v ρ f.indices xs ∧ Ind I v B ρ j xs t := by
  have hCl := (motives_sat h hA hC).1
  have hX : B.fams.length + B.minors.length = (Cs ++ ms).length := by
    rw [List.length_append, hm.length]; omega
  rw [recIdx, telSat_append, ← pushes_append (σ := ρ)]
  have e xs : TelSat I v (pushes ρ (Cs ++ ms)) (Tele.shift f.indices (B.fams.length + B.minors.length) 0) xs ↔
      TelSat I v ρ f.indices xs := by
    rw [hX]; exact telSat_shift (ys := [])
  have e2 {xs} (hx : TelSat I v ρ f.indices xs) : val I v (Term.apps ((f.at B f.name).shift (B.fams.length + B.minors.length +
      f.indices.length) 0) (vars f.indices.length 0)) (pushes (pushes ρ (Cs ++ ms)) xs) = coll (Ind I v B ρ j xs) := by
    rw [val_apps, val_vars0 hx.length.symm, ← pushes_append,
      val_shift_ext0 (by simp only [List.length_append] at hX ⊢; have := hx.length; omega)]
    exact fam_app h hA hf hx
  constructor
  · rintro ⟨xs, zs, rfl, h1, h2⟩
    have h1 := (e xs).1 h1
    obtain ⟨t, rfl, h3⟩ := telSat_single.1 h2
    rw [e2 h1] at h3
    exact ⟨xs, t, rfl, h1, (mem_coll_ind h hf h1).1 h3⟩
  · rintro ⟨xs, t, rfl, h1, h2⟩
    exact ⟨xs, [t], rfl, (e xs).2 h1, telSat_single.2 ⟨t, rfl, by rw [e2 h1]; exact (mem_coll_ind h hf h1).2 h2⟩⟩

theorem recIdx_ty {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : TelTy I v (pushes (pushes ρ Cs) ms) (recIdx B f) := by
  have hCl := (motives_sat h hA hC).1
  have hX : B.fams.length + B.minors.length = (Cs ++ ms).length := by
    rw [List.length_append, hm.length]; omega
  rw [recIdx, telTy_append, ← pushes_append (σ := ρ), hX]
  refine ⟨(telTy_shift (ys := [])).2 (h.idx j f hf), fun xs hx => ⟨?_, fun _ _ => trivial⟩⟩
  have hx := (telSat_shift (ys := [])).1 hx
  rw [val_apps, val_vars0 hx.length.symm, ← pushes_append,
    val_shift_ext0 (by simp only [List.length_append]; have := hx.length; omega)]
  show Ty (aps _ _)
  rw [fam_app h hA hf hx]
  exact coll_ind_Ty h hf hx

theorem recIdx_result {j : Nat} {f : Family} {C : M.V} (hC' : Cs[j]? = some C) {zs : List M.V}
    (hl : zs.length = f.indices.length + 1) : val I v (Term.apps (.var (1 + f.indices.length + B.minors.length +
      (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0)) (pushes (pushes (pushes ρ Cs) ms) zs) = aps C zs := by
  have hCl := (motives_sat h hA hC).1
  rw [val_apps, val_vars0 hl.symm]
  have : val I v (.var (1 + f.indices.length + B.minors.length + (B.fams.length - 1 - j))) (pushes (pushes (pushes ρ Cs) ms) zs) = C := by
    rw [← pushes_append (as := ms)]
    exact val_var_get hC' (by rw [List.length_append, hm.length]; omega)
  rw [this]
end
end
end

/-! ### The constant and its equations -/

section
variable {B : Block} {ρ : Nat → M.V} (hP : TelTy I v ρ B.params)
  (h : ∀ ps, TelSat I v ρ B.params ps → BlockSem I v B (pushes ρ ps) ∧ AtOK I v B (pushes ρ ps) ∧ Det I v B (pushes ρ ps))
  (hN : B.motiveLevel.eval v + 2 ≤ M.N)
include hP h hN

omit hP in
theorem recFn_ok {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {ps Cs ms zs : List M.V} (h1 : TelSat I v ρ B.params ps)
    (h2 : TelSat I v (pushes ρ ps) B.motives Cs) (h3 : TelSat I v (pushes (pushes ρ ps) Cs) B.minors ms)
    (h4 : TelSat I v (pushes (pushes (pushes ρ ps) Cs) ms) (recIdx B f) zs) :
    recBody I v B (pushes ρ ps) ms j zs ∈ aps (Cs[j]?.getD empty) zs ∧ Ty (aps (Cs[j]?.getD empty) zs) := by
  obtain ⟨hB, hA, hD⟩ := h ps h1
  obtain ⟨xs, t, rfl, _, h5⟩ := (recIdx_sat hB hA h2 h3 hf).1 h4
  obtain ⟨C, hC, h6⟩ := motive_app hB hA h2 h5
  rw [hC, recBody, List.dropLast_concat, List.getLast?_concat]
  exact ⟨recFn_mem hB (elim_of_sat hB hA hN h2 hD h3) h5 hC, U_Ty (by omega) h6⟩

theorem recVal_mem {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    recVal I v B ρ j f ∈ val I v (Term.pis (B.recPrefix ++ recIdx B f) (Term.apps (.var (1 + f.indices.length +
      B.minors.length + (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0))) ρ ∧
    Ty (val I v (Term.pis (B.recPrefix ++ recIdx B f) (Term.apps (.var (1 + f.indices.length +
      B.minors.length + (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0))) ρ) := by
  have e : val I v (Term.pis (B.recPrefix ++ recIdx B f) (Term.apps (.var (1 + f.indices.length +
      B.minors.length + (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0))) ρ =
      piT I v ρ B.params fun ps => piT I v (pushes ρ ps) B.motives fun Cs => piT I v (pushes (pushes ρ ps) Cs) B.minors fun ms =>
        piT I v (pushes (pushes (pushes ρ ps) Cs) ms) (recIdx B f) (aps (Cs[j]?.getD empty)) := by
    rw [val_pis, piT_append, Block.recPrefix, piT_append, piT_append]
    refine piT_congr fun ps h1 => piT_congr fun Cs h2 => ?_
    rw [pushes_append]
    refine piT_congr fun ms h3 => ?_
    rw [pushes_append (as := ps ++ Cs), pushes_append]
    refine piT_congr fun zs h4 => ?_
    obtain ⟨hB, hA, hD⟩ := h ps h1
    have hj := (List.getElem?_eq_some_iff.1 hf).1
    have hC := List.getElem?_eq_getElem ((motives_sat hB hA h2).1.symm ▸ hj : j < Cs.length)
    rw [pushes_append, pushes_append, pushes_append, recIdx_result hB hA h2 h3 hC, hC]; rfl
    rw [h4.length]; simp only [recIdx, List.length_append, Term.shift_length, List.length_singleton]
  have t3 {ps Cs ms} (h1 : TelSat I v ρ B.params ps) (h2 : TelSat I v (pushes ρ ps) B.motives Cs)
      (h3 : TelSat I v (pushes (pushes ρ ps) Cs) B.minors ms) := piT_Ty (recIdx_ty (h ps h1).1 (h ps h1).2.1 h2 h3 hf)
    fun zs h4 => (recFn_ok h hN hf h1 h2 h3 h4).2
  have t2 {ps Cs} (h1 : TelSat I v ρ B.params ps) (h2 : TelSat I v (pushes ρ ps) B.motives Cs) :=
    piT_Ty (minors_ty (h ps h1).1 (h ps h1).2.1 hN h2) fun ms h3 => t3 h1 h2 h3
  have t1 {ps} (h1 : TelSat I v ρ B.params ps) :=
    piT_Ty (motives_ty (h ps h1).1 (h ps h1).2.1 hN) fun Cs h2 => t2 h1 h2
  rw [e]
  refine ⟨lamT_mem hP (fun ps h1 => t1 h1) fun ps h1 => lamT_mem (motives_ty (h ps h1).1 (h ps h1).2.1 hN)
    (fun Cs h2 => t2 h1 h2) fun Cs h2 => lamT_mem (minors_ty (h ps h1).1 (h ps h1).2.1 hN h2) (fun ms h3 => t3 h1 h2 h3)
    fun ms h3 => lamT_mem (recIdx_ty (h ps h1).1 (h ps h1).2.1 h2 h3 hf) (fun zs h4 => (recFn_ok h hN hf h1 h2 h3 h4).2)
    fun zs h4 => (recFn_ok h hN hf h1 h2 h3 h4).1, piT_Ty hP fun ps h1 => t1 h1⟩

theorem recVal_app {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {ps Cs ms xs : List M.V} {t : M.V}
    (h1 : TelSat I v ρ B.params ps) (h2 : TelSat I v (pushes ρ ps) B.motives Cs)
    (h3 : TelSat I v (pushes (pushes ρ ps) Cs) B.minors ms) (h4 : Ind I v B (pushes ρ ps) j xs t) :
    aps (recVal I v B ρ j f) (ps ++ (Cs ++ (ms ++ (xs ++ [t])))) = recFn I v B (pushes ρ ps) ms j xs t := by
  obtain ⟨hB, hA, hD⟩ := h ps h1
  have t3 {ps Cs ms} (h1 : TelSat I v ρ B.params ps) (h2 : TelSat I v (pushes ρ ps) B.motives Cs)
      (h3 : TelSat I v (pushes (pushes ρ ps) Cs) B.minors ms) := lamT_top (recIdx_ty (h ps h1).1 (h ps h1).2.1 h2 h3 hf)
    (g := recBody I v B (pushes ρ ps) ms j) fun zs h4 => have h5 := recFn_ok h hN hf h1 h2 h3 h4; .of_mem h5.1 h5.2.1
  have t2 {ps Cs} (h1 : TelSat I v ρ B.params ps) (h2 : TelSat I v (pushes ρ ps) B.motives Cs) :=
    lamT_top (minors_ty (h ps h1).1 (h ps h1).2.1 hN h2) fun ms h3 => t3 h1 h2 h3
  have t1 {ps} (h1 : TelSat I v ρ B.params ps) :=
    lamT_top (motives_ty (h ps h1).1 (h ps h1).2.1 hN) fun Cs h2 => t2 h1 h2
  obtain ⟨f', hf', hx⟩ := ind_sat hB h4
  cases hf.symm.trans hf'
  have h5 := (recIdx_sat hB hA h2 h3 hf).2 ⟨xs, t, rfl, hx, h4⟩
  rw [aps_append, recVal, aps_lamT hP (fun ps h1 => t1 h1) h1, aps_append,
    aps_lamT (motives_ty hB hA hN) (fun Cs h2 => t2 h1 h2) h2, aps_append,
    aps_lamT (minors_ty hB hA hN h2) (fun ms h3 => t3 h1 h2 h3) h3,
    aps_lamT (recIdx_ty hB hA h2 h3 hf)
      (fun zs h4 => have h5 := recFn_ok h hN hf h1 h2 h3 h4; .of_mem h5.1 h5.2.1) h5,
    recBody, List.dropLast_concat, List.getLast?_concat, Option.getD_some]

/-- The computation rule of the recursor, as an equation between the two sides of `iotaEqns`. -/
theorem iota_val (hrec : ∀ (j : Nat) (f : Family), B.fams[j]? = some f →
      I (B.recName j) (B.recLevels.map (·.eval v)) = recVal I v B ρ j f)
    {q j : Nat} {f : Family} {c : Ctor} (hq : B.allCtors[q]? = some (j, f, c)) {zs : List M.V} :
    let M' := B.minors.length
    let X := B.fams.length + M'
    let recApp (j e : Nat) (as : List Term) : Term :=
      Term.apps (.const (B.recName j) B.recLevels) (vars (B.params.length + X) e ++ as)
    let K := c.fields.length
    let ihs := c.recs.map fun (p, γ, j', is) =>
      let g := γ.length
      let mv (e : Nat) := Block.move X K p 0 e
      Term.lams (γ.mapIdx mv) <| recApp j' (g + K)
        (is.map (mv g) ++ [Term.apps (.var (g + (K - 1 - p))) (vars g 0)])
    TelSat I v ρ (B.recPrefix ++ Tele.shift (B.types c) X 0) zs →
    val I v (recApp j K (c.indices.map (·.shift X K) ++ [Term.apps ((f.at B c.name).shift (X + K) 0) (vars K 0)])) (pushes ρ zs) =
      val I v (Term.apps (.var (K + (M' - 1 - q))) (vars K 0 ++ ihs)) (pushes ρ zs) := by
  intro M' X recApp K ihs hz
  obtain ⟨hf, k, hc, hqk⟩ := allCtors_get.1 hq
  obtain ⟨_, fs, rfl, hz, hs⟩ := telSat_append.1 hz
  obtain ⟨_, ms, rfl, hz, hm⟩ := telSat_append.1 hz
  obtain ⟨ps, Cs, rfl, hp, hC⟩ := telSat_append.1 hz
  rw [pushes_append] at hm hs
  rw [pushes_append] at hs
  obtain ⟨hB, hA, hD⟩ := h ps hp
  have hpl := hp.length
  have hCl := (motives_sat hB hA hC).1
  have hml := hm.length
  have hqm : q < ms.length := by rw [hml, minors_length]; exact (List.getElem?_eq_some_iff.1 hq).1
  have hX : X = (Cs ++ ms).length := by rw [List.length_append]; omega
  have hs : TelSat I v (pushes ρ ps) (B.types c) fs := by
    rw [← pushes_append (as := Cs), hX] at hs
    exact (telSat_shift (ys := [])).1 hs
  have hK : K = fs.length := (hs.length.trans types_length).symm
  have hr := (mk_rule hB hf hc ((types_sat hA.fam).1 hs)).1
  have hfs : FieldsSat I v (pushes ρ ps) _ c c.fields.length fs := hr.3
  have hE := elim_of_sat hB hA hN hC hD hm
  have hpre : ((ps ++ Cs) ++ ms).length = B.params.length + X := by simp only [List.length_append]; omega
  have hrecv {j' : Nat} {f' : Family} (hf' : B.fams[j']? = some f') {as : List Term} {e : Nat} {ys xs : List M.V} {t : M.V}
      (he : e = ys.length + K) (has : as.map (val I v · (pushes (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) ys)) = xs ++ [t])
      (ht : Ind I v B (pushes ρ ps) j' xs t) :
      val I v (recApp j' e as) (pushes (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) ys) = recFn I v B (pushes ρ ps) ms j' xs t := by
    show val I v (Term.apps _ _) _ = _
    rw [val_apps, List.map_append, has]
    have e1 : (vars (B.params.length + X) e).map (val I v · (pushes (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) ys)) = (ps ++ Cs) ++ ms := by
      rw [pushes_append, ← pushes_append (as := fs)]
      exact val_vars hpre.symm (by rw [List.length_append]; omega)
    rw [e1, show val I v (.const (B.recName j') B.recLevels) (pushes (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) ys) = _ from hrec j' f' hf']
    simp only [List.append_assoc]
    exact recVal_app hP h hN hf' hp hC hm ht
  have hidx i : val I v (i.shift X K) (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) = val I v i (pushes (pushes ρ ps) fs) := by
    rw [pushes_append, List.append_assoc, pushes_append (as := ps)]
    exact val_shift_ext hX hK
  have e1 := hrecv hf (e := K) (ys := []) (xs := c.indices.map (val I v · (pushes (pushes ρ ps) fs))) (t := ctorVal v B k fs)
    (as := c.indices.map (·.shift X K) ++ [Term.apps ((f.at B c.name).shift (X + K) 0) (vars K 0)]) (by simp) (by
      rw [List.map_append, List.map_map]
      refine congr (congrArg _ (List.map_congr_left fun i _ => hidx i)) ?_
      show [val I v (Term.apps _ _) (pushes ρ (((ps ++ Cs) ++ ms) ++ fs))] = _
      rw [val_apps, pushes_append, val_vars0 hK, List.append_assoc, pushes_append (as := ps), ← pushes_append (as := Cs ++ ms),
        val_shift_ext0 (by rw [List.length_append]; omega), hA.ctor hr]) (ind_intro hB hr)
  refine Eq.trans e1 ?_
  have hmq := List.getElem?_eq_getElem hqm
  rw [recFn_eq hB hE hr (m := ms[q]) (by rw [← hqk]; exact hmq), val_apps, List.map_append, List.map_map]
  have e2 : val I v (.var (K + (M' - 1 - q))) (pushes ρ (((ps ++ Cs) ++ ms) ++ fs)) = ms[q] := by
    rw [pushes_append, pushes_append]
    exact val_var_get hmq (by omega)
  have e3 : (vars K 0).map (val I v · (pushes ρ (((ps ++ Cs) ++ ms) ++ fs))) = fs := by
    rw [pushes_append]; exact val_vars0 hK
  rw [e2, e3]
  refine congrArg (fun l => aps _ (fs ++ l)) (List.map_congr_left fun r hrm => ?_)
  obtain ⟨p, γ, j', is⟩ := r
  obtain ⟨a, ha, hrec'⟩ := mem_recs.1 hrm
  have hpl' := (List.getElem?_eq_some_iff.1 ha).1
  have hx := List.getElem?_eq_getElem (show p < fs.length by omega)
  obtain ⟨_, _, h5⟩ := rule_rec hB hr ha hrec' hx
  obtain ⟨f', hf', _⟩ := rec_field hB hf hc ha hrec'
  show _ = val I v (Term.lams (γ.mapIdx (Block.move X K p 0)) _) (pushes ρ (((ps ++ Cs) ++ ms) ++ fs))
  have e0 : pushes ρ (((ps ++ Cs) ++ ms) ++ fs) = pushes (pushes (pushes (pushes ρ ps) (Cs ++ ms)) fs) [] := by
    rw [pushes_append, List.append_assoc, pushes_append (as := ps)]; rfl
  rw [val_lams]
  conv => rhs; rw [e0, lamT_move (s := 0) (hs := []) hX hK (Nat.le_of_lt hpl') rfl]
  refine lamT_congr fun ys hy => ?_
  rw [← e0]
  show recFn I v B (pushes ρ ps) ms j' _ (aps (fs[p]?.getD empty) ys) = _
  rw [show fs[p]?.getD empty = fs[p] by rw [hx]; rfl]
  refine (hrecv hf' (ys := ys) (e := γ.length + K) (as := is.map (Block.move X K p 0 γ.length) ++
    [Term.apps (.var (γ.length + (K - 1 - p))) (vars γ.length 0)]) (by have := hy.length; omega) ?_ (h5 ys hy)).symm.trans ?_
  · rw [List.map_append, List.map_map]
    refine congr (congrArg _ (List.map_congr_left fun i _ => ?_)) ?_
    · show val I v (Block.move X K p 0 γ.length i) _ = _
      rw [e0]
      exact val_move (s := 0) (hs := []) hX hK (Nat.le_of_lt hpl') rfl hy.length.symm
    · show [val I v (Term.apps _ _) _] = _
      rw [val_apps, val_vars0 hy.length.symm, pushes_append,
        val_var_get hx (by have := hy.length; omega)]
  · rfl
end
end OwnTheory
