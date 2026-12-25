module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Theory.Blocks.HypOpen
public import Soulgem.Checker.Blocks.InPlace

/-! The groups of the skeleton and the variables of its forms, opened. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel}

theorem newVars_fst (r : Nat → Nat) (Γ As : List Tree) :
    (newVars ps ls r Γ As).map Prod.fst = (List.range As.length).map fun f => r (Γ.length + f) := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < As.length
  · rw [List.getElem?_map, newVars_get Γ As (List.getElem?_eq_getElem h)]
    simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem newVars_nodup {r : Nat → Nat} (hr : Function.Injective r) (Γ As : List Tree) : (newVars ps ls r Γ As).Nodup := by
  refine .of_map Prod.fst ?_
  rw [newVars_fst]
  exact .map (fun a b h => by have := hr h; omega) List.nodup_range

theorem newVars_disjoint {r : Nat → Nat} (hr : Function.Injective r) {Γ Δ As Bs : List Tree} (h : Γ.length + As.length ≤ Δ.length) :
    ∀ x ∈ newVars ps ls r Γ As, ∀ y ∈ newVars ps ls r Δ Bs, x ≠ y := by
  rintro x h1 _ h2 rfl
  have h1 := List.mem_map_of_mem (f := Prod.fst) h1
  have h2 := List.mem_map_of_mem (f := Prod.fst) h2
  rw [newVars_fst] at h1 h2
  obtain ⟨i, hi, e1⟩ := List.mem_map.mp h1
  obtain ⟨j, hj, e2⟩ := List.mem_map.mp h2
  have := hr (e1.trans e2.symm)
  simp only [List.mem_range] at hi
  omega

theorem idx_of {α : Type} [DecidableEq α] {xs : List α} (hn : xs.Nodup) {i : Nat} {x} (h : xs[i]? = some x) : x ∈ xs ∧ xs.idxOf x = i := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨List.getElem_mem h1, hn.idxOf_getElem i h1⟩

theorem argsAt_varsAt {D k i : Nat} (hi : i < k) : argsAt (varsAt D 0 k) i = .bvar (D - 1 - (k - 1 - i)) := by
  have hl : (varsAt D 0 k).length = k := by simp [varsAt]
  rw [argsAt, List.getElem?_reverse (by omega), hl]
  simp [varsAt, List.getElem?_range (show k - 1 - i < k by omega)]

def ParamAtoms (σ : List (Nat × Tree)) (Ds : List Tree) : Prop := ∀ (p : Nat) D, Ds[p]? = some D → (atomsOf σ)[p]? = some D

theorem ParamAtoms.opn {σ : List (Nat × Tree)} {Ds : List Tree} (h : ParamAtoms σ Ds) (hl : Ds.length ≤ σ.length) :
    (varsAt σ.length 0 Ds.length).map (·.opn σ) = Ds := by
  rw [opn_varsAt (by omega), List.drop_zero]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take]
  split
  · next hi => rw [List.getElem?_eq_getElem hi]; exact h i _ (List.getElem?_eq_getElem hi)
  · next hi => exact (List.getElem?_eq_none (by omega)).symm

namespace DSkel

variable (S : DSkel) {b : RawBlock}

abbrev open_ : Skel := S.skel b.params (selfLevels b.params) b.params

theorem params_open : (S.open_ (b := b)).params.map Prod.fst = newVars b.params (selfLevels b.params) (2 * ·) ([]) (S.params.map Prod.fst) := by
  rw [params_fst, paramCxt_trees]

theorem params_get {p : Nat} (hp : p < S.np) : ∃ w, ((S.open_ (b := b)).params.map Prod.fst)[p]? = some w ∧
    ∀ Ε : List Tree, (cxtVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst ++ Ε))[Ε.length + (S.np - 1 - p)]? = some w := by
  have hp' : p < (S.params.map Prod.fst).length := by simpa using hp
  rw [params_open]
  refine ⟨_, newVars_get ([]) _ (List.getElem?_eq_getElem hp'), fun Ε => ?_⟩
  have h := vars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst ++ Ε) (d := p)
    ((List.getElem?_append_left hp').trans (List.getElem?_eq_getElem hp'))
  rw [List.take_append_of_le_length hp'.le] at h
  simp only [List.length_append, List.length_map] at h
  simp only [List.nil_append, List.length_nil, Nat.zero_add]
  rw [← h]
  congr 1
  simp only [np] at hp ⊢; omega

theorem fieldVars_opn {K : RICtor} {C : DCtor} {Tys : List Tree} {g f a : Nat} {σ : List (Nat × Tree)} {Ds xf : List Tree}
    (hK : K.fields = newVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst ++ Tys) C.fields)
    (hT : Tys.length = (S.record Φ b g).types.length + if g = 0 then 0 else b.types.length) (hf : f < C.fields.length)
    (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds) (hD : S.np ≤ σ.length) (ha : a + f < σ.length)
    (hxf : ∀ j < f, xf[j]? = some ((atomsOf σ).getD (a + j) (.sort .zero))) {i : Nat} (hi : i < f ∨ f + Tys.length ≤ i ∧ i < f + Tys.length + S.np) :
    ∃ w, (cxtVars b.params (selfLevels b.params) (evenOdd ((S.params.map Prod.fst ++ Tys).length + f))
        (S.params.map Prod.fst ++ Tys ++ C.fields.take f))[i]? = some w ∧
      (S.open_ (b := b)).fieldVars K Ds xf f w = some ((S.formVar Φ b σ.length a g f i).opn σ) := by
  have hfl : (C.fields.take f).length = f := by simp; omega
  have hv := vars_congr (ps := b.params) (ls := selfLevels b.params) (r := evenOdd ((S.params.map Prod.fst ++ Tys).length + f)) (r' := (2 * ·))
    (S.params.map Prod.fst ++ Tys ++ C.fields.take f) fun d hd => split_lt (by rw [List.length_append, hfl] at hd; exact hd)
  have hx : (S.open_ (b := b)).params.map Prod.fst ++ K.fields.take f = newVars b.params (selfLevels b.params) (2 * ·) ([]) (S.params.map Prod.fst) ++
      newVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst ++ Tys) (C.fields.take f) := by rw [params_open, hK, newVars_take]
  have hn : ((S.open_ (b := b)).params.map Prod.fst ++ K.fields.take f).Nodup := by
    rw [hx]
    exact List.nodup_append.mpr ⟨newVars_nodup double_inj _ _, newVars_nodup double_inj _ _, newVars_disjoint double_inj (by simp)⟩
  have hpl : ((S.open_ (b := b)).params.map Prod.fst).length = S.np := by rw [params_open]; simp
  rw [hv]
  rcases hi with hi | ⟨hi, hi2⟩
  · have h1 : (C.fields.take f)[f - 1 - i]? = some (C.fields[f - 1 - i]'(by omega)) := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem]
    have h2 := newVars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst ++ Tys) _ h1
    have h3 := vars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst ++ Tys ++ C.fields.take f)
      (d := (S.params.map Prod.fst ++ Tys).length + (f - 1 - i)) (A := C.fields[f - 1 - i]'(by omega))
      (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h1)
    rw [List.take_length_add_append] at h3
    have e : (S.params.map Prod.fst ++ Tys ++ C.fields.take f).length - 1 - ((S.params.map Prod.fst ++ Tys).length + (f - 1 - i)) = i := by
      rw [List.length_append, hfl]; omega
    rw [e] at h3
    refine ⟨_, h3, ?_⟩
    have h4 := idx_of (i := S.np + (f - 1 - i)) hn (by
      rw [hx, List.getElem?_append_right (by simp), newVars_length, List.length_map, Nat.add_sub_cancel_left]; exact h2)
    rw [Skel.fieldVars]
    simp only [h4.1, h4.2, ite_true]
    rw [List.getElem?_append_right (by omega), hDl, Nat.add_sub_cancel_left, List.getElem?_take_of_lt (by omega), hxf _ (by omega),
      formVar, ite_eq_left hi, opn_bvar (by omega)]
  · obtain ⟨w, h1, h2⟩ := S.params_get (b := b) (p := S.np - 1 - (i - f - Tys.length)) (by omega)
    have h3 := h2 (Tys ++ C.fields.take f)
    rw [← List.append_assoc, show (Tys ++ C.fields.take f).length + (S.np - 1 - (S.np - 1 - (i - f - Tys.length))) = i by
      rw [List.length_append, hfl]; omega] at h3
    refine ⟨w, h3, ?_⟩
    have h4 := idx_of hn ((List.getElem?_append_left (by omega)).trans h1)
    have h5 : S.np - 1 - (i - f - Tys.length) < Ds.length := by omega
    have h6 := hDs _ _ (List.getElem?_eq_getElem h5)
    rw [Skel.fieldVars]
    simp only [h4.1, h4.2, ite_true]
    rw [List.getElem?_append_left h5, List.getElem?_eq_getElem h5, formVar, ite_eq_right (by omega),
      show i - f - (S.record Φ b g).types.length - (if g = 0 then 0 else b.types.length) = i - f - Tys.length by omega,
      argsAt_varsAt (by omega), opn_bvar (by omega), List.getD_eq_getElem?_getD, h6]
    rfl

structure InstsOK (S : DSkel) (Φ : Table) (b : RawBlock) : Prop where
  own : S.own.length = b.types.length
  params : ∀ J ∈ S.insts, ∀ t ∈ J.params, t.atoms = ∅ ∧ ∀ i, t.reads i → i < S.np + S.own.length

theorem put_opn (h : S.InstsOK Φ b) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds)
    (hD : S.np ≤ σ.length) {i : Nat} (hi : i < S.np + S.own.length) :
    ∃ w, (cxtVars b.params (selfLevels b.params) (2 * ·) S.base.trees)[i]? = some w ∧
      (S.open_ (b := b)).put (b.types.map (·.name)) ls Ds w = some ((S.baseAt b ls σ.length i).opn σ) := by
  have ho : (S.open_ (b := b)).own = newVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst) (Cxt.types 0 S.own).trees := by
    rw [own_skel, paramCxt_trees]
  have hnp := newVars_nodup (ps := b.params) (ls := selfLevels b.params) double_inj ([]) (S.params.map Prod.fst)
  have htl : (Cxt.types 0 S.own).trees.length = S.own.length := by simp [Cxt.trees]
  rw [base_trees]
  by_cases h1 : i < S.own.length
  · have h2 : S.own.length - 1 - i < (Cxt.types 0 S.own).trees.length := by omega
    have h3 := newVars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst) _ (List.getElem?_eq_getElem h2)
    have h4 := vars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees)
      (d := (S.params.map Prod.fst).length + (S.own.length - 1 - i))
      (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem h2)
    rw [List.take_length_add_append, show (S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees).length - 1 -
      ((S.params.map Prod.fst).length + (S.own.length - 1 - i)) = i by rw [List.length_append]; omega] at h4
    refine ⟨_, h4, ?_⟩
    rw [← ho] at h3
    have h5 := idx_of (by rw [ho]; exact newVars_nodup double_inj _ _) h3
    have h6 := newVars_disjoint (ps := b.params) (ls := selfLevels b.params) double_inj (Γ := []) (As := S.params.map Prod.fst)
      (Δ := S.params.map Prod.fst) (Bs := (Cxt.types 0 S.own).trees) (by simp)
    rw [← ho, ← params_open] at h6
    rw [Skel.put, ite_eq_right fun h => h6 _ h _ h5.1 rfl, ite_eq_left h5.1, h5.2, baseAt, ite_eq_left (by rw [← h.own]; exact h1), Tree.opn_apps,
      ← hDl, hDs.opn (by omega), ← h.own]
    have h7 : S.own.length - 1 - i < b.types.length := by rw [← h.own]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h7, Tree.opn, Tree.close]
  · obtain ⟨w, h2, h3⟩ := S.params_get (b := b) (p := S.np - 1 - (i - S.own.length)) (by omega)
    have h3 := h3 (Cxt.types 0 S.own).trees
    rw [show (Cxt.types 0 S.own).trees.length + (S.np - 1 - (S.np - 1 - (i - S.own.length))) = i by omega] at h3
    refine ⟨w, h3, ?_⟩
    have h4 := idx_of (by rw [params_open]; exact hnp) h2
    have h5 : S.np - 1 - (i - S.own.length) < Ds.length := by omega
    rw [Skel.put, ite_eq_left h4.1, h4.2, baseAt, ite_eq_right (by rw [← h.own]; exact h1), ← h.own, argsAt_varsAt (by omega),
      opn_bvar (by omega), List.getD_eq_getElem?_getD, hDs _ _ (List.getElem?_eq_getElem h5), List.getElem?_eq_getElem h5]
    rfl

def _root_.Soulgem.GroupAt.opn (σ : List (Nat × Tree)) (G : GroupAt) : GroupAt := ⟨G.block, G.levels, G.params.map (·.opn σ)⟩

theorem groupAt_opn (h : S.InstsOK Φ b) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds)
    (hD : S.np ≤ σ.length) (g : Nat) : (S.groupAt Φ b ls σ.length g).opn σ = (S.open_ (b := b)).group Φ b ls Ds g := by
  have h0 : (varsAt σ.length 0 S.np).map (·.opn σ) = Ds := by rw [← hDl]; exact hDs.opn (by omega)
  cases g with
  | zero => simp only [groupAt, Skel.group, GroupAt.opn, h0]
  | succ g =>
    rw [groupAt, Skel.group, insts_get]
    cases hJ : S.insts[g]? with
    | none => simp only [Option.map_none, GroupAt.opn, h0]
    | some J =>
      simp only [Option.map_some, GroupAt.opn, openInst, List.map_map]
      congr 1
      · exact List.map_congr_left fun l _ => by
          simp only [Function.comp, RawLevel.subst_self]; rfl
      · refine List.map_congr_left fun t ht => ?_
        obtain ⟨h1, h2⟩ := h.params J (List.mem_of_getElem? hJ) t ht
        simp only [Function.comp]
        rw [Tree.opn_put, Skel.at_, Tree.inVars, Tree.within, Tree.instL_self]
        refine (Tree.fill_close_atoms h1 fun i hi => ?_).symm
        rw [Nat.zero_add] at hi
        obtain ⟨w, h3, h4⟩ := S.put_opn h hDl hDs hD (ls := ls) (h2 i hi)
        exact ⟨w, by rw [atomAt, h3], h4⟩

theorem own_opn (h : S.InstsOK Φ b) {σ : List (Nat × Tree)} {Ds : List Tree} (hDl : Ds.length = S.np) (hDs : ParamAtoms σ Ds)
    (hD : S.np ≤ σ.length) {s : Nat} {A : Tree} (hA : S.own[s]? = some A) (h1 : A.atoms = ∅) (h2 : ∀ i, A.reads i → i < S.np) :
    ∃ x, (S.open_ (b := b)).own[s]? = some x ∧ x.2 = A.inVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst) ∧
      (S.open_ (b := b)).at_ (b.types.map (·.name)) ls Ds x.2 =
        ((A.instL b.params ls).put (argsAt (varsAt σ.length 0 S.np)) 0).opn σ := by
  have hs := (List.getElem?_eq_some_iff.mp hA).1
  have htl : (Cxt.types 0 S.own).trees.length = S.own.length := by simp [Cxt.trees]
  have h3 : (Cxt.types 0 S.own).trees[s]? = some (A.lift s 0) := by simp [Cxt.trees, Cxt.types_get, hA]
  have h4 := newVars_get (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst) _ h3
  have h5 := Tree.inVars_lift (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst) ((Cxt.types 0 S.own).trees.take s) A
  rw [List.length_take, htl, Nat.min_eq_left hs.le] at h5
  rw [h5] at h4
  refine ⟨(2 * ((S.params.map Prod.fst).length + s), A.inVars b.params (selfLevels b.params) (2 * ·) (S.params.map Prod.fst)), ?_, rfl, ?_⟩
  · rw [own_skel, paramCxt_trees]; exact h4
  dsimp only
  have h6 := Tree.inVars_lift (ps := b.params) (ls := selfLevels b.params) (r := (2 * ·)) (S.params.map Prod.fst) (Cxt.types 0 S.own).trees A
  rw [htl, ← base_trees] at h6
  have h7 : (((A.lift S.own.length 0).instL b.params ls).put (S.baseAt b ls σ.length) 0).opn σ =
      ((A.instL b.params ls).put (argsAt (varsAt σ.length 0 S.np)) 0).opn σ := by
    rw [Tree.lift_instL, Tree.opn_put, Tree.opn_put, Tree.close_lift]
    congr 1
    funext i
    rw [baseAt, ite_eq_right (by rw [h.own]; omega), h.own, Nat.add_sub_cancel]
  rw [← h6, ← h7, Tree.opn_put, Skel.at_, Tree.inVars, Tree.within, Tree.instL_self]
  refine Tree.fill_close_atoms ((Tree.lift_atoms _ _ _).trans h1) fun i hi => ?_
  rw [Nat.zero_add] at hi
  have h8 : i < S.np + S.own.length := by
    rcases Tree.lift_reads hi with ⟨h9, -⟩ | ⟨h9, h10⟩
    · omega
    · have := h2 _ h10; omega
  obtain ⟨w, h9, h10⟩ := S.put_opn h hDl hDs hD (ls := ls) h8
  exact ⟨w, by rw [atomAt, h9], h10⟩

theorem restIn_opn {G : GroupAt} {σ : List (Nat × Tree)} (hG : G.block.nparams = G.params.length) {qs : List Name} {t : Tree}
    (ha : (G.block.rest t).atoms = ∅) (hr : ∀ i, (G.block.rest t).reads i → i < G.params.length) :
    (restIn G qs t).opn σ = restAt (G.opn σ).params.length qs (G.opn σ).levels (G.opn σ).params t := by
  rw [restIn, Tree.opn_put, restAt, GroupAt.opn]
  have e : ((t.cut (G.params.map (·.opn σ)).length).map Prod.snd).getD (.sort .zero) = G.block.rest t := by
    rw [RawBlock.rest, hG, List.length_map]
  dsimp only
  rw [e]
  refine (Tree.fill_close ha fun i hi => ?_).symm
  rw [Nat.zero_add] at hi
  have h1 := hr i hi
  rw [← List.map_reverse, List.getElem?_map, argsAt, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

end DSkel

end Soulgem
