module

public import Soulgem.Checker.Blocks.InRenames

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

def formsAt (φs : List (List (List DForm))) (s c : Nat) : Option (List DForm) := (φs[s]?).bind (·[c]?)

def DGroup.ctor (o : DGroup) (s c : Nat) : Option DCtor := (o.ctors[s]?).bind (·[c]?)

def liftForms (e : Nat) (φs : List (List (List DForm))) : List (List (List DForm)) :=
  φs.map fun Φs => Φs.map fun φ => φ.zipIdx.map fun x => x.1.lift e x.2

theorem formsAt_lift (e : Nat) (φs) (s c : Nat) :
    formsAt (liftForms e φs) s c = (formsAt φs s c).map fun φ => φ.zipIdx.map fun x => x.1.lift e x.2 := by
  simp only [formsAt, liftForms, List.getElem?_map]
  cases φs[s]? <;> simp

theorem DForm.lift_zero (ψ : DForm) (f : Nat) : ψ.lift 0 f = ψ := by
  induction ψ generalizing f with
  | const => rfl
  | pi A φ ih => simp only [lift, Tree.lift_zero, ih]
  | recur k is => simp [lift, Tree.lift_zero]

theorem liftForms_zero (φs) : liftForms 0 φs = φs := by
  have h (φ : List DForm) : (φ.zipIdx.map fun x => x.1.lift 0 x.2) = φ := by
    refine List.ext_getElem? fun i => ?_
    simp [List.getElem?_zipIdx, DForm.lift_zero, Option.map_map, Function.comp_def]
  simp [liftForms, h]

theorem ctorsIn_get (Γ : List Tree) (o : DGroup) (φs) (s c : Nat) :
    ((ctorsIn ps ls Γ o φs)[s]?).bind (·[c]?) = (o.ctor s c).map fun C => C.inVars ps ls Γ ((formsAt φs s c).getD ([])) := by
  simp only [ctorsIn, List.getElem?_map, List.getElem?_zipIdx, DGroup.ctor, formsAt]
  cases o.ctors[s]? with
  | none => rfl
  | some Cs => simp [List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem DGroup.ctor_inVars (Δ : Cxt) (g : Nat) (o : DGroup) (φs) (s c : Nat) :
    (o.inVars ps ls Δ g φs).ctor s c =
      (o.ctor s c).map fun C => C.inVars ps ls (Δ ++ Cxt.types g o.own).trees ((formsAt φs s c).getD ([])) := by
  have := ctorsIn_get (ps := ps) (ls := ls) (Δ.trees ++ (Cxt.types g o.own).trees) o φs s c
  rw [show (Δ ++ Cxt.types g o.own : Cxt).trees = Δ.trees ++ (Cxt.types g o.own).trees by simp [Cxt.trees]]
  exact this

structure Fine (Φ : Table) (D : Set Name) (Δ : Cxt) (g : Nat) (o : DGroup) (φs : List (List (List DForm))) : Prop where
  own : ∀ A ∈ o.own, Δ.Has Φ D A
  ctor : ∀ (s c : Nat) C, o.ctor s c = some C → ∃ φ, formsAt φs s c = some φ ∧ φ.length = C.fields.length ∧
    (∀ (f : Nat) ψ, φ[f]? = some ψ → ψ.Clean Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f)) ∧
    Cxt.Good Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length) ∧
    ∀ t ∈ C.targets, Cxt.Has Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length) t

theorem DSkel.Holds.fine : ∀ {depth g o φs}, S.Holds Φ D ps ls depth Δ g o φs → Δ.Good Φ D → (∀ A ∈ o.own, Δ.Has Φ D A) → Fine Φ D Δ g o φs
  | 0, _, _, _, h, _, _ => h.elim
  | depth + 1, g, o, φs, h, hΔ, ho => by
    refine ⟨ho, fun s c C hC => ?_⟩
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

theorem former_skel {g s : Nat} {C} (h : S.former Φ g s = some C) :
    (S.skel ps ls qs).former Φ g s = some (C.instL ps ls) ∧ ∀ i, ¬ C.reads i := by
  obtain ⟨J, hJ, h1⟩ := Option.bind_eq_some_iff.mp h
  rw [Skel.former, insts_get, hJ, Option.map_some, Option.bind_some]
  simp only [openInst]
  split at h1
  · next b hb =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h1
    refine ⟨?_, fun _ h => h⟩
    simp only [hb, ht]; rfl
  · cases h1

theorem canon_zero (s c : Nat) : (S.skel ps ls qs).canon 0 s c =
    (DGroup.ctor ⟨S.own, S.ctors⟩ s c).map fun C => C.inVars ps ls S.base.trees ((formsAt S.forms s c).getD ([])) := by
  simp only [Skel.canon, skel, List.getElem?_map, List.getElem?_zipIdx, DGroup.ctor, formsAt]
  cases S.ctors[s]? with
  | none => rfl
  | some Cs =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
    congr 1
    funext C
    simp [Skel.raw, withLevels_fst, Cxt.trees]

theorem canon_succ (g s c : Nat) : (S.skel ps ls qs).canon (g + 1) s c = (S.insts[g]?).bind fun J =>
    (J.group.ctor s c).map fun C => C.inVars ps ls (S.base ++ Cxt.types (g + 1) J.group.own).trees ((formsAt J.forms s c).getD ([])) := by
  rw [Skel.canon, insts_get]
  cases S.insts[g]? with
  | none => rfl
  | some J => exact ctorsIn_get _ _ _ s c

theorem base_trees (S : DSkel) : S.base.trees = S.params.map Prod.fst ++ (Cxt.types 0 S.own).trees := by
  simp [base, paramCxt, Cxt.trees, List.map_map, Function.comp_def]

theorem paramCxt_trees (S : DSkel) : S.paramCxt.trees = S.params.map Prod.fst := by
  simp [paramCxt, Cxt.trees, List.map_map, Function.comp_def]

theorem params_fst : (S.skel ps ls qs).params.map Prod.fst = newVars ps ls (2 * ·) ([]) S.paramCxt.trees := by
  rw [paramCxt_trees]; exact withLevels_fst _ _

theorem paramLocals_skel : (S.skel ps ls qs).paramLocals = S.paramCxt.locs ps ls (2 * ·) := by
  have h := Cxt.locs_append (ps := ps) (ls := ls) (r := (2 * ·)) ([]) S.paramCxt
  rw [List.nil_append, show Cxt.locs ps ls (2 * ·) ([]) = [] from rfl, List.append_nil] at h
  rw [h, Skel.paramLocals]
  congr 1
  rw [show ((S.skel ps ls qs).params.map fun y => (y.1, RRole.param)) = ((S.skel ps ls qs).params.map Prod.fst).map (·, RRole.param) by
    simp [List.map_map, Function.comp_def], params_fst]
  refine List.ext_getElem? fun i => ?_
  change _ = ((newVars ps ls (2 * ·) ([]) S.paramCxt.trees).zip _)[i]?
  rw [List.getElem?_map]
  by_cases hi : i < S.params.length
  · have a1 : i < (newVars ps ls (2 * ·) ([]) S.paramCxt.trees).length := by simp [paramCxt, Cxt.trees, hi]
    rw [zip_get (List.getElem?_eq_getElem a1) (b := RRole.param) (by simp [paramCxt, hi]), List.getElem?_eq_getElem a1]
    rfl
  · rw [List.getElem?_eq_none (by simp [paramCxt, Cxt.trees]; omega), List.getElem?_eq_none (by simp [paramCxt, Cxt.trees]; omega)]; rfl

theorem own_skel : (S.skel ps ls qs).own = newVars ps ls (2 * ·) S.paramCxt.trees (Cxt.types 0 S.own).trees := by
  rw [paramCxt_trees]; rfl

theorem locals_skel : (S.skel ps ls qs).locals = S.base.locs ps ls (2 * ·) := by
  have h := Cxt.locs_types (ps := ps) (ls := ls) (r := (2 * ·)) S.paramCxt 0 S.own
  rw [← own_skel (qs := qs), ← paramLocals_skel (qs := qs)] at h
  exact h

def Known (S : DSkel) (Φ : Table) (Δ : Cxt) : Prop :=
  ∃ Ε, Δ = S.base ++ Ε ∧ ∀ x ∈ Ε, ∃ g s C J, x.2 = .type (g + 1, s) ∧ S.former Φ g s = some C ∧ S.insts[g]? = some J

theorem Known.over (h : S.Known Φ Δ) (g : Nat) (own : List Tree) : OverParams S.paramCxt (Δ ++ Cxt.types g own) := by
  obtain ⟨Ε, rfl, h1⟩ := h
  have ht (g own) : ∀ x ∈ Cxt.types g own, ¬ x.2.Fixed := fun x hx => by
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hx
    rw [Cxt.types_get] at hs
    obtain ⟨A, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact id
  refine ⟨Cxt.types 0 S.own ++ Ε ++ Cxt.types g own, by simp [base], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact ht _ _ x hx
    · obtain ⟨_, _, _, _, h2, _⟩ := h1 x hx
      rw [h2]; exact id
  · exact ht _ _ x hx

end DSkel

section

variable {J : DInst} {Ds : List Tree} {o : DGroup} {g : Nat}

theorem argsAt_get {ts : List Tree} {i : Nat} (h : i < ts.length) : argsAt ts i = ts.reverse[i]'(by simpa using h) := by
  simp [argsAt, List.getElem?_eq_getElem (show i < ts.reverse.length by simpa using h)]

theorem ownVar (Δ : Cxt) (g : Nat) {own : List Tree} {i : Nat} (hi : i < own.length) :
    ∃ x, (newVars ps ls (2 * ·) Δ.trees (Cxt.types g own).trees)[own.length - 1 - i]? = some x ∧
      atomAt (cxtVars ps ls (2 * ·) (Δ ++ Cxt.types g own).trees) i = .atom x.1 x.2 := by
  have hl : (newVars ps ls (2 * ·) Δ.trees (Cxt.types g own).trees).length = own.length := by simp [Cxt.trees]
  refine ⟨_, List.getElem?_eq_getElem (by omega), ?_⟩
  rw [show (Δ ++ Cxt.types g own : Cxt).trees = Δ.trees ++ (Cxt.types g own).trees by simp [Cxt.trees], vars_append]
  have : ((newVars ps ls (2 * ·) Δ.trees (Cxt.types g own).trees).reverse ++ cxtVars ps ls (2 * ·) Δ.trees)[i]? =
      some ((newVars ps ls (2 * ·) Δ.trees (Cxt.types g own).trees)[own.length - 1 - i]'(by omega)) := by
    rw [List.getElem?_append_left (by simpa [hl] using hi), List.getElem?_reverse (by omega)]
    exact (congrArg (fun k => (newVars ps ls (2 * ·) Δ.trees (Cxt.types g own).trees)[k]?) (by omega)).trans (List.getElem?_eq_getElem (by omega))
  simp only [atomAt, this]

theorem DSkel.PlaceAt.openAt (hΔ : Δ.Good Φ D) (h : S.PlaceAt Φ D ps ls Δ g J Ds o) :
    ∃ b T, Φ.decl J.head = some (.block b) ∧ b.OpenAt (J.levels.map (·.subst ps ls)) (Ds.map (·.inVars ps ls (2 * ·) Δ.trees)) T ∧
      (∀ t ∈ b.types, ∃ r l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (r, .sort l)) ∧
      T.own = newVars ps ls (2 * ·) Δ.trees (Cxt.types (g + 1) o.own).trees ∧ b.types.length = o.own.length ∧
      ∀ s c t, T.ctor s c = some t → ∃ C A, o.ctor s c = some C ∧ o.own[s]? = some A ∧
        t = (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (o.own.length - 1 - s))).apps C.targets)).inVars ps ls (2 * ·)
          (Δ ++ Cxt.types (g + 1) o.own).trees := by
  obtain ⟨b, hd, hnp, hnt, hcut, hown, hct⟩ := h.block
  let own' := newVars ps ls (2 * ·) Δ.trees (Cxt.types (g + 1) o.own).trees
  have hl : own'.length = o.own.length := by simp [own', Cxt.trees]
  have hget {i : Nat} {x} (hx : own'[i]? = some x) : ∃ A, o.own[i]? = some A ∧ x = (2 * (Δ.length + i), A.inVars ps ls (2 * ·) Δ.trees) := by
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    refine ⟨_, List.getElem?_eq_getElem (hl ▸ hi), ?_⟩
    exact Option.some.inj (hx.symm.trans (Cxt.own_get (List.getElem?_eq_getElem (hl ▸ hi))))
  let u (s : Nat) (C : DCtor) : Tree := (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (o.own.length - 1 - s))).apps C.targets)).inVars
    ps ls (2 * ·) (Δ ++ Cxt.types (g + 1) o.own).trees
  let T : RGroup := ⟨own', (o.ctors.take o.own.length).zipIdx.map fun x => x.1.map (u x.2)⟩
  have hT (s c : Nat) : T.ctor s c = if s < o.own.length then (o.ctor s c).map (u s) else none := by
    simp only [T, RGroup.ctor, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_take, DGroup.ctor, Nat.zero_add]
    split
    · cases o.ctors[s]? <;> simp
    · rfl
  have hDl : (Ds.map (·.inVars ps ls (2 * ·) Δ.trees)).length = Ds.length := by simp
  refine ⟨b, T, hd, ⟨by rw [hnt]; exact hl, ?_, fun x hx E hE y hy => ?_, fun i t x ht hx => ?_, fun s t c k ht hk => ?_⟩, hcut, rfl, hnt,
    fun s c t ht => ?_⟩
  · refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj hij e => ?_)
    replace e := congrArg some e
    rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hj] at e
    simp only [T, List.length_map, List.getElem?_map] at hj e
    obtain ⟨_, _, e1⟩ := hget (List.getElem?_eq_getElem (show i < own'.length by omega))
    obtain ⟨_, _, e2⟩ := hget (List.getElem?_eq_getElem hj)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, e1, e2] at e
    simp at e; omega
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨_, _, rfl⟩ := hget hi
    obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hE
    obtain ⟨d, _, h1, rfl⟩ := vars_mem.mp (inVars_atoms hΔ.scoped (h.has D' hD').atoms y hy)
    have := (List.getElem?_eq_some_iff.mp h1).1
    simp [Cxt.trees] at this ⊢; omega
  · obtain ⟨A, hA, rfl⟩ := hget hx
    obtain ⟨h1, h2, h3⟩ := hown i t A ht hA
    have h4 := h3.inVars (r := (2 * ·)) Δ.trees
    rwa [← Tree.fill_close (f := fun _ => none) (σ := (Ds.map (·.inVars ps ls (2 * ·) Δ.trees)).reverse) h1 fun j hj => by
      have hj' := h2 j (by simpa using hj)
      rw [argsAt_get hj', ← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj')]; rfl] at h4
  · obtain ⟨G, C, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := hct s t c k ht hk
    have hs : s < o.own.length := hnt ▸ (List.getElem?_eq_some_iff.mp ht).1
    refine ⟨u s C, by rw [hT, ite_eq_left hs, DGroup.ctor, h1]; rfl, ?_⟩
    have h4 := h3.inVars (r := (2 * ·)) (Δ ++ Cxt.types (g + 1) o.own).trees
    rw [g3]
    rwa [← Tree.fill_put (f := fun x => (T.own[x.1]?).map fun y => .atom y.1 y.2) (σ := (Ds.map (·.inVars ps ls (2 * ·) Δ.trees)).reverse)
      (W := fun i => if i < b.types.length then .atom (b.types.length - 1 - i) (.sort .zero) else .bvar (i - b.types.length)) g1 fun j hj e => ?_] at h4
    rw [Nat.zero_add] at hj
    have hj' := h2 j hj
    simp only [hnt]
    by_cases hjo : j < o.own.length
    · obtain ⟨x, hx1, hx2⟩ := ownVar (ps := ps) (ls := ls) Δ (g + 1) hjo
      rw [ite_eq_left hjo]
      have e1 : argsAt (Ds.map (·.lift o.own.length 0) ++ (List.range o.own.length).map fun j => .bvar (o.own.length - 1 - j)) j = .bvar j := by
        rw [argsAt, List.reverse_append, List.getElem?_append_left (by simpa using hjo), List.getElem?_reverse (by simpa using hjo)]
        simp [List.getElem?_range (show o.own.length - 1 - j < o.own.length by omega)]
        omega
      rw [e1]
      have e2 : (Tree.bvar j).inVars ps ls (2 * ·) (Δ ++ Cxt.types (g + 1) o.own).trees = _ := hx2
      rw [e2]
      have hx1' : T.own[o.own.length - 1 - j]? = some x := hx1
      simp [Tree.lift, Tree.fill, hx1']
    · rw [if_neg hjo]
      have hjD : j - o.own.length < Ds.length := by omega
      have e1 : argsAt (Ds.map (·.lift o.own.length 0) ++ (List.range o.own.length).map fun j => .bvar (o.own.length - 1 - j)) j =
          (Ds.reverse[j - o.own.length]'(by simpa using hjD)).lift o.own.length 0 := by
        rw [argsAt, List.reverse_append, List.getElem?_append_right (by simpa using hjo), ← List.map_reverse, List.getElem?_map]
        simp only [List.length_reverse, List.length_map, List.length_range]
        rw [List.getElem?_eq_getElem (by simpa using hjD)]; rfl
      have e2 := Tree.inVars_lift (ps := ps) (ls := ls) (r := (2 * ·)) Δ.trees (Cxt.types (g + 1) o.own).trees (Ds.reverse[j - o.own.length]'(by simpa using hjD))
      rw [show (Cxt.types (g + 1) o.own).trees.length = o.own.length by simp [Cxt.trees],
        ← show (Δ ++ Cxt.types (g + 1) o.own : Cxt).trees = Δ.trees ++ (Cxt.types (g + 1) o.own).trees by simp [Cxt.trees]] at e2
      rw [e1, e2]
      simp only [Tree.lift, Nat.not_lt_zero, ite_false, Tree.fill, show ¬ j - o.own.length + e < e by omega, Nat.add_sub_cancel]
      rw [← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hjD)]
      rfl
  · rw [hT] at ht
    split at ht
    · next hs =>
      obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨C, _, hC, List.getElem?_eq_getElem hs, rfl⟩
    · cases ht

end

end Soulgem
