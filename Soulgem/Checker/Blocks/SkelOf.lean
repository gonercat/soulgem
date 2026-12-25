module

public import Soulgem.Checker.Blocks.InHolds

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

def LevelOk (ps : List Name) (ls : List RawLevel) (l block : RawLevel) : Prop :=
  LevelEq (block.subst ps ls) .zero ∨ (l.subst ps ls).Le (block.subst ps ls)

structure DSkel.Typing (S : DSkel) (Φ : Table) (D : Set Name) (ps : List Name) (ls : List RawLevel) : Prop where
  params : ∀ (p : Nat) A l, S.params[p]? = some (A, l) → SortIn (theBlocks Φ) ps ls ((S.params.map Prod.fst).take p) A l
  lengths : S.own.length = S.ctors.length ∧ S.indices.length = S.ctors.length
  own : ∀ (s : Nat) A ix, S.own[s]? = some A → S.indices[s]? = some ix → A = (ix.map Prod.fst).foldr .pi (.sort S.level)
  indices : ∀ (s : Nat) ix (i : Nat) A l, S.indices[s]? = some ix → ix[i]? = some (A, l) →
    SortIn (theBlocks Φ) ps ls (S.params.map Prod.fst ++ (ix.map Prod.fst).take i) A l ∧
      Cxt.Has Φ D (S.paramCxt ++ (ix.map fun x => (x.1, RRole.plain)).take i) A
  fields : ∀ (s c : Nat) C (f : Nat) t, DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C → C.fields[f]? = some t →
    ∃ l, ((S.levels[s]?).bind (·[c]?)).bind (·[f]?) = some l ∧ LevelOk ps ls l S.level ∧
      SortIn (theBlocks Φ) ps ls (S.base.trees ++ C.fields.take f) t l
  targets : ∀ (s c : Nat) C ix, DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C → S.indices[s]? = some ix → C.targets.length = ix.length ∧
    SortIn (theBlocks Φ) ps ls (S.base.trees ++ C.fields) ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets) S.level
  eta : ∀ (s : Nat) Cs ix, S.eta.getD s false = true → S.ctors[s]? = some Cs → S.indices[s]? = some ix → Cs.length = 1 ∧ ix = ([]) ∧
    ∀ (c : Nat) C, Cs[c]? = some C → (∀ φ, formsAt S.forms s c = some φ → ∀ ψ ∈ φ, ψ = .const) ∧
      ∀ l ∈ ((S.levels[s]?).bind (·[c]?)).getD ([]), (l.subst ps ls).Le (S.level.subst ps ls)

theorem withLevels_get (xs : List (Nat × Tree)) (us : List RawLevel) (i : Nat) :
    (withLevels ps ls xs us)[i]? = (xs[i]?).map fun x => (x, (us.getD i .zero).subst ps ls) := by
  simp [withLevels, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem lift_forms_zero (φ : List DForm) : (φ.zipIdx.map fun x => x.1.lift 0 x.2) = φ := by
  refine List.ext_getElem? fun i => ?_
  simp [List.getElem?_zipIdx, DForm.lift_zero, Option.map_map, Function.comp_def]

theorem typedVar (hΔ : Δ.Good Φ D) {A l} (hA : Δ.Has Φ D A) (h : SortIn (theBlocks Φ) ps ls Δ.trees A l) (n : Nat) :
    TypedVar Φ D ((n, A.inVars ps ls (2 * ·) Δ.trees), l.subst ps ls) :=
  ⟨SortIn.inVars hΔ.scoped hA.atoms h, hΔ.consts hA⟩

theorem typedVars {Ε : Cxt} (h : Cxt.Good Φ D (Δ ++ Ε)) {us : List RawLevel}
    (hs : ∀ (f : Nat) A, Ε.trees[f]? = some A → ∃ l, us[f]? = some l ∧ SortIn (theBlocks Φ) ps ls (Δ.trees ++ Ε.trees.take f) A l) :
    ∀ y ∈ withLevels ps ls (newVars ps ls (2 * ·) Δ.trees Ε.trees) us, TypedVar Φ D y := by
  intro y hy
  obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hy
  rw [withLevels_get] at hf
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hfl : f < Ε.length := by simpa [Cxt.trees] using (List.getElem?_eq_some_iff.mp hx).1
  have h1 : Ε.trees[f]? = some Ε[f].1 := by simp [Cxt.trees, List.getElem?_eq_getElem hfl]
  obtain ⟨l, h2, h3⟩ := hs f _ h1
  cases hx.symm.trans (newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) Δ.trees Ε.trees h1)
  have h4 : Cxt.Good Φ D (Δ ++ Ε.take f) := by
    have := h.take (Δ.length + f)
    rwa [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left] at this
  have h5 := h (Δ.length + f) Ε[f] (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hfl])
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left] at h5
  have e : (Δ ++ Ε.take f : Cxt).trees = Δ.trees ++ Ε.trees.take f := by simp [Cxt.trees, List.map_take]
  have h6 := typedVar (ps := ps) (ls := ls) (l := l) h4 h5 (by rw [e]; exact h3) (2 * (Δ.trees.length + f))
  rw [e] at h6
  rw [List.getD_eq_getElem?_getD, h2]
  exact h6

namespace DSkel

theorem types_get' (s : Nat) : (S.skel ps ls qs).types[s]? = (S.ctors[s]?).map fun Cs =>
    ⟨withLevels ps ls (newVars ps ls (2 * ·) S.paramCxt.trees ((S.indices.getD s ([])).map Prod.fst)) ((S.indices.getD s ([])).map Prod.snd),
      Cs.zipIdx.map fun y =>
        let C := y.1.inVars ps ls S.base.trees ((formsAt S.forms s y.2).getD ([]))
        ⟨withLevels ps ls C.fields (((S.levels[s]?).bind (·[y.2]?)).getD ([])), C.targets, C.forms⟩⟩ := by
  rw [paramCxt_trees]
  simp only [skel, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl

theorem ogroup_skel : (S.skel ps ls qs).ogroup = DGroup.inVars ps ls S.paramCxt 0 ⟨S.own, S.ctors⟩ S.forms := by
  have h : ((S.skel ps ls qs).types.map fun T => T.ctors.map Skel.raw) =
      ctorsIn ps ls (S.paramCxt.map Prod.fst ++ (Cxt.types 0 S.own).map Prod.fst) ⟨S.own, S.ctors⟩ S.forms := by
    refine List.ext_getElem? fun s => ?_
    rw [List.getElem?_map, types_get', ctorsIn, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_map]
    congr 1
    funext Cs
    simp [Skel.raw, withLevels_fst, List.map_map, Function.comp_def, base, Cxt.trees, formsAt]
  rw [Skel.ogroup, own_skel, h]
  rfl

theorem openInst_ctors (g : Nat) (J : DInst) : (S.openInst ps ls g J).ctors = (J.group.inVars ps ls S.base (g + 1) J.forms).ctors := by
  simp only [openInst, DGroup.inVars, List.map_append]

end DSkel

theorem DForm.Arity.inVars {ar ar' : Nat × Nat → Option Nat} (h : ∀ k n, ar k = some n → ar' k = some n) {r : Nat → Nat} : ∀ {ψ : DForm} {Γ : List Tree},
    ψ.Arity ar → (ψ.inVars ps ls r Γ).Arity ar'
  | .const, _, _ => trivial
  | .pi _ φ, _, hh => DForm.Arity.inVars h (ψ := φ) hh
  | .recur k is, _, hh => by
    show ar' k = some _
    rw [List.length_map]; exact h _ _ hh

theorem DSkel.good (hG : S.Groups Φ D ps ls) (hT : S.Typing Φ D ps ls) : (S.skel ps ls qs).Good Φ D := by
  obtain ⟨hl1, hl2⟩ := hT.lengths
  have ePl : S.paramCxt.length = S.params.length := by simp [paramCxt]
  have hP : S.paramCxt.Good Φ D := fun p x hx => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hx)
    exact hG.params p y.1 (by simp [hy])
  have hB : S.base.Good Φ D := hP.types hG.types
  obtain ⟨depth, hown⟩ := hG.own
  have hf0 := hown.fine hP hG.types
  have hK : S.Known Φ S.base := ⟨[], by simp, by simp⟩
  have hS : Listed Φ D ps ls S := fun g J hJ => by
    obtain ⟨_, h1, ⟨d, h2⟩, _⟩ := hG.insts g J hJ
    exact ⟨h1, h2.fine hB fun A hA => (h1.fixed A hA).1⟩
  have hix {s : Nat} {ix} (h : S.indices[s]? = some ix) : Cxt.Good Φ D (S.paramCxt ++ ix.map fun x => (x.1, RRole.plain)) :=
    hP.append fun i x hx => by
      rw [List.getElem?_map] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hT.indices s ix i y.1 y.2 h hy).2
  have eix (ix : List (Tree × RawLevel)) : Cxt.trees (ix.map fun x => (x.1, RRole.plain)) = ix.map Prod.fst := by
    simp [Cxt.trees, List.map_map, Function.comp_def]
  have hctor {s c : Nat} {Cs C} (h : S.ctors[s]? = some Cs) (h' : Cs[c]? = some C) : DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C := by
    simp [DGroup.ctor, h, h']
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine extends_vars (ps := ps) (ls := ls) (r := (2 * ·)) (Γ := []) (As := S.paramCxt.trees) double_inj (by simpa using hP.scoped) rfl ?_
    rw [Skel.paramLocals, locals_map_fst, DSkel.params_fst]
  · have := typedVars (Δ := []) (Ε := S.paramCxt) (ps := ps) (ls := ls) (us := S.params.map Prod.snd) (by simpa using hP) fun f A hA => by
      rw [DSkel.paramCxt_trees, List.getElem?_map] at hA
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hA
      refine ⟨y.2, by simp [hy], ?_⟩
      rw [DSkel.paramCxt_trees]
      exact hT.params f y.1 y.2 hy
    rw [DSkel.paramCxt_trees] at this
    exact this
  · rw [DSkel.own_skel]; simp [Cxt.trees, skel, hl1]
  · rw [DSkel.paramLocals_skel, DSkel.own_skel]
    refine extends_vars double_inj (by have h := hB.scoped; rw [DSkel.base_trees, ← DSkel.paramCxt_trees] at h; exact h) (Cxt.locs_fst _) (typesOf_fst _ _)
  · intro x hx
    rw [DSkel.own_skel] at hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have h1 := List.getElem?_eq_getElem (show i < S.own.length by simpa [Cxt.trees] using (List.getElem?_eq_some_iff.mp hi).1)
    generalize S.own[i]'_ = A at h1
    cases hi.symm.trans (Cxt.own_get h1)
    rw [DSkel.paramLocals_skel]
    exact hP.has (hG.types _ (List.mem_of_getElem? h1))
  · intro s T x hs hx
    rw [DSkel.types_get'] at hs
    obtain ⟨Cs, hCs, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hsl := (List.getElem?_eq_some_iff.mp hCs).1
    have h1 := List.getElem?_eq_getElem (hl2 ▸ hsl : s < S.indices.length)
    have h2 := List.getElem?_eq_getElem (hl1 ▸ hsl : s < S.own.length)
    rw [DSkel.own_skel] at hx
    cases hx.symm.trans (Cxt.own_get h2)
    generalize S.indices[s] = ix at h1
    generalize S.own[s] = A at h2
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
    have h3 := hix h1
    have h4 := h3.scoped
    rw [Cxt.trees, List.map_append] at h4
    change Scoped (S.paramCxt.trees ++ Cxt.trees _) at h4
    rw [eix] at h4
    refine ⟨?_, ?_, ?_⟩
    · rw [hT.own s A ix h2 h1, withLevels_fst]
      exact opens_vars double_inj h4 (u := .sort S.level) rfl
    · rw [DSkel.paramLocals_skel]
      refine extends_vars double_inj h4 (Cxt.locs_fst _) ?_
      rw [RType.locals, locals_map_fst, withLevels_fst]
    · have := typedVars (ps := ps) (ls := ls) (us := ix.map Prod.snd) h3 fun f A hA => by
        rw [eix, List.getElem?_map] at hA
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hA
        refine ⟨y.2, by simp [hy], ?_⟩
        rw [eix, DSkel.paramCxt_trees]
        exact (hT.indices s ix f y.1 y.2 h1 hy).1
      rw [eix] at this
      exact this
  · intro T hT' C' hC' y hy
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hT'
    rw [DSkel.types_get'] at hs
    obtain ⟨Cs, hCs, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hC'
    rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hc
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
    have h1 := hctor hCs hC
    obtain ⟨φ, a1, a2, _, a4, _⟩ := hf0.ctor s c C h1
    have a4' : Cxt.Good Φ D (S.base ++ Cxt.fields C φ C.fields.length) := a4
    have eF : (Cxt.fields C φ C.fields.length).trees = C.fields := by rw [DCtor.fields_trees a2, List.take_length]
    have hget (f : Nat) (t) (ht : C.fields[f]? = some t) := hT.fields s c C f t h1 ht
    refine ⟨?_, ?_⟩
    · have := typedVars (ps := ps) (ls := ls) (us := ((S.levels[s]?).bind (·[c]?)).getD ([])) a4' fun f t ht => by
        rw [eF] at ht ⊢
        obtain ⟨l, b1, _, b3⟩ := hget f t ht
        obtain ⟨us, b4, b5⟩ := Option.bind_eq_some_iff.mp b1
        exact ⟨l, by rw [b4]; exact b5, b3⟩
      rw [eF] at this
      refine this y ?_
      simp only [Function.comp_apply, Nat.zero_add] at hy
      exact hy
    · obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hy
      simp only [Function.comp_apply, Nat.zero_add] at hf
      rw [withLevels_get] at hf
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hf
      have hfl : f < C.fields.length := by simpa using (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨l, b1, b2, _⟩ := hget f _ (List.getElem?_eq_getElem hfl)
      obtain ⟨us, b4, b5⟩ := Option.bind_eq_some_iff.mp b1
      rw [b4, Option.getD_some, List.getD_eq_getElem?_getD, b5]
      exact b2
  · intro s T x hs hx C' hC'
    rw [DSkel.types_get'] at hs
    obtain ⟨Cs, hCs, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hsl := (List.getElem?_eq_some_iff.mp hCs).1
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hC'
    rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hc
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
    have h1 := hctor hCs hC
    have h2 := List.getElem?_eq_getElem (hl2 ▸ hsl : s < S.indices.length)
    obtain ⟨φ, a1, a2, _, a4, a5⟩ := hf0.ctor s c C h1
    obtain ⟨b1, b2⟩ := hT.targets s c C _ h1 h2
    have eF := DCtor.trees_fields a2 S.base
    have eT : (C.inVars ps ls S.base.trees ((formsAt S.forms s c).getD ([]))).targets = C.targets.map (·.inVars ps ls (2 * ·) (S.base.trees ++ C.fields)) := rfl
    simp only [Function.comp_apply, Nat.zero_add]
    refine ⟨?_, fun t ht => ?_, .sort (S.level.subst ps ls), ?_⟩
    · rw [eT, List.length_map, b1, List.getD_eq_getElem?_getD, h2]
      simp [withLevels]
    · rw [eT] at ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have := a4.consts (ps := ps) (ls := ls) (r := (2 * ·)) (a5 a ha)
      rw [← eF]; exact this
    · obtain ⟨z, h6, h7⟩ := ownVar (ps := ps) (ls := ls) S.paramCxt 0 (own := S.own) (i := S.own.length - 1 - s) (by omega)
      rw [show S.own.length - 1 - (S.own.length - 1 - s) = s by omega] at h6
      rw [DSkel.own_skel] at hx
      cases hx.symm.trans h6
      have h10 := Tree.inVars_lift (ps := ps) (ls := ls) (r := (2 * ·)) S.base.trees C.fields (.bvar (S.own.length - 1 - s))
      rw [show (Tree.bvar (S.own.length - 1 - s)).lift C.fields.length 0 = .bvar (C.fields.length + (S.own.length - 1 - s)) by
        simp [Tree.lift, Nat.add_comm]] at h10
      have h11 : (Tree.bvar (S.own.length - 1 - s)).inVars ps ls (2 * ·) S.base.trees = .atom x.1 x.2 := h7
      have h12 := SortIn.inVars (r := (2 * ·)) (eF ▸ a4.scoped) (Set.eq_empty_of_forall_notMem fun y hy => by
        rw [Tree.atoms_apps] at hy
        rcases hy with hy | ⟨t, ht, hy⟩
        · exact hy
        · rw [(a5 t ht).atoms] at hy; exact hy) b2
      rw [Tree.inVars_apps, h10, h11] at h12
      exact h12
  · refine ⟨depth, ?_⟩
    rw [DSkel.paramLocals_skel, DSkel.ogroup_skel]
    exact hown.inVars hB hS hP hG.types hK
  · intro s c K hc
    rw [DSkel.canon_zero] at hc
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨φ, a1, a2, a3, a4, _⟩ := hf0.ctor s c C hC
    have eF := DCtor.trees_fields a2 S.base
    have ho : OverParams S.paramCxt S.base := ⟨Cxt.types 0 S.own, rfl, fun x hx => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      rw [Cxt.types_get] at hi
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact id⟩
    have := Renames.of (Φ := Φ) (D := D) (S := S.skel ps ls qs) DSkel.params_fst ho ho (e := 0) rfl a2 a2 (eF ▸ a4.scoped) a3
    rw [lift_forms_zero] at this
    rw [a1]; exact this
  · intro g J' hJ'
    rw [DSkel.insts_get] at hJ'
    obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp hJ'
    obtain ⟨h1, h2, ⟨d, h3⟩, h4⟩ := hG.insts g J hJ
    refine ⟨h1, fun b hb => ?_, ?_, fun b hb => ?_⟩
    · obtain ⟨b', h5, h6, _⟩ := h2.block
      cases h5.symm.trans hb
      exact ⟨by rw [(h4 _ hb).1]; simp [DSkel.openInst], by rw [h6]; simp [DSkel.openInst]⟩
    · have e0 : liftForms (S.base.length - S.base.length) J.forms = J.forms := by rw [Nat.sub_self, liftForms_zero]
      have h5 := h2.instAt (qs := qs) hB hK hB hS hJ (by rw [e0]; exact (hS g J hJ).2)
      rw [e0] at h5
      have h6 := h3.inVars (qs := qs) hB hS hB (fun A hA => (h2.fixed A hA).1) ⟨Cxt.types (g + 1) J.group.own, rfl, fun x hx => by
        obtain ⟨bk, c4, c5⟩ := h2.length
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        rw [Cxt.types_get] at hi
        obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hi
        have hi' := (List.getElem?_eq_some_iff.mp hA).1
        refine ⟨g, i, .const (bk.types[i]'(c5 ▸ hi')).name J.levels, J, rfl, ?_, hJ⟩
        simp [DSkel.former, hJ, c4, List.getElem?_eq_getElem (c5.symm ▸ hi' : i < bk.types.length)]⟩
      refine ⟨(J.group.inVars ps ls S.base (g + 1) J.forms).own, d, ?_⟩
      rw [DSkel.locals_skel, DSkel.openInst_ctors]
      exact ⟨h5, h6⟩
    · exact (h4 b hb).2
  · have har : ∀ k n, S.arity Φ k = some n → (S.skel ps ls qs).arity Φ k = some n := by
      rintro ⟨g, s⟩ n h
      cases g with
      | zero =>
        obtain ⟨ix, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        have hsl : s < S.ctors.length := hl2 ▸ (List.getElem?_eq_some_iff.mp h1).1
        simp only [Skel.arity, DSkel.types_get', List.getElem?_eq_getElem hsl, Option.map_some, List.getD_eq_getElem?_getD, h1, Option.getD_some]
        simp [withLevels]
      | succ g =>
        obtain ⟨J, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        simp only [Skel.arity, DSkel.insts_get, h1, Option.map_some, Option.bind_some]
        exact h2
    intro g s c K hK' χ hχ
    have key {Γ φs} {C : DCtor} (hm : φs ∈ S.forms :: S.insts.map (·.forms)) (h : χ ∈ (C.inVars ps ls Γ ((formsAt φs s c).getD ([]))).forms) :
        χ.Arity ((S.skel ps ls qs).arity Φ) := by
      obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp h
      rw [DCtor.forms_get] at hf
      obtain ⟨ψ, h1, rfl⟩ := Option.map_eq_some_iff.mp hf
      cases h2 : formsAt φs s c with
      | none => rw [h2] at h1; simp at h1
      | some φ =>
        rw [h2] at h1
        obtain ⟨Φs, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
        exact DForm.Arity.inVars har (hG.arity φs hm Φs (List.mem_of_getElem? h3) φ (List.mem_of_getElem? h4) ψ (List.mem_of_getElem? h1))
    cases g with
    | zero =>
      rw [DSkel.canon_zero] at hK'
      obtain ⟨C, _, rfl⟩ := Option.map_eq_some_iff.mp hK'
      exact key List.mem_cons_self hχ
    | succ g =>
      rw [DSkel.canon_succ] at hK'
      obtain ⟨J, hJ, h⟩ := Option.bind_eq_some_iff.mp hK'
      obtain ⟨C, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact key (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_getElem? hJ))) hχ
  · intro s T hs he
    rw [DSkel.types_get'] at hs
    obtain ⟨Cs, hCs, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hsl := (List.getElem?_eq_some_iff.mp hCs).1
    have h2 := List.getElem?_eq_getElem (hl2 ▸ hsl : s < S.indices.length)
    obtain ⟨b1, b2, b3⟩ := hT.eta s Cs _ he hCs h2
    refine ⟨by simp [b1], by simp [List.getD_eq_getElem?_getD, h2, b2, withLevels, newVars], fun C' hC' => ?_⟩
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hC'
    rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hc
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨b4, b5⟩ := b3 c C hC
    have h1 := hctor hCs hC
    simp only [Function.comp_apply, Nat.zero_add]
    refine ⟨fun χ hχ => ?_, fun y hy => ?_⟩
    · obtain ⟨φ, a1, _⟩ := hf0.ctor s c C h1
      obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hχ
      rw [DCtor.forms_get, a1] at hf
      obtain ⟨ψ, h3, rfl⟩ := Option.map_eq_some_iff.mp hf
      rw [b4 φ a1 ψ (List.mem_of_getElem? h3)]; rfl
    · obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hy
      rw [withLevels_get] at hf
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hf
      have hfl : f < C.fields.length := by simpa using (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨l, c1, _⟩ := hT.fields s c C f _ h1 (List.getElem?_eq_getElem hfl)
      obtain ⟨us, c4, c5⟩ := Option.bind_eq_some_iff.mp c1
      rw [c4] at b5
      rw [c4, Option.getD_some, List.getD_eq_getElem?_getD, c5]
      exact fun {_} lv => b5 l (List.mem_of_getElem? c5) lv

end Soulgem
