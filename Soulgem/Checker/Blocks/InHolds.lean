module

public import Soulgem.Checker.Blocks.InPlace

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

theorem Cxt.locs_role {r : Nat → Nat} (hr : Function.Injective r) {x : Nat × Tree} {ρ ρ' : RRole} (h : (x, ρ) ∈ Δ.locs ps ls r)
    (h' : (x, ρ') ∈ Δ.locs ps ls r) : ρ = ρ' := by
  obtain ⟨d, A, h1, rfl⟩ := locs_mem.mp h
  obtain ⟨d', A', h2, h3⟩ := locs_mem.mp h'
  obtain rfl := hr (congrArg Prod.fst h3)
  cases h1.symm.trans h2
  rfl

theorem DCtor.trees_fields {C : DCtor} {φ : List DForm} (h : φ.length = C.fields.length) (Δ : Cxt) :
    (Δ ++ Cxt.fields C φ C.fields.length : Cxt).trees = Δ.trees ++ C.fields := by
  have := DCtor.fields_trees h C.fields.length
  rw [List.take_length] at this
  rw [Cxt.trees, List.map_append]
  exact congrArg _ this

theorem DForm.Holds.inVars' {B : Blocks Φ} {r : Nat → Nat} {F F' : Nat → Nat → Option Tree} {opens opens' : Nat → List Tree → Prop}
    (hr : Function.Injective r) (hF : ∀ g s C, F g s = some C → F' g s = some (C.instL ps ls) ∧ ∀ i, ¬ C.reads i) {Δ₀ : Cxt}
    (ho : ∀ g Ds, opens g Ds → opens' g (Ds.map (·.inVars ps ls r Δ₀.trees))) {ψ : DForm} {Ε : Cxt} {t : Tree} {e : Nat} (he : Ε.length = e)
    (h : Cxt.Good Φ D (Δ₀ ++ Ε)) (ht : Cxt.Has Φ D (Δ₀ ++ Ε) t) (hh : ψ.Holds Φ D B ps ls F opens e (Δ₀ ++ Ε) t) :
    (ψ.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε))).Holds B D F' opens' (Cxt.locs ps ls r (Δ₀ ++ Ε)) (t.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε))) := by
  subst he
  exact DForm.Holds.inVars hr hF ho h ht hh

theorem DSkel.former_const {g s : Nat} {C} (h : S.former Φ g s = some C) : ∃ n us, C = .const n us := by
  obtain ⟨J, _, h1⟩ := Option.bind_eq_some_iff.mp h
  split at h1
  · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h1; exact ⟨_, _, rfl⟩
  · cases h1

theorem DSkel.base_role {x : Tree × RRole} (h : x ∈ S.base) : ∀ g s, x.2 ≠ .type (g + 1, s) := by
  intro g s e
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; cases e
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    rw [Cxt.types_get] at hi
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    cases e

theorem Cxt.role_append_left {Ε : Cxt} {i : Nat} (h : i < Ε.length) : Cxt.role (Δ ++ Ε) i = Ε.role i := by
  rw [role, List.reverse_append, List.getElem?_append_left (by simpa using h), role]

theorem Cxt.role_append_right {Ε : Cxt} {i : Nat} (h : Ε.length ≤ i) : Cxt.role (Δ ++ Ε) i = Δ.role (i - Ε.length) := by
  rw [role, List.reverse_append, List.getElem?_append_right (by simpa using h), role, List.length_reverse]

theorem Cxt.role_mem {i : Nat} {ρ} (h : Δ.role i = some ρ) : ∃ x ∈ Δ, x.2 = ρ := by
  obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, List.mem_reverse.mp (List.mem_of_getElem? h1), h2⟩

theorem DSkel.PlaceAt.close_params (hK : S.Known Φ Δ) (hB : S.base.Good Φ D) {g J Ds o}
    (h : S.PlaceAt Φ D ps ls Δ g J Ds o) (hJ : ∀ P ∈ J.params, P.atoms = ∅) : ∃ z, (S.skel ps ls qs).Closes Φ (Δ.locs ps ls (2 * ·)) z ∧
      List.Forall₂ (fun t P => EqF (theBlocks Φ) (t.swap z) P ∧ (S.skel ps ls qs).locals.Has (t.swap z))
        (Ds.map (·.inVars ps ls (2 * ·) Δ.trees)) (J.params.map (·.inVars ps ls (2 * ·) S.base.trees)) := by
  classical
  let good (x : Nat × Tree) (y : Tree) : Prop := ∃ g s C J, (x, RRole.type (g + 1, s)) ∈ Δ.locs ps ls (2 * ·) ∧ S.former Φ g s = some C ∧
    S.insts[g]? = some J ∧ y = (C.instL ps ls).apps (J.params.map (·.inVars ps ls (2 * ·) S.base.trees))
  let z (x : Nat × Tree) : Option Tree := if h : ∃ y, good x y then some h.choose else none
  have hz {x y} (h : good x y) : z x = some y := by
    have h1 : ∃ y, good x y := ⟨y, h⟩
    have h2 := h1.choose_spec
    simp only [z, dif_pos h1]
    obtain ⟨g, s, C, J, a1, a2, a3, a4⟩ := h
    obtain ⟨g', s', C', J', b1, b2, b3, b4⟩ := h2
    cases Cxt.locs_role double_inj a1 b1
    cases a2.symm.trans b2
    cases a3.symm.trans b3
    rw [b4, a4]
  have hn {x ρ} (h : (x, ρ) ∈ Δ.locs ps ls (2 * ·)) (h' : ∀ g s, ρ ≠ .type (g + 1, s)) : z x = none := by
    refine dif_neg ?_
    rintro ⟨_, g, s, _, _, a1, _⟩
    exact h' g s (Cxt.locs_role double_inj h a1)
  obtain ⟨Ε, rfl, hΕ⟩ := hK
  have hrole {i : Nat} {ρ} (hi : Cxt.role (S.base ++ Ε) i = some ρ) (hil : i < Ε.length) :
      ∃ g s C J, ρ = .type (g + 1, s) ∧ S.former Φ g s = some C ∧ S.insts[g]? = some J := by
    rw [Cxt.role_append_left hil] at hi
    obtain ⟨x, h1, rfl⟩ := Cxt.role_mem hi
    exact hΕ x h1
  refine ⟨z, fun x ρ hx => ?_, ?_⟩
  · obtain ⟨d, A, h1, _⟩ := Cxt.locs_mem.mp hx
    rcases List.mem_append.mp (List.mem_of_getElem? h1) with h2 | h2
    · have h3 := DSkel.base_role h2
      have h4 := hn hx h3
      split
      · next g s => exact absurd rfl (h3 g s)
      · exact h4
    · obtain ⟨g, s, C, J, h3, h4, h5⟩ := hΕ _ h2
      cases h3
      exact ⟨_, _, (DSkel.former_skel h4).1, by rw [DSkel.insts_get, h5]; rfl, hz ⟨g, s, C, J, hx, h4, h5, rfl⟩⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (List.forall₂_iff_get.mp h.params).elim fun hl hp => List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 => ?_⟩
    have hD := h.has _ (List.get_mem Ds ⟨i, h1⟩)
    obtain ⟨u, h3, h4, h5⟩ := hp i h1 h2
    have hP := hJ _ (List.get_mem J.params ⟨i, h2⟩)
    generalize Ds.get ⟨i, h1⟩ = t at *
    generalize J.params.get ⟨i, h2⟩ = P at *
    have key : Spelt ((t.inVars ps ls (2 * ·) (Cxt.trees (S.base ++ Ε))).swap z) (u.inVars ps ls (2 * ·) S.base.trees) := by
      have h6 := Spelt.close h3 (atomAt (cxtVars ps ls (2 * ·) S.base.trees)) 0
      rw [Tree.put_instL, Tree.close_put (Tree.closed_atomAt _)] at h6
      rw [Tree.inVars, Tree.within, Tree.swap_close _ (Tree.atoms_instL _ _ _ hD.atoms)]
      refine Eq.subst (motive := fun x => Spelt x _) (Tree.close_congr _ _ fun j hj => ?_) h6
      rw [Nat.zero_add, Tree.reads_instL] at hj
      obtain ⟨ρ, hρ⟩ := Cxt.role_some (hD.reads j hj)
      obtain ⟨x, h7, h8⟩ := Cxt.atomAt_role (ps := ps) (ls := ls) (r := (2 * ·)) hρ
      rw [h8]
      by_cases hjl : j < Ε.length
      · obtain ⟨g, s, C, J', rfl, h9, h10⟩ := hrole hρ hjl
        have h11 : swapAt z x = (C.instL ps ls).apps (J'.params.map (·.inVars ps ls (2 * ·) S.base.trees)) := by
          rw [swapAt, hz ⟨g, s, C, J', h7, h9, h10, rfl⟩]; rfl
        refine Eq.trans ?_ h11.symm
        have h12 : S.closer Φ (S.base ++ Ε) j = C.apps J'.params := by simp only [DSkel.closer, hρ, h9, h10]
        have h13 := Tree.inVars_apps (ps := ps) (ls := ls) (r := (2 * ·)) S.base.trees J'.params C
        rw [Tree.inVars_closed (DSkel.former_skel (ps := ps) (ls := ls) (qs := qs) h9).2] at h13
        rw [h12]; exact h13
      · have h9 : S.base.role (j - Ε.length) = some ρ := by rwa [Cxt.role_append_right (by omega)] at hρ
        obtain ⟨y, h10, rfl⟩ := Cxt.role_mem h9
        have h11 := DSkel.base_role h10
        have h12 : swapAt z x = .atom x.1 x.2 := by rw [swapAt, hn h7 h11]; rfl
        refine Eq.trans ?_ h12.symm
        have h13 : S.closer Φ (S.base ++ Ε) j = .bvar (j - Ε.length) := by
          simp only [DSkel.closer, hρ]
          split
          · next g s h => exact absurd (Option.some.inj h) (h11 g s)
          · congr 1; rw [List.length_append]; omega
        have h14 := Tree.inVars_lift (ps := ps) (ls := ls) (r := (2 * ·)) S.base.trees Ε.trees (.bvar (j - Ε.length))
        rw [h13, ← h8]
        refine h14.symm.trans ?_
        have e1 : (Tree.bvar (j - Ε.length)).lift Ε.trees.length 0 = .bvar j := by
          simp [Tree.lift, Cxt.trees]; omega
        rw [e1, show S.base.trees ++ Ε.trees = Cxt.trees (S.base ++ Ε) by simp [Cxt.trees]]
        rfl
    refine ⟨key.eqF ?_, ?_⟩
    · rcases h5 with rfl | h5
      · exact fun w _ _ a b A C ha hb hA _ => by cases ha.symm.trans hb; exact hA
      · exact EqIn.inVars hB.scoped h4.atoms hP h5
    · rw [DSkel.locals_skel]
      intro y hy
      exact hB.has h4 y (key.atoms_eq ▸ hy)

theorem opened_ctor {o : DGroup} {g s c : Nat} {φs} {C A} (hΔ : Δ.Good Φ D) (hf : Fine Φ D Δ (g + 1) o φs) (hC : o.ctor s c = some C)
    (hA : o.own[s]? = some A) : ∃ C' x, (o.inVars ps ls Δ (g + 1) φs).ctor s c = some C' ∧ (o.inVars ps ls Δ (g + 1) φs).own[s]? = some x ∧
      OpensTo ((C.fields.foldr .pi ((Tree.bvar (C.fields.length + (o.own.length - 1 - s))).apps C.targets)).inVars ps ls (2 * ·)
        (Δ ++ Cxt.types (g + 1) o.own).trees) C'.fields.reverse ((Tree.atom x.1 x.2).apps C'.targets) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hf.ctor s c C hC
  have hs := (List.getElem?_eq_some_iff.mp hA).1
  obtain ⟨x, h6, h7⟩ := ownVar (ps := ps) (ls := ls) Δ (g + 1) (own := o.own) (i := o.own.length - 1 - s) (by omega)
  rw [show o.own.length - 1 - (o.own.length - 1 - s) = s by omega] at h6
  refine ⟨_, x, by rw [DGroup.ctor_inVars, hC]; rfl, h6, ?_⟩
  have ht : (Δ ++ Cxt.types (g + 1) o.own ++ Cxt.fields C φ C.fields.length : Cxt).trees = (Δ ++ Cxt.types (g + 1) o.own).trees ++ C.fields :=
    DCtor.trees_fields h2 _
  have h8 := h4.scoped
  rw [ht] at h8
  have h9 := opens_vars (ps := ps) (ls := ls) double_inj h8 (u := (Tree.bvar (C.fields.length + (o.own.length - 1 - s))).apps C.targets)
    (Set.eq_empty_of_forall_notMem fun y hy => by
      rw [Tree.atoms_apps] at hy
      rcases hy with hy | ⟨t, ht, hy⟩
      · exact hy
      · rw [(h5 t ht).atoms] at hy; exact hy)
  have h10 := Tree.inVars_lift (ps := ps) (ls := ls) (r := (2 * ·)) (Δ ++ Cxt.types (g + 1) o.own).trees C.fields (.bvar (o.own.length - 1 - s))
  rw [show (Tree.bvar (o.own.length - 1 - s)).lift C.fields.length 0 = .bvar (C.fields.length + (o.own.length - 1 - s)) by
    simp [Tree.lift, Nat.add_comm]] at h10
  rw [Tree.inVars_apps, h10, show (Tree.bvar (o.own.length - 1 - s)).inVars ps ls (2 * ·) (Δ ++ Cxt.types (g + 1) o.own).trees = _ from h7] at h9
  exact h9

def Listed (Φ : Table) (D : Set Name) (ps : List Name) (ls : List RawLevel) (S : DSkel) : Prop :=
  ∀ (g : Nat) J, S.insts[g]? = some J → S.PlaceAt Φ D ps ls S.base g J J.params J.group ∧ Fine Φ D S.base (g + 1) J.group J.forms

theorem DSkel.PlaceAt.length {g : Nat} {J : DInst} {Ds : List Tree} {o : DGroup} (h : S.PlaceAt Φ D ps ls Δ g J Ds o) : ∃ b, Φ.decl J.head = some (.block b) ∧ b.types.length = o.own.length :=
  have ⟨b, h1, _, h2, _⟩ := h.block; ⟨b, h1, h2⟩

theorem DSkel.PlaceAt.instAt (hΔ : Δ.Good Φ D) (hK : S.Known Φ Δ) (hB : S.base.Good Φ D) (hS : Listed Φ D ps ls S) {g J Ds o}
    (hJ : S.insts[g]? = some J) (h : S.PlaceAt Φ D ps ls Δ g J Ds o)
    (hf : Fine Φ D Δ (g + 1) o (liftForms (Δ.length - S.base.length) J.forms)) :
    (S.skel ps ls qs).InstAt Φ D (Δ.locs ps ls (2 * ·)) g (S.openInst ps ls g J) (Ds.map (·.inVars ps ls (2 * ·) Δ.trees))
      (o.inVars ps ls Δ (g + 1) (liftForms (Δ.length - S.base.length) J.forms)) where
  block := by
    obtain ⟨b, T, h1, h2, h3, h4, _, h5⟩ := h.openAt hΔ
    refine ⟨b, T, h1, h2, h3, h4.symm, fun s c t ht => ?_⟩
    obtain ⟨C, A, h6, h7, rfl⟩ := h5 s c t ht
    exact opened_ctor hΔ hf h6 h7
  typed := by
    obtain ⟨s, C, h1, h2⟩ := h.typed
    obtain ⟨n, us, rfl⟩ := DSkel.former_const h1
    refine ⟨s, _, (DSkel.former_skel h1).1, ?_⟩
    have h3 := TypedIn.inVars (r := (2 * ·)) hΔ.scoped (t := (Tree.const n us).apps Ds) (Set.eq_empty_of_forall_notMem fun y hy => by
      rw [Tree.atoms_apps] at hy
      rcases hy with hy | ⟨t, ht, hy⟩
      · exact hy
      · rw [(h.has t ht).atoms] at hy; exact hy) h2
    rwa [Tree.inVars_apps] at h3
  has t ht := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hΔ.has (h.has a ha)
  consts t ht := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hΔ.consts (h.has a ha)
  params := h.close_params hK hB fun P hP => ((hS g J hJ).1.has P hP).atoms
  fixed x hx := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have hi' : i < o.own.length := by simpa [DGroup.inVars, Cxt.trees] using (List.getElem?_eq_some_iff.mp hi).1
    have h1 := List.getElem?_eq_getElem hi'
    cases hi.symm.trans (Cxt.own_get h1)
    have h2 := h.fixed _ (List.mem_of_getElem? h1)
    exact hΔ.over h2.1 h2.2
  ext := by
    have h1 := (hΔ.types (g := g + 1) fun A hA => (h.fixed A hA).1).scoped
    rw [show (Δ ++ Cxt.types (g + 1) o.own : Cxt).trees = Δ.trees ++ (Cxt.types (g + 1) o.own).trees by simp [Cxt.trees]] at h1
    exact extends_vars double_inj h1 (Cxt.locs_fst Δ) (typesOf_fst _ _)
  forms s c K C hK' hC := by
    rw [DSkel.canon_succ, hJ, Option.bind_some] at hK'
    obtain ⟨K₀, h1, rfl⟩ := Option.map_eq_some_iff.mp hK'
    rw [DGroup.ctor_inVars] at hC
    obtain ⟨C₀, h2, rfl⟩ := Option.map_eq_some_iff.mp hC
    obtain ⟨hP, hfJ⟩ := hS g J hJ
    obtain ⟨φ, a1, a2, a3, _⟩ := hfJ.ctor s c K₀ h1
    obtain ⟨φ', b1, b2, _, b4, _⟩ := hf.ctor s c C₀ h2
    have e1 := b1
    rw [formsAt_lift, a1] at e1
    cases e1
    rw [a1, b1]
    obtain ⟨b, h3, h4⟩ := hP.length
    obtain ⟨b', h3', h4'⟩ := h.length
    cases h3.symm.trans h3'
    have hle : S.base.length ≤ Δ.length := by obtain ⟨Ε, rfl, _⟩ := hK; simp
    refine Renames.of (Φ := Φ) (D := D) (P := S.paramCxt) (DSkel.params_fst (qs := qs)) (DSkel.Known.over (Φ := Φ) ⟨[], by simp, by simp⟩ _ _) (hK.over _ _) ?_ a2
      (by simpa using b2) ?_ a3
    · simp only [List.length_append, Cxt.types_length]; omega
    · have h8 := b4.scoped
      have ht : (Δ ++ Cxt.types (g + 1) o.own ++ Cxt.fields C₀ (φ.zipIdx.map fun x => x.1.lift (Δ.length - S.base.length) x.2) C₀.fields.length : Cxt).trees =
          (Δ ++ Cxt.types (g + 1) o.own).trees ++ C₀.fields :=
        DCtor.trees_fields b2 _
      rwa [ht] at h8

theorem DSkel.Holds.inVars (hB : S.base.Good Φ D) (hS : Listed Φ D ps ls S) : ∀ {depth : Nat} {Δ : Cxt} {g : Nat} {o : DGroup} {φs},
    S.Holds Φ D ps ls depth Δ g o φs → Δ.Good Φ D → (∀ A ∈ o.own, Δ.Has Φ D A) → S.Known Φ (Δ ++ Cxt.types g o.own) →
      (S.skel ps ls qs).GHolds Φ D depth (Δ.locs ps ls (2 * ·)) g (o.inVars ps ls Δ g φs)
  | 0, _, _, _, _, h, _, _, _ => h.elim
  | depth + 1, Δ, g, o, φs, h, hΔ, ho, hK => by
    intro s c C' hC'
    rw [DGroup.ctor_inVars] at hC'
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hC'
    have hfine := h.fine hΔ ho
    obtain ⟨φ, h1, h2, h3, h4⟩ := h s c C hC
    obtain ⟨φ', h1', _, _, h5, _⟩ := hfine.ctor s c C hC
    cases h1.symm.trans h1'
    have eF : formsAt φs s c = some φ := h1
    rw [eF, Option.getD_some]
    have hΔ' := hΔ.types (g := g) ho
    have eL : typesOf g (o.inVars ps ls Δ g φs).own ++ Δ.locs ps ls (2 * ·) = Cxt.locs ps ls (2 * ·) (Δ ++ Cxt.types g o.own) := Cxt.locs_types Δ g o.own
    rw [eL]
    have hfl : (C.inVars ps ls (Δ ++ Cxt.types g o.own).trees φ).forms.length = (C.inVars ps ls (Δ ++ Cxt.types g o.own).trees φ).fields.length := by
      simp [h2]
    have ht : (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length : Cxt).trees = (Δ ++ Cxt.types g o.own).trees ++ C.fields :=
      DCtor.trees_fields h2 _
    have h6 := h5.scoped
    rw [ht] at h6
    refine ⟨hfl, extends_vars double_inj h6 (Cxt.locs_fst _) ?_, fun f x φ' hx hφ' => ?_, fun t' ht' => ?_⟩
    · rw [locals_fst hfl, List.take_length]; rfl
    · rw [DCtor.forms_get] at hφ'
      obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp hφ'
      have hf := (List.getElem?_eq_some_iff.mp hψ).1
      have a1 := List.getElem?_eq_getElem (h2 ▸ hf : f < C.fields.length)
      cases hx.symm.trans (newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) (Δ ++ Cxt.types g o.own).trees C.fields a1)
      obtain ⟨b1, b2⟩ := h3 f _ ψ a1 hψ
      have hlf : (Cxt.fields C φ f).length = f := by rw [DCtor.fields_length h2]; omega
      have eT : (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f : Cxt).trees = (Δ ++ Cxt.types g o.own).trees ++ C.fields.take f := by
        rw [← DCtor.fields_trees h2 f]; simp [Cxt.trees]
      have hlen : (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f : Cxt).length = (Δ ++ Cxt.types g o.own).trees.length + f := by
        rw [List.length_append, hlf]; simp [Cxt.trees]
      have hg : Cxt.Good Φ D (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f) := by
        have := h5.take ((Δ ++ Cxt.types g o.own).length + f)
        rwa [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, DCtor.fields_take (by omega)] at this
      rw [DCtor.locals_inVars h2]
      have := DForm.Holds.inVars' (B := theBlocks Φ) (F' := (S.skel ps ls qs).former Φ) (opens' := fun g' Ds => ∃ J o', (S.skel ps ls qs).insts[g']? = some J ∧
          (S.skel ps ls qs).InstAt Φ D (Cxt.locs ps ls (2 * ·) (Δ ++ Cxt.types g o.own)) g' J Ds o' ∧
          (S.skel ps ls qs).GHolds Φ D depth (Cxt.locs ps ls (2 * ·) (Δ ++ Cxt.types g o.own)) (g' + 1) o')
        (split_inj ((Δ ++ Cxt.types g o.own).trees.length + f)) (fun g s C h => DSkel.former_skel h) ?_ hlf hg b1 b2
      · rw [Cxt.locs_congr (r' := (2 * ·)) fun d hd => split_lt (by omega),
          Tree.inVars_congr (r' := (2 * ·)) fun d hd => split_lt (by rw [← hlen]; simpa [Cxt.trees] using hd)] at this
        rw [eT] at this
        exact this
      · rintro g' Ds ⟨J, o', c1, c2, c3⟩
        obtain ⟨bk, c4, c5⟩ := c2.length
        have hK' : S.Known Φ (Δ ++ Cxt.types g o.own ++ Cxt.types (g' + 1) o'.own) := by
          obtain ⟨Ε, e, hΕ⟩ := hK
          refine ⟨Ε ++ Cxt.types (g' + 1) o'.own, by rw [e, List.append_assoc], fun x hx => ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact hΕ x hx
          · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
            rw [Cxt.types_get] at hi
            obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hi
            have hi' := (List.getElem?_eq_some_iff.mp hA).1
            refine ⟨g', i, .const (bk.types[i]'(c5 ▸ hi')).name J.levels, J, rfl, ?_, c1⟩
            simp [DSkel.former, c1, c4, List.getElem?_eq_getElem (c5.symm ▸ hi' : i < bk.types.length)]
        have ho' : ∀ A ∈ o'.own, Cxt.Has Φ D (Δ ++ Cxt.types g o.own) A := fun A hA => (c2.fixed A hA).1
        have eN : Δ.length + o.own.length - S.base.length = (Δ ++ Cxt.types g o.own).length - S.base.length := by simp
        have c3' : S.Holds Φ D ps ls depth (Δ ++ Cxt.types g o.own) (g' + 1) o' (liftForms ((Δ ++ Cxt.types g o.own).length - S.base.length) J.forms) := by
          rw [← eN]; exact c3
        have eD : Ds.map (·.inVars ps ls (evenOdd ((Δ ++ Cxt.types g o.own).trees.length + f)) (Δ ++ Cxt.types g o.own).trees) =
            Ds.map (·.inVars ps ls (2 * ·) (Δ ++ Cxt.types g o.own).trees) :=
          List.map_congr_left fun D _ => Tree.inVars_congr (fun d hd => split_lt (by omega)) D
        rw [eD]
        exact ⟨_, _, by rw [DSkel.insts_get, c1]; rfl, c2.instAt hΔ' hK hB hS c1 (c3'.fine hΔ' ho'), DSkel.Holds.inVars hB hS c3' hΔ' ho' hK'⟩
    · obtain ⟨t, ht1, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨b1, b2⟩ := h4 t ht1
      rw [show (C.inVars ps ls (Δ ++ Cxt.types g o.own).trees φ).fields.length = C.fields.length by simp, DCtor.locals_inVars h2]
      have := h5.over (ps := ps) (ls := ls) (r := (2 * ·)) b1 b2
      rwa [ht] at this

end Soulgem
