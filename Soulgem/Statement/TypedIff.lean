import Soulgem.Statement.TypedBlock
import Soulgem.Theory.Gate.Holds

/-! `Short.Typed` and `File.Derived` say the same of every file. -/

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {Φ : Table} {E : Env ζ} {pl : Place} {C : Scope ζ} {f : File} {v : Version} {us : List Decl}

def line : Decl → Name × RawDecl
  | .axiom c _ => (c.name, .axiom c.params c.type)
  | .def c x .. => (c.name, .def c.params c.type x)
  | .opaque c .. => (c.name, .opaque c.params c.type)
  | .thm c .. => (c.name, .thm c.params c.type)
  | .quot .. => (`Quot, .quot)
  | .inductive ts cs rs => ((ts.head?.map (·.name)).getD .anonymous, .block ⟨ts, cs, rs⟩)

def value : Decl → Option Tree
  | .thm _ x _ | .opaque _ x .. => some x
  | _ => none

theorem declares_line (u : Decl) : (line u).2.declares (line u).1 = declares u := by
  cases u <;> simp [line, RawDecl.declares, declares, Decl.names, Decl.consts]

theorem Given.line {d u : Decl} (h : Given v d u) : d.Line v (line u).1 (line u).2 := by
  cases h with
  | «axiom» => exact .axiom
  | «def» => exact .def
  | «opaque» => exact .opaque
  | thm => exact .thm
  | quot h => exact .quot h
  | @block _ _ _ ts' _ _ h1 h2 h0 h3 h4 h5 =>
    cases ts' with
    | nil => exact absurd rfl h1
    | cons t ts' => exact .block h2 h0 h3 h4 h5 rfl

theorem Line.given {d : Decl} {c r} (h : d.Line v c r) : ∃ u, Given v d u ∧ Short.line u = (c, r) := by
  cases h with
  | «axiom» => exact ⟨_, .axiom, rfl⟩
  | «def» => exact ⟨_, .def, rfl⟩
  | «opaque» => exact ⟨_, .opaque, rfl⟩
  | thm => exact ⟨_, .thm, rfl⟩
  | quot h => exact ⟨_, .quot h, rfl⟩
  | @block ts cs rs b t h2 h0 h3 h4 h5 h1 =>
    refine ⟨_, .block (ts' := b.types) (fun h => by rw [h] at h1; cases h1) h2 h0 h3 h4 h5, ?_⟩
    simp [line, h1]

theorem own_name {d u : Decl} (h : Given v d u) : (line u).1 ∈ declares u := by
  rw [← declares_line]
  cases h with
  | quot => simp [quotUnit, line, RawDecl.declares, quotNames]
  | @block _ _ _ ts' _ _ h1 =>
    cases ts' with
    | nil => exact absurd rfl h1
    | cons t ts' => simp [line, RawDecl.declares, RawBlock.names]
  | _ => simp [line, RawDecl.declares]

theorem exists_map {α β : Type} {g : α → β} {P : α → Prop} : ∀ {l : List β}, (∀ x ∈ l, ∃ u, g u = x ∧ P u) →
    ∃ us : List α, us.map g = l ∧ ∀ u ∈ us, P u
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨u, rfl, h1⟩ := h x (.head _)
    obtain ⟨us, rfl, h2⟩ := exists_map fun x hx => h x (.tail _ hx)
    exact ⟨u :: us, rfl, List.forall_mem_cons.mpr ⟨h1, h2⟩⟩

theorem line_name {d : Decl} {c r} (h : d.Line v c r) (hr : r ≠ .quot) : c ∈ d.names := by
  cases h with
  | quot => exact absurd rfl hr
  | block h1 _ h2 _ _ h3 =>
    simp only [Decl.names, Decl.consts, List.map_append, List.mem_append, List.map_map]
    exact .inl (.inl (List.mem_map.mpr ⟨_, h2.mem_iff.mp (List.mem_of_head? h3), rfl⟩))
  | _ => simp [Decl.names, Decl.consts]

theorem units_of_holds (h : f.Holds Φ) : ∃ us, Units f Φ.version us ∧ Φ.lines = us.map line := by
  obtain ⟨us, h1, h2⟩ := exists_map (g := line) (P := fun u => ∃ d ∈ f.decls, d.isSafe ∧ Given Φ.version d u)
    (l := Φ.lines) fun ⟨c, r⟩ hx => by
      obtain ⟨d, h1, h2, h3⟩ := h.only c r hx
      obtain ⟨u, h4, h5⟩ := Line.given h3
      exact ⟨u, h5, d, h1, h2, h4⟩
  refine ⟨us, ⟨h.version, ⟨h.once, ?_⟩, fun d hd hs hn => ?_, h2⟩, h1.symm⟩
  · have := Φ.nodup
    rw [← h1, List.flatMap_map] at this
    simpa only [declares_line] using this
  · obtain ⟨c, r, h3, h4⟩ := h.all d hd hs hn
    rw [← h1] at h4
    obtain ⟨u, h5, h6⟩ := List.mem_map.mp h4
    refine ⟨u, h5, ?_⟩
    obtain ⟨d', h7, _, h8⟩ := h2 u h5
    have h9 := h8.line
    rw [h6] at h9
    by_cases hr : r = .quot
    · subst hr
      cases h3 with
      | quot h3 =>
        cases h8 with
        | quot => exact .quot h3
        | _ => cases congrArg Prod.snd h6
    · rwa [one_of_nodup h.once hd h7 (line_name h3 hr) (line_name h9 hr)]

def table (hU : Units f v us) : Table where
  version := v
  lines := us.map line
  nodup := by rw [List.flatMap_map]; simpa only [declares_line] using hU.once.2

theorem Units.holds (hU : Units f v us) : f.Holds (table hU) where
  version := hU.version
  once := hU.once.1
  all d hd hs hn := by
    obtain ⟨u, h1, h2⟩ := hU.all d hd hs hn
    exact ⟨_, _, h2.line, List.mem_map_of_mem h1⟩
  only c r h := by
    obtain ⟨u, h1, h2⟩ := List.mem_map.mp h
    obtain ⟨d, h3, h4, h5⟩ := hU.only u h1
    have := h5.line
    rw [h2] at this
    exact ⟨d, h3, h4, this⟩

section
variable (hU : Units f v us) (hl : Φ.lines = us.map line) (hv : Φ.version = v)
include hU hl hv

theorem unitHolds : f.Holds Φ := by
  obtain ⟨v', ls, h⟩ := Φ
  cases hl; cases hv
  exact hU.holds

omit hl hv in
theorem unit_inj {u w : Decl} (hu : u ∈ us) (hw : w ∈ us) (h : (line u).1 = (line w).1) : u = w := by
  obtain ⟨_, _, _, h1⟩ := hU.only u hu
  obtain ⟨_, _, _, h2⟩ := hU.only w hw
  exact one_of_nodup hU.once.2 hu hw (own_name h1) (h ▸ own_name h2)

theorem unit_decl {u : Decl} (hu : u ∈ us) : Φ.decl (line u).1 = some (line u).2 :=
  (unitHolds hU hl hv).decl_iff.mpr (hl ▸ List.mem_map_of_mem hu)

omit hU hv in
theorem unit_of_decl {c r} (h : Φ.decl c = some r) : ∃ u ∈ us, line u = (c, r) := by
  have := Φ.mem_of_decl h
  rw [hl] at this
  exact List.mem_map.mp this

omit hl hv in
theorem unit_value {u : Decl} (hu : u ∈ us) : f.proofs (line u).1 = value u := by
  obtain ⟨d, h1, h2, h3⟩ := hU.only u hu
  cases h : f.proofs (line u).1 with
  | some p =>
    obtain ⟨d₁, h4, h5⟩ := List.exists_of_findSome?_eq_some h
    have key (h6 : d₁.isSafe) (h7 : Given v d₁ d₁) (h8 : (line u).1 ∈ d₁.names) (h9 : ∀ w, Given v d₁ w → w = d₁)
        (h10 : declares d₁ = d₁.names) (h11 : value d₁ = some p) : some p = value u := by
      obtain ⟨w, h12, h13⟩ := hU.all d₁ h4 h6 (List.ne_nil_of_mem h8)
      obtain rfl := h9 w h13
      rw [one_of_nodup hU.once.2 hu h12 (own_name h3) (h10 ▸ h8), h11]
    unfold Decl.proof at h5
    split at h5
    · split at h5
      · next e =>
        cases h5
        exact key rfl .thm (by simp [Decl.names, Decl.consts, e]) (fun w h => by cases h; rfl) rfl rfl
      · cases h5
    · split at h5
      · next e =>
        cases h5
        exact key rfl .opaque (by simp [Decl.names, Decl.consts, e]) (fun w h => by cases h; rfl) rfl rfl
      · cases h5
    · cases h5
  | none =>
    have h4 := List.findSome?_eq_none_iff.mp h d h1
    cases h3 with
    | thm => simp [Decl.proof, line] at h4
    | @«opaque» c x u l =>
      cases u with
      | true => simp [Decl.isSafe] at h2
      | false => simp [Decl.proof, line] at h4
    | _ => rfl

theorem unit_ext {u : Decl} (hu : u ∈ us) (y : Name) : y ∈ ext Φ (line u).1 (f.proofs (line u).1) ↔
    (∃ n ∈ u.uses, Φ.home n = y) ∧ ((∃ b, (line u).2 = .block b) → y ≠ (line u).1) := by
  have tree (t : Tree) (y : Name) : y ∈ t.consts Φ ↔ ∃ n ∈ t.uses, Φ.home n = y :=
    ⟨fun h => Tree.consts_uses h, by rintro ⟨n, h, rfl⟩; exact Tree.uses_consts h⟩
  rw [unit_value hU hu]
  obtain ⟨d, _, _, h3⟩ := hU.only u hu
  simp only [ext, unit_decl hU hl hv hu]
  cases h3 with
  | «axiom» =>
    simp only [line, value, RawDecl.consts, Set.union_empty, tree, Decl.uses, Decl.consts]
    simp
  | quot =>
    simp only [line, value, RawDecl.consts, Set.union_empty, Decl.uses, Decl.consts, quotUnit]
    simp [Tree.uses, Set.mem_singleton_iff, eq_comm]
  | «def» | «opaque» | thm =>
    simp only [line, value, RawDecl.consts, Set.mem_union, tree, Decl.uses, Decl.consts]
    simp [or_and_right, exists_or]
  | block =>
    simp only [line, Set.mem_diff, RawDecl.consts, Set.mem_singleton_iff, RawDecl.block.injEq, exists_eq', true_implies]
    refine and_congr_left fun _ => ?_
    change (∃ A ∈ RawBlock.trees _, y ∈ A.consts Φ) ↔ _
    simp only [tree, RawBlock.trees, RawBlock.members, Decl.uses, Decl.consts, List.mem_append,
      List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨A, ⟨m, hm, rfl⟩ | ⟨R, hR, r, hr, rfl⟩, n, hn, h⟩
      · exact ⟨n, .inl ⟨m, hm, hn⟩, h⟩
      · exact ⟨n, .inr ⟨R, hR, r, hr, hn⟩, h⟩
    · rintro ⟨n, ⟨m, hm, hn⟩ | ⟨R, hR, r, hr, hn⟩, h⟩
      · exact ⟨_, .inl ⟨m, hm, rfl⟩, n, hn, h⟩
      · exact ⟨_, .inr ⟨R, hR, r, hr, rfl⟩, n, hn, h⟩

theorem home_iff {w : Decl} (hw : w ∈ us) (n : Name) : n ∈ declares w ↔ Φ.home n = (line w).1 := by
  have hd := unit_decl hU hl hv hw
  rw [← declares_line]
  refine ⟨Φ.home_of_declares hd, fun h => ?_⟩
  have := (unitHolds hU hl hv).mem_declares (n := n) (r := (line w).2) (by rw [h]; exact hd)
  rwa [h] at this

theorem closed_iff {S : List Decl} (hS : S ⊆ us) : Closed S ↔ ClosedSet Φ f.proofs (S.map fun u => (line u).1) := by
  constructor
  · intro h c hc y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨n, hn, rfl⟩, _⟩ := (unit_ext hU hl hv (hS hu) y).mp hy
    obtain ⟨w, hw, h1⟩ := h u hu n hn
    exact List.mem_map.mpr ⟨w, hw, ((home_iff hU hl hv (hS hw) n).mp h1).symm⟩
  · intro h u hu n hn
    by_cases h1 : (∃ b, (line u).2 = .block b) → Φ.home n ≠ (line u).1
    · obtain ⟨w, hw, h2⟩ := List.mem_map.mp
        (h _ (List.mem_map.mpr ⟨u, hu, rfl⟩) _ ((unit_ext hU hl hv (hS hu) _).mpr ⟨⟨n, hn, rfl⟩, h1⟩))
      exact ⟨w, hw, (home_iff hU hl hv (hS hw) n).mpr h2.symm⟩
    · exact ⟨u, hu, (home_iff hU hl hv (hS hu) n).mpr (Classical.not_not.mp fun h => h1 fun _ => h)⟩

end

end Soulgem.Short
