import Soulgem.Theory.Blocks.ThreeRose

/-! The sample file is checked: each of its records has an entry over every environment that has what it needs. -/

namespace Soulgem.Three

open Metalean

noncomputable abbrev B : Blocks table := theBlocks table

theorem entry_of {ζ : Sigs} {E : Env ζ} {pl c b x} (hl : b.LevelsOK) (h : B.entry E pl c b = some x) :
    trEntry B E pl c (.block b) = some ⟨_, .inductive x.2⟩ := by
  simp only [trEntry, ite_eq_left hl, h, Option.map_some]

theorem builds_length {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) :
    ∃ S ⊆ table.safe, S.Nodup ∧ ζ.length = S.length ∧ ∀ c, (pl c).isSome ↔ c ∈ S := by
  classical
  induction h with
  | nil => exact ⟨[], by simp, .nil, rfl, by simp⟩
  | @snoc ζ E pl c d _ _ _ hn hd _ _ ih =>
    obtain ⟨S, h1, hS, h2, h3⟩ := ih
    have hc : c ∉ S := fun h => by simpa [hn] using (h3 c).mpr h
    refine ⟨c :: S, List.cons_subset.mpr ⟨Table.mem_safe.mpr ⟨d, table.mem_of_decl hd⟩, h1⟩, List.nodup_cons.mpr ⟨hc, hS⟩, ?_, fun a => ?_⟩
    · exact congrArg (· + 1) h2
    · by_cases h : a = c
      · subst h; simp
      · simp [h, h3]

theorem builds_le {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) : ζ.length ≤ 3 := by
  obtain ⟨S, h1, hS, h2, _⟩ := builds_length h
  exact h2 ▸ (hS.length_le_of_subset h1).trans (by decide +kernel)

theorem builds_short {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) : Short E := by
  have hl := builds_le h
  cases h with
  | nil => exact .nil
  | snoc h => cases h with
    | nil => exact .one _
    | snoc h => cases h with
      | nil => exact .two _ _
      | snoc h => cases h with
        | nil => exact .three _ _ _
        | snoc h => simp [Sigs.length] at hl

theorem builds_types {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) : HasTypes ζ := by
  induction h with
  | nil => exact fun _ η => nomatch η.valid
  | @snoc ζ E pl c d sig e _ _ hd he _ ih =>
    rintro ι ⟨p, hv⟩
    cases hv with
    | there hv => exact ih ι ⟨p, hv⟩
    | here =>
      have := table.mem_of_decl hd
      obtain ⟨b, rfl⟩ : ∃ b, d = .block b := by
        simp only [table, lines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
        rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩
      simp only [trEntry] at he
      split at he
      · obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp he
        cases h2
        have hr := (theBlocks_entry h1).1
        have h0 := hr.head
        rw [← hr.at_.shape.types]
        cases ht : b.types with
        | nil => simp [ht] at h0
        | cons => simp
      · cases he

theorem list_block {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) {d sig} {e : Entry ζ sig}
    (hd : table.decl `Three.List = some d) (he : trEntry B E pl `Three.List d = some ⟨sig, e⟩) :
    ∃ φ : ListForms ζ, (⟨sig, e⟩ : Σ s, Entry ζ s) = ⟨_, .inductive (listI φ)⟩ := by
  obtain rfl : _ = d := Option.some.inj ((show _ = some _ by krfl : some (RawDecl.block listRaw) = _).trans hd)
  simp only [trEntry] at he
  split at he
  · obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨φ, rfl⟩ := list_entry h.envWF (builds_short h) (builds_types h) h1
    exact ⟨φ, h2.symm⟩
  · cases he

theorem list_placed {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Builds B E pl) {i} (hi : pl `Three.List = some i) :
    ∃ η : Head ζ (.inductive listSig), ListAt E η ∧ η.position = i := by
  have hl := builds_le h
  cases h with
  | nil => cases hi
  | @snoc _ _ _ c _ _ _ h _ hd he =>
    by_cases hc : c = `Three.List
    · subst hc
      obtain ⟨φ, h4⟩ := list_block h hd he
      cases h4
      rw [Function.update_self] at hi
      refine ⟨.here, ?_, by rw [← Option.some.inj hi, Env.size_eq]; rfl⟩
      cases builds_short h with
      | nil => exact .last₁ _
      | one => exact .last₂ _ _
      | two => exact .last₃ _ _ _
      | three => simp [Sigs.length] at hl
    · rw [Function.update_of_ne (Ne.symm hc)] at hi
      cases h with
      | nil => cases hi
      | @snoc _ _ _ c2 _ _ _ h _ hd2 he2 =>
        by_cases hc : c2 = `Three.List
        · subst hc
          obtain ⟨φ, h4⟩ := list_block h hd2 he2
          cases h4
          rw [Function.update_self] at hi
          refine ⟨.there .here, ?_, by rw [← Option.some.inj hi, Env.size_eq]; rfl⟩
          cases builds_short h with
          | nil => exact .mid₂ _ _
          | one => exact .mid₃ _ _ _
          | two => simp [Sigs.length] at hl
          | three => simp [Sigs.length] at hl
        · rw [Function.update_of_ne (Ne.symm hc)] at hi
          cases h with
          | nil => cases hi
          | @snoc _ _ _ c3 _ _ _ h _ hd3 he3 =>
            by_cases hc : c3 = `Three.List
            · subst hc
              obtain ⟨φ, h4⟩ := list_block h hd3 he3
              cases h4
              rw [Function.update_self] at hi
              refine ⟨.there (.there .here), ?_, by rw [← Option.some.inj hi, Env.size_eq]; rfl⟩
              cases builds_short h with
              | nil => exact .first₃ _ _ _
              | one => simp [Sigs.length] at hl
              | two => simp [Sigs.length] at hl
              | three => simp [Sigs.length] at hl
            · rw [Function.update_of_ne (Ne.symm hc)] at hi
              cases h with
              | nil => cases hi
              | snoc => simp [Sigs.length] at hl

theorem list_checked : Checked B `Three.List none := fun E pl h _ _ => by
  obtain ⟨x, h1, _, h3⟩ := theBlocks_some (list_reads (pl := pl) h.envWF (builds_short h)) (list_wf E)
  exact ⟨.block listRaw, _, _, by krfl, entry_of (by unfold RawBlock.LevelsOK; decide +kernel) h1, .inductive h3, trivial⟩

theorem tree_checked : Checked B `Three.Tree none := fun E pl h _ _ => by
  obtain ⟨x, h1, _, h3⟩ := theBlocks_some (tree_reads (pl := pl) h.envWF (builds_short h)) (tree_wf E)
  exact ⟨.block treeRaw, _, _, by krfl, entry_of (by unfold RawBlock.LevelsOK; decide +kernel) h1, .inductive h3, trivial⟩

theorem list_ext : `Three.List ∈ ext table `Three.Rose none := by
  have hd : table.decl `Three.Rose = some (.block roseRaw) := by krfl
  have hh : `Three.List = table.home `Three.List := by krfl
  simp only [ext, hd]
  exact ⟨⟨roseRaw.ctors[0].type, by simp [RawBlock.trees, RawBlock.members, roseRaw],
    .inr (.inr (.inl (.inl hh)))⟩, by simp⟩

theorem rose_checked : Checked B `Three.Rose none := fun E pl h _ hx => by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hx _ list_ext)
  obtain ⟨η, h1, h2⟩ := list_placed h hi
  have hp := hi.trans (congrArg some h2.symm)
  obtain ⟨x, h1, _, h3⟩ := theBlocks_some (rose_reads h.envWF h1 hp) (rose_wf h1.isList.choose_spec h.envWF)
  exact ⟨.block roseRaw, _, _, by krfl, entry_of (by unfold RawBlock.LevelsOK; decide +kernel) h1, .inductive h3, trivial⟩

theorem checked {pf : Name → Option Tree} (hp : ∀ c ∈ table.safe, pf c = none) : AllChecked B pf := by
  have list_only : ∀ a ∈ ext table `Three.Rose none, a = `Three.List := by
    intro a ha
    have hw := list_wf (.nil : Env .nil)
    obtain ⟨x, h1, _, h3⟩ := theBlocks_some (Φ := table) (list_reads (pl := fun _ => none) .nil .nil) hw
    have hb : Builds B _ _ := .snoc .nil rfl (d := .block listRaw) (by krfl)
      (entry_of (by unfold RawBlock.LevelsOK; decide +kernel) h1) (.inductive h3)
    obtain ⟨φ, rfl⟩ := list_entry .nil .nil (fun _ η => nomatch η.valid) h1
    have hr := rose_reads hb.envWF (.last₁ φ) (pl := Function.update (fun _ => none) `Three.List (some Env.nil.size)) rfl
    obtain ⟨y, h4, _⟩ := theBlocks_some hr (rose_wf (ListAt.last₁ φ).isList.choose_spec hb.envWF)
    have hd : table.decl `Three.Rose = some (.block roseRaw) := by krfl
    simp only [ext, hd] at ha
    have := theBlocks_lawful.entry_consts _ _ _ _ _ h4 a ha.1 ha.2
    by_contra hn
    simp [Function.update_of_ne hn] at this
  have none_of : ∀ c b, table.decl c = some (.block b) → Checked B c none → (c = `Three.List ∨ c = `Three.Tree) →
      ∀ a ∈ ext table c none, False := by
    intro c b hd _ hc a ha
    have key : ∃ x, B.entry .nil (fun _ => none) c b = some x := by
      rcases hc with rfl | rfl
      · obtain rfl : _ = b := RawDecl.block.inj (Option.some.inj ((show _ = some _ by krfl : some (RawDecl.block listRaw) = _).trans hd))
        exact (theBlocks_some (list_reads .nil .nil) (list_wf _)).imp fun _ h => h.1
      · obtain rfl : _ = b := RawDecl.block.inj (Option.some.inj ((show _ = some _ by krfl : some (RawDecl.block treeRaw) = _).trans hd))
        exact (theBlocks_some (tree_reads .nil .nil) (tree_wf _)).imp fun _ h => h.1
    obtain ⟨x, hx⟩ := key
    simp only [ext, hd] at ha
    have := theBlocks_lawful.entry_consts _ _ _ _ _ hx a ha.1 ha.2
    simp at this
  refine ⟨fun c => if c = `Three.Rose then 1 else 0, fun c hc => ?_⟩
  rw [hp c hc]
  obtain ⟨d, hd⟩ := Table.mem_safe.mp hc
  simp only [table, lines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨list_checked, fun a ha => (none_of _ listRaw (by krfl) list_checked (.inl rfl) a ha).elim⟩
  · exact ⟨tree_checked, fun a ha => (none_of _ treeRaw (by krfl) tree_checked (.inr rfl) a ha).elim⟩
  · refine ⟨rose_checked, fun a ha => ?_⟩
    rw [list_only a ha]
    exact ⟨Table.mem_safe.mpr ⟨.block listRaw, .head _⟩, by decide⟩

theorem laws : B.Laws := (checked fun _ _ => rfl : AllChecked B fun _ => none).laws

end Soulgem.Three
