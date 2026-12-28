module

public import Soulgem.Theory.Gate.Single

/-! The record that holds a constant of a file: that of the first constant of its declaration. -/

@[expose] public section

namespace Soulgem.Passed

open File (standardAxioms)

variable {f : File} {Φ : Table} (hP : Passed f Φ)
include hP

theorem first_line {d : Decl} (hd : d ∈ f.decls) {i : Info} (hi : (true, i) ∈ d.infos) :
    ∃ q r, (q, r) ∈ Φ.lines ∧ i.name ∈ r.declares q ∧
      ((∃ c k, i = .quot c k) ∧ q = `Quot ∧ r = .quot ∨ (∀ c k, i ≠ .quot c k) ∧ r ≠ .quot ∧ ∃ y, d.infos.head? = some y ∧ y.2.name = q) := by
  have hs : i ∈ f.safe := File.mem_safe.mpr (List.mem_flatMap.mpr ⟨d, hd, hi⟩)
  by_cases hb : i.inBlock
  · obtain ⟨⟨q, r⟩, h1, h2⟩ := List.mem_flatMap.mp (hP.stray i (List.mem_filter.mpr ⟨hs, hb⟩))
    cases r <;> simp only [List.not_mem_nil] at h2
    rename_i b
    have h2 : i.name ∈ (RawDecl.block b).declares q := by
      obtain ⟨m, hm, hn⟩ := List.mem_map.mp h2
      have h3 := (hP.block h1).2.2.2
      simp only [RawBlock.members, List.mem_append, List.mem_map] at hm
      rw [← hn]
      simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
      rcases hm with (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) | ⟨t, h, rfl⟩
      · exact .inl (.inl ⟨t, h, rfl⟩)
      · exact .inl (.inr ⟨t, h, rfl⟩)
      · simpa only [RawBlock.names, List.mem_append, List.mem_map] using (h3 t h).2
    refine ⟨q, _, h1, h2, .inr ⟨fun c k e => ?_, nofun, ?_⟩⟩
    · rw [e] at hb; cases hb
    obtain ⟨t, ht, h3, h4, -⟩ := hP.block_line h1
    obtain ⟨d', hd', h5⟩ := List.mem_flatMap.mp (File.mem_safe.mp ht)
    obtain ⟨d'', hd'', -, h6, -⟩ := hP.line_decl h1 nofun
    have same {x : Bool × Info} (hx : x.2.name ∈ (RawDecl.block b).declares q) {e} (he : e ∈ f.decls) (hxe : x ∈ e.infos) :
        e = d'' := by
      obtain ⟨c, hc, h⟩ := List.mem_map.mp (h6 _ hx)
      have : x.2.name ∈ d''.infos.map (·.2.name) := by
        rw [Decl.infos_consts]; exact List.mem_map.mpr ⟨c, hc, h⟩
      obtain ⟨y, hy, h⟩ := List.mem_map.mp this
      exact File.decl_unique hP.twice he hd'' hxe hy h.symm
    obtain rfl := same (x := (true, i)) h2 hd hi
    obtain rfl := same (x := (true, .type t)) (by rw [show (true, Info.type t).2.name = q from h4]; exact hP.own_name h1) hd' h5
    cases d' <;> simp [Decl.infos] at h5
    rename_i ts cs rs
    have hw := ((hP.whole _ hd).1 t h5.1).1
    rw [h3] at hw
    cases ts with
    | nil => simp at hw
    | cons u ts => exact ⟨(!u.isUnsafe, .type u), rfl, by simp at hw; exact hw⟩
  · cases i with
    | plain c r p =>
      have h1 := hP.decl_iff.mp (hP.plain hs).1
      cases d <;> simp [Decl.infos] at hi
      all_goals
        obtain ⟨h0, rfl, rfl, rfl⟩ := hi
        exact ⟨_, _, h1, by simp [RawDecl.declares, Info.name, Info.const], .inr ⟨nofun, nofun, _, rfl, by simp_all [Info.name, Info.const]⟩⟩
    | quot c k =>
      have hq : (c, k) ∈ f.quots := List.mem_filterMap.mpr ⟨_, hs, rfl⟩
      refine ⟨`Quot, .quot, hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩), ?_, .inl ⟨⟨c, k, rfl⟩, rfl, rfl⟩⟩
      have := (hP.quot _ hq).1
      unfold quotType at this
      show c.name ∈ quotNames
      simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
      by_contra hn
      simp_all
    | _ => exact absurd rfl hb

theorem home_line {i : Info} (hs : i ∈ f.safe) : ∃ x ∈ Φ.lines, i.name ∈ x.2.declares x.1 := by
  obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp (File.mem_safe.mp hs)
  obtain ⟨q, r, h, h', _⟩ := hP.first_line hd hi
  exact ⟨_, h, h'⟩

theorem standard_of_present {c : Const} (hc : .axiom c false ∈ f.decls) (hs : c.name ∈ standardAxioms) (hu : ∀ a ∈ standardNeeds c.name, f.Usual a)
    (h : ∀ a ∈ standardNeeds c.name, a ≠ c.name → ∃ i ∈ f.safe, i.name = a) : IsStandard Φ c.name := by
  have h0 := usual_of (hu _ (needs_self hs)) hc (.head _)
  have hd := (hP.plain (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hc, .head _⟩))).1
  have h1 := hP.usual _ hc h0 c (.head _)
  rw [Φ.home_eq hd rfl, hd] at h1
  refine hP.standard hs hu hd fun a ha => ?_
  have part {a : Name} (h1 : a ∈ standardNeeds c.name) (h2 : a ≠ c.name) : ∃ x ∈ Φ.lines, a ∈ x.2.declares x.1 := by
    obtain ⟨i, hi, rfl⟩ := h a h1 h2
    exact hP.home_line hi
  obtain ⟨n, ps, A⟩ := c
  simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp [Table.fixed, fixedRecord] at h1 <;> obtain ⟨-, rfl⟩ := h1 <;>
    simp [propextRaw, choiceRaw, quotSoundRaw, Tree.names] at ha
  · rcases ha with rfl | rfl <;> exact part (by simp [standardNeeds]) (by simp)
  · subst ha; exact part (by simp [standardNeeds]) (by simp)
  · have hq := part (a := `Quot) (by simp [standardNeeds]) (by simp)
    have ha : a = `Quot.mk ∨ a = `Quot ∨ a = `Eq := by grind
    rcases ha with rfl | rfl | rfl
    · obtain ⟨x, hx, hd'⟩ := hq
      have own := hP.own_of_usual (c := `Quot) (hu _ (by simp [standardNeeds])) hx hd'
      rw [Table.Own, Φ.home_of_mem hx hd'] at own
      have e := home_of_fixed (own.symm.trans (hP.decl_iff.mpr hx)) hd' (by simp)
      rw [e] at own
      exact ⟨_, Φ.mem_of_decl (own.trans (by simp [Table.fixed, fixedRecord]; rfl)), by simp [RawDecl.declares, quotNames]⟩
    · exact hq
    · exact part (by simp [standardNeeds]) (by simp)

theorem usual_quot {c : Const} {k : QuotKind} (h : fixedQuot Φ.version (c, k)) (hc : c.name = `Quot ∨ c.name = `Quot.mk) :
    (Decl.quot c k).usual := by
  obtain ⟨n, ps, t⟩ := c
  have h := h.1
  refine (Decl.usual_iff _).mpr ⟨_, `u, Φ.version.quotSort (.param `u), ?_, rfl, ?_⟩
  · cases Φ.version <;> simp [Version.quotSort, Version.legacy]
  · simp only at hc
    rcases hc with rfl | rfl <;> simp [quotType] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [File.usual]

/-- A block that the table holds as Lean's is stated as Lean's. -/
theorem usual_of_fixed {c : Name} (hs : c ∈ [`Eq, `Iff, `Nonempty]) (h : Φ.decl c = Φ.fixed c) : f.Usual c := by
  obtain ⟨τ, κ, r, e, e1, e2, e3, v, hu⟩ : ∃ τ κ r, Φ.fixed c = some (.block ⟨[τ], [κ], [r]⟩) ∧ τ.name = c ∧
      τ.isUnsafe = false ∧ recNames [c] τ.nnested = [r.name] ∧ ∃ v, .type [τ.toConst, κ.toConst] ∈ File.usual v (.param v) := by
    unfold Table.fixed
    generalize Φ.version = v, Φ.levelOf c = p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have e : fixedRecord v p `Eq = some (.block (eqRaw v p)) := by simp [fixedRecord]
      cases v <;> exact ⟨_, _, _, e, by refine ⟨rfl, rfl, rfl, p, ?_⟩; simp [File.usual]⟩
    · have e : fixedRecord v p `Iff = some (.block (iffRaw v)) := by simp [fixedRecord]
      cases v <;> exact ⟨_, _, _, e, by refine ⟨rfl, rfl, rfl, `u, ?_⟩; simp [File.usual]⟩
    · have e : fixedRecord v p `Nonempty = some (.block (nonemptyRaw v p)) := by simp [fixedRecord]
      cases v <;> exact ⟨_, _, _, e, by refine ⟨rfl, rfl, rfl, p, ?_⟩; simp [File.usual]⟩
  have hb := h.trans e
  obtain ⟨ts, cs, rs, hd, h1, h2, -, h4, -⟩ := hP.block_decl (hP.decl_iff.mp hb)
  have mem {x : Bool × Info} (h : x ∈ (Decl.inductive ts cs rs).infos) : x ∈ f.infos := List.mem_flatMap.mpr ⟨_, hd, h⟩
  have only {α : Type} {g : α → Name} {l : List α} (h : (l.map g).Nodup) {a : α} (ha : ∀ b, b ∈ l ↔ b = a) : l = [a] := by
    match l, h, ha with
    | [], _, ha => exact absurd ((ha a).mpr rfl) (by simp)
    | [b], _, ha => rw [(ha b).mp (.head _)]
    | b :: b' :: l, h, ha =>
      rw [(ha b).mp (.head _), (ha b').mp (.tail _ (.head _))] at h
      simp at h
  have nd : ((Decl.inductive ts cs rs).infos.map (·.2.name)).Nodup := by
    have := hP.twice
    rw [File.infos, List.map_flatMap] at this
    exact (List.nodup_flatMap.mp this).1 _ hd
  simp only [Decl.infos, List.map_append, List.map_map, List.nodup_append] at nd
  obtain rfl : ts = [τ] := only (g := (·.name)) nd.1.1 fun t => by rw [← h1 t]; simp
  obtain rfl : cs = [κ] := by
    refine only (g := (·.name)) nd.1.2.1 fun k => ⟨fun hk => ?_, fun hk => hk ▸ h2 κ (.head _)⟩
    have hk' : (!k.isUnsafe, Info.ctor k) ∈ (Decl.inductive [τ] cs rs).infos := by simp [Decl.infos, hk]
    have safe : (!k.isUnsafe) = true := by
      rcases (hP.whole _ hd).2 with h | h
      · exact h _ hk'
      · exact absurd (h (!τ.isUnsafe, .type τ) (by simp [Decl.infos])) (by simp [e2])
    rw [safe] at hk'
    obtain ⟨q, r', l1, l2, l3⟩ := hP.first_line hd hk'
    rcases l3 with ⟨⟨_, _, h⟩, _⟩ | ⟨-, -, y, h, rfl⟩
    · cases h
    simp only [Decl.infos, List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at h
    subst h
    have l1 := hP.decl_iff.mpr l1
    rw [show (Info.type τ).name = c from e1, hb] at l1
    cases l1
    simp only [Info.name, RawDecl.declares, RawBlock.names, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, e1] at l2
    have two {x : Bool × Info} (hx : x ∈ (Decl.inductive [τ] cs rs).infos) (hn : k.name = x.2.name) : (true, Info.ctor k) = x :=
      hP.unique_info (mem hk') (mem hx) hn
    rcases l2 with l2 | l2 | l2
    · have := two (x := (!τ.isUnsafe, .type τ)) (by simp [Decl.infos]) (l2.trans e1.symm)
      simp at this
    · have := two (x := (!κ.isUnsafe, .ctor κ)) (by simp [Decl.infos, h2]) l2
      simp only [Prod.mk.injEq, Info.ctor.injEq] at this
      exact this.2
    · obtain ⟨r₁, hr, hn⟩ := List.mem_map.mp (h4 k.name (by simp only [List.map_cons, List.map_nil, e1]; exact l2))
      have := two (x := (!r₁.isUnsafe, .recursor r₁)) (by simp [Decl.infos, hr]) hn.symm
      simp at this
  intro d' hd' hc'
  rw [Decl.names, ← Decl.infos_consts] at hc'
  obtain ⟨x, hx, hn⟩ := List.mem_map.mp hc'
  cases f.decl_unique hP.twice hd hd' (x := (!τ.isUnsafe, .type τ)) (by simp [Decl.infos]) hx (e1.trans hn.symm)
  exact ⟨_, _, _, .inl rfl, rfl, hu⟩

theorem standard_file {c : Name} (h : IsStandard Φ c) (hc : IsAxiom Φ c) :
    f.Standard c ∧ ∀ a ∈ standardNeeds c, f.Usual a := by
  obtain ⟨hs, hr⟩ := h
  obtain ⟨ps, A, hd⟩ := hc
  have hs : c ∈ standardAxioms := by simpa [StandardAxioms, standardAxioms] using hs
  have h0 := hr c .refl
  have own (h1 : f.Usual c) (h2 : ∀ n ∈ A.uses, f.Usual n) (h3 : ∀ a ∈ standardNeeds c, a = c ∨ a ∈ A.uses) :
      f.Standard c ∧ ∀ a ∈ standardNeeds c, f.Usual a := by
    refine ⟨⟨hs, h1, fun c' u h h' n hn => ?_⟩, fun a ha => (h3 a ha).elim (· ▸ h1) (h2 a)⟩
    cases hP.single.once _ h _ (hP.of_axiom hd) c (h' ▸ .head _) (.head _)
    exact h2 n hn
  have part {a : Name} (ha : a ∈ A.names) (hs : a ∈ [`Eq, `Iff, `Nonempty, `Quot]) : Φ.decl a = Φ.fixed a := by
    have h := hr (Φ.home a) (.head ⟨_, hd, Tree.names_consts ha⟩ .refl)
    cases e : Φ.lines.find? fun x => decide (a ∈ x.2.declares x.1) with
    | some x =>
      have hx := List.mem_of_find?_eq_some e
      have ha' : a ∈ x.2.declares x.1 := by simpa using List.find?_some e
      have hh := Φ.home_of_mem hx ha'
      rw [hh] at h
      rw [← home_of_fixed (h.symm.trans (hP.decl_iff.mpr hx)) ha' hs]
      exact h
    | none => rwa [show Φ.home a = a by simp [Table.home, e]] at h
  have self (hu : (Decl.axiom ⟨c, ps, A⟩ false).usual) : f.Usual c := fun d h h' => by
    cases hP.single.once _ h _ (hP.of_axiom hd) c h' (.head _)
    exact (Decl.usual_iff _).mp hu
  have h1 := h0.symm.trans hd
  simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp [Table.fixed, fixedRecord] at h1 <;> obtain ⟨rfl, rfl⟩ := h1
  · refine own (self ((Decl.usual_iff _).mpr ⟨_, `u, .param `u, .inl rfl, rfl, by simp [File.usual, propextRaw]⟩)) (fun n hn => ?_) (by simp [standardNeeds, propextRaw, Tree.uses])
    simp [propextRaw, Tree.uses] at hn
    rcases hn with rfl | rfl <;> exact hP.usual_of_fixed (by simp) (part (by simp [propextRaw, Tree.names]) (by simp))
  · refine own (self ((Decl.usual_iff _).mpr ⟨_, Φ.levelOf `Classical.choice, .param _, .inl rfl, rfl, by simp [File.usual, choiceRaw]⟩)) (fun n hn => ?_) (by simp [standardNeeds, choiceRaw, Tree.uses])
    simp [choiceRaw, Tree.uses] at hn
    subst hn
    exact hP.usual_of_fixed (by simp) (part (by simp [choiceRaw, Tree.names]) (by simp))
  · refine own (self ((Decl.usual_iff _).mpr ⟨_, Φ.levelOf `Quot.sound, Φ.version.quotSort (.param (Φ.levelOf `Quot.sound)), ?_, rfl, by simp [File.usual, quotSoundRaw]⟩)) (fun n hn => ?_)
      (by simp [standardNeeds, quotSoundRaw, Tree.uses])
    · cases Φ.version <;> simp [Version.quotSort, Version.legacy]
    have hq : f.quots ≠ [] := (hP.quot_line (hP.decl_iff.mp ((part (a := `Quot) (by simp [quotSoundRaw, Tree.names])
      (by simp)).trans (by simp [Table.fixed, fixedRecord])))).2
    have quot {n : Name} (hn : n = `Quot ∨ n = `Quot.mk) : f.Usual n := fun d h h' => by
      obtain ⟨c, k, rfl⟩ := hP.single.quot hq d h n h' (by rcases hn with rfl | rfl <;> simp [quotNames])
      obtain rfl : n = c.name := by simpa [Decl.names, Decl.consts] using h'
      refine (Decl.usual_iff _).mp (hP.usual_quot (hP.quot (c, k) ?_) hn)
      exact List.mem_filterMap.mpr ⟨.quot c k, File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, h, .head _⟩), rfl⟩
    have hn : n = `Eq ∨ n = `Quot ∨ n = `Quot.mk := by simp [quotSoundRaw, Tree.uses] at hn; grind
    rcases hn with rfl | hn
    · exact hP.usual_of_fixed (by simp) (part (by simp [quotSoundRaw, Tree.names]) (by simp))
    · exact quot hn

theorem needs_usual {c : Name} (h : f.Standard c) {ps : List Name} {A : Tree} (hd : Φ.decl c = some (.axiom ps A)) :
    ∀ a ∈ standardNeeds c, f.Usual a := by
  obtain ⟨hs, h1, h2⟩ := h
  have hf := hP.of_axiom hd
  have h0 := hP.usual _ hf (usual_of h1 hf (.head _)) _ (.head _)
  rw [Φ.home_eq hd rfl, hd] at h0
  suffices ∀ a ∈ standardNeeds c, a = c ∨ a ∈ A.uses from fun a ha => (this a ha).elim (· ▸ h1) (h2 _ _ hf rfl a)
  simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp [Table.fixed, fixedRecord] at h0 <;> obtain ⟨-, rfl⟩ := h0 <;>
    simp [standardNeeds, propextRaw, choiceRaw, quotSoundRaw, Tree.uses]

end Soulgem.Passed
