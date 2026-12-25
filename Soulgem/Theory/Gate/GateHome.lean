module

public import Soulgem.Theory.Gate.Own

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

theorem standard_of_present {c : Const} (hc : .axiom c false ∈ f.decls) (hs : c.name ∈ standardAxioms)
    (h : ∀ a ∈ standardNeeds c.name, a ≠ c.name → ∃ i ∈ f.safe, i.name = a) : IsStandard Φ c.name := by
  have h0 := (hP.usualAxiom _ hc hs).1
  have hd := (hP.plain (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hc, .head _⟩))).1
  have h1 := hP.usual _ hc h0 c (.head _)
  rw [Φ.home_eq hd rfl, hd] at h1
  refine hP.standard (by simpa [StandardAxioms, standardAxioms] using hs) hd fun a ha => ?_
  have part {a : Name} (h1 : a ∈ standardNeeds c.name) (h2 : a ≠ c.name) : ∃ x ∈ Φ.lines, a ∈ x.2.declares x.1 := by
    obtain ⟨i, hi, rfl⟩ := h a h1 h2
    exact hP.home_line hi
  have hu := (hP.usualAxiom _ hc hs).2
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
      have own := hP.own_of_usual (c := `Quot) (fun d hd hnd => by
        obtain ⟨y, hy, hn⟩ := List.mem_map.mp hnd
        exact d.usual_iff.mp (hu d hd ⟨y, hy, .tail _ (hn ▸ Tree.names_uses (by simp [quotSoundRaw, Tree.names]))⟩)) hx hd'
      rw [Table.Own, Φ.home_of_mem hx hd'] at own
      have e := home_of_fixed (own.symm.trans (hP.decl_iff.mpr hx)) hd' (by simp)
      rw [e] at own
      exact ⟨_, Φ.mem_of_decl (own.trans (by simp [Table.fixed, fixedRecord]; rfl)), by simp [RawDecl.declares, quotNames]⟩
    · exact hq
    · exact part (by simp [standardNeeds]) (by simp)

end Soulgem.Passed
