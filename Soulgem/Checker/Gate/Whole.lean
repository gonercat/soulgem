module

public import Soulgem.Checker.Gate.BlocksOk
public import Soulgem.Theory.Typing.Basics

@[expose] public section

namespace Soulgem

structure File.DeclsOK (f : File) : Prop where
  pure : ∀ d ∈ f.decls, d.pure
  types : ∀ d ∈ f.decls, ∀ t, .type t ∈ d.records → ∀ u, .type u ∈ f.records →
    (u.name ∈ t.all ↔ .type u ∈ d.records)
  ctors : ∀ d ∈ f.decls, ∀ t, .type t ∈ d.records → ∀ c, .ctor c ∈ f.records → c.name ∈ t.ctors →
    .ctor c ∈ d.records
  recs : ∀ d ∈ f.decls, ∀ r, .recursor r ∈ d.records → ∀ t, .type t ∈ f.records →
    (r.name = t.name.str "rec" ∨ ∃ k, r.name = t.name.str s!"rec_{k + 1}") → .type t ∈ d.records
  sizes : ∀ ts cs rs, .inductive ts cs rs ∈ f.decls → ∀ t ∈ ts, ts.head?.map (·.name) = t.all.head? ∧
    (t.all.head? = some t.name → rs.length = ts.length + t.nnested)

section
variable {f : File} (hn : (f.infos.map (·.2.name)).Nodup)

theorem File.mem_records {i : Info} : i ∈ f.records ↔ ∃ d ∈ f.decls, i ∈ d.records := by
  simp only [records, Decl.records, infos, List.mem_map, List.mem_flatMap]
  exact ⟨fun ⟨x, ⟨d, h1, h2⟩, h3⟩ => ⟨d, h1, x, h2, h3⟩, fun ⟨d, h1, x, h2, h3⟩ => ⟨x, ⟨d, h1, h2⟩, h3⟩⟩

include hn in
theorem File.records_unique {i j : Info} (hi : i ∈ f.records) (hj : j ∈ f.records) (h : i.name = j.name) : i = j := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
  rw [List.inj_on_of_nodup_map hn hx hy h]

variable (hb : BlocksOK f.records) (hd : f.DeclsOK)
include hn hb hd

theorem whole_of_decls {d : Decl} (h : d ∈ f.decls) : d.whole := by
  cases d with
  | «inductive» ts cs rs =>
    have type {t : IndType} : .type t ∈ (Decl.inductive ts cs rs).records ↔ t ∈ ts := by
      simp [Decl.records, Decl.infos]
    have ctor {t : Ctor} : .ctor t ∈ (Decl.inductive ts cs rs).records ↔ t ∈ cs := by
      simp [Decl.records, Decl.infos]
    have recr {t : Recursor} : .recursor t ∈ (Decl.inductive ts cs rs).records ↔ t ∈ rs := by
      simp [Decl.records, Decl.infos]
    have mem {i : Info} (hi : i ∈ (Decl.inductive ts cs rs).records) : i ∈ f.records :=
      File.mem_records.mpr ⟨_, h, hi⟩
    intro t ht
    have ht' := type.mpr ht
    obtain ⟨p, p1, p2, p3, p4⟩ := hb.types t (mem ht')
    have all : ∀ n ∈ t.all, ∃ u ∈ ts, u.name = n ∧ u.all = t.all := fun n hn' => by
      obtain ⟨u, h1, h2, h3⟩ := (hb.members p p1 p2).2 n (p3 ▸ hn')
      exact ⟨u, type.mp ((hd.types _ h t ht' u h1).mp (h2 ▸ hn')), h2, h3.trans p3.symm⟩
    have sub : ∀ u ∈ ts, u.name ∈ t.all := fun u hu =>
      (hd.types _ h t ht' u (mem (type.mpr hu))).mpr (type.mpr hu)
    refine ⟨(hd.sizes _ _ _ h t ht).1, fun n hn' => ?_, sub, fun n hn' => ?_, fun hh => ?_⟩
    · obtain ⟨u, h1, h2, _⟩ := all n hn'
      exact List.mem_map.mpr ⟨u, h1, h2⟩
    · obtain ⟨⟨c, h1, h2⟩, _⟩ := (hb.listed t (mem ht')).2 n hn'
      exact List.mem_map.mpr ⟨c, ctor.mp (hd.ctors _ h t ht' c h1 (h2 ▸ hn')), h2⟩
    · -- as many recursors as generated names, and each has one of them
      have names : (ts.map (·.name)).Nodup ∧ (rs.map (·.name)).Nodup := by
        have h' := hn
        rw [File.infos, List.map_flatMap, List.nodup_flatMap] at h'
        have h' := h'.1 _ h
        simp only [Decl.infos, List.map_append, List.map_map, List.nodup_append] at h'
        exact ⟨h'.1.1, h'.2.1⟩
      have len : ts.length = t.all.length := by
        have := ((names.1.perm_iff (p3 ▸ (hb.members p p1 p2).1)).mpr fun n =>
          ⟨fun h => (List.mem_map.mp h).elim fun u hu => hu.2 ▸ sub u hu.1, fun h =>
            (all n h).elim fun u hu => List.mem_map.mpr ⟨u, hu.1, hu.2.1⟩⟩).length_eq
        rwa [List.length_map] at this
      have sub' : rs.map (·.name) ⊆ recNames t.all t.nnested := by
        intro n hn'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn'
        obtain ⟨u, h1, h2⟩ := hb.recs r (mem (recr.mpr hr))
        have hu := type.mp (hd.recs _ h r (recr.mpr hr) u h1 (h2.imp_right fun ⟨_, k, _, e⟩ => ⟨k, e⟩))
        refine (mem_recNames hh).mpr (h2.imp (fun e => ⟨_, sub u hu, e⟩) fun ⟨h3, k, h4, e⟩ => ⟨k, ?_⟩)
        obtain ⟨u', h5, h6, h7⟩ := all _ (sub u hu)
        cases File.records_unique hn (mem (type.mpr h5)) h1 h6
        rw [h7, hh] at h3
        cases File.records_unique hn (mem ht') h1 (Option.some.inj h3)
        exact ⟨h4, e⟩
      have := names.2.perm_of_subset sub' (by
        rw [List.length_map, (hd.sizes _ _ _ h t ht).2 hh, len]; simp [recNames])
      exact fun n hn' => this.mem_iff.mpr hn'
  | _ => trivial

omit hb in
theorem safe_sib {d : Decl} (h : d ∈ f.decls) {i j : Info} (hi : i ∈ f.safe) (hi' : i ∈ d.records)
    (hj : j ∈ d.records) : j ∈ f.safe := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi'
  obtain ⟨⟨b, y⟩, hy, rfl⟩ := List.mem_map.mp hj
  have e := congrArg Prod.fst (List.inj_on_of_nodup_map hn (List.mem_flatMap.mpr ⟨d, h, hx⟩) (File.mem_safe.mp hi) rfl)
  have hp := (hd.pure d h).resolve_right fun h' => by simp [h' x hx] at e
  obtain rfl : b = true := hp _ hy
  exact File.mem_safe.mpr (List.mem_flatMap.mpr ⟨d, h, hy⟩)

theorem safe_recs : RecsNamed f.safe := by
  intro h hh h1 n hn'
  obtain ⟨d, hd', h2⟩ := File.mem_records.mp (List.mem_map.mpr ⟨_, File.mem_safe.mp hh, rfl⟩)
  have hw := whole_of_decls hn hb hd hd'
  cases d with
  | «inductive» ts cs rs =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((hw h (by simpa [Decl.records, Decl.infos] using h2)).2.2.2.2 h1 n hn')
    exact ⟨r, safe_sib hn hd hd' hh h2 (by simpa [Decl.records, Decl.infos] using hr), rfl⟩
  | _ => simp [Decl.records, Decl.infos] at h2

theorem safe_blocks : BlocksOK f.safe := by
  have all {i : Info} (h : i ∈ f.safe) : i ∈ f.records := List.mem_map.mpr ⟨_, File.mem_safe.mp h, rfl⟩
  have sib {d : Decl} (h : d ∈ f.decls) {i j : Info} (hi : i ∈ f.safe) (hi' : i ∈ d.records)
      (hj : j ∈ d.records) : j ∈ f.safe := safe_sib hn hd h hi hi' hj
  have kin {t u : IndType} (ht : .type t ∈ f.safe) (hu : .type u ∈ f.records) (h : u.name ∈ t.all) : .type u ∈ f.safe := by
    obtain ⟨d, hd', h'⟩ := File.mem_records.mp (all ht)
    exact sib hd' ht h' ((hd.types d hd' t h' u hu).mp h)
  refine ⟨fun t ht => ?_, fun h hh h1 => ?_, fun c hc => ?_, fun t ht => ?_, fun r hr => ?_⟩
  · obtain ⟨h, h1, h2, h3, h4⟩ := hb.types t (all ht)
    exact ⟨h, kin ht h1 (h3 ▸ List.mem_of_head? h2), h2, h3, h4⟩
  · obtain ⟨h2, h3⟩ := hb.members h (all hh) h1
    exact ⟨h2, fun n hn' => (h3 n hn').imp fun u ⟨h4, h5, h6⟩ => ⟨kin hh h4 (h5 ▸ hn'), h5, h6⟩⟩
  · obtain ⟨t, h1, h2⟩ := hb.ctors c (all hc)
    obtain ⟨d, h3, h4⟩ := File.mem_records.mp h1
    exact ⟨t, sib h3 hc (hd.ctors d h3 t h4 c (all hc) h2) h4, h2⟩
  · obtain ⟨h1, h2⟩ := hb.listed t (all ht)
    refine ⟨h1, fun n hn' => ?_⟩
    obtain ⟨⟨c, h3, h4⟩, h5⟩ := h2 n hn'
    obtain ⟨d, h6, h7⟩ := File.mem_records.mp (all ht)
    exact ⟨⟨c, sib h6 ht h7 (hd.ctors d h6 t h7 c h3 (h4 ▸ hn')), h4⟩, fun u hu => h5 u (all hu)⟩
  · obtain ⟨t, h1, h2⟩ := hb.recs r (all hr)
    obtain ⟨d, h3, h4⟩ := File.mem_records.mp (all hr)
    exact ⟨t, sib h3 hr h4 (hd.recs d h3 r h4 t h1 (h2.imp_right fun ⟨_, k, _, e⟩ => ⟨k, e⟩)), h2⟩

end

end Soulgem
