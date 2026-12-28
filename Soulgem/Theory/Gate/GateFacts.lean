module

public import Soulgem.Theory.Gate.Gate
public import Std.Data.String.ToNat

/-! A table from the gate has each checked constant with its statement, and nothing else. -/

@[expose] public section

namespace Soulgem

theorem filterMap_names {α : Type} {g : Name → Option α} {nm : α → Name} {l : List Name}
    (h : ∀ c ∈ l, ∃ a, g c = some a ∧ nm a = c) : (l.filterMap g).map nm = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨a, h1, h2⟩ := h c (.head _)
    rw [List.filterMap_cons, h1, List.map_cons, h2, ih fun c hc => h c (.tail _ hc)]

open File (standardAxioms)

theorem mapM_some {α β : Type} {g : α → Option β} {l : List α} {r : List β}
    (h : l.mapM g = some r) :
    (∀ a ∈ l, ∃ b ∈ r, g a = some b) ∧ ∀ b ∈ r, ∃ a ∈ l, g a = some b := by
  induction l generalizing r with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    grind

theorem mapM_map {α β : Type} {g : α → Option β} {k : β → α} (hk : ∀ a b, g a = some b → k b = a)
    {l : List α} {r : List β} (h : l.mapM g = some r) : r.map k = l := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    grind

@[simp] theorem Info.type?_eq {i : Option Info} {t : IndType} : i.bind Info.type? = some t ↔ i = some (.type t) := by
  rcases i with _ | i <;> [simp; cases i <;> simp [Info.type?]]

@[simp] theorem Info.ctor?_eq {i : Option Info} {t : Ctor} : i.bind Info.ctor? = some t ↔ i = some (.ctor t) := by
  rcases i with _ | i <;> [simp; cases i <;> simp [Info.ctor?]]

@[simp] theorem Info.recursor?_eq {i : Option Info} {t : Recursor} : i.bind Info.recursor? = some t ↔ i = some (.recursor t) := by
  rcases i with _ | i <;> [simp; cases i <;> simp [Info.recursor?]]

/-- Where a line of the table comes from. -/
inductive File.Source (f : File) : Name → RawDecl → Prop
  | plain {d : Decl} {c : Const} {r : RawDecl} {p : Option Tree} : d ∈ f.decls → (true, .plain c r p) ∈ d.infos → Source f c.name r
  | block {t : IndType} {b : RawBlock} : .type t ∈ f.safe → t.all.head? = some t.name → blockOf f.look t = some b → Source f t.name (.block b)
  | quot : f.quots ≠ [] → Source f `Quot .quot

/-- What the block of a line holds, whose first type is `t`. -/
structure File.Holding (f : File) (t : IndType) (b : RawBlock) : Prop where
  head : b.types.head? = some t
  names : b.types.map (·.name) = t.all
  once : t.all.Nodup
  all : ∀ u ∈ b.types, u.all = t.all
  type : ∀ u ∈ b.types, .type u ∈ f.safe
  ctors : (b.types.flatMap (·.ctors)).mapM (fun c => (f.look c).bind Info.ctor?) = some b.ctors
  recs : b.recs = (recNames t.all t.nnested).filterMap fun c => (f.look c).bind Info.recursor?

structure Passed (f : File) (Φ : Table) : Prop extends f.IsTable Φ where
  flags : ∀ t ∈ f.infos.filterMap (·.2.type?), t.flags.version = Φ.version
  quot : ∀ q ∈ f.quots, fixedQuot Φ.version q
  usual : ∀ d ∈ f.decls, d.usual → Φ.keeps d
  eq : f.quots ≠ [] → Φ.decl `Eq = Φ.fixed `Eq
  whole : ∀ d ∈ f.decls, d.whole ∧ d.pure
  quotOnly : f.quots ≠ [] → ∀ x ∈ f.infos, x.2.name ∈ quotNames → x.2.quot?.isSome
  filled : ∀ q b, (q, .block b) ∈ Φ.lines → b.filled = b

variable {f : File} {Φ : Table}

theorem File.IsTable.unique_table {Φ' : Table} (h : f.IsTable Φ) (h' : f.IsTable Φ') : Φ = Φ' := by
  have h1 := h.version.symm.trans h'.version
  have h2 := h.lines.symm.trans h'.lines
  cases Φ; simp_all

theorem Decl.head_stated {d : Decl} {s : File.Stated} (h : File.stated d = some s) :
    match s with
    | .type (c :: _) | .axiom c | .quot c => d.consts.head? = some c
    | .type [] => True := by
  cases d <;> simp only [File.stated, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · rfl
  · rfl
  · rename_i ts cs rs
    cases ts with
    | cons t ts => rfl
    | nil => cases cs with
      | cons c cs => rfl
      | nil => trivial

theorem Decl.usual_iff (d : Decl) : d.usual ↔ ∃ s v q,
    (q = .param v ∨ q = .max (.succ .zero) (.param v)) ∧ File.stated d = some s ∧
      s ∈ File.usual v q := by
  constructor
  · grind [usual]
  · rintro ⟨s, v, q, hq, hs, h⟩
    unfold usual
    rw [hs]
    simp only [decide_eq_true_eq, List.mem_append]
    simp only [File.usual, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (have hh := head_stated hs; simp only at hh; rw [hh]) <;>
      rcases hq with rfl | rfl <;> simp [File.usual]

theorem Decl.infos_consts (d : Decl) : d.infos.map (·.2.name) = d.consts.map (·.name) := by
  cases d <;> simp [Decl.infos, Decl.consts, Info.name, Info.const, Function.comp_def]

theorem File.decl_unique (ht : (f.infos.map (·.2.name)).Nodup) {d d' : Decl} (hd : d ∈ f.decls)
    (hd' : d' ∈ f.decls) {x y : Bool × Info} (hx : x ∈ d.infos) (hy : y ∈ d'.infos)
    (h : x.2.name = y.2.name) : d = d' := by
  unfold File.infos at ht
  revert ht hd hd'
  generalize f.decls = l
  induction l <;> grind

theorem Decl.infos_statement {d : Decl} {s : Bool} {c : Const} {r : RawDecl} {p : Option Tree}
    (h : (s, .plain c r p) ∈ d.infos) : r.statement = some (c.params, c.type) := by
  cases d <;> simp [infos] at h <;> obtain ⟨_, rfl, rfl, _⟩ := h <;> rfl

theorem File.mem_safe {i : Info} : i ∈ f.safe ↔ (true, i) ∈ f.infos := by
  grind [safe]

theorem safe_sublist (l : List (Bool × Info)) :
    ((l.filterMap fun x => if x.1 then some x.2 else none).map Info.name).Sublist
      (l.map (·.2.name)) := by
  induction l <;> grind

theorem File.look_of_mem (ht : (f.infos.map (·.2.name)).Nodup) {i : Info} (h : i ∈ f.safe) :
    f.look i.name = some i := by
  have hn : (f.safe.map Info.name).Nodup := (safe_sublist f.infos).nodup ht
  refine Std.HashMap.getElem?_ofList_of_mem (k := i.name) (by simp) ?_
    (List.mem_map.mpr ⟨i, h, rfl⟩)
  grind

theorem File.of_look (ht : (f.infos.map (·.2.name)).Nodup) {c : Name} {i : Info}
    (h : f.look c = some i) : i ∈ f.safe ∧ i.name = c := by
  by_cases hc : ∃ j ∈ f.safe, j.name = c
  · grind [look_of_mem]
  · have : f.look c = none := by
      refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
      grind
    grind

theorem File.unique (ht : (f.infos.map (·.2.name)).Nodup) {i j : Info} (hi : i ∈ f.safe)
    (hj : j ∈ f.safe) (h : i.name = j.name) : i = j := by
  have h1 := f.look_of_mem ht hi
  grind [look_of_mem]

namespace Table

theorem decl_iff_of (own : ∀ {x}, x ∈ Φ.lines → x.1 ∈ x.2.declares x.1) {c : Name} {d : RawDecl} : Φ.decl c = some d ↔ (c, d) ∈ Φ.lines := by
  refine ⟨Φ.mem_of_decl, fun h => ?_⟩
  unfold Table.decl
  cases h1 : Φ.lines.find? fun x => decide (x.1 = c) with
  | none => simpa using List.find?_eq_none.mp h1 _ h
  | some y =>
    have h2 : y.1 = c := by simpa using List.find?_some h1
    have h3 := List.mem_of_find?_eq_some h1
    rw [Table.eq_of_shared Φ.nodup h3 h (c := c) (h2 ▸ own h3) (own h)]
    rfl

theorem mem_declares_of (own : ∀ {x}, x ∈ Φ.lines → x.1 ∈ x.2.declares x.1) {n y : Name} {r : RawDecl} (h : Φ.decl y = some r)
    (hn : Φ.home n = y) : n ∈ r.declares y := by
  have hl := (decl_iff_of own).mp h
  cases h1 : Φ.lines.find? fun x => decide (n ∈ x.2.declares x.1) with
  | none =>
    grind [home]
  | some x =>
    have h2 : Φ.home n = x.1 := by simp [Table.home, h1]
    have h4 : n ∈ x.2.declares x.1 := by simpa using List.find?_some h1
    have h5 := (decl_iff_of own (c := x.1) (d := x.2)).mpr (List.mem_of_find?_eq_some h1)
    grind

end Table

namespace File.IsTable

variable (hP : f.IsTable Φ)
include hP

theorem look_of_mem {i : Info} (h : i ∈ f.safe) : f.look i.name = some i :=
  f.look_of_mem hP.twice h

theorem of_look {c : Name} {i : Info} (h : f.look c = some i) : i ∈ f.safe ∧ i.name = c :=
  f.of_look hP.twice h

theorem unique {i j : Info} (hi : i ∈ f.safe) (hj : j ∈ f.safe) (h : i.name = j.name) : i = j :=
  f.unique hP.twice hi hj h

theorem mem_lines {x : Name × RawDecl} : x ∈ Φ.lines ↔
    (∃ i ∈ f.safe, ∃ ls, i.lines f.look = some ls ∧ x ∈ ls) ∨ f.quots ≠ [] ∧ x = (`Quot, .quot) := by
  have h := hP.lines
  replace h : (f.safe.mapM (Info.lines f.look) >>= fun ls => some (ls.flatten ++
    if f.quots.isEmpty then [] else [(`Quot, .quot)])) = some Φ.lines := h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨ls, h1, h2⟩ := h
  have ⟨h3, h4⟩ := mapM_some h1
  rw [← h2]
  simp only [List.mem_append, List.mem_flatten]
  grind

theorem source {q : Name} {r : RawDecl} (h : (q, r) ∈ Φ.lines) : f.Source q r := by
  rcases hP.mem_lines.mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨h1, h2⟩
  · cases i with
    | plain c d p =>
      cases h1; cases List.mem_singleton.mp h2
      obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      exact .plain hd h3
    | type t =>
      simp only [Info.lines] at h1
      split at h1
      · next hh => obtain ⟨b, h3, rfl⟩ := Option.map_eq_some_iff.mp h1; cases List.mem_singleton.mp h2; exact .block hi hh h3
      · cases h1; cases h2
    | _ => cases h1; cases h2
  · cases h2; exact .quot h1

theorem block_line {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) :
    ∃ t, .type t ∈ f.safe ∧ t.all.head? = some q ∧ t.name = q ∧ blockOf f.look t = some b := by
  cases hP.source h with
  | plain _ h => cases Decl.infos_statement h
  | block h1 h2 h3 => exact ⟨_, h1, h2, rfl, h3⟩

theorem holding {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) : ∃ t, .type t ∈ f.safe ∧ t.name = q ∧ f.Holding t b := by
  obtain ⟨t, ht, hh, rfl, hb⟩ := hP.block_line h
  simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
  obtain ⟨types, h1, ctors, h2, rfl⟩ := hb
  split at h2
  rotate_left; · cases h2
  next hall =>
  have names := mapM_map (k := (·.name)) (fun c u h => (hP.of_look (Info.type?_eq.mp h)).2) h1
  have type : ∀ u ∈ types, .type u ∈ f.safe := fun u hu => by
    obtain ⟨c, _, h⟩ := (mapM_some h1).2 u hu; exact (hP.of_look (Info.type?_eq.mp h)).1
  refine ⟨t, ht, rfl, ?_, names, hall.1, hall.2, type, h2, rfl⟩
  rw [← names, List.head?_map, Option.map_eq_some_iff] at hh
  obtain ⟨u, h3, h4⟩ := hh
  exact h3.trans (congrArg some (Info.type.inj (hP.unique (type u (List.mem_of_head? h3)) ht h4)))

theorem block {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) :
    q ∈ b.names ∧ (∀ t ∈ b.types, .type t ∈ f.safe) ∧ (∀ t ∈ b.ctors, .ctor t ∈ f.safe) ∧
      ∀ t ∈ b.recs, .recursor t ∈ f.safe ∧ t.name ∈ b.names := by
  obtain ⟨t, _, rfl, H⟩ := hP.holding h
  refine ⟨?_, H.type, fun k hk => ?_, fun r hr => ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_head? H.head)))
  · obtain ⟨c, _, h⟩ := (mapM_some H.ctors).2 k hk; exact (hP.of_look (Info.ctor?_eq.mp h)).1
  · obtain ⟨c, h1, h⟩ := List.mem_filterMap.mp (H.recs ▸ hr)
    obtain ⟨h2, rfl⟩ := hP.of_look (Info.recursor?_eq.mp h)
    exact ⟨h2, List.mem_append_right _ (by rw [H.names, RawBlock.nnested, H.head]; exact h1)⟩

theorem own_name {x : Name × RawDecl} (h : x ∈ Φ.lines) : x.1 ∈ x.2.declares x.1 := by
  obtain ⟨c, d⟩ := x
  cases hP.source h with
  | plain _ h => have := Decl.infos_statement h; cases d <;> first | exact .head _ | cases this
  | block => exact (hP.block h).1
  | quot => exact .head _

theorem decl_iff {c : Name} {d : RawDecl} : Φ.decl c = some d ↔ (c, d) ∈ Φ.lines := Table.decl_iff_of hP.own_name

theorem plain {c : Const} {d : RawDecl} {p : Option Tree} (h : .plain c d p ∈ f.safe) :
    Φ.decl c.name = some d ∧ f.proof c.name = p := by
  refine ⟨hP.decl_iff.mpr (hP.mem_lines.mpr (.inl ⟨_, h, _, rfl, .head _⟩)), ?_⟩
  have := hP.look_of_mem h
  grind [Info.const, proof]

end File.IsTable

namespace Passed

variable (hP : Passed f Φ)
include hP

theorem typeOf {i : Info} (h : i ∈ f.safe) :
    Φ.typeOf i.name = some (i.const.params, i.const.type) := by
  have inBlock (hb : i.inBlock) : Φ.typeOf i.name = some (i.const.params, i.const.type) := by
    obtain ⟨⟨q, d⟩, h1, h2⟩ := List.mem_flatMap.mp (hP.stray i (List.mem_filter.mpr ⟨h, hb⟩))
    cases d with
    | block b =>
      have ⟨_, ht, hc, hr⟩ := hP.block h1
      have key : ∀ m ∈ b.members, m.name = i.name → m = i.const ∧ m.name ∈ b.names := by
        intro m hm hn
        simp only [RawBlock.members, List.mem_append, List.mem_map] at hm
        rcases hm with (⟨t, h3, rfl⟩ | ⟨t, h3, rfl⟩) | ⟨t, h3, rfl⟩
        · rw [← hP.unique (ht t h3) h hn]
          refine ⟨rfl, ?_⟩
          grind [RawBlock.names]
        · rw [← hP.unique (hc t h3) h hn]
          refine ⟨rfl, ?_⟩
          grind [RawBlock.names]
        · rw [← hP.unique (hr t h3).1 h hn]
          exact ⟨rfl, (hr t h3).2⟩
      obtain ⟨m, hm, hn⟩ := List.mem_map.mp h2
      have hh : Φ.home i.name = q := Φ.home_of_mem h1 (hn ▸ (key m hm hn).2)
      unfold Table.typeOf
      rw [hh, hP.decl_iff.mpr h1]
      cases h3 : b.members.find? fun x => decide (x.name = i.name) <;> grind
    | _ => cases h2
  cases i with
  | plain c d p =>
    have h1 := (hP.plain h).1
    obtain ⟨d', _, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp h)
    have h4 := Decl.infos_statement h3
    show Φ.typeOf c.name = _
    unfold Table.typeOf
    rw [Φ.home_eq h1 h4, h1]
    cases d <;> simp_all [RawDecl.statement, Info.const]
  | quot c k =>
    have hq : (c, k) ∈ f.quots := List.mem_filterMap.mpr ⟨_, h, rfl⟩
    have ⟨h1, _⟩ := hP.quot _ hq
    have h2 : (`Quot, .quot) ∈ Φ.lines :=
      hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩)
    have h3 : c.name ∈ quotNames := by
      grind [quotType, quotNames]
    show Φ.typeOf c.name = _
    unfold Table.typeOf
    rw [Φ.home_of_mem h2 h3, hP.decl_iff.mpr h2]
    exact h1
  | type | ctor | recursor => exact inBlock rfl

theorem of_axiom {c : Name} {ps : List Name} {A : Tree} (h : Φ.decl c = some (.axiom ps A)) :
    .axiom ⟨c, ps, A⟩ false ∈ f.decls := by
  cases hP.source (hP.decl_iff.mp h) with
  | @plain d _ _ _ hd h => cases d <;> simp [Decl.infos] at h; simp_all

end Passed

end Soulgem
