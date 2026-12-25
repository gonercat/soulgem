module

public import Soulgem.Theory.Gate.Gate
public import Std.Data.String.ToNat

/-! A table from the gate has each checked constant with its statement, and nothing else. -/

@[expose] public section

namespace Soulgem

open File (standardAxioms)

theorem mapM_some {α β : Type} {g : α → Option β} {l : List α} {r : List β}
    (h : l.mapM g = some r) :
    (∀ a ∈ l, ∃ b ∈ r, g a = some b) ∧ ∀ b ∈ r, ∃ a ∈ l, g a = some b := by
  induction l generalizing r with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, h1, r', h2, rfl⟩ := h
    have ⟨h3, h4⟩ := ih h2
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, .head _, h1⟩
      · obtain ⟨y, hy, hg⟩ := h3 x hx; exact ⟨y, .tail _ hy, hg⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, .head _, h1⟩
      · obtain ⟨x, hx, hg⟩ := h4 y hy; exact ⟨x, .tail _ hx, hg⟩

theorem mapM_map {α β : Type} {g : α → Option β} {k : β → α} (hk : ∀ a b, g a = some b → k b = a)
    {l : List α} {r : List β} (h : l.mapM g = some r) : r.map k = l := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, h1, r', h2, rfl⟩ := h
    rw [List.map_cons, hk _ _ h1, ih h2]

structure Passed (f : File) (Φ : Table) : Prop extends f.IsTable Φ where
  flags : ∀ t ∈ f.infos.filterMap (·.2.type?), t.flags.version = Φ.version
  quot : ∀ q ∈ f.quots, fixedQuot Φ.version q
  usual : ∀ d ∈ f.decls, d.usual → Φ.keeps d
  eq : f.quots ≠ [] → Φ.decl `Eq = Φ.fixed `Eq
  whole : ∀ d ∈ f.decls, d.whole ∧ d.pure
  quotOnly : f.quots ≠ [] → ∀ x ∈ f.infos, x.2.name ∈ quotNames → x.2.quot?.isSome
  usualAxiom : ∀ d ∈ f.decls, f.usualAxiom d
  filled : ∀ q b, (q, .block b) ∈ Φ.lines → b.filled = b

variable {f : File} {Φ : Table}

theorem File.IsTable.unique_table {Φ' : Table} (h : f.IsTable Φ) (h' : f.IsTable Φ') : Φ = Φ' := by
  have h1 := h.version.symm.trans h'.version
  have h2 := h.lines.symm.trans h'.lines
  cases Φ; cases Φ'
  cases h1; cases h2; rfl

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
  · intro h
    unfold usual at h
    split at h
    · next s hs =>
      simp only [decide_eq_true_eq, List.mem_append] at h
      rcases h with h | h
      · exact ⟨s, _, _, .inl rfl, hs, h⟩
      · exact ⟨s, _, _, .inr rfl, hs, h⟩
    · cases h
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
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons e l ih =>
    intro ht hd hd'
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at ht
    have mem {d : Decl} {x : Bool × Info} (hd : d ∈ l) (hx : x ∈ d.infos) :
        x.2.name ∈ (l.flatMap Decl.infos).map (·.2.name) :=
      List.mem_map_of_mem (f := (·.2.name)) (List.mem_flatMap.mpr ⟨d, hd, hx⟩)
    have at' {x : Bool × Info} (hx : x ∈ e.infos) : x.2.name ∈ e.infos.map (·.2.name) :=
      List.mem_map_of_mem (f := (·.2.name)) hx
    rcases List.mem_cons.mp hd with rfl | h1 <;> rcases List.mem_cons.mp hd' with rfl | h2
    · rfl
    · exact absurd h (ht.2.2 _ (at' hx) _ (mem h2 hy))
    · exact absurd h.symm (ht.2.2 _ (at' hy) _ (mem h1 hx))
    · exact ih ht.2.1 h1 h2

theorem Decl.infos_statement {d : Decl} {s : Bool} {c : Const} {r : RawDecl} {p : Option Tree}
    (h : (s, .plain c r p) ∈ d.infos) : r.statement = some (c.params, c.type) := by
  cases d <;> simp [infos] at h <;> obtain ⟨_, rfl, rfl, _⟩ := h <;> rfl

theorem File.mem_safe {i : Info} : i ∈ f.safe ↔ (true, i) ∈ f.infos := by
  simp only [safe, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s, j⟩, h1, h2⟩
    cases s <;> simp at h2
    exact h2 ▸ h1
  · exact fun h => ⟨_, h, rfl⟩

theorem safe_sublist (l : List (Bool × Info)) :
    ((l.filterMap fun x => if x.1 then some x.2 else none).map Info.name).Sublist
      (l.map (·.2.name)) := by
  induction l with
  | nil => exact .slnil
  | cons x l ih =>
    obtain ⟨s, i⟩ := x
    cases s
    · exact .cons _ ih
    · exact .cons_cons _ ih

theorem File.look_of_mem (ht : (f.infos.map (·.2.name)).Nodup) {i : Info} (h : i ∈ f.safe) :
    f.look i.name = some i := by
  have hn : (f.safe.map Info.name).Nodup := (safe_sublist f.infos).nodup ht
  refine Std.HashMap.getElem?_ofList_of_mem (k := i.name) (by simp) ?_
    (List.mem_map.mpr ⟨i, h, rfl⟩)
  rw [List.pairwise_map]
  have := List.pairwise_map.mp hn
  exact this.imp fun h => by simpa using h

theorem File.of_look (ht : (f.infos.map (·.2.name)).Nodup) {c : Name} {i : Info}
    (h : f.look c = some i) : i ∈ f.safe ∧ i.name = c := by
  by_cases hc : ∃ j ∈ f.safe, j.name = c
  · obtain ⟨j, hj, rfl⟩ := hc
    rw [f.look_of_mem ht hj] at h
    cases h
    exact ⟨hj, rfl⟩
  · have : f.look c = none := by
      refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
      simp only [List.map_map, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
      exact fun ⟨j, h1, h2⟩ => hc ⟨j, h1, h2⟩
    rw [this] at h
    cases h

theorem File.unique (ht : (f.infos.map (·.2.name)).Nodup) {i j : Info} (hi : i ∈ f.safe)
    (hj : j ∈ f.safe) (h : i.name = j.name) : i = j := by
  have h1 := f.look_of_mem ht hi
  rw [h, f.look_of_mem ht hj] at h1
  exact (Option.some.inj h1).symm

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
    have : Φ.home n = n := by simp [Table.home, h1]
    rw [← hn, this] at hl ⊢
    exact own hl
  | some x =>
    have h2 : Φ.home n = x.1 := by simp [Table.home, h1]
    have h4 : n ∈ x.2.declares x.1 := by simpa using List.find?_some h1
    have h5 := (decl_iff_of own (c := x.1) (d := x.2)).mpr (List.mem_of_find?_eq_some h1)
    rw [← h2, hn, h] at h5
    cases h5
    rwa [← h2, hn] at h4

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
  refine or_congr ⟨fun ⟨l, hl, hx⟩ => ?_, fun ⟨i, hi, l, hl, hx⟩ => ?_⟩ ?_
  · obtain ⟨i, hi, hg⟩ := h4 l hl
    exact ⟨i, hi, l, hg, hx⟩
  · obtain ⟨l', h5, h6⟩ := h3 i hi
    rw [hl] at h6
    exact ⟨l, Option.some.inj h6 ▸ h5, hx⟩
  · split <;> simp_all

theorem block_line {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) :
    ∃ t, .type t ∈ f.safe ∧ t.all.head? = some q ∧ t.name = q ∧ blockOf f.look t = some b := by
  rcases (hP.mem_lines).mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h⟩
  · cases i with
    | plain c d p =>
      cases h1
      simp only [List.mem_singleton, Prod.mk.injEq] at h2
      obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      have := Decl.infos_statement h3
      rw [← h2.2] at this
      cases this
    | type t =>
      simp only [Info.lines] at h1
      split at h1
      · next hh =>
        obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
        simp only [List.mem_singleton, Prod.mk.injEq, RawDecl.block.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨t, hi, hh, rfl, h3⟩
      · cases h1; cases h2
    | _ => cases h1; cases h2
  · cases h

theorem block {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) :
    q ∈ b.names ∧ (∀ t ∈ b.types, .type t ∈ f.safe) ∧ (∀ t ∈ b.ctors, .ctor t ∈ f.safe) ∧
      ∀ t ∈ b.recs, .recursor t ∈ f.safe ∧ t.name ∈ b.names := by
  rcases (hP.mem_lines).mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h⟩
  · cases i with
    | plain c d p =>
      cases h1
      simp only [List.mem_singleton, Prod.mk.injEq] at h2
      obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      have := Decl.infos_statement h3
      rw [← h2.2] at this
      cases this
    | type t =>
      simp only [Info.lines] at h1
      split at h1
      · next hh =>
        obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
        simp only [List.mem_singleton, Prod.mk.injEq, RawDecl.block.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h3
        obtain ⟨types, h4, ctors, h5, rfl⟩ := h3
        have ht : ∀ c t, (f.look c).bind Info.type? = some t → .type t ∈ f.safe ∧ t.name = c := by
          intro c t h
          obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
          cases j <;> cases hk
          exact hP.of_look hj
        have hn := mapM_map (fun c t h => (ht c t h).2) h4
        have hh' : t.name ∈ t.all := List.mem_of_head? hh
        have hnn : (types.head?.map (·.nnested)).getD 0 = t.nnested := by
          cases types with
          | nil => rw [← hn] at hh; cases hh
          | cons t' ts =>
            rw [← hn] at hh
            obtain ⟨c, _, hc⟩ := (mapM_some h4).2 t' (.head _)
            have := hP.unique (ht c t' hc).1 hi (Option.some.inj hh)
            cases this
            rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [RawBlock.names, hn, List.mem_append]
          exact .inl (.inl hh')
        · intro t' h6
          obtain ⟨c, _, hc⟩ := (mapM_some h4).2 t' h6
          exact (ht c t' hc).1
        · intro t' h6
          rw [if_pos (Classical.byContradiction fun hg => by rw [if_neg hg] at h5; cases h5)] at h5
          obtain ⟨c, _, hc⟩ := (mapM_some h5).2 t' h6
          obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hc
          cases j <;> cases hk
          exact (hP.of_look hj).1
        · intro t' h6
          obtain ⟨c, h7, hc⟩ := List.mem_filterMap.mp h6
          obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hc
          cases j <;> cases hk
          have ⟨h8, h9⟩ := hP.of_look hj
          have h9 : t'.name = c := h9
          refine ⟨h8, ?_⟩
          simp only [RawBlock.names, RawBlock.nnested, hn, hnn, List.mem_append]
          exact .inr (h9 ▸ h7)
      · cases h1; cases h2
    | _ => cases h1; cases h2
  · cases h

theorem own_name {x : Name × RawDecl} (h : x ∈ Φ.lines) : x.1 ∈ x.2.declares x.1 := by
  obtain ⟨c, d⟩ := x
  cases d with
  | block b => exact (hP.block h).1
  | quot =>
    rcases (hP.mem_lines).mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h⟩
    · cases i with
      | plain c' d p =>
        cases h1
        simp only [List.mem_singleton, Prod.mk.injEq] at h2
        obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
        have := Decl.infos_statement h3
        rw [← h2.2] at this
        cases this
      | type t =>
        simp only [Info.lines] at h1
        split at h1
        · obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
          simp at h2
        · cases h1; cases h2
      | _ => cases h1; cases h2
    · cases h
      simp [RawDecl.declares, quotNames]
  | _ => simp [RawDecl.declares]

theorem decl_iff {c : Name} {d : RawDecl} : Φ.decl c = some d ↔ (c, d) ∈ Φ.lines := Table.decl_iff_of hP.own_name

theorem plain {c : Const} {d : RawDecl} {p : Option Tree} (h : .plain c d p ∈ f.safe) :
    Φ.decl c.name = some d ∧ f.proof c.name = p := by
  refine ⟨hP.decl_iff.mpr (hP.mem_lines.mpr (.inl ⟨_, h, _, rfl, .head _⟩)), ?_⟩
  have := hP.look_of_mem h
  simp only [Info.name, Info.const] at this
  simp [File.proof, this]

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
          simp only [RawBlock.names, List.mem_append, List.mem_map]
          exact .inl (.inl ⟨t, h3, rfl⟩)
        · rw [← hP.unique (hc t h3) h hn]
          refine ⟨rfl, ?_⟩
          simp only [RawBlock.names, List.mem_append, List.mem_map]
          exact .inl (.inr ⟨t, h3, rfl⟩)
        · rw [← hP.unique (hr t h3).1 h hn]
          exact ⟨rfl, (hr t h3).2⟩
      obtain ⟨m, hm, hn⟩ := List.mem_map.mp h2
      have hh : Φ.home i.name = q := Φ.home_of_mem h1 (hn ▸ (key m hm hn).2)
      unfold Table.typeOf
      rw [hh, hP.decl_iff.mpr h1]
      cases h3 : b.members.find? fun x => decide (x.name = i.name) with
      | none => exact absurd hn (by simpa using List.find?_eq_none.mp h3 m hm)
      | some y =>
        rw [← (key y (List.mem_of_find?_eq_some h3) (by simpa using List.find?_some h3)).1]
        simp [h3]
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
      simp only [quotType] at h1
      simp only [quotNames]
      repeat' split at h1
      all_goals simp_all
    show Φ.typeOf c.name = _
    unfold Table.typeOf
    rw [Φ.home_of_mem h2 h3, hP.decl_iff.mpr h2]
    exact h1
  | type | ctor | recursor => exact inBlock rfl

theorem of_axiom {c : Name} {ps : List Name} {A : Tree} (h : Φ.decl c = some (.axiom ps A)) :
    .axiom ⟨c, ps, A⟩ false ∈ f.decls := by
  rcases hP.mem_lines.mp (hP.decl_iff.mp h) with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h⟩
  · cases i with
    | plain c' d p =>
      cases h1
      simp only [List.mem_singleton, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      cases d' <;> simp [Decl.infos] at h3
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, _⟩ := h3
      exact hd
    | type t =>
      simp only [Info.lines] at h1
      split at h1
      · obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
        simp at h2
      · cases h1; cases h2
    | _ => cases h1; cases h2
  · cases h

end Passed

end Soulgem
