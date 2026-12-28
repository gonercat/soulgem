module

public import Soulgem.Checker.Gate.Cells
public import Soulgem.Theory.Blocks.Reads

@[expose] public section

namespace Soulgem.R

variable {M : Mem} {w : Nat → Tree} {f : File} {Φ : Table}

structure InfoIs (M : Mem) (j : Nat) (x : Bool × Info) : Prop where
  type : gcAt M j 1 = 2 → x = (!flag M j 0, .type (typeOf M j)) ∧ TypeWf M j
  ctor : gcAt M j 1 = 3 → x = (!flag M j 0, .ctor (ctorOf M j)) ∧ CtorWf M j
  recr : gcAt M j 1 = 4 → x = (!flag M j 0, .recursor (recOf M j)) ∧ RecWf M j

theorem info_is {ds : List Decl} (h : Stores M w ds) {j : Nat} (hj : j < constCount M) : InfoIs M j (GateR.infoAt M w j) := by
  obtain ⟨i, hi, r, hr, rfl⟩ := GateR.owner h (Nat.le_refl _) (by rwa [h.last])
  have hr' : r < (declOf M w i).infos.length := by rwa [GateR.infos_length]
  rw [GateR.infoAt_get h hi hr']
  have hx := List.getElem?_eq_getElem hr'
  generalize (declOf M w i).infos[r] = x at hx
  have w := h.wf i hi
  by_cases k2 : gdAt M i 0 = 2
  · simp only [declOf, k2, Nat.reduceEqDiff, ite_true, ite_false, Decl.infos, List.map_map,
      List.getElem?_append, List.getElem?_map, List.length_append, List.length_map, List.length_range] at hx
    split at hx
    · split at hx
      · next h1 =>
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        have w := w.types k2 r h1
        have k := w.kind
        exact ⟨fun _ => ⟨hx.symm, w⟩, fun e => by omega, fun e => by omega⟩
      · have h1 : r - gdAt M i 2 < gdAt M i 3 := by omega
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        have w := w.ctors k2 _ h1
        rw [show gdAt M i 1 + gdAt M i 2 + (r - gdAt M i 2) = gdAt M i 1 + r by omega] at w
        simp only [Function.comp_apply, show gdAt M i 1 + gdAt M i 2 + (r - gdAt M i 2) = gdAt M i 1 + r by omega] at hx
        have k := w.kind
        exact ⟨fun e => by omega, fun _ => ⟨hx.symm, w⟩, fun e => by omega⟩
    · have h1 : r - (gdAt M i 2 + gdAt M i 3) < gdAt M i 4 := by simp only [size, k2, ite_true] at hr; omega
      have e : gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + (r - (gdAt M i 2 + gdAt M i 3)) = gdAt M i 1 + r := by omega
      simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
      have w := w.recs k2 _ h1
      rw [e] at w
      simp only [Function.comp_apply, e] at hx
      have k := w.kind
      exact ⟨fun e => by omega, fun e => by omega, fun _ => ⟨hx.symm, w⟩⟩
  · have r0 : r = 0 := by simp only [size, k2, ite_false] at hr; omega
    have k := (w.plain k2).kind
    subst r0
    rw [Nat.add_zero]
    split at k <;> exact ⟨fun e => by omega, fun e => by omega, fun e => by omega⟩

theorem info_mem (h : Stores M w f.decls) {j : Nat} (hj : j < constCount M) : GateR.infoAt M w j ∈ f.infos := by
  rw [(GateR.read h rfl).infos]
  exact List.mem_map_of_mem (List.mem_range.mpr hj)

theorem info_eq (h : Stores M w f.decls) (hP : f.IsTable Φ) {j : Nat} (hj : j < constCount M) {i : Info} (hi : i ∈ f.safe)
    (hn : i.name = nameOf M (gcAt M j 0)) : GateR.infoAt M w j = (true, i) :=
  List.inj_on_of_nodup_map hP.twice (info_mem h hj) (File.mem_safe.mp hi) ((GateR.entry_at h hj).name.1.trans hn.symm)

theorem mapM_eq {α β γ : Type} {g : α → Option β} {a : γ → α} {b : γ → β} : ∀ {l : List γ} {r : List β}, (l.map a).mapM g = some r →
    (∀ x ∈ l, ∀ y, g (a x) = some y → y = b x) → r = l.map b
  | [], r, h, _ => by cases h; rfl
  | x :: l, r, h, hb => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, r', h2, rfl⟩ := h
    rw [List.map_cons, hb x (.head _) y h1, mapM_eq h2 fun x hx => hb x (.tail _ hx)]

theorem flatMap_eq {α β : Type} {F F' : α → List β} {l : List α} (h : ∀ x ∈ l, F x = F' x) : l.flatMap F = l.flatMap F' := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem filter_part {α β : Type} {F : α → List β} {p : β → Bool} {s : α} : ∀ {l : List α}, l.Nodup → s ∈ l →
    (∀ y ∈ F s, p y = true) → (∀ s' ∈ l, s' ≠ s → ∀ y ∈ F s', p y = false) → (l.flatMap F).filter p = F s
  | [], _, h, _, _ => nomatch h
  | x :: l, hl, h, h1, h2 => by
    rw [List.flatMap_cons, List.filter_append]
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    by_cases e : x = s
    · subst e
      rw [List.filter_eq_self.mpr h1, List.filter_eq_nil_iff.mpr, List.append_nil]
      intro y hy
      obtain ⟨s', h3, h4⟩ := List.mem_flatMap.mp hy
      rw [h2 s' (.tail _ h3) (fun e => hx (e ▸ h3)) y h4]; decide
    · rw [List.filter_eq_nil_iff.mpr (fun y hy => by rw [h2 x (.head _) e y hy]; decide), List.nil_append]
      exact filter_part hl ((List.mem_cons.mp h).resolve_left (Ne.symm e)) h1 fun s' hs => h2 s' (.tail _ hs)

structure Listed (M : Mem) (n : Nat) (R k : Nat → Nat) (Q : Nat → Nat → Nat) : Prop where
  pos : 0 < n
  safe : flag M (R 0) 0 = false
  all : items M (gcAt M (R 0) 3) = (List.range n).map fun s => gcAt M (R s) 0
  type : ∀ s < n, R s < constCount M ∧ gcAt M (R s) 1 = 2
  ctors : ∀ s < n, items M (gcAt M (R s) 4) = (List.range (k s)).map fun c => gcAt M (Q s c) 0
  ctor : ∀ s < n, ∀ c < k s, Q s c < constCount M ∧ gcAt M (Q s c) 1 = 3 ∧ gcAt M (Q s c) 3 = gcAt M (R s) 0

structure RowsOf (M : Mem) (r : RawBlock) (n : Nat) (R k : Nat → Nat) (Q : Nat → Nat → Nat) : Prop where
  pos : 0 < n
  types : r.types = (List.range n).map fun s => typeOf M (R s)
  ctors : r.ctors = (List.range n).flatMap fun s => (List.range (k s)).map fun c => ctorOf M (Q s c)
  names : (r.types.map (·.name)).Nodup
  induct : ∀ s < n, ∀ c < k s, (ctorOf M (Q s c)).induct = (typeOf M (R s)).name
  typeWf : ∀ s < n, TypeWf M (R s)
  ctorWf : ∀ s < n, ∀ c < k s, CtorWf M (Q s c)

section
variable {n : Nat} {R k : Nat → Nat} {Q : Nat → Nat → Nat} {r : RawBlock}

theorem RowsOf.type_get (h : RowsOf M r n R k Q) {s : Nat} (hs : s < n) : r.types[s]? = some (typeOf M (R s)) := by
  rw [h.types, List.getElem?_map, List.getElem?_range hs]; rfl

theorem RowsOf.length (h : RowsOf M r n R k Q) : r.types.length = n := by rw [h.types, List.length_map, List.length_range]

theorem RowsOf.name_inj (h : RowsOf M r n R k Q) {s s' : Nat} (hs : s < n) (hs' : s' < n)
    (e : (typeOf M (R s)).name = (typeOf M (R s')).name) : s = s' := by
  have := h.names
  rw [h.types, List.map_map] at this
  exact List.inj_on_of_nodup_map this (List.mem_range.mpr hs) (List.mem_range.mpr hs') e

theorem RowsOf.ctorsOf (h : RowsOf M r n R k Q) {s : Nat} (hs : s < n) :
    r.ctorsOf (typeOf M (R s)).name = (List.range (k s)).map fun c => ctorOf M (Q s c) := by
  rw [RawBlock.ctorsOf, h.ctors]
  refine filter_part List.nodup_range (List.mem_range.mpr hs) (fun y hy => ?_) fun s' hs' hn y hy => ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    simpa using h.induct s hs c (List.mem_range.mp hc)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    have hs' := List.mem_range.mp hs'
    rw [h.induct s' hs' c (List.mem_range.mp hc)]
    simpa using fun e => hn (h.name_inj hs' hs e)

theorem RowsOf.owner (h : RowsOf M r n R k Q) : ∀ q ∈ r.ctors, ∃ t ∈ r.types, q.induct = t.name := by
  intro q hq
  rw [h.ctors] at hq
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  have hs := List.mem_range.mp hs
  exact ⟨_, List.mem_of_getElem? (h.type_get hs), h.induct s hs c (List.mem_range.mp hc)⟩

theorem block_of_rows (h : Stores M w f.decls) (hP : f.IsTable Φ) (N : Listed M n R k Q) :
    ∃ r, Φ.decl (nameOf M (gcAt M (R 0) 0)) = some (.block r) ∧ blockOf f.look (typeOf M (R 0)) = some r ∧ RowsOf M r n R k Q := by
  have type {s} (hs : s < n) := (info_is h (N.type s hs).1).type (N.type s hs).2
  have ctor {s} (hs : s < n) {c} (hc : c < k s) := (info_is h (N.ctor s hs c hc).1).ctor (N.ctor s hs c hc).2.1
  have safe : .type (typeOf M (R 0)) ∈ f.safe := by
    have := info_mem h (N.type 0 N.pos).1
    rw [(type N.pos).1, N.safe] at this
    exact File.mem_safe.mpr this
  have all : (typeOf M (R 0)).all = (List.range n).map fun s => nameOf M (gcAt M (R s) 0) := by
    show namesOf M _ = _
    rw [namesOf, N.all, List.map_map]; rfl
  have head : (typeOf M (R 0)).all.head? = some (typeOf M (R 0)).name := by
    rw [all]; obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp N.pos); simp [List.range_succ_eq_map]; rfl
  obtain ⟨r, hr⟩ : ∃ r, blockOf f.look (typeOf M (R 0)) = some r := by
    have h1 := hP.lines
    replace h1 : (f.safe.mapM (Info.lines f.look) >>= fun ls => some (ls.flatten ++
      if f.quots.isEmpty then [] else [(`Quot, .quot)])) = some Φ.lines := h1
    obtain ⟨ls, h1, -⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨l, -, h2⟩ := (mapM_some h1).1 _ safe
    simp only [Info.lines, head, ite_true] at h2
    obtain ⟨r, h2, -⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨r, h2⟩
  refine ⟨r, hP.decl_iff.mpr (hP.mem_lines.mpr (.inl ⟨_, safe, [((typeOf M (R 0)).name, .block r)], ?_, .head _⟩)), hr, ?_⟩
  · simp only [Info.lines, head, ite_true, hr]; rfl
  simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
  obtain ⟨types, h1, ctors, h2, rfl⟩ := hr
  rw [all] at h1
  obtain rfl : types = (List.range n).map fun s => typeOf M (R s) := mapM_eq h1 fun s hs t ht => by
    have hs := List.mem_range.mp hs
    obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨h5, h6⟩ := hP.of_look h3
    cases i <;> cases h4
    have := (info_eq h hP (N.type s hs).1 h5 h6).symm.trans (type hs).1
    simp only [Prod.mk.injEq, Info.type.injEq] at this
    exact this.2
  split at h2
  rotate_left
  · cases h2
  next hg =>
  have names : (((List.range n).map fun s => typeOf M (R s)).map (·.name)).Nodup := by
    have := hg.1
    rw [all] at this
    rw [List.map_map]; exact this
  have e : ((List.range n).map fun s => typeOf M (R s)).flatMap (·.ctors) =
      ((List.range n).flatMap fun s => (List.range (k s)).map fun c => (s, c)).map fun x => nameOf M (gcAt M (Q x.1 x.2) 0) := by
    rw [List.flatMap_map, List.map_flatMap]
    refine flatMap_eq fun s hs => ?_
    show namesOf M _ = _
    rw [namesOf, N.ctors s (List.mem_range.mp hs), List.map_map, List.map_map]; rfl
  rw [e] at h2
  have mem {x : Nat × Nat} (hx : x ∈ (List.range n).flatMap fun s => (List.range (k s)).map fun c => (s, c)) : x.1 < n ∧ x.2 < k x.1 := by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨List.mem_range.mp hs, List.mem_range.mp hc⟩
  have h2 := mapM_eq (b := fun x => ctorOf M (Q x.1 x.2)) h2 fun x hx q hq => by
    obtain ⟨hs, hc⟩ := mem hx
    obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨h5, h6⟩ := hP.of_look h3
    cases i <;> cases h4
    have := (info_eq h hP (N.ctor _ hs _ hc).1 h5 h6).symm.trans (ctor hs hc).1
    simp only [Prod.mk.injEq, Info.ctor.injEq] at this
    exact this.2
  refine ⟨N.pos, rfl, ?_, names, fun s hs c hc => ?_, fun s hs => (type hs).2, fun s hs c hc => (ctor hs hc).2⟩
  · rw [h2, List.map_flatMap]
    exact flatMap_eq fun s _ => by rw [List.map_map]; rfl
  · show nameOf M _ = nameOf M _
    rw [(N.ctor s hs c hc).2.2]

end

end Soulgem.R
