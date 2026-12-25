module

public import Soulgem.Theory.Gate.Link
public import Soulgem.Theory.Gate.Single

@[expose] public section

namespace Soulgem

open File (standardAxioms)
open Metalean

variable {Φ : Table} {f : File}

theorem Tree.uses_consts {t : Tree} {n : Name} (h : n ∈ t.uses) : Φ.home n ∈ t.consts Φ := by
  induction t with
  | lit l => exact ⟨n, Literal.names_expand.mp h, rfl⟩
  | bvar | sort => cases h
  | const => cases List.mem_singleton.mp h; exact rfl
  | atom _ A ih => exact ih h
  | app a b i1 i2 | lam a b i1 i2 | pi a b i1 i2 => exact (List.mem_append.mp h).imp i1 i2
  | letE a b c i1 i2 i3 =>
    exact (List.mem_append.mp h).imp (fun h => (List.mem_append.mp h).imp i1 i2) i3
  | proj S i e ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (ih h)

theorem Decl.infos_const (d : Decl) : d.consts = d.infos.map (·.2.const) := by
  cases d <;> simp [Decl.consts, Decl.infos, Info.const, Function.comp_def]

theorem Decl.infos_safe {d : Decl} (h : d.isSafe = true) : ∀ x ∈ d.infos, x.1 = true := by
  cases d with
  | «def» c v h' s l => cases s <;> simp_all [Decl.isSafe, Decl.infos]
  | «inductive» ts cs rs =>
    simp only [Decl.isSafe, Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false] at h
    simp only [Decl.infos, List.mem_append, List.mem_map]
    rintro x ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · simpa using h.1.1 t ht
    · simpa using h.1.2 t ht
    · simpa using h.2 t ht
  | _ => simp_all [Decl.isSafe, Decl.infos]

theorem Decl.const_name {d : Decl} {x : Const} (h : x ∈ d.consts) : x.name ∈ d.names :=
  List.mem_map_of_mem h

namespace Passed

variable (hP : Passed f Φ)
include hP

omit hP in
theorem mem_infos {d : Decl} (hd : d ∈ f.decls) {i : Info} (h : (true, i) ∈ d.infos) : i ∈ f.safe :=
  File.mem_safe.mpr (List.mem_flatMap.mpr ⟨d, hd, h⟩)

def In (b : RawBlock) : Info → Prop
  | .type t => t ∈ b.types
  | .ctor t => t ∈ b.ctors
  | .recursor t => t ∈ b.recs
  | _ => False

theorem member {i : Info} (hi : i ∈ f.safe) (hb : i.inBlock) : ∃ q b, (q, .block b) ∈ Φ.lines ∧ In b i := by
  have h := hP.stray i (List.mem_filter.mpr ⟨hi, hb⟩)
  obtain ⟨⟨q, r⟩, h1, h2⟩ := List.mem_flatMap.mp h
  cases r <;> simp only [List.not_mem_nil] at h2
  rename_i b
  refine ⟨q, b, h1, ?_⟩
  obtain ⟨-, b1, b2, b3⟩ := hP.block h1
  simp only [RawBlock.members, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply] at h2
  rcases h2 with (⟨t, ht, e⟩ | ⟨t, ht, e⟩) | ⟨t, ht, e⟩
  · cases hP.unique (b1 t ht) hi e; exact ht
  · cases hP.unique (b2 t ht) hi e; exact ht
  · cases hP.unique (b3 t ht).1 hi e; exact ht

theorem same {d d' : Decl} (hd : d ∈ f.decls) (hd' : d' ∈ f.decls) {n : Name} (h : n ∈ d.names) (h' : n ∈ d'.names) :
    d = d' := hP.single.once d hd d' hd' n h h'

omit hP in
theorem names_filterMap {g : Name → Option Recursor} (hg : ∀ c r, g c = some r → r.name = c) :
    ∀ l : List Name, ((l.filterMap g).map (·.name)).Sublist l
  | [] => .slnil
  | c :: l => by
    cases h : g c with
    | none => simpa [List.filterMap_cons, h] using (names_filterMap hg l).cons c
    | some r => simpa [List.filterMap_cons, h, hg c r h] using (names_filterMap hg l).cons₂ c

theorem block_of {ts : List IndType} {cs : List Ctor} {rs : List Recursor} (hd : .inductive ts cs rs ∈ f.decls)
    (hs : (Decl.inductive ts cs rs).isSafe = true) {x₀ : Const} (hx : x₀ ∈ (Decl.inductive ts cs rs).consts) :
    ∃ q b, (q, .block b) ∈ Φ.lines ∧ b.types.Perm ts ∧ b.ctors.Perm cs ∧ b.recs.Perm rs ∧
      ∃ t, b.types.head? = some t ∧ t.name = q := by
  have safe {i : Info} {b : Bool} (h : (b, i) ∈ (Decl.inductive ts cs rs).infos) : i ∈ f.safe := by
    have := Decl.infos_safe hs _ h
    simp only at this; subst this
    exact mem_infos hd h
  have at_ {b : Bool} {i : Info} (h : (b, i) ∈ (Decl.inductive ts cs rs).infos) :
      ∃ q b, (q, .block b) ∈ Φ.lines ∧ In b i ∧ (∀ t, t ∈ b.types ↔ t ∈ ts) ∧
        (∀ t ∈ b.ctors, t ∈ cs) ∧ (∀ t ∈ b.recs, t ∈ rs) ∧ ∃ t ∈ ts, t.name = q := by
    have hb : i.inBlock := by
      simp only [Decl.infos, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩ <;> rfl
    obtain ⟨q, b, h1, h2⟩ := hP.member (safe h) hb
    obtain ⟨ts', cs', rs', h3, h4, h5, h6, _, h7⟩ := hP.block_decl h1
    have hn : i.name ∈ (Decl.inductive ts' cs' rs').names := by
      refine Decl.const_name (x := i.const) ?_
      simp only [Decl.consts, List.mem_append, List.mem_map]
      cases i with
      | type t => exact .inl (.inl ⟨t, (h4 t).mp h2, rfl⟩)
      | ctor t => exact .inl (.inr ⟨t, h5 t h2, rfl⟩)
      | recursor t => exact .inr ⟨t, h6 t h2, rfl⟩
      | _ => cases h2
    have hn' : i.name ∈ (Decl.inductive ts cs rs).names :=
      Decl.const_name (by rw [Decl.infos_const]; exact List.mem_map.mpr ⟨_, h, rfl⟩)
    cases hP.same hd h3 hn' hn
    exact ⟨q, b, h1, h2, h4, h5, h6, h7⟩
  rw [Decl.infos_const] at hx
  obtain ⟨⟨_, i₀⟩, hx, -⟩ := List.mem_map.mp hx
  obtain ⟨q, b, h1, -, h2, hc', hr', t₀, ht₀, h3⟩ := at_ hx
  have all {b' : Bool} {i : Info} (h : (b', i) ∈ (Decl.inductive ts cs rs).infos) : In b i := by
    obtain ⟨q', b', h1', h4, h2', -, -, -⟩ := at_ h
    have e {b : RawBlock} (h : ∀ t, t ∈ b.types ↔ t ∈ ts) : t₀.name ∈ b.names := by
      simp only [RawBlock.names, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨t₀, (h t₀).mpr ht₀, rfl⟩)
    cases Table.eq_of_shared Φ.nodup h1 h1' (c := t₀.name) (e h2) (e h2')
    exact h4
  have ht {t} (h : t ∈ ts) : t ∈ b.types := all (i := .type t) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  have hc {t} (h : t ∈ cs) : t ∈ b.ctors := all (i := .ctor t) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
  have hr {t} (h : t ∈ rs) : t ∈ b.recs := all (i := .recursor t) (List.mem_append_right _ (List.mem_map_of_mem h))
  have n1 : (Decl.inductive ts cs rs).names.Nodup := by
    have := hP.twice
    rw [File.infos, List.map_flatMap] at this
    rw [Decl.names, ← Decl.infos_consts]
    exact (List.nodup_flatMap.mp this).1 _ hd
  simp only [Decl.names, Decl.consts, List.map_append, List.map_map] at n1
  obtain ⟨n1, n2, -⟩ := List.nodup_append.mp n1
  obtain ⟨n1, n3, -⟩ := List.nodup_append.mp n1
  have m1 : b.names.Nodup := (List.nodup_flatMap.mp Φ.nodup).1 _ h1
  unfold RawBlock.names at m1
  obtain ⟨m1, m2, -⟩ := List.nodup_append.mp m1
  obtain ⟨m1, m3, -⟩ := List.nodup_append.mp m1
  obtain ⟨t, k1, k2, k3, k4⟩ := hP.block_line h1
  have names : b.types.map (·.name) = t.all := by
    simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k4
    obtain ⟨types, e1, _, _, rfl⟩ := k4
    refine mapM_map (fun c u h => ?_) e1
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact (hP.of_look hj).2
  have m4 : (b.recs.map (·.name)).Nodup := by
    simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k4
    obtain ⟨types, e1, _, _, rfl⟩ := k4
    have e : (types.head?.map (·.nnested)).getD 0 = t.nnested := by
      cases types with
      | nil => rw [← names] at k2; cases k2
      | cons u l =>
        rw [← names] at k2
        obtain ⟨c, _, hc⟩ := (mapM_some e1).2 u (.head _)
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hc
        cases j <;> cases hk
        cases hP.unique (hP.of_look hj).1 k1 ((Option.some.inj k2).trans k3.symm)
        rfl
    have m2 : (recNames t.all t.nnested).Nodup := by
      rw [← names, ← e]; exact m2
    refine (names_filterMap (fun c r h => ?_) _).nodup m2
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact (hP.of_look hj).2
  refine ⟨q, b, h1, (List.perm_ext_iff_of_nodup m1.of_map (.of_map _ n1)).mpr h2,
    (List.perm_ext_iff_of_nodup m3.of_map (.of_map _ n3)).mpr fun t => ⟨hc' t, hc⟩,
    (List.perm_ext_iff_of_nodup m4.of_map (.of_map _ n2)).mpr fun t => ⟨hr' t, hr⟩, ?_⟩
  rw [← names, List.head?_map] at k2
  exact Option.map_eq_some_iff.mp k2

theorem line {d : Decl} (hd : d ∈ f.decls) (hs : d.isSafe = true) {x₀ : Const} (hx : x₀ ∈ d.consts) :
    ∃ q r, (q, r) ∈ Φ.lines ∧ (∀ x ∈ d.consts, Φ.home x.name = q) ∧
      ∀ n ∈ d.uses, Φ.home n = q ∨ Φ.home n ∈ ext Φ q (f.proof q) := by
  have safe {i : Info} {b : Bool} (h : (b, i) ∈ d.infos) : i ∈ f.safe := by
    have := Decl.infos_safe hs _ h
    simp only at this; subst this
    exact mem_infos hd h
  have plain {c : Const} {r : RawDecl} {p : Option Tree} {b : Bool} (h : (b, .plain c r p) ∈ d.infos)
      (h1 : d.consts = [c]) (h2 : ∀ n ∈ d.uses, ∃ t ∈ (Info.plain c r p).trees, n ∈ t.uses)
      (h3 : ∀ t ∈ (Info.plain c r p).trees, t.consts Φ ⊆ ext Φ c.name p) :
      ∃ q r, (q, r) ∈ Φ.lines ∧ (∀ x ∈ d.consts, Φ.home x.name = q) ∧
        ∀ n ∈ d.uses, Φ.home n = q ∨ Φ.home n ∈ ext Φ q (f.proof q) := by
    have hi := safe h
    obtain ⟨k1, k2, k3⟩ := hP.statement hi
    refine ⟨c.name, r, Φ.mem_of_decl k2, by simp [h1, Φ.home_eq k2 k3], fun n hn => .inr ?_⟩
    obtain ⟨t, ht, hn⟩ := h2 n hn
    rw [(hP.plain hi).2]
    exact h3 t ht (Tree.uses_consts hn)
  have decl {c : Const} {r : RawDecl} {p : Option Tree} {b : Bool} (h : (b, .plain c r p) ∈ d.infos) :
      Φ.decl c.name = some r := (hP.plain (safe h)).1
  cases d with
  | «axiom» c u =>
    refine plain (.head _) rfl (by simp [Decl.uses, Decl.consts, Info.trees]) ?_
    simp [Info.trees, ext, decl (.head _), RawDecl.consts]
  | «def» c v h' s l =>
    refine plain (.head _) rfl (by simp [Decl.uses, Decl.consts, Info.trees]) ?_
    simp [Info.trees, ext, decl (.head _), RawDecl.consts]
  | «opaque» c v u l =>
    refine plain (.head _) rfl (by simp [Decl.uses, Decl.consts, Info.trees]) ?_
    simp [Info.trees, ext, decl (.head _), RawDecl.consts]
  | thm c v l =>
    refine plain (.head _) rfl (by simp [Decl.uses, Decl.consts, Info.trees]) ?_
    simp [Info.trees, ext, decl (.head _), RawDecl.consts]
  | quot c k =>
    have hq : (c, k) ∈ f.quots := List.mem_filterMap.mpr ⟨_, safe (.head _), rfl⟩
    have h1 := (hP.quot _ hq).1
    have h2 : (`Quot, .quot) ∈ Φ.lines := hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩)
    have hh {n : Name} (h : n ∈ quotNames) : Φ.home n = `Quot := Φ.home_of_mem h2 h
    have h3 := hP.decl_iff.mpr h2
    have key : c.name ∈ quotNames ∧ ∀ n ∈ c.type.uses, n ∈ quotNames ∨ n = `Eq := by
      simp only [quotType] at h1
      simp only [quotNames]
      repeat' split at h1
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1
      all_goals
        obtain ⟨-, h1⟩ := h1
        refine ⟨by simp_all, ?_⟩
        rw [← h1]; simp [Tree.uses]
    refine ⟨`Quot, .quot, h2, by simp [Decl.consts, hh key.1], fun n hn => ?_⟩
    simp only [Decl.uses, Decl.consts, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hn
    rcases key.2 n hn with h | rfl
    · exact .inl (hh h)
    · exact .inr (by simp [ext, h3, hP.quot_proof h3, RawDecl.consts])
  | «inductive» ts cs rs =>
    obtain ⟨q, b, h1, pt, pc, pr, -⟩ := hP.block_of hd hs hx
    have ht {t} (h : t ∈ ts) : t ∈ b.types := pt.mem_iff.mpr h
    have hc {t} (h : t ∈ cs) : t ∈ b.ctors := pc.mem_iff.mpr h
    have hr {t} (h : t ∈ rs) : t ∈ b.recs := pr.mem_iff.mpr h
    obtain ⟨-, -, -, b3⟩ := hP.block h1
    have h4 := hP.decl_iff.mpr h1
    refine ⟨q, _, h1, fun x hx => Φ.home_of_mem h1 ?_, fun n hn => Classical.or_iff_not_imp_left.mpr fun hq => ?_⟩
    · simp only [Decl.consts, List.mem_append, List.mem_map] at hx
      simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
      rcases hx with (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) | ⟨t, h, rfl⟩
      · exact .inl (.inl ⟨t, ht h, rfl⟩)
      · exact .inl (.inr ⟨t, hc h, rfl⟩)
      · simpa [RawBlock.names, or_assoc] using (b3 t (hr h)).2
    · have tree : ∃ i, (true, i) ∈ (Decl.inductive ts cs rs).infos ∧ ∃ t ∈ i.trees, t ∈ b.trees ∧ n ∈ t.uses := by
        have mark {i} {b' : Bool} (h : (b', i) ∈ (Decl.inductive ts cs rs).infos) : (true, i) ∈ (Decl.inductive ts cs rs).infos := by
          have := Decl.infos_safe hs _ h
          simp only at this; exact this ▸ h
        simp only [Decl.uses, Decl.consts, List.mem_append, List.mem_flatMap, List.mem_map] at hn
        rcases hn with ⟨_, (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) | ⟨t, h, rfl⟩, hn⟩ | ⟨t, h, r, h', hn⟩
        · refine ⟨.type t, mark (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))), t.type, .head _, ?_, hn⟩
          simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.map_append, List.map_map, List.mem_map]
          exact .inl (.inl (.inl ⟨t, ht h, rfl⟩))
        · refine ⟨.ctor t, mark (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))), t.type, .head _, ?_, hn⟩
          simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.map_append, List.map_map, List.mem_map]
          exact .inl (.inl (.inr ⟨t, hc h, rfl⟩))
        · refine ⟨.recursor t, mark (List.mem_append_right _ (List.mem_map_of_mem h)), t.type, .head _, ?_, hn⟩
          simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.map_append, List.map_map, List.mem_map]
          exact .inl (.inr ⟨t, hr h, rfl⟩)
        · refine ⟨.recursor t, mark (List.mem_append_right _ (List.mem_map_of_mem h)), r.rhs,
            .tail _ (List.mem_map_of_mem h'), ?_, hn⟩
          simp only [RawBlock.trees, List.mem_append, List.mem_flatMap, List.mem_map]
          exact .inr ⟨t, hr h, r, h', rfl⟩
      obtain ⟨i, hi, t, h5, h6, h7⟩ := tree
      simp only [ext, h4]
      exact ⟨⟨t, h6, Tree.uses_consts h7⟩, hq⟩

theorem home_decl {b : Name} (hb : Φ.home b ∈ Φ.safe) {d : Decl} (hd : d ∈ f.decls) (hn : b ∈ d.names) :
    d.isSafe = true ∧ ∃ x ∈ d.consts, Φ.home x.name = Φ.home b := by
  obtain ⟨r, hr⟩ := Table.mem_safe.mp hb
  have hdec := hP.mem_declares (hP.decl_iff.mpr hr) rfl
  by_cases hq : r = .quot
  · subst hq
    obtain ⟨c, k, rfl⟩ := hP.single.quot (hP.quot_line hr).2 d hd b hn hdec
    have : b = c.name := by simpa [Decl.names, Decl.consts] using hn
    exact ⟨rfl, c, .head _, by rw [this]⟩
  · obtain ⟨d₁, h1, ⟨x, hx, hxn⟩, h2, -⟩ := hP.line_decl hr hq
    cases hP.same h1 hd (h2 b hdec) hn
    refine ⟨Classical.byContradiction fun hs => ?_, x, hx, by rw [hxn, Φ.home_of_mem hr (hP.own_name hr)]⟩
    have hp := hP.single.pure d h1 (by simpa using hs)
    obtain ⟨i, hi, hin⟩ : ∃ i ∈ f.safe, i.name = Φ.home b := by
      rcases hP.mem_lines.mp hr with ⟨i, hi, ls, e1, e2⟩ | ⟨_, e⟩
      · cases i with
        | plain c d p =>
          cases e1
          simp only [List.mem_singleton, Prod.mk.injEq] at e2
          exact ⟨_, hi, e2.1.symm⟩
        | type t =>
          simp only [Info.lines] at e1
          split at e1
          · obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp e1
            simp only [List.mem_singleton, Prod.mk.injEq] at e2
            exact ⟨_, hi, e2.1.symm⟩
          · cases e1; cases e2
        | _ => cases e1; cases e2
      · exact absurd (Prod.mk.inj e).2 hq
    obtain ⟨d₂, h3, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
    have h5 : i.name ∈ d₂.names := Decl.const_name (by rw [Decl.infos_const]; exact List.mem_map.mpr ⟨_, h4, rfl⟩)
    cases hP.same h3 h1 h5 (by rw [hin, ← hxn]; exact Decl.const_name hx)
    cases hp _ h4

section
variable {B : Blocks Φ} {rank : Name → Nat} {out : Name → Bool} (hm : ∀ c ∈ Φ.safe, Mark B rank out c (f.proof c))
include hm

theorem use {d : Decl} (hd : d ∈ f.decls) (hs : d.isSafe = true) {x : Const} (hx : x ∈ d.consts) :
    Φ.home x.name ∈ Φ.safe ∧ ∀ n ∈ d.uses, Φ.home n ∈ Φ.safe ∧ Reaches Φ f.proof (Φ.home x.name) (Φ.home n) := by
  obtain ⟨q, r, h1, h2, h3⟩ := hP.line hd hs hx
  have hq : q ∈ Φ.safe := Table.mem_safe.mpr ⟨r, h1⟩
  rw [h2 x hx]
  refine ⟨hq, fun n hn => ?_⟩
  rcases h3 n hn with h | h
  · rw [h]; exact ⟨hq, .refl⟩
  · exact ⟨((hm q hq).down _ h).1, .single h⟩

theorem needs_reaches {d : Decl} (hd : d ∈ f.decls) (hs : d.isSafe = true) {x : Const} (hx : x ∈ d.consts)
    {a b : Name} (ha : a ∈ d.names) (h : f.Needs a b) :
    b = a ∨ Φ.home b ∈ Φ.safe ∧ Reaches Φ f.proof (Φ.home x.name) (Φ.home b) := by
  induction h with
  | self => exact .inl rfl
  | step _ hd' hb hc ih =>
    right
    rcases ih with rfl | ⟨h1, h2⟩
    · cases hP.same hd' hd hb ha
      exact (hP.use hm hd hs hx).2 _ hc
    · obtain ⟨hs', y, hy, e⟩ := hP.home_decl h1 hd' hb
      obtain ⟨h3, h4⟩ := (hP.use hm hd' hs' hy).2 _ hc
      exact ⟨h3, h2.trans (e ▸ h4)⟩

omit hP in
theorem out_up {c y : Name} (h : Reaches Φ f.proof c y) (hy : out y = true) : c ∈ Φ.safe → out c = true := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact fun _ => hy
  | head h _ ih => exact fun hc => (hm _ hc).outside.mpr (.inr ⟨_, h, ih ((hm _ hc).down _ h).1⟩)

omit hP in
theorem out_down : ∀ k c, rank c = k → c ∈ Φ.safe → out c = true → ∃ y, Reaches Φ f.proof c y ∧ ExtraAxiom Φ y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c hk hc ho
    rcases (hm c hc).outside.mp ho with h | ⟨a, ha, h⟩
    · exact ⟨c, .refl, h⟩
    · obtain ⟨h1, h2⟩ := (hm c hc).down a ha
      obtain ⟨y, h3, h4⟩ := ih _ (hk ▸ h2) a rfl h1 h
      exact ⟨y, .head ha h3, h4⟩

omit hm in
theorem swap {d : Decl} (hd : d ∈ f.decls) {a t y : Name} (ha : a ∈ d.names) (ht : t ∈ d.names) (h : f.Needs t y) :
    f.Needs a y ∨ y = t := by
  induction h with
  | self => exact .inr rfl
  | step _ hd' hb hc ih =>
    rcases ih with h | rfl
    · exact .inl (.step h hd' hb hc)
    · cases hP.same hd' hd hb ht
      exact .inl (.step .self hd ha hc)

theorem unproved_iff {d : Decl} (hd : d ∈ f.decls) (hs : d.isSafe = true) {x : Const} (hx : x ∈ d.consts)
    {a : Name} (ha : a ∈ d.names) : f.Unproved a ↔ out (Φ.home x.name) = true := by
  have hD : Derivable B f.proof := (AllChecked.of_marks hm).derivable
  have hstd := extraAxiom_iff (hP.standardCopies hD)
  have hq := (hP.use hm hd hs hx).1
  constructor
  · rintro (⟨d', hd', ha', hs'⟩ | ⟨y, hy, ⟨c, u, hc, rfl⟩, hst⟩)
    · cases hP.same hd hd' ha ha'
      rw [hs] at hs'; cases hs'
    · have hcn : c.name ∈ (Decl.axiom c u).names := .head _
      obtain ⟨h1, h2⟩ : Φ.home c.name ∈ Φ.safe ∧ Reaches Φ f.proof (Φ.home x.name) (Φ.home c.name) := by
        rcases hP.needs_reaches hm hd hs hx ha hy with rfl | h
        · cases hP.same hd hc ha hcn
          cases List.mem_singleton.mp hx
          exact ⟨hq, .refl⟩
        · exact h
      have hu : u = false := by simpa [Decl.isSafe] using (hP.home_decl h1 hc hcn).1
      subst hu
      have h3 := hP.statement (mem_infos hc (.head _))
      rw [Φ.home_eq h3.2.1 h3.2.2] at h1 h2
      refine out_up hm h2 ((hm _ h1).outside.mpr (.inl ((hstd _).mpr ⟨⟨_, _, h3.2.1⟩, fun h => hst ?_⟩))) hq
      exact hP.standard_file hc (by simpa [StandardAxioms, standardAxioms] using h)
  · intro ho
    obtain ⟨y, h1, h2⟩ := out_down hm _ _ rfl hq ho
    obtain ⟨⟨ps, A, hy⟩, hn⟩ := (hstd y).mp h2
    have hax := hP.of_axiom hy
    refine .inr ⟨y, ?_, ⟨_, _, hax, rfl⟩, fun h => hn (by simpa [StandardAxioms, standardAxioms] using h.1)⟩
    obtain ⟨r, hr⟩ := Table.mem_safe.mp hq
    have hqq := Φ.home_of_mem hr (hP.own_name hr)
    have hqd : r ≠ .quot → Φ.home x.name ∈ d.names := fun hne => by
      obtain ⟨d₁, k1, ⟨x', hx', e⟩, k2, -⟩ := hP.line_decl hr hne
      cases hP.same k1 hd (k2 _ (hP.mem_declares (hP.decl_iff.mpr hr) rfl)) (Decl.const_name hx)
      exact e ▸ Decl.const_name hx'
    have hneed : f.Needs (Φ.home x.name) y := by
      rcases hP.needs_of_reaches hqq h1 with ⟨n, hn, hh⟩ | ⟨he, h4⟩
      · have := hP.mem_declares hy hh
        simp only [RawDecl.declares, List.mem_singleton] at this
        exact this ▸ hn
      · rw [← he, hy] at h4
        simp [Table.fixed, fixedRecord, he] at h4
    by_cases hne : r = .quot
    · subst hne
      have h3 := hP.decl_iff.mpr hr
      have he := hP.eq (hP.quot_line hr).2
      have he' : Φ.decl `Eq = some (.block (eqRaw Φ.version)) := by rw [he]; simp [Table.fixed, fixedRecord]
      rcases ReflTransGen.cases_head h1 with e | ⟨w, k1, k2⟩
      · rw [e, hy] at h3; cases h3
      · have hw : w = `Eq := by
          have : w = Φ.home `Eq := by simpa [ext, h3, hP.quot_proof h3, RawDecl.consts] using k1
          exact this.trans (Φ.home_of_declares he' (by simp [RawDecl.declares, RawBlock.names, eqRaw]))
        subst hw
        rcases ReflTransGen.cases_head k2 with e | ⟨w, k3, -⟩
        · rw [← e, he'] at hy; cases hy
        · simp only [ext, he'] at k3
          exact absurd (eq_consts he' k3.1) k3.2
    · rcases hP.swap hd ha (hqd hne) hneed with h | rfl
      · exact h
      · cases hP.same hax hd (.head _) (hqd hne)
        cases List.mem_singleton.mp ha
        exact hneed

end

end Passed

end Soulgem
