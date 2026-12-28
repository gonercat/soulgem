module

public import Soulgem.Theory.Gate.GateFacts
public import Soulgem.Theory.Truth.Truth
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Truth.Words
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate

/-! In a gate table, what the file declares as Lean does is Lean's own record. -/

@[expose] public section

namespace Soulgem

open File (standardAxioms)

variable {Φ : Table} {f : File}

theorem Literal.mem_number {b : Bool} {n : Name} :
    n ∈ names.number b ↔ n = `Nat.zero ∨ b = true ∧ n = `Nat.succ := by
  cases b <;> simp [names.number]

theorem natTree_names {k : Nat} {n : Name} : n ∈ (natTree k).names ↔ n = `Nat.zero ∨ k ≠ 0 ∧ n = `Nat.succ := by
  induction k <;> simp_all [natTree, Tree.names] <;> grind [natTree, Tree.names]

theorem list_names {A : Tree} {ts : List Tree} {n : Name} : n ∈ (Tree.list A ts).names ↔
    n = `List.nil ∨ n ∈ A.names ∨ ts ≠ [] ∧ n = `List.cons ∨ ∃ t ∈ ts, n ∈ t.names := by
  induction ts <;> simp_all [Tree.list, Tree.names] <;> grind [Tree.list, Tree.names]

theorem bytesTree_names {bs : List UInt8} {n : Name} : n ∈ (Tree.bytesTree bs).names ↔
    n ∈ (Literal.bytes bs).names := by
  have h : (∃ t ∈ bs.map Tree.byte, n ∈ t.names) ↔
      bs ≠ [] ∧ (n = `UInt8.ofNat ∨ n = `Nat.zero) ∨ (bs.any (· ≠ 0)) = true ∧ n = `Nat.succ := by
    simp only [List.some_map, Tree.names, Set.mem, natTree_names,
      List.any_eq_true, decide_eq_true_eq]
    constructor
    · grind
    · rintro (⟨h, h'⟩ | ⟨⟨b, hb, h⟩, h'⟩)
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨b, hb, h'.imp_right .inl⟩
      · exact ⟨b, hb, .inr (.inr ⟨fun e => h (UInt8.toNat_inj.mp e), h'⟩)⟩
  have h0 : (bs.any (· ≠ 0)) = true → bs ≠ [] := by rintro h rfl; simp at h
  simp only [Tree.bytesTree, Tree.names, Set.mem, list_names, h, Literal.names, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, ne_eq, List.map_eq_nil_iff] at h0 ⊢
  by_cases hb : bs = [] <;> simp only [hb, ite_true, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Literal.mem_number] <;> grind

theorem charTree_names {cs : List Char} {n : Name} : (∃ t ∈ cs.map Tree.charTree, n ∈ t.names) ↔
    cs ≠ [] ∧ (n = `Char.ofNat ∨ n = `Nat.zero) ∨ (cs.any (·.toNat ≠ 0)) = true ∧ n = `Nat.succ := by
  simp only [List.some_map, Tree.names, Set.mem,
    natTree_names, List.any_eq_true, decide_eq_true_eq]
  constructor
  · grind
  · rintro (⟨h, h'⟩ | ⟨⟨b, hb, h⟩, h'⟩)
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨b, hb, h'.imp_right .inl⟩
    · exact ⟨b, hb, .inr (.inr ⟨h, h'⟩)⟩

theorem Literal.names_expand {l : Literal} {n : Name} : n ∈ l.names ↔ n ∈ (Φ.expand l).names := by
  cases l with
  | nat k => simp [Literal.names, mem_number, Table.expand, natTree_names]
  | bytes bs => exact bytesTree_names.symm
  | str s =>
    have h0 : (s.toList.any (·.toNat ≠ 0)) = true → s ≠ "" := by rintro h rfl; simp at h
    simp only [Table.expand, Tree.strTree, Tree.names, Set.mem, list_names, charTree_names, Literal.names, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, ne_eq, List.map_eq_nil_iff, String.toList_eq_nil_iff] at h0 ⊢
    by_cases hs : s = "" <;> simp only [hs, ite_true, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Literal.mem_number] <;> grind

theorem Tree.names_consts {t : Tree} {n : Name} (h : n ∈ t.names) : Φ.home n ∈ t.consts Φ := by
  induction t <;> simp_all [Tree.names, Tree.consts] <;> grind

theorem Tree.consts_uses {t : Tree} {y : Name} (h : y ∈ t.consts Φ) : ∃ n ∈ t.uses, Φ.home n = y := by
  induction t with
  | lit l =>
    obtain ⟨n, hn, rfl⟩ := h
    exact ⟨n, Literal.names_expand.mpr hn, rfl⟩
  | atom _ _ ih => exact ih h
  | bvar | sort => cases h
  | const c ls => exact ⟨c, .head _, h.symm⟩
  | app a b ha hb | lam a b ha hb | pi a b ha hb =>
    rcases h with h | h
    · obtain ⟨n, h1, h2⟩ := ha h; exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := hb h; exact ⟨n, List.mem_append_right _ h1, h2⟩
  | letE a v b ha hv hb =>
    rcases h with (h | h) | h
    · obtain ⟨n, h1, h2⟩ := ha h
      exact ⟨n, List.mem_append_left _ (List.mem_append_left _ h1), h2⟩
    · obtain ⟨n, h1, h2⟩ := hv h
      exact ⟨n, List.mem_append_left _ (List.mem_append_right _ h1), h2⟩
    · obtain ⟨n, h1, h2⟩ := hb h; exact ⟨n, List.mem_append_right _ h1, h2⟩
  | proj S i e ih =>
    rcases h with h | h
    · exact ⟨S, .head _, h.symm⟩
    · obtain ⟨n, h1, h2⟩ := ih h; exact ⟨n, .tail _ h1, h2⟩

def standardNeeds (c : Name) : List Name :=
  if c = `propext then [`propext, `Iff, `Eq]
  else if c = `Classical.choice then [`Classical.choice, `Nonempty]
  else [`Quot.sound, `Eq, `Quot]

theorem eq_consts {p : Name} (h : Φ.decl `Eq = some (.block (eqRaw Φ.version p))) {y : Name}
    (hy : y ∈ (RawDecl.block (eqRaw Φ.version p)).consts Φ) : y = `Eq := by
  have h1 := Φ.home_of_declares h (c := `Eq) (by simp [RawDecl.declares, RawBlock.names, eqRaw])
  have h2 := Φ.home_of_declares h (c := `Eq.refl)
    (by simp [RawDecl.declares, RawBlock.names, eqRaw])
  simpa [RawDecl.consts, RawBlock.trees, RawBlock.members, eqRaw, Tree.consts, h1, h2] using hy

theorem iff_consts (h : Φ.decl `Iff = some (.block (iffRaw Φ.version))) {y : Name}
    (hy : y ∈ (RawDecl.block (iffRaw Φ.version)).consts Φ) : y = `Iff := by
  have h1 := Φ.home_of_declares h (c := `Iff) (by simp [RawDecl.declares, RawBlock.names, iffRaw])
  have h2 := Φ.home_of_declares h (c := `Iff.intro)
    (by simp [RawDecl.declares, RawBlock.names, iffRaw])
  simpa [RawDecl.consts, RawBlock.trees, RawBlock.members, iffRaw, Tree.consts, h1, h2] using hy

theorem nonempty_consts {p : Name} (h : Φ.decl `Nonempty = some (.block (nonemptyRaw Φ.version p))) {y : Name}
    (hy : y ∈ (RawDecl.block (nonemptyRaw Φ.version p)).consts Φ) : y = `Nonempty := by
  have h1 := Φ.home_of_declares h (c := `Nonempty)
    (by simp [RawDecl.declares, RawBlock.names, nonemptyRaw])
  have h2 := Φ.home_of_declares h (c := `Nonempty.intro)
    (by simp [RawDecl.declares, RawBlock.names, nonemptyRaw])
  generalize Φ.version = v at hy
  cases v <;>
    simpa [RawDecl.consts, RawBlock.trees, RawBlock.members, nonemptyRaw, Tree.consts, h1, h2]
      using hy

theorem standardNeeds_closed {c : Name} (hc : c ∈ standardAxioms)
    (h : ∀ a ∈ standardNeeds c, Φ.decl a = Φ.fixed a) {a : Name} (ha : a ∈ standardNeeds c)
    {d : RawDecl} (hd : Φ.decl a = some d) {y : Name} (hy : y ∈ d.consts Φ) :
    y ∈ standardNeeds c := by
  have home {q : Name} {b : RawBlock} (h : Φ.decl q = some (.block b)) (hq : q ∈ b.names) :
      Φ.home q = q := Φ.home_of_declares h hq
  simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp [standardNeeds, Table.fixed, fixedRecord] at h ha ⊢
  · obtain ⟨h1, h2, h3⟩ := h
    rcases ha with rfl | rfl | rfl
    · simp_all [RawBlock.names, iffRaw, eqRaw, RawDecl.consts, propextRaw, Tree.consts]
    · cases hd.symm.trans h2; exact .inr (.inl (iff_consts h2 hy))
    · cases hd.symm.trans h3; exact .inr (.inr (eq_consts h3 hy))
  · obtain ⟨h1, h2⟩ := h
    rcases ha with rfl | rfl
    · simp_all [RawBlock.names, nonemptyRaw, RawDecl.consts, choiceRaw, Tree.consts]
    · cases hd.symm.trans h2; exact .inr (nonempty_consts h2 hy)
  · obtain ⟨h1, h2, h3⟩ := h
    have e2 := home h2 (by simp [RawBlock.names, eqRaw])
    rcases ha with rfl | rfl | rfl
    · cases hd.symm.trans h1
      have e3 := Φ.home_of_declares h3 (c := `Quot) (by simp [RawDecl.declares, quotNames])
      have e4 := Φ.home_of_declares h3 (c := `Quot.mk) (by simp [RawDecl.declares, quotNames])
      simp_all [RawDecl.consts, quotSoundRaw, Tree.consts]
    · cases hd.symm.trans h2; exact .inr (.inl (eq_consts h2 hy))
    simp_all [RawDecl.consts]

theorem blockOf_spec {look : Name → Option Info} {t : IndType} {b : RawBlock} (h : blockOf look t = some b) :
    (∀ t' ∈ b.types, ∃ c ∈ t.all, look c = some (.type t')) ∧
    (∀ c ∈ t.all, ∃ t' ∈ b.types, look c = some (.type t')) ∧
    (∀ t' ∈ b.ctors, ∃ t₁ ∈ b.types, ∃ c ∈ t₁.ctors, look c = some (.ctor t')) ∧
    ∀ t' ∈ b.recs, ∃ c ∈ recNames t.all t.nnested, look c = some (.recursor t') := by
  simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨types, h1, ctors, h2, rfl⟩ := h
  split at h2
  · have := mapM_some h1; have := mapM_some h2
    simp only [Info.type?_eq, Info.ctor?_eq, List.mem_flatMap, List.mem_filterMap, Info.recursor?_eq] at *
    grind
  · cases h2

namespace Passed

variable (hP : Passed f Φ)
include hP

theorem unique_info {x y : Bool × Info} (hx : x ∈ f.infos) (hy : y ∈ f.infos)
    (h : x.2.name = y.2.name) : x = y :=
  List.inj_on_of_nodup_map hP.twice hx hy h

theorem block_decl {q : Name} {b : RawBlock} (h : (q, .block b) ∈ Φ.lines) :
    ∃ ts cs rs, .inductive ts cs rs ∈ f.decls ∧ (∀ t, t ∈ b.types ↔ t ∈ ts) ∧ (∀ t ∈ b.ctors, t ∈ cs) ∧
      (∀ t ∈ b.recs, t ∈ rs) ∧ (∀ n ∈ recNames (b.types.map (·.name)) b.nnested, n ∈ rs.map (·.name)) ∧
      ∃ t ∈ ts, t.name = q := by
  obtain ⟨t, ht, rfl, H⟩ := hP.holding h
  obtain ⟨d, hd, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp ht)
  cases d <;> simp [Decl.infos] at h4
  rename_i ts cs rs
  have hw := (hP.whole _ hd).1
  have hh : t.all.head? = some t.name := by rw [← H.names, List.head?_map, H.head]; rfl
  have own {i : Info} (h : i ∈ f.safe) {x : Bool × Info} (hx : x ∈ (Decl.inductive ts cs rs).infos) (e : x.2.name = i.name) : x.2 = i :=
    congrArg Prod.snd (hP.unique_info (List.mem_flatMap.mpr ⟨_, hd, hx⟩) (File.mem_safe.mp h) e)
  have h5 : ∀ u ∈ b.types, u ∈ ts := fun u hu => by
    obtain ⟨v, h6, h7⟩ := List.mem_map.mp ((hw t h4.1).2.1 _ (H.names ▸ List.mem_map_of_mem hu))
    cases own (H.type u hu) (x := (!v.isUnsafe, .type v)) (by simp [Decl.infos, h6]) h7; exact h6
  refine ⟨ts, cs, rs, hd, fun u => ⟨h5 u, fun hu => ?_⟩, fun k hk => ?_, fun r hr => ?_, ?_, t, h4.1, rfl⟩
  · obtain ⟨v, h6, h7⟩ := List.mem_map.mp (H.names ▸ (hw t h4.1).2.2.1 u hu)
    cases own (H.type v h6) (x := (!u.isUnsafe, .type u)) (by simp [Decl.infos, hu]) h7.symm; exact h6
  · obtain ⟨c, hc, hl⟩ := (mapM_some H.ctors).2 k hk
    obtain ⟨u, h6, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨h8, rfl⟩ := hP.of_look (Info.ctor?_eq.mp hl)
    obtain ⟨v, h9, h7⟩ := List.mem_map.mp ((hw u (h5 u h6)).2.2.2.1 _ hc)
    cases own h8 (x := (!v.isUnsafe, .ctor v)) (by simp [Decl.infos, h9]) h7; exact h9
  · obtain ⟨c, hc, hl⟩ := List.mem_filterMap.mp (H.recs ▸ hr)
    obtain ⟨h8, rfl⟩ := hP.of_look (Info.recursor?_eq.mp hl)
    obtain ⟨v, h9, h7⟩ := List.mem_map.mp ((hw t h4.1).2.2.2.2 hh _ hc)
    cases own h8 (x := (!v.isUnsafe, .recursor v)) (by simp [Decl.infos, h9]) h7; exact h9
  · rw [H.names, RawBlock.nnested, H.head]; exact (hw t h4.1).2.2.2.2 hh

theorem line_decl {q : Name} {r : RawDecl} (h : (q, r) ∈ Φ.lines) (hr : r ≠ .quot) :
    ∃ d ∈ f.decls, (∃ x ∈ d.consts, x.name = q) ∧ (∀ n ∈ r.declares q, n ∈ d.names) ∧
      ∀ y ∈ ext Φ q (f.proof q), ∃ n ∈ d.uses, Φ.home n = y := by
  have hq := hP.decl_iff.mpr h
  cases r with
  | quot => exact absurd rfl hr
  | block b =>
    obtain ⟨ts, cs, rs, hd, h1, h2, h3, h4, t, ht, hq'⟩ := hP.block_decl h
    refine ⟨_, hd, ⟨t.toConst, by simp [Decl.consts]; exact .inl ⟨t, ht, rfl⟩, hq'⟩, fun n hn => ?_, fun y hy => ?_⟩
    · grind [RawDecl.declares, RawBlock.names, Decl.names, Decl.consts]
    · simp only [ext, hq] at hy
      obtain ⟨A, hA, hy⟩ := hy.1
      obtain ⟨n, hn, hh⟩ := Tree.consts_uses hy
      refine ⟨n, ?_, hh⟩
      simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.mem_map, List.mem_flatMap,
        List.map_append, List.map_map] at hA
      grind [Decl.uses, Decl.consts]
  | «axiom» | «def» | «opaque» | thm =>
    all_goals
      obtain @⟨d', c, _, p, hd, h3⟩ := hP.source h
      refine ⟨d', hd, ⟨c, ?_, rfl⟩, ?_, fun y hy => ?_⟩
      · cases d' <;> simp [Decl.infos] at h3 <;> simp [Decl.consts, h3]
      · intro n hn
        cases List.mem_singleton.mp hn
        cases d' <;> simp [Decl.infos] at h3 <;> simp [Decl.names, Decl.consts, h3]
      · simp only [ext, hq, (hP.plain (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, h3⟩))).2] at hy
        cases d' <;> simp [Decl.infos] at h3
        all_goals
          first
          | obtain ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h3
          | obtain ⟨_, rfl, ⟨rfl, rfl⟩, rfl⟩ := h3
          | obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h3
          simp only [RawDecl.consts, Set.mem, or_false] at hy
          grind [Decl.uses, Decl.consts, Tree.consts_uses]

theorem quot_line {q : Name} (h : (q, .quot) ∈ Φ.lines) : q = `Quot ∧ f.quots ≠ [] := by
  cases hP.source h with
  | plain _ h => cases Decl.infos_statement h
  | quot h1 => exact ⟨rfl, h1⟩

theorem quot_proof {q : Name} (h : Φ.decl q = some .quot) : f.proof q = none := by
  unfold File.proof
  split
  · next c d p hl =>
    obtain ⟨h1, h2⟩ := hP.of_look hl
    have h2 : c.name = q := h2
    have h3 := (hP.plain h1).1
    rw [h2, h] at h3
    cases h3
    obtain ⟨d', _, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp h1)
    cases Decl.infos_statement h4
  · rfl

theorem mem_declares {n y : Name} {r : RawDecl} (h : Φ.decl y = some r) (hn : Φ.home n = y) : n ∈ r.declares y :=
  Table.mem_declares_of hP.own_name h hn

theorem needs_of_reaches {t y : Name} (ht : Φ.home t = t) (h : Reaches Φ f.proof t y) :
    (∃ n, f.Needs t n ∧ Φ.home n = y) ∨ y = `Eq ∧ Φ.decl `Eq = Φ.fixed `Eq := by
  refine h.keeps (P := fun x => (∃ n, f.Needs t n ∧ Φ.home n = x) ∨ x = `Eq ∧ Φ.decl `Eq = Φ.fixed `Eq) ?_ (.inl ⟨t, .self, ht⟩)
  intro x y ih hxy
  have hxy : y ∈ ext Φ x (f.proof x) := hxy
  cases hd : Φ.decl x with
  | none => simp [ext, hd] at hxy
  | some r =>
    have hl := hP.decl_iff.mp hd
    rcases ih with ⟨n, hn, hh⟩ | ⟨rfl, he⟩
    · by_cases hr : r = .quot
      · subst hr
        have he := hP.eq (hP.quot_line hl).2
        have he' : Φ.decl `Eq = some (.block (eqRaw Φ.version (Φ.levelOf `Eq))) := by
          rw [he]; simp [Table.fixed, fixedRecord]
        have : y = Φ.home `Eq := by
          simpa [ext, hd, hP.quot_proof hd, RawDecl.consts] using hxy
        right
        refine ⟨this.trans ?_, he⟩
        exact Φ.home_of_declares he' (by simp [RawDecl.declares, RawBlock.names, eqRaw])
      grind [line_decl, File.Needs.step, mem_declares]
    · right
      have he' : Φ.decl `Eq = some (.block (eqRaw Φ.version (Φ.levelOf `Eq))) := by
        rw [he]; simp [Table.fixed, fixedRecord]
      simp only [ext, he'] at hxy
      exact absurd (eq_consts he' hxy.1) hxy.2

omit hP in
theorem usual_of {c : Name} (h : f.Usual c) {d : Decl} (hd : d ∈ f.decls) (hc : c ∈ d.names) :
    d.usual := d.usual_iff.mpr (h d hd hc)

theorem own_of_usual {c : Name} (h : f.Usual c) {x : Name × RawDecl} (hx : x ∈ Φ.lines)
    (hc : c ∈ x.2.declares x.1) : Φ.Own c := by
  by_cases hr : x.2 = .quot
  · obtain ⟨q, r⟩ := x
    cases hr
    unfold Table.Own
    rw [Φ.home_of_mem hx hc, hP.decl_iff.mpr hx]
    obtain rfl := (hP.quot_line hx).1
    simp [Table.fixed, fixedRecord]
  · obtain ⟨d, hd, ⟨k, hk, hq⟩, h1, _⟩ := hP.line_decl (q := x.1) (r := x.2) hx hr
    have h2 := hP.usual d hd (usual_of h hd (h1 c hc)) k hk
    rw [hq, Φ.home_of_mem hx (hP.own_name hx)] at h2
    unfold Table.Own
    rwa [Φ.home_of_mem hx hc]

theorem plain_safe {c : Const} {d : RawDecl} {p : Option Tree} (h : .plain c d p ∈ f.safe) :
    c.name ∈ Φ.safe := Table.mem_safe.mpr ⟨d, Φ.mem_of_decl (hP.plain h).1⟩

theorem declared {pf : Name → Option Tree} (hD : ClosedSet Φ pf Φ.safe) {c : Name}
    {d : RawDecl} (hd : Φ.decl c = some d) {n : Name}
    (hn : Φ.home n ∈ d.consts Φ ∨ d.statement ≠ none ∧ ∃ t ∈ pf c, Φ.home n ∈ t.consts Φ) :
    ∃ x ∈ Φ.lines, n ∈ x.2.declares x.1 := by
  have hc : c ∈ Φ.safe := Table.mem_safe.mpr ⟨d, Φ.mem_of_decl hd⟩
  have hs : Φ.home n ∈ Φ.safe := by
    by_cases h : Φ.home n = c
    · rwa [h]
    refine hD c hc _ ?_
    unfold ext
    rw [hd]
    rcases hn with hn | ⟨h1, t, ht, hn⟩
    · cases d <;> first | exact .inl hn | exact ⟨hn, h⟩
    · rw [Option.mem_def] at ht
      cases d <;> first | exact absurd rfl h1 | (rw [ht]; exact .inr hn)
  obtain ⟨d', hd'⟩ := Table.mem_safe.mp hs
  cases h : Φ.lines.find? fun x => decide (n ∈ x.2.declares x.1) with
  | some x => exact ⟨x, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  | none =>
    have hh : Φ.home n = n := by simp [Table.home, h]
    rw [hh] at hd'
    exact ⟨_, hd', hP.own_name hd'⟩

omit hP in
theorem needs_self {c : Name} (hc : c ∈ standardAxioms) : c ∈ standardNeeds c := by
  grind [standardAxioms, standardNeeds]

theorem standard {c : Name} (hc' : c ∈ standardAxioms) (hs : ∀ a ∈ standardNeeds c, f.Usual a) {ps : List Name} {A : Tree} (hd : Φ.decl c = some (.axiom ps A))
    (hD : ∀ a ∈ A.names, ∃ x ∈ Φ.lines, a ∈ x.2.declares x.1) : IsStandard Φ c := by
  have hc : c ∈ StandardAxioms := by simpa [StandardAxioms, standardAxioms] using hc'
  have own {n : Name} (hn : n ∈ standardNeeds c) {x} (hx : x ∈ Φ.lines) (hnx : n ∈ x.2.declares x.1) :
      Φ.Own n := hP.own_of_usual (hs n hn) hx hnx
  have h0 : Φ.decl c = Φ.fixed c := by
    have := own (needs_self hc') (Φ.mem_of_decl hd) (by simp [RawDecl.declares])
    rwa [Table.Own, Φ.home_eq hd rfl] at this
  have named {a : Name} (ha : a ∈ A.names) (h1 : a ∈ standardNeeds c) (hs : a ∈ [`Eq, `Iff, `Nonempty, `Quot]) :
      Φ.decl a = Φ.fixed a := by
    obtain ⟨x, hx, hax⟩ := hD a ha
    have h2 := own h1 hx hax
    have h3 := Φ.home_of_mem hx hax
    rw [Table.Own, h3] at h2
    have h4 := home_of_fixed (h2.symm.trans (hP.decl_iff.mpr hx)) hax hs
    rwa [h4] at h2
  have h : ∀ a ∈ standardNeeds c, Φ.decl a = Φ.fixed a := by
    have h5 := h0.symm.trans hd
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl <;> simp [Table.fixed, fixedRecord] at h5 <;>
      obtain ⟨-, rfl⟩ := h5 <;> intro a ha <;> simp [standardNeeds] at ha
    · rcases ha with rfl | rfl | rfl
      · exact h0
      · exact named (by simp [propextRaw, Tree.names]) (by simp [standardNeeds]) (by simp)
      · exact named (by simp [propextRaw, Tree.names]) (by simp [standardNeeds]) (by simp)
    · rcases ha with rfl | rfl
      · exact h0
      · exact named (by simp [choiceRaw, Tree.names]) (by simp [standardNeeds]) (by simp)
    · rcases ha with rfl | rfl | rfl
      · exact h0
      · exact named (by simp [quotSoundRaw, Tree.names]) (by simp [standardNeeds]) (by simp)
      · exact named (by simp [quotSoundRaw, Tree.names]) (by simp [standardNeeds]) (by simp)
  refine ⟨hc, fun a ha => h a ?_⟩
  exact ha.keeps (P := (· ∈ standardNeeds c)) (fun _ _ ih ⟨_, h1, h2⟩ => standardNeeds_closed hc' h ih h1 h2) (needs_self hc')

end Passed

end Soulgem
