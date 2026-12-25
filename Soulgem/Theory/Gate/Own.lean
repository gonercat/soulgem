module

public import Soulgem.Theory.Gate.GateFacts
public import Soulgem.Theory.Truth.Main

/-! In a gate table, what the file declares as Lean does is Lean's own record. -/

@[expose] public section

namespace Soulgem

open File (standardAxioms)

open Metalean

variable {Φ : Table} {f : File}

theorem Literal.mem_number {b : Bool} {n : Name} :
    n ∈ names.number b ↔ n = `Nat.zero ∨ b = true ∧ n = `Nat.succ := by
  cases b <;> simp [names.number]

theorem Literal.mem_item {b : Bool} {n : Name} :
    n ∈ names.item b ↔ n = `List.cons ∨ n = `UInt8.ofNat ∨ n = `Nat.zero ∨ b = true ∧ n = `Nat.succ := by
  simp [names.item, mem_number]

theorem natTree_names {k : Nat} {n : Name} : n ∈ (natTree k).names ↔ n = `Nat.zero ∨ k ≠ 0 ∧ n = `Nat.succ := by
  induction k with
  | zero => simp [natTree, Tree.names]
  | succ k ih =>
    simp only [natTree, Tree.names, Set.mem_union, Set.mem_singleton_iff, ih, ne_eq, Nat.add_one_ne_zero,
      not_false_eq_true, true_and]
    tauto

theorem list_names {A : Tree} {ts : List Tree} {n : Name} : n ∈ (Tree.list A ts).names ↔
    n = `List.nil ∨ n ∈ A.names ∨ ts ≠ [] ∧ n = `List.cons ∨ ∃ t ∈ ts, n ∈ t.names := by
  induction ts with
  | nil => simp only [Tree.list, Tree.names, Set.mem_union, Set.mem_singleton_iff]; simp
  | cons a ts ih =>
    simp only [Tree.list, Tree.names, Set.mem_union, Set.mem_singleton_iff, ih]
    simp only [List.mem_cons, exists_eq_or_imp, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    tauto

theorem bytesTree_names {bs : List UInt8} {n : Name} : n ∈ (Tree.bytesTree bs).names ↔
    n ∈ Literal.names.array ∨ bs ≠ [] ∧ n ∈ Literal.names.item (bs.any (· ≠ 0)) := by
  have h : (∃ t ∈ bs.map Tree.byte, n ∈ t.names) ↔
      bs ≠ [] ∧ (n = `UInt8.ofNat ∨ n = `Nat.zero) ∨ (bs.any (· ≠ 0)) = true ∧ n = `Nat.succ := by
    simp only [List.mem_map, exists_exists_and_eq_and, Tree.names, Set.mem_union, Set.mem_singleton_iff, natTree_names,
      List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, h | h | ⟨h, h'⟩⟩
      · exact .inl ⟨List.ne_nil_of_mem hb, .inl h⟩
      · exact .inl ⟨List.ne_nil_of_mem hb, .inr h⟩
      · exact .inr ⟨⟨b, hb, fun e => h (by rw [e]; rfl)⟩, h'⟩
    · rintro (⟨h, h'⟩ | ⟨⟨b, hb, h⟩, h'⟩)
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨b, hb, h'.imp_right .inl⟩
      · exact ⟨b, hb, .inr (.inr ⟨fun e => h (UInt8.toNat_inj.mp e), h'⟩)⟩
  have h0 : (bs.any (· ≠ 0)) = true → bs ≠ [] := by rintro h rfl; simp at h
  simp only [Tree.bytesTree, Tree.names, Set.mem_union, Set.mem_singleton_iff, list_names, h, Literal.mem_item,
    Literal.names.array, List.mem_cons, List.not_mem_nil, or_false, ne_eq, List.map_eq_nil_iff] at h0 ⊢
  tauto

theorem utf8_positive {cs : List Char} :
    ((Tree.utf8Of cs).any (· ≠ 0)) = true → (cs.any (·.toNat ≠ 0)) = true := by
  simp only [List.any_eq_true, List.mem_flatMap, decide_eq_true_eq]
  rintro ⟨b, ⟨c, hc, hb⟩, h⟩
  refine ⟨c, hc, fun e => h ?_⟩
  obtain rfl : c = Char.ofNat 0 := Char.toNat_inj.mp e
  have : String.utf8EncodeChar (Char.ofNat 0) = [0] := by decide
  rw [this] at hb
  exact List.mem_singleton.mp hb

theorem charTree_names {cs : List Char} {n : Name} : (∃ t ∈ cs.map Tree.charTree, n ∈ t.names) ↔
    cs ≠ [] ∧ (n = `Char.ofNat ∨ n = `Nat.zero) ∨ (cs.any (·.toNat ≠ 0)) = true ∧ n = `Nat.succ := by
  simp only [List.mem_map, exists_exists_and_eq_and, Tree.names, Set.mem_union, Set.mem_singleton_iff,
    natTree_names, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, h | h | ⟨h, h'⟩⟩
    · exact .inl ⟨List.ne_nil_of_mem hb, .inl h⟩
    · exact .inl ⟨List.ne_nil_of_mem hb, .inr h⟩
    · exact .inr ⟨⟨b, hb, h⟩, h'⟩
  · rintro (⟨h, h'⟩ | ⟨⟨b, hb, h⟩, h'⟩)
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨b, hb, h'.imp_right .inl⟩
    · exact ⟨b, hb, .inr (.inr ⟨h, h'⟩)⟩

theorem utf8Of_ne_nil {cs : List Char} (h : cs ≠ []) : Tree.utf8Of cs ≠ [] := fun e => by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
  have h2 := congrArg List.length (List.flatMap_eq_nil_iff.mp e c hc)
  simp only [String.length_utf8EncodeChar, List.length_nil] at h2
  have := c.utf8Size_pos; omega

theorem strTree_names {cs : List Char} {n : Name} (h0 : cs ≠ []) :
    n ∈ Literal.names.array ∨ n = `Char.ofNat ∨ n ∈ Literal.names.item (cs.any (·.toNat ≠ 0)) ∨ n = `Char ↔
      n ∈ (Tree.bytesTree (Tree.utf8Of cs)).names ∨ n ∈ (Tree.list Tree.char (cs.map Tree.charTree)).names := by
  have h1 := utf8_positive (cs := cs)
  have hA : n = `List.nil → n ∈ Literal.names.array := by rintro rfl; simp [Literal.names.array]
  have hc : Tree.char.names = {`Char} := rfl
  have h2 := utf8Of_ne_nil h0
  have h3 : cs.map Tree.charTree ≠ [] := by simpa using h0
  simp only [bytesTree_names, list_names, charTree_names, Literal.mem_item, hc, Set.mem_singleton_iff, h0, h2, h3, ne_eq,
    not_false_eq_true, true_and]
  generalize (n ∈ Literal.names.array) = a, (n = `Char.ofNat) = b, (n = `List.cons) = c, (n = `UInt8.ofNat) = d,
    (n = `Nat.zero) = e, (n = `Nat.succ) = g, (n = `Char) = i, (n = `List.nil) = j at *
  tauto

theorem Literal.names_expand {l : Literal} {n : Name} : n ∈ l.names ↔ n ∈ (Φ.expand l).names := by
  cases l with
  | nat k => simp [Literal.names, mem_number, Table.expand, natTree_names]
  | bytes bs =>
    rw [Table.expand, bytesTree_names, Literal.names, List.mem_append]
    split <;> simp [*]
  | str s =>
    by_cases hs : s = ""
    · subst hs
      simp only [Table.expand, Tree.strTree, Tree.names, Set.mem_union, Set.mem_singleton_iff, bytesTree_names,
        list_names, Literal.names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ite_true]
      simp [Tree.utf8Of, Literal.names.array]
      tauto
    · have h := strTree_names (n := n) (cs := s.toList) (by simpa using hs)
      simp only [Table.expand, Tree.strTree, Tree.names, Set.mem_union, Set.mem_singleton_iff, or_assoc,
        Literal.names, List.mem_append, List.mem_cons, List.not_mem_nil, false_or, hs, ite_false] at h ⊢
      generalize (n ∈ Literal.names.array) = a, (n = `Char.ofNat) = b, (n ∈ (Tree.bytesTree _).names) = c,
        (n ∈ (Tree.list _ _).names) = d, (n ∈ Literal.names.item _) = f, (n = `String.ofByteArray) = i,
        (n = `ByteArray.IsValidUTF8.intro) = j, (n = `Eq.refl) = k, (n = `Char) = e, (n = `ByteArray) = g at h ⊢
      tauto

theorem Tree.names_uses {t : Tree} {n : Name} (h : n ∈ t.names) : n ∈ t.uses := by
  induction t <;> simp_all [Tree.names, Tree.uses] <;> tauto

theorem Tree.names_consts {t : Tree} {n : Name} (h : n ∈ t.names) : Φ.home n ∈ t.consts Φ := by
  induction t <;> simp_all [Tree.names, Tree.consts] <;> tauto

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

theorem eq_consts (h : Φ.decl `Eq = some (.block (eqRaw Φ.version))) {y : Name}
    (hy : y ∈ (RawDecl.block (eqRaw Φ.version)).consts Φ) : y = `Eq := by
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

theorem nonempty_consts (h : Φ.decl `Nonempty = some (.block (nonemptyRaw Φ.version))) {y : Name}
    (hy : y ∈ (RawDecl.block (nonemptyRaw Φ.version)).consts Φ) : y = `Nonempty := by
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
    · cases hd.symm.trans h1
      have e2 := home h2 (by simp [RawBlock.names, iffRaw])
      have e3 := home h3 (by simp [RawBlock.names, eqRaw])
      simp [RawDecl.consts, propextRaw, Tree.consts, e2, e3] at hy
      tauto
    · cases hd.symm.trans h2; exact .inr (.inl (iff_consts h2 hy))
    · cases hd.symm.trans h3; exact .inr (.inr (eq_consts h3 hy))
  · obtain ⟨h1, h2⟩ := h
    rcases ha with rfl | rfl
    · cases hd.symm.trans h1
      have e2 := home h2 (by simp [RawBlock.names, nonemptyRaw])
      simp [RawDecl.consts, choiceRaw, Tree.consts, e2] at hy
      tauto
    · cases hd.symm.trans h2; exact .inr (nonempty_consts h2 hy)
  · obtain ⟨h1, h2, h3⟩ := h
    have e2 := home h2 (by simp [RawBlock.names, eqRaw])
    rcases ha with rfl | rfl | rfl
    · cases hd.symm.trans h1
      have e3 := Φ.home_of_declares h3 (c := `Quot) (by simp [RawDecl.declares, quotNames])
      have e4 := Φ.home_of_declares h3 (c := `Quot.mk) (by simp [RawDecl.declares, quotNames])
      simp [RawDecl.consts, quotSoundRaw, Tree.consts, e2, e3, e4] at hy
      tauto
    · cases hd.symm.trans h2; exact .inr (.inl (eq_consts h2 hy))
    · cases hd.symm.trans h3
      simp [RawDecl.consts, e2] at hy
      exact .inr (.inl hy)

theorem blockOf_spec {look : Name → Option Info} {t : IndType} {b : RawBlock}
    (h : blockOf look t = some b) :
    (∀ t' ∈ b.types, ∃ c ∈ t.all, look c = some (.type t')) ∧
    (∀ c ∈ t.all, ∃ t' ∈ b.types, look c = some (.type t')) ∧
    (∀ t' ∈ b.ctors, ∃ t₁ ∈ b.types, ∃ c ∈ t₁.ctors, look c = some (.ctor t')) ∧
    ∀ t' ∈ b.recs, ∃ c ∈ recNames t.all t.nnested, look c = some (.recursor t') := by
  simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨types, h1, ctors, h2, rfl⟩ := h
  refine ⟨fun t' ht => ?_, fun c hc => ?_, fun t' ht => ?_, fun t' ht => ?_⟩
  · obtain ⟨c, hc, h⟩ := (mapM_some h1).2 t' ht
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact ⟨c, hc, hj⟩
  · obtain ⟨t', ht, h⟩ := (mapM_some h1).1 c hc
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact ⟨t', ht, hj⟩
  · split at h2
    swap
    · cases h2
    obtain ⟨c, hc, h⟩ := (mapM_some h2).2 t' ht
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t₁, h3, h4⟩ := List.mem_flatMap.mp hc
    cases j <;> cases hk
    exact ⟨t₁, h3, c, h4, hj⟩
  · obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp ht
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact ⟨c, hc, hj⟩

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
  obtain ⟨t, ht, hh, hq, hb⟩ := hP.block_line h
  obtain ⟨h1, h1', h2, h3⟩ := blockOf_spec hb
  obtain ⟨d, hd, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp ht)
  cases d <;> simp [Decl.infos] at h4
  rename_i ts cs rs
  have hw := (hP.whole _ hd).1
  have mem {x : Bool × Info} (h : x ∈ (Decl.inductive ts cs rs).infos) : x ∈ f.infos :=
    List.mem_flatMap.mpr ⟨_, hd, h⟩
  have old {c : Name} {i : Info} (h : f.look c = some i) : (true, i) ∈ f.infos ∧ i.name = c :=
    ⟨File.mem_safe.mp (hP.of_look h).1, (hP.of_look h).2⟩
  have h5 : ∀ t' ∈ b.types, t' ∈ ts := by
    intro t' ht'
    obtain ⟨c, hc, hl⟩ := h1 t' ht'
    obtain ⟨t₂, h6, h7⟩ := List.mem_map.mp ((hw t h4.1).2.1 c hc)
    obtain ⟨h8, h9⟩ := old hl
    have := hP.unique_info (y := (!t₂.isUnsafe, .type t₂)) h8
      (mem (by simp [Decl.infos, h6])) (h9.trans h7.symm)
    simp only [Prod.mk.injEq, Info.type.injEq] at this
    exact this.2 ▸ h6
  have h5' : ∀ u ∈ ts, u ∈ b.types := by
    intro u hu
    obtain ⟨t', h6, h7⟩ := h1' _ ((hw t h4.1).2.2.1 u hu)
    obtain ⟨h8, h9⟩ := old h7
    have := hP.unique_info (y := (!u.isUnsafe, .type u)) h8 (mem (by simp [Decl.infos, hu])) h9
    simp only [Prod.mk.injEq, Info.type.injEq] at this
    exact this.2 ▸ h6
  have names : b.types.map (·.name) = t.all := by
    simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨types, e1, _, _, rfl⟩ := hb
    refine mapM_map (fun c u h => ?_) e1
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp h
    cases j <;> cases hk
    exact (old hj).2
  have nnested : b.nnested = t.nnested := by
    obtain ⟨_ | ⟨u, l⟩, _, _⟩ := b
    · rw [← names] at hh; cases hh
    · have e : u.name = t.name := by rw [← names] at hh; exact (Option.some.inj hh).trans hq.symm
      obtain ⟨c, _, hl⟩ := h1 u (.head _)
      cases hP.unique_info (old hl).1 (File.mem_safe.mp ht) e
      rfl
  refine ⟨ts, cs, rs, hd, fun t' => ⟨h5 t', h5' t'⟩, fun t' ht' => ?_, fun t' ht' => ?_,
    names ▸ nnested ▸ (hw t h4.1).2.2.2.2 (hh.trans (congrArg some hq.symm)), t, h4.1, hq⟩
  · obtain ⟨t₁, h6, c, hc, hl⟩ := h2 t' ht'
    obtain ⟨t₂, h7, h8⟩ := List.mem_map.mp ((hw t₁ (h5 t₁ h6)).2.2.2.1 c hc)
    obtain ⟨h9, h10⟩ := old hl
    have := hP.unique_info (y := (!t₂.isUnsafe, .ctor t₂)) h9
      (mem (by simp [Decl.infos, h7])) (h10.trans h8.symm)
    simp only [Prod.mk.injEq, Info.ctor.injEq] at this
    exact this.2 ▸ h7
  · obtain ⟨c, hc, hl⟩ := h3 t' ht'
    obtain ⟨t₂, h7, h8⟩ := List.mem_map.mp ((hw t h4.1).2.2.2.2 (hh.trans (congrArg some hq.symm)) c hc)
    obtain ⟨h9, h10⟩ := old hl
    have := hP.unique_info (y := (!t₂.isUnsafe, .recursor t₂)) h9
      (mem (by simp [Decl.infos, h7])) (h10.trans h8.symm)
    simp only [Prod.mk.injEq, Info.recursor.injEq] at this
    exact this.2 ▸ h7

theorem line_decl {q : Name} {r : RawDecl} (h : (q, r) ∈ Φ.lines) (hr : r ≠ .quot) :
    ∃ d ∈ f.decls, (∃ x ∈ d.consts, x.name = q) ∧ (∀ n ∈ r.declares q, n ∈ d.names) ∧
      ∀ y ∈ ext Φ q (f.proof q), ∃ n ∈ d.uses, Φ.home n = y := by
  have hq := hP.decl_iff.mpr h
  cases r with
  | quot => exact absurd rfl hr
  | block b =>
    obtain ⟨ts, cs, rs, hd, h1, h2, h3, h4, t, ht, hq'⟩ := hP.block_decl h
    refine ⟨_, hd, ⟨t.toConst, by simp [Decl.consts]; exact .inl ⟨t, ht, rfl⟩, hq'⟩, fun n hn => ?_, fun y hy => ?_⟩
    · simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map] at hn
      simp only [Decl.names, Decl.consts, List.map_append, List.map_map, List.mem_append, List.mem_map]
      rcases hn with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hn
      · exact .inl (.inl ⟨t, (h1 t).mp ht, rfl⟩)
      · exact .inl (.inr ⟨t, h2 t ht, rfl⟩)
      · exact .inr (List.mem_map.mp (h4 n hn))
    · simp only [ext, hq] at hy
      obtain ⟨A, hA, hy⟩ := hy.1
      obtain ⟨n, hn, hh⟩ := Tree.consts_uses hy
      refine ⟨n, ?_, hh⟩
      simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.mem_map, List.mem_flatMap,
        List.map_append, List.map_map] at hA
      simp only [Decl.uses, Decl.consts, List.mem_append, List.mem_flatMap, List.mem_map]
      rcases hA with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, r, hr, rfl⟩
      · exact .inl ⟨_, .inl (.inl ⟨t, (h1 t).mp ht, rfl⟩), hn⟩
      · exact .inl ⟨_, .inl (.inr ⟨t, h2 t ht, rfl⟩), hn⟩
      · exact .inl ⟨_, .inr ⟨t, h3 t ht, rfl⟩, hn⟩
      · exact .inr ⟨t, h3 t ht, r, hr, hn⟩
  | «axiom» | «def» | «opaque» | thm =>
    all_goals
      rcases hP.mem_lines.mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h'⟩
      swap
      · cases h'
      cases i with
      | plain c d p =>
        cases h1
        simp only [List.mem_singleton, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
        refine ⟨d', hd, ⟨c, ?_, rfl⟩, ?_, fun y hy => ?_⟩
        · cases d' <;> simp [Decl.infos] at h3 <;> simp [Decl.consts, h3]
        · intro n hn
          simp only [RawDecl.declares, List.mem_singleton] at hn
          subst hn
          cases d' <;> simp [Decl.infos] at h3 <;> simp [Decl.names, Decl.consts, h3]
        · simp only [ext, hq, (hP.plain hi).2] at hy
          cases d' <;> simp [Decl.infos] at h3
          all_goals
            first
            | obtain ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h3
            | obtain ⟨_, rfl, ⟨rfl, rfl⟩, rfl⟩ := h3
            | obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h3
            simp only [RawDecl.consts, Set.mem_union, Set.mem_empty_iff_false, or_false] at hy
            simp only [Decl.uses, Decl.consts, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.mem_append]
            first
            | (rcases hy with hy | hy <;> obtain ⟨n, hn, hh⟩ := Tree.consts_uses hy
               exacts [⟨n, .inl hn, hh⟩, ⟨n, .inr hn, hh⟩])
            | (obtain ⟨n, hn, hh⟩ := Tree.consts_uses hy
               exact ⟨n, by simp [hn], hh⟩)
      | type t =>
        simp only [Info.lines] at h1
        split at h1
        · obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
          simp at h2
        · cases h1; cases h2
      | _ => cases h1; cases h2

theorem quot_line {q : Name} (h : (q, .quot) ∈ Φ.lines) : q = `Quot ∧ f.quots ≠ [] := by
  rcases hP.mem_lines.mp h with ⟨i, hi, ls, h1, h2⟩ | ⟨h1, h2⟩
  · cases i with
    | plain c d p =>
      cases h1
      simp only [List.mem_singleton, Prod.mk.injEq] at h2
      obtain ⟨d', _, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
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
  · cases h2; exact ⟨rfl, h1⟩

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
  induction h with
  | refl => exact .inl ⟨t, .self, ht⟩
  | @tail x y _ hxy ih =>
    have hxy : y ∈ ext Φ x (f.proof x) := hxy
    cases hd : Φ.decl x with
    | none => simp [ext, hd] at hxy
    | some r =>
      have hl := hP.decl_iff.mp hd
      rcases ih with ⟨n, hn, hh⟩ | ⟨rfl, he⟩
      · by_cases hr : r = .quot
        · subst hr
          have he := hP.eq (hP.quot_line hl).2
          have he' : Φ.decl `Eq = some (.block (eqRaw Φ.version)) := by
            rw [he]; simp [Table.fixed, fixedRecord]
          have : y = Φ.home `Eq := by
            simpa [ext, hd, hP.quot_proof hd, RawDecl.consts] using hxy
          right
          refine ⟨this.trans ?_, he⟩
          exact Φ.home_of_declares he' (by simp [RawDecl.declares, RawBlock.names, eqRaw])
        · obtain ⟨d, h1, _, h2, h3⟩ := hP.line_decl hl hr
          obtain ⟨m, hm, hy⟩ := h3 y hxy
          exact .inl ⟨m, .step hn h1 (h2 n (hP.mem_declares hd hh)) hm, hy⟩
      · right
        have he' : Φ.decl `Eq = some (.block (eqRaw Φ.version)) := by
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

theorem standard_file {c : Const} (h : .axiom c false ∈ f.decls) (hc : c.name ∈ standardAxioms) :
    f.Standard c.name := by
  have h1 := hP.usualAxiom _ h hc
  have key : ∀ n ∈ c.name :: c.type.uses, f.Usual n := fun n hn d hd hnd => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hnd
    exact d.usual_iff.mp (h1.2 d hd ⟨x, hx, hn⟩)
  refine ⟨hc, key _ (.head _), fun c' u hc' hn n hu => ?_⟩
  have := hP.unique_info (x := (!u, .plain c' (.axiom c'.params c'.type) none))
    (y := (!false, .plain c (.axiom c.params c.type) none))
    (List.mem_flatMap.mpr ⟨_, hc', by simp [Decl.infos]⟩)
    (List.mem_flatMap.mpr ⟨_, h, by simp [Decl.infos]⟩) hn
  simp only [Prod.mk.injEq, Info.plain.injEq] at this
  exact key n (.tail _ (this.2.1 ▸ hu))

theorem plain_safe {c : Const} {d : RawDecl} {p : Option Tree} (h : .plain c d p ∈ f.safe) :
    c.name ∈ Φ.safe := Table.mem_safe.mpr ⟨d, Φ.mem_of_decl (hP.plain h).1⟩

theorem declared {B : Blocks Φ} {pf : Name → Option Tree} (hD : Derivable B pf) {c : Name}
    {d : RawDecl} (hd : Φ.decl c = some d) {n : Name}
    (hn : Φ.home n ∈ d.consts Φ ∨ d.statement ≠ none ∧ ∃ t ∈ pf c, Φ.home n ∈ t.consts Φ) :
    ∃ x ∈ Φ.lines, n ∈ x.2.declares x.1 := by
  have hc : c ∈ Φ.safe := Table.mem_safe.mpr ⟨d, Φ.mem_of_decl hd⟩
  have hs : Φ.home n ∈ Φ.safe := by
    by_cases h : Φ.home n = c
    · rwa [h]
    refine hD.1 c hc _ ?_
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
theorem home_of_fixed {h c : Name} {v : Version} {d : RawDecl} (hd : fixedRecord v h = some d)
    (hc : c ∈ d.declares h) (hs : c ∈ [`Eq, `Iff, `Nonempty, `Quot]) : h = c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases fixedRecord_cases hd with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    rcases hs with rfl | rfl | rfl | rfl <;>
    simp_all [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw,
      nonemptyRaw, natRaw, falseRaw, quotNames]

theorem standard {c : Name} (hc : c ∈ StandardAxioms) {ps : List Name} {A : Tree} (hd : Φ.decl c = some (.axiom ps A))
    (hD : ∀ a ∈ A.names, ∃ x ∈ Φ.lines, a ∈ x.2.declares x.1) : IsStandard Φ c := by
  have hc' : c ∈ standardAxioms := by simpa [StandardAxioms, standardAxioms] using hc
  have hf := hP.of_axiom hd
  have h1 := hP.usualAxiom _ hf hc'
  have own {n : Name} (hn : n ∈ c :: A.uses) {x} (hx : x ∈ Φ.lines) (hnx : n ∈ x.2.declares x.1) :
      Φ.Own n := by
    refine hP.own_of_usual (fun d hd hnd => ?_) hx hnx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hnd
    exact d.usual_iff.mp (h1.2 d hd ⟨y, hy, hn⟩)
  have h0 : Φ.decl c = Φ.fixed c := by
    have := own (.head _) (Φ.mem_of_decl hd) (by simp [RawDecl.declares])
    rwa [Table.Own, Φ.home_eq hd rfl] at this
  have named {a : Name} (ha : a ∈ A.names) (hs : a ∈ [`Eq, `Iff, `Nonempty, `Quot]) :
      Φ.decl a = Φ.fixed a := by
    obtain ⟨x, hx, hax⟩ := hD a ha
    have h2 := own (.tail _ (Tree.names_uses ha)) hx hax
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
      · exact named (by simp [propextRaw, Tree.names]) (by simp)
      · exact named (by simp [propextRaw, Tree.names]) (by simp)
    · rcases ha with rfl | rfl
      · exact h0
      · exact named (by simp [choiceRaw, Tree.names]) (by simp)
    · rcases ha with rfl | rfl | rfl
      · exact h0
      · exact named (by simp [quotSoundRaw, Tree.names]) (by simp)
      · exact named (by simp [quotSoundRaw, Tree.names]) (by simp)
  have self : c ∈ standardNeeds c := by
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl <;> simp [standardNeeds]
  refine ⟨hc, fun a ha => h a ?_⟩
  induction ha with
  | refl => exact self
  | tail _ hs ih =>
    obtain ⟨d, h1, h2⟩ := hs
    exact standardNeeds_closed hc' h ih h1 h2

theorem standardCopies {B : Blocks Φ} {pf : Name → Option Tree} (hD : Derivable B pf) :
    StandardCopies Φ :=
  fun _ hc ⟨_, _, hd⟩ => hP.standard hc hd fun _ ha => hP.declared hD hd (.inl (Tree.names_consts ha))

end Passed

end Soulgem
