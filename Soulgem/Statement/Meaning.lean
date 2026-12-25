module

public import Soulgem.Statement.FormatFacts
public import Soulgem.Checker.Report.Output
public import Soulgem.Theory.Gate.Link

/-! No line of a file and no member of an object goes unread, no printed line is the beginning of a longer one, and no record needs itself. -/

@[expose] public section

namespace Soulgem

def State.size (σ : State) : Nat :=
  σ.names.size + σ.levels.size + σ.terms.size + σ.decls.size

theorem State.entry_size {σ τ : State} {key kind : String} {i : Nat} {v : Json}
    (h : σ.entry key i kind v = some τ) : τ.size = σ.size + 1 := by
  unfold State.entry at h
  split at h
  all_goals first
    | cases h; done
    | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, h⟩ := h
      split at h
      · cases h
      · next hi =>
        cases h
        simp only [State.size, Std.HashMap.size_insert, hi, ite_false]
        omega

theorem State.line_size {σ τ : State} {j : Json} (h : σ.line j = some τ) : τ.size = σ.size + 1 := by
  unfold State.line at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, _, h⟩ := h
    cases h
    simp only [State.size, Array.size_push]
    omega
  · split at h <;>
    · obtain ⟨i, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact entry_size h
  · cases h

theorem lines_size {ls : List (List Char)} {σ τ : State}
    (h : ls.foldlM State.lineText σ = some τ) : τ.size = σ.size + ls.length := by
  induction ls generalizing σ with
  | nil => cases h; rfl
  | cons l ls ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨σ', h1, h2⟩ := h
    obtain ⟨j, _, h1⟩ := Option.bind_eq_some_iff.mp h1
    rw [ih h2, State.line_size h1, List.length_cons]
    omega

theorem lines_join (s : List Char) :
    (lines s).flatMap (· ++ ['\n']) = s ∨ (lines s).flatMap (· ++ ['\n']) = s ++ ['\n'] := by
  induction s with
  | nil => simp [lines]
  | cons c s ih =>
    unfold lines
    split
    · next h => subst h; simpa using ih
    · split
      · next h => rw [h] at ih; cases s <;> simp_all
      · next h => rw [h] at ih; simpa using ih

/-- The lines of `s` are `s`, up to a missing last newline; the first is the header, and the others are as many as the table entries and
declarations that they define. Two entries are there from the start. -/
theorem denotes_accounts {b : Bytes} {f : File} (h : Denotes b f) :
    ∃ (s : String) (l : List Char) (ls : List (List Char)) (σ : State),
      s.toByteArray.data.toList = b ∧
      ((l :: ls).flatMap (· ++ ['\n']) = s.toList ∨
        (l :: ls).flatMap (· ++ ['\n']) = s.toList ++ ['\n']) ∧
      Json.parse l = some (.obj [("meta", .obj f.header)]) ∧
      ls.foldlM State.lineText {} = some σ ∧ σ.decls.toList = f.decls ∧
      ls.length + 2 = σ.names.size + σ.levels.size + σ.terms.size + f.decls.length := by
  obtain ⟨s, hs, h⟩ := denotes_iff.mp h
  unfold File.read at h
  have hj := lines_join s.toList
  split at h
  · cases h
  · next l ls hl =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨hd, h1, σ, h2, rfl⟩ := h
    refine ⟨s, l, ls, σ, hs, hl ▸ hj, ?_, h2, rfl, ?_⟩
    · unfold readHeader at h1
      split at h1
      · next e => cases h1; exact e
      · cases h1
    · have := lines_size h2
      have h0 : State.size {} = 2 := by simp [State.size, Std.HashMap.size_insert]
      simp only [State.size] at this
      simp only [Array.length_toList]
      simp only [State.size] at h0
      omega

theorem perm_of_subset {α : Type} {l m : List α} (hl : l.Nodup) (h : ∀ a ∈ l, a ∈ m)
    (hn : m.length = l.length) : m.Perm l := by
  induction l generalizing m with
  | nil => rw [List.eq_nil_of_length_eq_zero hn]
  | cons a l ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h a (by simp))
    rw [List.nodup_cons] at hl
    refine List.perm_middle.trans (.cons a (ih hl.2 (fun b hb => ?_) (by simp at hn ⊢; omega)))
    have := h b (by simp [hb])
    have hne : b ≠ a := fun e => hl.1 (e ▸ hb)
    simpa [hne] using this

theorem mem_of_lookup {kvs : List (String × Json)} {k : String} {v : Json}
    (h : kvs.lookup k = some v) : (k, v) ∈ kvs := by
  induction kvs with
  | nil => simp at h
  | cons x kvs ih =>
    obtain ⟨k', v'⟩ := x
    by_cases e : k = k'
    · subst e; simp at h; simp [h]
    · have : (k == k') = false := by simpa using e
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_of_mem {kvs : List (String × Json)} (hn : (kvs.map (·.1)).Nodup) {k : String}
    {v : Json} (h : (k, v) ∈ kvs) : kvs.lookup k = some v := by
  induction kvs with
  | nil => simp at h
  | cons x kvs ih =>
    obtain ⟨k', v'⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists] at hn
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have : (k == k') = false := by simpa using fun e : k = k' => hn.1 v (e ▸ h)
      simp only [List.lookup_cons, this]
      exact ih hn.2 h

/-- `fields` succeeds exactly when the members are the wanted keys with their values, in some order:
no key is missing, repeated or unknown. -/
theorem Json.fields_iff {keys : List String} (hk : keys.Nodup) {kvs : List (String × Json)}
    {vs : List Json} : Json.fields keys (.obj kvs) = some vs ↔
      vs.length = keys.length ∧ kvs.Perm (keys.zip vs) := by
  have hz : ∀ vs : List Json, vs.length = keys.length → (keys.zip vs).map (·.1) = keys :=
    fun vs h => List.map_fst_zip (by omega)
  simp only [Json.fields]
  constructor
  · intro h
    split at h
    · next hl =>
      rw [mapM_some_iff] at h
      have hv : vs.length = keys.length := by simpa using (congrArg List.length h).symm
      refine ⟨hv, perm_of_subset ?_ ?_ (by simp [hl, hv])⟩
      · have := hz vs hv ▸ hk
        exact (List.pairwise_map.mp this).imp fun h e => h (congrArg _ e)
      rintro ⟨k, v⟩ hm
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
      simp only [List.getElem_zip, Prod.mk.injEq] at e
      have h1 := congrArg (·[i]?) h
      simp only [List.length_zip] at hi
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < keys.length by omega),
        List.getElem?_eq_getElem (show i < vs.length by omega), Option.map_some, e.1, e.2,
        Option.some.injEq] at h1
      exact mem_of_lookup h1
    · cases h
  · rintro ⟨hv, hp⟩
    have hn : (kvs.map (·.1)).Nodup := (hp.map (·.1)).nodup_iff.mpr (by rw [hz vs hv]; exact hk)
    rw [ite_eq_left_of_eq_true _ _ (by simp [hp.length_eq, hv]), mapM_some_iff]
    refine List.ext_getElem (by simp [hv]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map]
    exact lookup_of_mem hn (hp.mem_iff.mpr (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))

theorem name_head : ∀ {a : Name} {b : UInt8} {r : Bytes}, shownName a = b :: r → b = 46 ∨ b = 35
  | .anonymous, _, _, h => by cases h
  | .str p s, b, r, h | .num p s, b, r, h => by
    cases e : shownName p with
    | nil => simp only [shownName, e, List.nil_append, List.cons.injEq] at h; simp [← h.1]
    | cons c t =>
      simp only [shownName, e, List.cons_append, List.cons.injEq] at h
      exact h.1 ▸ name_head e

theorem spaced_prefix {l m : List Word} {t : Word} (hl : ∀ w ∈ l, ' ' ∉ w) (hm : ∀ w ∈ m, ' ' ∉ w)
    (h : spaced l ++ t = spaced m) : ∃ m', m = l ++ m' := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons a l ih =>
    cases m with
    | nil => simp [spaced] at h
    | cons b m =>
      simp only [spaced, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨rfl, h⟩ := space_split a b _ _ (hl a (.head _)) (hm b (.head _)) h
      obtain ⟨m', rfl⟩ := ih (fun w hw => hl w (.tail _ hw)) (fun w hw => hm w (.tail _ hw)) (by simpa [spaced] using h)
      exact ⟨m', rfl⟩

theorem digits_head (n : Nat) : ∃ d r, digits n = d :: r ∧ 48 ≤ d.toNat ∧ d.toNat < 58 := by
  cases h : digits n with
  | nil =>
    have : n.repr.toList = [] := List.map_eq_nil_iff.mp h
    rw [Nat.toList_repr] at this
    exact absurd this Nat.toDigits_ne_nil
  | cons d r => exact ⟨d, r, rfl, digits_range (n := n) (by simp [h])⟩

/-- What ends in ` ;` is not the beginning of a longer `TRUE` or `UNPROVED` line. -/
theorem Line.whole {l : Line} (hl : (∃ a, l = .unproved a) ∨ ∃ φ, l = .true φ) {p t : Bytes}
    (h : p ++ 32 :: 59 :: t = l.text) : t = [] := by
  rcases hl with ⟨a, rfl⟩ | ⟨φ, rfl⟩
  · have h : p ++ 32 :: 59 :: t = (word "UNPROVED").map byte ++ 32 :: (shownName a ++ 32 :: [59]) := by
      simpa [text, word, byte] using h
    have hU : (32 : UInt8) ∉ (word "UNPROVED").map byte := by decide
    have first {r : Bytes} (h : 59 :: r = shownName a ++ 32 :: [59]) : False := by
      cases e : shownName a with
      | nil => simp [e] at h
      | cons b s =>
        rw [e] at h
        have := name_head e
        rw [← (List.cons.inj h).1] at this
        revert this; decide
    by_cases hp : (32 : UInt8) ∈ p
    · obtain ⟨p, q, rfl, hp1⟩ := List.eq_append_cons_of_mem hp
      rw [List.append_assoc] at h
      have h := (byte_split hp1 hU h).2
      by_cases hq : (32 : UInt8) ∈ q
      · obtain ⟨q, r, rfl, hq1⟩ := List.eq_append_cons_of_mem hq
        have h := (byte_split hq1 (name_space a) (by simpa using h)).2
        have := congrArg List.length h
        simp at this; omega
      · simpa using (byte_split hq (name_space a) h).2
    · exact (first (byte_split hp hU h).2).elim
  · obtain ⟨u, v, h1, h2, h3⟩ := List.append_eq_map_iff.mp h
    obtain ⟨c, v, rfl, -, h3⟩ := List.map_eq_cons_iff.mp h3
    obtain ⟨d, v, rfl, h4, rfl⟩ := List.map_eq_cons_iff.mp h3
    have hd := trueText_ascii φ d (h1 ▸ by simp)
    obtain rfl : d = ';' := by
      have h4 := congrArg UInt8.toNat h4
      simp only [byte, UInt8.toNat_ofNat'] at h4
      rw [Nat.mod_eq_of_lt (by omega)] at h4
      exact Char.ext (UInt32.toNat_inj.mp h4)
    rw [trueText_whole (φ := φ) (p := u ++ [c]) (t := v) (by simpa using h1.symm)]
    rfl

theorem name_alone (a : Name) {l : Bytes} (h : (32 : UInt8) ∈ l) : ¬ l <:+: shownName a :=
  fun h' => name_space a (h'.subset h)

namespace Output

variable {Typed : File → Prop} {input : Option Bytes} {r : Output}

theorem lines_cut : ∀ (ls : List Line) (out : Bytes), (∀ l ∈ ls, lineEnd ∉ l.text) →
    out <+: printLines (ls.map Line.text) → ∃ k, completeLines out = (ls.take k).map Line.text
  | [], out, _, h => ⟨0, by rw [List.prefix_nil.mp h]; rfl⟩
  | l :: ls, out, he, ⟨t, h⟩ => by
    have hl := he l (.head _)
    simp only [printLines, List.map_cons, List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
    · by_cases hw : w = []
      · subst hw
        refine ⟨1, ?_⟩
        have := completeLines_printLines [l.text] (by simpa using hl) .nil (by simp)
        simp [printLines] at this
        simp at h1; rw [← h1]; simpa using this
      · refine ⟨0, completeLines_tail _ _ fun hn => ?_⟩
        obtain ⟨w', c, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
        rw [List.concat_eq_append, ← List.append_assoc] at h1
        exact hl ((List.append_inj' h1 rfl).1 ▸ List.mem_append_left _ hn)
    · obtain ⟨k, hk⟩ := lines_cut ls w (fun l h => he l (.tail _ h)) ⟨t, h2.symm⟩
      refine ⟨k + 1, ?_⟩
      have := completeLines_go l.text .nil w hl
      rw [h1, completeLines, List.append_assoc, List.singleton_append, this, hk]
      rfl

theorem Holds.accept_whole (hr : r.Holds Typed input) {out : Bytes} (h : out <+: r.text) {n k : Nat}
    (hl : (Line.accept n k).text ∈ completeLines out) :
    ∃ ls, r = accept n ls ∧ k = ls.length ∧ completeLines out = r.lines.map Line.text := by
  obtain ⟨j, hj⟩ := lines_cut r.lines out hr.ends h
  rw [hj] at hl
  obtain ⟨m, hm, h2⟩ := List.mem_map.mp hl
  cases Line.text_inj h2
  cases r with
  | accept n' ls =>
    have no : ∀ i, Line.accept n k ∉ ls.take i := fun i h => by
      obtain ⟨_, _, _, _, _, _, h2, _⟩ := hr
      exact h2 _ (List.mem_of_mem_take h)
    have h1 := List.mem_of_mem_take hm
    simp only [lines, List.mem_append, List.mem_singleton, Line.accept.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1.resolve_left (by simpa using no ls.length)
    refine ⟨ls, rfl, rfl, ?_⟩
    rw [hj]
    by_cases hlen : (accept n ls).lines.length ≤ j
    · rw [List.take_of_length_le hlen]
    · simp only [lines, List.length_append, List.length_singleton] at hlen
      unfold lines at hm
      rw [List.take_append_of_le_length (by omega)] at hm
      exact absurd hm (no j)
  | other c ts => simpa [lines] using List.mem_of_mem_take hm

end Output

open Metalean

variable {Φ : Table}

/-- What a placed record reaches is placed, and it does not reach itself. -/
theorem Derives.acyclic {B : Blocks Φ} {pf : Name → Option Tree} {ζ : Sigs} {E : Env ζ} {pl : Place}
    (h : Derives B pf E pl) : ∀ c, (pl c).isSome →
      (∀ y, Reaches Φ pf c y → (pl y).isSome) ∧ ∀ y ∈ ext Φ c (pf c), ¬ Reaches Φ pf y c := by
  induction h with
  | nil => intro c hc; cases hc
  | @snoc ζ E pl c₀ d sig e _ hn _ _ _ _ hx ih =>
    have old {c : Name} (hc : (pl c).isSome) : (Function.update pl c₀ (some E.size) c).isSome := by
      by_cases h : c = c₀
      · simp [h]
      · rwa [Function.update_of_ne h]
    have new : ¬ (pl c₀).isSome := by simp [hn]
    intro c hc
    by_cases h : c = c₀
    · subst h
      refine ⟨fun y hy => ?_, fun y hy hr => new ((ih y (hx y hy)).1 c hr)⟩
      rcases ReflTransGen.cases_head hy with rfl | ⟨a, ha, hr⟩
      · exact hc
      · exact old ((ih a (hx a ha)).1 y hr)
    · rw [Function.update_of_ne h] at hc
      exact ⟨fun y hy => old ((ih c hc).1 y hy), (ih c hc).2⟩

theorem Derivable.acyclic {B : Blocks Φ} {pf : Name → Option Tree} (hD : Derivable B pf) {c y : Name}
    (hc : c ∈ Φ.safe) (hy : y ∈ ext Φ c (pf c)) : ¬ Reaches Φ pf y c := by
  obtain ⟨_, _, _, h1, h2⟩ := hD.2 _ subset_rfl hD.1
  exact (h1.acyclic c ((h2 c).mpr hc)).2 y hy

theorem Tree.lit_consts {t : Tree} {l : Literal} (hl : l ∈ t.lits) {n : Name}
    (hn : n ∈ (Φ.expand l).names) : Φ.home n ∈ t.consts Φ := by
  induction t with
  | lit l' => cases hl; exact ⟨n, hn, rfl⟩
  | _ => simp_all [Tree.lits, Tree.consts] <;> tauto

variable {f : File}

namespace Passed

variable (hP : Passed f Φ)

include hP in
/-- A literal in a checked axiom, definition, theorem or opaque constant, its proof included: each
constant that the literal stands for is declared, and none of them needs that record. -/
theorem literal {B : Blocks Φ} (hD : Derivable B f.proof) {c : Const} {d : RawDecl}
    {p : Option Tree} (h : .plain c d p ∈ f.safe) {t : Tree} (ht : t ∈ (Info.plain c d p).trees)
    {l : Literal} (hl : l ∈ t.lits) {n : Name} (hn : n ∈ (Φ.expand l).names) :
    (∃ x ∈ Φ.lines, n ∈ x.2.declares x.1) ∧ ¬ Reaches Φ f.proof (Φ.home n) c.name := by
  have ⟨h1, h2⟩ := hP.plain h
  obtain ⟨_, _, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp h)
  have hs := Decl.infos_statement h3
  have hh := Tree.lit_consts hl hn
  have key : Φ.home n ∈ d.consts Φ ∨ d.statement ≠ none ∧
      ∃ t ∈ f.proof c.name, Φ.home n ∈ t.consts Φ := by
    rw [h2]
    cases d <;> simp_all [Info.trees, RawDecl.statement, RawDecl.consts] <;> grind
  refine ⟨hP.declared hD h1 key, hD.acyclic (hP.plain_safe h) ?_⟩
  unfold ext
  rw [h1]
  rcases key with k | ⟨_, t, ht, k⟩
  · cases d <;> first | exact .inl k | cases hs
  · rw [Option.mem_def] at ht
    have hk : Φ.home n ∈ (match f.proof c.name with | none => ∅ | some t => t.consts Φ : Set Name) := by
      rw [ht]; exact k
    cases d <;> first | exact .inr hk | cases hs

end Passed

end Soulgem
