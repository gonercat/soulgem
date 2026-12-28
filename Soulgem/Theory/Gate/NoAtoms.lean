module

public import Soulgem.Statement.Spells
public import Soulgem.Theory.Gate.GateFacts
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate

/-! The terms of a file have no open variables, so the laws of its blocks hold before any record is checked. -/

@[expose] public section

namespace Soulgem

def Decl.NoAtoms (d : Decl) : Prop := ∀ i ∈ d.infos, ∀ t ∈ i.2.trees, Tree.atoms t = ∅

namespace State

structure NoAtoms (σ : State) : Prop where
  terms : ∀ (i : Nat) (t : Tree), σ.terms[i]? = some t → t.atoms = ∅
  decls : ∀ d ∈ σ.decls, d.NoAtoms

variable {σ τ : State}

theorem NoAtoms.term (h : σ.NoAtoms) {j : Json} {t : Tree} (ht : σ.term j = some t) : t.atoms = ∅ := by
  obtain ⟨i, _, h1⟩ := Option.bind_eq_some_iff.mp ht
  exact h.terms i t h1

theorem NoAtoms.get (h : σ.NoAtoms) {v : Json} {k : String} {t : Tree} (ht : Short.get v k σ.term = some t) : t.atoms = ∅ :=
  let ⟨_, h1⟩ := Short.get_some ht; h.term h1

local macro "steps " h:ident : tactic => `(tactic| simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def,
  Option.some.injEq, reduceCtorEq] at $h:ident)

theorem NoAtoms.const (h : σ.NoAtoms) {v : Json} {k : Const} (hk : Short.readConst σ v = some k) : k.type.atoms = ∅ := by
  unfold Short.readConst at hk
  steps hk
  obtain ⟨_, _, _, _, _, h1, rfl⟩ := hk
  exact h.get h1

theorem NoAtoms.binder (h : σ.NoAtoms) {v : Json} {q : Tree × Tree} (hq : Short.readBinder σ v = some q) : q.1.atoms = ∅ ∧ q.2.atoms = ∅ := by
  replace hq := Short.record_some hq
  steps hq
  obtain ⟨_, _, _, _, _, _, _, h1, _, h2, rfl⟩ := hq
  exact ⟨h.get h1, h.get h2⟩

theorem NoAtoms.readTerm (h : σ.NoAtoms) {k : String} {v : Json} {t : Tree} (ht : Short.readTerm σ k v = some t) : t.atoms = ∅ := by
  unfold Short.readTerm at ht
  split at ht <;> try replace ht := Short.record_some ht
  all_goals steps ht
  case h_1 | h_2 | h_10 => obtain ⟨_, _, rfl⟩ := ht; rfl
  case h_11 => obtain ⟨_, _, _, _, rfl⟩ := ht; rfl
  case h_3 => obtain ⟨_, _, _, _, rfl⟩ := ht; rfl
  case h_4 => obtain ⟨_, h1, _, h2, rfl⟩ := ht; simp [Tree.atoms, h.get h1, h.get h2]
  case h_5 | h_6 => obtain ⟨q, h1, rfl⟩ := ht; simp [Tree.atoms, h.binder h1]
  case h_7 => obtain ⟨_, _, _, _, _, h1, _, h2, _, h3, rfl⟩ := ht; simp [Tree.atoms, h.get h1, h.get h2, h.get h3]
  case h_8 => obtain ⟨_, _, _, _, _, h1, rfl⟩ := ht; simp [Tree.atoms, h.get h1]
  case h_9 => obtain ⟨_, _, _, _, rfl⟩ := ht; rfl
  case h_12 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht <;> first | exact h.get ht | cases ht

theorem mapM_all {α β : Type} {g : α → Option β} {P : β → Prop} (hg : ∀ a b, g a = some b → P b) :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ b ∈ r, P b := by
  intro l
  induction l with
  | nil => intro r h; cases h; intro b hb; cases hb
  | cons a l ih =>
    intro r h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, xs, h2, rfl⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hg _ _ h1
    · exact ih h2 b hb

theorem list_all {β : Type} {g : Json → Option β} {P : β → Prop} (hg : ∀ a b, g a = some b → P b) {j : Json}
    {r : List β} (h : j.list? g = some r) : ∀ b ∈ r, P b := by
  cases j <;> simp only [Json.list?, reduceCtorEq] at h
  exact mapM_all hg h

theorem NoAtoms.indType (h : σ.NoAtoms) (a : Json) (b : IndType) (hb : Short.readIndType σ a = some b) : b.type.atoms = ∅ := by
  unfold Short.readIndType at hb
  steps hb
  obtain ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hb
  exact h.const h1

theorem NoAtoms.ctor (h : σ.NoAtoms) (a : Json) (b : Ctor) (hb : Short.readCtor σ a = some b) : b.type.atoms = ∅ := by
  replace hb := Short.record_some hb
  steps hb
  obtain ⟨_, h1, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hb
  exact h.const h1

theorem NoAtoms.rule (h : σ.NoAtoms) (a : Json) (b : Rule) (hb : Short.readRule σ a = some b) : b.rhs.atoms = ∅ := by
  replace hb := Short.record_some hb
  steps hb
  obtain ⟨_, _, _, _, _, h3, rfl⟩ := hb
  exact h.get h3

theorem NoAtoms.recursor (h : σ.NoAtoms) (a : Json) (b : Recursor) (hb : Short.readRecursor σ a = some b) :
    b.type.atoms = ∅ ∧ ∀ r ∈ b.rules, r.rhs.atoms = ∅ := by
  replace hb := Short.record_some hb
  steps hb
  obtain ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, rfl⟩ := hb
  obtain ⟨_, h2⟩ := Short.get_some h2
  exact ⟨h.const h1, list_all (P := fun r : Rule => r.rhs.atoms = ∅) h.rule h2⟩

theorem NoAtoms.readDecl (h : σ.NoAtoms) {k : String} {v : Json} {d : Decl} (hd : Short.readDecl σ k v = some d) : d.NoAtoms := by
  unfold Short.readDecl at hd
  dsimp only at hd
  split at hd <;> try replace hd := Short.record_some hd
  all_goals steps hd
  case h_1 | h_5 => obtain ⟨_, h1, _, _, rfl⟩ := hd; simp [Decl.NoAtoms, Decl.infos, Info.trees, Info.const, h.const h1]
  case h_2 => obtain ⟨_, h1, _, h2, _, _, _, _, _, _, rfl⟩ := hd; simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.get h2]
  case h_3 => obtain ⟨_, h1, _, h2, _, _, _, _, rfl⟩ := hd; simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.get h2]
  case h_4 => obtain ⟨_, h1, _, h2, _, _, rfl⟩ := hd; simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.get h2]
  obtain ⟨ts, h1, cs, h2, rs, h3, rfl⟩ := hd
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := And.intro (Short.get_some h1) (And.intro (Short.get_some h2) (Short.get_some h3))
  have a1 := list_all (P := fun t : IndType => t.type.atoms = ∅) h.indType h1
  have a2 := list_all (P := fun t : Ctor => t.type.atoms = ∅) h.ctor h2
  have a3 := list_all (P := fun t : Recursor => t.type.atoms = ∅ ∧ ∀ r ∈ t.rules, r.rhs.atoms = ∅) h.recursor h3
  intro i hi t ht
  simp only [Decl.infos, List.mem_append, List.mem_map] at hi
  rcases hi with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · obtain rfl := List.mem_singleton.mp ht; exact a1 x hx
  · obtain rfl := List.mem_singleton.mp ht; exact a2 x hx
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact (a3 x hx).1
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact (a3 x hx).2 r hr

theorem NoAtoms.line {j : Json} (hs : Short.readLine σ j = some τ) (h : σ.NoAtoms) : τ.NoAtoms := by
  rcases Short.readLine_some hs with ⟨_, _, d, h1, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨i, _, _, _, _, h1, rfl⟩
  · refine ⟨h.terms, fun d' hd => ?_⟩
    rcases Array.mem_push.mp hd with hd | rfl
    · exact h.decls _ hd
    · exact h.readDecl h1
  · exact ⟨h.terms, h.decls⟩
  · exact ⟨h.terms, h.decls⟩
  · refine ⟨fun j t ht => ?_, h.decls⟩
    rw [Std.HashMap.getElem?_insert] at ht
    split at ht
    · cases ht; exact h.readTerm h1
    · exact h.terms j t ht

end State

theorem Short.Denotes.noAtoms {b : Bytes} {f : File} (h : Short.Denotes b f) : ∀ d ∈ f.decls, d.NoAtoms := by
  obtain ⟨_, _, _, σ, _, _, _, h1, h2⟩ := Short.denotes_iff.mp h
  have h0 : ({} : State).NoAtoms := ⟨fun i t ht => by simp at ht, fun d hd => by simp at hd⟩
  exact fun d hd => (h1.keep State.NoAtoms.line h0).decls d (Array.mem_toList_iff.mp (h2 ▸ hd))

theorem File.proper {f : File} {Φ : Table} (h : ∀ d ∈ f.decls, d.NoAtoms) (hP : f.IsTable Φ) : Φ.Proper where
  own _ hx := hP.own_name hx
  atoms := by
    rintro ⟨q, r⟩ hx t ht
    have key : ∀ i ∈ f.safe, ∀ t ∈ i.trees, t.atoms = ∅ := fun i hi => by
      obtain ⟨d, hd, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      exact h d hd _ h4
    cases r with
    | quot => cases ht
    | block b =>
      obtain ⟨_, h1, h2, h3⟩ := hP.block hx
      simp only [RawDecl.trees, RawBlock.trees, RawBlock.members, List.mem_append, List.mem_map, List.mem_flatMap] at ht
      rcases ht with ⟨m, hm, rfl⟩ | ⟨r, hr, u, hu, rfl⟩
      · rcases hm with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact key _ (h1 x hx) _ (.head _)
        · exact key _ (h2 x hx) _ (.head _)
        · exact key _ (h3 x hx).1 _ (.head _)
      · exact key _ (h3 r hr).1 _ (.tail _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
    | _ =>
      rcases hP.mem_lines.mp hx with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h2⟩
      · cases i with
        | plain c d p =>
          cases h1
          simp only [List.mem_singleton, Prod.mk.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          obtain ⟨d', hd, h3⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
          have h4 := Decl.infos_statement h3
          simp only [RawDecl.statement, Option.some.injEq, Prod.mk.injEq] at h4
          refine key _ hi t ?_
          simp only [RawDecl.trees, List.mem_cons, List.not_mem_nil, or_false] at ht
          simp [Info.trees]
          grind
        | type t' =>
          simp only [Info.lines] at h1
          split at h1
          · obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.mp h1
            simp at h2
          · cases h1; cases h2
        | _ => cases h1; cases h2
      · cases h2

end Soulgem
