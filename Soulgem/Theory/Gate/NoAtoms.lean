module

public import Soulgem.Theory.Gate.GateFacts
public import Soulgem.Theory.Blocks.Proper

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

theorem NoAtoms.const (h : σ.NoAtoms) {a b c : Json} {k : Const} (hk : σ.const a b c = some k) :
    k.type.atoms = ∅ := by
  simp only [State.const, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  obtain ⟨_, _, _, _, _, h1, rfl⟩ := hk
  exact h.term h1

theorem NoAtoms.readTerm (h : σ.NoAtoms) {k : String} {v : Json} {t : Tree} (ht : σ.readTerm k v = some t) :
    t.atoms = ∅ := by
  unfold State.readTerm at ht
  split at ht
  all_goals (try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    reduceCtorEq] at ht)
  case h_1 | h_2 | h_11 => obtain ⟨_, _, rfl⟩ := ht; rfl
  case h_3 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, rfl⟩ := ht; rfl
    · cases ht
  case h_4 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, h1, _, h2, rfl⟩ := ht; simp [Tree.atoms, h.term h1, h.term h2]
    · cases ht
  case h_5 | h_6 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · split at ht
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
        obtain ⟨_, h1, _, h2, rfl⟩ := ht; simp [Tree.atoms, h.term h1, h.term h2]
      · cases ht
    · cases ht
  case h_7 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, h1, _, h2, _, h3, rfl⟩ := ht
      simp [Tree.atoms, h.term h1, h.term h2, h.term h3]
    · cases ht
  case h_8 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨_, _, _, _, _, h1, rfl⟩ := ht; simp [Tree.atoms, h.term h1]
    · cases ht
  case h_9 => split at ht <;> cases ht; rfl
  case h_10 => cases ht; rfl
  case h_12 =>
    obtain ⟨_, _, ht⟩ := ht
    split at ht
    · exact h.term ht
    · cases ht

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

theorem NoAtoms.indType (h : σ.NoAtoms) (a : Json) (b : IndType) (hb : σ.readIndType a = some b) :
    b.type.atoms = ∅ := by
  simp only [State.readIndType, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, _, hb⟩ := hb
  split at hb
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨_, h1, hb⟩ := hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hb
    exact h.const h1
  · cases hb

theorem NoAtoms.ctor (h : σ.NoAtoms) (a : Json) (b : Ctor) (hb : σ.readCtor a = some b) : b.type.atoms = ∅ := by
  simp only [State.readCtor, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, _, hb⟩ := hb
  split at hb
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨_, h1, hb⟩ := hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hb
    exact h.const h1
  · cases hb

theorem NoAtoms.rule (h : σ.NoAtoms) (a : Json) (b : Rule) (hb : σ.readRule a = some b) : b.rhs.atoms = ∅ := by
  simp only [State.readRule, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, _, hb⟩ := hb
  split at hb
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨_, _, _, _, _, h3, rfl⟩ := hb
    exact h.term h3
  · cases hb

theorem NoAtoms.recursor (h : σ.NoAtoms) (a : Json) (b : Recursor) (hb : σ.readRecursor a = some b) :
    b.type.atoms = ∅ ∧ ∀ r ∈ b.rules, r.rhs.atoms = ∅ := by
  simp only [State.readRecursor, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, _, hb⟩ := hb
  split at hb
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨_, h1, hb⟩ := hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, rfl⟩ := hb
    exact ⟨h.const h1, list_all (P := fun r : Rule => r.rhs.atoms = ∅) h.rule h2⟩
  · cases hb

theorem NoAtoms.readDecl (h : σ.NoAtoms) {k : String} {v : Json} {d : Decl} (hd : σ.readDecl k v = some d) :
    d.NoAtoms := by
  unfold State.readDecl at hd
  split at hd
  case h_7 => cases hd
  case h_1 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨_, h1, _, _, rfl⟩ := hd
    simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1]
  case h_2 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨_, h1, _, h2, _, _, _, _, _, _, rfl⟩ := hd
    simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.term h2]
  case h_3 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨_, h1, _, h2, _, _, _, _, rfl⟩ := hd
    simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.term h2]
  case h_4 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨_, h1, _, h2, _, _, rfl⟩ := hd
    simp [Decl.NoAtoms, Decl.infos, Info.trees, h.const h1, h.term h2]
  case h_5 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨_, h1, _, _, rfl⟩ := hd
    simp [Decl.NoAtoms, Decl.infos, Info.trees, Info.const, h.const h1]
  case h_6 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hd
    obtain ⟨_, _, hd⟩ := hd
    split at hd
    rotate_left
    · cases hd
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨ts, h1, cs, h2, rs, h3, rfl⟩ := hd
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

theorem NoAtoms.entry (h : σ.NoAtoms) {k k' : String} {i : Nat} {v : Json} (hs : σ.entry k i k' v = some τ) :
    τ.NoAtoms := by
  unfold State.entry at hs
  split at hs
  case h_4 => cases hs
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    split at h2 <;> cases h2
  · exact ⟨h.terms, h.decls⟩
  · exact ⟨h.terms, h.decls⟩
  · refine ⟨fun j t ht => ?_, h.decls⟩
    rw [Std.HashMap.getElem?_insert] at ht
    split at ht
    · cases ht; exact h.readTerm h1
    · exact h.terms j t ht

theorem NoAtoms.line (h : σ.NoAtoms) {j : Json} (hs : σ.line j = some τ) : τ.NoAtoms := by
  unfold State.line at hs
  split at hs
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨d, h1, rfl⟩ := hs
    refine ⟨h.terms, fun d' hd => ?_⟩
    rcases Array.mem_push.mp hd with hd | rfl
    · exact h.decls _ hd
    · exact h.readDecl h1
  · split at hs <;> obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs <;> exact h.entry hs
  · cases hs

theorem NoAtoms.lines {ls : List (List Char)} : ∀ {σ : State}, σ.NoAtoms → ls.foldlM lineText σ = some τ →
    τ.NoAtoms := by
  induction ls with
  | nil => intro σ h hs; cases hs; exact h
  | cons l ls ih =>
    intro σ h hs
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨σ', h1, h2⟩ := hs
    obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.mp h1
    exact ih (h.line h3) h2

end State

theorem Denotes.noAtoms {b : Bytes} {f : File} (h : Denotes b f) : ∀ d ∈ f.decls, d.NoAtoms := by
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  unfold File.read at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, σ, h1, rfl⟩ := h
    have h0 : ({} : State).NoAtoms := ⟨fun i t ht => by simp at ht, fun d hd => by simp at hd⟩
    exact fun d hd => (h0.lines h1).decls d (Array.mem_toList_iff.mp hd)

theorem Denotes.proper {b : Bytes} {f : File} {Φ : Table} (h : Denotes b f) (hP : f.IsTable Φ) : Φ.Proper where
  own _ hx := hP.own_name hx
  atoms := by
    rintro ⟨q, r⟩ hx t ht
    have key : ∀ i ∈ f.safe, ∀ t ∈ i.trees, t.atoms = ∅ := fun i hi => by
      obtain ⟨d, hd, h4⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
      exact h.noAtoms d hd _ h4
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

/-- Accepted: the gate's conditions hold and the records are checked, proofs included, in order. -/
def Admissible (f : File) : Prop :=
  ∃ Φ, Passed f Φ ∧ AllChecked (theBlocks Φ) f.proof

end Soulgem
