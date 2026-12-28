module

public import Soulgem.Rules.Connect.NestTy

/-! The arguments of an occurrence do not name the block. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

variable {Φ : Table} {ps : List Name} {Ts : List Name}

theorem nat_names : ∀ {n : Nat}, Literal.NatMentions Ts n → ∃ a ∈ Ts, a ∈ (natTree n).names
  | 0, h => ⟨_, h, rfl⟩
  | n + 1, h => h.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => (nat_names h).imp fun _ h => ⟨h.1, .inr h.2⟩

theorem list_names {A : Tree} {l : List Tree} {a : Name} : ∀ {t : Tree}, t ∈ l → a ∈ t.names → a ∈ (Tree.list A l).names := by
  intro t h ha
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (.inr ha)
    · exact .inr (ih h)

theorem list_mentions {X : Term} {l : List Term} (h : (LeanRules.Literal.list X l).Mentions Ts) :
    `List.nil ∈ Ts ∨ X.Mentions Ts ∨ l ≠ [] ∧ `List.cons ∈ Ts ∨ ∃ x ∈ l, x.Mentions Ts := by
  induction l with
  | nil => rcases h with h | h
           · exact .inl h
           · exact .inr (.inl h)
  | cons x l ih =>
    rcases h with ((h | h) | h) | h
    · exact .inr (.inr (.inl ⟨by simp, h⟩))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨x, .head _, h⟩))
    · rcases ih h with h | h | h | ⟨y, h, h'⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨by simp, h.2⟩))
      · exact .inr (.inr (.inr ⟨y, .tail _ h, h'⟩))

theorem nil_names {A : Tree} : ∀ {l : List Tree}, `List.nil ∈ (Tree.list A l).names
  | [] => .inl rfl
  | _ :: l => .inr (nil_names (l := l))

theorem type_names {A : Name} : ∀ {l : List Tree}, A ∈ (Tree.list (.const A []) l).names
  | [] => .inr rfl
  | _ :: l => .inr (type_names (l := l))

theorem str_names {s : String} (h : (LeanRules.Literal.str s).Mentions Ts) : ∃ a ∈ Ts, a ∈ (Tree.strTree s.toList).names := by
  rcases h with (h | h) | ⟨c, hc, h⟩
  · exact ⟨_, h, .inl rfl⟩
  · rcases list_mentions h with h | h | ⟨h1, h⟩ | ⟨x, hx, h⟩
    · exact ⟨_, h, .inr nil_names⟩
    · exact ⟨_, h, .inr type_names⟩
    · refine ⟨_, h, .inr ?_⟩
      cases e : s.toList with
      | nil => rw [e] at h1; exact absurd rfl h1
      | cons c cs => exact .inl (.inl (.inl rfl))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, h.resolve_right id, .inr (list_names (List.mem_map_of_mem hc) (.inl rfl))⟩
  · exact (nat_names h).imp fun _ h => ⟨h.1, .inr (list_names (List.mem_map_of_mem hc) (.inr h.2))⟩

theorem bytes_names {bs : List UInt8} (h : (LeanRules.Literal.bytes bs).Mentions Ts) : ∃ a ∈ Ts, a ∈ (Tree.bytesTree bs).names := by
  have inner {a : Name} (h : a ∈ (Tree.list Tree.u8 (bs.map Tree.byte)).names) : a ∈ (Tree.bytesTree bs).names := .inr (.inr h)
  rcases h with h | ⟨b, hb, h⟩
  · rcases h with h | (h | h) | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr (.inl (.inl rfl))⟩
    · exact ⟨_, h, .inr (.inl (.inr rfl))⟩
    · rcases list_mentions h with h | h | ⟨h1, h⟩ | ⟨x, hx, h⟩
      · exact ⟨_, h, inner nil_names⟩
      · exact ⟨_, h, .inr (.inl (.inr rfl))⟩
      · refine ⟨_, h, inner ?_⟩
        cases bs with
        | nil => exact absurd rfl h1
        | cons b bs => exact .inl (.inl (.inl rfl))
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact ⟨_, h.resolve_right id, inner (list_names (List.mem_map_of_mem hb) (.inl rfl))⟩
  · exact (nat_names h).imp fun _ h => ⟨h.1, inner (list_names (List.mem_map_of_mem hb) (.inr h.2))⟩

/-- A name in the translation of a tree is in the tree, or in the constructor form of one of its literals. -/
theorem tm_names {t : Tree} : (tm ps t).Mentions Ts ∨ (tm ps t).LitMentions Ts → ∃ a ∈ Ts, a ∈ t.names ∨ ∃ l ∈ t.lits, a ∈ (Φ.expand l).names := by
  induction t with
  | atom | bvar | sort => exact fun h => h.elim False.elim False.elim
  | const c us => exact fun h => h.elim (fun h => ⟨c, h, .inl rfl⟩) False.elim
  | lit l =>
    intro h
    cases l with
    | nat n => exact (nat_names (h.resolve_left id)).imp fun _ h => ⟨h.1, .inr ⟨_, rfl, h.2⟩⟩
    | bytes b => exact (bytes_names (h.resolve_left id)).imp fun _ h => ⟨h.1, .inr ⟨_, rfl, h.2⟩⟩
    | str s => exact (str_names (h.resolve_left id)).imp fun _ h => ⟨h.1, .inr ⟨_, rfl, h.2⟩⟩
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    rintro ((h | h) | (h | h))
    · exact (h1 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp .inl fun ⟨l, h, h'⟩ => ⟨l, .inl h, h'⟩⟩
    · exact (h2 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp .inr fun ⟨l, h, h'⟩ => ⟨l, .inr h, h'⟩⟩
    · exact (h1 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp .inl fun ⟨l, h, h'⟩ => ⟨l, .inl h, h'⟩⟩
    · exact (h2 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp .inr fun ⟨l, h, h'⟩ => ⟨l, .inr h, h'⟩⟩
  | letE a v b h1 h2 h3 =>
    rintro ((h | h | h) | (h | h | h))
    · exact (h1 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp (.inl ∘ .inl) fun ⟨l, h, h'⟩ => ⟨l, .inl (.inl h), h'⟩⟩
    · exact (h2 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp (.inl ∘ .inr) fun ⟨l, h, h'⟩ => ⟨l, .inl (.inr h), h'⟩⟩
    · exact (h3 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp .inr fun ⟨l, h, h'⟩ => ⟨l, .inr h, h'⟩⟩
    · exact (h1 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp (.inl ∘ .inl) fun ⟨l, h, h'⟩ => ⟨l, .inl (.inl h), h'⟩⟩
    · exact (h2 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp (.inl ∘ .inr) fun ⟨l, h, h'⟩ => ⟨l, .inl (.inr h), h'⟩⟩
    · exact (h3 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp .inr fun ⟨l, h, h'⟩ => ⟨l, .inr h, h'⟩⟩
  | proj T i e h1 =>
    rintro ((h | h) | h)
    · exact ⟨T, h, .inl (.inl rfl)⟩
    · exact (h1 (.inl h)).imp fun _ h => ⟨h.1, h.2.imp .inr id⟩
    · exact (h1 (.inr h)).imp fun _ h => ⟨h.1, h.2.imp .inr id⟩

theorem names_consts' {t : Tree} {a : Name} (h : a ∈ t.names ∨ ∃ l ∈ t.lits, a ∈ (Φ.expand l).names) : Φ.home a ∈ t.consts Φ := by
  rcases h with h | ⟨l, h, h'⟩
  · exact Tree.names_consts h
  · induction t with
    | atom _ _ ih => exact ih h
    | bvar | sort | const => cases h
    | lit l' => cases h; exact ⟨a, h', rfl⟩
    | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact h.elim (.inl ∘ h1) (.inr ∘ h2)
    | letE _ _ _ h1 h2 h3 => exact h.elim (·.elim (.inl ∘ .inl ∘ h1) (.inl ∘ .inr ∘ h2)) (.inr ∘ h3)
    | proj _ _ _ h1 => exact .inr (h1 h)

variable {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {Y : Judgements Φ}

theorem tm_clean (hd : Φ.decl c = some (.block r)) {t : Tree} (h : c ∉ t.consts Φ) : ¬ (tm ps t).Mentions r.typeNames ∧ ¬ (tm ps t).LitMentions r.typeNames := by
  have key : ¬ ((tm ps t).Mentions r.typeNames ∨ (tm ps t).LitMentions r.typeNames) := fun h' => by
    obtain ⟨a, h1, h2⟩ := tm_names (Φ := Φ) h'
    exact h (home_type hd h1 ▸ names_consts' h2)
  exact ⟨fun h => key (.inl h), fun h => key (.inr h)⟩

end Soulgem.Conn
