module

public import Soulgem.Rules.Connect.Replaced
public import Soulgem.Rules.Connect.Flags
public import Soulgem.Rules.Connect.Trans
public import Soulgem.Rules.Connect.Names

/-! What an environment keeps of each block of the file. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift)

/-- `B` spells the types and constructors of the record `b`; a later block with this container copies them. -/
structure Body (b : RawBlock) (B : Block) : Prop where
  univs : B.univs = b.params.length
  nparams : B.params.length = b.nparams
  ntypes : B.own.length = b.types.length
  type : ∀ (s : Nat) t g, b.types[s]? = some t → B.own[s]? = some g → g.name = t.name ∧ t.params.length = B.univs ∧
    ((∃ x l, (b.rest t.type).cut t.nindices = some (x, .sort l)) → (B.famType g).EqUpToLevels (tm t.params (b.rest t.type)))
  nctors : ∀ (s : Nat) t g, b.types[s]? = some t → B.own[s]? = some g → g.ctors.length = (b.ctorsOf t.name).length
  ctor : ∀ (s i : Nat) t g q C, b.types[s]? = some t → B.own[s]? = some g → (b.ctorsOf t.name)[i]? = some q → g.ctors[i]? = some C →
    C.name = q.name ∧ (B.ctorType g C).EqUpToLevels (tm q.params (b.rest q.type))
  levels : b.LevelsOK
  uniform : ∀ (s : Nat) t, b.types[s]? = some t → ∀ q ∈ b.ctorsOf t.name, q.params = b.params
  predicative : (∃ t ∈ b.types, t.predicative = true) → ¬ B.Impredicative

/-- **`E` is what the declarations `D` of the file `Φ` give**, with the three facts that every accepted environment has. -/
structure Built (Φ : Table) (E : LeanRules.Env) (D : Set Name) : Prop where
  books : Books E
  regular : Regular E
  inj : Injective E
  only : ∀ k ∈ E.consts, Φ.home k.name ∈ D
  blocks : ∀ a ∈ D, ∀ b, Φ.decl a = some (.block b) → ∃ B : Block, .induct B ∈ E ∧ Body b B
  back : ∀ B : Block, .induct B ∈ E → ∃ a ∈ D, ∃ b, Φ.decl a = some (.block b) ∧ Body b B
  defs : ∀ a ∈ D, ∀ ps A v, Φ.decl a = some (.def ps A v) → ∃ T, .def a ps.length T (tm ps v) ∈ E

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {Y : Judgements Φ}

theorem Built.container (T : Built Φ E D) {n : Name} {k : Nat} (h : (n, k) ∈ containers E) : ∃ b, Φ.typeRecord n = some b ∧ b.nparams = k := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
  cases d with
  | induct B =>
    obtain ⟨f, hf, h⟩ := List.mem_map.1 h
    cases h
    obtain ⟨a, -, b, h1, h2⟩ := T.back B hd
    obtain ⟨s, hs⟩ := List.getElem?_of_mem hf
    have ht := List.getElem?_eq_getElem (h2.ntypes ▸ (List.getElem?_eq_some_iff.1 hs).1)
    have e := (h2.type s _ f ht hs).1
    have hm : f.name ∈ b.typeNames := by rw [e]; exact List.mem_map_of_mem (List.getElem_mem _)
    exact ⟨b, by simp [Table.typeRecord, home_type h1 hm, h1, hm], h2.nparams.symm⟩
  | _ => cases h

theorem flat_known (T : Built Φ E D) (H : Delivered Y D c r S F Ms Gs) :
    Known Φ.typeRecord (S.flatClass F Φ r) (containers E) (blockOf Φ r S F).fams.length (blockOf Φ r S F).nested.length := by
  have hc := H.flat.count
  have hl := own_le H
  have hn : (blockOf Φ r S F).nested.length = F.own.length - r.types.length := by simp [blockOf, nestedFams, hc]
  refine ⟨fun i => ?_, fun i => ?_, fun n k h => T.container h⟩
  · rw [hn, DSkel.flatClass]
    split
    · next hi =>
      obtain ⟨⟨g, s⟩, h1⟩ : ∃ k, (S.classes Φ r)[F.own.length - 1 - i]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h2, h3, h4⟩ := DSkel.class_pos h1
      rw [h1]
      cases g with
      | zero =>
        have h3 : s < r.types.length := h3
        have h4 : _ = 0 + s := h4
        refine ⟨fun h => by omega, fun ⟨_, _, h⟩ => by cases h⟩
      | succ g =>
        refine ⟨fun _ => ⟨g, s, rfl⟩, fun _ => ?_⟩
        by_contra h5
        have := classes_own (S := S) (Φ := Φ) (r := r) (s := F.own.length - 1 - i) (by omega)
        cases h1.symm.trans this
    · next hi => exact ⟨fun h => by omega, fun ⟨_, _, h⟩ => by cases h⟩
  · rw [fams_length H, DSkel.flatClass]
    split
    · next hi => simp only [hi, true_iff, ne_eq, List.getElem?_eq_none_iff]; omega
    · next hi => simp [hi]

theorem run_mem {α : Type} {R : α → Nat → Nat → Prop} {l : List α} {n n' : Nat} (h : RawBlock.Run R l n n') : ∀ (i : Nat) a, l[i]? = some a → ∃ k k', R a k k' := by
  induction h with
  | nil => exact nofun
  | cons h _ ih => intro i a ha; cases i with
    | zero => cases ha; exact ⟨_, _, h⟩
    | succ i => exact ih i a ha

theorem ctor_scan (H : Delivered Y D c r S F Ms Gs) {p i : Nat} {k : Nat × Nat} {G : DCtor} (hk : (S.classes Φ r)[p]? = some k)
    (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) : ∃ m m', RawBlock.Scans Φ.typeRecord (S.flatClass F Φ r) 0 (F.ctorTree p G) m m' := by
  obtain ⟨N, -, -, h⟩ := H.texts.scans
  obtain ⟨h1, h2, h3⟩ := DSkel.class_pos hk
  obtain ⟨_, _, h4⟩ := run_mem (h _ h1).2 k.2 (F.ctorTrees p) (by simp only [DSkel.flatCtors, List.getElem?_map, List.getElem?_range h2, Option.map_some, h3])
  refine run_mem h4 i _ ?_
  simp only [DGroup.ctor, Option.bind_eq_some_iff] at hG
  obtain ⟨Cs, h5, h6⟩ := hG
  simp [DSkel.ctorTrees, List.getD_eq_getElem?_getD, h5, h6]

theorem field_lits {As : List Tree} {t : Tree} {l : Literal} : ∀ {A : Tree}, A ∈ As → l ∈ A.lits → l ∈ (As.foldr .pi t).lits := by
  intro A hA hl
  induction As with
  | nil => cases hA
  | cons B As ih => rcases List.mem_cons.1 hA with rfl | hA
                    · exact .inl hl
                    · exact .inr (ih hA)

theorem field_replaced (T : Built Φ E D) (H : Delivered Y D c r S F Ms Gs) {p i j : Nat} {k : Nat × Nat} {G : DCtor} {t : Tree}
    (hk : (S.classes Φ r)[p]? = some k) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) (ht : G.fields[j]? = some t) :
    (tm r.params t).replaced (containers E) (blockOf Φ r S F).fams.length (blockOf Φ r S F).nested.length j = true := by
  obtain ⟨_, _, h⟩ := ctor_scan H hk hG
  obtain ⟨_, _, h1⟩ := h.fields.1 j t ht
  rw [Nat.zero_add] at h1
  exact scans_replaced (flat_known T H) h1

end Soulgem.Conn
