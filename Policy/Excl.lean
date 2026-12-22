module

public import Policy.Pinned
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IOError
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Data.DHashMap.RawDef

@[expose] public section

/-! # C5's exclusions: one table, one theorem -/

namespace Soulgem.Policy

open Lean

/-- The excluded rows: a row's name, and the roots of the class P excludes for it. -/
def exclTable : List (String × List Name) := [
  ("G14/nat-literal", [`Nat, `Nat.rec]),
  ("G14/empty-Nat", [`Nat]),
  ("G14/by-name-ops", keyedNames),
  ("G32/R-body-model", [`String.ofList, `Char.ofNat]),
  ("G32/R-body-loop", [`String.ofList, `Char.ofNat]),
  ("G33/R1a", [`String]),
  ("G33/R1b", [`String]),
  ("G33/R1b-ax", [`String])]

theorem exclTable_rootsOk : exclTable.all (fun r => RootsOk r.2) = true := by decide +kernel

theorem exclTable_exclP (P : LeanExport.ExportedEnv → Prop)
    (hP : ∀ {E : LeanExport.ExportedEnv}, P E → litClosed = true ∧ (clauseLit E.constMap).isEmpty = true) : ∀ r ∈ exclTable, PinExclP P r.2 :=
  fun r hr => pinExclP P hP r.2 (List.all_eq_true.1 exclTable_rootsOk r hr)

theorem exclTable_excl : ∀ r ∈ exclTable, PinExcl r.2 :=
  exclTable_exclP InPolicy inPolicy_lit

end Soulgem.Policy

/-! # R1b-ax: no semi-decidable relation is sound and kernel-complete on a diagonal family -/

namespace Soulgem.R1bAx

structure Machine where
  Code : Type
  run : Code → Code → Nat → Bool

def Machine.Halts (M : Machine) (a x : M.Code) : Prop := ∃ t, M.run a x t = true

structure Logs (M : Machine) where
  Log : Type
  enc : Log → M.Code
  HasModel : Log → Prop
  KAccepts : Log → Prop

structure DiagFamily (M : Machine) (X : Logs M) where
  fam : M.Code → X.Log
  accepted : ∀ e, X.KAccepts (fam e)
  model_iff : ∀ e, X.HasModel (fam e) ↔ ¬ M.Halts e e
  precomp : ∀ a, ∃ a', ∀ e, M.Halts a' e ↔ M.Halts a (X.enc (fam e))

def Matches {M : Machine} (X : Logs M) (Adm : X.Log → Prop) : Prop :=
  (∀ L, Adm L → X.HasModel L) ∧ ∀ L, X.KAccepts L → X.HasModel L → Adm L

def MatchesOn {M : Machine} {X : Logs M} (F : DiagFamily M X) (Adm : X.Log → Prop) : Prop :=
  ∀ e, Adm (F.fam e) ↔ X.HasModel (F.fam e)

theorem no_semidecidable_match_on {M : Machine} {X : Logs M} (F : DiagFamily M X) :
    ¬ ∃ a : M.Code, MatchesOn F (fun L => M.Halts a (X.enc L)) := by
  intro ⟨a, hm⟩
  obtain ⟨d, hd⟩ := F.precomp a
  have h : M.Halts d d ↔ ¬ M.Halts d d := ((hd d).trans (hm d)).trans (F.model_iff d)
  have hn : ¬ M.Halts d d := fun p => h.1 p p
  exact hn (h.2 hn)

theorem no_semidecidable_match {M : Machine} {X : Logs M} (F : DiagFamily M X) :
    ¬ ∃ a : M.Code, Matches X (fun L => M.Halts a (X.enc L)) :=
  fun ⟨a, hs, hc⟩ => no_semidecidable_match_on F ⟨a, fun e => ⟨hs _, hc _ (F.accepted e)⟩⟩

def selfFamily (M : Machine) : DiagFamily M ⟨M.Code, id, fun e => ¬ M.Halts e e, fun _ => True⟩ where
  fam := id
  accepted := fun _ => trivial
  model_iff := fun _ => Iff.rfl
  precomp := fun a => ⟨a, fun _ => Iff.rfl⟩

end Soulgem.R1bAx

#print axioms Soulgem.Policy.exclTable_excl
#print axioms Soulgem.R1bAx.no_semidecidable_match
#print axioms Soulgem.R1bAx.no_semidecidable_match_on
