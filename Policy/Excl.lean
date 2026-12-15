import Policy.Pinned

/-!
# The exclusions: one table, one theorem

A kernel rule counts as covered when P excludes the exports on which the rule would act differently from Spec_K.
Each excluded row is one entry here: the row's name and the roots of the class P excludes for it,
"`E` differs from the 4.36 Init baseline at a name reachable from the roots" (`PinExcl`, Policy/Pinned.lean). The
table lives in the trusted base, beside P, and `exclTable_excl` is the one theorem that states every exclusion.

`exclTable_rootsOk` is decided by the kernel: every row names at least one root and every root is pinned, so no row's
class is empty (`PinExcl.nonvacuous`) and no row names a constant the literal lacks (a typo, a private name in source
spelling, `String.append`). Why each root list is its row's class is a reading, given with the row; the reach of each
list is what the kernel unfolds from the roots' entries.

The rows are the `reverse` admit paths that only an exclusion can close (the kernel accepts, Spec_K refuses,
and the kernel's acceptance outside P is unsound: a literal at an empty `String`). There is no row for a redeclared
base name: Spec_K admits a log that redeclares one, so an exclusion would be redundant. A literal at a user `String`
with a model and no closed term has a row: its class needs a `String` other than Init's, so its exports differ from
Init inside `String`'s reach, as the empty-`String` class's do. That class is read at the literal's environment. There
`String` is declared (the kernel types no literal before it), and Init's `String` closure holds every name of the
literal's template, so `_lit` admits. Hence such an export differs from Init inside `String`'s reach, and declarations
are final. A literal placed before its expansion's names (`String.ofList`, `Char.ofNat`) with Init's `String` is not
in that class: `_lit` admits it and its equation waits for them, and where the kernel reaches an expansion site with
one missing it refuses.
-/

namespace Soulgem.Policy

open Lean

/-- The excluded rows: a row's name, and the roots of the class P excludes for it. -/
def exclTable : List (String × List Name) := [
  -- A `Nat` literal's type, its constructor expansion and Nat iota read `Nat`, `Nat.zero`, `Nat.succ` and `Nat.rec`;
  -- the reach of these roots is exactly those four.
  ("G14/nat-literal", [`Nat, `Nat.rec]),
  -- A string literal unfolds to `String.ofList` applied to a list of `Char.ofNat`s; the reach of `String.ofList` (322
  -- names) holds its body's unfolding, `List.utf8Encode` among them. `Char.ofNat` is outside it: a changed
  -- `Char.ofNat` is closed by refusal, so it needs no row.
  ("G32/R-body-model", [`String.ofList]),
  -- An export whose `String` is empty in every model; `String`'s reach (320 names) holds its constructor's field
  -- types, so such an export differs inside it.
  ("G33/R1a", [`String]),
  -- A user `String` with a model and no closed term: not Init's `String`, so
  -- such an export differs inside `String`'s reach, as R1a's.
  ("G33/R1b", [`String])]

/-- Every row's roots are non-empty and pinned. -/
theorem exclTable_rootsOk : exclTable.all (fun r => RootsOk r.2) = true := by decide +kernel

/-- Every row of the table is an exclusion: the one theorem that states every excluded row. -/
theorem exclTable_excl : ∀ r ∈ exclTable, PinExcl r.2 :=
  fun r hr => pinExcl r.2 (List.all_eq_true.1 exclTable_rootsOk r hr)

end Soulgem.Policy

#print axioms Soulgem.Policy.exclTable_excl
