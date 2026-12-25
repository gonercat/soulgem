module

public import Soulgem.Checker.Blocks.CellTerm
public import Soulgem.Checker.Blocks.SkelOf

set_option autoImplicit true

/-! The skeleton of a block, read off cells. Every record has 16 cells.

Block: 0 list of level names, 1 number of parameters, 2 their telescope, 3 number of types, 4 the types, 5 the sort of the block,
6 number of instances, 7 the instances, 8 codes of the binders of `base`, 9 number of recursors, 10 the recursors.
Telescope, 2 cells for a binder: 0 type, 1 its sort.
Type: 0 the type below the parameters, 1 number of indices, 2 their telescope, 3 number of constructors, 4 the constructors, 5 eta,
6 the type below the types before it, 7 row that shows 6 as 0 lifted, 8 sort of the type, 9 row from the stored type, 10 rows of its variables,
11 its row in the file (Soulgem/Checker/Blocks/BlkLink.lean), 12 its stored type below the parameters, 13 its constant at the levels of the instance, 14 (first type of an instance) row for its stored sort,
15 not 0 if the parameters of the stored type are not those of the block.
Constructor: 0 number of fields, 1 their telescope, 2 their forms, one cell each, 3 the result, 4 codes of all binders above the result,
5 row for the stored type, 6 the function type with these fields and this result, 7 (listed instance) the stored type below the parameters with variables for the types,
8 sort of the result, 9 row that shows 7, 10 row from 7 to 6, 11 tables of rows for the arguments of the result,
12 its row in the file, 13 place of 7 in the list of terms, 14 not 0 if the parameters of the stored type are not those of the block,
15 (own, type with eta) tables of rows for the types of the fields.
Recursor: 2 its row in the file.
Instance, or a place where it occurs: 0 the constant with its levels, 1 number of parameters, 2 the parameters, one cell each, 3 number of types,
4 the types, 5 codes of the binders with these types, 6 each type at the parameters, one cell each, 7 rows for the parameters, 8 their frame, 9 10 frames,
11 length and 12 start of a list of terms, 13 the frame for the stored constructors, 14 the variables of the parameters and then each type at
the parameters, 15 number of the list of the record's own levels; 11 to 15 of a block are the same.
Of a block also: 16 table of the constructors before each class, 17 table of the classes before each group (Soulgem/Checker/Blocks/RecHead.lean), 18 table for the
own constructors in the same order (Soulgem/Checker/Blocks/RecLevel.lean).
Form: 0 number of binders, 1 the binders, 4 cells each (function type, its sort, sort of the domain, rows), 2 the type at the end,
3 its sort, 4 kind (0 constant, 1 a variable, 2 a container), 5 place of the variable from the bottom, or the instance, 6 type of the instance,
7 number of indices, 8 place, 9 row from the container, 10 rows for the end, 11 and 12, in a place inside a container, tables of rows
from the listed instance: for the domains of the binders, and for the indices, the last one first.
Code of a binder: 0 parameter or plain, 1 recursive, `2 ^ 16 * (g + 1) + s` type `s` of group `g`. -/

@[expose] public section

namespace Soulgem.R.Blk

def codeOf (g s : Nat) : Nat := 2 ^ 16 * (g + 1) + s

def classOf (c : Nat) : Nat × Nat := (c / 2 ^ 16 - 1, c % 2 ^ 16)

theorem classOf_code {g s : Nat} (h : s < 2 ^ 16) : classOf (codeOf g s) = (g, s) := by
  simp only [classOf, codeOf, Prod.mk.injEq]; omega

section
variable (T : Nat → Option Tree) (b : Nat → Nat)

def formAt (r f : Nat) : DForm :=
  let u := tmAt T (b (f + 2))
  (List.range (b f)).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) <| match b (f + 4) with
    | 0 => .const
    | 1 => .recur (classOf (b (r + b (f + 5)))) (argsOf (b (f + 7)) u)
    | _ => .recur (b (f + 5) + 1, b (f + 6)) (argsOf (b (f + 7)) u)

def ctorAt (nidx c : Nat) : DCtor := ⟨(teleAt T b (b (c + 1)) (b c)).map Prod.fst, argsOf nidx (tmAt T (b (c + 3)))⟩

def levelsAt (c : Nat) : List RawLevel := (teleAt T b (b (c + 1)) (b c)).map Prod.snd

def ctorForms (c : Nat) : List DForm := (List.range (b c)).map fun i => formAt T b (b (c + 4)) (b (b (c + 2) + i))

def eachCtor {α : Type} (F : Nat → Nat → α) (n p : Nat) : List (List α) :=
  (List.range n).map fun s => (List.range (b (p + 16 * s + 3))).map fun c => F (b (p + 16 * s + 1)) (b (p + 16 * s + 4) + 16 * c)

def ownAt (n p : Nat) : List Tree := (List.range n).map fun s => tmAt T (b (p + 16 * s))

def instAt (J : Nat) : DInst where
  head := match T (b J) with
    | some (.const c _) => c
    | _ => .anonymous
  levels := match T (b J) with
    | some (.const _ us) => us
    | _ => []
  params := (List.range (b (J + 1))).map fun i => tmAt T (b (b (J + 2) + i))
  group := ⟨ownAt T b (b (J + 3)) (b (J + 4)), eachCtor b (ctorAt T b) (b (J + 3)) (b (J + 4))⟩
  forms := eachCtor b (fun _ => ctorForms T b) (b (J + 3)) (b (J + 4))

def skelAt (q : Nat) : DSkel where
  level := lvAt T (b (q + 5))
  params := teleAt T b (b (q + 2)) (b (q + 1))
  own := ownAt T b (b (q + 3)) (b (q + 4))
  indices := (List.range (b (q + 3))).map fun s => teleAt T b (b (b (q + 4) + 16 * s + 2)) (b (b (q + 4) + 16 * s + 1))
  ctors := eachCtor b (ctorAt T b) (b (q + 3)) (b (q + 4))
  levels := eachCtor b (fun _ => levelsAt T b) (b (q + 3)) (b (q + 4))
  forms := eachCtor b (fun _ => ctorForms T b) (b (q + 3)) (b (q + 4))
  insts := (List.range (b (q + 6))).map fun i => instAt T b (b (q + 7) + 16 * i)
  eta := (List.range (b (q + 3))).map fun s => b (b (q + 4) + 16 * s + 5) ≠ 0

end

end Soulgem.R.Blk
