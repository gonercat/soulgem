module

public import Soulgem.Checker.Read.Meaning
public import Soulgem.Statement.Format
/-! What the cells of declarations stand for. A constant has 16 cells of `gc`, in the order of the file:

0 its name; 1 its kind (2 inductive type, 3 constructor, 4 recursor, 5 quotient, 1 any other);
2 the hints of a definition; 3 the list `all` (for a constructor its type); 4 the list of constructors
(for a recursor its first rule); 5 the list of level parameters; 6 its type; 7 `numNested` (for a recursor
the number of rules); 8 `numParams`; 9 `numIndices` or `cidx`; 10 its Booleans, the first being 1 if it is
not checked; 11 `numMotives`; 12 `numMinors` or `numFields`; 13 to 15 are the search's.

A declaration has 8 cells of `gd`: 0 its kind (0 axiom, 1 quotient, 2 inductive, 3 opaque, 4 theorem, 5
definition); 1 its first constant; 2 to 4 how many types, constructors and recursors; 5 its value, or the
kind of a quotient constant; 6 is the search's. After the last there is one more row, with the number of
constants in cell 1. A rule has 4 cells of `gr`: constructor, `numFields`, right side.

The type of an opaque constant, a theorem or a definition, and the value of the last, may be `2 ^ 31 + v`: then the
term is not in the store, and `v` is its number in the file. -/

@[expose] public section

namespace Soulgem.R

variable (m : Mem) (w : Nat → Tree)

def gcAt (j k : Nat) : Nat := rd m .gc (16 * j + k)
def gdAt (i k : Nat) : Nat := rd m .gd (8 * i + k)
def grAt (r k : Nat) : Nat := rd m .gr (4 * r + k)

abbrev constCount : Nat := rd m .gl 145
abbrev declCount : Nat := rd m .gl 146

def namesOf (o : Nat) : List Name := (items m o).map (nameOf m)

def constOf (j : Nat) : Const := ⟨nameOf m (gcAt m j 0), namesOf m (gcAt m j 5), treeOf m (gcAt m j 6)⟩

def termAt (c : Nat) : Tree := if c < 2 ^ 31 then treeOf m c else w (c - 2 ^ 31)

def plainOf (j : Nat) : Const := ⟨nameOf m (gcAt m j 0), namesOf m (gcAt m j 5), termAt m w (gcAt m j 6)⟩

def flag (j k : Nat) : Bool := (gcAt m j 10).testBit k

def typeOf (j : Nat) : IndType :=
  { constOf m j with
    nparams := gcAt m j 8, nindices := gcAt m j 9, all := namesOf m (gcAt m j 3), ctors := namesOf m (gcAt m j 4)
    nnested := gcAt m j 7, isRec := flag m j 1, isUnsafe := flag m j 0
    flags := if flag m j 2 then .v320 (flag m j 3) (flag m j 4) (flag m j 5) (flag m j 6) (flag m j 7)
      else .v310 (flag m j 3) }

def ctorOf (j : Nat) : Ctor :=
  { constOf m j with
    induct := nameOf m (gcAt m j 3), cidx := gcAt m j 9, nparams := gcAt m j 8, nfields := gcAt m j 12
    isUnsafe := flag m j 0 }

def ruleOf (r : Nat) : Rule := ⟨nameOf m (grAt m r 0), grAt m r 1, treeOf m (grAt m r 2)⟩

def recOf (j : Nat) : Recursor :=
  { constOf m j with
    all := namesOf m (gcAt m j 3), nparams := gcAt m j 8, nindices := gcAt m j 9, nmotives := gcAt m j 11
    nminors := gcAt m j 12, rules := (List.range (gcAt m j 7)).map fun i => ruleOf m (gcAt m j 4 + i)
    k := flag m j 1, isUnsafe := flag m j 0 }

def hintsOf (n : Nat) : Hints := if n = 0 then .opaque else if n = 1 then .abbrev else .regular (n - 2)

def safetyOf (j : Nat) : Safety := if flag m j 1 then .partial else if flag m j 0 then .unsafe else .safe

def quotKindOf (n : Nat) : QuotKind := if n = 0 then .type else if n = 1 then .ctor else if n = 2 then .lift else .ind

def declOf (i : Nat) : Decl :=
  let j := gdAt m i 1
  let all := namesOf m (gcAt m j 3)
  if gdAt m i 0 = 0 then .axiom (constOf m j) (flag m j 0)
  else if gdAt m i 0 = 1 then .quot (constOf m j) (quotKindOf (gdAt m i 5))
  else if gdAt m i 0 = 2 then .inductive ((List.range (gdAt m i 2)).map fun k => typeOf m (j + k))
    ((List.range (gdAt m i 3)).map fun k => ctorOf m (j + gdAt m i 2 + k))
    ((List.range (gdAt m i 4)).map fun k => recOf m (j + gdAt m i 2 + gdAt m i 3 + k))
  else if gdAt m i 0 = 3 then .opaque (plainOf m w j) (w (gdAt m i 5)) (flag m j 0) all
  else if gdAt m i 0 = 4 then .thm (plainOf m w j) (w (gdAt m i 5)) all
  else .def (plainOf m w j) (termAt m w (gdAt m i 5)) (hintsOf (gcAt m j 2)) (safetyOf m j) all

def NameWf (i : Nat) : Prop := rd m .nm (4 * i + 1) < i ∧ (rd m .nm (4 * i) = 2 ∨
  rd m .nm (4 * i) = 1 ∧ (String.fromUTF8? ⟨(bytesOf m (rd m .nm (4 * i + 2)) (rd m .nm (4 * i + 3))).toArray⟩).isSome)

def LevelWf (i : Nat) : Prop := let w := rd m .rl i
  if w / 2 ^ 62 = 1 then left w ≤ lastName m else left w < i ∧ (w / 2 ^ 62 ≠ 0 → right w < i)

def NamesWf (o : Nat) : Prop := ∀ i ∈ items m o, i ≤ lastName m

def SharedTerm (t : Nat) : Prop := t < 2 ^ 30 ∧ Wf m t

def TermWf (c : Nat) : Prop := c < 2 ^ 31 → SharedTerm m c

structure HeadWf (j k : Nat) : Prop where
  name : gcAt m j 0 ≤ lastName m
  kind : gcAt m j 1 = k
  params : NamesWf m (gcAt m j 5)

structure ConstWf (j k : Nat) : Prop extends HeadWf m j k where
  type : SharedTerm m (gcAt m j 6)

structure TypeWf (j : Nat) : Prop extends ConstWf m j 2 where
  all : NamesWf m (gcAt m j 3)
  ctors : NamesWf m (gcAt m j 4)
  bools : gcAt m j 10 < 2 ^ 8 ∧ (flag m j 2 = false → gcAt m j 10 < 2 ^ 4)

structure CtorWf (j : Nat) : Prop extends ConstWf m j 3 where
  induct : gcAt m j 3 ≤ lastName m
  bools : gcAt m j 10 < 2

structure RecWf (j : Nat) : Prop extends ConstWf m j 4 where
  all : NamesWf m (gcAt m j 3)
  rules : ∀ i < gcAt m j 7, grAt m (gcAt m j 4 + i) 0 ≤ lastName m ∧ SharedTerm m (grAt m (gcAt m j 4 + i) 2)
  bools : gcAt m j 10 < 4

def size (i : Nat) : Nat := if gdAt m i 0 = 2 then gdAt m i 2 + gdAt m i 3 + gdAt m i 4 else 1

structure DeclWf (i : Nat) : Prop where
  next : gdAt m (i + 1) 1 = gdAt m i 1 + size m i
  plain : gdAt m i 0 ≠ 2 → HeadWf m (gdAt m i 1) (if gdAt m i 0 = 1 then 5 else 1)
  low : gdAt m i 0 < 2 → SharedTerm m (gcAt m (gdAt m i 1) 6)
  type : 2 < gdAt m i 0 → TermWf m (gcAt m (gdAt m i 1) 6)
  quot : gdAt m i 0 = 1 → gdAt m i 5 < 4
  checked : gdAt m i 0 = 1 ∨ gdAt m i 0 = 4 → flag m (gdAt m i 1) 0 = false
  «partial» : 4 < gdAt m i 0 → flag m (gdAt m i 1) 1 → flag m (gdAt m i 1) 0
  value : 4 < gdAt m i 0 → TermWf m (gdAt m i 5)
  types : gdAt m i 0 = 2 → ∀ k < gdAt m i 2, TypeWf m (gdAt m i 1 + k)
  ctors : gdAt m i 0 = 2 → ∀ k < gdAt m i 3, CtorWf m (gdAt m i 1 + gdAt m i 2 + k)
  recs : gdAt m i 0 = 2 → ∀ k < gdAt m i 4, RecWf m (gdAt m i 1 + gdAt m i 2 + gdAt m i 3 + k)

variable {m} in
theorem DeclWf.const {i : Nat} (h : DeclWf m i) (hi : gdAt m i 0 < 2) : ConstWf m (gdAt m i 1) (if gdAt m i 0 = 1 then 5 else 1) :=
  ⟨h.plain (by omega), h.low hi⟩

variable {m w} in
theorem termAt_low {c : Nat} (h : c < 2 ^ 31) : termAt m w c = treeOf m c := if_pos h

variable {m w} in
theorem termAt_high {c : Nat} (h : 2 ^ 31 ≤ c) : termAt m w c = w (c - 2 ^ 31) := if_neg (Nat.not_lt.mpr h)

variable {m w} in
theorem plainOf_low {j : Nat} (h : gcAt m j 6 < 2 ^ 31) : plainOf m w j = constOf m j := by rw [plainOf, termAt_low h]; rfl

def Cites (i v : Nat) : Prop := (gdAt m i 0 = 3 ∨ gdAt m i 0 = 4) ∧ v = gdAt m i 5 ∨
  2 < gdAt m i 0 ∧ gcAt m (gdAt m i 1) 6 = 2 ^ 31 + v ∨ 4 < gdAt m i 0 ∧ gdAt m i 5 = 2 ^ 31 + v

variable {m w} in
theorem declOf_congr {w' : Nat → Tree} {i : Nat} (h : ∀ v, Cites m i v → w' v = w v) : declOf m w' i = declOf m w i := by
  have t : ∀ c, (2 ^ 31 ≤ c → Cites m i (c - 2 ^ 31)) → termAt m w' c = termAt m w c := fun c hc => by
    unfold termAt; split
    · rfl
    · exact h _ (hc (by omega))
  unfold declOf
  by_cases k : 2 < gdAt m i 0
  · have e : plainOf m w' (gdAt m i 1) = plainOf m w (gdAt m i 1) := by
      rw [plainOf, t _ fun hc => .inr (.inl ⟨k, by omega⟩)]; rfl
    simp only [e, show ¬ gdAt m i 0 = 0 by omega, show ¬ gdAt m i 0 = 1 by omega, show ¬ gdAt m i 0 = 2 by omega, ite_false]
    split
    · next k3 => rw [h _ (.inl ⟨.inl k3, rfl⟩)]
    split
    · next k4 => rw [h _ (.inl ⟨.inr k4, rfl⟩)]
    · rw [t _ fun hc => .inr (.inr ⟨by omega, by omega⟩)]
  · have : gdAt m i 0 = 0 ∨ gdAt m i 0 = 1 ∨ gdAt m i 0 = 2 := by omega
    rcases this with e | e | e <;> simp only [e, Nat.reduceEqDiff, ite_true, ite_false, Nat.one_ne_zero, Nat.succ_ne_zero]

structure Stores (ds : List Decl) : Prop where
  anonymous : nameOf m 0 = .anonymous
  names : ∀ i, 0 < i → i ≤ lastName m → NameWf m i
  levels : ∀ i, 0 < i → i < levelCount m → LevelWf m i
  decls : ds = (List.range (declCount m)).map (declOf m w)
  wf : ∀ i < declCount m, DeclWf m i
  first : gdAt m 0 1 = 0
  last : gdAt m (declCount m) 1 = constCount m
  small : lastName m < 2 ^ 30 ∧ constCount m < 2 ^ 28 ∧ declCount m < 2 ^ 29 - 1

end Soulgem.R
