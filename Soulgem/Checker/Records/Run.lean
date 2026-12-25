module

public import Soulgem.Checker.Records.Prog
public import Soulgem.Checker.Levels.Prog
public import Soulgem.Checker.Records.Other
public import Soulgem.Checker.Numbers.Conlit
public import Soulgem.Checker.Marks.Prog
meta import Soulgem.Checker.Records.Prog
meta import Soulgem.Checker.Levels.Prog
meta import Soulgem.Checker.Records.Other
meta import Soulgem.Checker.Numbers.Conlit

@[expose] public section

namespace Soulgem.R.Run

def rest : Fn → Stmt
  | .whnf => .ite (.shr 28 (L .vh &0) ≐ #1 ⋎ .shr 28 (L .vh &0) ≐ #7) .skip (0 ≔ #0)
  | .imax => 2 ≔ L .va &0 ;; 3 ≔ L .va &1 ;; .call 4 .lnode [#3, &2, &3] ;; .call 0 .intern [#(2 ^ 28), &4, #0, #0, #0]
  | .typeof => .ite (.shr 28 (L .vh &0) ≐ #1)
      (2 ≔ L .va &0 ;; .call 4 .lnode [#0, &2, #0] ;; .call 0 .intern [#(2 ^ 28), &4, #0, #0, #0]) (0 ≔ #0)
  | .eqsame => .ite (&0 ≐ &1) (0 ≔ #1) (0 ≔ #0)
  | f => Levels.prog f

def P : Fn → Stmt := inferProg (recProg fun
  | .whnf => rest .whnf | .imax => rest .imax | .typeof => rest .typeof | .eqsame => rest .eqsame | .other => otherP
  | .marks => marksP | .litnum => numP .ld | .conlit => conlitP | .mac => macP | .ncmp => ncmpP | .natop => natopP | .dgnum => numP .dg
  | .recipe => recipeP | .dig => digP | .place => placeP | .fewer => fewerP | .qsearch => qsearchP
  | .levels => Levels.prog .levels | .self => Levels.prog .self | .inst => Levels.prog .inst
  | .linst => Levels.prog .linst | .lnode => Levels.prog .lnode | .lmake => Levels.prog .lmake
  | .leqv => Levels.prog .leqv | .lle => Levels.prog .lle | .lval => Levels.prog .lval
  | .lbelow => Levels.prog .lbelow | .lunless => Levels.prog .lunless | .levmiss => Levels.prog .levmiss | .lrow => Levels.prog .lrow
  | .instkey => Levels.prog .instkey | _ => .refuse)

def tab (l : List Nat) (i : Nat) : Nat := l.getD i 0
def app (f a : Nat) := f * 2 ^ 31 + a
def lam (A b : Nat) := 2 ^ 62 + app A b
def pi (A b : Nat) := 2 * 2 ^ 62 + app A b
def cst (a : Nat) := 50 * 2 ^ 58 + a * 2 ^ 27

/-- Terms: 1 `Prop`, 2 `P`, 3 `p`, 4 variable 0, 5 variable 1, 7 `q → q`, 8 `∀ q, q → q`, 9 and 10
`fun q h => h`, 11 `t`, 12 `Prop → Prop`, 13 `fun q => q`, 14 `Sort u`, 15 `P → P`, 16 `fun h : P => h`, 17 `Sort u → Sort u`,
18 `fun x : Sort u => x`. -/
def nodes : List Nat := [0, 49 * 2 ^ 58, cst 1, cst 2, 48 * 2 ^ 58, 48 * 2 ^ 58 + 2 ^ 27, 0, pi 4 5, pi 1 7, lam 4 4,
  lam 1 9, cst 3, pi 1 1, lam 1 4, 49 * 2 ^ 58 + 2 ^ 27, pi 2 2, lam 2 4, pi 14 14,
  lam 14 4]

structure Row where
  kind : Nat
  type : Nat
  value : Nat := 0
  out : Nat := 0
  names : Nat := 0

def rows : List Row := [⟨0, 0, 0, 0, 0⟩,
  ⟨7, 1, 0, 1, 0⟩,       -- axiom P : Prop
  ⟨7, 2, 0, 1, 0⟩,       -- axiom p : P
  ⟨1, 2, 4, 1, 0⟩,       -- theorem t : P := p
  ⟨1, 8, 11, 0, 0⟩,      -- theorem u : ∀ q, q → q := fun q h => h
  ⟨4, 12, 14, 0, 0⟩,     -- def f : Prop → Prop := fun q => q
  ⟨5, 15, 17, 1, 0⟩,     -- opaque o : P → P := fun h => h
  ⟨3, 8, 0, 0, 0⟩,       -- an axiom of the clean part
  ⟨1, 2, 11, 1, 0⟩,      -- wrong: theorem : P := fun q h => h
  ⟨1, 2, 4, 0, 0⟩,       -- wrong: said to be clean, but names P and p
  ⟨1, 8, 11, 1, 0⟩,      -- wrong: said to be outside, but is clean
  ⟨1, 12, 14, 0, 0⟩,     -- wrong: a theorem whose type is no proposition
  ⟨1, 2, 0, 1, 0⟩,       -- wrong: no value
  ⟨4, 4, 14, 0, 0⟩,      -- wrong: an open type
  ⟨4, 17, 19, 0, 0⟩,     -- wrong: `Sort u → Sort u` without a parameter u
  ⟨4, 17, 19, 0, 1⟩,     -- the same with u
  ⟨2, 0, 0, 0, 0⟩,       -- the block of `Eq`; not a record for this procedure
  ⟨6, 0, 16, 0, 0⟩,      -- the quotient, which needs `Eq`
  ⟨6, 0, 16, 1, 0⟩,      -- wrong: the quotient, said to be outside
  ⟨6, 0, 19, 0, 0⟩]      -- wrong: the quotient needs a later record

def file (dg : List Nat) : Mem := fun c i => match c with
  | .nd => tab nodes i
  | .mk => tab [0, 0, 0, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 2 ^ 31, 0, 0, 2 ^ 31, 2 ^ 31] i
  | .ci => if i < rows.length then i else 0
  | .gc => if i % 16 = 0 then i / 16 + 1 else 0
  | .pr => 2 ^ 63
  | .ck => (rows.getD i ⟨0, 0, 0, 0, 0⟩).kind
  | .cl => (rows.getD i ⟨0, 0, 0, 0, 0⟩).names
  | .ct => (rows.getD i ⟨0, 0, 0, 0, 0⟩).type
  | .cp => (rows.getD i ⟨0, 0, 0, 0, 0⟩).value
  | .co => (rows.getD i ⟨0, 0, 0, 0, 0⟩).out
  | .rp => tab dg i
  | .dw => tab [0, 1, 7] i
  | .rl => tab [0, 2 ^ 62 + 7 * 2 ^ 31] i
  | .gl => tab [2, 0, 1, 0, 1, 63, 2 ^ 31 - 1, 2 ^ 31 - 1] i + (if i = 32 ∨ i = 33 then 1 else 0) +
      (if i = 34 ∨ i = 35 then 2 else 0) + if i = 145 then rows.length - 1 else 0
  | .vh => tab [0, 12 * 2 ^ 28] i
  | .cx => tab [2 ^ 32] i
  | _ => 0

def call (f : Fn) (as : List Nat) (m : Mem) : Option Mem :=
  match (P f).exec P 400 m (args as) with
  | .go m _ => some m
  | _ => none

def mark (r : Nat) (m : Mem) : Option Mem :=
  (call .record [r] m).bind (call .mark [r]) |>.bind fun m => if rd m .co r = 0 then some m else call .reset [] m

def upTo (l : List Nat) (m : Mem) : Option Mem := l.foldlM (fun m r => mark r m) m

def marksOf (dg l : List Nat) : Option (List Nat) := (upTo l (file dg)).map fun m =>
  (List.range rows.length).filter fun r => rd m .cm r ≠ 0

def good : List (List Nat) :=
  [[1], [1, 2, 3], [4], [5], [1, 6], [7], [3], [15], [17], [1, 2, 3, 4, 5, 6, 7, 15, 17]]
def bad : List (List Nat) := [[8], [9], [10], [11], [12], [13], [14], [16], [18], [19], [5, 4], [0]]

#guard good.map (marksOf []) = good.map some
#guard bad.map (marksOf []) = bad.map fun _ => none

def short (m : Mem) : Mem := wr m .gl 145 3
#guard ((call .record [3] (short (file []))).isSome, (call .record [4] (short (file []))).isSome, (call .record [4] (file [])).isSome) =
  (true, false, true)

#guard [4, 0, 3].map (fun v => (call .record [4] (wr (file []) .ci 4 v)).isSome) = [true, false, false]

#guard let m := (upTo [4] (file [])).get!
  ((call .record [3] m).isSome, (((call .reset [] m).bind (call .record [3])).bind (call .mark [3])).map fun m => rd m .cm 3) = (false, some 1)

#guard ((call .reset [] (wr (file []) .gl 8 5)).map fun m => rd m .gl 8) = some 0

#guard (((call .record [3] (file [])).bind (call .reset [])).bind (call .mark [3])).isNone

#guard (((call .record [3] (file [])).bind (call .mark [3])).bind (call .record [4])).isNone
#guard ((call .record [3] (file [])).bind (call .mark [4])).isNone
#guard (call .mark [3] (file [])).isNone

end Soulgem.R.Run
