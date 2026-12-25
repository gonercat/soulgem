module

public import Soulgem.Checker.Evaluate.Evaluator
public import Soulgem.Checker.Report.Output

@[expose] public section

namespace Soulgem.Layout

open R (Exp Cnd Stmt Mem Loc L need fnE argE idxE listE)

/-- Column, shift of the index and first cell of each array. 58 stack, 59 output, 60 to 69 items of a node,
70 its kind, 71 to 75 its fields. A name: 80 its kind (0 anonymous, 1 string, 2 number), 81 its parent, 82 the
place of its text or its number, 83 the length; 84 the bytes. 85 constants of Lean. 86 the name of
each constant of the file, 87 its type or, from `2 ^ 31` on, the number of a type that is not in the store. 88 length of the input, in cell 8 the number of constants. 89 number of nodes,
root: cells of node 0, of which no rule reads an item. -/
def place : Nat → R.Col × Nat × Nat
  | 58 => (.rs, 0, 0)
  | 59 => (.ou, 0, 0)
  | 80 => (.nm, 2, 0)
  | 81 => (.nm, 2, 1)
  | 82 => (.nm, 2, 2)
  | 83 => (.nm, 2, 3)
  | 84 => (.nb, 0, 0)
  | 85 => (.gl, 0, 128)
  | 86 => (.gc, 4, 0)
  | 87 => (.gc, 4, 6)
  | 88 => (.gl, 0, 137)
  | 89 => (.rp, 0, 0)
  | a => (.rp, 4, a - 60)

def view (m : Mem) (a i : Nat) : Nat :=
  R.rd m (place a).1 ((i * 2 ^ (place a).2.1 % 2 ^ 64 + (place a).2.2) % 2 ^ 64)
def index (a : Nat) (e : Exp) : Exp := .add (.shl (place a).2.1 e) (.lit (place a).2.2)
def peek (a : Nat) (e : Exp) : Exp := .load (place a).1 (index a e)
def poke (a : Nat) (i e : Exp) : Stmt := .store (place a).1 (index a i) e

def chr (c : Char) : Nat := c.toNat
def n (i : Nat) : Exp := .lit i
def j : Exp := .var 0
def item (p : Nat) (e : Exp) : Exp := peek (60 + p) e
def it (p : Nat) : Exp := item p j
def kind : Exp → Exp := peek 70
def fA : Exp → Exp := peek 71
def fB : Exp → Exp := peek 72
def fC : Exp → Exp := peek 73
def fD : Exp → Exp := peek 74
def fE : Exp → Exp := peek 75
def nameKind : Exp → Exp := peek 80
def nameUp : Exp → Exp := peek 81
def nameAt : Exp → Exp := peek 82
def nameLen : Exp → Exp := peek 83
def textByte : Exp → Exp := peek 84
def own (i : Nat) : Exp := peek 85 (n i)
def entryName : Exp → Exp := peek 86
def entryType : Exp → Exp := peek 87
def entries : Exp := peek 88 (n 8)
def inputLength : Exp := peek 88 (n 0)
def nodes : Exp := peek 89 (n 0)
def root : Exp := peek 89 (n 1)

def node (e : Exp) : Exp := L .nd e
def isApp (e : Exp) : Cnd := .lt (node e) (n (2 ^ 62))
def isLam (e : Exp) : Cnd := .shr 62 (node e) ≐ n 1
def isPi (e : Exp) : Cnd := .shr 62 (node e) ≐ n 2
def isLeaf (k : Nat) (e : Exp) : Cnd := .shr 58 (node e) ≐ n k
def lft (e : Exp) : Exp := fnE (node e)
def rgt (e : Exp) : Exp := argE (node e)
def idx (e : Exp) : Exp := idxE (node e)

def tt : Cnd := .eq (n 0) (n 0)

def any : List Cnd → Cnd
  | [] => .not tt
  | c :: l => c ⋎ any l

def shape : Nat → Nat → List (Option Char) → Cnd
  | _, 0, _ => tt
  | p, r + 1, [] => it p ≐ n 0 ⋏ shape (p + 1) r .nil
  | p, r + 1, some c :: l => it p ≐ .lit (chr c) ⋏ shape (p + 1) r l
  | p, r + 1, none :: l => shape (p + 1) r l

def before (e : Exp) (k : Nat) : Cnd := .lt e j ⋏ kind e ≐ n k

def below : Nat → Cnd
  | 0 => tt
  | p + 1 => .lt (it p) j ⋏ below p

def tokens : List String :=
  ["UNPROVED ", "ACCEPT ", " BYTES ", " LINES\n", "fun x", "forall x", "( rec ", " : ", "=> ", ", ", ") ", "exists x"]

def tok (p t : Nat) : Cnd := kind (it p) ≐ n (20 + t)

/-! Kinds: 1 number, 2 text, 3 name, 5 type, 6 term that spells a type, 7 context, 8 variable, 9 term
of a sentence, 10 lines, 11 report, 12 term that a word abbreviates, 13 term that is a numeral. -/

def number : Cnd :=
  let q := it 0
  (.lt (fA j) (n 10) ⋏ it 0 ≐ .add (fA j) (n 48) ⋏ shape 1 9 .nil) ⋎
  (before q 1 ⋏ .not (fA q ≐ n 0) ⋏ .lt (fA q) (n (2 ^ 60)) ⋏ .lt (fB j) (n 10) ⋏ it 1 ≐ .add (fB j) (n 48) ⋏
    fA j ≐ .add (.mul (fA q) (n 10)) (fB j) ⋏ shape 2 8 .nil)

def isHex (i d : Exp) : Cnd := (.lt d (n 10) ⋏ i ≐ .add d (n 48)) ⋎ (.not (.lt d (n 10)) ⋏ i ≐ .add d (n 55))

def visible (c : Exp) : Cnd :=
  .not (.lt c (n 33)) ⋏ .lt c (n 127) ⋏ .not (c ≐ n 35) ⋏ .not (c ≐ n 37) ⋏ .not (c ≐ n 46)

def bytes : Cnd :=
  let q := it 0
  let c := textByte (.add (fA j) (fB q))
  (fB j ≐ n 0 ⋏ shape 0 10 .nil) ⋎
  (before q 2 ⋏ fA q ≐ fA j ⋏ .lt (fB q) (n (2 ^ 32)) ⋏ fB j ≐ .add (fB q) (n 1) ⋏
    ((visible c ⋏ it 1 ≐ c ⋏ shape 2 8 .nil) ⋎
     (.not (visible c) ⋏ it 1 ≐ n 37 ⋏ isHex (it 2) (.shr 4 c) ⋏ isHex (it 3) (.low 4 c) ⋏ shape 4 6 .nil)))

def name : Cnd :=
  let w := fA j
  let up := before (it 0) 3 ⋏ fA (it 0) ≐ nameUp w
  (nameKind w ≐ n 0 ⋏ shape 0 10 .nil) ⋎
  (nameKind w ≐ n 1 ⋏ up ⋏ before (it 2) 2 ⋏ fA (it 2) ≐ nameAt w ⋏ fB (it 2) ≐ nameLen w ⋏
    shape 0 10 ([none, some '.', none])) ⋎
  (nameKind w ≐ n 2 ⋏ up ⋏ before (it 2) 1 ⋏ fA (it 2) ≐ nameAt w ⋏
    shape 0 10 ([none, some '#', none]))

def isProp (e : Exp) : Cnd := before e 5 ⋏ item 0 e ≐ .lit (chr 'P')
def isNat (e : Exp) : Cnd := before e 5 ⋏ item 0 e ≐ .lit (chr 'N')
def isArrow (e : Exp) : Cnd := before e 5 ⋏ item 0 e ≐ .lit (chr '(')
def isFn (e a b : Exp) : Cnd := isArrow e ⋏ item 2 e ≐ a ⋏ item 6 e ≐ b

def type : Cnd :=
  shape 0 10 ("Prop ".toList.map some) ⋎ shape 0 10 ("Nat ".toList.map some) ⋎
  (before (it 2) 5 ⋏ before (it 6) 5 ⋏
    shape 0 10 ([some '(', some ' ', none, some '-', some '>', some ' ', none, some ')', some ' ']))

def isOwn (e : Exp) (i : Nat) (one : Bool) : Cnd :=
  isLeaf 50 e ⋏ idx e ≐ own i ⋏ listE (node e) ≐ if one then own 6 else n 0

def spells : Cnd :=
  let e := fA j
  let b := fB j
  (isProp b ⋏ isLeaf 49 e ⋏ idx e ≐ own 7) ⋎ (isNat b ⋏ isOwn e 0 false) ⋎
  (isFn b (fB (fC j)) (fB (fD j)) ⋏ isPi e ⋏ before (fC j) 6 ⋏ fA (fC j) ≐ lft e ⋏
    before (fD j) 6 ⋏ fA (fD j) ≐ rgt e)

def isCtx (e : Exp) : Cnd := .lt e j ⋏ (e ≐ n 0 ⋎ kind e ≐ n 7)

def context : Cnd :=
  isCtx (fA j) ⋏ ((fB j ≐ n 0 ⋏ fC j ≐ fC (fA j)) ⋎
    (before (fB j) 5 ⋏ .not (fB j ≐ n 0) ⋏ .lt (fC (fA j)) (n (2 ^ 31)) ⋏ fC j ≐ .add (fC (fA j)) (n 1)))

def variable_ : Cnd :=
  let g := fA j
  before g 7 ⋏
  ((.not (fB g ≐ n 0) ⋏ fB j ≐ n 0 ⋏ fC j ≐ fB g ⋏ fD j ≐ fC (fA g)) ⋎
   (before (fE j) 8 ⋏ fA (fE j) ≐ fA g ⋏ fC (fE j) ≐ fC j ⋏ fD (fE j) ≐ fD j ⋏
    .lt (fB (fE j)) (n (2 ^ 31)) ⋏ fB j ≐ .add (fB (fE j)) (n 1)))

inductive Pat
  | app (f a : Pat)
  | lam (A b : Pat)
  | pi (A b : Pat)
  | bvar (i : Nat)
  | prop
  | const (i : Nat) (one : Bool)
  | ref (k w : Nat)

def Pat.cnd : Pat → Exp → Cnd
  | app f a, e => isApp e ⋏ f.cnd (lft e) ⋏ a.cnd (rgt e)
  | lam A b, e => isLam e ⋏ A.cnd (lft e) ⋏ b.cnd (rgt e)
  | pi A b, e => isPi e ⋏ A.cnd (lft e) ⋏ b.cnd (rgt e)
  | bvar i, e => isLeaf 48 e ⋏ idx e ≐ n i
  | prop, e => isLeaf 49 e ⋏ idx e ≐ own 7
  | const i one, e => isOwn e i one
  | ref k w, e => before (peek (73 + k) j) 12 ⋏ fA (peek (73 + k) j) ≐ e ⋏ fB (peek (73 + k) j) ≐ n w

namespace Pat

def nat : Pat := const 0 false
def zero : Pat := const 1 false
def succ : Pat → Pat := app (const 2 false)
def fn (b : Pat) : Pat := lam nat b
def two (f a b : Pat) : Pat := app (app f a) b
def rec_ (z s k : Pat) : Pat := app (two (app (const 3 true) (fn nat)) z s) k
def eq (a b : Pat) : Pat := two (app (const 5 true) nat) a b
def not (p : Pat) : Pat := pi p (const 4 false)
def and : Pat := lam prop (lam prop (not (pi (bvar 1) (not (bvar 1)))))

end Pat

open Pat in
def words : List (String × Pat) :=
  [("+ ", fn (fn (rec_ (bvar 1) (fn (fn (succ (bvar 0)))) (bvar 0)))),
    ("monus ", fn (fn (rec_ (bvar 1) (fn (fn (app (ref 0 13) (bvar 0)))) (bvar 0)))),
    ("* ", fn (fn (rec_ zero (fn (fn (two (ref 0 0) (bvar 0) (bvar 3)))) (bvar 0)))),
    ("div ", fn (fn (rec_ zero (fn (fn (app (two (ref 0 14) (two (ref 1 4) (succ (bvar 1)) (bvar 2))
      (succ (bvar 0))) (bvar 0)))) (bvar 1)))),
    ("mod ", fn (fn (rec_ zero (fn (fn (app (two (ref 0 14) (two (ref 1 0) (two (ref 2 1) (succ (bvar 0)) (bvar 2))
      (two (ref 2 1) (bvar 2) (succ (bvar 0)))) zero) (succ (bvar 0))))) (bvar 1)))),
    ("^ ", fn (fn (rec_ (succ zero) (fn (fn (two (ref 0 2) (bvar 0) (bvar 3)))) (bvar 0)))),
    ("gcd ", fn (fn (rec_ zero (fn (fn (app (two (ref 0 14) (two (ref 1 0) (two (ref 2 4) (bvar 3) (succ (bvar 1)))
      (two (ref 2 4) (bvar 2) (succ (bvar 1)))) (succ (bvar 1))) (bvar 0))))
      (two (ref 1 0) (bvar 1) (bvar 0))))),
    ("<= ", fn (fn (eq (two (ref 0 1) (bvar 1) (bvar 0)) zero))),
    ("< ", fn (fn (two (ref 0 7) (succ (bvar 1)) (bvar 0)))),
    ("divides ", fn (fn (not (pi nat (not (eq (bvar 1) (two (ref 0 2) (bvar 2) (bvar 0)))))))),
    ("prime ", fn (two and (two (ref 0 7) (succ (succ zero)) (bvar 0))
      (pi nat (pi (two (ref 1 9) (bvar 0) (bvar 1))
        (two (ref 2 12) (eq (bvar 1) (succ zero)) (eq (bvar 1) (bvar 2))))))),
    ("and ", and),
    ("or ", lam prop (lam prop (pi (not (bvar 1)) (bvar 1)))),
    ("", fn (rec_ zero (fn (fn (bvar 1))) (bvar 0))),
    ("", fn (fn (fn (rec_ (bvar 1) (fn (fn (bvar 2))) (bvar 2)))))]

def wordRule : Cnd :=
  any (words.mapIdx fun i w => fB j ≐ n i ⋏ w.2.cnd (fA j) ⋏ shape 0 10 (w.1.toList.map some))

def numeral : Cnd :=
  (isOwn (fA j) 1 false ⋏ fB j ≐ n 0) ⋎
  (isApp (fA j) ⋏ isOwn (lft (fA j)) 2 false ⋏ before (fC j) 13 ⋏ fA (fC j) ≐ rgt (fA j) ⋏
    .lt (fB (fC j)) (n (2 ^ 32)) ⋏ fB j ≐ .add (fB (fC j)) (n 1))

def sub (p : Nat) (g e : Exp) : Cnd := before (it p) 9 ⋏ fA (it p) ≐ g ⋏ fB (it p) ≐ e

/-! Field `E` of a term node: 1 for a binder without brackets, 2 for one in brackets, 3 for a numeral, else 0. -/

def operand (p : Nat) (g e : Exp) : Cnd := sub p g e ⋏ .not (fE (it p) ≐ n 1)
def body (p : Nat) (g e : Exp) : Cnd := sub p g e ⋏ .not (fE (it p) ≐ n 2)

def small (p : Nat) (v : Exp) : Cnd := before (it p) 1 ⋏ fA (it p) ≐ v

def typed (e b : Exp) : Cnd := before (fD j) 6 ⋏ fA (fD j) ≐ e ⋏ fB (fD j) ≐ b

def under (g b : Exp) : Cnd := .lt g j ⋏ kind g ≐ n 7 ⋏ fA g ≐ fA j ⋏ fB g ≐ b

def infix_ (lo hi : Nat) (x c : Exp → Cnd) : Cnd :=
  let e := fB j
  isApp e ⋏ isApp (lft e) ⋏ before (it 3) 12 ⋏ fA (it 3) ≐ lft (lft e) ⋏
    .not (.lt (fB (it 3)) (n lo)) ⋏ .lt (fB (it 3)) (n hi) ⋏
    operand 2 (fA j) (rgt (lft e)) ⋏ operand 4 (fA j) (rgt e) ⋏ x (fC (it 2)) ⋏ x (fC (it 4)) ⋏ c (fC j) ⋏
    shape 0 10 ([some '(', some ' ', none, none, none, some ')', some ' '])

def equation (q : Nat) (ty : Exp → Cnd) (l : List (Option Char)) : Cnd :=
  let e := fB j
  let f := lft e
  isApp e ⋏ isApp f ⋏ isApp (lft f) ⋏ isOwn (lft (lft f)) 5 true ⋏
    ty (fC (it 2)) ⋏ typed (rgt (lft f)) (fC (it 2)) ⋏ operand 2 (fA j) (rgt f) ⋏ operand q (fA j) (rgt e) ⋏
    fC (it q) ≐ fC (it 2) ⋏ isProp (fC j) ⋏ shape 0 10 l

def terms : List Cnd :=
  let g := fA j
  let e := fB j
  let c := fC j
  let f := lft e
  let a := rgt e;
  [ isLeaf 48 e ⋏ before (fD j) 8 ⋏ fA (fD j) ≐ g ⋏ fB (fD j) ≐ idx e ⋏ fC (fD j) ≐ c ⋏
      small 1 (fD (fD j)) ⋏ shape 0 10 ([some 'x', none, some ' ']),
    isOwn e 4 false ⋏ isProp c ⋏ shape 0 10 ("False ".toList.map some),
    isApp e ⋏ isOwn f 2 false ⋏ sub 7 g a ⋏ fE (it 7) ≐ n 0 ⋏ isNat (fC (it 7)) ⋏ isNat c ⋏
      shape 0 10 ("( succ ".toList.map some ++ [none, some ')', some ' ']),
    isApp e ⋏ operand 2 g f ⋏ operand 5 g a ⋏ isFn (fC (it 2)) (fC (it 5)) c ⋏
      shape 0 10 ([some '(', some ' ', none, some '$', some ' ', none, some ')', some ' ']),
    isPi e ⋏ operand 2 g f ⋏ under (fA (it 6)) (n 0) ⋏ operand 6 (fA (it 6)) a ⋏
      isProp (fC (it 2)) ⋏ isProp (fC (it 6)) ⋏ isProp c ⋏
      shape 0 10 ([some '(', some ' ', none, some '-', some '>', some ' ', none, some ')', some ' ']),
    isPi e ⋏ operand 4 g f ⋏ isOwn a 4 false ⋏ isProp (fC (it 4)) ⋏ isProp c ⋏
      shape 0 10 ("not ".toList.map some ++ [none]),
    equation 5 (fun t => isNat t ⋎ isArrow t)
      ([some '(', some ' ', none, some '=', some ' ', none, some ')', some ' ']),
    equation 7 isProp
      ([some '(', some ' ', none, some '<', some '-', some '>', some ' ', none, some ')', some ' ']),
    infix_ 0 7 isNat isNat,
    infix_ 7 10 isNat isProp,
    infix_ 11 13 isProp isProp,
    isApp e ⋏ before (it 0) 12 ⋏ fA (it 0) ≐ f ⋏ fB (it 0) ≐ n 10 ⋏ operand 1 g a ⋏ isNat (fC (it 1)) ⋏ isProp c ⋏
      shape 0 10 ([none, none]),
    isApp e ⋏ isApp f ⋏ isApp (lft f) ⋏ isApp (lft (lft f)) ⋏
      isOwn (lft (lft (lft f))) 3 true ⋏ isLam (rgt (lft (lft f))) ⋏
      isOwn (lft (rgt (lft (lft f)))) 0 false ⋏ typed (rgt (rgt (lft (lft f)))) c ⋏
      operand 1 g (rgt (lft f)) ⋏ fC (it 1) ≐ c ⋏ operand 2 g (rgt f) ⋏
      isArrow (fC (it 2)) ⋏ isNat (item 2 (fC (it 2))) ⋏
      isFn (item 6 (fC (it 2))) c c ⋏ operand 3 g a ⋏ isNat (fC (it 3)) ⋏ tok 0 6 ⋏ tok 4 10 ⋏
      shape 0 10 ([none, none, none, none, none])]

def binder (t u : Nat) (A b : Exp) : Cnd :=
  before (it 3) 5 ⋏ typed A (it 3) ⋏ under (fA (it 5)) (it 3) ⋏ .not (it 3 ≐ n 0) ⋏
    body 5 (fA (it 5)) b ⋏ small 1 (fC (fA j)) ⋏ tok 0 t ⋏ tok 2 7 ⋏ tok 4 u ⋏
    shape 0 10 ([none, none, none, none, none, none])

def binders_ : List Cnd :=
  let e := fB j
  let c := fC j
  let f := lft e
  let a := rgt e;
  [ isLam e ⋏ binder 4 8 f a ⋏ isFn c (it 3) (fC (it 5)),
    isPi e ⋏ binder 5 9 f a ⋏ isProp (fC (it 5)) ⋏ isProp c,
    isPi e ⋏ isOwn a 4 false ⋏ isPi f ⋏ isPi (rgt f) ⋏ isOwn (rgt (rgt f)) 4 false ⋏
      binder 11 9 (lft f) (lft (rgt f)) ⋏ isProp (fC (it 5)) ⋏ isProp c]

def term : Cnd :=
  (fE j ≐ n 0 ⋏ any terms) ⋎ (fE j ≐ n 1 ⋏ any binders_) ⋎
  (fE j ≐ n 2 ⋏ sub 2 (fA j) (fB j) ⋏ fE (it 2) ≐ n 1 ⋏ fC j ≐ fC (it 2) ⋏
    shape 0 10 ([some '(', some ' ', none, some ')', some ' '])) ⋎
  (fE j ≐ n 3 ⋏ before (fD j) 13 ⋏ fA (fD j) ≐ fB j ⋏ isNat (fC j) ⋏ small 0 (fB (fD j)) ⋏
    shape 0 10 ([none, some ' ']))

def named (i : Exp) : Cnd := .not (L .co (.add i (n 1)) ≐ n 0)

def lines : Cnd :=
  let q := it 0
  let i := fD j
  let line := .lt (fB q) (n (2 ^ 31)) ⋏ fB j ≐ .add (fB q) (n 1)
  (fA j ≐ n 0 ⋏ fB j ≐ n 0 ⋏ fC j ≐ n 0 ⋏ shape 0 10 .nil) ⋎
  (before q 10 ⋏ (.not (.lt i (fA q)) ⋏ .lt i entries ⋏ fA j ≐ .add i (n 1) ⋏ fC j ≐ .add (fC q) (n 1)) ⋏
    named i ⋏ line ⋏ tok 1 0 ⋏ before (it 2) 3 ⋏ fA (it 2) ≐ entryName i ⋏
    shape 0 10 ([none, none, none, some ' ', some ';', some '\n'])) ⋎
  (before q 10 ⋏ (fA j ≐ fA q ⋏ fC j ≐ fC q) ⋏ line ⋏ .not (.lt entries (fD j)) ⋏ L .ck (fD j) ≐ n 1 ⋏ L .co (fD j) ≐ n 0 ⋏
    .lt (entryType (.sub (fD j) (n 1))) (n (2 ^ 31)) ⋏
    body 6 (n 0) (L .ct (fD j)) ⋏ isProp (fC (it 6)) ⋏
    shape 0 10 ([none, some 'T', some 'R', some 'U', some 'E', some ' ', none, some ';', some '\n']))

def report : Cnd :=
  before (it 0) 10 ⋏ tok 1 1 ⋏ small 2 inputLength ⋏
    tok 3 2 ⋏ small 4 (fB (it 0)) ⋏ tok 5 3 ⋏
    shape 0 10 ([none, none, none, none, none, none])

def rules : List (Nat × Cnd) :=
  [(1, number), (2, bytes), (3, name), (5, type), (6, spells), (7, context), (8, variable_), (9, term),
    (10, lines), (11, report), (12, wordRule), (13, numeral)] ++
  tokens.mapIdx fun t s => (20 + t, shape 0 10 (s.toList.map some))

def rule : Cnd :=
  (.lt j (n 128) ⋏ kind j ≐ n 0 ⋏ fC j ≐ n 0) ⋎
  (.not (.lt j (n 128)) ⋏ below 10 ⋏ any (rules.map fun x => kind j ≐ n x.1 ⋏ x.2))

end Soulgem.Layout
