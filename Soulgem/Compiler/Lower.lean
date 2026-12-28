import Soulgem.Checker.Evaluate.R
import Soulgem.Compiler.Parse
import Soulgem.Compiler.Tidy

/-! Makes statements of R from a parsed program. Nothing here is trusted. A pointer is the number of a cell in a column, or of an element
among all those of its structure; every static variable has its cells in `tx`, `z4` or `z8`. -/

namespace Soulgem.Lower

open Front
open R (Exp Cnd Stmt Fn Col)
open Tidy (bound isTrue ofBool cTrue cFalse cNot cAnd cOr ite2 seldom Part Info)

def seqs (l : Array Stmt) : Stmt := Tidy.seqs l.toList

/-! ### Expressions and statements of R -/

def bin? : Exp → Option (Exp × Exp)
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => some (a, b)
  | _ => none

def sub? : Exp → Option Exp
  | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => some a
  | _ => none

partial def expAny (p : Exp → Bool) (e : Exp) : Bool :=
  p e || (sub? e).any (expAny p) || (bin? e).any fun (a, b) => expAny p a || expAny p b

def isVar (x : Nat) : Exp → Bool | .var y => x = y | _ => false
def isZero : Exp → Bool | .lit 0 => true | _ => false
def uses (x : Nat) : Exp → Bool := expAny fun | .var y => x = y | _ => false
def reads (c : Col) : Exp → Bool := expAny fun | .load d _ => c = d | .text .. => c = .tx | _ => false
def loads : Exp → Bool := expAny fun | .load .. | .text .. => true | _ => false

/-- Whether `s` can change the value of `e`. -/
def touches (e : Exp) : Stmt → Bool
  | .set x _ => uses x e
  | .store c _ _ => reads c e
  | .call x _ _ => uses x e || loads e
  | .seq s t | .ite _ s t => touches e s || touches e t
  | .loop _ s => touches e s
  | _ => false

/-! ### Values -/

mutual
/-- `nn`: a signed number that is not negative. A signed number stands as its two's complement. -/
inductive V
  | sc (e : Exp) (bits : Nat) (signed nn : Bool)
  | pt (e : Exp) (t : Ty) (c : Option Col)
  | obj (fs : List (String × V))
  | mem (s : String) (i : Exp)
  | ref (l : LV)
  | void
inductive LV
  | loc (x : Nat) (t : Ty) (c : Option Col)
  | cell (c : Col) (i : Exp) (t : Ty)
  | mem (s : String) (i : Exp)
  | obj (fs : List (String × LV))
  | arr (n : Nat) (t : Ty) (i : Exp) (c : Option Col)
end
/-- What a name stands for: a variable in its place, or a value. -/
inductive Bind
  | var (l : LV)
  | val (v : V)
instance : Inhabited V := ⟨.void⟩
instance : Inhabited LV := ⟨.obj []⟩

/-- A field: cells of a column, or elements of another structure. The cell is `base + i * step`, the element likewise. -/
structure Place where
  name : String
  ty : Ty
  col : Col
  base : Nat
  step : Nat

/-- Where the arrays of procedures lie: `split`: each element in a local; `at'`: in the frame of a call, for procedures that call themselves. -/
structure Frames where
  split : List String := []
  at' : List (String × Nat) := []
  size : List (String × Nat) := []
  top : Nat := 0

structure G where
  prog : Prog
  funs : List (String × Fun)
  own : List (String × Nat)
  proved : String → Option Fn
  cols : List (String × Col)
  recs : List (String × List Place)
  vars : List (String × LV)
  strs : List (String × Nat)
  frames : Frames

structure St where
  next : Nat
  wide : Array Nat
  code : Array Stmt := #[]
  env : List (String × Bind) := []
  scope : String
  line : Nat := 0
  flag : Nat
  levels : Nat := 1
  brk : Nat := 0
  cont : Nat := 0
  back : Nat := 0
  result : Option LV := none
  frame : Nat := 0
  dead : Bool := false
  /-- Whether the next condition mostly holds. -/
  hint : Option Bool := none

abbrev M := ReaderT G (StateT St (Except String))

def oops {α : Type} (m : String) : M α := do throw s!"line {(← get).line}, {(← get).scope}: {m}"

def emit (s : Stmt) : M Unit := modify fun st => { st with code := st.code.push s }

def capture {α : Type} (x : M α) : M (Array Stmt × α) := do
  let was := (← get).code
  let dead := (← get).dead
  modify ({ · with code := #[], dead := false })
  let a ← x
  let c := (← get).code
  modify ({ · with code := was, dead })
  return (c, a)

def fresh (bits : Nat) : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1, wide := s.wide.push bits })
def newLevel : M Nat := modifyGet fun s => (s.levels, { s with levels := s.levels + 1 })

partial def add2 : Exp → Exp → Exp
  | .lit a, .lit b => .lit ((a + b) % 2 ^ 64)
  | e, .lit 0 | .lit 0, e => e
  | .add a (.lit b), .lit c => add2 a (.lit ((b + c) % 2 ^ 64))
  | .sub a (.lit b), .lit c => if c ≥ b then add2 a (.lit (c - b)) else .sub a (.lit (b - c))
  | .lit a, e => .add e (.lit a)
  | .add a (.lit b), e => add2 (.add a e) (.lit b)
  | e, .add a (.lit b) => add2 (.add e a) (.lit b)
  | a, b => .add a b

def sub2 : Exp → Exp → Exp
  | .lit a, .lit b => .lit ((a + 2 ^ 64 - b) % 2 ^ 64)
  | e, .lit 0 => e
  | .add a (.lit b), .lit c => if b ≥ c then add2 a (.lit (b - c)) else .sub a (.lit (c - b))
  | a, b => .sub a b

def shl2 : Nat → Exp → Exp
  | 0, e => e
  | k, .lit n => .lit (n <<< k % 2 ^ 64)
  | k, .shl j e => .shl (k + j) e
  | k, e => .shl k e

def shr2 : Nat → Exp → Exp
  | 0, e => e
  | k, .lit n => .lit (n >>> k)
  | k, .shr j e => .shr (k + j) e
  | k, e => .shr k e

def pow2 (n : Nat) : Option Nat := if n = 2 ^ n.log2 then some n.log2 else none

def mul2 : Exp → Exp → Exp
  | .lit a, .lit b => .lit (a * b % 2 ^ 64)
  | .lit a, e | e, .lit a => if a = 0 then .lit 0 else match pow2 a with
    | some k => shl2 k e
    | none => .mul e (.lit a)
  | a, b => .mul a b

/-- An expression with the same lowest `k` bits. -/
partial def strip (k : Nat) : Exp → Exp
  | .lit n => .lit (n % 2 ^ k)
  | .low j a => if k ≤ j then strip k a else .low j a
  | .add a b => match strip k b with
    | .lit n => if n ≥ 2 ^ (k - 1) && k < 64 then sub2 (strip k a) (.lit (2 ^ k - n)) else add2 (strip k a) (.lit n)
    | b => add2 (strip k a) b
  | .sub a b => sub2 (strip k a) (strip k b)
  | .mul a b => mul2 (strip k a) (strip k b)
  | .shl j a => shl2 j (strip k a)
  | .xor a b => .xor (strip k a) (strip k b)
  | .or a b => .or (strip k a) (strip k b)
  | e => e

def low2 (w : Array Nat) (k : Nat) (e : Exp) : Exp :=
  if bound w e ≤ k then e else match strip k e with
  | .lit n => .lit (n % 2 ^ k)
  | .low j a => .low (min j k) a
  | e => if bound w e ≤ k then e else .low k e

def and2 (w : Array Nat) : Exp → Exp → Exp
  | .lit a, .lit b => .lit (a &&& b)
  | .lit a, e | e, .lit a =>
    if a = 0 then .lit 0 else if a = 2 ^ (a.log2 + 1) - 1 then low2 w (a.log2 + 1) e else .and e (.lit a)
  | a, b => .and a b

def or2 : Exp → Exp → Exp
  | .lit a, .lit b => .lit (a ||| b)
  | .lit 0, e | e, .lit 0 => e
  | .lit a, e => .or e (.lit a)
  | a, b => .or a b

def xor2 : Exp → Exp → Exp
  | .lit a, .lit b => .lit (a ^^^ b)
  | .lit 0, e | e, .lit 0 => e
  | .lit a, e => .xor e (.lit a)
  | a, b => .xor a b

def lowE (k : Nat) (e : Exp) : M Exp := return low2 (← get).wide k e

/-- The value in a new local. -/
def keep (v : V) : M V := do
  let new (e : Exp) (b : Nat) : M Exp := do let x ← fresh b; emit (.set x e); return .var x
  match v with
  | .sc e b s n => return .sc (← new e b) b s n
  | .pt e t c => return .pt (← new e 32) t c
  | v => return v

def flat : Ty → Nat | .arr n t => n * flat t | _ => 1
def bitsOf : Ty → Nat | .int b _ => b | .ptr _ => 32 | _ => 64

def u32 (e : Exp) : V := .sc e 32 false false
def u64 (e : Exp) : V := .sc e 64 false false
def bool (e : Exp) : V := .sc e 32 true true

/-- The value of an integer in `b` bits of its own or a wider type. -/
def widen (e : Exp) (k : Nat) (signed nn : Bool) (b : Nat) : M Exp := do
  if b = k then return e else if b < k then lowE b e
  else if !signed || nn then return e
  else match e with
    | .lit n => return .lit (if n < 2 ^ (k - 1) then n else n + 2 ^ b - 2 ^ k)
    | e => lowE b (.sub (.xor e (.lit (2 ^ (k - 1)))) (.lit (2 ^ (k - 1))))

/-- A value that stays while `code` from place `p` on runs. -/
def hold (p : Nat) (v : V) : M V := do
  let later := (← get).code.toList.drop p
  if later.isEmpty then return v
  let keep (e : Exp) (b : Nat) : M Exp := do
    if later.any (touches e ·) then
      let x ← fresh b
      modify fun s => { s with code := (s.code.toList.take p ++ [Stmt.set x e] ++ s.code.toList.drop p).toArray }
      return .var x
    else return e
  let rec go : V → M V
    | .sc e b s n => return .sc (← keep e b) b s n
    | .pt e t c => return .pt (← keep e 32) t c
    | .mem s i => return .mem s (← keep i 32)
    | .obj fs => return .obj (← fs.attach.mapM fun ⟨(f, v), _⟩ => return (f, ← go v))
    | v => return v
  termination_by v => v
  decreasing_by
    rename_i h; have := List.sizeOf_lt_of_mem h; simp_all; omega
  go v

/-- The column of a scalar; `one`: a single one in a structure. -/
def colOf (t : Ty) (one : Bool) : Col :=
  match t with | .int 8 _ => if one then .z4 else .tx | .int 64 _ => .z8 | _ => .z4

def lookVar (s : String) : M (Option LV) := do
  let g ← read
  return g.vars.lookup ((← get).scope ++ "." ++ s) <|> g.vars.lookup s

def deref : V → M LV
  | .ref l => return l
  | .pt e (.obj s) _ => return .mem s e
  | .pt e (.arr n t) c => return .arr n t e c
  | .pt e t c => return .cell (c.getD (colOf t false)) e t
  | _ => oops "no pointer"

def pointer (c : Col) (i : Exp) (t : Ty) : V := .pt i t (if c = colOf t false then none else some c)

def address : LV → M V
  | .cell c i t => return pointer c i t
  | .mem s i => return .pt i (.obj s) none
  | .arr _ t i c => return .pt i t c
  | l => return .ref l

def fieldOf (l : LV) (f : String) : M LV := do
  match l with
  | .obj fs => match fs.lookup f with | some l => return l | none => oops s!"no field {f}"
  | .mem s i =>
    let some p := ((← read).recs.lookup s).bind (·.find? (·.name = f)) | oops s!"no field {f} in {s}"
    let at' := add2 (mul2 i (.lit p.step)) (.lit p.base)
    match p.ty with
    | .arr n t => return .arr n t at' (match t with | .int .. | .ptr _ => if colOf t false = p.col then none else some p.col | _ => none)
    | .obj s => return .mem s at'
    | t => return .cell p.col at' t
  | _ => oops s!"field {f} of no structure"

def fieldNames (s : String) : M (List String) := return (((← read).recs.lookup s).getD []).map (·.name)

/-- The value that stands in a place. -/
partial def fetch : LV → M V
  | .loc x (.int b s) _ => return .sc (.var x) b s false
  | .loc x (.ptr t) c => return .pt (.var x) t c
  | .cell c i (.int b s) => return .sc (.load c (strip 32 i)) b s false
  | .cell c i (.ptr t) => return .pt (.load c (strip 32 i)) t none
  | .mem s i => return .mem s i
  | .arr _ t i c => return .pt i t c
  | .obj fs => return .obj (← fs.mapM fun (f, l) => return (f, ← fetch l))
  | _ => oops "no value"

def scalar : V → M (Exp × Nat × Bool × Bool)
  | .sc e b s n => return (e, b, s, n)
  | .pt e _ _ => return (e, 32, false, false)
  | _ => oops "expected a number"

def convert (v : V) (t : Ty) : M V := do
  match t, v with
  | .void, _ => return .void
  | .int b s, v =>
    let (e, k, s', n) ← scalar v
    let e' ← widen e k s' n b
    return .sc e' b s (s && (bound (← get).wide e' < b || (n && k ≤ b)))
  | .ptr (.obj s), .sc (.lit _) .. => return .pt (.lit 0) (.obj s) none
  | .ptr t, .sc e .. => return .pt (← lowE 32 e) t none
  | .ptr t, .pt e t' c =>
    match t, t' with
    | .int b _, .int b' _ => if b ≠ b' then oops "cast to a pointer of another width" else return .pt e t c
    | .void, _ => return v
    | _, _ => return .pt e t c
  | _, v => return v

/-- The places of the scalars, in the order of the fields. -/
partial def places : LV → M (List LV)
  | .obj fs => return (← fs.mapM fun (_, l) => places l).flatten
  | .mem s i => return (← (← fieldNames s).mapM fun f => do places (← fieldOf (.mem s i) f)).flatten
  | .arr n t i c => return (← (List.range n).mapM fun k => do places (← deref (.pt (add2 i (.lit (k * flat t))) t c))).flatten
  | l => return [l]

partial def scalars : V → M (List V)
  | .obj fs => return (← fs.mapM fun (_, v) => scalars v).flatten
  | .mem s i => do (← places (.mem s i)).mapM fetch
  | v => return [v]

partial def assign (l : LV) (v : V) : M Unit := do
  match l with
  | .loc x t c =>
    let v ← convert v t
    if let .pt e' _ c' := v then if c' ≠ c && !(isZero e' && c'.isNone) then oops "a pointer into another column"
    let (e, _) ← scalar v
    emit (.set x e)
  | .cell c i t =>
    if let .pt _ _ (some _) := v then oops "a pointer into another column is kept"
    let (e, _) ← scalar (← convert v t)
    emit (.store c (strip 32 i) (if bitsOf t = c.size.log2 then strip (bitsOf t) e else e))
  | l =>
    let ls ← places l
    let vs ← scalars v
    if ls.length ≠ vs.length then oops s!"{vs.length} values for {ls.length} fields"
    let mut done : List Nat := []
    let mut todo := #[]
    for (l, v) in ls.zip vs do
      let (e, _) ← scalar v
      let v ← if done.any (uses · e) then keep v else pure v
      if let .loc x _ _ := l then done := x :: done
      todo := todo.push (l, v)
    -- a value that a later store would change was read above only if it is a local; cells are read one by one
    for (l, v) in todo do assign l v

/-- New locals for a value of type `t`. -/
partial def room (t : Ty) (c : Option Col := none) : M LV := do
  match t with
  | .obj s =>
    let some fs := (← read).prog.recs.lookup s | oops s!"no structure {s}"
    return .obj (← fs.mapM fun (f, t) => return (f, ← room t))
  | .arr n t => return .obj (← (List.range n).mapM fun i => return (toString i, ← room t))
  | t => return .loc (← fresh (bitsOf t)) t c

/-! ### Conditions as numbers -/

def cndExp (w : Array Nat) : Cnd → Option Exp
  | .lt a b => if bound w a ≤ 63 && bound w b ≤ 63 then some (.shr 63 (sub2 a b)) else none
  | .eq a (.lit 0) => if bound w a ≤ 1 then some (.xor a (.lit 1)) else if bound w a ≤ 63 then some (.shr 63 (.sub a (.lit 1))) else none
  | .eq a b => if bound w a ≤ 63 && bound w b ≤ 63 then some (.shr 63 (.sub (.xor a b) (.lit 1))) else none
  | .not (.eq a (.lit 0)) => if bound w a ≤ 1 then some a else if bound w a ≤ 63 then some (.xor (.shr 63 (.sub a (.lit 1))) (.lit 1)) else none
  | .not c => (cndExp w c).map fun e => .xor e (.lit 1)
  | .and a b => do let x ← cndExp w a; let y ← cndExp w b; if loads y then none else some (.and x y)
  | .or a b => do let x ← cndExp w a; let y ← cndExp w b; if loads y then none else some (.or x y)

def ofCnd (c : Cnd) : M V := do
  match isTrue c with
  | some b => return bool (.lit b.toNat)
  | none =>
    if let some e := cndExp (← get).wide c then return bool e
    let x ← fresh 1
    emit (.set x (.lit 0)); emit (.ite c (.set x (.lit 1)) .skip)
    return bool (.var x)

def truth (v : V) : M Cnd := do
  let (e, _) ← scalar v
  if let .lit n := e then return ofBool (n ≠ 0)
  return .not (.eq e (.lit 0))

/-- The type of an operation on numbers of `k` and `k'` bits. -/
def common (k : Nat) (s : Bool) (k' : Nat) (s' : Bool) : Nat × Bool :=
  let (k, s) := if k < 32 then (32, true) else (k, s)
  let (k', s') := if k' < 32 then (32, true) else (k', s')
  if k = k' then (k, s && s') else if k > k' then (k, s) else (k', s')

def compare (o : String) (a b : V) : M Cnd := do
  let (x, k, s, n) ← scalar a
  let (y, k', s', n') ← scalar b
  let (bits, signed) := common k s k' s'
  let nn (s n : Bool) (e : Exp) : Bool := !s || n || match e with | .lit m => m < 2 ^ (bits - 1) | _ => false
  let plain := ["==", "!="].contains o || !signed || (nn s n x && nn s' n' y)
  let x ← widen x k s n bits
  let y ← widen y k' s' n' bits
  let (x, y) := if plain then (x, y) else let m := Exp.lit (2 ^ (bits - 1)); (xor2 x m, xor2 y m)
  let eq : Cnd := match x with | .lit _ => .eq y x | _ => .eq x y
  let c : Cnd ← match o with
    | "==" => pure eq
    | "!=" => pure (cNot eq)
    | "<" => pure (.lt x y)
    | ">" => pure (.lt y x)
    | "<=" => pure (cNot (.lt y x))
    | ">=" => pure (cNot (.lt x y))
    | _ => oops s!"comparison {o}"
  return match isTrue c with | some b => ofBool b | none => c

def arith (o : String) (a b : V) : M V := do
  match o, a, b with
  | "+", .pt e t c, i | "+", i, .pt e t c =>
    let (i, k, s, n) ← scalar i
    let i ← widen i k s n 32
    return .pt (← lowE 32 (add2 e (mul2 i (.lit (flat t))))) t c
  | "-", .pt e t _, .pt e' _ _ => return .sc (if flat t = 1 then sub2 e e' else .lit 0) 64 true true
  | "-", .pt e t c, i =>
    let (i, k, s, n) ← scalar i
    let i ← widen i k s n 32
    return .pt (← lowE 32 (sub2 e (mul2 i (.lit (flat t))))) t c
  | _, _, _ =>
  let (x, k, s, n) ← scalar a
  let (y, k', s', n') ← scalar b
  let x ← if k < 32 then widen x k s n 32 else pure x
  let y ← if k' < 32 then widen y k' s' n' 32 else pure y
  let (k, s, n) := if k < 32 then (32, true, !s || n) else (k, s, n)
  let (k', s', n') := if k' < 32 then (32, true, !s' || n') else (k', s', n')
  if o = "<<" || o = ">>" then
    if o = ">>" && s && !n then oops "right shift of a number that may be negative"
    let e := match o, y with
      | "<<", .lit j => shl2 j x
      | "<<", _ => .shlv x (strip 6 y)
      | _, .lit j => shr2 j x
      | _, _ => .shrv x (strip 6 y)
    return .sc (← lowE k e) k s n
  let (bits, signed) := common k s k' s'
  let x ← widen x k s n bits
  let y ← widen y k' s' n' bits
  let nn := signed && n && n'
  let w := (← get).wide
  match o with
  | "+" => return .sc (← lowE bits (add2 x y)) bits signed nn
  | "-" => return .sc (← lowE bits (sub2 x y)) bits signed false
  | "*" => return .sc (← lowE bits (mul2 x y)) bits signed nn
  | "&" => return .sc (and2 w x y) bits signed (signed && (n || n'))
  | "|" => return .sc (or2 x y) bits signed nn
  | "^" => return .sc (xor2 x y) bits signed nn
  | "/" => match y with
    | .lit m => match x, pow2 m with
      | .lit l, _ => return .sc (.lit (l / m)) bits signed nn
      | _, some j => if signed && !nn then oops "division of a number that may be negative" else return .sc (shr2 j x) bits signed nn
      | _, _ => oops "division"
    | _ => oops "division"
  | "%" => match y with
    | .lit m => match pow2 m with
      | some j => if signed && !nn then oops "remainder of a number that may be negative" else return .sc (← lowE j x) bits signed nn
      | none => oops "remainder"
    | _ => oops "remainder"
  | _ => oops s!"operator {o}"

/-! ### Expressions of C -/

partial def _root_.Soulgem.Front.E.any (p : E → Bool) (e : E) : Bool := p e || match e with
  | .un _ a | .inc _ _ a | .field a _ | .cast _ a | .sizeE a => a.any p
  | .bin _ a b | .asg _ a b => a.any p || b.any p
  | .cond a b c => a.any p || b.any p || c.any p
  | .call f as => f.any p || as.any (·.any p)
  | .lit _ i => inits i
  | _ => false
where
  inits : Init → Bool
    | .e a => a.any p
    | .l as => as.any fun (_, i) => inits i

partial def _root_.Soulgem.Front.S.any (p : E → Bool) : S → Bool
  | .expr a => a.any p
  | .decl vs => vs.any fun v => v.init.any (E.any.inits p)
  | .ite c a b => c.any p || a.any p || b.any (·.any p)
  | .loop i c q b => i.any (·.any p) || c.any (·.any p) || q.any (·.any p) || b.any p
  | .until b c => b.any p || c.any p
  | .switch a l => a.any p || l.any (·.any p)
  | .case a | .ret a => a.any (·.any p)
  | .block l => l.any (·.any p)
  | .at _ s => s.any p
  | .brk | .cont => false

def root : E → Option String
  | .id s => some s
  | .field a _ => root a
  | _ => none

/-- Whether the statements may change the local `x`. -/
def changes (x : String) (l : List S) : Bool := l.any (·.any fun
  | .asg _ a _ | .inc _ _ a | .un "&" a => root a = some x
  | _ => false)

partial def _root_.Soulgem.Front.S.bare : S → S | .at _ s => s.bare | .block [s] => s.bare | s => s

def single (f : Fun) : Option E := match f.body with
  | [s] => match s.bare with | .ret (some e) => some e | _ => none
  | _ => none

def plainCalls : List String := ["__builtin_expect", "__builtin_ctzll", "__builtin_popcountll", "__builtin_popcount"]

partial def acts (g : G) (e : E) : Bool := e.any fun
  | .asg .. | .inc .. | .cond .. => true
  | .call (.id f) _ => !plainCalls.contains f && !f.startsWith "RD_" && match g.funs.lookup f with
    | some f => !f.inl || match single f with | some e => acts g e | none => true
    | none => true
  | _ => false

def isStop : E → Bool | .call (.id "stop") _ => true | _ => false

partial def falls : S → Bool
  | .ret _ | .brk | .cont => false
  | .block l => l.all falls
  | .ite _ a (some b) => falls a || falls b
  | .at _ s => falls s
  | .expr e => !isStop e
  | .until b (.num 0 _) => falls b
  | _ => true

def isCase (s : S) : Bool := match s.bare with | .case _ => true | _ => false

partial def label : S → Option (Option E) | .at _ s => label s | .case a => some a | _ => none

/-- The labels of a `switch`, each group with what runs from there on. -/
partial def segments : List S → List (List (Option E) × List S)
  | [] => []
  | s :: r => match label s with
    | none => segments r
    | some a =>
      let more := r.takeWhile isCase
      ((a :: more.filterMap label), r.filter (!isCase ·)) :: segments (r.drop more.length)

partial def cut : List S → List S
  | [] => []
  | s :: r => match s.bare with | .brk => [] | _ => if falls s then s :: cut r else [s]

partial def small : S → Bool
  | .ret none | .brk | .cont | .block [] => true
  | .ret (some e) => match e with | .num .. | .id _ => true | _ => false
  | .block [s] | .at _ s => small s
  | .expr e => isStop e
  | .until b (.num 0 _) => small b
  | _ => false

structure Exits where
  fall : Bool := true
  to : List Nat := []

def Exits.join (a b : Exits) : Exits := ⟨a.fall || b.fall, a.to ++ b.to.filter (!a.to.contains ·)⟩

def within {α : Type} (x : M α) : M α := do
  let env := (← get).env
  let a ← x
  modify ({ · with env }); return a

def bind (x : String) (b : Bind) : M Unit := modify fun s => { s with env := (x, b) :: s.env }

def ifStmt (c : Cnd) (a b : Array Stmt) : M Unit := do
  match ite2 c (seqs a) (seqs b) with
  | .skip => pure ()
  | s => emit s

/-- New locals that can take either of two values. -/
partial def roomFor (a b : V) : M LV := do
  match a, b with
  | .sc _ k s _, .sc _ k' s' _ => let (k, s) := common k s k' s'; room (.int k s)
  | .pt _ t c, .pt (.lit 0) _ _ | .pt (.lit 0) _ _, .pt _ t c | .pt _ t c, _ | _, .pt _ t c => room (.ptr t) c
  | .mem s _, _ | _, .mem s _ => room (.obj s)
  | .obj fs, .obj gs => return .obj (← (fs.zip gs).mapM fun ((f, v), _, w) => return (f, ← roomFor v w))
  | _, _ => oops "choice between different values"

/-- Joins two values, each behind its own code. -/
def choose (c : Cnd) (sa : Array Stmt) (a : V) (sb : Array Stmt) (b : V) : M V := do
  match a, b with
  | .void, _ | _, .void => ifStmt c sa sb; return .void
  | _, _ =>
    let l ← roomFor a b
    let (ca, _) ← capture (assign l a)
    let (cb, _) ← capture (assign l b)
    ifStmt c (sa ++ ca) (sb ++ cb)
    match l, a, b with
    | .loc x (.int k s) _, .sc _ j t n, .sc _ j' t' n' => return .sc (.var x) k s ((!t || n) && (!t' || n') && j ≤ k && j' ≤ k)
    | l, _, _ => fetch l

partial def isPlace : E → Bool
  | .id _ | .un "*" _ => true
  | .field a _ => isPlace a
  | _ => false


instance : Inhabited Cnd := ⟨cTrue⟩
/-- Whether the text at `i` starts with `s`. -/
partial def textIs (i : Exp) (s : List Char) (k : Nat) : Cnd :=
  let n := if s.length ≥ 8 then 8 else if s.length ≥ 4 then 4 else if s.length ≥ 2 then 2 else s.length
  if n = 0 then cTrue
  else cAnd (.eq (if n = 1 then .load .tx (strip 32 (add2 i (.lit k))) else .text n (add2 i (.lit k)))
    (.lit ((s.take n).foldr (fun c a => a * 256 + c.toNat) 0))) (textIs i (s.drop n) (k + n))

/-- Whether a local has cells. -/
def _root_.Soulgem.Front.Var.placed (v : Var) : Bool := v.still || match v.ty with | .arr .. => true | _ => false

mutual
partial def ev (e : E) : M V := do
  match e with
  | .num n (.int b s) => return .sc (.lit n) b s s
  | .str s => match (← read).strs.lookup s with | some i => return .pt (.lit i) (.int 8 false) none | none => oops "string"
  | .id s =>
    if let some b := (← get).env.lookup s then return ← match b with | .var l => fetch l | .val v => pure v
    if let some l ← lookVar s then return ← fetch l
    if let some e := (← read).prog.enums.lookup s then return ← ev e
    if let some c := (← read).cols.lookup s then return .pt (.lit 0) (.int c.size.log2 false) (if c = .tx then none else some c)
    oops s!"unknown name {s}"
  | .un "*" _ => fetch (← place e)
  | .field a f =>
    if isPlace a then return ← fetch (← place e)
    match ← ev a with
    | .obj fs => match fs.lookup f with | some v => return v | none => oops s!"no field {f}"
    | .mem s i => fetch (← fieldOf (.mem s i) f)
    | _ => oops "field"
  | .un "&" a => address (← place a)
  | .un "-" a => arith "-" (.sc (.lit 0) 32 true true) (← ev a)
  | .un "+" a => ev a
  | .un "~" a =>
    match ← arith "+" (← ev a) (.sc (.lit 0) 32 true true) with
    | .sc e b s _ => return .sc (xor2 e (.lit (2 ^ b - 1))) b s false
    | _ => oops "~"
  | .un "!" _ | .bin "&&" _ _ | .bin "||" _ _ => ofCnd (← cnd e)
  | .bin "," a b => effect a; ev b
  | .bin o a b => if ["==", "!=", "<", ">", "<=", ">="].contains o then ofCnd (← cnd e) else let (a, b) ← both a b; arith o a b
  | .asg .. | .inc .. => write true e
  | .cond c a b =>
    let c ← cnd c
    match isTrue c with
    | some true => ev a
    | some false => ev b
    | none =>
      let (sa, a) ← capture (ev a)
      let (sb, b) ← capture (ev b)
      choose c sa a sb b
  | .cast t a => convert (← ev a) t
  | .size _ => oops "size of a type"
  | .sizeE a =>
    match a with
    | .str s => return u64 (.lit (s.length + 1))
    | _ => match constant (← read).prog e with | .ok n => return u64 (.lit n) | .error m => oops m
  | .lit t i => literal t i
  | .call (.id f) as => call f as
  | _ => oops "expression"

partial def place (e : E) : M LV := do
  match e with
  | .id s =>
    match (← get).env.lookup s with
    | some (.var l) => return l
    | some _ => oops s!"{s} is no place"
    | none => match ← lookVar s with | some l => return l | none => oops s!"no variable {s}"
  | .un "*" (.bin "+" (.field a f) i) => element (.field a f) i
  | .un "*" (.bin "+" (.id s) i) => if let some (.var _) := (← get).env.lookup s then element (.id s) i else deref (← ev (.bin "+" (.id s) i))
  | .un "*" a => deref (← ev a)
  | .field a f => fieldOf (← place a) f
  | _ => oops "no place"
where
  /-- An array in locals has its elements as fields. -/
  element (a i : E) : M LV := do
    match ← place a with
    | .obj fs =>
      let (.lit n, _) ← scalar (← ev i) | oops "index into a local"
      match fs.lookup (toString n) with | some l => return l | none => oops "index"
    | l =>
      let b ← fetch l
      let p := (← get).code.size
      let i ← ev i
      deref (← arith "+" (← hold p b) i)

partial def both (a b : E) : M (V × V) := do
  let a ← ev a
  let p := (← get).code.size
  let b ← ev b
  return (← hold p a, b)

partial def evs (as : List E) : M (List V) := do
  let mut out := #[]
  for a in as do
    let v ← ev a
    out := out.push (v, (← get).code.size)
  -- from the last one back, since a held value moves the code behind it
  let mut l := []
  for (v, p) in out.toList.reverse do l := (← hold p v) :: l
  return l

partial def cnd (e : E) : M Cnd := do
  match e with
  | .un "!" a => return cNot (← cnd a)
  | .bin "&&" a b =>
    let c ← cnd a
    if isTrue c = some false then return c
    let (sb, d) ← capture (cnd b)
    if sb.isEmpty then return cAnd c d
    let x ← fresh 1
    emit (.set x (.lit 0)); ifStmt c (sb.push (ite2 d (.set x (.lit 1)) .skip)) #[]
    return .not (.eq (.var x) (.lit 0))
  | .bin "||" a b =>
    let c ← cnd a
    if isTrue c = some true then return c
    let (sb, d) ← capture (cnd b)
    if sb.isEmpty then return cOr c d
    let x ← fresh 1
    emit (.set x (.lit 1)); ifStmt c #[] (sb.push (ite2 d .skip (.set x (.lit 0))))
    return .not (.eq (.var x) (.lit 0))
  | .bin o a b =>
    if ["==", "!=", "<", ">", "<=", ">="].contains o then let (a, b) ← both a b; compare o a b else truth (← ev e)
  | .call (.id "__builtin_expect") (a :: _) => cnd a
  | .call (.id f) as =>
    match (← read).funs.lookup f with
    | some fn => match if fn.inl then single fn else none with
      | some e => enter fn as (cnd e)
      | none => truth (← ev e)
    | none => truth (← ev e)
  | _ => truth (← ev e)

partial def effect (e : E) : M Unit := do
  match e with
  | .asg .. | .inc .. => discard (write false e)
  | .bin "," a b => effect a; effect b
  | .cast .void a => effect a
  | .cond c a b =>
    let c ← cnd c
    let (sa, _) ← capture (effect a)
    let (sb, _) ← capture (effect b)
    ifStmt c sa sb
  | .bin "&&" a b => let c ← cnd a; let (sb, _) ← capture (effect b); ifStmt c sb #[]
  | e => discard (ev e)

/-- Assignments; the value counts only if `used`. -/
partial def write (used : Bool) (e : E) : M V := do
  let put (l : LV) (v : V) : M V := do
    match used, l with
    | false, l => assign l v; return .void
    | true, .cell _ _ t =>
      let v ← keep (← convert v t)
      assign l v; return v
    | true, l => assign l v; fetch l
  match e with
  | .asg "" a b =>
    let v ← ev b
    let p := (← get).code.size
    let l ← place a
    put l (← hold p v)
  | .asg o a b =>
    let v ← ev b
    let p := (← get).code.size
    let l ← stable (← place a)
    let v ← hold p v
    put l (← arith o (← fetch l) v)
  | .inc before up a =>
    let l ← stable (← place a)
    let old ← fetch l
    let one := V.sc (.lit 1) 32 true true
    let o := if up then "+" else "-"
    if before || !used then return ← put l (← arith o old one)
    let old ← keep old
    assign l (← arith o old one)
    return old
  | _ => oops "assignment"
where
  /-- A place that is read and written has its index in a local if it is not simple. -/
  stable : LV → M LV
    | .cell c i t => do
      if !loads i then return .cell c i t
      let x ← fresh 32
      emit (.set x (← lowE 32 i)); return .cell c (.var x) t
    | l => return l

partial def literal (t : Ty) (i : Init) : M V := do
  match t, i with
  | .obj s, .l is =>
    let some fs := (← read).prog.recs.lookup s | oops s!"no structure {s}"
    let named := is.any (·.1.isSome)
    let mut out := #[]
    for (f, t) in fs, k in List.range fs.length do
      let i := if named then is.lookup (some f) else (is[k]?).map (·.2)
      let v ← match i with | some i => literal t i | none => literal t (.l [])
      out := out.push (f, v, (← get).code.size)
    let mut l := []
    for (f, v, p) in out.toList.reverse do l := (f, ← hold p v) :: l
    return .obj l
  | .arr n t, .l is => return .obj (← (List.range n).mapM fun k => return (toString k, ← literal t (((is[k]?).map (·.2)).getD (.l []))))
  | t, .l [] => convert (.sc (.lit 0) 32 true true) t
  | t, .l [(_, i)] => literal t i
  | t, .e a => convert (← ev a) t
  | _, _ => oops "initial value"

/-- Runs `x` with the arrays of a call of `f` above those of the calls that run. -/
partial def framed {α : Type} (f : Fun) (x : M α) : M α := do
  let F := (← read).frames
  let some n := F.size.lookup f.name | x
  let was := (← get).frame
  let b ← fresh 32
  emit (.set b (.load .z4 (.lit F.top)))
  emit (.store .z4 (.lit F.top) (.add (.var b) (.lit n)))
  modify ({ · with frame := b })
  let a ← x
  emit (.store .z4 (.lit F.top) (.var b))
  modify ({ · with frame := was }); return a

/-- Runs `x` with the parameters of an inline function bound to the arguments. -/
partial def enter {α : Type} (f : Fun) (as : List E) (x : M α) : M α := do
  let vs ← evs as
  if vs.length ≠ f.params.length then oops s!"{f.name}: {vs.length} arguments"
  let refs := vs.any fun | .ref _ => true | _ => false
  let was ← get
  let mut env := []
  for ((p, t), v) in f.params.zip vs do
    let v ← match v with | .ref _ => pure v | v => convert v t
    let simple := match v with
      | .ref _ => true
      | .sc (.lit _) .. | .pt (.lit _) .. => !changes p f.body
      | .sc (.var _) .. | .pt (.var _) .. => !changes p f.body && !refs
      | _ => false
    if simple then env := (p, .val v) :: env
    else
      let l ← room t (match v with | .pt _ _ c => c | _ => none)
      assign l v
      env := (p, match v, l with
        | .sc _ b s true, .loc x _ _ => if changes p f.body then .var l else .val (.sc (.var x) b s true)
        | _, l => .var l) :: env
  modify ({ · with env, scope := f.name })
  let a ← framed f x
  modify ({ · with env := was.env, scope := was.scope, line := was.line })
  return a

partial def call (f : String) (as : List E) : M V := do
  if f.startsWith "put_" then
    let some c := (← read).cols.lookup (f.drop 4).toString | oops s!"no column {f}"
    let [i, v] ← evs as | oops f
    let (i, _) ← scalar i
    assign (.cell c i (.int c.size.log2 false)) v
    return .void
  if f.startsWith "RD_" then
    let some c := (← read).cols.lookup (f.drop 3).toString | oops s!"no column {f}"
    let [i] ← evs as | oops f
    let (i, _) ← scalar i
    return u64 (.load c (strip 32 i))
  match f, as with
  | "__builtin_expect", a :: _ => ev a
  | "__builtin_ctzll", [a] => let (e, _) ← scalar (← ev a); return .sc (.ctz e) 32 true true
  | "__builtin_popcountll", [a] | "__builtin_popcount", [a] => let (e, _) ← scalar (← ev a); return .sc (.pop e) 32 true true
  | "__builtin_memcpy", [a, b, .num 8 _] =>
    let .pt i _ c ← ev b | oops "copy"
    if c.isSome then oops "copy from another column"
    let word := Exp.text 8 i
    match ← ev a with
    | .ref l => assign l (u64 word)
    | .pt j _ none =>
      let x ← fresh 64
      emit (.set x word)
      for k in List.range 8 do
        if k ≠ 0 then emit (.set x (shr2 8 (.var x)))
        emit (.store .tx (strip 32 (add2 j (.lit k))) (.var x))
    | _ => oops "copy"
    return .void
  | "stop", _ => emit .refuse; modify ({ · with dead := true }); return .void
  | "same", [a, .str s, n] =>
    let .pt i _ none ← ev a | known f as
    let .sc (.lit k) .. ← ev n | known f as
    ofCnd (textIs i (s.toList.take k) 0)
  | _, _ => known f as
where
  known (f : String) (as : List E) : M V := do
    if let some g := (← read).proved f then
      let vs ← evs as
      let es ← vs.mapM fun v => return (← scalar (← convert v (.int 64 false))).1
      let x ← fresh 64
      emit (.call x g es); return u64 (.var x)
    let some fn := (← read).funs.lookup f | oops s!"no function {f}"
    if fn.inl then
      if let some e := single fn then return ← enter fn as (do convert (← ev e) fn.ret)
      let was ← get
      let r ← enter fn as do
        let l ← newLevel
        modify ({ · with back := l, result := none })
        let x ← body fn
        if x.to.contains l then emit (.set (← get).flag (.lit 0))
        else if !x.fall then modify ({ · with dead := true })
        match (← get).result with
        | some l => fetch l
        | none => return .void
      modify ({ · with back := was.back, result := was.result, brk := was.brk, cont := was.cont })
      return r
    let vs ← evs as
    if vs.length ≠ fn.params.length then oops s!"{f}: {vs.length} arguments"
    let mut es := #[]
    for ((_, t), v) in fn.params.zip vs do
      if let .ref _ := v then oops s!"{f} gets the address of a local"
      let v ← convert v t
      for v in ← scalars v do
        if let .pt _ _ (some _) := v then oops s!"{f} gets a pointer into another column"
        es := es.push (← scalar v).1
    if es.size > 8 then oops s!"{f}: {es.size} arguments"
    let some k := (← read).own.lookup f | oops s!"no number for {f}"
    match fn.ret with
    | .obj s =>
      emit (.call (← fresh 64) (.own k) es.toList)
      let l ← room (.obj s)
      assign l (← fetch (← answer s)); fetch l
    | .void => emit (.call (← fresh 64) (.own k) es.toList); return .void
    | t => let x ← fresh (bitsOf t); emit (.call x (.own k) es.toList); fetch (.loc x t none)

/-- The cells in which a function hands back a structure. -/
partial def answer (s : String) : M LV := do
  match (← read).vars.lookup s!"answer {s}" with | some l => return l | none => oops "answer"


partial def body (f : Fun) : M Exits := block f.body

partial def exitTo (l : Nat) : M Exits := do
  emit (.set (← get).flag (.lit l)); return ⟨false, [l]⟩

/-- `rest` behind something that left by `x`. -/
partial def after (x : Exits) (rest : List S) : M Exits := do
  if rest.isEmpty || !x.fall then return x
  if x.to.isEmpty then return ← block rest
  let (s, y) ← capture (block rest)
  ifStmt (.eq (.var (← get).flag) (.lit 0)) s #[]
  return ⟨y.fall, (x.join y).to⟩

partial def block (l : List S) : M Exits := do
  match l with
  | [] => return {}
  | s :: rest =>
    match s with
    | .at n s => modify ({ · with line := n }); block (s :: rest)
    | .block l => after (← within (block l)) rest
    | .decl vs =>
      for v in vs do declare v
      block rest
    | .expr e =>
      effect e
      if (← get).dead then modify ({ · with dead := false }); return ⟨false, []⟩
      block rest
    | .brk => exitTo (← get).brk
    | .cont => exitTo (← get).cont
    | .ret e => back e
    | .until b (.num 0 _) => block (b :: rest)
    | .ite c a b =>
      let one (s : S) : M Exits := within (block [s])
      if rest.isEmpty then branch c (one a) (small a) (within (block b.toList)) (b.all small)
      else if !falls a then branch c (one a) (small a) (within (block (b.toList ++ rest))) false
      else if b.any (!falls ·) then branch c (within (block (a :: rest))) false (within (block b.toList)) (b.all small)
      else after (← branch c (one a) (small a) (within (block b.toList)) (b.all small)) rest
    | .loop i c p b =>
      let x ← within do
        discard (block i)
        loop c p b
      after x rest
    | .until b c =>
      let go ← fresh 1
      emit (.set go (.lit 1))
      let x ← around b do
        let (s, d) ← capture (cnd c)
        return (.eq (.var go) (.lit 1), #[], s.push (ite2 d .skip (.set go (.lit 0))))
      after x rest
    | .switch a l => after (← cases a l) rest
    | .case _ => block rest

partial def loop (c : Option E) (p : Option E) (b : S) : M Exits := do
  let (pre, d) ← capture (match c with | some c => cnd c | none => pure cTrue)
  if isTrue d = some false then return {}
  around b do
    let (s, _) ← capture (match p with | some p => effect p | none => pure ())
    return (d, pre, s ++ pre)

/-- A loop around `b`; `x` gives its condition, the code before it and the code behind each round. -/
partial def around (b : S) (x : M (Cnd × Array Stmt × Array Stmt)) : M Exits := do
  let out ← newLevel
  let again ← newLevel
  let was ← get
  modify ({ · with brk := out, cont := again })
  let (s, e) ← capture (within (block [b]))
  modify ({ · with brk := was.brk, cont := was.cont })
  let (d, pre, tail) ← x
  for t in pre do emit t
  let flag := Exp.var (← get).flag
  let clear := Stmt.set (← get).flag (.lit 0)
  let others := e.to.filter (· ≠ again)
  let mut s := s
  if e.to.contains again then s := s.push (if others.isEmpty then clear else .ite (.eq flag (.lit again)) clear .skip)
  if e.fall || e.to.contains again then
    s := if others.isEmpty then s ++ tail else s.push (ite2 (.eq flag (.lit 0)) (seqs tail) .skip)
  emit (.loop (if others.isEmpty then d else cAnd (.eq flag (.lit 0)) d) (seqs s))
  let rest := others.filter (· ≠ out)
  if others.contains out then emit (if rest.isEmpty then clear else .ite (.eq flag (.lit out)) clear .skip)
  return ⟨others.contains out || isTrue d ≠ some true, rest⟩

partial def cases (a : E) (l : List S) : M Exits := do
  let v ← ev a
  let (e, b, s, n) ← scalar v
  let v ← match e with
    | .var _ | .lit _ => pure v
    | e => do let x ← fresh b; emit (.set x e); pure (.sc (.var x) b s n)
  let out ← newLevel
  let was := (← get).brk
  modify ({ · with brk := out })
  let segs := segments l
  let rec chain : List (List (Option E) × List S) → M Exits
    | [] => match segs.find? (·.1.any (·.isNone)) with
      | some (_, s) => within (block (cut s))
      | none => return {}
    | (ls, s) :: r => do
      if ls.any (·.isNone) then return ← chain r
      let mut c := cFalse
      for a in ls do if let some a := a then c := cOr c (← compare "==" v (← ev a))
      match isTrue c with
      | some true => within (block (cut s))
      | some false => chain r
      | none =>
        let (sa, x) ← capture (within (block (cut s)))
        let (sb, y) ← capture (chain r)
        ifStmt c sa sb
        return x.join y
  let x ← chain segs
  modify ({ · with brk := was })
  let rest := x.to.filter (· ≠ out)
  if x.to.contains out then
    let flag := (← get).flag
    let clear := Stmt.set flag (.lit 0)
    emit (if rest.isEmpty then clear else .ite (.eq (.var flag) (.lit out)) clear .skip)
  return ⟨x.fall || x.to.contains out, rest⟩

/-- `t` and `e` are the two ways on; a small one may be written twice. -/
partial def branch (c : E) (t : M Exits) (ts : Bool) (e : M Exits) (es : Bool) : M Exits := do
  let h := (← get).hint
  match c with
  | .un "!" c => modify ({ · with hint := h.map (!·) }); branch c e es t ts
  | .call (.id "__builtin_expect") (c :: v :: _) =>
    modify ({ · with hint := match v with | .num n _ => some (n ≠ 0) | _ => none }); branch c t ts e es
  | .bin "||" a b =>
    let h := if h = some false then h else none
    if ts && acts (← read) c then modify ({ · with hint := h }); branch a t ts (do modify ({ · with hint := h }); branch b t ts e es) false else plain
  | .bin "&&" a b =>
    let h := if h = some true then h else none
    if es && acts (← read) c then modify ({ · with hint := h }); branch a (do modify ({ · with hint := h }); branch b t ts e es) false e es else plain
  | _ => plain
where
  plain : M Exits := do
    let h := (← get).hint
    modify ({ · with hint := none })
    let c ← cnd c
    match isTrue c with
    | some true => t
    | some false => e
    | none =>
      let (st, x) ← capture t
      let (se, y) ← capture e
      match h with
      | some true => if se.isEmpty then ifStmt c st se else emit (.ite (seldom (cNot c)) (seqs se) (seqs st))
      | some false => if st.isEmpty then ifStmt c st se else emit (.ite (seldom c) (seqs st) (seqs se))
      | none => ifStmt c st se
      return x.join y

partial def back (e : Option E) : M Exits := do
  let f ← get
  let some fn := (← read).funs.lookup f.scope | oops "return"
  match e with
  | none => exitTo f.back
  | some (.cond c a b) =>
    if let .obj _ := fn.ret then value (.cond c a b) fn else branch c (back (some a)) false (back (some b)) false
  | some e => if fn.ret == .void then effect e; exitTo f.back else value e fn
where
  value (e : E) (fn : Fun) : M Exits := do
    let v ← ev e
    let v ← convert v fn.ret
    let l ← match (← get).result with
      | some l => pure l
      | none => do
        let l ← room fn.ret (match v with | .pt _ _ c => c | _ => none)
        modify ({ · with result := some l }); pure l
    -- the result of a call that is handed on is the result of a last call
    match l, v, (← get).code.back? with
    | .loc 0 _ _, .sc (.var x) .., some (.call y f as) | .loc 0 _ _, .pt (.var x) .., some (.call y f as) =>
      if x = y then modify fun s => { s with code := s.code.pop.push (.call 0 f as) } else assign l v
    | _, _, _ => assign l v
    exitTo (← get).back

partial def declare (v : Var) : M Unit := do
  let full := (← get).scope ++ "." ++ v.name
  if let some k := (← read).frames.at'.lookup full then if let .arr n t := v.ty then
    let l := LV.arr n t (← lowE 32 (add2 (.var (← get).frame) (.lit k))) none
    bind v.name (.var l)
    fill l n t; return
  if v.placed && !(← read).frames.split.contains full then
    let some l := (← read).vars.lookup ((← get).scope ++ "." ++ v.name) | oops s!"no cells for {v.name}"
    if let .arr n .. := l then if let .arr n' _ := v.ty then if n < n' then oops s!"two arrays {v.name} of different length"
    bind v.name (.var l)
    if v.still then return
    if let .arr n t := v.ty then fill l n t
    return
  match v.init with
  | none => bind v.name (.var (← room v.ty))
  | some i =>
    let x ← literal v.ty i
    if let .ref _ := x then bind v.name (.val x)
    else
      let l ← room v.ty (match x with | .pt _ _ c => c | _ => none)
      assign l x; bind v.name (.var l)
where
  fill (l : LV) (n : Nat) (t : Ty) : M Unit := do
    let some (.l is) := v.init | return
    for k in List.range n do
      let x ← match is[k]? with | some (_, i) => literal t i | none => literal t (.l [])
      assign (← deref (← arith "+" (← fetch l) (u32 (.lit k)))) x
end

/-! ### The whole program -/

partial def _root_.Soulgem.Front.S.locals : S → List Var
  | .decl vs => vs.filter (·.placed)
  | .ite _ a b => a.locals ++ (b.map (·.locals)).getD []
  | .loop i _ _ b => i.flatMap (·.locals) ++ b.locals
  | .until b _ | .at _ b => b.locals
  | .switch _ l | .block l => l.flatMap (·.locals)
  | _ => []

/-- All parts of an expression, or of the expressions of a statement, that `p` takes. -/
partial def parts {α : Type} (p : E → Option α) (s : S) : List α :=
  match s with
  | .expr a => go a
  | .decl vs => vs.flatMap fun v => (v.init.map ini).getD []
  | .ite c a b => go c ++ parts p a ++ (b.map (parts p)).getD []
  | .loop i c q b => i.flatMap (parts p) ++ (c.map go).getD [] ++ (q.map go).getD [] ++ parts p b
  | .until b c => parts p b ++ go c
  | .switch a l => go a ++ l.flatMap (parts p)
  | .case a | .ret a => (a.map go).getD []
  | .block l => l.flatMap (parts p)
  | .at _ s => parts p s
  | .brk | .cont => []
where
  go (e : E) : List α := (p e).toList ++ match e with
    | .un _ a | .inc _ _ a | .field a _ | .cast _ a | .sizeE a => go a
    | .bin _ a b | .asg _ a b => go a ++ go b
    | .cond a b c => go a ++ go b ++ go c
    | .call _ as => as.flatMap go
    | .lit _ i => ini i
    | _ => []
  ini : Init → List α
    | .e a => go a
    | .l as => as.flatMap fun (_, i) => ini i

/-- The next free cell of each column. -/
structure Room where
  tx : Nat
  z4 : Nat
  z8 : Nat

def Room.take (r : Room) (c : Col) (n : Nat) : Nat × Room :=
  let up (k : Nat) := (k + 15) / 16 * 16
  match c with
  | .tx => (r.tx, { r with tx := up (r.tx + n) })
  | .z8 => (r.z8, { r with z8 := up (r.z8 + n) })
  | _ => (r.z4, { r with z4 := up (r.z4 + n) })

partial def core : Ty → Ty | .arr _ t => core t | t => t

structure Layout where
  recs : List (String × List Place)
  vars : List (String × LV)
  strs : List (String × Nat)
  free : Room
  /-- Below stand the variables that are neither an array nor part of one. -/
  edge : Room

def GAP : Nat := 64
/-- The first cell of the frames, behind all arrays. -/
def FRAMES : Nat := 2 ^ 31

def called (f : Fun) : List String := (f.body.flatMap (parts fun | .call (.id g) _ => some g | _ => none)).eraseDups

/-- The procedures that can call themselves. -/
partial def deep (p : Prog) : List String :=
  let next := p.funs.map fun f => (f.name, called f)
  let rec go (seen : List String) : List String → List String
    | [] => seen
    | x :: r => if seen.contains x then go seen r else go (x :: seen) ((next.lookup x).getD [] ++ r)
  (next.filter fun (x, l) => (go [] l).contains x).map (·.1)

/-- Whether each use of the array is an element whose number is a constant. -/
def constOnly (p : Prog) (f : Fun) (x : String) : Bool :=
  let count (q : E → Bool) : Nat := (f.body.flatMap (parts fun e => if q e then some () else none)).length
  count (fun | .id y => x = y | _ => false) =
    count fun | .un "*" (.bin "+" (.id y) i) => x = y && (match constant p i with | .ok _ => true | _ => false) | _ => false

def frames (p : Prog) (top : Nat) : Frames := Id.run do
  let ds := deep p
  let mut F : Frames := { top }
  for f in p.funs do
    let mut size := 0
    for v in f.body.flatMap S.locals do if let .arr n t := v.ty then if !v.still then
      let full := f.name ++ "." ++ v.name
      if n ≤ 8 && constOnly p f v.name then F := { F with split := full :: F.split }
      else if ds.contains f.name && (F.at'.lookup full).isNone then
        F := { F with at' := (full, size) :: F.at' }; size := size + flat (.arr n t)
    if size ≠ 0 then F := { F with size := (f.name, size) :: F.size }
  return { F with top := if F.size.isEmpty then 0 else top }

def PIECE : Nat := 2 ^ 12

def layout (p : Prog) (r : Room) : Layout := Id.run do
  let vars := p.vars.map (fun v => (v.name, v.ty)) ++
    p.funs.flatMap (fun f => (f.body.flatMap S.locals).map fun v => (f.name ++ "." ++ v.name, v.ty)) ++
    (p.funs.filterMap fun f => match f.ret with | .obj s => some s | _ => none).eraseDups.map fun s => (s!"answer {s}", .obj s)
  let fixed := (p.funs.flatMap fun f => f.body.flatMap (parts fun | .cast (.ptr (.obj s)) _ => some s | _ => none)).eraseDups
  let place (t : Ty) (i : Nat) : LV := match t with
    | .arr n t => .arr n t (.lit i) none
    | .obj s => .mem s (.lit i)
    | t => .cell (colOf t false) (.lit i) t
  -- element 0 is the null pointer, or the one at a fixed address; a structure with arrays has no null pointer
  let mut count : List (String × Nat) := p.recs.map fun (s, fs) =>
    (s, if fixed.contains s || !fs.any (fun f => match f.2 with | .arr .. => true | _ => false) then 1 else 0)
  let mut out := []
  for (x, t) in vars do
    if let .obj s := core t then
      let k := (count.lookup s).getD 0
      out := (x, place t k) :: out
      count := (s, k + flat t) :: count
  -- the newest one is first: a structure stands behind those that contain it
  let mut inner : List (String × String × Nat) := []
  for (s, fs) in p.recs do
    for (f, t) in fs do
      if let .obj u := core t then
        let k := (count.lookup u).getD 0
        inner := (s, f, k) :: inner
        count := (u, k + (count.lookup s).getD 0 * flat t) :: count
  let mut r := r
  for (x, t) in vars do
    if let .obj _ := core t then continue
    if flat t = 1 then let (i, r') := r.take (colOf t false) 1; r := r'; out := (x, place t i) :: out
  let lone (s : String) : Bool := (count.lookup s).getD 0 ≤ 1
  let mut recs : List (String × List Place) := []
  for (s, fs) in p.recs do
    let mut ps := []
    for (f, t) in fs do
      match core t with
      | .obj _ => ps := ps ++ [⟨f, t, .z4, ((inner.find? fun q => q.1 = s && q.2.1 = f).map (·.2.2)).getD 0, flat t⟩]
      | u => if lone s && flat t = 1 then
          let c := colOf u true
          let (i, r') := r.take c 1; r := r'; ps := ps ++ [⟨f, t, c, i, 0⟩]
    recs := (s, ps) :: recs
  let edge := r
  r := ⟨r.tx + GAP, r.z4 + GAP, r.z8 + GAP⟩
  for (x, t) in vars do
    if let .obj _ := core t then continue
    if flat t ≠ 1 then let (i, r') := r.take (colOf (core t) false) (flat t); r := r'; out := (x, place t i) :: out
  for (s, fs) in p.recs do
    let n := (count.lookup s).getD 0
    let old := (recs.lookup s).getD []
    let mut step : List (Col × Nat) := []
    let mut ps : List Place := []
    for (f, t) in fs do
      if let some q := old.find? (·.name = f) then ps := ps ++ [q]; continue
      let c := colOf (core t) (flat t = 1)
      let k := (step.lookup c).getD 0
      ps := ps ++ [⟨f, t, c, k, 0⟩]
      step := (c, k + flat t) :: step
    let mut bases := []
    -- an element of a large table lies in one piece if its size is a power of two; else each field has an array of its own
    if n ≤ PIECE || step.any (fun p => 2 ^ p.2.log2 ≠ p.2) then
      let mut qs := []
      for q in ps do
        if old.any (·.name = q.name) then qs := qs ++ [q]; continue
        let k := flat q.ty
        let (b, r') := r.take q.col (n * k); r := r'
        qs := qs ++ [{ q with base := b, step := k }]
      recs := (s, qs) :: recs
      continue
    for c in [Col.tx, .z4, .z8] do
      let (b, r') := r.take c (n * (step.lookup c).getD 0)
      r := r'; bases := (c, b) :: bases
    recs := (s, ps.map fun q => if old.any (·.name = q.name) then q else { q with base := q.base + (bases.lookup q.col).getD 0, step := (step.lookup q.col).getD 0 }) :: recs
  let mut strs := []
  for s in (p.funs.flatMap fun f => f.body.flatMap (parts fun | .str s => some s | _ => none)).eraseDups do
    let (i, r') := r.take .tx (s.length + 1); r := r'; strs := (s, i) :: strs
  return ⟨recs, out, strs, r, edge⟩

/-- What stands in the cells at the start. -/
partial def filled (p : Prog) (l : LV) (t : Ty) (i : Init) : M (List (Col × Nat × Nat)) := do
  match t, i with
  | .arr n u, .e (.str s) => return (← (List.range (min n s.length)).mapM fun k => do cell (← item l u k) (s.toList[k]!.toNat)).flatten
  | .arr _ u, .l is => return (← (is.zipIdx).mapM fun ((_, i), k) => do filled p (← item l u k) u i).flatten
  | .obj s, .l is =>
    let fs := (p.recs.lookup s).getD []
    return (← (fs.zip is).mapM fun ((f, t), _, i) => do filled p (← fieldOf l f) t i).flatten
  | t, .l [(_, i)] => filled p l t i
  | _, .e a => match constant p a with | .ok n => cell l n | .error m => oops m
  | _, _ => oops "initial value of a static variable"
where
  item (l : LV) (u : Ty) (k : Nat) : M LV := do deref (← arith "+" (← fetch l) (match u with | _ => u64 (.lit k)))
  cell (l : LV) (n : Nat) : M (List (Col × Nat × Nat)) := do
    match l with
    | .cell c (.lit i) t => return if n % 2 ^ bitsOf t = 0 then [] else [(c, i, n % 2 ^ bitsOf t)]
    | _ => oops "place of a static variable"

structure Out where
  name : String
  id : Nat
  params : Nat
  body : Stmt
  flag : Nat
  /-- The locals that count at the end. -/
  last : Nat
  wide : Array Nat

def lowerFun (f : Fun) (id : Nat) : M Out := do
  let mut env := []
  for (p, t) in f.params do env := (p, Bind.var (← room t)) :: env
  let params := (← get).next
  if params > 8 then oops s!"{f.name}: {params} parameters"
  if (← get).next = 0 then discard (fresh 64)
  let flag ← fresh 8
  let result ← match f.ret with
    | .void => pure none
    | .obj s => some <$> answer s
    | t => pure (some (LV.loc 0 t none))
  let l ← newLevel
  modify ({ · with env, scope := f.name, flag, back := l, result, code := #[] })
  -- a procedure that nobody calls starts with no frame
  let F := (← read).frames
  if F.top ≠ 0 && !(← read).prog.funs.any (fun g => (called g).contains f.name) then emit (.store .z4 (.lit F.top) (.lit FRAMES))
  discard (framed f (block f.body))
  let s ← get
  return ⟨f.name, id, params, seqs s.code, flag, match f.ret with | .void | .obj _ => 0 | _ => 1, s.wide⟩

/-- What each procedure writes. -/
partial def effects (edge : Col → Nat) (l : List Out) (known : List (Nat × Option (List Part))) : List (Nat × Option (List Part)) :=
  let W : Fn → Option (List Part) | .own n => (known.lookup n).getD none | _ => none
  let new := l.map fun o => (o.id, Tidy.writes ⟨edge, W⟩ o.body)
  if new.map (fun p => p.2.map (·.length)) == known.map (fun p => p.2.map (·.length)) then new else effects edge l new

/-- The procedures that `roots` use, and the cells that are not zero at the start. Numbers of procedures count from `from'`. -/
def lower (p : Prog) (cols : List (String × Col)) (proved : String → Option Fn) (r : Room) (from' : Nat) (only : String → Bool := fun _ => true) :
    Except String (List Out × List (Col × Nat × Nat) × Room) := do
  let (top, r) := r.take .z4 1
  let y := layout p r
  let F := frames p top
  let own := (p.funs.filter fun f => !f.inl && (proved f.name).isNone).zipIdx from'
  let g : G := { prog := p, funs := p.funs.map fun f => (f.name, f), own := own.map fun (f, i) => (f.name, i), proved, cols, recs := y.recs, vars := y.vars, strs := y.strs, frames := F }
  let s0 : St := { next := 0, wide := #[], scope := "", flag := 0 }
  let outs ← (own.filter fun (f, _) => only f.name).mapM fun (f, i) => do
    let s0 := { s0 with scope := f.name }
    return (← ((lowerFun f i).run g).run s0).1
  let edge : Col → Nat | .z4 => y.edge.z4 | .z8 => y.edge.z8 | _ => 0
  let ws := effects edge outs (outs.map fun o => (o.id, some []))
  let I : Info := ⟨edge, fun | .own n => (ws.lookup n).getD none | _ => none⟩
  let outs := outs.map fun o => { o with body := Tidy.tidy I o.flag o.last o.wide o.body }
  let data := do
    let mut out := []
    for v in p.vars do if let some i := v.init then if let some l := y.vars.lookup v.name then out := out ++ (← filled p l v.ty i)
    for f in p.funs do for v in f.body.flatMap S.locals do if v.still then
      if let some i := v.init then if let some l := y.vars.lookup (f.name ++ "." ++ v.name) then out := out ++ (← filled p l v.ty i)
    for (s, k) in y.strs do out := out ++ s.toList.zipIdx.map fun (c, i) => (Col.tx, k + i, c.toNat)
    return out
  let (data, _) ← ((data : M _).run g).run s0
  return (outs, data, y.free)

end Soulgem.Lower
