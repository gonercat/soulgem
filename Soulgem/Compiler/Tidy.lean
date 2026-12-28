import Soulgem.Checker.Evaluate.R

/-! Shorter statements with the same effect: exit flags are decided where they are set, a cell is read once. Nothing here is trusted. -/

namespace Soulgem.Tidy

open R (Exp Cnd Stmt Fn Col)

deriving instance BEq for Exp
deriving instance BEq for Cnd
instance : Inhabited Stmt := ⟨.skip⟩
instance : Inhabited Exp := ⟨.lit 0⟩
instance : Inhabited Cnd := ⟨.eq (.lit 0) (.lit 0)⟩

/-! ### Conditions -/

def isTrue : Cnd → Option Bool
  | .eq (.lit a) (.lit b) => some (a == b)
  | .lt (.lit a) (.lit b) => some (a < b)
  | _ => none

def cTrue : Cnd := .eq (.lit 0) (.lit 0)
def cFalse : Cnd := .eq (.lit 0) (.lit 1)
def ofBool (b : Bool) : Cnd := if b then cTrue else cFalse

def cNot : Cnd → Cnd
  | .not c => c
  | c => match isTrue c with | some b => ofBool !b | none => .not c

def cAnd (a b : Cnd) : Cnd :=
  match isTrue a, isTrue b with
  | some true, _ => b | _, some true => a | some false, _ => a | _, some false => b | _, _ => .and a b

def cOr (a b : Cnd) : Cnd :=
  match isTrue a, isTrue b with
  | some false, _ => b | _, some false => a | some true, _ => a | _, some true => b | _, _ => .or a b

/-- Marks a condition that seldom holds. -/
def seldom : Cnd → Cnd
  | .not (.not c) => .not (.not c)
  | c => if (isTrue c).isSome then c else .not (.not c)

def ite2 (c : Cnd) (s t : Stmt) : Stmt :=
  match isTrue c, s, t with
  | some true, s, _ => s
  | some false, _, t => t
  | _, .skip, .skip => .skip
  | _, .skip, t => .ite (cNot c) t .skip
  | _, s, t => .ite c s t

def seq2 : Stmt → Stmt → Stmt
  | .skip, t => t
  | s, .skip => s
  | .seq a b, t => .seq a (seq2 b t)
  | s, t => .seq s t

def seqs (l : List Stmt) : Stmt := l.foldr seq2 .skip

partial def list : Stmt → List Stmt
  | .seq a b => list a ++ list b
  | .skip => []
  | s => [s]

partial def size : Stmt → Nat
  | .seq a b | .ite _ a b => size a + size b + 1
  | .loop _ a => size a + 1
  | .skip => 0
  | _ => 1

/-! ### Exit flags -/

section
variable (x : Nat)

/-- What `x` can be behind a statement: `none` if it is not known, `[]` if nothing goes on. -/
partial def ends (s : Stmt) (v : Option (List Nat)) : Option (List Nat) :=
  match s with
  | .set y (.lit k) => if y = x then some [k] else v
  | .set y _ | .call y _ _ => if y = x then none else v
  | .refuse => some []
  | .seq a b => ends b (ends a v)
  | .ite _ a b => match ends a v, ends b v with
    | some l, some r => some (l ++ r.filter (!l.contains ·))
    | _, _ => none
  | .loop _ s => match v, ends s v with
    | some l, some r => some (l ++ r.filter (!l.contains ·))
    | _, _ => none
  | _ => v

def decide (v : Option (List Nat)) : Cnd → Cnd
  | .eq (.var y) (.lit k) =>
    if y = x then match v with
      | some l => if l.all (· = k) then cTrue else if l.contains k then .eq (.var y) (.lit k) else cFalse
      | none => .eq (.var y) (.lit k)
    else .eq (.var y) (.lit k)
  | .and a b => cAnd (decide v a) (decide v b)
  | .or a b => cOr (decide v a) (decide v b)
  | .not (.not a) => seldom (decide v a)
  | .not a => cNot (decide v a)
  | c => c

partial def tests : Cnd → Bool
  | .eq (.var y) (.lit _) => x = y
  | .and a b | .or a b => tests a || tests b
  | .not a => tests a
  | _ => false

partial def leaves (s : Stmt) (v : Option (List Nat)) : List (Option (List Nat)) :=
  match (list s).reverse with
  | .ite _ a b :: r =>
    let v := ends x (seqs r.reverse) v
    leaves a v ++ leaves b v
  | _ => [ends x s v]

/-- The number of statements that a test adds to one that ends with these values. -/
def cost (c : Cnd) (a b : Stmt) (v : Option (List Nat)) : Nat :=
  if v == some [] then 0 else match isTrue (decide x v c) with
  | some true => size a | some false => size b | none => size a + size b + 2

def LEAST : Nat := 5

partial def flow (l : List Stmt) (v : Option (List Nat)) : List Stmt × Option (List Nat) :=
  if v == some [] then ([], v) else
  match l with
  | [] => ([], v)
  | .ite c a b :: r =>
    let c := decide x v c
    match isTrue c with
    | some true => flow (list a ++ r) v
    | some false => flow (list b ++ r) v
    | none =>
      let one (r : List Stmt) : List Stmt × Option (List Nat) :=
        let (a', p) := flow (list a) v
        let (b', q) := flow (list b) v
        let w := match p, q with
          | some l, some r => some (l ++ r.filter (!l.contains ·))
          | _, _ => none
        let (r', w) := flow r w
        (list (ite2 c (seqs a') (seqs b')) ++ r', w)
      match r with
      | .ite d s t :: r' =>
        if tests x d then
          let ks := (leaves x (.ite c a b) v).map (cost x d s t)
          if (ks.filter (· ≠ 0)).length ≤ 1 || ks.sum ≤ LEAST then
            flow (.ite c (seqs (list a ++ [.ite d s t])) (seqs (list b ++ [.ite d s t])) :: r') v
          else one r
        else one r
      | r => one r
  | .loop c s :: r =>
    -- a round starts with the value from before the loop or from the last round
    let inn : Option (List Nat) := match v, ends x s v with
      | some l, some r => some (l ++ r.filter (!l.contains ·))
      | _, _ => none
    let go : Option (List Nat) := if hasZero c then some [0] else inn
    let (s', w) := flow (list s) go
    let c := if w == some [0] && v == some [0] then decide x v c else c
    let (pre, s', out0) := invert c s' go
    let (c, s', out) := match out0 with
      | some (d, _) => (cAnd c d, s', [])
      | none => rotate c c s' [] go
    let w := ends x (seqs s') go
    let c := if (w == some [0] || w == some []) && v == some [0] then decide x v c else c
    let after := match v, w with
      | some l, some r => some (l ++ r.filter (!l.contains ·))
      | _, _ => none
    let after := match c, after with
      | .eq (.var y) (.lit 0), some l => if y = x then some (l.filter (· ≠ 0)) else after
      | _, _ => after
    let out := match out0 with
      | some (_, e) => [ite2 (decide x after (.eq (.var x) (.lit 0))) e .skip]
      | none => out
    let (r', z) := flow (out ++ r) after
    (pre ++ .loop c (seqs s') :: r', z)
  | s :: r =>
    let (r', w) := flow r (ends x s v)
    match s, v with
    | .set y (.lit k), some [k'] => if y = x && k = k' then (r', w) else (s :: r', w)
    | _, _ => (s :: r', w)
where
  hasZero : Cnd → Bool
    | .eq (.var y) (.lit 0) => x = y
    | .and a b => hasZero a || hasZero b
    | _ => false
  /-- `while (1) { A; if (d) exit; B }` as `A; while (!d) { B; A }; exit`. -/
  invert (c : Cnd) (s : List Stmt) (go : Option (List Nat)) : List Stmt × List Stmt × Option (Cnd × Stmt) :=
    match c, s.reverse with
    | .eq (.var y) (.lit 0), .ite d a b :: p =>
      let p := p.reverse
      let leaves' (e : Stmt) : Bool := match ends x e go with | some l => !l.contains 0 | none => false
      let ok := y = x && go == some [0] && !p.isEmpty && ends x (seqs p) go == go && (p.map size).sum ≤ 24
      let again (b : Stmt) : List Stmt := list b ++ (if ends x b go == go then p else [ite2 (.eq (.var x) (.lit 0)) (seqs p) .skip])
      if ok && leaves' a then (p, again b, some (cNot (plain d), a))
      else if ok && leaves' b then (p, again a, some (plain d, b))
      else ([], s, none)
    | _, _ => ([], s, none)
  /-- A round that starts with an exit becomes a condition of the loop, and the exit follows the loop. -/
  rotate (c0 c : Cnd) (s : List Stmt) (out : List (Cnd × Stmt)) (go : Option (List Nat)) : Cnd × List Stmt × List Stmt :=
    let leaves' (e : Stmt) : Bool := match ends x e go with | some l => go == some [0] && !l.contains 0 | none => false
    let stop : Cnd × List Stmt × List Stmt :=
      (c, s, if out.isEmpty then [] else [ite2 (decide x (some [0]) c0) (out.foldr (fun (d, e) t => ite2 d e t) .skip) .skip])
    match s with
    | [.ite d a b] =>
      if leaves' a && out.length < 4 then rotate c0 (cAnd c (cNot (plain d))) (list b) (out ++ [(plain d, a)]) go
      else if leaves' b && out.length < 4 then rotate c0 (cAnd c (plain d)) (list a) (out ++ [(cNot (plain d), b)]) go
      else stop
    | _ => stop
  plain : Cnd → Cnd | .not (.not c) => c | c => c
end

/-! ### Values that are already there -/

partial def vars : Exp → Nat
  | .lit _ => 0
  | .var x => 1 <<< x
  | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => vars a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => vars a ||| vars b

/-- The part of a column that a store or a load can touch. -/
inductive Part
  | cell (c : Col) (i : Nat)
  | rest (c : Col)
  deriving BEq

structure Info where
  /-- Up to these cells the scratch columns hold single variables, reached by their number only. -/
  edge : Col → Nat
  writes : Fn → Option (List Part)

def base : Exp → Exp × Nat
  | .add a (.lit k) => (a, k)
  | .sub a (.lit k) => (a, 2 ^ 32 - k)
  | .lit k => (.lit 0, k)
  | e => (e, 0)

variable (I : Info)

def part (c : Col) (i : Exp) : Part :=
  match i with
  | .lit k => if k < I.edge c then .cell c k else .rest c
  | _ => .rest c

def Part.col : Part → Col | .cell c _ | .rest c => c

/-- What a statement writes; `none`: perhaps everything. A pointer without a known part may lead anywhere. -/
partial def writes (I : Info) : Stmt → Option (List Part)
  | .store c i _ => match part I c i with
    | .rest _ => if I.edge c > 0 && (base i).2 < I.edge c then none else some [.rest c]
    | p => some [p]
  | .call _ f _ => I.writes f
  | .seq a b | .ite _ a b => do let p ← writes I a; let q ← writes I b; return p ++ q.filter (!p.contains ·)
  | .loop _ s => writes I s
  | _ => some []

/-- Whether a store at `i` can change the cell at `j`. -/
def meets (c : Col) (i j : Exp) : Bool :=
  let (a, k) := base i; let (b, l) := base j
  if a == b then k % 2 ^ 32 = l % 2 ^ 32
  else match part I c i, part I c j with
    | .cell .., .rest _ => l < I.edge c
    | .rest _, .cell .. => k < I.edge c
    | _, _ => true

partial def anyLoad (p : Col → Exp → Bool) : Exp → Bool
  | .load c i => p c i || anyLoad p i
  | .text _ i => p .tx (.var 0) || anyLoad p i
  | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a => anyLoad p a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => anyLoad p a || anyLoad p b
  | _ => false

/-- `val`: what a local or a read cell is known to be, always a local or a number. -/
abbrev Env := List (Exp × Exp)

def killVar (x : Nat) (E : Env) : Env := E.filter fun (k, v) => (vars k ||| vars v) &&& (1 <<< x) = 0
def killStore (c : Col) (i : Exp) (E : Env) : Env := E.filter fun (k, _) => !anyLoad (fun d j => c = d && (match k with | .text .. => true | _ => meets I c i j)) k
def killCall (f : Fn) (E : Env) : Env := E.filter fun (k, _) => match I.writes f with
  | none => !anyLoad (fun _ _ => true) k
  | some ps => !anyLoad (fun d j => match k with | .text .. => ps.contains (.rest .tx) | _ => if (base j).2 < I.edge d && !(j matches .lit _) then ps.any (·.col = d) else ps.contains (part I d j)) k

partial def killAll (s : Stmt) (E : Env) : Env :=
  match s with
  | .set x _ => killVar x E
  | .store c i _ => killStore I c i E
  | .call x f _ => killVar x (killCall I f E)
  | .seq a b | .ite _ a b => killAll b (killAll a E)
  | .loop _ s => killAll s E
  | _ => E

structure S where
  next : Nat
  made : List Nat := []
  wide : Array Nat

abbrev M := StateM S

/-- `fresh`: whether an unknown load gets a local of its own. -/
partial def put (E : Env) (e : Exp) : Exp :=
  let r : Exp := match e with
    | .load c a => .load c (put E a)
    | .text k a => .text k (put E a)
    | .shl k a => .shl k (put E a)
    | .shr k a => .shr k (put E a)
    | .low k a => .low k (put E a)
    | .ctz a => .ctz (put E a)
    | .drop a => .drop (put E a)
    | .pop a => .pop (put E a)
    | .add a b => .add (put E a) (put E b)
    | .sub a b => .sub (put E a) (put E b)
    | .xor a b => .xor (put E a) (put E b)
    | .mul a b => .mul (put E a) (put E b)
    | .shrv a b => .shrv (put E a) (put E b)
    | .shlv a b => .shlv (put E a) (put E b)
    | .and a b => .and (put E a) (put E b)
    | .or a b => .or (put E a) (put E b)
    | e => e
  match r with
  | .lit _ => r
  | r => (E.lookup r).getD r

/-- Stands for a comparison among the values that are known; no expression of a statement has this form. -/
def key : Cnd → Option Exp
  | .eq a b => some (.shlv (.lit 0) (.xor a b))
  | .lt a b => some (.shlv (.lit 1) (.sub a b))
  | _ => none

partial def putC (E : Env) : Cnd → Cnd
  | .eq a b => cmp (.eq (put E a) (put E b))
  | .lt a b => cmp (.lt (put E a) (put E b))
  | .and a b => cAnd (putC E a) (putC E b)
  | .or a b => cOr (putC E a) (putC E b)
  | .not (.not a) => seldom (putC E a)
  | .not a => cNot (putC E a)
where cmp (c : Cnd) : Cnd :=
  match isTrue c, (key c).bind fun k => List.lookup k E with
  | some b, _ => ofBool b
  | _, some (.lit n) => ofBool (n = 1)
  | _, _ => c

partial def loadsOf : Exp → List Exp
  | .load c a => loadsOf a ++ [.load c a]
  | .text k a => loadsOf a ++ [.text k a]
  | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a => loadsOf a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => loadsOf a ++ loadsOf b
  | _ => []

/-- What the outcome of a test tells. -/
def learn (t : Bool) (c : Cnd) (E : Env) : Env :=
  match c, t with
  | .not c, t => learn (!t) c E
  | .and a b, true => learn true b (learn true a E)
  | .or a b, false => learn false b (learn false a E)
  | .eq (.var x) (.lit k), true => (.var x, .lit k) :: E
  | c, t => match key c with | some k => (k, .lit t.toNat) :: E | none => E

/-- The loads that a condition makes in any case. -/
partial def loadsC : Cnd → List Exp
  | .eq a b | .lt a b => loadsOf a ++ loadsOf b
  | .and a _ | .or a _ | .not a => loadsC a

def width : Exp → Nat | .load c _ => c.size.log2 | .text k _ => 8 * k | _ => 64

/-- A local for each load of the list that is not known yet. -/
def name (E : Env) (ls : List Exp) : M (List Stmt × Env) := do
  let mut E := E
  let mut out := []
  for e in ls do
    let r := put E e
    match r with
    | .load .. | .text .. =>
      let x ← modifyGet fun s => (s.next, { s with next := s.next + 1, made := s.next :: s.made, wide := s.wide.push (width r) })
      out := .set x r :: out
      E := (r, .var x) :: E
    | _ => pure ()
  return (out.reverse, E)

partial def topLoads (s : Stmt) : List Exp :=
  (list s).flatMap fun
    | .set _ e => loadsOf e
    | .store _ i e => loadsOf i ++ loadsOf e
    | .call _ _ as => as.flatMap loadsOf
    | .ite c _ _ => loadsC c
    | .loop c _ => loadsC c
    | _ => []

partial def fwd (l : List Stmt) (E : Env) : M (List Stmt × Option Env) := do
  match l with
  | [] => return ([], some E)
  | .refuse :: _ => return ([.refuse], none)
  | .set x e :: r =>
    let (pre, E) ← match e with | .load _ i | .text _ i => name E (loadsOf i) | e => name E (loadsOf e)
    let e := put E e
    let E' := killVar x E
    let own := vars e &&& (1 <<< x) ≠ 0
    let E' := match e with
      | .var _ | .lit _ => if own then E' else (.var x, e) :: E'
      | .load .. | .text .. => if own then E' else (e, .var x) :: E'
      | _ => E'
    let (r, F) ← fwd r E'
    return (pre ++ (.set x e :: r), F)
  | .store c i e :: r =>
    let (pre, E) ← name E (loadsOf i ++ loadsOf e)
    let i := put E i; let e := put E e
    let E' := killStore I c i E
    let wide := (← get).wide
    let fits := match e with | .var y => (wide[y]?).getD 64 ≤ c.size.log2 | .lit n => n < c.size | _ => false
    let E' := if fits && i != e then (.load c i, e) :: E' else E'
    let (r, F) ← fwd r E'
    return (pre ++ (.store c i e :: r), F)
  | .call x f as :: r =>
    let (pre, E) ← name E (as.flatMap loadsOf)
    let as := as.map (put E)
    let (r, F) ← fwd r (killVar x (killCall I f E))
    return (pre ++ (.call x f as :: r), F)
  | .ite c a b :: r =>
    let (pre, E) ← name E (loadsC c)
    let c := putC E c
    match isTrue c with
    | some t => let (r, F) ← fwd (list (if t then a else b) ++ r) E; return (pre ++ r, F)
    | none =>
      let (a, F) ← fwd (list a) (learn true c E)
      let (b, G) ← fwd (list b) (learn false c E)
      let H := match F, G with
        | some F, some G => some (F.filter fun (k, v) => G.any fun (k', v') => k == k' && v == v')
        | some F, none | none, some F => some F
        | none, none => none
      let s := list (ite2 c (seqs a) (seqs b))
      match H with
      | none => return (pre ++ s, none)
      | some H => let (r, F) ← fwd r H; return (pre ++ s ++ r, F)
  | .loop c s :: r =>
    let E := killAll I s E
    let still (e : Exp) : Bool := !(killAll I s [(e, .lit 0)]).isEmpty
    let (pre, E) ← name E ((loadsC c ++ topLoads s).filter still)
    let c' := putC E c
    let (s, _) ← fwd (list s) (learn true c' E)
    let (r, F) ← fwd r (learn false c' E)
    return (pre ++ (.loop c' (seqs s) :: r), F)
  | s :: r => let (r, F) ← fwd r E; return (s :: r, F)

partial def countE (x : Nat) : Exp → Nat
  | .var y => if x = y then 1 else 0
  | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => countE x a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => countE x a + countE x b
  | _ => 0

partial def tally (a : Array Nat) : Exp → Array Nat
  | .var y => a.modify y (· + 1)
  | .load _ e | .shl _ e | .shr _ e | .low _ e | .ctz e | .drop e | .pop e | .text _ e => tally a e
  | .add e f | .sub e f | .xor e f | .mul e f | .shrv e f | .shlv e f | .and e f | .or e f => tally (tally a e) f
  | _ => a

def tallyC (a : Array Nat) : Cnd → Array Nat
  | .eq e f | .lt e f => tally (tally a e) f
  | .and c d | .or c d => tallyC (tallyC a c) d
  | .not c => tallyC a c

partial def tallyS (a : Array Nat) : Stmt → Array Nat
  | .set _ e => tally a e
  | .store _ i e => tally (tally a i) e
  | .seq s t => tallyS (tallyS a s) t
  | .ite c s t => tallyS (tallyS (tallyC a c) s) t
  | .loop c s => tallyS (tallyC a c) s
  | .call _ _ as => as.foldl tally a
  | _ => a

/-- A local that a pass made and that is read once goes back to its place, which is the next statement that is none of its kind. -/
partial def back (uses : Array Nat) (made : List Nat) (l : List Stmt) (E : Env) : List Stmt :=
  match l with
  | [] => []
  | .set x e :: r =>
    let e := put E e
    if uses[x]? = some 1 && made.contains x && inNext x r then back uses made r ((.var x, e) :: E)
    else .set x e :: back uses made r E
  | .store c i e :: r => .store c (put E i) (put E e) :: back uses made r []
  | .call x f as :: r => .call x f (as.map (put E)) :: back uses made r []
  | .ite c a b :: r => .ite (putC E c) (seqs (back uses made (list a) [])) (seqs (back uses made (list b) [])) :: back uses made r []
  | .loop c a :: r => .loop c (seqs (back uses made (list a) [])) :: back uses made r []
  | s :: r => s :: back uses made r E
where
  inNext (x : Nat) : List Stmt → Bool
    | .set y e :: r => countE x e = 1 || made.contains y && inNext x r
    | .store _ i e :: _ => countE x i + countE x e = 1
    | .call _ _ as :: _ => (as.map (countE x)).sum = 1
    | .ite c _ _ :: _ => (tallyC (Array.replicate (x + 1) 0) c)[x]! = 1
    | _ => false

def cndVars : Cnd → Nat
  | .eq a b | .lt a b => vars a ||| vars b
  | .and a b | .or a b => cndVars a ||| cndVars b
  | .not a => cndVars a

/-- Drops what is not used later; `o` has the locals that are. -/
partial def trim (s : Stmt) (o : Nat) : Stmt × Nat :=
  match s with
  | .set x e => if o.testBit x then if e == .var x then (.skip, o) else (s, (o ^^^ (1 <<< x)) ||| vars e) else (.skip, o)
  | .store _ i e => (s, o ||| vars i ||| vars e)
  | .refuse => (s, 0)
  | .skip => (s, o)
  | .call x _ as => (s, as.foldl (fun a e => a ||| vars e) (if o.testBit x then o ^^^ (1 <<< x) else o))
  | .seq a b => let (b, o) := trim b o; let (a, o) := trim a o; (seq2 a b, o)
  | .ite c a b =>
    let (a, p) := trim a o; let (b, q) := trim b o
    match a, b with
    | .skip, .skip => (.skip, o)
    | a, b => (ite2 c a b, cndVars c ||| p ||| q)
  | .loop c a =>
    let rec go (l : Nat) : Stmt × Nat := let (a, p) := trim a l; if p ||| l = l then (.loop c a, l) else go (p ||| l)
    go (o ||| cndVars c)

/-! ### Tests of values just set -/

/-- A bound for the number of bits. -/
partial def bound (w : Array Nat) : Exp → Nat
  | .lit n => if n = 0 then 0 else n.log2 + 1
  | .var x => w[x]?.getD 64
  | .load c _ => c.size.log2
  | .add a b => min 64 (max (bound w a) (bound w b) + 1)
  | .shl k a => min 64 (bound w a + k)
  | .shr k a => bound w a - k
  | .low k a => min k (bound w a)
  | .ctz _ | .pop _ => 7
  | .drop a => bound w a
  | .xor a b | .or a b => max (bound w a) (bound w b)
  | .and a b => min (bound w a) (bound w b)
  | .mul a b => min 64 (bound w a + bound w b)
  | .shrv a _ => bound w a
  | .text k _ => 8 * k
  | _ => 64

/-- The condition `e = 0`, for a truth value the condition that it stands for. -/
partial def isZero (w : Array Nat) : Exp → Cnd
  | .shr 63 (.sub a (.lit 1)) => if bound w a ≤ 63 then cNot (same a) else .eq (.shr 63 (.sub a (.lit 1))) (.lit 0)
  | .shr 63 (.sub a b) => if bound w a ≤ 63 && bound w b ≤ 63 then cNot (.lt a b) else .eq (.shr 63 (.sub a b)) (.lit 0)
  | .xor a (.lit 1) => if bound w a ≤ 1 then cNot (isZero w a) else .eq a (.lit 1)
  | .and a b => if bound w a ≤ 1 && bound w b ≤ 1 then cOr (isZero w a) (isZero w b) else .eq (.and a b) (.lit 0)
  | .or a b => cAnd (isZero w a) (isZero w b)
  | .lit n => ofBool (n = 0)
  | e => .eq e (.lit 0)
where same : Exp → Cnd | .xor a b => .eq a b | a => .eq a (.lit 0)

def plain (w : Array Nat) : Cnd → Cnd
  | .eq e (.lit 0) => isZero w e
  | .and a b => cAnd (plain w a) (plain w b)
  | .or a b => cOr (plain w a) (plain w b)
  | .not (.not c) => seldom (plain w c)
  | .not c => cNot (plain w c)
  | c => c

/-- A value that only the next test reads goes into the test. Also the locals live before the list, and those live behind its first test. -/
partial def join (w : Array Nat) (l : List Stmt) (o : Nat) : List Stmt × Nat × Nat :=
  let no := 2 ^ w.size - 1
  match l with
  | [] => ([], o, no)
  | .set x e :: r =>
    let (r, l, after) := join w r o
    match r with
    | .ite c a b :: r' =>
      if !after.testBit x && (tallyC (Array.replicate (x + 1) 0) c)[x]! = 1 then
        let c := plain w (putC [(.var x, e)] c)
        (list (ite2 c a b) ++ r', cndVars c ||| after, if (isTrue c).isSome then no else after)
      else (.set x e :: r, vars e ||| (if l.testBit x then l ^^^ (1 <<< x) else l), no)
    | r => (.set x e :: r, vars e ||| (if l.testBit x then l ^^^ (1 <<< x) else l), no)
  | .store c i e :: r => let (r, l, _) := join w r o; (.store c i e :: r, l ||| vars i ||| vars e, no)
  | .call x f as :: r =>
    let (r, l, _) := join w r o
    (.call x f as :: r, as.foldl (fun a e => a ||| vars e) (if l.testBit x then l ^^^ (1 <<< x) else l), no)
  | .refuse :: _ => ([.refuse], 0, no)
  | .ite c a b :: r =>
    let (r, l, _) := join w r o
    let (a, p, _) := join w (list a) l
    let (b, q, _) := join w (list b) l
    (.ite c (seqs a) (seqs b) :: r, cndVars c ||| p ||| q, p ||| q)
  | .loop c a :: r =>
    let (r, l, _) := join w r o
    let rec go (l : Nat) : List Stmt × Nat := let (a, p, _) := join w (list a) l; if p ||| l = l then (a, l) else go (p ||| l)
    let (a, l) := go (l ||| cndVars c)
    (.loop c (seqs a) :: r, l, no)
  | s :: r => let (r, l, _) := join w r o; (s :: r, l, no)

/-- The locals that a test compares with a number and some statement sets to one. -/
def decided (n : Nat) (s : Stmt) : List Nat :=
  let (t, u) := go s (0, 0)
  (List.range n).filter (t &&& u).testBit
where
  tested : Cnd → Nat
    | .eq (.var y) (.lit _) => 1 <<< y
    | .and a b | .or a b => tested a ||| tested b
    | .not a => tested a
    | _ => 0
  go : Stmt → Nat × Nat → Nat × Nat
    | .set x (.lit _), (t, u) => (t, u ||| 1 <<< x)
    | .seq a b, p => go b (go a p)
    | .ite c a b, (t, u) => go b (go a (t ||| tested c, u))
    | .loop c a, (t, u) => go a (t ||| tested c, u)
    | _, p => p

/-- A test is joined to the statements before it, so that the compiler can lead a value just set past the test. -/
partial def left (s : Stmt) : Stmt :=
  let one : Stmt → Stmt | .ite c a b => .ite c (left a) (left b) | .loop c a => .loop c (left a) | s => s
  match list s with
  | [] => .skip
  | a :: l => l.foldl (fun s t => .seq s (one t)) (one a)

/-- In a loop with `x < e` in 32 bits the comparison says so, which bounds `x` for the check that the loop ends. -/
partial def halves (w : Array Nat) : Stmt → Stmt
  | .seq a b => .seq (halves w a) (halves w b)
  | .ite c a b => .ite c (halves w a) (halves w b)
  | .loop c a => .loop (half c) (halves w a)
  | s => s
where half : Cnd → Cnd
  | .and a b => .and (half a) (half b)
  | .lt (.var x) (.var y) => .lt (.var x) (if bound w (.var x) ≤ 32 && bound w (.var y) ≤ 32 then .low 32 (.var y) else .var y)
  | c => c

/-- `flag`: the local that says how a part was left; `out`: the locals that count at the end. -/
def tidy (flag : Nat) (out : Nat) (wide : Array Nat) (s : Stmt) : Stmt :=
  let s := (trim s out).1
  let exits (s : Stmt) : Stmt := seqs (flow flag (list s) (some [0])).1
  let s := exits s
  let s := (trim (exits (((decided wide.size s).filter (· ≠ flag)).foldl (fun s x => seqs (flow x (list s) none).1) s)) out).1
  let ((l, _), st) := ((fwd I (list s) []) : M _).run { next := wide.size, wide }
  let s := (trim (seqs l) out).1
  let uses := tallyS (Array.replicate st.next 0) s
  let s := (trim (seqs (back uses st.made (list s) [])) out).1
  halves st.wide (left (trim (seqs (join st.wide (list s) out).1) out).1)

end Soulgem.Tidy
