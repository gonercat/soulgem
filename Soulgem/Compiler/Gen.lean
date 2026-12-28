import Soulgem.Compiler.Chk

/-! Generates code together with the hints for the check. Nothing here is trusted. -/

namespace Soulgem.C.Gen

open R (Exp Cnd Stmt Fn Col)

deriving instance Repr for Gpr, Col, Exp, Fn, Cnd, Stmt, Ad, Opd, Bin, CC, I, Pl, Val, Fact, St
deriving instance Inhabited for Gpr, I, St

def rng (n : Nat) : List Nat := List.range n
def bits (m : Nat) : List Nat := if m = 0 then [] else (rng (m.log2 + 1)).filter m.testBit
def without (m x : Nat) : Nat := m &&& (m ^^^ x)

abbrev Mp := Array (Option Nat)
def bit (m : Mp) (x : Nat) : Nat := match m[x]! with | some g => 1 <<< g | none => 0

partial def vars (m : Mp) : Exp → Nat
  | .lit _ => 0
  | .var x => bit m x
  | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => vars m a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => vars m a ||| vars m b

def cvars (m : Mp) : Cnd → Nat
  | .eq a b | .lt a b => vars m a ||| vars m b
  | .and a b | .or a b => cvars m a ||| cvars m b
  | .not a => cvars m a

def top : Exp → Nat
  | .lit _ => 0
  | .var x => x + 1
  | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => top a
  | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => max (top a) (top b)
def ctop : Cnd → Nat
  | .eq a b | .lt a b => max (top a) (top b)
  | .and a b | .or a b => max (ctop a) (ctop b)
  | .not a => ctop a
def locals : Stmt → Nat
  | .skip | .refuse => 1
  | .set x e => max (x + 1) (top e)
  | .store _ i e => max (top i) (top e)
  | .seq s t => max (locals s) (locals t)
  | .ite c s t => max (ctop c) (max (locals s) (locals t))
  | .loop c s => max (ctop c) (locals s)
  | .call x _ as => as.foldl (fun a e => max a (top e)) (x + 1)

/-- A statement with the maps of its levels; some calls are replaced by the body of the function. -/
inductive T
  | skip
  | refuse
  | set (m : Mp) (x : Nat) (e : Exp)
  | store (m : Mp) (c : Col) (i e : Exp)
  | seq (a b : T)
  | ite (m : Mp) (c : Cnd) (a b : T)
  /-- `e`: its text shows that it ends. -/
  | loop (m : Mp) (c : Cnd) (e : Bool) (s : T)
  | call (m : Mp) (x : Nat) (f : Fn) (as : List Exp)
  | inl (m : Mp) (x : Nat) (f : Fn) (as : List Exp) (m' : Mp) (s : T)
  | live (l : Nat) (s : T)
  | zero (z : Nat) (s : T)
deriving Inhabited

def T.bare : T → T | .live _ s => s | s => s

partial def expand (P : Fn → Stmt) (h : List (List Fn)) (m : Mp) : Stmt → StateM Nat T
  | .skip => return .skip
  | .refuse => return .refuse
  | .set x e => return .set m x e
  | .store c i e => return .store m c i e
  | .seq a b => return .seq (← expand P h m a) (← expand P h m b)
  | .ite c a b => return .ite m c (← expand P h m a) (← expand P h m b)
  | .loop c a => return .loop m c (R.ends c a) (← expand P h m a)
  | .call x f as => do
    match h with
    | fs :: h =>
      if fs.contains f then
        let n ← get
        let w := max as.length (locals (P f))
        set (n + w)
        let m' : Mp := ((rng w).map fun j => match as[j]? with
          | some (.var y) => if (P f).changes j then some (n + j) else m[y]!
          | some (.lit _) => if (P f).changes j then some (n + j) else none
          | _ => some (n + j)).toArray
        return .inl m x f as m' (← expand P h m' (P f))
      else return .call m x f as
    | [] => return .call m x f as

partial def lv : T → Nat → Nat
  | .skip, o => o
  | .refuse, _ => 0
  | .set m x e, o => if o &&& bit m x ≠ 0 then without o (bit m x) ||| vars m e else o
  | .store m _ i e, o => o ||| vars m i ||| vars m e
  | .seq s t, o => lv s (lv t o)
  | .ite m c s t, o => cvars m c ||| lv s o ||| lv t o
  | .loop m c _ s, o =>
    let rec fix (a : Nat) : Nat := let b := a ||| lv s a; if b = a then a else fix b
    fix (cvars m c ||| o)
  | .live l _, _ => l
  | .zero z s, o => without (lv s o) z
  | .call m x _ as, o => as.foldl (fun a e => a ||| vars m e) (without o (bit m x))
  | .inl m x _ as m' s, o =>
    let l := lv s (inner m x m' o)
    (params as m').foldl (fun a (j, e) => if l &&& bit m' j ≠ 0 && !same m m' j e then without a (bit m' j) ||| vars m e else a)
      (((rng m'.size).drop as.length).foldl (fun a j => without a (bit m' j)) l)
where
  same (m m' : Mp) (j : Nat) : Exp → Bool | .var y => m'[j]! = m[y]! | _ => false
  inner (m : Mp) (x : Nat) (m' : Mp) (o : Nat) : Nat := without o (bit m x) ||| (if o &&& bit m x ≠ 0 then bit m' 0 else 0)
  params (as : List Exp) (_ : Mp) : List (Nat × Exp) := (rng as.length).zip as

def falls : T → Bool
  | .live _ s | .zero _ s => falls s
  | .refuse => false
  | .seq s t => falls s && falls t
  | .ite _ _ s t => falls s || falls t
  | .inl _ _ _ _ _ s => falls s
  | _ => true

partial def allVars : T → Nat
  | .live _ s => allVars s
  | .zero z s => z ||| allVars s
  | .skip | .refuse => 0
  | .set m x e => vars m e ||| bit m x
  | .store m _ i e => vars m i ||| vars m e
  | .seq s t => allVars s ||| allVars t
  | .ite m c s t => cvars m c ||| allVars s ||| allVars t
  | .loop m c _ s => cvars m c ||| allVars s
  | .call m x _ as => as.foldl (fun a e => a ||| vars m e) (bit m x)
  | .inl m x _ as _ s => as.foldl (fun a e => a ||| vars m e) (bit m x) ||| allVars s

partial def sink (z : Nat) (t : T) (o : Nat) : T :=
  let l := lv t o
  let z := z &&& l
  if z = 0 then t else
  match t with
  | .live _ (.seq a b) =>
    let lb := lv b o
    let i := z &&& allVars a
    let now := i &&& lb
    put now (without l z) (.seq (sink (without i now) a lb) (sink (without z i) b o))
  | .live _ (.ite m c a b) =>
    let now := z &&& cvars m c
    let z := without z now
    put now (without l z) (.ite m c (sink z a o) (sink z b o))
  | t => .live (without l z) (.zero z t)
where
  put (now l : Nat) (s : T) : T := if now = 0 then .live l s else .live (without l now) (.zero now (.live l s))

def zeros : T → Nat
  | .live _ s | .loop _ _ _ s | .inl _ _ _ _ _ s => zeros s
  | .zero z s => z ||| zeros s
  | .seq s t | .ite _ _ s t => zeros s ||| zeros t
  | _ => 0

partial def ann : T → Nat → T
  | .seq s t, o => let t := ann t o; let s := ann s (lv t o); .live (lv s (lv t o)) (.seq s t)
  | .ite m c s t, o => let s := ann s o; let t := ann t o; .live (cvars m c ||| lv s o ||| lv t o) (.ite m c s t)
  | .loop m c e s, o => let l := lv (.loop m c e s) o; .live l (.loop m c e (ann s l))
  | .inl m x f as m' s, o =>
    let o' := lv.inner m x m' o
    let s := ann s o'
    let own := ((rng m'.size).drop as.length).foldl (fun a j => a ||| bit m' j) 0
    let t := .inl m x f as m' (sink own s o'); .live (lv t o) t
  | t, _ => t

def calls : T → Bool
  | .live _ s | .zero _ s => calls s
  | .call .. => true
  | .seq s t | .ite _ _ s t => calls s || calls t
  | .loop _ _ _ s | .inl _ _ _ _ _ s => calls s
  | _ => false

inductive Home
  | r (a : Gpr)
  | s (k : Nat)
deriving Repr, Inhabited, DecidableEq

def argRegs : List Gpr := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .r10, .r11]
def saved : List Gpr := [.rbx, .rbp, .r12, .r13, .r14, .r15]
def volatile : List Gpr := [.rcx, .rdx, .rsi, .rdi, .r8, .r9]
def forLocals : Nat → List Gpr
  | 0 => volatile ++ [.r11]
  | n + 1 => volatile.drop n
def scratch : List Gpr := [.rax, .r10, .r11]

structure Use where
  clash : Array Nat
  cross : Nat := 0
  weight : Array Nat
  aff : List (Nat × Gpr × Nat) := []
  pair : List (Nat × Nat × Nat) := []

abbrev U := StateM Use
def use (m w : Nat) : U Unit := modify fun u => { u with weight := (bits m).foldl (fun a x => a.modify x (· + w)) u.weight }
def defn (m o w : Nat) : U Unit := do
  use m w
  for x in bits m do
    modify fun u => { u with clash := (bits (without o (1 <<< x))).foldl (fun a y => (a.modify y (· ||| 1 <<< x)).modify x (· ||| 1 <<< y)) u.clash }

def pairs (m m' : Mp) (x y w : Nat) : U Unit :=
  match m[x]!, m'[y]! with
  | some a, some b => if a = b then pure () else modify fun u => { u with pair := (a, b, w) :: (b, a, w) :: u.pair }
  | _, _ => pure ()

partial def scan (w : Nat) : T → Nat → U Unit
  | .skip, _ | .refuse, _ => pure ()
  | .live l (.loop m c _ s), _ => do use (cvars m c) (8 * w); scan (8 * w) s l
  | .live _ s, o => scan w s o
  | .zero z s, o => do defn z (lv s o) 0; scan w s o
  | .set m x e, o => if o &&& bit m x ≠ 0 then do
      use (vars m e) w; defn (bit m x) o w
      if let .var y := e then pairs m m x y w
    else pure ()
  | .store m _ i e, _ => use (vars m i ||| vars m e) w
  | .seq s t, o => do scan w s (lv t o); scan w t o
  | .ite m c s t, o => do
    use (cvars m c) w
    let w := if falls s && falls t then (w + 1) / 2 else w
    scan (if falls s then w else 0) s o
    scan (if falls t then w else 0) t o
  | .loop m c e s, o => do use (cvars m c) (8 * w); scan (8 * w) s (lv (.loop m c e s) o)
  | .call m x _ as, o => do
    for a in as do use (vars m a) w
    for (r, a) in argRegs.zip as do
      if let .var y := a then if let some g := m[y]! then modify fun u => { u with aff := (g, r, w) :: u.aff }
    defn (bit m x) o w
    modify fun u => { u with cross := u.cross ||| without o (bit m x) }
  | .inl m x _ as m' s, o => do
    let o' := lv.inner m x m' o
    let l := lv s o'
    for (j, a) in lv.params as m' do
      if l &&& bit m' j ≠ 0 && !lv.same m m' j a then
        use (vars m a) w; defn (bit m' j) l w
        if let .var y := a then pairs m m' y j w
    for j in (rng m'.size).drop as.length do if l &&& bit m' j ≠ 0 then defn (bit m' j) l w
    scan w s o'
    defn (bit m x) o w
    pairs m m' x 0 w

def once : Nat := 64

/-- Homes, registers to save, number of slots. `wrap`: registers are saved around calls. -/
def alloc (few : Nat) (wrap : Bool) (n total : Nat) (s : T) (out : Nat) : Array Home × List Gpr × Nat := Id.run do
  let i0 := lv s out
  let u := ((do defn i0 i0 0; scan once s out) : U Unit).run
    { clash := Array.replicate total 0, weight := Array.replicate total 0 } |>.2
  let mut home : Array (Option Home) := Array.replicate total none
  let mut sv : List Gpr := []
  let mut slots := 0
  let xs := (bits (allVars s ||| i0)).mergeSort fun a b => u.weight[a]! ≥ u.weight[b]!
  for x in xs do
    let bad := (bits u.clash[x]!).filterMap fun y => home[y]!
    let aff := (u.aff.filter (·.1 = x)).map (·.2) ++ (if x < n then [(argRegs[x]!, once)] else []) ++
      u.pair.filterMap fun (a, b, w) => if a = x then match home[b]! with | some (.r r) => some (r, w) | _ => none else none
    let par := (rng n).filter fun y => y ≠ x && u.clash[x]!.testBit y && home[y]!.isNone
    let sum (r : Gpr) : Nat := aff.foldl (fun a p => if p.1 = r then a + p.2 else a) (if par.any (argRegs[·]! = r) then 0 else once)
    let own := ((aff.map (·.1)).eraseDups.filter fun r => !scratch.contains r && sum r ≥ once).mergeSort fun a b => sum a ≥ sum b
    let volatile := (forLocals few).mergeSort fun a b => sum a ≥ once || sum b < once
    let old := own.filter fun r => saved.contains r
    let own := own.filter fun r => !saved.contains r
    let news := saved.filter (!sv.contains ·)
    let own := own.filter (volatile.contains ·)
    let c := if wrap then own ++ volatile ++ sv ++ news else
      (if u.cross.testBit x then [] else own ++ volatile) ++ old ++ sv ++
      (if u.weight[x]! > 2 * once then news else [])
    match c.find? fun r => !bad.contains (.r r) with
    | some r =>
      home := home.set! x (some (.r r))
      if saved.contains r && !sv.contains r then sv := sv ++ [r]
    | none =>
      let k := ((rng (slots + 1)).find? fun k => !bad.contains (.s k)).getD slots
      home := home.set! x (some (.s k)); slots := max slots (k + 1)
  let m := sv.length
  return (home.map fun | some (.s k) => .s (k + m + 1) | some h => h | none => .s 0, sv, slots)

inductive Term
  | open
  | jmp (l : Nat)
  | br (c : CC) (t f : Nat)
  | ret
  | tail (f : Nat)
  | stop
  | quit
deriving Repr, Inhabited

structure Blk where
  ins : Array I := #[]
  term : Term := .open
deriving Inhabited

structure S where
  blks : Array Blk := #[{}]
  ord : Array Nat := #[0]
  cold : Array Nat := #[]
  isCold : Bool := false
  cur : Nat := 0
  st : St
  pend : Array (List Val) := #[]
  lock : List Gpr := []
  pins : List Gpr := []
  live : Nat := 0
  k : Nat := 0
  mps : List Mp
  zs : Nat := 0

structure Env where
  D : Prg
  home : Array Home
  sv : List Gpr
  few : Nat := 0
  rank : Nat := 0

abbrev M := ReaderT Env (StateT S (Except String))

def fail {α : Type} (s : String) : M α := throw s

def say (f : Facts) : String := toString (repr f)

def app (c : I) : M Unit := modify fun s => { s with blks := s.blks.modify s.cur fun b => { b with ins := b.ins.push c } }

def emit (c : I) (hs : List Val := []) : M Unit := do
  let s ← get
  match step (← read).D.L (fun _ => some c) hs s.st with
  | some st => app c; modify fun s => { s with st, pend := s.pend.push hs }
  | none => fail s!"step {repr c} {repr hs} dep {s.st.dep}\n{say s.st.fs}"

def act (t : Stmt) (c : Option I) (h : H := .leaf) : M Unit := do
  match chk { (← read).D with code := fun _ => c } 0 1 (← get).k t h (← get).st with
  | some [st] =>
    if let some c := c then app c
    modify fun s => { s with st }
  | _ => fail s!"act {repr c}\n{say (← get).st.fs}"

def label : M Nat := modifyGet fun s => (s.blks.size, { s with blks := s.blks.push {} })

def close (t : Term) : M Unit := do
  let s ← get
  if let .open := s.blks[s.cur]!.term then
    set { s with blks := s.blks.modify s.cur fun b => { b with term := t } }
  else fail "closed twice"

def openB (l : Nat) (st : St) : M Unit := modify fun s =>
  let s := { s with cur := l, st, pend := #[] }
  if s.isCold then { s with cold := s.cold.push l } else { s with ord := s.ord.push l }

def flush : M (List (List Val)) := modifyGet fun s => (s.pend.toList, { s with pend := #[] })
def wrap (l : List (List Val)) (h : H) : H := l.foldr .i h
def wrapC (l : List (List Val)) (h : HC) : HC := l.foldr .i h

def facts : M Facts := return (← get).st.fs
def lockR (a : Gpr) : M Unit := modify fun s => { s with lock := a :: s.lock }

def inRegK (k : Nat) (fs : Facts) (e : Exp) : Option Gpr :=
  fs.findSome? fun | .at (.r a) (.e v e') => if v = k && e' = e then some a else none | _ => none
def inSlotK (k : Nat) (fs : Facts) (e : Exp) : Option Nat :=
  fs.findSome? fun | .at (.s j) (.e v e') => if v = k && e' = e then some j else none | _ => none

def homesOf (m : Nat) : M (List Gpr) := do
  let h := (← read).home
  return (bits m).filterMap fun x => match h[x]! with | .r a => some a | _ => none

def busy : M (List Gpr) := do
  let s ← get
  return s.lock ++ s.pins ++ (← homesOf s.live)

def full : String := "no register left"
def tmp : M Gpr := do
  let b ← busy
  let fs ← facts
  let pool := (([.rax, .r10, .r11, .rcx, .rdx, .rsi, .rdi, .r8, .r9] : List Gpr) ++ (← read).sv).filter (!b.contains ·)
  let cost (a : Gpr) : Nat :=
    let on := fs.filter (Fact.on (.r a))
    let c := if on.isEmpty then 0 else if on.any fun | .at _ (.e _ (.lit n)) => n ≥ 2 ^ 31 | _ => false then 2 else 1
    c * 1000 - (fs.findIdx (Fact.on (.r a)))
  let cost (a : Gpr) : Nat := cost a + (if (fs.any (Fact.on (.r a))) then 1000 else 0)
  match pool with
  | [] => let s ← get; fail s!"{full}: locked {repr s.lock}, constants {repr s.pins}, locals {repr (← homesOf s.live)}, facts {say (← facts)}"
  | a :: as => return as.foldl (fun a b => if cost b < cost a then b else a) a

def slotO (k : Nat) : M Opd := return .sl ((← get).st.dep - 8 * k)

def simple (e : Exp) : M Bool := do
  let k := (← get).k
  let fs ← facts
  return (inRegK k fs e).isSome || (cst fs k e).isSome || (inSlotK k fs e).isSome

def big (n : Nat) : Bool := n ≥ 2 ^ 31

def base (n : Nat) : M (Gpr × Nat) := do
  let k := (← get).k
  let f := (← facts).findSome? fun
    | .at (.r a) (.e _ (.lit B)) => if B ≤ n && n - B < 2 ^ 31 && big B then some (a, n - B) else none
    | _ => none
  match f with
  | some (a, d) => lockR a; return (a, d)
  | none => let a ← tmp; lockR a; emit (.big a n) [.e k (.lit n)]; return (a, 0)

def before {α : Type} (d : Gpr) (x : M α) : M α := do
  modify fun s => { s with lock := s.lock.filter (· ≠ d) }
  let a ← x
  lockR d; return a

def half? (fs : Facts) (k : Nat) (e : Exp) : Option (Col × Exp) :=
  if (inRegK k fs e).isSome then none else match e with
  | .low 32 (.load c i) | .shr 32 (.load c i) => if wd c = 64 && (inRegK k fs (.load c i)).isNone then some (c, i) else none
  | _ => none

def mentions (d : Gpr) : Opd → Bool
  | .r a => a = d
  | .m a => a.b = d || (match a.x with | some (x, _) => x = d | none => false)
  | _ => false

mutual
partial def reg (e : Exp) : M Gpr := do
  let k := (← get).k
  if let some a := inRegK k (← facts) e then lockR a; return a
  let l := (← get).lock
  let d ← tmp; lockR d; into d e
  modify ({ · with lock := d :: l }); return d

partial def opnd (e : Exp) : M Opd := do
  let k := (← get).k
  let fs ← facts
  if let some a := inRegK k fs e then lockR a; return .r a
  if let some n := cst fs k e then if !big n then return .i n
  if let some k := inSlotK k fs e then return ← slotO k
  if let .load c i := e then if wd c = 64 then return .m (← addr c i)
  if let .text 8 i := e then return .m (← addr .tx i)
  return .r (← reg e)

partial def idx (i : Exp) : M Gpr := do
  let k := (← get).k
  let fs ← facts
  if let some a := inRegK k fs (.low 32 i) then lockR a; return a
  if bd fs k i 32 then return ← reg i
  let l := (← get).lock
  let d ← tmp; lockR d
  into d (.low 32 i)
  modify ({ · with lock := d :: l }); return d

partial def addr (c : Col) (i : Exp) : M Ad := do
  let L := (← read).D.L
  if let .lit n := i then let (b, d) ← base (L.pl c n); return ⟨b, none, d⟩
  let s := L.step c
  let (x, w) ← if s ≤ 8 then pure (← idx i, if s = 4 then 32 else if s = 8 then 64 else 8) else pure (← twice i, 64)
  let (b, d) ← base (L.base c)
  return ⟨b, some (x, w), d⟩

partial def twice (i : Exp) : M Gpr := do
  let k := (← get).k
  if let some a := (← facts).findSome? fun | .at (.r a) (.sc 1 v i') => if v = k && i' = i then some a else none | _ => none then
    lockR a; return a
  let l := (← get).lock
  let x ← idx i
  let d ← tmp
  emit (.lea d ⟨x, some (x, 8), 0⟩) [.sc 1 k i]
  modify ({ · with lock := d :: l }); return d

/-- `d := e`; `d` is written last, or first where nothing else needs it. -/
partial def into (d : Gpr) (e : Exp) : M Unit := do
  let l := (← get).lock
  into1 d e
  modify ({ · with lock := l })

partial def into1 (d : Gpr) (e : Exp) : M Unit := do
  let k := (← get).k
  let fs ← facts
  if has fs (.r d) (.e k e) then return
  if let some a := inRegK k fs e then return ← emit (.mov 64 d (.r a))
  if let some n := cst fs k e then
    if big n then return ← emit (.big d n) [.e k (.lit n)]
    if let .lit _ := e then return ← emit (.mov 32 d (.i n)) [.e k e]
    return ← emit (.mov 64 d (.i n))
  if let some k := inSlotK k fs e then return ← emit (.mov 64 d (← slotO k))
  let one := [Val.e k e]
  match e with
  | .load c i => let a ← before d (addr c i); emit (if wd c = 8 then .zx d a else .mov (wd c) d (.m a)) one
  | .text k i =>
    if k = 4 then emit (.mov 32 d (.m (← before d (addr .tx i)))) one
    else if k = 8 then emit (.mov 64 d (.m (← before d (addr .tx i)))) one
    else
      let m := .lit (2 ^ (8 * k) - 1)
      let o ← if k < 4 then pure (.i (2 ^ (8 * k) - 1)) else .r <$> reg m
      into d (.text 8 i); emit (.bin .and d o) one
  | .shl 0 a => emit (.mov 64 d (.r (← before d (reg a)))) one
  | .shl k a => into d a; emit (.shi true d k) one
  | .shr 0 a => emit (.mov 64 d (.r (← before d (reg a)))) one
  | .shr k a =>
    if let some (c, i) := half? fs (← get).k e then
      let a ← before d (addr c i); return ← emit (.mov 32 d (.m { a with d := a.d + 4 })) one
    into d a; emit (.shi false d k) one
  | .low k a =>
    if k = 32 then
      if let some (c, i) := half? fs (← get).k e then return ← emit (.mov 32 d (.m (← before d (addr c i)))) one
      if (inRegK (← get).k fs a).isNone then
        match a with
        | .add (.add x y) (.lit n) =>
          if !big n && (inRegK (← get).k fs (.add x y)).isNone then
            let (x, y) ← before d (return (← reg x, ← reg y)); return ← emit (.lea4 d ⟨x, some (y, 8), n⟩) one
          else if !big n then return ← emit (.lea4 d ⟨← before d (reg (.add x y)), none, n⟩) one
        | .add x (.lit n) => if !big n then return ← emit (.lea4 d ⟨← before d (reg x), none, n⟩) one
        | .sub x (.lit n) => if 0 < n && !big n then return ← emit (.lea4 d ⟨← before d (reg x), none, 2 ^ 64 - n⟩) one
        | .add x y => let (x, y) ← before d (return (← reg x, ← reg y)); return ← emit (.lea4 d ⟨x, some (y, 8), 0⟩) one
        | _ => pure ()
      if (← simple a) || (match a with | .load .. => false | _ => true) then emit (.mov 32 d (.r (← before d (reg a)))) one
      else into d a; emit (.mov 32 d (.r d)) one
    else if k < 32 then into d a; emit (.bin .and d (.i (2 ^ k - 1))) one
    else let t ← reg (.lit (2 ^ k - 1)); into d a; emit (.bin .and d (.r t)) one
  | .add a b =>
    let sum (a b : Exp) : M Bool := do
      let fs ← facts
      match inRegK k fs a, b with
      | some r, .lit n => if r ≠ d && !big n then emit (.lea d ⟨r, none, n⟩) one; return true else return false
      | some r, b => match inRegK k fs b with
        | some q => if r ≠ d && q ≠ d then emit (.lea d ⟨r, some (q, 8), 0⟩) one; return true else return false
        | none => return false
      | _, _ => return false
    if ← sum a b then return
    bin2 d .add true a b one
  | .sub a b =>
    if let .lit n := b then if let some r := inRegK k fs a then if r ≠ d && 0 < n && !big n then
      return ← emit (.lea d ⟨r, none, 2 ^ 64 - n⟩) one
    bin2 d .sub false a b one
  | .and a b => bin2 d .and true a b one
  | .xor a b => bin2 d .xor true a b one
  | .or a b => bin2 d .or true a b one
  | .mul a b => bin2 d .mul true a b one
  | .ctz a => emit (.tz d (← before d (reg a))) one
  | .pop a => emit (.cnt d (← before d (reg a))) one
  | .drop a =>
    let r ← reg a
    let t ← if r = d then tmp else pure d
    lockR t; into t (.sub a (.lit 1))
    if t = d then emit (.bin .and d (.r r)) one else emit (.bin .and d (.r t)) one
  | .shrv a b => let (x, y) ← before d (return (← reg a, ← reg b)); emit (.shx false d x y) one
  | .shlv a b => let (x, y) ← before d (return (← reg a, ← reg b)); emit (.shx true d x y) one
  | _ => fail s!"no rule for {repr e}\n{say fs}"

partial def bin2 (d : Gpr) (f : Bin) (comm : Bool) (a b : Exp) (hs : List Val) : M Unit := do
  let k := (← get).k
  let fs ← facts
  let swap := comm && (inRegK k fs b = some d || ((← simple a) && !(← simple b) && inRegK k fs a ≠ some d))
  let (a, b) := if swap then (b, a) else (a, b)
  let o ← opnd b
  if mentions d o && !has fs (.r d) (.e k a) then
    let t ← tmp; lockR t; into t a; emit (.bin f t o) hs; emit (.mov 64 d (.r t))
  else into d a; emit (.bin f d o) hs
end

partial def pmove (l : List (Home × Exp)) (fuel : Nat := 40) : M Unit := do
  if fuel = 0 then fail s!"moves {repr l}\n{say (← get).st.fs}"
  let k := (← get).k
  let fs ← facts
  let pl : Home → Pl := fun | .r a => .r a | .s k => .s k
  let rest := l.filter fun (h, e) => !has fs (pl h) (.e k e)
  if rest.isEmpty then return
  let elsewhere (p : Pl) (e : Exp) : Bool := (cst fs k e).isSome || fs.any fun | .at q (.e v e') => q ≠ p && v = k && e' = e | _ => false
  let ok := rest.find? fun (h, _) => l.all fun (h', e') => h' = h || elsewhere (pl h) e'
  modify fun s => { s with lock := (l.filterMap fun (_, e) => inRegK k fs e) ++ l.filterMap fun (h, _) => match h with | .r a => some a | _ => none }
  match ok with
  | some (.r a, e) => into a e
  | some (.s k, e) => let r ← reg e; emit (.st 64 (← slotO k) (.r r))
  | none => match rest with
    | (_, e) :: _ => let t ← tmp; emit (.mov 64 t (← opnd e))
    | [] => pure ()
  pmove l (fuel - 1)

/-- Opens a block for all the states; every state has a label of its own or shares it with states that hold at the same time. -/
def join (live : Nat) (sts : List St) : M St := do
  let s ← get
  let l ← label
  for m in (sts.map (·.i)).eraseDups do openB m sts.head!; close (.jmp l)
  let J := meet live sts s l
  openB l J; return J
where meet (live : Nat) (sts : List St) (s : S) (l : Nat) : St :=
  match sts with
  | [] => ⟨l, 0, []⟩
  | a :: as =>
    let ent (st : St) : Fact → Bool | .at p x => has st.fs p x | f => st.fs.contains f
    let ok (v : Nat) (e : Exp) : Bool := v ≤ s.k && vars s.mps[v]! e ||| live ||| s.zs = live ||| s.zs
    ⟨l, a.dep, a.fs.filter fun f => f.test ok && as.all (ent · f)⟩

def level : M Mp := do let s ← get; return s.mps[s.k]!

def reset (live : Nat) : M Unit := modify fun s => { s with lock := [], live }

def compare (eq : Bool) (a b : Exp) : M (I × Bool) := do
  let k := (← get).k
  let fs ← facts
  let mem (e : Exp) : Bool := (match e with | .load c _ => wd c = 32 | .text 4 _ => true | _ => (half? fs k e).isSome) && (inRegK k fs e).isNone && (cst fs k e).isNone
  let small (e : Exp) : Bool := bd fs k e 32 && (match cst fs k e with | some n => !big n | none => true)
  let slot (e : Exp) : Bool := (inRegK k fs e).isNone && (inSlotK k fs e).isSome
  if eq && b = .lit 0 && !mem a then
    if let some r := inRegK k fs a then return (.test r (.r r), true)
    if let .low j x := a then if j < 32 then let r ← reg x; return (.test r (.i (2 ^ j - 1)), true)
    let r ← reg a; return (.test r (.r r), true)
  let bits32 (e : Exp) : Option Opd := match e, cst fs k e with
    | .lit n, _ => if n < 2 ^ 32 then some (.i (if big n then 2 ^ 64 - 2 ^ 32 + n else n)) else none
    | _, some n => if big n then none else some (.i n)
    | e, none => match inRegK k fs e with
      | some r => if bd fs k e 32 then some (.r r) else none
      | none => match e with
        | .low 32 x => (inRegK k fs x).map .r
        | _ => none
  match bits32 a, bits32 b with
  | some p, some q => if !p.imm then return (.cmp 32 p q, true) else if !q.imm then return (.cmp 32 q p, false)
  | _, _ => pure ()
  let small (e : Exp) : Bool := small e || (bits32 e).isSome
  let half (a b : Exp) : M I := do
    let q ← if let some o := bits32 b then do (match o with | .r r => lockR r | _ => pure ()); pure o else if slot b then pure (.r (← reg b)) else if mem b then pure (.r (← reg b)) else opnd b
    match a with
    | .load c i => return .cmp 32 (.m (← addr c i)) q
    | .text _ i => return .cmp 32 (.m (← addr .tx i)) q
    | .low _ (.load c i) => return .cmp 32 (.m (← addr c i)) q
    | .shr _ (.load c i) => let a ← addr c i; return .cmp 32 (.m { a with d := a.d + 4 }) q
    | _ => fail "half"
  if mem a && small b then return (← half a b, true)
  if mem b && small a then return (← half b a, false)
  let p ← opnd a
  let q ← match b with
    | .lit n => if n < 2 ^ 64 && n ≥ 2 ^ 64 - 2 ^ 31 then pure (.i n) else opnd b
    | _ => opnd b
  let isM : Opd → Bool | .m _ | .sl _ => true | _ => false
  if p.imm then return (.cmp 64 q p, false)
  if isM p && isM q then return (.cmp 64 (.r (← reg a)) q, true)
  return (.cmp 64 p q, true)

/-- The outcome of a condition that is known before it is tested. -/
def known (fs : Facts) (k : Nat) : Cnd → Option (HC × Bool)
  | .eq a b => return (.known, (← cst fs k a) = (← cst fs k b))
  | .lt a b => return (.known, (← cst fs k a) < (← cst fs k b))
  | .not c => return let (h, r) := ← known fs k c; (h, !r)
  | .and a b => do
    let (h, r) ← known fs k a
    if r then let (g, r) ← known fs k b; return (.two h [g] [], r) else return (.two h [] [], false)
  | .or a b => do
    let (h, r) ← known fs k a
    if r then return (.two h [] [], true) else let (g, r) ← known fs k b; return (.two h [g] [], r)

/-- The hint, the states where it holds and the states where it fails. -/
partial def genC (live : Nat) (c : Cnd) : M (HC × List St × List St) := do
  let k := (← get).k
  let mp ← level
  reset (live ||| cvars mp c)
  match c with
  | .not c => let (h, x, y) ← genC live c; return (h, y, x)
  | .and a b =>
    let (h, x, y) ← genC (live ||| cvars mp b) a
    let (g, j, x', y') ← sub x b
    return (.two h g j, x', y ++ y')
  | .or a b =>
    let (h, x, y) ← genC (live ||| cvars mp b) a
    let (g, j, x', y') ← sub y b
    return (.two h g j, x ++ x', y')
  | .eq a b | .lt a b =>
    let eq := match c with | .eq .. => true | _ => false
    let fs ← facts
    match cst fs k a, cst fs k b with
    | some x, some y =>
      let r : Bool := if eq then x = y else x < y
      let l ← label
      let p ← flush; close (.jmp l)
      let st := { (← get).st with i := l }
      return (wrapC p .known, if r then ([st], []) else ([], [st]))
    | _, _ =>
      let (cmp, d) ← compare eq a b
      jump c cmp (if eq then .e else if d then .b else .a)
where
  jump (c : Cnd) (cmp : I) (cc : CC) : M (HC × List St × List St) := do
    let s ← get
    let t ← label; let f ← label
    match branch (← read).D.L (fun i => if i = 0 then some cmp else some (.jcc cc t)) s.k c { s.st with i := 0 } with
    | some ([x], [y]) =>
      app cmp; let p ← flush; close (.br cc t f)
      return (wrapC p .br, [x], [{ y with i := f }])
    | _ => fail s!"branch {repr c} {repr cmp}\n{say s.st.fs}"
  sub (l : List St) (b : Cnd) : M (List HC × List (St × HC) × List St × List St) := do
    let mp ← level
    match l with
    | [] => return ([], [], [], [])
    | [st] => openB st.i st; let (h, x, y) ← genC live b; return ([h], [], x, y)
    | l => let J ← join (live ||| cvars mp b) l; let (h, x, y) ← genC live b; return ([], [(J, h)], x, y)

def homeOf (m : Mp) (x : Nat) : M (Option Home) := do
  let h := (← read).home
  return m[x]!.map (h[·]!)

/-- One round less is left. -/
def genTick (x : List St) : M (List St) := do
  if (x.map (·.i)).eraseDups.length ≠ x.length then fail "tick"
  x.mapM fun a => do
    openB a.i a
    app (.tick (← read).D.L.tick)
    let go ← label; let q ← label
    close (.br .ae go q)
    let was := (← get).isCold
    modify ({ · with isCold := true }); openB q a; close .quit; modify ({ · with isCold := was })
    return { a with i := go }

inductive Ex
  | here
  | at (sts : List St)

def post (l : List (List Val)) (h : H) : H := if l.isEmpty then h else .post h l

/-- Ends the block that is open. -/
def leave (h : H) (x : Ex) : M (H × List St) := do
  match x with
  | .here =>
    let p ← flush
    let l ← label
    close (.jmp l)
    return (post p h, [{ (← get).st with i := l }])
  | .at sts => return (h, sts)

partial def sizeT : T → Nat
  | .live _ s | .zero _ s | .loop _ _ _ s | .inl _ _ _ _ _ s => sizeT s
  | .seq a b | .ite _ _ a b => sizeT a + sizeT b + 1
  | .skip => 0
  | _ => 1

/-- Up to this size the arms of a test are written once more for the states that know its outcome. -/
def TWICE : Nat := 6

/-- `s` from the states of `x`; states that know the outcome of its first test go on behind the test. -/
partial def enter (live : Nat) (x : Ex) (s : T) (k : M (H × Ex)) : M (G × Ex) := do
  match x with
  | .here => let (h, y) ← k; return (.each [h], y)
  | .at [] => return (.each [], .at [])
  | .at [st] => openB st.i st; let (h, y) ← k; return (.each [h], y)
  | .at sts =>
    let v := (← get).k
    let of (st : St) : Option Bool := match s.bare with | .ite _ c _ _ => (known st.fs v c).map (·.2) | _ => none
    let groups := [some true, some false, none].map (fun o => sts.filter (of · = o)) |>.filter (!·.isEmpty)
    let apart := (groups.map fun g => (g.map (·.i)).eraseDups).flatten
    if groups.length < 2 || apart.eraseDups ≠ apart || (sts.any (of · = none) && sizeT s > TWICE) then
      let J ← join live sts; let (h, y) ← k; return (.join [(J, h)], y)
    let mut js := []
    let mut out := []
    for g in groups do
      let J ← match g with | [st] => openB st.i st; pure st | g => join live g
      let (h, y) ← k
      let (h, z) ← leave h y
      js := js ++ [(J, h)]; out := out ++ z
    return (.join js, .at out)

def leaveG (g : G) (x : Ex) : M (G × List St) := do
  match x, g with
  | .at sts, g => return (g, sts)
  | x, .each [h] => let (h, z) ← leave h x; return (.each [h], z)
  | x, .join [(J, h)] => let (h, z) ← leave h x; return (.join [(J, h)], z)
  | _, _ => fail "leave"

def toHome (x : Nat) (e : Exp) : M Unit := do
  match ← homeOf (← level) x with
  | some (.r d) => lockR d; into d e
  | some (.s k) => let r ← reg e; emit (.st 64 (← slotO k) (.r r))
  | none => pure ()

partial def consts (L : Lay) : T → List Nat
  | .skip | .refuse => []
  | .live _ s | .zero _ s => consts L s
  | .set _ _ e => ex e
  | .store _ c i e => adr c i ++ ex i ++ ex e
  | .seq s t => consts L s ++ consts L t
  | .ite _ c s t => co c ++ (if falls s then consts L s else []) ++ if falls t then consts L t else []
  | .loop _ c _ s => let l := co c ++ consts L s; l ++ l ++ l ++ l
  | .call _ _ _ as => as.flatMap ex
  | .inl _ _ _ as _ s => as.flatMap ex ++ consts L s
where
  adr (c : Col) : Exp → List Nat
    | _ => [L.base c]
  co : Cnd → List Nat
    | .eq a b | .lt a b => ex a ++ ex b
    | .and a b | .or a b => co a ++ co b
    | .not a => co a
  ex : Exp → List Nat
    | .lit n => if big n then [n] else []
    | .var _ => []
    | .load c i => adr c i ++ ex i
    | .low k a => (if k > 32 then [2 ^ k - 1] else []) ++ ex a
    | .text k a => adr .tx a ++ (if 4 < k && k < 8 then [2 ^ (8 * k) - 1] else []) ++ ex a
    | .shl _ a | .shr _ a | .ctz a | .drop a | .pop a => ex a
    | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b => ex a ++ ex b

def pin (t : T) (live : Nat) : M Unit := do
  let e ← read
  let s ← get
  let used := (← homesOf (allVars t ||| live)) ++ s.pins
  let own := e.sv.filter (!used.contains ·)
  let free := if calls t then own else (forLocals (max 1 e.few)).filter (!used.contains ·) ++ own
  let l := consts e.D.L t
  let l := (l.eraseDups.map fun n => (l.count n, n)).mergeSort fun a b => a.1 ≥ b.1
  let l := l.filter fun p => !s.st.fs.any fun | .at (.r a) (.e _ (.lit n)) => n = p.2 && s.pins.contains a | _ => false
  for (r, (_, n)) in free.zip l do
    modify fun s => { s with lock := [r] }
    into r (.lit n)
    modify fun s => { s with pins := r :: s.pins, lock := [] }

def enterFacts (k : Nat) (as : List Exp) (zero : List Nat) (fs : Facts) : Facts :=
  ((rng as.length).zip as).flatMap (fun (j, a) =>
    (fs.filterMap fun | .at p (.e v e) => if v = k && e = a then some (Fact.at p (.e (k + 1) (.var j))) else none | _ => none) ++
    (match cst fs k a with | some n => [.at (.n n) (.e (k + 1) (.var j))] | none => []) ++
    (if bd fs k a 32 then [.lt 32 (k + 1) (.var j)] else [])) |>.append (zero.map fun j => .at (.n 0) (.e (k + 1) (.var j)))

def inside (as : List Exp) (m' : Mp) (s : T) (o' : Nat) (body : M (H × Ex)) (x : Nat) : M (H × Ex) := do
  let k := (← get).k
  let l := lv s o'
  let late := zeros s
  let zero := (rng m'.size).filter fun j => as.length ≤ j && (l ||| late) &&& bit m' j ≠ 0
  let new := enterFacts k as zero (← get).st.fs
  let p ← flush
  modify fun s => { s with st := { s.st with fs := new ++ s.st.fs.filter (Fact.test fun v _ => v ≤ k) }, k := k + 1, mps := s.mps.take (k + 1) ++ [m'], zs := s.zs ||| late }
  let zero := zero.filter fun j => l &&& bit m' j ≠ 0
  if zero ≠ [] then
    reset l
    pmove (← zero.filterMapM fun j => do return (← homeOf m' j).map (·, .var j))
  let (h, y) ← body
  let out (st : St) : St := { st with fs := setF k x (k + 1) (.var 0) st.fs }
  modify fun s => { s with k, st := out s.st }
  return (wrap p (.inl new h), match y with | .here => .here | .at sts => .at (sts.map out))

def moves (l : List (Home × Exp)) : M Unit := do
  let k := (← get).k
  let es := l.map (·.2)
  let m ← level
  let need := es.foldl (fun a e => a ||| vars m e) 0
  let free (j : Nat) (fs : Facts) : Bool := !fs.any fun | .at (.s i) (.e v e) => i = j && v = k && vars m e &&& need ≠ 0 | _ => false
  let mut later := #[]
  for (r, e) in l do
    if let .s j := r then
      if free j (← facts) then
        let lock := (← get).lock
        emit (.st 64 (← slotO j) (.r (← reg e)))
        modify ({ · with lock })
        continue
    later := later.push (r, e)
    if !(← simple e) then
      let d ← match r with
        | .r r => if (← busy).contains r || (← facts).any (fun | .at (.r a) (.e v e') => a = r && v = k && es.contains e' | _ => false) then tmp else pure r
        | .s _ => tmp
      lockR d; into d e
  pmove later.toList

def params (m : Mp) (as : List Exp) (m' : Mp) (l : Nat) : M Unit := do
  moves (← (lv.params as m').filterMapM fun (j, a) => do
    if l &&& bit m' j ≠ 0 && !lv.same m m' j a then return (← homeOf m' j).map (·, a) else return none)

def settle (z : Nat) : M Unit := do
  let m ← level
  pmove (← ((rng m.size).filter fun j => z &&& bit m j ≠ 0).filterMapM fun j => do return (← homeOf m j).map (·, .var j))

partial def genS (t : T) (out : Nat) : M (H × Ex) := do
  let live := lv t out
  reset live
  match t.bare with
  | .skip => return (wrap (← flush) .leaf, .here)
  | .refuse => let p ← flush; close .stop; return (wrap p .leaf, .at [])
  | .live _ s => genS s out
  | .zero z s => settle z; genS s out
  | .set m x e =>
    if out &&& bit m x ≠ 0 then toHome x e
    let p ← flush; act (.set x e) none; return (wrap p .leaf, .here)
  | .store _ c i e =>
    let o ← match cst (← facts) (← get).k e with
      | some n => if big n || n ≥ 2 ^ ((wd c) - 1) then .r <$> reg e else pure (.i n)
      | none => .r <$> reg e
    let a ← addr c i
    let p ← flush; act (.store c i e) (some (.st (wd c) (.m a) o)); return (wrap p .leaf, .here)
  | .seq a b =>
    let (h, x) ← genS a (lv b out)
    let (g, y) ← enter (lv b out) x b (genS b out)
    return (.seq h g, y)
  | .ite _ c a b =>
    let (h, x, y) ← genC (lv a out ||| lv b out) c
    let arm (sts : List St) (s : T) : M (G × Ex) := enter (lv s out) (.at sts) s (genS s out)
    let cold {α : Type} (k : M α) : M α := do
      let was := (← get).isCold
      modify ({ · with isCold := true }); let r ← k; modify ({ · with isCold := was }); return r
    if !falls b then
      let (g', _) ← cold (arm y b); let (g, z) ← arm x a; return (.ite h g g', z)
    if !falls a then
      let (g, _) ← cold (arm x a); let (g', z) ← arm y b; return (.ite h g g', z)
    let first : M (G × List St) := do let (g, z) ← arm x a; leaveG g z
    let (g, z) ← if c matches .not (.not _) then cold first else first
    let (g', z') ← arm y b; let (g', z') ← leaveG g' z'
    return (.ite h g g', .at (z ++ z'))
  | .loop _ c e s =>
    let pins := (← get).pins
    pin t live
    let p ← flush
    let l ← label
    close (.jmp l)
    let S0 ← get
    let keep : Fact → Bool
      | .at _ (.e _ (.var _)) | .at _ (.e _ (.lit _)) | .at _ (.old _) | .lt _ _ (.var _) | .nz _ (.var _) => true
      | _ => false
    let E := { S0.st with i := l }
    let J ← if e then join live [E] else pure (join.meet live [E] S0 (← label))
    let head := J.i
    modify fun s => { s with ord := s.ord.filter (· ≠ head), cold := s.cold.filter (· ≠ head) }
    let S0 ← get
    -- without a tick on the way in: a test before the loop and one at its end
    let rec go (n : Nat) (J : St) : M (H × Ex) := do
      let (inv, x0, y0) ← if e then pure ([], [], []) else do
        openB l E; let (hc, x, y) ← genC live c; pure ([(E, hc, false)], x, y)
      let ord := (← get).ord
      modify ({ · with ord := #[] })
      openB head J
      let (hc, x, y) ← genC live c
      let x ← if e then pure x else genTick x
      let o1 := (← get).ord
      modify ({ · with ord := #[] })
      let (g, z) ← enter (lv s live) (.at (x0 ++ x)) s (genS s live)
      let (g, z) ← leaveG g z
      let k := S0.k
      let ends (a : St) : Bool := (known a.fs k c).any (!·.2) && (z.filter (·.i = a.i)).length = 1
      let (outs, z) := (z.filter ends, z.filter (!ends ·))
      let bad := z.any fun a => !({ a with i := head } : St).le J
      if !bad then
        for a in z do
          if (← get).blks[a.i]!.term matches .open then openB a.i a; close (.jmp head)
        modify fun s => { s with ord := ord ++ s.ord ++ o1, pins }
        let more := outs.map fun a => (a, ((known a.fs k c).map (·.1)).getD .known, !e)
        return (wrap p (.loop (inv ++ (J, hc, !e) :: more) g), .at (y0 ++ y ++ outs))
      match n with
      | 0 => fail "loop"
      | n + 1 =>
        let J' := { J with fs := J.fs.filter fun f => z.all fun a => match f with | .at p x => has a.fs p x | f => a.fs.contains f }
        set S0
        go n J'
    go 20 { J with fs := J.fs.filter keep }
  | .call m x f as =>
    let over := (← homesOf (without out (bit m x))).filter (!saved.contains ·)
    for r in over do emit (.push r)
    moves (argRegs.zip as |>.map fun (r, e) => (.r r, e))
    let some F := (← read).D.fn f | fail s!"no function {repr f}"
    let p ← flush
    act (.call x f as) (some (.call F.entry)) .call
    modify fun s => { s with live := out, lock := [] }
    if out &&& bit m x ≠ 0 then toHome x (.var x)
    for r in over.reverse do emit (.pop r)
    return (wrap p .call, .here)
  | .inl m x _ as m' s =>
    let o' := lv.inner m x m' out
    params m as m' (lv s o')
    let (h, y) ← inside as m' s o' (genS s o') x
    if out &&& bit m x = 0 then return (h, y)
    match y with
    | .at [] => return (h, y)
    | .here => pure ()
    | .at [st] => openB st.i st
    | .at sts =>
      let l := (← join out sts).i
      reset out
      toHome x (.var x)
      let p ← flush
      let e ← label
      let code := (← get).blks[l]!.ins
      close (.jmp e)
      let sts ← sts.mapM fun st => do
        match stps (← read).D.L (code[·]?) p { st with i := 0 } with
        | some a => return { a with i := e }
        | none => fail "replay"
      return (post p h, .at sts)
    reset out
    toHome x (.var x)
    return (post (← flush) h, .here)

def restore : M Unit := do
  let sv := (← read).sv
  let d := (← get).st.dep - 8 * sv.length
  if d > 0 then emit (.bin .add .rsp (.i d))
  for r in sv.reverse do emit (.pop r)

def ending : M (List (List Val)) := do
  reset (bit (← level) 0)
  into .rax (.var 0)
  restore
  let p ← flush
  close .ret
  return p

partial def genL (t : T) : M (H × Ex) := do
  let one := bit (← level) 0
  let live := lv t one
  match t.bare with
  | .live _ s => genL s
  | .zero z s => reset live; settle z; genL s
  | .seq a b =>
    let (h, x) ← genS a (lv b one)
    let (g, y) ← enter (lv b one) x b (genL b)
    return (.seq h g, y)
  | .ite _ c a b =>
    reset live
    let (h, x, y) ← genC (lv a one ||| lv b one) c
    let arm (sts : List St) (s : T) : M (G × Ex) := do
      let was := (← get).isCold
      modify ({ · with isCold := was || !falls s }); let r ← enter (lv s one) (.at sts) s (genL s); modify ({ · with isCold := was }); return r
    let (g, _) ← arm x a; let (g', _) ← arm y b
    return (.ite h g g', .at [])
  | .inl m 0 _ as m' s =>
    reset live
    let o' := bit m' 0
    params m as m' (lv s o')
    inside as m' s o' (genL s) 0
  | .call _ 0 f as =>
    let D := (← read).D
    let some F := D.fn f | fail s!"no function {repr f}"
    if (← read).rank ≤ F.rank then return ← plain one
    reset live
    moves (argRegs.zip as |>.map fun (r, e) => (.r r, e))
    restore
    let p ← flush
    match chk { D with code := fun i => some (if i = 2 then .jmp F.entry else .ret) } (← read).rank 1 (← get).k (.call 0 f as) .tail { (← get).st with i := 2 } with
    | some _ => close (.tail F.entry); return (wrap p .tail, .at [])
    | none => fail s!"tail {repr f}\n{say (← get).st.fs}"
  | .set m 0 e =>
    reset (vars m e)
    into .rax e
    let p ← flush; act (.set 0 e) none
    let q ← ending
    return (post q (wrap p .leaf), .at [])
  | _ => plain one
where plain (one : Nat) : M (H × Ex) := do
  let (h, x) ← genS t one
  match x with
  | .at [] => return (h, x)
  | .here => pure ()
  | .at [st] => openB st.i st
  | .at sts => discard <| join one sts
  let p ← ending
  return (post p h, .at [])

def genF (t : T) (F : FnI) : M H := do
  let e ← read
  modify ({ · with st := start F, zs := zeros t })
  let i0 := lv t 1
  for r in e.sv do emit (.push r)
  let slots := (e.home.toList.map fun | .s k => k - e.sv.length | _ => 0).foldl max 0
  if slots > 0 then emit (.bin .sub .rsp (.i (8 * slots)))
  reset i0
  pmove ((bits i0).map fun x => (e.home[x]!, .var x))
  return (← genL t).1

def CC.neg : CC → CC
  | .e => .ne | .ne => .e | .b => .ae | .ae => .b | .a => .be | .be => .a

deriving instance Inhabited for FnI

structure Fun where
  f : Fn
  F : FnI
  h : H
  blks : Array Blk
  ord : Array Nat

def tail (nx : Option Nat) : Term → List Term
  | .jmp l => if nx = some l then [] else [.jmp l]
  | .br c t f => if nx = some f then [.br c t f] else if nx = some t then [.br (CC.neg c) f t] else [.br c t f, .jmp f]
  | t => [t]

mutual
partial def mapH (r : Nat → Nat) : H → H
  | .i hs h => .i hs (mapH r h)
  | .leaf => .leaf
  | .seq a g => .seq (mapH r a) (mapG r g)
  | .ite c a b => .ite (mapC r c) (mapG r a) (mapG r b)
  | .loop inv g => .loop (inv.map fun (s, c, t) => ({ s with i := r s.i }, mapC r c, t)) (mapG r g)
  | .call => .call
  | .tail => .tail
  | .inl fs h => .inl fs (mapH r h)
  | .post h l => .post (mapH r h) l
partial def mapG (r : Nat → Nat) : G → G
  | .each l => .each (l.map (mapH r))
  | .join l => .join (l.map fun (s, h) => ({ s with i := r s.i }, mapH r h))
partial def mapC (r : Nat → Nat) : HC → HC
  | .i hs h => .i hs (mapC r h)
  | .two a g j => .two (mapC r a) (g.map (mapC r)) (j.map fun (s, h) => ({ s with i := r s.i }, mapC r h))
  | h => h
end

partial def fwd (bs : Array Blk) (l : Nat) : Nat :=
  let b := bs[l]!
  if b.ins.isEmpty then match b.term with | .jmp m => fwd bs m | _ => l else l

/-- No function begins with a jump: its target comes first. -/
def tidy (x : Fun) : Fun :=
  let f := fwd x.blks
  let ord := if f 0 = 0 then x.ord else #[f 0] ++ x.ord.filter (· ≠ f 0)
  { x with
    blks := x.blks.map fun b => { b with term := match b.term with | .jmp l => .jmp (f l) | .br c l m => .br c (f l) (f m) | t => t }
    ord := ord.filter fun l => l = ord[0]! || !(x.blks[l]!).ins.isEmpty || (match (x.blks[l]!).term with | .jmp _ | .stop | .quit => false | _ => true) }

/-- Links the functions, the refusal at instruction 0; a jump to `quit` counts from there too. -/
partial def link (quit : Nat) (fs : List Fun) : Array I × List (Fun × Nat) := Id.run do
  let fs := fs.map tidy
  let next (x : Fun) (k : Nat) := x.ord[k + 1]?
  let mut code : Array I := #[.jmp 0, .ret]
  let mut pos : Array (Array Nat) := #[]
  let mut n := 2
  for x in fs do
    let mut p := Array.replicate x.blks.size 0
    if x.F.deep then n := n + 2
    for k in rng x.ord.size do
      let b := x.blks[x.ord[k]!]!
      p := p.set! x.ord[k]! n
      n := n + b.ins.size + (tail (next x k) b.term).length
    pos := pos.push p
  let mut out := []
  let entry (i : Nat) : Nat := (fs[i]?).elim 0 fun x => (pos[i]!)[x.ord[0]!]! - if x.F.deep then 2 else 0
  for (x, q) in fs.zipIdx do
    let rec at' (l : Nat) : Nat :=
      let b := x.blks[l]!
      if b.ins.isEmpty then match b.term with | .jmp m => at' m | .tail f => entry f | .stop => 0 | .quit => quit | _ => (pos[q]!)[l]! else (pos[q]!)[l]!
    if x.F.deep then code := code ++ (lookAt quit).toArray
    for k in rng x.ord.size do
      let b := x.blks[x.ord[k]!]!
      code := code ++ b.ins.map fun | .call t => .call (entry t) | c => c
      for t in tail (next x k) b.term do
        code := code.push (match t with | .jmp l => .jmp (at' l) | .br c l _ => .jcc c (at' l) | .ret => .ret | .tail f => .jmp (entry f) | .quit => .jmp quit | .stop | .open => .jmp 0)
    let h := mapH at' x.h
    let e := entry q
    out := out ++ [({ x with F := { x.F with entry := e }, h }, e)]
  return (code, out)

structure Job where
  L : Lay
  P : Fn → Stmt
  fns : List (Fn × Nat)
  wrap : List Fn := []
  put : Fn → List (List Fn) := fun _ => []
  deep : List Fn := []

def Job.wid (J : Job) (f : Fn) (n : Nat) : Nat := max (max 1 n) (locals (J.P f))
def Job.mp (J : Job) (f : Fn) (n : Nat) : Mp := ((rng (J.wid f n)).map some).toArray
def Job.body (J : Job) (f : Fn) (n : Nat) : T × Nat :=
  let (t, k) := (expand J.P (J.put f) (J.mp f n) (J.P f)).run (J.wid f n)
  let w := J.wid f n
  (sink (without (1 <<< w - 1) (1 <<< n - 1)) (ann t 1) 1, k)

/-- The functions called last, whose frame can take the caller's place. -/
partial def lasts : T → List Fn
  | .live _ s | .zero _ s | .seq _ s | .inl _ 0 _ _ _ s => lasts s
  | .ite _ _ a b => lasts a ++ lasts b
  | .call _ 0 f _ => [f]
  | _ => []

/-- Above the ranks of the functions called last; in a circle of such calls some are ordinary ones. -/
partial def ranks (l : List (Fn × List Fn)) (done : List (Fn × Nat) := []) : List (Fn × Nat) :=
  let rank (g : Fn) := (done.find? (·.1 = g)).map (·.2)
  let (now, l) := l.partition fun (_, gs) => gs.all fun g => (rank g).isSome
  let done := now.map (fun (f, gs) => (f, (gs.filterMap rank).foldl (max · <| · + 1) 0)) ++ done
  match now, l with
  | _, [] => done
  | [], (f, gs) :: l => ranks ((f, gs.filter fun g => (rank g).isSome) :: l) done
  | _, l => ranks l done

def Job.info (J : Job) : List (Fn × FnI) :=
  let rs := ranks (J.fns.map fun (f, n) => (f, (lasts (J.body f n).1).filter (· ≠ f)))
  J.fns.zipIdx.map fun ((f, n), i) =>
  (f, { entry := i, n, par := argRegs.zip (rng n), keep := saved, res := .rax, zero := let t := (J.body f n).1; (bits (lv t 1 ||| zeros t)).filter fun j => n ≤ j && j < J.wid f n, deep := J.deep.contains f, rank := ((rs.find? (·.1 = f)).map (·.2)).getD 0 })

partial def Job.one (J : Job) (info : List (Fn × FnI)) (f : Fn) (F : FnI) : Except String Fun := do
  if F.n > argRegs.length then throw s!"{repr f}: {F.n} arguments"
  let (t, total) := J.body f F.n
  let D : Prg := { L := J.L, code := fun _ => none, fn := fun g => (info.find? (·.1 = g)).map (·.2), stop := 0, back := 1, quit := 0, P := J.P }
  go D t total 0
where
  go (D : Prg) (t : T) (total few : Nat) : Except String Fun :=
    let (home, sv, _) := alloc few (J.wrap.contains f) F.n total t 1
    match (genF t F).run { D, home, sv, few, rank := F.rank } |>.run { st := start F, mps := [J.mp f F.n] } with
    | .ok (h, s) => .ok ⟨f, F, h, s.blks, s.ord ++ s.cold⟩
    | .error e => if few < 6 && e.startsWith full then go D t total (few + 1) else .error s!"{repr f}: {e}"

def Job.all (J : Job) (quit : Nat := 0) : Except String (Array I × List Fun) := do
  let info := J.info
  let (code, l) := link quit (← info.mapM fun (f, F) => J.one info f F)
  return (code, l.map (·.1))

end Soulgem.C.Gen
