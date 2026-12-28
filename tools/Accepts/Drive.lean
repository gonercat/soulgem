import Lean
import Accepts.Whole

/-! Follows the program by compiled code and hands the kernel the code table, the script and the states in between. A wrong one is refused. -/

open Lean Elab Command
namespace Soulgem.Accepts
open Cpu

def natE (n : Nat) : Expr := mkRawNatLit n
def eqE (t a b : Expr) : Expr := mkApp3 (mkConst ``Eq ([1])) t a b
def reflE (t a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl ([1])) t a
def finE (n b : Nat) : Expr :=
  mkApp3 (mkConst ``Fin.mk) (natE b) (natE n) (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (natE (n + 1)) (natE b) (reflE (mkConst ``Bool) (mkConst ``Bool.true)))

instance {n : Nat} : ToExpr (Fin n) := ⟨fun x => finE x.val n, mkApp (mkConst ``Fin) (natE n)⟩
instance {w : Nat} : ToExpr (BitVec w) := ⟨fun x => mkApp2 (mkConst ``BitVec.ofFin) (natE w) (finE x.toNat (2 ^ w)), mkApp (mkConst ``BitVec) (natE w)⟩
instance : ToExpr Nat := ⟨natE, mkConst ``Nat⟩

deriving instance ToExpr for Cpu.Base
deriving instance ToExpr for Cpu.Addr
deriving instance ToExpr for Loc, Src, Alu, Unary, Cpu.Shift
deriving instance ToExpr for Cpu.Instr, Cpu.Flags, Block, Code, Trie, Form, Act, Bag
deriving instance Inhabited for Cpu.Flags, Trie, Mem, St, Accepts.Proc, Sys, Block, Code

partial def natOf (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0 else if hi = lo + 1 then (b.get! lo).toNat else let m := (lo + hi) / 2; natOf b lo m + natOf b m hi <<< (8 * (m - lo))
partial def pageTree (b : ByteArray) (k : Nat → Nat) : Trie :=
  if b.size ≤ 256 * k 0 then .nil else .node (natOf b (256 * k 0) (min b.size (256 * k 0 + 256))) (pageTree b fun i => k (2 * i + 1)) (pageTree b fun i => k (2 * i + 2))
def fetchAt (b : ByteArray) (pc : Nat) : Option Fetched := decode (b.extract (pc - 0x400000) (pc - 0x400000 + 15)).toList

def blockAt (b : ByteArray) : Nat → Nat → Block
  | 0, _ => .nil
  | n + 1, pc => match fetchAt b pc with
    | some (.op i l) => .cons (pc + l) i (match i with | .jmp _ | .call _ | .ret | .ud2 => .nil | _ => blockAt b n (pc + l))
    | _ => .nil
/-- The longest loop over zeros has 12 instructions. -/
def BLOCK : Nat := 16

structure Log where
  image : ByteArray
  part : Nat
  limit : Nat
  blocks : Std.HashMap Nat Block := {}
  now : Array (Nat × Act) := #[]
  left : Nat := part
  count : Nat := 0
  chunks : Array (Array (Nat × Act) × Sys) := #[]
  top : Nat := 0x7f0000000000
  sent : List (Nat × Nat) := []
  waited : Nat := 0

abbrev G := StateRefT Log IO

def block (pc : Nat) : G Block := do
  if let some b := (← get).blocks[pc]? then return b
  let b := blockAt (← get).image BLOCK pc
  if !b matches .nil then modify fun l => { l with blocks := l.blocks.insert pc b }
  return b

partial def zeros (f : Form) (M : Mem) (a L j k : Nat) : Nat :=
  let n := 256 / f.size
  if j + k + n ≤ L ∧ (load M 2048 (a + f.size * (j + k)) fun v => some (v &&& f.mask)) = some 0 then zeros f M a L j (k + n)
  else if j + k < L ∧ (load M (8 * (f.size - f.off)) (a + f.off + f.size * (j + k)) some) = some 0 then zeros f M a L j (k + 1) else k
/-- The step `skip` that is possible at `s`, where `b` stands. -/
def loop? (s : St) (b : Block) : Option (Act × St) := do
  let .cons _ _ (.cons _ (.alu .and 64 (.reg 0) (.imm m)) _) := b | none
  let n := (m.toNat + 1).log2
  let forms := [Form.words, .halves, .rows]
  forms.findSome? fun f => do
    let _ ← loopAt (.at s.pc b) f (2 ^ n) s.pc
    let k := zeros f s.M (s.reg 2 - f.off) (2 ^ n) (s.reg 1) 0
    return (.skip f n k, ← skipLoop (.at s.pc b) f n k s)

def Block.steps {α : Type} (go : St → Nat → α) (e : α) : Block → St → Nat → α
  | .nil, s, k => go s k
  | .cons n i r, s, k => match exec i { s with pc := n } some with
    | some s => if s.pc = n then r.steps go e s (k + 1) else go s (k + 1)
    | none => e
partial def advance (s : St) (n k : Nat) : G (St × Nat × Nat) := do
  if (← get).left ≤ k then return (s, n, k)
  match ← block s.pc with
  | .nil => return (s, n, k)
  | b => if (loop? s b).isSome then return (s, n, k) else b.steps (fun s k => advance s (n + 1) k) (throw (.userError s!"stops at {s.pc}")) s k

def blocked (l : Log) (S : Sys) (p : Proc) : Bool :=
  let children := S.procs.drop 1
  fetchAt l.image p.s.pc == some .syscall && match p.s.reg 0 with
    | 0 => l.sent.isEmpty
    | 61 => l.waited < children.length && (children.filter (·.code.isSome)).length ≤ l.waited
    | _ => false

def choose (S : Sys) (s : St) : G Act := do
  match s.reg 0 with
  | 0 =>
    let sent := (← get).sent
    modify fun l => { l with sent := [] }
    return .read (sent.foldr (fun x v => x.1 + v <<< (8 * x.2)) 0) (sent.map (·.2)).sum
  | 1 =>
    if s.reg 7 = 1 then return .print
    let some v := getNum s.M 9 (s.reg 2) (s.reg 6) some | throw (.userError "nothing to write")
    modify fun l => { l with sent := l.sent ++ [(v, s.reg 2)] }; return .write
  | 9 =>
    if s.reg 7 ≠ 0 then return .mmap (s.reg 7)
    let a := (← get).top - s.reg 6
    modify fun l => { l with top := a - 65536 }; return .mmap a
  | 17 => return .input
  | 22 => return .pipe
  | 57 => return .fork
  | 61 =>
    let n := (← get).waited
    modify fun l => { l with waited := n + 1 }
    return .wait (if n < S.procs.length - 1 then 1001 + n else 2 ^ 64 - 10)
  | 231 => return .exit
  | n => throw (.userError s!"call {n} at {s.pc}")

def note (i : Nat) (x : Act) (k : Nat) : G Unit := modify fun l => { l with now := l.now.push (i, x), left := l.left - k, count := l.count + k }
def cut (S : Sys) : G Unit := modify fun l => { l with chunks := l.chunks.push (l.now, S), now := #[], left := l.part }

partial def drive (S : Sys) : G Unit := do
  let l ← get
  if l.limit < l.count then throw (.userError s!"more than {l.limit} steps")
  let some i := (List.range S.procs.length).find? fun i => S.procs[i]?.any fun q => q.code.isNone && !blocked l S q | throw (.userError "all processes wait")
  let p := S.procs[i]!
  let (s, n, k) ← advance p.s 0 0
  let S := S.put i { p with s }
  if n ≠ 0 then note i (.run n) k
  if (← get).left = 0 then cut S; return ← drive S
  if let some (x, s) := loop? s (← block s.pc) then note i x 1; return ← drive (S.put i { p with s })
  if blocked (← get) S { p with s } then return ← drive S
  let x ← choose S s
  let some S := step .none (.singleton s.pc) i x S | throw (.userError s!"call {s.reg 0} at {s.pc} is refused")
  note i x 0
  if S.procs[0]?.any (·.code.isSome) then cut S else drive S

def nat : Expr := mkConst ``Nat
def sys : Expr := mkConst ``Sys
def acts : Expr := toTypeExpr (List (Nat × Act))
def someE (t a : Expr) : Expr := mkApp2 (mkConst ``Option.some ([0])) t a

abbrev C := CommandElabM
/-- The kernel checks `d`, without the limits on time and depth that `addDecl` sets. -/
def check (n : Name) (d : Declaration) : C Unit := do
  match (← getEnv).addDeclCore 0 0 d none with
  | .ok e => setEnv e
  | .error e => throwError "{n} refused: {e.toMessageData {}}"
def add (n : Name) (t v : Expr) : C Unit := check n <| .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
def prove (n : Name) (t v : Expr) : C Unit := check n <| .thmDecl { name := n, levelParams := [], type := t, value := v }
def bool (n : Name) (e : Expr) : C Unit := prove n (eqE (mkConst ``Bool) e (mkConst ``Bool.true)) (reflE (mkConst ``Bool) (mkConst ``Bool.true))

abbrev Terms := StateM (Std.HashMap Expr Expr)
def share (e : Expr) : Terms Expr := do
  if let some e := (← get)[e]? then return e
  modify (·.insert e e); return e
def trieE : Trie → Terms Expr
  | .nil => return mkConst ``Trie.nil
  | .node v l r => do share (mkApp3 (mkConst ``Trie.node) (natE v) (← trieE l) (← trieE r))
def memE (trie : Expr) : Mem → Terms Expr
  | .none => return mkConst ``Mem.none
  | .region w lo len t => return mkApp4 (mkConst ``Mem.region) (toExpr w) (natE lo) (natE len) (← if !w && lo == 0x400000 then pure trie else trieE t)
  | .split s l r => return mkApp3 (mkConst ``Mem.split) (natE s) (← memE trie l) (← memE trie r)
def sysE (trie file : Expr) (S : Sys) : Terms Expr := do
  let procs ← S.procs.mapM fun (p : Proc) => do
    return mkApp3 (mkConst ``Proc.mk) (mkApp4 (mkConst ``St.mk) (natE p.s.R) (toExpr p.s.F) (natE p.s.pc) (← memE trie p.s.M)) (toExpr p.guards) (toExpr p.code)
  let list := procs.foldr (mkApp3 (mkConst ``List.cons ([0])) (mkConst ``Proc)) (mkApp (mkConst ``List.nil ([0])) (mkConst ``Proc))
  return mkAppN (mkConst ``Sys.mk) #[list, toExpr S.pipe, file, natE S.size, toExpr S.reads, toExpr S.out]

def start (T : Name) (img : ByteArray) : Array Expr := #[mkConst (T ++ `trie), natE img.size, natE (natOf img 24 32)]

elab "program_pages " T:ident img:str : command => do
  let T := T.getId
  let b ← IO.FS.readBinFile img.getString
  add (T ++ `trie) (mkConst ``Trie) (toExpr (pageTree b id))
  bool (T ++ `text_ok) (mkAppN (mkConst ``textOk) (start T b))

/-- `run_states F T IMAGE FILE Q n PART LIMIT OUT`: the script of the run and its states every PART instructions, without proofs. `Q`, `n` is the output, OUT gets the places where blocks start. -/
elab "run_states " F:ident T:ident img:str file:str Q:num n:num part:num limit:num out:str : command => do
  let (F, T) := (F.getId, T.getId)
  let b ← IO.FS.readBinFile img.getString
  let inp ← IO.FS.readBinFile file.getString
  let (f, k) := (natOf inp 0 inp.size, inp.size)
  let (_, l) ← (drive (first (pageTree b id) b.size (natOf b 24 32) f k)).run { image := b, part := part.getNat, limit := limit.getNat }
  let some (_, S) := l.chunks.back? | throwError "no run"
  unless done S f k Q.getNat n.getNat do throwError "the followed run is another one: it ends with {S.procs.map (·.code)}, output {S.out}, reads {S.reads}"
  add (F ++ `file) nat (natE f)
  add (F ++ `s0) sys (mkAppN (mkConst ``first) (start T b ++ #[mkConst (F ++ `file), natE k]))
  let mut terms := {}
  for (a, S) in l.chunks, k in [1:l.chunks.size + 1] do
    add (F ++ .mkSimple s!"l{k}") acts (toExpr a.toList)
    let (e, t) := (sysE (mkConst (T ++ `trie)) (mkConst (F ++ `file)) S).run terms
    terms := t
    add (F ++ .mkSimple s!"s{k}") sys e
  IO.FS.writeFile out.getString (String.join (l.blocks.keys.map fun n => s!"{n}\n"))
  logInfo m!"{l.count} {l.chunks.size}"

/-- The kernel keeps what it has evaluated until a theorem ends, so few blocks to a theorem. -/
def LEAF : Nat := 16
def blocksOf (img places : String) : IO (Array (Nat × Block)) := do
  let b ← IO.FS.readBinFile img
  return (← IO.FS.lines places).filterMap (·.toNat?) |>.map fun n => (n, blockAt b BLOCK n)
partial def codeOf (a : Array (Nat × Block)) (i j : Nat) : Code :=
  if j ≤ i then .none else if j = i + 1 then .at a[i]!.1 a[i]!.2 else let m := (i + j) / 2; .split a[m]!.1 (codeOf a i m) (codeOf a m j)

/-- `code_share T IMAGE PLACES i n`: share `i` of `n` of the table for the blocks at PLACES, a sorted list, with its proof. -/
elab "code_share " T:ident img:str places:str i:num n:num : command => do
  let T := T.getId
  let a ← blocksOf img.getString places.getString
  let size := (← IO.FS.readBinFile img.getString).size
  for k in [:(a.size + LEAF - 1) / LEAF] do
    if k % n.getNat ≠ i.getNat then continue
    add (T ++ .mkSimple s!"c{k}") (mkConst ``Code) (toExpr (codeOf a (LEAF * k) (min a.size (LEAF * k + LEAF))))
    bool (T ++ .mkSimple s!"c{k}_ok") (mkApp3 (mkConst ``Code.check) (mkConst (T ++ `trie)) (natE size) (mkConst (T ++ .mkSimple s!"c{k}")))

elab "code_table " T:ident img:str places:str : command => do
  let T := T.getId
  let a ← blocksOf img.getString places.getString
  let b ← IO.FS.readBinFile img.getString
  let ctx := #[mkConst (T ++ `trie), natE b.size]
  let rec go : Nat → Nat → Nat → Expr × Expr
    | n + 1, i, j => if j ≤ i + 1 then (mkConst (T ++ .mkSimple s!"c{i}"), mkConst (T ++ .mkSimple s!"c{i}_ok")) else
      let m := (i + j) / 2
      let ((l, hl), (r, hr)) := (go n i m, go n m j)
      let s := natE a[LEAF * m]!.1
      (mkApp3 (mkConst ``Code.split) s l r, mkAppN (mkConst ``check_split) (ctx ++ #[s, l, r, hl, hr]))
    | 0, _, _ => unreachable!
  let (code, pf) := go 64 0 ((a.size + LEAF - 1) / LEAF)
  add (T ++ `code) (mkConst ``Code) code
  prove (T ++ `code_ok) (eqE (mkConst ``Bool) (mkAppN (mkConst ``Code.check) (ctx.push (mkConst (T ++ `code)))) (mkConst ``Bool.true)) pf
  let rec last : Block → Nat → Nat | .nil, pc => pc | .cons n _ r, _ => last r n
  let calls := (a.map fun x => last x.2 x.1).toList.eraseDups.filter fun pc => fetchAt b pc == some .syscall
  add (T ++ `calls) (toTypeExpr (List Nat)) (toExpr calls)
  bool (T ++ `calls_ok) (mkApp3 (mkConst ``List.all ([0])) nat (mkConst (T ++ `calls))
    (mkLambda `a .default nat (mkAppN (mkConst ``reads) (ctx ++ #[.bvar 0, mkConst ``Fetched.syscall]))))

def follows (T : Name) (l a b : Expr) : Expr :=
  eqE (mkApp (mkConst ``Option ([0])) sys) (mkAppN (mkConst ``follow) #[mkConst (T ++ `code), mkConst (T ++ `calls), l, a]) (someE sys b)

elab "run_parts " F:ident T:ident a:num b:num : command => do
  let c (x : String) (k : Nat) : Name := F.getId ++ .mkSimple s!"{x}{k}"
  for k in [a.getNat:b.getNat + 1] do
    prove (c "p" k) (follows T.getId (mkConst (c "l" k)) (mkConst (c "s" (k - 1))) (mkConst (c "s" k))) (reflE (mkApp (mkConst ``Option ([0])) sys) (someE sys (mkConst (c "s" k))))

elab "run_whole " F:ident T:ident n:num : command => do
  let c (x : String) (k : Nat) : Expr := mkConst (F.getId ++ .mkSimple s!"{x}{k}")
  let T := T.getId
  let n := n.getNat
  let app := mkApp (mkConst ``List.append ([0])) (toTypeExpr (Nat × Act))
  let mut (l, pf) := (c "l" n, c "p" n)
  for j in [1:n] do
    let k := n - j
    pf := mkAppN (mkConst ``follow_append) #[mkConst (T ++ `code), mkConst (T ++ `calls), l, c "s" n, c "l" k, c "s" (k - 1), c "s" k, c "p" k, pf]
    l := mkApp2 app (c "l" k) l
  add (F.getId ++ `script) acts l
  prove (F.getId ++ `all) (follows T (mkConst (F.getId ++ `script)) (c "s" 0) (c "s" n)) pf

end Soulgem.Accepts
