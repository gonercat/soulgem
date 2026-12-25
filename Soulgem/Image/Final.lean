import Soulgem.Image.ImageBuilt
import Soulgem.Image.Machine
import Soulgem.Compiler.Gen
import Soulgem.Compiler.Programs

/-! 0 to 2: unproved loader, search, layout; then `front`, the printer, `after`, the procedures. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Stmt Fn Col fileOps)

/-- Columns of 4 bytes that share a region, two or four places to a row. -/
def rows : List (List Col) := [[.va, .vb, .vc, .vm], [.vh, .m4], [.m2, .m3], [.ft, .fk, .fv, .oh], [.gk, .gt, .gv, .lo], [.sp, .sv], [.xt, .xk, .xs, .lj]]
def row (c : Col) : List Col := (rows.find? (·.contains c)).getD [c]
def reg (c : Col) : Nat := ((row c).headD c).ctorIdx
def dist (c : Col) : Nat := 4 * (row c).idxOf c
def size (c : Col) : Nat := match (row c).length with | 1 => (wd c).bytes | 2 => 8 | _ => 16

def lay : Lay where
  base c := 24 * 2 ^ 40 + reg c * 2 ^ 36 + dist c
  step := size
  lo := 24 * 2 ^ 40
  hi := 31 * 2 ^ 40

abbrev P : R.Fn → Stmt := R.real

abbrev ops : List R.Fn := fileOps
abbrev lops : List R.Fn := fileOps
def roots : List (R.Fn × Nat) := opArgs ++ glueArgs
def fns : List (R.Fn × Nat) := R.reachable P roots .nil
def deep : List R.Fn := (fns.map (·.1)).filter fun f => (R.reachable P (P f).callsWith .nil).any (·.1 = f)
def J : Gen.Job := { L := lay, P := P, fns, deep, wrap := [.eval, .enter, .intern], put := fun f => [[.scope, .mkcapp].filter (· ≠ f)] }

def FRONT : Nat := 3
def QUIT : Nat := FRONT
def BAD : Nat := QUIT + 4
def STOP : Nat := BAD + 4
def NONE : Nat := STOP + 11
def OVER : Nat := NONE + 2
def KID : Nat := OVER + 7
def HEAD : Nat := KID + 4
def FIN : Nat := HEAD + 18
def START : Nat := FIN + 14
def CREW : Nat := START + 59
def FETCH : Nat := CREW + 72
def WORK : Nat := FETCH + 9
def AFTER : Nat := WORK + 83
def PRINT : Nat := AFTER + 9
def EXIT : Nat := PRINT + 1
def PUTS : Nat := EXIT + 4

def every (c : Col) : Width := match lay.step c with | 1 => .W8 | 4 => .W32 | _ => .W64
/-- The columns that the loader may fill. A `put` reaches rows of at most 8 bytes. -/
def putCols : List Col := allCols.filter fun c => !R.notLoaded.contains c && size c != 16

def BASE : Nat := PUTS + 4 * putCols.length

def K : Stack := ⟨2 ^ 33, 2 ^ 33 + 2 ^ 30 - 8⟩
def LOW : Nat := 2 ^ 28
def LOWLEN : Nat := 2 ^ 32 - 2 ^ 28
def STACK : Nat := 2 ^ 30 + 4096
def LIM : Nat := 2 ^ 27 + 1

def shape (img : Bytes) (e : Elf) (off : Nat → Nat) (code : Nat → Option I) (fn : R.Fn → Option FnI) : Im :=
  ⟨img, e, off, K, { L := lay, code, fn, stop := STOP, back := BASE + 1, quit := QUIT, P := P }⟩

section
variable (F : R.Fn → FnI)

def startAt : StartAt where
  b := START
  low := LOW
  lowLen := LOWLEN
  stackLen := STACK
  loader := 0
  fetch := FETCH
  lim := LIM
  no := BAD
  gate := F .gate
  top := F .top
  again := F .again
  crew := F .crew
def workAt : WorkAt where
  b := WORK
  search := 1
  cut := F .cut
  size := F .size
  last := F .last
  read := F .read
  more := F .put
  fin := F .fin
  owed := F .owed
  no := OVER
  again := F .again
  top := START + 58
  take := HEAD + 9
def shellAt : ShellAt where
  span := ⟨OVER, FIN, HEAD + 9⟩
  runs := F .runs
  kid := KID
  head := HEAD
  after := AFTER
  one := BAD
def endAt : EndAt where
  b := AFTER
  layout := 2
  no := NONE
  q := EXIT
  report := F .report

def M₀ : Im := shape .nil ⟨0, 0, 0⟩ (fun _ => 0) (fun _ => none) (fun _ => none)

def front : List Item :=
  exitAt QUIT 2 ++ exitAt BAD 1 ++ M₀.halt ++ (workAt F).retry ++ [some (.big .rsp M₀.sp), some (.jmp QUIT)] ++
  [some (.big .rsp M₀.sp)] ++ (shellAt F).noItems ++ (shellAt F).kidItems ++ (shellAt F).headItems ++ (shellAt F).span.items WORK ++ (shellAt F).finItems ++ sayItems ++
  exitAt (FIN + 10) 0 ++
  ((M₀.areas LOW LOWLEN STACK (.cons pageArea .nil)).flatMap (Area.items QUIT) ++ [some (.big .rsp M₀.sp)]) ++ [some (.call 0), some (.big .rsp M₀.sp)] ++
  (startAt F).tail ++ (shellAt F).crewItems CREW QUIT (lay.pl .tx 0) (F .cover) ++ fetchItems QUIT (lay.pl .tx 0) LIM ++
  (workAt F).head ++ pullItems QUIT (lay.pl .tx 0) (WORK + 8) (WORK + 26) ++ (workAt F).first ++ pullItems QUIT (lay.pl .tx 0) (WORK + 36) (WORK + 54) ++ (workAt F).next ++
  (workAt F).mid QUIT (lay.pl .tx 0) ++ (workAt F).tail M₀.sp ++
  (endAt F).items QUIT M₀.sp (lay.pl .ou 0)

def after : List Item := exitAt EXIT 0 ++ putCols.flatMap fun c => putItems (lay.pl c 0) (wd c) (every c)
end

/-- Stands for `QUIT` among the compiler's numbers. -/
def AWAY : Nat := 2 ^ 32
def place (i : Nat) : Nat := if i = 0 then STOP else if i = AWAY then QUIT else BASE + i
def I.move (r : Nat → Nat) : I → I
  | .jcc c t => .jcc c (r t)
  | .jmp t => .jmp (r t)
  | .call t => .call (r t)
  | c => c

def build : Except String (Array I × List (R.Fn × FnI) × List (R.Fn × H)) := do
  let (c, l) ← J.all AWAY
  return (c.map (I.move place), l.map fun x => (x.f, { x.F with entry := place x.F.entry }), l.map fun x => (x.f, Gen.mapH place x.h))

end Soulgem.C.Fin
