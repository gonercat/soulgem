import Soulgem.Image.ImageBuilt
import Soulgem.Image.Machine
import Soulgem.Compiler.Gen
import Soulgem.Compiler.Programs
import Soulgem.Compiler.Lit

/-! The items of the image: `front`, then the procedures. -/

namespace Soulgem.C.Fin
open X86 X86.Ops
open R (Stmt Fn Col fileOps)

/-- Columns of 4 bytes that share a region, two or four places to a row. -/
def rows : List (List Col) := [[.va, .vb, .vc, .vh], [.m2, .m3], [.ft, .fk, .fv, .oh], [.gk, .gt, .gv, .lo], [.sp, .sv], [.xt, .xk, .xs, .lj]]
def row (c : Col) : List Col := (rows.find? (·.contains c)).getD [c]
def reg (c : Col) : Nat := ((row c).headD c).ctorIdx
def dist (c : Col) : Nat := 4 * (row c).idxOf c
def size (c : Col) : Nat := match (row c).length with | 1 => (wd c / 8) | 2 => 8 | _ => 16

/-- 20800 bytes more than a region needs: some processors keep only one of several addresses that agree in their low 36 bits in the cache. -/
def STRIDE : Nat := 2 ^ 36 + 20800

/-- A page for the count of rounds; its address fits an instruction. -/
def LOW : Nat := 2 ^ 28

def lay : Lay where
  base c := 24 * 2 ^ 40 + reg c * STRIDE + dist c
  step := size
  lo := 24 * 2 ^ 40
  hi := 31 * 2 ^ 40
  tick := LOW

abbrev P : R.Fn → Stmt := R.real

abbrev ops : List R.Fn := fileOps
def roots : List (R.Fn × Nat) := opArgs ++ glueArgs
/-- `P` as the compiler runs it, with the texts of the loader and the search. -/
def job (P : R.Fn → Stmt) : Gen.Job :=
  let fns := R.reachable P roots .nil
  { L := lay, P, fns, deep := (fns.map (·.1)).filter fun f => (R.reachable P (P f).callsWith .nil).any (·.1 = f)
    wrap := [.eval, .enter, .intern], put := fun | .own _ => [] | f => [[.scope, .mkcapp].filter (· ≠ f)] }

def FRONT : Nat := 0
def QUIT : Nat := FRONT
def BAD : Nat := QUIT + 4
def STOP : Nat := BAD + 4
def OVER : Nat := STOP + 22
def KID : Nat := OVER + 13
def HEAD : Nat := KID + 5
def FIN : Nat := HEAD + 18
def START : Nat := FIN + 14
def LOAD : Nat := START + 55
def HELP : Nat := LOAD + 55
def DONE : Nat := HELP + 48
def TAIL : Nat := DONE + 23
def CREW : Nat := TAIL + 18
def WORK : Nat := CREW + 94
def AFTER : Nat := WORK + 87

/-- Where the kernel starts the program. -/
def ENTER : Nat := AFTER + 25
def BASE : Nat := ENTER + 19

def K : Stack := ⟨2 ^ 33, 2 ^ 33 + 2 ^ 30 - 8⟩
def LOWLEN : Nat := 4096
def STACK : Nat := 2 ^ 30 + 4096
def LIM : Nat := 2 ^ 27 + 1

def shape (img : Bytes) (e : Elf) (off : Nat → Nat) (code : Nat → Option I) (fn : R.Fn → Option FnI) : Im :=
  ⟨img, e, off, K, { L := lay, code, fn, stop := STOP, back := BASE + 1, quit := QUIT, P := P }⟩

section
variable (F : R.Fn → FnI)

def startAt : StartAt where
  entry := ENTER
  b := START
  low := LOW
  lowLen := LOWLEN
  stackLen := STACK
  loader := F R.LOADER
  lim := LIM
  gate := F .gate
  top := F .top
  again := F .again
  crew := F .crew
def workAt : WorkAt where
  b := WORK
  search := F R.SEARCH
  cut := F .cut
  size := F .size
  last := F .last
  read := F .read
  more := F .put
  fin := F .fin
  owed := F .owed
  no := OVER
  again := F .again
  top := TAIL + 7
  say := DONE + 2
  take := HEAD + 9
def shellAt : ShellAt where
  span := ⟨FIN, HEAD + 9⟩
  runs := F .runs
  kid := KID
  head := HEAD
  after := AFTER
  one := BAD
  two := QUIT
  no := OVER
def endAt : EndAt where
  b := AFTER
  report := F .report

def M₀ : Im := shape .nil ⟨0, 0, 0⟩ (fun _ => 0) (fun _ => none) (fun _ => none)

def front : List Item :=
  exits 2 ++ exits 1 ++ M₀.halt ++ (workAt F).retry QUIT ++
  (shellAt F).noItems ++ (shellAt F).kidItems ++ (shellAt F).headItems ++ (shellAt F).span.items WORK ++ (shellAt F).finItems ++ sayItems ++
  exits 0 ++
  ((M₀.areas LOW LOWLEN STACK (.cons pageArea .nil)).flatMap (Area.items QUIT) ++ [some (.big .rsp M₀.sp)]) ++ ticksItems LOW ++ [some (.st 64 (.sl 0) (.i 0))] ++ loadItems LOAD DONE QUIT (lay.pl .tx 0) (lay.pl .z8 0) (lay.pl .gl ASKED) (lay.pl .gl CELL) LIM (F R.LOADER).entry ++
  helpItems HELP (LOAD + 5) QUIT ++ doneItems DONE CREW (FIN + 3) (LOAD + 5) ++ (startAt F).tail ++ startItems CREW ++ (shellAt F).crewItems CREW QUIT (lay.pl .tx 0) (DONE + 18) (F .cover) ++
  (workAt F).head ++ pullItems QUIT (lay.pl .tx 0) (WORK + 8) (WORK + 26) ++ (workAt F).first ++ pullItems QUIT (lay.pl .tx 0) (WORK + 36) (WORK + 54) ++ (workAt F).next ++
  (workAt F).mid QUIT (lay.pl .tx 0) ++ (workAt F).tail ++
  (endAt F).items QUIT (lay.pl .ou 0) ++ printItems (AFTER + 7) ++ enterItems ENTER START QUIT
end

/-- Stands for `QUIT` among the compiler's numbers. -/
def AWAY : Nat := 2 ^ 32
def place (i : Nat) : Nat := if i = 0 then STOP else if i = AWAY then QUIT else BASE + i
def I.move (r : Nat → Nat) : I → I
  | .jcc c t => .jcc c (r t)
  | .jmp t => .jmp (r t)
  | .call t => .call (r t)
  | c => c

def withOwn (own : Array Stmt) : R.Fn → Stmt
  | .own n => own.getD n .refuse
  | f => P f

def build (own : Array Stmt) : Except String Built := do
  let (c, l) ← (job (withOwn own)).all AWAY
  return (c.map (I.move place), l.map fun x => (x.f, { x.F with entry := place x.F.entry }), l.map fun x => (x.f, Gen.mapH place x.h))

end Soulgem.C.Fin
