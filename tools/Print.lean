import Tables

/-! Writes the proved code of the program for an assembler, and the tables for the C sources; tools/rebuild.py runs it. -/

namespace Soulgem.C
open X86

def regN (a : Gpr) (w : Nat) : String :=
  let s := ((toString (repr a)).splitOn ".").getLastD ""
  match w with
  | 64 => s
  | 8 => if (s.toList[1]!).isDigit then s ++ "b" else if s.endsWith "x" then ((s.drop 1).toString.dropEnd 1).toString ++ "l" else (s.drop 1).toString ++ "l"
  | _ => if s.length = 3 && (s.toList[1]!).isDigit then s ++ "d" else if s = "r8" || s = "r9" then s ++ "d" else "e" ++ (s.drop 1).toString

def adN (a : Ad) : String :=
  s!"[{regN a.b 64}" ++ (match a.x with | some (x, w) => s!"+{regN x 64}*{w / 8}" | none => "") ++ (if a.d = 0 then "" else if a.d ≥ 2 ^ 63 then s!"-{2 ^ 64 - a.d}" else s!"+{a.d}") ++ "]"
def opN (w : Nat) : Opd → String
  | .r a => regN a w
  | .i n => toString n
  | .m a => (match w with | 64 => "qword ptr " | 8 => "byte ptr " | _ => "dword ptr ") ++ adN a
  | .sl d => s!"qword ptr [rsp+{d}]"

/-- `lab t`: the name of instruction `t`. -/
def I.text (lab : Nat → String) : I → String
  | .mov w d o => s!"mov {regN d w}, {opN w o}"
  | .big d n => s!"movabs {regN d 64}, {n}"
  | .bin f d o => s!"{if f = .mul then "imul" else nm f} {regN d 64}, {opN 64 o}"
  | .shi l d k => s!"{if l then "shl" else "shr"} {regN d 64}, {k}"
  | .shx l d a t => s!"{if l then "shlx" else "shrx"} {regN d 64}, {regN a 64}, {regN t 64}"
  | .lea d a => s!"lea {regN d 64}, {adN a}"
  | .lea4 d a => s!"lea {regN d 32}, {adN a}"
  | .tz d a => s!"tzcnt {regN d 64}, {regN a 64}"
  | .cnt d a => s!"popcnt {regN d 64}, {regN a 64}"
  | .zx d a => s!"movzx {regN d 32}, {opN 8 (.m a)}"
  | .st w m o => s!"mov {opN w m}, {opN w o}"
  | .push a => s!"push {regN a 64}"
  | .pop a => s!"pop {regN a 64}"
  | .cmp w a b => s!"cmp {opN w a}, {opN w b}"
  | .test a b => s!"test {regN a 64}, {opN 64 b}"
  | .jcc c t => s!"j{nm c} {lab t}"
  | .jmp t => s!"jmp {lab t}"
  | .call t => s!"call {lab t}"
  | .ret => "ret"

end Soulgem.C

namespace Soulgem.C.Fin
open X86
open R (Fn Col)

def lab (i : Nat) : String := if i = 0 then "loader" else if i = 1 then "search" else s!"I{i}"
def Item.text : Item → String
  | none => "syscall"
  | some c => c.text lab

def emit (h : IO.FS.Handle) (c : Array I) (tbl : List (R.Fn × FnI)) : IO Unit := do
  let F f := ((tbl.find? (·.1 = f)).map (·.2)).getD default
  let l := front F
  if FRONT + l.length ≠ PRINT then throw (.userError s!"front has {l.length} items")
  h.putStr ".intel_syntax noprefix\n.text\n"
  for (x, k) in l.zipIdx do h.putStr s!"I{FRONT + k}: {Item.text x}\n"
  h.putStr s!"I{PRINT}:\n"
  for (x, k) in printItems.zipIdx do h.putStr s!"P{k}: {match x with | none => "syscall" | some c => c.text fun i => s!"P{i}"}\n"
  h.putStr "ud2\nP15:\n"
  if EXIT + after.length ≠ BASE then throw (.userError s!"after has {after.length} items")
  for (x, k) in after.zipIdx do h.putStr s!"I{EXIT + k}: {Item.text x}\n"
  for (x, k) in c.toList.zipIdx do h.putStr s!"I{BASE + k}: {Item.text (some x)}\n"
  h.putStr s!"I{BASE + c.size}:\n.globl fetch, start, over, bad, W_quit\n.set fetch, {lab FETCH}\n.set start, {lab ENTER}\n.set over, {lab OVER}\n.set bad, {lab BAD}\n.set W_quit, {lab QUIT}\n"
  for (f, _) in opArgs do h.putStr s!".globl W_{nm f}\n.set W_{nm f}, {lab (F f).entry}\n"
  for (x, k) in putCols.zipIdx do h.putStr s!".globl put_{nm x}\n.set put_{nm x}, {lab (PUTS + 4 * k)}\n"

end Soulgem.C.Fin

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "one argument: the folder to write to")
  for (name, text) in Soulgem.C.headers do IO.FS.writeFile s!"{dir}/{name}" text
  match Soulgem.C.Fin.build with
  | .error e => throw (.userError (String.ofList (e.toList.take 3000)))
  | .ok (c, tbl, _) => Soulgem.C.Fin.emit (← IO.FS.Handle.mk s!"{dir}/proved.s" .write) c tbl
