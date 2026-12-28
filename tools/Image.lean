import Soulgem.Image.Compiled

/-! Writes the program as text for an assembler to the file IMAGE_TEXT. Nothing rests on it: the kernel compares the bytes of
`bin/soulgem` with the instructions. -/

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
  | .i n => if n ≥ 2 ^ 63 then s!"-{2 ^ 64 - n}" else toString n
  | .m a => (match w with | 64 => "qword ptr " | 8 => "byte ptr " | _ => "dword ptr ") ++ adN a
  | .sl d => s!"qword ptr [rsp+{d}]"

def nm {α : Type} [Repr α] (f : α) : String := ((toString (repr f)).splitOn ".").getLastD ""

/-- `lab t`: the name of instruction `t`. -/
def I.text (lab : Nat → String) : I → String
  | .mov w d o => s!"mov {regN d w}, {opN w o}"
  | .big d n => s!"movabs {regN d 64}, {n}"
  | .tick a => s!"sub qword ptr [{a}], 1"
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
  | .trap => "ud2"

namespace Fin
open X86.Ops

def Item.text (lab : Nat → String) : Item → String
  | none => "syscall"
  | some c => c.text lab

/-- The ELF header and the head of its one segment. -/
def header (entry : String) : List String :=
  [".byte 0x7f, 0x45, 0x4c, 0x46, 2, 1, 1", ".zero 9", ".short 2, 62", ".long 1", s!".quad 0x400000 + {entry} - image, 64, 0",
    ".long 0", ".short 64, 56, 1, 0, 0, 0", ".long 1, 5", ".quad 0, 0x400000, 0x400000, end - image, end - image, 0x1000"]

/-- `names`: a label for the first instruction of a procedure, for a debugger. -/
def lines (c : Array I) (tbl : List (R.Fn × FnI)) (names : List (Nat × String)) : Except String (Array String) := do
  let l := front fun f => (tbl.lookup f).getD default
  unless FRONT + l.length = BASE do throw s!"front has {l.length} items"
  let I (i : Nat) := s!"I{i}"
  let put (k : Nat) (l : List Item) := l.zipIdx.map fun (x, i) => s!"{I (k + i)}: {Item.text I x}"
  return (".intel_syntax noprefix" :: "image:" :: header (I ENTER)).toArray ++ put FRONT l ++ c.mapIdx (fun i x => (((names.lookup (BASE + i)).map (· ++ ":\n")).getD "") ++ s!"I{BASE + i}: {x.text I}") ++ #[s!"I{BASE + c.size}:", "end:"]

end Soulgem.C.Fin

open Lean Elab Command Soulgem.C in
run_cmd do
  let some (c, tbl, _) := built.getState (← getEnv) | throwError "nothing compiled"
  let some out ← IO.getEnv "IMAGE_TEXT" | throwError "IMAGE_TEXT names no file"
  let own := ((((← getEnv).find? ``Soulgem.R.ownNames).bind (·.value?)).bind (·.listLit?)).elim [] fun l => l.2.map fun | .lit (.strVal s) => s | _ => ""
  let names := tbl.map fun (f, F) => (F.entry, match f with | .own n => s!"own_{own.getD n ""}_{n}" | f => s!"W_{Fin.short (reprStr f)}")
  IO.FS.writeFile out ("\n".intercalate (← IO.ofExcept (Fin.lines c tbl names)).toList ++ "\n")
