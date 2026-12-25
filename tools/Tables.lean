import Soulgem.Image.Final

/-! Tables of the proved code as C text, for the sources in unproved/. -/

namespace Soulgem.C

def nm {α : Type} [Repr α] (f : α) : String := (reprStr f).splitOn "." |>.getLastD ""
def commas {α : Type} [ToString α] (l : List α) : String := ", ".intercalate (l.map toString)

namespace Fin
open R (Col)

def placeH : String := s!"#define SP {M₀.sp}ull\n#define LIM {LIM}ull\n#define SPARE {SPARE}\n"
def colsInc : String := String.join (allCols.map fun c =>
  if lay.step c = (wd c).bytes then s!"COL({nm c}, {lay.base c}ull, {(wd c).bits})\n" else s!"ROW({nm c}, {lay.base c}ull, {lay.step c})\n")
end Fin

namespace Natives
open R

def nums (n ty : String) (xs : List Nat) : String := s!"static const {ty} {n}[] = \{{commas (if xs.isEmpty then [0] else xs)}};\n"

def entry (es : List Ent) (x : Lean.Name) : Nat :=
  ((means es .nil 0).reverse.findIdx? fun | .name y => y == x | _ => false).getD (panic! s!"{x}")

def names : List String :=
  [tabU.append tabA, tabU.append tabB].flatMap (fun T => (means T.ents .nil 0).filterMap fun | .name x => some x.toString | _ => none) |>.eraseDups

def entries : List (String × Lean.Name) :=
  [("NAT", `Nat), ("STRING", `String), ("BYTES", `ByteArray), ("OFBYTES", `String.ofByteArray), ("MKBYTES", `ByteArray.mk),
   ("ZERO", `Nat.zero), ("SUCC", `Nat.succ), ("GCD", `Nat.gcd._unary), ("BITS", `Nat.bitwise._unary), ("BITWISE", `Nat.bitwise),
   ("FIX", `WellFounded.Nat.fix), ("LAND", `Nat.land), ("LOR", `Nat.lor), ("XOR", `Nat.xor)]

def table (n : String) (T : Tab) : String :=
  nums s!"ent{n}" "u32" (T.ents.map Ent.code) ++ nums s!"byte{n}" "u32" T.bytes ++
    nums s!"pair{n}" "uint16_t" (T.pairs.flatMap fun x => [x.1, x.2]) ++ nums s!"item{n}" "u32" (T.items.map Tab.itemWord)

def text : String :=
  let all := tabU.append tabA
  let sizes := [("HINT", s!"{hintBase}u"), ("HOP", s!"{Tab.hopBase}u"), ("FLAG", s!"{flagCell}u"), ("ENTS", s!"{all.ents.length}"),
    ("ITEMSN", s!"{all.items.length}"), ("UENTS", s!"{tabU.ents.length}"), ("UBYTES", s!"{tabU.bytes.length}"),
    ("UPAIRS", s!"{2 * tabU.pairs.length}"), ("UITEMS", s!"{tabU.items.length}")]
  let places := entries.map fun (n, x) => (s!"E_{n}", s!"{entry all.ents x}")
  let loop := ("E_LOOP", s!"{entry (tabU.append tabB).ents `List.toByteArray.loop}")
  s!"enum \{ {commas ((sizes ++ places ++ [loop]).map fun (n, v) => s!"{n} = {v}")} };\n" ++
  s!"static const char opnames[][{(names.map (·.utf8ByteSize)).foldl max 0 + 1}] = \{{commas (names.map fun x => s!"\"{x}\"")}};\n" ++
  table "U" tabU ++ table "A" tabA ++ table "B" tabB
end Natives

/-! `own.h`: a name is its place in `ownNames`, a statement a string of bytes in prefix order. -/
namespace Own
open GateW

def small (n : Nat) : Nat := if n < 256 then n else panic! "more than a byte"
def level : RawLevel → List Nat
  | .succ a => 0 :: level a
  | .param c => [if c == `u then 5 else 1]
  | .max a b => 2 :: (level a ++ level b)
  | .imax a b => 3 :: (level a ++ level b)
  | .zero => [4]
def tree : Tree → List Nat
  | .app a b => 0 :: (tree a ++ tree b)
  | .lam a b => 1 :: (tree a ++ tree b)
  | .pi a b => 2 :: (tree a ++ tree b)
  | .bvar i => [3, small i]
  | .sort l => 4 :: level l
  | .const c us => 5 :: small (place c) :: small us.length :: us.flatMap level
  | _ => panic! "another term"
def const (c : Const) : List Nat := small (place c.name) :: small c.params.length :: tree c.type
def stated : File.Stated → List Nat
  | .type cs => 2 :: small cs.length :: cs.flatMap const
  | .axiom c => 0 :: 1 :: const c
  | .quot _ => panic! "a constant of the quotient"
def sized (b : List Nat) : List Nat := b.length / 256 :: b.length % 256 :: b
def quotients : List Nat := quotNames.flatMap fun c => match quotType .v320 c with
  | some (ps, A) => sized (const ⟨c, ps, A⟩)
  | none => panic! "no constant of the quotient"
def last : Name → String | .str _ s => s | _ => ""

def text : String :=
  let ids := ownNames.map fun n => "OWN_" ++ n.toString.map fun c => if c.isAlphanum then c else '_'
  s!"enum \{ {commas ids}, OWNS };\n" ++
  s!"static const struct \{ u8 before; char last[10]; } ownnames[OWNS] = \{" ++
    commas (ownNames.map fun n => s!"\{{place n.getPrefix}, \"{last n}\"}") ++ "};\n" ++
  s!"static const u8 ownstated[] = \{{commas ((ownStated.filter (!isQuot ·)).flatMap (sized ∘ stated) ++ [0, 0])}};\n" ++
  s!"static const u8 quotstated[] = \{{commas quotients}};\n"
end Own

def headers : List (String × String) :=
  [("place.h", Fin.placeH), ("cols.inc", Fin.colsInc), ("natives.h", Natives.text), ("own.h", Own.text)]

end Soulgem.C
