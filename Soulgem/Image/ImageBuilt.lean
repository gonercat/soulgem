import Soulgem.Whole.Checker
import Soulgem.Image.Machine

/-! What an image rests on that does not depend on its bytes: the claim from `Im.Whole`, and the procedures that it calls. -/

namespace Soulgem.C
open R (Stmt Col real fileOps notLoaded)

def opArgs : List (R.Fn × Nat) := [(.record, 1), (.mark, 1), (.reduct, 3), (.reset, 0), (.eqpush, 2), (.eqgo, 3), (.eqclose, 1), (.eqcong, 2),
  (.eqproof, 2), (.eqbind, 2), (.eqext, 2), (.eqstruct, 2), (.eqone, 2), (.bcmp, 7), (.benv, 6), (.bclear, 0), (.bblock, 0), (.note, 3), (.nodes, 1), (.make, 4)]

theorem opArgs_all : opArgs.map (·.1) = fileOps := rfl

def glueArgs : List (R.Fn × Nat) := [(.gate, 0), (.crew, 0), (.runs, 1), (.cut, 1), (.size, 2), (.last, 1), (.read, 2), (.put, 2), (.fin, 1), (.owed, 1), (.again, 0), (.top, 0),
  (.cover, 2), (.report, 0)]

theorem glue_texts : real .crew = Glue.crew ∧ real .runs = Glue.runs ∧ real .cut = Glue.cut ∧ real .size = Glue.size ∧ real .last = Glue.last ∧
    real .cover = Glue.cover := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def written : Stmt → Bool
  | .refuse => false
  | _ => true

theorem all_written : ∃ S : List R.Fn, (∀ f ∈ (opArgs ++ glueArgs).map (·.1), f ∈ S) ∧
    ∀ f ∈ S, written (real f) = true ∧ ∀ g ∈ (real f).calls, g ∈ S :=
  R.closed (show R.walk real written R.walks ((opArgs ++ glueArgs).map (·.1)) 0 = true by decide +kernel)

def allCols : List Col := ((List.range 200).map Col.ofNat).eraseDups

theorem apart : ∃ fs, Apart real fileOps fs := by
  obtain ⟨S, h1, h2⟩ := R.closed (show R.walk real (·.spares ([.cu]) ([])) R.walks (.again :: (ofRun ++ fileOps)) 0 = true by decide +kernel)
  exact ⟨S, h2, fun f hf => h1 f (.tail _ (List.mem_append_right _ hf)), fun f hf => h1 f (.tail _ (List.mem_append_left _ hf)), h1 _ (.head _)⟩

variable {image : Bytes} {M : Im} {fs : List R.Fn}

def built_of (bytes : M.img = image) (program : M.D.P = real) (whole : M.Whole fileOps fileOps fs notLoaded) : Built image :=
  ⟨M, bytes, program, fs, whole⟩

theorem claim_of (universes : ∀ n, Upto n) (bytes : M.img = image) (program : M.D.P = real) (whole : M.Whole fileOps fileOps fs notLoaded) :
    Claim (Cpu.Performs image) Short.Typed := checker_claim universes (built_of bytes program whole)

end Soulgem.C
