import Soulgem.Whole.Real
import Soulgem.Statement.ClaimSame
import Soulgem.Statement.SameFiles
import Soulgem.Theory.Truth.Upto

/-! `checker_claim` says what a run of the checker shows. Its hypotheses are `universes` and `built`.

* `Claim` (Soulgem/Statement/Claim.lean): what holds of the bytes that a run read, given its output and its exit code. Each safe declaration of an accepted
  file has a derivation in the type theory (`Short.Typed`). A theorem of the file counts as proved only if no `UNPROVED` line names it.
* `Cpu.Performs` (Soulgem/Machine/OneLinux.lean): the runs of an executable file, by our description of the processor and of Linux.
* `Upto n` (Soulgem/Theory/Truth/Main.lean): a sentence is true if its proof needs at most `n` universes of sets; `n` also bounds how deep definitions use
  each other. `Upto.of_chain` proves it from a chain of `n + 1` universes, and Lean has such a chain for every numeral `n`.

It is not stated that a run ends or that a correct file is accepted. -/

namespace Soulgem

/-- What has to be proved of the executable file `image`, by computation on its bytes. -/
structure Built (image : Bytes) where
  layout : C.Im
  bytes : layout.img = image
  program : layout.D.P = R.real
  procedures : List R.Fn
  /-- The unproved code writes to the memory of the rest only by the operations `R.fileOps` and by the instructions that load the
  input, and none of these writes to `R.notLoaded`. -/
  whole : layout.Whole R.fileOps R.fileOps procedures R.notLoaded

theorem checker_claim {image : Bytes} (universes : ∀ n, Upto n) (built : Built image) : Claim (Cpu.Performs image) Short.Typed := by
  obtain ⟨M, rfl, hP, fs, hW⟩ := built
  exact (Short.claim_iff _).mpr (C.real_claim universes hP hW)

/-- The claim without the type theory. A theorem without an `UNPROVED` line is true if its type is literally the raw term of a `Plain`
sentence (`File.Sound`). Of other theorems this does not say that they are proved. -/
theorem checker_sound {image : Bytes} (universes : ∀ n, Upto n) (built : Built image) :
    Claim (Cpu.Performs image) fun _ => True := (checker_claim universes built).mono fun _ _ => trivial

end Soulgem
