import Soulgem.Statement.RealFiles
import Soulgem.Statement.ThreeDerived
import Soulgem.Statement.Meaning
import Soulgem.Statement.SoundFalse
import Soulgem.Image.ImageAll
import Soulgem.Theory.Truth.Each

namespace Soulgem.C.Fin

theorem image_claim (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) Short.Typed := claim_of universes img_eq rfl image_whole
theorem image_sound (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) fun _ => True := checker_sound universes (built_of img_eq rfl image_whole)

end Soulgem.C.Fin
