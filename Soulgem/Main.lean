import Soulgem.Rules.OwnClaim
import Soulgem.Rules.OwnGiven
import Soulgem.Statement.Meaning
import Soulgem.Statement.SoundFalse
import Soulgem.Image.ImageAll

namespace Soulgem.C.Fin

theorem image_claim : Claim (Cpu.Performs image) Own.Typed := img_eq ▸ Rules.own_claim rfl image_whole
theorem image_sound : Claim (Cpu.Performs image) fun _ => True := image_claim.weaken fun _ _ => trivial
theorem image_ends : Cpu.Ends image := img_eq ▸ (machine_ok image_whole).2

end Soulgem.C.Fin
