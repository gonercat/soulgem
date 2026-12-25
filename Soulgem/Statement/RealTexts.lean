import Soulgem.Statement.ReadsBy
import Soulgem.Theory.Blocks.Krfl

/-! What four files that `lean4export` wrote denote, from their bytes. -/

namespace Soulgem.RealFiles

def basicDef : String := r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f","version":"4.38.0-rc1"}}}
{"in":1,"str":{"pre":0,"str":"basicDef"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"sort":0}
{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
"#
def thmProof : String := r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f","version":"4.38.0-rc1"}}}
{"in":1,"str":{"pre":0,"str":"pImpliesP"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"ie":0,"sort":0}
{"in":3,"str":{"pre":0,"str":"h"}}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":3,"type":1},"ie":3}
{"forallE":{"binderInfo":"default","body":3,"name":2,"type":0},"ie":4}
{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}
{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
{"in":4,"str":{"pre":0,"str":"thmProof"}}
{"in":5,"str":{"pre":0,"str":"a"}}
{"in":6,"str":{"pre":5,"str":"_@"}}
{"in":7,"str":{"pre":6,"str":"_internal"}}
{"in":8,"str":{"pre":7,"str":"_hyg"}}
{"in":9,"num":{"i":0,"pre":8}}
{"bvar":2,"ie":7}
{"forallE":{"binderInfo":"default","body":7,"name":9,"type":2},"ie":8}
{"forallE":{"binderInfo":"default","body":8,"name":9,"type":3},"ie":9}
{"forallE":{"binderInfo":"default","body":9,"name":2,"type":0},"ie":10}
{"const":{"name":1,"us":[]},"ie":11}
{"app":{"arg":3,"fn":11},"ie":12}
{"ie":13,"lam":{"binderInfo":"default","body":12,"name":2,"type":0}}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":10,"value":13}}
"#
def selfProof : String := r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f","version":"4.38.0-rc1"}}}
{"in":1,"str":{"pre":0,"str":"selfProof"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"ie":0,"sort":0}
{"bvar":0,"ie":1}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":0},"ie":2}
{"const":{"name":1,"us":[]},"ie":3}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":2,"value":3}}
"#

def badDef : String := r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f","version":"4.38.0-rc1"}}}
{"in":1,"str":{"pre":0,"str":"badDef"}}
{"ie":0,"sort":0}
{"il":1,"succ":0}
{"ie":1,"sort":1}
{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
"#

def header : List (String × Json) := [("exporter", .obj [("name", .str "lean4export"), ("version", .str "3.2.0")]),
  ("format", .obj [("version", .str "3.2.0")]),
  ("lean", .obj [("githash", .str "4b0b4e960f459d46bcc702df65fcda065cba602f"), ("version", .str "4.38.0-rc1")])]

abbrev prop : Tree := .sort .zero

def basicDefFile : File := ⟨header, [.def ⟨`basicDef, [], .sort (.succ .zero)⟩ prop .opaque .safe [`basicDef]]⟩

def idT : Tree := .pi prop (.pi (.bvar 0) (.bvar 1))
def idP : Tree := .lam prop (.lam (.bvar 0) (.bvar 0))
def imp : Tree := .pi (.bvar 0) (.bvar 1)
def twiceT : Tree := .pi prop (.pi imp (.pi (.bvar 1) (.bvar 2)))
def twiceP : Tree := .lam prop (.app (.const `pImpliesP []) imp)

def thmProofFile : File := ⟨header, [.thm ⟨`pImpliesP, [], idT⟩ idP [`pImpliesP], .thm ⟨`thmProof, [], twiceT⟩ twiceP [`thmProof]]⟩

def selfProofFile : File := ⟨header, [.thm ⟨`selfProof, [], .pi prop (.bvar 0)⟩ (.const `selfProof []) [`selfProof]]⟩

def badDefFile : File := ⟨header, [.def ⟨`badDef, [], prop⟩ (.sort (.succ .zero)) .opaque .safe [`badDef]]⟩

theorem basicDef_denotes : Denotes (textBytes basicDef) basicDefFile := denotes_text 50 (by krfl)
theorem thmProof_denotes : Denotes (textBytes thmProof) thmProofFile := denotes_text 50 (by krfl)
theorem selfProof_denotes : Denotes (textBytes selfProof) selfProofFile := denotes_text 50 (by krfl)
theorem badDef_denotes : Denotes (textBytes badDef) badDefFile := denotes_text 50 (by krfl)

theorem lengths : (textBytes basicDef).length = 371 ∧ (textBytes thmProof).length = 1349 := by
  refine ⟨?_, ?_⟩ <;> krfl

end Soulgem.RealFiles
