import Soulgem.SpecK.LitNamesQ
import Soulgem.SpecK.Defs
/-!
# Literal readiness, computed without the expansion

`litReady`, `litReadyQ` and `litReadyG` (Defs) are unchanged; each equals its `Fast` form, which reads the literal's
characters once and looks names up in `env` without building `strC s` or `strCQ s`. A checker or a harness calls
the `Fast` form and cites the equation.

Cost of `litReadyFast env s`: one pass over `s` for two flags, then at most 51 lookups (the literal's name and
`strCNames s`: 3, plus 23 or 24 per branch taken). Cost of `litReadyQFast env s`: one pass for the flags and 2
lookups per character of `s` (the slot names `_litp.fin.n` and `_litp.chr.n` are per code point), plus at most 14.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

theorem vconstNames_constsOf : ConstsOf vconstNames :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- `litReady` without the expansion. -/
def litReadyFast (env : VEnv) (s : String) : Bool :=
  (env.constants (litName s)).isSome && (strCNames s).all fun c => (env.constants c).isSome

/-- `litReadyQ` without the expansion. -/
def litReadyQFast (env : VEnv) (s : String) : Bool :=
  (env.constants (litNameQ s)).isSome && (strCQNames s).all fun c => (env.constants c).isSome

/-- `litReadyG` without the expansion. -/
def litReadyGFast (env : VEnv) (s : String) : Bool := litReadyFast env s || litReadyQFast env s

theorem litReady_eq_fast (env : VEnv) (s : String) : litReady env s = litReadyFast env s := by
  unfold litReady litReadyFast
  rw [vconstNames_constsOf.all_strC]

theorem litReadyQ_eq_fast (env : VEnv) (s : String) : litReadyQ env s = litReadyQFast env s := by
  unfold litReadyQ litReadyQFast
  rw [vconstNames_constsOf.all_strCQ]

theorem litReadyG_eq_fast (env : VEnv) (s : String) : litReadyG env s = litReadyGFast env s := by
  unfold litReadyG litReadyGFast
  rw [litReady_eq_fast, litReadyQ_eq_fast]

end Soulgem.SpecK
