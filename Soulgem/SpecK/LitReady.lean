module

public import Soulgem.SpecK.LitNamesQ
public import Soulgem.SpecK.Defs
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude

@[expose] public section

/-! # Literal readiness, computed without the expansion -/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

theorem vconstNames_constsOf : ConstsOf vconstNames :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def litReadyFast (env : VEnv) (s : String) : Bool :=
  (env.constants (litName s)).isSome && (strCNames s).all fun c => (env.constants c).isSome

def litReadyQFast (env : VEnv) (s : String) : Bool :=
  (env.constants (litNameQ s)).isSome && (strCQNames s).all fun c => (env.constants c).isSome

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
