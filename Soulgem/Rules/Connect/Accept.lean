module

public import Soulgem.Rules.Connect.OwnReads
public import Soulgem.Rules.Connect.Connect
public import Soulgem.Rules.Connect.WholeOk

/-! What a run shows of a block over the worlds of the rules gives the block of the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules (Block)
open Soulgem.Rules Inj

variable {Φ : Table} {H : Name → Nat} {V : LeanRules.Env} {M : Nat} {ps : List Name}

theorem within_le (hE : ClosedEnv (TE.sg H M V)) (hK : TE.Keys H V) : (within Φ (TE.sg H M V)).Le (rules Φ V) where
  sort h := (_root_.Main.back hE hK h.1).1
  eq := fun ⟨_, h⟩ => (_root_.Main.back hE hK h).2
  typed := fun ⟨_, h⟩ => ⟨_, (_root_.Main.back hE hK h).1⟩

end Soulgem.Conn
