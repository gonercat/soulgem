module

public import Soulgem.Statement.Term
public import Soulgem.Rules.LeanRules

@[expose] public section

set_option autoImplicit false

/-- The literal of the rules. -/
def Soulgem.Literal.term : Literal → LeanRules.Literal
  | .nat n => .nat n
  | .str s => .str s
  | .bytes b => .bytes b
