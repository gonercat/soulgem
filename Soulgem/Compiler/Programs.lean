import Soulgem.Whole.Real
import Soulgem.Compiler.Gen

/-! The procedures that a program reaches, with their numbers of arguments. -/

namespace Soulgem.R

def Stmt.callsWith : Stmt → List (Fn × Nat)
  | .call _ f as => [(f, as.length)]
  | .seq s t | .ite _ s t => s.callsWith ++ t.callsWith
  | .loop _ s => s.callsWith
  | _ => []

partial def reachable (P : Fn → Stmt) (todo : List (Fn × Nat)) (seen : List (Fn × Nat)) : List (Fn × Nat) :=
  match todo with
  | [] => seen.reverse
  | p :: l => if seen.contains p then reachable P l seen else reachable P (l ++ (P p.1).callsWith.eraseDups) (p :: seen)

deriving instance Repr for Fn
deriving instance Repr for Col

end Soulgem.R
