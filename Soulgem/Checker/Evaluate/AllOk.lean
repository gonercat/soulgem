module

public import Soulgem.Checker.Evaluate.EvalappOk
public import Soulgem.Checker.Evaluate.ResizeOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt}

theorem inside_of (ho : ∀ n, (∀ j < n, Inside B (prog X) j) → Outside B (prog X) n) (n : Nat) : Inside B (prog X) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have o := fun j (h : j < n) => ho j fun k hk => ih k (Nat.lt_trans hk h)
    have i := fun j h => (ih j h).intern
    have s := fun j h => (ih j h).scope
    have e := fun j h => (ih j h).eval
    have c := fun j h => (ih j h).mkcapp
    exact {
      eval := eval_ok o (fun j h => (ih j h).evalapp) fun j h => (ih j h).miss
      evalapp := evalapp_ok o (fun j h => (ih j h).apply) c s e
      miss := miss_ok o (fun j h => (ih j h).closure) c s e
      scope := scope_ok
      closure := closure_ok i
      enter := enter_ok
      intern := intern_ok fun j _ => resize_ok
      mkcapp := mkcapp_ok o i
      apply := apply_ok s (fun j h => (ih j h).enter) e i c }

theorem inside (ho : ∀ n, Outside B (prog X) n) (n : Nat) : Inside B (prog X) n := inside_of (fun n _ => ho n) n

theorem eval_law (ho : ∀ n, Outside B (prog X) n) (n : Nat) : EvalSpec B (prog X) n .eval := (inside ho n).eval

end Soulgem.R
