universe u

namespace V436.Nat

@[specialize] def «repeat» {α : Type u} (f : α → α) : (n : _root_.Nat) → (a : α) → α
  | 0,      a => a
  | .succ n, a => f («repeat» f n a)

theorem repeat.eq436 : @V436.Nat.repeat.{u} = @_root_.Nat.repeat.{u + 1} := by
  funext α f n a
  induction n with
  | zero => rfl
  | succ n ih => simp only [V436.Nat.repeat, _root_.Nat.repeat, _root_.Nat.iterate] at ih ⊢; rw [ih]

end V436.Nat
