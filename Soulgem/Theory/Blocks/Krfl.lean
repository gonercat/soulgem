module

public meta import Lean.Elab.Tactic

/-! Reflexivity, left to the kernel. -/

public meta section

namespace Soulgem

elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let t ← Lean.instantiateMVars (← g.getType)
    let some (α, a, _) := t.eq? | Lean.throwError "not an equation"
    g.assign (Lean.mkApp2 (.const ``Eq.refl [← Lean.Meta.getLevel α]) α a)

end Soulgem
