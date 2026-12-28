import Soulgem.Compiler.Gen
import Lean

/-! Generated code and hints as terms, for the kernel. -/

namespace Soulgem.C

open Lean

inductive Tree
  | leaf (a : Option I)
  | node (k : Nat) (l r : Tree)

local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩

deriving instance ToExpr for Gpr, R.Col, R.Exp, R.Fn, R.Cnd, R.Stmt, Ad, Opd, Bin, CC, I, Pl, Val, Fact, St, FnI, Tree
deriving instance ToExpr for HC
deriving instance ToExpr for H, G

/-- The compiler's result: instructions, table of procedures, hints for the checks. -/
abbrev Built := Array I × List (R.Fn × FnI) × List (R.Fn × H)

/-- The texts of the loader and the search by number, and the compiler's result, for the files that import the ones that made them. -/
initialize ownTexts : SimplePersistentEnvExtension R.Stmt (Array R.Stmt) ←
  registerSimplePersistentEnvExtension { addEntryFn := .push, addImportedFn := (·.flatten) }
initialize built : SimplePersistentEnvExtension Built (Option Built) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ => some, addImportedFn := (·.flatten[0]?) }

end Soulgem.C

namespace Soulgem

/-- A table: `two m l r` has the keys below `m` on the left. -/
inductive Tab (α : Type)
  | one (x : α)
  | two (mid : Nat) (l r : Tab α)

/-- By recursors, for the kernel. -/
noncomputable def Tab.get {α : Type} (t : Tab α) (i : Nat) : α :=
  t.rec (motive := fun _ => α) (fun x => x) fun m _ _ l r => (Nat.blt i m).rec (motive := fun _ => α) r l

def Tab.leaves {α : Type} : Tab α → List α
  | .one x => [x]
  | .two _ l r => l.leaves ++ r.leaves

theorem Tab.get_mem {α : Type} (i : Nat) : ∀ t : Tab α, t.get i ∈ t.leaves
  | .one _ => .head _
  | .two m l r => by
    change (Nat.blt i m).rec (motive := fun _ => α) (r.get i) (l.get i) ∈ _
    cases Nat.blt i m
    · exact List.mem_append_right _ (get_mem i r)
    · exact List.mem_append_left _ (get_mem i l)

open Lean in
partial def Tab.expr (α : Expr) (a : Array (Nat × Expr)) : Expr :=
  if a.size ≤ 1 then mkApp2 (mkConst ``Tab.one) α (a[0]?.getD default).2
  else let m := a.size / 2; mkApp4 (mkConst ``Tab.two) α (mkRawNatLit a[m]!.1) (expr α (a.extract 0 m)) (expr α (a.extract m a.size))

end Soulgem
