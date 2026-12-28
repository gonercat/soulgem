module

public import Soulgem.Checker.Infer.InferappOk
public import Soulgem.Checker.Infer.InferOk
public import Soulgem.Checker.Infer.ProjtyOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k n I D sp t : Nat} {m : Mem} {G : Ghost}
  {E τ : Nat → Nat} {tt A : Tree} {ps : List Name} {us : List RawLevel}

variable (O : Outs0 B X)
include O

theorem infers (k : Nat) : Infers B (IP X) k := by
  have O := O.outs
  induction k using Nat.strongRecOn with
  | _ k ih => exact {
      infer := infer_ok O ih
      typed := typed_ok O ih
      inferapp := inferapp_ok O ih
      check := check_ok O ih
      checkin := checkin_ok O ih
      lamok := lamok_ok O ih
      sort := sort_ok O ih
      letv := letv_ok O ih
      pushvar := pushvar_ok O ih
      push := push_ok O.hosts O.spares fun j _ => (O.inside j).scope
      owe := owe_ok O.hosts }

end Soulgem.R
