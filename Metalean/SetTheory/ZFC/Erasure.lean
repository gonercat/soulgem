/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetTheory.ZFC.Aczel

public section

namespace Metalean

open ZFSet

@[expose] noncomputable def propVal (level : Nat) (value : ZFSet) : ZFSet := if level = 0 then proof else value

@[simp] theorem propVal_zero (value : ZFSet) : propVal 0 value = proof := ite_eq_left rfl

@[simp] theorem propVal_succ (level : Nat) (value : ZFSet) :
    propVal (level + 1) value = value :=
  ite_eq_right (Nat.succ_ne_zero level)

theorem propVal_of_ne_zero {level : Nat} (h : level ≠ 0) (value : ZFSet) :
    propVal level value = value :=
  ite_eq_right h

@[expose] noncomputable def propSet (level : Nat) (carrier : ZFSet) : ZFSet :=
  if level = 0 then squash carrier else carrier

@[simp] theorem propSet_succ (level : Nat) (carrier : ZFSet) :
    propSet (level + 1) carrier = carrier :=
  ite_eq_right (Nat.succ_ne_zero level)

end Metalean
