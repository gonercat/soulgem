/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Fin
public import Metalean.SetTheory.ZFC.Aczel

@[expose] public noncomputable section

namespace Metalean

namespace ZFSet

universe u

variable {k m n : Nat}

def Aczel.apps (f : ZFSet) (args : Fin k → ZFSet) : ZFSet :=
  Fin.foldl k (fun f i => app f (args i)) f

@[simp] theorem Aczel.apps_snoc (f : ZFSet) (args : Fin k → ZFSet) (a : ZFSet) :
    apps f (Fin.snoc args a) = app (apps f args) a := by
  unfold apps
  rw [_root_.Fin.foldl_succ_last]
  simp

end ZFSet

end Metalean
