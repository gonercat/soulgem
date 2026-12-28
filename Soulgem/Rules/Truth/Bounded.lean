module

public import Soulgem.Rules.Truth.Numerals
public import Soulgem.Rules.Truth.MeaningFun

/-! What our rules prove within a fixed budget is true. A model of height `B` has `B + 1` universes and covers budgets up to `B - 3`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

height_theorem 1000000

theorem true_1000000 : TrueUpTo 1000000 := height_1000000.true

end OwnTheory
