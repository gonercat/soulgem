module

public import Lean4Lean.Theory.VEnv

@[expose] public section

namespace Lean4Lean

def eqConst : VConstant :=
  { uvars := 1,
    type := .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) }
def quotConst : VConstant :=
  { uvars := 1,
    type := .forallE (.sort (.param 0))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.param 0))) }
def quotMkConst : VConstant :=
  { uvars := 1,
    type := .forallE (.sort (.param 0))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.bvar 1) (.app (.app (.const `Quot [.param 0]) (.bvar 2)) (.bvar 1)))) }
def quotLiftConst : VConstant :=
  { uvars := 2,
    type := .forallE (.sort (.param 0))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort (.param 1))
          (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE
              (.forallE (.bvar 3) (.forallE (.bvar 4) (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.const `Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
                  (.app (.bvar 3) (.bvar 1))))))
              (.forallE (.app (.app (.const `Quot [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 3)))))) }
def quotIndConst : VConstant :=
  { uvars := 1,
    type := .forallE (.sort (.param 0))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.forallE (.app (.app (.const `Quot [.param 0]) (.bvar 1)) (.bvar 0)) (.sort .zero))
          (.forallE
            (.forallE (.bvar 2)
              (.app (.bvar 1) (.app (.app (.app (.const `Quot.mk [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
            (.forallE (.app (.app (.const `Quot [.param 0]) (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))) }
def quotDefEq : VDefEq :=
  { uvars := 2,
    lhs := .lam (.sort (.param 0))
      (.lam (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.lam (.sort (.param 1))
          (.lam (.forallE (.bvar 2) (.bvar 1))
            (.lam
              (.forallE (.bvar 3) (.forallE (.bvar 4) (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.const `Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
                  (.app (.bvar 3) (.bvar 1))))))
              (.lam (.bvar 4)
                (.app (.app (.app (.app (.app (.app (.const `Quot.lift [.param 0, .param 1]) (.bvar 5))
                  (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
                  (.app (.app (.app (.const `Quot.mk [.param 0]) (.bvar 5)) (.bvar 4)) (.bvar 0)))))))),
    rhs := .lam (.sort (.param 0))
      (.lam (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.lam (.sort (.param 1))
          (.lam (.forallE (.bvar 2) (.bvar 1))
            (.lam
              (.forallE (.bvar 3) (.forallE (.bvar 4) (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.const `Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
                  (.app (.bvar 3) (.bvar 1))))))
              (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0))))))),
    type := .forallE (.sort (.param 0))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
        (.forallE (.sort (.param 1))
          (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE
              (.forallE (.bvar 3) (.forallE (.bvar 4) (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.const `Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
                  (.app (.bvar 3) (.bvar 1))))))
              (.forallE (.bvar 4) (.bvar 3)))))) }

def VEnv.QuotReady (env : VEnv) : Prop :=
  env.constants ``Eq = some eqConst

def VEnv.addQuot (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Quot quotConst
  let env ← env.addConst ``Quot.mk quotMkConst
  let env ← env.addConst ``Quot.lift quotLiftConst
  let env ← env.addConst ``Quot.ind quotIndConst
  env.addDefEq quotDefEq
