module

public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Gate.Table

/-! Lean's records behind the standard axioms, `Nat` and `False`, as version 4.38.0-rc2 has them; `tools/Fixed.lean` compares. -/

@[expose] public section

namespace Soulgem

def Version.flags : Version → Flags → Flags
  | .v310, _ => .v310 false
  | .v320, f => f

def eqRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Eq, params := [`u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))),
        nparams := 2, nindices := 1, all := [`Eq], ctors := [`Eq.refl], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false true false false true) }],
    ctors := [{
        name := `Eq.refl, params := [`u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.app (.app (.app (.const `Eq [(.param
            `u_1)]) (.bvar 1)) (.bvar 0)) (.bvar 0)))),
        induct := `Eq, cidx := 0, nparams := 2, nfields := 0, isUnsafe := false }],
    recs := [{
        name := `Eq.rec, params := [`u, `u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.pi (.pi (.bvar 1) (.pi (.app (.app
            (.app (.const `Eq [(.param `u_1)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param
            `u)))) (.pi (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param
            `u_1)]) (.bvar 2)) (.bvar 1))) (.pi (.bvar 3) (.pi (.app (.app (.app (.const `Eq
            [(.param `u_1)]) (.bvar 4)) (.bvar 3)) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1))
            (.bvar 0)))))))),
        all := [`Eq], nparams := 2, nindices := 1, nmotives := 1, nminors := 1,
        rules := [⟨`Eq.refl, 0,
          (.lam (.sort (.param `u_1)) (.lam (.bvar 0) (.lam (.pi (.bvar 1) (.pi (.app (.app (.app
            (.const `Eq [(.param `u_1)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param `u_1)])
            (.bvar 2)) (.bvar 1))) (.bvar 0)))))⟩], k := true, isUnsafe := false }] }

def iffRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Iff, params := [],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))),
        nparams := 2, nindices := 0, all := [`Iff], ctors := [`Iff.intro], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false false true true true) }],
    ctors := [{
        name := `Iff.intro, params := [],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.bvar 1) (.bvar 1)) (.pi (.pi
            (.bvar 1) (.bvar 3)) (.app (.app (.const `Iff []) (.bvar 3)) (.bvar 2)))))),
        induct := `Iff, cidx := 0, nparams := 2, nfields := 2, isUnsafe := false }],
    recs := [{
        name := `Iff.rec, params := [`u],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.app (.app (.const `Iff [])
            (.bvar 1)) (.bvar 0)) (.sort (.param `u))) (.pi (.pi (.pi (.bvar 2) (.bvar 2)) (.pi
            (.pi (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.app (.app (.app (.app (.const `Iff.intro
            []) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) (.pi (.app (.app (.const `Iff [])
            (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))),
        all := [`Iff], nparams := 2, nindices := 0, nmotives := 1, nminors := 1,
        rules := [⟨`Iff.intro, 2,
          (.lam (.sort .zero) (.lam (.sort .zero) (.lam (.pi (.app (.app (.const `Iff []) (.bvar
            1)) (.bvar 0)) (.sort (.param `u))) (.lam (.pi (.pi (.bvar 2) (.bvar 2)) (.pi (.pi
            (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.app (.app (.app (.app (.const `Iff.intro [])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) (.lam (.pi (.bvar 3) (.bvar 3)) (.lam
            (.pi (.bvar 3) (.bvar 5)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))))⟩], k :=
            false, isUnsafe := false }] }

def nonemptyRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Nonempty, params := [`u],
        type := (.pi (.sort (.param `u)) (.sort .zero)),
        nparams := 1, nindices := 0, all := [`Nonempty], ctors := [`Nonempty.intro], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 true false false false false) }],
    ctors := [{
        name := `Nonempty.intro, params := [`u],
        type := (.pi (.sort (.param `u)) (.pi (.bvar 0) (.app (.const `Nonempty [(.param `u)])
            (.bvar 1)))),
        induct := `Nonempty, cidx := 0, nparams := 1, nfields := 1, isUnsafe := false }],
    recs := [{
        name := `Nonempty.rec, params := [`u],
        type := (.pi (.sort (.param `u)) (.pi (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar
            0)) (.sort .zero)) (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
            `Nonempty.intro [(.param `u)]) (.bvar 2)) (.bvar 0)))) (.pi (.app (.const `Nonempty
            [(.param `u)]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))),
        all := [`Nonempty], nparams := 1, nindices := 0, nmotives := 1, nminors := 1,
        rules := match v with
          | .v310 => [⟨`Nonempty.intro, 1,
              (.lam (.sort (.param `u)) (.lam (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar 0))
                (.sort .zero)) (.lam (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
                `Nonempty.intro [(.param `u)]) (.bvar 2)) (.bvar 0)))) (.lam (.bvar 2) (.app
                (.bvar 1) (.bvar 0))))))⟩]
          | .v320 => [], k := false, isUnsafe := false }] }

def natRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Nat, params := [],
        type := (.sort (.succ .zero)),
        nparams := 0, nindices := 0, all := [`Nat], ctors := [`Nat.zero, `Nat.succ], nnested := 0,
        isRec := true, isUnsafe := false, flags := v.flags (.v320 false false false false true) }],
    ctors := [{
        name := `Nat.zero, params := [],
        type := (.const `Nat []),
        induct := `Nat, cidx := 0, nparams := 0, nfields := 0, isUnsafe := false },
      {
        name := `Nat.succ, params := [],
        type := (.pi (.const `Nat []) (.const `Nat [])),
        induct := `Nat, cidx := 1, nparams := 0, nfields := 1, isUnsafe := false }],
    recs := [{
        name := `Nat.rec, params := [`u],
        type := (.pi (.pi (.const `Nat []) (.sort (.param `u))) (.pi (.app (.bvar 0) (.const
            `Nat.zero [])) (.pi (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.pi (.const `Nat []) (.app
            (.bvar 3) (.bvar 0)))))),
        all := [`Nat], nparams := 0, nindices := 0, nmotives := 1, nminors := 2,
        rules := [⟨`Nat.zero, 0,
          (.lam (.pi (.const `Nat []) (.sort (.param `u))) (.lam (.app (.bvar 0) (.const
            `Nat.zero [])) (.lam (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.bvar 1))))⟩,
      ⟨`Nat.succ, 1,
          (.lam (.pi (.const `Nat []) (.sort (.param `u))) (.lam (.app (.bvar 0) (.const
            `Nat.zero [])) (.lam (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.lam (.const `Nat []) (.app
            (.app (.bvar 1) (.bvar 0)) (.app (.app (.app (.app (.const `Nat.rec [(.param `u)])
            (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))⟩], k := false, isUnsafe := false }] }

def falseRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `False, params := [],
        type := (.sort .zero),
        nparams := 0, nindices := 0, all := [`False], ctors := [], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false false false false true) }],
    ctors := [],
    recs := [{
        name := `False.rec, params := [`u],
        type := (.pi (.pi (.const `False []) (.sort (.param `u))) (.pi (.const `False []) (.app
            (.bvar 1) (.bvar 0)))),
        all := [`False], nparams := 0, nindices := 0, nmotives := 1, nminors := 0,
        rules := [], k := false, isUnsafe := false }] }

def propextRaw : Tree :=
  (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.app (.app (.const `Iff []) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const `Eq [(.succ .zero)]) (.sort .zero)) (.bvar 2)) (.bvar 1)))))

def choiceRaw : Tree :=
  (.pi (.sort (.param `u)) (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar 0)) (.bvar 1)))

def quotSoundRaw (v : Version) : Tree :=
  (.pi (.sort (.param `u)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.pi (.bvar 1) (.pi
            (.bvar 2) (.pi (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.const
            `Eq [v.quotSort (.param `u)]) (.app (.app (.const `Quot [(.param `u)])
            (.bvar 4)) (.bvar 3))) (.app (.app (.app (.const `Quot.mk [(.param `u)]) (.bvar 4))
            (.bvar 3)) (.bvar 2))) (.app (.app (.app (.const `Quot.mk [(.param `u)]) (.bvar 4))
            (.bvar 3)) (.bvar 1))))))))

def fixedRecord (v : Version) (c : Name) : Option RawDecl :=
  if c = `Eq then some (.block (eqRaw v))
  else if c = `Iff then some (.block (iffRaw v))
  else if c = `Nonempty then some (.block (nonemptyRaw v))
  else if c = `Nat then some (.block (natRaw v))
  else if c = `False then some (.block (falseRaw v))
  else if c = `Quot then some .quot
  else if c = `propext then some (.axiom [] propextRaw)
  else if c = `Classical.choice then some (.axiom [`u] choiceRaw)
  else if c = `Quot.sound then some (.axiom [`u] (quotSoundRaw v))
  else none

def Table.fixed (Φ : Table) : Name → Option RawDecl := fixedRecord Φ.version

end Soulgem
