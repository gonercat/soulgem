module

public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Gate.Table

/-! Lean's records behind the standard axioms, `Nat` and `False`, as version 4.38.0-rc2 has them; `tools/Fixed.lean` compares. -/

@[expose] public section

namespace Soulgem

def Version.flags : Version → Flags → Flags
  | .v310, _ => .v310 false
  | .v320, f => f

/-- The name of the level of a motive, as Lean makes it for a type with the level parameter `p`. -/
def motiveLevel : Name → Name
  | .str .anonymous "u" => `u_1
  | _ => `u

/-- `p` is the name of the level parameter. -/
def eqRaw (v : Version) (p : Name) : RawBlock :=
  {
    types := [{
        name := `Eq, params := [p],
        type := (.pi (.sort (.param p)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))),
        nparams := 2, nindices := 1, all := [`Eq], ctors := [`Eq.refl], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false true false false true) }],
    ctors := [{
        name := `Eq.refl, params := [p],
        type := (.pi (.sort (.param p)) (.pi (.bvar 0) (.app (.app (.app (.const `Eq [(.param p)]) (.bvar 1)) (.bvar 0)) (.bvar 0)))),
        induct := `Eq, cidx := 0, nparams := 2, nfields := 0, isUnsafe := false }],
    recs := [{
        name := `Eq.rec, params := [motiveLevel p, p],
        type := (.pi (.sort (.param p)) (.pi (.bvar 0) (.pi (.pi (.bvar 1) (.pi (.app (.app
            (.app (.const `Eq [(.param p)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param (motiveLevel p))))) (.pi (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param p)]) (.bvar 2)) (.bvar 1))) (.pi (.bvar 3) (.pi (.app (.app (.app (.const `Eq
            [(.param p)]) (.bvar 4)) (.bvar 3)) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1))
            (.bvar 0)))))))),
        all := [`Eq], nparams := 2, nindices := 1, nmotives := 1, nminors := 1,
        rules := [⟨`Eq.refl, 0,
          (.lam (.sort (.param p)) (.lam (.bvar 0) (.lam (.pi (.bvar 1) (.pi (.app (.app (.app
            (.const `Eq [(.param p)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param (motiveLevel p)))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param p)])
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

def nonemptyRaw (v : Version) (p : Name) : RawBlock :=
  {
    types := [{
        name := `Nonempty, params := [p],
        type := (.pi (.sort (.param p)) (.sort .zero)),
        nparams := 1, nindices := 0, all := [`Nonempty], ctors := [`Nonempty.intro], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 true false false false false) }],
    ctors := [{
        name := `Nonempty.intro, params := [p],
        type := (.pi (.sort (.param p)) (.pi (.bvar 0) (.app (.const `Nonempty [(.param p)])
            (.bvar 1)))),
        induct := `Nonempty, cidx := 0, nparams := 1, nfields := 1, isUnsafe := false }],
    recs := [{
        name := `Nonempty.rec, params := [p],
        type := (.pi (.sort (.param p)) (.pi (.pi (.app (.const `Nonempty [(.param p)]) (.bvar
            0)) (.sort .zero)) (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
            `Nonempty.intro [(.param p)]) (.bvar 2)) (.bvar 0)))) (.pi (.app (.const `Nonempty
            [(.param p)]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))),
        all := [`Nonempty], nparams := 1, nindices := 0, nmotives := 1, nminors := 1,
        rules := match v with
          | .v310 => [⟨`Nonempty.intro, 1,
              (.lam (.sort (.param p)) (.lam (.pi (.app (.const `Nonempty [(.param p)]) (.bvar 0))
                (.sort .zero)) (.lam (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
                `Nonempty.intro [(.param p)]) (.bvar 2)) (.bvar 0)))) (.lam (.bvar 2) (.app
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

def choiceRaw (p : Name) : Tree :=
  (.pi (.sort (.param p)) (.pi (.app (.const `Nonempty [(.param p)]) (.bvar 0)) (.bvar 1)))

def quotSoundRaw (v : Version) (p : Name) : Tree :=
  (.pi (.sort (.param p)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.pi (.bvar 1) (.pi
            (.bvar 2) (.pi (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.const
            `Eq [v.quotSort (.param p)]) (.app (.app (.const `Quot [(.param p)])
            (.bvar 4)) (.bvar 3))) (.app (.app (.app (.const `Quot.mk [(.param p)]) (.bvar 4))
            (.bvar 3)) (.bvar 2))) (.app (.app (.app (.const `Quot.mk [(.param p)]) (.bvar 4))
            (.bvar 3)) (.bvar 1))))))))

def fixedRecord (v : Version) (p c : Name) : Option RawDecl :=
  if c = `Eq then some (.block (eqRaw v p))
  else if c = `Iff then some (.block (iffRaw v))
  else if c = `Nonempty then some (.block (nonemptyRaw v p))
  else if c = `Nat then some (.block (natRaw v))
  else if c = `False then some (.block (falseRaw v))
  else if c = `Quot then some .quot
  else if c = `propext then some (.axiom [] propextRaw)
  else if c = `Classical.choice then some (.axiom [p] (choiceRaw p))
  else if c = `Quot.sound then some (.axiom [p] (quotSoundRaw v p))
  else none

/-- The first level parameter. -/
def RawDecl.level : RawDecl → Name
  | .axiom ps _ => ps.headD `u
  | .block b => (b.types.head?.map (·.params.headD `u)).getD `u
  | _ => `u

def Table.levelOf (Φ : Table) (c : Name) : Name := ((Φ.decl c).map (·.level)).getD `u

/-- Lean's record for `c`, with the level parameter that the table has there. -/
def Table.fixed (Φ : Table) (c : Name) : Option RawDecl := fixedRecord Φ.version (Φ.levelOf c) c

theorem Table.fixed_of {Φ : Table} {c : Name} {d : RawDecl} (h : Φ.decl c = some d) (hd : fixedRecord Φ.version d.level c = some d) :
    Φ.decl c = Φ.fixed c := by
  rw [Table.fixed, Table.levelOf, h]; exact hd.symm

theorem fixedRecord_cases {f : Version} {p h : Name} {d : RawDecl} (hd : fixedRecord f p h = some d) :
    (h = `Eq ∧ d = .block (eqRaw f p)) ∨ (h = `Iff ∧ d = .block (iffRaw f)) ∨
    (h = `Nonempty ∧ d = .block (nonemptyRaw f p)) ∨ (h = `Nat ∧ d = .block (natRaw f)) ∨
    (h = `False ∧ d = .block (falseRaw f)) ∨ (h = `Quot ∧ d = .quot) ∨
    (h = `propext ∧ d = .axiom [] propextRaw) ∨
    (h = `Classical.choice ∧ d = .axiom [p] (choiceRaw p)) ∨
    (h = `Quot.sound ∧ d = .axiom [p] (quotSoundRaw f p)) := by
  unfold fixedRecord at hd
  (repeat' split at hd) <;> cases hd <;> simp [*]

theorem home_of_fixed {p h c : Name} {v : Version} {d : RawDecl} (hd : fixedRecord v p h = some d)
    (hc : c ∈ d.declares h) (hs : c ∈ [`Eq, `Iff, `Nonempty, `Quot]) : h = c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases fixedRecord_cases hd with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    rcases hs with rfl | rfl | rfl | rfl <;>
    simp_all [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw,
      nonemptyRaw, natRaw, falseRaw, quotNames]

end Soulgem
