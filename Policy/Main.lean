import Policy.Run

/-!
# `policy`: P's counts on an export

`policy E.ndjson [--plant N]` parses the export with R's parser (`LeanExport.parseStream`) and prints, per clause, the
number of violations and the first names, then `P: true|false`. P compares `E` with the pinned literal, so
no baseline file is read. The evaluator is a convenience outside the claim; the claim binary (`sgcheck-u usweep`) runs
the same evaluation; this one carries the plants.

Checks against a vacuous zero, each printed: the literal's entries and distinct names; whether it is closed under
`refs`; the inductives clause 3 read; a differential of `ciEq` against the opaque `Expr.eqv`/`Level.beq` equality
Replay uses on every pinned entry (the literal against `E`) and on neighbouring pairs of the sorted literal, and of P's
`usedConsts` against Replay's `getUsedConstantsAsSet` on every declaration of `E`; a disagreement in either refuses
the verdict (`P: not evaluated`, exit 3), since the run P reads is R's only if the two agree; `--plant du` and `--plant dc` add one planted disagreement to the used-constants and `ciEq` differentials, each of
which must give exit 3; `--plant N` perturbs `E`'s parse in memory so that clause N must report a violation (1: a
changed `Nat.add` value, which clause L sees; 10: `Nat.add` erased; 3: a block member with a wrong `all`; 5: a
`quotInfo` under another name; x5: `Nat.succ`'s type names `Nat.zero`, which the X5 census must list), and `--plant b`
renames every binder of `Nat.add`'s type and value, which P must still admit (binder names are outside its equality).
Clause 2 (keyed names in `B_K`) is the kernel's `keyedNames_pinned`, so no plant of it runs here.

Info line `X5`: the constructors whose type names a constructor of their own block.
-/

open Lean Soulgem.Policy Soulgem.Policy.Run

/-- Every binder name replaced, for plant `b`. -/
def renameBinders : Expr → Expr
  | .lam _ t b bi => .lam `planted (renameBinders t) (renameBinders b) bi
  | .forallE _ t b bi => .forallE `planted (renameBinders t) (renameBinders b) bi
  | .app f a => .app (renameBinders f) (renameBinders a)
  | .letE _ t v b nd => .letE `planted (renameBinders t) (renameBinders v) (renameBinders b) nd
  | .mdata m e => .mdata m (renameBinders e)
  | .proj s i e => .proj s i (renameBinders e)
  | e => e

def plant (which : String) (E : Env) : IO Env := do
  let some (.defnInfo d) := E[`Nat.add]? | throw <| .userError "plant: Nat.add is not a definition in E"
  match which with
  | "1" => return E.insert `Nat.add (.defnInfo { d with value := .mdata {} d.value })
  | "b" =>
      let d' : DefinitionVal := { d with type := renameBinders d.type, value := renameBinders d.value }
      return E.insert `Nat.add (.defnInfo d')
  | "10" => return E.erase `Nat.add
  | "3" =>
      let some (.inductInfo I) := E[`Nat]? | throw <| .userError "plant: Nat is not an inductive in E"
      return E.insert `Nat (.inductInfo { I with all := I.all ++ [`Bool] })
  | "5" =>
      let some (.quotInfo q) := E[`Quot]? | throw <| .userError "plant: Quot is not a quotInfo in E"
      return E.insert `Soulgem.PlantQuot (.quotInfo { q with name := `Soulgem.PlantQuot })
  | "x5" =>
      -- Census control: `Nat.succ`'s type gains a mention of its sibling `Nat.zero` (through a constant function),
      -- so `x5Census` must list `Nat.succ`.
      let some (.ctorInfo c) := E[`Nat.succ]? | throw <| .userError "plant: Nat.succ is not a constructor in E"
      let nat : Expr := .const `Nat []
      let ty : Expr := .forallE `n nat (.app (.lam `x nat nat .default) (.const `Nat.zero [])) .default
      return E.insert `Nat.succ (.ctorInfo { c with type := ty })
  | "3a" =>
      -- A header outside its own `all` (`Bool`'s block, no constructors): every other clause-3 check passes, and
      -- R exits 0 without it (its plant X).
      let some (.inductInfo I) := E[`Bool]? | throw <| .userError "plant: Bool is not an inductive in E"
      return E.insert `Soulgem.PlantDangling (.inductInfo { I with name := `Soulgem.PlantDangling, ctors := [] })
  | "3i" | "3n" | "3r" | "3f" =>
      -- One computed field of a safe inductive outside the literal (so clause 1 cannot fire) perturbed: clause 3's
      -- computed-field bullet must name it.
      let cands : Array Name := (E.toArray.filterMap fun ((n, c) : Name × ConstantInfo) => match c with
        | .inductInfo I => if I.isUnsafe || litMap.contains n then none else some n
        | _ => none).qsort Name.lt
      let some n := cands[0]? | throw <| .userError "plant: no safe inductive outside the literal"
      let some (ConstantInfo.inductInfo I) := (E[n]? : Option ConstantInfo) | throw <| .userError s!"plant: {n} vanished"
      let I' := match which with
        | "3i" => { I with numIndices := I.numIndices + 1 }
        | "3n" => { I with numNested := I.numNested + 1 }
        | "3r" => { I with isRec := !I.isRec }
        | _ => { I with isReflexive := !I.isReflexive }
      IO.println s!"PLANT target {n}"
      return E.insert n (.inductInfo I')
  | "3u" | "3e" | "6" =>
      -- Dodges of a Replay action's precondition, each jointly with a change of what the action would vouch for, on
      -- the first two safe inductives outside the literal (X, Y).
      -- 3u: X's and X.rec's `numIndices` raised, X.rec made unsafe with `all = []`, so
      --   Replay skips X.rec (Replay.lean:182) and never compares it.
      -- 3e: the same raise, with X.rec left safe but listed in Y's `all`, so Replay erases it from `remaining`
      --   (:106-108) and never compares it; Replay's skip rule alone does not see this one.
      -- 6: a safe theorem outside the literal listed in Y's `all`: erased the same way, it is never sent as given.
      let cands : Array Name := (E.toArray.filterMap fun ((n, c) : Name × ConstantInfo) => match c with
        | .inductInfo I => if I.isUnsafe || litMap.contains n then none else some n
        | _ => none).qsort Name.lt
      let (some x, some y) := (cands[0]?, cands[1]?) | throw <| .userError "plant: fewer than two safe inductives outside the literal"
      let some (ConstantInfo.inductInfo X) := (E[x]? : Option ConstantInfo) | throw <| .userError s!"plant: {x} vanished"
      let some (ConstantInfo.inductInfo Y) := (E[y]? : Option ConstantInfo) | throw <| .userError s!"plant: {y} vanished"
      let some (ConstantInfo.recInfo R) := (E[Name.str x "rec"]? : Option ConstantInfo)
        | throw <| .userError s!"plant: {x}.rec is not a recursor in E"
      let raised := E.insert x (.inductInfo { X with numIndices := X.numIndices + 1 })
      match which with
      | "3u" =>
        IO.println s!"PLANT target {x}"
        return (raised.insert R.name (.recInfo { R with numIndices := R.numIndices + 1, isUnsafe := true, all := [] }))
      | "3e" =>
        IO.println s!"PLANT target {x} via {y}"
        return ((raised.insert R.name (.recInfo { R with numIndices := R.numIndices + 1 })).insert y
          (.inductInfo { Y with all := Y.all ++ [R.name] }))
      | _ =>
        let thms : Array Name := (E.toArray.filterMap fun ((n, c) : Name × ConstantInfo) => match c with
          | .thmInfo _ => if litMap.contains n then none else some n
          | _ => none).qsort Name.lt
        let some t := thms[0]? | throw <| .userError "plant: no theorem outside the literal"
        IO.println s!"PLANT target {t} via {y}"
        return E.insert y (.inductInfo { Y with all := Y.all ++ [t] })
  | "du" | "dc" => return E  -- the differential gate's plants act on the comparison, not on the parse (`main`)
  | "lx" | "lm" | "ld" => return E  -- act on the literal-provenance comparison in `evalOn`
  | w => throw <| .userError s!"plant: unknown clause '{w}' (expected 1, b, 10, 3, 3a, 3i, 3n, 3r, 3f, 3u, 3e, 6, 5, x5, du, dc, lx, lm or ld)"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: policy E.ndjson [--plant 1|b|10|3|3a|3i|3n|3r|3f|3u|3e|6|5|x5|du|dc|lx|lm|ld]"
  let (ePath, plantW) ← match args with
    | [e] => pure (e, none)
    | [e, "--plant", w] => pure (e, some w)
    | _ => IO.eprintln s!"{usage}; got {args}"; return 2
  let some E ← parseE ePath | return 3
  let Em ← match plantW with
    | some w => do IO.println s!"PLANT {w}"; plant w E.constMap
    | none => pure E.constMap
  evalOn Em plantW
