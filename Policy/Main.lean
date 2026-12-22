import Policy.Run

/-! # `policy`: P's counts on an export (C6) -/

open Lean Soulgem.Policy Soulgem.Policy.Run
namespace Soulgem.Policy.Main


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
      let some (.ctorInfo c) := E[`Nat.succ]? | throw <| .userError "plant: Nat.succ is not a constructor in E"
      let nat : Expr := .const `Nat []
      let ty : Expr := .forallE `n nat (.app (.lam `x nat nat .default) (.const `Nat.zero [])) .default
      return E.insert `Nat.succ (.ctorInfo { c with type := ty })
  | "3a" =>
      let some (.inductInfo I) := E[`Bool]? | throw <| .userError "plant: Bool is not an inductive in E"
      return E.insert `Soulgem.PlantDangling (.inductInfo { I with name := `Soulgem.PlantDangling, ctors := [] })
  | "3i" | "3n" | "3r" | "3f" =>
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
  | "du" | "dc" => return E
  | "lx" | "lm" | "ld" => return E
  | w => throw <| .userError s!"plant: unknown clause '{w}' (expected 1, b, 10, 3, 3a, 3i, 3n, 3r, 3f, 3u, 3e, 6, 5, x5, du, dc, lx, lm or ld)"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: policy E.ndjson [--plant 1|b|10|3|3a|3i|3n|3r|3f|3u|3e|6|5|x5|du|dc|lx|lm|ld]"
  let (ePath, plantW) ← match args with
    | [e] => pure (e, none)
    | [e, "--plant", w] => pure (e, some w)
    | _ => IO.eprintln s!"{usage}; got {args}"; return 2
  let E ← parseE ePath
  let Em ← match plantW with
    | some w => do IO.println s!"PLANT {w}"; plant w E.constMap
    | none => pure E.constMap
  evalOn Em plantW

end Soulgem.Policy.Main

def main (args : List String) : IO UInt32 := Soulgem.Policy.Main.main args
