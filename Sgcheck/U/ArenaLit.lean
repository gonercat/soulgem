module

public import Sgcheck.U.ArenaAx
public import Sgcheck.ByteLit

@[expose] public section

/-! Byte array literals: each `_litb` constant gets a definition by `byteLitExpr`, placed before its first user -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK

def belowB (n : Nat) : SNode → Bool
  | .app f a | .lam _ f a _ | .pi _ f a _ => f < n && a < n
  | .letE _ t v b _ => t < n && v < n && b < n
  | .proj _ _ e => e < n
  | _ => true

/-- The nodes of `byteLitExpr bs` then of `ByteArray`, numbered from `b`. -/
def byteLitNodes (b : Nat) (bs : List UInt8) : List SNode :=
  let (xs, l, n) := bs.foldr (init := ((#[] : Array SNode), b + 2, b + 6)) fun x (xs, l, n) =>
    (xs ++ #[.lit (.natVal x.toNat), .app (b + 5) n, .app (b + 4) (n + 1), .app (n + 2) l], n + 3, n + 4)
  [.const ``UInt8 [], .const ``List.nil [.zero], .app (b + 1) b, .const ``List.cons [.zero], .app (b + 3) b,
    .const ``UInt8.ofNat []] ++ xs.toList ++
  [.const ``Array.mk [.zero], .app n b, .app (n + 1) l, .const ``ByteArray.mk [], .app (n + 3) (n + 2),
    .const ``ByteArray []]

def pushAll (d : Dec) : List SNode → Option Dec
  | [] => some d
  | x :: xs => if belowB d.exprs.size x then pushAll (pushNode d x).1 xs else none

def litDecl (n : Name) (t v : Expr) : KDecl :=
  ⟨.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe, all := [n] }, []⟩

def addLit (d : Dec) (nm : Name) : Option Dec :=
  match Rd.byteLitBytes? nm with
  | none => none
  | some bs =>
    let ns := byteLitNodes d.exprs.size bs.toList
    let t := d.exprs.size + ns.length - 1
    let v := d.exprs.size + ns.length - 2
    match pushAll d ns with
    | none => none
    | some d' =>
      if t < d'.exprs.size ∧ v < d'.exprs.size then
        some { d' with out := d'.out.push (litDecl nm (tmOfE d'.exprs t) (tmOfE d'.exprs v)),
                       eids := d'.eids.push #[t, v] }
      else none

def litsOf (ex : Array Expr) (c : Array Nat) (done : NameSet) : List Name :=
  (c.foldl (init := (done, #[])) fun acc i => (tmOfE ex i).foldConsts acc fun nm (s, r) =>
    if (Rd.byteLitBytes? nm).isSome && !s.contains nm then (s.insert nm, r.push nm) else (s, r)).2.toList

def litStep (d : Dec) (acc : Dec × NameSet) (n : Nat) : Option (Dec × NameSet) :=
  match d.out[n]?, d.eids[n]? with
  | some k, some c =>
    let ls := litsOf d.exprs c acc.2
    (ls.foldlM addLit acc.1).map fun a =>
      ({ a with out := a.out.push k, eids := a.eids.push c }, ls.foldl NameSet.insert acc.2)
  | _, _ => none

def litFailure (d : Dec) : String := Id.run do
  let mut acc : Dec × NameSet := ({ d with out := #[], eids := #[] }, {})
  for n in List.range d.out.size do
    if let some a := litStep d acc n then acc := a; continue
    let some c := d.eids[n]? | return s!"declaration {n}: no expression ids"
    let mut dl := acc.1
    for nm in litsOf d.exprs c acc.2 do
      let some dl' := addLit dl nm | return s!"declaration {n}: byte array literal {nm}: nodes not placeable"
      dl := dl'
    return s!"declaration {n}: not placeable"
  return "every declaration placed"

def realizeByteLits (d : Dec) : Except String Dec :=
  if d.profile.byteLits && d.hasByteLit then
    match (List.range d.out.size).foldlM (litStep d) ({ d with out := #[], eids := #[] }, {}) with
    | some r => .ok r.1
    | none => .error s!"realizeByteLits: {litFailure d}"
  else .ok d

example : (pushAll {} (byteLitNodes 0 [7, 255])).map (fun d => (tmOfE d.exprs 18, tmOfE d.exprs 19)) =
    some (byteLitExpr [7, 255], .const ``ByteArray []) := rfl

end Sgcheck.U.Sweep
