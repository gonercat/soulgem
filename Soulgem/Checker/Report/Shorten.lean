module

public import Soulgem.Checker.Report.Short
public meta import Soulgem.Checker.Report.Short
public meta import Lean

/-! Chooses the locals for a short form of a condition. Nothing here is trusted. -/

public meta section

namespace Soulgem.R.Shorten

deriving instance Hashable for Col
deriving instance BEq, Hashable for Exp
deriving instance Lean.ToExpr for Col
deriving instance Lean.ToExpr for Exp
deriving instance Lean.ToExpr for Cnd

partial def map (f : Exp → Option Exp) (e : Exp) : Exp := (f e).getD <| match e with
  | .lit _ | .var _ => e
  | .load c a => .load c (map f a) | .shl k a => .shl k (map f a) | .shr k a => .shr k (map f a) | .low k a => .low k (map f a)
  | .ctz a => .ctz (map f a) | .drop a => .drop (map f a) | .pop a => .pop (map f a) | .text k a => .text k (map f a)
  | .add a b => .add (map f a) (map f b) | .sub a b => .sub (map f a) (map f b) | .xor a b => .xor (map f a) (map f b)
  | .mul a b => .mul (map f a) (map f b) | .shrv a b => .shrv (map f a) (map f b) | .shlv a b => .shlv (map f a) (map f b)
  | .and a b => .and (map f a) (map f b) | .or a b => .or (map f a) (map f b)

partial def mapC (f : Exp → Option Exp) : Cnd → Cnd
  | .eq a b => .eq (map f a) (map f b) | .lt a b => .lt (map f a) (map f b)
  | .and a b => .and (mapC f a) (mapC f b) | .or a b => .or (mapC f a) (mapC f b) | .not a => .not (mapC f a)

abbrev Uses := Std.HashMap Exp (Nat × Nat)

partial def count (e : Exp) (u : Uses) : Nat × Uses :=
  let (n, u) := match e with
    | .lit _ | .var _ => (1, u)
    | .load _ a | .shl _ a | .shr _ a | .low _ a | .ctz a | .drop a | .pop a | .text _ a => let (n, u) := count a u; (n + 1, u)
    | .add a b | .sub a b | .xor a b | .mul a b | .shrv a b | .shlv a b | .and a b | .or a b =>
      let (n, u) := count a u; let (n', u) := count b u; (n + n' + 1, u)
  (n, u.insert e (n, (u.getD e (0, 0)).2 + 1))

partial def countC (c : Cnd) (u : Uses) : Uses := match c with
  | .eq a b | .lt a b => (count b (count a u).2).2
  | .and a b | .or a b => countC b (countC a u)
  | .not a => countC a u

def gain (n k : Nat) : Int := k * (n - 1) - (n + 2)

partial def go (least : Int) (x : Nat) (es : Array Exp) (c : Cnd) : Array Exp × Cnd :=
  let u := es.foldl (fun u e => (count e u).2) (countC c ∅)
  let (e, g) := u.fold (fun (b, g) e (n, k) => if g < gain n k then (e, gain n k) else (b, g)) (Exp.lit 0, 0)
  if g < least then (es, c) else
    let f := fun e' => if e' == e then some (Exp.var x) else none
    go least (x + 1) (es.map (map f) |>.push e) (mapC f c)

partial def sort (k : Nat) (es : Array Exp) (c : Cnd) : List Exp × Cnd :=
  let vars (e : Exp) : List Nat := (count e ∅).2.fold (fun l e _ => match e with | .var x => if x < k then l else x :: l | _ => l) []
  let rec visit (o : Array Nat) (x : Nat) : Array Nat :=
    if o.contains x then o else (vars (es.getD (x - k) (.lit 0))).foldl visit o |>.push x
  let o := (List.range es.size).foldl (fun o i => visit o (k + i)) #[]
  let f := fun | .var x => if x < k then none else some (Exp.var (k + o.idxOf x)) | _ => none
  ((o.map fun x => map f (es.getD (x - k) (.lit 0))).toList, mapC f c)

open Lean Elab Term Meta in
elab "short% " k:num least:num c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let c ← unsafe evalConstCheck Cnd ``Cnd n
  let k := k.getNat
  let (es, c') := go least.getNat k #[] c
  let (es, c') := sort k es c'
  let ds := fills k [] es
  let (e, d, x) := (toExpr es, toExpr ds, toExpr c')
  let refl (t v : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [1]) t v
  return mkApp7 (mkConst ``Short.mk) (toExpr k) (mkConst n) e d x (refl (toTypeExpr (List Exp)) d) (refl (mkConst ``Cnd) (mkConst n))

end Soulgem.R.Shorten
