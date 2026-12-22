import Checks.V436.Iter
import Lean.Elab.Term

open Lean Elab Term in
elab "private_const% " m:ident n:ident : term => do
  let c := (Name.mkNum (`_private ++ m.getId) 0) ++ n.getId
  let some i := (← getEnv).find? c | throwError "unknown private constant {c}"
  return mkConst c (i.levelParams.map mkLevelParam)

namespace V436.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher
open _root_.String.Slice.Pattern _root_.String.Slice.Pattern.ToForwardSearcher

variable {ρ : Type} (pat : ρ)

@[instance_reducible]
def instIteratorLoopIdSearchStep {s : _root_.String.Slice} [ForwardPattern pat] :
    _root_.Std.IteratorLoop (DefaultForwardSearcher pat s) Id Id :=
  V436.Std.IteratorLoop.defaultImplementation

end V436.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher

namespace V436.Lean.Name
open _root_.Lean _root_.Lean.Name

@[inline]
def escapePart (s : _root_.String) (force : Bool := false) : Option _root_.String :=
  letI := @V436.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep
  if h : s.utf8ByteSize > 0 then
    if !force && (private_const% Init.Data.ToString.Name Lean.Name.needsNoEscape) s h then
      some s
    else if s.any isIdEndEscape then
      none
    else
      some <| (private_const% Init.Data.ToString.Name Lean.Name.escape) s
  else
    some <| (private_const% Init.Data.ToString.Name Lean.Name.escape) s

variable (sep : _root_.String) (escape : Bool) in
@[specialize isToken]
def toStringWithSep (n : _root_.Lean.Name) (isToken : _root_.String → Bool := fun _ => false) : _root_.String :=
  match n with
  | anonymous       => "[anonymous]"
  | str anonymous s => maybeEscape s (isToken s)
  | num anonymous v => toString v
  | str n s         =>
    let r := toStringWithSep n isToken
    let r' := r ++ sep ++ (maybeEscape s false)
    if escape && isToken r' then r ++ sep ++ (maybeEscape s true) else r'
  | num n v         => toStringWithSep n (isToken := fun _ => false) ++ sep ++ Nat.repr v
where
  maybeEscape s force := if escape then V436.Lean.Name.escapePart s force |>.getD s else s

end V436.Lean.Name

namespace V436

open _root_.String.Slice.Pattern _root_.String.Slice.Pattern.ToForwardSearcher in
theorem String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep_eq_core {ρ : Type} (pat : ρ) [i : ForwardPattern pat] [StrictForwardPattern pat] :
    (fun s => @V436.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep ρ pat s i) =
      fun s => @_root_.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep ρ pat s i := by
  funext s
  apply _root_.Std.IteratorLoop.ext
  funext lift' γ' Pl it init f'
  exact V436.Std.IterM.DefaultConsumers.forIn'_eq_core _ _ _ _root_.Std.IteratorLoop.wellFounded_of_finite _ _ _ _ _

theorem Lean.Name.escapePart_eq_core : @V436.Lean.Name.escapePart = @_root_.Lean.Name.escapePart := by
  funext s force
  unfold V436.Lean.Name.escapePart _root_.Lean.Name.escapePart
  rw [String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep_eq_core]

theorem Lean.Name.toStringWithSep.maybeEscape_eq_core :
    @V436.Lean.Name.toStringWithSep.maybeEscape =
      private_const% Init.Data.ToString.Name Lean.Name.toStringWithSep.maybeEscape := by
  funext escape s force
  show (if escape then V436.Lean.Name.escapePart s force |>.getD s else s) =
    (if escape then _root_.Lean.Name.escapePart s force |>.getD s else s)
  rw [Lean.Name.escapePart_eq_core]

theorem Lean.Name.toStringWithSep.eq436 : @V436.Lean.Name.toStringWithSep = @_root_.Lean.Name.toStringWithSep := by
  funext sep escape n isToken
  induction n generalizing isToken with
  | anonymous => rfl
  | str p s ih =>
    cases p with
    | anonymous =>
      simp only [V436.Lean.Name.toStringWithSep, _root_.Lean.Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape_eq_core]
    | str q t =>
      simp only [V436.Lean.Name.toStringWithSep, _root_.Lean.Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape_eq_core, ih]
    | num q v =>
      simp only [V436.Lean.Name.toStringWithSep, _root_.Lean.Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape_eq_core, ih]
  | num p v ih =>
    cases p with
    | anonymous => rfl
    | str q t =>
      simp only [V436.Lean.Name.toStringWithSep, _root_.Lean.Name.toStringWithSep, ih]
    | num q w =>
      simp only [V436.Lean.Name.toStringWithSep, _root_.Lean.Name.toStringWithSep, ih]

end V436
