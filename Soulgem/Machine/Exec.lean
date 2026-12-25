import Soulgem.Machine.Linux
import Kraken.X64.Registers

set_option autoImplicit true

namespace Soulgem.X86

deriving instance Lean.ToExpr for Dec, Fetched

open Lean Elab Command in
/-- `decode_table NAME IMG BASE FIRST LAST`: one theorem `NAME_<address>` per instruction between two offsets. -/
elab "decode_table " nm:ident img:term:max e:ident base:num first:num last:num : command => do
  let bytes ← liftTermElabM do
    unsafe Meta.evalExpr Bytes (mkConst ``Bytes) (← Term.elabTerm img (some (mkConst ``Bytes)))
  let mut off := first.getNat
  while off < last.getNat do
    let some f := decode (bytes.drop off) | throwError "no instruction at {off}"
    let pc := Syntax.mkNumLit (toString (base.getNat + off))
    let name := nm.getId.appendAfter s!"_{String.ofList (Nat.toDigits 16 (base.getNat + off))}"
    let val := toExpr f
    liftTermElabM do
      let ty ← Term.elabType (← `(fetch $img $e $pc = some $(← Term.exprToSyntax val)))
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let some (_, l, _) := ty.eq? | throwError "shape"
      addDecl <| .thmDecl { name := (← getCurrNamespace) ++ name, levelParams := [], type := ty
                            value := ← Meta.mkEqRefl l }
    off := off + match f with | .syscall => 2 | .op d => d.len

end Soulgem.X86
