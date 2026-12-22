module

public import Lean.Expr

@[expose] public section

namespace Sgcheck
open Lean

def byteLitExpr (bs : List UInt8) : Expr :=
  let u8 := Expr.const ``UInt8 []
  let l := bs.foldr (init := .app (.const ``List.nil [.zero]) u8) fun b l =>
    .app (.app (.app (.const ``List.cons [.zero]) u8) (.app (.const ``UInt8.ofNat []) (.lit (.natVal b.toNat)))) l
  .app (.const ``ByteArray.mk []) (.app (.app (.const ``Array.mk [.zero]) u8) l)

end Sgcheck
