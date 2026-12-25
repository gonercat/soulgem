module

public import Soulgem.Checker.Numbers.StrLit
public import Soulgem.Theory.Native.NameCerts

/-! The native steps that a file's definitions justify give what the evaluator uses of literals. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Blocks Φ}

theorem byteData_eq (bs : List UInt8) : byteData bs = .app (.app (.const `Array.mk [.zero]) u8) (listTree bs) := by
  have : ∀ bs : List UInt8, bs.foldr (init := Tree.app (.const `List.nil [.zero]) u8) (fun b r =>
      .app (.app (.app (.const `List.cons [.zero]) u8) (.app (.const `UInt8.ofNat []) (.lit (.nat b.toNat)))) r) = listTree bs := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.foldr_cons, ih]; rfl
  exact congrArg _ (this bs)

theorem utf8_data (s : String) : s.toUTF8.toList = s.toUTF8.data.toList := by
  rw [ByteArray.toList, ByteArray.toList_loop]; simp

theorem LitLaw.of_steps (h : ∀ a r, NativeStep a r → Red B a r) : LitLaw B where
  str s := utf8_data s ▸ h _ _ (.strBytes s)
  data bs := byteData_eq bs ▸ h _ _ (.bytesData bs)
  size bs := h _ _ (.size bs)
  get bs i := h _ _ (.get bs i)

end Soulgem.R
