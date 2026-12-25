import Soulgem.Statement.TypedRules
import Soulgem.Statement.TypedEnd

theorem Soulgem.Short.typed_iff (f : Soulgem.File) : Typed f ↔ f.Derived :=
  (typed_iff_over f).trans (typedOver_iff f)
