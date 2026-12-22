module

@[expose] public section

namespace Soulgem.Spec

structure KProfile where
  statedFlags : Bool
  projByFlag : Bool
  byteLits : Bool
  thmNoDelta : Bool
  majorNoWhnf : Bool
  quotMax1 : Bool
  largeEta : Bool
  deriving DecidableEq, Repr, Inhabited

namespace KProfile

def k436 : KProfile := ⟨false, false, false, false, false, false, false⟩

def k438 : KProfile := ⟨true, true, true, true, true, true, true⟩

def ofShape (reflexive : Bool) : KProfile := if reflexive then k436 else k438

end KProfile

end Soulgem.Spec
