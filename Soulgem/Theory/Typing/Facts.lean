module

public import Soulgem.Theory.Typing.Translate
public import Soulgem.Judge.Kernel

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def Reaches (Φ : Table) (pf : Name → Option Tree) : Name → Name → Prop :=
  Reach fun x y => y ∈ ext Φ x (pf x)

def ClosedSet (Φ : Table) (pf : Name → Option Tree) (S : List Name) : Prop :=
  ∀ c ∈ S, ∀ a ∈ ext Φ c (pf c), a ∈ S

end Soulgem
