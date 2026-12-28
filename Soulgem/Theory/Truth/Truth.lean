module

public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Typing.Raw
public import Soulgem.Statement.Sentence
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.Close

@[expose] public section

universe u

namespace Soulgem

variable {Φ : Table} {pl : Place}

def Table.Own (Φ : Table) (c : Name) : Prop := Φ.decl (Φ.home c) = Φ.fixed (Φ.home c)

end Soulgem
