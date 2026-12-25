module

public import Soulgem.Checker.Blocks.BlkPlace

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

structure ContOk (Φ : Table) (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (J : Nat) (v : RawLevel)
    (c : Name) (ls : List RawLevel) (r : RawBlock) : Prop where
  head : T (b J) = some (.const c ls)
  decl : Φ.decl c = some (.block r)
  stated : ∃ A, Φ.typeOf c = some (r.params, A)
  nparams : r.nparams = b (J + 1)
  ntypes : r.types.length = b (J + 3)
  levels : r.params.length = ls.length
  type : ∀ (s : Nat) t, r.types[s]? = some t → t.params = r.params ∧ t.nindices = b (b (J + 4) + 16 * s + 1) ∧
    T (b (b (J + 4) + 16 * s + 13)) = some (.const t.name ls) ∧ T (b (b (J + 4) + 16 * s + 12)) = some (r.rest t.type) ∧
    (r.rest t.type).atoms = ∅ ∧ (∀ i, (r.rest t.type).reads i → i < r.nparams) ∧
    ∃ f l, ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l)
  ctor : ∀ (s : Nat) t (i : Nat) k, r.types[s]? = some t → (r.ctorsOf t.name)[i]? = some k → k.params = r.params ∧
    i < b (b (J + 4) + 16 * s + 3) ∧ ∃ G, T (b (b (b (J + 4) + 16 * s + 4) + 16 * i + 7)) = some G ∧ r.Splits k.params k.type G ∧
      ∀ j, G.reads j → j < r.types.length + r.nparams
  sort : ∃ (s : Nat) (t : IndType) (f : Tree) (l : RawLevel), r.types[s]? = some t ∧
    ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l) ∧
      LevelEq (l.subst t.params (ls.map (·.subst ps us))) (v.subst ps us)

end Soulgem.R.Blk
