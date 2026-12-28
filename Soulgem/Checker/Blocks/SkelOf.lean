module

public import Soulgem.Checker.Blocks.InHolds

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

def LevelOk (ps : List Name) (ls : List RawLevel) (l block : RawLevel) : Prop :=
  LevelEq (block.subst ps ls) .zero ∨ LevelLe (l.subst ps ls) (block.subst ps ls)

structure DSkel.Typing (S : DSkel) (Y : Judgements Φ) (D : Set Name) (ps : List Name) (ls : List RawLevel) : Prop where
  params : ∀ (p : Nat) A l, S.params[p]? = some (A, l) → Y.sort ps ls ((S.params.map Prod.fst).take p) A l
  lengths : S.own.length = S.ctors.length ∧ S.indices.length = S.ctors.length
  own : ∀ (s : Nat) A ix, S.own[s]? = some A → S.indices[s]? = some ix → A = (ix.map Prod.fst).foldr .pi (.sort S.level)
  indices : ∀ (s : Nat) ix (i : Nat) A l, S.indices[s]? = some ix → ix[i]? = some (A, l) →
    Y.sort ps ls (S.params.map Prod.fst ++ (ix.map Prod.fst).take i) A l ∧
      Cxt.Has Φ D (S.paramCxt ++ (ix.map fun x => (x.1, RRole.plain)).take i) A
  fields : ∀ (s c : Nat) C (f : Nat) t, DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C → C.fields[f]? = some t →
    ∃ l, ((S.levels[s]?).bind (·[c]?)).bind (·[f]?) = some l ∧ LevelOk ps ls l S.level ∧
      Y.sort ps ls (S.base.trees ++ C.fields.take f) t l
  targets : ∀ (s c : Nat) C ix, DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C → S.indices[s]? = some ix → C.targets.length = ix.length ∧
    Y.sort ps ls (S.base.trees ++ C.fields) ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets) S.level
  eta : ∀ (s : Nat) Cs ix, S.eta.getD s false = true → S.ctors[s]? = some Cs → S.indices[s]? = some ix → Cs.length = 1 ∧ ix = ([]) ∧
    ∀ (c : Nat) C, Cs[c]? = some C → (∀ φ, formsAt S.forms s c = some φ → ∀ ψ ∈ φ, ψ = .const) ∧
      ∀ l ∈ ((S.levels[s]?).bind (·[c]?)).getD ([]), LevelLe (l.subst ps ls) (S.level.subst ps ls)

end Soulgem
