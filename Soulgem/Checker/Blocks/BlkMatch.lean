module

public import Soulgem.Checker.Blocks.SkelOf
public import Soulgem.Checker.Blocks.PutOwn
public import Soulgem.Theory.Blocks.Opening
public import Soulgem.Theory.Blocks.Join

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {us : List RawLevel} {r : Nat → Nat}

namespace Tree

theorem own_levels {Ss qs ps : List Name} {np : Nat} (t : Tree) : ∀ d : Nat, t.levelsIn qs → (t.own Ss ps np d).levelsIn qs := by
  induction t with
  | bvar | sort | const | lit | atom => intro d h; unfold own; split <;> first | rfl | exact h
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    intro d h
    unfold own; split
    · rfl
    · simp only [levelsIn, Bool.and_eq_true] at h ⊢; exact ⟨h1 _ h.1, h2 _ h.2⟩
  | letE a v b h1 h2 h3 =>
    intro d h
    unfold own; split
    · rfl
    · simp only [levelsIn, Bool.and_eq_true] at h ⊢; exact ⟨⟨h1 _ h.1.1, h2 _ h.1.2⟩, h3 _ h.2⟩
  | proj S i e ih =>
    intro d h
    unfold own; split
    · rfl
    · exact ih d h

end Tree

def ParsAt (Y : Judgements Φ) (D : Set Name) (ps : List Name) (us : List RawLevel) (P : List Tree) (t rest : Tree) : Prop :=
  ∃ Ds : List Tree, t = Ds.foldr .pi rest ∧ Ds.length = P.length ∧ ∀ (i : Nat) E A, Ds[i]? = some E → P[i]? = some A → E.consts Φ ⊆ D ∧
    (E = A ∨ E.atoms = ∅ ∧ (∀ j, E.reads j → j < i) ∧ ∃ l, Y.sort ps us (P.take i) E l ∧ Y.eq ps us (P.take i) E A)

theorem ParsAt.rest {Y : Judgements Φ} {D : Set Name} {b : RawBlock} {P : List Tree} {t R : Tree} (h : ParsAt Y D ps us P t R) (hn : b.nparams = P.length) : b.rest t = R := by
  obtain ⟨Ds, rfl, h2, _⟩ := h
  rw [RawBlock.rest, hn, ← h2, Tree.foldr_cut]; rfl

namespace DSkel

variable {S : DSkel} {D : Set Name} {qs : List Name} {c : Name} {b : RawBlock} {E : Tree}

structure Record (S : DSkel) (Y : Judgements Φ) (D : Set Name) (c : Name) (ps : List Name) (us : List RawLevel) (b : RawBlock) : Prop where
  fresh : c ∉ D
  nparams : b.nparams = S.params.length
  ntypes : b.types.length = S.own.length
  first : ∃ t R, b.types[0]? = some t ∧ t.name = c ∧ t.type = (S.params.map Prod.fst).foldr .pi R
  type : ∀ (s : Nat) t, b.types[s]? = some t → t.params = ps ∧ ∃ R, ParsAt Y D ps us (S.params.map Prod.fst) t.type R ∧ R.consts Φ ⊆ D ∧
    (S.own[s]? = some R ∨ ∃ A ix l, S.own[s]? = some A ∧ S.indices[s]? = some ix ∧ R.atoms = ∅ ∧ (∀ i, R.reads i → i < S.params.length) ∧
      Y.sort ps us (S.params.map Prod.fst) R l ∧ Y.eq ps us (S.params.map Prod.fst) R A ∧
      (∀ g l, R.cut ix.length ≠ some (g, .sort l)) ∧ ∃ l, Y.sort ps us (S.params.map Prod.fst) A l)
  nctors : ∀ (s : Nat) t, b.types[s]? = some t → ∃ Cs, S.ctors[s]? = some Cs ∧ (b.ctorsOf t.name).length = Cs.length
  owner : ∀ k ∈ b.ctors, ∃ t ∈ b.types, k.induct = t.name
  ctor : ∀ (s : Nat) t (i : Nat) k, b.types[s]? = some t → (b.ctorsOf t.name)[i]? = some k → k.params = ps ∧
    ParsAt Y D ps us (S.params.map Prod.fst) k.type (b.rest k.type) ∧ ∃ C, DGroup.ctor ⟨S.own, S.ctors⟩ s i = some C ∧
      b.Splits k.params k.type (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (S.own.length - 1 - s))).apps C.targets))

theorem Groups.pars {Y : Judgements Φ} (hG : S.Groups Y D ps us) : S.paramCxt.Good Φ D := fun p x hx => by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hx)
  exact hG.params p y.1 (by simp [hy])

end DSkel

end Soulgem
