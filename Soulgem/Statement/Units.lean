module

public import Soulgem.Theory.Gate.Gate
public import Soulgem.Statement.Claim

/-! The safe declarations of a file as a theory is given them. -/

@[expose] public section

namespace Soulgem.Short

def leanIff (v : Version) : RawBlock :=
  let prop : Tree := .sort .zero
  let b := Tree.bvar
  let arrow (i j : Nat) : Tree := .pi (b i) (b j)
  let iff (i j : Nat) : Tree := .app (.app (.const `Iff []) (b i)) (b j)
  let motive : Tree := .pi (iff 1 0) (.sort (.param `u))
  let minor : Tree := .pi (arrow 2 2) (.pi (arrow 2 4)
    (.app (b 2) (.app (.app (.app (.app (.const `Iff.intro []) (b 4)) (b 3)) (b 1)) (b 0))))
  ⟨[⟨⟨`Iff, [], .pi prop (.pi prop prop)⟩, 2, 0, [`Iff], [`Iff.intro], 0, false, false,
      match v with | .v310 => .v310 false | .v320 => .v320 false false true true true⟩],
   [⟨⟨`Iff.intro, [], .pi prop (.pi prop (.pi (arrow 1 1) (.pi (arrow 1 3) (iff 3 2))))⟩, `Iff, 0, 2, 2, false⟩],
   [⟨⟨`Iff.rec, [`u], .pi prop (.pi prop (.pi motive (.pi minor (.pi (iff 3 2) (.app (b 2) (b 0))))))⟩, [`Iff],
      2, 0, 1, 1, [⟨`Iff.intro, 2, .lam prop (.lam prop (.lam motive (.lam minor (.lam (arrow 3 3) (.lam (arrow 3 5)
        (.app (.app (b 2) (b 1)) (b 0)))))))⟩], false, false⟩]⟩

def quotUnit : Decl := .quot ⟨`Quot, [], .const `Eq []⟩ .type

def declares : Decl → List Name
  | .inductive ts cs rs => RawBlock.names ⟨ts, cs, rs⟩
  | .quot .. => quotNames
  | d => d.names

/-- `u` is what the theory is given of the declaration `d`. `RawBlock.filled` and `ReadsBlock` bound the fields of a block and do not fix
them all. Free are, for example, `isReflexive`, `isImpredicative` of a proposition whose fields are all proofs, rights that a record does
not claim, how the recursors are spelled, and, since names of binders are dropped, whether a container that occurs twice counts once or
twice in `numNested` and in the recursors. One of the four quotient records may stand for all. Of a plain constant, `all` and the hints are
not read. -/
inductive Given (v : Version) : Decl → Decl → Prop
  | axiom {c u} : Given v (.axiom c u) (.axiom c u)
  | def {c x h s l} : Given v (.def c x h s l) (.def c x h s l)
  | opaque {c x u l} : Given v (.opaque c x u l) (.opaque c x u l)
  | thm {c x l} : Given v (.thm c x l) (.thm c x l)
  | quot {c k} : fixedQuot v (c, k) → Given v (.quot c k) quotUnit
  | block {ts cs rs ts' cs' rs'} : ts' ≠ [] → (∀ t ∈ ts, t.flags.version = v) →
      RawBlock.Agrees ⟨ts', cs', rs'⟩ → ts'.Perm ts → cs'.Perm cs → rs'.Perm rs →
      Given v (.inductive ts cs rs) (.inductive ts' cs' rs')

/-- `us` is what the theory is given of the safe declarations of the file. No name is declared twice. An inductive record that declares
nothing is left out. -/
structure Units (f : File) (v : Version) (us : List Decl) : Prop where
  version : f.version = some v
  once : (f.decls.flatMap Decl.names).Nodup ∧ (us.flatMap declares).Nodup
  all : ∀ d ∈ f.decls, d.isSafe → d.names ≠ [] → ∃ u ∈ us, Given v d u
  only : ∀ u ∈ us, ∃ d ∈ f.decls, d.isSafe ∧ Given v d u

def Closed (S : List Decl) : Prop := ∀ u ∈ S, ∀ a ∈ u.uses, ∃ w ∈ S, a ∈ declares w

end Soulgem.Short
