import Soulgem.SpecK.NatOps.NumCert
/-!
# Recorded conversion answers

`Conv` asks two untrusted questions while `checkEq` verifies a certificate: the weak head normal form of a term and a
certificate for a comparison. The certificate search answers them (Gen/Replay.lean `replayConv`); a recorded run of that
search is data: the answers keyed by a structural hash of the question, the same record-and-replay shape as the earlier
`recHint`/`replayHint` (Gen/Alloc.lean). `CertTable.conv` answers from the table. A missing or colliding key gives a
wrong or default answer, and `checkEq` then refuses: the table is read only behind the verified checker, so nothing
here is trusted.

The hash avoids `Name.hash` and `String.hash` (opaque to the kernel, which has to evaluate this) and walks the term
as a tree, so it is a kernel-evaluable function of the term's shape.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

/-- The Mersenne prime 2^61 - 1. `@[noinline]` so compiled code reads one constant instead of parsing the literal at each
call (`lean_cstr_to_nat`; see Fast.lean `khMod`). -/
@[noinline] def mersenne61 : Nat := 2305843009213693951

/-- Mixing step of the structural key; the modulus is the Mersenne prime 2^61 - 1. -/
def mixK (h x : Nat) : Nat := (h * 1000003 + x + 1) % mersenne61

def nameK : Name → Nat
  | .anonymous => 7
  | .str p s => mixK (mixK (nameK p) 11) (s.toList.foldl (fun h c => mixK h c.toNat) 13)
  | .num p n => mixK (mixK (nameK p) 17) n

def levelK : VLevel → Nat
  | .zero => 1
  | .succ u => mixK 2 (levelK u)
  | .max a b => mixK (mixK 3 (levelK a)) (levelK b)
  | .imax a b => mixK (mixK 4 (levelK a)) (levelK b)
  | .param n => mixK 5 n

def levelsK (ls : List VLevel) : Nat := ls.foldl (fun h l => mixK h (levelK l)) 19

def exprK : VExpr → Nat
  | .bvar i => mixK 21 i
  | .sort u => mixK 22 (levelK u)
  | .const c ls => mixK (mixK 23 (nameK c)) (levelsK ls)
  | .app f a => mixK (mixK 24 (exprK f)) (exprK a)
  | .lam t b => mixK (mixK 25 (exprK t)) (exprK b)
  | .forallE t b => mixK (mixK 26 (exprK t)) (exprK b)

def ctxK (Γ : List VExpr) : Nat := Γ.foldl (fun h e => mixK h (exprK e)) 29

/-- The key of the question "a certificate for `A ≡ B` in `Γ`". -/
def eqKey (Γ : List VExpr) (A B : VExpr) : Nat := mixK (mixK (mixK 31 (exprK A)) (exprK B)) (ctxK Γ)

/-- The key of the question "the weak head normal form of `T` in `Γ`". -/
def whKey (Γ : List VExpr) (T : VExpr) : Nat := mixK (mixK 32 (exprK T)) (ctxK Γ)

/-! ### The second key family

`mixK` is linear in its arguments, so two questions that differ in one leaf at different depths of the term and of
the context can share a key: `(λ b. ..) true ≡ Sort 0` in one context and the same question at `false` in another can
have the same `eqKey`, and the replay then refuses. The fuel families' table therefore keys by `mixX`, which xors
before multiplying. Same shape as the first family; the first family's table keeps its keys. -/

/-- Mixing step of the second key family. -/
def mixX (h x : Nat) : Nat := ((h ^^^ (x + 1)) * 1000003 + 12345) % mersenne61

def nameX : Name → Nat
  | .anonymous => 7
  | .str p s => mixX (mixX (nameX p) 11) (s.toList.foldl (fun h c => mixX h c.toNat) 13)
  | .num p n => mixX (mixX (nameX p) 17) n

def levelX : VLevel → Nat
  | .zero => 1
  | .succ u => mixX 2 (levelX u)
  | .max a b => mixX (mixX 3 (levelX a)) (levelX b)
  | .imax a b => mixX (mixX 4 (levelX a)) (levelX b)
  | .param n => mixX 5 n

def levelsX (ls : List VLevel) : Nat := ls.foldl (fun h l => mixX h (levelX l)) 19

def exprX : VExpr → Nat
  | .bvar i => mixX 21 i
  | .sort u => mixX 22 (levelX u)
  | .const c ls => mixX (mixX 23 (nameX c)) (levelsX ls)
  | .app f a => mixX (mixX 24 (exprX f)) (exprX a)
  | .lam t b => mixX (mixX 25 (exprX t)) (exprX b)
  | .forallE t b => mixX (mixX 26 (exprX t)) (exprX b)

def ctxX (Γ : List VExpr) : Nat := Γ.foldl (fun h e => mixX h (exprX e)) 29

def eqKeyX (Γ : List VExpr) (A B : VExpr) : Nat := mixX (mixX (mixX 31 (exprX A)) (exprX B)) (ctxX Γ)

def whKeyX (Γ : List VExpr) (T : VExpr) : Nat := mixX (mixX 32 (exprX T)) (ctxX Γ)

/-- A search tree on `Nat` keys (no balance invariant: the generated tree is balanced, and a lookup in any tree is a
function whose answer `checkEq` verifies). A list lookup walks the whole recorded list on a miss, and the kernel keeps
every step of that walk until the declaration ends. -/
inductive CTree (α : Type) where
  | nil : CTree α
  | node : CTree α → Nat → α → CTree α → CTree α

/-- The value stored under `k`, if any (at most `depth` comparisons for a balanced tree). -/
def CTree.find? {α : Type} (k : Nat) : CTree α → Option α
  | .nil => none
  | .node l k' v r => if k < k' then l.find? k else if k' < k then r.find? k else some v

/-- Every value of the tree satisfies `P` (generated proofs build it with `CTree.All.leaf` and `CTree.All.mk`). -/
def CTree.All {α : Type} (P : α → Prop) : CTree α → Prop
  | .nil => True
  | .node l _ v r => l.All P ∧ P v ∧ r.All P

theorem CTree.All.leaf {α : Type} {P : α → Prop} : (CTree.nil : CTree α).All P := trivial

theorem CTree.All.mk {α : Type} {P : α → Prop} {l r : CTree α} {k : Nat} {v : α} (hl : l.All P) (hv : P v)
    (hr : r.All P) : (CTree.node l k v r).All P :=
  ⟨hl, hv, hr⟩

/-- A recorded run: the certificate answers and the normal-form answers (with their certificates). -/
structure CertTable where
  eqs : CTree Cert
  whs : CTree (VExpr × Cert)

/-- The conversion that answers from a table and cites the equations `ds`; no native families. -/
def CertTable.conv (t : CertTable) (ds : Name → Option VDefEq) (fuel : Nat) : Conv :=
  { fuel
    whnf := fun Γ T => (t.whs.find? (whKey Γ T)).getD (T, .refl)
    eq := fun Γ A B => (t.eqs.find? (eqKey Γ A B)).getD .refl
    ds }

/-- `CertTable.conv` for a table recorded under the second key family. -/
def CertTable.convX (t : CertTable) (ds : Name → Option VDefEq) (fuel : Nat) : Conv :=
  { fuel
    whnf := fun Γ T => (t.whs.find? (whKeyX Γ T)).getD (T, .refl)
    eq := fun Γ A B => (t.eqs.find? (eqKeyX Γ A B)).getD .refl
    ds }

theorem CertTable.convX_sound (t : CertTable) {ds : Name → Option VDefEq} (fuel : Nat) {env : VEnv}
    (h : ∀ c df, ds c = some df → env.defeqs df) : (t.convX ds fuel).Sound env :=
  ⟨h, (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩

/-- Every equation `ds` names is in `env`, so a table conversion is sound there (families are off, nothing lowers). -/
theorem CertTable.conv_sound (t : CertTable) {ds : Name → Option VDefEq} (fuel : Nat) {env : VEnv}
    (h : ∀ c df, ds c = some df → env.defeqs df) : (t.conv ds fuel).Sound env :=
  ⟨h, (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩

end Soulgem.SpecK.NatOps
