module

public import Soulgem.SpecK.NatOps.NumCert
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

/-! # Recorded conversion answers (SPECK-NAT section 4: "holes as generated data") -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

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

def eqKey (Γ : List VExpr) (A B : VExpr) : Nat := mixK (mixK (mixK 31 (exprK A)) (exprK B)) (ctxK Γ)

def whKey (Γ : List VExpr) (T : VExpr) : Nat := mixK (mixK 32 (exprK T)) (ctxK Γ)

/-! ### The second key family (3c) -/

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

inductive CTree (α : Type) where
  | nil : CTree α
  | node : CTree α → Nat → α → CTree α → CTree α

def CTree.find? {α : Type} (k : Nat) : CTree α → Option α
  | .nil => none
  | .node l k' v r => if k < k' then l.find? k else if k' < k then r.find? k else some v

def CTree.All {α : Type} (P : α → Prop) : CTree α → Prop
  | .nil => True
  | .node l _ v r => l.All P ∧ P v ∧ r.All P

theorem CTree.All.leaf {α : Type} {P : α → Prop} : (CTree.nil : CTree α).All P := trivial

theorem CTree.All.mk {α : Type} {P : α → Prop} {l r : CTree α} {k : Nat} {v : α} (hl : l.All P) (hv : P v)
    (hr : r.All P) : (CTree.node l k v r).All P :=
  ⟨hl, hv, hr⟩

structure CertTable where
  eqs : CTree Cert
  whs : CTree (VExpr × Cert)

def CertTable.conv (t : CertTable) (ds : Name → Option VDefEq) (fuel : Nat) : Conv :=
  { fuel
    whnf := fun Γ T => (t.whs.find? (whKey Γ T)).getD (T, .refl)
    eq := fun Γ A B => (t.eqs.find? (eqKey Γ A B)).getD .refl
    ds }

def CertTable.convX (t : CertTable) (ds : Name → Option VDefEq) (fuel : Nat) : Conv :=
  { fuel
    whnf := fun Γ T => (t.whs.find? (whKeyX Γ T)).getD (T, .refl)
    eq := fun Γ A B => (t.eqs.find? (eqKeyX Γ A B)).getD .refl
    ds }

theorem CertTable.convX_sound (t : CertTable) {ds : Name → Option VDefEq} (fuel : Nat) {env : VEnv}
    (h : ∀ c df, ds c = some df → env.defeqs df) : (t.convX ds fuel).Sound env :=
  ⟨h, (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩

theorem CertTable.conv_sound (t : CertTable) {ds : Name → Option VDefEq} (fuel : Nat) {env : VEnv}
    (h : ∀ c df, ds c = some df → env.defeqs df) : (t.conv ds fuel).Sound env :=
  ⟨h, (fun _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩

end Soulgem.SpecK.NatOps
