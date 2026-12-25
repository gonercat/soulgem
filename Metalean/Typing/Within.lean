/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Builtin.Env
public import Metalean.Typing.Inductive.Rule
public import Metalean.Typing.InstLevel

import Metalean.Meta.BoundedCopy
import Metalean.Meta.Judgement

@[expose] public section

/-!
Closed-level derivations of bounded size. `Within A E k` has the rules of `Defeq` at closed levels, sorts up to
`k`, and only constants and blocks that are typed within `k - 1` at the levels where they are used.
-/

namespace Metalean

variable {ζ : Sigs}

abbrev Uses (ζ : Sigs) := ∀ {sig : Sig}, Head ζ sig → (Fin sig.levels → Level 0) → Prop

bounded_copy DefeqIn of Defeq (N : Nat) (G : Uses ζ) where
  | sortDF => l.eval ![] ≤ N
  | constDF, delta => G η ls
  | indDF, ctorDF, projDF => G a₁.head a₁.levels
  | projCtor, etaStruct => G a.head a.levels
  | recrDF => G F₁.args.head F₁.args.levels
  | iota => G F.args.head F.args.levels
  | quotLiftDF, quotIota => G (E.get η).eqHead fun _ => l₂

variable (E : Env ζ) (N : Nat) (G : Uses ζ)

structure BlockIn {ι : IndSig} (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0) : Prop where
  rule : BlockWF (fun Γ a b t => DefeqIn E N G Γ{ls} a{ls} b{ls} t{ls}) E I
  insts : ∀ g, G (I.inst g).head (I.inst g).levels{ls}

open ClassicalEnv in
inductive StandardType : Expr ζ 0 0 → Prop
  | quotSound {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot} (us : Fin 1 → Level 0) :
    (E.get ηeq).block = Eq.block → G ηeq (fun _ => (E.get ηquot).quotLevel (us 0)) →
    StandardType (quotSoundType ηeq ηquot ((E.get ηquot).quotLevel (.param 0))){us}
  | propext {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)} (us : Fin 0 → Level 0) :
    (E.get ηeq).block = Eq.block → (E.get ηiff).block = Iff.block →
    G ηeq (fun _ => .one) → G ηiff us → StandardType (propextType ηeq ηiff){us}
  | choice {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))} (us : Fin 1 → Level 0) :
    (E.get η).block = Nonempty.block r → G η us → StandardType (classicalChoiceType η){us}

/-- The entry `entry` at position `p` is typed at the levels `ls`. The axioms at positions in `A` are assumed. -/
inductive EntryIn (A : Nat → Prop) (p : Nat) :
    {sig : Sig} → Entry ζ sig → (Fin sig.levels → Level 0) → Prop
  | assumed {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} :
    A p → EntryIn A p (.axiom t) ls
  | standard {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} {T u} :
    StandardType E G T → DefeqIn E N G .nil t{ls} T (.sort u) → EntryIn A p (.axiom t) ls
  | opaque {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} (e : Expr ζ 0 0) :
    DefeqIn E N G .nil e e t{ls} → EntryIn A p (.opaque t) ls
  | def {ℓ : Nat} {t e : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} :
    DefeqIn E N G .nil e{ls} e{ls} t{ls} → EntryIn A p (.def t e) ls
  | inductive {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0} :
    BlockIn E N G I ls → EntryIn A p (.inductive I) ls
  | quot {η : Head ζ (.inductive Eq.sig)} {legacy ls} : EntryIn A p (.quot η legacy) ls

variable (A : Nat → Prop)

def Good : Nat → Uses ζ
  | 0 => fun _ _ => False
  | k + 1 => fun η ls => EntryIn E k (Good k) A η.position (E.get η) ls

abbrev Within (k : Nat) {n : Nat} : Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop :=
  DefeqIn E k (Good E A k)

end Metalean
