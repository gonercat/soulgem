/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Inductive.Basic
public import Metalean.Syntax.Lookup

@[expose] public section

namespace Metalean

inductive Entry (ζ : Sigs) : Sig → Type
  | axiom {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .axiom ℓ)
  | opaque {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .opaque ℓ)
  | def {ℓ : Nat} (t e : Expr ζ ℓ 0) : Entry ζ (.const .def ℓ)
  | inductive {ι : IndSig} (I : Inductive ζ ι) : Entry ζ (.inductive ι)
  /-- `legacy`: `Quot.{u}` is in `Sort u`, as before Lean 4.38, and not in `Sort (max 1 u)`. -/
  | quot (η : Head ζ (.inductive Eq.sig)) (legacy : Bool) : Entry ζ .init_quot

variable {sig sig₁ sig₂ : Sig} {ζ ζ₁ ζ₂ ζ₃ : Sigs}
  {nlevels : Nat} {ι : IndSig} {kind : ConstKind}

namespace Entry

def map (pre : Sigs.Prefix ζ₁ ζ₂) : Entry ζ₁ sig → Entry ζ₂ sig
  | .axiom t => .axiom (t.map pre)
  | .opaque t => .opaque (t.map pre)
  | .def t e => .def (t.map pre) (e.map pre)
  | .inductive I => .inductive (I.map pre)
  | .quot η legacy => .quot (η.map pre) legacy

@[simp] theorem map_refl (entry : Entry ζ sig) : entry.map .refl = entry := by
  cases entry <;> simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (entry : Entry ζ₁ sig) :
    (entry.map pre₁).map pre₂ = entry.map (pre₁.trans pre₂) := by
  cases entry <;> simp [map]

def constType : Entry ζ (.const kind nlevels) → Expr ζ nlevels 0
  | .axiom t | .opaque t | .def t _ => t

def defValue : Entry ζ (.const .def nlevels) → Expr ζ nlevels 0
  | .def _ e => e

def block : Entry ζ (.inductive ι) → Inductive ζ ι
  | .inductive I => I

def eqHead : Entry ζ .init_quot → Head ζ (.inductive Eq.sig)
  | .quot η _ => η

def quotLevel {ℓ : Nat} : Entry ζ .init_quot → Level ℓ → Level ℓ
  | .quot _ legacy, l => if legacy then l else .max .one l

@[simp] theorem quotLevel_instL {ℓ ℓ' : Nat} (entry : Entry ζ .init_quot) (l : Level ℓ) (ls : Param ℓ → Level ℓ') :
    (entry.quotLevel l){ls} = entry.quotLevel l{ls} := by
  cases entry with
  | quot _ legacy => cases legacy <;> simp [quotLevel]

@[simp] theorem block_map (entry : Entry ζ₁ (.inductive ι)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).block = entry.block.map pre := by
  cases entry
  rfl

theorem constType_map (entry : Entry ζ₁ (.const kind nlevels)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).constType = entry.constType.map pre := by
  cases entry <;> rfl

theorem defValue_map (entry : Entry ζ₁ (.const .def nlevels)) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).defValue = entry.defValue.map pre := by
  cases entry
  rfl

theorem quotLevel_map {ℓ : Nat} (entry : Entry ζ₁ .init_quot) (pre : Sigs.Prefix ζ₁ ζ₂) (l : Level ℓ) :
    (entry.map pre).quotLevel l = entry.quotLevel l := by
  cases entry
  rfl

theorem eqHead_map (entry : Entry ζ₁ .init_quot) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (entry.map pre).eqHead = entry.eqHead.map pre := by
  cases entry
  rfl

end Entry

inductive Env : Sigs → Type
  | nil : Env .nil
  | snoc {sig : Sig} {ζ : Sigs} (E : Env ζ) (entry : Entry ζ sig) : Env (ζ.snoc sig)

namespace Env

theorem snoc_inj {E₁ E₂ : Env ζ} {e₁ e₂ : Entry ζ sig} (h : E₁.snoc e₁ = E₂.snoc e₂) :
    E₁ = E₂ ∧ e₁ = e₂ := by
  cases h
  exact ⟨rfl, rfl⟩

def size (_ : Env ζ) : Nat := ζ.length

theorem size_eq (E : Env ζ) : E.size = ζ.length := rfl

/-- This has to be data not a Prop -/
inductive Prefix : {ζ₁ ζ₂ : Sigs} → Env ζ₁ → Env ζ₂ → Type
  | refl {ζ : Sigs} {E : Env ζ} :
    Prefix E E
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
      {entry : Entry ζ₂ sig} :
    Prefix E₁ E₂ → Prefix E₁ (E₂.snoc entry)

inductive Prefix.Forall (p : ∀ {ζ sig}, Entry ζ sig → Prop) :
    {ζ₁ ζ₂ : Sigs} → {E₁ : Env ζ₁} → {E₂ : Env ζ₂} → Prefix E₁ E₂ → Prop
  | refl {ζ : Sigs} {E : Env ζ} : Forall p (Prefix.refl : Prefix E E)
  | step {ζ₁ ζ₂ : Sigs} {sig : Sig} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {entry : Entry ζ₂ sig} {pre : Prefix E₁ E₂} :
    Forall p pre → p entry → Forall p (pre.step : Prefix E₁ (E₂.snoc entry))

def Prefix.sigs {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Prefix E₁ E₂) : Sigs.Prefix ζ₁ ζ₂ :=
  ⟨by
    induction pre with
    | refl => exact .refl
    | step _ ih => exact .step ih⟩

def Prefix.trans {ζ₁ ζ₂ ζ₃ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {E₃ : Env ζ₃} (pre : Prefix E₁ E₂) :
    Prefix E₂ E₃ → Prefix E₁ E₃
  | .refl => pre
  | .step suffix => .step (pre.trans suffix)

variable {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {E₃ : Env ζ₃}

@[simp] theorem Prefix.refl_trans (pre : Prefix E₁ E₂) :
    Prefix.refl.trans pre = pre := by
  induction pre <;> simp! [*]

theorem Prefix.trans_assoc {ζ₄ : Sigs} {E₄ : Env ζ₄}
    (pre₁ : Prefix E₁ E₂) (pre₂ : Prefix E₂ E₃) (pre₃ : Prefix E₃ E₄) :
    (pre₁.trans pre₂).trans pre₃ = pre₁.trans (pre₂.trans pre₃) := by
  induction pre₃ <;> simp! [*]

@[simp] theorem Prefix.sigs_trans (pre₁ : Prefix E₁ E₂) (pre₂ : Prefix E₂ E₃) :
    (pre₁.trans pre₂).sigs = pre₁.sigs.trans pre₂.sigs := rfl

def get {sig : Sig} : {ζ : Sigs} → Env ζ → Head ζ sig → Entry ζ sig
  | _, .nil, η => nomatch η.valid
  | .snoc ζ _, .snoc E entry, η =>
    if h : η.position = ζ.length then (η.valid.last h ▸ entry).map (.step .refl)
    else (E.get ⟨η.position, η.valid.init h⟩).map (.step .refl)

@[simp] theorem get_here (E : Env ζ) (entry : Entry ζ sig) :
    (E.snoc entry).get .here = entry.map (.step .refl) := by
  simp [get, Head.here]

@[simp] theorem get_there (E : Env ζ) (entry : Entry ζ sig₁) (η : Head ζ sig) :
    (E.snoc entry).get η.there = (E.get η).map (.step .refl) := by
  simp [get, Head.there, Nat.ne_of_lt η.position_lt]

theorem get_map (pre : Prefix E₁ E₂) (η : Head ζ₁ sig) :
    E₂.get (η.map pre.sigs) = (E₁.get η).map pre.sigs := by
  induction pre with
  | refl => exact (Entry.map_refl _).symm
  | step pre ih =>
    change (Env.snoc _ _).get (η.map pre.sigs).there = _
    rw [get_there, ih]
    exact Entry.map_map pre.sigs (.step .refl) _

end Env

end Metalean
