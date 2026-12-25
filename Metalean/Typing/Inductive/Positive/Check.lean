/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Typing.Inductive.Rule

@[expose] public section

/-! What a type checker has to show about a block, as facts about single terms. -/

namespace Metalean

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig}

def Conv (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b : Expr ζ ℓ n) : Prop :=
  ∀ A, E[Γ] ⊢ a : A → E[Γ] ⊢ a ≡ b : A

def Fills (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Prop :=
  E[Γ] ⊢ A typ → E[Γ] ⊢ a : A

theorem Conv.refl {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} (a) : Conv E Γ a a := fun _ h => h

theorem Conv.trans {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {a b c} (h : Conv E Γ a b) (h' : Conv E Γ b c) : Conv E Γ a c :=
  fun A ha => (h A ha).trans (h' A (h A ha).right)

variable (E : Env ζ) (I : Inductive ζ ι)

def HasForm (opens : (g : Fin ι.ninsts) → IndArgs ζ ι.nlevels m (ι.insts g) → Prop) :
    {n : Nat} → m ≤ n → Ctx ζ ι.nlevels 0 n → Roles ζ ι n → Form ζ ι.nlevels ι.ar n → Expr ζ ι.nlevels n → Prop
  | _, _, Γ, R, .const, t => ∃ e, Conv E Γ t e ∧ e.Only fun v => (R v).Plain
  | _, h, Γ, R, .pi A φ, t => ∃ A' b, Conv E Γ t (.forallE A' b) ∧ Conv E Γ A' A ∧ (A.Only fun v => (R v).Plain) ∧
      HasForm opens (Nat.le_succ_of_le h) (Γ.snoc A) R.snoc φ b
  | _, h, Γ, R, .recur k is, t => (∀ i, (is i).Only fun v => (R v).Fixed) ∧
      ((∃ x, R x = .type k ∧ Conv E Γ t ((Expr.var x).apps is)) ∨
        match k with
        | ⟨none, _⟩ => False
        | ⟨some g, s⟩ => ∃ a : IndArgs ζ ι.nlevels m (ι.insts g), a.head = (I.inst g).head ∧
            a.levels = (I.inst g).levels ∧ Conv E Γ t ((a.subst fun v => .var (v.castLE h)).ind s is) ∧ opens g a)

abbrev IndArgs.opened (E : Env ζ) (a : IndArgs ζ ℓ n ι) : Group ζ ℓ n ι.types :=
  (a.block E).types.inst a.levels a.params

def Form.place (hm : ι.nparams ≤ m) {k : Nat} (φ : Form ζ ι.nlevels ι.ar (ι.nparams + k)) :
    Form ζ ι.nlevels ι.ar (m + k) :=
  φ.subst (Fin.append (fun w => .var ((w.castLE hm).castAdd k)) fun j => .var (j.natAdd m))

def HasForms : (depth : Nat) → {m : Nat} → ι.nparams ≤ m → Ctx ζ ι.nlevels 0 m → Roles ζ ι m → (g : ι.Grp) →
    Group ζ ι.nlevels m (ι.sigOf g).types → Prop
  | 0, _, _, _, _, _, _ => False
  | depth + 1, m, hm, Γ, R, g, S =>
    let hm' : ι.nparams ≤ m + (ι.sigOf g).nsorts := Nat.le_add_right_of_le hm
    let Γ₁ := Γ ++ S.fams
    let R₁ := R.bind g
    let φ s c (f : Fin ((ι.sigOf g).nfields s c)) := (I.forms g s c f).place hm'
    let opens (g' : Fin ι.ninsts) (a : IndArgs ζ ι.nlevels _ (ι.insts g')) : Prop :=
      (∀ p, Fills E Γ₁ (a.params p) ((a.block E).paramType a.levels a.params p)) ∧
      (∀ p, Conv E I.ctx ((a.params p).subst (I.close E R₁)) ((I.inst g').params p)) ∧
      (∀ s i, (((a.opened E).indices s).proj i).Only fun v => ∀ h : v.val < _, (R₁ ⟨v.val, h⟩).Fixed) ∧
      HasForms depth hm' Γ₁ R₁ (some g') (a.opened E)
    (∀ s c f, HasForm E I opens (Nat.le_add_right _ _) (Γ₁ ++ S.tele s c f.val f.isLt.le)
      (R₁.fields f.val fun j => φ s c (j.castLE f.isLt.le)) (φ s c f) (S.type s c f)) ∧
    ∀ s c i, (S.target s c i).Only fun v => (R₁.fields _ (φ s c) v).Fixed

structure Inductive.Evidence : Prop where
  params : TypedTele (typing E) .nil I.params
  indices : ∀ s, TypedTele (typing E) I.params (I.indices s)
  fields : ∀ s c f, E[I.ctx ++ I.types.tele s c f.val f.isLt.le] ⊢ I.types.type s c f : .sort (I.types.fieldLevel s c f)
  levelOK : ∀ s c f, I.LevelOK (I.types.fieldLevel s c f)
  targets : ∀ s c i, Fills E (I.ctx ++ I.types.tele s c _ le_rfl) (I.types.target s c i)
    (((I.indices s).proj i).subst (Fin.append
      (fun v => .var ((v.castAdd _).castAdd _)) fun j => I.types.target s c (j.castLE i.isLt.le)))
  insts : ∀ g p, Fills E I.ctx ((I.inst g).params p)
    (((I.inst g).block E).paramType (I.inst g).levels (I.inst g).params p)
  levels : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level
  forms : ∀ g, ∃ depth, HasForms E I depth (by cases g <;> simp [Inductive.amb]) (I.ambCtx g)
    (Inductive.ambRoles g) g (I.group E g)
  eta : ∀ s, ι.eta s → ι.nctors s = 1 ∧ ι.nindices s = 0 ∧
    ∀ c f, I.forms none s c f = .const ∧ I.types.fieldLevel s c f ≤ I.level

end Metalean
