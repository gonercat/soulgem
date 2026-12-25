/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open ZFSet Aczel

universe u

variable [Universes.{u}]

/-- The quotient of a set in `S_ n`. A proposition is its own quotient. -/
noncomputable def quotientCarrier (n : Nat) (α r : ZFSet) : ZFSet :=
  if n = 0 then α else quotient α fun x y => app (app r x) y = verum

noncomputable def quotientMk (n : Nat) (α r a : ZFSet) : ZFSet :=
  if n = 0 then a else equivClosure α (fun x y => app (app r x) y = verum) a

noncomputable def quotientElim (n : Nat) (f c : ZFSet) : ZFSet :=
  if n = 0 then app f c else quotientLift (fun x => app f x) c

/-- The value of constructor `c` of type `s`, outside `Prop`. -/
noncomputable def entryValue {m l n : Nat} (s : Fin m) (c : Fin l) (fields : Slots n) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (encode fields)

open scoped Classical in
noncomputable def decodeFields (z : ZFSet) : Σ n, Slots n :=
  if h : ∃ xs : Σ n, Slots n, encode xs.2 = z then h.choose else ⟨0, Fin.elim0⟩

noncomputable def fieldValue (v : ZFSet) (idx : Nat) : ZFSet :=
  let fs := decodeFields (snd v)
  if h : idx < fs.1 then fs.2 ⟨idx, h⟩ else proof

private theorem decodeFields_encode {k : Nat} (xs : Slots.{u} k) :
    decodeFields (encode xs) = ⟨k, xs⟩ :=
  have h : ∃ ys : Σ n, Slots n, encode ys.2 = encode xs := ⟨⟨k, xs⟩, rfl⟩
  (dite_eq_left h).trans (encode_sigma_injective h.choose_spec)

@[simp] theorem fieldValue_proof (idx : Nat) : fieldValue (proof : ZFSet.{u}) idx = proof := by
  have h : decodeFields (∅ : ZFSet.{u}) = ⟨0, Fin.elim0⟩ := decodeFields_encode Fin.elim0
  simp [fieldValue, h]

@[simp] theorem fieldValue_entryValue {m l n : Nat} {s : Fin m} {c : Fin l} {fs : Slots.{u} n} (f : Fin n) :
    fieldValue (entryValue s c fs) f.val = fs f := by
  rw [fieldValue, entryValue, snd_pair, decodeFields_encode, dite_eq_left f.isLt]

abbrev IndSig.Minors (ι : IndSig) :=
  (g : ι.Grp) → (s : Fin (ι.sigOf g).nsorts) → Slots.{u} ((ι.sigOf g).nctors s)

/-- The value of a block: its types at given parameters, and the recursors of all classes. -/
structure IndSig.Interp (ι : IndSig) where
  level : Nat
  block (ps : Slots.{u} ι.nparams) (s : Fin ι.nsorts) (is : Slots.{u} (ι.nindices s)) : ZFSet.{u}
  run (ps : Slots.{u} ι.nparams) (mins : ι.Minors) (k : ι.Cls) (is : Slots.{u} (ι.ar k)) : ZFSet.{u} → ZFSet.{u}

abbrev Sig.Value : Sig → Type (u + 1)
  | .const _ _ => ZFSet.{u}
  | .inductive ι => ι.Interp.{u}
  | .init_quot => PUnit

structure SemEnv (ζ : Sigs) (ℓ : Nat) where
  get {sig : Sig} (η : Head ζ sig) (ls : Fin sig.levels → Level ℓ) : sig.Value.{u}

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}

def SemEnv.instL (ε : SemEnv ζ ℓ') (ls : Param ℓ → Level ℓ') : SemEnv ζ ℓ where
  get η us := ε.get η us{ls}

abbrev SemEnv.Agrees (pre : Sigs.Prefix ζ₁ ζ₂) (ε₁ : SemEnv ζ₁ ℓ) (ε₂ : SemEnv ζ₂ ℓ) : Prop :=
  ∀ {sig} (η : Head ζ₁ sig) ls, ε₂.get (η.map pre) ls = ε₁.get η ls

theorem SemEnv.Agrees.trans {pre₁ : Sigs.Prefix ζ₁ ζ₂} {pre₂ : Sigs.Prefix ζ₂ ζ₃}
    {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ} {ε₃ : SemEnv ζ₃ ℓ}
    (h₁ : SemEnv.Agrees pre₁ ε₁ ε₂) (h₂ : SemEnv.Agrees pre₂ ε₂ ε₃) :
    SemEnv.Agrees (pre₁.trans pre₂) ε₁ ε₃ := by
  intro sig η ls
  rw [← Head.map_map, h₂, h₁]


set_option hygiene false in
notation:max ε:max "[" ν "; " γ "]⟦" e "⟧" => Expr.denote ε ν γ e

noncomputable def Expr.denote {n : Nat} (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Fin n → ZFSet) : Expr ζ ℓ n → ZFSet
  | .var v =>
    γ v
  | .sort l =>
    S_ (l.eval ν)
  | .const η ls =>
    ε.get η ls
  | .ind η s ls ps is =>
    (ε.get η ls).block (ε[ν; γ]⟦ps ·⟧) s (ε[ν; γ]⟦is ·⟧)
  | .ctor η s c ls _ fs =>
    propVal (ε.get η ls).level (entryValue s c (ε[ν; γ]⟦fs ·⟧))
  | .proj idx maj => fieldValue ε[ν; γ]⟦maj⟧ idx
  | .recr η k ls ps _ _ mins is maj =>
    (ε.get η ls).run (ε[ν; γ]⟦ps ·⟧) (ε[ν; γ]⟦mins · · ·⟧) k (ε[ν; γ]⟦is ·⟧) ε[ν; γ]⟦maj⟧
  | .quot _ l α r =>
    quotientCarrier (l.eval ν) ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧
  | .quotMk _ l α r a =>
    quotientMk (l.eval ν) ε[ν; γ]⟦α⟧ ε[ν; γ]⟦r⟧ ε[ν; γ]⟦a⟧
  | .quotLift _ l _ _ _ _ f _ a =>
    quotientElim (l.eval ν) ε[ν; γ]⟦f⟧ ε[ν; γ]⟦a⟧
  | .quotInd _ _ _ _ _ _ _ => proof
  | .app f a =>
    Aczel.app ε[ν; γ]⟦f⟧ ε[ν; γ]⟦a⟧
  | .lam t body =>
    Aczel.lam ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .forallE t body =>
    Aczel.pi ε[ν; γ]⟦t⟧ fun x => ε[ν; Fin.snoc γ x]⟦body⟧
  | .letE _ value body =>
    ε[ν; Fin.snoc γ ε[ν; γ]⟦value⟧]⟦body⟧

theorem Subst.denote_extend {n m : Nat} (γ : Slots n)
    (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ n) :
    (ε[ν; γ]⟦σ.extend e ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) ε[ν; γ]⟦e⟧ :=
  Fin.comp_snoc (Expr.denote ε ν γ) σ e

namespace Expr

@[app_unexpander denote]
meta def denote_unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $ε $ν $γ $e) => `($ε[$ν; $γ]⟦$e⟧)
  | _ => throw ()

notation:max ε:max "[" γ "]⟦" e "⟧" => denote ε ![] γ e

@[simp] theorem denote_map {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ}
    (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ₁ ℓ n) :
    ε₂[ν; γ]⟦e.map pre⟧ = ε₁[ν; γ]⟦e⟧ := by
  induction e <;>
    simp! [hmap, *]

@[simp] theorem denote_instL {ℓ' n : Nat} (ε : SemEnv ζ ℓ')
    (ν : Param ℓ' → Nat) (ls : Param ℓ → Level ℓ') (γ : Fin n → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e{ls}⟧ =
      (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧ := by
  change ε[ν; γ]⟦e.instL ls⟧ = (ε.instL ls)[Level.eval ν ∘ ls; γ]⟦e⟧
  induction e <;>
    simp! [SemEnv.instL, Level.eval_inst, *]

private theorem denote_snoc_lift {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (x : ZFSet) :
    Fin.snoc γ x ∘ ρ.lift = Fin.snoc (γ ∘ ρ) x := by
  funext v
  cases v using Fin.lastCases <;> simp

private theorem denote_append_liftN {m n k : Nat} (γ : Slots n) (ρ : Ren m n) (xs : Slots k) :
    Fin.append γ xs ∘ ρ.liftN k = Fin.append (γ ∘ ρ) xs := by
  induction xs using Fin.snocInduction with
  | elim0 => simp [Ren.liftN]
  | snoc xs x ih => simp [Fin.append_snoc, Ren.liftN, denote_snoc_lift, ih]

@[simp] theorem denote_rename {m n : Nat} (γ : Fin n → ZFSet) (ρ : Ren m n) (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.rename ρ⟧ = ε[ν; γ ∘ ρ]⟦e⟧ := by
  induction e generalizing n <;>
    simp! [denote_snoc_lift, denote_append_liftN, *]

@[simp] theorem denote_wkFrom {n : Nat} (γ : Fin (n + 1) → ZFSet) (cut : Nat) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.wkFrom cut⟧ = ε[ν; fun v => γ (Ren.wkFrom cut v)]⟦e⟧ :=
  e.denote_rename γ (Ren.wkFrom cut)

@[simp] theorem denote_wk {n : Nat} (γ : Fin n → ZFSet) (x : ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; Fin.snoc γ x]⟦e.wk⟧ = ε[ν; γ]⟦e⟧ := by
  rw [wk, denote_wkFrom]
  congr 1
  funext v
  simp

@[simp] theorem denote_wkN {n k : Nat} (γ : Fin (n + k) → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.wkN k⟧ = ε[ν; fun v => γ (v.castAdd k)]⟦e⟧ := by
  simp [wkN_eq_rename, Ren.wkN, Function.comp_def]

@[simp] theorem denote_wkClosed {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ 0) :
    ε[ν; γ]⟦e.wkClosed⟧ = ε[ν; ![]]⟦e⟧ := by
  induction n with
  | zero => simp! [Subsingleton.elim γ ![]]
  | succ n ih =>
    rw [wkClosed, ← Fin.snoc_init_self γ, denote_wk]
    exact ih _

theorem denote_substLiftN {m n k : Nat} (γ : Fin (n + k) → ZFSet)
    (σ : Subst ζ ℓ m n) :
    (ε[ν; γ]⟦σ.liftN k ·⟧) =
      Fin.append (ε[ν; fun v => γ (v.castAdd k)]⟦σ ·⟧)
        fun v => γ (Fin.natAdd n v) := by
  funext v
  cases v using Fin.addCases <;> simp!

theorem denote_substLift {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n) (x : ZFSet) :
    (ε[ν; Fin.snoc γ x]⟦σ.lift ·⟧) = Fin.snoc (ε[ν; γ]⟦σ ·⟧) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

@[simp] theorem denote_subst {m n : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    ε[ν; γ]⟦e.subst σ⟧ = ε[ν; (ε[ν; γ]⟦σ ·⟧)]⟦e⟧ := by
  induction e generalizing n <;>
    simp! [denote_substLift, denote_substLiftN, *]

theorem denote_substLiftN_append {m n k : Nat} (γ : Fin n → ZFSet) (σ : Subst ζ ℓ m n)
    (values : Fin k → ZFSet) (e : Expr ζ ℓ (m + k)) :
    ε[ν; Fin.append γ values]⟦e.subst (σ.liftN k)⟧ =
      ε[ν; Fin.append (ε[ν; γ]⟦σ ·⟧) values]⟦e⟧ := by
  rw [denote_subst, denote_substLiftN]
  simp

@[simp] theorem denote_inst {n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    ε[ν; γ]⟦e'.inst e⟧ = ε[ν; Fin.snoc γ ε[ν; γ]⟦e⟧]⟦e'⟧ := by
  simp [inst, Subst.denote_extend, Subst.id, denote]

@[simp] theorem denote_apps {k n : Nat} (γ : Fin n → ZFSet) (e : Expr ζ ℓ n)
    (args : Fin k → Expr ζ ℓ n) :
    ε[ν; γ]⟦e.apps args⟧ = Aczel.apps ε[ν; γ]⟦e⟧
      (ε[ν; γ]⟦args ·⟧) := by
  induction args using Fin.snocInduction generalizing e with
  | elim0 => simp [Aczel.apps]
  | snoc args arg ih =>
    have h := Fin.comp_snoc (denote ε ν γ) args arg
    simp only [Function.comp_def] at h
    simp! [apps_last, ih, h]

@[simp] theorem denote_applyBound {k n : Nat} (γ : Fin (n + k) → ZFSet) (e : Expr ζ ℓ n) :
    ε[ν; γ]⟦e.applyBound k⟧ = Aczel.apps
      ε[ν; fun v => γ (v.castAdd k)]⟦e⟧ fun v => γ (Fin.natAdd n v) := by
  simp! [applyBound_eq_apps]

end Expr

theorem Subst.denote_wk {n : Nat} (γ : Slots n) (x : ZFSet) :
    (ε[ν; Fin.snoc γ x]⟦Subst.wk ·⟧) = γ :=
  Fin.snoc_comp_castSucc γ x

theorem Subst.denote_wkN {n k : Nat} (γ : Slots n) (xs : Slots k) :
    (ε[ν; Fin.append γ xs]⟦Subst.wkN k ·⟧) = γ :=
  funext (Fin.append_left γ xs)

end Metalean
