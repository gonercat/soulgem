/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Data.List
public import Metalean.SetSemantics.Group

@[expose] public section

/-! Recursion over all classes of a block at once. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

inductive SForm {K : Type} (α : K → Nat) : Type (u + 1)
  | const
  | pi (A : ZFSet.{u}) (φ : ZFSet.{u} → SForm α)
  | recur (k : K) (xs : Slots.{u} (α k))

namespace SForm

variable {K : Type} {α : K → Nat}

def Good (Q : (k : K) → Slots.{u} (α k) → ZFSet.{u} → Prop) : SForm.{u} α → ZFSet.{u} → Prop
  | .const, _ => True
  | .pi A φ, x => ∀ z ∈ A, (φ z).Good Q (Aczel.app x z)
  | .recur k xs, x => Q k xs x

theorem Good.mono {Q Q' : (k : K) → Slots.{u} (α k) → ZFSet.{u} → Prop} (h : ∀ k xs x, Q k xs x → Q' k xs x) :
    ∀ {φ : SForm.{u} α} {x}, φ.Good Q x → φ.Good Q' x
  | .const, _, _ => trivial
  | .pi _ _, _, hx => fun z hz => Good.mono h (hx z hz)
  | .recur _ _, _, hx => h _ _ _ hx

theorem Good.all {S : Sort _} {Q : S → (k : K) → Slots.{u} (α k) → ZFSet.{u} → Prop} :
    ∀ {φ : SForm.{u} α} {x}, (∀ i, φ.Good (Q i) x) → φ.Good (fun k xs x => ∀ i, Q i k xs x) x
  | .const, _, _ => trivial
  | .pi _ _, _, h => fun z hz => Good.all fun i => h i z hz
  | .recur _ _, _, h => h

noncomputable def hyp (r : (k : K) → Slots.{u} (α k) → ZFSet.{u} → ZFSet.{u}) :
    SForm.{u} α → ZFSet.{u} → ZFSet.{u}
  | .const, _ => proof
  | .pi A φ, x => Aczel.lam A fun z => (φ z).hyp r (Aczel.app x z)
  | .recur k xs, x => r k xs x

noncomputable def hypTy (M : (k : K) → Slots.{u} (α k) → ZFSet.{u} → ZFSet.{u}) :
    SForm.{u} α → ZFSet.{u} → ZFSet.{u}
  | .const, _ => verum
  | .pi A φ, x => Aczel.pi A fun z => (φ z).hypTy M (Aczel.app x z)
  | .recur k xs, x => M k xs x

variable {M r r' : (k : K) → Slots.{u} (α k) → ZFSet.{u} → ZFSet.{u}}

theorem hyp_mem : ∀ {φ : SForm.{u} α} {x}, φ.Good (fun k xs x => r k xs x ∈ M k xs x) x → φ.hyp r x ∈ φ.hypTy M x
  | .const, _, _ => by simp [hyp, hypTy]
  | .pi A φ, x, h => Aczel.mem_pi.mpr ⟨_, fun z hz => hyp_mem (h z hz), rfl⟩
  | .recur _ _, _, h => h

theorem hyp_congr : ∀ {φ : SForm.{u} α} {x}, φ.Good (fun k xs x => r k xs x = r' k xs x) x → φ.hyp r x = φ.hyp r' x
  | .const, _, _ => rfl
  | .pi A φ, x, h => Aczel.lam_congr fun z hz => hyp_congr (h z hz)
  | .recur _ _, _, h => h

end SForm

variable {ι : IndSig}

abbrev IndSig.ClsPred (ι : IndSig) := (k : ι.Cls) → Slots.{u} (ι.ar k) → ZFSet.{u} → Prop

abbrev IndSig.ClsFun (ι : IndSig) := (k : ι.Cls) → Slots.{u} (ι.ar k) → ZFSet.{u} → ZFSet.{u}

/-- A block at given parameters: a group for it and each container, and how the fields recurse. -/
structure SemBlk (ι : IndSig) where
  grp (g : ι.Grp) : SemGroup.{u} (ι.sigOf g).types
  val (g : ι.Grp) : Slots.{u} (ι.sigOf g).nsorts
  form (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (f : Fin ((ι.sigOf g).nfields s c)) (δ : Slots.{u} f.val) : SForm.{u} ι.ar
  isRec (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (f : Fin ((ι.sigOf g).nfields s c)) : Bool

namespace SemBlk

variable (B : SemBlk.{u} ι)

def Mem (P : ι.ClsPred) : ι.ClsPred := fun k xs x => x ∈ Aczel.apps (B.val k.1 k.2) xs ∧ P k xs x

def FieldsGood (Q : ι.ClsPred.{u}) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : Prop :=
  ∀ f, (B.form g s c f (δ.pre f)).Good Q (δ f)

def Fields (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : Prop :=
  (B.grp g).Fields (B.val g) s c δ

def tgt (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : Slots.{u} ((ι.sigOf g).nindices s) :=
  (B.grp g).target (B.val g) s c δ

noncomputable def con (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : ZFSet.{u} :=
  (B.grp g).con s c δ

structure OK : Prop where
  lfp : ∀ g, (B.grp g).IsLfp (B.val g)
  induct : ∀ P : ι.ClsPred.{u},
    (∀ g s c δ, B.Fields g s c δ → B.FieldsGood (B.Mem P) g s c δ → P ⟨g, s⟩ (B.tgt g s c δ) (B.con g s c δ)) →
    ∀ k xs, ∀ x ∈ Aczel.apps (B.val k.1 k.2) xs, P k xs x
  fields : ∀ {g s c δ}, B.Fields g s c δ → B.FieldsGood (B.Mem fun _ _ _ => True) g s c δ

def Inj : Prop :=
  ∀ g s c c' δ δ', B.Fields g s c δ → B.Fields g s c' δ' → B.tgt g s c δ = B.tgt g s c' δ' →
    B.con g s c δ = B.con g s c' δ' →
    (⟨c, δ⟩ : (c : _) × Slots.{u} ((ι.sigOf g).nfields s c)) = ⟨c', δ'⟩

noncomputable def recs (h : SForm.{u} ι.ar → ZFSet.{u} → ZFSet.{u}) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts)
    (c : Fin ((ι.sigOf g).nctors s)) (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : List ZFSet.{u} :=
  (List.finRange _).filterMap fun f =>
    if B.isRec g s c f then some (h (B.form g s c f (δ.pre f)) (δ f)) else none

noncomputable def branch (mins : ι.Minors.{u}) (r : ι.ClsFun.{u}) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts)
    (c : Fin ((ι.sigOf g).nctors s)) (δ : Slots.{u} ((ι.sigOf g).nfields s c)) : ZFSet.{u} :=
  (B.recs (SForm.hyp r) g s c δ).foldl Aczel.app (Aczel.apps (mins g s c) δ)

abbrev Elt (ι : IndSig) : Type (u + 1) := (k : ι.Cls) × Slots.{u} (ι.ar k) × ZFSet.{u}

def Below (y x : Elt.{u} ι) : Prop :=
  ∃ c δ, B.Fields x.1.1 x.1.2 c δ ∧ B.tgt x.1.1 x.1.2 c δ = x.2.1 ∧ x.2.2 = B.con x.1.1 x.1.2 c δ ∧
    ∀ Q : ι.ClsPred.{u}, B.FieldsGood Q x.1.1 x.1.2 c δ → Q y.1 y.2.1 y.2.2

noncomputable def step (mins : ι.Minors.{u}) (r : ι.ClsFun.{u}) (x : Elt.{u} ι) : ZFSet.{u} :=
  Classical.epsilon fun y => ∀ c δ, B.Fields x.1.1 x.1.2 c δ → B.tgt x.1.1 x.1.2 c δ = x.2.1 →
    x.2.2 = B.con x.1.1 x.1.2 c δ → y = B.branch mins r x.1.1 x.1.2 c δ

open Classical in
noncomputable def run (mins : ι.Minors.{u}) : ι.ClsFun.{u} := fun k xs x =>
  if h : Acc B.Below ⟨k, xs, x⟩ then
    WellFounded.fixF (C := fun _ => ZFSet.{u})
      (fun x r => B.step mins (fun k xs y => if h : B.Below ⟨k, xs, y⟩ x then r _ h else ∅) x) _ h
  else ∅

variable {B}

theorem FieldsGood.mono {Q Q' : ι.ClsPred.{u}} (h : ∀ k xs x, Q k xs x → Q' k xs x) {g s c δ}
    (hδ : B.FieldsGood Q g s c δ) : B.FieldsGood Q' g s c δ :=
  fun f => (hδ f).mono h

theorem recs_congr {r r' : ι.ClsFun.{u}} {g s c δ}
    (h : B.FieldsGood (fun k xs x => r k xs x = r' k xs x) g s c δ) :
    B.recs (SForm.hyp r) g s c δ = B.recs (SForm.hyp r') g s c δ := by
  unfold recs
  congr 1
  funext f
  rw [SForm.hyp_congr (h f)]

theorem recs_mem {r M : ι.ClsFun.{u}} {g s c δ}
    (h : B.FieldsGood (fun k xs x => r k xs x ∈ M k xs x) g s c δ) :
    List.Forall₂ (· ∈ ·) (B.recs (SForm.hyp r) g s c δ) (B.recs (SForm.hypTy M) g s c δ) := by
  unfold recs
  induction List.finRange ((ι.sigOf g).nfields s c) with
  | nil => exact .nil
  | cons f l ih =>
    by_cases hf : B.isRec g s c f
    · simpa [hf] using .cons (SForm.hyp_mem (h f)) ih
    · simpa [hf] using ih

variable {mins : ι.Minors.{u}}

theorem step_eq (hi : B.Inj) {r} {g s c δ} (hδ : B.Fields g s c δ) :
    B.step mins r ⟨⟨g, s⟩, B.tgt g s c δ, B.con g s c δ⟩ = B.branch mins r g s c δ := by
  have h : ∃ y, ∀ c' δ', B.Fields g s c' δ' → B.tgt g s c' δ' = B.tgt g s c δ →
      B.con g s c δ = B.con g s c' δ' → y = B.branch mins r g s c' δ' := by
    refine ⟨B.branch mins r g s c δ, fun c' δ' h' ht e => ?_⟩
    cases hi g s c c' δ δ' hδ h' ht.symm e
    rfl
  exact Classical.epsilon_spec h c δ hδ rfl rfl

theorem fieldsGood_below {g s c δ} (hδ : B.Fields g s c δ) :
    B.FieldsGood (fun k xs x => B.Below ⟨k, xs, x⟩ ⟨⟨g, s⟩, B.tgt g s c δ, B.con g s c δ⟩) g s c δ := fun f =>
  (SForm.Good.all (Q := fun Q : {Q : ι.ClsPred.{u} // B.FieldsGood Q g s c δ} => Q.val) fun Q => Q.property f).mono
    fun _ _ _ h => ⟨c, δ, hδ, rfl, rfl, fun Q hQ => h ⟨Q, hQ⟩⟩

namespace OK

variable (hB : B.OK)
include hB

theorem run_eq (hi : B.Inj) {g s c δ} (hδ : B.Fields g s c δ) :
    B.run mins ⟨g, s⟩ (B.tgt g s c δ) (B.con g s c δ) = B.branch mins (B.run mins) g s c δ := by
  have ha : Acc B.Below ⟨⟨g, s⟩, B.tgt g s c δ, B.con g s c δ⟩ := hB.induct (fun k xs x => Acc B.Below ⟨k, xs, x⟩)
    (fun g s c δ hδ hf => ⟨_, fun y ⟨c', δ', hδ', ht, he, hy⟩ => by
      cases hi g s c c' δ δ' hδ hδ' ht.symm he
      exact hy (fun k xs x => Acc B.Below ⟨k, xs, x⟩) (hf.mono fun _ _ _ h => h.2)⟩)
    ⟨g, s⟩ _ _ ((hB.lfp g).intro hδ)
  rw [run, dite_eq_left ha, WellFounded.fixF_eq, step_eq hi hδ, branch, branch,
    recs_congr ((fieldsGood_below hδ).mono fun k xs x h => ?_)]
  rw [dite_eq_left h, run, dite_eq_left (ha.inv h)]

variable {M : ι.ClsFun.{u}}
  (hmin : ∀ g s c δ, B.Fields g s c δ → ∀ ys, List.Forall₂ (· ∈ ·) ys (B.recs (SForm.hypTy M) g s c δ) →
    ys.foldl Aczel.app (Aczel.apps (mins g s c) δ) ∈ M ⟨g, s⟩ (B.tgt g s c δ) (B.con g s c δ))
include hmin

theorem run_mem (hi : B.Inj) (k : ι.Cls) (xs) (x) (hx : x ∈ Aczel.apps (B.val k.1 k.2) xs) :
    B.run mins k xs x ∈ M k xs x := by
  refine hB.induct (fun k xs x => B.run mins k xs x ∈ M k xs x) (fun g s c δ hδ hf => ?_) k xs x hx
  rw [hB.run_eq hi hδ]
  exact hmin g s c δ hδ _ (recs_mem (hf.mono fun _ _ _ h => h.2))

theorem proof_mem (ht : ∀ k xs, ∀ x ∈ Aczel.apps (B.val k.1 k.2) xs, M k xs x ∈ truth) (k : ι.Cls) (xs) (x)
    (hx : x ∈ Aczel.apps (B.val k.1 k.2) xs) : proof ∈ M k xs x := by
  refine hB.induct (fun k xs x => proof ∈ M k xs x) (fun g s c δ hδ hf => ?_) k xs x hx
  have hm := hmin g s c δ hδ _ (recs_mem (r := fun _ _ _ => proof) (hf.mono fun _ _ _ h => h.2))
  have h := ht ⟨g, s⟩ (B.tgt g s c δ) (B.con g s c δ) ((hB.lfp g).intro hδ)
  rw [eq_verum_of_mem h hm]
  exact proof_mem_verum

end OK

end SemBlk

end Metalean
