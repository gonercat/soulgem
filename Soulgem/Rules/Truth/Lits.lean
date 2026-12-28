module

public import Soulgem.Rules.Leaves
public import Soulgem.Rules.Truth.Subst

/-! Literals: given closed terms, the atoms, inside a term. A value in which some of them are read as given sets. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

/-- `At i a`: the atom number `i` is the application `a` of a constant. -/
structure Atoms (At : Nat → Term → Prop) : Prop where
  head : ∀ {i a}, At i a → ∃ g ls Ds, a = apps (const g ls) Ds

section
variable (At : Nat → Term → Prop) (P : Nat → Prop)

/-- If `s` is an atom, below `k` binders, then `P` holds for it. -/
def Here (k : Nat) (s : Term) : Prop := ∀ i a, At i a → s = a.shift k 0 → P i

/-- `P` holds for all atoms in a term, types of `let` excluded: values do not depend on them. -/
def Lits : Nat → Term → Prop
  | k, .app f a => Here At P k (.app f a) ∧ Lits k f ∧ Lits k a
  | k, .lam A b => Here At P k (.lam A b) ∧ Lits k A ∧ Lits (k + 1) b
  | k, .pi A b => Here At P k (.pi A b) ∧ Lits k A ∧ Lits (k + 1) b
  | k, .letE A e b => Here At P k (.letE A e b) ∧ Lits k e ∧ Lits (k + 1) b
  | k, .proj T i s => Here At P k (.proj T i s) ∧ Lits k s
  | k, t => Here At P k t

/-- The proper subterms of a term. -/
def Inner : Nat → Term → Prop
  | k, .app f a => Lits At P k f ∧ Lits At P k a
  | k, .lam A b | k, .pi A b => Lits At P k A ∧ Lits At P (k + 1) b
  | k, .letE _ e b => Lits At P k e ∧ Lits At P (k + 1) b
  | k, .proj _ _ s => Lits At P k s
  | _, _ => True

/-- `P` holds for the atoms that are instances under `σ` of subterms of `t` other than variables. -/
def TLits : Nat → (Nat → Term) → Term → Prop
  | _, _, .var _ => True
  | k, σ, .app f a => Here At P k ((app f a).subst σ) ∧ TLits k σ f ∧ TLits k σ a
  | k, σ, .lam A b => Here At P k ((lam A b).subst σ) ∧ TLits k σ A ∧ TLits (k + 1) (up σ) b
  | k, σ, .pi A b => Here At P k ((pi A b).subst σ) ∧ TLits k σ A ∧ TLits (k + 1) (up σ) b
  | k, σ, .letE A e b => Here At P k ((letE A e b).subst σ) ∧ TLits k σ e ∧ TLits (k + 1) (up σ) b
  | k, σ, .proj T i s => Here At P k ((proj T i s).subst σ) ∧ TLits k σ s
  | k, σ, t => Here At P k (t.subst σ)
end

section
variable {At : Nat → Term → Prop} {P Q : Nat → Prop}

theorem lits_iff {k : Nat} {t : Term} : Lits At P k t ↔ Here At P k t ∧ Inner At P k t := by
  cases t <;> simp only [Lits, Inner, and_true]

theorem Here.mono (h : ∀ i, P i → Q i) {k : Nat} {s : Term} (hs : Here At P k s) : Here At Q k s :=
  fun i a ha e => h i (hs i a ha e)

theorem Lits.mono (h : ∀ i, P i → Q i) {k : Nat} {t : Term} (ht : Lits At P k t) : Lits At Q k t := by
  induction t generalizing k with
  | var | sort | const | lit => exact Here.mono h ht
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨Here.mono h ht.1, ih1 ht.2.1, ih2 ht.2.2⟩
  | letE _ _ _ _ ih1 ih2 => exact ⟨Here.mono h ht.1, ih1 ht.2.1, ih2 ht.2.2⟩
  | proj _ _ _ ih => exact ⟨Here.mono h ht.1, ih ht.2⟩

theorem TLits.mono (h : ∀ i, P i → Q i) {k : Nat} {σ : Nat → Term} {t : Term} (ht : TLits At P k σ t) : TLits At Q k σ t := by
  induction t generalizing k σ with
  | var => trivial
  | sort | const | lit => exact Here.mono h ht
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨Here.mono h ht.1, ih1 ht.2.1, ih2 ht.2.2⟩
  | letE _ _ _ _ ih1 ih2 => exact ⟨Here.mono h ht.1, ih1 ht.2.1, ih2 ht.2.2⟩
  | proj _ _ _ ih => exact ⟨Here.mono h ht.1, ih ht.2⟩

/-- The atoms without `P` are not among the instances. -/
theorem tlits_of_ne {k : Nat} {σ : Nat → Term} {t : Term} (h : ∀ i, ¬ P i → TLits At (· ≠ i) k σ t) : TLits At P k σ t := by
  have here {k s} (h : ∀ i, ¬ P i → Here At (· ≠ i) k s) : Here At P k s := fun i a ha e =>
    Classical.byContradiction fun hn => h i hn i a ha e rfl
  induction t generalizing k σ with
  | var => trivial
  | sort | const | lit => exact here h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    exact ⟨here fun i hi => (h i hi).1, ih1 fun i hi => (h i hi).2.1, ih2 fun i hi => (h i hi).2.2⟩
  | letE _ _ _ _ ih1 ih2 => exact ⟨here fun i hi => (h i hi).1, ih1 fun i hi => (h i hi).2.1, ih2 fun i hi => (h i hi).2.2⟩
  | proj _ _ _ ih => exact ⟨here fun i hi => (h i hi).1, ih fun i hi => (h i hi).2⟩

theorem tlits_of_forall (h : ∀ i, P i) {k : Nat} {σ : Nat → Term} {t : Term} : TLits At P k σ t :=
  tlits_of_ne fun i hi => (hi (h i)).elim

theorem here_shift {k m c : Nat} {s : Term} : Here At P (k + m + c) (s.shift m c) ↔ Here At P (k + c) s := by
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun _ => ?_
  have e : a.shift (k + m + c) 0 = (a.shift (k + c) 0).shift m c := by
    rw [Inj.shift_shift (Nat.zero_le _) (by omega)]; congr 1; omega
  rw [e]
  exact ⟨fun h hs => h (hs ▸ rfl), fun h hs => h (shift_inj hs)⟩

theorem lits_shift {k m c : Nat} {t : Term} : Lits At P (k + m + c) (t.shift m c) ↔ Lits At P (k + c) t := by
  have H {c : Nat} {s : Term} := here_shift (At := At) (P := P) (k := k) (m := m) (c := c) (s := s)
  induction t generalizing c with
  | var i =>
    have := H (c := c) (s := .var i)
    simp only [Term.shift] at this ⊢
    split at this <;> rename_i h <;> simp only [h, ite_true, ite_false] <;> exact this
  | sort | const | lit => exact H (s := _)
  | app f a ih1 ih2 => exact and_congr (H (s := .app f a)) (and_congr ih1 ih2)
  | lam A b ih1 ih2 => exact and_congr (H (s := .lam A b)) (and_congr ih1 (ih2 (c := c + 1)))
  | pi A b ih1 ih2 => exact and_congr (H (s := .pi A b)) (and_congr ih1 (ih2 (c := c + 1)))
  | letE A e b _ ih1 ih2 => exact and_congr (H (s := .letE A e b)) (and_congr ih1 (ih2 (c := c + 1)))
  | proj T i s ih => exact and_congr (H (s := .proj T i s)) ih

theorem lits_shift0 {k m : Nat} {t : Term} : Lits At P (k + m) (t.shift m 0) ↔ Lits At P k t := lits_shift (c := 0)

theorem inner_shift0 {m : Nat} {t : Term} : Inner At P m (t.shift m 0) ↔ Inner At P 0 t := by
  have h1 {t : Term} : Lits At P m (t.shift m 0) ↔ Lits At P 0 t := by
    have := lits_shift0 (At := At) (P := P) (k := 0) (m := m) (t := t); rwa [Nat.zero_add] at this
  have h2 {t : Term} : Lits At P (m + 1) (t.shift m 1) ↔ Lits At P 1 t := by
    have := lits_shift (At := At) (P := P) (k := 0) (m := m) (c := 1) (t := t); rwa [Nat.zero_add] at this
  cases t with
  | var i => simp only [Term.shift, Nat.not_lt_zero, ite_false, Inner]
  | sort | const | lit => exact .rfl
  | app | lam | pi | letE | proj => simp only [Term.shift, Inner, h1, h2, Nat.zero_add]

theorem lits_up {k : Nat} {σ : Nat → Term} (hA : Atoms At) (h : ∀ i, Lits At P k (σ i)) : ∀ i, Lits At P (k + 1) (up σ i)
  | 0 => fun i a ha e => by
      obtain ⟨g, ls, Ds, rfl⟩ := hA.head ha
      rw [shift_apps] at e
      have := congrArg spine e
      rw [spine_apps] at this
      cases (Prod.mk.inj this).1
  | i + 1 => lits_shift0.2 (h i)

theorem lits_subst (hA : Atoms At) {k : Nat} {σ : Nat → Term} {t : Term} (ht : TLits At P k σ t) (h : ∀ i, Lits At P k (σ i)) :
    Lits At P k (t.subst σ) := by
  induction t generalizing k σ with
  | var i => exact h i
  | sort | const | lit => exact ht
  | app _ _ ih1 ih2 => exact ⟨ht.1, ih1 ht.2.1 h, ih2 ht.2.2 h⟩
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ht.1, ih1 ht.2.1 h, ih2 ht.2.2 (lits_up hA h)⟩
  | letE _ _ _ _ ih1 ih2 => exact ⟨ht.1, ih1 ht.2.1 h, ih2 ht.2.2 (lits_up hA h)⟩
  | proj _ _ _ ih => exact ⟨ht.1, ih ht.2 h⟩

/-- The variables of a term, types of `let` excluded. -/
def Uses (i : Nat) : Term → Prop
  | .var j => i = j
  | .app a b => Uses i a ∨ Uses i b
  | .lam A b | .pi A b => Uses i A ∨ Uses (i + 1) b
  | .letE _ e b => Uses i e ∨ Uses (i + 1) b
  | .proj _ _ s => Uses i s
  | _ => False

theorem Lits.var {k : Nat} {σ : Nat → Term} {t : Term} (ht : Lits At P k (t.subst σ)) {i : Nat} (hi : Uses i t) :
    Lits At P k (σ i) := by
  induction t generalizing k σ i with
  | var j => cases hi; exact ht
  | sort | const | lit => cases hi
  | app _ _ ih1 ih2 => exact hi.elim (ih1 ht.2.1) (ih2 ht.2.2)
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact hi.elim (ih1 ht.2.1) fun h => lits_shift0.1 (ih2 ht.2.2 h)
  | letE _ _ _ _ ih1 ih2 => exact hi.elim (ih1 ht.2.1) fun h => lits_shift0.1 (ih2 ht.2.2 h)
  | proj _ _ _ ih => exact ih ht.2 hi

/-- Induction over the instances: `P` holds for an atom when it holds for the atoms inside it. -/
theorem tlits_induct (hA : Atoms At) {k : Nat} {σ : Nat → Term} {t : Term} (ht : TLits At Q k σ t) (h : ∀ i, Lits At P k (σ i))
    (hs : ∀ i a, At i a → Q i → Inner At P 0 a → P i) : TLits At P k σ t := by
  have here {k s} (h1 : Here At Q k s) (h2 : Inner At P k s) : Here At P k s := fun i a ha e =>
    hs i a ha (h1 i a ha e) (inner_shift0.1 (e ▸ h2))
  induction t generalizing k σ with
  | var i => trivial
  | sort | const | lit => exact here ht trivial
  | app _ _ ih1 ih2 =>
    have h1 := ih1 ht.2.1 h; have h2 := ih2 ht.2.2 h
    exact ⟨here ht.1 ⟨lits_subst hA h1 h, lits_subst hA h2 h⟩, h1, h2⟩
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    have h1 := ih1 ht.2.1 h; have h2 := ih2 ht.2.2 (lits_up hA h)
    exact ⟨here ht.1 ⟨lits_subst hA h1 h, lits_subst hA h2 (lits_up hA h)⟩, h1, h2⟩
  | letE _ _ _ _ ih1 ih2 =>
    have h1 := ih1 ht.2.1 h; have h2 := ih2 ht.2.2 (lits_up hA h)
    exact ⟨here ht.1 ⟨lits_subst hA h1 h, lits_subst hA h2 (lits_up hA h)⟩, h1, h2⟩
  | proj _ _ _ ih => have h1 := ih ht.2 h; exact ⟨here ht.1 (lits_subst hA h1 h), h1⟩

theorem lits_var (hA : Atoms At) {k i : Nat} : Lits At P k (.var i) := fun j a ha e => by
  obtain ⟨g, ls, Ds, rfl⟩ := hA.head ha
  rw [shift_apps] at e
  have := congrArg spine e
  rw [spine_apps] at this
  cases (Prod.mk.inj this).1

theorem lits_all (hA : Atoms At) (hs : ∀ i a, At i a → Inner At P 0 a → P i) {k : Nat} {t : Term} : Lits At P k t := by
  have := lits_subst hA (tlits_induct (Q := fun _ => True) (t := t) hA (tlits_of_forall fun _ => trivial)
    (fun i => lits_var hA (k := k) (i := i)) fun i a ha _ => hs i a ha) fun i => lits_var hA
  rwa [subst_var] at this

theorem inner_apps {k : Nat} {f : Term} {as : List Term} (h : Inner At P k (f.apps as)) : ∀ a ∈ as, Lits At P k a := by
  intro a ha
  rcases as.eq_nil_or_concat with rfl | ⟨bs, b, rfl⟩
  · cases ha
  · have key : ∀ (as : List Term) (f : Term), Lits At P k (f.apps as) → ∀ a ∈ as, Lits At P k a := by
      intro as
      induction as with
      | nil => intro _ _ _ h; cases h
      | cons x as ih =>
        intro f h a ha
        have key2 : ∀ (as : List Term) (f : Term), Lits At P k (f.apps as) → Lits At P k f := by
          intro as
          induction as with
          | nil => exact fun _ h => h
          | cons y as ih => exact fun f h => (ih _ h).2.1
        cases ha with
        | head => exact (key2 as _ h).2.2
        | tail _ ha => exact ih _ h a ha
    rw [List.concat_eq_append, apps_concat] at h
    rw [List.concat_eq_append] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact key _ _ h.1 a ha
    · cases List.mem_singleton.1 ha; exact h.2

/-- Induction from the last element. -/
theorem _root_.List.reverseRecOn' {α : Type} {P : List α → Prop} (as : List α) (nil : P []) (snoc : ∀ as a, P as → P (as ++ [a])) :
    P as := by
  rw [← as.reverse_reverse]
  induction as.reverse with
  | nil => exact nil
  | cons a as ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-! ### Values -/

variable {M : Model.{u}}

variable {I : Itp M} {v : Nat → Nat}

/-- A value depends on the variables of the term. -/
theorem val_uses {t : Term} {ρ ρ' : Nat → M.V} (h : ∀ i, Uses i t → ρ i = ρ' i) : val I v t ρ = val I v t ρ' := by
  have up {b : Term} {ρ ρ' : Nat → M.V} (h : ∀ i, Uses (i + 1) b → ρ i = ρ' i) (x : M.V) : ∀ i, Uses i b → cons x ρ i = cons x ρ' i
    | 0, _ => rfl
    | i + 1, hi => h i hi
  induction t generalizing ρ ρ' with
  | var i => exact h i rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [val, ihf fun i hi => h i (.inl hi), iha fun i hi => h i (.inr hi)]
  | lam A b ihA ihb => exact Lam_congr (ihA fun i hi => h i (.inl hi)) fun x _ => ihb (up (fun i hi => h i (.inr hi)) x)
  | pi A b ihA ihb => exact Pi_congr (ihA fun i hi => h i (.inl hi)) fun x _ => ihb (up (fun i hi => h i (.inr hi)) x)
  | letE A e b _ ihe ihb => simp only [val, ihe fun i hi => h i (.inl hi)]; exact ihb (up (fun i hi => h i (.inr hi)) _)
  | proj _ _ s ih => simp only [val, ih h]

end
end OwnTheory
