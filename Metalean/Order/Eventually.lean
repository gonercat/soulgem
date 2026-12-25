/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

/-! Filters: a notion of `P x` for enough `x`. -/

universe u v

namespace Metalean

class inductive Finite (α : Type u) : Prop
  | intro (l : List α) (h : ∀ a, a ∈ l)

instance {n : Nat} : Finite (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

instance {α : Type u} [h : Finite α] : Finite (Option α) :=
  have ⟨l, h⟩ := h
  ⟨none :: l.map some, fun
    | none => .head _
    | some a => .tail _ (List.mem_map_of_mem (h a))⟩

instance {α : Type u} {β : α → Type v} [h : Finite α] [k : ∀ a, Finite (β a)] : Finite (Sigma β) :=
  have ⟨l, h⟩ := h
  have k a : ∃ l : List (β a), ∀ b, b ∈ l := have ⟨l, h⟩ := k a; ⟨l, h⟩
  ⟨l.flatMap fun a => (k a).choose.map (Sigma.mk a), fun ⟨a, b⟩ =>
    List.mem_flatMap.mpr ⟨a, h a, List.mem_map_of_mem ((k a).choose_spec b)⟩⟩

structure Filter (α : Type u) where
  holds : (α → Prop) → Prop
  of_forall : ∀ {P}, (∀ x, P x) → holds P
  mono : ∀ {P Q : α → Prop}, holds P → (∀ x, P x → Q x) → holds Q
  and : ∀ {P Q : α → Prop}, holds P → holds Q → holds fun x => P x ∧ Q x

namespace Filter

variable {α : Type u} {F : Filter α} {P Q : α → Prop}

def Eventually (P : α → Prop) (F : Filter α) : Prop := F.holds P

@[inherit_doc] notation "∀ᶠ " x " in " F ", " P => Eventually (fun x => P) F

theorem Eventually.of_forall (h : ∀ x, P x) : ∀ᶠ x in F, P x := F.of_forall h

theorem Eventually.mono (h : ∀ᶠ x in F, P x) (k : ∀ x, P x → Q x) : ∀ᶠ x in F, Q x := F.mono h k

theorem Eventually.and (h : ∀ᶠ x in F, P x) (k : ∀ᶠ x in F, Q x) : ∀ᶠ x in F, P x ∧ Q x := F.and h k

@[simp] theorem eventually_all {ι : Type v} [Finite ι] {P : ι → α → Prop} :
    (∀ᶠ x in F, ∀ i, P i x) ↔ ∀ i, ∀ᶠ x in F, P i x := by
  refine ⟨fun h i => h.mono fun _ h => h i, fun h => ?_⟩
  have ⟨l, hl⟩ := ‹Finite ι›
  have key : ∀ l : List ι, ∀ᶠ x in F, ∀ i ∈ l, P i x := by
    intro l
    induction l with
    | nil => exact .of_forall fun _ _ h => nomatch h
    | cons i l ih => exact ((h i).and ih).mono fun x ⟨h, k⟩ => List.forall_mem_cons.mpr ⟨h, k⟩
  exact (key l).mono fun _ h i => h i (hl i)

def at_ (a : α) : Filter α := ⟨fun P => P a, fun h => h a, fun h k => k a h, fun h k => ⟨h, k⟩⟩

def atTop : Filter Nat where
  holds P := ∃ n, ∀ k, n ≤ k → P k
  of_forall h := ⟨0, fun k _ => h k⟩
  mono h k := have ⟨n, h⟩ := h; ⟨n, fun m hm => k m (h m hm)⟩
  and h k := have ⟨n, h⟩ := h; have ⟨m, k⟩ := k
    ⟨max n m, fun i hi => ⟨h i (Nat.le_trans (Nat.le_max_left _ _) hi), k i (Nat.le_trans (Nat.le_max_right _ _) hi)⟩⟩

theorem eventually_atTop {P : Nat → Prop} : (∀ᶠ k in atTop, P k) ↔ ∃ n, ∀ k, n ≤ k → P k := .rfl

theorem eventually_ge_atTop (n : Nat) : ∀ᶠ k in atTop, n ≤ k := ⟨n, fun _ h => h⟩

theorem Eventually.exists {P : Nat → Prop} (h : ∀ᶠ k in atTop, P k) : ∃ k, P k :=
  have ⟨n, h⟩ := h; ⟨n, h n (Nat.le_refl n)⟩

end Filter

syntax "filter_upwards" " [" term,+ "]" " with " ident (ppSpace colGt term:max)+ (" using " term)? : tactic

macro_rules
  | `(tactic| filter_upwards [$hs,*] with $x $as* $[using $e]?) => do
    let hs := hs.getElems
    let h ← hs.pop.foldrM (fun h k => `(Filter.Eventually.and $h $k)) hs.back!
    let p ← as.pop.foldrM (fun a b => `(⟨$a, $b⟩)) as.back!
    match e with
    | some e => `(tactic| exact Filter.Eventually.mono $h fun $x $p => $e)
    | none => `(tactic| refine Filter.Eventually.mono $h fun $x $p => ?_)

end Metalean
