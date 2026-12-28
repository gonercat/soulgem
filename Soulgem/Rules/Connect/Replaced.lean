module

public import Soulgem.Rules.Connect.Ctors

/-! The scan of a constructor is the clause `replaced`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

variable {ps : List Name}

theorem hasVar_reads {t : Tree} : ∀ {i : Nat}, (tm ps t).hasVar i = true ↔ t.reads i := by
  induction t with
  | atom | sort | const | lit => intro i; simp [tm, hasVar, Tree.reads]
  | bvar j => intro i; simp only [tm, hasVar, Tree.reads, beq_iff_eq]; exact eq_comm
  | app a b ha hb | lam a b ha hb | pi a b ha hb => intro i; simp only [tm, hasVar, Bool.or_eq_true, ha, hb, Tree.reads]
  | letE a v b ha hv hb => intro i; simp only [tm, hasVar, Bool.or_eq_true, ha, hv, hb, Tree.reads, or_assoc]
  | proj _ _ s ih => intro i; simp only [tm, hasVar, ih, Tree.reads]

theorem hasVars_iff {t : Tree} {n p : Nat} : (tm ps t).hasVars n p = true ↔ ∃ i < n, t.reads (p + i) := by
  simp [hasVars, hasVar_reads]

/-- What the scan knows of a container: its record. -/
structure Known (find : Name → Option RawBlock) (κ : Nat → Option (Nat × Nat)) (C : List (Name × Nat)) (n r : Nat) : Prop where
  nested : ∀ i, i < r ↔ ∃ g s, κ i = some (g + 1, s)
  family : ∀ i, i < n ↔ κ i ≠ none
  known : ∀ c k, (c, k) ∈ C → ∃ b, find c = some b ∧ b.nparams = k

variable {find : Name → Option RawBlock} {κ : Nat → Option (Nat × Nat)} {C : List (Name × Nat)} {n r : Nat} (K : Known find κ C n r)
include K

omit K in
theorem headed (h : Tree) (hs : ∀ f a, h ≠ .app f a) : (tm ps h).spine = (tm ps h, []) := by
  cases h with
  | app f a => exact absurd rfl (hs f a)
  | _ => rfl

omit K in
theorem spine_tm (t : Tree) (as : List Tree) : (tm ps (t.apps as)).spine = ((tm ps (t.spine []).1).spine.1, (tm ps (t.spine []).1).spine.2 ++ ((t.spine []).2 ++ as).map (tm ps)) := by
  have h := t.apps_spine []
  conv => lhs; rw [show t = (t.spine []).1.apps (t.spine []).2 from h.symm, Port.tm_apps, Port.tm_apps, spine_apps, spine_apps]
  simp

theorem heads_replaced {d m m' : Nat} {t : Tree} (h : RawBlock.Heads κ d t m m') :
    (tm ps t).replaced C n r d = true ∧ ∃ i < r, (tm ps t).spine.1 = .var (d + i) := by
  induction h with
  | @old i g s _ h _ => exact ⟨rfl, i, (K.nested i).2 ⟨g, s, h⟩, rfl⟩
  | @new i s _ h => exact ⟨rfl, i, (K.nested i).2 ⟨_, s, h⟩, rfl⟩
  | @arg f a _ _ _ h2 ih =>
    obtain ⟨h3, i, h4, h5⟩ := ih
    refine ⟨?_, i, h4, h5⟩
    have e : (Term.app (tm ps f) (tm ps a)).spine.1 = .var (d + i) := h5
    have h6 : (tm ps a).hasVars r d = false := by
      rw [Bool.eq_false_iff, ne_eq, hasVars_iff]
      rintro ⟨j, hj, h7⟩
      obtain ⟨g, s, h8⟩ := (K.nested j).1 hj
      exact h2 j g s h7 h8
    simp only [tm, Term.replaced, e, h3, h6]
    simp [h4]

/-- **What the scan accepts leaves no nested occurrence unreplaced.** -/
theorem scans_replaced {d m m' : Nat} {t : Tree} (h : RawBlock.Scans find κ d t m m') : (tm ps t).replaced C n r d = true := by
  induction h with
  | bound | plain | own | sort | const | lit => rfl
  | nest h => exact (heads_replaced K h).1
  | @app d f a _ _ _ hF _ _ h1 h2 =>
    have e : (Term.app (tm ps f) (tm ps a)).spine = _ := spine_tm (ps := ps) (.app f a) ([])
    have hh := Tree.spine_head (.app f a) ([])
    simp only [tm, Term.replaced, e, h1, h2, List.append_nil]
    obtain ⟨F1, F2⟩ := hF
    have hap := (Tree.app f a).apps_spine []
    generalize (Tree.app f a).spine [] = x at F1 F2 hh hap ⊢
    obtain ⟨g, as⟩ := x
    simp only at F1 F2 hh hap ⊢
    simp only [headed (ps := ps) g hh, List.nil_append]
    cases g with
    | const c us =>
      simp only [tm]
      have : (C.contains (c, (as.map (tm ps)).length) && (as.map (tm ps)).any (·.hasVars n d)) = false := by
        rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true]
        rintro ⟨h4, x, hx, h5⟩
        obtain ⟨b, h6, h7⟩ := K.known _ _ h4
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, hi, h8⟩ := hasVars_iff.1 h5
        rw [List.length_map] at h7
        exact (K.family i).1 hi (F2 c us as b rfl h6 (Nat.le_of_eq h7) a (by rw [h7, List.take_length]; exact ha) i h8)
      simp only [this]; rfl
    | bvar j =>
      simp only [tm]
      have : ¬ (d ≤ j ∧ j < d + r) := fun ⟨h4, h5⟩ => by
        obtain ⟨g, s, h6⟩ := (K.nested (j - d)).1 (by omega)
        exact F1 (j - d) g s (by rw [Nat.add_sub_cancel' h4]) h6
      simp [this]
    | app x y => exact absurd rfl (hh x y)
    | _ => simp [tm]
  | lam _ _ i1 i2 | pi _ _ i1 i2 =>
    simp only [tm, Term.replaced, i1, i2]; rfl
  | letE _ _ _ i1 i2 i3 =>
    simp only [tm, Term.replaced, i1, i2, i3]; rfl
  | proj _ i1 => exact i1

omit K in
/-- The fields of a scanned constructor are scanned. -/
theorem _root_.Soulgem.RawBlock.Scans.fields {t : Tree} : ∀ {As : List Tree} {d m m' : Nat}, RawBlock.Scans find κ d (As.foldr .pi t) m m' →
    (∀ (j : Nat) A, As[j]? = some A → ∃ k k', RawBlock.Scans find κ (d + j) A k k') ∧ ∃ k, RawBlock.Scans find κ (d + As.length) t k m'
  | [], _, _, _, h => ⟨nofun, _, h⟩
  | A :: As, d, _, _, .pi h1 h2 => by
    obtain ⟨h3, h4⟩ := RawBlock.Scans.fields h2
    refine ⟨fun j B hB => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h4⟩
    cases j with
    | zero => cases hB; exact ⟨_, _, h1⟩
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using h3 j B hB
  | _ :: _, _, _, _, .nest h => by cases h

end Soulgem.Conn
