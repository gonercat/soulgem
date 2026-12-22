module

public import Policy.Defs
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IOError
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Data.DHashMap.RawDef

@[expose] public section

/-! # The pinned baseline as the exclusions' handle -/

namespace Soulgem.Policy

open Lean

/-! The three derived `BEq`s `ciEq` reads besides the lawful ones (`Name`, `Nat`, `Bool`, lists of names). -/

theorem safety_beq_trans {a b c : DefinitionSafety} (h1 : (a == b) = true) (h2 : (b == c) = true) :
    (a == c) = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

theorem quotKind_beq_trans {a b c : QuotKind} (h1 : (a == b) = true) (h2 : (b == c) = true) : (a == c) = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

theorem hints_beq_trans {a b c : ReducibilityHints} (h1 : (a == b) = true) (h2 : (b == c) = true) :
    (a == c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all [BEq.beq] <;>
    first | decide | omega | simp_all [instBEqReducibilityHints.beq]

/-! ## P's equality is transitive -/

theorem levelEq_trans {a b c : Level} (h1 : levelEq a b = true) (h2 : levelEq b c = true) :
    levelEq a c = true := by
  induction a generalizing b c with
  | zero => cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢
  | succ a ih =>
    cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢; exact ih h1 h2
  | max a a' ih ih' =>
    cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢
    exact ⟨ih h1.1 h2.1, ih' h1.2 h2.2⟩
  | imax a a' ih ih' =>
    cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢
    exact ⟨ih h1.1 h2.1, ih' h1.2 h2.2⟩
  | param n => cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢; simp_all
  | mvar m => cases b <;> simp [levelEq] at h1; cases c <;> simp [levelEq] at h2 ⊢; simp_all

theorem levelsEq_trans : ∀ {a b c : List Level}, levelsEq a b = true → levelsEq b c = true → levelsEq a c = true
  | [], [], [], _, _ => rfl
  | x :: a, y :: b, z :: c, h1, h2 => by
    simp only [levelsEq, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨levelEq_trans h1.1 h2.1, levelsEq_trans h1.2 h2.2⟩
  | [], _ :: _, _, h1, _ | _ :: _, [], _, h1, _ => by simp [levelsEq] at h1
  | [], [], _ :: _, _, h2 | _ :: _, _ :: _, [], _, h2 => by simp [levelsEq] at h2

theorem exprEq_trans {a b c : Expr} (h1 : exprEq a b = true) (h2 : exprEq b c = true) :
    exprEq a c = true := by
  induction a generalizing b c with
  | bvar i => cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢; simp_all
  | fvar i => cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢; simp_all
  | mvar i => cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢; simp_all
  | sort u => cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢; exact levelEq_trans h1 h2
  | const n us =>
    cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢
    exact ⟨h1.1.trans h2.1, levelsEq_trans h1.2 h2.2⟩
  | app f a ihf iha =>
    cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢
    exact ⟨ihf h1.1 h2.1, iha h1.2 h2.2⟩
  | lam _ t b' _ iht ihb =>
    cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢
    exact ⟨iht h1.1 h2.1, ihb h1.2 h2.2⟩
  | forallE _ t b' _ iht ihb =>
    cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢
    exact ⟨iht h1.1 h2.1, ihb h1.2 h2.2⟩
  | letE _ t v b' _ iht ihv ihb =>
    cases b <;> simp [exprEq, and_assoc] at h1; cases c <;> simp [exprEq, and_assoc] at h2 ⊢
    exact ⟨h1.1.trans h2.1, iht h1.2.1 h2.2.1, ihv h1.2.2.1 h2.2.2.1, ihb h1.2.2.2 h2.2.2.2⟩
  | lit l =>
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | (n' | s') | _ | _ <;>
      rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | (n'' | s'') | _ | _ <;>
      cases l <;> simp_all [exprEq]
  | mdata _ e ih => cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢; exact ih h1 h2
  | proj s i e ih =>
    cases b <;> simp [exprEq] at h1; cases c <;> simp [exprEq] at h2 ⊢
    exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩, ih h1.2 h2.2⟩

theorem rulesEq_trans :
    ∀ {a b c : List RecursorRule}, rulesEq a b = true → rulesEq b c = true → rulesEq a c = true
  | [], [], [], _, _ => rfl
  | x :: a, y :: b, z :: c, h1, h2 => by
    simp only [rulesEq, exprEqP_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1.1.1.trans h2.1.1.1, h1.1.1.2.trans h2.1.1.2⟩, exprEq_trans h1.1.2 h2.1.2⟩,
      rulesEq_trans h1.2 h2.2⟩
  | [], _ :: _, _, h1, _ | _ :: _, [], _, h1, _ => by simp [rulesEq] at h1
  | [], [], _ :: _, _, h2 | _ :: _, _ :: _, [], _, h2 => by simp [rulesEq] at h2

theorem ciEq_trans {a b c : ConstantInfo} (h1 : ciEq a b = true) (h2 : ciEq b c = true) : ciEq a c = true := by
  cases a <;> cases b <;> simp [ciEq] at h1 <;> cases c <;> simp [ciEq] at h2 ⊢ <;>
    simp only [cvalEq, exprEqP_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢ <;>
    revert h1 h2 <;> simp only [and_imp] <;> intros <;>
    (repeat' constructor) <;>
    first
      | (apply exprEq_trans <;> assumption)
      | (apply rulesEq_trans <;> assumption)
      | (apply hints_beq_trans <;> assumption)
      | (apply safety_beq_trans <;> assumption)
      | (apply quotKind_beq_trans <;> assumption)
      | simp_all

/-! ## Folds that push the failures -/

theorem foldl_isEmpty {α β : Type} {f : Array β → α → Array β} {P : α → Prop}
    (hf : ∀ acc x, (f acc x).isEmpty = true → acc.isEmpty = true ∧ P x) :
    ∀ (l : List α) (acc : Array β), (l.foldl f acc).isEmpty = true → acc.isEmpty = true ∧ ∀ x ∈ l, P x
  | [], _, h => ⟨h, by simp⟩
  | x :: l, acc, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := foldl_isEmpty hf l _ h
    obtain ⟨h3, h4⟩ := hf acc x h1
    exact ⟨h3, by simpa [h4] using h2⟩

theorem foldl_keep {α β : Type} {f : β → α → β} {P : α → Prop} (hf : ∀ acc x, P x → f acc x = acc) :
    ∀ (l : List α) (acc : β), (∀ x ∈ l, P x) → l.foldl f acc = acc
  | [], _, _ => rfl
  | x :: l, acc, h => by
    rw [List.foldl_cons, hf acc x (h x (by simp))]
    exact foldl_keep hf l acc fun y hy => h y (by simp [hy])

/-! ## In P, `E` holds every pinned entry -/

theorem inPolicy_lit {E : LeanExport.ExportedEnv} (h : InPolicy E) :
    litClosed = true ∧ (clauseLit E.constMap).isEmpty = true := by
  unfold InPolicy policyL at h
  split at h
  · simp only [policyLOnTrace, Bool.and_eq_true, and_assoc] at h
    exact ⟨h.1, h.2.1⟩
  · contradiction

theorem clauseLit_at {E : Env} (h : (clauseLit E).isEmpty = true) {c : ConstantInfo} (hc : c ∈ Pin.pinned) :
    ∃ e, E[c.name]? = some e ∧ ciEq c e = true := by
  unfold clauseLit at h
  refine (foldl_isEmpty (P := fun c => ∃ e, E[c.name]? = some e ∧ ciEq c e = true) ?_ _ _ h).2 c hc
  intro acc x hx
  split at hx
  · rename_i e he
    split at hx
    · exact ⟨hx, e, he, by assumption⟩
    · simp [Array.isEmpty_push] at hx
  · simp [Array.isEmpty_push] at hx

theorem clauseLit_of {E : Env} (h : ∀ c ∈ Pin.pinned, ∃ e, E[c.name]? = some e ∧ ciEq c e = true) :
    (clauseLit E).isEmpty = true := by
  unfold clauseLit
  rw [foldl_keep (P := fun c => ∃ e, E[c.name]? = some e ∧ ciEq c e = true) _ _ _ h]
  · rfl
  · intro acc x ⟨e, he, hce⟩
    simp only [he, hce, ↓reduceIte]

theorem clause0_at {B : Env} {k : Std.HashSet Name} (h : (clause0 B k).isEmpty = true) {c : ConstantInfo}
    (hc : c ∈ Pin.pinned) : k.contains c.name = true ∧ (refs c).all (fun m => (pinOf m).isSome) = true ∧
      ∃ b, B[c.name]? = some b ∧ ciEq c b = true := by
  unfold clause0 at h
  refine (foldl_isEmpty (P := fun c => k.contains c.name = true ∧
    (refs c).all (fun m => (pinOf m).isSome) = true ∧ ∃ b, B[c.name]? = some b ∧ ciEq c b = true)
    ?_ _ _ h).2 c hc
  intro acc x hx
  by_cases hc : pinOk B k x = true
  · simp only [hc, ↓reduceIte] at hx
    refine ⟨hx, ?_⟩
    unfold pinOk at hc
    simp only [refsPinned_eq] at hc
    cases hB : B[x.name]? <;> simp only [hB, Bool.and_eq_true, Bool.and_false, Bool.false_eq_true] at hc
    exact ⟨hc.1.1, hc.1.2, _, rfl, hc.2⟩
  · simp [hc, Array.isEmpty_push] at hx

theorem clause1_at {B E : Env} {k : Std.HashSet Name} (h : (clause1 B E k).isEmpty = true) {n : Name}
    (hn : k.contains n = true) : ∃ b e, B[n]? = some b ∧ E[n]? = some e ∧ ciEq b e = true := by
  unfold clause1 at h
  rw [Std.HashSet.fold_eq_foldl_toList] at h
  refine (foldl_isEmpty (P := fun n => ∃ b e, B[n]? = some b ∧ E[n]? = some e ∧ ciEq b e = true) ?_ _ _ h).2 n
    (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 hn))
  intro acc x hx
  split at hx
  · rename_i b e hb he
    split at hx
    · exact ⟨hx, b, e, hb, he, by assumption⟩
    · simp [Array.isEmpty_push] at hx
  · simp [Array.isEmpty_push] at hx

theorem mem_pinned_of_pinOf {n : Name} {c : ConstantInfo} (h : pinOf n = some c) : c ∈ Pin.pinned ∧ c.name = n := by
  unfold pinOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem pinned_of_litP (P : LeanExport.ExportedEnv → Prop)
    (hP : ∀ {E : LeanExport.ExportedEnv}, P E → litClosed = true ∧ (clauseLit E.constMap).isEmpty = true) {E : LeanExport.ExportedEnv} (h : P E) {n : Name} {c : ConstantInfo}
    (hc : pinOf n = some c) : ∃ e, E.constMap[n]? = some e ∧ ciEq c e = true := by
  obtain ⟨hmem, rfl⟩ := mem_pinned_of_pinOf hc
  exact clauseLit_at (hP h).2 hmem

theorem inPolicy_pinned {E : LeanExport.ExportedEnv} (h : InPolicy E) {n : Name} {c : ConstantInfo}
    (hc : pinOf n = some c) : ∃ e, E.constMap[n]? = some e ∧ ciEq c e = true :=
  pinned_of_litP InPolicy inPolicy_lit h hc

theorem inPolicy_of_inPolicyB {B E : LeanExport.ExportedEnv} (h : InPolicyB B E) : InPolicy E := by
  unfold InPolicyB policyB at h
  split at h
  · rename_i k _
    unfold policyWith at h
    unfold InPolicy policyL
    split at h
    · simp only [policyOnTrace, Bool.and_eq_true, and_assoc] at h
      obtain ⟨h0, -, h1, -, h3, h4, h5, h6⟩ := h
      simp only [policyLOnTrace, Bool.and_eq_true, and_assoc]
      refine ⟨?_, clauseLit_of fun c hc => ?_, h3, h4, h5, h6⟩
      · unfold litClosed
        simp only [refsPinned_eq]
        exact List.all_eq_true.2 fun c hc => (clause0_at h0 hc).2.1
      · obtain ⟨hk, -, b, hb, hcb⟩ := clause0_at h0 hc
        obtain ⟨b', e, hb', he, hbe⟩ := clause1_at h1 hk
        rw [hb] at hb'
        cases hb'
        exact ⟨e, he, ciEq_trans hcb hbe⟩
    · contradiction
  · contradiction

theorem keyedNames_pinned : keyedNames.all (fun n => (pinOf n).isSome) = true := by decide +kernel

/-! ## The exclusions' form -/

def DiffersAt (E : LeanExport.ExportedEnv) (n : Name) : Prop :=
  ∀ c, pinOf n = some c → ∀ e, E.constMap[n]? = some e → ciEq c e = false

theorem differsAt_of_unpinned (E : LeanExport.ExportedEnv) {n : Name} (hn : pinOf n = none) : DiffersAt E n := by
  intro c hc
  rw [hn] at hc
  cases hc

theorem not_differsAtP (P : LeanExport.ExportedEnv → Prop)
    (hP : ∀ {E : LeanExport.ExportedEnv}, P E → litClosed = true ∧ (clauseLit E.constMap).isEmpty = true) {E : LeanExport.ExportedEnv} (h : P E) {n : Name} (hn : (pinOf n).isSome = true) :
    ¬ DiffersAt E n := by
  intro hd
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨e, he, hce⟩ := pinned_of_litP P hP h hc
  rw [hd c hc e he] at hce
  contradiction

/-! ## An exclusion is a list of roots -/

/-- The names reachable from `roots` through the pinned entries' references. -/
inductive PinReach (roots : List Name) : Name → Prop
  | root {n : Name} : n ∈ roots → PinReach roots n
  | ref {n m : Name} {c : ConstantInfo} : PinReach roots n → pinOf n = some c → m ∈ refs c → PinReach roots m

def RootsOk (roots : List Name) : Bool := !roots.isEmpty && roots.all (fun n => (pinOf n).isSome)

/-- A row's exclusion: the roots are `RootsOk`, and in P no export differs from Init at a name reachable from them. -/
def PinExcl (roots : List Name) : Prop :=
  RootsOk roots = true ∧ ∀ E, InPolicy E → ∀ n, PinReach roots n → ¬ DiffersAt E n

/-- `PinExcl` over an acceptance predicate `P` in place of `InPolicy`. -/
def PinExclP (P : LeanExport.ExportedEnv → Prop) (roots : List Name) : Prop :=
  RootsOk roots = true ∧ ∀ E, P E → ∀ n, PinReach roots n → ¬ DiffersAt E n

theorem pinReach_pinnedP (P : LeanExport.ExportedEnv → Prop)
    (hP : ∀ {E : LeanExport.ExportedEnv}, P E → litClosed = true ∧ (clauseLit E.constMap).isEmpty = true) {E : LeanExport.ExportedEnv} (h : P E) {roots : List Name}
    (hr : roots.all (fun n => (pinOf n).isSome) = true) {n : Name} (hn : PinReach roots n) :
    (pinOf n).isSome = true := by
  have hl := (hP h).1
  unfold litClosed at hl
  simp only [refsPinned_eq] at hl
  induction hn with
  | root hm => exact List.all_eq_true.1 hr _ hm
  | ref _ hc hm _ =>
    obtain ⟨hmem, -⟩ := mem_pinned_of_pinOf hc
    exact Array.all_eq_true_iff_forall_mem.1 (List.all_eq_true.1 hl _ hmem) _ hm

theorem pinExclP (P : LeanExport.ExportedEnv → Prop)
    (hP : ∀ {E : LeanExport.ExportedEnv}, P E → litClosed = true ∧ (clauseLit E.constMap).isEmpty = true) (roots : List Name) (h : RootsOk roots = true) : PinExclP P roots :=
  have hr : roots.all (fun n => (pinOf n).isSome) = true := by
    simp only [RootsOk, Bool.and_eq_true] at h; exact h.2
  ⟨h, fun _ hE _ hn => not_differsAtP P hP hE (pinReach_pinnedP P hP hE hr hn)⟩

theorem pinExcl (roots : List Name) (h : RootsOk roots = true) : PinExcl roots :=
  pinExclP InPolicy inPolicy_lit roots h

theorem PinExclP.nonvacuous (P : LeanExport.ExportedEnv → Prop) {roots : List Name} (h : PinExclP P roots) :
    ∃ n, PinReach roots n ∧ ∀ E : LeanExport.ExportedEnv, E.constMap[n]? = none → DiffersAt E n := by
  obtain ⟨h0, -⟩ := h
  cases roots with
  | nil => simp [RootsOk] at h0
  | cons n _ => exact ⟨n, .root (by simp), fun E hE _ _ e he => by rw [hE] at he; cases he⟩

theorem PinExcl.nonvacuous {roots : List Name} (h : PinExcl roots) :
    ∃ n, PinReach roots n ∧ ∀ E : LeanExport.ExportedEnv, E.constMap[n]? = none → DiffersAt E n :=
  PinExclP.nonvacuous InPolicy h

example : pinOf `Soulgem.NotInInit = none := by decide +kernel
example : (pinOf `Bool.false).isSome = true := by decide +kernel

end Soulgem.Policy

#print axioms Soulgem.Policy.inPolicy_pinned
#print axioms Soulgem.Policy.inPolicy_of_inPolicyB
#print axioms Soulgem.Policy.keyedNames_pinned
#print axioms Soulgem.Policy.pinExcl
#print axioms Soulgem.Policy.pinExclP
#print axioms Soulgem.Policy.pinned_of_litP
#print axioms Soulgem.Policy.PinExcl.nonvacuous
#print axioms Soulgem.Policy.PinExclP.nonvacuous
