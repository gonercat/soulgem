import Policy.Defs

/-!
# The pinned baseline as the exclusions' handle

A kernel rule counts as covered when a P clause excludes it. An exclusion reads facts about Init's entries, and
Init's export is too large for any kernel proof to read. P compares `E` with the literal `Pin.pinned`
(Policy/Defs.lean), so an exclusion is a theorem over every `E`, with `InPolicy E` its only hypothesis, and it rests on
no run. That Init's own export is in P is what ties the literal to Init's entries.

`inPolicy_pinned`: in P, `E` holds each pinned entry up to P's equality. `DiffersAt E n`: `E` lacks the pinned entry at
`n` (every `E` at an unpinned `n`). An exclusion is `PinExcl roots` (below): no export in P differs from
Init at a name reachable from the roots, and the kernel checks the roots are pinned. `inPolicy_of_inPolicyB`: P
relative to any baseline is contained in this one, so the literal does not narrow P.
-/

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

/-- A fold whose step keeps the accumulator at every member returns it. -/
theorem foldl_keep {α β : Type} {f : β → α → β} {P : α → Prop} (hf : ∀ acc x, P x → f acc x = acc) :
    ∀ (l : List α) (acc : β), (∀ x ∈ l, P x) → l.foldl f acc = acc
  | [], _, _ => rfl
  | x :: l, acc, h => by
    rw [List.foldl_cons, hf acc x (h x (by simp))]
    exact foldl_keep hf l acc fun y hy => h y (by simp [hy])

/-! ## In P, `E` holds every pinned entry -/

/-- The two conjuncts an exclusion reads, out of `InPolicy`. -/
theorem inPolicy_lit {E : LeanExport.ExportedEnv} (h : InPolicy E) :
    litClosed = true ∧ (clauseLit E.constMap).isEmpty = true := by
  unfold InPolicy policyL at h
  split at h
  · simp only [policyLOnTrace, Bool.and_eq_true, and_assoc] at h
    exact ⟨h.1, h.2.1⟩
  · contradiction

/-- Clause L read at one pinned entry. -/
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

/-- Clause L holds when every pinned entry has its equal in `E`. -/
theorem clauseLit_of {E : Env} (h : ∀ c ∈ Pin.pinned, ∃ e, E[c.name]? = some e ∧ ciEq c e = true) :
    (clauseLit E).isEmpty = true := by
  unfold clauseLit
  rw [foldl_keep (P := fun c => ∃ e, E[c.name]? = some e ∧ ciEq c e = true) _ _ _ h]
  · rfl
  · intro acc x ⟨e, he, hce⟩
    simp only [he, hce, ↓reduceIte]

/-- Clause 0 read at one pinned entry. -/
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
    cases hB : B[x.name]? <;> simp only [hB, Bool.and_eq_true, Bool.and_false, Bool.false_eq_true] at hc
    exact ⟨hc.1.1, hc.1.2, _, rfl, hc.2⟩
  · simp [hc, Array.isEmpty_push] at hx

/-- Clause 1 read at one member of `B_K`. -/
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

/-- In P, `E` has the pinned entry at every pinned name, up to P's equality. -/
theorem inPolicy_pinned {E : LeanExport.ExportedEnv} (h : InPolicy E) {n : Name} {c : ConstantInfo}
    (hc : pinOf n = some c) : ∃ e, E.constMap[n]? = some e ∧ ciEq c e = true := by
  obtain ⟨hmem, rfl⟩ := mem_pinned_of_pinOf hc
  exact clauseLit_at (inPolicy_lit h).2 hmem

/-- The literal does not narrow P: an export in P relative to any baseline `B` is in the claim's P. Clause 0 gives
`ciEq c b` at each pinned `c` and puts `c`'s name in `B_K`; clause 1 gives `ciEq b e` there; `ciEq_trans` joins them.
Clauses 3-6 are the same functions of `E` in both. -/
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
        exact List.all_eq_true.2 fun c hc => (clause0_at h0 hc).2.1
      · obtain ⟨hk, -, b, hb, hcb⟩ := clause0_at h0 hc
        obtain ⟨b', e, hb', he, hbe⟩ := clause1_at h1 hk
        rw [hb] at hb'
        cases hb'
        exact ⟨e, he, ciEq_trans hcb hbe⟩
    · contradiction
  · contradiction

/-- Clause 2 over the literal: every keyed name is pinned, so with clause 0 no declaration of an `E` in P
outside the literal has a keyed name. The kernel decides it. -/
theorem keyedNames_pinned : keyedNames.all (fun n => (pinOf n).isSome) = true := by decide +kernel

/-! ## The exclusions' form -/

/-- `E` differs from the 4.36 Init baseline at `n`: `E` has no entry at `n` equal to the pinned one. It fails closed:
at an unpinned `n` (`pinOf n = none`) it holds of every `E` (`differsAt_of_unpinned`), so an exclusion `¬ DiffersAt E n`
at a name `B_K` lacks would make P empty (Init's own export is in P); `not_differsAt` asks for `n` to be pinned,
and the kernel decides that. -/
def DiffersAt (E : LeanExport.ExportedEnv) (n : Name) : Prop :=
  ∀ c, pinOf n = some c → ∀ e, E.constMap[n]? = some e → ciEq c e = false

theorem differsAt_of_unpinned (E : LeanExport.ExportedEnv) {n : Name} (hn : pinOf n = none) : DiffersAt E n := by
  intro c hc
  rw [hn] at hc
  cases hc

theorem not_differsAt {E : LeanExport.ExportedEnv} (h : InPolicy E) {n : Name} (hn : (pinOf n).isSome = true) :
    ¬ DiffersAt E n := by
  intro hd
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨e, he, hce⟩ := inPolicy_pinned h hc
  rw [hd c hc e he] at hce
  contradiction

/-! ## An exclusion is a list of roots

An exclusion is `PinExcl roots` for a literal list `roots`. The class it excludes is "`E` differs from Init at
some name reachable from `roots`" (`PinReach`: a root, or a name that the pinned entry of a reachable name refers to,
through `refs`, the relation `B_K` is closed under). Reachability covers what the kernel unfolds from the roots'
entries (`String.ofList`'s body names `List.utf8Encode`), so a row's class is read off its roots.
The statement carries its own guard: its first part, that the roots are non-empty and every root is pinned, has no
proof for `[]` nor at a name `B_K` lacks (a typo, a private name in source spelling). Names reached past the roots are
pinned in P by `litClosed`. A walk that checks a cited constant's type is `PinExcl <literal>` needs no other
test of what the exclusion means. -/

/-- The names reachable from `roots` through the pinned entries' references. -/
inductive PinReach (roots : List Name) : Name → Prop
  | root {n : Name} : n ∈ roots → PinReach roots n
  | ref {n m : Name} {c : ConstantInfo} : PinReach roots n → pinOf n = some c → m ∈ refs c → PinReach roots m

/-- The roots an exclusion may name: at least one, and every one pinned. With no root the reach is empty and the
exclusion excludes nothing, so `[]` has no proof; the kernel decides it. -/
def RootsOk (roots : List Name) : Bool := !roots.isEmpty && roots.all (fun n => (pinOf n).isSome)

/-- A row's exclusion: the roots are `RootsOk`, and in P no export differs from Init at a name reachable from them. -/
def PinExcl (roots : List Name) : Prop :=
  RootsOk roots = true ∧ ∀ E, InPolicy E → ∀ n, PinReach roots n → ¬ DiffersAt E n

/-- In P, every name reachable from pinned roots is pinned (P's `litClosed`). -/
theorem pinReach_pinned {E : LeanExport.ExportedEnv} (h : InPolicy E) {roots : List Name}
    (hr : roots.all (fun n => (pinOf n).isSome) = true) {n : Name} (hn : PinReach roots n) :
    (pinOf n).isSome = true := by
  have hl := (inPolicy_lit h).1
  unfold litClosed at hl
  induction hn with
  | root hm => exact List.all_eq_true.1 hr _ hm
  | ref _ hc hm _ =>
    obtain ⟨hmem, -⟩ := mem_pinned_of_pinOf hc
    exact Array.all_eq_true_iff_forall_mem.1 (List.all_eq_true.1 hl _ hmem) _ hm

/-- Every non-empty list of pinned roots is excluded; the kernel decides `h` (`pinExcl roots (by decide +kernel)`). -/
theorem pinExcl (roots : List Name) (h : RootsOk roots = true) : PinExcl roots :=
  have hr : roots.all (fun n => (pinOf n).isSome) = true := by
    simp only [RootsOk, Bool.and_eq_true] at h; exact h.2
  ⟨h, fun _ hP _ hn => not_differsAt hP (pinReach_pinned hP hr hn)⟩

/-- No exclusion is vacuous: its reach has a member, and every export without an entry there is in its class (so the
class is non-empty for every provable `PinExcl`, not only for the rows a reader checked). -/
theorem PinExcl.nonvacuous {roots : List Name} (h : PinExcl roots) :
    ∃ n, PinReach roots n ∧ ∀ E : LeanExport.ExportedEnv, E.constMap[n]? = none → DiffersAt E n := by
  obtain ⟨h0, -⟩ := h
  cases roots with
  | nil => simp [RootsOk] at h0
  | cons n _ => exact ⟨n, .root (by simp), fun E hE _ _ e he => by rw [hE] at he; cases he⟩

/-- Boundary: an unpinned name gives `none`, and `Bool.false` is pinned. -/
example : pinOf `Soulgem.NotInInit = none := by decide +kernel
example : (pinOf `Bool.false).isSome = true := by decide +kernel

end Soulgem.Policy

#print axioms Soulgem.Policy.inPolicy_pinned
#print axioms Soulgem.Policy.inPolicy_of_inPolicyB
#print axioms Soulgem.Policy.keyedNames_pinned
#print axioms Soulgem.Policy.pinExcl
#print axioms Soulgem.Policy.PinExcl.nonvacuous
