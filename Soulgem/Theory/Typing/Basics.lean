module

public import Soulgem.Theory.Typing.Relations
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Clear

@[expose] public section

universe u v w

def Set (α : Type u) : Type u := α → Prop

namespace Set

variable {α : Type u} {a b : α} {s t r s' t' : Set α} {p : α → Prop}

def ofPred (p : α → Prop) : Set α := p

syntax (name := setOfPred) "{" ident " | " term "}" : term

macro_rules
  | `({$x:ident | $p}) => `(Set.ofPred fun $x => $p)

instance : Membership α (Set α) := ⟨fun s a => s a⟩
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩
instance : Singleton α (Set α) := ⟨fun a b => b = a⟩
instance : Union (Set α) := ⟨fun s t a => a ∈ s ∨ a ∈ t⟩
instance : Insert α (Set α) := ⟨fun a s b => b = a ∨ b ∈ s⟩
instance : HasSubset (Set α) := ⟨fun s t => ∀ ⦃a⦄, a ∈ s → a ∈ t⟩

instance : SDiff (Set α) := ⟨fun s t a => a ∈ s ∧ a ∉ t⟩

/-- Membership, for each way to form a set. -/
@[simp] theorem mem : (∀ {p : α → Prop} {a}, a ∈ ofPred p ↔ p a) ∧ (∀ a : α, a ∈ (∅ : Set α) ↔ False) ∧ (∀ {a b : α}, a ∈ ({b} : Set α) ↔ a = b) ∧
    (∀ (a : α) (s t : Set α), a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t) ∧ (∀ {a b : α} {s : Set α}, a ∈ (insert b s : Set α) ↔ a = b ∨ a ∈ s) ∧
    ∀ (a : α) (s t : Set α), a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
  ⟨.rfl, fun _ => .rfl, .rfl, fun _ _ _ => .rfl, .rfl, fun _ _ _ => .rfl⟩

theorem eq_of_mem (h : a ∈ ({b} : Set α)) : a = b := h

@[ext] theorem ext (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := funext fun a => propext (h a)

/-- Inclusion of a set that is put together. -/
@[simp] theorem below : (∀ {a : α} {t : Set α}, ({a} : Set α) ⊆ t ↔ a ∈ t) ∧ (∀ {a : α} {s t : Set α}, (insert a s : Set α) ⊆ t ↔ a ∈ t ∧ s ⊆ t) ∧
    ∀ {s t r : Set α}, s ∪ t ⊆ r ↔ s ⊆ r ∧ t ⊆ r :=
  ⟨⟨fun h => h rfl, fun h _ e => e ▸ h⟩, ⟨fun h => ⟨h (.inl rfl), fun _ k => h (.inr k)⟩, fun h _ e => e.elim (fun e => e ▸ h.1) (h.2 ·)⟩,
    ⟨fun h => ⟨fun _ k => h (.inl k), fun _ k => h (.inr k)⟩, fun h _ e => e.elim (h.1 ·) (h.2 ·)⟩⟩

@[simp] theorem void : (ofPred fun _ : α => False) = ∅ ∧ ∀ a : α, ({a} : Set α) = ∅ ↔ False :=
  ⟨rfl, fun a => iff_false_intro fun h => (h ▸ rfl : a ∈ (∅ : Set α))⟩

theorem subset_of_eq (h : s = t) : s ⊆ t := fun _ k => h ▸ k

@[simp] theorem empty_subset (s : Set α) : ∅ ⊆ s := fun _ h => h.elim
@[simp] theorem subset_union_left : s ⊆ s ∪ t := fun _ => .inl
@[simp] theorem subset_union_right : t ⊆ s ∪ t := fun _ => .inr
theorem union_subset (h : s ⊆ r) (k : t ⊆ r) : s ∪ t ⊆ r := fun _ e => e.elim (h ·) (k ·)
theorem union_subset_union (h : s ⊆ s') (k : t ⊆ t') : s ∪ t ⊆ s' ∪ t' := fun _ => .imp (h ·) (k ·)

@[simp] theorem union_self (s : Set α) : s ∪ s = s := ext fun _ => or_self_iff

theorem union_subset_union_right (r : Set α) (h : s ⊆ t) : r ∪ s ⊆ r ∪ t := union_subset_union (fun _ e => e) h

protected def Nonempty (s : Set α) : Prop := ∃ a, a ∈ s

theorem Nonempty.ne_empty (h : s.Nonempty) : s ≠ ∅ := fun e => by
  obtain ⟨a, h⟩ := h
  rw [e] at h
  exact h

@[simp] theorem empty_union (s : Set α) : ∅ ∪ s = s := ext fun _ => or_iff_right id
@[simp] theorem union_empty (s : Set α) : s ∪ ∅ = s := ext fun _ => or_iff_left id

@[simp] theorem union_empty_iff : s ∪ t = ∅ ↔ s = ∅ ∧ t = ∅ := by
  have e (r : Set α) : r = ∅ ↔ ∀ a, a ∉ r := ⟨fun h _ k => by rw [h] at k; exact k, fun h => ext fun a => ⟨h a, False.elim⟩⟩
  simp only [e, mem, not_or, forall_and]

theorem eq_empty_of_forall_notMem (h : ∀ a, a ∉ s) : s = ∅ := ext fun a => ⟨h a, False.elim⟩

end Set

namespace List

variable {α : Type u}

@[elab_as_elim]
theorem reverseRecOn {P : List α → Prop} (l : List α) (nil : P [])
    (append_singleton : ∀ l a, P l → P (l ++ [a])) : P l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => exact reverse_cons ▸ append_singleton _ a ih

theorem inj_on_of_nodup_map {β : Type v} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) (e : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem hy
  have := (h.getElem_inj (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
  subst this
  rfl

attribute [refl] prefix_refl

theorem Nodup.exists_perm_append {l k : List α} (h : l.Nodup) (hs : l ⊆ k) : ∃ r, k.Perm (l ++ r) := by
  induction l generalizing k with
  | nil => exact ⟨k, .refl k⟩
  | cons a l ih =>
    obtain ⟨s, t, rfl⟩ := append_of_mem (hs mem_cons_self)
    obtain ⟨n, h⟩ := nodup_cons.mp h
    obtain ⟨r, e⟩ := ih h (k := s ++ t) fun b hb => by
      have := hs (mem_cons_of_mem a hb)
      simp only [mem_append, mem_cons] at this ⊢
      rcases this with m | rfl | m
      · exact .inl m
      · exact (n hb).elim
      · exact .inr m
    exact ⟨r, perm_middle.trans (e.cons a)⟩

theorem Nodup.perm_of_subset {l k : List α} (h : l.Nodup) (hs : l ⊆ k) (hl : k.length ≤ l.length) : l.Perm k := by
  obtain ⟨r, e⟩ := h.exists_perm_append hs
  have := e.length_eq
  rw [length_append] at this
  obtain rfl := length_eq_zero_iff.mp (show r.length = 0 by omega)
  simpa using e.symm

theorem Nodup.perm_iff {l k : List α} (h : l.Nodup) (h' : k.Nodup) : l.Perm k ↔ ∀ a, a ∈ l ↔ a ∈ k := by
  refine ⟨fun e _ => e.mem_iff, fun e => h.perm_of_subset (fun a => (e a).mp) ?_⟩
  obtain ⟨r, p⟩ := h'.exists_perm_append fun a => (e a).mpr
  have := p.length_eq
  rw [length_append] at this
  omega

theorem Nodup.of_map {β : Type v} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  (pairwise_map.mp h).imp fun h e => h (congrArg f e)

theorem nodup_flatMap {β : Type v} {l : List α} {f : α → List β} :
    (l.flatMap f).Nodup ↔ (∀ x ∈ l, (f x).Nodup) ∧ l.Pairwise fun a b => ∀ ⦃x⦄, x ∈ f a → x ∈ f b → False := by
  rw [Nodup, pairwise_flatMap]
  exact and_congr_right fun _ => ⟨fun h => h.imp fun h _ hx hy => h _ hx _ hy rfl,
    fun h => h.imp fun h x hx y hy (e : x = y) => h hx (e ▸ hy)⟩

theorem nodup_reverse {l : List α} : l.reverse.Nodup ↔ l.Nodup :=
  pairwise_reverse.trans ⟨Pairwise.imp Ne.symm, Pairwise.imp Ne.symm⟩

theorem nodup_singleton (a : α) : [a].Nodup := pairwise_singleton _ a

theorem Nodup.map {β : Type v} {f : α → β} {l : List α} (hf : Function.Injective f) (h : l.Nodup) : (l.map f).Nodup :=
  pairwise_map.mpr (h.imp fun h e => h (hf e))

end List

namespace Soulgem.List.Forall₂

variable {α β γ : Type u} {R : α → β → Prop} {as : List α} {bs : List β}

theorem length_eq (h : Forall₂ R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem imp {R' : α → β → Prop} (h : Forall₂ R as bs) (k : ∀ a b, R a b → R' a b) : Forall₂ R' as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (k _ _ h) ih

theorem append {cs : List α} {ds : List β} (h : Forall₂ R as bs) (k : Forall₂ R cs ds) :
    Forall₂ R (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

end Forall₂

variable {α β γ : Type u} {R : α → β → Prop} {as : List α} {bs : List β}

@[simp] theorem forall₂_nil : Forall₂ R [] [] := .nil

@[simp] theorem forall₂_cons {a : α} {b : β} : Forall₂ R (a :: as) (b :: bs) ↔ R a b ∧ Forall₂ R as bs :=
  ⟨fun | .cons h k => ⟨h, k⟩, fun h => .cons h.1 h.2⟩

theorem forall₂_iff_get : Forall₂ R as bs ↔
    as.length = bs.length ∧ ∀ i (h₁ : i < as.length) (h₂ : i < bs.length), R (as.get ⟨i, h₁⟩) (bs.get ⟨i, h₂⟩) := by
  refine ⟨fun h => ⟨h.length_eq, ?_⟩, And.rec fun h k => ?_⟩
  · induction h with
    | nil => exact nofun
    | cons h _ ih => exact fun | 0, _, _ => h | i + 1, h₁, h₂ => ih i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
  · induction as generalizing bs with
    | nil => cases List.eq_nil_of_length_eq_zero h.symm; exact .nil
    | cons a as ih =>
      cases bs with
      | nil => cases h
      | cons b bs => exact .cons (k 0 (Nat.succ_pos _) (Nat.succ_pos _)) (ih (Nat.succ.inj h) fun i h₁ h₂ =>
          k (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

theorem Forall₂.get (h : Forall₂ R as bs) {i : Nat} (h₁ : i < as.length) (h₂ : i < bs.length) :
    R (as.get ⟨i, h₁⟩) (bs.get ⟨i, h₂⟩) := (forall₂_iff_get.mp h).2 i h₁ h₂

theorem forall₂_take (n : Nat) (h : Forall₂ R as bs) : Forall₂ R (as.take n) (bs.take n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons h _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

theorem forall₂_drop (n : Nat) (h : Forall₂ R as bs) : Forall₂ R (as.drop n) (bs.drop n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons h k ih => cases n with
    | zero => exact .cons h k
    | succ n => exact ih n

theorem forall₂_same {R : α → α → Prop} : Forall₂ R as as ↔ ∀ a ∈ as, R a a := by
  refine forall₂_iff_get.trans ⟨fun h a ha => ?_, fun h => ⟨rfl, fun i h₁ _ => h _ (List.getElem_mem h₁)⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact h.2 i hi hi

end Soulgem.List

theorem funext₂ {α : Sort u} {β : Sort v} {γ : Sort w} {f g : α → β → γ} (h : ∀ a b, f a b = g a b) : f = g :=
  funext fun a => funext (h a)

theorem Eq.le {m n : Nat} (h : m = n) : m ≤ n := Nat.le_of_eq h

theorem Eq.ge {m n : Nat} (h : m = n) : n ≤ m := Nat.le_of_eq h.symm

theorem by_contra {p : Prop} (h : ¬ ¬ p) : p := Classical.byContradiction h

syntax (name := byContra) &"by_contra " ident : tactic

macro_rules
  | `(tactic| by_contra $h:ident) =>
    `(tactic| first | (guard_target = ¬ _; intro $h:ident) | refine Classical.byContradiction fun $h => ?_)

macro "exacts " "[" es:term,* "]" : tactic => do
  let ts ← es.getElems.mapM fun e => `(tactic| · exact $e)
  `(tactic| ($[$ts];*))

theorem Classical.exists_fun {α : Sort u} {β : Sort v} [Nonempty β] {p : α → Prop} {Q : α → β → Prop}
    (h : ∀ a, p a → ∃ b, Q a b) : ∃ f : α → β, ∀ a, p a → Q a (f a) :=
  Classical.skolem (p := fun a b => p a → Q a b).mp fun a => (Classical.em (p a)).elim (fun k => (h a k).imp fun _ e _ => e)
    fun k => ⟨Classical.choice ‹_›, fun e => absurd e k⟩

syntax (name := chooseTac) &"choose " (ppSpace colGt ident)+ " using " ident : tactic

macro_rules
  | `(tactic| choose $x:ident using $h:ident) => `(tactic| have $x := $h)
  | `(tactic| choose $x:ident $y:ident $xs:ident* using $h:ident) =>
    `(tactic| (first | refine Exists.elim (Classical.skolem.mp $h) fun $x hx => ?_
                     | refine And.elim (fun $x hx => ?_) (forall_and.mp $h)
                     | refine Exists.elim (Classical.skolem.mp fun a => Classical.skolem.mp ($h a)) fun $x hx => ?_
                     | refine And.elim (fun $x hx => ?_) (And.intro (fun a b => ($h a b).1) fun a b => ($h a b).2)
               choose $y $xs* using hx))

syntax:1 (name := thenEach) tactic:2 " <;> " "[" sepBy1(tacticSeq, "; ") "]" : tactic

syntax (name := onGoal) "on_goal " num " => " tacticSeq : tactic

syntax (name := clearExcept) "clear " "*" " -" (ppSpace colGt ident)+ : tactic

macro "set " x:ident " := " e:term " with " h:ident : tactic =>
  `(tactic| (let $x := $e; try simp only [show $e = $x from rfl] at *
             have $h : $x = $e := rfl))

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| $t:tactic <;> [$ts;*]) => do
    let g :: gs ← getGoals | throwError "no goals"
    setGoals [g]
    evalTactic t
    let hs ← getGoals
    unless hs.length = ts.getElems.size do throwError "{hs.length} goals, {ts.getElems.size} tactics"
    let mut out := []
    for h in hs, t in ts.getElems do
      setGoals [h]
      evalTactic t
      out := out ++ (← getUnsolvedGoals)
    setGoals (out ++ gs)
  | `(tactic| on_goal $n => $t) => do
    let gs ← getGoals
    let some g := gs[n.getNat - 1]? | throwError "no goal {n.getNat}"
    setGoals [g]
    evalTactic t
    setGoals (gs.take (n.getNat - 1) ++ (← getUnsolvedGoals) ++ gs.drop n.getNat)
  | `(tactic| clear * - $hs*) => withMainContext do
    let keep ← hs.mapM fun h => getFVarId h
    let all := (← getLCtx).foldl (init := #[]) fun a d => if keep.contains d.fvarId then a else a.push d.fvarId
    replaceMainGoal [← (← getMainGoal).tryClearMany all]

macro "convert " e:term " using " n:num : tactic => `(tactic| (refine Eq.mpr ?_ $e; congr $n))

attribute [refl] Nat.le_refl

@[refl, simp] theorem subset_rfl {α : Type u} {s : Set α} : s ⊆ s := fun _ h => h

theorem HasSubset.Subset.trans {α : Type u} {s t r : Set α} (h : s ⊆ t) (k : t ⊆ r) : s ⊆ r := fun _ e => k (h e)

theorem List.some_map {α : Type u} {β : Type v} {f : α → β} {q : β → Prop} : ∀ {l : List α}, (∃ b ∈ l.map f, q b) ↔ ∃ a ∈ l, q (f a)
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.mem_cons, exists_eq_or_imp, List.some_map]

@[simp] theorem Nat.two_mul_inj {a b : Nat} : 2 * a = 2 * b ↔ a = b := by omega
