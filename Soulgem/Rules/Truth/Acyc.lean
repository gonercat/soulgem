module

public import Soulgem.Rules.Truth.Lits

/-! The nested families that the fields of a container create form no infinite chain. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}}

/-- An element, or an element of an element, and so on. -/
abbrev Under (a b : M.V) : Prop := Relation.TransGen (fun a b : M.V => a ∈ᵣ b) a b

theorem under_pair {x y : M.V} (hx : Raw.Top x) (hy : Raw.Top y) : Under x (pair x y) ∧ Under y (pair x y) := by
  have h1 := hx.two hx; have h2 := hx.two hy; have h3 := h1.two h2; have h4 := Raw.Top.empty.two h3
  have e1 : Raw.kpair x y ∈ᵣ Raw.two Raw.empty (Raw.kpair x y) := (Raw.mem_two Raw.Top.empty h3).2 (.inr rfl)
  have e2 : Raw.two Raw.empty (Raw.kpair x y) ∈ᵣ (pair x y : M.V) := (Raw.mem_two Raw.Top.empty h4).2 (.inr rfl)
  have up {z w : M.V} (h : z ∈ᵣ w) (h' : w ∈ᵣ Raw.kpair x y) : Under z (pair x y) :=
    have h1 : Under z w := .single h
    have h2 : Under z (Raw.kpair x y) := h1.tail h'
    have h3 : Under z _ := h2.tail e1
    h3.tail e2
  exact ⟨up ((Raw.mem_two hx hx).2 (.inl rfl)) ((Raw.mem_two h1 h2).2 (.inl rfl)),
    up ((Raw.mem_two hx hy).2 (.inr rfl)) ((Raw.mem_two h1 h2).2 (.inr rfl))⟩

theorem ap_ne {f x : M.V} (h : ap f x ≠ empty) : Top f ∧ Under x f ∧ ∀ u, Under u (ap f x) → Under u f := by
  have ht : Raw.Top f ∧ Raw.Top x := Classical.byContradiction fun hn => h (by show Raw.ap _ _ = _; rw [Raw.ap, ite_eq_right hn])
  have hy {y : M.V} (h : y ∈ᵣ ap f x) := (Raw.mem_ap ht.1 ht.2).1 h
  refine ⟨ht.1, ?_, fun u hu => ?_⟩
  · obtain ⟨y, h1⟩ : ∃ y, y ∈ᵣ ap f x := Classical.byContradiction fun hn => h (Raw.eq_empty fun y hy => hn ⟨y, hy⟩)
    exact (under_pair ht.2 (hy h1).1).1.tail (hy h1).2
  · cases hu with
    | single h1 => exact (under_pair ht.2 (hy h1).1).2.tail (hy h1).2
    | tail h0 h1 => exact h0.trans ((under_pair ht.2 (hy h1).1).2.tail (hy h1).2)

theorem aps_ne {f : M.V} {xs : List M.V} (h : aps f xs ≠ empty) (hx : xs ≠ []) : Top f ∧ ∀ x ∈ xs, Under x f := by
  induction xs generalizing f with
  | nil => exact (hx rfl).elim
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := ap_ne (f := f) (x := x) fun e => h (by show aps (ap f x) xs = _; rw [e, aps_empty])
    refine ⟨h1, fun y hy => ?_⟩
    cases hy with
    | head => exact h2
    | tail _ hy => exact h3 _ ((ih h fun e => by rw [e] at hy; cases hy).2 y hy)
end

section
variable {M : Model.{u}} (V : Term → M.V) (At : Nat → Term → Prop) (Live Done : Nat → Prop)

/-- `Under`, for sets that are well founded. -/
def UnderW (a b : M.V) : Prop := Under a b ∧ Acc Under b

theorem underW_wf : WellFounded (UnderW (M := M)) := ⟨fun b => .intro b fun a hab => by
  have h := hab.2.inv hab.1
  clear hab
  induction h with
  | intro a _ ih => exact .intro a fun c hc => ih c hc.1⟩

/-- Applications of a term to terms of the same kind give only atoms in `Done`: by recursion on the value of the term. -/
noncomputable def RedAt : M.V → Term → Prop := underW_wf.fix fun x ih A => ∀ us, us ≠ [] →
  (∀ u ∈ us, ∃ hb : UnderW (V u) x, ih (V u) hb u) → ∀ i, Live i → At i (apps A us) → Done i

def Settled (A : Term) : Prop := RedAt V At Live Done (V A) A

variable {V At Live Done}

theorem red_iff {A : Term} : Settled V At Live Done A ↔ ∀ us, us ≠ [] → (∀ u ∈ us, UnderW (V u) (V A) ∧ Settled V At Live Done u) →
    ∀ i, Live i → At i (apps A us) → Done i := by
  unfold Settled RedAt
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem red_intro {A : Term} (h : ∀ us, us ≠ [] → (∀ u ∈ us, Settled V At Live Done u) → ∀ i, Live i → At i (apps A us) → Done i) :
    Settled V At Live Done A := red_iff.2 fun us h1 h2 => h us h1 fun u hu => (h2 u hu).2

variable (hV : ∀ A us, V (apps A us) = aps (V A) (us.map V)) (hne : ∀ i a, Live i → At i a → V a ≠ empty)
include hV hne

theorem Settled.use {A : Term} (h : Settled V At Live Done A) {us : List Term} (h1 : us ≠ []) (h2 : ∀ u ∈ us, Settled V At Live Done u) {i : Nat}
    (hi : Live i) (ha : At i (apps A us)) : Done i := by
  have h3 := hne i _ hi ha
  rw [hV] at h3
  obtain ⟨h4, h5⟩ := aps_ne h3 (by simpa using h1)
  have h6 : Acc Under (V A) := (M.found h4).transGen
  exact red_iff.1 h us h1 (fun u hu => ⟨⟨h5 _ (List.mem_map_of_mem hu), h6⟩, h2 u hu⟩) i hi ha
end

/-- `P` holds for the constants of a term. -/
abbrev Consts (P : Name → Prop) (t : Term) : Prop := t.All { const := fun c _ => P c }

section
variable {M : Model.{u}} {V : Term → M.V} {At : Nat → Term → Prop} {Live Done : Nat → Prop} (hA : Atoms At)
  (hV : ∀ A us, V (apps A us) = aps (V A) (us.map V)) (hne : ∀ i a, Live i → At i a → V a ≠ empty)

/-- A constant whose applications to terms in `Settled` give only atoms in `Done`. -/
def RedC (V : Term → M.V) (At : Nat → Term → Prop) (Live Done : Nat → Prop) (c : Name) : Prop :=
  ∀ ls us, (∀ u ∈ us, Settled V At Live Done u) → ∀ i, Live i → At i (apps (.const c ls) us) → Done i

include hA in
theorem not_atom {s : Term} {us : List Term} (hs : ∀ c ls, s.spine.1 ≠ .const c ls) {i : Nat} : ¬ At i (apps s us) := fun h => by
  obtain ⟨g, ls, Ds, e⟩ := hA.head h
  have := congrArg spine e
  rw [spine_apps, spine_apps] at this
  exact hs g ls (Prod.mk.inj this).1

include hA hV hne

theorem red_term {t : Term} (hc : Consts (RedC V At Live Done) t) {σ : Nat → Term} (hσ : ∀ i, Settled V At Live Done (σ i)) {us : List Term}
    (hu : ∀ u ∈ us, Settled V At Live Done u) (h : us ≠ [] ∨ ∀ i, t ≠ .var i) {i : Nat} (hi : Live i) (ha : At i (apps (t.subst σ) us)) :
    Done i := by
  induction t generalizing us i with
  | var j => exact (hσ j).use hV hne (h.resolve_right fun h => h j rfl) hu hi ha
  | const c ls => exact hc ls us hu i hi ha
  | app f a ihf iha =>
    refine ihf hc.1 (us := a.subst σ :: us) (fun u h1 => ?_) (.inl (by simp)) hi ha
    cases h1 with
    | head => exact red_intro fun us h2 h3 i hi ha => iha hc.2 h3 (.inl h2) hi ha
    | tail _ h1 => exact hu u h1
  | _ => exact (not_atom hA (fun _ _ h => by cases h) ha).elim

omit hV hne in
theorem red_var {j : Nat} : Settled V At Live Done (.var j) := red_intro fun _ _ _ _ _ ha => (not_atom hA (fun _ _ h => by cases h) ha).elim

/-- Below `k` binders: `τ` replaces the local variables. -/
theorem red_tlits {t : Term} (hc : Consts (RedC V At Live Done) t) {k : Nat} {σ τ : Nat → Term} (hσ : ∀ i, Settled V At Live Done ((σ i).subst τ))
    (hτ : ∀ a : Term, (a.shift k 0).subst τ = a) : TLits At (fun i => Live i → Done i) k σ t := by
  have here {t : Term} (hc : Consts (RedC V At Live Done) t) (h : ∀ i, t ≠ .var i) {k : Nat} {σ τ : Nat → Term}
      (hσ : ∀ i, Settled V At Live Done ((σ i).subst τ)) (hτ : ∀ a : Term, (a.shift k 0).subst τ = a) :
      Here At (fun i => Live i → Done i) k (t.subst σ) := fun i a ha e hi => by
    have := congrArg (·.subst τ) e
    simp only [subst_subst, hτ] at this
    exact red_term hA hV hne hc hσ (us := []) (fun _ h => by cases h) (.inr h) hi (this ▸ ha)
  have hup {k : Nat} {σ τ : Nat → Term} (hσ : ∀ i, Settled V At Live Done ((σ i).subst τ)) (hτ : ∀ a : Term, (a.shift k 0).subst τ = a) :
      ∃ τ', (∀ i, Settled V At Live Done ((up σ i).subst τ')) ∧ ∀ a : Term, (a.shift (k + 1) 0).subst τ' = a := by
    refine ⟨fun i => match i with | 0 => .var 0 | i + 1 => τ i, fun i => ?_, fun a => ?_⟩
    · cases i with
      | zero => exact red_var hA
      | succ i => simp only [up, shift0_subst]; exact hσ i
    · have := hτ a
      rw [shift0_subst] at this ⊢
      exact this
  induction t generalizing k σ τ with
  | var => trivial
  | sort | const | lit => exact here hc (fun _ h => by cases h) hσ hτ
  | app _ _ ih1 ih2 => exact ⟨here hc (fun _ h => by cases h) hσ hτ, ih1 hc.1 hσ hτ, ih2 hc.2 hσ hτ⟩
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    obtain ⟨τ', h1, h2⟩ := hup hσ hτ
    exact ⟨here hc (fun _ h => by cases h) hσ hτ, ih1 hc.1 hσ hτ, ih2 hc.2 h1 h2⟩
  | letE _ _ _ _ ih1 ih2 =>
    obtain ⟨τ', h1, h2⟩ := hup hσ hτ
    exact ⟨here hc (fun _ h => by cases h) hσ hτ, ih1 hc.2.1 hσ hτ, ih2 hc.2.2 h1 h2⟩
  | proj _ _ _ ih => exact ⟨here hc (fun _ h => by cases h) hσ hτ, ih hc.2 hσ hτ⟩
end

/-- `Cr j i`: the atom `i` is an instance, at the arguments of the atom `j`, of a subterm of a term `t`. The atoms whose constants
are in `t` have smaller order. -/
structure Creation (At : Nat → Term → Prop) (Live : Nat → Prop) (ord : Nat → Nat) (Cr : Nat → Nat → Prop) : Prop where
  live : ∀ {j i}, Cr j i → Live i
  source : ∀ {j i g ls Ds}, At j (apps (const g ls) Ds) → Cr j i → ∃ p t As, ¬ TLits At (· ≠ i) p (upn p (argSub As)) t ∧
    (∀ A ∈ As, A ∈ Ds ∨ ∀ i us, At i (apps A us) → us = []) ∧ Consts (fun c => ∀ i ls Ds, At i (apps (const c ls) Ds) → ord i < ord j) t

theorem argσ_mem {As : List Term} {i : Nat} : argSub As i ∈ As ∨ ∃ j, argSub As i = .var j := by
  rw [argSub]
  cases h : As.reverse[i]? with
  | none => exact .inr ⟨_, rfl⟩
  | some a => exact .inl (List.mem_reverse.1 (List.mem_of_getElem? h))

theorem acyclic {M : Model.{u}} {V : Term → M.V} {At : Nat → Term → Prop} {Live : Nat → Prop} (hA : Atoms At)
    (hV : ∀ A us, V (apps A us) = aps (V A) (us.map V)) (hne : ∀ i a, Live i → At i a → V a ≠ empty) {ord : Nat → Nat} {Cr : Nat → Nat → Prop}
    (hC : Creation At Live ord Cr) {j : Nat} {a : Term} (_ : Live j) (ha : At j a) : Acc (fun i j => Cr j i) j := by
  let Done := fun j => Acc (fun i j => Cr j i) j
  have main : ∀ n j g ls Ds, ord j < n → At j (apps (const g ls) Ds) → (∀ D ∈ Ds, Settled V At Live Done D) → Done j := by
    intro n
    induction n with
    | zero => intro j _ _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro j g ls Ds hn ha hD
      refine .intro _ fun i hi => Classical.byContradiction fun hd => ?_
      obtain ⟨p, t, As, h1, h2, h3⟩ := hC.source ha hi
      refine h1 (TLits.mono (P := fun i => Live i → Done i) (fun i' (h : Live i' → Done i') (e : i' = i) => by subst e; exact hd (h (hC.live hi))) ?_)
      refine red_tlits hA hV hne (h3.mono (hc := fun c _ h4 ls us hu i _ ha' => ih i c ls us (Nat.lt_of_lt_of_le (h4 i ls us ha') (Nat.le_of_lt_succ hn)) ha' hu))
        (τ := fun i => .var (i - p)) (fun i => ?_) fun a => ?_
      · rw [upn_eq]
        split
        · exact red_var hA
        · rw [shift0_subst]
          simp only [Nat.add_sub_cancel]
          rw [show (fun i => Term.var i) = Term.var from rfl, subst_var]
          rcases argσ_mem (As := As) (i := i - p) with h | ⟨j, h⟩
          · exact (h2 _ h).elim (hD _) fun h => red_intro fun us hu _ i _ ha => (hu (h i us ha)).elim
          · rw [h]; exact red_var hA
      · rw [shift0_subst]; simp only [Nat.add_sub_cancel]; exact subst_var
  have hK : ∀ c, RedC V At Live Done c := fun c ls us hu i _ ha => main _ i c ls us (Nat.lt_succ_self _) ha hu
  have hR : ∀ t, Settled V At Live Done t := fun t => red_intro fun us h1 h2 i hi ha =>
    red_term hA hV hne ((all_true t).mono (hc := fun c _ _ => hK c)) (σ := .var) (fun _ => red_var hA) h2 (.inl h1) hi (by rwa [subst_var])
  obtain ⟨g, ls, Ds, rfl⟩ := hA.head ha
  exact main _ j g ls Ds (Nat.lt_succ_self _) ha fun D _ => hR D
end OwnTheory
