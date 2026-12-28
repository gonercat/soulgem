module

public import Soulgem.Rules.Leaves

/-! Free variables, and one induction over the rules for what the parts of a typed term satisfy. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

/-- The free variables of a term are below `k`. -/
def Below (k : Nat) : Term → Prop
  | .var i => i < k
  | .sort _ | .const .. | .lit _ => True
  | .app a b => Below k a ∧ Below k b
  | .lam a b | .pi a b => Below k a ∧ Below (k + 1) b
  | .letE A e b => Below k A ∧ Below k e ∧ Below (k + 1) b
  | .proj _ _ s => Below k s

/-- A term is the same after two substitutions that agree on its variables. -/
theorem Below.congr {t : Term} : ∀ {k : Nat} {σ τ : Nat → Term}, Below k t → (∀ i, i < k → σ i = τ i) → t.subst σ = t.subst τ := by
  have up {k : Nat} {σ τ : Nat → Term} (h : ∀ i, i < k → σ i = τ i) : ∀ i, i < k + 1 → up σ i = up τ i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => simp only [Term.up, h i (Nat.lt_of_succ_lt_succ hi)]
  induction t with
  | var i => exact fun h h' => h' i h
  | sort | const | lit => exact fun _ _ => rfl
  | app _ _ i1 i2 => exact fun h h' => by simp only [Term.subst, i1 h.1 h', i2 h.2 h']
  | lam _ _ i1 i2 | pi _ _ i1 i2 => exact fun h h' => by simp only [Term.subst, i1 h.1 h', i2 h.2 (up h')]
  | letE _ _ _ i1 i2 i3 => exact fun h h' => by simp only [Term.subst, i1 h.1 h', i2 h.2.1 h', i3 h.2.2 (up h')]
  | proj _ _ _ i1 => exact fun h h' => by simp only [Term.subst, i1 (show Below _ _ from h) h']

theorem Below.id {t : Term} {k : Nat} {σ : Nat → Term} (h : Below k t) (h' : ∀ i, i < k → σ i = .var i) : t.subst σ = t := (h.congr h').trans subst_var

theorem Below.closed {t : Term} (h : Below 0 t) (σ : Nat → Term) : t.subst σ = t := h.id nofun

theorem below_shift {t : Term} {m : Nat} : ∀ {k j : Nat}, j ≤ k → (Below (k + m) (t.shift m j) ↔ Below k t) := by
  induction t with
  | var i => intro k j hj; simp only [shift]; split <;> simp only [Below] <;> omega
  | sort | const | lit => exact fun _ => .rfl
  | app _ _ i1 i2 => exact fun h => and_congr (i1 h) (i2 h)
  | lam _ _ i1 i2 | pi _ _ i1 i2 => exact fun {k _} h => and_congr (i1 h) (Nat.add_right_comm k m 1 ▸ i2 (Nat.succ_le_succ h))
  | letE _ _ _ i1 i2 i3 => exact fun {k _} h => and_congr (i1 h) (and_congr (i2 h) (Nat.add_right_comm k m 1 ▸ i3 (Nat.succ_le_succ h)))
  | proj _ _ _ i1 => exact fun h => i1 h

theorem below_subst {t : Term} : ∀ {k m : Nat} {σ : Nat → Term}, Below k t → (∀ i, i < k → Below m (σ i)) → Below m (t.subst σ) := by
  have up {k m : Nat} {σ : Nat → Term} (h : ∀ i, i < k → Below m (σ i)) : ∀ i, i < k + 1 → Below (m + 1) (up σ i) := fun i hi => by
    cases i with
    | zero => exact Nat.succ_pos _
    | succ i => exact (below_shift (Nat.zero_le _)).2 (h i (Nat.lt_of_succ_lt_succ hi))
  induction t with
  | var i => exact fun h h' => h' i h
  | sort | const | lit => exact fun _ _ => trivial
  | app _ _ i1 i2 => exact fun h h' => ⟨i1 h.1 h', i2 h.2 h'⟩
  | lam _ _ i1 i2 | pi _ _ i1 i2 => exact fun h h' => ⟨i1 h.1 h', i2 h.2 (up h')⟩
  | letE _ _ _ i1 i2 i3 => exact fun h h' => ⟨i1 h.1 h', i2 h.2.1 h', i3 h.2.2 (up h')⟩
  | proj _ _ _ i1 => exact fun h h' => i1 (show Below _ _ from h) h'

theorem below_of_subst {t : Term} : ∀ {k m : Nat} {σ : Nat → Term}, Below m (t.subst σ) → (∀ i, k ≤ i → ¬ Below m (σ i)) → Below k t := by
  have up {k m : Nat} {σ : Nat → Term} (h : ∀ i, k ≤ i → ¬ Below m (σ i)) : ∀ i, k + 1 ≤ i → ¬ Below (m + 1) (up σ i) := fun i hi => by
    cases i with
    | zero => exact absurd hi (Nat.not_succ_le_zero _)
    | succ i => exact fun h' => h i (Nat.le_of_succ_le_succ hi) ((below_shift (Nat.zero_le _)).1 h')
  induction t with
  | var i => exact fun h h' => Nat.lt_of_not_le fun hi => h' i hi h
  | sort | const | lit => exact fun _ _ => trivial
  | app _ _ i1 i2 => exact fun h h' => ⟨i1 h.1 h', i2 h.2 h'⟩
  | lam _ _ i1 i2 | pi _ _ i1 i2 => exact fun h h' => ⟨i1 h.1 h', i2 h.2 (up h')⟩
  | letE _ _ _ i1 i2 i3 => exact fun h h' => ⟨i1 h.1 h', i2 h.2.1 h', i3 h.2.2 (up h')⟩
  | proj _ _ _ i1 => exact fun h h' => i1 (show Below _ (Term.subst _ _) from h) h'

theorem below_inst {b a : Term} {k : Nat} (h : Below (k + 1) b) (ha : Below k a) : Below k (b.inst a) := by
  rw [Inj.inst_eq]; refine below_subst h fun i hi => ?_
  cases i with
  | zero => exact ha
  | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem below_of_inst {b a : Term} {k : Nat} (h : Below k (b.inst a)) : Below (k + 1) b := by
  rw [Inj.inst_eq] at h; refine below_of_subst h fun i hi => ?_
  cases i with
  | zero => exact absurd hi (Nat.not_succ_le_zero _)
  | succ i => exact Nat.not_lt.2 (Nat.le_of_succ_le_succ hi)

theorem below_instL {t : Term} {ls : List Level} : ∀ {k : Nat}, Below k (t.instL ls) ↔ Below k t := by
  induction t with
  | var | sort | const | lit => exact .rfl
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact and_congr i1 i2
  | letE _ _ _ i1 i2 i3 => exact and_congr i1 (and_congr i2 i3)
  | proj _ _ _ i1 => exact i1

theorem Below.mono {t : Term} {k m : Nat} (h : Below k t) (hk : k ≤ m) : Below m t := by
  have := below_subst (σ := .var) h fun i hi => (Nat.lt_of_lt_of_le hi hk : i < m)
  rwa [subst_var] at this

theorem below_apps {k : Nat} {as : List Term} : ∀ {f : Term}, Below k (f.apps as) ↔ Below k f ∧ ∀ a ∈ as, Below k a := by
  induction as with
  | nil => simp [apps]
  | cons a as ih => exact ih.trans (by simp [Below, and_assoc])

theorem below_pis {Δ : Tele} {A : Term} : ∀ {k : Nat}, Below k (pis Δ A) ↔ (∀ (i : Nat) (C : Term), Δ[i]? = some C → Below (k + i) C) ∧ Below (k + Δ.length) A := by
  induction Δ with
  | nil => simp [pis]
  | cons B Δ ih =>
    refine fun {k} => (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, List.length_cons, Nat.add_right_comm k 1, Nat.add_assoc]
    refine and_congr_left fun _ => ⟨fun h i C hC => ?_, fun h => ⟨h 0 B rfl, fun i C hC => Nat.add_right_comm k 1 i ▸ h (i + 1) C hC⟩⟩
    cases i with
    | zero => cases hC; exact h.1
    | succ i => exact Nat.add_right_comm k 1 i ▸ h.2 i C hC

/-- The parts of `t` satisfy `Q` and, given `b`, its variables are below `k`. -/
abbrev In (Q : Leaf) (b : Prop) (k : Nat) (t : Term) : Prop := t.All Q ∧ (b → Below k t)

theorem and_pair {b p q r s : Prop} : (p ∧ q) ∧ (b → r ∧ s) ↔ (p ∧ (b → r)) ∧ q ∧ (b → s) :=
  ⟨fun h => ⟨⟨h.1.1, fun x => (h.2 x).1⟩, h.1.2, fun x => (h.2 x).2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun x => ⟨h.1.2 x, h.2.2 x⟩⟩⟩

section
variable {Q : Leaf} {b : Prop} {k : Nat} {t a : Term}

theorem In.inst (h : In Q b (k + 1) t) (ha : In Q b k a) : In Q b k (t.inst a) := ⟨h.1.inst ha.1, fun x => below_inst (h.2 x) (ha.2 x)⟩

theorem In.of_inst (h : In Q b k (t.inst a)) : In Q b (k + 1) t := ⟨h.1.of_inst, fun x => below_of_inst (h.2 x)⟩

theorem In.up (h : In Q b 0 t) : In Q b k t := ⟨h.1, fun x => (h.2 x).mono (Nat.zero_le _)⟩

theorem in_apps {as : List Term} : In Q b k (t.apps as) ↔ In Q b k t ∧ ∀ a ∈ as, In Q b k a :=
  (and_congr all_apps (forall_congr' fun _ => below_apps)).trans (and_pair.trans (and_congr_right fun _ =>
    ⟨fun h a ha => ⟨h.1 a ha, fun x => h.2 x a ha⟩, fun h => ⟨fun a ha => (h a ha).1, fun x a ha => (h a ha).2 x⟩⟩))
end

end LeanRules.Term

namespace Inj
export LeanRules.Term (Below Below.congr Below.id Below.closed below_shift below_subst below_of_subst below_inst below_of_inst below_instL)
end Inj

namespace OwnTheory
open LeanRules LeanRules.Term

/-- Entry `i` of the context uses the entries after it. -/
def CtxBelow : Ctx → Prop
  | [] => True
  | A :: Γ => Below Γ.length A ∧ CtxBelow Γ

theorem CtxBelow.get : ∀ {Γ : Ctx} {i : Nat} {A : Term}, CtxBelow Γ → Γ[i]? = some A → Below Γ.length (A.shift (i + 1) 0)
  | _ :: _, 0, _, h, e => by cases e; exact (below_shift (Nat.zero_le _)).2 h.1
  | _ :: Γ, i + 1, A, h, e => by
    have := (below_shift (m := 1) (Nat.zero_le _)).2 (h.2.get (i := i) e)
    rwa [Inj.shift_shift (Nat.le_refl _) (Nat.zero_le _)] at this

/-- The entries of the context satisfy `Q` and, given `b`, use the entries after them. -/
abbrev InCtx (Q : Leaf) (b : Prop) (Γ : Ctx) : Prop := (∀ A ∈ Γ, A.All Q) ∧ (b → CtxBelow Γ)

theorem InCtx.cons {Q : Leaf} {b : Prop} {Γ : Ctx} {A : Term} (h : InCtx Q b Γ) (hA : In Q b Γ.length A) : InCtx Q b (A :: Γ) :=
  ⟨List.forall_mem_cons.2 ⟨hA.1, h.1⟩, fun x => ⟨hA.2 x, h.2 x⟩⟩

/-- What the rules bring into a term from the environment satisfies `Q`. -/
structure LeafEnv (E : Env) (n : Nat) (Q : Leaf) (b : Prop) : Prop where
  sort : ∀ {l}, l.Scoped n → Q.sort l
  imax : ∀ {l l'}, Q.sort l → Q.sort l' → Q.sort (.imax l l')
  const : ∀ {c}, c ∈ E.consts → ∀ {ls : List Level}, ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → Q.const c.name ls ∧ In Q b 0 (c.type.instL ls)
  eqn : ∀ {q}, q ∈ E.eqns → ∀ {ls : List Level}, ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → In Q b 0 (q.lhs.instL ls) ∧ In Q b 0 (q.rhs.instL ls)
  proj : ∀ {p}, p ∈ E.projections → ∀ {ls}, Q.const p.typeName ls → Q.proj p.typeName p.index ∧ In Q b 0 (p.type.instL ls)
  prf : ∀ {p}, p ∈ E.proofProjections → ∀ {ls}, Q.const p.typeName ls → Q.proj p.typeName p.index ∧ In Q b 0 (p.type.instL ls)
  lit : ∀ {k l}, In Q b k l.expand → Q.lit l

variable {E : Env} {n : Nat} {Q : Leaf} {b : Prop}

mutual

theorem hasType_in (K : LeafEnv E n Q b) {Γ : Ctx} {e A : Term} (hΓ : InCtx Q b Γ) : HasType E n Γ e A → In Q b Γ.length e ∧ In Q b Γ.length A
  | .var h => ⟨⟨trivial, fun _ => (List.getElem?_eq_some_iff.1 h).1⟩, (hΓ.1 _ (List.mem_of_getElem? h)).shift, fun x => (hΓ.2 x).get h⟩
  | .sort h => ⟨⟨K.sort h, fun _ => trivial⟩, K.sort h, fun _ => trivial⟩
  | .const h h1 h2 => have h := K.const h h1 h2; ⟨⟨h.1, fun _ => trivial⟩, h.2.up⟩
  | .app hf ha =>
    have h1 := hasType_in K hΓ hf
    have h2 := hasType_in K hΓ ha
    ⟨and_pair.2 ⟨h1.1, h2.1⟩, In.inst (and_pair.1 h1.2).2 h2.1⟩
  | .lam hA hb =>
    have h1 := hasType_in K hΓ hA
    have h2 := hasType_in K (hΓ.cons h1.1) hb
    ⟨and_pair.2 ⟨h1.1, h2.1⟩, and_pair.2 ⟨h1.1, h2.2⟩⟩
  | .pi hA hB =>
    have h1 := hasType_in K hΓ hA
    have h2 := hasType_in K (hΓ.cons h1.1) hB
    ⟨and_pair.2 ⟨h1.1, h2.1⟩, ⟨K.imax h1.2.1 h2.2.1, fun _ => trivial⟩⟩
  | .letE _ he hb =>
    have h1 := hasType_in K hΓ he
    have h2 := hasType_in K hΓ hb
    ⟨and_pair.2 ⟨h1.2, and_pair.2 ⟨h1.1, h2.1.of_inst⟩⟩, h2.2⟩
  | .proj hp h =>
    have h1 := hasType_in K hΓ h
    have h2 := in_apps.1 h1.2
    have h3 := K.proj hp h2.1.1
    ⟨⟨⟨h3.1, h1.1.1⟩, h1.1.2⟩, in_apps.2 ⟨h3.2.up, fun a ha => (List.mem_append.1 ha).elim (h2.2 a) fun ha => List.mem_singleton.1 ha ▸ h1.1⟩⟩
  | .proofProj hp _ _ h =>
    have h1 := hasType_in K hΓ h
    have h2 := in_apps.1 h1.2
    have h3 := K.prf hp h2.1.1
    ⟨⟨⟨h3.1, h1.1.1⟩, h1.1.2⟩, in_apps.2 ⟨h3.2.up, fun a ha => (List.mem_append.1 ha).elim (h2.2 a) fun ha => List.mem_singleton.1 ha ▸ h1.1⟩⟩
  | .lit h => have h := hasType_in K hΓ h; ⟨⟨K.lit h.1, fun _ => trivial⟩, h.2⟩
  | .conv h h' => ⟨(hasType_in K hΓ h).1, (defEq_in K hΓ h').2⟩

theorem defEq_in (K : LeafEnv E n Q b) {Γ : Ctx} {e e' : Term} (hΓ : InCtx Q b Γ) : DefEq E n Γ e e' → In Q b Γ.length e ∧ In Q b Γ.length e'
  | .refl h => ⟨(hasType_in K hΓ h).1, (hasType_in K hΓ h).1⟩
  | .symm h => (defEq_in K hΓ h).symm
  | .trans h h' => ⟨(defEq_in K hΓ h).1, (defEq_in K hΓ h').2⟩
  | .sort h h' _ => ⟨⟨K.sort h, fun _ => trivial⟩, K.sort h', fun _ => trivial⟩
  | .const h h' _ | .proj h h' _ | .proofIrrel _ h h' => ⟨(hasType_in K hΓ h).1, (hasType_in K hΓ h').1⟩
  | .app hf hf' _ ha ha' _ => ⟨and_pair.2 ⟨(hasType_in K hΓ hf).1, (hasType_in K hΓ ha).1⟩, and_pair.2 ⟨(hasType_in K hΓ hf').1, (hasType_in K hΓ ha').1⟩⟩
  | .lam _ h h' | .pi _ h _ h' =>
    have h1 := defEq_in K hΓ h
    have h2 := defEq_in K (hΓ.cons h1.1) h'
    ⟨and_pair.2 ⟨h1.1, h2.1⟩, and_pair.2 ⟨h1.2, h2.2⟩⟩
  | .beta hb ha =>
    have h2 := hasType_in K hΓ ha
    have h1 := hasType_in K (hΓ.cons h2.2) hb
    ⟨and_pair.2 ⟨and_pair.2 ⟨h2.2, h1.1⟩, h2.1⟩, h1.1.inst h2.1⟩
  | .eta h =>
    have h1 := hasType_in K hΓ h
    ⟨and_pair.2 ⟨(and_pair.1 h1.2).1, and_pair.2 ⟨⟨h1.1.1.shift, fun x => (below_shift (Nat.zero_le _)).2 (h1.1.2 x)⟩, trivial, fun _ => Nat.succ_pos _⟩⟩, h1.1⟩
  | .zeta _ he hb =>
    have h1 := hasType_in K hΓ he
    have h2 := hasType_in K hΓ hb
    ⟨and_pair.2 ⟨h1.2, and_pair.2 ⟨h1.1, h2.1.of_inst⟩⟩, h2.1⟩
  | .lit h => have h := hasType_in K hΓ h; ⟨⟨K.lit h.1, fun _ => trivial⟩, h.1⟩
  | .eqn hq h1 h2 => have h := K.eqn hq h1 h2; ⟨h.1.up, h.2.up⟩

end
end OwnTheory

namespace Needs

open LeanRules

/-- Every type in the context is typed. -/
inductive CtxOK (E : Env) (n : Nat) : Ctx → Prop
  | nil : CtxOK E n []
  | cons {Γ A} : CtxOK E n Γ → IsType E n Γ A → CtxOK E n (A :: Γ)

end Needs
