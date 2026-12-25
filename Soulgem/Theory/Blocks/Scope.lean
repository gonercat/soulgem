module

public import Soulgem.Theory.Blocks.Fill
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Typing.Rules
public import Metalean.Typing.Inductive.Positive.Sound

/-! Worlds over the opened binders of a block: which variables there are, and what a fact about raw terms says there. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m : Nat}

open Classical in
noncomputable def kill (P : Var n → Prop) : Subst ζ ℓ n n := fun i => if P i then .var i else .prop

theorem only_iff {P : Var n → Prop} {e : Expr ζ ℓ n} : e.Only P ↔ e.subst (kill P) = e := by
  classical
  constructor
  · rintro ⟨k, ρ, e₀, rfl, hρ⟩
    rw [Expr.rename_subst, ← Expr.subst_var_eq_rename]
    refine congrArg (fun σ => e₀.subst σ) (funext fun j => ?_)
    exact ite_eq_left (hρ j)
  · intro he
    let S := (List.finRange n).filter fun i => decide (P i)
    have hS {i} (hi : P i) : S.idxOf i < S.length := List.idxOf_lt_length_iff.mpr (by simp [S, hi])
    refine ⟨S.length, fun j => S[j], e.subst fun i => if hi : P i then .var ⟨S.idxOf i, hS hi⟩ else .prop, ?_,
      fun j => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := S) j.isLt)).2⟩
    conv => lhs; rw [← he]
    rw [Expr.subst_rename]
    congr 1
    funext i
    by_cases hi : P i <;> simp [kill, hi, Subst.rename, Expr.rename, Expr.prop]

def Tree.tops : Tree → Set (Nat × Tree)
  | atom k A => {(k, A)}
  | bvar _ | sort _ | const _ _ | lit _ => ∅
  | app f a => f.tops ∪ a.tops
  | lam A b | pi A b => A.tops ∪ b.tops
  | letE A v b => A.tops ∪ v.tops ∪ b.tops
  | proj _ _ e => e.tops

theorem Tree.tops_sub (t : Tree) : t.tops ⊆ t.atoms := by
  induction t with
  | atom => exact Set.subset_union_left
  | bvar | sort | const | lit => exact fun _ h => h
  | app f a hf ha | lam f a hf ha | pi f a hf ha => exact Set.union_subset_union hf ha
  | letE A v b hA hv hb => exact Set.union_subset_union (Set.union_subset_union hA hv) hb
  | proj S i e he => exact he

theorem go_pull (I : Interp ζ ℓ) (t : Tree) {n m : Nat} {v : Val ζ ℓ n} {w : Val ζ ℓ m} {bv : List (Expr ζ ℓ n)}
    {τ : Subst ζ ℓ n m} (h : ∀ x ∈ t.tops, ∀ e, w x = some e → ∃ a, v x = some a ∧ e = a.subst τ) {e}
    (ht : go I w (bv.map (·.subst τ)) t = some e) : ∃ a, go I v bv t = some a ∧ e = a.subst τ := by
  have up {n m : Nat} {v : Val ζ ℓ n} {w : Val ζ ℓ m} {τ : Subst ζ ℓ n m} {T : Set (Nat × Tree)}
      (h : ∀ x ∈ T, ∀ e, w x = some e → ∃ a, v x = some a ∧ e = a.subst τ) :
      ∀ x ∈ T, ∀ e, w.up x = some e → ∃ a, v.up x = some a ∧ e = a.subst τ.lift := by
    intro x hx e he
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨a, ha, rfl⟩ := h x hx b hb
    exact ⟨a.wk, by simp [Val.up, ha], by simp⟩
  induction t generalizing n m with
  | atom k A => exact h _ rfl e ht
  | bvar i =>
    simp only [go, List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨a, h1, rfl⟩ := ht
    exact ⟨a, h1, rfl⟩
  | sort => cases ht; exact ⟨_, rfl, rfl⟩
  | const | lit =>
    simp only [go, Option.map_eq_some_iff] at ht ⊢
    obtain ⟨a, h1, rfl⟩ := ht
    exact ⟨_, ⟨a, h1, rfl⟩, (wkClosed_subst a τ).symm⟩
  | app a b iha ihb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨a', h3, b', h4, rfl⟩ := ht
    obtain ⟨a₁, h5, rfl⟩ := iha (fun x hx => h x (.inl hx)) h3
    obtain ⟨b₁, h6, rfl⟩ := ihb (fun x hx => h x (.inr hx)) h4
    exact ⟨.app a₁ b₁, by simp [go, h5, h6], rfl⟩
  | lam A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, b', h4, rfl⟩ := ht
    rw [upBv_sub] at h4
    obtain ⟨A₁, h5, rfl⟩ := hA (fun x hx => h x (.inl hx)) h3
    obtain ⟨b₁, h6, rfl⟩ := hb (up fun x hx => h x (.inr hx)) h4
    exact ⟨.lam A₁ b₁, by simp [go, h5, h6], rfl⟩
  | pi A b hA hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, b', h4, rfl⟩ := ht
    rw [upBv_sub] at h4
    obtain ⟨A₁, h5, rfl⟩ := hA (fun x hx => h x (.inl hx)) h3
    obtain ⟨b₁, h6, rfl⟩ := hb (up fun x hx => h x (.inr hx)) h4
    exact ⟨.forallE A₁ b₁, by simp [go, h5, h6], rfl⟩
  | letE A a b hA ha hb =>
    simp only [go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨A', h3, a', h4, b', h5, rfl⟩ := ht
    rw [upBv_sub] at h5
    obtain ⟨A₁, h6, rfl⟩ := hA (fun x hx => h x (.inl (.inl hx))) h3
    obtain ⟨a₁, h7, rfl⟩ := ha (fun x hx => h x (.inl (.inr hx))) h4
    obtain ⟨b₁, h8, rfl⟩ := hb (up fun x hx => h x (.inr hx)) h5
    exact ⟨_, by simp only [go, h6, h7, h8, Option.bind_some, Option.map_some]; rfl, rfl⟩
  | proj S i e he =>
    simp only [go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at ht
    obtain ⟨h3, a', h4, rfl⟩ := ht
    obtain ⟨a₁, h5, rfl⟩ := he h h4
    exact ⟨.proj i a₁, by simp [go, h3, h5], rfl⟩

theorem only_of_go {I : Interp ζ ℓ} {v : Val ζ ℓ n} {t : Tree} {e : Expr ζ ℓ n} {P : Fin n → Prop}
    (h : go I v [] t = some e) (ha : ∀ x ∈ t.tops, ∃ i, v x = some (.var i) ∧ P i) : e.Only P := by
  obtain ⟨a, h1, h2⟩ := go_pull I t (v := v) (τ := kill P) (bv := []) (fun x hx e he => by
    obtain ⟨i, h2, h3⟩ := ha x hx
    refine ⟨_, h2, ?_⟩
    rw [h2] at he
    cases he
    simp [Expr.subst, kill, h3]) h
  cases h.symm.trans h1
  exact only_iff.mpr h2.symm

inductive RRole where
  | param
  | type (k : Nat × Nat)
  | plain
  | recursive

def clsNo : ι.Cls → Nat × Nat
  | ⟨none, s⟩ => (0, s.val)
  | ⟨some g, s⟩ => (g.val + 1, s.val)

theorem clsNo_inj {k k' : ι.Cls} (h : clsNo k = clsNo k') : k = k' := by
  obtain ⟨_ | g, s⟩ := k <;> obtain ⟨_ | g', s'⟩ := k' <;> simp only [clsNo, Prod.mk.injEq] at h
  · rw [Fin.ext h.2]
  · omega
  · omega
  · obtain rfl : g = g' := Fin.ext (by omega)
    rw [Fin.ext h.2]

namespace RRole

def Is : RRole → Role ζ ι n → Prop
  | .param, .param _ => True
  | .type k, .type k' => clsNo k' = k
  | .plain, .field .const => True
  | .recursive, .field _ => True
  | _, _ => False

theorem is_subst {r : RRole} {R : Role ζ ι n} (σ : Subst ζ ι.nlevels n m) : r.Is (R.subst σ) ↔ r.Is R := by
  cases R with
  | param | type => cases r <;> exact .rfl
  | field φ => cases φ <;> cases r <;> exact .rfl

def Fixed : RRole → Prop
  | .type _ => False
  | _ => True

def Plain : RRole → Prop
  | .param | .plain => True
  | _ => False

theorem Is.fixed {r : RRole} {R : Role ζ ι n} (h : r.Is R) (hr : r.Fixed) : R.Fixed := by
  cases R <;> cases r <;> first | trivial | exact h | exact hr

theorem Is.isPlain {r : RRole} {R : Role ζ ι n} (h : r.Is R) (hr : r.Plain) : R.Plain := by
  cases R with
  | param | type => cases r <;> first | trivial | exact h | exact hr
  | field φ => cases φ <;> cases r <;> first | trivial | exact h | exact hr

end RRole

abbrev Locals := List ((Nat × Tree) × RRole)

namespace Locals

def Has (L : Locals) (t : Tree) : Prop := ∀ x ∈ t.atoms, ∃ r, (x, r) ∈ L ∧ True

def Over (L : Locals) (P : RRole → Prop) (t : Tree) : Prop := L.Has t ∧ ∀ x ∈ t.tops, ∃ r, (x, r) ∈ L ∧ P r

theorem Over.has {L : Locals} {P : RRole → Prop} {t : Tree} (h : L.Over P t) : L.Has t := h.1

theorem Has.cons {L : Locals} {t : Tree} (h : L.Has t) (y) : Has (y :: L) t :=
  fun x hx => (h x hx).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

def Fresh (L : Locals) (x : Nat × Tree) : Prop := ∀ r, (x, r) ∉ L

end Locals

structure Scope (I : Interp ζ ι.nlevels) (E : Env ζ) (Γ : Ctx ζ ι.nlevels 0 n) (v : Val ζ ι.nlevels n) (L : Locals)
    (R : Roles ζ ι n) : Prop where
  wf : E[Γ] ⊢ ok
  sees : ∀ x r, (x, r) ∈ L → ∃ i, v x = some (.var i) ∧ r.Is (R i) ∧ go I v [] x.2 = some (Γ.get i)
  types : ∀ x r, (x, r) ∈ L → L.Has x.2

namespace Scope

variable {I : Interp ζ ι.nlevels} {Γ : Ctx ζ ι.nlevels 0 n} {v : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n}

theorem only (h : Scope I E Γ v L R) {t : Tree} {e} (ht : go I v [] t = some e) {P : RRole → Prop} (hL : L.Over P t)
    {Q : Role ζ ι n → Prop} (hQ : ∀ {r i}, RRole.Is r (R i) → P r → Q (R i)) : e.Only fun i => Q (R i) :=
  only_of_go ht fun x hx =>
    have ⟨r, h1, h2⟩ := hL.2 x hx
    have ⟨i, h3, h4, _⟩ := h.sees x r h1
    ⟨i, h3, hQ h4 h2⟩

theorem fixed (h : Scope I E Γ v L R) {t : Tree} {e} (ht : go I v [] t = some e) (hL : L.Over RRole.Fixed t) :
    e.Only fun i => (R i).Fixed := h.only ht hL RRole.Is.fixed

theorem plain (h : Scope I E Γ v L R) {t : Tree} {e} (ht : go I v [] t = some e) (hL : L.Over RRole.Plain t) :
    e.Only fun i => (R i).Plain := h.only ht hL RRole.Is.isPlain

theorem fresh_atoms {x : Nat × Tree} (hx : L.Fresh x) {t : Tree} (h : L.Has t) : (x.1, x.2) ∉ t.atoms :=
  fun hm => have ⟨r, h1, _⟩ := h _ hm; hx r h1

theorem push (h : Scope I E Γ v L R) {x : Nat × Tree} {r : RRole} {A : Expr ζ ι.nlevels n} {R' : Roles ζ ι (n + 1)}
    (hx : L.Fresh x) (hL : L.Has x.2) (hA : go I v [] x.2 = some A) (hT : E[Γ] ⊢ A typ)
    (hR : ∀ i r, RRole.Is r (R i) → RRole.Is r (R' i.castSucc)) (hr : r.Is (R' (Fin.last n))) :
    Scope I E (Γ.snoc A) (pushVal x.1 x.2 v) ((x, r) :: L) R' := by
  have old {t : Tree} (ht : L.Has t) {e} (he : go I v [] t = some e) : go I (pushVal x.1 x.2 v) [] t = some e.wk := by
    rw [go_congr I t _ _ [] (pushVal_eq v (fresh_atoms hx ht))]
    have := go_wk I t v []
    rwa [he] at this
  refine ⟨h.wf.snoc hT, fun y s hy => ?_, fun y s hy => ?_⟩
  · rcases List.mem_cons.mp hy with hy | hy
    · cases hy
      refine ⟨Fin.last n, by simp [pushVal], hr, ?_⟩
      rw [Ctx.get_last]
      exact old hL hA
    · obtain ⟨i, h1, h2, h3⟩ := h.sees y s hy
      have hne : y ≠ (x.1, x.2) := by rintro rfl; exact hx s hy
      refine ⟨i.castSucc, ?_, hR i s h2, ?_⟩
      · rw [pushVal, ite_eq_right hne, Val.up, h1, Option.map_some, ← Expr.subst_wk]
        rfl
      · rw [Ctx.get_castSucc]
        exact old (h.types y s hy) h3
  · rcases List.mem_cons.mp hy with hy | hy
    · cases hy; exact hL.cons _
    · exact (h.types y s hy).cons _

variable {lv : Name → Level ι.nlevels}

def world (hE : Builds B E pl) (h : Scope (interp B E pl lv) E Γ v L R) : World B := ⟨E, pl, hE, Γ, h.wf, lv, v⟩

structure Here (Φ : Table) (pl : Place) (L : Locals) (t : Tree) : Prop where
  consts : ∀ c ∈ t.consts Φ, (pl c).isSome
  atoms : L.Has t

variable (hE : Builds B E pl) (h : Scope (interp B E pl lv) E Γ v L R)
include hE h

theorem sat {t : Tree} (ht : Here Φ pl L t) : (h.world hE).Sat t := by
  refine ⟨ht.consts, fun x hx => ?_⟩
  obtain ⟨r, h1, _⟩ := ht.atoms x hx
  obtain ⟨i, h2, _, h3⟩ := h.sees x r h1
  exact ⟨.var i, Γ.get i, h2, h3, h.wf.var i⟩

theorem typed {t A : Tree} (ht : Here Φ pl L t) (hf : Typed B t A) :
    ∃ t' A', go (interp B E pl lv) v [] t = some t' ∧ go (interp B E pl lv) v [] A = some A' ∧ E[Γ] ⊢ t' : A' :=
  hf.2 (h.world hE) (h.sat hE ht)

theorem typed_sort {t : Tree} {l : RawLevel} (ht : Here Φ pl L t) (hf : Typed B t (.sort l)) :
    ∃ t', go (interp B E pl lv) v [] t = some t' ∧ E[Γ] ⊢ t' : .sort (l.eval lv) := by
  obtain ⟨t', A', h1, h2, h3⟩ := h.typed hE ht hf
  cases h2
  exact ⟨t', h1, h3⟩

theorem eqf {a b T : Tree} {a'} (ha : Here Φ pl L a) (hb : Here Φ pl L b) (hf : EqF B a b) (hT : Typed B b T)
    (h1 : go (interp B E pl lv) v [] a = some a') :
    ∃ b', go (interp B E pl lv) v [] b = some b' ∧ Conv E Γ a' b' := by
  obtain ⟨b', T', h2, _, h3⟩ := h.typed hE hb hT
  exact ⟨b', h2, fun A hA => hf (h.world hE) (h.sat hE ha) (h.sat hE hb) a' b' A T' h1 h2 hA h3⟩

end Scope

end Soulgem
