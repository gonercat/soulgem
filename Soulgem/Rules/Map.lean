module

public import Soulgem.Rules.Judge

/-! Substitution in the rules, within a budget and without one. -/

@[expose] public section

set_option autoImplicit false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (HTb DEb Large)

def headName : Term → Option Name
  | .const c _ => some c
  | .app f _ => headName f
  | .lam _ b => headName b
  | .proj _ _ s => headName s
  | _ => none

/-- The constant that has the height of an equation. -/
def eqnName (q : Eqn) : Name := ((headName q.lhs).or (headName q.rhs)).getD .anonymous

/-- The heights `H`, plus two: a type of a type may be two universes above the term. -/
def hts (H : Name → Nat) : Hts := ⟨fun c => H c + 2, fun q k => k = H (eqnName q) + 2, fun p k => k = H (.str p.typeName "rec") + 2⟩

/-- The signature of an environment at the heights `H` and the budget `M`. -/
def sg (H : Name → Nat) (M : Nat) (E : Env) : Sig := ⟨E.consts, E.eqns, E.projections, E.proofProjections, hts H, M⟩

section
variable {H : Name → Nat} {m : Nat} {E : Env} {n : Nat}

section
variable (hE : ClosedEnv (sg H m E)) {P : Ctx → Ctx → (Nat → Term) → Prop}
  (hP : ∀ {Γ Δ σ}, P Γ Δ σ → ∀ i A, Δ[i]? = some A → HTb H m E n Γ (σ i) ((A.shift (i + 1) 0).subst σ)) (hup : ∀ {Γ Δ σ} (A : Term), P Γ Δ σ → P (A.subst σ :: Γ) (A :: Δ) (up σ))
include hE hP hup
mutual
theorem mapT {Δ : Ctx} {e A : Term} : HTb H m E n Δ e A → ∀ {Γ σ}, P Γ Δ σ → HTb H m E n Γ (e.subst σ) (A.subst σ)
  | .var h, _, _, hs => hP hs _ _ h
  | .sort h h1, _, _, _ => .sort h h1
  | .const h h1 h2 h3, _, _, _ => by rw [hE.const _ h]; exact .const h h1 h2 h3
  | .app h h1, _, _, hs => by rw [inst_subst]; exact .app (mapT h hs) (mapT h1 hs)
  | .lam h h1 h2, _, _, hs => .lam (mapT h hs) h1 (mapT h2 (hup _ hs))
  | .pi h h1 h2 h3, _, _, hs => .pi (mapT h hs) h1 (mapT h2 (hup _ hs)) h3
  | .letE h0 h h1, _, _, hs => .letE (mapT h0 hs) (mapT h hs) (by have := mapT h1 hs; rwa [inst_subst] at this)
  | .proj (p := p) (ls := ls) (Ps := Ps) hd h h1 h2, _, _, hs => by
    have h3 := mapT h2 hs
    rw [subst_apps] at h3
    have := HTb.proj hd h h1 h3
    exact (at_subst hE (List.mem_flatMap.2 ⟨_, hd, h⟩) (ls := ls) (Ps := Ps)) ▸ this
  | .proofProj (p := p) (ls := ls) (Ps := Ps) hd h h0 h1 h2 h3, _, _, hs => by
    have h4 := mapT h3 hs
    rw [subst_apps] at h4
    exact (at_substP (hE.prf _ (List.mem_flatMap.2 ⟨_, hd, h⟩)) (ls := ls) (Ps := Ps)) ▸ HTb.proofProj hd h h0 h1 h2 h4
  | .lit h, _, _, hs => .lit (by have := mapT h hs; rwa [expand_subst] at this)
  | .conv h h1, _, _, hs => .conv (mapT h hs) (mapD h1 hs)
theorem mapD {Δ : Ctx} {e e' : Term} : DEb H m E n Δ e e' → ∀ {Γ σ}, P Γ Δ σ → DEb H m E n Γ (e.subst σ) (e'.subst σ)
  | .refl h, _, _, hs => .refl (mapT h hs)
  | .symm h, _, _, hs => .symm (mapD h hs)
  | .trans h h1, _, _, hs => .trans (mapD h hs) (mapD h1 hs)
  | .sort h h1 h2, _, _, _ => .sort h h1 h2
  | .const h h1 h2, _, _, hs => .const (mapT h hs) (mapT h1 hs) h2
  | .app h h1 h2 h3 h4 h5, _, _, hs => .app (mapT h hs) (mapT h1 hs) (mapD h2 hs) (mapT h3 hs) (mapT h4 hs) (mapD h5 hs)
  | .lam h h1 h2 h3, _, _, hs => .lam (mapT h hs) h1 (mapD h2 hs) (mapD h3 (hup _ hs))
  | .pi h h1 h2 h3 h4, _, _, hs => .pi (mapT h hs) h1 (mapD h2 hs) (mapT h3 (hup _ hs)) (mapD h4 (hup _ hs))
  | .proj h h1 h2, _, _, hs => .proj (mapT h hs) (mapT h1 hs) (mapD h2 hs)
  | .beta h h1, _, _, hs => by rw [inst_subst]; exact .beta (mapT h (hup _ hs)) (mapT h1 hs)
  | .eta h, _, _, hs => by simp only [subst, shift_up, up]; exact .eta (mapT h hs)
  | .proofIrrel h h1 h2, _, _, hs => .proofIrrel (mapT h hs) (mapT h1 hs) (mapT h2 hs)
  | .zeta h0 h h1, _, _, hs => by have := mapT h1 hs; rw [inst_subst] at this ⊢; exact .zeta (mapT h0 hs) (mapT h hs) this
  | .lit h, _, _, hs => by have := mapT h hs; rw [expand_subst] at this ⊢; exact .lit this
  | .eqn (q := q) hd h h1 h2 h3, _, _, _ => by
    have hq : q ∈ (sg H m E).eqns := List.mem_flatMap.2 ⟨_, hd, h⟩
    rw [(hE.eqn _ hq _ _).1, (hE.eqn _ hq _ _).2]; exact .eqn hd h h1 h2 h3
end
end

section
variable (hE : ClosedEnv (sg H m E)) {Γ Δ : Ctx} {e e' A B : Term} {σ : Nat → Term}
include hE

theorem weakenT (h : HTb H m E n Γ e A) : HTb H m E n (B :: Γ) (e.shift 1 0) (A.shift 1 0) := by
  rw [shift_eq_subst, shift_eq_subst]
  exact mapT hE (P := Ren) (fun hs i A hA => by obtain ⟨j, A', h1, h2, h3⟩ := hs i A hA; rw [h1, ← h3]; exact .var h2) (fun _ hs => hs.up) h
    fun i C hC => ⟨i + 1, C, rfl, hC, by rw [← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]⟩

/-- `σ` sends the variables of `Δ` to terms of their types over `Γ`. -/
def Fills (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) (Γ Δ : Ctx) (σ : Nat → Term) : Prop := ∀ i A, Δ[i]? = some A → HTb H m E n Γ (σ i) ((A.shift (i + 1) 0).subst σ)

theorem Fills.up (A : Term) (hs : Fills H m E n Γ Δ σ) : Fills H m E n (A.subst σ :: Γ) (A :: Δ) (up σ) := fun i C hC => by
  cases i with
  | zero => cases hC; rw [shift_up]; exact .var (i := 0) (A := A.subst _) rfl
  | succ i => rw [subst_up_shift]; exact weakenT hE (hs i C hC)

theorem subT (h : HTb H m E n Δ e A) (hs : Fills H m E n Γ Δ σ) : HTb H m E n Γ (e.subst σ) (A.subst σ) := mapT hE id (Fills.up hE) h hs

theorem subD (h : DEb H m E n Δ e e') (hs : Fills H m E n Γ Δ σ) : DEb H m E n Γ (e.subst σ) (e'.subst σ) := mapD hE id (Fills.up hE) h hs

omit hE in
theorem fills_wk : Fills H m E n (B :: Γ) Γ fun i => .var (i + 1) := fun i C hC => by
  rw [show (fun i => var (i + 1)) = fun i => if i < 0 then .var i else .var (i + 1) from rfl, ← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]
  exact .var (Γ := B :: Γ) (i := i + 1) hC

theorem weakenD (h : DEb H m E n Γ e e') : DEb H m E n (B :: Γ) (e.shift 1 0) (e'.shift 1 0) := by
  rw [shift_eq_subst, shift_eq_subst]; exact subD hE h fills_wk
end
end
end TE

namespace OwnTheory
open LeanRules LeanRules.Term

section
variable {E : Env} {n : Nat} {Γ Δ : Ctx} {e e' A : Term} {σ : Nat → Term}

/-- `σ` sends the variables of `Γ` to terms of their types over `Δ`. -/
def Maps (E : Env) (n : Nat) (Γ Δ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i A, Γ[i]? = some A → HasType E n Δ (σ i) ((A.shift (i + 1) 0).subst σ)

theorem Maps.large (h : Maps E n Γ Δ σ) : Large fun m => TE.Fills (fun _ => 0) m E n Δ Γ σ := .all_getElem? fun i A hA => HTb.large (h i A hA)

variable (hE : ∀ m, Inj.ClosedEnv (TE.sg (fun _ => 0) m E))
include hE

theorem hasType_subst (hσ : Maps E n Γ Δ σ) (h : HasType E n Γ e A) : HasType E n Δ (e.subst σ) (A.subst σ) :=
  let ⟨m, hm⟩ := (HTb.large h).and hσ.large; (TE.subT (hE m) (hm m (Nat.le_refl _)).1 (hm m (Nat.le_refl _)).2).toHasType

theorem defEq_subst (hσ : Maps E n Γ Δ σ) (h : DefEq E n Γ e e') : DefEq E n Δ (e.subst σ) (e'.subst σ) :=
  let ⟨m, hm⟩ := (DEb.large h).and hσ.large; (TE.subD (hE m) (hm m (Nat.le_refl _)).1 (hm m (Nat.le_refl _)).2).toDefEq
end
end OwnTheory
