module

public import Soulgem.SpecK.NatOps.CertifySound
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Per-operation pins and links, the part every operation shares -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

abbrev Consts := List (Name × VConstant)
abbrev Defs := List (Name × VDefEq)
abbrev Eqns := List (VExpr × VExpr × VExpr)

/-- Equal constants, decided (`VConstant` has no `BEq`). -/
def constEqB (a b : VConstant) : Bool := a.uvars == b.uvars && a.type == b.type

theorem constEqB_sound : ∀ {a b : VConstant}, constEqB a b = true → a = b
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    simp only [constEqB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    rfl

/-- Equal equations, decided. -/
def defEqB (a b : VDefEq) : Bool := a.uvars == b.uvars && a.lhs == b.lhs && a.rhs == b.rhs && a.type == b.type

theorem defEqB_sound : ∀ {a b : VDefEq}, defEqB a b = true → a = b
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by
    simp only [defEqB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1 h2 h3 h4
    rfl

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

def pinEnv (C : Consts) (D : Defs) : VEnv where
  constants n := C.lookup n
  defeqs d := ∃ p ∈ D, p.2 = d

def PinCore (C : Consts) (D : Defs) (env : VEnv) : Prop :=
  (∀ p ∈ C, env.constants p.1 = some p.2) ∧ ∀ p ∈ D, env.defeqs p.2

theorem pinEnv_le {C D env} (h : PinCore C D env) : pinEnv C D ≤ env :=
  ⟨fun hn => h.1 _ (lookup_mem hn), fun {_} ⟨p, hp, e⟩ => e ▸ h.2 p hp⟩

theorem pinCore_pinEnv {C D} (h : C.all (fun p => (C.lookup p.1).any (constEqB p.2)) = true) :
    PinCore C D (pinEnv C D) := by
  refine ⟨fun p hp => ?_, fun p hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨c, hc, e⟩ := any_some (List.all_eq_true.mp h p hp)
  show C.lookup p.1 = some p.2
  rw [hc, constEqB_sound e]

theorem PinCore.mono {C D C' D' env} (hc : C.all (fun p => (C'.lookup p.1).any (constEqB p.2)) = true)
    (hd : D.all (fun p => D'.any (fun q => defEqB q.2 p.2)) = true) (h : PinCore C' D' env) : PinCore C D env := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨c, hc, e⟩ := any_some (List.all_eq_true.mp hc p hp)
    rw [constEqB_sound e]
    exact h.1 _ (lookup_mem hc)
  · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd p hp)
    rw [← defEqB_sound e]
    exact h.2 q hq

def opConv (D : Defs) : Conv := natCertTable.conv (fun n => D.lookup n) 100000

theorem opConv_sound (C : Consts) (D : Defs) : (opConv D).Sound (pinEnv C D) :=
  natCertTable.conv_sound _ fun c df h => ⟨(c, df), lookup_mem h, rfl⟩

def linkCount (D : Defs) (E : Eqns) (i : Nat) : Nat :=
  match E[i]? with
  | some (l, r, _) => (chainLeaves (opConv D) Γ2 l r).length
  | none => 0

def linkAt (C : Consts) (D : Defs) (E : Eqns) (i k : Nat) : Bool :=
  match E[i]? with
  | some (l, r, T) => linkOk (pinEnv C D) (opConv D) Γ2 l r T k
  | none => false

def eqnOk (C : Consts) (D : Defs) (E : Eqns) (i : Nat) : Bool :=
  atOk E (fun (l, r, T) => chainOk (pinEnv C D) (opConv D) Γ2 l r T) i

theorem eqnOk_of_links {C D E i N} (hi : i < E.length) (hN : linkCount D E i = N)
    (h : ∀ k, k < N → linkAt C D E i k = true) : eqnOk C D E i = true := by
  have hs : E[i]? = some (E[i]'hi) := List.getElem?_eq_getElem hi
  simp only [eqnOk, atOk, hs]
  simp only [linkCount, hs] at hN
  simp only [linkAt, hs] at h
  exact chainOk_of_links hN h

theorem eqn_isDefEq {C D E i l r T} (hE : E[i]? = some (l, r, T)) (h : eqnOk C D E i = true) :
    (pinEnv C D).IsDefEq 0 Γ2 l r T := by
  simp only [eqnOk, atOk, hE] at h
  have hcv : ({ opConv D with fams := [] } : Conv).Sound (pinEnv C D) :=
    ⟨(opConv_sound C D).1, (fun _ h => nomatch h), (opConv_sound C D).2.2⟩
  exact chainOk_sound hcv h

end
end Soulgem.SpecK.NatOps.Op
