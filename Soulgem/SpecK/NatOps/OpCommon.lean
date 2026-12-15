import Soulgem.SpecK.NatOps.CertifySound
/-!
# Per-operation pins and links, the part every operation shares (kname r6, structural tier)

`OpBeq.lean` is the template: the native step of one `Nat` operation, from the pins of that operation's own
closure only. This file holds what that template repeats for each operation, with the
pins as parameters: the environment `pinEnv C D` of a generated pin list, `PinCore C D env` ("`env` holds those
pins"), the recorded certificate table cut to the pins' own rules (`opConv D`), and the per-link statements. It
imports `Certify` (through `CertifySound`, which holds `natCoreClosedB_true` since trunk's warm split a19a400) and
nothing that holds the full-environment links (`CertifyRun`, `Templ`), so a link here is checked at the operation's
own environment, never at `natCoreEnv`.
-/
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

/-- Every constant of `C` and every equation of `D`, and nothing else. -/
def pinEnv (C : Consts) (D : Defs) : VEnv where
  constants n := C.lookup n
  defeqs d := ∃ p ∈ D, p.2 = d

/-- `env` holds the pins `C` and `D`. -/
def PinCore (C : Consts) (D : Defs) (env : VEnv) : Prop :=
  (∀ p ∈ C, env.constants p.1 = some p.2) ∧ ∀ p ∈ D, env.defeqs p.2

theorem pinEnv_le {C D env} (h : PinCore C D env) : pinEnv C D ≤ env :=
  ⟨fun hn => h.1 _ (lookup_mem hn), fun {_} ⟨p, hp, e⟩ => e ▸ h.2 p hp⟩

/-- Control: the pins are satisfiable (no pin shadows another); `h` is a decided check. -/
theorem pinCore_pinEnv {C D} (h : C.all (fun p => (C.lookup p.1).any (constEqB p.2)) = true) :
    PinCore C D (pinEnv C D) := by
  refine ⟨fun p hp => ?_, fun p hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨c, hc, e⟩ := any_some (List.all_eq_true.mp h p hp)
  show C.lookup p.1 = some p.2
  rw [hc, constEqB_sound e]

/-- Pins `C D` are among pins `C' D'` (a decided check), so holding the larger holds the smaller. -/
theorem PinCore.mono {C D C' D' env} (hc : C.all (fun p => (C'.lookup p.1).any (constEqB p.2)) = true)
    (hd : D.all (fun p => D'.any (fun q => defEqB q.2 p.2)) = true) (h : PinCore C' D' env) : PinCore C D env := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨c, hc, e⟩ := any_some (List.all_eq_true.mp hc p hp)
    rw [constEqB_sound e]
    exact h.1 _ (lookup_mem hc)
  · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd p hp)
    rw [← defEqB_sound e]
    exact h.2 q hq

/-- The recorded search, citing only `D`'s equations: a certificate citing a rule outside fails its link. -/
def opConv (D : Defs) : Conv := natCertTable.conv (fun n => D.lookup n) 100000

theorem opConv_sound (C : Consts) (D : Defs) : (opConv D).Sound (pinEnv C D) :=
  natCertTable.conv_sound _ fun c df h => ⟨(c, df), lookup_mem h, rfl⟩

/-- The links of equation `i` of `E` under the cut conversion, and the check of link `k` at the pins' own
environment (the statement of a generated per-link theorem). -/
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

/-- The equation `i` of `E`, checked, as a Spec defeq open in `Γ2` at the pins' environment. -/
theorem eqn_isDefEq {C D E i l r T} (hE : E[i]? = some (l, r, T)) (h : eqnOk C D E i = true) :
    (pinEnv C D).IsDefEq 0 Γ2 l r T := by
  simp only [eqnOk, atOk, hE] at h
  have hcv : ({ opConv D with fams := [] } : Conv).Sound (pinEnv C D) :=
    ⟨(opConv_sound C D).1, (fun _ h => nomatch h), (opConv_sound C D).2.2⟩
  exact chainOk_sound hcv h

end
end Soulgem.SpecK.NatOps.Op
