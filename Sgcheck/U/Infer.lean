import Lean4Lean.Theory.Typing.Lemmas
import Soulgem.Tel

/-! # Syntactic type inference

`infer` types the fragment that needs no conversion: every application's argument must infer exactly its
function's domain. It reads constants from a lookup `cs` and is sound in every environment that agrees with
`cs` where `cs` is defined. The core environment's declarations and the bodies of its ι equations all infer
exactly, so their typings come from one kernel evaluation each. -/

namespace Lean4Lean
namespace VEnv
namespace Infer
open VExpr Soulgem

deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr

def lvlOK (U : Nat) : VLevel → Bool
  | .zero => true
  | .succ l => lvlOK U l
  | .max a b => lvlOK U a && lvlOK U b
  | .imax a b => lvlOK U a && lvlOK U b
  | .param i => decide (i < U)

theorem lvlOK_wf {U : Nat} : ∀ {l : VLevel}, lvlOK U l = true → l.WF U
  | .zero, _ => trivial
  | .succ l, h => lvlOK_wf (l := l) h
  | .max a b, h => by
    simp only [lvlOK, Bool.and_eq_true] at h; exact ⟨lvlOK_wf h.1, lvlOK_wf h.2⟩
  | .imax a b, h => by
    simp only [lvlOK, Bool.and_eq_true] at h; exact ⟨lvlOK_wf h.1, lvlOK_wf h.2⟩
  | .param i, h => by simp only [lvlOK, decide_eq_true_eq] at h; exact h

def lookupT : List VExpr → Nat → Option VExpr
  | [], _ => none
  | A :: _, 0 => some A.lift
  | _ :: Γ, n + 1 => (lookupT Γ n).map VExpr.lift

theorem lookupT_sound : ∀ {Γ : List VExpr} {i : Nat} {T : VExpr}, lookupT Γ i = some T → Lookup Γ i T
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; exact .zero
  | _ :: Γ, n + 1, T, h => by
    simp only [lookupT, Option.map_eq_some_iff] at h
    obtain ⟨A, h, rfl⟩ := h
    exact .succ (lookupT_sound h)

/-- Syntactic type inference over the constant lookup `cs`. -/
def infer (cs : Name → Option VConstant) (U : Nat) : List VExpr → VExpr → Option VExpr
  | Γ, .bvar i => lookupT Γ i
  | _, .sort l => if lvlOK U l then some (.sort (.succ l)) else none
  | _, .const c ls => match cs c with
    | some ci => if ls.length = ci.uvars ∧ ls.all (lvlOK U) then some (ci.type.instL ls) else none
    | none => none
  | Γ, .app f a => match infer cs U Γ f, infer cs U Γ a with
    | some (.forallE A B), some A' => if A = A' then some (B.inst a) else none
    | _, _ => none
  | Γ, .lam A b => match infer cs U Γ A, infer cs U (A :: Γ) b with
    | some (.sort _), some B => some (.forallE A B)
    | _, _ => none
  | Γ, .forallE A B => match infer cs U Γ A, infer cs U (A :: Γ) B with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none

theorem lv_refl' {l : VLevel} : l ≈ l := VLevel.equiv_def'.2 rfl

theorem lvs_refl' : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons lv_refl' (lvs_refl' ls)

variable {env : VEnv} {cs : Name → Option VConstant} (hcs : ∀ c ci, cs c = some ci → env.constants c = some ci)
include hcs

theorem infer_sound {U : Nat} :
    ∀ {Γ : List VExpr} {e T : VExpr}, infer cs U Γ e = some T → env.HasType U Γ e T
  | _, .bvar _, _, h => .bvar (lookupT_sound h)
  | _, .sort l, _, h => by
    simp only [infer] at h
    split at h
    · cases h; rename_i hl; exact .sortDF (lvlOK_wf hl) (lvlOK_wf hl) lv_refl'
    · cases h
  | _, .const c ls, _, h => by
    simp only [infer] at h
    split at h
    · rename_i ci hc
      split at h
      · cases h; rename_i hh
        have hw : ∀ l ∈ ls, l.WF U := fun l hl => lvlOK_wf (List.all_eq_true.1 hh.2 l hl)
        exact .constDF (hcs _ _ hc) hw hw hh.1 (lvs_refl' ls)
      · cases h
    · cases h
  | Γ, .app f a, _, h => by
    simp only [infer] at h
    split at h
    · rename_i A B A' hf ha
      split at h
      · cases h; rename_i hA; subst hA
        exact .appDF (infer_sound hf) (infer_sound ha)
      · cases h
    · cases h
  | Γ, .lam A b, _, h => by
    simp only [infer] at h
    split at h
    · rename_i u B hA hb; cases h
      exact .lamDF (infer_sound hA) (infer_sound hb)
    · cases h
  | Γ, .forallE A B, _, h => by
    simp only [infer] at h
    split at h
    · rename_i u v hA hB; cases h
      exact .forallEDF (infer_sound hA) (infer_sound hB)
    · cases h

omit hcs in
/-- A λ-telescope's body is typed at the telescope's result, each domain at a universe. -/
def TelTyped (env : VEnv) (U : Nat) : List VExpr → List VExpr → VExpr → VExpr → Prop
  | Γ, [], b, res => env.HasType U Γ b res
  | Γ, A :: tel, b, res => (∃ u, env.HasType U Γ A (.sort u)) ∧ TelTyped env U (A :: Γ) tel b res

theorem telTyped_of_infer {U : Nat} : ∀ {Γ tel : List VExpr} {b res : VExpr},
    infer cs U Γ (lamTelE tel b) = some (forallTel tel res) → TelTyped env U Γ tel b res
  | _, [], _, _, h => infer_sound hcs h
  | Γ, A :: tel, b, res, h => by
    simp only [lamTelE, forallTel, infer] at h
    split at h
    · rename_i u B hA hb
      cases h
      exact ⟨⟨u, infer_sound hcs hA⟩, telTyped_of_infer hb⟩
    · cases h

omit hcs in
theorem TelTyped.hasType {U : Nat} : ∀ {Γ tel : List VExpr} {b res : VExpr}, TelTyped env U Γ tel b res →
    env.HasType U Γ (lamTelE tel b) (forallTel tel res)
  | _, [], _, _, h => h
  | _, _ :: _, _, _, ⟨⟨_, hA⟩, h⟩ => .lamDF hA (TelTyped.hasType h)

omit hcs in
theorem TelTyped.instL {U U' : Nat} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U') :
    ∀ {Γ tel : List VExpr} {b res : VExpr}, TelTyped env U Γ tel b res →
      TelTyped env U' (Γ.map (VExpr.instL ls)) (tel.map (VExpr.instL ls)) (b.instL ls) (res.instL ls)
  | _, [], _, _, h => HasType.instL hls h
  | _, _ :: _, _, _, ⟨⟨_, hA⟩, h⟩ => ⟨⟨_, HasType.instL hls hA⟩, TelTyped.instL hls h⟩

end Infer
end VEnv
end Lean4Lean
