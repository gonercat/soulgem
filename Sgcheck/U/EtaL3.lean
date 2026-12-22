module

public import Sgcheck.U.EtaL2
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Structure η: the canonical field entries -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr
variable {K : Base} {O : Oracle}

theorem TelRaw.snoc {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (h : TelRaw K O tel σ ρ es σ' ρ') {A t : VExpr} {x : List Tok}
    (ht : K.env.HasType K.U K.Γ t (A.subst σ')) (hx : RealAtL K (Down K (Raw K O A σ' ρ')) t (A.subst σ') x) :
    TelRaw K O (tel ++ [A]) σ ρ (es ++ [(A.subst σ', t, x)]) (σ'.cons t) (ρ'.cons (· ∈ x)) := by
  induction h with
  | nil => exact .cons ht hx .nil
  | cons h1 h2 h3 ih => exact .cons h1 h2 (ih ht hx)

/-- The field-`j` tokens of a chain (none past its last field). -/
def fldToks (y : Tok) (j : Nat) : List Tok :=
  match (y.chain.1)[j]? with
  | some e => e.2.2
  | none => []

theorem fldToks_mkChain (I c : Name) (L : List VLevel) (fE : List (VExpr × VExpr × List Tok)) (j : Nat)
    (hj : j < fE.length) : fldToks (mkChain fE (.cnil I c L)) j = (fE[j]).2.2 := by
  unfold fldToks
  rw [chain_mkChain_cnil]
  simp [List.getElem?_eq_getElem hj]

end Glued
end VEnv
end Lean4Lean

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {K : Base} {O : Oracle} {E : VEnv} {b : SBlock} {c : SCtor} {ls : List VLevel}
  {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}

/-- The canonical `j`-th field entry of a major `m` whose chains are `X`. -/
def canonE (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (ls : List VLevel) (σP : VExpr.Subst) (m : VExpr) (X : List Tok) (j : Nat) :
    VExpr × VExpr × List Tok :=
  (((c.fields[j]!).ty.instL ls).subst (tσ σP (b.projms kp c ls (σP.cons m) j)), b.projm kp c ls (σP.cons m) j,
    X.flatMap fun y => fldToks y j)

theorem canon_telraw {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
      (entσ .id esP) (entρ ρnil esP)) τ)
    {m : VExpr} (hm : K.env.HasType K.U K.Γ m (((b.Sd b.nparams).instL ls).subst σP)) {X : List Tok}
    (hX : ∀ y ∈ X, ∃ (fE : List (VExpr × VExpr × List Tok)) (L : List VLevel) (as : List (VExpr × VExpr)),
      y = mkChain fE (.cnil (b.types[0]!).name c.name L) ∧
      RealAt K Pt m (((b.Sd b.nparams).instL ls).subst σP) y ∧ ChainData K E b c ls σP m as fE) :
    ∀ k ≤ c.fields.length, ∃ (σC : VExpr.Subst) (ρC : SEnv),
      TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP
        ((List.range k).map (b.canonE kp c ls σP m X)) σC ρC := by
  intro k
  induction k with
  | zero => intro _; exact ⟨σP, ρP, by simpa using TelRaw.nil⟩
  | succ k ih =>
    intro hk
    obtain ⟨σC, ρC, hT⟩ := ih (by omega)
    have hkf : k < c.fields.length := by omega
    have hC1 : ((List.range k).map (b.canonE kp c ls σP m X)).length = k := by simp
    have hC2 : ∀ j (hj : j < ((List.range k).map (b.canonE kp c ls σP m X)).length),
        (((List.range k).map (b.canonE kp c ls σP m X))[j]).1 = ((c.fields[j]!).ty.instL ls).subst
          (tσ σP (b.projms kp c ls (σP.cons m) j)) ∧
        (((List.range k).map (b.canonE kp c ls σP m X))[j]).2.1 = b.projm kp c ls (σP.cons m) j := by
      intro j hj; simp [canonE]
    have hσC := canon_σ hT hC1 (fun j hj => (hC2 j hj).2)
    have hty := projm_typed R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls R.W0 hm hkf
    have hxk : RealAtL K (Down K (Raw K O ((c.fields[k]!).ty.instL ls) σC ρC)) (b.projm kp c ls (σP.cons m) k)
        (((c.fields[k]!).ty.instL ls).subst σC) (X.flatMap fun y => fldToks y k) := by
      refine (realAtL_iff _).2 fun u hu => ?_
      obtain ⟨y, hy, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨fE, L, as, rfl, hreal, hD⟩ := hX y hy
      have hkf' : k < fE.length := by rw [hD.hT]; exact hkf
      rw [fldToks_mkChain _ _ _ _ _ hkf'] at hu
      exact chain_field_real R hPt hreal hD hkf hT hC1 hC2
        (fun j hj hj' v hv => by
          simp only [List.getElem_map, List.getElem_range, canonE]
          exact List.mem_flatMap.2 ⟨_, hy, by rw [fldToks_mkChain _ _ _ _ _ hj']; exact hv⟩) hu
    have hsn := TelRaw.snoc hT (A := (c.fields[k]!).ty.instL ls) (by rw [hσC]; exact hty) hxk
    refine ⟨σC.cons (b.projm kp c ls (σP.cons m) k), ρC.cons (· ∈ X.flatMap fun y => fldToks y k), ?_⟩
    have e1 : ((c.fields.map (·.ty)).take (k + 1)).map (VExpr.instL ls) =
        ((c.fields.map (·.ty)).take k).map (VExpr.instL ls) ++ [(c.fields[k]!).ty.instL ls] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hkf)]
      simp [getElem!_pos c.fields k hkf]
    have e2 : (List.range (k + 1)).map (b.canonE kp c ls σP m X) = (List.range k).map (b.canonE kp c ls σP m X) ++
        [(((c.fields[k]!).ty.instL ls).subst σC, b.projm kp c ls (σP.cons m) k, X.flatMap fun y => fldToks y k)] := by
      rw [List.range_succ, List.map_append]
      simp [canonE, hσC]
    rw [e1, e2]
    exact hsn

end SBlock
end Soulgem.Spec
