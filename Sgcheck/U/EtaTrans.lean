import Sgcheck.U.EtaFty

/-! # Structure η: a chain's field-type tokens at the canonical entries (layer 6, part 11)

`fty_trans`: tokens of the declared field type observed at a chain's own row (`fty_data`) are tokens of the
same type observed at the rule's canonical entries, when the chain's row entries convert to them (`RelE`). -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Spec.SBlock Lean4Lean.VEnv.EtaTyped

theorem isType_forallTel {E : VEnv} {U : Nat} (hE : E.Ordered) : ∀ (tel : List VExpr) {Γ0 : List VExpr} {res : VExpr},
    OnCtx (tel.reverse ++ Γ0) (E.IsType U) → E.IsType U (tel.reverse ++ Γ0) res →
    E.IsType U Γ0 (Soulgem.forallTel tel res)
  | [], _, _, _, h => h
  | A :: tel, Γ0, res, hΓ, h => by
    rw [List.reverse_cons, List.append_assoc] at hΓ h
    have hA : OnCtx (A :: Γ0) (E.IsType U) := onCtx_drop _ _ hΓ
    obtain ⟨v, hB⟩ := isType_forallTel hE tel hΓ h
    obtain ⟨-, u, hu⟩ := hA
    exact ⟨_, .forallE hu hB⟩

theorem entρ_append : ∀ (l1 l2 : List (VExpr × VExpr × List Tok)) (ρ : SEnv),
    entρ ρ (l1 ++ l2) = entρ (entρ ρ l1) l2
  | [], _, _ => rfl
  | e :: l1, l2, ρ => entρ_append l1 l2 _

variable {K : Base} {O : Oracle} {b : SBlock} {c : SCtor} {E : VEnv}

/-- The fit of a canonical field-entry prefix against a plain list of entries (a chain's row and field prefix) over
the declared field context at `ls`. -/
theorem canon_fit (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hE : E.Ordered)
    (hv : Valid K O E) (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {k : Nat} (hk : k < c.fields.length)
    {esP : List (VExpr × VExpr × List Tok)} {σP : Subst} {ρP : SEnv}
    (hTelP : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σP ρP)
    {esC : List (VExpr × VExpr × List Tok)} {σC : Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC)
    {es' fE' : List (VExpr × VExpr × List Tok)}
    (hrelP : List.Forall₂ (RelE K) es' esP) (hrelF : List.Forall₂ (RelE K) fE' esC) :
    Fits K O ((b.fieldCtx c k).map (VExpr.instL ls)) σC (entσ .id (es' ++ fE')) ρC ∧
      ∀ i b, entρ ρnil (es' ++ fE') i b → Down K (ρC i) b := by
  have hΓp : OnCtx (b.params.reverse.map (VExpr.instL ls)) (E.IsType K.U) := by
    have := (fieldCtx_ok H 0 (Nat.zero_le _)).instL hls
    simpa [fieldCtx] using this
  have hFk := (H.hFt k hk).1
  have hFkl : E.IsType K.U ((b.fieldCtx c k).map (VExpr.instL ls)) ((c.fields[k]!).ty.instL ls) :=
    ⟨_, hFk.instL hls⟩
  have hΓk : OnCtx ((b.fieldCtx c k).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok H k (Nat.le_of_lt hk)).instL hls
  have hctxk' : (b.fieldCtx c k).map (VExpr.instL ls) =
      (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)).reverse ++ (b.params.map (VExpr.instL ls)).reverse := by
    simp [fieldCtx, List.map_reverse, List.map_append, List.map_take]
  have hk0 : 0 < c.fields.length := by omega
  have hF0 := (H.hFt 0 hk0).1
  -- the base fit over the parameters
  have hT1 : E.IsType K.U [] (Soulgem.forallTel (b.params.map (VExpr.instL ls)) ((c.fields[0]!).ty.instL ls)) := by
    refine isType_forallTel hE _ (by simpa [List.map_reverse] using hΓp) ?_
    have e0 : (b.fieldCtx c 0).map (VExpr.instL ls) = (b.params.map (VExpr.instL ls)).reverse := by
      simp [fieldCtx, List.map_reverse]
    rw [List.append_nil]
    rw [← e0]
    exact ⟨_, hF0.instL hls⟩
  obtain ⟨hfit1, hρ1⟩ := TelRaw.fits2E (ρb := ρnil) (σb := .id) hKo hΓ₀ hE hv hTelP hrelP (show OnCtx ([] : List VExpr) (E.IsType K.U) from trivial) hT1 (fits_nil .id .id ρnil)
    (fun i b hb => (hb : False).elim)
  have hT2 : E.IsType K.U (b.params.map (VExpr.instL ls)).reverse
      (Soulgem.forallTel (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) ((c.fields[k]!).ty.instL ls)) := by
    refine isType_forallTel hE _ ?_ ?_
    · rw [← hctxk']; exact hΓk
    · rw [← hctxk']; exact hFkl
  obtain ⟨hfit2, hρ2⟩ := TelRaw.fits2E hKo hΓ₀ hE hv hTelC hrelF (by simpa [List.map_reverse] using hΓp) hT2
    (by simpa using hfit1) hρ1
  rw [← entσ_append] at hfit2
  rw [← entρ_append] at hρ2
  refine ⟨?_, hρ2⟩
  rw [hctxk']; simpa [List.map_reverse] using hfit2

theorem fty_trans (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hE : E.Ordered)
    (hv : Valid K O E) (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {k : Nat} (hk : k < c.fields.length)
    {esP : List (VExpr × VExpr × List Tok)} {σP : Subst} {ρP : SEnv}
    (hTelP : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σP ρP)
    {esC : List (VExpr × VExpr × List Tok)} {σC : Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC)
    {es' fE' : List (VExpr × VExpr × List Tok)} {ls0 : List VLevel} (hwf0 : ∀ l ∈ ls0, l.WF K.U)
    (hls0 : List.Forall₂ (· ≈ ·) ls0 ls)
    (hrelP : List.Forall₂ (RelE K) es' esP) (hrelF : List.Forall₂ (RelE K) fE' esC) {u : Tok}
    (hu : Down K (Raw K O (((c.fields[k]!).ty).instL ls0) (entσ .id (es' ++ fE')) (entρ ρnil (es' ++ fE'))) u) :
    Down K (Raw K O (((c.fields[k]!).ty).instL ls) σC ρC) u := by
  obtain ⟨hfit, hρ2⟩ := canon_fit hKo hΓ₀ hE hv H hls hk hTelP hTelC hrelP hrelF
  have hΓk : OnCtx ((b.fieldCtx c k).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok H k (Nat.le_of_lt hk)).instL hls
  have hFk := (H.hFt k hk).1
  have hI := IsDefEq.instL_r hE (fieldCtx_ok H k (Nat.le_of_lt hk)) hls hwf0 (lvs_symm hls0) hFk
  have sA : Sound K O ((b.fieldCtx c k).map (VExpr.instL ls)) ((c.fields[k]!).ty.instL ls)
      ((c.fields[k]!).ty.instL ls0) (.sort _) := sound hKo hΓ₀ hv (IsDefEq.strong hE hΓk hI)
  have h1 : Obs K O (((c.fields[k]!).ty).instL ls0) (entσ .id (es' ++ fE')) ρC u :=
    Obs_mono hKo hΓ₀ hρ2 hu
  exact ((sA σC _ ρC hfit).1 u).2 h1

end Glued
end VEnv
end Lean4Lean
