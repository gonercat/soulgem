import Sgcheck.U.EtaJoin

/-! # Structure η: the fit of a plain entry list against a telescope's entries (layer 6, part 9)

`TelRaw.fits2E` is `TelRaw.fits2P` with the second side a plain list of entries (a chain's fields, which are
realizable one by one and not a `TelRaw` of the rule's substitution) and only the `TmEq` branch. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer
section Fit2E
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The second list's entry against the first's: its type and term convert to the first's, its tokens are below. -/
def RelE (K : Base) (e2 e : VExpr × VExpr × List Tok) : Prop :=
  TyEq K K.Γ e2.1 e.1 ∧ TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b

theorem TelRaw.fits2E {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr} {tel : List VExpr} :
    ∀ {Γ0 : List VExpr} {σa σb σ' : Subst} {ρa ρb ρ' : SEnv} {es es2 : List (VExpr × VExpr × List Tok)},
    TelRaw K O tel σa ρa es σ' ρ' → List.Forall₂ (RelE K) es2 es →
    OnCtx Γ0 (E.IsType K.U) → E.IsType K.U Γ0 (forallTel tel res) → Fits K O Γ0 σa σb ρa →
    (∀ i b, ρb i b → Down K (ρa i) b) →
    Fits K O (tel.reverse ++ Γ0) σ' (entσ σb es2) ρ' ∧ ∀ i b, entρ ρb es2 i b → Down K (ρ' i) b := by
  induction tel with
  | nil =>
    intro Γ0 σa σb σ' ρa ρb ρ' es es2 h1 hrel _ _ hf H
    cases h1; cases hrel
    exact ⟨hf, H⟩
  | cons A tel ih =>
    intro Γ0 σa σb σ' ρa ρb ρ' es es2 h1 hrel hΓ hT hf H
    cases h1 with
    | @cons _ _ _ _ _ _ t _ _ ht hx h1 =>
      cases hrel with
      | @cons e2 _ _ _ hr hrel =>
        obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
        have hAK : K.env.HasType K.U Γ0 A (.sort u) := hA.mono hv.le
        have sA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
        have eA := subst_defeq henv hΓ₀ hf hAK
        have h21 : K.env.IsDefEq K.U K.Γ _ t (A.subst σa) := tm_defeq hr.2.1 ht hr.1
        have hΓ' : OnCtx (A :: Γ0) (E.IsType K.U) := ⟨hΓ, u, hA⟩
        rw [List.reverse_cons, List.append_assoc]
        refine ih (σb := σb.cons e2.2.1) (ρb := ρb.cons (· ∈ e2.2.2)) h1 hrel hΓ' ⟨v, hB⟩
          (Fits.cons' henv hΓ₀ hf hAK sA h21.symm ((realAtL_iff _).1 hx)) fun i b hb => ?_
        cases i with
        | zero => exact hr.2.2 b hb
        | succ i => exact H i b hb

end Fit2E
end Glued
end VEnv
end Lean4Lean

/-! # Structure η: the tokens of a chain's field types (layer 6, part 10)

`fty_data`: a token `y'` that is the next-field type's observation of a realizable chain's prefix (a `fty` token
the chain's own realizability requires) lies in the raw observations of the declared field type at a row of the
type former, whose field entries are `FieldEnt`-related to the chain's own. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec
variable {K : Base}

theorem fty_data (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) {O : Oracle}
    {b : SBlock} {c : SCtor} (hct : (b.types[0]!).ctors = [c]) {lsS : List VLevel} {as0 : List VExpr}
    {σ0 : Subst} {ρ0 : SEnv} {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name lsS as0 σ0 ρ0) τ)
    {fE : List (VExpr × VExpr × List Tok)} {L : List VLevel} {k : Nat} (hk : k < fE.length)
    {y' : Tok} (hy' : Pt (.fty (mkChain (fE.take k) (.cnil (b.types[0]!).name c.name L)) (fE[k]).1 y')) :
    ∃ (es' : List (VExpr × VExpr × List Tok)) (ls0 : List VLevel) (σ' : Subst) (ρ' : SEnv)
      (fE' : List (VExpr × VExpr × List Tok)),
      (∀ l ∈ ls0, l.WF K.U) ∧ List.Forall₂ (· ≈ ·) ls0 lsS ∧
      TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es' σ' ρ' ∧
      List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst σ0) ∧ ∀ b ∈ e.2.2, Down K (Raw K O a σ0 ρ0) b) es' as0 ∧
      fE'.length = k ∧ List.Forall₂ (FieldEnt K (fun e a => e = a) (fun a => (· ∈ a.2.2))) fE' (fE.take k) ∧
      k < c.fields.length ∧ Down K (Raw K O (((c.fields[k]!).ty).instL ls0) (entσ .id (es' ++ fE'))
        (entρ ρnil (es' ++ fE'))) y' := by
  obtain ⟨x, hx, e⟩ := hPt _ hy'
  cases e with
  | fty hm e2 _ e3 =>
    rcases hx _ hm with ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨fE', C', y'', ls0, es, σ, ρ, k', c', hwf0, hls0, hTel, hF, hc', hname, hk', hlen', hC, hy'', e⟩
    · cases e
    · cases e
      obtain rfl : c = c' := by rw [hct] at hc'; exact (List.mem_singleton.1 hc').symm
      have key := ent_chain_inv henv hΓ₀ (K := K) (α := VExpr × VExpr × List Tok) (R := fun e a => e = a)
        (S := fun a => (· ∈ a.2.2)) (Z := fun z => z = .cnil _ c.name L)
        (fun e a h b hb => Down.self (h ▸ hb)) (fun z hz D t x r h => by rw [hz] at h; exact nomatch h)
        fE' (fE.take k) [mkChain (fE.take k) (.cnil _ c.name L)]
        (fun b hb => by
          rw [List.mem_singleton.1 hb]
          refine ⟨fE.take k, _, rfl, rfl, ?_⟩
          induction fE.take k with
          | nil => exact .nil
          | cons f l ih => exact .cons rfl ih) e2
      obtain ⟨-, hFE⟩ := key
      have hlk : fE'.length = k := by
        have := forall₂_length hFE
        simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] using this.trans (by simp [Nat.min_eq_left (Nat.le_of_lt hk)])
      have hkk : k' = k := by omega
      subst hkk
      refine ⟨es, ls0, σ, ρ, fE', hwf0, hls0, hTel, hF, hlen', hFE, hk', ?_⟩
      have hd := Down.ent henv hΓ₀ (fun b hb => by rw [List.mem_singleton.1 hb]; exact hy'') e3
      exact hd

end Glued
end VEnv
end Lean4Lean
