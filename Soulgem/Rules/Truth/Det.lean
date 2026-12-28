module

public import Soulgem.Rules.Truth.BlockAt
public import Soulgem.Rules.THost

/-! When the elements of a family determine their constructor and fields. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

theorem mentions_subst {Ts : List Name} {t : Term} {σ : Nat → Term} {i : Nat} (h : t.hasVar i = true)
    (hi : (σ i).Mentions Ts) : (t.subst σ).Mentions Ts := by
  induction t generalizing σ i with
  | var j => rw [Term.hasVar, beq_iff_eq] at h; exact h ▸ hi
  | sort | const | lit => cases h
  | app a b iha ihb =>
    rw [Term.hasVar, Bool.or_eq_true] at h
    exact h.imp (iha · hi) (ihb · hi)
  | lam a b iha ihb | pi a b iha ihb =>
    rw [Term.hasVar, Bool.or_eq_true] at h
    exact h.imp (iha · hi) fun h => ihb (i := i + 1) h (TE.mentions_shift hi)
  | letE a e b iha ihe ihb =>
    rw [Term.hasVar, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at h
    exact h.imp (iha · hi) (Or.imp (ihe · hi) fun h => ihb (i := i + 1) h (TE.mentions_shift hi))
  | proj _ _ _ ih => exact .inr (ih h hi)

section
variable {E : Env} {B : Block} {o : Bool} (hB : B.OK o E)
include hB

/-- A nested family makes some field of a declared one mention the block. -/
theorem nested_nil {f : Family} (hf : B.own = [f]) (h : ∀ c ∈ f.ctors, ∀ a ∈ c.fields, ¬ B.Recursive ∨ c.fields = []) :
    B.nested = [] := by
  cases hn : B.nested with
  | nil => rfl
  | cons g gs =>
    exfalso
    obtain ⟨ls, Ds, B₀, g₀, ho, hN⟩ := hB.nested 0 g (by rw [hn]; rfl)
    have hr := hN.reached
    rw [Block.reached, List.any_eq_true] at hr
    obtain ⟨⟨f', k⟩, hk, hr⟩ := hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hr
    obtain ⟨⟨ho', _⟩, f'', hf'', hocc⟩ := hr
    have hk := List.mk_mem_zipIdx_iff_getElem?.1 hk
    have ef : f'' = f := by
      rw [Block.fams, hf] at hf''
      simpa using hf''
    subst ef
    simp only [Block.occursIn, List.any_eq_true] at hocc
    obtain ⟨c, hc, ⟨a, p⟩, ha, hv⟩ := hocc
    have ha := List.mk_mem_zipIdx_iff_getElem?.1 ha
    refine (h c hc a (List.mem_of_getElem? ha)).elim (fun h => h ?_) fun h => by rw [h] at ha; cases ha
    refine ⟨f'', by rw [Block.fams, hf]; exact .head _, c, hc, B.close p a.type, ?_, ?_⟩
    · exact List.mem_of_getElem? (i := p) (by simp only [Block.types, List.getElem?_mapIdx, ha, Option.map_some])
    · have hkl := (List.getElem?_eq_some_iff.1 hk).1
      refine mentions_subst hv ?_
      dsimp only
      rw [ite_eq_right (by omega), show B.fams.length - 1 - (p + (B.fams.length - 1 - k) - p) = k by omega, hk]
      dsimp only
      rw [ite_eq_left (by omega)]
      refine TE.mentions_shift ?_
      rw [Family.at, ho', ho]
      obtain ⟨D, hD, hm⟩ := hN.mentions
      have : ∀ (t : Term), (t.apps Ds).Mentions B.names := by
        clear ho ho' hN
        induction Ds with
        | nil => cases hD
        | cons D' Ds ih =>
          intro t
          cases hD with
          | head =>
            have up : ∀ (as : List Term) (t : Term), t.Mentions B.names → (t.apps as).Mentions B.names := by
              intro as
              induction as with
              | nil => exact fun _ h => h
              | cons a as ih => exact fun t h => ih (t.app a) (.inl h)
            exact up Ds _ (.inr hm)
          | tail _ hD => exact ih hD (t.app D')
      exact this _

variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (h : BlockSem I v B ρ)
include h

omit hB in
/-- A field whose level is 0 is a proof. -/
theorem field_proof {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {p : Nat} {a : Field} {x : M.V}
    (ha : c.fields[p]? = some a) (h0 : a.level.eval v = 0) (hx : fs[p]? = some x) : x = empty := by
  have hp := (List.getElem?_eq_some_iff.1 ha).1
  have h1 := ((fieldsSat_iff (Nat.le_refl _)).1 hr.3).2 p _ x hp ha hx
  have h2 := h.field hr.1 hr.2 ha (famOK_famVals h (good_ind h)) (FieldsSat.take hr.3 (by omega))
  exact U_zero_sub (h0 ▸ h2) h1

omit h in
/-- Fields of a type that is not impredicative are proofs where the type is a proposition. -/
theorem level_zero (hi : ¬ B.Impredicative) (h0 : B.level.eval v = 0) {j k p : Nat} {f : Family} {c : Ctor}
    {a : Field} (hf : B.fams[j]? = some f)
    (hc : f.ctors[k]? = some c) (ha : c.fields[p]? = some a) : a.level.eval v = 0 := by
  rcases ((hB.ctors j f hf c (List.mem_of_getElem? hc)).fields p a ha).univ with h4 | h4
  · exact Classical.byContradiction fun h5 => hi ⟨h4, f, List.mem_of_getElem? hf, c, List.mem_of_getElem? hc, a,
      List.mem_of_getElem? ha, fun h6 => h5 (h6 v)⟩
  · have := h4 v; omega

omit hB in
/-- The component of an element at a field that is a proof. -/
theorem ap_proof {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {i : Nat} {a : Field} {x : M.V}
    (ha : c.fields[i]? = some a) (h0 : a.level.eval v = 0) (hx : fs[i]? = some x) : field i t = x := by
  rw [hr.5, ctorVal]
  split
  · rw [field_empty, field_proof h hr ha h0 hx]
  · exact field_data (fields_top h hr.1 hr.2 (good_ind h) (Nat.le_refl _) hr.3) hx

/-- The component of a structure element at a field. -/
theorem ap_field (hi : ¬ B.Impredicative) {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t)
    {i : Nat} {x : M.V} (hx : fs[i]? = some x) : field i t = x := by
  rw [hr.5, ctorVal]
  split
  · rename_i h0
    have hx' := (List.getElem?_eq_some_iff.1 hx).1
    have ha := List.getElem?_eq_getElem (rule_length hr ▸ hx')
    rw [field_empty, field_proof h hr ha (level_zero hB hi h0 hr.1 hr.2 ha) hx]
  · exact field_data (fields_top h hr.1 hr.2 (good_ind h) (Nat.le_refl _) hr.3) hx

omit hB in
/-- A proposition determines the fields of its proofs if each family has at most one constructor and each field is a
proof or stands as an index. The block may be mutual, nested and recursive. -/
theorem det_prop (hd : ∀ f ∈ B.fams, f.ctors.length ≤ 1 ∧ ∀ c ∈ f.ctors, ∀ p a, c.fields[p]? = some a →
      a.level.eval v = 0 ∨ .var (c.fields.length - 1 - p) ∈ c.indices) {j k k' f f' c c' fs fs' xs t}
    (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) (hr' : Rule I v B ρ (Ind I v B ρ) j k' f' c' fs' xs t) :
    k = k' ∧ fs = fs' := by
  cases hr.1.symm.trans hr'.1
  obtain ⟨h1, h2⟩ := hd f (List.mem_of_getElem? hr.1)
  have hk := (List.getElem?_eq_some_iff.1 hr.2).1
  have hk' := (List.getElem?_eq_some_iff.1 hr'.2).1
  obtain rfl : k = k' := by omega
  cases hr.2.symm.trans hr'.2
  have hl := rule_length hr; have hl' := rule_length hr'
  refine ⟨rfl, List.ext_getElem (hl.trans hl'.symm) fun p h3 h4 => ?_⟩
  have ha := List.getElem?_eq_getElem (hl ▸ h3)
  rcases h2 c (List.mem_of_getElem? hr.2) p _ ha with h5 | h5
  · rw [field_proof h hr ha h5 (List.getElem?_eq_getElem h3), field_proof h hr' ha h5 (List.getElem?_eq_getElem h4)]
  · have h6 := List.map_inj_left.1 (hr.4.symm.trans hr'.4) _ h5
    have e := ext_get (ρ := ρ) (xs := fs) h3
    have e' := ext_get (ρ := ρ) (xs := fs') h4
    rw [hl] at e; rw [hl'] at e'
    exact e.symm.trans (h6.trans e')

theorem det_of_ok : Det I v B ρ := by
  by_cases hl : B.largeElim = true
  · by_cases h0 : B.level.eval v = 0
    · refine .inr fun hr hr' => det_prop h ?_ hr hr'
      rcases hB.largeElim hl with (h1 | ⟨f, hf, h1⟩) | ⟨_, f, hf, hn, h1, h2⟩
      · exact (h1 v h0).elim
      · have hn : B.nested = [] := nested_nil hB hf fun c hc a ha => by
          rcases h1 with h1 | h1 | ⟨_, c', h1, h2⟩
          · rw [h1] at hc; cases hc
          · exact .inl (Block.eta_wide (hB.eta f (hf ▸ .head _) h1)).2
          · rw [h1] at hc; cases List.mem_singleton.1 hc; exact .inr h2
        have hF : B.fams = [f] := by rw [Block.fams, hf, hn]; rfl
        rw [hF]; intro f' hf'; cases List.mem_singleton.1 hf'
        rcases h1 with h1 | h1 | ⟨_, c₁, h1, h2⟩
        · rw [h1]; exact ⟨Nat.zero_le _, nofun⟩
        · have he := Block.eta_wide (hB.eta f (hf ▸ .head _) h1)
          have hp := hB.proj f (hf ▸ .head _) he.1
          refine ⟨Nat.le_of_eq hp.1, fun c hc p a ha => ?_⟩
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
          exact .inl (level_zero hB hp.2.2 h0 (j := 0) (by rw [hF]; rfl) hk ha)
        · rw [h1]; refine ⟨Nat.le_refl _, fun c hc p a ha => ?_⟩
          cases List.mem_singleton.1 hc; rw [h2] at ha; cases ha
      · rw [Block.fams, hf, hn]; intro f' hf'; cases List.mem_singleton.1 hf'
        exact ⟨h1, fun c hc p a ha => (h2 c hc p a ha).imp (· v) id⟩
    · refine .inr fun {j k k' f₁ f₂ c c' fs fs' xs t} hr hr' => ?_
      have e := hr.5.symm.trans hr'.5
      rw [ctorVal, ctorVal, ite_eq_right h0, ite_eq_right h0] at e
      obtain ⟨rfl, h1⟩ := data_inj (fields_top h hr.1 hr.2 (good_ind h) (Nat.le_refl _) hr.3)
        (fields_top h hr'.1 hr'.2 (good_ind h) (Nat.le_refl _) hr'.3) e
      cases hr.1.symm.trans hr'.1; cases hr.2.symm.trans hr'.2
      exact ⟨rfl, h1 ((rule_length hr).trans (rule_length hr').symm)⟩
  · left
    rw [Block.motiveLevel, ite_eq_right hl]; rfl
end

end OwnTheory
