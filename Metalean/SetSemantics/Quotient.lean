/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Realization

public section

universe v

namespace Metalean

variable [Universes.{v}]

open ZFSet Aczel

@[expose] noncomputable def quotientCompat (equality : ZFSet → ZFSet → ZFSet → ZFSet)
    (α r β fn : ZFSet) : ZFSet :=
  pi α fun a₁ => pi α fun a₂ => pi (app (app r a₁) a₂) fun _ => equality β (app fn a₁) (app fn a₂)

@[expose] def EqualitySeparates (equality : ZFSet → ZFSet → ZFSet → ZFSet) : Prop :=
  ∀ β x y w, w ∈ equality β x y → x = y

theorem quotientCompat_respects {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hh : h ∈ quotientCompat equality α r β fn) :
    ∀ a₁ ∈ α, ∀ a₂ ∈ α, app (app r a₁) a₂ = verum → app fn a₁ = app fn a₂ := by
  intro a₁ hx a₂ hy hr
  have hrel : proof ∈ app (app r a₁) a₂ := hr ▸ proof_mem_verum
  have heq := Aczel.app_mem (Aczel.app_mem (Aczel.app_mem hh hx) hy) hrel
  exact hseparates β _ _ _ heq

variable {n : Nat} {α r : ZFSet.{v}}

theorem quotientMk_mem {a : ZFSet} (hx : a ∈ α) :
    quotientMk n α r a ∈ quotientCarrier n α r := by
  unfold quotientMk quotientCarrier
  split
  · exact hx
  · exact mem_quotient.mpr ⟨a, hx, rfl⟩

theorem mem_quotientCarrier {c : ZFSet} (hc : c ∈ quotientCarrier n α r) :
    ∃ a ∈ α, c = quotientMk n α r a := by
  unfold quotientCarrier at hc
  unfold quotientMk
  split at hc
  · exact ⟨c, hc, by simp [*]⟩
  · simpa [*] using mem_quotient.mp hc

theorem quotientCarrier_mem_sort (ha : α ∈ S_ n) : quotientCarrier n α r ∈ S_ n := by
  unfold quotientCarrier
  split
  · exact ha
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ‹_›
    refine mem_type_of_subset (powerset_mem_type ha) fun c hc => ?_
    obtain ⟨x, _, rfl⟩ := mem_quotient.mp hc
    exact mem_powerset.mpr equivClosure_subset

theorem quotientCarrier_mem_sort_max (ha : α ∈ S_ n) : quotientCarrier n α r ∈ S_ (max 1 n) := by
  have h := quotientCarrier_mem_sort (r := r) ha
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact mem_type_of_mem_sort (k := 0) (Nat.zero_le _) h
  · rwa [Nat.max_eq_right hn]

theorem quotientMk_eq {a b : ZFSet} (hα : α ∈ S_ n) (ha : a ∈ α) (hb : b ∈ α) (h : app (app r a) b = verum) :
    quotientMk n α r a = quotientMk n α r b := by
  unfold quotientMk
  split
  · subst n
    exact eq_of_mem_truth hα ha hb
  · exact equivClosure_eq_of_rel ha hb h

theorem quotientIndResult_mem {motive minor c : ZFSet}
    (hmotive : motive ∈ pi (quotientCarrier n α r) fun _ => S_ 0)
    (hminor : minor ∈ pi α fun a => app motive (quotientMk n α r a))
    (hc : c ∈ quotientCarrier n α r) :
    proof ∈ app motive c := by
  obtain ⟨a, hx, rfl⟩ := mem_quotientCarrier hc
  have hm := Aczel.app_mem hmotive (quotientMk_mem (n := n) (r := r) hx)
  have h := Aczel.app_mem hminor hx
  rw [eq_verum_of_mem hm h]
  exact proof_mem_verum

theorem quotientElim_mk {equality : ZFSet → ZFSet → ZFSet → ZFSet} {β fn h a : ZFSet}
    (hseparates : EqualitySeparates equality) (hh : h ∈ quotientCompat equality α r β fn) (ha : a ∈ α) :
    quotientElim n fn (quotientMk n α r a) = app fn a := by
  unfold quotientElim quotientMk
  split
  · rfl
  · exact quotientLift_equivClosure ha (quotientCompat_respects hseparates hh)

theorem quotientElim_mem {equality : ZFSet → ZFSet → ZFSet → ZFSet} {β fn h c : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hf : fn ∈ pi α fun _ => β) (hh : h ∈ quotientCompat equality α r β fn)
    (hc : c ∈ quotientCarrier n α r) :
    quotientElim n fn c ∈ β := by
  obtain ⟨a, hx, rfl⟩ := mem_quotientCarrier hc
  rw [quotientElim_mk hseparates hh hx]
  exact Aczel.app_mem hf hx

variable {ζ : Sigs} {ε : SemEnv.{v} ζ 0}

theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => (ε.get eqHead (fun _ => l)).block ![b, x] 0 ![y])
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]

namespace SemDefeq

variable {γ : Slots n} {η : Head ζ .init_quot}
  {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
  {l l₁ l₂ : Level 0}

theorem quot (entry : Entry ζ .init_quot) :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[γ] ⊨ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (entry.quotLevel l) := by
  intro hα hr
  refine ⟨by simp! [hα.eq, hr.eq], ?_⟩
  cases entry with
  | quot _ legacy =>
    cases legacy with
    | true => simpa! using quotientCarrier_mem_sort (r := ε[γ]⟦r₁⟧) hα.mem
    | false => simpa! using quotientCarrier_mem_sort_max (r := ε[γ]⟦r₁⟧) hα.mem

theorem quotMk :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : α₁ →
    ε[γ] ⊨ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁ := by
  intro hα hr ha
  exact ⟨by simp! [hα.eq, hr.eq, ha.eq], quotientMk_mem ha.mem⟩

theorem quotInd :
    ε[γ] ⊨ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    ε[γ] ⊨ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : .quot η l α₁ r₁ →
    ε[γ] ⊨ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁ := by
  intro ⟨_, hm⟩ ⟨_, hn⟩ ⟨_, hx⟩
  simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk] at hm hn hx
  exact ⟨rfl, quotientIndResult_mem hm hn hx⟩

variable {eqHead : Head ζ (.inductive Eq.sig)}
  (hsep : EqualitySeparates fun b x y =>
    (ε.get eqHead (fun _ => l₂)).block ![b, x] 0 ![y])

include hsep in
theorem quotLift :
    ε[γ] ⊨ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    ε[γ] ⊨ h₁ ≡ h₂ : Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    ε[γ] ⊨ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
      .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁ := by
  intro hf ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact ⟨by simp! [hf.eq, ha.eq],
    quotientElim_mem hsep (by simpa! using hf.mem) hp ha.mem⟩

include hsep in
theorem quotIota {α r β f h a : Expr ζ 0 n} :
    ε[γ] ⊨ h ≡ h : Quot.compatType eqHead l₂ α r β f →
    ε[γ] ⊨ a ≡ a : α →
    ε[γ]⟦.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)⟧ = ε[γ]⟦.app f a⟧ := by
  intro ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact quotientElim_mk hsep hp ha.mem

end SemDefeq

end Metalean
