/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Quotient
public import Metalean.SetSemantics.Inductive

public section

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

namespace ClassicalEnv

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0}

open Aczel

section

variable {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))}

theorem classicalChoice_valid {ls : Fin 1 → Level 0} (h : Inductive.Sound E ε η ls)
    (hblock : (E.get η).block = Nonempty.block r) :
    ∃ v, v ∈ ε[![]]⟦(classicalChoiceType η){ls}⟧ := by
  simp! [classicalChoiceType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine Aczel.exists_mem_pi fun α hα => Aczel.exists_mem_pi fun witness hwitness => ?_
  have hls : ![ls 0] = ls := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  rw [hls] at hwitness
  have ⟨V, c, δ, hδ, _⟩ := h.invert hblock hwitness
  obtain rfl := Fin.fin_one_eq_zero c
  exact ⟨δ 0, by simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using hδ 0⟩

end

private theorem eq_refl {η : Head ζ (.inductive Eq.sig)}
    {l : Level 0} (h : Inductive.Sound E ε η fun _ => l) (hblock : (E.get η).block = Eq.block)
    {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ (ε.get η (fun _ => l)).block ![α, x] 0 ![x] := by
  have hp : ε[![]] ⊨ ![α, x] : (E.get η).block.params{fun _ : Fin 1 => l} := by
    rw [hblock]
    intro p
    refine Fin.cases ?_ ?_ p
    · exact hα
    · intro p
      obtain rfl := Fin.fin_one_eq_zero p
      exact hx
  have hm := (h.own_lfp hp).intro (s := 0) (c := 0) (δ := ![]) nofun
  rw [h.value]
  rw [hblock] at hm ⊢
  simpa! [Inductive.meaning, SemGroup.con, Group.sem, Fin.append, Fin.addCases, Fin.snoc,
    Fin.const_fin_one] using hm

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot}

theorem quotSound_valid {ls : Fin 1 → Level 0}
    (h : Inductive.Sound E ε ηeq fun _ => (E.get ηquot).quotLevel (ls 0))
    (heq : (E.get ηeq).block = Eq.block) :
    ∃ v, v ∈ ε[![]]⟦(quotSoundType ηeq ηquot ((E.get ηquot).quotLevel (.param 0))){ls}⟧ := by
  refine ⟨lam (S_ ((ls 0).eval ![])) fun α => lam (pi α fun _ => pi α fun _ => S_ 0) fun r =>
    lam α fun a₁ => lam α fun a₂ => lam (app (app r a₁) a₂) fun _ => proof, ?_⟩
  simp! [quotSoundType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine lam_mem_pi fun α hα => lam_mem_pi fun r hr => lam_mem_pi fun a ha =>
    lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have hra := Aczel.app_mem hr ha
  have hrab := Aczel.app_mem hra hb
  rw [quotientMk_eq hα ha hb (eq_verum_of_mem hrab hwitness)]
  have hq : quotientCarrier ((ls 0).eval ![]) α r ∈ S_ (((E.get ηquot).quotLevel (ls 0)).eval ![]) := by
    cases E.get ηquot with
    | quot _ legacy =>
      cases legacy with
      | true => simpa! using quotientCarrier_mem_sort (r := r) hα
      | false => simpa! using quotientCarrier_mem_sort_max (r := r) hα
  simpa [Fin.const_fin_one] using eq_refl h heq hq (quotientMk_mem hb)

end

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}

theorem propext_valid {ls : Fin 0 → Level 0} (h : Inductive.Sound E ε ηeq fun _ => .one)
    (heq : (E.get ηeq).block = Eq.block) (h' : Inductive.Sound E ε ηiff ls)
    (hiff : (E.get ηiff).block = Iff.block) :
    ∃ v, v ∈ ε[![]]⟦(propextType ηeq ηiff){ls}⟧ := by
  have hl (us : Fin 0 → Level 0) : us = ![] := funext nofun
  obtain rfl := hl ls
  simp! [propextType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, hl]
  refine Aczel.exists_mem_pi fun a ha => Aczel.exists_mem_pi fun b hb =>
    Aczel.exists_mem_pi fun witness hwitness => ⟨proof, ?_⟩
  have ⟨V, c, xs, hfields, _⟩ := h'.invert hiff hwitness
  obtain rfl := Fin.fin_one_eq_zero c
  have hforward : xs 0 ∈ pi a fun _ => b := by simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using hfields 0
  have hbackward : xs 1 ∈ pi b fun _ => a := by
    simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using hfields 1
  have hab : a = b := by
    ext x
    constructor
    · intro hx
      rwa [eq_verum_of_mem hb (Aczel.app_mem hforward hx), ← eq_verum_of_mem ha hx]
    · intro hx
      rwa [eq_verum_of_mem ha (Aczel.app_mem hbackward hx), ← eq_verum_of_mem hb hx]
  rw [hab]
  simpa! [Fin.const_fin_one] using
    eq_refl h heq (l := .one) (α := S_ 0) (truth_mem_type 0) hb

end

end ClassicalEnv

end Metalean
