module

public import Soulgem.Theory.Typing.Raw
public import Soulgem.Statement.Sentence
public import Metalean.SetTheory.ZFC.Aczel

/-! Each finite type over `Nat` and `Prop` is in bijection with a set, given a copy of `Nat`. -/

@[expose] public noncomputable section

universe u

namespace Soulgem

open Metalean ZFSet

attribute [simp] ZFSet.empty_subset

instance Ty.nonempty : ∀ a : Ty, Nonempty a.El
  | prop => ⟨True⟩
  | nat => ⟨(0 : Nat)⟩
  | fn _ b => have ⟨y⟩ := b.nonempty; ⟨fun _ => y⟩

def rangeNat (r : Nat → ZFSet.{u}) : ZFSet.{u} := range fun i : ULift Nat => r i.down

@[simp] theorem mem_rangeNat {r : Nat → ZFSet.{u}} {x : ZFSet.{u}} : x ∈ rangeNat r ↔ ∃ n, r n = x :=
  mem_range.trans ⟨fun ⟨i, h⟩ => ⟨i.down, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩

variable (r : Nat → ZFSet.{u})

def Ty.set : Ty → ZFSet.{u}
  | prop => truth
  | nat => rangeNat r
  | fn a b => Aczel.pi a.set fun _ => b.set

open Classical in
def Ty.rep : (a : Ty) → a.El → ZFSet.{u}
  | prop => fun p => if p then verum else falsum
  | nat => r
  | fn a b => fun f => Aczel.lam (a.set r) fun x => b.rep (f (Function.invFun a.rep x))

theorem Ty.rep_fn (a b : Ty) (f : a.El → b.El) : (fn a b).rep r f =
    Aczel.lam (a.set r) fun x => b.rep r (f (Function.invFun (a.rep r) x)) := by
  rw [rep]

theorem falsum_ne_verum : (∅ : ZFSet.{u}) ≠ {∅} := fun h => by
  have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [← h] at this
  exact notMem_empty _ this

variable {r}

theorem Ty.rep_spec (hr : Function.Injective r) : ∀ a : Ty, Function.Injective (a.rep r) ∧
    ∀ x, x ∈ a.set r ↔ ∃ v, a.rep r v = x
  | prop => by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · by_cases hp : p <;> by_cases hq : q <;> simp_all [rep, falsum_ne_verum, falsum_ne_verum.symm]
    · rw [set, mem_truth]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨False, by simp [rep]⟩
        · exact ⟨True, by simp [rep]⟩
      · rintro ⟨p, rfl⟩
        by_cases hp : p <;> simp [rep, hp]
  | nat => ⟨hr, fun x => by rw [set, mem_rangeNat]; rfl⟩
  | fn a b => by
    have ⟨ia, sa⟩ := a.rep_spec hr
    have ⟨ib, sb⟩ := b.rep_spec hr
    have inv : ∀ v, Function.invFun (a.rep r) (a.rep r v) = v := Function.leftInverse_invFun ia
    have mem : ∀ v, a.rep r v ∈ a.set r := fun v => (sa _).mpr ⟨v, rfl⟩
    refine ⟨fun f g h => funext fun v => ib ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have := congrArg (Aczel.app · (a.rep r v)) h
      simpa only [rep_fn, Aczel.app_lam (mem v), inv] using this
    · refine ⟨fun v => Function.invFun (b.rep r) (Aczel.app x (a.rep r v)), ?_⟩
      rw [rep_fn]
      refine Eq.trans ?_ (Aczel.lam_app hx)
      refine Aczel.lam_congr fun y hy => ?_
      obtain ⟨v, rfl⟩ := (sa y).mp hy
      rw [inv]
      exact Function.invFun_eq ((sb _).mp (Aczel.app_mem hx (mem v)))
    · rintro ⟨f, rfl⟩
      rw [rep_fn]
      exact Aczel.lam_mem_pi fun y _ => (sb _).mpr ⟨_, rfl⟩

theorem Ty.rep_mem (hr : Function.Injective r) {a : Ty} (v : a.El) : a.rep r v ∈ a.set r :=
  ((a.rep_spec hr).2 _).mpr ⟨v, rfl⟩

theorem Ty.app_rep (hr : Function.Injective r) {a b : Ty} (f : a.El → b.El) (v : a.El) :
    Aczel.app ((fn a b).rep r f) (a.rep r v) = b.rep r (f v) := by
  rw [rep_fn, Aczel.app_lam (rep_mem hr v), Function.leftInverse_invFun (a.rep_spec hr).1]

theorem Ty.lam_rep (hr : Function.Injective r) {a b : Ty} {f : a.El → b.El} {F : ZFSet → ZFSet}
    (h : ∀ v, F (a.rep r v) = b.rep r (f v)) :
    Aczel.lam (a.set r) F = (fn a b).rep r f := by
  rw [rep_fn]
  refine Aczel.lam_congr fun x hx => ?_
  obtain ⟨v, rfl⟩ := ((a.rep_spec hr).2 x).mp hx
  rw [h, Function.leftInverse_invFun (a.rep_spec hr).1]

theorem Ty.mem_rep_prop {p : Prop} {x : ZFSet.{u}} : x ∈ prop.rep r p ↔ p ∧ x = proof := by
  by_cases h : p <;> simp [rep, h]

theorem Ty.eq_rep_prop {p : Prop} {x : ZFSet.{u}} (hx : x ∈ truth) (h : proof ∈ x ↔ p) :
    x = prop.rep r p := by
  rcases mem_truth.mp hx with rfl | rfl
  · have : ¬ p := fun hp => by simpa using h.mpr hp
    simp [rep, this]
  · have : p := h.mp (by simp)
    simp [rep, this]

theorem Ty.pi_rep {A : ZFSet.{u}} {F : ZFSet → ZFSet} {p : Prop} (hF : ∀ x ∈ A, F x ∈ truth)
    (h : (∀ x ∈ A, proof ∈ F x) ↔ p) : Aczel.pi A F = prop.rep r p := by
  refine eq_rep_prop (Aczel.pi_mem_truth hF) (Iff.trans ⟨fun hp x hx => ?_, fun hp => ?_⟩ h)
  · have := Aczel.app_mem hp hx
    rwa [Aczel.app_empty] at this
  · have := Aczel.lam_mem_pi hp
    rwa [Aczel.lam_eq_empty fun _ _ => rfl] at this

end Soulgem
