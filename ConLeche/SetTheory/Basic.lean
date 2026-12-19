module

public import ConLeche.SetTheory.Derive.Natrec
public import ConLeche.SetTheory.Derive.Univ

@[expose] public section

/-! # The target set theory: the derived operator interface -/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

theorem mem_univ_zero {T x : V} (hT : T ∈ˢ (univ 0 : V)) (hx : x ∈ˢ T) :
    x = pt :=
  eq_pt_of_mem_univZero (univ_zero (V := V) ▸ hT) hx

theorem eqv_mem_univ (x y : V) : eqv x y ∈ˢ (univ 0 : V) :=
  (univ_zero (V := V)).symm ▸ eqv_mem_univZero x y

theorem mem_unitSet {x : V} (h : x ∈ˢ (unitSet : V)) : x = pt :=
  mem_unitSet_iff.mp h

noncomputable def natzero : V := empty

noncomputable def natsucc : V → V := vsucc

theorem natzero_mem : (natzero : V) ∈ˢ omega := empty_mem_omega

theorem natsucc_mem {n : V} (hn : n ∈ˢ (omega : V)) : natsucc n ∈ˢ omega :=
  vsucc_mem_omega hn

theorem natrec_zero (z s : V) : natrec z s natzero = z :=
  natrec_empty z s

theorem natrec_succ (z s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    natrec z s (natsucc n) = app (app s n) (natrec z s n) :=
  natrec_vsucc z s hn

theorem natrec_mem {M z s n : V}
    (hz : z ∈ˢ app M natzero)
    (hs : ∀ k, k ∈ˢ (omega : V) → ∀ ih, ih ∈ˢ app M k →
      app (app s k) ih ∈ˢ app M (natsucc k))
    (hn : n ∈ˢ (omega : V)) : natrec z s n ∈ˢ app M n :=
  natrec_mem_vsucc hz hs hn

theorem prop_ext {A B : V} (hA : A ∈ˢ (univ 0 : V)) (hB : B ∈ˢ (univ 0 : V))
    (hab : (pt : V) ∈ˢ A → pt ∈ˢ B) (hba : (pt : V) ∈ˢ B → pt ∈ˢ A) : A = B :=
  univZero_ext (univ_zero (V := V) ▸ hA) (univ_zero (V := V) ▸ hB) hab hba

attribute [irreducible] natzero natsucc

end ConLeche.SetTheory
