module

public import Soulgem.Checker.Equality.State

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost} {v r y D C T k q z i : Nat} {S : Name}

section
variable (K : Grow m G m' G') (V : Vals m G)
include K V

theorem ProofV.back (iv : Is m v) (h : ProofV m' G' B v) : ProofV m G B v := fun W t h1 => h W t (h1.fwd K V iv)

theorem ProofV.fwd (iv : Is m v) (h : ProofV m G B v) : ProofV m' G' B v := fun W t h1 => h W t (h1.back K V iv)

theorem RedV.fwd (iv : Is m v) (ir : Is m r) (h : RedV m G B v r) : RedV m' G' B v r :=
  ⟨fun k => h.1 ((K.kind iv).symm.trans k), fun W t h1 g => by
    obtain ⟨u, h2, h3⟩ := h.2 W t (h1.back K V iv) g; exact ⟨u, h2.fwd K V ir, h3⟩⟩

theorem TyV.fwd (iv : Is m v) (ir : Is m r) (h : TyV m G B v r) : TyV m' G' B v r := fun W t h1 g => by
  obtain ⟨u, h2, h3⟩ := h W t (h1.back K V iv) g; exact ⟨u, h2.fwd K V ir, h3⟩

theorem BindV.fwd (iv : Is m v) (h : BindV m G B q v) : BindV m' G' B q v := fun W t h1 => h W t (h1.back K V iv)

theorem DomV.fwd (iv : Is m v) (ir : Is m D) (h : DomV m G B v D) : DomV m' G' B v D := fun W q A b h1 g => by
  obtain ⟨u, h2, h3⟩ := h W q A b (h1.back K V iv) g; exact ⟨u, h2.fwd K V ir, h3⟩

theorem BodV.fwd (iv : Is m v) (iy : Is m y) (ir : Is m C) (h : BodV m G B v y C) : BodV m' G' B v y C :=
  fun W q A b a h1 h2 g => by
    obtain ⟨u, h3, h4⟩ := h W q A b a (h1.back K V iv) (h2.back K V iy) g; exact ⟨u, h3.fwd K V ir, h4⟩

theorem FunV.fwd (iv : Is m v) (ir : Is m D) (h : FunV m G B v D) : FunV m' G' B v D := fun W t h1 g => by
  obtain ⟨A, u, s, T, c, h2, h3, h4⟩ := h W t (h1.back K V iv) g
  exact ⟨A, u, s, T, c, h2, h3.fwd K V ir, h4⟩

theorem AppV.fwd (iv : Is m v) (iy : Is m y) (ir : Is m C) (h : AppV m G B v y C) : AppV m' G' B v y C :=
  fun W t u h1 h2 g => by
    obtain ⟨x, h3, h4⟩ := h W t u (h1.back K V iv) (h2.back K V iy) g; exact ⟨x, h3.fwd K V ir, h4⟩

theorem StructV.fwd {n : Nat} (iv : Is m T) (h : StructV m G B T S n) : StructV m' G' B T S n :=
  fun W A h1 => h W A (h1.back K V iv)

end

theorem IsVar.fwd (K : Grow m G m' G') (iy : Is m y) (h : IsVar m y D k) : IsVar m' y D k :=
  ⟨(K.kind iy).trans h.1, (K.va iy).trans h.2.1, (K.vb iy).trans h.2.2⟩

theorem IsProj.fwd {p : Nat} (K : Grow m G m' G') (ip : Is m p) (h : IsProj m p z i v) : IsProj m' p z i v :=
  ⟨(K.kind ip).trans h.1, (K.va ip).trans h.2.1, (K.vb ip).trans h.2.2.1, (K.vc ip).trans h.2.2.2⟩

end Soulgem.R
