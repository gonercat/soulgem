module

public import Soulgem.Rules.Truth.Rec
public import Soulgem.Rules.Truth.Loc

/-! What the rules for inductive types say about the model. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

theorem telTy_iff {Δ : Tele} {ρ : Nat → M.V} : TelTy I v ρ Δ ↔ ∀ i A xs, Δ[i]? = some A →
    TelSat I v ρ (Δ.take i) xs → Ty (val I v A (pushes ρ xs)) := by
  induction Δ generalizing ρ with
  | nil => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ => trivial⟩
  | cons A Δ ih =>
    constructor
    · rintro ⟨h1, h2⟩ i B xs hB hx
      cases i with
      | zero => cases hB; cases hx; exact h1
      | succ i => obtain ⟨x, ys, rfl, hx, hy⟩ := hx; exact ih.1 (h2 x hx) i B ys hB hy
    · intro h
      exact ⟨h 0 A [] rfl rfl, fun x hx => ih.2 fun i B ys hB hy => h (i + 1) B (x :: ys) hB ⟨x, ys, rfl, hx, hy⟩⟩

theorem shift_cons {A : Term} {Δ : Tele} {m k : Nat} : Tele.shift (A :: Δ) m k = A.shift m k :: Tele.shift Δ m (k + 1) := by
  grind [Tele.shift]

section
variable {ρ : Nat → M.V} {xs : List M.V}

theorem piT_shift {Δ : Tele} {ys : List M.V} {B : List M.V → M.V} :
    piT I v (pushes (pushes ρ xs) ys) (Tele.shift Δ xs.length ys.length) B = piT I v (pushes ρ ys) Δ B := by
  induction Δ generalizing ys B with
  | nil => rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine Pi_congr (val_shift_ext rfl rfl) fun x _ => ?_
    have := ih (ys := ys ++ [x]) (B := fun xs => B (x :: xs))
    rwa [pushes_concat, pushes_concat, List.length_append] at this

theorem telSat_shift {Δ : Tele} {ys zs : List M.V} :
    TelSat I v (pushes (pushes ρ xs) ys) (Tele.shift Δ xs.length ys.length) zs ↔ TelSat I v (pushes ρ ys) Δ zs := by
  induction Δ generalizing ys zs with
  | nil => exact .rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine exists_congr fun x => exists_congr fun zs => and_congr_right fun _ =>
      and_congr (by rw [val_shift_ext rfl rfl]) ?_
    have := ih (ys := ys ++ [x]) (zs := zs)
    rwa [pushes_concat, pushes_concat, List.length_append] at this

theorem telTy_shift {Δ : Tele} {ys : List M.V} :
    TelTy I v (pushes (pushes ρ xs) ys) (Tele.shift Δ xs.length ys.length) ↔ TelTy I v (pushes ρ ys) Δ := by
  induction Δ generalizing ys with
  | nil => exact .rfl
  | cons A Δ ih =>
    rw [shift_cons]
    refine and_congr (by rw [val_shift_ext rfl rfl]) ?_
    rw [val_shift_ext rfl rfl]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    have := ih (ys := ys ++ [x])
    rwa [pushes_concat, pushes_concat, List.length_append] at this

end

theorem one_mem_U {k : Nat} (hk : k ≤ M.N) : (one : M.V) ∈ U k := U_mono hk (Nat.zero_le _) (mem_U_zero.2 (.inr rfl))
end

/-! ### Blocks -/

def famTele (B : Block) : Tele := B.fams.mapIdx fun j f => (B.famType f).shift j 0

theorem ctorCtx_eq {B : Block} {c : Ctor} {p : Nat} :
    B.ctorCtx c p = ((c.fields.take p).map (·.type)).reverse ++ ((famTele B).reverse ++ (B.params.reverse ++ [])) := by
  simp only [Block.ctorCtx, famTele, List.reverse_append, List.append_nil]

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V}

theorem famType_Ty {f : Family} (hN : B.level.eval v + 2 ≤ M.N) (hi : TelTy I v ρ f.indices) :
    Ty (val I v (B.famType f) ρ) := by
  rw [Block.famType, val_pis]
  exact piT_Ty hi fun _ _ => U_Ty (k := B.level.eval v + 1) (by omega) (U_mem_U (by omega))

theorem famTele_get {j : Nat} {A : Term} (h : (famTele B)[j]? = some A) :
    ∃ f, B.fams[j]? = some f ∧ A = (B.famType f).shift j 0 := by
  grind [famTele]

theorem famTele_ty (hN : B.level.eval v + 2 ≤ M.N)
    (hi : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → TelTy I v ρ f.indices) : TelTy I v ρ (famTele B) := by
  refine telTy_iff.2 fun j A xs hA hx => ?_
  obtain ⟨f, hf, rfl⟩ := famTele_get hA
  have hl := hx.length
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at hl
  rw [val_shift_ext0 hl.symm]
  exact famType_Ty hN (hi j f hf)

theorem famTele_sat {Fs : List M.V} (hF : FamOK I v B ρ Fs) : TelSat I v ρ (famTele B) Fs := by
  refine telSat_iff.2 ⟨by rw [hF.1, famTele, List.length_mapIdx], fun j A F hA hF' => ?_⟩
  obtain ⟨f, hf, rfl⟩ := famTele_get hA
  have hj := (List.getElem?_eq_some_iff.1 hF').1
  rw [val_shift_ext0 (by rw [List.length_take]; omega), Block.famType, val_pis]
  exact hF.2 j f F hf hF'
end

end OwnTheory
