import Soulgem.Rules.OwnShows
import Soulgem.Rules.OwnBlockRule
import Soulgem.Whole.Real

/-! The real program over the rules: the bounds come from column `xb` of the first memory. -/

namespace Soulgem.Rules

open Soulgem.R (Mem rd lastName constCount gcAt nameOf SORT)
open Soulgem.GateR (rowOf constName)

theorem low_depth (l : RawLevel) : Low l.depth l := by
  intro b v h
  induction l with
  | zero => exact Nat.zero_le _
  | param u => exact h u
  | succ a ih => simp only [RawLevel.at, RawLevel.depth]; omega
  | max a b i1 i2 =>
    simp only [RawLevel.at, RawLevel.depth]
    have h1 : _ ≤ Nat.max a.depth b.depth := Nat.le_max_left ..; have h2 : _ ≤ Nat.max a.depth b.depth := Nat.le_max_right ..
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  | imax a b i1 i2 =>
    simp only [RawLevel.at, RawLevel.depth]
    have h1 : _ ≤ Nat.max a.depth b.depth := Nat.le_max_left ..; have h2 : _ ≤ Nat.max a.depth b.depth := Nat.le_max_right ..
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem Low.mono {k k' : Nat} {l : RawLevel} (h : Low k l) (hk : k ≤ k') : Low k' l := fun b v hv => Nat.le_trans (h b v hv) (by omega)

/-- The bound of the name `x`, if its declaration has row `r`. -/
def one (Φ : Table) (M : Mem) (x r : Nat) : Nat := if rowOf M (Φ.home (nameOf M x)) = r then rd M .xb x else 0

/-- The bounds of the names up to `n` whose declaration has row `r`, added up. -/
def rowSum (Φ : Table) (M : Mem) : Nat → Nat → Nat
  | 0, r => one Φ M 0 r
  | j + 1, r => rowSum Φ M j r + one Φ M (j + 1) r

theorem rowSum_ge {Φ : Table} {M : Mem} {n j : Nat} (h : j ≤ n) : rd M .xb j ≤ rowSum Φ M n (rowOf M (Φ.home (nameOf M j))) := by
  have e : one Φ M j (rowOf M (Φ.home (nameOf M j))) = rd M .xb j := if_pos rfl
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact Nat.le_of_eq e.symm
  | succ n ih =>
    rw [rowSum]
    rcases Nat.le_succ_iff.1 h with h | rfl
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · rw [e]; exact Nat.le_add_left _ _

theorem total_add (Y Z : Nat → Nat) (n : Nat) : total (fun r => Y r + Z r) n = total Y n + total Z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_one (a x : Nat) (n : Nat) : total (fun r => if a = r then x else 0) n ≤ x := by
  have h : total (fun r => if a = r then x else 0) n = if a < n then x else 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [total, ih]; split <;> split <;> split <;> omega
  rw [h]; split <;> omega

theorem total_rows (Φ : Table) (M : Mem) (n r : Nat) : total (rowSum Φ M n) r ≤ R.sumX M n := by
  induction n with
  | zero => exact total_one _ _ r
  | succ n ih =>
    have h1 := total_add (rowSum Φ M n) (one Φ M (n + 1)) r
    have h2 : total (one Φ M (n + 1)) r ≤ rd M .xb (n + 1) := total_one _ _ r
    show total (fun r => rowSum Φ M n r + one Φ M (n + 1) r) r ≤ _
    rw [h1, R.sumX]; omega

/-- The bounds that a memory gives for its file. -/
def boundsOf (Φ : Table) (M : Mem) : Bounds := ⟨rowOf M, rowSum Φ M (lastName M), SORT⟩

variable {M : Mem} {f : File} {w : Nat → Tree} {Φ : Table}

theorem bounds_use {x : Nat} (hx : x ≤ lastName M) {ls : List RawLevel} (h : ∀ l ∈ ls, l.depth ≤ rd M .xb x + 1) : (boundsOf Φ M).use Φ (nameOf M x) ls := by
  exact fun l hl => (low_depth l).mono (Nat.le_trans (h l hl) (Nat.succ_le_succ (rowSum_ge hx)))

section
variable (K : R.Gated M f w Φ)
include K

theorem bounds_line (c : Lean.Name) : (boundsOf Φ M).line c + 5 ≤ 1000000 := by
  have h1 := total_rows Φ M (lastName M) (rowOf M c)
  have h2 := K.room
  show SORT + total (rowSum Φ M (lastName M)) (rowOf M c) + 5 ≤ _
  simp only [SORT, R.ROOM] at *; omega

theorem rank_inj : ∀ a ∈ Φ.safe, ∀ b ∈ Φ.safe, rowOf M a = rowOf M b → a = b := by
  have row : ∀ {a}, a ∈ Φ.safe → ∃ j < constCount M, constName M j = a := fun h => by
    obtain ⟨r, -, h⟩ := GateR.covered K.stores rfl K.passed K.found K.marked h
    obtain ⟨h1, h2, -, -, e⟩ := R.ownRecord_some h
    exact ⟨r - 1, by omega, e⟩
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := row ha
  obtain ⟨j, hj, rfl⟩ := row hb
  rw [GateR.rowOf_const K.stores K.found hi, GateR.rowOf_const K.stores K.found hj] at e
  rw [Nat.succ.inj e]
end

theorem own_offers : C.Offers (OwnKern 1000000) := fun {M f w Φ} K pr =>
  ⟨{ ownKernel pr (boundsOf Φ M) with record := GateR.ownRecord M, out := GateR.outAt M, pf := f.proof },
    ⟨rfl, rfl, rfl, rfl, fun x hx ls h => bounds_use hx h, fun l h => (low_depth l).mono (Nat.le_succ_of_le h), pr, ownKernel_blocks pr K.passed.read _⟩,
    pr, _, rfl, bounds_line K, rank_inj K⟩

/-- **The program over the rules.** Each file that an image of `real` accepts has well-formed environments of the rules with heights
below 1,000,000 for each closed set of its declarations. -/
theorem own_runs {M : C.Im} {fs : List R.Fn} (hP : M.D.P = R.real) (hW : M.Whole R.fileOps fs R.notLoaded) :
    Output.Runs (Kepts 1000000) (Cpu.Performs M.img) := C.real_runs own_offers (own_shows 1000000) hP hW

end Soulgem.Rules

#print axioms Soulgem.Rules.own_runs
