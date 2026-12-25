module

public import Soulgem.Checker.Blocks.BlkTele
public import Soulgem.Checker.Blocks.CmpState
public import Soulgem.Checker.Evaluate.ClosureOk

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {m : Mem} {G : Ghost} {l : Loc}

theorem lift_misses {s : Nat} {t : Tree} : ∀ {c i}, (t.lift s c).reads i → i < c ∨ c + s ≤ i := by
  induction t with
  | bvar j => intro c i h; simp only [Tree.lift, Tree.reads] at h; split at h <;> omega
  | atom | sort | const | lit => exact fun h => h.elim
  | app a b h1 h2 => exact fun h => h.elim h1 h2
  | lam a b h1 h2 | pi a b h1 h2 => exact fun h => h.elim h1 fun h => by have := h2 h; omega
  | letE a v b h1 h2 h3 => exact fun h => h.elim h1 fun h => h.elim h2 fun h => by have := h3 h; omega
  | proj S i e ih => exact fun h => ih h

theorem bit_zero {x i : Nat} (h : x / 2 ^ i % 2 ^ 1 = 0) : x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h

def misses (t i r : Exp) : Cnd :=
  (.not (wideE (L .mk t)) ⋏ (.not (i ≺ #30) ⋎ .low 1 (.shrv (L .mk t) i) ≐ #0)) ⋎
  (wideE (L .mk t) ⋏ (.not (i ≺ rangeE (L .mk t)) ⋎ (i ≺ #16 ⋏ .low 1 (.shrv (L .mk t) i) ≐ #0))) ⋎
  (r ≺ C 160 ⋏ i ≺ #(2 ^ 15) ⋏ .low 32 (L .xg r) ≐ t ⋏ .low 32 (L .xe r) ≐ .shl 17 i ⊞ #11)

theorem misses_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {t i r : Exp} {tt : Tree} (ht : G.term (t.eval m l) = some tt) (h : (misses t i r).holds m l) :
    ¬ tt.reads (i.eval m l) := by
  intro hr
  have T := hI.terms _ _ ht
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;> simp only [Cnd.holds, Exp.eval, wideE, rangeE, Classical.not_not] at h1 h2
  · obtain ⟨h3, h4⟩ := (T.mask (bit_zero h1) _).mp hr
    rcases h2 with h2 | h2
    · exact h2 h3
    · rw [Nat.mod_eq_of_lt (show i.eval m l < 64 by omega)] at h2
      rw [bit_zero h2] at h4; cases h4
  · have hw := wide_iff.mp h1
    obtain ⟨h3, h4⟩ := T.wide hw _ hr
    rcases h2 with h2 | ⟨h2, h5⟩
    · rw [rng_wide hw] at h3; exact h2 h3
    · rw [Nat.mod_eq_of_lt (show i.eval m l < 64 by omega)] at h5
      have := h4 h2
      rw [bit_zero h5] at this; cases this
  · simp only [Cnd.holds, Exp.eval] at h3 h4
    obtain ⟨_, gg, tt', f, _, e2, _, e4, _⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
    rw [h3, ht] at e2
    cases e2
    generalize rd m .xe (r.eval m l) = w at *
    generalize i.eval m l = d at *
    have a1 : w % 4 = 3 := by omega
    have a2 : w / 4 % 2 ^ 15 = 2 := by omega
    have a3 : w / 2 ^ 17 % 2 ^ 15 = d := by omega
    rw [a1, a2, a3] at e4
    have e5 : (gg.instL f.ps₀ f.us₀).lift 1 d = tt.instL f.ps₀ f.us₀ := e4.rel
    have hr' := (Tree.reads_instL' (ps := f.ps₀) (us := f.us₀)).mpr hr
    rw [← e5] at hr'
    have := lift_misses hr'
    omega

end Soulgem.R.Blk
