module

public import Soulgem.Checker.Levels.File
public import Soulgem.Theory.Typing.Raw

@[expose] public section

namespace Soulgem

open Metalean

def SameLevel (a b : RawLevel) : Prop := ∀ {ℓ : Nat} (lv : Name → Level ℓ), a.eval lv = b.eval lv

def LevelLe (a b : RawLevel) : Prop :=
  ∀ {ℓ : Nat} (lv : Name → Level ℓ) (ν : Param ℓ → Nat), (a.eval lv).eval ν ≤ (b.eval lv).eval ν

def Lv.raw (nm : Nat → Name) : Lv → RawLevel
  | zero => .zero
  | succ a => .succ (a.raw nm)
  | max a b => .max (a.raw nm) (b.raw nm)
  | imax a b => .imax (a.raw nm) (b.raw nm)
  | param i => .param (nm i)

namespace Lv

variable {nm : Nat → Name} {a b : Lv}

theorem eval_subst (ps : List Name) (ls : List RawLevel) {ℓ : Nat} (lv : Name → Level ℓ) (ν : Param ℓ → Nat) :
    ∀ a : Lv, (((a.raw nm).subst ps ls).eval lv).eval ν =
      a.val fun i => (((RawLevel.param (nm i)).subst ps ls).eval lv).eval ν
  | zero => rfl
  | param _ => rfl
  | succ a => by simp [raw, RawLevel.subst, RawLevel.eval, val, eval_subst ps ls lv ν a]
  | max a b | imax a b => by
    simp [raw, RawLevel.subst, RawLevel.eval, val, Nat.imax, eval_subst ps ls lv ν a, eval_subst ps ls lv ν b]

theorem eval_raw {ℓ : Nat} (lv : Name → Level ℓ) (ν : Param ℓ → Nat) :
    ∀ a : Lv, ((a.raw nm).eval lv).eval ν = a.val fun i => (lv (nm i)).eval ν
  | zero => rfl
  | param _ => rfl
  | succ a => by simp [raw, RawLevel.eval, val, eval_raw lv ν a]
  | max a b | imax a b => by simp [raw, RawLevel.eval, val, Nat.imax, eval_raw lv ν a, eval_raw lv ν b]

def num : Nat → Level 0
  | 0 => .zero
  | n + 1 => .succ (num n)

theorem eval_num (ν : Param 0 → Nat) : ∀ n, (num n).eval ν = n
  | 0 => rfl
  | n + 1 => by simp [num, eval_num ν n]

theorem exists_lv (inj : Function.Injective nm) (ν : Nat → Nat) (μ : Param 0 → Nat) :
    ∃ lv : Name → Level 0, ∀ i, (lv (nm i)).eval μ = ν i :=
  ⟨fun u => num (ν (Function.invFun nm u)), fun i => by rw [eval_num, Function.leftInverse_invFun inj i]⟩

theorem sameLevel_iff (inj : Function.Injective nm) :
    SameLevel (a.raw nm) (b.raw nm) ↔ ∀ ν, a.val ν = b.val ν := by
  refine ⟨fun h ν => ?_, fun h ℓ lv => Level.ext fun ν => by rw [eval_raw, eval_raw, h]⟩
  obtain ⟨lv, e⟩ := exists_lv inj ν Fin.elim0
  have := congrArg (Level.eval Fin.elim0) (h lv)
  simpa only [eval_raw, e] using this

theorem levelLe_iff (inj : Function.Injective nm) :
    LevelLe (a.raw nm) (b.raw nm) ↔ ∀ ν, a.val ν ≤ b.val ν := by
  refine ⟨fun h ν => ?_, fun h ℓ lv ν => by rw [eval_raw, eval_raw]; exact h _⟩
  obtain ⟨lv, e⟩ := exists_lv inj ν Fin.elim0
  have := h lv Fin.elim0
  simpa only [eval_raw, e] using this

theorem raw_levelsIn {ps : List Name} : ∀ {a : Lv}, (∀ i, a.Occ i → nm i ∈ ps) → (a.raw nm).levelsIn ps = true
  | zero, _ => rfl
  | param i, h => decide_eq_true (h i rfl)
  | succ a, h => raw_levelsIn (a := a) h
  | max a b, h | imax a b, h => by
    simp only [raw, RawLevel.levelsIn, raw_levelsIn fun i hi => h i (.inl hi), raw_levelsIn fun i hi => h i (.inr hi),
      Bool.and_true]

end Lv

namespace R.Levels

variable {n : Nat} {m : Mem} {nm pn : Nat → Name}

theorem leqv_level (hI : LInv m) (inj : Function.Injective pn) {a b : Nat} (ha : a < count m) (hb : b < count m) :
    Runs n .leqv [a, b] m fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧
      (r = 1 ↔ SameLevel ((lev m a).raw pn) ((lev m b).raw pn)) :=
  wp_mono (leqv_ok hI.good (by have := hI.pos; omega) ha hb) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.trans (Lv.sameLevel_iff inj).symm⟩

theorem lle_level (hI : LInv m) (inj : Function.Injective pn) {a b : Nat} (ha : a < count m) (hb : b < count m) :
    Runs n .lle [a, b] m fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧
      (r = 1 ↔ LevelLe ((lev m a).raw pn) ((lev m b).raw pn)) :=
  wp_mono (lle_ok hI.good (by have := hI.pos; omega) ha hb) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.trans (Lv.levelLe_iff inj).symm⟩

structure Inst (m : Mem) (nm pn : Nat → Name) (I : Nat) (ps : List Name) (ls : List RawLevel) : Prop where
  given : InstOk m I
  names : ps.length = icount m I
  levels : ls.length = icount m I
  name : ∀ j (h : j < ps.length), ps[j] = nm (iname m I (j + 1))
  level : ∀ j (h : j < ls.length), SameLevel ls[j] ((lev m (ilev m I (j + 1))).raw pn)

theorem Inst.same {I : Nat} {ps : List Name} {ls : List RawLevel} (h : Inst m nm pn I ps ls)
    (inj : Function.Injective nm) {a b : Lv} (hv : ∀ ν μ, Env m I ν μ → b.val ν = a.val μ) :
    SameLevel ((a.raw nm).subst ps ls) (b.raw pn) := fun lv => Level.ext fun ν => by
  rw [Lv.eval_subst, Lv.eval_raw]
  refine (hv _ _ fun j h4 h5 h6 => ?_).symm
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hp : j < ps.length := by rw [h.names]; omega
  have hl : j < ls.length := by rw [h.levels]; omega
  have e : ps.idxOf (nm (iname m I (j + 1))) = j := by
    have h7 := List.idxOf_lt_length_iff.mpr (h.name j hp ▸ List.getElem_mem hp)
    have h8 := List.getElem_idxOf h7
    rw [h.name _ h7] at h8
    rcases Nat.lt_trichotomy (ps.idxOf (nm (iname m I (j + 1)))) j with h9 | h9 | h9
    · exact absurd (inj h8) (h6 _ (Nat.succ_pos _) (Nat.succ_lt_succ h9))
    · exact h9
    · have := List.not_of_lt_findIdx h9
      simp [h.name j hp] at this
  rw [RawLevel.subst, e, List.getD, List.getElem?_eq_getElem hl, Option.getD_some, h.level j hl lv, Lv.eval_raw]

end R.Levels

end Soulgem
