module

public import Soulgem.Checker.Levels.File
public import Soulgem.Theory.Typing.Raw

@[expose] public section

namespace Soulgem

def Lv.raw (nm : Nat → Name) : Lv → RawLevel
  | zero => .zero
  | succ a => .succ (a.raw nm)
  | max a b => .max (a.raw nm) (b.raw nm)
  | imax a b => .imax (a.raw nm) (b.raw nm)
  | param i => .param (nm i)

namespace Lv

variable {nm : Nat → Name} {a b : Lv}

theorem at_subst (ps : List Name) (ls : List RawLevel) (v : Name → Nat) :
    ∀ a : Lv, ((a.raw nm).subst ps ls).at v = a.val fun i => ((RawLevel.param (nm i)).subst ps ls).at v
  | zero | param _ => rfl
  | succ a => by simp [raw, RawLevel.subst, RawLevel.at, val, at_subst ps ls v a]
  | max a b | imax a b => by simp [raw, RawLevel.subst, RawLevel.at, val, at_subst ps ls v a, at_subst ps ls v b]

theorem at_raw (v : Name → Nat) : ∀ a : Lv, (a.raw nm).at v = a.val fun i => v (nm i)
  | zero | param _ => rfl
  | succ a => by simp [raw, RawLevel.at, val, at_raw v a]
  | max a b | imax a b => by simp [raw, RawLevel.at, val, at_raw v a, at_raw v b]

theorem raw_values (inj : Function.Injective nm) (ν : Nat → Nat) : ∃ v, ∀ a : Lv, (a.raw nm).at v = a.val ν := by
  obtain ⟨g, h⟩ : ∃ g : Name → Nat, ∀ u, (∃ i, nm i = u) → nm (g u) = u := Classical.exists_fun fun _ h => h
  refine ⟨fun u => ν (g u), fun a => ?_⟩
  simp only [at_raw, inj (h _ ⟨_, rfl⟩)]

theorem levelEq_iff (inj : Function.Injective nm) : LevelEq (a.raw nm) (b.raw nm) ↔ ∀ ν, a.val ν = b.val ν :=
  ⟨fun h ν => by obtain ⟨v, e⟩ := raw_values inj ν; rw [← e, ← e]; exact h v, fun h v => by rw [at_raw, at_raw, h]⟩

theorem levelLe_iff (inj : Function.Injective nm) : LevelLe (a.raw nm) (b.raw nm) ↔ ∀ ν, a.val ν ≤ b.val ν :=
  ⟨fun h ν => by obtain ⟨v, e⟩ := raw_values inj ν; rw [← e, ← e]; exact h v, fun h v => by rw [at_raw, at_raw]; exact h _⟩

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
      (r = 1 ↔ LevelEq ((lev m a).raw pn) ((lev m b).raw pn)) :=
  wp_mono (leqv_ok hI.good (by have := hI.pos; omega) ha hb) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.trans (Lv.levelEq_iff inj).symm⟩

theorem lle_level (hI : LInv m) (inj : Function.Injective pn) {a b : Nat} (ha : a < count m) (hb : b < count m) :
    Runs n .lle [a, b] m fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧
      (r = 1 ↔ LevelLe ((lev m a).raw pn) ((lev m b).raw pn)) :=
  wp_mono (lle_ok hI.good (by have := hI.pos; omega) ha hb) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.trans (Lv.levelLe_iff inj).symm⟩

structure Inst (m : Mem) (nm pn : Nat → Name) (I : Nat) (ps : List Name) (ls : List RawLevel) : Prop where
  names : ps.length = icount m I
  levels : ls.length = icount m I
  name : ∀ j (h : j < ps.length), ps[j] = nm (iname m I (j + 1))
  level : ∀ j (h : j < ls.length), LevelEq ls[j] ((lev m (ilev m I (j + 1))).raw pn)

theorem Inst.same {I : Nat} {ps : List Name} {ls : List RawLevel} (h : Inst m nm pn I ps ls)
    (inj : Function.Injective nm) {a b : Lv} (hv : ∀ ν μ, Env m I ν μ → b.val ν = a.val μ) :
    LevelEq ((a.raw nm).subst ps ls) (b.raw pn) := fun v => by
  rw [Lv.at_subst, Lv.at_raw]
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
  rw [RawLevel.subst, e, List.getD, List.getElem?_eq_getElem hl, Option.getD_some, h.level j hl v, Lv.at_raw]

end R.Levels

end Soulgem
