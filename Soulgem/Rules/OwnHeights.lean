module

public import Soulgem.Rules.OwnBlocks
public import Soulgem.Judge.Kernel

/-! Heights of the constants of a file: one number per rank bounds the levels at which the constants of that rank are used, and the
height of a constant is the sum of the numbers of all lower ranks. A text whose levels keep to these numbers fits. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

/-- When the parameters are at most `b + 1`, the value of `l` is at most `b + k`. -/
def Low (k : Nat) (l : RawLevel) : Prop := ∀ (b : Nat) (v : Name → Nat), (∀ u, v u ≤ b + 1) → l.at v ≤ b + k

def total (Y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total Y n + Y n

theorem total_mono {Y : Nat → Nat} {i j : Nat} (h : i ≤ j) : total Y i ≤ total Y j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem total_step {Y : Nat → Nat} {i j : Nat} (h : i < j) : total Y i + Y i ≤ total Y j := total_mono (Y := Y) h

/-- The numbers that the heights of a file are made of: the order of the declarations, the bound of a rank, the bound of the sorts. -/
structure Bounds where
  rank : Name → Nat
  Y : Nat → Nat
  s : Nat

namespace Bounds
variable (D : Bounds) (Φ : Table)

def line (c : Name) : Nat := D.s + total D.Y (D.rank c)
def height (a : Name) : Nat := D.line (Φ.home a)
def use (c : Name) (ls : List RawLevel) : Prop := ∀ l ∈ ls, Low (D.Y (D.rank (Φ.home c)) + 1) l
def sort (l : RawLevel) : Prop := Low (D.s + 1) l

/-- The heights, with the budgets that the bounds give. -/
abbrev heights : Heights where
  at_ := D.height Φ
  top a := D.height Φ a + D.Y (D.rank (Φ.home a)) + 2
  floor := D.s + 2
  le a := by omega
  two := Nat.le_add_left _ _

/-- The worlds with room for the declaration `c`: its height fits, and so does what the level names stand for. -/
def At (c : Name) (w : World (own Φ (D.heights Φ))) : Prop :=
  D.line c + 2 ≤ w.at_.M ∧ ∀ u, Within (w.at_.lv u) (w.at_.M + 1 - (D.line c + 2))
end Bounds

section
variable {ps : List Name} {us : List RawLevel} {lv : Lean.Name → Level}

theorem at_subst (v : Name → Nat) (l : RawLevel) : (l.subst ps us).at v = l.at fun u => ((RawLevel.param u).subst ps us).at v := by
  induction l with
  | zero | param => rfl
  | succ a ih => simp only [RawLevel.subst, RawLevel.at, ih]
  | max a b i1 i2 =>
    show Nat.max ((a.subst ps us).at v) ((b.subst ps us).at v) = _
    rw [i1, i2]; rfl
  | imax a b i1 i2 =>
    show (if (b.subst ps us).at v = 0 then 0 else Nat.max ((a.subst ps us).at v) ((b.subst ps us).at v)) = _
    rw [i1, i2]; rfl

theorem params_within {e : Nat} (hP : Params ps us) (h : ∀ u, Within (lv u) e) (u : Name) : Within (lev lv ((RawLevel.param u).subst ps us)) e := by
  intro b v hv
  rw [lev_eval]
  obtain ⟨pn, -, hp⟩ := hP.each
  simp only [RawLevel.subst, List.getD]
  cases hu : us[ps.idxOf u]? with
  | none => exact h u b v hv
  | some l =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    rw [Option.getD_some, hp _ hi]; exact h _ b v hv

theorem low_subst {e k : Nat} (h : ∀ u, Within (lev lv ((RawLevel.param u).subst ps us)) e) (he : 1 ≤ e) {l : RawLevel} (hl : Low k l) (b : Nat) (v : Nat → Nat)
    (hv : ∀ i, v i ≤ b + 1) : (lev lv (l.subst ps us)).eval v + 1 ≤ b + e + k := by
  rw [lev_eval, at_subst]
  have := hl (b + e - 1) (fun u => ((RawLevel.param u).subst ps us).at fun u => (lv u).eval v) fun u => by
    have := h u b v hv
    rw [lev_eval] at this
    exact Nat.le_trans this (by omega)
  omega
end

section
variable {Φ : Table} {H : Heights} (w : World (own Φ H))

/-- A declared constant is typed at the levels that fit. -/
theorem const_fits {c : Name} {ps : List Name} {A : Tree} {us : List RawLevel} (ht : Φ.typeOf c = some (ps, A)) (hl : us.length = ps.length)
    (h : (own Φ H).Declared w.at_ (Φ.home c)) (hf : Fits (H c + 2) w.at_.M (us.map (lev w.at_.lv))) : w.base.IsElem (.const c us) := by
  obtain ⟨k, hk, rfl, -⟩ := has_declared (w := w) h (by rw [ht]; rfl)
  obtain ⟨_, _, h2, h3, -⟩ := w.at_.file.const k hk
  rw [ht] at h2; cases h2
  have R := w.at_.ready
  have hs : ∀ l ∈ us.map (lev w.at_.lv), l.Scoped w.at_.n := fun l hl => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact lev_scoped w.at_.lvs _
  have hl : (us.map (lev w.at_.lv)).length = k.univs := by rw [List.length_map, h3]; exact hl
  have t : J w.at_.E w.at_.n [] _ _ _ := J.cst R.typed.sig hk (R.typed.const _ hk) hl hs hf
  obtain ⟨_, t0⟩ := R.typed.const _ hk
  exact ⟨_, t, _, (J.lv (n := w.at_.n) R.cl R.typed.sig.lev hl hs hs .rfl hf (Γ := []) trivial t0).anywhere R.cl⟩

/-- A term fits when each of its sorts and each use of a constant does. -/
theorem fits_uses {use : Name → List RawLevel → Prop} {sort : RawLevel → Prop} {P : Name → Prop} {ps : List Name} {us : List RawLevel}
    (hs : ∀ l, sort l → w.Room (l.subst ps us))
    (hc : ∀ c ls qs A, use c ls → P (Φ.home c) → Φ.typeOf c = some (qs, A) → ls.length = qs.length → (own Φ H).Declared w.at_ (Φ.home c) →
      w.base.IsElem (.const c (ls.map (·.subst ps us)))) :
    ∀ t : Tree, t.Uses use sort → (∀ l ∈ t.lits, LitTyped (own Φ H) l) → (∀ a ∈ t.consts Φ, P a) → w.Declares (t.consts Φ) → w.Fits (t.instL ps us)
  | .bvar _, _, _, _, _ | .atom _ _, _, _, _, _ => trivial
  | .sort l, h, _, _, _ => hs l h
  | .const c ls, h, _, hp, hd => fun qs A ht hl => hc c ls qs A h (hp _ rfl) ht (by simpa using hl) (hd _ rfl)
  | .lit l, _, hl, _, hd => hl l rfl w.base ⟨fun c hc => Judge.Lawful.base_declared.mpr (hd c hc), fun _ h => h.elim⟩
  | .app f a, h, hl, hp, hd | .lam f a, h, hl, hp, hd | .pi f a, h, hl, hp, hd =>
    ⟨fits_uses hs hc f h.1 (fun l h => hl l (.inl h)) (fun c h => hp c (.inl h)) (fun c h => hd c (.inl h)),
      fits_uses hs hc a h.2 (fun l h => hl l (.inr h)) (fun c h => hp c (.inr h)) (fun c h => hd c (.inr h))⟩
  | .letE A v b, h, hl, hp, hd =>
    ⟨fits_uses hs hc A h.1 (fun l h => hl l (.inl (.inl h))) (fun c h => hp c (.inl (.inl h))) (fun c h => hd c (.inl (.inl h))),
      fits_uses hs hc v h.2.1 (fun l h => hl l (.inl (.inr h))) (fun c h => hp c (.inl (.inr h))) (fun c h => hd c (.inl (.inr h))),
      fits_uses hs hc b h.2.2 (fun l h => hl l (.inr h)) (fun c h => hp c (.inr h)) (fun c h => hd c (.inr h))⟩
  | .proj _ _ e, h, hl, hp, hd => fits_uses hs hc e h hl (fun c h => hp c (.inr h)) (fun c h => hd c (.inr h))
end

/-- A text whose levels keep to the bounds fits in every world with room for its declaration. -/
theorem own_fits (D : Bounds) {Φ : Table} {c : Name} {ps : List Name} {us : List RawLevel} {t : Tree} (hP : Params ps us) (hu : t.Uses (D.use Φ) D.sort)
    (hl : ∀ l ∈ t.lits, LitTyped (own Φ (D.heights Φ)) l) (hr : ∀ a ∈ t.consts Φ, D.rank a < D.rank c) : FitsFact (D.At Φ c) ps us t := by
  intro w ⟨h1, h2⟩ hs
  have hp := params_within hP h2
  have hs : w.Declares (t.consts Φ) := fun a ha => hs.1 a (by rwa [Tree.consts_instL_eq])
  have he : D.s ≤ D.line c := Nat.le_add_right _ _
  refine fits_uses w (P := fun a => D.rank a < D.rank c) (fun l hl b v hv => ?_) (fun a ls qs A hu hr ht hl hd => const_fits w ht (by simpa using hl) hd ?_) t hu hl hr hs
  · have := low_subst hp (by omega) hl b v hv
    show _ + 1 ≤ b + w.at_.M
    omega
  · have h3 : D.height Φ a + D.Y (D.rank (Φ.home a)) ≤ D.line c := by
      have := total_step (Y := D.Y) hr
      simp only [Bounds.height, Bounds.line]; omega
    refine ⟨show D.height Φ a + 2 ≤ w.at_.M by omega, fun l hl b v hv => ?_⟩
    simp only [List.map_map, List.mem_map] at hl
    obtain ⟨l₀, h₀, rfl⟩ := hl
    have := low_subst hp (by omega) (hu l₀ h₀) b v hv
    simp only [Function.comp]; omega

theorem closed_at {l : RawLevel} (h : l.levelsIn ([]) = true) (v w : Name → Nat) : l.at v = l.at w := by
  induction l with
  | zero => rfl
  | param u => simp [RawLevel.levelsIn] at h
  | succ a ih => simp only [RawLevel.at, ih h]
  | max a b i1 i2 | imax a b i1 i2 =>
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h
    simp only [RawLevel.at, i1 h.1, i2 h.2]

theorem closed_low {k : Nat} {l : RawLevel} (h : l.levelsIn ([]) = true) (hl : Low k l) (v : Name → Nat) : l.at v ≤ k := by
  rw [closed_at h v fun _ => 0]; exact Nat.zero_add k ▸ hl 0 (fun _ => 0) fun _ => Nat.zero_le _

theorem uses_closed {use : Name → List RawLevel → Prop} {sort : RawLevel → Prop} : ∀ t : Tree, t.Uses use sort → t.levelsIn ([]) = true →
    t.Uses (fun c ls => use c ls ∧ ∀ l ∈ ls, l.levelsIn ([]) = true) fun l => sort l ∧ l.levelsIn ([]) = true
  | .bvar _, _, _ | .atom _ _, _, _ | .lit _, _, _ => trivial
  | .sort _, h, h' => ⟨h, h'⟩
  | .const _ _, h, h' => ⟨h, List.all_eq_true.1 h'⟩
  | .app f a, h, h' | .lam f a, h, h' | .pi f a, h, h' => have h' := Bool.and_eq_true_iff.1 h'; ⟨uses_closed f h.1 h'.1, uses_closed a h.2 h'.2⟩
  | .letE A v b, h, h' =>
    have h' := Bool.and_eq_true_iff.1 h'; have h1 := Bool.and_eq_true_iff.1 h'.1
    ⟨uses_closed A h.1 h1.1, uses_closed v h.2.1 h1.2, uses_closed b h.2.2 h'.2⟩
  | .proj _ _ e, h, h' => uses_closed e h h'

/-- A text without level parameters whose levels keep to the bounds fits wherever its constants are declared. -/
theorem own_closed (D : Bounds) {Φ : Table} {t : Tree} (h0 : t.levelsIn ([]) = true) (hu : t.Uses (D.use Φ) D.sort)
    (hl : ∀ l ∈ t.lits, LitTyped (own Φ (D.heights Φ)) l) (w : World (own Φ (D.heights Φ))) (hs : w.Sat t) : w.Fits t := by
  have := fits_uses w (P := fun _ => True) (ps := ([])) (us := ([])) (fun l hl b v hv => by
      have h1 := closed_low hl.2 hl.1 fun u => (w.at_.lv u).eval v
      have h2 : D.s + 2 ≤ w.at_.M := w.at_.floor
      rw [RawLevel.subst_nil]
      rw [← lev_eval] at h1
      show (lev w.at_.lv l).eval v + 1 ≤ b + w.at_.M
      omega)
    (fun a ls qs A hu _ ht hl hd => const_fits w ht (by simpa using hl) hd (by
      obtain ⟨k, hk, rfl, -⟩ := has_declared (w := w) hd (by rw [ht]; rfl)
      have h2 : D.height Φ k.name + D.Y (D.rank (Φ.home k.name)) + 2 ≤ w.at_.M := w.at_.top k hk
      refine ⟨by show D.height Φ k.name + 2 ≤ _; omega, fun l hl b v hv => ?_⟩
      simp only [List.map_map, List.mem_map] at hl
      obtain ⟨l₀, h₀, rfl⟩ := hl
      have h1 := closed_low (hu.2 l₀ h₀) (hu.1 l₀ h₀) fun u => (w.at_.lv u).eval v
      rw [← lev_eval] at h1
      simp only [Function.comp, RawLevel.subst_nil]
      show _ ≤ b + (w.at_.M + 1 - (D.height Φ k.name + 2))
      omega)) t (uses_closed t hu h0) hl (fun _ _ => trivial) hs.1
  rwa [Tree.instL_nil] at this

/-- A constant at levels of value 0 is typed in every world that declares it. -/
theorem own_zero {Φ : Table} {H : Heights} (hA : Φ.Proper) {c : Name} {ps : List Name} {A : Tree} {ls : List RawLevel} (ht : Φ.typeOf c = some (ps, A))
    (hl : ls.length = ps.length) (h : ∀ l ∈ ls, LevelEq l .zero) : Always (own Φ H) (.const c ls) (A.instL ps ls) := by
  have hc := own_const (H := H) hA c ps A ls ht
  refine ⟨hc.1, fun w hs => hc.2 w hs ?_⟩
  obtain ⟨k, hk, rfl, -⟩ := has_declared (w := w) (hs.1 _ rfl) (by rw [ht]; rfl)
  obtain ⟨_, _, h2, h3, -⟩ := w.at_.file.const k hk
  rw [ht] at h2; cases h2
  exact const_small w hk (hs.1 _ rfl) (hl.trans h3.symm) fun l hl v => by rw [h l hl v]; exact Nat.zero_le _

end Soulgem.Rules

#print axioms Soulgem.Rules.own_fits
#print axioms Soulgem.Rules.own_closed
#print axioms Soulgem.Rules.own_zero
