module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Checker.Blocks.RecRow
public import Soulgem.Theory.Blocks.RecUndo
public import Soulgem.Theory.Blocks.HypOpen
public import Soulgem.Checker.Records.Law

set_option autoImplicit true

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ps : List Name} {us : List RawLevel} {Γ : List Tree}

theorem Params.whole (h : Params ps us) : Whole ps us := by
  classical
  obtain ⟨pn, inj, e⟩ := h.each
  intro ℓ lv
  refine ⟨fun v => if h : ∃ j : Fin ps.length, pn j = v then lv ps[h.choose] else .zero, fun p hp => ?_⟩
  have h1 := List.idxOf_lt_length_iff.mpr hp
  have h2 : ps.idxOf p < us.length := h.length ▸ h1
  have h3 : ∃ j : Fin ps.length, pn j = pn (ps.idxOf p) := ⟨⟨_, h1⟩, rfl⟩
  have h4 : h3.choose = ⟨ps.idxOf p, h1⟩ := Fin.ext (inj h3.choose_spec)
  rw [RawLevel.subst, List.getD, List.getElem?_eq_getElem h2, Option.getD_some, e _ h2]
  simp only [RawLevel.eval, h3, dite_true, h4]
  simp

def Tree.Fine (ps : List Name) (t : Tree) : Prop := t.atoms = ∅ ∧ t.levelsIn ps = true

def entryAt (ps : List Name) (us : List RawLevel) (Γ : List Tree) (d : Nat) (A : Tree) : Nat × Tree :=
  (d, A.within ps us (binders ps us ([]) (Γ.take d)))

theorem binders_vars (Γ : List Tree) : binders ps us ([]) Γ = cxtVars ps us id Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih => rw [binders_snoc, vars_snoc, ih, vars_length]; rfl

theorem atomAt_binders {k i : Nat} (hk : k ≤ Γ.length) (us : List RawLevel) :
    (∃ A, i < k ∧ Γ[k - 1 - i]? = some A ∧ (binders ps us ([]) (Γ.take k))[i]? = some (entryAt ps us Γ (k - 1 - i) A)) ∨
      k ≤ i ∧ (binders ps us ([]) (Γ.take k))[i]? = none := by
  rw [binders_vars]
  have hl : (Γ.take k).length = k := by simp [hk]
  by_cases h : i < k
  · have h1 : k - 1 - i < Γ.length := by omega
    refine .inl ⟨_, h, List.getElem?_eq_getElem h1, ?_⟩
    have := vars_get (ps := ps) (ls := us) (r := id) (Γ.take k) (d := k - 1 - i) (A := Γ[k - 1 - i])
      (by rw [List.getElem?_take_of_lt (by omega)]; exact List.getElem?_eq_getElem h1)
    rw [hl, show k - 1 - (k - 1 - i) = i by omega, List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, entryAt, binders_vars]; rfl
  · exact .inr ⟨by omega, List.getElem?_eq_none (by rw [vars_length, hl]; omega)⟩

namespace Tree

theorem mem_atoms_close {ρ : Nat → Tree} {i : Nat} {x} : ∀ {t : Tree} {d : Nat}, t.reads (d + i) → x ∈ (ρ i).atoms → x ∈ (t.close ρ d).atoms := by
  intro t
  induction t with
  | bvar j =>
    intro d h hx
    cases (show j = d + i from h)
    simp only [close, show ¬ d + i < d by omega, ite_false, Nat.add_sub_cancel_left]; exact hx
  | atom | sort | const | lit => exact fun h => h.elim
  | app f a h1 h2 => exact fun h hx => h.elim (fun h => .inl (h1 h hx)) fun h => .inr (h2 h hx)
  | lam A b h1 h2 | pi A b h1 h2 => exact fun h hx => h.elim (fun h => .inl (h1 h hx)) fun h => .inr (h2 (by rwa [Nat.add_right_comm] at h) hx)
  | letE A v b h1 h2 h3 =>
    exact fun h hx => h.elim (fun h => .inl (.inl (h1 h hx))) fun h => h.elim (fun h => .inl (.inr (h2 h hx))) fun h =>
      .inr (h3 (by rwa [Nat.add_right_comm] at h) hx)
  | proj S j e ih => exact fun h hx => ih h hx

theorem mem_consts_close {ρ : Nat → Tree} {i : Nat} {x} : ∀ {t : Tree} {d : Nat}, t.reads (d + i) → x ∈ (ρ i).consts Φ → x ∈ (t.close ρ d).consts Φ := by
  intro t
  induction t with
  | bvar j =>
    intro d h hx
    cases (show j = d + i from h)
    simp only [close, show ¬ d + i < d by omega, ite_false, Nat.add_sub_cancel_left]; exact hx
  | atom | sort | const | lit => exact fun h => h.elim
  | app f a h1 h2 => exact fun h hx => h.elim (fun h => .inl (h1 h hx)) fun h => .inr (h2 h hx)
  | lam A b h1 h2 | pi A b h1 h2 => exact fun h hx => h.elim (fun h => .inl (h1 h hx)) fun h => .inr (h2 (by rwa [Nat.add_right_comm] at h) hx)
  | letE A v b h1 h2 h3 =>
    exact fun h hx => h.elim (fun h => .inl (.inl (h1 h hx))) fun h => h.elim (fun h => .inl (.inr (h2 h hx))) fun h =>
      .inr (h3 (by rwa [Nat.add_right_comm] at h) hx)
  | proj S j e ih => exact fun h hx => .inr (ih h hx)

theorem consts_close_own {ρ : Nat → Tree} {x} : ∀ {t : Tree} {d : Nat}, x ∈ t.consts Φ → x ∈ (t.close ρ d).consts Φ := by
  intro t
  induction t with
  | bvar j => exact fun h => h.elim
  | atom | sort | const | lit => exact fun h => h
  | app f a h1 h2 => exact fun h => h.elim (fun h => .inl (h1 h)) fun h => .inr (h2 h)
  | lam A b h1 h2 | pi A b h1 h2 => exact fun h => h.elim (fun h => .inl (h1 h)) fun h => .inr (h2 h)
  | letE A v b h1 h2 h3 => exact fun h => h.elim (fun h => h.elim (fun h => .inl (.inl (h1 h))) fun h => .inl (.inr (h2 h))) fun h => .inr (h3 h)
  | proj S j e ih => exact fun h => h.elim .inl fun h => .inr (ih h)

end Tree

theorem go_twin {ζ : Sigs} {ℓ : Nat} {I I' : Interp ζ ℓ} (hl : ∀ l : RawLevel, l.levelsIn ps → (l.subst ps us).eval I'.lv = l.eval I.lv) (hc : I'.const = I.const)
    (hi : I'.lit = I.lit) (hp : I'.proj = I.proj) {ρ ρ' : Nat → Tree} (t : Tree) : ∀ {n d : Nat} (v v' : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)), t.Fine ps →
    (∀ i, (∃ x y : Nat × Tree, ρ i = .atom x.1 x.2 ∧ ρ' i = .atom y.1 y.2 ∧ v' x = v y) ∨ ρ i = .sort .zero ∧ ρ' i = .sort .zero) →
    go I' v' bv ((t.instL ps us).close ρ d) = go I v bv (t.close ρ' d) := by
  induction t with
  | atom k A => exact fun _ _ _ h => absurd h.1 (Set.Nonempty.ne_empty ⟨(k, A), .inl rfl⟩)
  | bvar j =>
    intro n d v v' bv _ h
    simp only [Tree.instL, Tree.close]
    split
    · rfl
    · rcases h (j - d) with ⟨x, y, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact h3
      · rw [h1, h2]; rfl
  | sort l => intro n d v v' bv h _; simp only [Tree.instL, Tree.close, go, hl l h.2]
  | const c ls =>
    intro n d v v' bv h _
    have h := h.2
    simp only [Tree.levelsIn, List.all_eq_true] at h
    simp only [Tree.instL, Tree.close, go, hc, List.map_map]
    exact congrArg (fun x => (I.const c x).map (·.wkClosed)) (List.map_congr_left fun l hm => hl l (h l hm))
  | lit l => intro n d v v' bv _ _; simp only [Tree.instL, Tree.close, go, hi]
  | app f a h1 h2 =>
    intro n d v v' bv h hv
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp h.1
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    simp only [Tree.instL, Tree.close, go, h1 v v' bv ⟨a1, h'.1⟩ hv, h2 v v' bv ⟨a2, h'.2⟩ hv]
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro n d v v' bv h hv
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp h.1
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    simp only [Tree.instL, Tree.close, go, h1 v v' bv ⟨a1, h'.1⟩ hv]
    rw [h2 v.up v'.up (upBv bv) ⟨a2, h'.2⟩ fun i => (hv i).imp_left fun ⟨x, y, e1, e2, e3⟩ => ⟨x, y, e1, e2, congrArg (Option.map Expr.wk) e3⟩]
  | letE A a b h1 h2 h3 =>
    intro n d v v' bv h hv
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp h.1
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    simp only [Tree.instL, Tree.close, go, h1 v v' bv ⟨a1, h'.1.1⟩ hv, h2 v v' bv ⟨a2, h'.1.2⟩ hv]
    rw [h3 v.up v'.up (upBv bv) ⟨a3, h'.2⟩ fun i => (hv i).imp_left fun ⟨x, y, e1, e2, e3⟩ => ⟨x, y, e1, e2, congrArg (Option.map Expr.wk) e3⟩]
  | proj S i e ih => intro n d v v' bv h hv; simp only [Tree.instL, Tree.close, go, hp, ih v v' bv h hv]

section
variable (hΓ : ∀ A ∈ Γ, A.Fine ps) {k : Nat} (hk : k ≤ Γ.length) {t u : Tree}

def World.twin (w : World B) (ps : List Name) (Γ : List Tree) (lv : Name → Level w.ℓ) : World B :=
  { w with lv := lv, val := fun x => match Γ[x.1]? with | some A => w.val (entryAt ps (selfLevels ps) Γ x.1 A) | none => none }

theorem within_self (σ : List (Nat × Tree)) : t.within ps (selfLevels ps) σ = t.close (atomAt σ) 0 := by rw [Tree.within, Tree.instL_self]

include hk

theorem World.tr_twin (w : World B) {lv : Name → Level w.ℓ} (hl : ∀ p ∈ ps, ((RawLevel.param p).subst ps us).eval lv = w.lv p) (ht : t.Fine ps) :
    (w.twin ps Γ lv).tr (t.within ps us (binders ps us ([]) (Γ.take k))) = w.tr (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))) := by
  rw [within_self]
  refine go_twin (I := interp B w.env w.place w.lv) (I' := interp B w.env w.place lv) (fun l h => RawLevel.eval_whole hl h) rfl rfl rfl t _ _ _ ht fun i => ?_
  rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h2', h3'⟩ | ⟨h1', _⟩
    · cases h2.symm.trans h2'
      refine .inl ⟨_, _, by rw [atomAt, h3], by rw [atomAt, h3'], ?_⟩
      simp [World.twin, entryAt, h2]
    · omega
  · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', h1', _⟩ | ⟨_, h2'⟩
    · omega
    · exact .inr ⟨by rw [atomAt, h2], by rw [atomAt, h2']⟩

include hΓ

theorem atoms_twin (ht : t.Fine ps) {x} (hx : x ∈ (t.within ps us (binders ps us ([]) (Γ.take k))).atoms) :
    ∃ d A, d < k ∧ Γ[d]? = some A ∧ x = entryAt ps us Γ d A ∧
      entryAt ps (selfLevels ps) Γ d A ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).atoms := by
  induction k using Nat.strongRecOn generalizing t x with
  | _ k ih =>
    rcases Tree.close_atoms _ _ hx with h | ⟨i, h1, h2⟩
    · rw [Tree.atoms_instL _ _ _ ht.1] at h; exact h.elim
    · rw [Nat.zero_add, Tree.reads_instL] at h1
      have up {y} (hy : y ∈ (atomAt (binders ps (selfLevels ps) ([]) (Γ.take k)) i).atoms) :
          y ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).atoms := by
        rw [within_self]; exact Tree.mem_atoms_close (by rwa [Nat.zero_add]) hy
      rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h3, h4, h5⟩ | ⟨_, h5⟩
      · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h4', h5'⟩ | ⟨h1', _⟩
        · cases h4.symm.trans h4'
          rw [atomAt, h5] at h2
          rw [atomAt, h5'] at up
          rcases h2 with h2 | h2
          · exact ⟨_, A, by omega, h4, h2, up (.inl rfl)⟩
          · obtain ⟨d, D, e1, e2, e3, e4⟩ := ih (k - 1 - i) (by omega) (by omega) (hΓ A (List.mem_of_getElem? h4)) h2
            exact ⟨d, D, by omega, e2, e3, up (.inr e4)⟩
        · omega
      · rw [atomAt, h5] at h2; exact h2.elim

theorem consts_twin (ht : t.Fine ps) {x} (hx : x ∈ (t.within ps us (binders ps us ([]) (Γ.take k))).consts Φ) :
    x ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).consts Φ := by
  induction k using Nat.strongRecOn generalizing t x with
  | _ k ih =>
    rw [within_self]
    rcases Tree.close_consts _ _ hx with h | ⟨i, h1, h2⟩
    · rw [Tree.consts_instL _ _ _ _ ht.1] at h; exact Tree.consts_close_own h
    · rw [Nat.zero_add, Tree.reads_instL] at h1
      refine Tree.mem_consts_close (i := i) (by rwa [Nat.zero_add]) ?_
      rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h3, h4, h5⟩ | ⟨_, h5⟩
      · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h4', h5'⟩ | ⟨h1', _⟩
        · cases h4.symm.trans h4'
          rw [atomAt, h5] at h2
          rw [atomAt, h5']
          exact ih (k - 1 - i) (by omega) (by omega) (hΓ A (List.mem_of_getElem? h4)) h2
        · omega
      · rw [atomAt, h5] at h2; exact h2.elim

theorem World.sat_twin {w : World B} {lv : Name → Level w.ℓ} (hl : ∀ p ∈ ps, ((RawLevel.param p).subst ps us).eval lv = w.lv p) (ht : t.Fine ps)
    (h : w.Sat (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k)))) :
    (w.twin ps Γ lv).Sat (t.within ps us (binders ps us ([]) (Γ.take k))) := by
  refine ⟨fun c hc => h.1 c (consts_twin hΓ hk ht hc), fun x hx => ?_⟩
  obtain ⟨d, A, h1, h2, rfl, h3⟩ := atoms_twin hΓ hk ht hx
  obtain ⟨t', A', e1, e2, e3⟩ := h.2 _ h3
  refine ⟨t', A', ?_, (World.tr_twin (by omega) w hl (hΓ A (List.mem_of_getElem? h2))).trans e2, e3⟩
  exact Eq.trans (by simp [World.twin, World.tr, go, entryAt, h2]) e1

end

section
variable (W : Whole ps us) (hΓ : ∀ A ∈ Γ, A.Fine ps) {t u : Tree}
include W hΓ

theorem SortIn.self {l : RawLevel} (ht : t.Fine ps) (hl : l.levelsIn ps) (h : SortIn B ps us Γ t l) : SortIn B ps (selfLevels ps) Γ t l := by
  refine ⟨⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩, fun w hs => ?_⟩
  obtain ⟨lv, h1⟩ := W w.lv
  have h2 := World.sat_twin (k := Γ.length) hΓ (Nat.le_refl _) h1 ht (by rwa [List.take_length])
  have h3 := World.tr_twin (k := Γ.length) (Nat.le_refl _) w h1 ht
  rw [List.take_length] at h2 h3
  obtain ⟨t', A', e1, e2, e3⟩ := h.2 _ h2
  refine ⟨t', A', h3.symm.trans e1, Eq.trans ?_ e2, e3⟩
  exact congrArg some (congrArg Expr.sort ((congrArg (·.eval w.lv) (RawLevel.subst_self ps l)).trans (RawLevel.eval_whole h1 hl).symm))

theorem EqIn.self (ht : t.Fine ps) (hu : u.Fine ps) (h : EqIn B ps us Γ t u) : EqIn B ps (selfLevels ps) Γ t u := by
  intro w s1 s2 a b A C e1 e2
  obtain ⟨lv, h1⟩ := W w.lv
  have h2 := World.sat_twin (k := Γ.length) hΓ (Nat.le_refl _) h1 ht (by rwa [List.take_length])
  have h3 := World.tr_twin (k := Γ.length) (Nat.le_refl _) w h1 ht
  have h4 := World.sat_twin (k := Γ.length) hΓ (Nat.le_refl _) h1 hu (by rwa [List.take_length])
  have h5 := World.tr_twin (k := Γ.length) (Nat.le_refl _) w h1 hu
  rw [List.take_length] at h2 h3 h4 h5
  exact h _ h2 h4 a b A C (h3.trans e1) (h5.trans e2)

theorem TypedIn.self (ht : t.Fine ps) (h : TypedIn B ps us Γ t) : TypedIn B ps (selfLevels ps) Γ t := by
  intro w hs
  obtain ⟨lv, h1⟩ := W w.lv
  have h2 := World.sat_twin (k := Γ.length) hΓ (Nat.le_refl _) h1 ht (by rwa [List.take_length])
  have h3 := World.tr_twin (k := Γ.length) (Nat.le_refl _) w h1 ht
  rw [List.take_length] at h2 h3
  obtain ⟨t', A', e1, e2⟩ := h _ h2
  exact ⟨t', A', h3.symm.trans e1, e2⟩

end

end Soulgem
