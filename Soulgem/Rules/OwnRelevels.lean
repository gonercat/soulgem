module

public import Soulgem.Rules.OwnKernel
public import Soulgem.Checker.Blocks.SelfNames
public import Soulgem.Checker.Blocks.BlkFact

/-! What holds over the worlds of the rules at levels that stand for the level names holds at the names themselves. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level Ctx LevelsEquiv)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

variable {Φ : Table} {H : Heights} {ps : List Name} {us : List RawLevel} {Γ : List Tree}

/-- Levels for the names behind `us` that give `ps` what `lv` gives. -/
theorem names_to (h : Params ps us) (lv : Lean.Name → Level) : ∃ lv' : Lean.Name → Level, (∀ u, lv' u = .zero ∨ ∃ p, lv' u = lv p) ∧
    ∀ l : RawLevel, l.levelsIn ps = true → LevelsEquiv ([lev lv' (l.subst ps us)]) ([lev lv l]) := by
  classical
  obtain ⟨pn, inj, e⟩ := h.each
  let lv' : Lean.Name → Level := fun u => if h : ∃ j : Fin ps.length, pn j = u then lv ps[h.choose] else .zero
  have hp (j : Nat) (hj : j < ps.length) : lv' (pn j) = lv ps[j] := by
    have h : ∃ i : Fin ps.length, pn i = pn j := ⟨⟨j, hj⟩, rfl⟩
    have h1 : h.choose = ⟨j, hj⟩ := Fin.ext (inj h.choose_spec)
    simp only [lv', dite_eq_left h, h1]; rfl
  refine ⟨lv', fun u => ?_, fun l hl => equiv_of fun v => ?_⟩
  · dsimp only [lv']; split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · rw [lev_eval, lev_eval, at_subst]
    induction l with
    | zero => rfl
    | succ a ih => exact congrArg (· + 1) (ih hl)
    | max a b h1 h2 | imax a b h1 h2 =>
      simp only [RawLevel.levelsIn, Bool.and_eq_true] at hl
      simp only [RawLevel.at] at h1 h2 ⊢; rw [h1 hl.1, h2 hl.2]
    | param u =>
      have h1 : ps.idxOf u < ps.length := List.idxOf_lt_length_iff.2 (by simpa [RawLevel.levelsIn] using hl)
      have h2 : ps.idxOf u < us.length := h.length ▸ h1
      simp only [RawLevel.at, RawLevel.subst, List.getD, List.getElem?_eq_getElem h2, Option.getD_some]
      rw [e _ h2 _]; simp only [RawLevel.at, hp _ h1, List.getElem_idxOf]

/-- Equal up to levels, and both with levels in range. -/
structure Twin (n : Nat) (t u : Term) : Prop where
  eq : t.EqUpToLevels u
  left : LScoped n t
  right : LScoped n u

/-- A term without open variables, closed by two lists of the same open variables, at levels that agree. -/
theorem tr_twin {n : Nat} {lv lv' : Lean.Name → Level} {v v' : Nat × Tree → Term} {ρ ρ' : Nat → Tree} (hs : ∀ u, (lv u).Scoped n) (hs' : ∀ u, (lv' u).Scoped n)
    (hl : ∀ l : RawLevel, l.levelsIn ps = true → LevelsEquiv ([lev lv' (l.subst ps us)]) ([lev lv l])) (t : Tree) : ∀ {d : Nat}, t.Fine ps →
    (∀ i, t.reads (d + i) → (∃ x y : Nat × Tree, ρ i = .atom x.1 x.2 ∧ ρ' i = .atom y.1 y.2 ∧ v' x = v y ∧ LScoped n (v y)) ∨ ρ i = .sort .zero ∧ ρ' i = .sort .zero) →
    Twin n (tr n lv' v' d ((t.instL ps us).close ρ d)) (tr n lv v d (t.close ρ' d)) := by
  induction t with
  | atom k A => exact fun h => absurd h.1 (Set.Nonempty.ne_empty ⟨(k, A), .inl rfl⟩)
  | bvar j =>
    intro d _ h
    by_cases hj : j < d
    · simp only [Tree.instL, Tree.close, hj, ite_true, tr]; exact ⟨rfl, trivial, trivial⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = d + i := ⟨j - d, by omega⟩
      simp only [Tree.instL, Tree.close, hj, ite_false, Nat.add_sub_cancel_left]
      rcases h i rfl with ⟨x, y, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp only [tr, h3]; exact ⟨LeanRules.Term.eqUp_refl, All.shift h4, All.shift h4⟩
      · rw [h1, h2]; exact ⟨fun _ => rfl, trivial, trivial⟩
  | sort l => exact fun h _ => ⟨hl l h.2, lev_scoped hs' _, lev_scoped hs _⟩
  | const c ls =>
    intro d h _
    have h := List.all_eq_true.mp h.2
    refine ⟨⟨rfl, fun v => ?_⟩, fun l hm => ?_, fun l hm => ?_⟩
    · simp only [List.map_map]; exact List.map_congr_left fun l hm => eval_of (hl l (h l hm)) v
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hm; exact lev_scoped hs' _
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hm; exact lev_scoped hs _
  | lit => exact fun _ _ => ⟨LeanRules.Term.eqUp_refl, trivial, trivial⟩
  | app a b h1 h2 =>
    intro d h hv
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp h.1
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    have i1 := h1 ⟨a1, h'.1⟩ fun i hi => hv i (.inl hi)
    have i2 := h2 ⟨a2, h'.2⟩ fun i hi => hv i (.inr hi)
    exact ⟨⟨i1.eq, i2.eq⟩, ⟨i1.left, i2.left⟩, i1.right, i2.right⟩
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro d h hv
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp h.1
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    have i1 := h1 ⟨a1, h'.1⟩ fun i hi => hv i (.inl hi)
    have i2 := h2 ⟨a2, h'.2⟩ fun i hi => hv i (.inr (by rwa [Nat.add_right_comm] at hi))
    exact ⟨⟨i1.eq, i2.eq⟩, ⟨i1.left, i2.left⟩, i1.right, i2.right⟩
  | letE A a b h1 h2 h3 =>
    intro d h hv
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp h.1
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    have h' := h.2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h'
    have i1 := h1 ⟨a1, h'.1.1⟩ fun i hi => hv i (.inl hi)
    have i2 := h2 ⟨a2, h'.1.2⟩ fun i hi => hv i (.inr (.inl hi))
    have i3 := h3 ⟨a3, h'.2⟩ fun i hi => hv i (.inr (.inr (by rwa [Nat.add_right_comm] at hi)))
    exact ⟨⟨i1.eq, i2.eq, i3.eq⟩, ⟨i1.left, i2.left, i3.left⟩, i1.right, i2.right, i3.right⟩
  | proj S i e ih => intro d h hv; have i1 := ih h hv; exact ⟨⟨rfl, rfl, i1.eq⟩, ⟨trivial, i1.left⟩, ⟨trivial, i1.right⟩⟩

theorem consts_entry {t : Tree} {x : Nat × Tree} (h : x ∈ t.atoms) : x.2.consts Φ ⊆ t.consts Φ := by
  induction t with
  | atom k A ih => rcases h with h | h; · cases Set.eq_of_mem h; exact fun _ h => h
                   · exact ih h
  | bvar | sort | const | lit => exact h.elim
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 => exact fun c hc => h.elim (fun h => .inl (h1 h hc)) fun h => .inr (h2 h hc)
  | letE a b c h1 h2 h3 => exact fun c hc => h.elim (fun h => h.elim (fun h => .inl (.inl (h1 h hc))) fun h => .inl (.inr (h2 h hc))) fun h => .inr (h3 h hc)
  | proj S i e ih => exact fun c hc => .inr (ih h hc)

/-- The type of an open variable of a term is as well placed as the term. -/
theorem _root_.Soulgem.World.Sat.entry {w : World (own Φ H)} {t : Tree} (hS : w.Sat t) {x : Nat × Tree} (h : x ∈ t.atoms) : w.Sat x.2 :=
  ⟨fun c hc => hS.1 c (consts_entry h hc), fun y hy => hS.2 y (Tree.atoms_trans h hy)⟩

section
variable (w : World (own Φ H)) (lv' : Lean.Name → Level) (hs' : ∀ u, (lv' u).Scoped w.at_.n)

/-- The world `w` with the levels `lv'`, its open variables renamed. -/
def twin (ps : List Name) (Γ : List Tree) : World (own Φ H) :=
  ⟨{ w.at_ with lv := lv', lvs := hs', val := fun x => match Γ[x.1]? with | some A => w.at_.val (entryAt ps (selfLevels ps) Γ x.1 A) | none => .sort .zero }⟩

variable (hl : ∀ l : RawLevel, l.levelsIn ps = true → LevelsEquiv ([lev lv' (l.subst ps us)]) ([lev w.at_.lv l]))
include hl

theorem twin_tm {k : Nat} (hk : k ≤ Γ.length) {t : Tree} (ht : t.Fine ps) (hS : w.Sat (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k)))) :
    Twin w.at_.n ((twin w lv' hs' ps Γ).tm (t.within ps us (binders ps us ([]) (Γ.take k)))) (w.tm (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k)))) := by
  have hS' := hS
  rw [within_self] at hS ⊢
  refine tr_twin w.at_.lvs hs' hl t ht fun i hi => ?_
  rw [Nat.zero_add] at hi
  rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h2', h3'⟩ | ⟨h1', _⟩
    · cases h2.symm.trans h2'
      refine .inl ⟨_, _, by rw [atomAt, h3], by rw [atomAt, h3'], by simp [twin, entryAt, h2], ?_⟩
      have h4 := R.Blk.sat_atomAt hS' hi
      rw [atomAt, h3'] at h4
      have h5 := (h4.2 _ (.inl rfl)).1.levels.1
      rwa [show w.tm (.atom _ _) = _ from LeanRules.Term.shift_zero] at h5
    · omega
  · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', h1', _⟩ | ⟨_, h2'⟩
    · omega
    · exact .inr ⟨by rw [atomAt, h2], by rw [atomAt, h2']⟩

omit hl in
theorem In.twin {x x' A A' : Term} {E : Sig} {n : Nat} {Δ : Ctx} {Con : TyD → Prop} (R : TE.Ready E Con) (hΔ : CtxOK E n Δ) (h : In E n Δ x A) (hx : x.EqUpToLevels x') (hA : A.EqUpToLevels A')
    (lx : LScoped n x') (lA : LScoped n A') : In E n Δ x' A' := by
  obtain ⟨l, h2⟩ := h.2
  have h3 := (h2.gen R hΔ).levels R hΔ hA lA
  have h4 := self_right R hΔ ((h.1.gen R hΔ).levels R hΔ hx lx)
  exact ⟨h4.conv h3, _, self_right R hΔ h3⟩

theorem twin_sat (hΓ : ∀ A ∈ Γ, A.Fine ps) {k : Nat} (hk : k ≤ Γ.length) {t : Tree} (ht : t.Fine ps) (hS : w.Sat (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k)))) :
    (twin w lv' hs' ps Γ).Sat (t.within ps us (binders ps us ([]) (Γ.take k))) := by
  refine ⟨fun c hc => hS.1 c (consts_twin hΓ hk ht hc), fun x hx => ?_⟩
  obtain ⟨d, A, h1, h2, rfl, h3⟩ := atoms_twin hΓ hk ht hx
  have h4 := hS.2 _ h3
  have h5 : w.Sat (A.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take d))) := hS.entry h3
  have T := twin_tm w lv' hs' hl (by omega : d ≤ Γ.length) (hΓ A (List.mem_of_getElem? h2)) h5
  have e : (twin w lv' hs' ps Γ).tm (.atom (entryAt ps us Γ d A).1 (entryAt ps us Γ d A).2) = w.tm (.atom (entryAt ps (selfLevels ps) Γ d A).1 (entryAt ps (selfLevels ps) Γ d A).2) := by
    show Term.shift _ _ _ = Term.shift _ _ _
    simp [twin, entryAt, h2]
  show In w.at_.E w.at_.n w.at_.Γ _ _
  rw [e]
  exact In.twin w.at_.ready w.at_.ctx h4 LeanRules.Term.eqUp_refl ((Conn.eqL_symm T.eq)) h4.1.levels.1 T.left
end

theorem within_twin (D : Bounds) {c : Lean.Name} {w : World (own Φ (D.heights Φ))} (hw : D.At Φ c w) {lv' : Lean.Name → Level} {hs'} (h : ∀ u, lv' u = .zero ∨ ∃ p, lv' u = w.at_.lv p) : D.At Φ c (twin w lv' hs' ps Γ) :=
  ⟨hw.1, fun u => by
    show Within (lv' u) _
    rcases h u with h | ⟨p, h⟩ <;> rw [h]
    · exact fun _ _ _ => Nat.zero_le _
    · exact hw.2 p⟩

theorem own_relevels (D : Bounds) (c : Lean.Name) : Relevels (⟨own Φ (D.heights Φ), D.At Φ c⟩ : Worlds Φ) := by
  have go {ps us Γ} (W : Params ps us) (hΓ : ∀ A ∈ Γ, A.Fine ps) (w : World (own Φ (D.heights Φ))) (hw : D.At Φ c w) : ∃ (w' : World (own Φ (D.heights Φ))), D.At Φ c w' ∧ w'.at_.E = w.at_.E ∧ w'.at_.n = w.at_.n ∧ w'.at_.Γ = w.at_.Γ ∧
      (∀ l : RawLevel, l.levelsIn ps = true → LevelsEquiv ([lev w'.at_.lv (l.subst ps us)]) ([lev w.at_.lv l])) ∧
      ∀ t : Tree, t.Fine ps → w.Sat (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) Γ)) → w'.Sat (t.within ps us (binders ps us ([]) Γ)) ∧
        Twin w.at_.n (w'.tm (t.within ps us (binders ps us ([]) Γ))) (w.tm (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) Γ))) := by
    obtain ⟨lv', h1, h2⟩ := names_to W w.at_.lv
    have hs' : ∀ u, (lv' u).Scoped w.at_.n := fun u => by
      rcases h1 u with h | ⟨p, h⟩ <;> rw [h]
      · trivial
      · exact w.at_.lvs p
    refine ⟨twin w lv' hs' ps Γ, within_twin D hw h1, rfl, rfl, rfl, h2, fun t ht hS => ?_⟩
    have a := twin_sat w lv' hs' h2 hΓ (Nat.le_refl _) ht (by rwa [List.take_length])
    have b := twin_tm (Γ := Γ) w lv' hs' h2 (Nat.le_refl _) ht (by rwa [List.take_length])
    rw [List.take_length] at a b
    exact ⟨a, b⟩
  constructor
  · intro ps us Γ t l W hΓ ht hl h
    refine ⟨⟨ht.2, hl⟩, fun w hw hS => ?_⟩
    obtain ⟨w', hw', e1, e2, e3, h2, h3⟩ := go W hΓ w hw
    obtain ⟨a, b⟩ := h3 t ht hS
    have h4 : In w'.at_.E w'.at_.n w'.at_.Γ _ _ := h.2 w' hw' a
    rw [e1, e2, e3] at h4
    refine In.twin w.at_.ready w.at_.ctx h4 b.eq ?_ b.right (lev_scoped w.at_.lvs _)
    rw [RawLevel.subst_self]; exact h2 l hl
  · intro ps us Γ t u W hΓ ht hu h w hw ⟨s1, t1⟩ ⟨s2, t2⟩
    obtain ⟨w', hw', e1, e2, e3, h2, h3⟩ := go W hΓ w hw
    obtain ⟨a, b⟩ := h3 t ht s1
    obtain ⟨a', b'⟩ := h3 u hu s2
    have ty {x y : Term} (hx : Twin w.at_.n x y) (h : w.Typed y) : w'.Typed x := by
      obtain ⟨T, h⟩ := of_typed w.at_.ready w.at_.ctx h
      have := typed_of w.at_.ready w.at_.ctx (self_right w.at_.ready w.at_.ctx ((h.gen w.at_.ready w.at_.ctx).levels w.at_.ready w.at_.ctx (Conn.eqL_symm hx.eq) hx.left))
      show (∃ T, In w'.at_.E w'.at_.n w'.at_.Γ _ T) ∨ IsTy w'.at_.E w'.at_.n w'.at_.Γ _
      rw [e1, e2, e3]; exact this
    obtain ⟨A, h4⟩ : ∃ A, J w'.at_.E w'.at_.n w'.at_.Γ _ _ A := h w' hw' ⟨a, ty b t1⟩ ⟨a', ty b' t2⟩
    rw [e1, e2, e3] at h4
    have R := w.at_.ready; have hc := w.at_.ctx
    have q {x y : Term} (hx : Twin w.at_.n x y) (h : J w.at_.E w.at_.n w.at_.Γ x x A) : J w.at_.E w.at_.n w.at_.Γ x y A := (h.gen R hc).levels R hc hx.eq hx.right
    exact ⟨A, .trans (swap R hc (q b (self_left R hc h4))) (.trans h4 (q b' (self_right R hc h4)))⟩
  · intro ps us Γ t W hΓ ht h
    refine ⟨ht.2, fun w hw hS => ?_⟩
    obtain ⟨w', hw', e1, e2, e3, h2, h3⟩ := go W hΓ w hw
    obtain ⟨a, b⟩ := h3 t ht hS
    obtain ⟨T, h4⟩ := of_typed w'.at_.ready w'.at_.ctx (h.2 w' hw' a)
    rw [e1, e2, e3] at h4
    exact typed_of w.at_.ready w.at_.ctx (self_right w.at_.ready w.at_.ctx ((h4.gen w.at_.ready w.at_.ctx).levels w.at_.ready w.at_.ctx b.eq b.right))

end Soulgem.Rules
