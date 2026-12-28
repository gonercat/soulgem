module

public import Soulgem.Rules.OwnFacts
public import Soulgem.Rules.TAdds
public import Soulgem.Rules.Connect.Reading
public import Soulgem.Rules.Connect.Trans

/-! What a run shows over the worlds of the rules, read as judgements of the rules within the budget. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules (Term Level Ctx)
open Soulgem.Rules
open Inj hiding lev
open Port (tm lv)

variable {Φ : Table} {H : Heights} {V : LeanRules.Env} {M : Nat} {ps : List Name}

/-- The level names `ps` as parameters. -/
def nameLevel (ps : List Name) (u : Name) : Level := if u ∈ ps then .param (ps.idxOf u) else .zero

theorem nameLevel_scoped (u : Name) : (nameLevel ps u).Scoped ps.length := by
  unfold nameLevel; split
  · next h => exact List.idxOf_lt_length_of_mem h
  · trivial

theorem lev_name : ∀ {l : RawLevel}, l.levelsIn ps = true → lev (nameLevel ps) l = lv ps l
  | .zero, _ => rfl
  | .succ _, h => congrArg Level.succ (lev_name h)
  | .max _ _, h | .imax _ _, h => by
    have h := Bool.and_eq_true_iff.1 h
    simp only [lev, lv, lev_name h.1, lev_name h.2]
  | .param u, h => by simp only [lev, lv, nameLevel]; exact ite_eq_left (by simpa [RawLevel.levelsIn] using h)

theorem below_up {t : Tree} {d m : Nat} (h : ∀ i, t.reads (i + 1) → i < d + m) : ∀ i, t.reads i → i < d + 1 + m
  | 0, _ => by omega
  | i + 1, h1 => by have := h i h1; omega

theorem tr_close {σ : List (Nat × Tree)} {v : Nat × Tree → Term} (hv : ∀ (i : Nat) x, σ[i]? = some x → v x = .var i) : ∀ {t : Tree} {d : Nat},
    t.atoms = ∅ → (∀ i, t.reads i → i < d + σ.length) → t.levelsIn ps = true → tr ps.length (nameLevel ps) v d (t.close (atomAt σ) d) = tm ps t := by
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i =>
    intro d _ h _
    simp only [Tree.close]
    split
    · next h1 => simp only [tr, h1, if_true, tm]
    · next h1 =>
      have h2 : i - d < σ.length := by have := h i rfl; omega
      simp only [atomAt, List.getElem?_eq_getElem h2, tr, tm, hv _ _ (List.getElem?_eq_getElem h2), Term.shift]
      simp; omega
  | sort l => intro d _ _ h; exact congrArg Term.sort (lev_name h)
  | const c ls => intro d _ _ h; exact congrArg (Term.const c) (List.map_congr_left fun l hl => lev_name (List.all_eq_true.1 h l hl))
  | app a b h1 h2 =>
    intro d ha hr hl
    have ha := Set.union_empty_iff.1 ha; have hl := Bool.and_eq_true_iff.1 hl
    simp only [Tree.close, tr, tm, h1 ha.1 (fun i h => hr i (.inl h)) hl.1, h2 ha.2 (fun i h => hr i (.inr h)) hl.2]
  | lam a b h1 h2 | pi a b h1 h2 =>
    intro d ha hr hl
    have ha := Set.union_empty_iff.1 ha; have hl := Bool.and_eq_true_iff.1 hl
    simp only [Tree.close, tr, tm, h1 ha.1 (fun i h => hr i (.inl h)) hl.1, h2 (d := d + 1) ha.2 (below_up fun i h => hr i (.inr h)) hl.2]
  | letE a b c h1 h2 h3 =>
    intro d ha hr hl
    have ha := Set.union_empty_iff.1 ha; have ha' := Set.union_empty_iff.1 ha.1
    have hl := Bool.and_eq_true_iff.1 hl; have hl' := Bool.and_eq_true_iff.1 hl.1
    simp only [Tree.close, tr, tm, h1 ha'.1 (fun i h => hr i (.inl h)) hl'.1, h2 ha'.2 (fun i h => hr i (.inr (.inl h))) hl'.2, h3 (d := d + 1) ha.2 (below_up fun i h => hr i (.inr (.inr h))) hl.2]
  | proj S i e h1 => intro d ha hr hl; simp only [Tree.close, tr, tm, h1 ha hr hl]
  | lit l => intro d _ _ _; cases l <;> rfl

/-- The judgements of the rules within the budget of `S`. -/
def within (Φ : Table) (S : Sig) : Judgements Φ where
  sort ps _ Γ t l := J S ps.length (Γ.map (tm ps)).reverse (tm ps t) (tm ps t) (.sort (lv ps l)) ∧ OwnTheory.Within (lv ps l) S.M
  eq ps _ Γ t u := ∃ A, J S ps.length (Γ.map (tm ps)).reverse (tm ps t) (tm ps u) A
  typed ps _ Γ t := ∃ T, J S ps.length (Γ.map (tm ps)).reverse (tm ps t) (tm ps t) T

/-- `w` is the world of the binders `Γ` at the level names themselves. -/
structure IsAt (V : LeanRules.Env) (M : Nat) (ps : List Name) (w : World (own Φ H)) (Γ : List Tree) : Prop where
  env : w.at_.V = V
  budget : w.at_.M = M
  univs : w.at_.n = ps.length
  levels : w.at_.lv = nameLevel ps
  ctx : w.at_.Γ = (Γ.map (tm ps)).reverse
  names : ∀ (i : Nat) x, (binders ps (selfLevels ps) ([]) Γ)[i]? = some x → w.at_.val x = .var i
  vars : ∀ x ∈ binders ps (selfLevels ps) ([]) Γ, w.HasType (.atom x.1 x.2) x.2
  fresh : ∀ x ∈ binders ps (selfLevels ps) ([]) Γ, ∀ y ∈ (Tree.atom x.1 x.2).atoms, y.1 < Γ.length

theorem binders_length {Γ : List Tree} : (binders ps (selfLevels ps) ([]) Γ).length = Γ.length := by rw [binders_vars, vars_length]

variable {w : World (own Φ H)} {Γ : List Tree} {t u A : Tree} {l : RawLevel}

theorem IsAt.tm_val (h : IsAt V M ps w Γ) (ht : Below ps Γ t) : w.tm (val ps Γ t) = tm ps t := by
  show tr w.at_.n w.at_.lv w.at_.val 0 (val ps Γ t) = _
  rw [h.univs, h.levels, val, within_self]
  exact tr_close h.names ht.1 (by rw [Nat.zero_add, binders_length]; exact ht.2.1) ht.2.2

theorem IsAt.judge (h : IsAt V M ps w Γ) {a b T : Term} (hj : J w.at_.E w.at_.n w.at_.Γ a b T) :
    J (TE.sg H M V) ps.length (Γ.map (tm ps)).reverse a b T := by
  have e : w.at_.E = TE.sg H M V := by show TE.sg H w.at_.M w.at_.V = _; rw [h.env, h.budget]
  rwa [e, h.univs, h.ctx] at hj

theorem IsAt.fresh_val (h : IsAt V M ps w Γ) (ht : t.atoms = ∅) : ∀ y ∈ (val ps Γ t).atoms, y.1 < Γ.length := by
  intro y hy
  rw [val, within_self] at hy
  rcases (Tree.atoms_close_iff ..).mp hy with h1 | ⟨i, -, h1⟩
  · rw [ht] at h1; exact h1.elim
  · unfold atomAt at h1
    split at h1
    · next x hx => exact h.fresh x (List.mem_of_getElem? hx) y h1
    · exact h1.elim

theorem IsAt.push (h : IsAt V M ps w Γ) (hA : Below ps Γ A) (hT : w.IsType (val ps Γ A)) : IsAt V M ps (w.push Γ.length (val ps Γ A) hT) (Γ ++ [A]) := by
  have eb : binders ps (selfLevels ps) ([]) (Γ ++ [A]) = (Γ.length, val ps Γ A) :: binders ps (selfLevels ps) ([]) Γ := by
    rw [binders_append]; show (_, _) :: _ = _; rw [binders_length]
  have fr := h.fresh_val hA.1
  have old : ∀ x ∈ binders ps (selfLevels ps) ([]) Γ, (Γ.length, val ps Γ A) ∉ (Tree.atom x.1 x.2).atoms := fun x hx h' => Nat.lt_irrefl _ (h.fresh x hx _ h')
  refine ⟨h.env, h.budget, h.univs, h.levels, ?_, fun i x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · show w.tm (val ps Γ A) :: w.at_.Γ = _
    rw [h.tm_val hA, h.ctx, List.map_append, List.reverse_append]; rfl
  · rw [eb] at hx
    show put1 Γ.length (val ps Γ A) w.at_.val x = _
    cases i with
    | zero => cases hx; exact ite_eq_left rfl
    | succ i =>
      have hx : _ = some x := hx
      rw [put1, ite_eq_right fun e => old x (List.mem_of_getElem? hx) (by rw [e]; exact .inl rfl), h.names i x hx]
      simp [Term.shift]
  · rw [eb] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Judge.Lawful.atom hT
    · exact World.push_has hT (old x hx) (fun h' => old x hx (.inr h')) (h.vars x hx)
  · rw [eb] at hx
    rw [List.length_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hy with hy | hy
      · cases Set.eq_of_mem hy; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fr y hy)
    · exact Nat.lt_succ_of_lt (h.fresh x hx y hy)

/-- **What a run shows over the worlds of our rules holds in the rules, within the budget `M`.** -/
noncomputable def ownReads (steps : TE.Steps H V) (typed : TE.TypedEnv H V) (file : FileOf Φ H V) (floor : H.floor ≤ M) (top : ∀ k ∈ V.consts, H.top k.name ≤ M) {At : World (own Φ H) → Prop} {D D' : Set Name} (sub : D ⊆ D')
    (room : ∀ w : World (own Φ H), w.at_.V = V → w.at_.M = M → w.at_.lv = nameLevel ps → At w) (hD : ∀ a ∈ D, ∃ d ∈ V.consts, Φ.home d.name = a ∧ H d.name + 2 ≤ M) :
    Reads ⟨own Φ H, At⟩ D D' ps (within Φ (TE.sg H M V)) where
  Is := IsAt V M ps
  sub := sub
  start := ⟨⟨⟨V, steps, typed, file, M, floor, top, ps.length, [], trivial, nameLevel ps, nameLevel_scoped, fun _ => .var 0⟩⟩, rfl, rfl, rfl, rfl, rfl,
    fun i x h => by simp [binders] at h, fun x h => by simp [binders] at h, fun x h => by simp [binders] at h⟩
  at_ h := room _ h.env h.budget h.levels
  declares {w Γ} h a ha := by
    show ∃ d ∈ w.at_.V.consts, Φ.home d.name = a ∧ H d.name + 2 ≤ w.at_.M
    rw [h.env, h.budget]; exact hD a ha
  vars h := h.vars
  push h hA hT := h.push hA hT
  sort {w Γ t l} h ht hl hs := by
    have h1 := h.judge hs.1
    have e : w.tm (.sort (l.subst ps (selfLevels ps))) = .sort (lv ps l) := by
      show Term.sort (lev w.at_.lv _) = _
      rw [RawLevel.subst_self, h.levels, lev_name hl]
    rw [h.tm_val ht, e] at h1
    obtain ⟨_, h2⟩ := hs.2
    rw [e] at h2
    exact ⟨h1, h.budget ▸ (h2.sort_inv w.at_.ready.cl w.at_.ctx).2⟩
  eq h ht hu := fun ⟨A, he⟩ => ⟨A, by have := h.judge he; rwa [h.tm_val ht, h.tm_val hu] at this⟩
  typed {w Γ t} h ht hs := by
    obtain ⟨T, h1⟩ := of_typed w.at_.ready w.at_.ctx hs
    exact ⟨T, by have := h.judge h1; rwa [h.tm_val ht] at this⟩

end Soulgem.Conn
