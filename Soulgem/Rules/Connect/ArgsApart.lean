module

public import Soulgem.Rules.Connect.Connect

/-! From the test of the arguments of a container to `NotSelfArgs`. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

local infix:50 " ≈L " => Term.EqUpToLevels

variable {Φ : Table} {ps : List Lean.Name}

def shapeOf : Term → Nat
  | .app .. => 0 | .lam .. => 1 | .pi .. => 2 | .var _ => 48 | .sort _ => 49 | .const .. => 50 | .letE .. => 51 | .proj .. => 52
  | .lit (.nat _) => 53 | .lit (.str _) => 54 | .lit (.bytes _) => 55

theorem shape_eqL {t u : Term} (h : t ≈L u) : shapeOf t = shapeOf u := by
  cases t <;> cases u <;> first | rfl | exact h.elim | (cases h; rfl)

theorem shape_tm {t : Tree} (h' : ∀ k A, t ≠ .atom k A) : shapeOf (tm ps t) = t.kindOf := by
  cases t with
  | atom k A => exact absurd rfl (h' k A)
  | lit l => cases l <;> rfl
  | _ => rfl

theorem at_in {f g : Lean.Name → Nat} : ∀ {l : RawLevel}, l.levelsIn ps → (∀ u ∈ ps, f u = g u) → l.at f = l.at g
  | .zero, _, _ => rfl
  | .succ a, h, e => congrArg (· + 1) (at_in (l := a) h e)
  | .max a b, h, e | .imax a b, h, e => by
    have h := Bool.and_eq_true_iff.mp h
    simp only [RawLevel.at, at_in h.1 e, at_in h.2 e]
  | .param u, h, e => e u (by simpa [RawLevel.levelsIn] using h)

theorem level_eq_of {u v : RawLevel} (hu : u.levelsIn ps) (hv : v.levelsIn ps) (e : LevelsEquiv ([lv ps u]) ([lv ps v])) : LevelEq u v := fun f => by
  have h := e fun i => f (ps[i]?.getD .anonymous)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, lv_at] at h
  have k : ∀ x ∈ ps, f x = f (ps[ps.idxOf x]?.getD .anonymous) := fun x hx => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hx), Option.getD_some, List.getElem_idxOf]
  rw [at_in hu k, at_in hv k]; exact h

theorem levelsIn_apps_inv : ∀ {as : List Tree} {f : Tree}, (f.apps as).levelsIn ps → f.levelsIn ps ∧ ∀ a ∈ as, a.levelsIn ps
  | [], _, h => ⟨h, nofun⟩
  | a :: as, f, h => by
    obtain ⟨h1, h2⟩ := levelsIn_apps_inv (as := as) (f := .app f a) h
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1
    exact ⟨h1.1, List.forall_mem_cons.2 ⟨h1.2, h2⟩⟩

theorem level_ne {u v : RawLevel} (hu : u.levelsIn ps) (hv : v.levelsIn ps) (h : ¬ LevelEq u v) : ¬ LevelsEquiv ([lv ps u]) ([lv ps v]) := fun e => h (level_eq_of hu hv e)

theorem _root_.Soulgem.Tree.partAt_levels {t p : Tree} {i d : Nat} (h : t.partAt i = some (p, d)) (ht : t.levelsIn ps) : p.levelsIn ps := by
  cases t <;> simp only [Tree.partAt, Option.some.injEq, reduceCtorEq] at h
  case app | lam | pi => simp only [Tree.levelsIn, Bool.and_eq_true] at ht; split at h <;> cases h; exacts [ht.1, ht.2]
  case letE =>
    simp only [Tree.levelsIn, Bool.and_eq_true] at ht
    split at h
    · cases h; exact ht.1.1
    · split at h <;> cases h; exacts [ht.1.2, ht.2]
  case proj => cases h; exact ht

theorem _root_.Soulgem.Tree.Apart.not_eqL {t u : Tree} (h : t.Other u) : t.levelsIn ps → u.levelsIn ps → ¬ tm ps t ≈L tm ps u := by
  induction h with
  | @part t u t' u' i d d' h1 h2 _ ih =>
    intro ht hu e
    refine ih (Tree.partAt_levels h1 ht) (Tree.partAt_levels h2 hu) ?_
    cases t <;> cases u <;> simp only [Tree.partAt, Option.some.injEq, reduceCtorEq] at h1 h2 <;> try exact e.elim
    case app.app => split at h1 <;> split at h2 <;> first | contradiction | (cases h1; cases h2; first | exact e.1 | exact e.2)
    case lam.lam => split at h1 <;> split at h2 <;> first | contradiction | (cases h1; cases h2; first | exact e.1 | exact e.2)
    case pi.pi => split at h1 <;> split at h2 <;> first | contradiction | (cases h1; cases h2; first | exact e.1 | exact e.2)
    case letE.letE =>
      split at h1
      · next hi => rw [ite_eq_left hi] at h2; cases h1; cases h2; exact e.1
      · next hi =>
        rw [ite_eq_right hi] at h2
        split at h1
        · next hj => rw [ite_eq_left hj] at h2; cases h1; cases h2; exact e.2.1
        · next hj => rw [ite_eq_right hj] at h2; cases h1; cases h2; exact e.2.2
    case proj.proj => cases h1; cases h2; exact e.2.2
  | @kind t u h c =>
    intro _ _ e
    exact h (by rw [← shape_tm (ps := ps) c.left, ← shape_tm (ps := ps) c.right]; exact shape_eqL e)
  | bvar h => exact fun _ _ => h
  | const h => exact fun _ _ e => h e.1
  | @level c c' us us' k u v h1 h2 h =>
    intro ht hu e
    simp only [Tree.levelsIn, List.all_eq_true] at ht hu
    refine level_ne (ht u (List.mem_of_getElem? h1)) (hu v (List.mem_of_getElem? h2)) h fun ν => ?_
    have := congrArg (·[k]?) (e.2 ν)
    simpa [h1, h2] using this
  | sort h => exact fun ht hu e => level_ne ht hu h e
  | nat h => exact fun _ _ e => h (by cases e; rfl)
  | str h => exact fun _ _ e => h (by cases e; rfl)
  | proj h => exact fun _ _ e => h.elim (· e.1) (· e.2.1)

theorem tm_const_inv {n : Lean.Name} {vs : List Level} : ∀ {U : Tree} {as : List Term}, tm ps U = apps (.const n vs) as →
    ∃ us bs, U = (Tree.const n us).apps bs ∧ us.map (lv ps) = vs ∧ bs.map (tm ps) = as := by
  intro U
  induction U with
  | app f a h1 _ =>
    intro as h
    rcases List.eq_nil_or_concat as with rfl | ⟨cs, x, rfl⟩
    · cases h
    · rw [List.concat_eq_append, apps_append] at h
      injection h with h h'
      obtain ⟨us, bs, rfl, h4, h2⟩ := h1 h
      exact ⟨us, bs ++ [a], by rw [Tree.apps_append]; rfl, h4, by rw [List.map_append, h2, List.concat_eq_append, ← h']; rfl⟩
  | const c us =>
    intro as h
    rcases List.eq_nil_or_concat as with rfl | ⟨cs, x, rfl⟩
    · cases h; exact ⟨us, ([]), rfl, rfl, rfl⟩
    · rw [List.concat_eq_append, apps_append] at h; cases h
  | _ =>
    intro as h
    have h' := congrArg (·.spine.1) h
    simp only [spine_apps] at h'
    cases h'

theorem ownPut_levels {Ss : List Lean.Name} {n : Nat} {t : Tree} (h : t.levelsIn ps) : (t.put (ownPut Ss ps n) 0).levelsIn ps := by
  refine Tree.levelsIn_put (fun i => ?_) h 0
  unfold ownPut Tree.ownApp
  split
  · refine Tree.levelsIn_apps (by simp [Tree.levelsIn, RawLevel.levelsIn]) fun a ha => ?_
    simp only [List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha; rfl
  · rfl

variable {D : Set Lean.Name} {c : Lean.Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {Y : Judgements Φ}

theorem notSelf_ok (H : Delivered Y D c r S F Ms Gs) : NotSelfArgs Φ r S := by
  intro J hJ n hn j l u hl hu h
  have en : S.np = r.nparams := (np_eq H).symm
  have get (i : Nat) : (J.params.map fun t => (tm r.params t).instMany (selves r S))[i]? = J.params[i]?.map fun t => tm r.params (t.put (ownPut r.typeNames r.params r.nparams) 0) := by
    rw [List.getElem?_map]; congr 1; funext t; rw [← en]; exact (tm_ownPut H).symm
  rw [get] at hu
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hu
  obtain ⟨vs, as, e, lvE, h2⟩ := eqL_const_inv (eqL_symm h)
  obtain ⟨us', bs, e', rfl, rfl⟩ := tm_const_inv e
  have hlt := (List.getElem?_eq_some_iff.1 hU).1
  have hlen : bs.length = l := by
    have := h2.1
    simp only [List.length_take, List.length_map] at this
    omega
  obtain ⟨h7, h8⟩ := H.facts.instLevels J hJ
  have put : ∀ {t : Tree}, t ∈ J.params → (t.put (ownPut r.typeNames r.params r.nparams) 0).levelsIn r.params := fun ht => ownPut_levels (h7 _ ht)
  have hU' := put (List.mem_of_getElem? hU)
  rw [e'] at hU'
  obtain ⟨hU1, hU2⟩ := levelsIn_apps_inv hU'
  rcases H.notSelf J hJ j U hU n us' bs e' (by omega) hn with ⟨i, a, h4, h5⟩ | h5
  · have hi : i < l := hlen ▸ (List.getElem?_eq_some_iff.1 h4).1
    have hJi : i < J.params.length := by omega
    refine h5.not_eqL (ps := r.params) (hU2 a (List.mem_of_getElem? h4)) ?_ (eqL_symm (h2.2 i _ _ ?_ (by rw [List.getElem?_map, h4]; rfl)))
    · dsimp only
      rw [List.getElem?_eq_getElem hJi, Option.getD_some]; exact put (List.getElem_mem _)
    · have := get i
      rw [List.getElem?_eq_getElem (l := J.params) hJi, Option.map_some] at this
      dsimp only
      rw [List.getElem?_take_of_lt hi, this, List.getElem?_eq_getElem (l := J.params) hJi, Option.getD_some]
  · exact h5.not_eqL (ps := r.params) hU1 (by rw [Tree.levelsIn, List.all_eq_true]; exact h8) (eqL_symm ⟨rfl, lvE⟩)

end Soulgem.Conn
