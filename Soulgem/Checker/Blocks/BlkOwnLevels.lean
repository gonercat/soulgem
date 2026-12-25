module

public import Soulgem.Checker.Blocks.BlkRecord
public import Soulgem.Checker.Blocks.BlkConds
public import Soulgem.Checker.Blocks.BlkSelf

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} [Stat (theBlocks Φ)] [Need (theBlocks Φ)] [Tabs (theBlocks Φ)] {ps : List Name} {us : List RawLevel} {I q : Nat} {m M : Mem} {G : Ghost}
  {T : Nat → Option Tree} {b : Nat → Nat}

theorem put_levels {W : Nat → Tree} (hW : ∀ i, (W i).levelsIn ps = true) : ∀ {t : Tree} {d : Nat}, t.levelsIn ps = true → (t.put W d).levelsIn ps = true := by
  intro t
  induction t with
  | bvar i =>
    intro d _
    simp only [Tree.put]
    split
    · rfl
    · rw [Tree.levelsIn_lift]; exact hW _
  | sort | const | lit | atom => exact fun h => h
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 => intro d h; simp only [Tree.levelsIn, Tree.put, Bool.and_eq_true] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  | letE A v e h1 h2 h3 => intro d h; simp only [Tree.levelsIn, Tree.put, Bool.and_eq_true] at h ⊢; exact ⟨⟨h1 h.1.1, h2 h.1.2⟩, h3 h.2⟩
  | proj S i e h1 => intro d h; simp only [Tree.levelsIn, Tree.put] at h ⊢; exact h1 h

theorem levels_own {Ss : List Name} {np : Nat} : ∀ {t : Tree} {d : Nat}, (t.own Ss ps np d).levelsIn ps → t.levelsIn ps := by
  have hit {t : Tree} {d j : Nat} (h : (List.range Ss.length).find? (fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d)) = some j) :
      t.levelsIn ps := by
    rw [show t = _ from of_decide_eq_true (List.find?_some (p := fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d)) h)]
    refine Tree.levelsIn_apps (by simp [Tree.levelsIn, RawLevel.levelsIn]) fun a ha => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    rfl
  intro t
  induction t with
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 =>
    intro d h
    unfold Tree.own at h; split at h
    · next hj => exact hit hj
    · simp only [Tree.levelsIn, Bool.and_eq_true] at h ⊢
      exact ⟨h1 h.1, h2 h.2⟩
  | letE A v c h1 h2 h3 =>
    intro d h
    unfold Tree.own at h; split at h
    · next hj => exact hit hj
    · simp only [Tree.levelsIn, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h1 h.1.1, h2 h.1.2⟩, h3 h.2⟩
  | proj S j e h1 =>
    intro d h
    unfold Tree.own at h; split at h
    · next hj => exact hit hj
    · exact h1 (d := d) h
  | _ =>
    intro d h
    unfold Tree.own at h; split at h
    · next hj => exact hit hj
    · exact h

section
variable (S : BlockSays (theBlocks Φ) ps us I T b q m G) (hL : ∀ t, Sees (theBlocks Φ) m G I t → t.levelsIn ps = true)
include S hL

theorem ParsOk.levels {f : Nat} {t : Tree} (h : ParsOk (theBlocks Φ) ps us I T b q f t m G) (hr : (after t (b (q + 1))).levelsIn ps = true) :
    t.levelsIn ps = true := by
  rw [after_doms fun j hj => (h.2 j hj).1]
  refine Tree.levelsIn_foldr (fun A hA => ?_) hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
  have hj := List.mem_range.mp hj
  rcases (h.2 j hj).2 with e | e
  · rw [e]; exact (params_fine hL S _ (List.mem_of_getElem? (params_at hj))).2
  · exact (e.1.fine hL).2

theorem own_levels {r : RawBlock} (O : OwnOk (theBlocks Φ) ps us I T b M q m G) (hps : ps = namesOf M (b q))
    (R : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    (hG : ∀ s < b (q + 3), ∀ i < ctorCount b (b (q + 4)) s, SplitAt T b M q r s i) :
    ∀ x ∈ r.types.map (·.toConst) ++ r.ctors.map (·.toConst), x.params = ps ∧ x.type.levelsIn ps = true := by
  intro x h0
  rcases List.mem_append.mp h0 with h | h <;> clear h0 <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h <;> clear h
  · rw [R.types] at hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hs := List.mem_range.mp hs
    obtain ⟨h1, h2, h3⟩ := O.type s hs
    have e : (typeOf M (typeRow b (b (q + 4)) s)).params = ps := hps ▸ congrArg (namesOf M) h1
    refine ⟨e, ParsOk.levels S hL h2 ?_⟩
    change (after (treeOf M (gcAt M (typeRow b (b (q + 4)) s) 6)) (b (q + 1))).levelsIn ps = true
    rcases h3 with e | ⟨-, e⟩
    · rw [e]; exact (own_fine hL S hs).2
    · exact (e.1.fine hL).2
  · rw [R.ctors] at hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hs := List.mem_range.mp hs
    have hi := List.mem_range.mp hi
    obtain ⟨h1, h2, h3⟩ := O.ctor s hs i hi
    obtain ⟨_, g, g1, ⟨_, _, g2⟩, _⟩ := hG s hs i hi
    have e : (ctorOf M (ctorRow b (b (q + 4)) s i)).params = ps := hps ▸ congrArg (namesOf M) h1
    rw [e] at g2
    refine ⟨e, ParsOk.levels S hL h3 ?_⟩
    have np : r.nparams = b (q + 1) := (rows_params R).2.trans O.first.2
    have hr : r.rest (ctorOf M (ctorRow b (b (q + 4)) s i)).type = after (treeOf M (gcAt M (ctorRow b (b (q + 4)) s i) 6)) (b (q + 1)) := by
      have hc := cut_pis ((List.range (b (q + 1))).map (domOf (treeOf M (gcAt M (ctorRow b (b (q + 4)) s i) 6)))) (after (treeOf M (gcAt M (ctorRow b (b (q + 4)) s i) 6)) (b (q + 1)))
      rw [← after_doms fun j hj => (h3.2 j hj).1, List.length_map, List.length_range] at hc
      show (((treeOf M _).cut r.nparams).map Prod.snd).getD _ = _
      rw [np, hc]; rfl
    change (after (treeOf M (gcAt M (ctorRow b (b (q + 4)) s i) 6)) (b (q + 1))).levelsIn ps = true
    rw [← hr]
    refine levels_own (Ss := r.types.map (·.name)) (np := r.nparams) (d := r.nparams) ?_
    rw [g2]
    refine put_levels (fun i => by split <;> rfl) ?_
    have eg : g = tmAt T (b (b (b (q + 4) + 16 * s + 4) + 16 * i + 7)) := by simp [tmAt, g1]
    obtain ⟨_, _, _, _, C⟩ := block_ctor S (eachCtor_at (ctorAt T b) hs hi)
    rw [eg, h2]
    exact Tree.levelsIn_foldr (fun A hA => (C.tele.fine hL A hA).2) (C.result.fine hL).2

end

end Soulgem.R.Blk
