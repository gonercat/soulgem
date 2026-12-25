module

public import Soulgem.Checker.Blocks.BlkOwn
public import Soulgem.Checker.Blocks.BlkSplits
public import Soulgem.Checker.Blocks.BlkJoin
public import Soulgem.Checker.Blocks.BlkMatch

set_option autoImplicit true

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {D : Set Name} [Stat (theBlocks Φ)] [Need (theBlocks Φ)] [Tabs (theBlocks Φ)] {ps : List Name} {us : List RawLevel} {I q : Nat} {m M : Mem} {G : Ghost}
  {T : Nat → Option Tree} {b : Nat → Nat} {c : Name}

theorem SortedAt.free {Γ : List Tree} {A : Tree} {v : RawLevel} (h : SortedAt (theBlocks Φ) ps us I Γ A v m G) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hc : c ∉ D) :
    c ∉ A.consts Φ := fun hx => hc (hD _ h.2.2 hx)

theorem params_at {i : Nat} (hi : i < b (q + 1)) : (paramsAt T b q)[i]? = some (tmAt T (b (b (q + 2) + 2 * i))) := by
  simp [paramsAt, teleAt, hi]

theorem params_take {i : Nat} (hi : i ≤ b (q + 1)) : (paramsAt T b q).take i = (teleAt T b (b (q + 2)) i).map Prod.fst := by
  rw [paramsAt, teleAt, teleAt, ← List.map_take, ← List.map_take, List.take_range, Nat.min_eq_left hi]

theorem params_length : (paramsAt T b q).length = b (q + 1) := by simp [paramsAt, teleAt]

theorem ParsOk.at_ {f : Nat} {t : Tree} (h : ParsOk (theBlocks Φ) ps us I T b q f t m G) (S : BlockSays (theBlocks Φ) ps us I T b q m G)
    (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hc : c ∉ D) :
    ParsAt (theBlocks Φ) c ps us (paramsAt T b q) t (after t (b (q + 1))) := by
  refine ⟨(List.range (b (q + 1))).map (domOf t), after_doms fun j hj => (h.2 j hj).1, by simp [params_length], fun i E A hE hA => ?_⟩
  obtain ⟨hi, rfl⟩ : i < b (q + 1) ∧ domOf t i = E := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hE
    exact ⟨by simpa using h1, by simpa using h2⟩
  cases hA.symm.trans (params_at hi)
  rcases (h.2 i hi).2 with e | e
  · have := (S.params i (tmAt T (b (b (q + 2) + 2 * i)), lvAt T (b (b (q + 2) + 2 * i + 1))) (by simp [teleAt, hi])).1
    exact ⟨e ▸ this.free hD hc, .inl e⟩
  · refine ⟨e.1.free hD hc, .inr ⟨e.1.1.1, fun j hj => by simpa [teleAt] using e.1.1.2 j hj, lvAt T (b (b (q + 2) + 2 * i + 1)), ?_⟩⟩
    rw [params_take (Nat.le_of_lt hi)]
    exact ⟨(e.1.2.1 hO).2, e.2 hO⟩

theorem ParsOk.exact {t : Tree} (h : ParsOk (theBlocks Φ) ps us I T b q 0 t m G) :
    t = (paramsAt T b q).foldr .pi (after t (b (q + 1))) := by
  have := after_doms (t := t) (k := b (q + 1)) fun j hj => (h.2 j hj).1
  rwa [show (List.range (b (q + 1))).map (domOf t) = paramsAt T b q from List.ext_getElem? fun i => by
    by_cases hi : i < b (q + 1)
    · rw [params_at hi]; simp [hi, h.1 rfl i hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [params_length]; omega)]] at this

theorem record {r : RawBlock} (O : OwnOk (theBlocks Φ) ps us I T b M q m G) (S : BlockSays (theBlocks Φ) ps us I T b q m G)
    (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hc : c ∉ D)
    (R : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    (hn : c = nameOf M (gcAt M (typeRow b (b (q + 4)) 0) 0)) (hps : ps = namesOf M (b q))
    (hG : ∀ s < b (q + 3), ∀ i < ctorCount b (b (q + 4)) s, SplitAt T b M q r s i) : (skelAt T b q).Record Φ c ps us r := by
  have np : r.nparams = b (q + 1) := (rows_params R).2.trans O.first.2
  have pa : (skelAt T b q).params.map Prod.fst = paramsAt T b q := rfl
  have pl : (skelAt T b q).params.length = b (q + 1) := by simp [skelAt, teleAt]
  have own {s : Nat} (hs : s < b (q + 3)) : (skelAt T b q).own[s]? = some (tmAt T (b (b (q + 4) + 16 * s))) := ownAt_get hs
  have ty {s : Nat} {t} (ht : r.types[s]? = some t) : s < b (q + 3) ∧ t = typeOf M (typeRow b (b (q + 4)) s) := by
    have hs : s < b (q + 3) := R.length ▸ (List.getElem?_eq_some_iff.mp ht).1
    exact ⟨hs, by cases ht.symm.trans (R.type_get hs); rfl⟩
  refine ⟨np.trans pl.symm, by simp [R.length, skelAt, ownAt], ⟨typeOf M (typeRow b (b (q + 4)) 0),
    after (typeOf M (typeRow b (b (q + 4)) 0)).type (b (q + 1)), R.type_get R.pos, hn.symm, ?_⟩, fun s t ht => ?_, fun s t ht => ?_, R.owner,
    fun s t i k ht hk => ?_⟩
  · have := (O.type 0 R.pos).2.1
    rw [show b (b (q + 4) + 16 * 0 + 15) = 0 from O.first.1] at this
    exact this.exact
  · obtain ⟨hs, rfl⟩ := ty ht
    obtain ⟨h1, h2, h3⟩ := O.type s hs
    obtain ⟨s1, s2, s3, s4⟩ := S.types s hs
    refine ⟨hps ▸ congrArg (namesOf M) h1, _, h2.at_ S hO hD hc, ?_⟩
    rcases h3 with e | ⟨e1, e2⟩
    · refine ⟨fun hx => s4.free hD hc ?_, .inl ((own hs).trans (congrArg some e.symm))⟩
      rw [s3, Tree.lift_consts]; exact e ▸ hx
    · refine ⟨e2.1.free hD hc, .inr ⟨_, _, _, own hs, (by simp [skelAt, hs]; rfl), e2.1.1.1, fun i hi => ?_, (e2.1.2.1 hO).2, e2.2 hO, fun g l => ?_⟩⟩
      · rw [pl, ← params_length (T := T) (b := b) (q := q)]; exact e2.1.1.2 i hi
      · simpa [teleAt] using e1 g l
  · obtain ⟨hs, rfl⟩ := ty ht
    exact ⟨_, by simp [skelAt, eachCtor, hs]; rfl, by simp [R.ctorsOf hs, ctorCount]⟩
  · obtain ⟨hs, rfl⟩ := ty ht
    rw [R.ctorsOf hs] at hk
    obtain ⟨hi, rfl⟩ : i < ctorCount b (b (q + 4)) s ∧ ctorOf M (ctorRow b (b (q + 4)) s i) = k := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hk
      exact ⟨by simpa using h1, by simpa using h2⟩
    obtain ⟨h1, h2, h3⟩ := O.ctor s hs i hi
    obtain ⟨_, g, g1, g2, _⟩ := hG s hs i hi
    have pr := h3.at_ S hO hD hc
    have hC : DGroup.ctor ⟨(skelAt T b q).own, (skelAt T b q).ctors⟩ s i =
        some (ctorAt T b (b (b (q + 4) + 16 * s + 1)) (b (b (q + 4) + 16 * s + 4) + 16 * i)) := eachCtor_at (ctorAt T b) hs hi
    obtain ⟨_, _, _, _, C⟩ := block_ctor S hC
    refine ⟨hps ▸ congrArg (namesOf M) h1, (pr.rest (np.trans params_length.symm)).symm ▸ pr, _, hC, ?_⟩
    have e : g = tmAt T (b (b (b (q + 4) + 16 * s + 4) + 16 * i + 7)) := by simp [tmAt, g1]
    rw [ctorAt_length, show (skelAt T b q).own.length = b (q + 3) by simp [skelAt, ownAt]]
    have h2 := h2.trans (congrArg (fun x => List.foldr Tree.pi x _) C.target.1)
    rw [← e] at h2
    exact h2 ▸ g2

end Soulgem.R.Blk
