module

public import Soulgem.Checker.Blocks.FlatShown
public import Soulgem.Checker.Blocks.BlkBlock

@[expose] public section

namespace Soulgem

open Metalean

def nUp (k : Nat) (N : Nat → Prop) (i : Nat) : Prop := k ≤ i ∧ N (i - k)

theorem nUp_zero (N : Nat → Prop) : nUp 0 N = N := funext fun i => by simp [nUp]

theorem upVars_nUp (k : Nat) (N : Nat → Prop) : upVars (nUp k N) = nUp (k + 1) N := funext fun i => by
  cases i with
  | zero => simp [upVars, nUp]
  | succ i => simp [upVars, nUp]

theorem Tree.ShownCtor.of_fields {Φ : Table} {N : Nat → Prop} {i : Nat} {as fs : List Tree} (hi : N i) (ha : ∀ a ∈ as, a.Free (nUp fs.length N))
    (h : ∀ (f : Nat) A, fs[f]? = some A → A.Shown Φ (nUp f N)) : (fs.foldr .pi ((Tree.bvar (fs.length + i)).apps as)).ShownCtor Φ N := by
  have key : ∀ (gs hs : List Tree), fs = hs ++ gs → (gs.foldr .pi ((Tree.bvar (fs.length + i)).apps as)).ShownCtor Φ (nUp hs.length N) := fun gs => by
    induction gs with
    | nil =>
      intro hs e
      have e : fs = hs := by simpa using e
      subst e
      exact .result ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩ ha
    | cons A gs ih =>
      intro hs e
      refine .field (h _ _ (by rw [e]; simp)) ?_
      rw [upVars_nUp]
      have := ih (hs ++ [A]) (by simpa using e)
      simpa using this
  simpa [nUp_zero] using key fs ([]) rfl

namespace R.Blk

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {ps : List Name} {us : List RawLevel} {I : Nat} {T : Nat → Option Tree} {b : Nat → Nat} {q : Nat} {m : Mem} {G : Ghost}
  {Γ : List Tree} {t : Tree} {place : Nat → Nat → Prop}

theorem FormSays.shown {ns w r f a k : Nat} (h : FormSays B ps us I T b q place w r f Γ t m G) (ht : t = tmAt T a) (n0 : b (q + 6) = 0) (hk : ns + k ≤ Γ.length)
    (codes : ∀ i, k ≤ i → i < ns + k → 2 ≤ b (r + (Γ.length - 1 - i))) (types : ∀ i < Γ.length, 2 ≤ b (r + (Γ.length - 1 - i)) → k ≤ i ∧ i < ns + k)
    (H : FormHeads Φ T b f a) : t.Shown Φ (nUp k (· < ns)) := by
  subst ht
  have free : ∀ {c j : Nat} {u : Tree}, c ≤ 2 → OnlyAt b Γ.length r c (Γ.length + j) u → u.Free (nUp (k + j) (· < ns)) := fun {c j u} hc h i hi ⟨h1, h2⟩ => by
    refine h (Γ.length - 1 - (i - j)) (by omega) (Nat.le_trans hc (codes _ (by omega) (by omega))) ?_
    rwa [show Γ.length + j - 1 - (Γ.length - 1 - (i - j)) = i by omega]
  have key : ∀ d j, j + d = b f → (restAt T b f (tmAt T a) j).Shown Φ (nUp (k + j) (· < ns)) := fun d => by
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = b f := by omega
      have h1 := H (b f) (Nat.lt_succ_self _)
      rw [ite_eq_right (Nat.lt_irrefl _)] at h1
      refine h1.shown ?_
      have h2 := h.kind
      unfold EndSays at h2
      dsimp only at h2
      split at h2
      · exact .free (free (by decide) h2)
      · obtain ⟨g1, g2, g3, _, g4, _⟩ := h2
        rw [g3]
        obtain ⟨g5, g6⟩ := types (Γ.length - 1 - b (f + 5)) (by omega) (by rwa [show Γ.length - 1 - (Γ.length - 1 - b (f + 5)) = b (f + 5) by omega])
        exact .type ⟨by omega, by omega⟩ fun a ha => free (Nat.le_refl _) (g4 a ha)
      · have : _ < b (q + 6) := h2.1.2.2.2.1.1
        omega
    | succ d ih =>
      intro j hj
      have h1 := H j (by omega)
      rw [ite_eq_left (by omega)] at h1
      refine h1.shown ?_
      have h2 := (h.pis j (by omega)).1
      rw [h2.1]
      refine .pi (free (by decide) h2.2) ?_
      rw [upVars_nUp]
      exact ih (j + 1) (by omega)
  simpa [restAt] using key (b f) 0 (Nat.zero_add _)

variable {M : Mem}

theorem BlockSays.shown (h : BlockSays B ps us I T b q m G) (n0 : b (q + 6) = 0) (H : ShownSays Φ T b q) {p i : Nat} (hp : p < b (q + 3))
    (hi : i < b (b (q + 4) + 16 * p + 3)) :
    let C := ctorAt T b (b (b (q + 4) + 16 * p + 1)) (ctorCell b (b (q + 4) + 16 * p) i)
    (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (b (q + 3) - 1 - p))).apps C.targets)).ShownCtor Φ (· < b (q + 3)) := by
  intro C
  obtain ⟨_ | depth, h1⟩ := h.own
  · exact h1.elim
  obtain ⟨c, hc⟩ : ∃ c, c = ctorCell b (b (q + 4) + 16 * p) i := ⟨_, rfl⟩
  have h2 := h1 p hp i hi
  dsimp only at h2
  rw [show b (b (q + 4) + 16 * p + 4) + 16 * i = c from hc.symm] at h2
  have H := H p hp i hi
  simp only [← hc] at H
  have hC : C = ctorAt T b (b (b (q + 4) + 16 * p + 1)) c := by rw [hc]
  have len : (baseAt T b q).length = b (q + 1) + b (q + 3) := by simp [baseAt, paramsAt, boundAt, teleAt]
  have fl : C.fields.length = b c := by rw [hC]; simp [ctorAt, teleAt]
  have cu : ∀ f ≤ b c, ∀ j < b (q + 1) + b (q + 3) + f, 2 ≤ b (b (c + 4) + j) ↔ b (q + 1) ≤ j ∧ j < b (q + 1) + b (q + 3) := fun f hf j hj => by
    by_cases h3 : j < b (q + 1) + b (q + 3)
    · rw [h2.outer j (len ▸ h3)]
      by_cases h4 : j < b (q + 1)
      · rw [h.outer j h4]; omega
      · have := h.inner (j - b (q + 1)) (by omega)
        rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
        rw [this]; unfold codeOf; omega
    · have := h2.inner (j - (b (q + 1) + b (q + 3))) (by omega)
      rw [len, Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
      rw [this]; split <;> omega
  refine .of_fields (by show b (q + 3) - 1 - p < b (q + 3); omega) (fun a ha i' hi' ⟨h3, h4⟩ => ?_) fun f A hA => ?_
  · rw [fl] at h3 h4
    rw [hC] at ha
    refine h2.target.2.2 a ha (b (q + 1) + b (q + 3) - 1 - (i' - b c)) (by omega) ((cu (b c) (Nat.le_refl _) _ (by omega)).mpr ⟨by omega, by omega⟩) ?_
    rwa [len, show b (q + 1) + b (q + 3) + b c - 1 - (b (q + 1) + b (q + 3) - 1 - (i' - b c)) = i' by omega]
  · have hf : f < b c := fl ▸ (List.getElem?_eq_some_iff.mp hA).1
    have eA : A = tmAt T (b (b (c + 1) + 2 * f)) := by
      rw [hC] at hA
      simp only [ctorAt, teleAt, List.map_map, List.getElem?_map, List.getElem?_range hf, Option.map_some, Option.some.injEq] at hA
      exact hA.symm
    rw [eA]
    have lg : (baseAt T b q ++ ((teleAt T b (b (c + 1)) (b c)).map Prod.fst).take f).length = b (q + 1) + b (q + 3) + f := by
      rw [List.length_append, len]; simp [teleAt]; omega
    refine (h2.forms f hf).shown (ns := b (q + 3)) (k := f) rfl n0 (by omega) (fun i' h3 h4 => ?_) (fun i' h3 h4 => ?_) (H f hf)
    · rw [lg]; exact (cu f (by omega) _ (by omega)).mpr ⟨by omega, by omega⟩
    · rw [lg] at h3 h4
      have := (cu f (by omega) _ (by omega)).mp h4; omega

theorem BlockSays.piAt_eq (h : BlockSays B ps us I T b q m G) {p i f j : Nat} (hp : p < b (q + 3)) (hi : i < b (b (q + 4) + 16 * p + 3)) :
    let c := ctorCell b (b (q + 4) + 16 * p) i
    f < b c → let F := b (b (c + 2) + f); j < b F → piAt T b F j = .pi (piDom (piAt T b F j)) (piCod (piAt T b F j)) := by
  intro c hf F hj
  obtain ⟨_ | depth, h1⟩ := h.own
  · exact h1.elim
  · exact (((h1 p hp i hi).forms f hf).pis j hj).1.1

end R.Blk

end Soulgem
