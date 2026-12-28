module

public import Soulgem.Checker.Blocks.FlatNest

/-! The forms of the second block are where the steps of its text lead. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {n : Nat}

/-- `t`, below `k` binders and the `n` variables for types, goes to the form `φ` by steps at the head. -/
inductive Tree.Goes (Φ : Table) (n : Nat) : Nat → Tree → DForm → Prop
  | free {k t} : t.Free (nUp k (· < n)) → Goes Φ n k t .const
  | type {k s as} : s < n → (∀ a ∈ as, a.Free (nUp k (· < n))) → Goes Φ n k ((Tree.bvar (k + (n - 1 - s))).apps as) (.recur (0, s) as)
  | pi {k A b φ} : A.Free (nUp k (· < n)) → Goes Φ n (k + 1) b φ → Goes Φ n k (.pi A b) (.pi A φ)
  | const {k A b} : A.Free (nUp k (· < n)) → Goes Φ n (k + 1) b .const → Goes Φ n k (.pi A b) .const
  | step {k t u φ} : t.HeadStep Φ u → Goes Φ n k u φ → Goes Φ n k t φ

theorem Tree.Heads.goes {k : Nat} {t u : Tree} {φ : DForm} (h : Tree.Heads Φ t u) (hu : u.Goes Φ n k φ) : t.Goes Φ n k φ := by
  induction h with
  | refl => exact hu
  | single h => exact .step h hu
  | trans _ _ h1 h2 => exact h1 (h2 hu)

theorem Tree.Goes.pi_inv {k : Nat} {A b : Tree} {φ : DForm} (h : (Tree.pi A b).Goes Φ n k φ) :
    A.Free (nUp k (· < n)) ∧ ((φ = .const ∧ b.Goes Φ n (k + 1) .const) ∨ ∃ ψ, φ = .pi A ψ ∧ b.Goes Φ n (k + 1) ψ) := by
  generalize e : Tree.pi A b = t at h
  cases h with
  | free h =>
    subst e
    refine ⟨fun i hi => h i (.inl hi), .inl ⟨rfl, .free fun i hi hN => ?_⟩⟩
    rw [← upVars_nUp] at hN
    cases i with
    | zero => exact hN
    | succ i => exact h i (.inr hi) hN
  | pi h1 h2 => cases e; exact ⟨h1, .inr ⟨_, rfl, h2⟩⟩
  | const h1 h2 => cases e; exact ⟨h1, .inl ⟨rfl, h2⟩⟩
  | type _ _ =>
    rename_i s as _ _
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · cases e
    · simp [Tree.apps] at e
  | step h _ => subst e; cases h

theorem Tree.Opens.goes {t u : Tree} (h : Tree.Opens Φ t u) : ∀ {k : Nat} {φ : DForm}, u.Goes Φ n k φ → t.Goes Φ n k φ := by
  induction h with
  | heads h => exact fun hu => h.goes hu
  | body _ ih =>
    intro k φ hu
    obtain ⟨h1, ⟨rfl, h2⟩ | ⟨ψ, rfl, h2⟩⟩ := hu.pi_inv
    · exact .const h1 (ih h2)
    · exact .pi h1 (ih h2)
  | trans _ _ h1 h2 => exact fun hu => h1 (h2 hu)

namespace R.Blk

variable {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {ps : List Name} {us : List RawLevel} {I : Nat} {T : Nat → Option Tree} {b : Nat → Nat} {q : Nat} {m : Mem} {G : Ghost}
  {Γ : List Tree} {t : Tree} {place : Nat → Nat → Prop}

theorem FormSays.goes {ns w r f a k : Nat} (h : FormSays B ps us I T b q place w r f Γ t m G) (ht : t = tmAt T a) (n0 : b (q + 6) = 0) (hk : ns + k ≤ Γ.length) (small : ns < 2 ^ 16)
    (codes : ∀ i, k ≤ i → i < ns + k → b (r + (Γ.length - 1 - i)) = codeOf 0 (ns - 1 - (i - k))) (types : ∀ i < Γ.length, 2 ≤ b (r + (Γ.length - 1 - i)) → k ≤ i ∧ i < ns + k)
    (H : FormHeads Φ T b f a) : t.Goes Φ ns k (formAt T b r f) := by
  subst ht
  have free : ∀ {c j : Nat} {u : Tree}, c ≤ 2 → OnlyAt b Γ.length r c (Γ.length + j) u → u.Free (nUp (k + j) (· < ns)) := fun {c j u} hc h i hi ⟨h1, h2⟩ => by
    refine h (Γ.length - 1 - (i - j)) (by omega) (Nat.le_trans hc ?_) ?_
    · rw [codes _ (by omega) (by omega), codeOf]; omega
    · rwa [show Γ.length + j - 1 - (Γ.length - 1 - (i - j)) = i by omega]
  let e : DForm := match b (f + 4) with
    | 0 => .const
    | 1 => .recur (classOf (b (r + b (f + 5)))) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))
    | _ => .recur (b (f + 5) + 1, b (f + 6)) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))
  have key : ∀ d j, j + d = b f → (restAt T b f (tmAt T a) j).Goes Φ ns (k + j) ((List.range' j d).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) e) := fun d => by
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = b f := by omega
      have h1 := H (b f) (Nat.lt_succ_self _)
      rw [ite_eq_right (Nat.lt_irrefl _)] at h1
      refine h1.goes ?_
      have h2 := h.kind
      show Tree.Goes Φ ns (k + b f) _ e
      simp only [e]
      unfold EndSays at h2
      dsimp only at h2
      split at h2
      · next h0 => rw [h0]; exact .free (free (by decide) h2)
      · next h0 =>
        rw [h0]
        obtain ⟨g1, g2, g3, _, g4, _⟩ := h2
        obtain ⟨g5, g6⟩ := types (Γ.length - 1 - b (f + 5)) (by omega) (by rwa [show Γ.length - 1 - (Γ.length - 1 - b (f + 5)) = b (f + 5) by omega])
        have g7 := codes _ g5 g6
        rw [show Γ.length - 1 - (Γ.length - 1 - b (f + 5)) = b (f + 5) by omega] at g7
        rw [g7, classOf_code (by omega)]
        have := Tree.Goes.type (Φ := Φ) (n := ns) (k := k + b f) (s := ns - 1 - (Γ.length - 1 - b (f + 5) - k)) (by omega) fun a ha => free (Nat.le_refl _) (g4 a ha)
        rw [show k + b f + (ns - 1 - (ns - 1 - (Γ.length - 1 - b (f + 5) - k))) = Γ.length + b f - 1 - b (f + 5) by omega, ← g3] at this
        exact this
      · have : _ < b (q + 6) := h2.1.2.2.2.1.1
        omega
    | succ d ih =>
      intro j hj
      have h1 := H j (by omega)
      rw [ite_eq_left (by omega)] at h1
      refine h1.goes ?_
      have h2 := (h.pis j (by omega)).1
      rw [List.range'_succ, List.foldr_cons]
      rw [h2.1]
      exact .pi (free (by decide) h2.2) (ih (j + 1) (by omega))
  have := key (b f) 0 (Nat.zero_add _)
  rw [← List.range_eq_range'] at this
  exact this

theorem BlockSays.goes (h : BlockSays B ps us I T b q m G) (n0 : b (q + 6) = 0) (H : ShownSays Φ T b q) {p i f : Nat} (hp : p < b (q + 3))
    (hi : i < b (b (q + 4) + 16 * p + 3)) (hf : f < b (ctorCell b (b (q + 4) + 16 * p) i)) :
    let c := ctorCell b (b (q + 4) + 16 * p) i
    (tmAt T (b (b (c + 1) + 2 * f))).Goes Φ (b (q + 3)) f (formAt T b (b (c + 4)) (b (b (c + 2) + f))) := by
  intro c
  have h1 := h.own
  have h2 := h1 p hp i hi
  dsimp only at h2
  rw [show b (b (q + 4) + 16 * p + 4) + 16 * i = c from rfl] at h2
  have H := H p hp i hi
  simp only at H
  have hf : f < b c := hf
  have len : (baseAt T b q).length = b (q + 1) + b (q + 3) := by simp [baseAt, paramsAt, boundAt, teleAt]
  have cu : ∀ s < b (q + 3), b (b (c + 4) + (b (q + 1) + s)) = codeOf 0 s := fun s hs => by
    rw [h2.outer _ (by omega), ← Nat.add_assoc]; exact h.inner s hs
  have lg : (baseAt T b q ++ ((teleAt T b (b (c + 1)) (b c)).map Prod.fst).take f).length = b (q + 1) + b (q + 3) + f := by
    rw [List.length_append, len]; simp [teleAt]; omega
  refine (h2.forms f hf).goes (ns := b (q + 3)) (k := f) rfl n0 (by omega) h.small (fun i' h3 h4 => ?_) (fun i' h3 h4 => ?_) (H f hf)
  · rw [lg, show b (q + 1) + b (q + 3) + f - 1 - i' = b (q + 1) + (b (q + 3) - 1 - (i' - f)) by omega]
    exact cu _ (by omega)
  · rw [lg] at h3 h4
    by_cases h5 : b (q + 1) + b (q + 3) + f - 1 - i' < b (q + 1) + b (q + 3)
    · by_cases h6 : b (q + 1) + b (q + 3) + f - 1 - i' < b (q + 1)
      · rw [h2.outer _ (by omega), h.outer _ h6] at h4; omega
      · omega
    · have := h2.inner (b (q + 1) + b (q + 3) + f - 1 - i' - (b (q + 1) + b (q + 3))) (by omega)
      rw [len, Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
      rw [this] at h4; split at h4 <;> omega

end R.Blk

end Soulgem
