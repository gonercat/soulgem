module

public import Soulgem.Checker.Evaluate.Spec
public import Soulgem.Checker.Blocks.BlockTerm

/-! Local 99 steps through the numbers that the search left; no claim depends on their values. -/

@[expose] public section

namespace Soulgem.R.Blk

variable {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {k : Nat} {s t : Stmt} {F F' : Prop}

def Below (k : Nat) (l l' : Loc) : Prop := ∀ y < k, l' y = l y

theorem Below.refl (k : Nat) (l : Loc) : Below k l l := fun _ _ => rfl
theorem Below.trans {l' l'' : Loc} (h : Below k l l') (h' : Below k l' l'') : Below k l l'' := fun y hy => (h' y hy).trans (h y hy)
theorem Below.mono {k' : Nat} {l' : Loc} (h : Below k l l') (hk : k' ≤ k) : Below k' l l' := fun y hy => h y (Nat.lt_of_lt_of_le hy hk)
theorem Below.set {x v : Nat} (h : k ≤ x) : Below k l (set l x v) := fun y hy => by simp [R.set, show y ≠ x by omega]

def Shows (P : Fn → Stmt) (m : Mem) (k : Nat) (s : Stmt) (l : Loc) (F : Prop) : Prop :=
  ∀ n, wp P (fun _ => True) n s (fun m' l' => m' = m ∧ Below k l l' ∧ F) m l

namespace Shows

theorem weaken (h : Shows P m k s l F) (h' : F → F') : Shows P m k s l F' :=
  fun n => wp_mono (h n) fun _ _ ⟨a, b, c⟩ => ⟨a, b, h' c⟩

theorem lower {k' : Nat} (h : Shows P m k s l F) (hk : k' ≤ k) : Shows P m k' s l F :=
  fun n => wp_mono (h n) fun _ _ ⟨a, b, c⟩ => ⟨a, b.mono hk, c⟩

theorem skip (h : F) : Shows P m k .skip l F := fun _ => wp_skip ⟨rfl, .refl _ _, h⟩

theorem need {c : Cnd} (h : c.holds m l → F) : Shows P m k (need c) l F := fun _ => wp_need fun hc => ⟨rfl, .refl _ _, h hc⟩

theorem seq (h : Shows P m k s l F) (h' : ∀ l', Below k l l' → F → Shows P m k t l' F') : Shows P m k (s ;; t) l F' := by
  refine fun n => wp_seq (wp_mono (h n) ?_)
  rintro m' l' ⟨rfl, h1, h2⟩
  exact wp_mono (h' l' h1 h2 n) fun _ _ ⟨a, b, c⟩ => ⟨a, h1.trans b, c⟩

theorem both (h : Shows P m k s l F) (h' : ∀ l', Below k l l' → F → Shows P m k t l' F') : Shows P m k (s ;; t) l (F ∧ F') :=
  h.seq fun l' h1 h2 => (h' l' h1 h2).weaken fun h3 => ⟨h2, h3⟩

theorem let_ {e : Exp} {x : Nat} (hx : k ≤ x) (h : ∀ l', Below k l l' → l' x = e.eval m l → Shows P m (x + 1) t l' F) :
    Shows P m k (x ≔ e ;; t) l F := by
  refine fun n => wp_seq (wp_set (wp_mono (h (set l x (e.eval m l)) (.set hx) (by simp [R.set]) n) ?_))
  rintro m' l' ⟨rfl, h1, h2⟩
  exact ⟨rfl, Below.trans (.set hx) (h1.mono (by omega)), h2⟩

theorem ite {c : Cnd} (h : c.holds m l → Shows P m k s l F) (h' : ¬ c.holds m l → Shows P m k t l F) : Shows P m k (.ite c s t) l F :=
  fun n => wp_ite (fun hc => h hc n) fun hc => h' hc n

end Shows

def hint (x : Nat) : Stmt := x ≔ L .bs &99 ;; 99 ≔ &99 ⊞ #1

theorem Shows.hint {x : Nat} (hx : k ≤ x) (hk : x < 99) (h : ∀ v < 2 ^ 32, ∀ l', Below k l l' → l' x = v → Shows P m (x + 1) t l' F) :
    Shows P m k (hint x ;; t) l F := by
  refine fun n => wp_seq (wp_seq (wp_set (wp_set (wp_mono (h (rd m .bs (l 99)) (rd_lt m .bs _) _ ?_ ?_ n) ?_))))
  · exact Below.trans (.set hx) (.set (by omega))
  · simp [R.set, Exp.eval, show x ≠ 99 by omega]
  · rintro m' l' ⟨rfl, h1, h2⟩
    exact ⟨rfl, Below.trans (Below.trans (.set hx) (.set (by omega))) (h1.mono (by omega)), h2⟩

def forP (i : Nat) (N : Exp) (s : Stmt) : Stmt := i ≔ #0 ;; .loop (&i ≺ N) (s ;; i ≔ &i ⊞ #1)

theorem Shows.all {i N : Nat} {e : Exp} {C : Nat → Prop} (hk : k ≤ i) (he : ∀ l', Below i l l' → e.eval m l' = N) (hN : N < 2 ^ 64)
    (h : ∀ j < N, ∀ l', Below i l l' → l' i = j → Shows P m (i + 1) s l' (C j)) : Shows P m k (forP i e s) l (∀ j < N, C j) := by
  refine fun n => wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Below i l l' ∧ l' i ≤ N ∧ ∀ j < l' i, C j) ?_ ?_ ?_))
  · refine ⟨rfl, .set (Nat.le_refl _), ?_, ?_⟩ <;> simp [R.set, Exp.eval]
  · rintro n' - _ l' ⟨rfl, h1, h2, h3⟩ hc
    have hc : l' i < e.eval _ l' := hc
    rw [he l' h1] at hc
    refine wp_seq (wp_mono (h _ hc l' h1 rfl n') ?_)
    rintro m' l'' ⟨rfl, h4, h5⟩
    have e1 := h4 i (by omega)
    refine wp_set ⟨rfl, h1.trans ((h4.mono (by omega)).trans (.set (Nat.le_refl _))), ?_, ?_⟩ <;>
      simp only [R.set, Exp.eval, ite_true, e1, Nat.mod_eq_of_lt (show l' i + 1 < 2 ^ 64 by omega)]
    · omega
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h3 j hj
      · exact h5
  · rintro _ l' ⟨rfl, h1, h2, h3⟩ hc
    have hc : ¬ l' i < e.eval _ l' := hc
    rw [he l' h1] at hc
    exact ⟨rfl, h1.mono hk, fun j hj => h3 j (by omega)⟩

def chain (c : Tree → Tree → Tree) (ds : List Tree) (e : Tree) : Tree := ds.foldr c e

def bndOf (cd : Nat) : Tree → Tree → Tree := if cd = 1 then .lam else .pi

def termsAt (T : Nat → Option Tree) (b : Nat → Nat) (D N : Nat) : List Tree := (List.range N).map fun i => (T (b (D + i))).getD (.sort .zero)

theorem termsAt_succ {T b D N} : termsAt T b D (N + 1) = termsAt T b D N ++ [(T (b (D + N))).getD (.sort .zero)] := by
  simp [termsAt, List.range_succ]

end Soulgem.R.Blk
