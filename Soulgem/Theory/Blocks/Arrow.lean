module

public import Soulgem.Theory.Blocks.GroupOpen

/-! The hypotheses of a minor premise do not read each other, and a hypothesis at a greater depth is the lifted one. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

namespace Tree

theorem inst_closed {t : Tree} (h : t.Closed) (a : Tree) : t.inst a = t := instAt_of_reads a t 0 fun j hj => absurd hj (h j)

theorem pi_closed {a b : Tree} (ha : a.Closed) (hb : b.Closed) : (pi a b).Closed := fun j h => h.elim (ha j) (hb (j + 1))

theorem close_lift_closed {ρ : Nat → Tree} (hρ : ∀ i, (ρ i).Closed) (t : Tree) (j : Nat) : (t.lift j 0).close ρ j = t.close ρ 0 := by
  have := lift_close hρ j t 0
  rw [Nat.zero_add] at this
  rw [this]
  exact lift_low fun i hi => absurd hi (closed_close hρ t i)

theorem lift_put {W W' : Nat → Tree} (j : Nat) (t : Tree) (e : Nat) (h : ∀ i, t.reads (e + i) → W' i = (W i).lift j 0) :
    t.put W' e = (t.put W e).lift j e := by
  have hL (x : Tree) : ∀ (e c : Nat), (x.lift e c).lift j (e + c) = (x.lift j c).lift e c := by
    induction x with
    | bvar i =>
      intro e c
      by_cases h : i < c
      · simp [lift, h, show i < e + c by omega]
      · simp only [lift, ite_eq_right h, show ¬ i + e < e + c by omega, show ¬ i + j < c by omega, ite_false]
        congr 1; omega
    | atom | sort | const | lit => intros; rfl
    | app a b h1 h2 => intro e c; simp only [lift, h1, h2]
    | lam a b h1 h2 | pi a b h1 h2 => intro e c; simp only [lift, h1, ← h2, Nat.add_assoc]
    | letE a v b h1 h2 h3 => intro e c; simp only [lift, h1, h2, ← h3, Nat.add_assoc]
    | proj S i a ih => intro e c; simp only [lift, ih]
  induction t generalizing e with
  | bvar i =>
    by_cases hi : i < e
    · simp [put, lift, hi]
    · simp only [put, ite_eq_right hi]
      rw [h (i - e) (by simp only [reads]; omega)]
      exact (hL (W (i - e)) e 0).symm
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [put, lift, h1 e fun i hi => h i (.inl hi), h2 e fun i hi => h i (.inr hi)]
  | lam a b h1 h2 | pi a b h1 h2 =>
    simp only [put, lift, h1 e fun i hi => h i (.inl hi), h2 (e + 1) fun i hi => h i (.inr (by rwa [Nat.add_right_comm] at hi))]
  | letE a v b h1 h2 h3 =>
    simp only [put, lift, h1 e fun i hi => h i (.inl hi), h2 e fun i hi => h i (.inr (.inl hi)),
      h3 (e + 1) fun i hi => h i (.inr (.inr (by rwa [Nat.add_right_comm] at hi)))]
  | proj S i a ih => simp only [put, lift, ih e h]

theorem lift_apps (s d : Nat) (as : List Tree) : ∀ f : Tree, (f.apps as).lift s d = (f.lift s d).apps (as.map (·.lift s d)) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun f => ih (.app f a)

end Tree

theorem Arrows.foldr {hs : List Tree} {r : Tree} (N : Nat) (h1 : ∀ h ∈ r :: hs, h.Closed ∧ ∀ y ∈ h.atoms, y.1 < N) :
    Arrows hs r (hs.foldr .pi r) := by
  induction hs with
  | nil => exact .nil
  | cons h hs ih =>
    have h2 : ∀ {gs : List Tree}, (∀ h ∈ r :: gs, h.Closed ∧ ∀ y ∈ h.atoms, y.1 < N) →
        (gs.foldr Tree.pi r).Closed ∧ ∀ y ∈ (gs.foldr Tree.pi r).atoms, y.1 < N := by
      intro gs
      induction gs with
      | nil => exact fun h => h r (by simp)
      | cons g gs ih =>
        intro h
        have h3 := h g (by simp)
        have h4 := ih fun x hx => h x (by simp at hx ⊢; tauto)
        exact ⟨Tree.pi_closed h3.1 h4.1, fun y hy => hy.elim (h3.2 y) (h4.2 y)⟩
    have h3 := h2 (gs := hs) fun x hx => h1 x (by simp at hx ⊢; tauto)
    exact .cons (N, .sort .zero) (fun h => Nat.lt_irrefl _ (h3.2 _ h)) (Tree.inst_closed h3.1 _)
      (ih fun x hx => h1 x (by simp at hx ⊢; tauto))

theorem close_arrows {α : Type} {ρ : Nat → Tree} (hρ : ∀ i, (ρ i).Closed) (F : α → Nat → Tree) (r : Tree) (L : List α)
    (hF : ∀ x ∈ L, ∀ j, F x j = (F x 0).lift j 0) :
    ((L.zipIdx.map fun x => F x.1 x.2).foldr .pi (r.lift L.length 0)).close ρ 0 = (L.map fun x => (F x 0).close ρ 0).foldr .pi (r.close ρ 0) := by
  suffices ∀ k, (((L.zipIdx k).map fun x => F x.1 x.2).foldr .pi (r.lift (k + L.length) 0)).close ρ k =
      (L.map fun x => (F x 0).close ρ 0).foldr .pi (r.close ρ 0) by simpa using this 0
  induction L with
  | nil => intro k; exact Tree.close_lift_closed hρ r k
  | cons x L ih =>
    intro k
    have h1 := ih (fun y hy => hF y (by simp [hy])) (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons, Tree.close, List.length_cons]
    rw [hF x (by simp) k, Tree.close_lift_closed hρ, ← h1, show k + (L.length + 1) = k + 1 + L.length by omega]

section

variable (S : DSkel) {b : RawBlock} {ls : List RawLevel} {c : Tree → Tree → Tree} (hc : IsBinder c)
  {H : Nat → Nat × Nat → List Tree → Tree → Tree} {D a g f : Nat}

def FormReads (S : DSkel) (T f i : Nat) : Prop := i < f ∨ f + T ≤ i ∧ i < f + T + S.np

theorem varsAt_lift {D a k j : Nat} (h : a + k ≤ D) : varsAt (D + j) a k = (varsAt D a k).map (·.lift j 0) := by
  simp only [varsAt, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp, Tree.lift, Nat.not_lt_zero, ite_false]
  congr 1; omega

theorem DSkel.formVar_lift {T : Nat} (hT : T = (S.record Φ b g).types.length + if g = 0 then 0 else b.types.length) (hD : S.np ≤ D)
    (ha : a + f ≤ D) (j : Nat) {i : Nat} (hi : FormReads S T f i) :
    S.formVar Φ b (D + j) a g f i = (S.formVar Φ b D a g f i).lift j 0 := by
  unfold formVar
  rcases hi with hi | hi
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [Tree.lift, Nat.not_lt_zero, ite_false]
    congr 1; omega
  · simp only [show ¬ i < f by omega, ite_false]
    rw [show i - f - (S.record Φ b g).types.length - (if g = 0 then 0 else b.types.length) = i - f - T by omega,
      argsAt_varsAt (by omega), argsAt_varsAt (by omega)]
    simp only [Tree.lift, Nat.not_lt_zero, ite_false]
    congr 1; omega

include hc in
theorem DSkel.hypAt_lift {T : Nat} (hT : T = (S.record Φ b g).types.length + if g = 0 then 0 else b.types.length) (hD : S.np ≤ D)
    (ha : a + f < D) (j : Nat) (hH : ∀ e k is x, H (D + j + e) k (is.map (·.lift j e)) (x.lift j e) = (H (D + e) k is x).lift j e) (φ : DForm) :
    ∀ {e : Nat}, φ.ReadsIn (FormReads S T f) e → S.hypAt Φ b ls c H (D + j) a g f e φ = (S.hypAt Φ b ls c H D a g f e φ).lift j e := by
  have hW {t : Tree} {e : Nat} (h : ∀ i, t.reads i → i < e ∨ FormReads S T f (i - e)) :
      (t.instL b.params ls).put (S.formVar Φ b (D + j) a g f) e = ((t.instL b.params ls).put (S.formVar Φ b D a g f) e).lift j e :=
    Tree.lift_put j _ e fun i hi => S.formVar_lift hT hD ha.le j (by
      have h1 : t.reads (e + i) := Tree.reads_instL'.mp hi
      have h2 := h _ h1; rw [Nat.add_sub_cancel_left] at h2; exact h2.resolve_left (by omega))
  induction φ with
  | const => intros; rfl
  | pi A φ ih =>
    intro e h
    rw [hypAt, hypAt, ih h.2.2, hW h.2.1]
    rcases hc with rfl | rfl <;> rfl
  | recur k is =>
    intro e h
    rw [hypAt, hypAt, ← hH, List.map_map, Tree.lift_apps]
    congr 1
    · exact List.map_congr_left fun t ht => hW (h t ht).2
    · congr 1
      · simp only [Tree.lift, show ¬ D + e - 1 - (a + f) < e by omega, ite_false]
        congr 1; omega
      · simp only [varsAt, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.mp hi
        simp only [Function.comp, Tree.lift, show D + e - 1 - (D + i) < e by omega, ite_true]
        congr 1; omega

end

end Soulgem
