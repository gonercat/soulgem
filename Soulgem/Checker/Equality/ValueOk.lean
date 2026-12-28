module

public import Soulgem.Checker.Equality.Grow
public import Soulgem.Checker.Equality.Spec
public import Soulgem.Checker.Evaluate.FrameOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}
  {l : Loc} {v y sp : Nat} {Q : Mem → Loc → Prop}

omit [Host B] in
theorem clo_term (hI : Inv m G B) (iv : Is m v) (hk : kind m v = 6 ∨ kind m v = 7)
    (hn : rd m .nd (rd m .va v) / 2 ^ 62 + 5 = kind m v) : ∃ A b,
    G.term (rd m .va v) = some (binder (kind m v - 5) A b) ∧ G.term (argOf (rd m .nd (rd m .va v))) = some b := by
  cases (hI.vals v iv).shape with
  | clo _ h1 _ _ =>
    cases (hI.terms _ _ h1).node with
    | lam h2 h3 => exact ⟨_, _, by rw [h1, binder, ite_eq_left (by omega)], h3⟩
    | pi h2 h3 => exact ⟨_, _, by rw [h1, binder, ite_eq_right (by omega)], h3⟩
    | _ => omega
  | _ => omega

theorem fill_binder {W : Named B} {q' : Nat} {A b s : Tree} (hk : kind m v = 6 ∨ kind m v = 7)
    (ht : G.term (rd m .va v) = some (binder q' A b)) (h : Fill m G W v s) :
    ∃ ps us, ∃ ρ : Nat → Tree, G.inst (rd m .vb v) = some (ps, us) ∧ (∀ i, (ρ i).Closed) ∧
      (∀ i, (binder q' A b).reads i → Fill m G W (cap m (binder q' A b) v i) (ρ i)) ∧
      s = binder q' ((A.instL ps us).close ρ 0) ((b.instL ps us).close ρ 1) := by
  cases h with
  | clo ρ _ e1 e2 c f =>
    rw [ht] at e1; cases e1
    refine ⟨_, _, ρ, e2, c, f, ?_⟩
    unfold binder; split <;> rfl
  | _ => omega

theorem binder_inj {q q' : Nat} {A b A' b' : Tree} (h : binder q A b = binder q' A' b') : A = A' ∧ b = b' := by
  unfold binder at h; split at h <;> split at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem reads_binder {q : Nat} {A b : Tree} {i : Nat} : (binder q A b).reads i ↔ A.reads i ∨ b.reads (i + 1) := by
  unfold binder; split <;> rfl

theorem binder_bind (hk : kind m v = 6 ∨ kind m v = 7) {A b : Tree}
    (ht : G.term (rd m .va v) = some (binder (kind m v - 5) A b)) : BindV m G B (kind m v - 5) v := fun W s h => by
  obtain ⟨_, _, _, _, _, _, e⟩ := fill_binder hk ht h; exact ⟨_, _, e⟩

theorem eqdom_ok (hP : Mine P) (hE : ∀ j, Inside B P j) (hI : Inv m G B) (iv : Is m v) (hk : kind m v = 6 ∨ kind m v = 7)
    (hsp : sp ≤ 2 ^ 31) : Runs P n .dom [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Is m' r ∧
      DomV m' G' B v r ∧ BindV m' G' B (kind m v - 5) v := by
  refine hP.run (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hn => wp_seq ?_))))))
  ev
  obtain ⟨A, b, ht, -⟩ := clo_term hI iv hk (by have : rd m .nd (rd m .va v) < 2 ^ 64 := rd_lt m .nd _; unfold kind; omega)
  refine call_to (vs := [v, sp]) rfl (fun j _ => (hE j).enter m G v _ sp hI iv hk ht hsp) ?_
  rintro m₁ F ⟨G₁, S₁, F1, F2, fr, -⟩
  have K₁ := S₁.grow
  have ht₁ := (congrFun K₁.ghost.term _).trans ht
  refine call_to (vs := [fnOf (rd m₁ .nd (rd m .va v)), F, rd m .vb v, F]) rfl (fun j _ => (hE j).eval m₁ G₁ _ A F _ F _
    S₁.inv (Host.dom S₁.inv.tabs ht₁) (fr.mono fun i h => reads_binder.mpr (.inl h)) (Nat.le_refl _) (by omega)
    (rd_lt m .vb v)) ?_
  rintro m₂ r ⟨G₂, S₂, -, ir, hr⟩
  have S := S₁.trans S₂ (Nat.le_of_lt F1)
  have K := S.grow
  refine ⟨G₂, S, ir, fun W q A₀ b₀ h g => ?_, (binder_bind hk ht).fwd K hI.vals iv⟩
  obtain ⟨ps, us, ρ, h1, h2, h3, h4⟩ := fill_binder hk ht (h.back K hI.vals iv)
  obtain ⟨rfl, rfl⟩ := binder_inj h4
  exact hr W _ ⟨ps, us, ρ, K.ghost.inst h1, h2, fun i hi => (h3 i (reads_binder.mpr (.inl hi))).fwd K hI.vals
    ((hI.vals v iv).args _ ((hI.vals v iv).cap hk ht (reads_binder.mpr (.inl hi)))).1, rfl⟩ g

theorem cod_ok (hP : Mine P) (hE : ∀ j, Inside B P j) (hI : Inv m G B) (iv : Is m v) (hk : kind m v = 6 ∨ kind m v = 7)
    (iy : Is m y) (hsp : sp ≤ 2 ^ 31) : Runs P n .cod [v, y, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ Is m' r ∧
      BodV m' G' B v y r := by
  refine hP.run (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hn => wp_seq ?_))))))
  ev
  obtain ⟨A, b, ht, hb⟩ := clo_term hI iv hk (by have : rd m .nd (rd m .va v) < 2 ^ 64 := rd_lt m .nd _; unfold kind; omega)
  refine call_to (vs := [v, sp]) rfl (fun j _ => (hE j).enter m G v _ sp hI iv hk ht hsp) ?_
  rintro m₁ F ⟨G₁, S₁, F1, F2, fr, -⟩
  have K₁ := S₁.grow
  obtain ⟨E', t1, t2⟩ := fr.top
  have y32 : y < 2 ^ 32 := by have := hI.is_lt iy; omega
  refine wp_seq (call_to (vs := [rd m₁ .cx (F - 1) / 2 ^ 32, y]) ?_ (fun j _ => (hE j).scope m₁ G₁ _ y E' _ S₁.inv t1 y32) ?_)
  · simp only [scopeOf]; ev; rw [show (F + 2 ^ 64 - 1) % 2 ^ 64 = F - 1 by omega]
  rintro m₂ x ⟨G₂, S₂, hx⟩
  have x32 : x < 2 ^ 32 := by have := ((S₂ 0).inv.hist _ _ hx).2.1; have := (S₂ 0).inv.ser; omega
  refine wp_seq (wp_store ?_)
  ev
  rw [(cell_eval x32 y32).1]
  have S₃ := cx_step (F := F) (S₂ 0).inv (v := x * 2 ^ 32 + y) (Nat.le_refl F) (by omega)
  have f₃ := (fr.step (S₂ F)).bind (M' := b.reads) (by omega) x32 y32 hx t2
    (fun _ => (S₂ 0).grow.is (K₁.is iy)) fun i h => reads_binder.mpr (.inr h)
  generalize wr m₂ .cx F _ = m₃ at *
  have S₀ := (S₂ F).trans S₃ (Nat.le_refl _)
  have K₀ := K₁.trans S₀.grow
  refine call_to (vs := [argOf (rd m .nd (rd m .va v)), F + 1, rd m .vb v, F + 1]) ?_ (fun j _ => (hE j).eval m₃ G₂ _ b
    (F + 1) _ (F + 1) _ S₃.inv (by rw [K₀.ghost.term]; exact hb) f₃ (Nat.le_refl _) (by omega) (rd_lt m .vb v)) ?_
  · simp only [argE]; ev; rw [K₀.fixed .nd (by decide), show (F + 1) % 2 ^ 64 = F + 1 by omega]; rfl
  rintro m₄ r ⟨G₄, S₄, -, ir, hr⟩
  have S := (S₁.trans S₀ (Nat.le_of_lt F1)).trans S₄ (by omega)
  have K := S.grow
  refine ⟨G₄, S, ir, fun W q A₀ b₀ a h h' g => ?_⟩
  obtain ⟨ps, us, ρ, h1, h2, h3, h4⟩ := fill_binder hk ht (h.back K hI.vals iv)
  obtain ⟨rfl, rfl⟩ := binder_inj h4
  refine hr W _ ⟨ps, us, Tree.push a ρ, K.ghost.inst h1, ?_, ?_, Tree.inst_close h2 _ _⟩ g
  · rintro (_ | i); exacts [h'.closed, h2 i]
  · rintro (_ | i) hi
    · exact h'
    · exact (h3 i (reads_binder.mpr (.inr hi))).fwd K hI.vals
        ((hI.vals v iv).args _ ((hI.vals v iv).cap hk ht (reads_binder.mpr (.inr hi)))).1

omit [Host B] in
theorem wp_newVar {y D k : Nat} (hk : k ≠ D) (hy : y ≠ k) (hB : Beyond B P) (hI : Inv m G B) (iD : Is m (l D))
    (hQ : ∀ m' l' G', (∀ F, Step m G B m' G' F) → Is m' (l' y) → IsVar m' (l' y) (l D) (l' k) → l k ≤ l' k →
      bnd m (l D) ≤ l' k → l' k < 2 ^ 16 → (∀ z, z ≠ y → z ≠ k → l' z = l z) → Q m' l') :
    wp P (fun _ => True) n (newVar y D k) Q m l := by
  refine wp_seq (wp_mono (Q' := fun m' l' => m = m' ∧ l k ≤ l' k ∧ bnd m (l D) ≤ l' k ∧ ∀ z, z ≠ k → l' z = l z) ?_ ?_)
  · refine wp_when (fun h => wp_set ?_) fun h => ?_
    · evloc [bndE] at h ⊢
      exact ⟨trivial, Nat.le_of_lt h, Nat.le_refl _, fun z hz => by rw [ite_eq_right hz]⟩
    · evloc [bndE] at h
      exact ⟨rfl, Nat.le_refl _, Nat.not_lt.mp h, fun _ _ => rfl⟩
  rintro _ l₁ ⟨rfl, h1, h2, h3⟩
  refine wp_seq (wp_need fun h4 => ?_)
  evloc at h4
  have eD := h3 D hk.symm
  refine call_to (vs := [5 * 2 ^ 28 + (l₁ k + 1), l D, l₁ k, 0, 0]) ?_ (fun j _ => (hB.eval j).intern m G _ _ _ 0 0 hI
    (by omega) (by omega) (by omega) (by have := hI.is_lt iD; omega) (by omega) (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
    fun m' v K e1 e2 e3 e4 e5 _ => ?_) ?_
  · evloc [eD]
    rw [show (5 * 2 ^ 28 + (l₁ k + 1) % 2 ^ 64) % 2 ^ 64 = 5 * 2 ^ 28 + (l₁ k + 1) by omega]
  · refine .var (by omega) (e3 ▸ K.is iD) ?_ (by omega)
    rw [e3, K.bnd iD]; omega
  rintro m' r ⟨G', S, ir, e1, e2, e3, e4, -⟩
  refine hQ m' _ G' S ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [set, ite_true, ite_eq_right (Ne.symm hy)]
  · exact ir
  · exact ⟨by omega, e3, e4⟩
  · exact h1
  · exact h2
  · omega
  · exact fun z h6 h7 => by rw [ite_eq_right h6]; exact h3 z h7

theorem isproof_ok (hP : Mine P) (hB : Beyond B P) (n : Nat) : ∀ m G v, Inv m G B → Is m v → border ≤ sp → sp ≤ 2 ^ 31 →
    Runs P n .isproof [v, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → kind m v ≠ 11 ∧ ProofV m G B v) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m G v hI iv hs hsp
  have no : ∀ {m'} {l : Loc} {G'}, Step m G B m' G' sp → wp P (fun _ => True) n (0 ≔ #0)
      (fun m' l => ∃ G', Step m G B m' G' sp ∧ (l 0 ≠ 0 → kind m v ≠ 11 ∧ ProofV m G B v)) m' l := fun S =>
    wp_set ⟨_, S, fun h => absurd rfl h⟩
  refine hP.run (wp_seq (wp_set (wp_ite (fun h => wp_set ⟨G, .refl hI _, fun _ => ?_⟩) fun h1 => wp_ite (fun _ => no (.refl hI _))
    fun h2 => wp_ite (fun h3 => ?_) fun h3 => ?_)))
  all_goals ev
  · refine ⟨by unfold kind; omega, fun W t f _ => ?_⟩
    have : kind m v = 12 := h
    cases f <;> first | assumption | omega
  · have k6 : kind m v = 6 := h3
    refine wp_seq (call_to (vs := [v, sp]) rfl (fun _ _ => eqdom_ok hP hB.eval hI iv (.inl k6) hsp) ?_)
    rintro m₁ D ⟨G₁, S₁, iD, hD, hb⟩
    rw [k6] at hb
    have K₁ := S₁.grow
    refine wp_seq (wp_set (wp_seq (wp_newVar (by decide) (by decide) hB S₁.inv iD ?_)))
    rintro m₂ l' G₂ S₂ iy hy b1 b2 - q
    have q0 := q 0 (by decide) (by decide); have q1 := q 1 (by decide) (by decide)
    ev
    have K₂ := (S₂ 0).grow
    have K := K₁.trans K₂
    have iv₂ := K.is iv
    refine wp_seq (call_to (vs := [v, l' 5, sp]) (by ev; rw [q0, q1]) (fun _ _ => cod_ok hP hB.eval (S₂ 0).inv iv₂
      (.inl ((K.kind iv).trans k6)) iy hsp) ?_)
    rintro m₃ C ⟨G₃, S₃, iC, hC⟩
    have K₃ := S₃.grow
    have K' := K.trans K₃
    refine call_to (vs := [C, sp]) (by ev; rw [q1]) (fun j hj => ih j hj m₃ G₃ C S₃.inv iC hs hsp) ?_
    rintro m₄ r ⟨G₄, S₄, hr⟩
    refine ⟨G₄, ((S₁.trans (S₂ sp) (Nat.le_refl _)).trans S₃ (Nat.le_refl _)).trans S₄ (Nat.le_refl _), fun h0 =>
      ⟨by omega, ProofV.back K' hI.vals iv ?_⟩⟩
    have V₁ := S₁.inv.vals
    have V₂ := (S₂ 0).inv.vals
    have K₁₃ := K₂.trans K₃
    refine ProofV.lam (k := l' 4) (y := l' 5) (D := D) (C := C) S₃.inv.vals (K'.is iv) (by rw [K'.bnd iv, ← K₁.bnd iv]; exact b1)
      (hb.fwd K₁₃ V₁ (K₁.is iv)) (hD.fwd K₁₃ V₁ (K₁.is iv) iD) (K₁₃.is iD) (by rw [K₁₃.bnd iD]; exact b2)
      (hy.fwd K₃ iy) hC (hr h0).2
  · refine wp_seq (call_to (vs := [v, sp]) rfl (fun j _ => hB.typeof j m G v sp hI iv hs hsp) ?_)
    rintro m₁ T ⟨G₁, S₁, hT⟩
    refine wp_ite (fun _ => no S₁) fun h4 => ?_
    ev
    obtain ⟨T0, kT⟩ := not_or.mp h4
    obtain ⟨iT, hT⟩ := hT T0
    refine wp_seq (call_to (vs := [T, sp]) rfl (fun j _ => hB.typeof j m₁ G₁ T sp S₁.inv iT hs hsp) ?_)
    rintro m₂ S ⟨G₂, S₂, hS⟩
    have S₀₂ := S₁.trans S₂ (Nat.le_refl _)
    refine wp_ite (fun _ => no S₀₂) fun h5 => ?_
    ev
    obtain ⟨iS, hS⟩ := hS h5
    refine wp_seq (call_to (vs := [S, sp]) rfl (fun j _ => hB.whnf j m₂ G₂ S sp S₂.inv iS hs hsp) ?_)
    rintro m₃ r ⟨G₃, S₃, hr⟩
    have S₀₃ := S₀₂.trans S₃ (Nat.le_refl _)
    refine wp_ite (fun h6 => wp_set ⟨G₃, S₀₃, fun _ => ⟨h2, ?_⟩⟩) fun _ => no S₀₃
    ev
    obtain ⟨r0, kr, zr⟩ := h6
    have kr : kind m₃ r = 1 := kr
    obtain ⟨ir, hr⟩ := hr.red r0 (S₃.grow.kind iS)
    have V := S₃.inv.vals
    refine ProofV.back S₀₃.grow hI.vals iv (.of_sort (T := T) (S := S) (r := r)
      (hT.fwd (S₂.grow.trans S₃.grow) S₁.inv.vals (S₁.grow.is iv) iT) ?_ (hS.fwd S₃.grow S₂.inv.vals (S₂.grow.is iT) iS) hr
      (by omega) fun W u f => ?_)
    · rw [(S₂.grow.trans S₃.grow).kind iT]; exact kT
    · cases f with
      | leaf _ _ e _ => rw [kr, zr] at e; exact Host.zero S₃.inv.tabs e
      | clo _ h => omega
      | _ => omega

theorem eqfun_ok (hP : Mine P) (hB : Beyond B P) (hI : Inv m G B) (iv : Is m v) (hs : border ≤ sp) (hsp : sp ≤ 2 ^ 31) :
    Runs P n .eqfun [v, sp] m fun m' D => ∃ G', Step m G B m' G' sp ∧ (D ≠ 0 → kind m v ≠ 11 ∧ Is m' D ∧ FunV m' G' B v D) := by
  have no : ∀ {m'} {l : Loc} {G'}, Step m G B m' G' sp → wp P (fun _ => True) n (0 ≔ #0) (fun m' l => ∃ G', Step m G B m' G' sp ∧
      (l 0 ≠ 0 → kind m v ≠ 11 ∧ Is m' (l 0) ∧ FunV m' G' B v (l 0))) m' l := fun S => wp_set ⟨_, S, fun h => absurd rfl h⟩
  refine hP.run (wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun _ => no (.refl hI _)) fun h2 => ?_)
  all_goals ev
  · have k6 : kind m v = 6 := h1
    refine call_to (vs := [v, sp]) rfl (fun _ _ => eqdom_ok hP hB.eval hI iv (.inl k6) hsp) ?_
    rintro m₁ D ⟨G₁, S₁, iD, hD, hb⟩
    rw [k6] at hb
    exact ⟨G₁, S₁, fun _ => ⟨by omega, iD, .lam hb hD⟩⟩
  · refine wp_seq (call_to (vs := [v, sp]) rfl (fun j _ => hB.typeof j m G v sp hI iv hs hsp) ?_)
    rintro m₁ T ⟨G₁, S₁, hT⟩
    refine wp_ite (fun _ => no S₁) fun T0 => ?_
    ev
    obtain ⟨iT, hT⟩ := hT T0
    refine wp_seq (call_to (vs := [T, sp]) rfl (fun j _ => hB.whnf j m₁ G₁ T sp S₁.inv iT hs hsp) ?_)
    rintro m₂ r ⟨G₂, S₂, hr⟩
    have S₀₂ := S₁.trans S₂ (Nat.le_refl _)
    refine wp_ite (fun h6 => ?_) fun _ => no S₀₂
    ev
    obtain ⟨r0, kr⟩ := h6
    have kr : kind m₂ r = 7 := kr
    obtain ⟨ir, hr⟩ := hr.red r0 (S₂.grow.kind iT)
    refine call_to (vs := [r, sp]) rfl (fun _ _ => eqdom_ok hP hB.eval S₂.inv ir (.inr kr) hsp) ?_
    rintro m₃ D ⟨G₃, S₃, iD, hD, hb⟩
    rw [kr] at hb
    have K := S₂.grow.trans S₃.grow
    refine ⟨G₃, S₀₂.trans S₃ (Nat.le_refl _), fun _ => ⟨h2, iD, .of_type (T := T) (T' := r) ?_ ?_ ?_ hb hD⟩⟩
    · exact hT.fwd K S₁.inv.vals (S₁.grow.is iv) iT
    · exact hr.fwd S₃.grow S₂.inv.vals (S₂.grow.is iT) ir
    · rw [S₃.grow.kind ir]; omega

end Soulgem.R
