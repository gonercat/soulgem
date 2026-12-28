module

public import Soulgem.Checker.Equality.RuleOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}
  {l : Loc} {a b v y : Nat} {Q : Mem → Loc → Prop}

omit [Host B] in
theorem vsp_put (h : Inv m G B) {x : Nat} (hx : x ≤ 2 ^ 31) : Inv (wr m .gl 3 x) G B ∧ Grow m G (wr m .gl 3 x) G ∧
    vsp (wr m .gl 3 x) = x ∧ ∀ j, rd (wr m .gl 3 x) .st j = rd m .st j := by
  have e : vsp (wr m .gl 3 x) = x := by
    unfold vsp; rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)
  obtain ⟨a1, a2⟩ := h.quiet (m' := wr m .gl 3 x) (fun c _ _ h3 j => rd_wr_col h3 _ _ _ _)
    (fun i h1 h2 => rd_wr_ne _ _ _ (by omega)) (by rw [e]; exact hx)
  exact ⟨a1, a2, e, fun j => rd_wr_col (by decide) _ _ _ _⟩

omit [Tabs B] [Host B] in
theorem app_val (K : Grow m G m' G') (V : Vals m G) (ia : Is m a) {C : Nat}
    (h : Ok (B := B) m' G' (Ap m' G' (fun W t => Fill m G W a t) [y]) C) : AppV m' G' B a y C :=
  fun W t u h1 h2 g => h.2 W _ ⟨t, [u], h1.back K V ia, .cons ⟨h2.closed, .inr h2⟩ .nil, rfl⟩ g

theorem eqext_ok (hP : Mine P) (hB : Beyond B P) : Stays B P .eqext := by
  intro m₀ G as n hI₀
  refine hP.run (wp_seq (wp_noPair hI₀ fun m hI => ?_))
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib⟩ => ?_) fun _ => wp_no hI
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  refine wp_seq (call_to (vs := [a, border]) (by ev; rw [ea]) (fun _ _ => eqfun_ok hP hB hI ia border_ok.1 border_ok.2) ?_)
  rintro m₁ D ⟨G₁, S₁, hD⟩
  refine wp_ite (fun _ => wp_no S₁.inv) fun D0 => ?_
  ev
  obtain ⟨ka, iD, hD⟩ := hD D0
  have K₁ := S₁.grow
  refine wp_seq (call_to (vs := [b, border]) (by ev; rw [eb]) (fun _ _ =>
    eqfun_ok hP hB S₁.inv (K₁.is ib) border_ok.1 border_ok.2) ?_)
  rintro m₂ E ⟨G₂, S₂, hE⟩
  refine wp_ite (fun _ => wp_no S₂.inv) fun E0 => ?_
  ev
  obtain ⟨kb, iE, hE⟩ := hE E0
  have K₂ := S₂.grow
  have K₀₂ := K₁.trans K₂
  refine wp_seq (wp_set (wp_seq (wp_upTo fun l₃ u1 u2 q => wp_seq (wp_newVar (by decide) (by decide) hB S₂.inv ?_ ?_))))
  · rw [q 2 (by decide)]; exact K₂.is iD
  intro m₃ l₄ G₃ S₃ iy hy b1 b2 _ q'
  have r : ∀ z, z ≠ 7 → z ≠ 4 → l₄ z = set (set l 2 D) 3 E z := fun z h1 h2 => (q' z h2 h1).trans ((q z h1).trans
    (by simp only [set, ite_eq_right h1]))
  have r0 : l₄ 0 = a := (r 0 (by decide) (by decide)).trans ea
  have r1 : l₄ 1 = b := (r 1 (by decide) (by decide)).trans eb
  have r2 : l₄ 2 = D := r 2 (by decide) (by decide)
  have r3 : l₄ 3 = E := r 3 (by decide) (by decide)
  have q2 : l₃ 2 = D := q 2 (by decide)
  have ba : bnd m₂ a ≤ l₄ 7 := by
    have : bnd m₂ a ≤ l₃ 7 := by evloc [bndE, ea] at u1; exact u1
    omega
  have bb : bnd m₂ b ≤ l₄ 7 := by
    have : bnd m₂ b ≤ l₃ 7 := by evloc [bndE, eb] at u2; exact u2
    omega
  rw [q2] at hy b2
  clear u1 u2 q q' b1 r q2
  generalize r4 : l₄ 4 = y at *
  generalize l₄ 7 = k at *
  have K₃ := (S₃ 0).grow
  have K₀₃ := K₀₂.trans K₃
  refine wp_seq (wp_set (wp_seq (wp_need fun h31 => wp_seq (wp_store (wp_seq (wp_store (wp_seq ?_)))))))
  ev
  have hv := (S₃ 0).inv.vsp
  generalize ep : rd m₃ .gl 3 = p at *
  have hv : p ≤ 2 ^ 31 := by rw [← ep]; exact hv
  rw [r4] at *
  rw [show (p + 1) % 2 ^ 64 = p + 1 by omega] at *
  obtain ⟨I₄, K₄, q₄, e₄⟩ := st_put (S₃ 0).inv (i := p) (x := y) (by omega)
  obtain ⟨I₅, K₅, v₅, e₅⟩ := vsp_put I₄ (x := p + 1) (by omega)
  have K₃₅ := K₄.trans K₅
  have s₅ : rd (wr (wr m₃ .st p y) .gl 3 (p + 1)) .st p = y := by
    rw [e₅, e₄ _ (by omega), ite_eq_left rfl]; exact Nat.mod_eq_of_lt (by have := (S₃ 0).inv.is_lt iy; omega)
  generalize wr (wr m₃ .st p y) .gl 3 (p + 1) = m₅ at *
  have iy₅ := K₃₅.is iy
  have vec1 : ∀ m : Mem, vec m p 1 = [rd m .st p] := fun m => by simp [vec]
  refine (call_to (vs := [a, p, 1, border]) (by ev; rw [r0]) (fun j _ => (hB.eval j).apply m₅ G₃ a p 1 border
    (fun W t => Fill m₅ G₃ W a t) I₅ ⟨K₃₅.is (K₀₃.is ia), fun W s h _ => ⟨s, h, .refl s⟩⟩ (by omega)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    rw [Nat.add_zero, s₅]; exact iy₅) border_ok.2) ?_)
  rintro m₆ C ⟨G₆, S₆, hC⟩
  rw [vec1, s₅] at hC
  have K₆ := S₆.grow
  have s₆ : rd m₆ .st p = y := (S₆.st p (by omega)).trans s₅
  have K₀₆ := (K₀₃.trans K₃₅).trans K₆
  refine wp_seq (call_to (vs := [b, p, 1, border]) (by ev; rw [r1]) (fun j _ => (hB.eval j).apply m₆ G₆ b p 1 border
    (fun W t => Fill m₆ G₆ W b t) S₆.inv ⟨K₀₆.is ib, fun W s h _ => ⟨s, h, .refl s⟩⟩ (by rw [S₆.vsp]; omega)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    rw [Nat.add_zero, s₆]; exact K₆.is iy₅) border_ok.2) ?_)
  rintro m₇ C' ⟨G₇, S₇, hC'⟩
  rw [vec1, s₆] at hC'
  have K₇ := S₇.grow
  refine wp_seq (wp_store ?_)
  ev
  obtain ⟨I₈, K₈, -, -⟩ := vsp_put S₇.inv (x := p) hv
  generalize wr m₇ .gl 3 p = m₈ at *
  have K₃₈ := (K₃₅.trans K₆).trans (K₇.trans K₈)
  have K₂₈ := K₃.trans K₃₈
  have K₁₈ := K₂.trans K₂₈
  have K₀₈ := K₁.trans K₁₈
  refine wp_mono (goal2_ok hP I₈ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun _ _ ⟨G', S⟩ => ⟨G', S.inv⟩) <;> ev
  · rw [r0]; exact K₀₈.is ia
  · rw [r1]; exact K₀₈.is ib
  · rw [r2]; exact K₁₈.is iD
  · rw [r3]; exact K₂₈.is iE
  · exact (K₇.trans K₈).is hC.1
  · exact K₈.is hC'.1
  rw [r0, r1, r2, r3]
  intro h1 h2
  have V₁ := S₁.inv.vals
  have V₂ := S₂.inv.vals
  refine .ext (k := k) (y := y) (D := D) (E := E) (C := C) (C' := C') I₈.vals (K₀₈.is ia) ?_ (K₀₈.is ib) ?_ ?_ ?_
    (hD.fwd K₁₈ V₁ (K₁.is ia) iD) (hE.fwd K₂₈ V₂ (K₀₂.is ib) iE) (K₁₈.is iD) ?_ (hy.fwd K₃₈ iy) ?_ ?_ h1 h2
  · rw [K₂₈.bnd (K₀₂.is ia)]; exact ba
  · rw [K₂₈.bnd (K₀₂.is ib)]; exact bb
  · rw [K₀₈.kind ia]; exact ka
  · rw [K₁₈.kind (K₁.is ib)]; exact kb
  · rw [K₂₈.bnd (K₂.is iD)]; exact b2
  · exact (app_val K₆ I₅.vals (K₃₅.is (K₀₃.is ia)) hC).fwd (K₇.trans K₈) S₆.inv.vals (K₀₆.is ia) (K₆.is iy₅) hC.1
  · exact (app_val K₇ S₆.inv.vals (K₀₆.is ib) hC').fwd K₈ S₇.inv.vals (K₇.is (K₀₆.is ib)) (K₇.is (K₆.is iy₅)) hC'.1

omit [Host B] in
theorem proj_ok (hB : Beyond B P) (hI : Inv m G B) (iv : Is m v) {z i q : Nat} {S : Name} (hz : G.name z = some S)
    (z32 : z < 2 ^ 32) (i32 : i < 2 ^ 32) (hq : q ≤ 2 ^ 31) (e : rd m .st q = v) :
    Runs P n .intern [10 * 2 ^ 28 + 2 ^ 16 + bnd m v, z, i, q, 1] m fun m' r =>
      ∃ G', (∀ F, Step m G B m' G' F) ∧ Is m' r ∧ IsProj m' r z i v := by
  have hb : bnd m v < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have one : ∀ {m' r}, cnt m' r = 1 → arg m' r 0 = rd m' .vc r := fun h => by rw [arg, ite_eq_left h]
  have hh : (10 * 2 ^ 28 + 2 ^ 16 + bnd m v) / 2 ^ 28 = 10 ∧ (10 * 2 ^ 28 + 2 ^ 16 + bnd m v) % 2 ^ 16 = bnd m v := by omega
  refine wp_mono ((hB.eval n).intern m G _ z i q 1 hI (by omega) (by omega) (by omega) z32 i32 hq
    (fun j hj => by obtain rfl : j = 0 := by omega
                    rw [Nat.add_zero, e]; exact iv) fun m' r K h1 h2 h3 h4 h5 h6 => ?_) ?_
  · have h6 := h6 0 (by decide)
    rw [one h2, Nat.add_zero, e] at h6
    exact .proj (h1.trans hh.1) (by rw [h3]; exact K.ghost.name hz) (by rw [h6]; exact K.is iv)
      (by rw [h6, K.bnd iv, ← hh.2]; exact h5)
  · rintro m' l ⟨G', S', ir, h1, h2, h3, h4, h5, -⟩
    have h5 := h5 0 (by decide)
    rw [one h2, Nat.add_zero, e] at h5
    exact ⟨G', S', ir, h1.trans hh.1, h3, h4, h5⟩

theorem eqstruct_ok (hP : Mine P) (hB : Beyond B P) : Stays B P .eqstruct := by
  intro m₀ G as n hI₀
  refine hP.run (wp_seq (wp_noPair hI₀ fun m hI => ?_))
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib, ka, kb⟩ => ?_) fun _ => wp_no hI
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  have ka : kind m a ≠ 11 := ka
  have kb : kind m b ≠ 11 := kb
  refine wp_seq (call_to (vs := [a, border]) (by ev; rw [ea]) (fun j _ =>
    hB.typeof j m G a border hI ia border_ok.1 border_ok.2) ?_)
  rintro m₁ A ⟨G₁, S₁, hA⟩
  refine wp_ite (fun _ => wp_no S₁.inv) fun A0 => ?_
  ev
  obtain ⟨iA, hA⟩ := hA A0
  have K₁ := S₁.grow
  refine wp_seq (call_to (vs := [b, border]) (by ev; rw [eb]) (fun j _ =>
    hB.typeof j m₁ G₁ b border S₁.inv (K₁.is ib) border_ok.1 border_ok.2) ?_)
  rintro m₂ A' ⟨G₂, S₂, hA'⟩
  refine wp_ite (fun _ => wp_no S₂.inv) fun A0' => ?_
  ev
  obtain ⟨iA', hA'⟩ := hA' A0'
  have K₂ := S₂.grow
  refine wp_seq (call_to (vs := [A, border]) (by ev) (fun j _ =>
    hB.whnf j m₂ G₂ A border S₂.inv (K₂.is iA) border_ok.1 border_ok.2) ?_)
  rintro m₃ T ⟨G₃, S₃, hT⟩
  refine wp_ite (fun _ => wp_no S₃.inv) fun T0 => ?_
  ev
  have K₃ := S₃.grow
  obtain ⟨iT, hT⟩ := hT.red T0 (K₃.kind (K₂.is iA))
  refine wp_seq (call_to (vs := [T]) (by ev) (fun j _ => hB.structof j m₃ G₃ T S₃.inv iT) ?_)
  rintro m' r ⟨e₄, hr⟩
  subst m'
  refine wp_ite (fun _ => wp_no S₃.inv) fun r0 => ?_
  ev
  obtain ⟨r32, kT, S, hz, hS⟩ := hr r0
  have z32 : rd m₃ .va T < 2 ^ 32 := rd_lt m₃ .va T
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h31 => wp_seq (wp_store
    (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_set (wp_seq ?_)))))))))))))))))))))
  ev
  have hv := S₃.inv.vsp
  rw [ea, eb]
  rw [show (r + 2 ^ 64 - 1) % 2 ^ 64 = r - 1 by omega] at *
  generalize r - 1 = c at *
  generalize rd m₃ .va T = z at *
  generalize ep : rd m₃ .gl 3 = p at *
  have hv : p ≤ 2 ^ 31 := by rw [← ep]; exact hv
  obtain ⟨c29, h31⟩ := h31
  rw [show (p + c * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = p + 2 * c by omega, show (p + 2 * c + 2) % 2 ^ 64 = p + 2 * c + 2 by omega,
    show (p + 1) % 2 ^ 64 = p + 1 by omega] at *
  generalize hq : p + 2 * c + 2 = q at *
  rw [show (q + 1) % 2 ^ 64 = q + 1 by omega, show (q + 2) % 2 ^ 64 = q + 2 by omega] at *
  obtain ⟨I₅, K₅, -, e₅⟩ := st_put S₃.inv (i := p) (x := A) (by omega)
  obtain ⟨I₆, K₆, -, e₆⟩ := st_put I₅ (i := p + 1) (x := A') (by omega)
  obtain ⟨I₇, K₇, -, e₇⟩ := st_put I₆ (i := q) (x := a) (by omega)
  obtain ⟨I₈, K₈, -, e₈⟩ := st_put I₇ (i := q + 1) (x := b) (by omega)
  obtain ⟨I₉, K₉, v₉, e₉⟩ := vsp_put I₈ (x := q + 2) (by omega)
  have K₄₉ := ((K₅.trans K₆).trans (K₇.trans K₈)).trans K₉
  have K₃₉ := K₄₉
  have K₂₉ := K₃.trans K₃₉
  have K₁₉ := K₂.trans K₂₉
  have K₀₉ := K₁.trans K₁₉
  have lt : ∀ {v}, Is _ v → v % 2 ^ 32 = v := fun h => Nat.mod_eq_of_lt (by have := I₉.is_lt h; omega)
  generalize hm : wr (wr (wr (wr (wr m₃ _ _ _) _ _ _) _ _ _) _ _ _) _ _ _ = m₉ at *
  have f0 : rd m₉ .st p = A := by
    rw [e₉, e₈ _ (by omega), ite_eq_right (by omega), e₇ _ (by omega), ite_eq_right (by omega), e₆ _ (by omega),
      ite_eq_right (by omega), e₅ _ (by omega), ite_eq_left rfl, lt (K₁₉.is iA)]
  have f1 : rd m₉ .st (p + 1) = A' := by
    rw [e₉, e₈ _ (by omega), ite_eq_right (by omega), e₇ _ (by omega), ite_eq_right (by omega), e₆ _ (by omega),
      ite_eq_left rfl, lt (K₂₉.is iA')]
  have f2 : rd m₉ .st q = a := by
    rw [e₉, e₈ _ (by omega), ite_eq_right (by omega), e₇ _ (by omega), ite_eq_left rfl, lt (K₀₉.is ia)]
  have f3 : rd m₉ .st (q + 1) = b := by rw [e₉, e₈ _ (by omega), ite_eq_left rfl, lt (K₀₉.is ib)]
  clear e₅ e₆ e₇ e₈ e₉ I₅ I₆ I₇ I₈ K₅ K₆ K₇ K₈ K₉ hm lt
  refine wp_loop (fun m' l => ∃ G', Inv m' G' B ∧ Grow m₉ G₃ m' G' ∧ vsp m' = q + 2 ∧ (l 0 = a ∧ l 1 = b ∧ l 5 = c ∧
    l 6 = z ∧ l 7 = p ∧ l 9 = q ∧ l 8 ≤ c) ∧ (rd m' .st p = A ∧ rd m' .st (p + 1) = A' ∧ rd m' .st q = a ∧
      rd m' .st (q + 1) = b) ∧ ∀ i < l 8, (Is m' (rd m' .st (p + 2 * i + 2)) ∧ IsProj m' (rd m' .st (p + 2 * i + 2)) z i a) ∧
        Is m' (rd m' .st (p + 2 * i + 3)) ∧ IsProj m' (rd m' .st (p + 2 * i + 3)) z i b) ?_ ?_ ?_
  · exact ⟨G₃, I₉, .refl _ _, v₉, ⟨ea, eb, rfl, rfl, rfl, rfl, Nat.zero_le _⟩, ⟨f0, f1, f2, f3⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · clear f0 f1 f2 f3 v₉
    rintro k - m' l₁ ⟨G', I, K, hv', ⟨k0, k1, k5, k6, k7, k9, k8⟩, ⟨f0, f1, f2, f3⟩, hf⟩ h8
    ev
    rw [k5] at h8
    have ia' := K.is (K₀₉.is ia)
    have ib' := K.is (K₀₉.is ib)
    have hz' := K.ghost.name (K₄₉.ghost.name hz)
    have hb : ∀ m v, bnd m v < 2 ^ 16 := fun _ _ => Nat.mod_lt _ (by decide)
    refine wp_seq (call_to (vs := [10 * 2 ^ 28 + 2 ^ 16 + bnd m' a, z, l₁ 8, q, 1]) ?_ (fun _ _ =>
      proj_ok hB I ia' hz' z32 (by omega) (by omega) f2) ?_)
    · ev; rw [k0, k6, k9, show rd m' .vh a % 2 ^ 16 = bnd m' a from rfl,
        Nat.mod_eq_of_lt (by have := hb m' a; omega)]
    rintro m₁₀ x ⟨G₁₀, S₁₀, ix, hx⟩
    refine wp_seq (wp_store (wp_seq ?_))
    ev
    have ej : ∀ d < 4, ((p + l₁ 8 * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 + d) % 2 ^ 64 = p + 2 * l₁ 8 + d := fun d hd => by omega
    rw [k7, ej 2 (by decide)]
    obtain ⟨I₁₁, K₁₁, q₁₁, e₁₁⟩ := st_put (S₁₀ 0).inv (i := p + 2 * l₁ 8 + 2) (x := x) (by omega)
    generalize wr m₁₀ .st _ x = m₁₁ at *
    have x32 : x % 2 ^ 32 = x := Nat.mod_eq_of_lt (by have := (S₁₀ 0).inv.is_lt ix; omega)
    have s₁₁ : ∀ j < q + 2, rd m₁₁ .st j = if j = p + 2 * l₁ 8 + 2 then x else rd m' .st j := fun j hj => by
      rw [e₁₁ j (by omega), x32]; split
      · rfl
      · exact (S₁₀ 0).st j (by omega)
    have K' := (S₁₀ 0).grow.trans K₁₁
    refine call_to (vs := [10 * 2 ^ 28 + 2 ^ 16 + bnd m₁₁ b, z, l₁ 8, q + 1, 1]) ?_ (fun _ _ =>
      proj_ok hB I₁₁ (K'.is ib') (K'.ghost.name hz') z32 (by omega) (by omega) (by
        rw [s₁₁ _ (by omega), ite_eq_right (by omega)]; exact f3)) ?_
    · ev; rw [k1, k6, k9, show rd m₁₁ .vh b % 2 ^ 16 = bnd m₁₁ b from rfl,
        Nat.mod_eq_of_lt (by have := hb m₁₁ b; omega), show (q + 1) % 2 ^ 64 = q + 1 by omega]
    rintro m₁₂ y ⟨G₁₂, S₁₂, iy, hy⟩
    refine wp_seq (wp_store (wp_set ?_))
    ev
    rw [k7, ej 3 (by decide), show (l₁ 8 + 1) % 2 ^ 64 = l₁ 8 + 1 by omega]
    obtain ⟨I₁₃, K₁₃, q₁₃, e₁₃⟩ := st_put (S₁₂ 0).inv (i := p + 2 * l₁ 8 + 3) (x := y) (by omega)
    generalize wr m₁₂ .st _ y = m₁₃ at *
    have y32 : y % 2 ^ 32 = y := Nat.mod_eq_of_lt (by have := (S₁₂ 0).inv.is_lt iy; omega)
    have v₁₁ : vsp m₁₁ = q + 2 := (q₁₁ _ (by decide) 3).trans ((S₁₀ 0).vsp.trans hv')
    have s₁₃ : ∀ j < q + 2, rd m₁₃ .st j = if j = p + 2 * l₁ 8 + 3 then y else
        if j = p + 2 * l₁ 8 + 2 then x else rd m' .st j := fun j hj => by
      rw [e₁₃ j (by omega), y32, ← s₁₁ j hj]; split
      · rfl
      · exact (S₁₂ 0).st j (by omega)
    have Ky := (S₁₂ 0).grow.trans K₁₃
    have Kx := K₁₁.trans Ky
    have K'' := K'.trans Ky
    refine ⟨G₁₂, I₁₃, K.trans K'', (q₁₃ _ (by decide) 3).trans ((S₁₂ 0).vsp.trans v₁₁),
      ⟨k0, k1, k5, k6, rfl, k9, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
    · rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact f0
    · rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact f1
    · rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact f2
    · rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact f3
    · by_cases e : i = l₁ 8
      · subst e
        rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_left rfl, s₁₃ _ (by omega), ite_eq_left rfl]
        exact ⟨⟨Kx.is ix, hx.fwd Kx ix⟩, K₁₃.is iy, hy.fwd K₁₃ iy⟩
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf i (by omega)
        rw [s₁₃ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), s₁₃ _ (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact ⟨⟨K''.is h1, h2.fwd K'' h1⟩, K''.is h3, h4.fwd K'' h3⟩
  · clear f0 f1 f2 f3 v₉
    rintro m' l₁ ⟨G', I, K, hv', ⟨k0, k1, k5, k6, k7, k9, k8⟩, ⟨f0, f1, f2, f3⟩, hf⟩ h8
    refine wp_seq (wp_store ?_)
    ev
    have h8 : l₁ 8 = c := by omega
    rw [h8] at hf
    rw [k7]
    obtain ⟨I', K', v', e'⟩ := vsp_put I (x := p) hv
    generalize wr m' .gl 3 p = m'' at *
    have K₁' := K₁₉.trans (K.trans K')
    have K₂' := K₂₉.trans (K.trans K')
    have K₃' := K₃₉.trans (K.trans K')
    have K₄' := K₄₉.trans (K.trans K')
    have K₀' := K₁.trans K₁'
    refine call_to (vs := [a, b, p, c + 1]) (by ev; rw [k0, k1, k5, k7, show (c + 1) % 2 ^ 64 = c + 1 by omega])
      (fun _ _ => eqgoal_ok (p := p) (c := c + 1) hP I' (K₀'.is ia) (K₀'.is ib) (by omega) (fun i hi => ?_) fun h => ?_)
      fun _ _ h => ⟨G', h.2⟩
    · cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, e', e', f0, f1]; exact ⟨K₁'.is iA, K₂'.is iA'⟩
      | succ i =>
        obtain ⟨⟨h1, _⟩, h3, _⟩ := hf i (by omega)
        rw [e', e', show p + 2 * (i + 1) = p + 2 * i + 2 by omega]; exact ⟨K'.is h1, K'.is h3⟩
    · have h0 := h 0 (Nat.succ_pos c)
      rw [Nat.mul_zero, Nat.add_zero, e', e', f0, f1] at h0
      refine .struct (A := A) (A' := A') (T := T) (z := z) (n := c) (S := S) ?_ ?_ (hA.fwd K₁' S₁.inv.vals (K₁.is ia) iA)
        (hA'.fwd K₂' S₂.inv.vals (K₂.is (K₁.is ib)) iA') (hT.fwd K₃' S₃.inv.vals (K₃.is (K₂.is iA)) iT) ?_
        (hS.fwd K₄' S₃.inv.vals iT) (K₄'.ghost.name hz) h0 fun i hi => ?_
      · rw [K₀'.kind ia]; exact ka
      · rw [K₀'.kind ib]; exact kb
      · rw [K₃'.kind iT]; omega
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf i hi
        have := h (i + 1) (by omega)
        rw [e', e', show p + 2 * (i + 1) = p + 2 * i + 2 by omega] at this
        exact ⟨_, _, h2.fwd K' h1, h4.fwd K' h3, this⟩

theorem eqone_ok (hP : Mine P) (hB : Beyond B P) : Stays B P .eqone := by
  intro m₀ G as n hI₀
  refine hP.run (wp_seq (wp_noPair hI₀ fun m hI => ?_))
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib, ka, kb⟩ => ?_) fun _ => wp_no hI
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  have ka : kind m a ≠ 11 := ka
  have kb : kind m b ≠ 11 := kb
  refine wp_seq (call_to (vs := [a, border]) (by ev; rw [ea]) (fun j _ =>
    hB.typeof j m G a border hI ia border_ok.1 border_ok.2) ?_)
  rintro m₁ D ⟨G₁, S₁, hD⟩
  refine wp_ite (fun _ => wp_no S₁.inv) fun D0 => wp_ite (fun _ => wp_no S₁.inv) fun kD => ?_
  ev
  have kD : kind m₁ D ≠ 11 := kD
  obtain ⟨iD, hD⟩ := hD D0
  have K₁ := S₁.grow
  refine wp_seq (call_to (vs := [b, border]) (by ev; rw [eb]) (fun j _ =>
    hB.typeof j m₁ G₁ b border S₁.inv (K₁.is ib) border_ok.1 border_ok.2) ?_)
  rintro m₂ E ⟨G₂, S₂, hE⟩
  refine wp_ite (fun _ => wp_no S₂.inv) fun E0 => ?_
  ev
  obtain ⟨iE, hE⟩ := hE E0
  have K₂ := S₂.grow
  refine wp_seq (wp_set (wp_seq (wp_newVar (by decide) (by decide) hB S₂.inv (by ev; exact K₂.is iD) ?_)))
  rintro m₃ l₃ G₃ S₃ ix hx - b1 - q
  ev
  have K₃ := (S₃ 0).grow
  refine wp_seq (wp_set (wp_seq (wp_newVar (by decide) (by decide) hB (S₃ 0).inv
    (by ev; rw [q 2 (by decide) (by decide)]; ev; exact K₃.is (K₂.is iD)) ?_)))
  rintro m₄ l₄ G₄ S₄ iy hy b2 b3 - q'
  ev
  have K₄ := (S₄ 0).grow
  have r : ∀ z, z ≠ 7 → z ≠ 6 → l₄ z = l₃ z := fun z h1 h2 => (q' z h1 h2).trans (by simp only [ite_eq_right h2])
  have r2 : l₃ 2 = D := by rw [q 2 (by decide) (by decide)]; ev
  have r0 : l₄ 0 = a := by rw [r 0 (by decide) (by decide), q 0 (by decide) (by decide)]; ev; exact ea
  have r1 : l₄ 1 = b := by rw [r 1 (by decide) (by decide), q 1 (by decide) (by decide)]; ev; exact eb
  have r3 : l₄ 3 = E := by rw [r 3 (by decide) (by decide), q 3 (by decide) (by decide)]; ev
  have r5 : l₄ 5 = l₃ 5 := r 5 (by decide) (by decide)
  have r6 : l₄ 2 = D := (r 2 (by decide) (by decide)).trans r2
  rw [r2] at hy b3
  generalize l₃ 5 = x at *
  generalize l₃ 4 = k at *
  generalize e7 : l₄ 7 = y at *
  generalize l₄ 6 = i at *
  have K₂₄ := K₃.trans K₄
  have K₁₄ := K₂.trans K₂₄
  have K₀₄ := K₁.trans K₁₄
  refine wp_mono (goal2_ok hP (S₄ 0).inv ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun _ _ ⟨G', S⟩ => ⟨G', S.inv⟩) <;> simp only [r0, r1, r3, r5, r6, e7]
  · exact K₀₄.is ia
  · exact K₀₄.is ib
  · exact K₁₄.is iD
  · exact K₂₄.is iE
  · exact K₄.is ix
  · exact iy
  intro h1 h2
  refine .one (k := k) (l := i) (S₄ 0).inv.vals ?_ ?_ ?_ (hD.fwd K₁₄ S₁.inv.vals (K₁.is ia) iD)
    (hE.fwd K₂₄ S₂.inv.vals (K₂.is (K₁.is ib)) iE) (K₁₄.is iD) ?_ (hx.fwd K₄ ix) (K₄.is ix) ?_ ?_ hy h1 h2
  · rw [K₀₄.kind ia]; exact ka
  · rw [K₀₄.kind ib]; exact kb
  · rw [K₁₄.kind iD]; exact kD
  · rw [K₂₄.bnd (K₂.is iD)]; exact b1
  · rw [K₄.bnd ix]; exact b2
  · rw [K₄.bnd (K₃.is (K₂.is iD))]; exact b3

end Soulgem.R
