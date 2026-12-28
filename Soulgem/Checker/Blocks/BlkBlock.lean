module

public import Soulgem.Checker.Blocks.BlkPlace

@[expose] public section

namespace Soulgem.R.Blk

def sortP (t : Exp) : Stmt := need (t ≺ #(2 ^ 31) ⋏ keptE t ⋏ .shr 58 (L .nd t) ≐ #49)

def leP (x : Nat) (t u : Exp) : Stmt :=
  sortP t ;; sortP u ;; .call x .linst ([idxE (L .nd t), me]) ;; .call (x + 1) .linst ([idxE (L .nd u), me]) ;; .call (x + 2) .lle ([&x, &(x + 1)]) ;;
    need (&(x + 2) ≐ #1)

def codesP : Stmt :=
  forP 7 (&2) (need (L .bs (at' (&0) 8 ⊞ &7) ≐ #0)) ;; forP 7 (at' (&0) 3) (need (L .bs (at' (&0) 8 ⊞ &2 ⊞ &7) ≐ #(2 ^ 16) ⊞ &7))

def indicesP : Stmt :=
  upto 7 (at' (&0) 3) (9 ≔ nth (at' (&0) 4) (&7) ;; 13 ≔ &2 ;; teleP 11 12 13 (at' (&9) 2) (at' (&9) 1) #noBound ;;
    .call 13 .bstep ([#0, &13, &2, #0, #0]) ;;
    (14 ≔ L .bs (&9) ;; termP (&14) ;; domsP 14 15 16 (at' (&9) 1) (at' (&9) 2) ;; need (&14 ≐ at' (&0) 5)))

def instsP : Stmt := upto 7 (at' (&0) 6) (9 ≔ nth (at' (&0) 7) (&7) ;; need (&9 ≺ #(2 ^ 32)) ;; .call 14 .bcont ([&9, &7, &3, at' (&0) 8, &0]))

def etaCtorP : Stmt :=
  need (L .bs (&10) ≺ #(2 ^ 31)) ;; upto 11 (L .bs (&10)) (12 ≔ L .bs (at' (&10) 2 ⊞ &11) ;; need (L .bs (&12) ≐ #0 ⋏ at' (&12) 4 ≐ #0) ;;
    12 ≔ at' (&10) 1 ⊞ .shl 1 (&11) ;; termP (L .bs (&12)) ;;
    onlyP 15 (L .bs (&12)) (&2 ⊞ #1 ⊞ &11) (&2 ⊞ #1 ⊞ &11) (at' (&10) 4) (L .bs (at' (&10) 15 ⊞ &11)) 1 ;; leP 16 (at' (&12) 1) (at' (&0) 5))

def etaP : Stmt :=
  upto 7 (at' (&0) 3) (9 ≔ nth (at' (&0) 4) (&7) ;; when (.not (at' (&9) 5 ≐ #0)) (need (at' (&9) 3 ≐ #1 ⋏ at' (&9) 1 ≐ #0) ;; 10 ≔ at' (&9) 4 ;; etaCtorP))

/-- `&0` is the block; `cont` checks the listed instances against the records of their containers, `own` the stored
types against the cells. -/
def bblockP (cont own : Stmt) : Stmt :=
  leP 5 (at' (&0) 5) (at' (&0) 5) ;; need (at' (&0) 3 ≺ #(2 ^ 16)) ;; cont ;;
  13 ≔ #0 ;; teleP 11 12 13 (at' (&0) 2) (at' (&0) 1) #noBound ;; 2 ≔ &13 ;; codesP ;; own ;; indicesP ;;
  13 ≔ &2 ;; typesP (at' (&0) 3) (at' (&0) 4) (at' (&0) 8) ;; 3 ≔ &13 ;; instsP ;;
  .call 14 .bgroup ([at' (&0) 3, at' (&0) 4, at' (&0) 8, at' (&0) 5, &3, &0]) ;; etaP ;; .call 0 .bstep ([#0, &3, #0, #0, #0])

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

omit [Stat B] [Need B] in
theorem wp_sortP (T : Terms B) (hI : Inv m G B) {t : Exp} {Q : Mem → Loc → Prop}
    (hQ : ∀ v, G.term (t.eval m l) = some (.sort v) → rd m .nd (t.eval m l) / 2 ^ 58 = 49 → Q m l) : wp P (fun _ => True) n (sortP t) Q m l := by
  refine wp_need fun ⟨h5, k5, h6⟩ => ?_
  simp only [Cnd.holds, Exp.eval] at h5 h6
  obtain ⟨tl, h7⟩ := Option.isSome_iff_exists.mp (T.used hI.tabs h5 (keptE_ok k5) fun h => by rw [h] at h6; simp at h6)
  obtain ⟨w, rfl⟩ : ∃ v, tl = .sort v := by
    cases (hI.terms _ _ h7).node with
    | sort _ => exact ⟨_, rfl⟩
    | _ => omega
  exact hQ w h7 h6

theorem wp_linst (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S)
    {As : List Tree} (h : In B ps us I b As m G) {x t : Nat} {e : Exp} {v : RawLevel} (he : e.eval m l = t) (hv : G.term t = some (.sort v))
    (h3 : rd m .nd t / 2 ^ 58 = 49) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' G' r w, SI m G B m' G' 1 border → In B ps us I b As m' G' → v.levelsIn ps = true → (∀ x, G'.leaf 1 r x = some (.sort w)) →
      LevelEq (v.subst ps us) w → Q m' (set l x r)) : wp P (fun _ => True) n (.call x .linst ([idxE (L .nd e), me])) Q m l := by
  refine call_of (R := fun m' r => (∃ G', SI m G B m' G' (As.length + 1) border ∧ v.levelsIn ps = true ∧
    ∃ w, (∀ x, G'.leaf 1 r x = some (.sort w)) ∧ LevelEq (v.subst ps us) w) ∧ Apart ([.bs]) ([]) m m') (fun k hk => ?_) ?_
  · have := (wp_mono (((C k hk).linst m G t v I ps us h.inv hv h3 h.inst).apart hO) fun m' l ⟨⟨G', S, w⟩, a⟩ =>
      (⟨G', .all S a, w⟩ : ∃ G', SI m G B m' G' (As.length + 1) border ∧ v.levelsIn ps = true ∧
        ∃ w, (∀ x, G'.leaf 1 (l 0) x = some (Tree.sort w)) ∧ LevelEq (v.subst ps us) w))
    have := Runs.spares (as := [idxOf (rd m .nd t), I]) (Q := fun m' r => ∃ G', SI m G B m' G' (As.length + 1) border ∧ v.levelsIn ps = true ∧
        ∃ w, (∀ x, G'.leaf 1 r x = some (Tree.sort w)) ∧ LevelEq (v.subst ps us) w) this hb hS
    simpa [Exp.eval, idxE, idxOf, me, h.me, he] using this
  · rintro m' r ⟨⟨G', S', h1, w, h2, h4⟩, a⟩
    exact hQ _ G' _ w (S'.mono (by omega)) (h.keep S' (h.ctx.step h.inv S' (Nat.le_refl _))
      fun i => a.1 .bs (by simp) (by decide) i) h1 h2 h4

theorem wp_le (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hb : Spares P S ([.bs]) ([]))
    (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {x t u : Nat} {et eu : Exp} (h1 : et.eval m l = t)
    (h2 : ∀ m' r, (∀ i, rd m' .bs i = b i) → eu.eval m' (set l x r) = u) {Q : Mem → Loc → Prop}
    (h2' : eu.eval m l = u) (hQ : ∀ m' l' v w, Ends B ps us I b m G As (fun _ _ => True) m' → (∀ y, y ∉ [x, x + 1, x + 2] → l' y = l y) →
      G.term t = some (.sort v) → G.term u = some (.sort w) → v.levelsIn ps = true → LevelLe (v.subst ps us) (w.subst ps us) → Q m' l') :
    wp P (fun _ => True) n (leP x et eu) Q m l := by
  refine wp_seq (wp_sortP T h.inv fun v t1 t2 => wp_seq (wp_sortP T h.inv fun w u1 u2 => wp_seq ?_))
  rw [h1] at t1 t2; rw [h2'] at u1 u2
  refine wp_linst C hO hb hS h h1 t1 t2 fun m₁ G₁ r v' S₁ i₁ lv t3 t4 => wp_seq ?_
  refine wp_linst C hO hb hS i₁ (h2 m₁ r i₁.bs) (by rw [S₁.step.grow.ghost.term]; exact u1) (by rw [S₁.step.grow.fixed .nd (by simp)]; exact u2)
    fun m₂ G₂ r' w' S₂ i₂ _ u3 u4 => wp_seq ?_
  refine call_of (R := fun m' r => m' = m₂ ∧ (r = 1 → LevelLe v' w')) (fun k hk => ?_) ?_
  · simpa [Exp.eval, set] using ((C k hk).lle m₂ G₂ r r' 0 v' i₂.inv (S₂.step.grow.ghost.leaf (t3 0))).1 w' 0 (u3 0)
  rintro _ r'' ⟨rfl, hr⟩
  refine wp_need fun h' => hQ _ _ v w ⟨G₂, S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _), i₂, trivial⟩ (fun y hy => ?_) t1 u1 lv
    (LevelLe.congr (hr (by simpa [Cnd.holds, Exp.eval, set] using h')) t4 u4)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  simp [set, hy]

theorem low7 {l' : Loc} {y v : Nat} (hy : 7 ≤ y) (h : ∀ y < 7, l' y = l y) : ∀ z < 7, set l' y v z = l z := fun z hz => by
  have : z ≠ y := by omega
  simp only [set, this, ite_false]; exact h z hz

section
variable (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
  (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {q : Nat} {Q : Mem → Loc → Prop}

def IndicesOk (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q s : Nat)
    (m : Mem) (G : Ghost) : Prop :=
  let p := b (q + 4) + 16 * s
  TeleOk B ps us I T (paramsAt T b q) noBound (teleAt T b (b (p + 2)) (b (p + 1))) m G ∧
    tmAt T (b p) = ((teleAt T b (b (p + 2)) (b (p + 1))).map Prod.fst).foldr .pi (.sort (lvAt T (b (q + 5)))) ∧ (T (b p)).isSome = true

theorem Stays.upto {k : Nat} {C : Nat → Mem → Ghost → Prop} (h : ∀ i, Stays B (C i)) : Stays B fun m G => ∀ i < k, C i m G :=
  fun hI S H i hi => h i hI S (H i hi)

theorem IndicesOk.stays (T : Nat → Option Tree) (s : Nat) : Stays B (IndicesOk B ps us I T b q s) := Stays.and (TeleOk.stays _ _ _ _) (Stays.pure _)

include N T C hO hP hb hbS in
theorem wp_indices {Γ : List Tree} (hΓ : Γ = paramsAt G.term b q) (h : In B ps us I b Γ.reverse m G) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = Γ.length)
    {v : RawLevel} (hv : G.term (b (q + 5)) = some (.sort v))
    (hQ : ∀ m' l', Ends B ps us I b m G Γ.reverse (fun m G' => ∀ s < b (q + 3), IndicesOk B ps us I G.term b q s m G') m' → (∀ y < 7, l' y = l y) → Q m' l') :
    wp P (fun _ => True) n indicesP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have low := @low7 l
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 7) (N := b (q + 3)) (As := fun _ => Γ.reverse)
    (V := fun l' => ∀ y < 7, l' y = l y) (C := IndicesOk B ps us I G.term b q) (IndicesOk.stays _) h (by simp [set, Exp.eval])
    (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m' l' E V _ => hQ m' l' E V))
  · intro m' G' l' s h' V hi _
    have : (at' (&0) 3).eval m' l' = b (q + 3) := ev_at h'.bs (ev_loc ((V 0 (by decide)).trans h0)) (by omega) (by decide)
    simp only [Cnd.holds, this, ev_loc hi]
  · intro k hk m₁ G₁ l₁ s hs i₁ T₁ V hi
    obtain ⟨p, hp⟩ : ∃ p, p = b (q + 4) + 16 * s := ⟨_, rfl⟩
    have b3 := b32 (q + 3); have b4 := b32 (q + 4)
    have e9 : (nth (at' (&0) 4) (&7)).eval m₁ l₁ = p := hp ▸
      ev_nth (ev_at i₁.bs (ev_loc ((V 0 (by decide)).trans h0)) (by omega) (by decide)) (ev_loc hi) (b32 _) (by omega)
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))
    rw [e9]
    have hd : (&2 : Exp).eval m₁ (set l₁ 9 p) = Γ.length := (low (by decide) V 2 (by decide)).trans h2
    rw [hd]
    have V₁ := low (v := Γ.length) (y := 13) (by decide) (low (v := p) (y := 9) (by decide) V)
    have c9 : set (set l₁ 9 p) 13 Γ.length 9 = p := by simp [set]
    have c7 : set (set l₁ 9 p) 13 Γ.length 7 = s := by simp [set, hi]
    have c13 : set (set l₁ 9 p) 13 Γ.length 13 = Γ.length := by simp [set]
    generalize set (set l₁ 9 p) 13 Γ.length = l₂ at V₁ c9 c7 c13
    have fx : ∀ i < 16, Fixed3 b 11 12 13 (at' (&9) i) l₂ (b (p + i)) := fun i hi m hm a a' a'' =>
      ev_at hm (ev_loc (by simp [set, c9])) (by omega) hi
    have b1 := b32 (p + 1); have b2 := b32 (p + 2)
    refine wp_tele T (fun i hi => C i (by omega)) hO hP hb hbS i₁ (by decide) (by decide) (by decide) c13 (fx 2 (by decide)) (fx 1 (by decide))
      (fun _ _ _ _ _ => rfl) (by omega) fun m₂ a a' E => wp_seq ?_
    rw [T₁] at E
    obtain ⟨G₂, S₂, i₂, tele⟩ := E
    have T₂ := S₂.step.grow.ghost.term.trans T₁
    refine wp_back (Γ := Γ) (Δ := (teleAt G.term b (b (p + 2)) (b (p + 1))).map Prod.fst) T (fun i hi => C i (by omega)) hO hP hb hbS i₂
      (by simp [Exp.eval, set, teleAt_length]) (by simp [Exp.eval, set, V₁, h2]) fun m₃ E₃ => ?_
    obtain ⟨G₃, S₃, i₃, tele, -⟩ := Ends.trans (TeleOk.stays _ _ _ _) S₂ i₂.inv tele E₃
    have T₃ := S₃.step.grow.ghost.term.trans T₁
    have V₃ : ∀ y < 10, set (set (set (set l₂ 11 a) 12 a') 13 (Γ.length + b (p + 1))) 13 Γ.length y = l₂ y := fun y hy => by
      simp [set, show y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 by omega]
    generalize set (set (set (set l₂ 11 a) 12 a') 13 (Γ.length + b (p + 1))) 13 Γ.length = l₃ at V₃
    have z9 : l₃ 9 = p := (V₃ 9 (by decide)).trans c9
    refine wp_mono ((show Shows P m₃ 14 _ l₃ (tmAt G.term (b p) = ((teleAt G.term b (b (p + 2)) (b (p + 1))).map Prod.fst).foldr .pi (.sort (lvAt G.term (b (q + 5)))) ∧
        (G.term (b p)).isSome = true) from
      .set' (Nat.le_refl _) fun l₄ L₄ e₄ => .term N i₃.inv fun u hu => ?_) k) ?_
    · rw [ev_cell i₃.bs (ev_loc z9)] at e₄
      have hu : G₃.term (l₄ 14) = some u := hu
      have c : ∀ {l'}, Below 14 l₄ l' → ∀ i < 16, (at' (&9) i).eval m₃ l' = b (p + i) := fun L i hi =>
        ev_at i₃.bs (ev_loc ((L 9 (by decide)).trans ((L₄ 9 (by decide)).trans z9))) (by omega) hi
      refine .doms N i₃.inv i₃.bs (Nat.le_refl _) hu (fun x h => c h 1 (by decide)) (fun x h => c h 2 (by decide)) b1 b2 fun x t h ht hut => .need fun hc => ?_
      have z0 : x 0 = q := (h 0 (by decide)).trans ((L₄ 0 (by decide)).trans ((V₃ 0 (by decide)).trans ((V₁ 0 (by decide)).trans h0)))
      simp only [Cnd.holds, ev_at i₃.bs (ev_loc z0) (show q < 2 ^ 41 by omega) (show 5 < 16 by decide)] at hc
      have hc : x 14 = b (q + 5) := hc
      rw [e₄, T₃] at hu
      rw [hc, T₃, hv] at ht
      rw [T₃] at hut
      cases ht
      exact ⟨by simp only [tmAt, hu, Option.getD_some, hut, lvAt, hv], by rw [hu]; rfl⟩
    rintro _ l₄ ⟨rfl, L₄, hty⟩
    refine wp_set ⟨⟨G₃, S₃, i₃, hΓ ▸ hp ▸ tele, hp ▸ hty⟩, low (Nat.le_refl _) fun y hy => ?_, ?_⟩
    · exact (L₄ y (by omega)).trans ((V₃ y (by omega)).trans (V₁ y hy))
    · have := (L₄ 7 (by decide)).trans ((V₃ 7 (by decide)).trans c7)
      simp only [set, ite_true, Exp.eval, this]; omega

def ContCalls (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (q : Nat) (T : Nat → Option Tree)
    (P : Fn → Stmt) (n : Nat) : Prop :=
  ∀ m G Γ g, In B ps us I b Γ.reverse m G → G.term = T → b (q + 7) + 16 * g < 2 ^ 32 → g < b (q + 6) →
    Runs P n .bcont ([b (q + 7) + 16 * g, g, Γ.length, b (q + 8), q]) m fun m' x => x = Γ.length ∧
      Ends B ps us I b m G Γ.reverse (fun m G' => PlaceSays B ps us I T b q (b (q + 8)) Γ m G' (b (q + 7) + 16 * g) g) m'

theorem cont_calls (N : Naming) [CmpHost N B] [NameHost N B] (T : Terms B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hF : P .bform = bformP) (hG : P .bgroup = bgroupP) (hL : P .bplace = bplaceP) (hK : P .bcont = bcontP) (hb : Spares P S ([.bs]) ([]))
    (hbS : Fn.bstep ∈ S) {q : Nat} (hq : q < 2 ^ 32) (h6 : b (q + 6) < 2 ^ 32) (h8 : b (q + 8) < 2 ^ 32) {T₀ : Nat → Option Tree} (hR : Conts Φ ps us T₀ b q)
    {n : Nat} (C : ∀ k < n, StepCalls B P k) : ContCalls B ps us I b q T₀ P n := fun m G Γ g h ht hK' hg => by
  subst ht; unfold Runs; rw [hK]
  exact wp_cont N T C hO hP hb hbS hR h rfl rfl rfl rfl rfl hK' (by omega) h8 hq rfl hg hL
    fun i hi => group_calls N T hO hP hF hG hL hb hbS hq hR fun j hj => C j (by omega)

theorem wp_insts {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) (D : ∀ k < n, ContCalls B ps us I b q G.term P k)
    (hq : q < 2 ^ 32) (h0 : l 0 = q) (h3 : l 3 = Γ.length)
    (hQ : ∀ m' l', Ends B ps us I b m G Γ.reverse (fun m G' => ∀ g < b (q + 6), PlaceSays B ps us I G.term b q (b (q + 8)) Γ m G' (b (q + 7) + 16 * g) g) m' →
      (∀ y < 7, l' y = l y) → Q m' l') :
    wp P (fun _ => True) n instsP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have low := @low7 l
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 7) (N := b (q + 6)) (As := fun _ => Γ.reverse)
    (V := fun l' => ∀ y < 7, l' y = l y)
    (C := fun g m G' => PlaceSays B ps us I G.term b q (b (q + 8)) Γ m G' (b (q + 7) + 16 * g) g) (fun g => PlaceSays.stays _ _ _ _) h (by simp [set, Exp.eval])
    (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m' l' E V _ => hQ m' l' E V))
  · intro m' G' l' s h' V hi _
    have : (at' (&0) 6).eval m' l' = b (q + 6) := ev_at h'.bs (ev_loc ((V 0 (by decide)).trans h0)) (by omega) (by decide)
    simp only [Cnd.holds, this, ev_loc hi]
  · intro k hk m₁ G₁ l₁ g hg i₁ T₁ V hi
    have b6 := b32 (q + 6)
    have z0 : l₁ 0 = q := (V 0 (by decide)).trans h0
    have e9 : (nth (at' (&0) 7) (&7)).eval m₁ l₁ = b (q + 7) + 16 * g :=
      ev_nth (ev_at i₁.bs (ev_loc z0) (by omega) (by decide)) (ev_loc hi) (b32 _) (by omega)
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_need fun hw => ?_))))
    rw [e9] at hw ⊢
    have hw : b (q + 7) + 16 * g < 2 ^ 32 := by simpa [Cnd.holds, Exp.eval, set] using hw
    have V₁ := low (v := b (q + 7) + 16 * g) (y := 9) (by decide) V
    have e8 : (at' (&0) 8).eval m₁ (set l₁ 9 (b (q + 7) + 16 * g)) = b (q + 8) :=
      ev_at i₁.bs (ev_loc ((V₁ 0 (by decide)).trans h0)) (by omega) (by decide)
    refine call_of (R := fun m' x => x = Γ.length ∧ Ends B ps us I b m₁ G₁ Γ.reverse (fun m G' => PlaceSays B ps us I G.term b q (b (q + 8)) Γ m G' (b (q + 7) + 16 * g) g) m')
      (fun k' hk' => ?_) ?_
    · have := D k' (by omega) m₁ G₁ Γ g i₁ T₁ hw hg
      simpa only [List.map_cons, List.map_nil, e8, ev_loc (show set l₁ 9 (b (q + 7) + 16 * g) 9 = b (q + 7) + 16 * g by simp [set]),
        ev_loc (show set l₁ 9 (b (q + 7) + 16 * g) 7 = g by simp [set, hi]), ev_loc (show set l₁ 9 (b (q + 7) + 16 * g) 3 = Γ.length by simp [set, V, h3]),
        ev_loc (show set l₁ 9 (b (q + 7) + 16 * g) 0 = q by simp [set, z0])] using this
    rintro m₂ x ⟨rfl, E⟩
    refine wp_set ⟨E, low (Nat.le_refl _) (low (by decide) V₁), ?_⟩
    simp only [set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, hi]; omega

def FieldOk (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q k c i : Nat) : Prop :=
  b (b (b (c + 2) + i)) = 0 ∧ b (b (b (c + 2) + i) + 4) = 0 ∧ OnlyAt b (k + 1 + i) (b (c + 4)) 1 (k + 1 + i) (tmAt T (b (b (c + 1) + 2 * i))) ∧
    LevelLe ((lvAt T (b (b (c + 1) + 2 * i + 1))).subst ps us) ((lvAt T (b (q + 5))).subst ps us)

include N T C hO hb in
theorem wp_etaCtor (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {c k : Nat} (hq : q < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k < 2 ^ 24)
    (h0 : l 0 = q) (h2 : l 2 = k) (h10 : l 10 = c)
    (hQ : ∀ m' l', Ends B ps us I b m G As (fun _ _ => ∀ i < b c, FieldOk ps us G.term b q k c i) m' → (∀ y < 11, l' y = l y) → Q m' l') :
    wp P (fun _ => True) n etaCtorP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have low : ∀ {l' : Loc} {y v : Nat}, 11 ≤ y → (∀ y < 11, l' y = l y) → ∀ z < 11, set l' y v z = l z := fun {l' y v} hy h z hz => by
    have : z ≠ y := by omega
    simp only [set, this, ite_false]; exact h z hz
  refine wp_seq (wp_need fun hf => ?_)
  have hf : b c < 2 ^ 31 := ev_cell h.bs (ev_loc h10) ▸ (show (L .bs (&10)).eval m l < 2 ^ 31 from hf)
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 11) (N := b c) (As := fun _ => As)
    (V := fun l' => ∀ y < 11, l' y = l y) (C := fun i _ _ => FieldOk ps us G.term b q k c i) (fun i => Stays.pure _) h (by simp [set, Exp.eval])
    (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m' l' E V _ => hQ m' l' E V))
  · intro m' G' l' s h' V hi _
    simp only [Cnd.holds, ev_cell h'.bs (ev_loc ((V 10 (by decide)).trans h10)), ev_loc hi]
  · intro k' hk' m₁ G₁ l₁ i hi i₁ T₁ V e11
    have bc := b32 c; have b1 := b32 (c + 1); have b2 := b32 (c + 2); have b4 := b32 (c + 4)
    have at10 : ∀ {l' : Loc}, l' 10 = c → ∀ j < 16, (at' (&10) j).eval m₁ l' = b (c + j) := fun h j hj => ev_at i₁.bs (ev_loc h) (by omega) hj
    have z10 := (V 10 (by decide)).trans h10
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_need fun ⟨f1, f2⟩ => wp_seq (wp_set (wp_seq (wp_need fun ⟨g1, g2, g3⟩ => wp_seq ?_)))))))
    rw [ev_add i₁.bs (at10 z10 2 (by decide)) (ev_loc e11) (by omega) (by omega)] at f1 f2 g1 g2 g3 ⊢
    have w12 : ∀ v, set l₁ 12 v 12 = v := fun v => by simp [set]
    have f1 : b (b (b (c + 2) + i)) = 0 := by rw [← ev_cell i₁.bs (ev_loc (w12 _))]; exact f1
    have f2 : b (b (b (c + 2) + i) + 4) = 0 := by rw [← ev_at i₁.bs (ev_loc (w12 _)) (by have := b32 (b (c + 2) + i); omega) (by decide)]; exact f2
    obtain ⟨x, hx⟩ : ∃ x, x = b (c + 1) + 2 * i := ⟨_, rfl⟩
    have e12 : (at' (&10) 1 ⊞ .shl 1 (&11)).eval m₁ (set l₁ 12 (b (b (c + 2) + i))) = x := by
      have := at10 (l' := set l₁ 12 (b (b (c + 2) + i))) (by simp [set, z10]) 1 (by decide)
      simp only [Exp.eval] at this ⊢
      rw [this]
      simp only [set, Nat.reduceEqDiff, ite_false, e11]; omega
    rw [e12] at g1 g2 g3 ⊢
    have V₂ : ∀ y < 12, set (set l₁ 12 (b (b (c + 2) + i))) 12 x y = l₁ y := fun y hy => by simp [set, show y ≠ 12 by omega]
    have z12 : set (set l₁ 12 (b (b (c + 2) + i))) 12 x 12 = x := by simp [set]
    generalize set (set l₁ 12 (b (b (c + 2) + i))) 12 x = l₂ at V₂ z12 g1 g2 g3
    have x40 : x < 2 ^ 40 := by omega
    have ex : ∀ {l' : Loc}, l' 12 = x → (L .bs (&12)).eval m₁ l' = b x := fun h => ev_cell i₁.bs (ev_loc h)
    obtain ⟨u, hu⟩ := CmpHost.used N i₁.inv.tabs g1 (keptE_ok g2) g3
    rw [ex z12] at hu
    have ed : ∀ a, (&2 ⊞ #1 ⊞ &11 : Exp).eval m₁ (set l₂ 15 a) = k + 1 + i := fun a => by
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, V₂ 2 (by decide), V 2 (by decide), h2, V₂ 11 (by decide), e11]; omega
    refine wp_only N i₁.inv (t := b x) (d := k + 1 + i) (k := k + 1 + i) (r := b (c + 4)) hu (fun a => ex (by simp [set, z12])) ed ed
      (fun a => at10 (by simp [set, V₂, z10]) 4 (by decide)) (Nat.le_refl _) (by omega) (by omega) (by decide) fun a honly => ?_
    refine wp_le (t := b (x + 1)) (u := b (q + 5)) T (fun i hi => C i (by omega)) hO hb hS i₁ (ev_at i₁.bs (ev_loc (by simp [set, z12])) (by omega) (by decide))
      (fun m' r hm => ev_at hm (ev_loc (by simp [set, V₂, V, h0])) (by omega) (by decide))
      (ev_at i₁.bs (ev_loc (by simp [set, V₂, V, h0])) (by omega) (by decide)) fun m₃ l₃ v w E V₃ t1 t2 _ hle => ?_
    rw [T₁] at hu t1 t2
    obtain ⟨G₃, S₃, i₃, -⟩ := E
    have V₃ : ∀ y < 12, l₃ y = l₁ y := fun y hy => by
      rw [V₃ y (by simp; omega)]; simp only [set, show y ≠ 15 by omega, ite_false]; exact V₂ y hy
    refine wp_set ⟨⟨G₃, S₃, i₃, f1, f2, ?_, ?_⟩, low (Nat.le_refl _) fun y hy => (V₃ y (by omega)).trans (V y hy), ?_⟩
    · rw [← hx]; simp only [tmAt, hu, Option.getD_some]
      exact fun j hj hc => honly j hj (by rwa [i₁.bs])
    · rw [← hx]; simp only [lvAt, t1, t2]; exact @hle
    · simp only [set, Exp.eval, ite_true, V₃ 11 (by decide), e11]; omega

def EtaOk (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q k s : Nat) : Prop :=
  let p := b (q + 4) + 16 * s
  b (p + 5) ≠ 0 → b (p + 3) = 1 ∧ b (p + 1) = 0 ∧ ∀ i < b (b (p + 4)), FieldOk ps us T b q k (b (p + 4)) i

include N T C hO hb in
theorem wp_eta (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {k : Nat} (hq : q < 2 ^ 32) (hk : k < 2 ^ 24)
    (h0 : l 0 = q) (h2 : l 2 = k)
    (hQ : ∀ m' l', Ends B ps us I b m G As (fun _ _ => ∀ s < b (q + 3), EtaOk ps us G.term b q k s) m' → (∀ y < 7, l' y = l y) → Q m' l') :
    wp P (fun _ => True) n etaP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have low := @low7 l
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 7) (N := b (q + 3)) (As := fun _ => As)
    (V := fun l' => ∀ y < 7, l' y = l y) (C := fun s _ _ => EtaOk ps us G.term b q k s) (fun i => Stays.pure _) h (by simp [set, Exp.eval])
    (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m' l' E V _ => hQ m' l' E V))
  · intro m' G' l' s h' V hi _
    have : (at' (&0) 3).eval m' l' = b (q + 3) := ev_at h'.bs (ev_loc ((V 0 (by decide)).trans h0)) (by omega) (by decide)
    simp only [Cnd.holds, this, ev_loc hi]
  · intro k' hk' m₁ G₁ l₁ s hs i₁ T₁ V hi
    have b3 := b32 (q + 3); have b4 := b32 (q + 4)
    obtain ⟨p, hp⟩ : ∃ p, p = b (q + 4) + 16 * s := ⟨_, rfl⟩
    have e9 : (nth (at' (&0) 4) (&7)).eval m₁ l₁ = p := hp ▸
      ev_nth (ev_at i₁.bs (ev_loc ((V 0 (by decide)).trans h0)) (by omega) (by decide)) (ev_loc hi) (b32 _) (by omega)
    refine wp_seq (wp_seq (wp_set ?_))
    rw [e9]
    have c9 : set l₁ 9 p 9 = p := by simp [set]
    have V₁ : ∀ y < 9, set l₁ 9 p y = l₁ y := fun y hy => by simp [set, show y ≠ 9 by omega]
    generalize set l₁ 9 p = l₂ at V₁ c9
    have ap : ∀ j < 16, (at' (&9) j).eval m₁ l₂ = b (p + j) := fun j hj => ev_at i₁.bs (ev_loc c9) (by omega) hj
    have fin : ∀ {m₂ : Mem} {l₃ : Loc}, Ends B ps us I b m₁ G₁ As (fun _ _ => EtaOk ps us G.term b q k s) m₂ → (∀ y < 9, l₃ y = l₂ y) →
        wp P (fun _ => True) k' (7 ≔ &7 ⊞ #1) (fun m' l' => Ends B ps us I b m₁ G₁ As (fun _ _ => EtaOk ps us G.term b q k s) m' ∧
          (∀ y < 7, l' y = l y) ∧ l' 7 = s + 1) m₂ l₃ := fun E L => by
      refine wp_set ⟨E, low (Nat.le_refl _) fun y hy => (L y (by omega)).trans ((V₁ y (by omega)).trans (V y hy)), ?_⟩
      simp only [set, Exp.eval, ite_true, L 7 (by decide), V₁ 7 (by decide), hi]; omega
    refine wp_when (fun h5 => wp_seq (wp_need fun ⟨g3, g1⟩ => wp_seq (wp_set ?_))) fun h5 => fin ⟨G₁, SI.refl i₁.inv _ _, i₁, ?_⟩ fun _ _ => rfl
    · simp only [Cnd.holds, ap 3 (by decide), ap 1 (by decide)] at g3 g1
      rw [ap 4 (by decide)]
      refine wp_etaCtor N T (fun i hi => C i (by omega)) hO hb hS (k := k) (c := b (p + 4)) i₁ hq (b32 _) hk ?_ ?_ (by simp [set]) fun m₂ l₃ ⟨G₂, S₂, i₂, hf⟩ L => ?_
      · simp [set, V₁, V, h0]
      · simp [set, V₁, V, h2]
      rw [T₁] at hf
      exact fin ⟨G₂, S₂, i₂, by simp only [EtaOk, ← hp]; exact fun _ => ⟨g3, g1, hf⟩⟩ fun y hy => by rw [L y (by omega)]; simp [set, show y ≠ 10 by omega]
    · subst hp
      exact fun h => absurd ((ap 5 (by decide)).symm.trans (Classical.not_not.mp h5)) h

theorem codesP_ok (hbs : ∀ i, rd m .bs i = b i) {k nt : Nat} (hk : k < 2 ^ 24) (hq : q < 2 ^ 32) (h0 : l 0 = q) (h2 : l 2 = k) (h3 : b (q + 3) = nt) (hn : nt < 2 ^ 16) :
    Shows P m 7 codesP l ((∀ i < k, b (b (q + 8) + i) = 0) ∧ ∀ s < nt, b (b (q + 8) + k + s) = codeOf 0 s) := by
  have b8 : b (q + 8) < 2 ^ 32 := hbs (q + 8) ▸ rd_lt m .bs _
  have e8 : ∀ {l'}, Below 7 l l' → (at' (&0) 8).eval m l' = b (q + 8) := fun L => ev_at hbs (ev_loc ((L 0 (by decide)).trans h0)) (by omega) (by decide)
  refine .both (.all (Nat.le_refl _) (fun l' L => (L 2 (by decide)).trans h2) (by omega) fun i hi l' L e => .need fun h => ?_) fun l₁ L₁ _ =>
    .all (Nat.le_refl _) (fun l' L => (ev_at hbs (ev_loc ((L 0 (by decide)).trans ((L₁ 0 (by decide)).trans h0))) (by omega) (by decide)).trans h3) (by omega)
      fun s hs l' L e => .need fun h => ?_
  · simp only [Cnd.holds, ev_add hbs (e8 L) (ev_loc e) (by omega) (by omega)] at h
    exact h
  · have L := L₁.trans L
    have e2 : (at' (&0) 8 ⊞ &2).eval m l' = b (q + 8) + k := by
      have := e8 L
      simp only [Exp.eval, L 2 (by decide), h2] at this ⊢
      rw [this]; omega
    simp only [Cnd.holds, ev_add hbs e2 (ev_loc e) (by omega) (by omega)] at h
    rw [h, codeOf]; simp only [Exp.eval, e]; omega

theorem EtaOk.says {k s : Nat} {T : Nat → Option Tree} (h : EtaOk ps us T b q k s) : let p := b (q + 4) + 16 * s
    b (p + 5) ≠ 0 → b (p + 3) = 1 ∧ b (p + 1) = 0 ∧ (∀ i < b (b (p + 4)),
        OnlyAt b (k + 1 + i) (b (b (p + 4) + 4)) 1 (k + 1 + i) (tmAt T (b (b (b (p + 4) + 1) + 2 * i)))) ∧ (∀ φ ∈ ctorForms T b (b (p + 4)), φ = .const) ∧
      ∀ l ∈ levelsAt T b (b (p + 4)), LevelLe (l.subst ps us) ((lvAt T (b (q + 5))).subst ps us) := by
  intro p hp
  have h : b (p + 3) = 1 ∧ b (p + 1) = 0 ∧ ∀ i < b (b (p + 4)), FieldOk ps us T b q k (b (p + 4)) i := h hp
  clear_value p
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i hi => (h3 i hi).2.2.1, fun φ hφ => ?_, fun l hl => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨f1, f2, -⟩ := h3 i (List.mem_range.mp hi)
    simp only [formAt, f1, f2, List.range_zero, List.foldr_nil]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h3 i (List.mem_range.mp hi)).2.2.2

include N T C hO hP hb hbS in
theorem wp_bblock [NameHost N B] {cont ow : Stmt} {F : Prop} {W : Mem → Ghost → Prop} (hWs : Stays B W) (hF : P .bform = bformP) (hG : P .bgroup = bgroupP) (hL : P .bplace = bplaceP) (hK : P .bcont = bcontP) (hS : Fn.linst ∈ S)
    (h : In B ps us I b ([]) m G) (hq : q < 2 ^ 32) (h0 : l 0 = q)
    (hC : ∀ m' G' l', In B ps us I b ([]) m' G' → G'.term = G.term → l' 0 = q → Shows P m' 1 cont l'
      (F ∧ Conts Φ ps us G.term b q))
    (hW : ∀ m' G' l', F → In B ps us I b (paramsAt G.term b q).reverse m' G' → G'.term = G.term → l' 0 = q → l' 2 = b (q + 1) →
      wp P (fun _ => True) n ow (fun m'' l'' => (∀ y < 7, l'' y = l' y) ∧ Ends B ps us I b m' G' (paramsAt G.term b q).reverse W m'') m' l') :
    wp P (fun _ => True) n (bblockP cont ow) (fun m' l' => l' 0 = 0 ∧
      Ends B ps us I b m G ([]) (fun m' G' => W m' G' ∧ BlockSays B ps us I G.term b q m' G') m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have a0 : ∀ {m' : Mem} {l' : Loc}, (∀ i, rd m' .bs i = b i) → l' 0 = q → ∀ i < 16, (at' (&0) i).eval m' l' = b (q + i) := fun hm hl i hi =>
    ev_at hm (ev_loc hl) (by omega) hi
  refine wp_seq (wp_le (t := b (q + 5)) (u := b (q + 5)) T C hO hb hS h (a0 h.bs h0 5 (by decide)) (fun m' r hm => a0 hm (by simp [set, h0]) 5 (by decide))
    (a0 h.bs h0 5 (by decide)) fun m₁ l₁ v _ E V₁ hv _ lv _ => ?_)
  obtain ⟨G₁, S₁, i₁, -⟩ := E
  have T₁ := S₁.step.grow.ghost.term
  have z₁ : l₁ 0 = q := (V₁ 0 (by decide)).trans h0
  refine wp_seq (wp_need fun hsm => ?_)
  have hnt : b (q + 3) < 2 ^ 16 := a0 i₁.bs z₁ 3 (by decide) ▸ (show (at' (&0) 3).eval m₁ l₁ < 2 ^ 16 from hsm)
  refine wp_seq (wp_mono (hC m₁ G₁ l₁ i₁ T₁ z₁ n) ?_)
  rintro _ l₂ ⟨rfl, L₂, hF₀, hcont⟩
  have z₂ : l₂ 0 = q := (L₂ 0 (by decide)).trans z₁
  have b1 := b32 (q + 1); have b2 := b32 (q + 2)
  refine wp_seq (wp_set (wp_seq (wp_tele (Γ := ([])) (q := b (q + 2)) (k := b (q + 1)) (u := noBound) T C hO hP hb hbS i₁ (by decide) (by decide) (by decide)
    (by simp [set, Exp.eval]) (fun m' hm a a' a'' => a0 hm (by simp [set, z₂]) 2 (by decide)) (fun m' hm a a' a'' => a0 hm (by simp [set, z₂]) 1 (by decide))
    (fun _ _ _ _ _ => rfl) (by omega) fun m₃ a a' E => ?_)))
  obtain ⟨G₃, S₃, i₃, tele⟩ := Ends.trans (Stays.pure True) S₁ i₁.inv trivial E
  have tele := tele.2
  rw [T₁] at i₃ tele
  have T₃ := S₃.step.grow.ghost.term
  have i₃ : In B ps us I b (paramsAt G.term b q).reverse m₃ G₃ := i₃
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = paramsAt G.term b q := ⟨_, rfl⟩
  have nΓ : Γ.length = b (q + 1) := by simp [hΓ, paramsAt, teleAt_length]
  rw [← hΓ] at i₃
  have hlt : ∀ {Δ : List Tree} {m' G'}, In B ps us I b Δ.reverse m' G' → Δ.length < 2 ^ 24 := fun h => by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  refine wp_seq (wp_set (wp_seq ?_))
  generalize hl₃ : set (set (set (set (set l₂ 13 _) 11 a) 12 a') 13 (([] : List Tree).length + b (q + 1))) 2 _ = l₃
  have z₃ : l₃ 0 = q ∧ l₃ 2 = Γ.length := by subst hl₃; simp [set, z₂, Exp.eval, nΓ]
  clear hl₃
  refine wp_mono (codesP_ok i₃.bs (hlt i₃) hq z₃.1 z₃.2 rfl hnt n) ?_
  rintro _ l₄ ⟨rfl, L₄, outer, inner⟩
  have z₄ : l₄ 0 = q ∧ l₄ 2 = Γ.length := ⟨(L₄ 0 (by decide)).trans z₃.1, (L₄ 2 (by decide)).trans z₃.2⟩
  refine wp_seq (wp_mono (hW _ G₃ l₄ hF₀ (hΓ ▸ i₃) T₃ z₄.1 (z₄.2.trans nΓ)) ?_)
  rintro m₄ l₄' ⟨V₄, E⟩
  rw [← hΓ] at E
  obtain ⟨G₄, S₄, i₄, tele⟩ := Ends.trans (TeleOk.stays _ _ _ _) S₃ i₃.inv tele E
  have T₄ := S₄.step.grow.ghost.term
  have z₄ : l₄' 0 = q ∧ l₄' 2 = Γ.length := ⟨(V₄ 0 (by decide)).trans z₄.1, (V₄ 2 (by decide)).trans z₄.2⟩
  have hC₄ : Stays B _ := Stays.and (TeleOk.stays (B := B) (ps := ps) (us := us) (I := I) G.term ([]) noBound (teleAt G.term b (b (q + 2)) (b (q + 1)))) hWs
  refine wp_seq (wp_indices N T C hO hP hb hbS (T₄ ▸ hΓ) i₄ hq z₄.1 z₄.2 (T₄ ▸ hv) fun m₅ l₅ E V₅ => ?_)
  rw [T₄] at E
  obtain ⟨G₅, S₅, i₅, tele, idx⟩ := Ends.trans hC₄ S₄ i₄.inv tele E
  have T₅ := S₅.step.grow.ghost.term
  have z₅ : l₅ 0 = q ∧ l₅ 2 = Γ.length := ⟨(V₅ 0 (by decide)).trans z₄.1, (V₅ 2 (by decide)).trans z₄.2⟩
  have ys : ∀ {l' : Loc}, (∀ y, y ∉ [8, 9, 10, 13] → l' y = set l₅ 13 ((&2 : Exp).eval m₅ l₅) y) → l' 0 = q := fun h => (h 0 (by decide)).trans (by simp [set, z₅])
  refine wp_seq (wp_set (wp_seq (wp_types (nt := b (q + 3)) (p := b (q + 4)) (r := b (q + 8)) N T C hO hP hb hbS i₅ (fun m' l' hm h' => a0 hm (ys h') 3 (by decide))
    (fun m' l' hm h' => a0 hm (ys h') 4 (by decide)) (fun m' l' hm h' => a0 hm (ys h') 8 (by decide)) (by simp [set, z₅]) (by simp [set, Exp.eval, z₅])
    (b32 _) (b32 _) (b32 _) fun m₆ l₆ V₆ e13 E => ?_)))
  rw [T₅] at E
  have hC₅ : Stays B _ := Stays.and hC₄ (Stays.upto (k := b (q + 3)) fun s => IndicesOk.stays (B := B) (ps := ps) (us := us) (I := I) G.term s (q := q) (b := b))
  obtain ⟨G₆, S₆, i₆, c₅, kinds⟩ := Ends.trans hC₅ S₅ i₅.inv ⟨tele, idx⟩ E
  have T₆ := S₆.step.grow.ghost.term
  have hbase : Γ ++ boundAt G.term b (b (q + 3)) (b (q + 4)) = baseAt G.term b q := by rw [hΓ, baseAt]
  rw [hbase] at i₆
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = baseAt G.term b q := ⟨_, rfl⟩
  rw [← hΔ] at i₆ hbase
  have nΔ : Δ.length = Γ.length + b (q + 3) := by simp [← hbase, boundAt_length]
  refine wp_seq (wp_set (wp_seq ?_))
  have z₆ : set l₆ 3 ((&13 : Exp).eval m₆ l₆) 0 = q ∧ set l₆ 3 ((&13 : Exp).eval m₆ l₆) 2 = Γ.length ∧ set l₆ 3 ((&13 : Exp).eval m₆ l₆) 3 = Δ.length :=
    ⟨by simp [set, ys V₆], by simp [set, V₆ 2 (by decide), z₅], by simp [set, Exp.eval, e13, nΔ]⟩
  generalize set l₆ 3 ((&13 : Exp).eval m₆ l₆) = l₇ at z₆
  refine wp_insts i₆ (fun k hk m' G' Γ' g h' ht hK' hg => ?_) hq z₆.1 z₆.2.2 fun m₈ l₈ E V₈ => ?_
  · rw [T₆] at ht ⊢
    exact cont_calls N T hO hP hF hG hL hK hb hbS hq (b32 _) (b32 _) hcont (fun i hi => C i (by omega)) m' G' Γ' g h' ht hK' hg
  rw [T₆] at E
  have hC₆ : Stays B _ := Stays.and hC₅ (Stays.upto (k := b (q + 3)) fun s => TypeOk.stays (B := B) (ps := ps) (us := us) (I := I) (b := b) G.term Γ (b (q + 8)) (b (q + 4)) s)
  obtain ⟨G₈, S₈, i₈, c₆, ins⟩ := Ends.trans hC₆ S₆ i₆.inv ⟨c₅, kinds⟩ E
  have T₈ := S₈.step.grow.ghost.term
  have z₈ : l₈ 0 = q ∧ l₈ 2 = Γ.length ∧ l₈ 3 = Δ.length := ⟨(V₈ 0 (by decide)).trans z₆.1, (V₈ 2 (by decide)).trans z₆.2.1, (V₈ 3 (by decide)).trans z₆.2.2⟩
  refine wp_seq (call_of (R := fun m' x => x = Δ.length ∧ Ends B ps us I b m₈ G₈ Δ.reverse
    (GroupSays B ps us I G.term b q (b (q + 3)) (b (q + 4)) (b (q + 8)) (b (q + 5)) Δ) m') (fun k hk => ?_) ?_)
  · have : Runs P k .bgroup ([b (q + 3), b (q + 4), b (q + 8), b (q + 5), Δ.length, q]) m₈ (fun m' x => x = Δ.length ∧ Ends B ps us I b m₈ G₈ Δ.reverse
        (GroupSays B ps us I G.term b q (b (q + 3)) (b (q + 4)) (b (q + 8)) (b (q + 5)) Δ) m') :=
      group_calls N T hO hP hF hG hL hb hbS hq hcont (fun i hi => C i (by omega)) m₈ G₈ Δ (b (q + 3)) (b (q + 4)) (b (q + 8)) (b (q + 5)) i₈ T₈ (b32 _) (b32 _) (b32 _)
    simpa only [List.map_cons, List.map_nil, a0 i₈.bs z₈.1 _ (show 3 < 16 by decide), a0 i₈.bs z₈.1 _ (show 4 < 16 by decide), a0 i₈.bs z₈.1 _ (show 8 < 16 by decide),
      a0 i₈.bs z₈.1 _ (show 5 < 16 by decide), ev_loc z₈.1, ev_loc z₈.2.2] using this
  rintro m₉ _ ⟨rfl, E⟩
  have hC₈ : Stays B _ := Stays.and hC₆ (Stays.upto (k := b (q + 6)) fun g => PlaceSays.stays (B := B) (ps := ps) (us := us) (I := I) (T := G.term) (b := b) (q := q) (b (q + 8)) Δ (b (q + 7) + 16 * g) g)
  obtain ⟨G₉, S₉, i₉, c₈, grp⟩ := Ends.trans hC₈ S₈ i₈.inv ⟨c₆, ins⟩ E
  have T₉ := S₉.step.grow.ghost.term
  refine wp_seq (wp_eta N T C hO hb hS (k := Γ.length) i₉ hq (hlt i₃) (by simp [set, z₈]) (by simp [set, z₈]) fun m₁₀ l₁₀ E V₁₀ => ?_)
  rw [T₉] at E
  have hC₉ : Stays B _ := Stays.and hC₈ (GroupSays.stays (B := B) (ps := ps) (us := us) (I := I) (T := G.term) (b := b) (q := q) (b (q + 3)) (b (q + 4)) (b (q + 8)) (b (q + 5)) Δ)
  obtain ⟨G₁₀, S₁₀, i₁₀, c₉, eta⟩ := Ends.trans hC₉ S₉ i₉.inv ⟨c₈, grp⟩ E
  refine wp_back (Γ := ([])) (Δ := Δ) T C hO hP hb hbS i₁₀ (by simp [Exp.eval, V₁₀, set, z₈]) (by simp [Exp.eval]) fun m₁₁ E => ⟨by simp [set], ?_⟩
  have hC₁₀ : Stays B _ := Stays.and hC₉ (Stays.pure (∀ s < b (q + 3), EtaOk ps us G.term b q Γ.length s))
  obtain ⟨G', S', i', ⟨⟨⟨⟨⟨⟨par, hw⟩, idx⟩, kinds⟩, ins⟩, grp⟩, eta⟩, -⟩ := Ends.trans hC₁₀ S₁₀ i₁₀.inv ⟨c₉, eta⟩ E
  exact ⟨G', S', i', hw, {
    level := ⟨v, hv, lv⟩
    params := par
    small := hnt
    types := fun s hs => ⟨(idx s hs).1, (idx s hs).2.1, (kinds s hs).1, by rw [boundAt_take (Nat.le_of_lt hs), ← hΓ]; exact (kinds s hs).2.2⟩
    stored := fun s hs => (idx s hs).2.2
    outer := fun i hi => outer i (nΓ ▸ hi)
    inner := fun s hs => nΓ ▸ inner s hs
    own := hΔ ▸ grp
    insts := fun g hg => hΔ ▸ ins g hg
    eta := fun s hs => nΓ ▸ (eta s hs).says }⟩

end

end Soulgem.R.Blk
