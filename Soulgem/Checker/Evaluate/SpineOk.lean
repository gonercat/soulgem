module

public import Soulgem.Checker.Evaluate.EvalOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost}
  {t F I sp c x : Nat} {tt : Tree} {E : Nat → Nat}

theorem reads_apps_of {j : Nat} (as : List Tree) : ∀ h : Tree, h.reads j ∨ (∃ a ∈ as, a.reads j) →
    (h.apps as).reads j := by
  induction as with
  | nil => exact fun h hj => hj.resolve_right fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | cons a as ih =>
    rintro h (hj | ⟨b, hb, hj⟩)
    · exact ih _ (.inl (.inl hj))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ih _ (.inl (.inr hj))
      · exact ih _ (.inr ⟨b, hb, hj⟩)

theorem close_apps (ps us) (ρ : Nat → Tree) (as : List Tree) : ∀ h : Tree, ((h.apps as).instL ps us).close ρ 0 =
    ((h.instL ps us).close ρ 0).apps (as.map fun a => (a.instL ps us).close ρ 0) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun h => ih (.app h a)

def spine (m : Mem) (t : Nat) : Nat → Nat
  | 0 => t
  | d + 1 => fnOf (rd m .nd (spine m t d))

def Chain (m : Mem) (t c : Nat) : Prop := ∀ d < c, rd m .nd (spine m t d) < 2 ^ 62

def argAt (m : Mem) (t c j : Nat) : Nat := argOf (rd m .nd (spine m t (c - 1 - j)))

theorem node_app (T : TermOk m G t tt) (h : rd m .nd t < 2 ^ 62) : ∃ f a, tt = .app f a ∧
    G.term (fnOf (rd m .nd t)) = some f ∧ G.term (argOf (rd m .nd t)) = some a := by
  cases T.node with
  | app _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem spine_tree (hI : Inv m G B) (ht : G.term t = some tt) : ∀ {c}, Chain m t c → ∃ hh as,
    G.term (spine m t c) = some hh ∧ as.length = c ∧ tt = hh.apps as ∧
      ∀ j (h : j < as.length), G.term (argAt m t c j) = some as[j] := by
  intro c
  induction c with
  | zero => exact fun _ => ⟨tt, [], ht, rfl, rfl, fun j h => absurd h (Nat.not_lt_zero j)⟩
  | succ c ih =>
    intro hc
    obtain ⟨hh, as, h1, h2, rfl, h3⟩ := ih fun d hd => hc d (Nat.lt_succ_of_lt hd)
    obtain ⟨f, a, rfl, h4, h5⟩ := node_app (hI.terms _ _ h1) (hc c (Nat.lt_succ_self c))
    refine ⟨f, a :: as, h4, by rw [List.length_cons, h2], rfl, fun j hj => ?_⟩
    cases j with
    | zero => exact h5
    | succ j =>
      have := h3 j (Nat.lt_of_succ_lt_succ hj)
      rw [argAt, show c + 1 - 1 - (j + 1) = c - 1 - j by omega]; exact this

theorem Ok.spine {S : Named B → Tree → Prop} {hh : Tree} {as : List Tree} {m₀ : Mem} {p r : Nat}
    (hS : ∀ w s, Cl m G hh E I w s → ∃ s', S w s' ∧ w.Red s s')
    (cells : ∀ j (h : j < as.length), rd m₀ .st (p + j) = 0 ∨ Ok (B := B) m G (Cl m G as[j] E I) (rd m₀ .st (p + j)))
    (h : Ok (B := B) m G (Ap m G S (vec m₀ p as.length)) r) : Ok (B := B) m G (Cl m G (hh.apps as) E I) r :=
  h.red fun w s ⟨ps, us, ρ, h1, h2, h3, hs⟩ hg => by
    rw [close_apps] at hs
    subst hs
    have hr : ∀ a ∈ as, ∀ i, a.reads i → Fill m G w (E i) (ρ i) :=
      fun a ha i hi => h3 i (reads_apps_of as hh (.inr ⟨a, ha, hi⟩))
    have one : ∀ j : Fin as.length, ∃ u, Arg m G w (rd m₀ .st (p + j)) u ∧
        w.Red ((as[j].instL ps us).close ρ 0) u := fun ⟨j, hj⟩ => by
      have ha : as[j] ∈ as := List.getElem_mem hj
      rcases cells j hj with h0 | h0
      · exact ⟨_, ⟨fun i hi => absurd (Tree.reads_close h2 _ 0 i hi) (Nat.not_lt_zero _), .inl h0⟩, .refl _⟩
      · obtain ⟨u, h4, h5⟩ := h0.2 w _ ⟨ps, us, ρ, h1, h2, hr _ ha, rfl⟩
          (World.Good.args hg _ (List.mem_map.mpr ⟨_, ha, rfl⟩))
        exact ⟨u, ⟨h4.closed, .inr h4⟩, h5⟩
    choose u hu using one
    obtain ⟨s', h4, h5⟩ := hS w _ ⟨ps, us, ρ, h1, h2, fun i hi => h3 i (reads_apps_of as hh (.inl hi)), rfl⟩
    refine ⟨s'.apps (List.ofFn u), ⟨s', _, h4, List.forall₂_iff_get.mpr ⟨by simp [length_vec], fun j h6 h7 => ?_⟩, rfl⟩,
      red_apps h5 (List.forall₂_iff_get.mpr ⟨by simp, fun j h6 h7 => ?_⟩)⟩
    · simp only [List.get_eq_getElem, vec_get, List.getElem_ofFn]
      exact (hu ⟨j, by simpa [length_vec] using h6⟩).1
    · simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      exact (hu ⟨j, by simpa using h6⟩).2

structure Up (m : Mem) (G : Ghost) (B : Judge Φ) [Tabs B] (m' : Mem) (G' : Ghost) (F c : Nat) : Prop where
  inv : Inv m' G' B
  grow : Grow m G m' G'
  cx : ∀ i < F, rd m' .cx i = rd m .cx i
  st : ∀ i < vsp m, rd m' .st i = rd m .st i
  vsp : vsp m' = vsp m + c
  epoch : epoch m' = epoch m

theorem Up.step (U : Up m G B m' G' F c) (S : Step m' G' B m'' G'' F) : Up m G B m'' G'' F c where
  inv := S.inv
  grow := U.grow.trans S.grow
  cx i hi := (S.cx i hi).trans (U.cx i hi)
  st i hi := (S.st i (by rw [U.vsp]; omega)).trans (U.st i hi)
  vsp := S.vsp.trans U.vsp
  epoch := S.epoch.trans U.epoch

theorem Up.but {p k : Nat} (U : Up m G B m' G' F c) (S : StepBut B m' G' p k m'' G'' F) (hp : R.vsp m ≤ p) :
    Up m G B m'' G'' F c where
  inv := S.inv
  grow := U.grow.trans S.grow
  cx i hi := (S.cx i hi).trans (U.cx i hi)
  st i hi := (S.st i (by rw [U.vsp]; omega) (.inl (by omega))).trans (U.st i hi)
  vsp := S.vsp.trans U.vsp
  epoch := S.epoch.trans U.epoch

theorem Up.frame {M : Nat → Prop} (U : Up m G B m' G' F c) (h : Frame m G F M E I) : Frame m' G' F M E I where
  pos := h.pos
  var i hi := by
    obtain ⟨h1, h2, h3, E', h4, h5⟩ := h.var i hi
    rw [U.cx _ (by omega)]
    exact ⟨h1, h2, U.grow.is h3, E', U.grow.ghost.hist h4, h5⟩
  top := by
    obtain ⟨E', h4, h5⟩ := h.top
    rw [U.cx _ (by have := h.pos; omega)]; exact ⟨E', U.grow.ghost.hist h4, h5⟩

theorem gl3 {s i : Nat} (hs : s < 2 ^ 32) (hi : i < 2 ^ 32) : rd (wr m .gl 3 s) .gl i = if i = 3 then s else rd m .gl i := by
  have hs : s % 2 ^ 64 = s := Nat.mod_eq_of_lt (by omega)
  rw [rd_wr]
  by_cases h : i = 3
  · subst h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]; exact hs
  · rw [ite_eq_right (by rintro ⟨-, h'⟩; omega), ite_eq_right h]

theorem up_start (hI : Inv m G B) (hc : vsp m + c < 2 ^ 31) : Up m G B (wr m .gl 3 (vsp m + c)) G F c := by
  have g := fun i hi => gl3 (m := m) (s := vsp m + c) (i := i) (by omega) hi
  have v : vsp (wr m .gl 3 (vsp m + c)) = vsp m + c := g 3 (by decide)
  have q := hI.quiet (m' := wr m .gl 3 (vsp m + c)) (fun c _ _ h i => by rw [rd_wr, ite_eq_right (fun h' => h h'.1)])
    (fun i h1 h2 => (g i h2).trans (ite_eq_right h1)) (by rw [v]; omega)
  exact ⟨q.1, q.2, fun i _ => by rw [rd_wr, ite_eq_right (by simp)], fun i _ => by rw [rd_wr, ite_eq_right (by simp)],
    v, g 4 (by decide)⟩

/-- Any other height of the value stack above the first one. -/
theorem Up.move {d : Nat} (U : Up m G B m' G' F c) (hd : R.vsp m + d ≤ 2 ^ 31) : Up m G B (wr m' .gl 3 (R.vsp m + d)) G' F d ∧
    Grow m' G' (wr m' .gl 3 (R.vsp m + d)) G' := by
  have g := fun i hi => gl3 (m := m') (s := R.vsp m + d) (i := i) (by omega) hi
  have v : R.vsp (wr m' .gl 3 (R.vsp m + d)) = R.vsp m + d := g 3 (by decide)
  have q := U.inv.quiet (m' := wr m' .gl 3 (R.vsp m + d)) (fun c _ _ h i => by rw [rd_wr, ite_eq_right (fun h' => h h'.1)])
    (fun i h1 h2 => (g i h2).trans (ite_eq_right h1)) (by rw [v]; exact hd)
  exact ⟨⟨q.1, U.grow.trans q.2, fun i hi => by rw [rd_wr, ite_eq_right (by simp)]; exact U.cx i hi,
    fun i hi => by rw [rd_wr, ite_eq_right (by simp)]; exact U.st i hi, v, (g 4 (by decide)).trans U.epoch⟩, q.2⟩

theorem Up.end (U : Up m G B m' G' F c) (hI : Inv m G B) : Step m G B (wr m' .gl 3 (R.vsp m)) G' F ∧
    Grow m' G' (wr m' .gl 3 (R.vsp m)) G' :=
  let ⟨V, K⟩ := U.move (d := 0) hI.vsp
  ⟨⟨V.inv, V.grow, V.cx, V.st, V.vsp, V.epoch⟩, K⟩

theorem Up.store (U : Up m G B m' G' F c) {j v : Nat} (h32 : R.vsp m + j < 2 ^ 32) :
    Up m G B (wr m' .st (R.vsp m + j) v) G' F c ∧ Grow m' G' (wr m' .st (R.vsp m + j) v) G' := by
  have e : ∀ c, c ≠ .st → ∀ i, rd (wr m' .st (R.vsp m + j) v) c i = rd m' c i :=
    fun c h i => by rw [rd_wr, ite_eq_right (fun h' => h h'.1)]
  have q := U.inv.quiet (m' := wr m' .st (R.vsp m + j) v) (fun c _ h _ => e c h) (fun i _ _ => e _ (by decide) i)
    (by rw [show R.vsp (wr m' .st (R.vsp m + j) v) = R.vsp m' from e _ (by decide) 3]; exact U.inv.vsp)
  exact ⟨⟨q.1, U.grow.trans q.2, fun i hi => (e _ (by decide) i).trans (U.cx i hi),
    fun i hi => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact U.st i hi,
    (e _ (by decide) 3).trans U.vsp, (e _ (by decide) 4).trans U.epoch⟩, q.2⟩

def ArgAt (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (E : Nat → Nat) (I x p j : Nat) (a : Tree) : Prop :=
  rd m .st (p + j) = 0 ∧ x.testBit j ∨ Ok (B := B) m G (Cl m G a E I) (rd m .st (p + j))

theorem Ok.cl_fwd {a : Tree} {r : Nat} (h : Ok (B := B) m G (Cl m G a E I) r) (K : Grow m G m' G') (hI : Inv m G B)
    (hi : (G.inst I).isSome) (is : ∀ i, a.reads i → Is m (E i)) : Ok (B := B) m' G' (Cl m' G' a E I) r :=
  h.fwd K hI.vals fun _ _ hs => hs.back K hI.vals hi is

theorem ArgAt.fwd {p j : Nat} {a : Tree} (h : ArgAt B m G E I x p j a) (K : Grow m G m' G') (hI : Inv m G B)
    (hi : (G.inst I).isSome) (is : ∀ i, a.reads i → Is m (E i)) (e : rd m' .st (p + j) = rd m .st (p + j)) :
    ArgAt B m' G' E I x p j a := by
  unfold ArgAt at *; rw [e]
  exact h.imp id fun h => h.cl_fwd K hI hi is

theorem wp_argsBut (he : ∀ j < n, EvalSpec B (prog X) j .eval) {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (ht : G.term t = some tt) (f : Frame m G F tt.reads E I) (hF : F ≤ sp) (hsp : sp ≤ 2 ^ 31) (hI32 : I < 2 ^ 32)
    (hc : Chain m t c) (h31 : vsp m + c < 2 ^ 31) {m₂ : Mem} {G₂ : Ghost} (U₂ : Up m G B m₂ G₂ F c)
    (k₂ : Kept m m₂ F sp) (l0 : l 0 = t) (l2 : l 2 = F) (l3 : l 3 = I) (l4 : l 4 = sp) (l6 : l 6 = vsp m)
    (l7 : l 7 = c) {e : Exp}
    (he10 : ∀ m' l', (∀ y, y ∉ [16, 17, 18, 19, 25] → l' y = l y) → e.eval m' l' = x)
    (hQ : ∀ m' G' l', Up m G B m' G' F c → Kept m m' F sp → Grow m₂ G₂ m' G' →
      (∀ y, y ∉ [16, 17, 18, 19, 25] → l' y = l y) →
      (∀ j < c, ∀ a, G.term (argAt m t c j) = some a → ArgAt B m' G' E I x (vsp m) j a) → Q m' l') :
    wp (prog X) (fun _ => True) n (evalappP.argsBut e) Q m₂ l := by
  obtain ⟨hh, as, -, len, rfl, hargs⟩ := spine_tree hI ht hc
  have rds : ∀ j < c, ∀ a, G.term (argAt m t c j) = some a → ∀ i, a.reads i → (hh.apps as).reads i :=
    fun j hj a h i hi => by
      cases (hargs j (by omega)).symm.trans h
      exact reads_apps_of as hh (.inr ⟨_, List.getElem_mem _, hi⟩)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => ∃ i G', i ≤ c ∧ l' 16 = i ∧
    l' 17 = R.spine m t (c - i) ∧ Up m G B m' G' F c ∧ Kept m m' F sp ∧ Grow m₂ G₂ m' G' ∧
    (∀ y, y ∉ [16, 17, 18, 19, 25] → l' y = l y) ∧ ∀ j, i ≤ j → j < c → ∀ a, G.term (argAt m t c j) = some a →
      ArgAt B m' G' E I x (vsp m) j a) ?_ ?_ ?_))))
  · refine ⟨c, G₂, Nat.le_refl _, ?_, ?_, U₂, k₂, .refl _ _, fun y hy => ?_, fun j h1 h2 => by omega⟩ <;>
      evloc [l0, l7, Nat.sub_self]
    · rfl
    · simp only [List.mem_cons, not_or] at hy; simp only [hy, ite_false]
  · rintro n' hn m' l' ⟨i, G', hi, e16, e17, U, kp, K, el, cells⟩ h0
    evloc [e16] at h0
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hnd := hc (c - (j + 1)) (by omega)
    have ej : (j + 1 + 2 ^ 64 - 1) % 2 ^ 64 = j := by omega
    have es : (vsp m + j) % 2 ^ 64 = vsp m + j := by omega
    have eu : c - 1 - j = c - (j + 1) := by omega
    have nd' : rd m' .nd (R.spine m t (c - (j + 1))) = rd m .nd (R.spine m t (c - (j + 1))) := U.grow.fixed _ (by simp) _
    have ha := hargs j (by omega)
    have rj := rds j (by omega) _ ha
    have f' := (U.frame f).mono rj
    have hin := f'.inst U.inv
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₃ l₃ => l₃ 16 = j ∧
      l₃ 18 = rd m .nd (R.spine m t (c - (j + 1))) ∧ (∀ y, y ∉ [16, 17, 18, 19, 25] → l₃ y = l y) ∧ l₃ 19 < 2 ^ 32 ∧
      ∃ G₃, Step m' G' B m₃ G₃ F ∧ Kept m' m₃ F sp ∧
        (l₃ 19 = 0 ∧ x.testBit j ∨ Ok (B := B) m₃ G₃ (Cl m₃ G₃ as[j] E I) (l₃ 19))) ?_ ?_)))))
    · have frz : ∀ v w u y, y ∉ [16, 17, 18, 19, 25] → set (set (set l' 18 v) 16 w) 19 u y = l y := fun v w u y hy => by
        have := el y hy
        simp only [List.mem_cons, not_or] at hy; simp only [set, hy, ite_false]; exact this
      refine wp_ite (fun h => wp_set ?_) fun h => ?_
      · evloc at h
        rw [he10 _ _ fun y hy => by
          have := el y hy; simp only [List.mem_cons, not_or] at hy; simp only [set, hy, ite_false]; exact this] at h
        simp only [set, Nat.reduceEqDiff, ite_true, ite_false, e16, ej] at h
        refine ⟨?_, ?_, frz _ _ _, show (0 : Nat) < 2 ^ 32 by decide, G', .refl U.inv F, .of_eq fun _ => rfl, .inl ⟨rfl, ?_⟩⟩
        · evloc [e16, ej]
        · evloc [e17, nd']
        · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
          rw [Nat.mod_eq_of_lt (show j < 64 by omega)] at h; omega
      · have ha' : G'.term (argAt m t c j) = some as[j] := by rw [U.grow.ghost.term]; exact ha
        refine wp_fetch (fun k hk => he k (Nat.lt_of_lt_of_le hk hn) m' G' _ _ F I sp E U.inv ha' f' hF hsp hI32)
          (fun h48 => ⟨G', .refl U.inv F, .of_eq fun _ => rfl, eval_var U.inv ha' f' (Nat.le_trans hF hsp) h48⟩) ?_ (fun v => ?_) ?_
        · evloc [argE, e17, nd', argAt, eu]; rfl
        · evloc [argE, e17, nd', el 2 (by decide), el 3 (by decide), el 4 (by decide), l2, l3, l4, argAt, eu]; rfl
        · rintro m₃ r v ⟨G₃, S₃, a1, a2⟩
          refine ⟨?_, ?_, fun y hy => by
              have := frz (rd m' .nd (l' 17)) ((l' 16 + 2 ^ 64 - 1) % 2 ^ 64) r y hy
              simp only [List.mem_cons, not_or] at hy; simp only [set, hy, ite_false] at this ⊢; exact this, Nat.lt_trans (S₃.inv.is_lt a2.1) (by decide), G₃, S₃, a1, .inr a2⟩
          · evloc [e16, ej]
          · evloc [e17, nd']
    · rintro m₃ l₃ ⟨g16, g18, gl, g32, G₃, S₃, kp₃, hv⟩
      have U₃ := U.step S₃
      obtain ⟨U₄, K₄⟩ := U₃.store (j := j) (v := l₃ 19) (by omega)
      have K₃ := S₃.grow.trans K₄
      have new : rd (wr m₃ .st (vsp m + j) (l₃ 19)) .st (vsp m + j) = l₃ 19 := by
        rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt g32
      refine wp_seq (wp_store (wp_set ⟨j, G₃, by omega, ?_⟩))
      evloc [fnE, g16, g18, gl 6 (by decide), l6, es, true_and]
      refine ⟨by rw [show c - j = c - (j + 1) + 1 by omega]; rfl, U₄,
        (kp.trans kp₃).trans (.of_eq fun i => by rw [rd_wr, ite_eq_right (by simp)]), K.trans K₃, fun y hy => ?_,
        fun j' h1 h2 a h => ?_⟩
      · have := gl y hy; simp only [List.mem_cons, not_or] at hy; simp only [hy, ite_false]; exact this
      · by_cases hj : j' = j
        · subst hj
          cases ha.symm.trans h
          unfold ArgAt; rw [new]
          exact hv.imp id fun h => h.cl_fwd K₄ S₃.inv (f'.step S₃ |>.inst S₃.inv) (f'.step S₃).is
        · have f₁ := (U.frame f).mono (rds j' h2 a h)
          refine (cells j' (by omega) h2 a h).fwd K₃ U.inv hin f₁.is ?_
          rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact S₃.st _ (by rw [U.vsp]; omega)
  · rintro m' l' ⟨i, G', hi, e16, e17, U, kp, K, el, cells⟩ h0
    obtain rfl : i = 0 := by simpa only [Cnd.holds, Exp.eval, e16, Classical.not_not] using h0
    exact hQ m' G' l' U kp K el fun j hj => cells j (Nat.zero_le j) hj

theorem wp_args (he : ∀ j < n, EvalSpec B (prog X) j .eval) {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (ht : G.term t = some tt) (f : Frame m G F tt.reads E I) (hF : F ≤ sp) (hsp : sp ≤ 2 ^ 31) (hI32 : I < 2 ^ 32)
    (hc : Chain m t c) (h31 : vsp m + c < 2 ^ 31) {m₂ : Mem} {G₂ : Ghost} (U₂ : Up m G B m₂ G₂ F c)
    (k₂ : Kept m m₂ F sp) (l0 : l 0 = t) (l2 : l 2 = F) (l3 : l 3 = I) (l4 : l 4 = sp) (l6 : l 6 = vsp m)
    (l7 : l 7 = c) (l10 : l 10 = x)
    (hQ : ∀ m' G' l', Up m G B m' G' F c → Kept m m' F sp → Grow m₂ G₂ m' G' →
      (∀ y, y ∉ [16, 17, 18, 19, 25] → l' y = l y) →
      (∀ j < c, ∀ a, G.term (argAt m t c j) = some a → ArgAt B m' G' E I x (vsp m) j a) → Q m' l') :
    wp (prog X) (fun _ => True) n evalappP.args Q m₂ l :=
  wp_ite (fun h => wp_argsBut he hI ht f hF hsp hI32 hc h31 U₂ k₂ l0 l2 l3 l4 l6 l7
      (fun _ _ _ => Eq.symm (l10.symm.trans h)) hQ)
    fun _ => wp_argsBut he hI ht f hF hsp hI32 hc h31 U₂ k₂ l0 l2 l3 l4 l6 l7 (fun _ _ h => (h 10 (by decide)).trans l10) hQ

theorem add_bit {x k : Nat} (h : x < 2 ^ k) (j : Nat) : (x + 2 ^ k).testBit j ↔ x.testBit j ∨ j = k := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [Nat.add_comm, this, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
  exact or_comm.trans (or_congr_right eq_comm)

def Unread (G : Ghost) (x k y : Nat) : Prop :=
  ∀ yy, G.term y = some yy → ∀ j, x.testBit j → j < k ∧ ¬ yy.reads (k - 1 - j)

theorem wp_lams {l : Loc} {Q : Mem → Loc → Prop} {h : Nat} {hh : Tree} (hI : Inv m G B) (hh' : G.term h = some hh)
    (l7 : l 7 < 2 ^ 32) (l8 : l 8 = h) (l10 : l 10 = 0) (l11 : l 11 = 0)
    (hQ : ∀ l', Lams m h (l' 11) (l' 8) → l' 11 ≤ l 7 → Unread G (l' 10) (l' 11) (l' 8) →
      (∀ y, y ∉ [8, 10, 11] → l' y = l y) → Q m l') :
    wp (prog X) (fun _ => True) n (.loop (&11 ≺ &7 ⋏ isLam &8) (8 ≔ argE (L .nd &8) ;;
      .ite (reads0 (L .mk &8) ⋎ .not (&11 ≺ #48)) .skip (10 ≔ &10 ⊞ .shlv #1 &11) ;; 11 ≔ &11 ⊞ #1)) Q m l := by
  refine wp_loop (fun m' l' => m = m' ∧ Lams m h (l' 11) (l' 8) ∧ l' 11 ≤ l 7 ∧ Unread G (l' 10) (l' 11) (l' 8) ∧
    ∀ y, y ∉ [8, 10, 11] → l' y = l y) ⟨rfl, ?_, ?_, ?_, fun _ _ => rfl⟩ ?_ ?_
  · rw [l8, l11]; exact .nil
  · rw [l11]; exact Nat.zero_le _
  · rw [l10]; intro _ _ j hj; simp at hj
  · rintro k - _ l' ⟨rfl, L, h1, un, g⟩ ⟨h2, h3⟩
    evloc [isLam, g 7 (by decide)] at h2 h3
    generalize h11 : l' 11 = k at *
    generalize h8 : l' 8 = y at *
    generalize h10 : l' 10 = x at *
    obtain ⟨yy, hy, -⟩ := L.spec hI hh'
    obtain ⟨A, b, rfl, hb⟩ := lam_node hI hy h3
    have old : ∀ j, x.testBit j → j < k + 1 ∧ ¬ b.reads (k + 1 - 1 - j) := fun j hj => by
      obtain ⟨a1, a2⟩ := un _ hy j hj
      exact ⟨by omega, fun h => a2 (.inr (by rwa [show k - 1 - j + 1 = k + 1 - 1 - j by omega]))⟩
    have e : (k + 1) % 2 ^ 64 = k + 1 := by omega
    have L' := L.snoc h3
    refine wp_seq (wp_set (wp_seq (wp_ite (fun _ => wp_skip (wp_set ⟨rfl, ?_⟩)) fun hr => wp_set (wp_set ⟨rfl, ?_⟩)))) <;>
      evloc [argE, h8, h10, h11, e]
    · refine ⟨L', h2, fun bb hbb j hj => ?_, fun y hy => ?_⟩
      · cases hb.symm.trans hbb; exact old j hj
      · have := g y hy; simp only [List.mem_cons, not_or] at hy; simp only [hy, ite_false]; exact this
    · evloc [not_or, Classical.not_not, h11] at hr
      obtain ⟨hr, h48⟩ := hr
      have r0 := reads0_not hr (hI.terms _ _ hb) (by evloc [argE, h8]; rfl)
      have xk : x < 2 ^ k := Nat.lt_pow_two_of_testBit _ fun j hj => by
        by_contra h; have := (un _ hy j (by simpa using h)).1; omega
      have p48 : 2 ^ k ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) (by omega)
      have e' : (x + 1 * 2 ^ (k % 64) % 2 ^ 64) % 2 ^ 64 = x + 2 ^ k := by
        rw [Nat.mod_eq_of_lt (show k < 64 by omega), Nat.one_mul]; omega
      rw [e']
      refine ⟨L', h2, fun bb hbb j hj => ?_, fun y hy => ?_⟩
      · cases hb.symm.trans hbb
        rcases (add_bit xk j).mp hj with hj | rfl
        · exact old j hj
        · exact ⟨Nat.lt_succ_self _, by rwa [show j + 1 - 1 - j = 0 by omega]⟩
      · have := g y hy; simp only [List.mem_cons, not_or] at hy; simp only [hy, ite_false]; exact this
  · rintro _ l' ⟨rfl, L, h1, un, g⟩ -; exact hQ l' L h1 un g

end Soulgem.R
