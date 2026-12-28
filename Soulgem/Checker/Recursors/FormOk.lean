module

public import Soulgem.Checker.Evaluate.WalkLastOk
public import Soulgem.Checker.Recursors.NumofOk
public import Soulgem.Checker.Evaluate.Mods

/-! One step of a value, and its normal form. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

/-! ### Projections -/

omit [Tabs B] in
theorem proj_name (V : Vals m G) {v : Nat} (hv : Is m v) (hk : kind m v = 10) :
    ∃ S, G.name (rd m .va v) = some S ∧ Is m (rd m .vc v) := by
  cases (V v hv).shape with
  | proj _ h2 h3 => exact ⟨_, h2, h3⟩
  | _ => omega

omit [Tabs B] in
theorem Proj.of (K : Grow m G m' G') {v : Nat} (hv : Is m v) (hk : kind m v = 10) {w : Named B} {s : Tree} (h : Of m' G' v w s) :
    Proj B (rd m .va v) (rd m .vb v) (rd m .vc v) m' G' w s := by
  cases h with
  | proj c1 c2 c3 => rw [K.va hv] at c2; rw [K.vc hv] at c3; exact ⟨_, _, c2, c3, by rw [K.vb hv]⟩
  | blank h | leaf _ h | var h | clo _ h | happ _ h | capp _ h => rw [K.kind hv] at h; omega

theorem field_ok [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hw' : ∀ j < n, FormSpec B (prog Y) j .cheap (fun v sp => [v, 0, sp]) True)
    (hl : ∀ j < n, RedLitfieldSpec B (prog Y) j) (hY : prog Y .field = fieldP) : FieldSpec B (prog Y) n := by
  intro how m G a i v sp S hI hS hi hs hsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_mono (Q' := fun m₁ l₁ => ∃ G₁ u, Step m G B m₁ G₁ sp ∧ l₁ = set (args [a, i, v, sp, how]) 2 u ∧ Ok (B := B) m₁ G₁ (Of m₁ G₁ v) u)
    (wp_ite (fun _ => wp_form hw' hI hs hsp rfl fun _ G₁ u S o => ⟨G₁, u, S, rfl, o⟩) fun _ => wp_form hw hI hs hsp rfl fun _ G₁ u S o => ⟨G₁, u, S, rfl, o⟩) ?_)
  rintro m₁ _ ⟨G₁, u, S₁, rfl, o⟩
  have K := S₁.grow
  have U := S₁.inv.vals u o.1
  have rows := Forms.get S₁.inv.tabs
  -- a projection of `u` is one of `v`
  have low : ∀ {w : Named B} {s}, Proj B a i v m₁ G₁ w s → w.Good s → ∃ S' e t, s = .proj S' i e ∧
      G₁.name a = some S' ∧ Fill m₁ G₁ w u t ∧ w.Red s (.proj S' i t) := by
    rintro w s ⟨S', e, c2, c3, rfl⟩ hg
    obtain ⟨t, ft, rt⟩ := o.2 w e c3 (World.Good.proj hg)
    exact ⟨S', e, t, rfl, c2, ft, _root_.Soulgem.World.Red.proj rt⟩
  refine wp_ite (fun hl34 => ?_) fun _ => ?_
  · have hl34 : kind m₁ u = 3 ∨ kind m₁ u = 4 := hl34
    refine call_eq (vals := [a, i, u]) (fun j hj => hl j hj m₁ G₁ _ _ u S S₁.inv (K.ghost.name hS) hi o.1 hl34) rfl ?_
    rintro m₂ r ⟨G₂, S₂, o₂⟩
    refine ⟨G₂, S₁.trans (S₂ sp) (Nat.le_refl _), fun h => (o₂ h).red fun w s hs' hg => ?_⟩
    obtain ⟨S', e, c2, c3, rfl⟩ := hs'
    obtain ⟨S', e, t, h, c2, ft, rt⟩ := low (w := w) ⟨S', e, (K.ghost.name hS).trans ((S₂ sp).grow.ghost.name (K.ghost.name hS) ▸ c2),
      c3.back (S₂ sp).grow S₁.inv.vals (K.is hs), rfl⟩ hg
    exact ⟨_, ⟨S', t, (S₂ sp).grow.ghost.name c2, ft.fwd (S₂ sp).grow S₁.inv.vals o.1, rfl⟩, rt⟩
  have r32 : rr m₁ a 2 < 2 ^ 32 := rd_lt m₁ .rr _
  have hca : rd m₁ .ci a < 2 ^ 32 := rd_lt m₁ .ci _
  have vc32 : rd m₁ .vc u < 2 ^ 32 := rd_lt m₁ .vc u
  have c10 : cnt m₁ u < 4096 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  have e3 : (rowE &0).eval m₁ (set (args [a, i, v, sp, how]) 2 u) = rd m₁ .ci a * 4 := by
    simp only [rowE, Exp.eval, args, set, List.getD_cons_zero, show (0 : Nat) = 2 ↔ False by decide, ite_false]; omega
  rw [e3]
  have ei : ∀ {l : Loc} {i}, i < 4 → l 3 = rd m₁ .ci a * 4 → (L .rr (&3 ⊞ #i)).eval m₁ l = rr m₁ a i :=
    fun {l i} hi h => by simp only [Exp.eval, h, rr]; congr 1; omega
  have ec : ∀ {l : Loc}, l 2 = u → (rcntE &2).eval m₁ l = cnt m₁ u := fun h => by simp only [rcntE, Exp.eval, h]; rfl
  rw [ec rfl]
  have e5 : ∀ {l : Loc}, l 3 = rd m₁ .ci a * 4 → l 1 = i → (L .rr (&3 ⊞ #2) ⊞ &1 : Exp).eval m₁ l =
      rr m₁ a 2 + i := fun {l} h h' => by
    have := ei (l := l) (i := 2) (by decide) h
    rw [Exp.eval, this]; simp only [Exp.eval, h']; omega
  rw [e5 rfl rfl]
  refine wp_ite (fun ⟨h1, h2, h3, h4⟩ => ?_) fun _ => wp_set ⟨G₁, S₁, fun h => absurd h (by simp [set, Exp.eval])⟩
  have h1 : kind m₁ u = 8 := h1
  have h2 : rr m₁ a 0 = 0 := h2
  rw [Cnd.holds, ei (by decide) rfl] at h3
  have h3 : rr m₁ a 1 = (rd m₁ .va u + 1) % 2 ^ 64 := h3
  have va32 : rd m₁ .va u < 2 ^ 32 := rd_lt m₁ .va u
  have h3 : rr m₁ a 1 = rd m₁ .va u + 1 := by omega
  have h4 : rr m₁ a 2 + i < cnt m₁ u := h4
  refine arg_eval (v := u) rfl rfl (by show rd m₁ .vc u + (rr m₁ a 2 + i) < _; omega) ⟨G₁, S₁, fun _ => ?_⟩
  show Ok m₁ G₁ (Proj B a i v m₁ G₁) (arg m₁ u (rr m₁ a 2 + i))
  refine ⟨(U.args _ h4).1, fun w s hs' hg => ?_⟩
  obtain ⟨S', e, t, rfl, c2, ft, r1⟩ := low hs' hg
  cases ft with
  | @capp _ k lk as d1 d2 d3 d4 =>
    have cas := Fill.all_closed d4
    have hj : rr m₁ a 2 + i < as.length := by omega
    exact ⟨_, d4 _ hj, r1.trans (rows.structs _ S' c2 h2 (by omega) k (by rw [h3]; exact S₁.inv.con _ _ _ _ d2) lk as _ cas hj _ (r1.good hg))⟩
  | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega

/-! ### The kept form -/

theorem wp_keep [Forms B] {d : Col} (hd : d = .m2 ∨ d = .m3) {v r F : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (o : l r ≠ 0 → 1 < l v ∧ Is m (l v) ∧ Ok (B := B) m G (Of m G (l v)) (l r)) (hQ : ∀ m', Step m G B m' G F → Q m' l) :
    wp (prog Y) (fun _ => True) n (keepAt d v r) Q m l := by
  refine wp_ite (fun _ => wp_store (hQ _ (memo_step hd hI o))) fun _ => wp_when (fun hc => ?_) fun _ => hQ _ (.refl hI _)
  have hc : rd m .st noted < 2 ^ 15 := hc
  have g31 : vsp m ≤ gap := hI.vsp
  have en : noted = 2147491840 := by decide
  have eg : gap = 2147483648 := by decide
  generalize hx : rd m .st noted = x at hc
  have a : (noted + 1 + x) % 2 ^ 64 = noted + 1 + x := by omega
  refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
  simp only [Exp.eval, hx, a]
  have s1 := st_step (F := F) (i := noted + 1 + x) (v := l v) hI (by omega) (by omega)
  have s2 := st_step (F := F) (i := noted) (v := (rd (wr m .st (noted + 1 + x) (l v)) .st noted + 1) % 2 ^ 64) s1.inv
    (by rw [s1.vsp]; omega) (by omega)
  have s := s1.trans s2 (Nat.le_refl _)
  exact hQ _ (s.trans (memo_step hd s.inv fun h => ⟨(o h).1, s.grow.is (o h).2.1,
    (o h).2.2.fwd s.grow hI.vals fun _ _ h' => h'.back s.grow hI.vals (o h).2.1⟩) (Nat.le_refl _))

theorem wp_settle {F : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (hQ : ∀ m' l', Step m G B m' G F → l' 0 = l 0 → Q m' l') :
    wp (prog Y) (fun _ => True) n settle Q m l := by
  refine wp_seq (wp_mono (Q' := fun m' l' => Step m G B m' G F ∧ l' 0 = l 0) (wp_when (fun _ => ?_) fun _ => ⟨.refl hI _, rfl⟩)
    fun m' l' ⟨S, e⟩ => wp_store (hQ _ _ (S.trans (st_step S.inv (Nat.le_add_right_of_le S.inv.vsp) (show gap + 2 < 2 ^ 32 by decide)) (Nat.le_refl _)) e))
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))))
  generalize hl : set _ 3 _ = l'
  have h3 : ∃ x < 256, l' 3 = gap + 2 ^ 17 + 4 * x := by
    have h : ∀ y, ∃ x < 256, (gap + 2 ^ 17 + y % 2 ^ 8 * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = gap + 2 ^ 17 + 4 * x := fun y =>
      ⟨y % 256, Nat.mod_lt _ (by decide), by simp only [gap]; omega⟩
    subst hl
    exact h _
  have h0 : l' 0 = l 0 := by subst hl; rfl
  obtain ⟨x, hx, h3⟩ := h3
  have hv := hI.vsp
  have g : gap = 2 ^ 31 := rfl
  have s1 := st_step (F := F) (i := l' 3) (v := (L .st #gap).eval m l') hI (by omega) (by omega)
  have s2 := st_step (F := F) (i := (l' 3 + 1) % 2 ^ 64) (v := (L .st #(gap + 1)).eval (wr m .st (l' 3) ((L .st #gap).eval m l')) l') s1.inv
    (by rw [s1.vsp]; omega) (by omega)
  refine ⟨(s1.trans s2 (Nat.le_refl _)).trans (st_step s2.inv ?_ ?_) (Nat.le_refl _), h0⟩
  · show _ ≤ (l' 3 + 2) % 2 ^ 64
    rw [s2.vsp, s1.vsp]; omega
  · show (l' 3 + 2) % 2 ^ 64 < 2 ^ 32
    omega

theorem wp_undo [Forms B] {i v F : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (hQ : ∀ m' l', Step m G B m' G F → (∀ y, y ≠ i → y ≠ v → l' y = l y) → Q m' l') :
    wp (prog Y) (fun _ => True) n (undo i v) Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' l' => Step m G B m' G F ∧ ∀ y, y ≠ i → y ≠ v → l' y = l y)
    ⟨.refl hI _, fun y h _ => by rw [set, ite_eq_right h]⟩ ?_ ?_))
  · rintro k - m' l' ⟨S, f⟩ _
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))))
    have z : ∀ {m₁ : Mem} (d x), d = .m2 ∨ d = .m3 → Inv m₁ G B → Step m₁ G B (wr m₁ d x 0) G F := fun _ _ hd h =>
      memo_step hd h fun h => absurd rfl h
    have two : ∀ x y, Step m G B (wr (wr m' .m2 x 0) .m3 y 0) G F := fun x y =>
      (S.trans (z .m2 x (.inl rfl) S.inv) (Nat.le_refl _)).trans (z .m3 y (.inr rfl) (z .m2 x (.inl rfl) S.inv).inv) (Nat.le_refl _)
    have last : ∀ x y w, Step m G B (wr (wr (wr m' .m2 x 0) .m3 y 0) .st noted w) G F := fun x y w => (two x y).trans
      (st_step (two x y).inv (by rw [(two x y).vsp]; exact Nat.le_trans hI.vsp (by decide)) (by decide)) (Nat.le_refl _)
    exact ⟨last _ _ _, fun y h h' => by
      rw [set, ite_eq_right h', set, ite_eq_right h]; exact f y h h'⟩
  · rintro m' l' ⟨S, f⟩ _
    exact hQ _ _ S f

omit [Tabs B] in
theorem Ok.self {v : Nat} (h : Is m v) : Ok (B := B) m G (Of m G v) v := ⟨h, fun _ s h _ => ⟨s, h, .refl s⟩⟩

theorem moves_iff {e : Exp} {l : Loc} {v : Nat} (h : e.eval m l = v) : (moves e).holds m l ↔ 8 ≤ kind m v ∧ kind m v < 11 := by
  simp only [moves, rkindE, Cnd.holds, Exp.eval, h, Nat.not_lt]; rfl

theorem wp_kept [Forms B] {how : Nat} {e : Exp} (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, how, sp]) False) (hI : Inv m G B) {u sp x v top : Nat}
    {l : Loc} (hu : Is m u) (h1 : 1 < u) (hsp : sp ≤ 2 ^ 31) (hv : v ≠ x) (ht : top ≠ x) (lv : l v = u) (lt : l top = sp)
    (he : ∀ w, e.eval m (set l x w) = how)
    {Q : Mem → Loc → Prop} (h : ∀ m' G' r, Step m G B m' G' sp → (r ≠ 0 → Ok (B := B) m' G' (Of m' G' u) r) → Q m' (set l x r)) :
    wp (prog Y) (fun _ => True) n (kept e x v top) Q m l := by
  refine wp_seq (wp_set ?_)
  rw [show (L .m3 &v).eval m l = rd m .m3 u by simp only [Exp.eval, lv]]
  refine wp_when (fun _ => wp_seq ?_) fun h0 =>
    h m G _ (.refl hI _) fun h => (Forms.get hI.tabs).forms u h1 hu .m3 (.inr rfl) h
  refine call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' u) r)) (fun j hj => ?_) ?_
  · rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, he]
    simp only [Exp.eval, set, hv, ht, ite_false, lv, lt]
    exact wp_mono (hc j hj m G u sp hI hu trivial hsp) fun _ _ ⟨G', S, o⟩ => ⟨G', S, fun h => (o (.inr h)).1⟩
  rintro m₁ r ⟨G₁, S, o⟩
  rw [set_set]
  refine wp_when (fun _ => ?_) fun _ => h m₁ G₁ r S o
  have ex : set l x r x = r := ite_eq_left rfl
  have ev : set l x r v = u := (ite_eq_right hv).trans lv
  refine wp_keep (F := sp) (.inr rfl) S.inv (by rw [ex, ev]; exact fun h0 => ⟨h1, S.grow.is hu, o h0⟩) fun m₂ M => ?_
  exact h _ G₁ r (S.trans M (Nat.le_refl _)) fun h0 => (o h0).fwd M.grow S.inv.vals fun _ _ h => h.back M.grow S.inv.vals (S.grow.is hu)

theorem wp_tick {x : Nat} {l : Loc} {Q : Mem → Loc → Prop} (h : ∀ c, Q m (set l x c)) : wp (prog Y) (fun _ => True) n (tick x) Q m l :=
  wp_seq (wp_set (wp_need fun _ => h _))

theorem whnf_ok [Forms B] (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, 2, sp]) False)
    (hY : prog Y .whnf = whnfP) : FormSpec B (prog Y) n .whnf (fun v sp => [v, sp]) True := by
  intro m G v sp hI hv _ hsp
  unfold Runs; rw [hY]
  refine wp_when (fun h0 => ?_) fun _ => ⟨G, .refl hI _, fun _ => ⟨.self hv, fun _ => rfl⟩⟩
  rw [moves_iff (v := v) rfl] at h0
  have h1 := one_lt hI hv h0.2
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m₁ l₁ => ∃ G₁, Step m G B m₁ G₁ sp ∧ l₁ 0 = v ∧ l₁ 1 = sp ∧
    Ok (B := B) m₁ G₁ (Of m₁ G₁ v) (l₁ 2)) ⟨G, .refl hI _, rfl, rfl, .self hv⟩ ?_ ?_)))))))
  · rintro k hk m₁ l₁ ⟨G₁, S₁, l0, l1, o⟩ ⟨_, h3⟩
    refine wp_seq (wp_tick fun c => ?_)
    replace l0 : set l₁ 5 c 0 = v := l0
    replace l1 : set l₁ 5 c 1 = sp := l1
    replace o : Ok (B := B) m₁ G₁ (Of m₁ G₁ v) (set l₁ 5 c 2) := o
    replace h3 : (moves &2).holds m₁ (set l₁ 5 c) := h3
    generalize set l₁ 5 c = l₁ at *
    generalize hu : l₁ 2 = u at *
    rw [moves_iff (e := &2) (v := u) hu] at h3
    have b := S₁.grow.is hv
    have u1 := one_lt S₁.inv o.1 h3.2
    refine wp_seq (wp_set (wp_ite (fun _ => wp_seq ?_) fun h => ?_))
    · refine wp_kept (n := k) (l := set l₁ 4 (rd m₁ .m2 (l₁ 2))) (x := 3) (v := 2) (top := 1) (fun j hj => hc j (by omega)) S₁.inv o.1 u1 hsp (by decide) (by decide) hu l1 (fun _ => rfl) fun m₂ G₂ r S₂ o₂ => ?_
      refine wp_when (fun h => wp_set ⟨G₂, S₁.trans S₂ (Nat.le_refl _), l0, l1, o.via S₁.inv b S₂.grow (o₂ h)⟩) fun _ =>
        ⟨G₂, S₁.trans S₂ (Nat.le_refl _), l0, l1, ?_⟩
      simp only [set, Nat.reduceEqDiff, ite_false, hu]
      exact o.fwd S₂.grow S₁.inv.vals fun _ _ h => h.back S₂.grow S₁.inv.vals b
    · refine wp_seq (wp_set (wp_set ⟨G₁, S₁, l0, l1, ?_⟩))
      simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, hu] at h ⊢
      exact o.via S₁.inv b (.refl _ _) ((Forms.get S₁.inv.tabs).forms u u1 o.1 .m2 (.inl rfl) h)
  · rintro m₁ l₁ ⟨G₁, S₁, l0, l1, o⟩ _
    have fin : ∀ {m₂}, Step m₁ G₁ B m₂ G₁ sp → wp (prog Y) (fun _ => True) n (0 ≔ &2) (fun m' l' => ∃ G', Step m G B m' G' sp ∧
        ((True ∨ l' 0 ≠ 0) → Ok (B := B) m' G' (Of m' G' v) (l' 0) ∧ (kind m v = 11 → l' 0 = v))) m₂ l₁ := fun {m₂} S₂ =>
      wp_set ⟨G₁, S₁.trans S₂ (Nat.le_refl _), fun _ => ⟨o.fwd S₂.grow S₁.inv.vals fun _ _ h =>
        h.back S₂.grow S₁.inv.vals (S₁.grow.is hv), fun h => by omega⟩⟩
    exact wp_seq (wp_keep (.inl rfl) S₁.inv (by rw [l0]; exact fun _ => ⟨h1, S₁.grow.is hv, o⟩) fun _ => fin)

/-- In the loop of `deep`: `c` cells above the first height, the first locals as they were. -/
def Rise (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (l : Loc) (c : Nat) (m₁ : Mem) (l₁ : Loc) (G₁ : Ghost) : Prop :=
  Up m G B m₁ G₁ (l 1) c ∧ l₁ 0 = l 0 ∧ l₁ 1 = l 1 ∧ l₁ 7 = vsp m ∧ l₁ 8 = vsp m + c

theorem deep_ok [Forms B] (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, 2, sp]) False)
    (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True) {l : Loc} (hI : Inv m G B) (hsp : l 1 ≤ 2 ^ 31) :
    wp (prog Y) (fun _ => True) n deep (fun m' l' => ∃ G', Step m G B m' G' (l 1) ∧ l' 0 = l 0 ∧ l' 1 = l 1) m l := by
  have hv := hI.vsp
  let J : Mem → Loc → Prop := fun m₁ l₁ => ∃ G₁ c, Up m G B m₁ G₁ (l 1) c ∧ l₁ 0 = l 0 ∧ l₁ 1 = l 1 ∧ l₁ 7 = vsp m ∧
    (l₁ 8 = vsp m + c ∨ l₁ 8 = vsp m)
  have push : ∀ {k m₁ l₁ G₁ c}, Rise B m G l c m₁ l₁ G₁ → wp (prog Y) (fun _ => True) k deep.push J m₁ l₁ := by
    rintro k m₁ l₁ G₁ c ⟨U, l0, l1, l7, l8⟩
    refine wp_seq (wp_need fun h => ?_)
    have h : (l₁ 8 + 1) % 2 ^ 64 < 2 ^ 31 := h
    have h' : vsp m + c + 1 < 2 ^ 31 := by have := U.inv.vsp; have := U.vsp; omega
    have e : (&8 ⊞ #1 : Exp).eval m₁ l₁ = vsp m + (c + 1) := by show (l₁ 8 + 1) % 2 ^ 64 = _; omega
    refine wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))
    rw [e]
    obtain ⟨V, -⟩ := U.move (d := c + 1) (by omega)
    obtain ⟨W, -⟩ := V.store (j := c) (v := l₁ 11) (by omega)
    refine ⟨G₁, c + 1, ?_, l0, l1, l7, .inl ?_⟩
    · show Up m G B (wr _ .st (l₁ 8) (l₁ 11)) G₁ (l 1) (c + 1)
      rw [l8]; exact W
    · show (l₁ 8 + 1) % 2 ^ 64 = _
      omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := J)
    (push (c := 0) ⟨⟨hI, .refl _ _, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩) fun m₁ l₁ h => ?_)))))))))
  refine wp_seq (wp_loop J h ?_ ?_)
  rotate_left
  · rintro m₁ l₁ ⟨G₁, c, U, l0, l1, l7, -⟩ -
    refine wp_store ⟨G₁, ?_, l0, l1⟩
    show Step m G B (wr m₁ .gl 3 (l₁ 7)) G₁ (l 1)
    rw [l7]; exact (U.end hI).1
  rintro k hk m₁ l₁ ⟨G₁, c, U, l0, l1, l7, l8⟩ ⟨h8, -⟩
  replace l8 : l₁ 8 = vsp m + c := l8.resolve_right fun h => h8 (h.trans l7.symm)
  have c0 : c ≠ 0 := fun h => h8 (show l₁ 8 = l₁ 7 by omega)
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨u0, u1⟩ => ?_)))
  generalize hu : (L .st (&8 ⊟ #1)).eval m₁ l₁ = u at *
  have iu : Is m₁ u := ⟨u0, u1⟩
  let K : Mem → Loc → Prop := fun m₂ l₂ => ∃ G₂, Rise B m G l c m₂ l₂ G₂ ∧ Is m₂ u ∧ l₂ 2 = u
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := K) (wp_loop
    (fun m₂ l₂ => ∃ G₂, Rise B m G l c m₂ l₂ G₂ ∧ Is m₂ u ∧ l₂ 2 = u ∧ Is m₂ (l₂ 10))
    ⟨G₁, ⟨U, l0, l1, l7, l8⟩, iu, rfl, iu⟩ ?_ ?_) ?_)))))))))
  · rintro k' hk' m₂ l₂ ⟨G₂, ⟨U₂, i0, i1, i7, i8⟩, iu, i2, ix⟩ ⟨-, ⟨hm, -⟩, -⟩
    generalize hx : l₂ 10 = x at *
    rw [moves_iff (e := &10) (v := x) hx] at hm
    refine wp_seq (wp_set (wp_seq (wp_kept (n := k') (l := set l₂ 9 ((&9 ⊞ #1).eval m₂ l₂)) (e := #2) (x := 5) (v := 10) (top := 1) (sp := l 1) (fun j hj => hc j (by omega)) U₂.inv ix
      (one_lt U₂.inv ix hm.2) hsp (by decide) (by decide) hx i1 (fun _ => rfl) fun m₃ G₃ r S o => ?_)))
    have D : Up m G B m₃ G₃ (l 1) c := U₂.step S
    exact wp_when (fun h => wp_set ⟨G₃, ⟨D, i0, i1, i7, i8⟩, S.grow.is iu, i2, (o h).1⟩) fun _ =>
      ⟨G₃, ⟨D, i0, i1, i7, i8⟩, S.grow.is iu, i2, show Is m₃ (l₂ 10) from hx ▸ S.grow.is ix⟩
  · rintro m₂ l₂ ⟨G₂, D, iu, i2, -⟩ -
    exact ⟨G₂, D, iu, i2⟩
  rintro m₂ l₂ h
  refine wp_seq (wp_mono (Q' := K) (wp_when (fun _ => ?_) fun _ => h) ?_)
  · obtain ⟨G₂, ⟨U₂, i0, i1, i7, i8⟩, iu, i2⟩ := h
    have K' : ∀ l', l' 0 = l₂ 0 → l' 1 = l₂ 1 → l' 2 = l₂ 2 → l' 7 = l₂ 7 → l' 8 = l₂ 8 → K m₂ l' := fun l' h0 h1 h2 h7 h8 =>
      ⟨G₂, ⟨U₂, h0.trans i0, h1.trans i1, h7.trans i7, h8.trans i8⟩, iu, h2.trans i2⟩
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := K) (wp_when (fun _ => wp_set ?_) fun _ => ?_) ?_)))))
    · exact K' _ rfl rfl rfl rfl rfl
    · exact K' _ rfl rfl rfl rfl rfl
    · rintro m₃ l₃ ⟨G₃, D, iu, i2⟩
      exact wp_when (fun _ => wp_set ⟨G₃, D, iu, i2⟩) fun _ => ⟨G₃, D, iu, i2⟩
  rintro m₂ l₂ ⟨G₂, D, iu, i2⟩
  refine wp_ite (fun _ => push D) fun _ => ?_
  obtain ⟨U₂, i0, i1, i7, i8⟩ := D
  refine wp_seq (call_of (R := fun m' _ => ∃ G', Step m₂ G₂ B m' G' (l 1)) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, i2, i1]
    exact wp_mono (hw j (by omega) m₂ G₂ u (l 1) U₂.inv iu trivial hsp) fun _ _ ⟨G', S, _⟩ => ⟨G', S⟩
  rintro m₃ r ⟨G₃, S⟩
  have e : (&8 ⊟ #1 : Exp).eval m₃ (set l₂ 2 r) = vsp m + (c - 1) := by
    have := U₂.inv.vsp; have := U₂.vsp
    simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false]; omega
  refine wp_seq (wp_set (wp_seq (wp_store ?_)))
  rw [e]
  have b := U₂.inv.vsp
  obtain ⟨V, -⟩ := (U₂.step S).move (d := c - 1) (by have := U₂.vsp; omega)
  exact wp_when (fun _ => wp_set ⟨G₃, c - 1, V, i0, i1, i7, .inr i7⟩) fun _ => ⟨G₃, c - 1, V, i0, i1, i7, .inl rfl⟩

theorem cheap_ok [Forms B] {how : Nat} (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, how, sp]) False)
    (hY : prog Y .cheap = cheapP) : FormSpec B (prog Y) n .cheap (fun v sp => [v, how, sp]) True := by
  intro m G v sp hI hv _ hsp
  unfold Runs; rw [hY]
  by_cases h11 : kind m v = 11
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m₁ l₁ => m₁ = m ∧ l₁ 0 = v) ⟨rfl, rfl⟩ ?_ ?_))))
    · rintro k hk m₁ l₁ ⟨rfl, h0⟩ ⟨-, h⟩
      rw [moves_iff (e := &0) h0] at h; omega
    · rintro m₁ l₁ ⟨rfl, h0⟩ _
      exact ⟨G, .refl hI _, fun _ => ⟨by rw [h0]; exact .self hv, fun _ => h0⟩⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m₁ l₁ => ∃ G₁, Step m G B m₁ G₁ sp ∧ (l₁ 1 = how ∧ l₁ 2 = sp) ∧
    Ok (B := B) m₁ G₁ (Of m₁ G₁ v) (l₁ 0)) ⟨G, .refl hI _, ⟨rfl, rfl⟩, .self hv⟩ ?_ ?_))))
  · rintro k hk m₁ l₁ ⟨G₁, S₁, l1, o⟩ ⟨_, hm⟩
    refine wp_seq (wp_tick fun c => ?_)
    replace l1 : set l₁ 4 c 1 = how ∧ set l₁ 4 c 2 = sp := l1
    replace o : Ok (B := B) m₁ G₁ (Of m₁ G₁ v) (set l₁ 4 c 0) := o
    replace hm : (moves &0).holds m₁ (set l₁ 4 c) := hm
    generalize set l₁ 4 c = l₁ at *
    refine wp_ite (fun _ => wp_set ⟨G₁, S₁, l1, o⟩) fun _ => ?_
    generalize hu : l₁ 0 = u at *
    rw [moves_iff (e := &0) (v := u) hu] at hm
    have u1 := one_lt S₁.inv o.1 hm.2
    have b := S₁.grow.is hv
    refine wp_seq (wp_kept (n := k) (l := l₁) (e := &1) (x := 3) (v := 0) (top := 2) (fun j hj => hc j (by omega)) S₁.inv o.1 u1 hsp (by decide) (by decide) hu l1.2
      (fun _ => l1.1) fun m₂ G₂ r S₂ o₂ => ?_)
    refine wp_when (fun h => wp_set ⟨G₂, S₁.trans S₂ (Nat.le_refl _), l1, o.via S₁.inv b S₂.grow (o₂ h)⟩) fun _ =>
      ⟨G₂, S₁.trans S₂ (Nat.le_refl _), l1, ?_⟩
    simp only [set, Nat.reduceEqDiff, ite_false, hu]
    exact o.fwd S₂.grow S₁.inv.vals fun _ _ h => h.back S₂.grow S₁.inv.vals b
  · rintro m₁ l₁ ⟨G₁, S₁, -, o⟩ _
    exact ⟨G₁, S₁, fun _ => ⟨o, fun h => absurd h h11⟩⟩

/-! ### One step -/

/-- The arguments of `v` in the cells from `p` on. -/
def Spread (m : Mem) (v : Nat) (m₁ : Mem) (p : Nat) : Prop := ∀ j < cnt m v, rd m₁ .st (p + j) = arg m v j

theorem Spread.args {v p : Nat} {m₁ : Mem} (hI : Inv m G B) (hv : Is m v) (h : Spread m v m₁ p) (K : Grow m G m' G') {w : Named B}
    {as : List Tree} (h1 : as.length = cnt m' v) (h2 : ∀ j (h : j < as.length), Fill m' G' w (arg m' v j) as[j]) :
    List.Forall₂ (Arg m' G' w) (vec m₁ p (cnt m v)) as := by
  rw [K.cnt hv] at h1
  refine List.forall₂_iff_get.mpr ⟨by rw [length_vec, h1], fun j h3 h4 => ?_⟩
  have := h2 j h4
  rw [K.argOf hv (hI.vals v hv) (h1 ▸ h4)] at this
  simp only [List.get_eq_getElem, vec_get, h j (h1 ▸ h4)]
  exact ⟨this.closed, .inr this⟩

theorem Spread.capp {v p : Nat} {m₁ : Mem} (hI : Inv m G B) (hv : Is m v) (h : Spread m v m₁ p) (K : Grow m G m' G') (hk : kind m v = 8)
    {nm us} (hcon : G.con (rd m .va v) (rd m .vb v) = some (nm, us)) {w : Named B} {s : Tree} (hs : Of m' G' v w s) :
    Ap m' G' (Con B nm us) (vec m₁ p (cnt m v)) w s := by
  have hk' := K.kind hv
  cases hs with
  | @capp _ c us' as h1 h2 h3 h4 =>
    rw [K.va hv, K.vb hv, K.ghost.con hcon] at h2
    cases h2
    exact ⟨_, as, rfl, h.args hI hv K h3 h4, rfl⟩
  | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega

theorem Spread.happ {v p : Nat} {m₁ : Mem} (hI : Inv m G B) (hv : Is m v) (h : Spread m v m₁ p) (K : Grow m G m' G') (hk : kind m v = 9)
    {w : Named B} {s : Tree} (hs : Of m' G' v w s) :
    Ap m' G' (Of m' G' (rd m .va v)) (vec m₁ p (cnt m v)) w s := by
  have hk' := K.kind hv
  cases hs with
  | happ as h1 h2 h3 h4 =>
    rw [K.va hv] at h2
    exact ⟨_, as, h2, h.args hI hv K h3 h4, rfl⟩
  | blank h | leaf _ h | var h | clo _ h | capp _ h | proj h => omega

/-- What the parts of one step keep: the locals `ys`, and a form of `v` in local 6. -/
def Tried (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (v sp : Nat) (l : Loc) (m' : Mem) (l' : Loc) : Prop :=
  ∃ G', Step m G B m' G' sp ∧ (∀ y ∈ [0, 1, 2, 4, 5, 9, 10], l' y = l y) ∧ (l' 6 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l' 6))

theorem wp_try {f : Fn} (hf : ∀ j < n, StepSpec B (prog Y) j f) {v sp p c : Nat} {l l' : Loc} {nm : Name} {us : List RawLevel}
    {m₀ : Mem} {G₀ : Ghost} (hI₀ : Inv m₀ G₀ B) (hv : Is m₀ v) (K₀ : Grow m₀ G₀ m G) (hk : kind m₀ v = 8) (hc : cnt m₀ v = c)
    (hcon : G₀.con (rd m₀ .va v) (rd m₀ .vb v) = some (nm, us)) (sd : Spread m₀ v m p) (hp : p + c ≤ vsp m) (hsp : sp ≤ 2 ^ 31)
    (l2 : l 2 = sp) (l4 : l 4 = c) (l5 : l 5 = p) (l9 : l 9 = rd m₀ .va v) (l10 : l 10 = rd m₀ .vb v)
    (T : Tried B m G v sp l m' l') :
    wp (prog Y) (fun _ => True) n (.call 6 f [&9, &10, &5, &4, &2]) (Tried B m G v sp l) m' l' := by
  obtain ⟨G', S, eq, -⟩ := T
  have K := K₀.trans S.grow
  have cells : StVals m p c := fun j hj => by
    rw [sd j (hc ▸ hj)]; exact K₀.is ((hI₀.vals v hv).args j (hc ▸ hj)).1
  refine call_of (R := fun m₂ r => ∃ G₂, Step m' G' B m₂ G₂ sp ∧ (r ≠ 0 → Ok (B := B) m₂ G₂ (Ap m₂ G₂ (Con B nm us) (vec m p c)) r))
    (fun j hj => ?_) ?_
  · simp only [List.map_cons, List.map_nil, Exp.eval, eq 9 (by decide), eq 10 (by decide), eq 5 (by decide), eq 4 (by decide),
      eq 2 (by decide), l2, l4, l5, l9, l10]
    have := hf j hj m' G' (rd m₀ .va v) (rd m₀ .vb v) p c sp nm us S.inv (K.ghost.con hcon) (rd_lt m₀ .vb v) (by rw [S.vsp]; exact hp)
      (cells.step S hp) hsp
    rwa [vec_step S hp] at this
  · rintro m₂ r ⟨G₂, S₂, o⟩
    refine ⟨G₂, S.trans S₂ (Nat.le_refl _), fun y hy => ?_, fun h => (o h).mono fun w s hs => ?_⟩
    · rw [set, ite_eq_right (by rintro rfl; revert hy; decide)]; exact eq y hy
    · have := sd.capp hI₀ hv (K.trans S₂.grow) hk hcon hs
      rwa [hc] at this

theorem wp_capp (hw : ∀ j < n, NumofSpec B (prog Y) j) (hn : ∀ j < n, NatcallSpec B (prog Y) j)
    (hl : ∀ j < n, StepSpec B (prog Y) j .litcall) (hi : ∀ j < n, StepSpec B (prog Y) j .iota) (hu : ∀ j < n, StepSpec B (prog Y) j .unfold)
    (hx : ∀ j < n, StepSpec B (prog Y) j .walk)
    {v sp p c : Nat} {l : Loc} {m₀ : Mem} {G₀ : Ghost} (hI₀ : Inv m₀ G₀ B) (hv : Is m₀ v) (hI : Inv m G B) (K₀ : Grow m₀ G₀ m G)
    (hk : kind m₀ v = 8) (hc : cnt m₀ v = c) (sd : Spread m₀ v m p) (hp : p + c ≤ vsp m) (hsp : sp ≤ 2 ^ 31)
    (l0 : l 0 = v) (l2 : l 2 = sp) (l4 : l 4 = c) (l5 : l 5 = p) (l6 : l 6 = 0) (l9 : l 9 = rd m₀ .va v) :
    wp (prog Y) (fun _ => True) n coreP.capp (fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 5 = p ∧
      (l' 6 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l' 6))) m l := by
  obtain ⟨nm, us, hcon⟩ := hI₀.capp hv hk
  have hvsp := hI.vsp
  refine wp_seq (wp_set ?_)
  have l10 : (L .vb &0).eval m l = rd m₀ .vb v := by simp only [Exp.eval, l0]; exact K₀.vb hv
  rw [l10]
  have g : ∀ y, y ≠ 10 → set l 10 (rd m₀ .vb v) y = l y := fun y h => by rw [set, ite_eq_right h]
  have g10 : set l 10 (rd m₀ .vb v) 10 = rd m₀ .vb v := rfl
  generalize set l 10 (rd m₀ .vb v) = l₁ at *
  have T₀ : Tried B m G v sp l₁ m l₁ := ⟨G, .refl hI _, fun _ _ => rfl, fun h => absurd ((g 6 (by decide)).trans l6) h⟩
  have go : ∀ {f : Fn} {k : Nat} {m' l'}, k ≤ n → (∀ j < n, StepSpec B (prog Y) j f) → Tried B m G v sp l₁ m' l' →
      wp (prog Y) (fun _ => True) k (.call 6 f [&9, &10, &5, &4, &2]) (Tried B m G v sp l₁) m' l' := fun {f k m' l'} hk' hf T =>
    wp_try (fun j hj => hf j (by omega)) hI₀ hv K₀ hk hc hcon sd hp hsp ((g 2 (by decide)).trans l2) ((g 4 (by decide)).trans l4)
      ((g 5 (by decide)).trans l5) ((g 9 (by decide)).trans l9) g10 T
  refine wp_seq (wp_mono (Q' := Tried B m G v sp l₁) (wp_when (fun _ => wp_ite (fun ⟨h1, h2, _⟩ => ?_)
    fun _ => wp_when (fun _ => go (Nat.le_refl _) hl T₀) fun _ => T₀) fun _ => T₀) fun m₁ l₁' T₁ => ?_)
  · -- a native operation on two values
    have h1 : c = 2 := by simpa only [Cnd.holds, Exp.eval, g 4 (by decide), l4] using h1
    have h2 : rd m₀ .vb v = 0 := by simpa only [Cnd.holds, Exp.eval, g10] using h2
    subst h1
    have hcon₂ := hcon
    rw [h2] at hcon₂
    have hus := hI₀.lits.2.2 _ _ _ hcon₂
    subst hus
    have cs : ∀ j < 2, Is m (rd m .st (p + j)) := fun j hj => by
      rw [sd j (hc ▸ hj)]; exact K₀.is ((hI₀.vals v hv).args j (hc ▸ hj)).1
    refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' (rd m .st p)) r)) (fun j hj => ?_) ?_)
    · simp only [List.map_cons, List.map_nil, Exp.eval, g 5 (by decide), g 2 (by decide), l5, l2]
      exact hw j hj m G _ sp hI (cs 0 (by decide)) hsp
    rintro m₁ x ⟨G₁, S₁, o₁⟩
    have keep : ∀ {y x : Nat} {l' : Loc}, (∀ z ∈ [0, 1, 2, 4, 5, 9, 10], l' z = l₁ z) → y = 7 ∨ y = 8 →
        ∀ z ∈ [0, 1, 2, 4, 5, 9, 10], set l' y x z = l₁ z := fun {y x l'} h hy z hz => by
      rw [set, ite_eq_right]; exacts [h z hz, by rintro rfl; rcases hy with rfl | rfl <;> revert hz <;> decide]
    refine wp_when (fun hx => ?_) fun _ => ⟨G₁, S₁, keep (fun _ _ => rfl) (.inl rfl), fun h => absurd ((g 6 (by decide)).trans l6) h⟩
    have o₁ := o₁ hx
    have ep : (p + 1) % 2 ^ 64 = p + 1 := by omega
    have st₁ : rd m₁ .st (p + 1) = rd m .st (p + 1) := S₁.st _ (by omega)
    refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' (rd m .st (p + 1))) r)) (fun j hj => ?_) ?_)
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_false, g 5 (by decide), g 2 (by decide), l5, l2, ep, st₁]
      exact hw j hj m₁ G₁ _ sp S₁.inv (S₁.grow.is (cs 1 (by decide))) hsp
    rintro m₂ y ⟨G₂, S₂, o₂⟩
    refine wp_when (fun hy => ?_) fun _ => ⟨G₂, S₁.trans S₂ (Nat.le_refl _), keep (keep (fun _ _ => rfl) (.inl rfl)) (.inr rfl),
      fun h => absurd ((g 6 (by decide)).trans l6) h⟩
    have o₂ := o₂ hy
    have K₂ := (K₀.trans S₁.grow).trans S₂.grow
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₂ G₂ B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (RedTwo B nm m' G' x y) r)) (fun j hj => ?_) ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, g 9 (by decide), l9]
      exact hn j hj m₂ G₂ _ nm [] x y S₂.inv (K₂.ghost.con hcon₂) (S₂.grow.is o₁.1) o₂.1
    rintro m₃ r ⟨G₃, S₃, o₃⟩
    refine ⟨G₃, (S₁.trans S₂ (Nat.le_refl _)).trans (S₃ sp) (Nat.le_refl _), fun y hy => ?_, fun h => (o₃ h).red fun w s hs hg => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have K₃ := (S₃ sp).grow
    obtain ⟨f, ts, rfl, h2, rfl⟩ := sd.capp hI₀ hv (K₂.trans K₃) hk hcon hs
    rw [hc] at h2
    cases h2 with
    | @cons _ t₁ _ _ a₁ h2 =>
    cases h2 with
    | @cons _ t₂ _ _ a₂ h2 =>
    cases h2
    have b₁ := a₁.2.resolve_left (Nat.pos_iff_ne_zero.mp (cs 0 (by decide)).1)
    have b₂ := a₂.2.resolve_left (Nat.pos_iff_ne_zero.mp (cs 1 (by decide)).1)
    have I₁ := S₁.inv
    obtain ⟨u₁, f₁, r₁⟩ := (o₁.fwd (S' := Of m₃ G₃ (rd m .st p)) (S₂.grow.trans K₃) I₁.vals fun _ _ h =>
      h.back (S₂.grow.trans K₃) I₁.vals (S₁.grow.is (cs 0 (by decide)))).2 w t₁ b₁ (World.Good.args hg _ (.head _))
    obtain ⟨u₂, f₂, r₂⟩ := (o₂.fwd (S' := Of m₃ G₃ (rd m .st (p + 1))) K₃ S₂.inv.vals fun _ _ h =>
      h.back K₃ S₂.inv.vals ((S₁.grow.trans S₂.grow).is (cs 1 (by decide)))).2 w t₂ b₂ (World.Good.args hg _ (.tail _ (.head _)))
    exact ⟨_, ⟨u₁, u₂, f₁, f₂, rfl⟩, ((World.Red.refl _).app r₁).app r₂⟩
  · refine wp_seq (wp_mono (Q' := Tried B m G v sp l₁) (wp_when (fun _ => go (Nat.le_refl _) hi T₁) fun _ => T₁) fun m₂ l₂ T₂ => ?_)
    refine wp_seq (wp_mono (Q' := Tried B m G v sp l₁) (wp_when (fun _ => go (Nat.le_refl _) hx T₂) fun _ => T₂) fun m₂ l₂ T₂ => ?_)
    refine wp_mono (wp_when (fun _ => go (Nat.le_refl _) hu T₂) fun _ => T₂) ?_
    rintro m₃ l₃ ⟨G₃, S₃, eq, o⟩
    exact ⟨G₃, S₃, (eq 5 (by decide)).trans ((g 5 (by decide)).trans l5), o⟩

theorem wp_happ {how : Nat} (hf : ∀ j < n, FieldSpec B (prog Y) j) (ha : ∀ j < n, ApplySpec B (prog Y) j)
    {v sp p c : Nat} {l : Loc} {m₀ : Mem} {G₀ : Ghost} (hI₀ : Inv m₀ G₀ B) (hv : Is m₀ v) (hI : Inv m G B) (K₀ : Grow m₀ G₀ m G)
    (hk : kind m₀ v = 9) (hc : cnt m₀ v = c) (sd : Spread m₀ v m p) (hp : p + c ≤ vsp m) (hsp : sp ≤ 2 ^ 31)
    (h10 : kind m₀ (rd m₀ .va v) = 10) (l1 : l 1 = how) (l2 : l 2 = sp) (l4 : l 4 = c) (l5 : l 5 = p) (l6 : l 6 = 0) (l9 : l 9 = rd m₀ .va v) :
    wp (prog Y) (fun _ => True) n coreP.happ (fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 5 = p ∧
      (l' 6 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l' 6))) m l := by
  have hh : Is m (rd m₀ .va v) := by
    cases (hI₀.vals v hv).shape with
    | happ _ h => exact K₀.is h
    | _ => omega
  have h10 : kind m (rd m₀ .va v) = 10 := by
    cases (hI₀.vals v hv).shape with
    | happ _ h => rw [K₀.kind h]; exact h10
    | _ => omega
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' (rd m₀ .va v)) r))
    (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, l9, l2, l1]
    obtain ⟨S, hS, hs⟩ := proj_name hI.vals hh h10
    exact wp_mono (hf j hj how m G _ _ _ sp S hI hS (rd_lt m .vb _) hs hsp) fun m' l' ⟨G', S, o⟩ => ⟨G', S, fun h => (o h).mono fun _ _ => .of S.grow hh h10⟩
  rintro m₁ x ⟨G₁, S₁, o₁⟩
  have cells : StVals m p c := fun j hj => by
    rw [sd j (hc ▸ hj)]; exact K₀.is ((hI₀.vals v hv).args j (hc ▸ hj)).1
  refine wp_when (fun hx => ?_) fun _ => ⟨G₁, S₁, l5, fun h => absurd l6 h⟩
  have o₁ := o₁ hx
  refine call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' sp ∧
    Ok (B := B) m' G' (Ap m' G' (Of m₁ G₁ (rd m₀ .va v)) (vec m p c)) r) (fun j hj => ?_) ?_
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l2, l4, l5]
    have := ha j hj m₁ G₁ x p c sp _ S₁.inv o₁ (by rw [S₁.vsp]; exact hp) (cells.step S₁ hp) hsp
    rwa [vec_step S₁ hp] at this
  · rintro m₂ r ⟨G₂, S₂, o₂⟩
    refine ⟨G₂, S₁.trans S₂ (Nat.le_refl _), l5, fun _ => o₂.mono fun w s hs => ?_⟩
    have := sd.happ hI₀ hv ((K₀.trans S₁.grow).trans S₂.grow) hk hs
    rw [hc] at this
    exact this.mono fun f h => h.back S₂.grow S₁.inv.vals (S₁.grow.is hh)

theorem core_ok (hw : ∀ j < n, NumofSpec B (prog Y) j) (hn : ∀ j < n, NatcallSpec B (prog Y) j)
    (hl : ∀ j < n, StepSpec B (prog Y) j .litcall) (hi : ∀ j < n, StepSpec B (prog Y) j .iota) (hu : ∀ j < n, StepSpec B (prog Y) j .unfold)
    (hx : ∀ j < n, StepSpec B (prog Y) j .walk)
    (ha : ∀ j < n, ApplySpec B (prog Y) j)
    (hf : ∀ j < n, FieldSpec B (prog Y) j)
    (hY : prog Y .core = coreP) (how : Nat) : FormSpec B (prog Y) n .core (fun v sp => [v, how, sp]) False := by
  intro m G v sp hI hv _ hsp
  unfold Runs; rw [hY]
  have V := hI.vals v hv
  have hvsp := hI.vsp
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  refine wp_seq (wp_set ?_)
  rw [show (rkindE &0).eval m (args [v, how, sp]) = kind m v from rfl]
  refine wp_ite (fun h89 => ?_) fun _ => wp_ite (fun h => ?_) fun _ => wp_set ⟨G, .refl hI _, fun h => absurd h (by simp [set, Exp.eval])⟩
  · have k89 : kind m v = 8 ∨ kind m v = 9 ∧ kind m (rd m .va v) = 10 := h89.imp (·.1) id
    clear h89
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h31 => ?_)))))))))
    refine wp_seq (wp_store (wp_seq (wp_set ?_)))
    have e4 : (rcntE &0).eval m (set (args [v, how, sp]) 3 (kind m v)) = cnt m v := rfl
    rw [e4] at h31 ⊢
    locals
    have e : (vsp m + cnt m v) % 2 ^ 64 = vsp m + cnt m v := by omega
    rw [show rd m .gl 3 = vsp m from rfl, e] at h31 ⊢
    have U := up_start (F := sp) hI h31
    have hvc := U.grow.vc hv
    generalize wr m .gl 3 (vsp m + cnt m v) = m₁ at *
    rw [hvc]
    generalize hl : set (set (set (set (set (set (args [v, how, sp]) 3 (kind m v)) 4 (cnt m v)) 5 (vsp m)) 6 0) 9 (rd m .va v)) 11 (rd m .vc v) = l₀
    have g : l₀ 0 = v ∧ l₀ 1 = how ∧ l₀ 2 = sp ∧ l₀ 3 = kind m v ∧ l₀ 4 = cnt m v ∧ l₀ 5 = vsp m ∧ l₀ 6 = 0 ∧ l₀ 9 = rd m .va v ∧
        l₀ 11 = rd m .vc v := by rw [← hl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hl
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g9, g11⟩ := g
    refine wp_seq (wp_spread (q := 4) (k := 4) (a := 11) (b := 5) (i := 14) hI U hv (Nat.le_refl _) (by omega) (fun _ _ => rfl) (by decide) (by decide)
      g4 g4 g11 g5 fun m₂ l₂ U₂ b new₂ => ?_)
    clear U hvc
    replace b : ∀ y ∉ [14, 15, 16, 19, 20, 21], l₂ y = l₀ y := b
    refine wp_seq (wp_mono (Q' := fun m' l' => ∃ G', Step m₂ G B m' G' sp ∧ l' 5 = vsp m ∧
      (l' 6 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l' 6))) (wp_ite (fun h => ?_) fun h => ?_) ?_)
    · have h : kind m v = 8 := by simpa only [Cnd.holds, Exp.eval, b 3 (by decide), g3] using h
      exact wp_capp hw hn hl hi hu hx (c := cnt m v) hI hv U₂.inv U₂.grow h rfl new₂ (by rw [U₂.vsp]) hsp ((b 0 (by decide)).trans g0)
        ((b 2 (by decide)).trans g2) ((b 4 (by decide)).trans g4) ((b 5 (by decide)).trans g5) ((b 6 (by decide)).trans g6)
        ((b 9 (by decide)).trans g9)
    · have h : ¬ kind m v = 8 := by simpa only [Cnd.holds, Exp.eval, b 3 (by decide), g3] using h
      exact wp_happ hf ha (c := cnt m v) hI hv U₂.inv U₂.grow (k89.resolve_left h).1 rfl new₂ (by rw [U₂.vsp]) hsp
        (k89.resolve_left h).2 ((b 1 (by decide)).trans g1)
        ((b 2 (by decide)).trans g2) ((b 4 (by decide)).trans g4) ((b 5 (by decide)).trans g5) ((b 6 (by decide)).trans g6)
        ((b 9 (by decide)).trans g9)
    · rintro m₃ l₃ ⟨G₃, S₃, g5', o⟩
      refine wp_seq (wp_store (wp_set ?_))
      obtain ⟨S₄, K₄⟩ := (U₂.step S₃).end hI
      simp only [Exp.eval, g5']
      exact ⟨G₃, S₄, fun h => ⟨(o (h.resolve_left id)).fwd K₄ S₃.inv.vals fun _ _ h =>
        h.back K₄ S₃.inv.vals ((U₂.grow.trans S₃.grow).is hv), fun h => by omega⟩⟩
  · have h : kind m v = 10 := h
    refine call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ ((False ∨ r ≠ 0) → Ok (B := B) m' G' (Of m' G' v) r ∧
      (kind m v = 11 → r = v))) (fun j hj => ?_) fun m' r h => h
    obtain ⟨S, hS, hs⟩ := proj_name hI.vals hv h
    exact wp_mono (hf j hj how m G _ _ _ sp S hI hS (rd_lt m .vb _) hs hsp) fun m' l' ⟨G', S, o⟩ =>
      ⟨G', S, fun h' => ⟨(o (h'.resolve_left id)).mono fun _ _ => .of S.grow hv h, fun h' => by omega⟩⟩

/-! ### All of them -/

/-- The procedures of reduction are in place. -/
structure Placed (Y : Fn → Stmt) : Prop where
  fire : prog Y .fire = fireP
  unfold : prog Y .unfold = unfoldP
  walk : prog Y .walk = walkP
  iota : prog Y .iota = iotaP
  field : prog Y .field = fieldP
  core : prog Y .core = coreP
  whnf : prog Y .whnf = whnfP
  cheap : prog Y .cheap = cheapP
  numof : prog Y .numof = numofP
  near : prog Y .near = nearP
  plug : prog Y .plug = plugP
  krule : prog Y .krule = kruleP
  structof : prog Y .structof = structofP
  reduct : prog Y .reduct = reductP

theorem reduces [Forms B] (hY : Placed Y) (ho : ∀ n, Outside B (prog Y) n) (hb : ∀ n, (∀ j < n, Reduces B (prog Y) j) → RedBeside B (prog Y) n) (n : Nat) :
    Reduces B (prog Y) n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have ev := fun j (_ : j < n) => inside ho j
    have b := fun j (h : j < n) => hb j fun k hk => ih k (Nat.lt_trans hk h)
    have w := fun j h => (ih j h).whnf
    have w' := fun j h => (ih j h).cheap 0
    have fi := fun j h => (ih j h).fire
    have ap := fun j h => (ev j h).apply
    exact {
      plug := plug_ok (fun j _ => (ho j).instkey) (fun j h => (ev j h).scope) (fun j h => (ev j h).eval) hY.plug
      krule := krule_ok (fun j h => (b j h).conty) (fun j h => (ih j h).plug) w (fun j h => (ih j h).near) hY.krule
      near := near_ok (fun j h => (ih j h).near) w (fun j h => (b j h).eqsame) hY.near
      fire := fire_ok (fun j h => (b j h).conty) (fun j _ => (ho j).instkey) (fun j h => (ev j h).scope) (fun j h => (ev j h).eval) ap hY.fire
      unfold := unfold_ok fi (fun j h => (ih j h).field) ap hY.unfold
      walk := Walk.walk_ok w (fun j h => (b j h).natcon) fi ap hY.walk
      iota := iota_ok w w' (fun j h => (b j h).natcon) (fun j h => (ih j h).krule) fi ap (fun j h => (ev j h).intern) hY.iota
      field := field_ok w w' (fun j h => (b j h).litfield) hY.field
      core := core_ok (fun j h => (ih j h).numof) (fun j h => (b j h).natcall) (fun j h => (b j h).litcall) (fun j h => (ih j h).iota)
        (fun j h => (ih j h).unfold) (fun j h => (ih j h).walk) ap (fun j h => (ih j h).field) hY.core
      whnf := whnf_ok (fun j h => (ih j h).core 2) hY.whnf
      cheap := fun how => cheap_ok (fun j h => (ih j h).core how) hY.cheap
      numof := numof_ok w (fun j h => (ev j h).mkcapp) (fun _ _ _ hI => deep_ok (fun j h => (ih j h).core 2) w hI) hY.numof }

/-- What `reduct` gives for value `v` in local 0, whatever the other arguments are. -/
theorem reduct_form [Forms B] (hY : Placed Y) (ho : ∀ n, Outside B (prog Y) n) (hb : ∀ n, (∀ j < n, Reduces B (prog Y) j) → RedBeside B (prog Y) n)
    {as : List Nat} {v : Nat} (hI : Inv m G B) (hv : Is m v) (h0 : args as 0 = v) :
    Runs (prog Y) n .reduct as m fun m' r => ∃ G', Step m G B m' G' border ∧
      (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r ∧ (kind m v = 11 → r = v)) := by
  have R := reduces hY ho hb
  have b : border ≤ 2 ^ 31 := by decide
  unfold Runs; rw [hY.reduct]
  refine wp_seq (wp_need fun _ => wp_seq (wp_settle (F := border) hI fun m₀ l₀ T t => wp_seq (wp_undo (F := border) T.inv fun m₁ l₁ U' u' =>
    have U := T.trans U' (Nat.le_refl _)
    have u := (u' 0 (by decide) (by decide)).trans t
    wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_mono
    (Q' := fun m' l => ∃ G', Step m G B m' G' border ∧ (l 0 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l 0) ∧ (kind m v = 11 → l 0 = v))) ?_
    fun m₁ l₁ ⟨G₁, S, o⟩ => wp_undo (F := border) S.inv fun m₂ l₂ U u => ?_))))))))
  rotate_left
  · refine ⟨G₁, S.trans U (Nat.le_refl _), ?_⟩
    rw [u 0 (by decide) (by decide)]
    exact fun h => ⟨(o h).1.fwd U.grow S.inv.vals fun _ _ h => h.back U.grow S.inv.vals (S.grow.is hv), (o h).2⟩
  have S₀ : Step m G B (wr m₁ .st gap 0) G border := U.trans (st_step U.inv U.inv.vsp (by decide)) (Nat.le_refl _)
  have hv₀ := S₀.grow.is hv
  show wp _ _ _ _ _ (wr m₁ .st gap 0) (set l₁ 2 border)
  have ek : kind (wr m₁ .st gap 0) v = kind m v := S₀.grow.kind hv
  have g : set l₁ 2 border 0 = v ∧ set l₁ 2 border 2 = border := ⟨u.trans h0, rfl⟩
  clear U u
  generalize wr m₁ .st gap 0 = m₀ at *
  generalize set l₁ 2 border = l at *
  obtain ⟨g0, g2⟩ := g
  -- a form in the memory after the gap is clear is one of `v`
  have fin : ∀ {m₁ G₁ r}, Step m₀ G B m₁ G₁ border → (r ≠ 0 → Ok (B := B) m₁ G₁ (Of m₁ G₁ v) r ∧ (kind m₀ v = 11 → r = v)) →
      ∃ G', Step m G B m₁ G' border ∧ (r ≠ 0 → Ok (B := B) m₁ G' (Of m₁ G' v) r ∧ (kind m v = 11 → r = v)) :=
    fun S o => ⟨_, S₀.trans S (Nat.le_refl _), fun h => ⟨(o h).1, fun k => (o h).2 (ek.trans k)⟩⟩
  have none : ∀ {m₁ G₁ l₁}, Step m₀ G B m₁ G₁ border → wp (prog Y) (fun _ => True) n (0 ≔ #0) (fun m' l => ∃ G', Step m G B m' G' border ∧
      (l 0 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l 0) ∧ (kind m v = 11 → l 0 = v))) m₁ l₁ := fun S => wp_set (fin S fun h => absurd rfl h)
  have go : ∀ {f : Fn} {as : List Exp} {xs : Nat → Nat → List Nat} {all : Prop}, (∀ j, FormSpec B (prog Y) j f xs all) → as.map (·.eval m₀ l) = xs v border →
      wp (prog Y) (fun _ => True) n (.call 0 f as) (fun m' l => ∃ G', Step m G B m' G' border ∧
        (l 0 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l 0) ∧ (kind m v = 11 → l 0 = v))) m₀ l := fun hf e =>
    call_eq (fun j _ => hf j m₀ G v _ S₀.inv hv₀ trivial b) e fun _ _ ⟨_, S, o⟩ => fin S fun h => o (.inr h)
  have ekE : (rkindE &0).eval m₀ l = kind m₀ v := by simp only [rkindE, Exp.eval, g0]; rfl
  refine wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => ?_) fun _ => wp_ite (fun ⟨_, h8⟩ => ?_) fun _ =>
    wp_ite (fun ⟨_, h2⟩ => ?_) fun _ => wp_ite (fun hm => ?_) fun _ => none (.refl S₀.inv _)
  · exact go (fun j => (R j).whnf) (by simp only [List.map_cons, List.map_nil, Exp.eval, g0, g2])
  · exact go (fun j => (R j).cheap ((#1 ⊟ &1 : Exp).eval m₀ l)) (by simp only [List.map_cons, List.map_nil, Exp.eval, g0, g2])
  · have h8 : kind m₀ v = 8 := ekE.symm.trans h8
    refine call_of (R := fun m' r => ∃ G', Step m₀ G B m' G' border ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r))
      (fun j hj => ?_) fun _ _ ⟨_, S, o⟩ => fin S fun h => ⟨o h, fun k => by omega⟩
    simp only [List.map_cons, List.map_nil, Exp.eval, g0, g2]
    exact (R j).numof m₀ G v _ S₀.inv hv₀ b
  · have h2 : kind m₀ v = 2 := ekE.symm.trans h2
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₀ G B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r))
      (fun j hj => ?_) fun _ _ ⟨_, S, o⟩ => fin (S _) fun h => ⟨o h, fun k => by omega⟩
    simp only [List.map_cons, List.map_nil, Exp.eval, g0]
    exact (hb j fun i _ => R i).natcon m₀ G v S₀.inv hv₀
  rw [moves_iff (e := &0) (v := v) g0] at hm
  have h1 := one_lt S₀.inv hv₀ hm.2
  have n11 : ∀ {r}, kind m₀ v = 11 → r = v := fun k => by omega
  refine wp_ite (fun _ => ?_) fun _ => wp_ite (fun _ => wp_set ?_) fun _ => ?_
  · exact go (fun j => (R j).core 4) (by simp only [List.map_cons, List.map_nil, Exp.eval, g0, g2])
  · refine fin (.refl S₀.inv _) fun h => ⟨?_, n11⟩
    simp only [set, ite_true, Exp.eval, g0] at h ⊢
    exact (Forms.get S₀.inv.tabs).forms v h1 hv₀ .m3 (.inr rfl) h
  -- a step, then the form of its result
  refine wp_seq (wp_mono (Q' := fun m₁ l₁ => ∃ G₁ r, Step m₀ G B m₁ G₁ border ∧ l₁ = set l 3 r ∧ (r ≠ 0 → Ok (B := B) m₁ G₁ (Of m₁ G₁ v) r)) ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · exact wp_kept (fun j _ => (R j).core 3) S₀.inv hv₀ h1 b (by decide) (by decide) g0 g2 (fun _ => rfl) fun m' G' r S o => ⟨G', r, S, rfl, o⟩
    · refine call_of (R := fun m' r => ∃ G', Step m₀ G B m' G' border ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r))
        (fun j hj => ?_) fun _ r ⟨G', S, o⟩ => ⟨G', r, S, rfl, o⟩
      simp only [List.map_cons, List.map_nil, Exp.eval, g0, g2]
      exact wp_mono ((R j).core 3 m₀ G v _ S₀.inv hv₀ trivial b) fun _ _ ⟨G', S, o⟩ => ⟨G', S, fun h => (o (.inr h)).1⟩
  rintro m₁ _ ⟨G₁, r, S₁, rfl, o₁⟩
  refine wp_ite (fun _ => none S₁) fun hr => ?_
  have o₁ := o₁ hr
  have last : ∀ {x}, wp (prog Y) (fun _ => True) n (.call 0 .cheap [&3, &4, &2]) (fun m' l => ∃ G', Step m G B m' G' border ∧
      (l 0 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l 0) ∧ (kind m v = 11 → l 0 = v))) m₁ (set (set l 3 r) 4 x) := fun {x} => by
    exact wp_form (fun j _ => (R j).cheap x) S₁.inv o₁.1 b (by simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, g2])
      fun _ _ u S o => fin (S₁.trans S (Nat.le_refl _)) fun _ => ⟨o₁.via S₁.inv (S₁.grow.is hv₀) S.grow o, n11⟩
  exact wp_seq (wp_ite (fun _ => wp_set last) fun _ => wp_set last)

end Soulgem.R
