module

public import Soulgem.Checker.Evaluate.SpineOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost}
  {t F I sp c x : Nat} {tt : Tree} {E : Nat → Nat}

/-- The value of the application is in local 15; the stack is still raised. -/
def Fin (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (F sp : Nat) (tt : Tree) (E : Nat → Nat) (I c : Nat) (l : Loc)
    (m' : Mem) (l' : Loc) : Prop := (∀ y < 7, l' y = l y) ∧ ∃ G', Up m G B m' G' F c ∧ Kept m m' F sp ∧
  Ok (B := B) m' G' (Cl m' G' tt E I) (l' 15)

inductive Head (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (E : Nat → Nat) (I h : Nat) (hh : Tree) (c : Nat)
    (m' : Mem) (G' : Ghost) (l' : Loc) : Prop
  | const {nm us vs ps ls} : rd m .nd h / 2 ^ 58 = 50 → hh = .const nm us → G.inst I = some (ps, ls) →
      List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs → l' 12 < 2 ^ 32 → l' 13 < 2 ^ 32 →
      G'.con (l' 12) (l' 13) = some (nm, vs) → rd m' .pr (rd m' .ci (l' 12)) ≠ 0 →
      (∀ j, (l' 10).testBit j → marked m' (l' 12) j) → Head B m G E I h hh c m' G' l'
  | lam : rd m .nd h / 2 ^ 62 = 1 → Lams m h (l' 11) (l' 8) → l' 11 ≤ c → Unread G (l' 10) (l' 11) (l' 8) →
      Head B m G E I h hh c m' G' l'
  | value : rd m .nd h / 2 ^ 58 ≠ 50 → rd m .nd h / 2 ^ 62 ≠ 1 → l' 10 = 0 →
      Ok (B := B) m' G' (Cl m' G' hh E I) (l' 15) → Head B m G E I h hh c m' G' l'

theorem red_const_cl {nm : Name} {us vs : List RawLevel} {ps : List Name} {ls : List RawLevel}
    (hi : G.inst I = some (ps, ls)) (hv : List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs) {w : Named B}
    {s : Tree} (h : Cl m G (.const nm us) E I w s) : ∃ s', s' = .const nm vs ∧ w.Red s s' := by
  obtain ⟨_, _, ρ, h1, _, _, hs⟩ := h
  cases hi.symm.trans h1
  exact ⟨_, rfl, by rw [hs]; exact red_const hv⟩

theorem wp_last (hap : ∀ j < n, ApplySpec B (prog X) j) (hco : ∀ j < n, ConSpec B (prog X) j .mkcapp False)
    (hs : ∀ j < n, ScopeSpec B (prog X) j) (he : ∀ j < n, EvalSpec B (prog X) j .eval) (hI : Inv m G B)
    (ht : G.term t = some tt) (f : Frame m G F tt.reads E I) (hF : F ≤ sp) (hsp : sp ≤ 2 ^ 31) (hI32 : I < 2 ^ 32)
    (hc : Chain m t c) (hc0 : c < 2 ^ 30) (h31 : vsp m + c < 2 ^ 31) {hh : Tree} (hh' : G.term (spine m t c) = some hh)
    {m₂ m₄ : Mem} {G₂ G₄ : Ghost} {l₂ l : Loc} (I₂ : Inv m₂ G₂ B) (hin₂ : (G₂.inst I).isSome) (is₂ : ∀ i, hh.reads i → Is m₂ (E i))
    (H : Head B m G E I (spine m t c) hh c m₂ G₂ l₂) (K : Grow m₂ G₂ m₄ G₄) (U : Up m G B m₄ G₄ F c)
    (kp : Kept m m₄ F sp) (el : ∀ y, y ∉ [16, 17, 18, 19, 25] → l y = l₂ y) (l2 : l 2 = F) (l3 : l 3 = I) (l4 : l 4 = sp)
    (l6 : l 6 = vsp m) (l7 : l 7 = c) (l9 : l 9 = rd m .nd (spine m t c))
    (cells : ∀ j < c, ∀ a, G.term (argAt m t c j) = some a → ArgAt B m₄ G₄ E I (l 10) (vsp m) j a) :
    wp (prog X) (fun _ => True) n evalappP.last (Fin B m G F sp tt E I c l) m₄ l := by
  obtain ⟨_, as, h1, len, rfl, hargs⟩ := spine_tree hI ht hc
  cases hh'.symm.trans h1
  have hv := U.vsp
  have hpos := f.pos
  have I₄ := U.inv
  have f₄ := U.frame f
  have hin := f₄.inst I₄
  have rh : ∀ i, hh.reads i → (hh.apps as).reads i := fun i h => reads_apps_of as hh (.inl h)
  have ra : ∀ j (h : j < as.length) i, as[j].reads i → (hh.apps as).reads i := fun j h i hi =>
    reads_apps_of as hh (.inr ⟨_, List.getElem_mem h, hi⟩)
  have cell : ∀ j (h : j < as.length), ArgAt B m₄ G₄ E I (l 10) (vsp m) j as[j] := fun j h =>
    cells j (by omega) _ (hargs j h)
  have join : ∀ {m₅ G₅ r} {S : Named B → Tree → Prop}, Grow m₄ G₄ m₅ G₅ →
      (∀ w s, Cl m₅ G₅ hh E I w s → ∃ s', S w s' ∧ w.Red s s') →
      Ok (B := B) m₅ G₅ (Ap m₅ G₅ S (vec m₄ (vsp m) c)) r → Ok (B := B) m₅ G₅ (Cl m₅ G₅ (hh.apps as) E I) r :=
    fun K₅ hS h => Ok.spine hS (fun j hj => (cell j hj).imp And.left fun h =>
      h.cl_fwd K₅ I₄ hin fun i hi => f₄.is i (ra j hj i hi)) (by rw [len]; exact h)
  have kl : ∀ {v} {l' : Loc}, (∀ y < 7, l' y = l y) → ∀ y < 7, set l' 15 v y = l y := fun h y hy => by
    rw [set, ite_eq_right (by omega)]; exact h y hy
  refine wp_ite (fun h50 => ?_) fun h50 => wp_ite (fun h62 => ?_) fun h62 => ?_ <;>
    evloc [l9] at h50
  · cases H with
    | lam h => omega
    | value h => exact absurd h50 h
    | @const nm us vs ps ls _ e hi hvs a32 b32 con pr mk =>
      subst e
      have K₂ := K
      have ca : rd m₄ .ci (l₂ 12) = rd m₂ .ci (l₂ 12) := K.fixed _ (by simp) _
      have pr₄ : rd m₄ .pr (rd m₄ .ci (l₂ 12)) ≠ 0 := by rw [ca, K.marks pr]; exact pr
      refine call_eq (fun j hj => hco j hj m₄ G₄ (l₂ 12) (l₂ 13) (vsp m) c nm vs I₄ (K.ghost.con con) a32 b32
        hI.vsp (.inl (Nat.le_of_eq hv.symm)) fun j hj => ?_)
          (by evloc [el 12 (by decide), el 13 (by decide), l6, l7]) ?_
      · rcases cell j (by omega) with ⟨h1, h2⟩ | h
        · rw [el 10 (by decide)] at h2
          exact .inr ⟨h1, pr₄, (K.marked pr).mpr (mk j h2)⟩
        · exact .inl h.1
      · rintro m₅ r ⟨G₅, S, h⟩
        have h := (h.resolve_left fun h => h.2.1).2
        refine ⟨kl fun _ _ => rfl, G₅, U.but (S F) (Nat.le_refl _), kp.trans (.of_eq fun i => (S (i + 1)).cx i (Nat.lt_succ_self i)), join (S 0).grow (fun w s hs => ?_) h⟩
        exact red_const_cl ((S 0).grow.ghost.inst (U.grow.ghost.inst hi)) hvs hs
  · evloc [l9] at h62
    cases H with
    | const h => omega
    | value _ h => exact absurd h62 h
    | lam _ L kc un =>
      rw [← el 8 (by decide), ← el 11 (by decide)] at L
      rw [← el 11 (by decide)] at kc
      rw [← el 8 (by decide), ← el 10 (by decide), ← el 11 (by decide)] at un
      generalize hk : l 11 = k at *
      obtain ⟨yy, hy, hr, -⟩ := L.spec hI hh'
      have good : ∀ j < c, (j < k → yy.reads (k - 1 - j)) → Is m₄ (rd m₄ .st (vsp m + j)) := fun j hj h => by
        rcases cell j (by omega) with ⟨-, h2⟩ | h'
        · obtain ⟨a1, a2⟩ := un yy hy j h2; exact absurd (h a1) a2
        · exact h'.1
      refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, h2⟩ => wp_seq ?_)))
      have eFk : (F + k) % 2 ^ 64 = F + k := by omega
      evloc [l2, hk, eFk] at h1 h2
      refine wp_binds (I := I) (E := E) hs (by decide) I₄ (fun j i => yy.reads (i + (k - j))) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        evloc [l2, l6, hk]
      · exact f₄.mono fun i hi => rh i (hr i hi)
      · exact h1
      · omega
      · exact fun j hj h => good j (by omega) fun _ => by rwa [show k - 1 - j = 0 + (k - (j + 1)) by omega]
      · intro j hj i hi
        rwa [show i + 1 + (k - (j + 1)) = i + (k - j) by omega] at hi
      · intro m₅ G₅ l₅ S₅ fr₅ e20 u up
        simp only [Nat.sub_self, Nat.add_zero] at fr₅
        have u' : ∀ y, y ≠ 20 → y ≠ 21 → y ≠ 22 → y ≠ 23 → l₅ y = l y := fun y a b c d => by
          have := u y (by simp [a, b, c, d]); rw [this]; simp only [a, ite_false]
        have hy₅ : G₅.term (l 8) = some yy := by rw [S₅.grow.ghost.term, U.grow.ghost.term]; exact hy
        have kp₅ : Kept m₄ m₅ F sp := fun a b i d e => up i (by
          have := h2.resolve_right (not_not_intro a); unfold border at *; omega) (by omega)
        refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => m₅ = m' ∧ (∀ y < 20, l' y = l y) ∧ l' 20 = F + k ∧
          l' 24 = max sp (F + k)) ?_ ?_)))
        · refine wp_when (fun h => wp_set ?_) fun h => ?_ <;>
            evloc [e20, u' 4 (by decide) (by decide) (by decide) (by decide), l4, true_and] at h ⊢ <;>
            exact ⟨fun y hy => by
              simp only [show y ≠ 24 by omega, ite_false]; exact u' y (by omega) (by omega) (by omega) (by omega), by omega⟩
        rintro _ l₆ ⟨rfl, v, v20, v24⟩
        refine wp_seq (call_eq (fun j hj => he j hj m₅ G₅ (l 8) yy (F + k) I (max sp (F + k)) _ S₅.inv hy₅ fr₅
          (Nat.le_max_right _ _) (by omega) hI32)
            (by evloc [v 8 (by decide), v 3 (by decide), v20, v24, l3]) ?_)
        rintro m₆ r ⟨G₆, S₆, kp₆, h⟩
        have S₄₆ := S₅.trans S₆ (Nat.le_add_right F k)
        have kp₄₆ : Kept m₄ m₆ F sp := kp₅.trans fun a b i d e => by
          have := h2.resolve_right (not_not_intro a)
          exact kp₆ this (Nat.le_trans b (Nat.le_max_left _ _)) i d (Nat.lt_of_lt_of_le e (Nat.le_max_left _ _))
        have K₆ := S₄₆.grow
        have beta : ∀ {m₇ G₇ r}, Grow m₄ G₄ m₇ G₇ → Inv m₇ G₇ B →
            Ok (B := B) m₇ G₇ (Ap m₇ G₇ (Cl m₇ G₇ yy (pushes (vec m₄ (vsp m) k) E) I) (vec m₄ (vsp m + k) (c - k))) r →
            Ok (B := B) m₇ G₇ (Cl m₇ G₇ (hh.apps as) E I) r := fun {m₇ G₇ r} K₇ I₇ h => by
          have K₀ := U.grow.trans K₇
          refine join (S := Cl m₇ G₇ hh E I) K₇ (fun w s hs => ⟨s, hs, .refl s⟩) (h.red fun w s hs _ => ?_)
          rw [show c = k + (c - k) by omega, vec_append] at hs
          refine (L.grow K₀).beta I₇ (by rw [K₀.ghost.term]; exact hh') (by rw [K₀.ghost.term]; exact hy)
            (length_vec _ _ _) (fun j hj h' => ?_) hs
          rw [vec_get]
          exact Nat.pos_iff_ne_zero.mp (good j (by rw [length_vec] at hj; omega) fun _ => h').1
        have ev : ∀ y, y < 20 → set l₆ 15 r y = if y = 15 then r else l y := fun y hy => by
          unfold set; split
          · rfl
          · exact v y hy
        refine wp_when (fun hlt => ?_) fun hlt => ?_ <;>
          simp only [Cnd.holds, Exp.eval, ev 11 (by decide), ev 7 (by decide), Nat.reduceEqDiff, ite_false, hk, l7] at hlt
        · have e1 : (vsp m + k) % 2 ^ 64 = vsp m + k := by omega
          have e2 : (c + 2 ^ 64 - k) % 2 ^ 64 = c - k := by omega
          have ve : vec m₆ (vsp m + k) (c - k) = vec m₄ (vsp m + k) (c - k) :=
            vec_congr fun j hj => S₄₆.st _ (by omega)
          refine call_eq (fun j hj => hap j hj m₆ G₆ r (vsp m + k) (c - k) sp _ S₆.inv h
            (by rw [S₄₆.vsp]; omega) (fun j hj => ?_) hsp)
              (by simp only [List.map_cons, List.map_nil, Exp.eval, ev 15 (by decide), ev 6 (by decide),
                    ev 11 (by decide), ev 7 (by decide), ev 4 (by decide), Nat.reduceEqDiff, ite_true, ite_false, hk, l6,
                    l7, l4, e1, e2]) ?_
          · have := good (k + j) (by omega) fun h => by omega
            rw [← Nat.add_assoc] at this
            exact Is.step S₄₆ (by omega) this
          · rintro m₇ r' ⟨G₇, S₇, h'⟩
            refine ⟨kl (kl fun y hy => v y (by omega)), G₇, (U.step S₄₆).step (S₇.mono hF),
              (kp.trans kp₄₆).trans fun _ _ i _ hi => S₇.cx i hi, beta (K₆.trans S₇.grow) S₇.inv ?_⟩
            rw [ve] at h'
            have K₇ := S₇.grow
            have r₆ : ∀ i, yy.reads i → Is m₆ (pushes (vec m₄ (vsp m) k) E i) := fun i hi => S₆.grow.is (fr₅.is i hi)
            exact h'.mono fun w s hs => hs.mono fun _ h => h.back K₇ S₆.inv.vals ((fr₅.step (F := F + k) S₆).inst S₆.inv) r₆
        · obtain rfl : k = c := by omega
          refine ⟨kl fun y hy => v y (by omega), G₆, U.step S₄₆, kp.trans kp₄₆, beta K₆ S₆.inv ?_⟩
          rw [Nat.sub_self]
          exact h.mono fun w s hs => hs.nil
  · evloc [l9] at h62
    cases H with
    | const h => exact absurd h h50
    | lam h => exact absurd h h62
    | value _ _ x0 h =>
      rw [← el 10 (by decide)] at x0
      rw [← el 15 (by decide)] at h
      have h₄ := h.cl_fwd K I₂ hin₂ is₂
      refine call_eq (fun j hj => hap j hj m₄ G₄ (l 15) (vsp m) c sp (Cl m₄ G₄ hh E I) I₄ h₄ (Nat.le_of_eq hv.symm)
        (fun j hj => ?_) hsp)
          (by evloc [l6, l7, l4]) ?_
      · rcases cell j (by omega) with ⟨-, h2⟩ | h'
        · rw [x0] at h2; simp at h2
        · exact h'.1
      · rintro m₅ r ⟨G₅, S₅, h'⟩
        have rh' : ∀ i, hh.reads i → Is m₄ (E i) := fun i hi => f₄.is i (rh i hi)
        exact ⟨kl fun _ _ => rfl, G₅, U.step (S₅.mono hF), kp.trans fun _ _ i _ hi => S₅.cx i hi,
          join S₅.grow (fun w s hs => ⟨s, hs.back S₅.grow I₄.vals hin rh', .refl s⟩) h'⟩

theorem Lams.of_nd {m' : Mem} {t k y : Nat} (h : Lams m' t k y) (e : ∀ i, rd m' .nd i = rd m .nd i) :
    Lams m t k y := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih => rw [e] at h ⊢; exact .snoc ih h

theorem chain_lt (hI : Inv m G B) (ht : G.term t = some tt) (hc : Chain m t c) : c < 2 ^ 31 := by
  have one : ∀ d < c, ∃ f a, G.term (spine m t d) = some (.app f a) ∧ G.term (spine m t (d + 1)) = some f :=
    fun d hd => by
      obtain ⟨hh, -, h1, -⟩ := spine_tree hI ht (c := d) fun e he => hc e (Nat.lt_trans he hd)
      obtain ⟨f, a, rfl, h2, -⟩ := node_app (hI.terms _ _ h1) (hc d hd)
      exact ⟨f, a, h1, h2⟩
  have dec : ∀ e ≤ c, ∀ d < e, ∀ td te, G.term (spine m t d) = some td → G.term (spine m t e) = some te →
      sizeOf te < sizeOf td := by
    intro e
    induction e with
    | zero => exact fun _ d hd => absurd hd (Nat.not_lt_zero d)
    | succ e ih =>
      intro he d hd td te h1 h2
      obtain ⟨f, a, h3, h4⟩ := one e he
      cases h2.symm.trans h4
      have lt : sizeOf te < sizeOf (Tree.app te a) := by simp only [Tree.app.sizeOf_spec]; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
      · exact Nat.lt_trans lt (ih (by omega) d hd _ _ h1 h3)
      · cases h1.symm.trans h3; exact lt
  have has : ∀ d ≤ c, ∃ td, G.term (spine m t d) = some td := fun d hd => by
    obtain ⟨hh, -, h1, -⟩ := spine_tree hI ht (c := d) fun e he => hc e (by omega)
    exact ⟨hh, h1⟩
  have inj : ((List.range (c + 1)).map (spine m t)).Nodup := by
    refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {d e} hd he ne h => ne ?_)
    rw [List.mem_range] at hd he
    obtain ⟨td, h1⟩ := has d (by omega)
    obtain ⟨te, h2⟩ := has e (by omega)
    obtain rfl : td = te := Option.some.inj (h1.symm.trans (h ▸ h2))
    rcases Nat.lt_trichotomy d e with h | h | h
    · exact absurd (dec e (by omega) d h _ _ h1 h2) (Nat.lt_irrefl _)
    · exact h
    · exact absurd (dec d (by omega) e h _ _ h2 h1) (Nat.lt_irrefl _)
  have := inj.length_le_of_subset (l₂ := List.range (2 ^ 31)) fun x hx => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨td, h1⟩ := has d (by have := List.mem_range.mp hd; omega)
    exact List.mem_range.mpr (hI.terms _ _ h1).id
  rw [List.length_map, List.length_range, List.length_range] at this; omega

theorem Fin.end {k : Nat} {m' : Mem} {l l' : Loc} (h : Fin B m G F sp tt E I c l m' l') (hI : Inv m G B)
    (ht : G.term t = some tt) (hk : KeyOk G tt k E I) (f : Frame m G F tt.reads E I) (l0 : l 0 = t)
    (l1 : l 1 = k) (l6 : l 6 = vsp m) : wp (prog X) (fun _ => True) n (.store .gl #3 &6 ;; remember 15)
      (fun m' l => ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) (l 0)) m' l' := by
  obtain ⟨e, G', U, kp, h⟩ := h
  obtain ⟨S, K⟩ := U.end hI
  have f' := U.frame f
  refine wp_seq (wp_store ?_)
  evloc [e 6 (by decide), l6]
  exact Done.end (l := l) ⟨fun y hy => e y (by omega), G', S, kp.trans (.of_eq fun i => by
    rw [rd_wr, ite_eq_right (by simp)]), h.cl_fwd K U.inv (f'.inst U.inv) f'.is⟩ ht hk f l0 l1

theorem evalapp_ok (ho : ∀ j < n, Outside B (prog X) j) (hap : ∀ j < n, ApplySpec B (prog X) j)
    (hco : ∀ j < n, ConSpec B (prog X) j .mkcapp False) (hs : ∀ j < n, ScopeSpec B (prog X) j)
    (he : ∀ j < n, EvalSpec B (prog X) j .eval) : MissSpec B (prog X) n .evalapp True := by
  intro m G t tt k F I sp i E hI ht _ _ hk f hF hsp hI32 _
  have hv := hI.vsp
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  refine wp_loop (fun m' l => m = m' ∧ Chain m t (l 7) ∧ l 8 = spine m t (l 7) ∧ l 9 = rd m .nd (l 8) ∧
    l 0 = t ∧ l 1 = k ∧ l 2 = F ∧ l 3 = I ∧ l 4 = sp ∧ l 6 = vsp m ∧ l 7 < 2 ^ 64)
    ⟨rfl, fun d hd => absurd hd (Nat.not_lt_zero d), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, show (0 : Nat) < 2 ^ 64 by decide⟩ ?_ ?_
  · rintro j - _ l ⟨rfl, hc, l8, l9, l0, l1, l2, l3, l4, l6, l7⟩ h9
    evloc at h9
    refine wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))
    evloc [fnE, l0, l1, l2, l3, l4, l6, true_and, and_true]
    by_cases big : l 7 + 1 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt big]
      refine ⟨fun d hd => ?_, by rw [l9, l8]; rfl, big⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
      · exact hc d hd
      · rw [← l8, ← l9]; exact h9
    · -- a chain is not longer than its tree
      exact absurd (chain_lt hI ht hc) (by omega)
  rintro _ l ⟨rfl, hc, l8, l9, l0, l1, l2, l3, l4, l6, l7⟩ h9
  generalize hc' : l 7 = c at *
  obtain ⟨hh, as, hh', len, e, hargs⟩ := spine_tree hI ht hc
  have rh : ∀ i, hh.reads i → tt.reads i := fun i h => e ▸ reads_apps_of as hh (.inl h)
  have Th := hI.terms _ _ hh'
  refine wp_seq (wp_need fun ⟨h30, h31⟩ => wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))))
  evloc [l6, hc'] at h30 h31 ⊢
  have e31 : (vsp m + c) % 2 ^ 64 = vsp m + c := by omega
  rw [e31] at h31 ⊢
  have U₁ := up_start (F := F) hI h31
  generalize hm₁ : wr m .gl 3 (vsp m + c) = m₁ at *
  have kp₁ : Kept m m₁ F sp := .of_eq fun i => by subst hm₁; rw [rd_wr, ite_eq_right (by simp)]
  have f₁ := U₁.frame f
  have hin₁ := f₁.inst U₁.inv
  generalize hl₁ : set (set l 10 0) 11 0 = l₁
  have a : ∀ y, y ≠ 10 → y ≠ 11 → l₁ y = l y := fun y h1 h2 => by
    subst hl₁; simp only [set, h1, h2, ite_false]
  have l10 : l₁ 10 = 0 := by subst hl₁; rfl
  have l11 : l₁ 11 = 0 := by subst hl₁; rfl
  have a7 : l₁ 7 = c := (a 7 (by decide) (by decide)).trans hc'
  have a8 : l₁ 8 = spine m t c := (a 8 (by decide) (by decide)).trans l8
  have a9 : l₁ 9 = rd m .nd (spine m t c) := (a 9 (by decide) (by decide)).trans (by rw [l9, l8])
  have a3 : l₁ 3 = I := (a 3 (by decide) (by decide)).trans l3
  clear hl₁
  refine wp_mono (Q' := fun m₂ l₂ => (∀ y, y < 8 ∨ y = 9 → l₂ y = l₁ y) ∧ ∃ G₂, Up m G B m₂ G₂ F c ∧
    Kept m m₂ F sp ∧ Head B m G E I (spine m t c) hh c m₂ G₂ l₂) ?_ ?_
  · refine wp_ite (fun h50 => ?_) fun h50 => wp_ite (fun h62 => ?_) fun h62 => ?_ <;>
      evloc [a9] at h50
    · obtain ⟨nm, us, rfl, hn, hu⟩ := node_const Th h50
      obtain ⟨⟨ps, ls⟩, hin⟩ := Option.isSome_iff_exists.mp (f.inst hI)
      have K₁ := U₁.grow
      have id32 : idxOf (rd m .nd (spine m t c)) < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      refine wp_seq (wp_set (wp_seq (call_eq (fun j hj => (ho j hj).levels m₁ G _ I us ps ls U₁.inv hu hin)
        (by evloc [listE, a9, a3]) ?_)))
      rintro m₂ r ⟨G₂, S₂, r32, vs, hvs, hcon⟩
      refine wp_seq (wp_proofs (a := idxOf (rd m .nd (spine m t c))) ho (S₂ 0).inv (fun m' v w => ?_) ?_ ?_ ?_)
      · constructor <;> evloc [idxE, a9] <;> rfl
      · evloc [idxE, a9]; rfl
      · rw [(S₂ 0).grow.ghost.name hn]; rfl
      · intro m₃ G₃ l₃ S₃ pr e14 b _
        have b12 : l₃ 12 = idxOf (rd m .nd (spine m t c)) := (b 12 (by decide) (by decide)).trans (by
          evloc [idxE, a9]; rfl)
        have b13 : l₃ 13 = r := (b 13 (by decide) (by decide)).trans (by simp only [set, ite_true])
        refine wp_set ⟨fun y hy => ?_, G₃, (U₁.step (S₂ F)).step (S₃ F),
          (kp₁.trans (.of_eq (cx_all S₂))).trans (.of_eq (cx_all S₃)), ?_⟩
        · rw [set, ite_eq_right (by omega), b y (by omega) (by omega)]
          simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · refine .const h50 rfl hin hvs ?_ ?_ ?_ ?_ fun j hj => ?_ <;>
            evloc [b12, b13, e14] at *
          · exact id32
          · exact r32
          · exact (S₃ 0).grow.ghost.con (hcon _ _ hn)
          · exact pr
          · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at hj
            exact hj
    · evloc [a9] at h62
      refine wp_lams (h := spine m t c) U₁.inv hh' (by omega) a8 l10 l11 fun l₂ L h1 un g => ?_
      have L' : Lams m (spine m t c) (l₂ 11) (l₂ 8) := L.of_nd fun i => by
        subst hm₁; rw [rd_wr, ite_eq_right (by simp)]
      exact ⟨fun y hy => g y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), G, U₁, kp₁,
        .lam h62 L' (a7 ▸ h1) un⟩
    · evloc [a9] at h62
      refine call_eq (fun j hj => he j hj m₁ G _ hh F I sp E U₁.inv hh' (f₁.mono rh) hF hsp hI32)
        (by evloc [a8, a 2 (by decide) (by decide), a 4 (by decide) (by decide), a3, l2, l4]) ?_
      rintro m₂ r ⟨G₂, S₂, kp₂, h⟩
      exact ⟨fun y hy => by rw [set, ite_eq_right (by omega)], G₂, U₁.step S₂, kp₁.trans kp₂, .value h50 h62 l10 h⟩
  rintro m₂ l₂ ⟨b, G₂, U₂, kp₂, H⟩
  have d : ∀ y, y < 7 → l₂ y = l y := fun y hy =>
    (b y (.inl (by omega))).trans (a y (by omega) (by omega))
  refine wp_seq (wp_args he hI ht f hF hsp hI32 hc h31 U₂ kp₂ ((d 0 (by decide)).trans l0)
    ((d 2 (by decide)).trans l2) ((d 3 (by decide)).trans l3) ((d 4 (by decide)).trans l4)
    ((d 6 (by decide)).trans l6) ((b 7 (.inl (by decide))).trans a7) rfl fun m₄ G₄ l₄ U₄ kp₄ K₄ el cells => ?_)
  have g : ∀ y, y < 7 → l₄ y = l y := fun y hy =>
    (el y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans (d y hy)
  have f₂ := U₂.frame f
  refine wp_seq (wp_mono (wp_last hap hco hs he hI ht f hF hsp hI32 hc h30 h31 hh' U₂.inv (f₂.inst U₂.inv)
    (fun i hi => f₂.is i (rh i hi)) H K₄ U₄ kp₄ el ((g 2 (by decide)).trans l2) ((g 3 (by decide)).trans l3)
    ((g 4 (by decide)).trans l4) ((g 6 (by decide)).trans l6)
    ((el 7 (by decide)).trans ((b 7 (.inl (by decide))).trans a7))
    ((el 9 (by decide)).trans ((b 9 (.inr rfl)).trans a9))
    (by rw [el 10 (by decide)]; exact cells)) fun m₅ l₅ h => ?_)
  exact h.end hI ht hk f ((g 0 (by decide)).trans l0) ((g 1 (by decide)).trans l1) ((g 6 (by decide)).trans l6)

end Soulgem.R
