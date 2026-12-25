module

public import Soulgem.Checker.Evaluate.CappOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem apps_append (f : Tree) (as bs : List Tree) : f.apps (as ++ bs) = (f.apps as).apps bs :=
  List.foldl_append

theorem forall₂_append {α β : Type} {R : α → β → Prop} {as : List α} {us : List β} {bs vs}
    (h : List.Forall₂ R as us) (h' : List.Forall₂ R bs vs) : List.Forall₂ R (as ++ bs) (us ++ vs) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

def Of (m : Mem) (G : Ghost) (v : Nat) (w : Named B) (t : Tree) : Prop := Fill m G w v t

theorem Ap.split {S : Named B → Tree → Prop} {as bs : List Nat} {w : Named B} {s : Tree} :
    Ap m G S (as ++ bs) w s ↔ Ap m G (Ap m G S as) bs w s := by
  constructor
  · rintro ⟨f, us, h1, h2, rfl⟩
    obtain ⟨us₁, us₂, h3, h4, rfl⟩ : ∃ us₁ us₂, List.Forall₂ (Arg m G w) as us₁ ∧
        List.Forall₂ (Arg m G w) bs us₂ ∧ us = us₁ ++ us₂ := by
      clear h1
      induction as generalizing us with
      | nil => exact ⟨[], us, .nil, h2, rfl⟩
      | cons a as ih =>
        cases h2 with
        | cons h h' => obtain ⟨u₁, u₂, h3, h4, rfl⟩ := ih _ h'; exact ⟨_ :: u₁, u₂, .cons h h3, h4, rfl⟩
    exact ⟨_, us₂, ⟨f, us₁, h1, h3, rfl⟩, h4, apps_append _ _ _⟩
  · rintro ⟨_, us₂, ⟨f, us₁, h1, h3, rfl⟩, h4, rfl⟩
    exact ⟨f, _, h1, forall₂_append h3 h4, (apps_append _ _ _).symm⟩

theorem Ap.nil {S : Named B → Tree → Prop} {w : Named B} {s : Tree} (h : Ap m G S [] w s) : S w s := by
  obtain ⟨f, us, h1, h2, rfl⟩ := h; cases h2; exact h1

theorem Ok.app {S : Named B → Tree → Prop} {f r : Nat} {as : List Nat} (h : Ok m G S f)
    (h' : Ok (B := B) m G (Ap m G (Of m G f) as) r) : Ok m G (Ap m G S as) r :=
  h'.red fun w s ⟨g, us, h1, h2, h3⟩ hg => by
    subst h3
    obtain ⟨u, h4, h5⟩ := h.2 w g h1 hg.head
    exact ⟨_, ⟨u, us, h4, h2, rfl⟩, red_head h5 us⟩

theorem Ok.blank {S : Named B → Tree → Prop} {as : List Nat} (hI : Inv m G B) (h : Ok m G S 1) :
    Ok m G (Ap m G S as) 1 := by
  refine h.app ⟨h.1, fun w s ⟨g, us, h1, h2, h3⟩ hg => ⟨s, ?_, .refl s⟩⟩
  subst h3
  have k := hI.blank.2.1
  cases h1 with
  | blank _ hp hc =>
    refine .blank k (proof_apps hp hg) (closed_apps hc fun a ha => ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨len, h4⟩ := List.forall₂_iff_get.mp h2
    exact (h4 i (by omega) hi).1
  | leaf | var | capp | happ | proj => omega
  | clo => omega

theorem Ap.args {S : Named B → Tree → Prop} {p c : Nat} {w : Named B} {s : Tree}
    (h : Ap m' G' S (vec m p c) w s) : ∃ f us, S w f ∧ s = f.apps us ∧ us.length = c ∧
      ∀ j (hj : j < us.length), Arg m' G' w (rd m .st (p + j)) us[j] := by
  obtain ⟨f, us, h1, h2, rfl⟩ := h
  obtain ⟨len, h4⟩ := List.forall₂_iff_get.mp h2
  have len : us.length = c := by rw [← len, vec, List.length_map, List.length_range]
  refine ⟨f, us, h1, rfl, len, fun j hj => ?_⟩
  have := h4 j (by rw [vec, List.length_map, List.length_range]; omega) hj
  simpa only [vec, List.get_eq_getElem, List.getElem_map, List.getElem_range] using this

theorem happ_make (hi : InternSpec B (prog X) n) {h p c : Nat} (hI : Inv m G B) (hh : Is m h)
    (hc : c < 4096) (hp : p ≤ 2 ^ 31) (ha : ∀ j < c, Is m (rd m .st (p + j))) :
    Runs (prog X) n .intern [9 * 2 ^ 28 + c * 2 ^ 16 + bnd m h, h, 0, p, c] m fun m' r => ∃ G',
      (∀ F, Step m G B m' G' F) ∧ Ok (B := B) m' G' (Ap m' G' (Of m' G' h) (vec m p c)) r := by
  have hb : bnd m h < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have h31 := hI.is_lt hh
  refine wp_mono (hi m G _ h 0 p c hI (by omega) (by omega) (by omega) (by omega) (by decide) hp
    ha fun m' v K a1 a2 a3 a4 a5 a6 => ?_) ?_
  · exact .happ (by omega) (a3 ▸ K.is hh) (by rw [a3, K.bnd hh]; omega)
  · rintro m' l' ⟨G', S, b1, b2, b3, b4, -, b6, -⟩
    refine ⟨G', S, b1, fun w s hs _ => ⟨s, ?_, .refl s⟩⟩
    obtain ⟨f, us, h1, rfl, len, h2⟩ := hs.args
    refine .happ us (by omega) (b4 ▸ h1) (len.trans b3.symm) fun j hj => ?_
    rw [b6 j (by omega)]
    exact (h2 j hj).2.resolve_left (Nat.pos_iff_ne_zero.mp (ha j (by omega)).1)

inductive Lams (m : Mem) (t : Nat) : Nat → Nat → Prop
  | nil : Lams m t 0 t
  | snoc {k y} : Lams m t k y → rd m .nd y / 2 ^ 62 = 1 → Lams m t (k + 1) (argOf (rd m .nd y))

def pushT (us : List Tree) (ρ : Nat → Tree) : Nat → Tree := us.foldl (fun ρ u => Tree.push u ρ) ρ

theorem lam_node (hI : Inv m G B) {y : Nat} {yy : Tree} (h : G.term y = some yy)
    (hl : rd m .nd y / 2 ^ 62 = 1) : ∃ A b, yy = .lam A b ∧ G.term (argOf (rd m .nd y)) = some b := by
  cases (hI.terms y yy h).node with
  | lam _ h' => exact ⟨_, _, rfl, h'⟩
  | _ => omega

theorem closed_pushT {us : List Tree} : ∀ {ρ : Nat → Tree}, (∀ u ∈ us, u.Closed) → (∀ j, (ρ j).Closed) →
    ∀ j, (pushT us ρ j).Closed := by
  induction us with
  | nil => exact fun _ h => h
  | cons u us ih =>
    exact fun h1 h2 => ih (fun u hu => h1 u (.tail _ hu)) (closed_push (h1 u (.head _)) h2)

theorem Lams.spec (hI : Inv m G B) {t k y : Nat} {tt : Tree} (h : Lams m t k y) (ht : G.term t = some tt) :
    ∃ yy, G.term y = some yy ∧ (∀ i, yy.reads (i + k) → tt.reads i) ∧
      ∀ (w : World B) ps us (ρ : Nat → Tree) ws rest, (∀ j, (ρ j).Closed) → (∀ w ∈ ws, w.Closed) → ws.length = k →
        w.Red (((tt.instL ps us).close ρ 0).apps (ws ++ rest))
          (((yy.instL ps us).close (pushT ws ρ) 0).apps rest) := by
  induction h with
  | nil =>
    refine ⟨tt, ht, fun _ h => h, fun w ps us ρ ws rest _ _ h => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp h; exact .refl _
  | @snoc k y _ hl ih =>
    obtain ⟨yy, h1, h2, h3⟩ := ih
    obtain ⟨A, b, rfl, h4⟩ := lam_node hI h1 hl
    refine ⟨b, h4, fun i hi => h2 i (.inr (by rwa [Nat.add_assoc])), fun w ps us ρ ws rest c1 c2 h => ?_⟩
    obtain ⟨ws, u, rfl⟩ : ∃ ws' u, ws = ws' ++ [u] :=
      ⟨_, _, (List.dropLast_concat_getLast (l := ws) (by rintro rfl; simp at h)).symm⟩
    have c3 : ∀ w ∈ ws, w.Closed := fun w hw => c2 w (List.mem_append_left _ hw)
    have := h3 w ps us ρ ws (u :: rest) c1 c3 (by simpa using h)
    rw [List.append_assoc]
    refine this.trans ?_
    have e : pushT (ws ++ [u]) ρ = Tree.push u (pushT ws ρ) := by rw [pushT, List.foldl_append]; rfl
    rw [e]
    exact beta_env (closed_pushT c3 c1) _ _ u rest

theorem fill_pushes {w : Named B} {as : List Nat} {us : List Tree} (h : List.Forall₂ (Arg m G w) as us) :
    ∀ {M : Nat → Prop} {E : Nat → Nat} {ρ : Nat → Tree},
      (∀ i, M (i + as.length) → Fill m G w (E i) (ρ i)) →
      (∀ j (hj : j < as.length), M (as.length - 1 - j) → as[j] ≠ 0) →
      ∀ i, M i → Fill m G w (pushes as E i) (pushT us ρ i) := by
  induction h with
  | nil => exact fun h _ => h
  | @cons a u as us h1 _ ih =>
    intro M E ρ h2 h3
    refine ih (E := pushN a E) (ρ := Tree.push u ρ) (fun i hi => ?_) fun j hj hm => ?_
    · cases i with
      | zero => exact h1.2.resolve_left (h3 0 (Nat.succ_pos _) (by simpa using hi))
      | succ i => exact h2 i (by rwa [List.length_cons, show i + (as.length + 1) = i + 1 + as.length by omega])
    · exact h3 (j + 1) (Nat.succ_lt_succ hj) (by
        rwa [List.length_cons, show as.length + 1 - 1 - (j + 1) = as.length - 1 - j by omega])

theorem Lams.beta (hI : Inv m G B) {t k y : Nat} {tt yy : Tree} (h : Lams m t k y)
    (ht : G.term t = some tt) (hy : G.term y = some yy) {E : Nat → Nat} {I : Nat} {as bs : List Nat}
    (hk : as.length = k) (h0 : ∀ j (hj : j < as.length), yy.reads (k - 1 - j) → as[j] ≠ 0) {w : Named B}
    {s : Tree} (hs : Ap m G (Cl m G tt E I) (as ++ bs) w s) :
    ∃ s', Ap m G (Cl m G yy (pushes as E) I) bs w s' ∧ w.Red s s' := by
  obtain ⟨_, h1, h2, h3⟩ := h.spec hI ht
  cases hy.symm.trans h1
  obtain ⟨_, vs, ⟨_, us, ⟨ps, ls, ρ, a1, a2, a3, rfl⟩, h4, rfl⟩, h5, rfl⟩ := Ap.split.mp hs
  have len : us.length = k := by rw [← h4.length_eq, hk]
  have cl : ∀ u ∈ us, u.Closed := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ((List.forall₂_iff_get.mp h4).2 i (by omega) hi).1
  refine ⟨_, ⟨_, vs, ⟨ps, ls, pushT us ρ, a1, closed_pushT cl a2, ?_, rfl⟩, h5, rfl⟩, ?_⟩
  · subst hk
    exact fill_pushes h4 (M := yy.reads) (fun i hi => a3 i (h2 i hi)) h0
  · rw [← apps_append]; exact h3 w.toWorld ps ls ρ us vs a2 cl len

theorem Lams.grow (K : Grow m G m' G') {t k y : Nat} (h : Lams m t k y) : Lams m' t k y := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih => rw [← K.fixed .nd (by simp)] at h ⊢; exact .snoc ih h

theorem of_clo {v : Nat} {tt : Tree} (hk : kind m v = 6 ∨ kind m v = 7) (ht : G.term (rd m .va v) = some tt)
    {w : Named B} {s : Tree} (h : Of m G v w s) : Cl m G tt (cap m tt v) (rd m .vb v) w s := by
  cases h with
  | clo ρ _ h2 h3 h4 h5 => cases ht.symm.trans h2; exact ⟨_, _, ρ, h3, h4, h5, rfl⟩
  | blank | leaf | var | capp | happ | proj => omega

theorem Ap.mono {S S' : Named B → Tree → Prop} {as : List Nat} {w : Named B} {s : Tree}
    (h : ∀ f, S w f → S' w f) (hs : Ap m G S as w s) : Ap m G S' as w s := by
  obtain ⟨f, us, h1, h2, h3⟩ := hs; exact ⟨f, us, h f h1, h2, h3⟩

theorem vec_append (m : Mem) (p a b : Nat) : vec m p (a + b) = vec m p a ++ vec m (p + a) b := by
  simp only [vec, List.range_add, List.map_append, List.map_map]
  congr 1; exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.add_assoc]

theorem length_vec (m : Mem) (p c : Nat) : (vec m p c).length = c := by simp [vec]

theorem vec_get (m : Mem) (p c : Nat) {j : Nat} (h : j < (vec m p c).length) :
    (vec m p c)[j] = rd m .st (p + j) := by simp [vec]

theorem wp_chain {y k c t : Nat} (hyk : y ≠ k) (hyc : y ≠ c) (hkc : k ≠ c) {l : Loc} (hl : l y = t)
    (hc : l c < 2 ^ 63) {Q : Mem → Loc → Prop} (hQ : ∀ l', Lams m t (l' k) (l' y) → l' k ≤ l c →
      (∀ x, x ≠ y → x ≠ k → l' x = l x) → Q m l') :
    wp (prog X) (fun _ => True) n (.seq (k ≔ #0) (.loop (&k ≺ &c ⋏ isLam &y)
      (y ≔ argE (L .nd &y) ;; k ≔ &k ⊞ #1))) Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ Lams m t (l' k) (l' y) ∧ l' k ≤ l c ∧
    ∀ x, x ≠ y → x ≠ k → l' x = l x) ⟨rfl, ?_, ?_, ?_⟩ ?_ ?_))
  · evloc [hyk, hl]; exact .nil
  · evloc; exact Nat.zero_le _
  · intro x _ h; simp only [set, h, ite_false]
  · rintro j - m₁ l' ⟨rfl, h1, h2, h3⟩ ⟨h4, h5⟩
    evloc [h3 c (Ne.symm hyc) (Ne.symm hkc)] at h4 h5
    have e : (l' k + 1) % 2 ^ 64 = l' k + 1 := by omega
    refine wp_seq (wp_set (wp_set ⟨rfl, ?_⟩))
    evloc [argE, hyk, Ne.symm hyk, e]
    exact ⟨.snoc h1 h5, h4, fun x h6 h7 => by simp only [h6, h7, ite_false]; exact h3 x h6 h7⟩
  · rintro _ l' ⟨rfl, h1, h2, h3⟩ -; exact hQ l' h1 h2 h3

theorem wp_copy {q o c i : Nat} (s : Stmt) {body : Stmt} (f : Nat → Nat) (T : Nat) {J : Loc → Prop} {l : Loc}
    {Q : Mem → Loc → Prop} (hT : T ≤ o) (h32 : o + c < 2 ^ 32) (hci : i ≠ q) (hq : l q = c) (hJ : J (set l i 0))
    (hJs : ∀ l j, J l → J (set l i j))
    (hs : ∀ k m' l' j, (∀ a < T, rd m' .st a = rd m .st a) → (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) →
      J l' → l' i = j → j < c → l' q = c → ∀ R : Mem → Loc → Prop,
      (∀ l₂, J l₂ → l₂ i = j → l₂ q = c → R (wr m' .st (o + j) (f j)) l₂) →
      wp (prog X) (fun _ => True) k s R m' l') (hf : ∀ j < c, f j < 2 ^ 32)
    (hb : ∀ {k m l R}, wp (prog X) (fun _ => True) k (.seq s (i ≔ &i ⊞ #1)) R m l →
      wp (prog X) (fun _ => True) k body R m l)
    (hQ : ∀ m' l', J l' → l' q = c → (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) →
      (∀ a < o, rd m' .st a = rd m .st a) → (∀ j < c, rd m' .st (o + j) = f j) → Q m' l') :
    wp (prog X) (fun _ => True) n (.seq (i ≔ #0) (.loop (&i ≺ &q) body)) Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' l' => J l' ∧ l' q = c ∧ (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧
    (∀ a < o, rd m' .st a = rd m .st a) ∧ l' i ≤ c ∧ ∀ j < l' i, rd m' .st (o + j) = f j) ?_ ?_ ?_))
  · refine ⟨hJ, by rw [set, ite_eq_right (Ne.symm hci)]; exact hq, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩ <;>
      evloc
    · exact Nat.zero_le _
    · exact fun j h => absurd h (Nat.not_lt_zero j)
  · rintro k - m' l' ⟨h1, h2, h3, h4, h5, h6⟩ hc
    evloc [h2] at hc
    refine hb (wp_seq (hs k m' l' _ (fun a ha => h4 a (by omega)) h3 h1 rfl hc h2 _ fun l₂ g1 g2 g3 => wp_set ?_))
    have e : (l₂ i + 1) % 2 ^ 64 = l' i + 1 := by omega
    simp only [Exp.eval, e]
    refine ⟨hJs _ _ g1, by rw [set, ite_eq_right (Ne.symm hci)]; exact g3, fun c hc i => ?_, fun a ha => ?_, ?_,
      fun j hj => ?_⟩
    · rw [rd_wr, ite_eq_right (fun h => hc h.1)]; exact h3 c hc i
    · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact h4 a ha
    · simp only [set, ite_true]; exact hc
    · simp only [set, ite_true] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact h6 j hj
      · rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (hf _ hc)
  · rintro m' l' ⟨h1, h2, h3, h4, h5, h6⟩ hc
    evloc [h2] at hc
    exact hQ m' l' h1 h2 h3 h4 fun j hj => h6 j (by omega)

def Round (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (f p c sp : Nat) (m' : Mem) (l' : Loc) : Prop :=
  ∃ G' j, j ≤ c ∧ Step m G B m' G' sp ∧ l' 1 = p + j ∧ l' 2 = c - j ∧ l' 3 = sp ∧
    Ok (B := B) m' G' (Ap m' G' (Of m' G' f) (vec m p j)) (l' 0)

theorem wp_beta (hs : ∀ j < n, ScopeSpec B (prog X) j)
    (hn : ∀ j < n, EnterSpec B (prog X) j) (he : ∀ j < n, EvalSpec B (prog X) j .eval)
    {f p c sp : Nat} (hI : Inv m G B) (hf : Is m f) (hk : kind m f = 6) (hp : p + c ≤ vsp m)
    (ha : ∀ j < c, Is m (rd m .st (p + j))) (hsp : sp ≤ 2 ^ 31) {l : Loc} (l0 : l 0 = f) (l1 : l 1 = p)
    (l2 : l 2 = c) (l3 : l 3 = sp) :
    wp (prog X) (fun _ => True) n applyP.beta (Round B m G f p c sp) m l := by
  obtain ⟨tt, ht⟩ : ∃ tt, G.term (rd m .va f) = some tt := by
    cases (hI.vals f hf).shape with
    | clo _ h => exact ⟨_, h⟩
    | _ => omega
  have hv := hI.vsp
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  refine call_of (R := fun m' F => ∃ G', Step m G B m' G' sp ∧ sp < F ∧ F < 2 ^ 30 ∧
    Frame m' G' F tt.reads (cap m tt f) (rd m .vb f) ∧ ∀ i, tt.reads i → sp + i < F) (fun j hj => ?_) fun m₁ F ⟨G₁, S₁, f1, f2, fr, _⟩ => ?_
  · evloc [l0, l3]
    exact hn j hj m G f tt sp hI hf (.inl hk) ht hsp
  have K₁ := S₁.grow
  refine wp_assoc (wp_seq (wp_chain (t := rd m .va f) (by decide) (by decide) (by decide) ?_ ?_
    fun l₂ L kc g => ?_))
  · evloc [l0]
  · simp only [set, Nat.reduceEqDiff, ite_false, l2]; omega
  simp only [set, Nat.reduceEqDiff, ite_false, l2] at kc
  have g0 : l₂ 0 = f := (g 0 (by decide) (by decide)).trans (by simp only [set, Nat.reduceEqDiff, ite_false, l0])
  have g1 : l₂ 1 = p := (g 1 (by decide) (by decide)).trans (by simp only [set, Nat.reduceEqDiff, ite_false, l1])
  have g2 : l₂ 2 = c := (g 2 (by decide) (by decide)).trans (by simp only [set, Nat.reduceEqDiff, ite_false, l2])
  have g3 : l₂ 3 = sp := (g 3 (by decide) (by decide)).trans (by simp only [set, Nat.reduceEqDiff, ite_false, l3])
  have g7 : l₂ 7 = rd m .vb f := (g 7 (by decide) (by decide)).trans
    (by evloc [l0])
  have g8 : l₂ 8 = F := (g 8 (by decide) (by decide)).trans (by simp only [set, ite_true])
  generalize hk' : l₂ 9 = k at *
  have ht₁ : G₁.term (rd m .va f) = some tt := by rw [K₁.ghost.term]; exact ht
  obtain ⟨yy, hy, hr, -⟩ := L.spec S₁.inv ht₁
  refine wp_seq (wp_need fun h31 => wp_seq ?_)
  evloc [g8, hk'] at h31
  refine wp_binds (I := rd m .vb f) (E := cap m tt f) hs (by decide) S₁.inv (fun j i => yy.reads (i + (k - j)))
    ?_ (by rw [g8, hk']; omega) (by rw [g1, hk', S₁.vsp]; omega) ?_ ?_ ?_
  · rw [g8]; exact fr.mono fun i hi => hr i hi
  · rw [hk', g1]; intro j hj _
    rw [S₁.st _ (by omega)]; exact K₁.is (ha j (by omega))
  · rw [hk']; intro j hj i hi
    rwa [show i + 1 + (k - (j + 1)) = i + (k - j) by omega] at hi
  · intro m₃ G₃ l₃ S₃ fr₃ e8 u _
    simp only [hk', g1, g8, Nat.sub_self, Nat.add_zero] at S₃ fr₃ e8 u
    have hv₁ : vec m₁ p k = vec m p k := vec_congr fun j hj => S₁.st _ (by omega)
    rw [hv₁] at fr₃
    have S := S₁.trans S₃ (by omega)
    have K₃ := S₃.grow
    refine wp_seq (wp_set (wp_seq (wp_set (call_of (R := fun m' r => ∃ G', Step m₃ G₃ B m' G' (F + k) ∧
      Kept m₃ m' (F + k) (F + k) ∧ Ok (B := B) m' G' (Cl m' G' yy (pushes (vec m p k) (cap m tt f)) (rd m .vb f)) r)
      (fun j hj => ?_) fun m₄ r ⟨G₄, S₄, _, h⟩ => ?_))))
    · evloc [e8, u 6 (by decide), u 7 (by decide), g7]
      exact he j hj m₃ G₃ _ yy _ _ _ _ S₃.inv (by rw [K₃.ghost.term]; exact hy) fr₃ (Nat.le_refl _) (by omega)
        (rd_lt m .vb f)
    · have ST := S.trans S₄ (by omega)
      have K := ST.grow
      have kc' : c < 2 ^ 32 := by omega
      refine ⟨G₄, k, kc, ST, ?_, ?_, ?_, ?_⟩ <;>
        evloc [u 1 (by decide), u 2 (by decide), u 3 (by decide), u 9 (by decide), g1, g2, g3, hk']
      · omega
      · omega
      · refine h.red fun w s hs _ => ?_
        have L₄ := (L.grow K₃).grow S₄.grow
        have t₄ : G₄.term (rd m .va f) = some tt := by rw [K.ghost.term]; exact ht
        have y₄ : G₄.term (l₂ 6) = some yy := by rw [S₄.grow.ghost.term, K₃.ghost.term]; exact hy
        have hs' : Ap m₄ G₄ (Cl m₄ G₄ tt (cap m₄ tt f) (rd m .vb f)) (vec m p k ++ []) w s := by
          rw [List.append_nil]
          exact hs.mono fun _ h => by
            have := of_clo (by rw [K.kind hf]; exact .inl hk) (by rw [K.va hf]; exact t₄) h
            rwa [K.vb hf] at this
        obtain ⟨s', h1, h2⟩ := L₄.beta ST.inv t₄ y₄ (length_vec _ _ _) (fun j hj _ => by
          rw [vec_get]; exact Nat.pos_iff_ne_zero.mp (ha j (by rw [length_vec] at hj; omega)).1) hs'
        refine ⟨s', h1.nil.congr fun i hi => ?_, h2⟩
        have : ∀ {E E' : Nat → Nat} (as : List Nat), (∀ i, yy.reads (i + as.length) → E i = E' i) →
            ∀ i, yy.reads i → pushes as E i = pushes as E' i := fun {E E'} as => by
          induction as generalizing E E' with
          | nil => exact id
          | cons a as ih =>
            refine fun h => ih (E := pushN a E) (E' := pushN a E') fun i hi => ?_
            cases i with
            | zero => rfl
            | succ i => exact h i (by rwa [List.length_cons, show i + (as.length + 1) = i + 1 + as.length by omega])
        refine this _ (fun i hi => ?_) i hi
        rw [length_vec] at hi
        have V := hI.vals f hf
        rw [cap, cap, K.argOf hf V (V.cap (.inl hk) ht (hr i hi))]

theorem wp_more (hi : ∀ j < n, InternSpec B (prog X) j) (hc' : ∀ j < n, ConSpec B (prog X) j .mkcapp False)
    {f p c sp : Nat} (hI : Inv m G B) (hf : Is m f) (hk : kind m f = 8 ∨ kind m f = 9) (hp : p + c ≤ vsp m)
    (ha : ∀ j < c, Is m (rd m .st (p + j))) {l : Loc} (l0 : l 0 = f) (l1 : l 1 = p) (l2 : l 2 = c)
    (l3 : l 3 = sp) (l4 : l 4 = rd m .vh f) (l5 : l 5 = kind m f) :
    wp (prog X) (fun _ => True) n applyP.more (wp (prog X) (fun _ => True) n (2 ≔ #0) fun m' l' =>
      l' 2 = 0 ∧ l' 3 = sp ∧ ∃ G', Step m G B m' G' sp ∧
        Ok (B := B) m' G' (Ap m' G' (Of m' G' f) (vec m p c)) (l' 0)) m l := by
  have V := hI.vals f hf
  have hv := hI.vsp
  have ec : rd m .vh f / 2 ^ 16 % 2 ^ 12 = cnt m f := rfl
  have hvc : rd m .vc f < 2 ^ 32 := rd_lt m .vc f
  have f31 := hI.is_lt hf
  refine wp_seq (wp_set (wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_seq (wp_set ?_))))))
  evloc [l2, l4, ec] at h1
  have h1 : cnt m f + c < 4096 := by omega
  let J : Loc → Prop := fun l' => l' 0 = f ∧ l' 1 = p ∧ l' 2 = c ∧ l' 3 = sp ∧ l' 5 = kind m f ∧
    l' 13 = cnt m f ∧ l' 14 = vsp m ∧ l' 15 = rd m .vc f
  have hJs : ∀ l j, J l → J (set l 10 j) := fun l j h => by
    simpa only [J, set, Nat.reduceEqDiff, ite_false] using h
  refine wp_assoc (wp_seq ?_)
  refine wp_copy (q := 13) (i := 10) (.seq (ifArg &13 &15 &10 11) (.store .st (&14 ⊞ &10) &11)) (fun j => arg m f j) 0 (J := J) (o := vsp m) (c := cnt m f) (Nat.zero_le _) (by omega)
    (by decide) ?_ ?_ hJs ?_ ?_ ?_ ?_
  · evloc [l4, ec]
  · evloc [J, l0, l1, l2, l3, l4, l5, ec, true_and]
  · intro k m' l' j _ q a ei hj _ R hR
    obtain ⟨a0, a1, a2, a3, a5, a13, a14, a15⟩ := a
    have ea : arg m' f j = arg m f j := arg_congr (q _ (by decide) _) (q _ (by decide) _) (q _ (by decide)) j
    refine wp_seq (arg_eval (v := f) ?_ ?_ ?_ (wp_store ?_))
    · rw [a13, R.cnt, R.cnt, q .vh (by decide)]
    · rw [a15, q .vc (by decide)]
    · rw [q .vc (by decide), ei]; omega
    · have e : (vsp m + j) % 2 ^ 64 = vsp m + j := by omega
      evloc [a14, ei, e, ea]
      refine hR _ ?_ ei a13
      simp only [J, Nat.reduceEqDiff, ite_false]
      exact ⟨a0, a1, a2, a3, a5, a13, a14, a15⟩
  · exact fun j hj => Nat.lt_trans (hI.is_lt (V.args j hj).1) (by decide)
  · exact fun h => wp_assoc h
  intro m₁ l₁ a₁ _ q₁ st₁ new₁
  refine wp_assoc (wp_seq ?_)
  refine wp_copy (q := 2) (i := 10) (.store .st (&14 ⊞ &13 ⊞ &10) (L .st (&1 ⊞ &10))) (fun j => rd m .st (p + j)) (vsp m) (J := J) (o := vsp m + cnt m f) (c := c) (by omega)
    (by omega) (by decide) a₁.2.2.1 (hJs _ _ a₁) hJs ?_ ?_ ?_ ?_
  · intro k m' l' j low q a ei hj _ R hR
    obtain ⟨a0, a1, a2, a3, a5, a13, a14, a15⟩ := a
    refine wp_store ?_
    have e : ((vsp m + cnt m f) % 2 ^ 64 + j) % 2 ^ 64 = vsp m + cnt m f + j := by omega
    have e' : (p + j) % 2 ^ 64 = p + j := by omega
    evloc [a1, a13, a14, ei, e, e', low _ (show p + j < vsp m by omega), st₁ _ (show p + j < vsp m by omega)]
    exact hR _ ⟨a0, a1, a2, a3, a5, a13, a14, a15⟩ ei a2
  · exact fun j _ => rd_lt m .st _
  · exact id
  intro m₂ l₂ a₂ _ q₂ st₂ new₂
  have q : ∀ c, c ≠ .st → ∀ i, rd m₂ c i = rd m c i := fun c h i => (q₂ c h i).trans (q₁ c h i)
  have S₂ : Step m G B m₂ G sp := by
    have := hI.quiet (m' := m₂) (fun c _ h _ => q c h) (fun i _ _ => q _ (by decide) i)
      (by rw [show vsp m₂ = vsp m from q _ (by decide) 3]; exact hv)
    exact ⟨this.1, this.2, fun i _ => q _ (by decide) i, fun i hi => (st₂ i (by omega)).trans (st₁ i hi),
      q _ (by decide) 3, q _ (by decide) 4⟩
  have K := S₂.grow
  have cells : ∀ j < cnt m f + c, rd m₂ .st (vsp m + j) =
      if j < cnt m f then arg m f j else rd m .st (p + (j - cnt m f)) := fun j hj => by
    split
    · next h => exact (st₂ _ (by omega)).trans (new₁ j h)
    · next h => rw [← new₂ (j - cnt m f) (by omega)]; congr 1; omega
  have isc : ∀ j < cnt m f + c, Is m₂ (rd m₂ .st (vsp m + j)) := fun j hj => by
    rw [cells j hj]; split
    · next h => exact K.is (V.args j h).1
    · next h => exact K.is (ha _ (by omega))
  obtain ⟨a0, a1, a2, a3, a5, a13, a14, a15⟩ := a₂
  have en : (cnt m f + c) % 2 ^ 64 = cnt m f + c := by omega
  have join : ∀ {m₃ G₃} {S' : Named B → Tree → Prop} {r}, Step m₂ G B m₃ G₃ sp →
      (∀ w u, Of m₃ G₃ f w u → ∃ h us, S' w h ∧ u = h.apps us ∧ us.length = cnt m f ∧
        ∀ j (hj : j < us.length), Fill m₃ G₃ w (arg m f j) us[j]) →
      Ok (B := B) m₃ G₃ (Ap m₃ G₃ S' (vec m₂ (vsp m) (cnt m f + c))) r →
      Ok (B := B) m₃ G₃ (Ap m₃ G₃ (Of m₃ G₃ f) (vec m p c)) r := fun {m₃ G₃ S' r} _ hu h =>
    h.mono fun w s hs => by
      obtain ⟨u, vs, b1, rfl, len, b2⟩ := hs.args
      obtain ⟨g, us, b3, rfl, len', b4⟩ := hu w u b1
      refine ⟨g, us ++ vs, b3, List.forall₂_iff_get.mpr ⟨by simp [length_vec, len, len'], fun j h1 h2 => ?_⟩,
        (apps_append _ _ _).symm⟩
      rw [length_vec] at h1
      simp only [List.get_eq_getElem, vec_get, cells j h1, List.getElem_append, len']
      split
      · next h => exact ⟨(b4 j (by omega)).closed, .inr (b4 j (by omega))⟩
      · next h => exact b2 _ (by omega)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h8 => ?_) fun h8 => ?_)))) <;>
    evloc [a5] at h8
  · obtain ⟨nm, us, hcon, hpr⟩ : ∃ nm us, G.con (rd m .va f) (rd m .vb f) = some (nm, us) ∧
        rd m .pr (rd m .ci (rd m .va f)) ≠ 0 := by
      cases V.shape with
      | @capp x _ h2 h3 => exact ⟨x.1, x.2, h2, h3⟩
      | _ => omega
    refine call_of (R := fun m' r => ∃ G', (∀ F, StepBut B m₂ G (vsp m) (cnt m f + c) m' G' F) ∧ (r = 0 ∧ False ∧ (∀ i, rd m' .st i = rd m₂ .st i) ∨
      r ≠ 0 ∧ Ok (B := B) m' G' (Ap m' G' (fun _ g => g = .const nm us) (vec m₂ (vsp m) (cnt m f + c))) r))
      (fun j hj => ?_) fun m₃ r ⟨G₃, S₃, h⟩ => wp_set (have S₃ := fun F => (S₃ F).step (.inr (Nat.le_of_eq S₂.vsp)); ⟨?_, ?_, G₃, S₂.trans (S₃ sp) (Nat.le_refl _), ?_⟩)
    · evloc [a0, a2, a13, a14, en, q .va (by decide), q .vb (by decide)]
      exact hc' j hj m₂ G _ _ (vsp m) (cnt m f + c) nm us S₂.inv hcon (rd_lt m .va f) (rd_lt m .vb f) hv
        (.inr (by rw [q .ci (by decide), q .pr (by decide)]; exact hpr)) fun j hj => .inl (isc j hj)
    · evloc
    · simp only [set, Nat.reduceEqDiff, ite_false, a3]
    · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      have K₃ := K.trans (S₃ 0).grow
      rcases h with ⟨-, h, -⟩ | ⟨-, h⟩
      · exact h.elim
      refine join (S₃ sp) (fun w u hu => ?_) h
      cases hu with
      | @capp _ c' us' as b1 b2 b3 b4 =>
        rw [K₃.va hf, K₃.vb hf] at b2
        cases (K₃.ghost.con hcon).symm.trans b2
        rw [K₃.cnt hf] at b3
        exact ⟨_, as, rfl, rfl, b3, fun j hj => K₃.argOf hf V (b3 ▸ hj) ▸ b4 j hj⟩
      | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => rw [K₃.kind hf] at h; omega
  · have hk9 : kind m f = 9 := hk.resolve_left h8
    have hh : Is m (rd m .va f) := by
      cases V.shape with
      | happ _ h => exact h
      | _ => omega
    have hb : rd m₂ .vh (rd m .va f) % 2 ^ 16 = bnd m₂ (rd m .va f) := rfl
    have hb' : bnd m₂ (rd m .va f) < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have ed : ((9 * 2 ^ 28 + (cnt m f + c) * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 + bnd m₂ (rd m .va f)) % 2 ^ 64 =
        9 * 2 ^ 28 + (cnt m f + c) * 2 ^ 16 + bnd m₂ (rd m .va f) := by omega
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₂ G B m' G' F) ∧ Ok (B := B) m' G' (Ap m' G'
      (Of m' G' (rd m .va f)) (vec m₂ (vsp m) (cnt m f + c))) r) (fun j hj => ?_) fun m₃ r ⟨G₃, S₃, h⟩ => wp_set ⟨?_, ?_, G₃, S₂.trans (S₃ sp) (Nat.le_refl _), ?_⟩
    · evloc [a0, a2, a13, a14, en, q .va (by decide), hb, ed]
      exact happ_make (hi j hj) S₂.inv (K.is hh) h1 hv isc
    · evloc
    · simp only [set, Nat.reduceEqDiff, ite_false, a3]
    · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      have K₃ := K.trans (S₃ 0).grow
      refine join (S₃ sp) (fun w u hu => ?_) h
      cases hu with
      | @happ _ h' as b1 b2 b3 b4 =>
        rw [K₃.va hf] at b2; rw [K₃.cnt hf] at b3
        exact ⟨h', as, b2, rfl, b3, fun j hj => K₃.argOf hf V (b3 ▸ hj) ▸ b4 j hj⟩
      | blank h | leaf _ h | var h | clo _ h | capp _ h | proj h => rw [K₃.kind hf] at h; omega

theorem Is.step {F : Nat} (S : Step m G B m' G' F) {a : Nat} (ha : a < vsp m) (h : Is m (rd m .st a)) :
    Is m' (rd m' .st a) := by rw [S.st a ha]; exact S.grow.is h

theorem apply_ok (hs : ∀ j < n, ScopeSpec B (prog X) j)
    (hn : ∀ j < n, EnterSpec B (prog X) j) (he : ∀ j < n, EvalSpec B (prog X) j .eval)
    (hi : ∀ j < n, InternSpec B (prog X) j) (hc' : ∀ j < n, ConSpec B (prog X) j .mkcapp False) :
    ApplySpec B (prog X) n := by
  intro m G f p c sp S hI hf hp ha hsp
  have hv := hI.vsp
  refine wp_loop (fun m₁ l₁ => ∃ G₁ j, j ≤ c ∧ Step m G B m₁ G₁ sp ∧ l₁ 3 = sp ∧
    (l₁ 1 = p + j ∧ l₁ 2 = c - j ∨ l₁ 2 = 0 ∧ j = c) ∧ Ok (B := B) m₁ G₁ (Ap m₁ G₁ S (vec m p j)) (l₁ 0))
    ⟨G, 0, Nat.zero_le _, .refl hI _, rfl, .inl ⟨rfl, rfl⟩, hf.mono fun w s h => h.nil⟩ ?_ ?_
  · rintro k hk m₁ l₁ ⟨G₁, j, hj, S₁, e3, e12, h⟩ ⟨h2, h0⟩
    evloc at h2 h0
    obtain ⟨e1, e2⟩ := e12.resolve_right fun h => h2 h.1
    generalize hf₁ : l₁ 0 = f₁ at *
    have I₁ := S₁.inv
    have K₁ := S₁.grow
    have a₁ : ∀ i < c - j, Is m₁ (rd m₁ .st (p + j + i)) := fun i hi =>
      Is.step S₁ (by omega) (by rw [Nat.add_assoc]; exact ha _ (by omega))
    have v₁ : ∀ j', vec m₁ (p + j) j' = vec m (p + j) j' ∨ c - j < j' := fun j' => by
      by_cases h : c - j < j'
      · exact .inr h
      · exact .inl (vec_congr fun i hi => S₁.st _ (by omega))
    have fin : ∀ {m₂ G₂ j' r}, j' ≤ c - j → Step m₁ G₁ B m₂ G₂ sp →
        Ok (B := B) m₂ G₂ (Ap m₂ G₂ (Of m₂ G₂ f₁) (vec m₁ (p + j) j')) r →
        Ok (B := B) m₂ G₂ (Ap m₂ G₂ S (vec m p (j + j'))) r := fun {m₂ G₂ j' r} h1 S₂ h3 => by
      have W : ∀ a ∈ vec m p j, a = 0 ∨ Is m₁ a := fun a h => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact .inr (K₁.is (ha i (by have := List.mem_range.mp hi; omega)))
      have h4 : Ok (B := B) m₂ G₂ (Ap m₂ G₂ S (vec m p j)) f₁ :=
        h.fwd S₂.grow I₁.vals fun w s hs => hs.back S₂.grow I₁.vals W fun _ h => h
      rw [(v₁ j').resolve_right (by omega)] at h3
      refine (h4.app h3).mono fun w s hs => ?_
      rw [vec_append] at hs; exact Ap.split.mp hs
    refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h6 => ?_) fun h6 => wp_seq (wp_need fun h1024 => ?_))))) <;>
      evloc [hf₁] at h6
    · refine wp_mono (wp_beta (f := f₁) (p := p + j) (c := c - j) (sp := sp)
        (fun i hi => hs i (by omega)) (fun i hi => hn i (by omega)) (fun i hi => he i (by omega)) I₁ h.1 h6
        (by rw [S₁.vsp]; omega) a₁ hsp ?_ ?_ ?_ ?_) ?_
      · exact hf₁
      · exact e1
      · exact e2
      · exact e3
      · rintro m₂ l₂ ⟨G₂, j', h1, S₂, g1, g2, g3, h3⟩
        exact ⟨G₂, j + j', by omega, S₁.trans S₂ (Nat.le_refl _), g3, .inl ⟨by omega, by omega⟩, fin h1 S₂ h3⟩
    · evloc [e2] at h1024
      have done : ∀ {m₂ : Mem} {l₂ : Loc}, (l₂ 2 = 0 ∧ l₂ 3 = sp ∧ ∃ G₂, Step m₁ G₁ B m₂ G₂ sp ∧
          Ok (B := B) m₂ G₂ (Ap m₂ G₂ (Of m₂ G₂ f₁) (vec m₁ (p + j) (c - j))) (l₂ 0)) →
          ∃ G₁ j, j ≤ c ∧ Step m G B m₂ G₁ sp ∧ l₂ 3 = sp ∧ (l₂ 1 = p + j ∧ l₂ 2 = c - j ∨ l₂ 2 = 0 ∧ j = c) ∧
            Ok (B := B) m₂ G₁ (Ap m₂ G₁ S (vec m p j)) (l₂ 0) := fun ⟨g2, g3, G₂, S₂, h3⟩ =>
        ⟨G₂, c, Nat.le_refl _, S₁.trans S₂ (Nat.le_refl _), g3, .inr ⟨g2, rfl⟩, by
          have := fin (Nat.le_refl _) S₂ h3; rwa [show j + (c - j) = c by omega] at this⟩
      refine wp_seq (wp_ite (fun h8 => ?_) fun h8 => wp_seq (wp_need fun h5 => ?_)) <;>
        evloc [hf₁] at h8
      · refine wp_mono (wp_more (f := f₁) (p := p + j) (c := c - j) (sp := sp) (fun i hi' => hi i (by omega))
          (fun i hi => hc' i (by omega)) I₁ h.1 h8 (by rw [S₁.vsp]; omega) a₁ ?_ ?_ ?_ ?_ ?_ ?_) fun m₂ l₂ h =>
            wp_mono h fun _ _ => done
        · exact hf₁
        · exact e1
        · exact e2
        · exact e3
        · evloc [hf₁]
        · evloc [hf₁]; rfl
      · have hb' : bnd m₁ f₁ < 2 ^ 16 := Nat.mod_lt _ (by decide)
        have hb : rd m₁ .vh f₁ % 2 ^ 16 = bnd m₁ f₁ := rfl
        have ed : ((9 * 2 ^ 28 + (c - j) * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 + bnd m₁ f₁) % 2 ^ 64 =
            9 * 2 ^ 28 + (c - j) * 2 ^ 16 + bnd m₁ f₁ := by omega
        refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₁ G₁ B m' G' F) ∧ Ok (B := B) m' G' (Ap m' G'
          (Of m' G' f₁) (vec m₁ (p + j) (c - j))) r) (fun i hi' => ?_) fun m₂ r ⟨G₂, S₂, h3⟩ => wp_set (done ⟨?_, ?_,
            G₂, S₂ sp, ?_⟩)
        · evloc [hf₁, e1, e2, hb, ed]
          exact happ_make (hi i (by omega)) I₁ h.1 h1024 (by omega) a₁
        · evloc
        · simp only [set, Nat.reduceEqDiff, ite_false]; exact e3
        · simpa only [set, Nat.reduceEqDiff, ite_true, ite_false] using h3
  · rintro m₁ l₁ ⟨G₁, j, hj, S₁, e3, e12, h⟩ hc
    refine ⟨G₁, S₁, ?_⟩
    by_cases h2 : l₁ 2 = 0
    · obtain rfl : j = c := by omega
      exact h
    · have h0 : l₁ 0 = 1 := by
        by_contra h0; exact hc ⟨h2, h0⟩
      rw [h0] at h ⊢
      refine (Ok.blank S₁.inv h (as := vec m (p + j) (c - j))).mono fun w s hs => ?_
      rw [show c = j + (c - j) by omega, vec_append] at hs; exact Ap.split.mp hs

end Soulgem.R
