module

public import Soulgem.Checker.Recursors.FireOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

theorem Up.cells {F c : Nat} (U : Up m G B m' G' F c) (q : ∀ c, c ≠ .st → ∀ i, rd m'' c i = rd m' c i)
    (st : ∀ a < R.vsp m, rd m'' .st a = rd m' .st a) : Up m G B m'' G' F c ∧ Grow m' G' m'' G' := by
  have h := U.inv.quiet (m' := m'') (fun c _ h _ => q c h) (fun i _ _ => q _ (by decide) i)
    (by rw [show R.vsp m'' = R.vsp m' from q _ (by decide) 3]; exact U.inv.vsp)
  exact ⟨⟨h.1, U.grow.trans h.2, fun i hi => (q _ (by decide) i).trans (U.cx i hi),
    fun i hi => (st i hi).trans (U.st i hi), (q _ (by decide) 3).trans U.vsp, (q _ (by decide) 4).trans U.epoch⟩, h.2⟩

def Put (m₀ : Mem) (G₀ : Ghost) (Φ : Table) {B : Judge Φ} [B.Lawful] (nm : Name) (x : Nat) (us : List RawLevel) (m : Mem) (G : Ghost)
    (vs gs rs : List Nat) (w : Named B) (s : Tree) : Prop :=
  ∃ before fs rest f, List.Forall₂ (Arg m G w) vs before ∧ List.Forall₂ (Arg m G w) gs fs ∧
    List.Forall₂ (Arg m G w) rs rest ∧ Right m₀ G₀ Φ nm x us before fs f ∧ s = f.apps rest

def Keeps (l l' : Loc) : Prop := ∀ y, y ∉ [14, 15, 16, 19, 20, 21] → l' y = l y

theorem Keeps.set {l l' : Loc} (h : Keeps l l') {x v : Nat} (hx : x ∈ [14, 15, 16, 19, 20, 21]) : Keeps l (set l' x v) :=
  fun y hy => by rw [R.set, ite_eq_right (by rintro rfl; exact hy hx)]; exact h y hy

def Fields (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) (m : Mem) (G : Ghost) (l₀ : Loc) (F c o nf : Nat)
    (D : Mem → Ghost → List Nat → Prop) (s : Stmt) : Prop :=
  ∀ k ≤ n, ∀ m₂ G₂ l₂, Up m G B m₂ G₂ F c → Keeps l₀ l₂ → ∀ Q : Mem → Loc → Prop,
    (∀ m₃ G₃ l₃ gs, Up m G B m₃ G₃ F c → Keeps l₀ l₃ → (∀ a < o, rd m₃ .st a = rd m₂ .st a) → gs.length = nf →
      vec m₃ o nf = gs → (∀ g ∈ gs, Is m₃ g) → D m₃ G₃ gs → Q m₃ l₃) →
    wp P (fun _ => True) k s Q m₂ l₂

theorem wp_spread {F T c v q k a b i : Nat} {l₀ l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (U : Up m G B m' G F T) (hv : Is m v)
    (hc : c ≤ cnt m v) (h32 : R.vsp m + c < 2 ^ 32) (K : Keeps l₀ l) (hi : i ∈ [14, 16]) (hq : ∀ y ∈ [q, k, a, b], y ∉ [14, 15, 16, 19, 20, 21])
    (lq : l₀ q = c) (lk : l₀ k = cnt m v) (la : l₀ a = rd m .vc v) (lb : l₀ b = R.vsp m)
    (hQ : ∀ m₂ l₂, Up m G B m₂ G F T → Keeps l₀ l₂ → (∀ j < c, rd m₂ .st (R.vsp m + j) = arg m v j) → Q m₂ l₂) :
    wp (prog Y) (fun _ => True) n (fill (&b) q i 15 (ifArg &k &a &i 15)) Q m' l := by
  have V := hI.vals v hv
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have hv31 := hI.vsp
  have hi' : i ∈ [14, 15, 16, 19, 20, 21] := by revert hi; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have i15 : i ≠ 15 := by rintro rfl; revert hi; decide
  have ne : ∀ y ∈ [q, k, a, b], y ≠ 15 := fun y hy => by rintro rfl; exact hq _ hy (by decide)
  have Kq := fun {l} (K : Keeps l₀ l) => (K q (hq q (by simp))).trans lq
  refine wp_copy (q := q) (i := i) (T := R.vsp m) (o := R.vsp m) (c := c) (J := Keeps l₀) (.seq (ifArg &k &a &i 15) (.store .st (&b ⊞ &i) &15))
    (fun j => arg m v j) (Nat.le_refl _) h32 (fun e => hq q (by simp) (e ▸ hi')) (Kq K) (K.set hi') (fun _ _ h => h.set hi') ?_
    (fun j hj => Nat.lt_trans (hI.is_lt (V.args j (by omega)).1) (by decide)) wp_assoc fun m₂ l₂ K₂ _ q₂ st₂ new₂ => hQ m₂ l₂ (U.cells q₂ st₂).1 K₂ new₂
  intro n' m₁ l₁ j _ q₁ K₁ ei hj _ Post hR
  have a1 : cnt m₁ v = cnt m v := by rw [R.cnt, q₁ .vh (by decide)]; exact U.grow.cnt hv
  have a2 : rd m₁ .vc v = rd m .vc v := (q₁ .vc (by decide) _).trans (U.grow.vc hv)
  have a3 : arg m₁ v j = arg m v j := (arg_congr (q₁ _ (by decide) _) (q₁ _ (by decide) _) (q₁ _ (by decide)) _).trans (U.grow.argOf hv V (by omega))
  refine wp_seq (arg_eval (v := v) ?_ ?_ ?_ (wp_store ?_))
  · rw [a1]; exact (K₁ k (hq k (by simp))).trans lk
  · rw [a2]; exact (K₁ a (hq a (by simp))).trans la
  · rw [a2, ei]; omega
  · have e' : (&b ⊞ &i : Exp).eval m₁ (set l₁ 15 (arg m₁ v j)) = R.vsp m + j := by
      simp only [Exp.eval, set, ne b (by simp), i15, ite_false, ei, (K₁ b (hq b (by simp))).trans lb]; omega
    rw [ei, e', show (&15 : Exp).eval m₁ (set l₁ 15 (arg m₁ v j)) = arg m v j from a3]
    have K' := K₁.set (x := 15) (v := arg m₁ v j) (by decide)
    exact hR _ K' ((ite_eq_right i15).trans ei) (Kq K')

theorem wp_move {F T c o s q : Nat} {dst src : Exp} {l₀ l : Loc} {Q : Mem → Loc → Prop} (U : Up m G B m' G' F T)
    (K : Keeps l₀ l) (hq : q ∉ [14, 15, 16, 19, 20, 21]) (lq : l₀ q = c) (ho : R.vsp m ≤ o) (h32 : o + c < 2 ^ 32)
    (hs : s + c ≤ R.vsp m) (e1 : ∀ m l, Keeps l₀ l → l 14 < c → dst.eval m l = (o + l 14) % 2 ^ 64)
    (e2 : ∀ m l, Keeps l₀ l → l 14 < c → src.eval m l = (s + l 14) % 2 ^ 64) (hd : ∀ m l, Keeps l₀ l → l 14 < c → dst.eval m l < 2 ^ 32)
    (hQ : ∀ m₂ l₂, Up m G B m₂ G' F T → Grow m' G' m₂ G' → Keeps l₀ l₂ → (∀ a < o, rd m₂ .st a = rd m' .st a) →
      vec m₂ o c = vec m s c → Q m₂ l₂) :
    wp (prog Y) (fun _ => True) n (.seq (14 ≔ #0) (.loop (&14 ≺ &q) ((15 ≔ L .st src) ;; .store .st dst &15 ;; 14 ≔ &14 ⊞ #1))) Q m' l := by
  simp only [List.mem_cons, not_or] at hq
  have hq' : (14 : Nat) ≠ q := fun h => hq.1 h.symm
  refine wp_copy (i := 14) (T := R.vsp m) (o := o) (c := c) (J := Keeps l₀) (.seq (15 ≔ L .st src) (.store .st dst &15))
    (fun j => rd m .st (s + j)) ho h32 hq' ((K q (by simp only [List.mem_cons, not_or]; exact hq)).trans lq)
    (K.set (by decide)) (fun _ _ h => h.set (by decide)) ?_ (fun j _ => rd_lt m .st _) wp_assoc ?_
  · intro k m₁ l₁ j low _ K ei hj lq' R hR
    have K' := K.set (x := 15) (v := (L .st src).eval m₁ l₁) (by decide)
    refine wp_seq (wp_set (wp_store ?_))
    have h14 : set l₁ 15 ((L .st src).eval m₁ l₁) 14 = j := ei
    have a1 := e1 m₁ _ K' (by omega)
    have a2 := e2 m₁ l₁ K (by omega)
    have a3 := hd m₁ _ K' (by omega)
    rw [h14] at a1; rw [ei] at a2
    have a4 : dst.eval m₁ (set l₁ 15 ((L .st src).eval m₁ l₁)) = o + j := by rw [a1]; omega
    have a5 : (L .st src).eval m₁ l₁ = rd m .st (s + j) := by
      show rd m₁ .st (src.eval m₁ l₁) = _
      rw [a2, Nat.mod_eq_of_lt (by have := U.inv.vsp; have := U.vsp; omega), low _ (by omega), U.st _ (by omega)]
    rw [a4]
    have a6 : (&15 : Exp).eval m₁ (set l₁ 15 ((L .st src).eval m₁ l₁)) = rd m .st (s + j) := a5
    rw [a6]
    refine hR _ K' ei ?_
    rw [set, ite_eq_right hq.2.1]; exact lq'
  intro m₂ l₂ K₂ _ q₂ st₂ new₂
  obtain ⟨U₂, g⟩ := U.cells q₂ fun a h => st₂ a (by omega)
  exact hQ m₂ l₂ U₂ g K₂ st₂ (List.map_congr_left fun j hj => new₂ j (List.mem_range.mp hj))

theorem wp_right (hf : ∀ j < n, FireSpec B (prog Y) j) (ha : ∀ j < n, ApplySpec B (prog Y) j)
    {D : Mem → Ghost → List Nat → Prop} (hD : ∀ {m₁ G₁ m₂ G₂ gs}, Inv m₁ G₁ B → Grow m₁ G₁ m₂ G₂ → D m₁ G₁ gs → D m₂ G₂ gs)
    {l : Loc} {a lv p sp x nb T : Nat} {nm : Name} {us : List RawLevel} {gs rs : List Nat} (hI : Inv m G B)
    (hcon : G.con a lv = some (nm, us)) (hlv : lv < 2 ^ 32) (hp : p + nb ≤ vsp m) (hc : StVals m p nb) (hsp : sp ≤ 2 ^ 31)
    (hT : nb + gs.length + rs.length = T) (h31 : vsp m + T < 2 ^ 31)
    (side : if ru m x 3 = 0 then 3 < nb else Closes G Φ nm (ru m x 3 - 1))
    (l0 : l 0 = a) (l1 : l 1 = lv) (l2 : l 2 = p) (l4 : l 4 = sp) (l9 : l 9 = gs.length) (l10 : l 10 = nb)
    (l12 : l 12 = vsp m) (l17 : l 17 = rs.length) (l18 : l 18 = ru m x 3) (l22 : l 22 = T)
    (U : Up m G B m' G' sp T) (e : vec m' (vsp m) T = vec m p nb ++ gs ++ rs) (is : StVals m' (vsp m) T) (d : D m' G' gs) :
    wp (prog Y) (fun _ => True) n (.ite (&18 ≐ #0) (.call 0 .apply [L .st (&2 ⊞ #3), &12 ⊞ &10, &9 ⊞ &17, &4])
      (.call 0 .fire [&0, &1, &18 ⊟ #1, &12, &22, &4]) ;; .store .gl #3 &12) (fun m' l' => ∃ G', Step m G B m' G' sp ∧
      D m' G' gs ∧ Ok (B := B) m' G' (Put m G Φ nm x us m' G' (vec m p nb) gs rs) (l' 0)) m' l := by
  have hv := hI.vsp
  have r32 : ru m x 3 < 2 ^ 32 := rd_lt m .ru _
  have fin : ∀ {m₁ : Mem} {G₁ : Ghost} {r : Nat} {S : Mem → Ghost → Named B → Tree → Prop}, Step m' G' B m₁ G₁ sp → Ok (B := B) m₁ G₁ (S m₁ G₁) r →
      (∀ w s, Put m G Φ nm x us m₁ G₁ (vec m p nb) gs rs w s → S m₁ G₁ w s) →
      ∃ G', Step m G B (wr m₁ .gl 3 (vsp m)) G' sp ∧ D (wr m₁ .gl 3 (vsp m)) G' gs ∧
        Ok (B := B) (wr m₁ .gl 3 (vsp m)) G' (Put m G Φ nm x us (wr m₁ .gl 3 (vsp m)) G' (vec m p nb) gs rs) r := by
    intro m₁ G₁ r S S₁ o h
    obtain ⟨S₂, K₂⟩ := (U.step S₁).end hI
    refine ⟨G₁, S₂, hD S₁.inv K₂ (hD U.inv S₁.grow d), o.fwd K₂ S₁.inv.vals fun w s hs => h w s ?_⟩
    have W : ∀ {L : List Nat}, (∀ v ∈ L, Is m₁ v) → ∀ {ts}, List.Forall₂ (Arg (wr m₁ .gl 3 (vsp m)) G₁ w) L ts →
        List.Forall₂ (Arg m₁ G₁ w) L ts := fun {L} hL {ts} h => by
      induction h with
      | nil => exact .nil
      | cons h _ ih => exact .cons ⟨h.1, h.2.imp id fun h => h.back K₂ S₁.inv.vals (hL _ (.head _))⟩ (ih fun v hv => hL v (.tail _ hv))
    have I : ∀ v ∈ vec m p nb ++ gs ++ rs, Is m₁ v := fun v hv => by
      rw [← e] at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact S₁.grow.is (is j (List.mem_range.mp hj))
    obtain ⟨before, fs, rest, f, h1, h2, h3, h4, h5⟩ := hs
    exact ⟨before, fs, rest, f, W (fun v h => I v (by simp [h])) h1, W (fun v h => I v (by simp [h])) h2,
      W (fun v h => I v (by simp [h])) h3, h4, h5⟩
  refine wp_seq (wp_ite (fun h0 => ?_) fun h0 => ?_)
  · have h0 : ru m x 3 = 0 := by simpa only [Cnd.holds, Exp.eval, l18] using h0
    rw [ite_eq_left h0] at side
    have hf₀ : Is m' (rd m .st (p + 3)) := U.grow.is (hc 3 side)
    have ec : vec m' (vsp m + nb) (gs.length + rs.length) = gs ++ rs := by
      rw [← hT, Nat.add_assoc, vec_append, List.append_assoc] at e
      exact (List.append_inj e (by simp [length_vec])).2
    refine call_of (R := fun m₁ r => ∃ G₁, Step m' G' B m₁ G₁ sp ∧ Ok (B := B) m₁ G₁
      (Ap m₁ G₁ (Of m₁ G₁ (rd m .st (p + 3))) (vec m' (vsp m + nb) (gs.length + rs.length))) r) (fun k hk => ?_) ?_
    · have e1 : (p + 3) % 2 ^ 64 = p + 3 := by omega
      have e2 : (vsp m + nb) % 2 ^ 64 = vsp m + nb := by omega
      have e3 : (gs.length + rs.length) % 2 ^ 64 = gs.length + rs.length := by omega
      locals
      rw [l2, l4, l9, l10, l12, l17, e1, e2, e3, U.st _ (by omega)]
      refine wp_mono (ha k hk m' G' _ (vsp m + nb) (gs.length + rs.length) sp (Of m' G' (rd m .st (p + 3))) U.inv
        ⟨hf₀, fun w s h _ => ⟨s, h, .refl s⟩⟩ (by rw [U.vsp]; omega) (fun j hj => by
          rw [Nat.add_assoc]; exact is _ (by omega)) hsp) ?_
      rintro m₁ l₁ ⟨G₁, S₁, o⟩
      exact ⟨G₁, S₁, o.mono fun w s h => h.mono fun f h => h.back S₁.grow U.inv.vals hf₀⟩
    rintro m₁ r ⟨G₁, S₁, o⟩
    refine wp_store ?_
    locals
    rw [l12]
    refine fin (S := fun m₁ G₁ => Ap m₁ G₁ (Of m₁ G₁ (rd m .st (p + 3))) (vec m' (vsp m + nb) (gs.length + rs.length))) S₁ o ?_
    rintro w s ⟨before, fs, rest, f, h1, h2, h3, h4, rfl⟩
    rw [ec]
    cases h4 with
    | term h => exact absurd h0 h
    | arg h _ =>
      refine ⟨before[3], fs ++ rest, ?_, forall₂_append h2 h3, (Tree.apps_append _ _ _).symm⟩
      obtain ⟨len, h5⟩ := List.forall₂_iff_get.mp h1
      have := (h5 3 (by omega) h).2
      simp only [List.get_eq_getElem, vec_get] at this
      exact this.resolve_left (Nat.pos_iff_ne_zero.mp (hc 3 side).1)
  · have h0 : ru m x 3 ≠ 0 := by simpa only [Cnd.holds, Exp.eval, l18] using h0
    rw [ite_eq_right h0] at side
    obtain ⟨y, tt, s1, s2, s3⟩ := side
    refine call_of (R := fun m₁ r => ∃ G₁, Step m' G' B m₁ G₁ sp ∧ Ok (B := B) m₁ G₁
      (Ap m₁ G₁ (fun _ => Inst G' Φ nm (ru m x 3 - 1) us) (vec m' (vsp m) T)) r) (fun k hk => ?_) ?_
    · have e1 : (ru m x 3 + 2 ^ 64 - 1) % 2 ^ 64 = ru m x 3 - 1 := by omega
      locals
      rw [l0, l1, l4, l12, l18, l22, e1]
      exact hf k hk m' G' a lv _ (vsp m) T sp nm us U.inv (U.grow.ghost.con hcon) hlv
        ⟨y, tt, s1, by rw [U.grow.ghost.term]; exact s2, s3⟩ (by rw [U.vsp]) is
    rintro m₁ r ⟨G₁, S₁, o⟩
    refine wp_store ?_
    locals
    rw [l12]
    refine fin (S := fun m₁ G₁ => Ap m₁ G₁ (fun _ => Inst G' Φ nm (ru m x 3 - 1) us) (vec m' (vsp m) T)) S₁ o ?_
    rintro w s ⟨before, fs, rest, f, h1, h2, h3, h4, rfl⟩
    rw [e]
    cases h4 with
    | arg _ h => exact absurd h h0
    | term _ i =>
      obtain ⟨i1, i2⟩ := i
      exact ⟨_, before ++ fs ++ rest, .intro i1 (by rw [U.grow.ghost.term]; exact i2),
        forall₂_append (forall₂_append h1 h2) h3, (Tree.apps_append _ _ _).symm⟩

theorem red_put (hf : ∀ j < n, FireSpec B (prog Y) j) (ha : ∀ j < n, ApplySpec B (prog Y) j)
    {D : Mem → Ghost → List Nat → Prop} (hD : ∀ {m₁ G₁ m₂ G₂ gs}, Inv m₁ G₁ B → Grow m₁ G₁ m₂ G₂ → D m₁ G₁ gs → D m₂ G₂ gs)
    {fields : Stmt} {l : Loc} {a lv p c sp x nf nb q : Nat} {nm : Name} {us : List RawLevel} (hI : Inv m G B)
    (hcon : G.con a lv = some (nm, us)) (hlv : lv < 2 ^ 32) (hp : p + c ≤ vsp m) (hc : StVals m p c) (hsp : sp ≤ 2 ^ 31)
    (hx : x < 2 ^ 34) (hb : nb < q) (hq : q ≤ c)
    (side : if ru m x 3 = 0 then 3 < nb else Closes G Φ nm (ru m x 3 - 1))
    (l0 : l 0 = a) (l1 : l 1 = lv) (l2 : l 2 = p) (l3 : l 3 = c) (l4 : l 4 = sp) (l6 : l 6 = q) (l8 : l 8 = x)
    (l9 : l 9 = nf) (l10 : l 10 = nb)
    (hs : ∀ l₀ : Loc, (∀ y, y ∉ [12, 17, 18, 22] → l₀ y = l y) → l₀ 12 = vsp m → nf < 2 ^ 30 →
      vsp m + (nb + nf + (c - q)) < 2 ^ 31 →
      Fields B (prog Y) n m G l₀ sp (nb + nf + (c - q)) (vsp m + nb) nf D fields) :
    wp (prog Y) (fun _ => True) n (iotaP.put fields) (fun m' l' => ∃ G' gs, Step m G B m' G' sp ∧ gs.length = nf ∧
      D m' G' gs ∧ Ok (B := B) m' G' (Put m G Φ nm x us m' G' (vec m p nb) gs (vec m (p + q) (c - q))) (l' 0)) m l := by
  have hv := hI.vsp
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun ⟨h30, h31⟩ => ?_)))))))))
  refine wp_seq (wp_store ?_)
  locals
  have e17 : (l 3 + 2 ^ 64 - l 6) % 2 ^ 64 = c - q := by rw [l3, l6]; omega
  have e18 : rd m .ru ((l 8 * 2 ^ 2 % 2 ^ 64 + 3) % 2 ^ 64) = ru m x 3 := by rw [l8, ru]; congr 1; omega
  rw [l9] at h30
  have e22 : ((l 10 + l 9) % 2 ^ 64 + (l 3 + 2 ^ 64 - l 6) % 2 ^ 64) % 2 ^ 64 = nb + nf + (c - q) := by
    rw [e17, l10, l9]; omega
  rw [e22] at h31 ⊢
  have e31 : (vsp m + (nb + nf + (c - q))) % 2 ^ 64 = vsp m + (nb + nf + (c - q)) := by omega
  rw [e31] at h31 ⊢
  have U₁ := up_start (F := sp) hI h31
  generalize wr m .gl 3 (vsp m + (nb + nf + (c - q))) = m₁ at *
  rw [e17, e18]
  generalize hl₀ : set (set (set (set l 17 (c - q)) 18 (ru m x 3)) 12 (vsp m)) 22 (nb + nf + (c - q)) = l₀
  have o : ∀ y, y ∉ [12, 17, 18, 22] → l₀ y = l y := fun y hy => by
    simp only [List.mem_cons, not_or] at hy; rw [← hl₀]; simp only [set, hy, ite_false]
  have g12 : l₀ 12 = vsp m := by rw [← hl₀]; rfl
  have g17 : l₀ 17 = c - q := by rw [← hl₀]; rfl
  have g18 : l₀ 18 = ru m x 3 := by rw [← hl₀]; rfl
  have g22 : l₀ 22 = nb + nf + (c - q) := by rw [← hl₀]; rfl
  have g0 : l₀ 0 = a := (o 0 (by decide)).trans l0
  have g1 : l₀ 1 = lv := (o 1 (by decide)).trans l1
  have g2 : l₀ 2 = p := (o 2 (by decide)).trans l2
  have g4 : l₀ 4 = sp := (o 4 (by decide)).trans l4
  have g6 : l₀ 6 = q := (o 6 (by decide)).trans l6
  have g9 : l₀ 9 = nf := (o 9 (by decide)).trans l9
  have g10 : l₀ 10 = nb := (o 10 (by decide)).trans l10
  replace hs := hs l₀ o g12 h30 h31
  clear hl₀ l0 l1 l2 l3 l4 l6 l8 l9 l10 o e17 e18 e22
  refine wp_seq (wp_move (q := 10) (o := vsp m) (s := p) (c := nb) U₁ (fun _ _ => rfl) (by decide) g10 (Nat.le_refl _) (by omega) (by omega)
    ?_ ?_ ?_ fun m₂ l₂ U₂ _ K₂ _ v₂ => ?_)
  · intro m l K _; simp only [Exp.eval, K 12 (by decide), g12]
  · intro m l K _; simp only [Exp.eval, K 2 (by decide), g2]
  · intro m l K _; simp only [Exp.eval, K 12 (by decide), g12]; omega
  refine wp_seq (hs n (Nat.le_refl _) m₂ G l₂ U₂ K₂ _ fun m₃ G₃ l₃ gs U₃ K₃ st₃ len v₃ isg d => ?_)
  refine wp_seq (wp_move (q := 17) (o := vsp m + nb + nf) (s := p + q) (c := c - q) U₃ K₃ (by decide) g17 (by omega) (by omega) (by omega)
    ?_ ?_ ?_ fun m₄ l₄ U₄ Gr₄ K₄ st₄ v₄ => ?_)
  · intro m l K _; simp only [Exp.eval, K 12 (by decide), K 10 (by decide), K 9 (by decide), g12, g10, g9]; omega
  · intro m l K _; simp only [Exp.eval, K 2 (by decide), K 6 (by decide), g2, g6]; omega
  · intro m l K _; simp only [Exp.eval, K 12 (by decide), K 10 (by decide), K 9 (by decide), g12, g10, g9]; omega
  have ev : vec m₄ (vsp m) (nb + nf + (c - q)) = vec m p nb ++ gs ++ vec m (p + q) (c - q) := by
    rw [vec_append, vec_append, ← v₃, ← v₂, ← Nat.add_assoc, v₄]
    congr 2
    · exact vec_congr fun j hj => (st₄ _ (by omega)).trans (st₃ _ (by omega))
    · exact vec_congr fun j hj => st₄ _ (by omega)
  have K₀ : Grow m G m₄ G₃ := U₄.grow
  have is₄ : StVals m₄ (vsp m) (nb + nf + (c - q)) := fun j hj => by
    have h1 : rd m₄ .st (vsp m + j) ∈ vec m₄ (vsp m) (nb + nf + (c - q)) := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    rw [ev, List.mem_append, List.mem_append] at h1
    rcases h1 with (h1 | h1) | h1
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h1
      rw [← e]; exact K₀.is (hc i (by have := List.mem_range.mp hi; omega))
    · exact Gr₄.is (isg _ h1)
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp h1
      rw [← e, Nat.add_assoc]; exact K₀.is (hc _ (by have := List.mem_range.mp hi; omega))
  refine wp_mono (wp_right hf ha (gs := gs) (rs := vec m (p + q) (c - q)) (T := nb + nf + (c - q)) (sp := sp) hD hI hcon hlv (by omega) (fun j hj => hc j (by omega)) hsp
    (by rw [len, length_vec]) h31 side ((K₄ 0 (by decide)).trans g0) ((K₄ 1 (by decide)).trans g1)
    ((K₄ 2 (by decide)).trans g2) ((K₄ 4 (by decide)).trans g4) ((K₄ 9 (by decide)).trans (g9.trans len.symm))
    ((K₄ 10 (by decide)).trans g10) ((K₄ 12 (by decide)).trans g12) ((K₄ 17 (by decide)).trans (g17.trans (length_vec _ _ _).symm))
    ((K₄ 18 (by decide)).trans g18) ((K₄ 22 (by decide)).trans g22) U₄ ev is₄ (hD U₃.inv Gr₄ d)) ?_
  rintro m₅ l₅ ⟨G₅, S₅, d₅, o₅⟩
  exact ⟨G₅, gs, S₅, len, d₅, o₅⟩

theorem fields_ctor {v nf sp T o nb : Nat} {l₀ : Loc} (hI : Inv m G B) (hv : Is m v) (hc : nf ≤ cnt m v) (ho : R.vsp m + nb = o)
    (h31 : R.vsp m + T < 2 ^ 31) (hT : nb + nf ≤ T) (l7 : l₀ 7 = v) (l9 : l₀ 9 = nf) (l10 : l₀ 10 = nb) (l12 : l₀ 12 = R.vsp m) :
    Fields B (prog Y) n m G l₀ sp T o nf (fun _ _ gs => gs = (List.range nf).map fun i => arg m v (cnt m v - nf + i))
      (16 ≔ rcntE &7 ;; 19 ≔ L .vc &7 ;; 20 ≔ &16 ⊟ &9 ;;
        fill (&12 ⊞ &10) 9 14 15 (21 ≔ &20 ⊞ &14 ;; ifArg &16 &19 &21 15)) := by
  intro k _ m₂ G₂ l₂ U K Q hQ
  have V := hI.vals v hv
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have ec : cnt m₂ v = cnt m v := U.grow.cnt hv
  have ev : rd m₂ .vc v = rd m .vc v := U.grow.vc hv
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  have k7 : l₂ 7 = v := (K 7 (by decide)).trans l7
  have k9 : l₂ 9 = nf := (K 9 (by decide)).trans l9
  have e16 : (rcntE &7).eval m₂ l₂ = cnt m v := by
    simp only [rcntE, Exp.eval, k7]; exact ec
  rw [e16]
  have e19 : (L .vc &7).eval m₂ (set l₂ 16 (cnt m v)) = rd m .vc v := by
    simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, k7, ev]
  rw [e19]
  have e20 : (&16 ⊟ &9 : Exp).eval m₂ (set (set l₂ 16 (cnt m v)) 19 (rd m .vc v)) = cnt m v - nf := by
    simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, k9]; omega
  rw [e20]
  let J : Loc → Prop := fun l => Keeps l₀ l ∧ l 16 = cnt m v ∧ l 19 = rd m .vc v ∧ l 20 = cnt m v - nf
  have hJs : ∀ l j, J l → J (set l 14 j) := fun l j h => ⟨h.1.set (by decide), h.2⟩
  have j0 : J (set (set (set l₂ 16 (cnt m v)) 19 (rd m .vc v)) 20 (cnt m v - nf)) :=
    ⟨((K.set (by decide)).set (by decide)).set (by decide), rfl, rfl, rfl⟩
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  have ea : ∀ j < nf, arg m₂ v (cnt m v - nf + j) = arg m v (cnt m v - nf + j) := fun j hj => U.grow.argOf hv V (by omega)
  refine wp_copy (q := 9) (i := 14) (T := R.vsp m) (o := o) (c := nf) (J := J)
    (.seq (21 ≔ &20 ⊞ &14 ;; ifArg &16 &19 &21 15) (.store .st (&12 ⊞ &10 ⊞ &14) &15)) (fun j => arg m v (cnt m v - nf + j))
    (by omega) (by omega) (by decide) (by simp only [set, Nat.reduceEqDiff, ite_false]; exact k9) (hJs _ _ j0) hJs ?_
    (fun j hj => Nat.lt_trans (hI.is_lt (V.args _ (by omega)).1) (by decide)) wp_assoc ?_
  · rintro k m' l' j - q ⟨K', a16, a19, a20⟩ ei hj k9 Post hR
    refine wp_seq (wp_seq (wp_set (arg_eval (v := v) ?_ ?_ ?_ (wp_store ?_))))
    · show l' 16 = _
      rw [a16, ← ec, R.cnt, R.cnt, q .vh (by decide)]
    · show l' 19 = _
      rw [a19, ← ev, q .vc (by decide)]
    · rw [q .vc (by decide), ev]
      simp only [set, ite_true, Exp.eval, a20, ei]; omega
    · have e1 : (cnt m v - nf + j) % 2 ^ 64 = cnt m v - nf + j := by omega
      have e2 : ((R.vsp m + nb) % 2 ^ 64 + j) % 2 ^ 64 = o + j := by omega
      have e3 : arg m' v (cnt m v - nf + j) = arg m v (cnt m v - nf + j) :=
        (arg_congr (q _ (by decide) _) (q _ (by decide) _) (q _ (by decide)) _).trans (ea j hj)
      have k10 : l' 10 = nb := (K' 10 (by decide)).trans l10
      have k12 : l' 12 = R.vsp m := (K' 12 (by decide)).trans l12
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, a20, ei, e1, k10, k12, e2, e3]
      exact hR _ ⟨(K'.set (by decide)).set (by decide), a16, a19, a20⟩ ei k9
  · intro m₃ l₃ J₃ _ q₃ st₃ new₃
    obtain ⟨U₃, g⟩ := U.cells q₃ fun a h => st₃ a (by omega)
    refine hQ m₃ G₂ l₃ _ U₃ J₃.1 st₃ ?_ (List.map_congr_left fun j hj => new₃ j (List.mem_range.mp hj)) ?_ rfl
    · rw [List.length_map, List.length_range]
    · rintro g' h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact U₃.grow.is (V.args _ (by have := List.mem_range.mp hj; omega)).1

structure ProjOf (S : Name) (v : Nat) (m : Mem) (G : Ghost) (g i : Nat) : Prop where
  of : Is m v
  is : Is m g
  kind : kind m g = 10
  name : G.name (rd m .va g) = some S
  field : rd m .vb g = i
  str : rd m .vc g = v

theorem ProjOf.grow {S : Name} {v g i : Nat} (K : Grow m G m' G') (h : ProjOf S v m G g i) : ProjOf S v m' G' g i :=
  ⟨K.is h.of, K.is h.is, (K.kind h.is).trans h.kind, by rw [K.va h.is]; exact K.ghost.name h.name,
    (K.vb h.is).trans h.field, (K.vc h.is).trans h.str⟩

def FieldOf (S : Name) (v : Nat) (m : Mem) (G : Ghost) (g i : Nat) : Prop := v = 1 ∧ g = 1 ∨ ProjOf S v m G g i

theorem FieldOf.grow {S : Name} {v g i : Nat} (K : Grow m G m' G') (h : FieldOf S v m G g i) : FieldOf S v m' G' g i :=
  h.imp id (.grow K)

def Projs (S : Name) (v : Nat) (m : Mem) (G : Ghost) (gs : List Nat) : Prop :=
  Is m v ∧ ∀ i (h : i < gs.length), FieldOf S v m G gs[i] i

theorem fields_eta (hi : ∀ j < n, InternSpec B (prog Y) j) {v nf sp T o nb tag : Nat} {S : Name} {l₀ : Loc}
    (hI : Inv m G B) (hv : Is m v) (hS : G.name (tag / 4) = some S) (ht : tag < 2 ^ 32) (ho : vsp m + nb = o)
    (h30 : nf < 2 ^ 30) (h31 : vsp m + T < 2 ^ 31) (hT : nb + nf ≤ T) (l7 : l₀ 7 = v) (l9 : l₀ 9 = nf) (l10 : l₀ 10 = nb)
    (l11 : l₀ 11 = tag) (l12 : l₀ 12 = vsp m) :
    Fields B (prog Y) n m G l₀ sp T o nf (Projs S v) (fill (&12 ⊞ &10) 9 14 15 (.ite (&7 ≐ #1) (15 ≔ #1) (.store .st (&12 ⊞ &10 ⊞ &14) &7 ;;
      .call 15 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ .low 16 (L .vh &7), .shr 2 &11, &14, &12 ⊞ &10 ⊞ &14, #1]))) := by
  intro k hk m₂ G₂ l₂ U K Q hQ
  have hv31 := hI.is_lt hv
  refine wp_seq (wp_set (wp_loop (fun m' l' => ∃ i G', l' 14 = i ∧ i ≤ nf ∧ Up m G B m' G' sp T ∧ Keeps l₀ l' ∧
    (∀ a < o, rd m' .st a = rd m₂ .st a) ∧ ∀ j < i, FieldOf S v m' G' (rd m' .st (o + j)) j) ?_ ?_ ?_))
  · exact ⟨0, G₂, rfl, Nat.zero_le _, U, K.set (by decide), fun _ _ => rfl, fun j h => absurd h (Nat.not_lt_zero j)⟩
  · rintro k' hk' m' l' ⟨i, G', ei, hi', U', K', st', pr⟩ hc
    have k9 : l' 9 = nf := (K' 9 (by decide)).trans l9
    have hlt : i < nf := by simpa only [Cnd.holds, Exp.eval, ei, k9] using hc
    have k7 : l' 7 = v := (K' 7 (by decide)).trans l7
    have k10 : l' 10 = nb := (K' 10 (by decide)).trans l10
    have k11 : l' 11 = tag := (K' 11 (by decide)).trans l11
    have k12 : l' 12 = vsp m := (K' 12 (by decide)).trans l12
    have eo : ((vsp m + nb) % 2 ^ 64 + i) % 2 ^ 64 = o + i := by omega
    have eo' : (&12 ⊞ &10 ⊞ &14 : Exp).eval m' l' = o + i := by simp only [Exp.eval, k10, k12, ei, eo]
    refine wp_seq (wp_ite (fun h1 => wp_set ?_) fun _ => wp_seq (wp_store ?_))
    · have v1 : v = 1 := k7.symm.trans h1
      have eo₁ : (&12 ⊞ &10 ⊞ &14 : Exp).eval m' (set l' 15 1) = o + i := by
        simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, k10, k12, ei, eo]
      refine wp_seq (wp_store (wp_set ?_))
      rw [show (#1 : Exp).eval m' l' = 1 from rfl, eo₁, show (&15 : Exp).eval m' (set l' 15 1) = 1 from rfl]
      obtain ⟨U₅, g₅⟩ := U'.cells (m'' := wr m' .st (o + i) 1) (fun c h j => rd_wr_col h ..)
        fun a h => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)]
      have low₅ : ∀ a < o + i, rd (wr m' .st (o + i) 1) .st a = rd m' .st a := fun a h => by
        rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)]
      refine ⟨i + 1, G', ?_, hlt, U₅, (K'.set (by decide)).set (by decide), fun a h => (low₅ a (by omega)).trans (st' a h), fun j hj => ?_⟩
      · simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, ei]; omega
      · by_cases h : j = i
        · subst h; exact .inl ⟨v1, (rd_wr_same ..).trans (by decide)⟩
        · rw [low₅ _ (by omega)]; exact (pr j (by omega)).grow g₅
    rw [eo', show (&7 : Exp).eval m' l' = v from k7]
    obtain ⟨U₃, g₃⟩ := U'.cells (m'' := wr m' .st (o + i) v) (fun c h j => rd_wr_col h ..)
      fun a h => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)]
    have old : ∀ a < 2 ^ 32, a ≠ o + i → rd (wr m' .st (o + i) v) .st a = rd m' .st a := fun a h h' => by
      rw [rd_wr, ite_eq_right (by rintro ⟨-, h''⟩; omega)]
    have new : rd (wr m' .st (o + i) v) .st (o + i) = v := by rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans hv31 (by decide))
    generalize wr m' .st (o + i) v = m₃ at *
    have v₃ : Is m₃ v := U₃.grow.is hv
    have hb : bnd m₃ v < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have eh : ((10 * 2 ^ 28 + 2 ^ 16) + rd m₃ .vh v % 2 ^ 16) % 2 ^ 64 = 10 * 2 ^ 28 + 2 ^ 16 + bnd m₃ v := by
      rw [show rd m₃ .vh v % 2 ^ 16 = bnd m₃ v from rfl]; omega
    refine call_of (R := fun m₄ r => ∃ G₄, (∀ F, Step m₃ G' B m₄ G₄ F) ∧ ProjOf S v m₄ G₄ r i) (fun j hj => ?_) ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, k7, k10, k11, k12, ei, eo, eh, show 2 ^ 2 = 4 from rfl]
      refine wp_mono (hi j (by omega) m₃ G' _ (tag / 4) i (o + i) 1 U₃.inv (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun j hj => ?_) fun m' g K a1 a2 a3 a4 a5 a6 => ?_) ?_
      · obtain rfl : j = 0 := by omega
        rw [Nat.add_zero, new]; exact v₃
      · have ec : rd m' .vc g = v := by
          have := a6 0 (by decide)
          rwa [arg, ite_eq_left a2, Nat.add_zero, new] at this
        refine .proj (S := S) (by omega) (by rw [a3]; exact U₃.grow.ghost.name hS) (ec ▸ K.is v₃) ?_
        rw [ec, K.bnd v₃]; omega
      · rintro m₄ l₄ ⟨G₄, S₄, b1, b2, b3, b4, b5, b6, -⟩
        refine ⟨G₄, S₄, (S₄ 0).grow.is v₃, b1, by omega, by rw [b4]; exact (S₄ 0).grow.ghost.name (U₃.grow.ghost.name hS), b5, ?_⟩
        have := b6 0 (by decide)
        rwa [arg, ite_eq_left b3, Nat.add_zero, new] at this
    rintro m₄ r ⟨G₄, S₄, ir⟩
    have U₄ := U₃.step (S₄ sp)
    have r31 := U₄.inv.is_lt ir.is
    have K₄ : Keeps l₀ (set l' 15 r) := K'.set (by decide)
    have eo₄ : (&12 ⊞ &10 ⊞ &14 : Exp).eval m₄ (set l' 15 r) = o + i := by
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, k10, k12, ei, eo]
    refine wp_seq (wp_store (wp_set ?_))
    rw [eo₄, show (&15 : Exp).eval m₄ (set l' 15 r) = r from rfl]
    obtain ⟨U₅, g₅⟩ := U₄.cells (m'' := wr m₄ .st (o + i) r) (fun c h j => rd_wr_col h ..)
      fun a h => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)]
    have old₅ : ∀ a < 2 ^ 32, a ≠ o + i → rd (wr m₄ .st (o + i) r) .st a = rd m₄ .st a := fun a h h' => by
      rw [rd_wr, ite_eq_right (by rintro ⟨-, h''⟩; omega)]
    have new₅ : rd (wr m₄ .st (o + i) r) .st (o + i) = r := by rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans r31 (by decide))
    have low₅ : ∀ a < o + i, rd (wr m₄ .st (o + i) r) .st a = rd m' .st a := fun a h => by
      rw [old₅ a (by omega) (by omega), (S₄ 0).st a (by rw [U₃.vsp]; omega), old a (by omega) (by omega)]
    refine ⟨i + 1, G₄, ?_, hlt, U₅, K₄.set (by decide), fun a h => (low₅ a (by omega)).trans (st' a h), fun j hj => ?_⟩
    · simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, ei]; omega
    · by_cases h : j = i
      · subst h; rw [new₅]; exact .inr (ir.grow g₅)
      · rw [low₅ _ (by omega)]; exact (pr j (by omega)).grow ((g₃.trans (S₄ 0).grow).trans g₅)
  · rintro m' l' ⟨i, G', ei, hi', U', K', st', pr⟩ hc
    have k9 : l' 9 = nf := (K' 9 (by decide)).trans l9
    obtain rfl : i = nf := by simp only [Cnd.holds, Exp.eval, ei, k9] at hc; omega
    refine hQ m' G' l' _ U' K' st' (length_vec _ _ _) rfl (fun g h => ?_) ⟨U'.grow.is hv, fun j h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact (pr j (List.mem_range.mp hj)).elim (fun h => h.2 ▸ ⟨by decide, U'.inv.blank.1⟩) (·.is)
    · rw [vec_get]; exact pr j (by simpa only [length_vec] using h)

end Soulgem.R
