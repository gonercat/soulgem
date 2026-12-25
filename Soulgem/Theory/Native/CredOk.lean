module

public import Soulgem.Theory.Native.Cond
public import Soulgem.Theory.Native.CredProg
public import Soulgem.Theory.Native.ConvOk
public import Soulgem.Checker.Recursors.FormOk

/-! The conditional reduction gives a value of every tree of the first one. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

def OkIf (X : Prop) (B : Blocks Φ) (m : Mem) (G : Ghost) (v r : Nat) : Prop := Is m r ∧ (X → Ok (B := B) m G (Of m G v) r)

section
omit [Tabs B]
variable {X : Prop} {v r z : Nat}

theorem OkIf.of (h : Ok (B := B) m G (Of m G v) r) : OkIf X B m G v r := ⟨h.1, fun _ => h⟩

theorem OkIf.self (h : Is m v) : OkIf X B m G v v := .of (.self h)

theorem OkIf.step (h : OkIf X B m G v r) (K : Grow m G m' G') (V : Vals m G) (hv : Is m v) : OkIf X B m' G' v r :=
  ⟨K.is h.1, fun x => (h.2 x).fwd K V fun _ _ h => h.back K V hv⟩

end

theorem OkIf.via {X : Prop} {v r z : Nat} (h : OkIf X B m G v r) (hI : Inv m G B) (hv : Is m v) (K : Grow m G m' G') (h' : OkIf X B m' G' r z) :
    OkIf X B m' G' v z := ⟨h'.1, fun x => (h.2 x).via hI hv K (h'.2 x)⟩

def Conds (X : Prop) (m : Mem) (G : Ghost) (B : Blocks Φ) (q c : Nat) : Prop := q + 4 * c ≤ vsp m ∧ ∀ i < c,
  (Is m (rd m .st (q + 4 * i + 1)) ∧ Is m (rd m .st (q + 4 * i + 2)) ∧ Is m (rd m .st (q + 4 * i + 3))) ∧
  (X → Cond m G B (rd m .st (q + 4 * i)) (rd m .st (q + 4 * i + 1)) (rd m .st (q + 4 * i + 2)) (rd m .st (q + 4 * i + 3)))

theorem Conds.step {X : Prop} {q c F : Nat} (h : Conds X m G B q c) (hI : Inv m G B) (S : Step m G B m' G' F) : Conds X m' G' B q c := by
  refine ⟨by rw [S.vsp]; exact h.1, fun i hi => ?_⟩
  have := h.1
  rw [S.st _ (by omega), S.st _ (by omega), S.st _ (by omega), S.st _ (by omega)]
  exact ⟨(h.2 i hi).1.imp S.grow.is (.imp S.grow.is S.grow.is), fun x => ((h.2 i hi).2 x).fwd hI.vals S.grow⟩

def CredSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ X m G v q c sp, Inv m G B → Is m v → Conds X m G B q c →
  sp ≤ border → Runs P n .cred [v, q, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧ OkIf X B m' G' v r

omit [Tabs B] in
theorem cond_ok (V : Vals m G) {v a b o : Nat} (hv : Is m v) (hk : kind m v = 8) (h2 : cnt m v = 2) (hb : rd m .vb v = 0)
    (h : Cond m G B (rd m .va v) a b o) (hx : EqV m G B (arg m v 0) a) (hy : EqV m G B (arg m v 1) b) :
    Ok (B := B) m G (Of m G v) o := by
  refine ⟨h.2.2.1, fun W s hs hg => ?_⟩
  have X := V v hv
  cases hs with
  | @capp _ c us as h3 h4 h5 h6 =>
    obtain ⟨-, -, -, c', out, h7, -⟩ := id h
    rw [hb] at h4
    cases h7.symm.trans h4
    obtain ⟨s, t, rfl⟩ : ∃ s t, as = [s, t] := by
      match as, h5.trans h2 with
      | [s, t], _ => exact ⟨s, t, rfl⟩
    exact h.red V h4 (X.args 0 (by omega)).1 (X.args 1 (by omega)).1 hx hy (h6 0 (by simp)) (h6 1 (by simp)) hg
  | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega

theorem wp_tests {X : Prop} (hn : ∀ j < n, ConvSpec B (prog Y) j) (he : ∀ j < n, RedSameSpec B (prog Y) j) {v q c sp : Nat} {l : Loc} (hI : Inv m G B) (hv : Is m v)
    (hC : Conds X m G B q c) (hsp : sp ≤ border) (hk : kind m v = 8) (h2 : cnt m v = 2) (hb : rd m .vb v = 0) (l0 : l 0 = v) (l1 : l 1 = q)
    (l2 : l 2 = c) (l3 : l 3 = sp) (l4 : l 4 = 0) :
    wp (prog Y) (fun _ => True) n credP.tests (fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 0 = v ∧ l' 1 = q ∧ l' 2 = c ∧ l' 3 = sp ∧
      (l' 4 ≠ 0 → OkIf X B m' G' v (l' 4))) m l := by
  have V := hI.vals v hv
  have hvsp := hI.vsp
  have hC1 := hC.1
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  have a0 : (L .av &9).eval m (set l 9 (rd m .vc v)) = arg m v 0 := by
    simp only [Exp.eval, set, ite_true, arg, h2]; rfl
  have a1 : (L .av (&9 ⊞ #1)).eval m (set (set l 9 (rd m .vc v)) 7 (arg m v 0)) = arg m v 1 := by
    simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, arg, h2]
    rw [Nat.mod_eq_of_lt (by omega)]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  rw [show (L .vc &0).eval m l = rd m .vc v by simp only [Exp.eval, l0], a0, a1]
  refine wp_loop (fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 0 = v ∧ l' 1 = q ∧ l' 2 = c ∧ l' 3 = sp ∧ l' 7 = arg m v 0 ∧ l' 8 = arg m v 1 ∧
    (l' 4 ≠ 0 → OkIf X B m' G' v (l' 4))) ?_ ?_ ?_
  · exact ⟨G, .refl hI _, l0, l1, l2, l3, rfl, rfl, fun h => absurd l4 h⟩
  · rintro k hk' m₁ l₁ ⟨G₁, S₁, g0, g1, g2, g3, g7, g8, g4⟩ hlt
    have hlt : l₁ 5 < c := by simpa only [Cnd.holds, Exp.eval, g2] using hlt
    have e6 : (&1 ⊞ .shl 2 &5 : Exp).eval m₁ l₁ = q + 4 * l₁ 5 := by simp only [Exp.eval, g1]; omega
    refine wp_seq (wp_set (wp_seq ?_))
    rw [e6]
    refine wp_mono (Q' := fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 0 = v ∧ l' 1 = q ∧ l' 2 = c ∧ l' 3 = sp ∧ l' 7 = arg m v 0 ∧
      l' 8 = arg m v 1 ∧ (l' 4 ≠ 0 → OkIf X B m' G' v (l' 4))) (wp_when (fun ⟨_, h1⟩ => ?_)
        fun _ => ⟨G₁, S₁, g0, g1, g2, g3, g7, g8, g4⟩) fun m' l' ⟨G', h1, h2, h3, h4, h5, h6, h7, h8⟩ => wp_set ⟨G', h1, h2, h3, h4, h5, h6, h7, h8⟩
    have h1 : rd m₁ .st (q + 4 * l₁ 5) = rd m₁ .va v := by
      simpa only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, g0] using h1
    generalize hl : set l₁ 6 (q + 4 * l₁ 5) = l₂
    have b : ∀ y, y ≠ 6 → l₂ y = l₁ y := fun y h => by rw [← hl, set, ite_eq_right h]
    have b6 : l₂ 6 = q + 4 * l₁ 5 := by rw [← hl]; rfl
    generalize hi : l₁ 5 = i at *
    have st : ∀ j < 4, ∀ {m' : Mem} {G' : Ghost} {l' : Loc}, Step m G B m' G' sp → l' 6 = q + 4 * i →
        (L .st (&6 ⊞ #j)).eval m' l' = rd m .st (q + 4 * i + j) := fun j hj m' G' l' S h => by
      simp only [Exp.eval, h]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact S.st _ (by omega)
    refine wp_seq (wp_same (fun j hj => hn j (by omega)) (fun j hj => he j (by omega)) S₁.inv (by decide) (by decide) (by decide) rfl fun m₂ G₂ l₃ z₁ T₂ c₃ c10 e₁ => ?_)
    have S₂ := S₁.trans (T₂.mono hsp) (Nat.le_refl _)
    refine wp_seq (wp_same (fun j hj => hn j (by omega)) (fun j hj => he j (by omega)) S₂.inv (by decide) (by decide) (by decide) rfl fun m₃ G₃ l₄ z₂ T₃ c₄ c11 e₂ => ?_)
    have S₃ := S₂.trans (T₃.mono hsp) (Nat.le_refl _)
    have d : ∀ y {x : Nat}, y ∉ [6, 10, 11, 13, 14] → l₁ y = x → l₄ y = x := fun y x h e => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact ((c₄ y h.2.2.1 h.2.2.2.1 h.2.2.2.2).trans ((c₃ y h.2.1 h.2.2.2.1 h.2.2.2.2).trans (b y h.1))).trans e
    refine wp_when (fun ⟨h3, h4⟩ => wp_set ⟨G₃, S₃, d 0 (by decide) g0, d 1 (by decide) g1, d 2 (by decide) g2, d 3 (by decide) g3, d 7 (by decide) g7,
      d 8 (by decide) g8, fun _ => ?_⟩) fun _ => ⟨G₃, S₃, d 0 (by decide) g0, d 1 (by decide) g1, d 2 (by decide) g2, d 3 (by decide) g3, d 7 (by decide) g7,
      d 8 (by decide) g8, by
        rw [d 4 (by decide) rfl]; exact fun h => (g4 h).step (T₂.grow.trans T₃.grow) S₁.inv.vals (S₁.grow.is hv)⟩
    have z1 : z₁ ≠ 0 := fun h => h3 ((c₄ 10 (by decide) (by decide) (by decide)).trans (c10.trans h))
    have z2 : z₂ ≠ 0 := fun h => h4 (c11.trans h)
    have j6 : l₃ 6 = q + 4 * i := (c₃ 6 (by decide) (by decide) (by decide)).trans b6
    have i6 : l₄ 6 = q + 4 * i := (c₄ 6 (by decide) (by decide) (by decide)).trans j6
    simp only [set, ite_true]
    rw [st 3 (by decide) S₃ i6]
    replace e₁ := e₁ z1
    replace e₂ := e₂ z2
    rw [st 1 (by decide) S₁ b6, show (&7 : Exp).eval m₁ l₂ = arg m v 0 from (b 7 (by decide)).trans g7] at e₁
    rw [st 2 (by decide) S₂ j6, show (&8 : Exp).eval m₂ l₃ = arg m v 1 from (c₃ 8 (by decide) (by decide) (by decide)).trans ((b 8 (by decide)).trans g8)] at e₂
    have K := S₃.grow
    have hv₃ := K.is hv
    have hm := (hC.step hI S₃).2 i hlt
    rw [S₃.st _ (by omega), S₃.st _ (by omega), S₃.st _ (by omega), S₃.st _ (by omega)] at hm
    have h1 : rd m .st (q + 4 * i) = rd m₃ .va v := by
      rw [← S₁.st _ (by omega), h1, S₁.grow.va hv, K.va hv]
    rw [h1] at hm
    refine ⟨hm.1.2.2, fun x => cond_ok S₃.inv.vals hv₃ ((K.kind hv).trans hk) ((K.cnt hv).trans h2) ((K.vb hv).trans hb) (hm.2 x) ?_ ?_⟩
    · rw [K.argOf hv V (by omega)]; exact e₁.2.2.fwd T₃.grow S₂.inv.vals e₁.1 e₁.2.1
    · rw [K.argOf hv V (by omega)]; exact e₂.2.2
  · rintro m₁ l₁ ⟨G₁, S₁, g0, g1, g2, g3, -, -, g4⟩ _
    exact ⟨G₁, S₁, g0, g1, g2, g3, g4⟩

def Ends (X : Prop) (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (v sp : Nat) (m' : Mem) (l' : Loc) : Prop :=
  ∃ G', Step m G B m' G' sp ∧ OkIf X B m' G' v (l' 0)

theorem wp_again {X : Prop} (hr : ∀ j < n, CredSpec B (prog Y) j) {v u q c sp x : Nat} {l : Loc} (hI : Inv m G B) (hv : Is m v)
    (S : Step m G B m' G' sp) (o : OkIf X B m' G' v u) (hC : Conds X m' G' B q c) (hsp : sp ≤ border)
    (lx : l x = u) (l1 : l 1 = q) (l2 : l 2 = c) (l3 : l 3 = sp) :
    wp (prog Y) (fun _ => True) n (.call 0 .cred [&x, &1, &2, &3]) (Ends X B m G v sp) m' l := by
  refine call_of (R := fun m₂ r => ∃ G₂, Step m' G' B m₂ G₂ sp ∧ OkIf X B m₂ G₂ u r) (fun j hj => ?_) ?_
  · simp only [List.map_cons, List.map_nil, Exp.eval, lx, l1, l2, l3]
    exact hr j hj X m' G' u q c sp S.inv o.1 hC hsp
  · rintro m₂ r ⟨G₂, S₂, o₂⟩
    exact ⟨G₂, S.trans S₂ (Nat.le_refl _), o.via S.inv (S.grow.is hv) S₂.grow o₂⟩

theorem wp_spreadP {v sp : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (hv : Is m v) (l9 : l 9 = rd m .vc v) (l10 : l 10 = cnt m v)
    (hQ : ∀ m₂ l₂, R.vsp m + cnt m v < 2 ^ 31 → Up m G B m₂ G sp (cnt m v) → (∀ y ∉ [12, 14, 15, 16, 19, 20, 21], l₂ y = l y) → l₂ 12 = R.vsp m →
      Spread m v m₂ (R.vsp m) → Q m₂ l₂) : wp (prog Y) (fun _ => True) n spreadP Q m l := by
  have hvsp := hI.vsp
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_seq (wp_need fun h31 => wp_seq (wp_store ?_))))
  have e : (R.vsp m + cnt m v) % 2 ^ 64 = R.vsp m + cnt m v := by omega
  simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l10] at h31 ⊢
  rw [show rd m .gl 3 = R.vsp m from rfl, e] at h31 ⊢
  have U := up_start (F := sp) hI h31
  have b : ∀ y, y ≠ 12 → set l 12 (R.vsp m) y = l y := fun y h => by rw [set, ite_eq_right h]
  exact wp_spread (l₀ := set l 12 (R.vsp m)) (q := 10) (k := 10) (a := 9) (b := 12) (i := 14) hI U hv (Nat.le_refl _) (by omega) (fun _ _ => rfl) (by decide) (by decide)
    ((b 10 (by decide)).trans l10) ((b 10 (by decide)).trans l10) ((b 9 (by decide)).trans l9) rfl fun m₂ l₂ U₂ K new =>
      hQ m₂ l₂ h31 U₂ (fun y hy => (K y fun h => hy (.tail _ h)).trans (b y fun h => hy (h ▸ .head _))) (K 12 (by decide)) new

theorem wp_rebuild {X : Prop} (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, 3, sp]) False)
    (hm : ∀ j < n, ConSpec B (prog Y) j .mkcapp False) (hr : ∀ j < n, CredSpec B (prog Y) j) {v u k q c sp : Nat} {l : Loc}
    (hI : Inv m G B) (hv : Is m v) (hk : kind m v = 8) (hC : Conds X m G B q c) (hsp : sp ≤ border) (hlt : k < cnt m v)
    (o : OkIf X B m G (arg m v k) u) (l0 : l 0 = v) (l1 : l 1 = q) (l2 : l 2 = c) (l3 : l 3 = sp) (l8 : l 8 = u)
    (l9 : l 9 = rd m .vc v) (l10 : l 10 = cnt m v) (l11 : l 11 = k) :
    wp (prog Y) (fun _ => True) n credP.rebuild (Ends X B m G v sp) m l := by
  have V := hI.vals v hv
  have hvsp := hI.vsp
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  obtain ⟨nm, us, hcon⟩ : ∃ nm us, G.con (rd m .va v) (rd m .vb v) = some (nm, us) := by
    cases V.shape with
    | @capp x _ h => exact ⟨x.1, x.2, h⟩
    | _ => omega
  refine wp_seq (wp_spreadP (sp := sp) hI hv l9 l10 fun m₂ l₂ h31 U b b12 new₂ => ?_)
  replace b : ∀ y ∉ [14, 15, 16, 19, 20, 21], y ≠ 12 → l₂ y = l y := fun y h h' => b y (by simp_all)
  have ek : (&12 ⊞ &11 : Exp).eval m₂ l₂ = vsp m + k := by
    simp only [Exp.eval, b12, b 11 (by decide) (by decide), l11]; omega
  refine wp_seq (wp_store ?_)
  rw [ek, show (&8 : Exp).eval m₂ l₂ = u from (b 8 (by decide) (by decide)).trans l8]
  have u32 : u < 2 ^ 32 := Nat.lt_trans (hI.is_lt o.1) (by decide)
  have new₃ : ∀ j < cnt m v, rd (wr m₂ .st (vsp m + k) u) .st (vsp m + j) = if j = k then u else arg m v j := fun j hj => by
    rw [rd_wr]
    by_cases h : j = k
    · subst h; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]; exact Nat.mod_eq_of_lt u32
    · rw [ite_eq_right (by rintro ⟨-, h'⟩; omega), ite_eq_right h]; exact new₂ j hj
  obtain ⟨U₃, -⟩ := U.cells (m'' := wr m₂ .st (vsp m + k) u) (fun c h i => rd_wr_col h ..)
    (fun a ha => by rw [rd_wr, ite_eq_right (by rintro ⟨-, h'⟩; omega)])
  clear new₂ U
  generalize wr m₂ .st (vsp m + k) u = m₃ at *
  have K₃ := U₃.grow
  have cells : ∀ j < cnt m v, Is m₃ (rd m₃ .st (vsp m + j)) := fun j hj => by
    rw [new₃ j hj]; split
    · exact K₃.is o.1
    · exact K₃.is (V.args j hj).1
  refine wp_seq (call_of (R := fun m' r => ∃ G', (∀ F, StepBut B m₃ G (vsp m) (cnt m v) m' G' F) ∧
      Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m₃ (vsp m) (cnt m v))) r) (fun j hj => ?_) ?_)
  · have e0 : (&0 : Exp).eval m₃ l₂ = v := (b 0 (by decide) (by decide)).trans l0
    simp only [List.map_cons, List.map_nil, Exp.eval, b12, b 10 (by decide) (by decide), l10, b 0 (by decide) (by decide), l0,
      K₃.va hv, K₃.vb hv]
    exact wp_mono (hm j hj m₃ G _ _ (vsp m) (cnt m v) nm us U₃.inv (K₃.ghost.con hcon) (rd_lt m .va v) (rd_lt m .vb v)
      (by omega) (.inl (by rw [U₃.vsp])) fun j hj => .inl (cells j hj)) fun m' l' ⟨G', S, h⟩ =>
        ⟨G', S, (h.resolve_left fun h => h.2.1).2⟩
  rintro m₄ r ⟨G₄, S₄, o₄⟩
  refine wp_seq (wp_store ?_)
  obtain ⟨S₅, K₅⟩ := (U₃.but (S₄ sp) (Nat.le_refl _)).end hI
  rw [show (&12 : Exp).eval m₄ (set l₂ 4 r) = vsp m from b12]
  have K₄ := (S₄ sp).grow
  have I₄ := (S₄ sp).inv
  have o₅ : OkIf X B (wr m₄ .gl 3 (vsp m)) G₄ v r := by
    refine ⟨K₅.is o₄.1, fun x => ?_⟩
    refine Ok.red (S := Ap m₄ G₄ (fun _ f => f = .const nm us) (vec m₃ (vsp m) (cnt m v)))
      (o₄.fwd K₅ I₄.vals fun _ _ h => h) fun W s hs hg => ?_
    have K₆ := (K₃.trans K₄).trans K₅
    have hk' := K₆.kind hv
    cases hs with
    | @capp _ c' us' as h1 h2 h3 h4 =>
      rw [K₆.va hv, K₆.vb hv, K₆.ghost.con hcon] at h2
      cases h2
      rw [K₆.cnt hv] at h3
      have f : ∀ j (hj : j < as.length), Fill m G W (arg m v j) as[j] := fun j hj => by
        have := h4 j hj
        rw [K₆.argOf hv V (h3 ▸ hj)] at this
        exact this.back K₆ hI.vals (V.args j (h3 ▸ hj)).1
      have hk : k < as.length := h3 ▸ hlt
      obtain ⟨t, ft, rt⟩ := (o.2 x).2 W _ (f k hk) (World.Good.args hg _ (List.getElem_mem hk))
      refine ⟨(Tree.const nm us).apps (as.set k t), ⟨_, _, rfl, ?_, rfl⟩, red_apps (.refl _) ?_⟩
      · refine List.forall₂_iff_get.mpr ⟨by rw [length_vec, List.length_set, h3], fun j h5 h6 => ?_⟩
        have hj : j < cnt m v := by rwa [length_vec] at h5
        simp only [List.get_eq_getElem, vec_get, List.getElem_set, new₃ j hj]
        by_cases h : j = k
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact ⟨ft.closed, .inr (ft.fwd (K₃.trans K₄) hI.vals o.1)⟩
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
          exact ⟨(f j (h3 ▸ hj)).closed, .inr ((f j (h3 ▸ hj)).fwd (K₃.trans K₄) hI.vals (V.args j hj).1)⟩
      · refine List.forall₂_iff_get.mpr ⟨by rw [List.length_set], fun j h5 h6 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_set]
        by_cases h : k = j
        · subst h; rw [ite_eq_left rfl]; exact rt
        · rw [ite_eq_right h]; exact .refl _
    | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega
  clear o₄ K₅
  show wp _ _ _ _ _ (wr m₄ .gl 3 (vsp m)) _
  generalize wr m₄ .gl 3 (vsp m) = m₅ at *
  refine wp_seq (call_of (R := fun m' z => ∃ G', Step m₅ G₄ B m' G' sp ∧ (z ≠ 0 → Ok (B := B) m' G' (Of m' G' r) z)) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, b 3 (by decide) (by decide), l3]
    exact wp_mono (hc j hj m₅ G₄ r sp S₅.inv o₅.1 trivial (Nat.le_trans hsp (by decide))) fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hz => (h (.inr hz)).1⟩
  rintro m₆ z ⟨G₆, S₆, o₆⟩
  refine wp_ite (fun _ => wp_set ⟨G₆, S₅.trans S₆ (Nat.le_refl _), ?_⟩) fun hz => ?_
  · exact o₅.step S₆.grow S₅.inv.vals (S₅.grow.is hv)
  · have S₇ := S₅.trans S₆ (Nat.le_refl _)
    exact wp_again hr hI hv S₇ (o₅.via S₅.inv (S₅.grow.is hv) S₆.grow (.of (o₆ hz))) (hC.step hI S₇) hsp rfl
      ((b 1 (by decide) (by decide)).trans l1) ((b 2 (by decide) (by decide)).trans l2) ((b 3 (by decide) (by decide)).trans l3)

theorem wp_major {X : Prop} (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, 3, sp]) False)
    (hm : ∀ j < n, ConSpec B (prog Y) j .mkcapp False) (hr : ∀ j < n, CredSpec B (prog Y) j) {v q c sp : Nat} {l : Loc}
    (hI : Inv m G B) (hv : Is m v) (hC : Conds X m G B q c) (hsp : sp ≤ border)
    (l0 : l 0 = v) (l1 : l 1 = q) (l2 : l 2 = c) (l3 : l 3 = sp) :
    wp (prog Y) (fun _ => True) n credP.major (Ends X B m G v sp) m l := by
  have V := hI.vals v hv
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  have self : ∀ {l' : Loc}, l' 0 = v → Ends X B m G v sp m l' := fun h => ⟨G, .refl hI _, by rw [h]; exact .self hv⟩
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ ∃ p < 2 ^ 32, l' = set l 5 p) (wp_when (fun _ => wp_set ⟨rfl, 1, by decide, set_set ..⟩)
    fun _ => ⟨rfl, _, rd_lt m .rr _, rfl⟩) ?_)))
  rintro m' _ ⟨e, p, p32, rfl⟩
  rw [e]; clear e m'
  refine wp_when (fun ⟨h8, h5, hle⟩ => ?_) fun _ => self l0
  have h8 : kind m v = 8 := by
    simp only [Cnd.holds, rkindE, Exp.eval, set, Nat.reduceEqDiff, ite_false, l0] at h8; exact h8
  have h5 : p ≠ 0 := h5
  have hle : p ≤ cnt m v := by
    have : ¬ cnt m v < p := by
      simp only [Cnd.holds, rcntE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0] at hle; exact hle
    omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (arg_eval (v := v) ?_ ?_ ?_ ?_)))))))
  · simp only [rcntE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0]; rfl
  · simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0]
  · simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false]; omega
  have e11 : (p + 2 ^ 64 - 1) % 2 ^ 64 = p - 1 := by omega
  simp only [rcntE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0, e11]
  have hlt : p - 1 < cnt m v := by omega
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ OkIf X B m' G' (arg m v (p - 1)) r) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l1, l2, l3]
    exact hr j hj X m G _ q c sp hI (V.args _ hlt).1 hC hsp
  rintro m₁ u ⟨G₁, S₁, o₁⟩
  have K := S₁.grow
  refine wp_when (fun _ => ?_) fun _ => ⟨G₁, S₁, ?_⟩
  · refine wp_mono (wp_rebuild hc hm hr (v := v) (u := u) (k := p - 1) S₁.inv (K.is hv) ((K.kind hv).trans h8) (hC.step hI S₁) hsp
      (by rw [K.cnt hv]; exact hlt) (by rw [K.argOf hv V hlt]; exact o₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun m' l' ⟨G', S, o⟩ =>
        ⟨G', S₁.trans S (Nat.le_refl _), o⟩
    all_goals simp only [set, Nat.reduceEqDiff, ite_true, ite_false, l0, l1, l2, l3, K.vc hv, K.cnt hv]
    rfl
  · simp only [set, Nat.reduceEqDiff, ite_false, l0]; exact .self (K.is hv)

theorem wp_head {X : Prop} (ha : ∀ j < n, ApplySpec B (prog Y) j) (hr : ∀ j < n, CredSpec B (prog Y) j) {v q c sp : Nat} {l : Loc}
    (hI : Inv m G B) (hv : Is m v) (hk : kind m v = 9) (hC : Conds X m G B q c) (hsp : sp ≤ border)
    (l0 : l 0 = v) (l1 : l 1 = q) (l2 : l 2 = c) (l3 : l 3 = sp) :
    wp (prog Y) (fun _ => True) n credP.head (Ends X B m G v sp) m l := by
  have V := hI.vals v hv
  have hh : Is m (rd m .va v) := by
    cases V.shape with
    | happ _ h => exact h
    | _ => omega
  refine wp_seq (wp_set (wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ OkIf X B m' G' (rd m .va v) r) (fun j hj => ?_) ?_)))
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0, l1, l2, l3]
    exact hr j hj X m G _ q c sp hI hh hC hsp
  rintro m₁ u ⟨G₁, S₁, o₁⟩
  have K := S₁.grow
  have hv₁ := K.is hv
  refine wp_when (fun _ => ?_) fun _ => ⟨G₁, S₁, ?_⟩
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_spreadP (sp := sp) S₁.inv hv₁ ?_ ?_ fun m₂ l₂ h31 U b b12 new => ?_)))))
    · simp only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0]
    · simp only [rcntE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0]; rfl
    have b0 : l₂ 0 = v := (b 0 (by decide)).trans l0
    have b1 : l₂ 1 = q := (b 1 (by decide)).trans l1
    have b2 : l₂ 2 = c := (b 2 (by decide)).trans l2
    have b3 : l₂ 3 = sp := (b 3 (by decide)).trans l3
    have b8 : l₂ 8 = u := (b 8 (by decide)).trans rfl
    have b10 : l₂ 10 = cnt m₁ v := (b 10 (by decide)).trans (by simp only [rcntE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0]; rfl)
    let T : Named B → Tree → Prop := fun W t => X ∧ Of m₂ G₁ (rd m .va v) W t
    have oT : Ok (B := B) m₂ G₁ T u := ⟨U.grow.is o₁.1, fun W t ht hg =>
      (((o₁.2 ht.1).fwd (S' := Of m₂ G₁ (rd m .va v)) U.grow S₁.inv.vals fun _ _ h => h.back U.grow S₁.inv.vals (K.is hh))).2 W t ht.2 hg⟩
    refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₂ G₁ B m' G' sp ∧ Ok (B := B) m' G' (Ap m' G' T (vec m₂ (R.vsp m₁) (cnt m₁ v))) r) (fun j hj => ?_) ?_)
    · simp only [List.map_cons, List.map_nil, Exp.eval, b3, b8, b10, b12]
      exact ha j hj m₂ G₁ u (R.vsp m₁) (cnt m₁ v) sp T U.inv oT (by rw [U.vsp]) (fun j hj => by
        rw [new j hj]; exact U.grow.is ((S₁.inv.vals v hv₁).args j hj).1) (Nat.le_trans hsp (by decide))
    rintro m₃ r ⟨G₃, S₃, o₃⟩
    refine wp_seq (wp_store ?_)
    obtain ⟨S₄, K₄⟩ := (U.step S₃).end S₁.inv
    rw [show (&12 : Exp).eval m₃ (set l₂ 5 r) = R.vsp m₁ from b12]
    have K₅ := (U.grow.trans S₃.grow).trans K₄
    have S₅ := S₁.trans S₄ (Nat.le_refl _)
    refine wp_again hr hI hv S₅ ⟨K₄.is o₃.1, fun x => ?_⟩ (hC.step hI S₅) hsp rfl b1 b2 b3
    refine o₃.fwd K₄ S₃.inv.vals fun W s hs => ?_
    have hs := hs.back K₄ S₃.inv.vals ((U.grow.trans S₃.grow).is hv₁)
    have := new.happ S₁.inv hv₁ (U.grow.trans S₃.grow) ((K.kind hv).trans hk) hs
    rw [K.va hv] at this
    exact this.mono fun f h => ⟨x, h.back S₃.grow U.inv.vals (U.grow.is (K.is hh))⟩
  · simp only [set, Nat.reduceEqDiff, ite_false, l0]; exact .self hv₁

theorem wp_part {X : Prop} (hf : ∀ j < n, FieldSpec B (prog Y) j) (hr : ∀ j < n, CredSpec B (prog Y) j) {v q c sp : Nat} {l : Loc}
    (hI : Inv m G B) (hv : Is m v) (hk : kind m v = 10) (hC : Conds X m G B q c) (hsp : sp ≤ border)
    (l0 : l 0 = v) (l1 : l 1 = q) (l2 : l 2 = c) (l3 : l 3 = sp) :
    wp (prog Y) (fun _ => True) n credP.part (Ends X B m G v sp) m l := by
  obtain ⟨S, hS, hs⟩ := proj_name hI.vals hv hk
  refine wp_seq (wp_set (wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ OkIf X B m' G' (rd m .vc v) r) (fun j hj => ?_) ?_)))
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0, l1, l2, l3]
    exact hr j hj X m G _ q c sp hI hs hC hsp
  rintro m₁ u ⟨G₁, S₁, o₁⟩
  have K := S₁.grow
  have self : ∀ {m' G'} {l' : Loc}, Step m G B m' G' sp → l' 0 = v → Ends X B m G v sp m' l' := fun S h => ⟨_, S, by rw [h]; exact .self (S.grow.is hv)⟩
  refine wp_when (fun _ => ?_) fun _ => self S₁ l0
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Proj B (rd m .va v) (rd m .vb v) u m' G') r)) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l0, l3, K.va hv, K.vb hv]
    exact hf j hj 1 m₁ G₁ _ _ u sp S S₁.inv (K.ghost.name hS) (rd_lt m .vb v) o₁.1 (Nat.le_trans hsp (by decide))
  rintro m₂ r ⟨G₂, S₂, o₂⟩
  have T := S₁.trans S₂ (Nat.le_refl _)
  refine wp_when (fun h => ?_) fun _ => self T l0
  have o₂ := o₂ h
  refine wp_again hr hI hv T ⟨o₂.1, fun x => o₂.red fun W s h hg => ?_⟩ (hC.step hI T) hsp rfl l1 l2 l3
  obtain ⟨S', e, c2, c3, rfl⟩ := Proj.of T.grow hv hk h
  obtain ⟨t, ft, rt⟩ := ((o₁.2 x).fwd (S' := Of m₂ G₂ (rd m .vc v)) S₂.grow S₁.inv.vals fun _ _ h => h.back S₂.grow S₁.inv.vals (K.is hs)).2 W e c3 (World.Good.proj hg)
  exact ⟨_, ⟨S', t, c2, ft, rfl⟩, _root_.Soulgem.World.Red.proj rt⟩

theorem cred_ok (hn : ∀ j < n, ConvSpec B (prog Y) j) (he : ∀ j < n, RedSameSpec B (prog Y) j) (hc : ∀ j < n, FormSpec B (prog Y) j .core (fun v sp => [v, 3, sp]) False)
    (hm : ∀ j < n, ConSpec B (prog Y) j .mkcapp False) (ha : ∀ j < n, ApplySpec B (prog Y) j) (hf : ∀ j < n, FieldSpec B (prog Y) j)
    (hr : ∀ j < n, CredSpec B (prog Y) j) (hY : prog Y .cred = credP) : CredSpec B (prog Y) n := by
  intro X m G v q c sp hI hv hC hsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => ∃ G', Step m G B m' G' sp ∧ l' 0 = v ∧ l' 1 = q ∧ l' 2 = c ∧ l' 3 = sp ∧
      (l' 4 ≠ 0 → OkIf X B m' G' v (l' 4))) (wp_when (fun ⟨h1, h2, h3⟩ => ?_) fun _ => ?_) ?_)))
  · exact wp_tests hn he hI hv hC hsp h1 h2 h3 rfl rfl rfl rfl rfl
  · exact ⟨G, .refl hI _, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩
  rintro m₁ l₁ ⟨G₁, S₁, g0, g1, g2, g3, g4⟩
  refine wp_ite (fun h4 => ?_) fun h => wp_set ⟨G₁, S₁, g4 h⟩
  have h4 : l₁ 4 = 0 := h4
  have hv₁ := S₁.grow.is hv
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => ∃ G', Step m₁ G₁ B m' G' sp ∧ l' 0 = v ∧ l' 1 = q ∧ l' 2 = c ∧ l' 3 = sp ∧
      (l' 4 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l' 4))) (wp_ite (fun _ => wp_set ?_) fun _ => call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' sp ∧
      (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r)) (fun j hj => ?_) ?_) ?_)))
  · exact ⟨G₁, .refl S₁.inv _, g0, g1, g2, g3, fun h => absurd h4 h⟩
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_false, g0, g3]
    exact wp_mono (hc j hj m₁ G₁ v sp S₁.inv hv₁ trivial (Nat.le_trans hsp (by decide))) fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hz => (h (.inr hz)).1⟩
  · rintro m₂ r ⟨G₂, S₂, o₂⟩
    exact ⟨G₂, S₂, g0, g1, g2, g3, o₂⟩
  rintro m₂ l₂ ⟨G₂, S₂, g0, g1, g2, g3, o₂⟩
  have S := S₁.trans S₂ (Nat.le_refl _)
  have hC₂ := hC.step hI S
  have hv₂ := S.grow.is hv
  have to : ∀ {m' l'}, Ends X B m₂ G₂ v sp m' l' → Ends X B m G v sp m' l' := fun ⟨G', S', o⟩ => ⟨G', S.trans S' (Nat.le_refl _), o⟩
  have ek : ∀ {k}, (rkindE &0 ≐ #k).holds m₂ l₂ → kind m₂ v = k := fun h => by simp only [Cnd.holds, rkindE, Exp.eval, g0] at h; exact h
  refine wp_ite (fun _ => ?_) fun h => wp_again hr hI hv S (.of (o₂ h)) hC₂ hsp rfl g1 g2 g3
  exact wp_mono (wp_ite (fun h => wp_head ha hr S.inv hv₂ (ek h) hC₂ hsp g0 g1 g2 g3) fun _ => wp_ite (fun h => wp_part hf hr S.inv hv₂ (ek h) hC₂ hsp g0 g1 g2 g3)
    fun _ => wp_major hc hm hr S.inv hv₂ hC₂ hsp g0 g1 g2 g3) fun _ _ => to

end Soulgem.R
