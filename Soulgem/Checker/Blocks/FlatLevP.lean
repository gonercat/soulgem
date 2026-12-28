module

public import Soulgem.Checker.Blocks.FlatMap

@[expose] public section

namespace Soulgem.R.Blk

open LevTab (lev Node Attr MaxIs IMaxIs PartOf PutStep key)

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {x : Nat} {b : Nat → Nat} {z n q nq i : Nat} {nm : Nat → Name}

def iffC (c d : Cnd) : Cnd := (c ⋏ d) ⋎ (.not c ⋏ .not d)

theorem iffC_holds {c d : Cnd} (h : (iffC c d).holds m l) : c.holds m l ↔ d.holds m l :=
  h.elim (fun h => ⟨fun _ => h.2, fun _ => h.1⟩) fun h => ⟨fun a => absurd a h.1, fun a => absurd a h.2⟩

def entE (x j : Nat) : Exp := &x ⊞ .shl 3 (&j)

/-- Locals from `x`: 1 entry, 2 its cells, 3 to 6 its first four cells, 7 8 the cells of its parts. -/
def levTabP (x : Nat) (n : Exp) : Stmt :=
  let i := &(x + 1); let e := &(x + 2); let k := &(x + 3); let p := &(x + 4); let q := &(x + 5); let h := &(x + 6); let p' := &(x + 7); let q' := &(x + 8); let d := &(x + 9)
  need (at_ (&x) 0 ≐ #0) ;;
  forP (x + 1) n (x + 2 ≔ entE x (x + 1) ;; x + 3 ≔ at_ e 0 ;; x + 4 ≔ at_ e 1 ;; x + 5 ≔ at_ e 2 ;; x + 6 ≔ at_ e 3 ;; x + 7 ≔ entE x (x + 4) ;; x + 8 ≔ entE x (x + 5) ;;
    x + 9 ≔ e ⊟ #8 ;;
    need (k ≺ #5 ⋏ (.not (#1 ≺ k) ⋎ p ≺ i) ⋏ (.not (#2 ≺ k) ⋎ q ≺ i) ⋏ (.not (k ≺ #3) ⋎ q ≐ #0) ⋏ (.not (k ≐ #0) ⋎ p ≐ #0) ⋏ (.not (k ≺ #2) ⋎ h ≐ #0) ⋏
      (.not (#1 ≺ k) ⋎ (.not (h ≺ p) ⋏ .not (h ≺ q) ⋏ (h ≐ p ⋎ h ≐ q)))) ;;
    need (((k ≐ #2 ⋏ at_ e 4 ≐ at_ p' 4 ⋏ at_ e 5 ≐ at_ p' 5 ⊞ #1) ⋎ (.not (k ≐ #2) ⋏ at_ e 4 ≐ i ⋏ at_ e 5 ≐ #0)) ⋏
      iffC (.not (at_ e 6 ≐ #0)) (k ≐ #2 ⋎ (k ≐ #3 ⋏ (.not (at_ p' 6 ≐ #0) ⋎ .not (at_ q' 6 ≐ #0))) ⋎ (k ≐ #4 ⋏ .not (at_ q' 6 ≐ #0))) ⋏
      iffC (.not (at_ e 7 ≐ #0)) (k ≐ #1 ⋎ (k ≐ #2 ⋏ .not (at_ p' 7 ≐ #0)) ⋎ (#2 ≺ k ⋏ (.not (at_ p' 7 ≐ #0) ⋎ .not (at_ q' 7 ≐ #0))))) ;;
    need (i ≐ #0 ⋎ .shl 3 (at_ d 3) ⊞ at_ d 0 ≺ .shl 3 h ⊞ k ⋎ (.shl 3 (at_ d 3) ⊞ at_ d 0 ≐ .shl 3 h ⊞ k ⋏ .shl 32 (at_ d 1) ⊞ at_ d 2 ≺ .shl 32 p ⊞ q)))

def LevStep (b : Nat → Nat) (z i : Nat) : Prop := Node b z i ∧ Attr b z i ∧ (i ≠ 0 → key b z (i - 1) < key b z i)

theorem ok_of_steps (h0 : LevTab.at_ b z 0 0 = 0) (hn : 0 < n) (H : ∀ i < n, LevStep b z i) : LevTab.Ok b z n where
  pos := hn
  zero := h0
  node i hi := (H i hi).1
  attr i hi := (H i hi).2.1
  sorted i hi := (H (i + 1) hi).2.2 (Nat.succ_ne_zero i)

section
variable (hb : ∀ i, rd m .bs i = b i)
include hb

omit [Tabs B] in
theorem at_loc (a i : Nat) : (at_ (&a) i).eval m l = b (l a + i) := by
  show rd m .bs ((l a + i) % 2 ^ 64) = _
  rw [rd_mod, hb]

omit [Tabs B] in
theorem levTabP_ok (h0 : l x = z) (z32 : z < 2 ^ 32) (hn : 0 < n) (n32 : n < 2 ^ 32) {en : Exp} (he : Val m (x + 1) l en n) : Shows P m (x + 1) (levTabP x en) l (LevTab.Ok b z n) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .need' fun g0 => ?_
  have g0 : (at_ (&x) 0).eval m l = 0 := g0
  rw [at_loc hb, h0] at g0
  refine Shows.weaken (F := ∀ i < n, LevStep b z i) ?_ (ok_of_steps g0 hn)
  refine .all (Nat.le_refl _) he (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 =>
    .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .let_ (Nat.le_refl _) fun l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => .let_ (Nat.le_refl _) fun l9 L9 e9 =>
    .need' fun g1 => .need' fun ⟨g2, g3, g4⟩ => .need fun g5 => ?_
  have a0 : l1 x = z := (L1 _ (by omega)).trans h0
  have ad : ∀ {l : Loc} {j v : Nat}, l x = z → l j = v → v < 2 ^ 32 → (entE x j).eval m l = z + 8 * v := fun {l j v} h1 h2 h3 => by
    show (l x + l j * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = _; rw [h1, h2]; omega
  rw [ad a0 e1 (by omega)] at e2
  rw [at_loc hb, e2] at e3
  rw [at_loc hb, L3 _ (by omega), e2] at e4
  rw [at_loc hb, L4 _ (by omega), L3 _ (by omega), e2] at e5
  rw [at_loc hb, L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), e2] at e6
  have a6 : l6 x = z := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), a0]
  rw [ad a6 (by rw [L6 _ (by omega), L5 _ (by omega), e4]) (b32 _)] at e7
  rw [ad ((L7 _ (by omega)).trans a6) (by rw [L7 _ (by omega), L6 _ (by omega), e5]) (b32 _)] at e8
  have c1 : l9 (x + 1) = i := by rw [L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), e1]
  have c2' : l8 (x + 2) = z + 8 * i := by rw [L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), e2]
  have c2 : l9 (x + 2) = z + 8 * i := (L9 _ (by omega)).trans c2'
  have c3 : l9 (x + 3) = LevTab.at_ b z i 0 := by rw [L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), e3]
  have c4 : l9 (x + 4) = LevTab.at_ b z i 1 := by rw [L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), e4]
  have c5 : l9 (x + 5) = LevTab.at_ b z i 2 := by rw [L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), e5]
  have c6 : l9 (x + 6) = LevTab.at_ b z i 3 := by rw [L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), e6]
  have c7 : l9 (x + 7) = z + 8 * LevTab.at_ b z i 1 := by rw [L9 _ (by omega), L8 _ (by omega), e7]
  have c8 : l9 (x + 8) = z + 8 * LevTab.at_ b z i 2 := by rw [L9 _ (by omega), e8]
  have c9 : i ≠ 0 → l9 (x + 9) = z + 8 * (i - 1) := fun h => by
    rw [e9]; show (l8 (x + 2) + 2 ^ 64 - 8) % 2 ^ 64 = _
    rw [c2']; omega
  have g3 := iffC_holds g3
  have g4 := iffC_holds g4
  simp only [Cnd.holds, at_loc hb, Exp.eval, c1, c2, c3, c4, c5, c6, c7, c8] at g1 g2 g3 g4 g5
  have a4 := b32 (z + 8 * LevTab.at_ b z i 1 + 5)
  refine ⟨?_, ⟨?_, g3, g4⟩, fun h => ?_⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := g1
    have im {p q : Prop} (h : ¬ p ∨ q) (hp : p) : q := h.resolve_left (not_not_intro hp)
    refine ⟨n1, im n2, im n3, im n4, im n5, im n6, fun h => ?_⟩
    obtain ⟨m1, m2, m3⟩ := im n7 h
    exact ⟨Nat.not_lt.mp m1, Nat.not_lt.mp m2, m3⟩
  · rcases g2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left h1]; exact Prod.ext h2 (h3.trans (Nat.mod_eq_of_lt (by omega)))
    · rw [ite_eq_right h1]; exact Prod.ext h2 h3
  · clear g1 g2 g3 g4
    rw [c9 h] at g5
    have q1 := b32 (z + 8 * (i - 1) + 0); have q2 := b32 (z + 8 * (i - 1) + 1); have q3 := b32 (z + 8 * (i - 1) + 2); have q4 := b32 (z + 8 * (i - 1) + 3)
    have p1 := b32 (z + 8 * i + 0); have p2 := b32 (z + 8 * i + 1); have p3 := b32 (z + 8 * i + 2); have p4 := b32 (z + 8 * i + 3)
    unfold key
    simp only [LevTab.at_] at g5 ⊢
    omega

end

def idPartC (x k : Nat) (v p : Exp) : Cnd :=
  let r := &(x + 1) ⊞ .shl 2 (at_ (&(x + 4)) k)
  at_ (&(x + 4)) k ≺ &(x + 3) ⋏ L .bs r ≐ v ⋏ at_ r 1 ≐ p ⋏ v ≺ &(x + 5)

def idsP (x : Nat) (nq : Exp) : Stmt :=
  let d := &(x + 5); let e := &(x + 7); let w := &(x + 8)
  forP (x + 3) nq (x + 4 ≔ &(x + 1) ⊞ .shl 2 (&(x + 3)) ;; x + 5 ≔ at_ (&(x + 4)) 0 ;; x + 6 ≔ at_ (&(x + 4)) 1 ;; x + 7 ≔ entE x (x + 6) ;; x + 8 ≔ L .rl d ;;
    need (&(x + 6) ≺ &(x + 2) ⋏ ((d ≐ #0 ⋏ at_ e 0 ≐ #0) ⋎ (.not (d ≐ #0) ⋏ ((.shr 62 w ≐ #1 ⋏ at_ e 0 ≐ #1 ⋏ at_ e 1 ≐ fnE w) ⋎
      (.shr 62 w ≐ #0 ⋏ at_ e 0 ≐ #2 ⋏ idPartC x 2 (fnE w) (at_ e 1)) ⋎
      (#1 ≺ .shr 62 w ⋏ at_ e 0 ≐ .shr 62 w ⊞ #1 ⋏ idPartC x 2 (fnE w) (at_ e 1) ⋏ idPartC x 3 (argE w) (at_ e 2)))))))

def IdOk (nm : Nat → Name) (m : Mem) (b : Nat → Nat) (z n q j : Nat) : Prop :=
  b (q + 4 * j + 1) < n ∧ (Levels.flev m (b (q + 4 * j))).raw nm = lev nm b z (b (q + 4 * j + 1))

theorem ids_of_steps {nq : Nat} (H : ∀ j < nq, (∀ i < j, IdOk nm m b z n q i) → IdOk nm m b z n q j) : ∀ j < nq, IdOk nm m b z n q j := by
  intro j hj
  induction j using Nat.strongRecOn with
  | _ j ih => exact H j hj fun i hi => ih i hi (by omega)

section
variable (hb : ∀ i, rd m .bs i = b i)
include hb

omit [Tabs B] in
theorem idPartC_ok {j k v p d : Nat} {ev ep : Exp} (h1 : l (x + 1) = q) (q32 : q < 2 ^ 32) (h3 : l (x + 3) = j) (h4 : l (x + 4) = q + 4 * j) (h5 : l (x + 5) = d) (ev' : ev.eval m l = v) (ep' : ep.eval m l = p)
    (h : (idPartC x k ev ep).holds m l) (H : ∀ i < j, IdOk nm m b z n q i) : v < d ∧ (Levels.flev m v).raw nm = lev nm b z p := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have hc := at_loc hb (l := l) (x + 4) k
  rw [h4] at hc
  have g1 : _ < _ := g1
  rw [hc, show (&(x + 3) : Exp).eval m l = j from h3] at g1
  have c32 := b32 (q + 4 * j + k)
  have er : (&(x + 1) ⊞ .shl 2 (at_ (&(x + 4)) k)).eval m l = q + 4 * b (q + 4 * j + k) := by
    show (l (x + 1) + _ * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = _
    rw [hc, h1]; omega
  have g2 : rd m .bs ((&(x + 1) ⊞ .shl 2 (at_ (&(x + 4)) k)).eval m l) = ev.eval m l := g2
  have g3 : rd m .bs (((&(x + 1) ⊞ .shl 2 (at_ (&(x + 4)) k)).eval m l + 1) % 2 ^ 64) = ep.eval m l := g3
  rw [er, hb, ev'] at g2
  rw [er, rd_mod, hb, ep'] at g3
  have g4 : ev.eval m l < l (x + 5) := g4
  rw [ev', h5] at g4
  have := (H _ g1).2
  rw [g2, g3] at this
  exact ⟨g4, this⟩

omit [Tabs B] in
theorem idsP_ok (T : LevTab.Ok b z n) (h0 : l x = z) (h1 : l (x + 1) = q) (h2 : l (x + 2) = n) (z32 : z < 2 ^ 32) (q32 : q < 2 ^ 32) {en : Exp} (he : Val m (x + 3) l en nq)
    (nq32 : nq < 2 ^ 32) : Shows P m (x + 3) (idsP x en) l (∀ j < nq, IdOk nm m b z n q j) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine Shows.weaken (F := ∀ j < nq, (∀ i < j, IdOk nm m b z n q i) → IdOk nm m b z n q j) ?_ ids_of_steps
  refine .all (Nat.le_refl _) he (by omega) fun j hj l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 =>
    .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .need fun ⟨g1, g2⟩ H => ?_
  have e2 : l2 (x + 4) = q + 4 * j := by
    rw [e2]; show (l1 (x + 1) + l1 (x + 3) * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = _
    rw [e1, L1 _ (by omega), h1]; omega
  rw [at_loc hb, e2] at e3
  rw [at_loc hb, L3 _ (by omega), e2] at e4
  have e5 : l5 (x + 7) = z + 8 * b (q + 4 * j + 1) := by
    rw [e5]; show (l4 x + l4 (x + 6) * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = _
    have := b32 (q + 4 * j + 1)
    rw [e4, L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), L1 _ (by omega), h0]; omega
  have c1 : l6 (x + 1) = q := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), L1 _ (by omega), h1]
  have c2 : l6 (x + 2) = n := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), L1 _ (by omega), h2]
  have c3 : l6 (x + 3) = j := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), e1]
  have c4 : l6 (x + 4) = q + 4 * j := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), e2]
  have c5 : l6 (x + 5) = b (q + 4 * j) := by rw [L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), e3]; rfl
  have c6 : l6 (x + 6) = b (q + 4 * j + 1) := by rw [L6 _ (by omega), L5 _ (by omega), e4]
  have c7 : l6 (x + 7) = z + 8 * b (q + 4 * j + 1) := (L6 _ (by omega)).trans e5
  have c8 : l6 (x + 8) = rd m .rl (b (q + 4 * j)) := by rw [e6]; show rd m .rl (l5 (x + 5)) = _; rw [L5 _ (by omega), L4 _ (by omega), e3]; rfl
  have g1 : l6 (x + 6) < l6 (x + 2) := g1
  rw [c6, c2] at g1
  refine ⟨g1, ?_⟩
  have ex : ∀ k, (at_ (&(x + 7)) k).eval m l6 = LevTab.at_ b z (b (q + 4 * j + 1)) k := fun k => by rw [at_loc hb, c7]
  have ef : (fnE (&(x + 8))).eval m l6 = Levels.fa (rd m .rl (b (q + 4 * j))) := by simp only [fnE, Exp.eval, c8]; rfl
  have ea : (argE (&(x + 8))).eval m l6 = Levels.fb (rd m .rl (b (q + 4 * j))) := by simp only [argE, Exp.eval, c8]; rfl
  have ek : (Exp.shr 62 (&(x + 8))).eval m l6 = Levels.kd (rd m .rl (b (q + 4 * j))) := by simp only [Exp.eval, c8]; rfl
  have ed : (&(x + 5) : Exp).eval m l6 = b (q + 4 * j) := c5
  have k4 : Levels.kd (rd m .rl (b (q + 4 * j))) < 4 := by have := rd_lt m .rl (b (q + 4 * j)); simp only [Col.size] at this; simp only [Levels.kd]; omega
  have N := T.node _ g1
  rcases g2 with ⟨g2, g3⟩ | ⟨g2, g3⟩
  · have g2 : l6 (x + 5) = 0 := g2
    have g3 : (at_ (&(x + 7)) 0).eval m l6 = 0 := g3
    rw [ex] at g3
    rw [c5] at g2
    rw [g2, Levels.flev, Levels.tr_zero, LevTab.lev_zero g3]; rfl
  have g2 : ¬ l6 (x + 5) = 0 := g2
  rw [c5] at g2
  rw [Levels.flev, Levels.tr_eq _ g2]
  rcases g3 with ⟨g3, g4, g5⟩ | ⟨g3, g4, g5⟩ | ⟨g3, g4, g5, g6⟩
  · have g3 : _ = 1 := ek.symm.trans g3
    have g4 : _ = 1 := (ex 0).symm.trans g4
    have g5 := (ex 1).symm.trans (Eq.trans g5 ef)
    rw [LevTab.lev_param g4, g5, Levels.mkNode, g3]; rfl
  · have g3 : _ = 0 := ek.symm.trans g3
    have g4 : _ = 2 := (ex 0).symm.trans g4
    obtain ⟨p1, p2⟩ := idPartC_ok (nm := nm) hb c1 q32 c3 c4 c5 ef (ex 1) g5 H
    rw [LevTab.lev_succ g4 (N.first (by omega)), Levels.mkNode, g3, ite_eq_left rfl, ite_eq_left p1, ← p2]; rfl
  · have g3 : 1 < _ := Nat.lt_of_lt_of_eq g3 ek
    have g4 : _ = _ := (ex 0).symm.trans g4
    have g4 : LevTab.at_ b z (b (q + 4 * j + 1)) 0 = Levels.kd (rd m .rl (b (q + 4 * j))) + 1 := by
      rw [g4]; show ((Exp.shr 62 (&(x + 8))).eval m l6 + 1) % 2 ^ 64 = _
      rw [ek]; omega
    obtain ⟨p1, p2⟩ := idPartC_ok (nm := nm) hb c1 q32 c3 c4 c5 ef (ex 1) g5 H
    obtain ⟨p3, p4⟩ := idPartC_ok (nm := nm) hb c1 q32 c3 c4 c5 ea (ex 2) g6 H
    rw [Levels.mkNode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left p1, ite_eq_left p3]
    by_cases k2 : Levels.kd (rd m .rl (b (q + 4 * j))) = 2
    · rw [ite_eq_left k2, LevTab.lev_max (by omega) (N.first (by omega)) (N.second (by omega)), ← p2, ← p4]; rfl
    · rw [ite_eq_right k2, LevTab.lev_imax (by omega) (N.first (by omega)) (N.second (by omega)), ← p2, ← p4]; rfl

end

def partOfC (t : Nat) (s : Exp) : Cnd := at_ (&t) 0 ≐ #3 ⋏ (at_ (&t) 1 ≐ s ⋎ at_ (&t) 2 ≐ s)

def maxC (r s t : Nat) : Cnd :=
  let r' := &(r + 3); let s' := &(s + 3); let t' := &(t + 3)
  (&t ≐ #0 ⋏ &r ≐ &s) ⋎ (.not (&t ≐ #0) ⋏ (((&s ≐ #0 ⋎ partOfC (t + 3) (&s)) ⋏ &r ≐ &t) ⋎ (.not (&s ≐ #0 ⋎ partOfC (t + 3) (&s)) ⋏
    ((partOfC (s + 3) (&t) ⋏ &r ≐ &s) ⋎ (.not (partOfC (s + 3) (&t)) ⋏
      ((at_ s' 4 ≐ at_ t' 4 ⋏ ((at_ t' 5 ≺ at_ s' 5 ⋏ &r ≐ &s) ⋎ (.not (at_ t' 5 ≺ at_ s' 5) ⋏ &r ≐ &t))) ⋎
        (.not (at_ s' 4 ≐ at_ t' 4) ⋏ at_ r' 0 ≐ #3 ⋏ at_ r' 1 ≐ &s ⋏ at_ r' 2 ≐ &t)))))))

def imaxC (o r s t : Nat) : Cnd :=
  let r' := &(r + 3); let t' := &(t + 3); let c := &t ≐ #0 ⋎ &s ≐ #0 ⋎ &s ≐ &o ⋎ &s ≐ &t
  (.not (at_ t' 6 ≐ #0) ⋏ maxC r s t) ⋎ (at_ t' 6 ≐ #0 ⋏ ((c ⋏ &r ≐ &t) ⋎ (.not c ⋏ at_ r' 0 ≐ #4 ⋏ at_ r' 1 ≐ &s ⋏ at_ r' 2 ≐ &t)))

/-- Locals from `x`: 1 number of entries, 2 entry of level one, 3 results, 4 number of levels put, 5 name numbers, 6
entries put, 7 entry, 8 its cells, 9 kind, 10 11 parts, 12 name place, 13 result, 14 15 results of the parts, 16 to 18
cells of 13 to 15. -/
def levPutsP (x : Nat) : Stmt :=
  let e := &(x + 8); let k := &(x + 9); let r := &(x + 13); let n := &(x + 1); let tab := &(x + 3)
  forP (x + 7) n (x + 8 ≔ entE x (x + 7) ;; x + 9 ≔ at_ e 0 ;; x + 10 ≔ at_ e 1 ;; x + 11 ≔ at_ e 2 ;; x + 12 ≔ L .bs (tab ⊞ (n ⊞ &(x + 7))) ;;
    x + 13 ≔ L .bs (tab ⊞ &(x + 7)) ;; x + 14 ≔ L .bs (tab ⊞ &(x + 10)) ;; x + 15 ≔ L .bs (tab ⊞ &(x + 11)) ;;
    x + 16 ≔ entE x (x + 13) ;; x + 17 ≔ entE x (x + 14) ;; x + 18 ≔ entE x (x + 15) ;;
    .ite (r ≺ n) (.ite (at_ e 7 ≐ #0 ⋎ &(x + 4) ≐ #0) (need (r ≐ &(x + 7))) (
      .ite (k ≐ #1) (need (&(x + 12) ≺ &(x + 4) ⋏ L .dw (&(x + 5) ⊞ &(x + 12)) ≐ &(x + 10) ⋏ L .bs (&(x + 6) ⊞ &(x + 12)) ≐ r)) (
      need (&(x + 14) ≺ n) ;; .ite (k ≐ #2) (need (at_ (&(x + 16)) 0 ≐ #2 ⋏ at_ (&(x + 16)) 1 ≐ &(x + 14))) (
      need (&(x + 15) ≺ n) ;; .ite (k ≐ #3) (need (maxC (x + 13) (x + 14) (x + 15))) (need (imaxC (x + 2) (x + 13) (x + 14) (x + 15))))))) .skip)

section
variable (hb : ∀ i, rd m .bs i = b i) {r s t vr vs vt : Nat}
include hb

omit [Tabs B] in
theorem partOfC_iff {es : Exp} (hs : es.eval m l = vs) (h : l t = z + 8 * vt) : (partOfC t es).holds m l ↔ PartOf b z vt vs := by
  simp only [partOfC, Cnd.holds, at_loc hb, hs, h]
  exact Iff.rfl

omit [Tabs B] in
theorem maxC_ok (h1 : l r = vr) (h2 : l s = vs) (h3 : l t = vt) (h4 : l (r + 3) = z + 8 * vr) (h5 : l (s + 3) = z + 8 * vs) (h6 : l (t + 3) = z + 8 * vt)
    (h : (maxC r s t).holds m l) : MaxIs b z vr vs vt := by
  have p1 := partOfC_iff (z := z) hb (show (&s : Exp).eval m l = vs from h2) h6
  have p2 := partOfC_iff (z := z) hb (show (&t : Exp).eval m l = vt from h3) h5
  simp only [maxC, Cnd.holds, p1, p2, at_loc hb, h4, h5, h6] at h
  simp only [Exp.eval, h1, h2, h3] at h
  exact h

omit [Tabs B] in
theorem imaxC_ok {o vo : Nat} (h0 : l o = vo) (h1 : l r = vr) (h2 : l s = vs) (h3 : l t = vt) (h4 : l (r + 3) = z + 8 * vr) (h5 : l (s + 3) = z + 8 * vs) (h6 : l (t + 3) = z + 8 * vt)
    (h : (imaxC o r s t).holds m l) : IMaxIs b z vo vr vs vt := by
  rcases h with ⟨g1, g2⟩ | h
  · refine .inl ⟨?_, maxC_ok hb h1 h2 h3 h4 h5 h6 g2⟩
    simp only [Cnd.holds, at_loc hb, h6] at g1
    exact g1
  · refine .inr ?_
    simp only [Cnd.holds, at_loc hb, h4, h6] at h
    simp only [Exp.eval, h0, h1, h2, h3] at h
    exact h

omit [Tabs B] in
theorem levPutsP_ok {o p c u v : Nat} (h0 : l x = z) (h1 : l (x + 1) = n) (h2 : l (x + 2) = o) (h3 : l (x + 3) = p) (h4 : l (x + 4) = c) (h5 : l (x + 5) = u) (h6 : l (x + 6) = v)
    (z32 : z < 2 ^ 32) (n32 : n < 2 ^ 32) : Shows P m (x + 7) (levPutsP x) l (∀ i < n, PutStep b z n o p c (fun k => rd m .dw (u + k)) (fun k => b (v + k)) i) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .all (Nat.le_refl _) (fun l' L' => (L' _ (by omega)).trans h1) (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 =>
    .let_ (Nat.le_refl _) fun l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .let_ (Nat.le_refl _) fun l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 =>
    .let_ (Nat.le_refl _) fun l9 L9 e9 => .let_ (Nat.le_refl _) fun m1 M1 f1 => .let_ (Nat.le_refl _) fun m2 M2 f2 => .let_ (Nat.le_refl _) fun m3 M3 f3 => ?_
  have k7 : Below (x + 7) l l6 := L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans ((L4.mono (by omega)).trans ((L5.mono (by omega)).trans (L6.mono (by omega))))))
  have k10 : Below (x + 7) l l9 := k7.trans ((L7.mono (by omega)).trans ((L8.mono (by omega)).trans (L9.mono (by omega))))
  have K : Below (x + 7) l m3 := k10.trans ((M1.mono (by omega)).trans ((M2.mono (by omega)).trans (M3.mono (by omega))))
  have ad : ∀ {l : Loc} {j v : Nat}, l x = z → l j = v → v < 2 ^ 32 → (entE x j).eval m l = z + 8 * v := fun {l j v} h1 h2 h3 => by
    show (l x + l j * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = _; rw [h1, h2]; omega
  have cell : ∀ {l : Loc} {a c : Exp} {p v : Nat}, a.eval m l = p → c.eval m l = v → (L .bs (a ⊞ c)).eval m l = b (p + v) := fun {l a c p v} h1 h2 => by
    show rd m .bs ((a.eval m l + c.eval m l) % 2 ^ 64) = _; rw [rd_mod, hb, h1, h2]
  rw [ad ((L1 _ (by omega)).trans h0) e1 (by omega)] at e2
  rw [at_loc hb, e2] at e3
  rw [at_loc hb, L3 _ (by omega), e2] at e4
  rw [at_loc hb, L4 _ (by omega), L3 _ (by omega), e2] at e5
  have i5 : l5 (x + 7) = i := by rw [L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), L2 _ (by omega), e1]
  have i6 : l6 (x + 7) = i := (L6 _ (by omega)).trans i5
  have e7 : l7 (x + 13) = b (p + i) := e7.trans (cell ((k7 _ (by omega)).trans h3) i6)
  have p7 : l7 (x + 10) = LevTab.at_ b z i 1 := by rw [L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), e4]
  have q7 : l7 (x + 11) = LevTab.at_ b z i 2 := by rw [L7 _ (by omega), L6 _ (by omega), e5]
  have e8 : l8 (x + 14) = b (p + LevTab.at_ b z i 1) := e8.trans (cell ((L7 _ (by omega)).trans ((k7 _ (by omega)).trans h3)) p7)
  have e9 : l9 (x + 15) = b (p + LevTab.at_ b z i 2) := e9.trans (cell ((L8 _ (by omega)).trans ((L7 _ (by omega)).trans ((k7 _ (by omega)).trans h3))) ((L8 _ (by omega)).trans q7))
  rw [ad ((k10 _ (by omega)).trans h0) (by rw [L9 _ (by omega), L8 _ (by omega), e7]) (b32 _)] at f1
  rw [ad (by rw [M1 _ (by omega), k10 _ (by omega), h0]) (by rw [M1 _ (by omega), L9 _ (by omega), e8]) (b32 _)] at f2
  rw [ad (by rw [M2 _ (by omega), M1 _ (by omega), k10 _ (by omega), h0]) (by rw [M2 _ (by omega), M1 _ (by omega), e9]) (b32 _)] at f3
  have c1 := (K (x + 1) (by omega)).trans h1
  have c2 := (K (x + 2) (by omega)).trans h2
  have c4 := (K (x + 4) (by omega)).trans h4
  have c5 := (K (x + 5) (by omega)).trans h5
  have c6 := (K (x + 6) (by omega)).trans h6
  have c7 : m3 (x + 7) = i := by rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), i6]
  have c8 : m3 (x + 8) = z + 8 * i := by
    rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), L3 _ (by omega), e2]
  have c9 : m3 (x + 9) = LevTab.at_ b z i 0 := by
    rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), e3]
  have c10 : m3 (x + 10) = LevTab.at_ b z i 1 := by rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), L8 _ (by omega), p7]
  have c13 : m3 (x + 13) = b (p + i) := by rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), L8 _ (by omega), e7]
  have c14 : m3 (x + 14) = b (p + LevTab.at_ b z i 1) := by rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), L9 _ (by omega), e8]
  have c15 : m3 (x + 15) = b (p + LevTab.at_ b z i 2) := by rw [M3 _ (by omega), M2 _ (by omega), M1 _ (by omega), e9]
  have c16 : m3 (x + 16) = z + 8 * b (p + i) := by rw [M3 _ (by omega), M2 _ (by omega), f1]
  have c17 : m3 (x + 17) = z + 8 * b (p + LevTab.at_ b z i 1) := by rw [M3 _ (by omega), f2]
  have c7' : (at_ (&(x + 8)) 7 ≐ #0 ⋎ &(x + 4) ≐ #0).holds m m3 ↔ LevTab.at_ b z i 7 = 0 ∨ c = 0 := by
    simp only [Cnd.holds, at_loc hb, c8]
    simp only [Exp.eval, c4]
  have ck : ∀ j, (&(x + 9) ≐ #j).holds m m3 ↔ LevTab.at_ b z i 0 = j := fun j => by simp only [Cnd.holds, Exp.eval, c9]
  have cr : (&(x + 13) ≺ &(x + 1)).holds m m3 ↔ b (p + i) < n := by simp only [Cnd.holds, Exp.eval, c13, c1]
  unfold PutStep
  dsimp only
  refine .lower (k := x + 19) (.ite (fun g1 => .ite (fun g2 => .need fun g3 _ => ?_) fun g2 => .ite (fun g3 => .need fun ⟨g4, g5, g6⟩ _ => ?_) fun g3 => .need' fun g4 =>
    .ite (fun g5 => .need fun ⟨g6, g7⟩ _ => ?_) fun g5 => .need' fun g6 => .ite (fun g7 => .need fun g8 _ => ?_) fun g7 => .need fun g8 _ => ?_) fun g1 => .skip fun h => absurd (cr.mpr h) g1) (by omega)
  · rw [ite_eq_left (c7'.mp g2)]
    have g3 : m3 (x + 13) = m3 (x + 7) := g3
    rw [← c13, g3, c7]
  · rw [ite_eq_right (mt c7'.mpr g2), ite_eq_left ((ck 1).mp g3)]
    have g4 : m3 (x + 12) < m3 (x + 4) := g4
    have g5 : rd m .dw ((m3 (x + 5) + m3 (x + 12)) % 2 ^ 64) = m3 (x + 10) := g5
    have g6 := (cell (l := m3) (a := &(x + 6)) (c := &(x + 12)) rfl rfl).symm.trans g6
    rw [c4] at g4
    rw [rd_mod, c5, c10] at g5
    refine ⟨_, g4, g5, ?_⟩
    have g6 : b (m3 (x + 6) + m3 (x + 12)) = m3 (x + 13) := g6
    rwa [c6, c13] at g6
  · have g4 : m3 (x + 14) < m3 (x + 1) := g4
    rw [c14, c1] at g4
    simp only [Cnd.holds, at_loc hb, c16] at g6 g7
    rw [ite_eq_right (mt c7'.mpr g2), ite_eq_right (mt (ck 1).mpr g3), ite_eq_left ((ck 2).mp g5)]
    exact ⟨g4, g6, g7.trans c14⟩
  · have g4 : m3 (x + 14) < m3 (x + 1) := g4
    have g6 : m3 (x + 15) < m3 (x + 1) := g6
    rw [c14, c1] at g4
    rw [c15, c1] at g6
    rw [ite_eq_right (mt c7'.mpr g2), ite_eq_right (mt (ck 1).mpr g3), ite_eq_right (mt (ck 2).mpr g5), ite_eq_left ((ck 3).mp g7)]
    exact ⟨g4, g6, maxC_ok hb c13 c14 c15 c16 c17 f3 g8⟩
  · have g4 : m3 (x + 14) < m3 (x + 1) := g4
    have g6 : m3 (x + 15) < m3 (x + 1) := g6
    rw [c14, c1] at g4
    rw [c15, c1] at g6
    rw [ite_eq_right (mt c7'.mpr g2), ite_eq_right (mt (ck 1).mpr g3), ite_eq_right (mt (ck 2).mpr g5), ite_eq_right (mt (ck 3).mpr g7)]
    exact ⟨g4, g6, imaxC_ok hb c2 c13 c14 c15 c16 c17 f3 g8⟩

end

theorem lev_of_tabs (T : LevTab.Ok b z n) (hn : Function.Injective nm) {o p c : Nat} {A E : Nat → Nat} {ps : List Name} {ls : List RawLevel} (ho : o < n)
    (h1 : LevTab.at_ b z o 0 = 2 ∧ LevTab.at_ b z o 1 = 0) (hp : ps.length = c) (hl : ls.length = c) (nd : ps.Nodup) (hA : ∀ k < c, ps[k]? = some (nm (A k)))
    (hE : ∀ k < c, ls[k]? = some (lev nm b z (E k))) (H : ∀ i < n, PutStep b z n o p c A E i) (I : ∀ j < nq, IdOk nm m b z n q j) :
    LevMap nm m b p q nq ps ls := fun i hi j hj h => by
  rw [(I j hj).2, (I i hi).2, ← h]
  exact T.put hn ho h1 hp hl nd hA hE H (I i hi).1 (h ▸ (I j hj).1)

end Soulgem.R.Blk
