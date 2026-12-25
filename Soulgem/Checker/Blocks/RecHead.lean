module

public import Soulgem.Checker.Blocks.BlkRecs
public import Soulgem.Checker.Blocks.BlkClass
public import Soulgem.Checker.Blocks.RecPos

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {P : Fn → Stmt} {M m : Mem} {l l' : Loc} {x y : Nat} {f : File} {b : Nat → Nat}

structure Is (m : Mem) (l : Loc) (x : Nat) (e : Exp) (v : Nat) : Prop where
  get : ∀ l', Below x l l' → e.eval m l' = v

namespace Is

variable {e : Exp} {v : Nat}

theorem mono (h : Is m l x e v) (hl : Below x l l') (hx : x ≤ y) : Is m l' y e v := ⟨fun _ L => h.get _ (hl.trans (L.mono hx))⟩
theorem self (h : Is m l x e v) : e.eval m l = v := h.get l (.refl _ _)
theorem loc {j : Nat} (h : Is m l x (&j) v) (L : Below x l l') : l' j = v := h.get _ L
theorem s {j : Nat} (h : Is m l x (&j) v) : l j = v := h.self
theorem var {j : Nat} (hj : j < x) (h : l j = v) : Is m l x (&j) v := ⟨fun _ L => (L j hj).trans h⟩

end Is

theorem rd_mod (c : Col) (a : Nat) : rd m c (a % 2 ^ 64) = rd m c a := GateR.rd_congr c (by omega)
theorem shl4 (v : Nat) : v * 2 ^ 4 = 16 * v := Nat.mul_comm ..
theorem shl2 (v : Nat) : v * 2 ^ 2 = 4 * v := Nat.mul_comm ..

macro "ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Exp.eval, Nat.mod_add_mod, Nat.add_mod_mod, rd_mod, shl4, shl2, $ls,*] $[$loc]?)

theorem Shows.def_ {e : Exp} {v : Nat} {t : Stmt} {F : Prop} (he : Is m l x e v) (h : ∀ l', Below x l l' → Is m l' (x + 1) (&x) v → Shows P m (x + 1) t l' F) :
    Shows P m x (x ≔ e ;; t) l F := .let_ (Nat.le_refl _) fun l' L e1 => h l' L (.var (by omega) (e1.trans he.self))

def pickP (x : Nat) (c : Cnd) (a b : Exp) : Stmt := .ite c (x ≔ a) (x ≔ b)

theorem Shows.pick {c : Cnd} {a b : Exp} {t : Stmt} {F : Prop} {v : Nat} (h1 : c.holds m l → a.eval m l = v) (h2 : ¬ c.holds m l → b.eval m l = v)
    (h : ∀ l', Below x l l' → Is m l' (x + 1) (&x) v → Shows P m (x + 1) t l' F) : Shows P m x (pickP x c a b ;; t) l F := by
  have key : ∀ e : Exp, e.eval m l = v → ∀ n, wp P (fun _ => True) n (x ≔ e) (fun m' l' => wp P (fun _ => True) n t (fun m' l' => m' = m ∧ Below x l l' ∧ F) m' l') m l :=
    fun e he n => wp_set (wp_mono (h (set l x (e.eval m l)) (.set (Nat.le_refl _)) (.var (by omega) (by simpa [R.set] using he)) n) fun _ _ ⟨h1, h2, h3⟩ =>
      ⟨h1, Below.trans (.set (Nat.le_refl _)) (h2.mono (by omega)), h3⟩)
  exact fun n => wp_seq (wp_ite (fun hc => key a (h1 hc) n) fun hc => key b (h2 hc) n)

def eqCellsP (x : Nat) (c : Col) (a a' n : Exp) : Stmt := forP x n (need (L c (a ⊞ &x) ≐ L c (a' ⊞ &x)))

theorem eqCells {c : Col} {a a' n : Exp} {u u' N : Nat} (ha : Is m l x a u) (ha' : Is m l x a' u') (hn : Is m l x n N) (hN : N < 2 ^ 64) :
    Shows P m x (eqCellsP x c a a' n) l (∀ j < N, rd m c (u + j) = rd m c (u' + j)) :=
  Shows.all (Nat.le_refl _) hn.get hN fun j _ l1 L1 e1 => .need fun h => by
    have h : (L c (a ⊞ &x)).eval m l1 = (L c (a' ⊞ &x)).eval m l1 := h
    ev [ha.get l1 L1, ha'.get l1 L1, e1] at h
    exact h

def grE (r : Exp) (k : Nat) : Exp := L .gr (.shl 2 r ⊞ #k)

theorem grE_eval (r : Exp) (k : Nat) : (grE r k).eval m l = grAt m (r.eval m l) k := by
  simp only [grE, Exp.eval, grAt]; exact GateR.rd_congr _ (by omega)

structure RecNums (M : Mem) (b : Nat → Nat) (np ni nm nn nr o t z e : Nat) : Prop where
  nums : gcAt M z 8 = np ∧ gcAt M z 9 = ni ∧ gcAt M z 11 = nm ∧ gcAt M z 12 = nn ∧ (gcAt M z 7 = nr ∨ gcAt M z 7 = 0 ∧ e = 0)
  levels : items M (gcAt M z 5) = items M o
  rules : ∀ c < gcAt M z 7, grAt M (gcAt M z 4 + c) 0 = gcAt M (b (t + 16 * c + 12)) 0 ∧ grAt M (gcAt M z 4 + c) 1 = gcAt M (b (t + 16 * c + 12)) 12

def recNumsP (x : Nat) (np ni nm nn nr o t z e : Exp) : Stmt :=
  need (gcE z 8 ≐ np ⋏ gcE z 9 ≐ ni ⋏ gcE z 11 ≐ nm ⋏ gcE z 12 ≐ nn ⋏ (gcE z 7 ≐ nr).or (gcE z 7 ≐ #0 ⋏ e ≐ #0) ⋏ L .dw (gcE z 5) ≐ L .dw o) ;;
  eqCellsP x .dw (gcE z 5 ⊞ #1) (o ⊞ #1) (L .dw o) ;;
  forP x (gcE z 7) (x + 1 ≔ L .bs (t ⊞ .shl 4 (&x) ⊞ #12) ;;
    need (grE (gcE z 4 ⊞ &x) 0 ≐ gcE (&(x + 1)) 0 ⋏ grE (gcE z 4 ⊞ &x) 1 ≐ gcE (&(x + 1)) 12))

theorem recNums_ok (hM : ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i) (hb : ∀ i, rd m .bs i = b i) {np ni nm nn nr o t z e : Exp} {vp vi vm vn vr vo vt vz ve : Nat}
    (hp : Is m l x np vp) (hi : Is m l x ni vi) (hm : Is m l x nm vm) (hn : Is m l x nn vn) (hr : Is m l x nr vr) (ho : Is m l x o vo) (ht : Is m l x t vt)
    (hz : Is m l x z vz) (he : Is m l x e ve) (ho' : vo < 2 ^ 32) : Shows P m x (recNumsP x np ni nm nn nr o t z e) l (RecNums M b vp vi vm vn vr vo vt vz ve) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM .gc (by decide) _
  have gr : ∀ j i, grAt m j i = grAt M j i := fun j i => hM .gr (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := hM .dw (by decide)
  have g32 : ∀ j i, gcAt M j i < 2 ^ 32 := fun j i => rd_lt M .gc _
  refine Shows.weaken (F := ((gcAt M vz 8 = vp ∧ gcAt M vz 9 = vi ∧ gcAt M vz 11 = vm ∧ gcAt M vz 12 = vn ∧ (gcAt M vz 7 = vr ∨ gcAt M vz 7 = 0 ∧ ve = 0)) ∧
    rd M .dw (gcAt M vz 5) = rd M .dw vo) ∧ (∀ j < rd M .dw vo, rd m .dw (gcAt M vz 5 + 1 + j) = rd m .dw (vo + 1 + j)) ∧
    ∀ c < gcAt M vz 7, grAt M (gcAt M vz 4 + c) 0 = gcAt M (b (vt + 16 * c + 12)) 0 ∧ grAt M (gcAt M vz 4 + c) 1 = gcAt M (b (vt + 16 * c + 12)) 12) ?_ ?_
  · refine .both (.need fun h => ?_) fun l1 L1 _ => .both (eqCells ⟨?_⟩ ⟨?_⟩ ⟨?_⟩ ?_) fun l2 L2 _ => .all (Nat.le_refl _) (fun l' L => by rw [gcE_eval, hz.get l' ((L1.trans L2).trans L), gc]) (by have := g32 vz 7; omega) fun c hc l3 L3 e3 => ?_
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      simp only [Cnd.holds, gcE_eval] at h1 h2 h3 h4 h5 h6
      ev [gcE_eval, hp.self, hi.self, hm.self, hn.self, hr.self, ho.self, hz.self, he.self, gc, dw] at h1 h2 h3 h4 h5 h6
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    · intro l' L
      have := g32 vz 5
      simp only [Exp.eval, gcE_eval, hz.get l' (L1.trans L), gc]; omega
    · intro l' L
      simp only [Exp.eval, ho.get l' (L1.trans L)]; omega
    · intro l' L
      ev [ho.get l' (L1.trans L), dw]
    · have : rd M .dw vo < 2 ^ 32 := rd_lt M .dw _
      omega
    · have L3' := (L1.trans L2).trans L3
      refine .let_ (by omega) fun l4 L4 e4 => .need fun h => ?_
      have L4' := L3'.trans (L4.mono (by omega))
      have e5 : l4 x = c := (L4 x (by omega)).trans e3
      ev [ht.get l3 L3', e3] at e4; simp only [hb] at e4
      have := g32 vz 4; have := g32 vz 7
      have e6 : (gcE z 4 ⊞ &x).eval m l4 = gcAt M vz 4 + c := by simp only [Exp.eval, gcE_eval, hz.get l4 L4', gc, e5]; omega
      obtain ⟨h1, h2⟩ := h
      simp only [Cnd.holds, grE_eval, gcE_eval, e6, gc, gr] at h1 h2
      simp only [Exp.eval, e4] at h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [dw] at h3
    exact ⟨h1, by rw [items, items, h2]; exact List.map_congr_left fun j hj => h3 j (List.mem_range.mp hj), h4⟩

structure Sums (b : Nat → Nat) (q : Nat) (off mo : Nat → Nat) : Prop where
  zero : off 0 = 0 ∧ mo 0 = 0
  offs : ∀ g ≤ b (q + 6), off (g + 1) = off g + groupCount b q g
  mos : ∀ g ≤ b (q + 6), ∀ s < groupCount b q g, mo (off g + s + 1) = mo (off g + s) + ctorCount b (groupTypes b q g) s

theorem Sums.first_le {b : Nat → Nat} {q : Nat} {off mo : Nat → Nat} (h : Sums b q off mo) : ∀ {g : Nat}, g < b (q + 6) + 1 → g ≠ 0 → b (q + 3) ≤ off g
  | 0, _, h0 => absurd rfl h0
  | 1, _, _ => by rw [h.offs 0 (Nat.zero_le _), h.zero.1]; exact Nat.le_add_left _ _
  | g + 2, hg, _ => by rw [h.offs (g + 1) (by omega)]; exact Nat.le_add_right_of_le (h.first_le (by omega) (Nat.succ_ne_zero g))

def offAt (b : Nat → Nat) (q g : Nat) : Nat := b (b (q + 17) + g)
def moAt (b : Nat → Nat) (q j : Nat) : Nat := b (b (q + 16) + j)

structure FirstLevels (M : Mem) (o o' e : Nat) : Prop where
  few : e < 2
  length : rd M .dw o = rd M .dw o' + e
  same : ∀ j < rd M .dw o', rd M .dw (o + 1 + e + j) = rd M .dw (o' + 1 + j)

def moreLevels (M : Mem) (b : Nat → Nat) (q : Nat) : Nat :=
  rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5) - rd M .dw (gcAt M (typeRow b (b (q + 4)) 0) 5)

structure HeadSays (M : Mem) (b : Nat → Nat) (q : Nat) : Prop where
  sums : Sums b q (offAt b q) (moAt b q)
  total : offAt b q (b (q + 6) + 1) = b (q + 9)
  first : FirstLevels M (gcAt M (recRow b (b (q + 10)) 0) 5) (gcAt M (typeRow b (b (q + 4)) 0) 5) (moreLevels M b q)
  recs : ∀ g ≤ b (q + 6), ∀ s < groupCount b q g, let p := groupTypes b q g
    RecNums M b (b (q + 1)) (gcAt M (typeRow b p s) 9) (b (q + 9)) (moAt b q (b (q + 9))) (ctorCount b p s) (gcAt M (recRow b (b (q + 10)) 0) 5)
      (b (p + 16 * s + 4)) (recRow b (b (q + 10)) (offAt b q g + s)) (moreLevels M b q)

def at_ (q : Exp) (k : Nat) : Exp := L .bs (q ⊞ #k)

def recHeadP (x : Nat) (q : Exp) : Stmt :=
  x ≔ at_ q 10 ;; x + 1 ≔ at_ q 16 ;; x + 2 ≔ at_ q 17 ;; x + 3 ≔ at_ q 9 ;;
  x + 4 ≔ gcE (at_ (&x) 2) 5 ;; x + 5 ≔ gcE (at_ (at_ q 4) 11) 5 ;; x + 6 ≔ L .dw (&(x + 4)) ⊟ L .dw (&(x + 5)) ;;
  need (&(x + 6) ≺ #2 ⋏ L .bs (&(x + 2)) ≐ #0 ⋏ L .bs (&(x + 1)) ≐ #0 ⋏ L .bs (&(x + 2) ⊞ at_ q 6 ⊞ #1) ≐ &(x + 3)) ;;
  eqCellsP (x + 7) .dw (&(x + 4) ⊞ #1 ⊞ &(x + 6)) (&(x + 5) ⊞ #1) (L .dw (&(x + 5))) ;;
  forP (x + 7) (at_ q 6 ⊞ #1) (pickP (x + 8) (&(x + 7) ≐ #0) q (at_ q 7 ⊞ .shl 4 (&(x + 7)) ⊟ #16) ;;
    x + 9 ≔ at_ (&(x + 8)) 3 ;; x + 10 ≔ L .bs (&(x + 2) ⊞ &(x + 7)) ;;
    need (L .bs (&(x + 2) ⊞ &(x + 7) ⊞ #1) ≐ &(x + 10) ⊞ &(x + 9)) ;;
    forP (x + 11) (&(x + 9)) (x + 12 ≔ at_ (&(x + 8)) 4 ⊞ .shl 4 (&(x + 11)) ;; x + 13 ≔ &(x + 10) ⊞ &(x + 11) ;; x + 14 ≔ at_ (&(x + 12)) 3 ;;
      need (L .bs (&(x + 1) ⊞ &(x + 13) ⊞ #1) ≐ L .bs (&(x + 1) ⊞ &(x + 13)) ⊞ &(x + 14)) ;;
      x + 15 ≔ L .bs (&x ⊞ .shl 4 (&(x + 13)) ⊞ #2) ;;
      recNumsP (x + 16) (at_ q 1) (gcE (at_ (&(x + 12)) 11) 9) (&(x + 3)) (L .bs (&(x + 1) ⊞ &(x + 3))) (&(x + 14)) (&(x + 4)) (at_ (&(x + 12)) 4) (&(x + 15)) (&(x + 6))))

theorem group_cells (b : Nat → Nat) (q : Nat) (g k : Nat) (hk : k = 3 ∨ k = 4) :
    b ((if g = 0 then q else b (q + 7) + 16 * (g - 1)) + k) = if k = 3 then groupCount b q g else groupTypes b q g := by
  rcases hk with rfl | rfl <;> cases g <;> simp [groupCount, groupTypes]

theorem recHeadP_ok (hM : ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i) (hb : ∀ i, rd m .bs i = b i) {qe : Exp} {q : Nat} (hq : Is m l x qe q) :
    Shows P m x (recHeadP x qe) l (HeadSays M b q) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := hM .dw (by decide)
  have g32 : ∀ j i, gcAt M j i < 2 ^ 32 := fun j i => rd_lt M .gc _
  have d32 : ∀ i, rd M .dw i < 2 ^ 32 := fun i => rd_lt M .dw _
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have atq : ∀ {l' y} (_ : Below x l l') (_ : x ≤ y) k, Is m l' y (at_ qe k) (b (q + k)) := fun L hy k => ⟨fun l'' L' => by
    ev [at_, hq.get l'' (L.trans (L'.mono hy))]; simp only [hb]⟩
  refine .def_ (atq (.refl _ _) (Nat.le_refl _) 10) fun l1 L1 v0 => .def_ (atq L1 (by omega) 16) fun l2 L2 v1 => ?_
  have L2' : Below x l l2 := L1.trans (L2.mono (by omega))
  refine .def_ (atq L2' (by omega) 17) fun l3 L3 v2 => ?_
  have L3' : Below x l l3 := L2'.trans (L3.mono (by omega))
  refine .def_ (atq L3' (by omega) 9) fun l4 L4 v3 => ?_
  have L4' : Below x l l4 := L3'.trans (L4.mono (by omega))
  have v0 := ((v0.mono L2 (by omega)).mono L3 (by omega)).mono L4 (Nat.le_succ _)
  have v1 := (v1.mono L3 (by omega)).mono L4 (Nat.le_succ _)
  have v2 := v2.mono L4 (Nat.le_succ _)
  refine .def_ (v := gcAt M (recRow b (b (q + 10)) 0) 5) ⟨fun l' L => ?_⟩ fun l5 L5 v4 => ?_
  · rw [gcE_eval, gc]; ev [at_, v0.loc L]; simp only [hb]; rfl
  have L5' : Below x l l5 := L4'.trans (L5.mono (by omega))
  refine .def_ (v := gcAt M (typeRow b (b (q + 4)) 0) 5) ⟨fun l' L => ?_⟩ fun l6 L6 v5 => ?_
  · rw [gcE_eval, gc]; ev [at_, hq.get l' (L5'.trans (L.mono (by omega)))]; simp only [hb]; rfl
  have L6' : Below x l l6 := L5'.trans (L6.mono (by omega))
  have v4 := v4.mono L6 (Nat.le_succ _)
  generalize ho : gcAt M (recRow b (b (q + 10)) 0) 5 = o at v4
  generalize ho' : gcAt M (typeRow b (b (q + 4)) 0) 5 = o' at v5
  refine .def_ (v := (rd M .dw o + 2 ^ 64 - rd M .dw o') % 2 ^ 64) ⟨fun l' L => ?_⟩ fun l7 L7 v6 => ?_
  · ev [v4.loc L, v5.loc L, dw]
  have L7' : Below x l l7 := L6'.trans (L7.mono (by omega))
  have L47 := L5.trans ((L6.trans (L7.mono (by omega))).mono (by omega))
  have v0 := v0.mono L47 (y := x + 7) (by omega)
  have v1 := v1.mono L47 (y := x + 7) (by omega)
  have v2 := v2.mono L47 (y := x + 7) (by omega)
  have v3 := v3.mono L47 (y := x + 7) (by omega)
  have v4 := v4.mono L7 (Nat.le_succ _)
  have v5 := v5.mono L7 (Nat.le_succ _)
  clear L1 L2 L3 L4 L5 L6 L7 L47 L2' L3' L4' L5' L6'
  generalize he : (rd M .dw o + 2 ^ 64 - rd M .dw o') % 2 ^ 64 = e at v6
  refine Shows.weaken (F := (e < 2 ∧ offAt b q 0 = 0 ∧ moAt b q 0 = 0 ∧ offAt b q (b (q + 6) + 1) = b (q + 9)) ∧
    (∀ j < rd M .dw o', rd m .dw (o + 1 + e + j) = rd m .dw (o' + 1 + j)) ∧ ∀ g < b (q + 6) + 1,
      offAt b q (g + 1) = offAt b q g + groupCount b q g ∧ ∀ s < groupCount b q g,
        moAt b q (offAt b q g + s + 1) = moAt b q (offAt b q g + s) + ctorCount b (groupTypes b q g) s ∧
        RecNums M b (b (q + 1)) (gcAt M (typeRow b (groupTypes b q g) s) 9) (b (q + 9)) (moAt b q (b (q + 9))) (ctorCount b (groupTypes b q g) s) o
          (b (groupTypes b q g + 16 * s + 4)) (recRow b (b (q + 10)) (offAt b q g + s)) e) ?_ ?_
  · refine .lower (k := x + 7) (.both (.need fun h => ?_) fun l8 L8 ⟨e2, _⟩ => .both (eqCells ⟨?_⟩ ⟨?_⟩ ⟨?_⟩ ?_) fun l9 L9 _ => ?_) (by omega)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [Cnd.holds] at h1 h2 h3 h4
      ev [v1.s, v2.s, v3.s, v6.s, (atq L7' (y := x + 7) (by omega) 6).self] at h1 h2 h3 h4; simp only [hb] at h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    · intro l' L
      have := g32 (recRow b (b (q + 10)) 0) 5
      simp only [Exp.eval, v4.loc (L8.trans L), v6.loc (L8.trans L)]; omega
    · intro l' L
      have := g32 (typeRow b (b (q + 4)) 0) 5
      simp only [Exp.eval, v5.loc (L8.trans L)]; omega
    · intro l' L
      ev [v5.loc (L8.trans L), dw]
    · have := d32 o'; omega
    have L79 := L8.trans L9
    have V : ∀ {l' y}, Below (x + 7) l7 l' → x + 7 ≤ y → Is m l' y (&x) (b (q + 10)) ∧ Is m l' y (&(x + 1)) (b (q + 16)) ∧ Is m l' y (&(x + 2)) (b (q + 17)) ∧
        Is m l' y (&(x + 3)) (b (q + 9)) ∧ Is m l' y (&(x + 4)) o ∧ Is m l' y (&(x + 6)) e ∧ ∀ k, Is m l' y (at_ qe k) (b (q + k)) := fun L hy =>
      ⟨v0.mono L hy, v1.mono L hy, v2.mono L hy, v3.mono L hy, v4.mono L hy, v6.mono L hy, atq (L7'.trans (L.mono (by omega))) (by omega)⟩
    refine .all (Nat.le_refl _) (fun l' L => ?_) (by have := b32 (q + 6); omega) fun g hg l10 L10 e10 => ?_
    · have := b32 (q + 6)
      simp only [Exp.eval, ((V (L79.trans L) (Nat.le_refl _)).2.2.2.2.2.2 6).get l' (.refl _ _)]; omega
    have L10' := L79.trans L10
    have q6 := b32 (q + 6); have q7 := b32 (q + 7)
    refine .pick (v := if g = 0 then q else b (q + 7) + 16 * (g - 1)) (fun hc => ?_) (fun hc => ?_) fun l11 L11 w8 => ?_
    · have hc : l10 (x + 7) = 0 := hc
      rw [if_pos (e10.symm.trans hc)]
      exact hq.get _ (L7'.trans (L10'.mono (by omega)))
    · have hc : ¬ l10 (x + 7) = 0 := hc
      rw [if_neg (by omega)]
      simp only [Exp.eval, ((V L10' (Nat.le_refl _)).2.2.2.2.2.2 7).get _ (.refl _ _), e10]; omega
    have L11' := L10'.trans (L11.mono (by omega))
    have w7 : Is m l11 (x + 9) (&(x + 7)) g := .var (by omega) ((L11 _ (by omega)).trans e10)
    refine .def_ (v := groupCount b q g) ⟨fun l' L => ?_⟩ fun l12 L12 w9 => ?_
    · ev [at_, w8.loc L]; simp only [hb]; exact group_cells b q g 3 (.inl rfl)
    refine .def_ (v := offAt b q g) ⟨fun l' L => ?_⟩ fun l13 L13 w10 => ?_
    · ev [w7.loc (L12.trans (L.mono (by omega))), (V L11' (y := x + 9) (by omega)).2.2.1.loc (L12.trans (L.mono (by omega)))]; simp only [hb]; rfl
    have L1113 := L12.trans (L13.mono (by omega))
    have L13' := L11'.trans (L1113.mono (by omega))
    have w7 := w7.mono L1113 (y := x + 11) (by omega)
    have w8 := w8.mono L1113 (y := x + 11) (by omega)
    have w9 := w9.mono L13 (Nat.le_succ _)
    have n32 : groupCount b q g < 2 ^ 32 := by cases g <;> exact b32 _
    refine .lower (k := x + 11) (.both (.need fun h => ?_) fun l14 L14 _ => ?_) (by omega)
    · simp only [Cnd.holds] at h
      ev [(V L13' (y := x + 11) (by omega)).2.2.1.s, w7.s, w9.s, w10.s] at h; simp only [hb] at h
      have := b32 (b (q + 17) + g)
      rw [show offAt b q g = b (b (q + 17) + g) from rfl] at h ⊢
      exact h.trans (Nat.mod_eq_of_lt (by omega))
    refine .all (Nat.le_refl _) (w9.mono L14 (Nat.le_refl _)).get (by omega) fun s hs l15 L15 e15 => ?_
    have L15' := L13'.trans ((L14.trans L15).mono (by omega))
    have w8 := w8.mono (L14.trans L15) (y := x + 12) (by omega)
    have w10 := w10.mono (L14.trans L15) (y := x + 12) (by omega)
    have w11 : Is m l15 (x + 12) (&(x + 11)) s := .var (by omega) e15
    have p32 : groupTypes b q g < 2 ^ 32 := by cases g <;> exact b32 _
    have o32 : offAt b q g < 2 ^ 32 := b32 _
    refine .def_ (v := groupTypes b q g + 16 * s) ⟨fun l' L => ?_⟩ fun l16 L16 w12 => .def_ (v := offAt b q g + s) ⟨fun l' L => ?_⟩ fun l17 L17 w13 => ?_
    · have : (at_ (&(x + 8)) 4).eval m l' = groupTypes b q g := by ev [at_, w8.loc L]; simp only [hb]; exact group_cells b q g 4 (.inr rfl)
      simp only [Exp.eval, this, w11.loc L]; omega
    · simp only [Exp.eval, w10.loc (L16.trans (L.mono (by omega))), w11.loc (L16.trans (L.mono (by omega)))]; omega
    have w12 := w12.mono L17 (Nat.le_succ _)
    refine .def_ (v := ctorCount b (groupTypes b q g) s) ⟨fun l' L => ?_⟩ fun l18 L18 w14 => ?_
    · ev [at_, w12.loc L]; simp only [hb]; rfl
    have L18' := L15'.trans ((L16.trans ((L17.trans (L18.mono (by omega))).mono (by omega))).mono (by omega))
    have w12 := w12.mono L18 (Nat.le_succ _)
    have w13 := w13.mono L18 (Nat.le_succ _)
    refine .lower (k := x + 15) (.both (.need fun h => ?_) fun l19 L19 _ => ?_) (by omega)
    · simp only [Cnd.holds] at h
      ev [(V L18' (y := x + 15) (by omega)).2.1.s, w13.s, w14.s] at h; simp only [hb] at h
      have a1 := b32 (b (q + 16) + (offAt b q g + s))
      have a2 : ctorCount b (groupTypes b q g) s < 2 ^ 32 := b32 _
      show b (b (q + 16) + (offAt b q g + s) + 1) = b (b (q + 16) + (offAt b q g + s)) + _
      rw [h]; exact Nat.mod_eq_of_lt (by omega)
    have L19' := L18'.trans (L19.mono (by omega))
    have w12 := w12.mono L19 (Nat.le_refl _)
    have w13 := w13.mono L19 (Nat.le_refl _)
    refine .def_ (v := recRow b (b (q + 10)) (offAt b q g + s)) ⟨fun l' L => ?_⟩ fun l20 L20 w15 => ?_
    · ev [(V L19' (y := x + 15) (by omega)).1.loc L, w13.loc L]; simp only [hb]; rfl
    have L20' := L19'.trans (L20.mono (by omega))
    have w12 := w12.mono L20 (Nat.le_succ _)
    obtain ⟨-, u1, -, u3, u4, u6, uq⟩ := V L20' (y := x + 16) (by omega)
    refine recNums_ok hM hb (uq 1) ⟨fun l' L => ?_⟩ u3 ⟨fun l' L => ?_⟩ (w14.mono (L19.trans L20) (by omega)) u4 ⟨fun l' L => ?_⟩ w15 u6 (ho ▸ g32 _ _)
    · rw [gcE_eval, gc]; ev [at_, w12.loc L]; simp only [hb]; rfl
    · ev [u1.loc L, u3.loc L]; simp only [hb]; rfl
    · ev [at_, w12.loc L]; simp only [hb]
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    simp only [dw] at h5
    have a1 := g32 (recRow b (b (q + 10)) 0) 5
    have a2 := d32 o
    have a3 := d32 o'
    have e1 : rd M .dw o = rd M .dw o' + e := by omega
    have e2 : moreLevels M b q = e := by rw [moreLevels, ho, ho']; omega
    exact ⟨⟨⟨h2, h3⟩, fun g hg => (h6 g (by omega)).1, fun g hg s hs => ((h6 g (by omega)).2 s hs).1⟩, h4, by rw [ho, ho', e2]; exact ⟨h1, e1, h5⟩,
      fun g hg s hs => by rw [ho, e2]; exact ((h6 g (by omega)).2 s hs).2⟩

end Soulgem.R.Blk
