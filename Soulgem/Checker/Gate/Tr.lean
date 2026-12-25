module

public import Soulgem.Checker.Gate.Lang
public import Soulgem.Checker.Evaluate.R
public import Soulgem.Theory.Typing.Basics

@[expose] public section

namespace Soulgem.RO

def fill (e : R.Exp) : R.Exp → R.Exp
  | .lit n => .lit n
  | .var _ => e
  | .load c i => .load c (fill e i)
  | .add a b => .add (fill e a) (fill e b)
  | .sub a b => .sub (fill e a) (fill e b)
  | .shl k a => .shl k (fill e a)
  | .shr k a => .shr k (fill e a)
  | .low k a => .low k (fill e a)
  | .ctz a => .ctz (fill e a)
  | .drop a => .drop (fill e a)
  | .xor a b => .xor (fill e a) (fill e b)
  | .mul a b => .mul (fill e a) (fill e b)
  | .shrv a b => .shrv (fill e a) (fill e b)
  | .shlv a b => .shlv (fill e a) (fill e b)
  | .and a b => .and (fill e a) (fill e b)
  | .or a b => .or (fill e a) (fill e b)
  | .pop a => .pop (fill e a)
  | .text k i => .text k (fill e i)

variable {M : R.Mem}

theorem fill_eval (e p : R.Exp) (L : R.Loc) :
    (fill e p).eval M L = p.eval M fun _ => e.eval M L := by
  induction p <;> simp_all [fill, R.Exp.eval]

def word (e : R.Exp) : R.Exp := match e with
  | .load c i => if c.size ≤ 2 ^ 32 then .load c i else .low 32 (.load c i)
  | .low k e => if k ≤ 32 then .low k e else .low 32 (.low k e)
  | e => .low 32 e

theorem word_eval (e : R.Exp) (L : R.Loc) : (word e).eval M L = e.eval M L % 2 ^ 32 := by
  unfold word
  split
  · next c i =>
    split
    · next h => exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (R.rd_lt ..) h)).symm
    · rfl
  · next k e =>
    split
    · next h =>
      exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) h))).symm
    · rfl
  · rfl

section
variable (pc : Col → R.Exp) (pa : Nat → R.Exp)

def cols (M : R.Mem) : Mem := fun c i => .ofNat 32 ((pc c).eval M fun _ => i.toNat)
def arrays (M : R.Mem) : Scr := fun a i => .ofNat 32 ((pa a).eval M fun _ => i.toNat)

/-- Local `x` is local `2 * x + 1` of R; the even ones count the rounds of loops. -/
def Exp.tr : Exp → R.Exp
  | lit w => .lit w.toNat
  | var x => .var (2 * x + 1)
  | load c i => word (fill i.tr (pc c))
  | peek a i => word (fill i.tr (pa a))
  | add a b => .low 32 (.add a.tr b.tr)
  | sub a b => .low 32 (.sub a.tr b.tr)
  | and a b => .and a.tr b.tr
  | mul a b => .low 32 (.mul a.tr b.tr)

def Cnd.tr : Cnd → R.Cnd
  | eq a b => .eq (a.tr pc pa) (b.tr pc pa)
  | lt a b => .lt (a.tr pc pa) (b.tr pc pa)
  | and a b => .and a.tr b.tr
  | or a b => .or a.tr b.tr
  | not a => .not a.tr

def Stmt.tr (d : Nat) : Stmt → R.Stmt
  | skip => .skip
  | refuse => .refuse
  | set x e => .set (2 * x + 1) (e.tr pc pa)
  | seq s t => .seq (s.tr d) (t.tr d)
  | ite c s t => .ite (c.tr pc pa) (s.tr d) (t.tr d)
  | loop n c s => .seq (.set (2 * d) (n.tr pc pa)) <|
      .loop (.and (.lt (.lit 0) (.var (2 * d))) (c.tr pc pa)) <|
        .seq (.set (2 * d) (.sub (.var (2 * d)) (.lit 1))) (s.tr (d + 1))

end

def Rel (l : Loc) (L : R.Loc) : Prop := ∀ x, L (2 * x + 1) = (l x).toNat

theorem Rel.set {l : Loc} {L : R.Loc} (h : Rel l L) (x : Nat) {v : Word} {n : Nat} (e : n = v.toNat) :
    Rel (updL l x v) (R.set L (2 * x + 1) n) := fun y => by
  by_cases hy : y = x
  · simp [updL, R.set, hy, e]
  · simp [updL, R.set, hy, h y]

theorem Rel.count {l : Loc} {L : R.Loc} (h : Rel l L) (d n : Nat) : Rel l (R.set L (2 * d) n) := fun x => by
  simp [R.set, show 2 * x + 1 ≠ 2 * d by omega, h x]

section
variable {pc : Col → R.Exp} {pa : Nat → R.Exp} {l : Loc} {L : R.Loc}

theorem Exp.tr_eval (h : Rel l L) (e : Exp) :
    (e.tr pc pa).eval M L = (e.eval (cols pc M) (arrays pa M) l).toNat := by
  induction e with
  | lit w => rfl
  | var x => exact h x
  | load c i ih => simp only [tr, word_eval, fill_eval, ih, eval, cols, BitVec.toNat_ofNat]
  | peek a i ih => simp only [tr, word_eval, fill_eval, ih, eval, arrays, BitVec.toNat_ofNat]
  | add a b iha ihb =>
    simp only [tr, R.Exp.eval, iha, ihb, eval, BitVec.toNat_add]; omega
  | sub a b iha ihb =>
    have := (a.eval (cols pc M) (arrays pa M) l).isLt
    have := (b.eval (cols pc M) (arrays pa M) l).isLt
    simp only [tr, R.Exp.eval, iha, ihb, eval, BitVec.toNat_sub]; omega
  | and a b iha ihb => simp only [tr, R.Exp.eval, iha, ihb, eval, BitVec.toNat_and]
  | mul a b iha ihb =>
    simp only [tr, R.Exp.eval, iha, ihb, eval, BitVec.toNat_mul]
    exact Nat.mod_mod_of_dvd _ (by decide)

theorem Cnd.tr_holds (h : Rel l L) (c : Cnd) :
    (c.tr pc pa).holds M L ↔ c.holds (cols pc M) (arrays pa M) l := by
  induction c <;> simp_all [tr, holds, R.Cnd.holds, Exp.tr_eval h, BitVec.toNat_inj, BitVec.lt_def]

theorem Stmt.tr_ok {P : R.Fn → R.Stmt} (s : Stmt) {n d : Nat} (h : Rel l L) :
    R.wp P (· = M) n (s.tr pc pa d) (fun M' L' => M' = M ∧ (∀ i < d, L' (2 * i) = L (2 * i)) ∧
      (s.exec (cols pc M) (arrays pa M) l).go ∧ Rel (s.exec (cols pc M) (arrays pa M) l).l L') M L := by
  induction s generalizing l L n d with
  | skip => exact R.wp_skip ⟨rfl, fun _ _ => rfl, rfl, h⟩
  | refuse => exact R.wp_refuse rfl
  | set x e =>
    refine R.wp_set ⟨rfl, fun i _ => ?_, rfl, h.set x (e.tr_eval h)⟩
    simp [R.set, show 2 * i ≠ 2 * x + 1 by omega]
  | seq s t ihs iht =>
    refine R.wp_seq (R.wp_mono (ihs h) fun M' L' ⟨e, h1, h2, h3⟩ => ?_)
    subst e
    refine R.wp_mono (iht h3) fun M' L'' ⟨e, h4, h5, h6⟩ => ⟨e, fun i hi => (h4 i hi).trans (h1 i hi), ?_⟩
    simp only [exec, h2, ite_true]
    exact ⟨h5, h6⟩
  | ite c s t ihs iht =>
    refine R.wp_ite (fun hc => ?_) fun hc => ?_ <;> rw [c.tr_holds h] at hc <;> simp only [exec, hc, ite_true, ite_false]
    · exact ihs h
    · exact iht h
  | loop k c s ih =>
    refine R.wp_seq (R.wp_set ?_)
    refine R.wp_loop (fun M' L' => M' = M ∧ (∀ i < d, L' (2 * i) = L (2 * i)) ∧ L' (2 * d) < 2 ^ 64 ∧ ∃ l', Rel l' L' ∧
      iter (cols pc M) (arrays pa M) c (s.exec (cols pc M) (arrays pa M)) (L' (2 * d)) l' =
        (loop k c s).exec (cols pc M) (arrays pa M) l) ?_ ?_ ?_
    · refine ⟨rfl, fun i hi => by simp [R.set, show i ≠ d by omega], ?_, l, h.count d _, ?_⟩
      · have := (k.eval (cols pc M) (arrays pa M) l).isLt
        simp only [R.set, ite_true, k.tr_eval h]; omega
      · simp [R.set, exec, k.tr_eval h]
    · rintro j - _ L' ⟨rfl, h1, h4, l', h2, h3⟩ ⟨hc1, hc2⟩
      rw [c.tr_holds h2] at hc2
      have hc1 : 0 < L' (2 * d) := hc1
      obtain ⟨k', hk⟩ : ∃ k', L' (2 * d) = k' + 1 := ⟨_, (Nat.sub_add_cancel hc1).symm⟩
      have e : (L' (2 * d) + 2 ^ 64 - 1) % 2 ^ 64 = k' := by omega
      refine R.wp_seq (R.wp_set (R.wp_mono (ih (h2.count d _)) fun M' L'' ⟨e1, h5, h6, h7⟩ => ?_))
      have h8 : L'' (2 * d) = k' := by rw [h5 d (by omega)]; simp only [R.set, ite_true, R.Exp.eval, e]
      refine ⟨e1, fun i hi => ?_, by omega, _, h7, ?_⟩
      · rw [h5 i (by omega), ← h1 i hi]; simp [R.set, show i ≠ d by omega]
      · rw [← h3, hk, h8]; simp only [iter, hc2, h6, ite_true]
    · rintro M' L' ⟨e, h1, h4, l', h2, h3⟩ hc
      subst e
      refine ⟨rfl, h1, ?_⟩
      rw [← h3]
      cases hk : L' (2 * d) with
      | zero => exact ⟨rfl, h2⟩
      | succ k' =>
        have hc : ¬ c.holds (cols pc M') (arrays pa M') l' := fun h => hc ⟨by simp [R.Cnd.holds, R.Exp.eval, hk], (c.tr_holds h2).mpr h⟩
        simp only [iter, hc, ite_false]
        exact ⟨trivial, h2⟩

end

theorem Stmt.tr_wp {pc : Col → R.Exp} {pa : Nat → R.Exp} {P : R.Fn → R.Stmt} {s : Stmt} {Q : Post} {n : Nat} {l : Loc}
    {L : R.Loc} (h : Rel l L) (hs : s.wp (fun _ => True) Q (cols pc M) (arrays pa M) l) :
    R.wp P (· = M) n (s.tr pc pa 0)
      (fun M' L' => M' = M ∧ ∃ l', Rel l' L' ∧ Q (cols pc M) (arrays pa M) l') M L := by
  refine R.wp_mono (s.tr_ok h) fun M' L' ⟨e, _, h1, h2⟩ => ⟨e, _, h2, ?_⟩
  simpa only [wp, h1, ite_true] using hs

end Soulgem.RO
