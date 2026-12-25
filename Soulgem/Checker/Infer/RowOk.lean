module

public import Soulgem.Checker.Infer.BinderOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {k n I I' F sp : Nat} {m m' : Mem} {G G' : Ghost}
  {E E' τ τ' : Nat → Nat} {tt : Tree} {t r : Nat} {P : Named B → Tree → Prop}

theorem Jd.congr (h : Jd m G B n E τ I tt P) (e : ∀ i, tt.reads i → E i = E' i ∧ τ i = τ' i) : Jd m G B n E' τ' I tt P :=
  fun o ps us hi W ρ he hs => h o ps us hi W ρ ⟨he.closed, fun i h1 => by
    obtain ⟨e1, e2⟩ := e i h1; rw [e1, e2]; exact he.entry i h1⟩ hs

theorem Jd.plain (h : Jd m G B n E τ I tt P) (hp : ∀ ps us, tt.instL ps us = tt) (hi : (G.inst I).isSome) :
    Jd m G B n E τ I' tt P := fun o ps us _ W ρ he hs => by
  obtain ⟨⟨a, b⟩, hx⟩ := Option.isSome_iff_exists.mp hi
  have := h o a b hx W ρ he
  rw [hp] at this hs ⊢; exact this hs

theorem mask_bit {a c i : Nat} (hc : i < c) (h : a.testBit i) : a % 2 ^ c ≠ 0 := fun h0 => by
  have := Nat.testBit_mod_two_pow a c i
  rw [h0, Nat.zero_testBit, h, decide_eq_true hc] at this; exact absurd this (by decide)

theorem mask_none (T : TermOk m G t tt) (h0 : rd m .mk t % 2 ^ 31 = 0) (i : Nat) : ¬ tt.reads i := fun hi => by
  have hw : (rd m .mk t).testBit 30 = false := by
    cases h : (rd m .mk t).testBit 30 with
    | false => rfl
    | true => exact absurd h0 (mask_bit (by decide) h)
  obtain ⟨h1, h2⟩ := (T.mask hw i).mp hi
  exact mask_bit (Nat.lt_trans h1 (by decide)) h2 h0

theorem from_le {i : Nat} (T : TermOk m G t tt) (hi : tt.reads i) : from_ m t ≤ i := by
  unfold from_
  cases h : (rd m .mk t).testBit 30 with
  | true => exact Nat.zero_le _
  | false =>
    obtain ⟨h1, h2⟩ := (T.mask h i).mp hi
    refine Nat.le_of_not_lt fun h3 => (ctz_spec (mask_bit (Nat.lt_trans h1 (by decide)) h2)).2.2 i h3 h2

theorem from_lt (T : TermOk m G t tt) (hr : ∀ i, tt.reads i → i < n) (h0 : rd m .mk t % 2 ^ 31 ≠ 0) : from_ m t ≤ n := by
  unfold from_
  cases h : (rd m .mk t).testBit 30 with
  | true => exact Nat.zero_le _
  | false =>
    have h64 : rd m .mk t % 2 ^ 31 % 2 ^ 64 ≠ 0 := by
      rwa [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    obtain ⟨a1, a2, a3⟩ := ctz_spec h64
    rw [ctz_low h0 (by decide), Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at a1
    have : ctz (rd m .mk t) ≠ 30 := fun e => by rw [e, h] at a1; exact absurd a1.2 (by decide)
    show ctz (rd m .mk t) ≤ n
    exact Nat.le_of_lt (hr _ ((T.mask h _).mpr ⟨by omega, a1.2⟩))

theorem RowP.ty (h : rd m .nd t / 2 ^ 62 ≠ 1) : RowP (B := B) m G t r = fun N => HasTy m G N r := by
  funext N W s; exact ite_eq_right h

theorem RowP.all (h : rd m .nd t / 2 ^ 62 = 1) : RowP (B := B) m G t r = fun N => HasAll N fun W T => Fill m G W r T := by
  funext N W s; exact ite_eq_left h

def RowQ (m : Mem) (G : Ghost) (t r : Nat) : Nat → Named B → Tree → Prop :=
  if rd m .mk t % 2 ^ 31 = 0 then fun N => HasTy m G N r else RowP m G t r

theorem RowQ.ty (h : rd m .nd t / 2 ^ 62 = 1 → rd m .mk t % 2 ^ 31 = 0) : RowQ (B := B) m G t r = fun N => HasTy m G N r := by
  unfold RowQ; split
  · rfl
  · next h0 => exact RowP.ty (mt h h0)

theorem TyKey.row (K : TyKey m G t tt k n E τ I)
    (hI : Inv m G B) (ht : G.term t = some tt) (at0 : tt.atoms = ∅) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n) :
    RowOk m G B t k r ↔ Is m r ∧ Got m G B n E τ I tt (RowQ m G t r) := by
  have T := hI.terms t tt ht
  have t31 := T.id
  have x : ExactRow m G B t k r := fun u _ _ _ _ _ _ e => absurd e (by omega)
  rw [RowOk, and_iff_left x]
  unfold KeyRow RowQ
  obtain ⟨E₁, I₁, hk, h⟩ := K
  have hi₁ := (hI.hist _ _ hk).2.2
  by_cases h0 : rd m .mk t % 2 ^ 31 = 0
  · rw [ite_eq_left h0] at h ⊢
    have no := mask_none T h0
    have any : ∀ {N E E' τ τ' I P}, Jd m G B N E τ I tt P → Jd m G B N E' τ' I tt P := fun h =>
      h.congr fun i hi => absurd hi (no i)
    constructor
    · intro R
      obtain ⟨a1, a2, a3⟩ := R tt E₁ I₁ ht hk
      rw [ite_eq_left h0] at a3
      rcases h with rfl | h
      · exact ⟨a1, a2, fun N _ => any (a3.2 N)⟩
      · exact ⟨a1, Stat.plain h a2 c.inst, fun N _ => (any (a3.2 N)).plain h hi₁⟩
    · rintro ⟨a1, a2, a3⟩ tt' E₂ I₂ ht' hk'
      cases ht.symm.trans ht'
      cases hk.symm.trans hk'
      rw [ite_eq_left h0]
      have a4 : ∀ N, Jd m G B N (fun _ => 0) (fun _ => 0) I tt (HasTy m G N r) := fun N => (a3 0 (Nat.zero_le _)).closed no at0
      rcases h with rfl | h
      · exact ⟨a1, a2, no, a4⟩
      · exact ⟨a1, Stat.plain h a2 hi₁, no, fun N => (a4 N).plain h c.inst⟩
  · rw [ite_eq_right h0] at h ⊢
    obtain ⟨rfl, h1, h2, h3⟩ := h
    have ne : ∀ j < n - from_ m t, E₁ (2 * j) ≠ 0 := fun j hj => by
      have := (h3 (from_ m t + j) (by omega) (Nat.le_add_right _ _)).1
      rw [typesOf, Nat.add_sub_cancel_left] at this
      rw [this]; exact Nat.pos_iff_ne_zero.mp (c.is _ (by omega)).2.1
    have e : ∀ i, tt.reads i → valsOf E₁ (from_ m t) i = E i ∧ typesOf E₁ (from_ m t) i = τ i := fun i hi =>
      (h3 i (hr i hi) (from_le T hi)).symm
    constructor
    · intro R
      obtain ⟨a1, a2, a3⟩ := R tt E₁ I₁ ht hk
      rw [ite_eq_right h0] at a3
      exact ⟨a1, a2, fun N hN => ((a3 n h1 h2 ne).2 N hN).congr e⟩
    · rintro ⟨a1, a2, a3⟩ tt' E₂ I₂ ht' hk'
      cases ht.symm.trans ht'
      cases hk.symm.trans hk'
      rw [ite_eq_right h0]
      refine ⟨a1, a2, fun n' b1 b2 b3 => ?_⟩
      obtain rfl : n' = n := by
        rcases Nat.lt_trichotomy n' n with h | h | h
        · exact absurd b2 (ne _ (by omega))
        · exact h
        · exact absurd h2 (b3 _ (by omega))
      refine ⟨fun i hi => ?_, fun N hN => (a3 N hN).congr fun i hi => (e i hi).imp Eq.symm Eq.symm⟩
      rw [(e i hi).1, (e i hi).2]; exact c.is i (hr i hi)

theorem TyKey.step (K : TyKey m G t tt k n E τ I) (g : Grow m G m' G') : TyKey m' G' t tt k n E τ I := by
  obtain ⟨E₁, I₁, h1, h2⟩ := K
  refine ⟨E₁, I₁, g.ghost.hist h1, ?_⟩
  simp only [from_, g.fixed .mk (by simp)] at h2 ⊢; exact h2

theorem row_SI (H : Hosts B) (hI : Inv m G B) (hq : ∀ c, c ∉ [Col.gk, .gt, .gv] → ∀ i, rd m' c i = rd m c i)
    (h1 : ∀ i, (∀ c ∈ [Col.gk, .gt, .gv], rd m' c i = rd m c i) ∨
      rd m' .gt i ≤ ser m ∧ RowOk m G B (rd m' .gk i) (rd m' .gt i) (rd m' .gv i)) : SI m G B m' G F sp := by
  have q : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i := fun c hc _ => hq c (by revert hc; cases c <;> decide)
  have g : ∀ i, rd m' .gl i = rd m .gl i := hq .gl (by decide)
  have K : Grow m G m' G := own_grow q fun i _ _ _ => g i
  have p : Pairs m m' := ⟨Nat.le_of_eq (g 8).symm, fun j _ => ⟨hq .oa (by decide) j, hq .ob (by decide) j⟩⟩
  have hs : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G I t := stat_own q fun i _ _ _ => g i
  have R := H.get hI.tabs
  have f : ∀ {t k r}, RowOk m G B t k r → RowOk m' G B t k r := fun h =>
    h.fwd K hI.vals p hs (fun _ => id) fun x hx => (hI.hist _ x hx).2.2
  have es : ser m' = ser m := g 2
  exact {
    step := own_step H hI q (fun i _ _ _ => g i) p {
      term := fun t tt ht => ⟨(R.term t tt ht).1, (R.term t tt ht).2.same rfl fun c hc => hq c (by revert hc; cases c <;> decide)⟩
      sorts := R.sorts
      kept := fun i => by
        rw [es]
        rcases h1 i with h | h
        · rw [h .gk (by simp), h .gt (by simp), h .gv (by simp)]; exact ⟨(R.kept i).1, f (R.kept i).2⟩
        · exact ⟨h.1, f h.2⟩
      blank := (hq .m4 (by decide) 1).trans R.blank
      types := fun v iv h0 => by
        have iv : Is m v := ⟨iv.1, Nat.lt_of_lt_of_eq iv.2 (g 0)⟩
        rw [hq .m4 (by decide)] at h0 ⊢
        obtain ⟨a, b⟩ := R.types v iv h0
        exact ⟨K.is a, b.fwd K hI.vals iv a⟩ }
    tc := fun i _ => hq .tc (by decide) i
    kept := fun i _ _ _ => hq .cx (by decide) i
    pairs := p
    me := g 9
    seen := hs }

theorem kept_SI (H : Hosts B) (hI : Inv m G B) {i : Nat} (ht : t < 2 ^ 32) (hk : k ≤ ser m) (hr : r < 2 ^ 32)
    (h : RowOk m G B t k r) : SI m G B (wr (wr (wr m .gk i t) .gt i k) .gv i r) G F sp := by
  have hk32 := Nat.lt_of_le_of_lt hk hI.ser
  refine row_SI H hI (fun c hc j => ?_) fun j => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc; simp [rd_wr, hc]
  · by_cases e : j % 2 ^ 32 = i % 2 ^ 32
    · refine .inr ?_
      simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and, e, ite_true]
      rw [Nat.mod_eq_of_lt (show t < Col.size .gk from ht), Nat.mod_eq_of_lt (show k < Col.size .gt from hk32),
        Nat.mod_eq_of_lt (show r < Col.size .gv from hr)]
      exact ⟨hk, h⟩
    · exact .inl fun c _ => by simp only [rd_wr, e, and_false, ite_false]

theorem st_SI (hI : Inv m G B) {F p x : Nat} (h : vsp m ≤ p) (h32 : p < 2 ^ 32) : SI m G B (wr m .st p x) G F sp :=
  .of (st_step hI h h32) (apart_wr (fun _ => by decide) fun h => by cases h) fun i _ _ => rd_wr_col (by decide) ..

theorem wide_bit {a : Nat} : a % 2 ^ 31 / 2 ^ 30 % 2 ^ 1 = 0 ↔ a.testBit 30 = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega

theorem key_wp {X : Fn → Stmt} (O : Outs0 B X) {Q : Mem → Loc → Prop} {l : Loc} (hI : Inv m G B) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (hme : rd m .gl 9 = I) (c : CtxOk m G n E τ I) (l0 : l 0 = t) (l1 : l 1 = n + 1)
    (hQ : ∀ m₁ G₁ key, (∀ F sp, SI m G B m₁ G₁ F sp) → TyKey m₁ G₁ t tt key n E τ I →
      Q m₁ (set (set l 4 (rd m .mk t % 2 ^ 31)) 5 key)) : wp (IP X) (fun _ => True) k keyS Q m l := by
  have hF := c.lt
  unfold border at hF
  have T := hI.terms t _ ht
  have en : (n + 1 + 2 ^ 64 - 1) % 2 ^ 64 = n := by omega
  have key : rd m .mk t % 2 ^ 31 ≠ 0 → TyKey m G t tt (rd m .tc (n - from_ m t) / 2 ^ 32) n E τ I := fun h0 => by
    have hf := from_lt T hr h0
    obtain ⟨E', h1, h2, h3⟩ := c.tys _ hf
    refine ⟨E', I, h1, ?_⟩
    rw [ite_eq_right h0]
    refine ⟨rfl, hf, h2, fun i hi hf => ?_⟩
    have := h3 (i - from_ m t) (by omega)
    rwa [Nat.add_sub_cancel' hf] at this
  refine wp_seq (wp_set (wp_ite (fun h0 => ?_) fun h0 => wp_ite (fun hw => wp_set ?_) fun hw => wp_set ?_)) <;> evloc at h0 <;>
    rw [l0] at h0
  · refine wp_ite (fun h1 => wp_set ?_) fun _ => ?_
    · evloc at h1
      rw [l0] at h1
      obtain ⟨E₀, he⟩ := hI.epoch
      evloc
      rw [l0]
      refine hQ m G (epoch m) (.refl hI) ⟨E₀, 1, he, ?_⟩
      rw [ite_eq_left h0]; exact .inr (T.plain (by rw [h1]; decide))
    · refine call_eq (fun j _ => ((O.outside j).instkey m G I hI c.inst).apart O.spares) (by simp only [me]; evloc; rw [hme]) ?_
      rintro m₁ r ⟨⟨G₁, E₀, S₁, h⟩, a⟩
      evloc
      rw [l0]
      refine hQ m₁ G₁ r (fun F sp => .all S₁ a) ⟨E₀, I, h, ?_⟩
      rw [(S₁ 0).grow.fixed .mk (by simp), ite_eq_left h0]; exact .inl rfl
  · simp only [wideE] at hw
    evloc at hw
    rw [l0] at hw
    have hw := (mt wide_bit.mpr hw)
    have e : from_ m t = 0 := by rw [from_, ite_eq_left (by simpa using hw)]
    evloc
    rw [l0, l1, en]
    have := key h0
    rw [e, Nat.sub_zero] at this
    exact hQ m G _ (.refl hI) this
  · simp only [wideE] at hw
    evloc at hw
    rw [l0] at hw
    have hw := wide_bit.mp (Classical.not_not.mp hw)
    have e : from_ m t = ctz (rd m .mk t) := by rw [from_, hw]; rfl
    have := from_lt T hr h0
    evloc
    rw [l0, l1, ctz_low h0 (by decide), show ((n + 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - ctz (rd m .mk t)) % 2 ^ 64 =
      n - ctz (rd m .mk t) by omega]
    have := key h0
    rw [e] at this
    exact hQ m G _ (.refl hI) this

theorem partE_wp {X : Fn → Stmt} {Q : Mem → Loc → Prop} {l : Loc} {x w i : Nat} {c c' : Col} (e : l 0 = t) (hi : i < 3)
    (hQ : Q m (set l x (rd m (if t < 2 ^ 30 then c else c') (idxOf (l w) * 3 + i)))) :
    wp (IP X) (fun _ => True) k (partE c c' x w i) Q m l := by
  have h31 : idxOf (l w) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have e1 : (l w / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf (l w) * 3 + i := by unfold idxOf at *; omega
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> evloc [e] at h <;>
    evloc [idxE, e1]
  · rwa [ite_eq_left h] at hQ
  · rwa [ite_eq_right h] at hQ

end Soulgem.R
