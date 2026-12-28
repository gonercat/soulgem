module

public import Soulgem.Checker.Evaluate.ApplyOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost}
  {t k F I sp : Nat} {tt : Tree} {E : Nat → Nat}

theorem World.Good.val {w : World B} {A v b : Tree} (h : w.Good (.letE A v b)) : w.Good v :=
  have hp : Supp B (.letE A v b) v := .of_sub (fun _ h => .inl (.inr h)) (fun _ h => .inl (.inr h))
  ⟨hp.sat h.1, .inl ⟨_, (Judge.Lawful.letE_parts h.2).2⟩⟩

theorem Kept.of_eq (h : ∀ i, rd m' .cx i = rd m .cx i) : Kept m m' F sp := fun _ _ i _ _ => h i

theorem Kept.trans (h : Kept m m' F sp) (h' : Kept m' m'' F sp) : Kept m m'' F sp :=
  fun a b i c d => (h' a b i c d).trans (h a b i c d)

theorem ctz_low {a c : Nat} (h : a % 2 ^ c ≠ 0) (hc : c ≤ 64) : ctz (a % 2 ^ c) = ctz a := by
  have h1 : (a % 2 ^ c) % 2 ^ 64 ≠ 0 := by
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) hc))]
  obtain ⟨a1, a2, a3⟩ := ctz_spec h1
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at a1
  have h2 : a % 2 ^ 64 ≠ 0 := fun h => by
    have := Nat.testBit_mod_two_pow a 64 (ctz (a % 2 ^ c))
    rw [h, Nat.zero_testBit, a1.2, decide_eq_true a2] at this; exact absurd this (by decide)
  obtain ⟨b1, -, b3⟩ := ctz_spec h2
  rcases Nat.lt_trichotomy (ctz (a % 2 ^ c)) (ctz a) with h | h | h
  · exact absurd a1.2 (b3 _ h)
  · exact h
  · refine absurd ?_ (a3 _ h)
    rw [Nat.testBit_mod_two_pow, b1, decide_eq_true (Nat.lt_trans h a1.1)]; rfl

theorem KeyOk.cl (hI : Inv m G B) (h : KeyOk G tt k E I) (hi : (G.inst I).isSome) {E' : Nat → Nat} {I' : Nat}
    (hk : G.hist k = some (E', I')) {w : Named B} {s : Tree} :
    Cl m G tt (fun i => E' (i - lowest tt)) I' w s ↔ Cl m G tt E I w s := by
  obtain ⟨E₁, I₁, h1, h2, h3⟩ := h
  cases h1.symm.trans hk
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hI.hist _ _ hk).2.2
  constructor <;> rintro ⟨ps, us, ρ, a1, a2, a3, rfl⟩ <;> rcases h3 with rfl | h3
  · exact ⟨ps, us, ρ, a1, a2, fun i hi => h2 i hi ▸ a3 i hi, rfl⟩
  · exact ⟨x.1, x.2, ρ, hx, a2, fun i hi => h2 i hi ▸ a3 i hi, by rw [h3, h3]⟩
  · exact ⟨ps, us, ρ, a1, a2, fun i hi => by simp only [h2 i hi]; exact a3 i hi, rfl⟩
  · exact ⟨y.1, y.2, ρ, hy, a2, fun i hi => by simp only [h2 i hi]; exact a3 i hi, by rw [h3, h3]⟩

theorem KeyOk.step (h : KeyOk G tt k E I) (K : Grow m G m' G') : KeyOk G' tt k E I := by
  obtain ⟨E₁, I₁, h1, h2, h3⟩ := h
  exact ⟨E₁, I₁, K.ghost.hist h1, h2, h3⟩

theorem grow_memo (hq : ∀ c, c ∉ [Col.ft, .fk, .fv] → ∀ i, rd m' c i = rd m c i) :
    Grow m G m' G := by
  refine ⟨.refl G, Nat.le_of_eq (hq .gl (by decide) 0).symm, Nat.le_of_eq (hq .gl (by decide) 1).symm,
    fun _ c hc => hq c ?_ _, fun _ => hq _ (by decide) _, fun c hc => hq c ?_, fun _ => hq _ (by decide) _⟩ <;>
    revert hc <;> cases c <;> decide

theorem wp_remember {r v : Nat} {l : Loc} {Q : Mem → Nat → Prop} (hI : Inv m G B) (ht : G.term t = some tt)
    (hk : KeyOk G tt k E I) (hi : (G.inst I).isSome) (he : ∀ i, tt.reads i → Is m (E i))
    (hv : Ok (B := B) m G (Cl m G tt E I) v) (l0 : l 0 = t) (l1 : l 1 = k) (lr : l r = v)
    (hQ : ∀ m', (∀ F, Step m G B m' G F) → Ok (B := B) m' G (Cl m' G tt E I) v → Q m' v) :
    wp (prog X) (fun _ => True) n (remember r) (fun m l => Q m (l 0)) m l := by
  have T := (hI.terms t tt ht).id
  have v31 := hI.is_lt hv.1
  obtain ⟨E', I', hh, e1, -⟩ := id hk
  have hser := (hI.hist _ _ hh).2.1
  have k32 : k < 2 ^ 32 := by have := hI.ser; omega
  have memo : ∀ m', Grow m G m' G → ∀ tt₁ E₁ I₁, G.term t = some tt₁ → G.hist k = some (E₁, I₁) →
      MemoOk m' G B t tt₁ E₁ I₁ v := fun m' K tt₁ E₁ I₁ h1 h2 => by
    cases ht.symm.trans h1; cases hh.symm.trans h2
    exact MemoOk.grow K hI.vals (hI.hist _ _ hh).2.2
      ⟨fun i hi => e1 i hi ▸ he i hi, hv.mono fun w s hs => (hk.cl hI hi hh).mp hs⟩
  have done : ∀ m', (∀ c, c ∉ [Col.ft, .fk, .fv] → ∀ i, rd m' c i = rd m c i) →
      (∀ i, (∀ c ∈ [Col.ft, .fk, .fv], rd m' c i = rd m c i) ∨ rd m' .fk i ≤ ser m' ∧ KeptOk m' G B i) →
      Q m' v := fun m' q h2 => by
    have g : ∀ i, rd m' .gl i = rd m .gl i := q _ (by decide)
    have S := table_step hI (m' := m') (H := G.hist) id (fun c hc => q c (by cols)) (fun i _ _ => g i)
      (fun _ _ h => .inl h) ⟨Nat.le_of_eq (g 2).symm, by rw [show ser m' = ser m from g 2]; exact hI.ser⟩
      (fun i => .inl fun c hc => q c (by cols) i) (fun i _ => .inl (q _ (by decide) i)) h2
      (fun j _ _ => q _ (by decide) j)
    exact hQ m' (fun F => ⟨S.1, S.2, fun _ _ => q _ (by decide) _, fun _ _ => q _ (by decide) _, g 3, g 4⟩)
      (hv.fwd S.2 hI.vals fun w s hs => hs.back S.2 hI.vals hi he)
  refine wp_seq (wp_need fun _ => wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_)))))))
  evloc [l0, l1, lr]
  generalize hm : wr _ .fv _ _ = m'
  have q : ∀ c, c ∉ [Col.ft, .fk, .fv] → ∀ i, rd m' c i = rd m c i := by
    subst hm; intro c hc j; simp only [List.mem_cons, not_or] at hc; simp [rd_wr, hc]
  refine done m' q fun i => ?_
  by_cases hj : i % 2 ^ 32 = l 5 % 2 ^ 32
  · have : rd m' .ft i = t ∧ rd m' .fk i = k ∧ rd m' .fv i = v := by
      subst hm; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and, hj, ite_true, Col.size]
      omega
    obtain ⟨a, b, c⟩ := this
    unfold KeptOk
    rw [a, b, c]
    exact .inr ⟨by rw [show ser m' = ser m from q _ (by decide) 2]; exact hser, memo m' (grow_memo q)⟩
  · refine .inl fun c hc => ?_
    subst hm; simp only [rd_wr, hj, and_false, ite_false]

def Done (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (F sp : Nat) (tt : Tree) (E : Nat → Nat) (I r : Nat) (l : Loc)
    (m' : Mem) (l' : Loc) : Prop := (∀ y < 6, l' y = l y) ∧ ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧
  Ok (B := B) m' G' (Cl m' G' tt E I) (l' r)

theorem Done.end {r : Nat} {l l' : Loc} (h : Done B m G F sp tt E I r l m' l')
    (ht : G.term t = some tt) (hk : KeyOk G tt k E I) (f : Frame m G F tt.reads E I) (l0 : l 0 = t)
    (l1 : l 1 = k) : wp (prog X) (fun _ => True) n (remember r) (fun m' l => ∃ G', Step m G B m' G' F ∧
      Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) (l 0)) m' l' := by
  obtain ⟨e, G', S, h1, h2⟩ := h
  have f' := f.step S
  exact wp_remember (Q := fun m₂ v => ∃ G', Step m G B m₂ G' F ∧ Kept m m₂ F sp ∧
    Ok (B := B) m₂ G' (Cl m₂ G' tt E I) v) S.inv (by rw [S.grow.ghost.term]; exact ht) (hk.step S.grow)
    (f'.inst S.inv) f'.is h2 ((e 0 (by decide)).trans l0) ((e 1 (by decide)).trans l1) rfl
    fun m₂ S₂ h3 => ⟨G', S.trans (S₂ F) (Nat.le_refl _), h1.trans (.of_eq (cx_all S₂)), h3⟩

theorem node_const (T : TermOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 50) : ∃ c us, tt = .const c us ∧
    G.name (idxOf (rd m .nd t)) = some c ∧ G.list (rd m .nd t % 2 ^ 27) = some us := by
  cases T.node with
  | const _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem node_let (T : TermOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 51) : ∃ A v b, tt = .letE A v b ∧
    G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
  cases T.node with
  | letE _ h1 h2 _ => exact ⟨_, _, _, rfl, h1, h2⟩
  | _ => omega

theorem reads0_not {l : Loc} {e : Exp} (h : ¬ (reads0 e).holds m l) (T : TermOk m G t tt)
    (he : e.eval m l = rd m .mk t) : ¬ tt.reads 0 := by
  evloc [reads0, he, Classical.not_not] at h
  have h0 : (rd m .mk t).testBit 0 = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
  intro hr
  cases hw : (rd m .mk t).testBit 30 with
  | true => exact absurd ((T.wide hw 0 hr).2 (by decide)) (by simp [h0])
  | false => exact absurd ((T.mask hw 0).mp hr).2 (by simp [h0])

theorem Ok.const {c : Name} {us vs : List RawLevel} {ps : List Name} {ls : List RawLevel} {r : Nat}
    (hi : G.inst I = some (ps, ls)) (hv : List.Forall₂ LevelEq (us.map (·.subst ps ls)) vs)
    (h : Ok (B := B) m G (Ap m G (fun _ f => f = .const c vs) []) r) :
    Ok (B := B) m G (Cl m G (.const c us) E I) r :=
  h.red fun w s ⟨_, _, ρ, h1, _, _, hs⟩ _ => by
    cases hi.symm.trans h1
    exact ⟨.const c vs, ⟨_, [], rfl, .nil, rfl⟩, by rw [hs]; exact red_const hv⟩

theorem Ok.let {A v b : Tree} {a r : Nat} (h : Ok (B := B) m G (Cl m G b (pushN a E) I) r)
    (ha : b.reads 0 → Ok (B := B) m G (Cl m G v E I) a) : Ok (B := B) m G (Cl m G (.letE A v b) E I) r :=
  h.red fun w s ⟨ps, us, ρ, h1, h2, h3, hs⟩ hg => by
    subst hs
    have hv := World.Good.val hg
    have z := zeta_env (w := w.toWorld) h2 (A.instL ps us) (v.instL ps us) (b.instL ps us)
    have cv : ((v.instL ps us).close ρ 0).Closed := fun j hj =>
      absurd (Tree.reads_close h2 _ 0 j hj) (Nat.not_lt_zero _)
    by_cases h0 : b.reads 0
    · obtain ⟨u, h4, h5⟩ := (ha h0).2 w _ ⟨ps, us, ρ, h1, h2, fun i hi => h3 i (.inr (.inl hi)), rfl⟩ hv
      have cu := h4.closed
      refine ⟨_, ⟨ps, us, Tree.push u ρ, h1, closed_push cu h2, fun i hi => ?_, rfl⟩, z.trans ?_⟩
      · cases i with
        | zero => exact h4
        | succ i => exact h3 i (.inr (.inr hi))
      · refine red_close _ (closed_push cv h2) (closed_push cu h2) fun j _ => ?_
        cases j with
        | zero => exact h5
        | succ j => exact .refl _
    · refine ⟨_, ⟨ps, us, _, h1, closed_push cv h2, fun i hi => ?_, rfl⟩, z⟩
      cases i with
      | zero => exact absurd hi h0
      | succ i => exact h3 i (.inr (.inr hi))

theorem let_ok (hs : ∀ j < n, ScopeSpec B (prog X) j) (he : ∀ j < n, EvalSpec B (prog X) j .eval) (hI : Inv m G B)
    (ht : G.term t = some tt) (h3 : rd m .nd t / 2 ^ 58 = 51) (f : Frame m G F tt.reads E I) (hF : F ≤ sp) (hsp : sp ≤ 2 ^ 31)
    (hI32 : I < 2 ^ 32) {l : Loc} (l0 : l 0 = t) (l2 : l 2 = F) (l3 : l 3 = I) (l4 : l 4 = sp) (l6 : l 6 = rd m .nd t) :
    wp (prog X) (fun _ => True) n missP.letE (fun m' l' => (∀ y, y < 6 ∨ 13 < y → l' y = l y) ∧ ∃ G', Step m G B m' G' F ∧
      Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) (l' 7)) m l := by
  have T := hI.terms t tt ht
  have hv := hI.vsp
  have hpos := f.pos
  have kp : ∀ {x v} {l' : Loc}, 6 ≤ x ∧ x ≤ 13 → (∀ y, y < 6 ∨ 13 < y → l' y = l y) → ∀ y, y < 6 ∨ 13 < y → set l' x v y = l y :=
    fun hx h y hy => by rw [set, ite_eq_right (by omega)]; exact h y hy
  obtain ⟨A, v, b, rfl, hv', hb⟩ := node_let T h3
  have Tb := hI.terms _ _ hb
  have ix : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => m = m' ∧ (∀ y, y < 6 ∨ 13 < y → l' y = l y) ∧
    l' 10 = part m t 1 ∧ l' 11 = part m t 2) ?_ ?_)))
  · have e : ∀ i < 3, (rd m .nd t / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 =
        idxOf (rd m .nd t) * 3 + i := fun i hi => by unfold idxOf at *; omega
    refine wp_ite (fun h => ?_) fun h => ?_ <;> refine wp_seq (wp_set (wp_set ⟨rfl, ?_, ?_, ?_⟩)) <;>
      evloc [idxE, l0, l6, e 1 (by decide), e 2 (by decide)] at h ⊢
    any_goals exact fun y hy => by simp only [show y ≠ 9 ∧ y ≠ 10 ∧ y ≠ 11 by omega, ite_false]
    all_goals unfold part; first | rw [ite_eq_left h] | rw [ite_eq_right h]
  rintro _ l₁ ⟨rfl, k₁, l10, l11⟩
  refine wp_seq (wp_mono (Q' := fun m₁ l' => (∀ y, y < 6 ∨ 13 < y → l' y = l y) ∧ l' 11 = part m t 2 ∧ l' 8 < 2 ^ 32 ∧
    ∃ G₁, Step m G B m₁ G₁ F ∧ Kept m m₁ F sp ∧
      (b.reads 0 → Ok (B := B) m₁ G₁ (Cl m₁ G₁ v E I) (l' 8))) ?_ ?_)
  · refine wp_ite (fun h => ?_) fun h => wp_set ?_
    · refine call_eq (fun j hj => he j hj m G _ v F I sp E hI hv' (f.mono fun i h => .inr (.inl h)) hF hsp hI32)
        (by evloc [l10, k₁ 2 (.inl (by decide)), k₁ 3 (.inl (by decide)), k₁ 4 (.inl (by decide)), l2, l3, l4]) ?_
      rintro m₁ r ⟨G₁, S₁, a1, a2⟩
      exact ⟨kp (by decide) k₁, l11, Nat.lt_trans (S₁.inv.is_lt a2.1) (by decide), G₁, S₁, a1, fun _ => a2⟩
    · refine ⟨kp (by decide) k₁, l11, show (0 : Nat) < 2 ^ 32 by decide, G, .refl hI F, .of_eq fun _ => rfl, fun h0 => ?_⟩
      exact absurd h0 (reads0_not h Tb (by evloc [l11]))
  rintro m₁ l₂ ⟨k₂, l11, a32, G₁, S₁, kp₁, ha⟩
  have f₁ := f.step S₁
  obtain ⟨E', t1, t2⟩ := f₁.top
  refine wp_seq (wp_need fun ⟨F30, hbd⟩ => wp_seq ?_)
  evloc [k₂ 2 (.inl (by decide)), l2] at F30 hbd
  have eF : (F + 2 ^ 64 - 1) % 2 ^ 64 = F - 1 := by omega
  have eF' : (F + 1) % 2 ^ 64 = F + 1 := by omega
  rw [eF'] at hbd
  refine call_eq (fun j hj => hs j hj m₁ G₁ _ (l₂ 8) E' I S₁.inv t1 a32)
        (by evloc [scopeOf, k₂ 2 (.inl (by decide)), l2, eF]) ?_
  rintro m₂ r ⟨G₂, S₂, hr⟩
  refine wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₃ l' =>
    m₃ = wr m₂ .cx F (r * 2 ^ 32 + l₂ 8) ∧ (∀ y, y < 6 ∨ 13 < y → l' y = l y) ∧ l' 11 = part m t 2 ∧ l' 12 = F + 1 ∧
      l' 13 = max sp (F + 1)) ?_ ?_)))))))
  · have rlt : r < 2 ^ 32 := by have := ((S₂ 0).inv.hist _ _ hr).2.1; have := (S₂ 0).inv.ser; omega
    have ec := (cell_eval rlt a32).1
    refine wp_when (fun h => wp_set ?_) fun h => ?_ <;>
      evloc [cell, k₂ 2 (.inl (by decide)), k₂ 4 (.inl (by decide)), l2, l4, l11, eF', ec, true_and] at h ⊢ <;>
      exact ⟨fun y hy => by
        simp only [show y ≠ 9 ∧ y ≠ 12 ∧ y ≠ 13 by omega, ite_false]; exact k₂ y hy, by omega⟩
  rintro m₃ l₃ ⟨e₃, k₃, l11, l12, l13⟩
  have rlt : r < 2 ^ 32 := by have := ((S₂ 0).inv.hist _ _ hr).2.1; have := (S₂ 0).inv.ser; omega
  have S₃ := cx_step (F := F) (S₂ 0).inv (v := r * 2 ^ 32 + l₂ 8) (Nat.le_refl F) (by omega)
  have f₃ := (f₁.step (S₂ F)).bind (M' := b.reads) (by omega) rlt a32 hr t2
    (fun h => (S₂ 0).grow.is (ha h).1) fun i h => .inr (.inr h)
  rw [← e₃] at S₃ f₃
  have S₀ := (S₁.trans (S₂ F) (Nat.le_refl _)).trans S₃ (Nat.le_refl _)
  refine call_eq (fun j hj => he j hj m₃ G₂ _ b (F + 1) I (max sp (F + 1)) _ S₃.inv
    (by rw [S₀.grow.ghost.term]; exact hb) f₃ (Nat.le_max_right _ _) (by omega) hI32)
        (by evloc [l11, l12, l13, k₃ 3 (.inl (by decide)), l3]) ?_
  rintro m₄ r₄ ⟨G₄, S₄, kp₄, h⟩
  have S := S₀.trans S₄ (Nat.le_succ F)
  refine ⟨fun y hy => kp (by decide) k₃ y hy, G₄, S, fun a1 a2 i a3 a4 => ?_, ?_⟩
  · have hb1 := hbd.resolve_right (not_not_intro a1)
    rw [kp₄ hb1 (Nat.le_trans a2 (Nat.le_max_left _ _)) i a3 (Nat.lt_of_lt_of_le a4 (Nat.le_max_left _ _)), e₃,
      rd_wr, ite_eq_right (by unfold border at *; rintro ⟨-, h⟩; omega), cx_all S₂]
    exact kp₁ a1 a2 i a3 a4
  · have K := ((S₂ F).trans S₃ (Nat.le_refl _)).grow.trans S₄.grow
    refine Ok.let h fun h0 => (ha h0).fwd K S₁.inv.vals fun w s hs =>
      hs.back K S₁.inv.vals (f₁.inst S₁.inv) fun i h => f₁.is i (.inr (.inl h))

theorem miss_ok [Memos B] (ho : ∀ j < n, Outside B (prog X) j) (hc : ∀ j < n, ClosureSpec B (prog X) j)
    (hm : ∀ j < n, ConSpec B (prog X) j .mkcapp False) (hs : ∀ j < n, ScopeSpec B (prog X) j)
    (he : ∀ j < n, EvalSpec B (prog X) j .eval) (ha : ∀ j < n, MissSpec B (prog X) j .evalapp True) :
    MissSpec B (prog X) n .miss False := by
  intro m G t tt k F I sp i E hI ht _ h48 hk f hF hsp hI32 hk32
  have T := hI.terms t tt ht
  have hv := hI.vsp
  obtain ⟨⟨ps, ls⟩, hin⟩ := Option.isSome_iff_exists.mp (f.inst hI)
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := Done B m G F sp tt E I 7 (args [t, k, F, I, sp, i])) ?_
    fun m' l' h => h.end ht hk f rfl rfl)))
  generalize hl : R.set _ 6 _ = l
  have l6 : l 6 = rd m .nd t := by subst hl; rfl
  have ll : ∀ y < 6, l y = args [t, k, F, I, sp, i] y := fun y hy => by
    subst hl; simp only [set]; rw [ite_eq_right (by omega)]
  have l0 : l 0 = t := ll 0 (by decide)
  have l1 : l 1 = k := ll 1 (by decide)
  have l2 : l 2 = F := ll 2 (by decide)
  have l3 : l 3 = I := ll 3 (by decide)
  have l4 : l 4 = sp := ll 4 (by decide)
  have l5 : l 5 = i := ll 5 (by decide)
  have kp : ∀ {x v} {l' : Loc}, 6 ≤ x → (∀ y < 6, l' y = l y) → ∀ y < 6, set l' x v y = l y :=
    fun hx h y hy => by rw [set, ite_eq_right (by omega)]; exact h y hy
  clear hl
  refine wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun h2 => ?_) fun h2 => ?_
  · evloc [l6] at h1
    refine call_eq (fun j hj => hc j hj m G (rd m .nd t / 2 ^ 62 + 5) t tt F I E hI ht (by omega) f (by omega) hI32)
          (by evloc [l0, l2, l3, l6, Nat.mod_eq_of_lt (show rd m .nd t / 2 ^ 62 + 5 < 2 ^ 64 by omega)]) ?_
    rintro m' r ⟨G', S, h, -⟩
    exact ⟨fun y hy => (kp (by decide) (fun _ _ => rfl) y hy).trans (ll y hy), G', S F, .of_eq (cx_all S), h⟩
  · evloc [l6] at h2
    obtain ⟨c, us, rfl, hn, hu⟩ := node_const T h2
    refine wp_seq (call_eq (fun j hj => (ho j hj).levels m G (rd m .nd t % 2 ^ 27) I us ps ls hI hu hin)
          (by evloc [listE, l3, l6]) ?_)
    rintro m₁ r₁ ⟨G₁, S₁, r32, vs, hvs, hcon⟩
    have ev : vsp m₁ = vsp m := (S₁ 0).vsp
    refine call_eq (fun j hj => hm j hj m₁ G₁ (idxOf (rd m .nd t)) r₁ (vsp m₁) 0 c vs (S₁ 0).inv
      (hcon _ _ hn) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) r32 (ev ▸ hv) (.inl (Nat.le_refl _))
      (fun j h => absurd h (Nat.not_lt_zero j)))
          (by evloc [idxE, idxOf, l6]) ?_
    rintro m₂ r₂ ⟨G₂, S₂, h⟩
    replace S₂ := fun F => (S₂ F).step (.inl rfl)
    obtain ⟨-, h⟩ := h.resolve_left fun h => h.2.1
    refine ⟨fun y hy => (kp (by decide) (kp (by decide) fun _ _ => rfl) y hy).trans (ll y hy), G₂,
      (S₁ F).trans (S₂ F) (Nat.le_refl _), (Kept.of_eq (cx_all S₁)).trans (.of_eq (cx_all S₂)), ?_⟩
    exact Ok.const ((S₂ 0).grow.ghost.inst ((S₁ 0).grow.ghost.inst hin)) hvs h
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l₁ => (∀ y < 6, l₁ y = l y) ∧ l₁ 6 = rd m .nd t ∧ ∃ G₁,
    (∀ F, Step m G B m₁ G₁ F) ∧ (l₁ 7 ≠ 0 → Ok (B := B) m₁ G₁ (Cl m₁ G₁ tt E I) (l₁ 7)) ∧ (l₁ 14 ≠ 0 → 1 < l₁ 14 ∧ Is m₁ (l₁ 14) ∧
      ∀ (w : Named B) s, Fill m₁ G₁ w (l₁ 14) s → Cl m₁ G₁ tt E I w s)) ?_ ?_)))))
  · refine wp_when (fun _ => ?_) fun _ => ⟨kp (by decide) (kp (by decide) fun _ _ => rfl), by evloc [l6], G, .refl hI, by evloc; exact fun h => absurd rfl h,
      by evloc; exact fun h => absurd rfl h⟩
    refine wp_seq (call_eq (fun j hj => hc j hj m G 6 t tt F I E hI ht (.inl rfl) f (by omega) hI32) (by evloc [l0, l2, l3]) ?_)
    rintro m₁ c ⟨G₁, S₁, h, k6, back⟩
    have I₁ := (S₁ 0).inv
    have c1 : 1 < c := by
      have := h.1.1
      have : c ≠ 1 := by rintro rfl; have := I₁.blank.2.1; omega
      omega
    refine wp_set ⟨kp (by decide) (kp (by decide) (kp (by decide) (kp (by decide) fun _ _ => rfl))), by evloc [l6], G₁, S₁, ?_, ?_⟩ <;> evloc
    · exact fun h0 => (Memos.form I₁.tabs c c1 h.1 .m2 (.inl rfl) h0).red h.2
    · exact fun _ => ⟨c1, h.1, back⟩
  rintro m₁ l₁ ⟨k₁, e6, G₁, S₁, h7, h14⟩
  have I₁ := (S₁ F).inv
  have K₁ := (S₁ F).grow
  have ht₁ : G₁.term t = some tt := K₁.ghost.term ▸ ht
  have f₁ := f.step (S₁ F)
  have nd₁ : rd m₁ .nd t = rd m .nd t := K₁.fixed .nd (by simp) t
  have kx := Kept.of_eq (F := F) (sp := sp) (cx_all S₁)
  refine wp_when (fun _ => ?_) fun h0 => ⟨fun y hy => (k₁ y hy).trans (ll y hy), G₁, S₁ F, kx, h7 h0⟩
  refine wp_seq (wp_mono (Q' := fun m₂ l₂ => (∀ y, y < 6 ∨ 13 < y → l₂ y = l₁ y) ∧ ∃ G₂, Step m₁ G₁ B m₂ G₂ F ∧ Kept m₁ m₂ F sp ∧
    Ok (B := B) m₂ G₂ (Cl m₂ G₂ tt E I) (l₂ 7)) ?_ ?_)
  · have one : ∀ {v : Nat}, ∀ y, y < 6 ∨ 13 < y → set l₁ 7 v y = l₁ y := fun y hy => by rw [set, ite_eq_right (by omega)]
    have g := fun y hy => (k₁ y hy).trans (ll y hy)
    refine wp_ite (fun h => ?_) fun _ => wp_ite (fun h => ?_) fun _ => ?_
    · evloc [e6] at h
      exact call_eq (fun j hj => ha j hj m₁ G₁ t tt k F I sp i E I₁ ht₁ (fun _ => by rwa [nd₁]) (by rwa [nd₁]) (hk.step K₁) f₁ hF hsp hI32 hk32)
        (by evloc [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide)])
        fun m₂ r h => ⟨one, h⟩
    · evloc [e6] at h
      exact let_ok hs he I₁ ht₁ (nd₁ ▸ h) f₁ hF hsp hI32 (g 0 (by decide)) (g 2 (by decide)) (g 3 (by decide)) (g 4 (by decide)) (e6.trans nd₁.symm)
    · exact call_eq (fun j hj => (ho j hj).other m₁ G₁ t tt F I sp E I₁ ht₁ f₁ hF hsp hI32)
        (by evloc [g 0 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]) fun m₂ r h => ⟨one, h⟩
  rintro m₂ l₂ ⟨k₂, G₂, S₂, kp₂, h₂⟩
  have g := fun y (hy : y < 6) => ((k₂ y (.inl hy)).trans (k₁ y hy)).trans (ll y hy)
  have S := (S₁ F).trans S₂ (Nat.le_refl _)
  have e14 := k₂ 14 (.inr (by decide))
  refine wp_when (fun hn => wp_store ?_) fun _ => ⟨g, G₂, S, kx.trans kp₂, h₂⟩
  evloc [e14] at hn
  obtain ⟨b1, b2, b3⟩ := h14 hn
  have M := memo_step (d := .m2) (v := l₁ 14) (r := l₂ 7) (F := F) (.inl rfl) S₂.inv fun _ => ⟨b1, S₂.grow.is b2, h₂.mono fun w s hs =>
    (b3 w s (hs.back S₂.grow I₁.vals b2)).fwd S₂.grow I₁.vals f₁.is⟩
  evloc [e14]
  exact ⟨g, G₂, S.trans M (Nat.le_refl _), (kx.trans kp₂).trans (.of_eq fun _ => rd_wr_col (by decide) ..),
    h₂.fwd M.grow S₂.inv.vals fun _ _ hs => hs.back M.grow S₂.inv.vals ((f₁.step S₂).inst S₂.inv) (f₁.step S₂).is⟩

theorem Frame.key (f : Frame m G F tt.reads E I) :
    lowest tt < F ∧ KeyOk G tt (rd m .cx (F - 1 - lowest tt) / 2 ^ 32) E I := by
  by_cases h : ∃ i, tt.reads i
  · obtain ⟨r, hr, hn⟩ : ∃ r, tt.reads r ∧ ∀ j < r, ¬ tt.reads j := by
      obtain ⟨i, hi⟩ := h
      induction i using Nat.strongRecOn with
      | _ i ih =>
        by_cases h : ∃ j < i, tt.reads j
        · obtain ⟨j, h1, h2⟩ := h; exact ih j h1 h2
        · exact ⟨i, hi, fun j a b => h ⟨j, a, b⟩⟩
    rw [lowest_eq hr hn]
    obtain ⟨b1, -, -, E', h1, h2⟩ := f.var _ hr
    refine ⟨b1, E', I, h1, fun i hi => ?_, .inl rfl⟩
    have hle : r ≤ i := Nat.le_of_not_lt fun h => hn i h hi
    rw [lowest_eq hr hn, h2 _ (by rwa [Nat.add_sub_cancel' hle]), Nat.add_sub_cancel' hle]
  · obtain ⟨E', h1, -⟩ := f.top
    have e : lowest tt = 0 := dite_eq_right fun ⟨i, h', _⟩ => h ⟨i, h'⟩
    rw [e]
    exact ⟨f.pos, E', I, h1, fun i hi => absurd ⟨i, hi⟩ h, .inl rfl⟩

theorem lowest_narrow (T : TermOk m G t tt) (hw : (rd m .mk t).testBit 30 = false) (h0 : rd m .mk t % 2 ^ 30 ≠ 0) :
    ctz (rd m .mk t % 2 ^ 30) = lowest tt := by
  have hm := T.mask hw
  obtain ⟨a1, -, a3⟩ := ctz_spec (by rwa [Nat.mod_eq_of_lt (show rd m .mk t % 2 ^ 30 < 2 ^ 64 by omega)])
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at a1
  refine (lowest_eq ((hm _).mpr a1) fun i h hi => a3 i h ?_).symm
  rw [Nat.testBit_mod_two_pow, ((hm i).mp hi).2, decide_eq_true ((hm i).mp hi).1]; rfl

theorem node_bvar (T : TermOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 48) : tt = .bvar (idxOf (rd m .nd t)) := by
  cases T.node with
  | bvar => rfl
  | _ => omega

theorem eval_var (hI : Inv m G B) (ht : G.term t = some tt) (f : Frame m G F tt.reads E I) (hF : F ≤ 2 ^ 31)
    (h : rd m .nd t / 2 ^ 58 = 48) :
    Ok (B := B) m G (Cl m G tt E I) (rd m .cx (((F + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - idxOf (rd m .nd t)) % 2 ^ 64) % 2 ^ 32) := by
  obtain rfl := node_bvar (hI.terms t tt ht) h
  obtain ⟨a1, a2, a3, -⟩ := f.var _ rfl
  have e : ((F + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - idxOf (rd m .nd t)) % 2 ^ 64 = F - 1 - idxOf (rd m .nd t) := by
    unfold idxOf at *; omega
  rw [e, a2]
  exact ⟨a3, fun w s ⟨_, _, ρ, _, _, h3, hs⟩ _ => ⟨s, by rw [hs]; exact h3 _ rfl, .refl s⟩⟩

theorem wp_fetch {P : Fn → Stmt} {x w : Nat} {a f i s : Exp} {R : Mem → Nat → Prop} {l : Loc} {Q : Mem → Loc → Prop}
    (he : ∀ j < n, Runs P j .eval [t, F, I, sp] m R) (hv : rd m .nd t / 2 ^ 58 = 48 →
      R m (rd m .cx (((F + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - idxOf (rd m .nd t)) % 2 ^ 64) % 2 ^ 32))
    (ea : a.eval m l = t) (e : ∀ v, [a, f, i, s].map (·.eval m (set l w v)) = [t, F, I, sp])
    (hQ : ∀ m' r v, R m' r → Q m' (set (set l w v) x r)) : wp P (fun _ => True) n (fetch x w a f i s) Q m l := by
  refine wp_seq (wp_set (wp_ite (fun h => wp_set (hQ _ _ _ ?_)) fun _ => call_eq he (e _) fun m' r h => hQ m' r _ h))
  have ew : rd m .nd (a.eval m l) = rd m .nd t := by rw [ea]
  have ef : f.eval m (set l w (rd m .nd t)) = F := by have := e (rd m .nd t); simp only [List.map_cons, List.cons.injEq] at this; exact this.2.1
  simp only [Cnd.holds, idxE, Exp.eval, set, ite_true, ew] at h ⊢
  rw [ef]; exact hv h

theorem eval_ok (ho : ∀ j < n, Outside B (prog X) j) (ha : ∀ j < n, MissSpec B (prog X) j .evalapp True)
    (hm : ∀ j < n, MissSpec B (prog X) j .miss False) : EvalSpec B (prog X) n .eval := by
  intro m G t tt F I sp E hI ht f hF hsp hI32
  have T := hI.terms t tt ht
  have hpos := f.pos
  have t31 := T.id
  have eF : (F + 2 ^ 64 - 1) % 2 ^ 64 = F - 1 := by omega
  refine wp_seq (wp_set (wp_ite (fun h => wp_set ?_) fun h => wp_seq (wp_set ?_)))
  · exact ⟨G, .refl hI F, .of_eq fun _ => rfl, eval_var hI ht f (Nat.le_trans hF hsp) h⟩
  have h48 : rd m .nd t / 2 ^ 58 ≠ 48 := h
  refine wp_seq (wp_mono (Q' := fun m₁ l' => l' 0 = t ∧ l' 1 = F ∧ l' 2 = I ∧ l' 3 = sp ∧ l' 4 = rd m .nd t ∧
    ∃ G₁, (∀ F, Step m G B m₁ G₁ F) ∧ KeyOk G₁ tt (l' 6) E I) ?_ ?_)
  · obtain ⟨b1, key⟩ := f.key
    have e : (F - 1 + 2 ^ 64 - lowest tt) % 2 ^ 64 = F - 1 - lowest tt := by omega
    refine wp_ite (fun hw => ?_) fun hw => ?_ <;> simp only [wideE, Cnd.holds] at hw
    · refine wp_seq (call_eq (fun j _ => wlow_ok hI ht (wide_iff.mp hw)) rfl ?_)
      rintro m₁ r ⟨I₁, S₁, rfl⟩
      refine wp_set ⟨rfl, rfl, rfl, rfl, rfl, G, S₁.step hI I₁, ?_⟩
      simpa only [Exp.eval, set, args, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff, ite_true,
        ite_false, eF, e, S₁.same .cx (by decide)] using key
    have hw : (rd m .mk t).testBit 30 = false := Bool.eq_false_iff.mpr (mt wide_iff.mpr hw)
    refine wp_ite (fun h0 => ?_) fun h0 => wp_set ?_
    rotate_left
    · refine ⟨rfl, rfl, rfl, rfl, rfl, G, .refl hI, ?_⟩
      simpa only [Exp.eval, set, args, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff, ite_true,
        ite_false, eF, lowest_narrow T hw h0, e] using key
    have h0 : rd m .mk t % 2 ^ 30 = 0 := h0
    have none : ∀ i, ¬ tt.reads i := fun i hi => by
      obtain ⟨b1, b2⟩ := (T.mask hw i).mp hi
      have := Nat.testBit_mod_two_pow (rd m .mk t) 30 i
      rw [h0, b2, decide_eq_true b1] at this; simp at this
    refine wp_ite (fun hp => wp_set ?_) fun _ => ?_
    · have hp : rd m .mk t < 2 ^ 31 := hp
      obtain ⟨E₀, he⟩ := hI.epoch
      exact ⟨rfl, rfl, rfl, rfl, rfl, G, .refl hI, E₀, 1, he, fun i hi => absurd hi (none i), .inr (T.plain hp)⟩
    · refine call_eq (fun j hj => (ho j hj).instkey m G I hI (f.inst hI)) rfl ?_
      rintro m₁ r ⟨G₁, E₀, S₁, h⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, G₁, S₁, E₀, I, h, fun i hi => absurd hi (none i), .inl rfl⟩
  rintro m₁ l₁ ⟨l0, l1, l2, l3, l4, G₁, S₁, key⟩
  have S := S₁ F
  have K := S.grow
  have hI₁ := S.inv
  have ht₁ : G₁.term t = some tt := by rw [K.ghost.term]; exact ht
  have f₁ := f.step S
  have en : rd m₁ .nd t = rd m .nd t := K.fixed _ (by simp) t
  generalize hk : l₁ 6 = k at key
  obtain ⟨E', I', h1, -⟩ := id key
  have hk32 : k < 2 ^ 32 := by have := (hI₁.hist _ _ h1).2.1; have := hI₁.ser; omega
  have hit : ∀ {v} {l : Loc}, MemoOk m₁ G₁ B t tt E' I' v → l 0 = v → ∃ G', Step m G B m₁ G' F ∧ Kept m m₁ F sp ∧
      Ok (B := B) m₁ G' (Cl m₁ G' tt E I) (l 0) := fun h e =>
    ⟨G₁, S, .of_eq (cx_all S₁), e ▸ h.2.mono fun w s hs => (key.cl hI₁ (f₁.inst hI₁) h1).mpr hs⟩
  have row : ∀ i, rd m₁ .ft i = t → rd m₁ .fk i = k → MemoOk m₁ G₁ B t tt E' I' (rd m₁ .fv i) :=
    fun i a b => by
      have := (hI₁.kept i).2 tt E' I' (by rw [a]; exact ht₁) (by rw [b]; exact h1)
      rwa [a] at this
  have make : ∀ l : Loc, l 0 = t → l 1 = F → l 2 = I → l 3 = sp → l 4 = rd m .nd t → l 6 = k →
      wp (prog X) (fun _ => True) n makeP (fun m' l => ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧
        Ok (B := B) m' G' (Cl m' G' tt E I) (l 0)) m₁ l := fun l l0 l1 l2 l3 l4 l6 => by
    have fin : ∀ m' r, (∃ G', Step m₁ G₁ B m' G' F ∧ Kept m₁ m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r) →
        ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) (set l 0 r 0) :=
      fun m' r ⟨G', S', a, b⟩ => ⟨G', S.trans S' (Nat.le_refl _), (Kept.of_eq (cx_all S₁)).trans a, b⟩
    have Z := sl_step hI₁ missed ((L .sl #missed ⊞ #1).eval m₁ l) F
    have Kz := Z.grow
    have ez : ∀ i, rd _ .nd i = rd m₁ .nd i := Kz.fixed .nd (by simp)
    have fin : ∀ m' r, (∃ G', Step (wr m₁ .sl missed ((L .sl #missed ⊞ #1).eval m₁ l)) G₁ B m' G' F ∧ Kept (wr m₁ .sl missed ((L .sl #missed ⊞ #1).eval m₁ l)) m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r) →
        ∃ G', Step m G B m' G' F ∧ Kept m m' F sp ∧ Ok (B := B) m' G' (Cl m' G' tt E I) (set l 0 r 0) :=
      fun m' r ⟨G', S', a, b⟩ => fin m' r ⟨G', Z.trans S' (Nat.le_refl _), (Kept.of_eq fun _ => rd_wr_col (by decide) ..).trans a, b⟩
    refine wp_seq (wp_store ?_)
    refine wp_ite (fun h => ?_) fun h => ?_
    · have h := h.1
      evloc [l4] at h
      exact call_eq (fun j hj => ha j hj _ G₁ t tt k F I sp (l 7) E Z.inv ht₁ (fun _ => Nat.lt_of_le_of_lt (Nat.le_of_eq ((ez t).trans en)) h)
        (fun e => h48 ((congrArg (· / 2 ^ 58) ((ez t).trans en)).symm.trans e)) key (f₁.step Z) hF hsp hI32 hk32)
        (by evloc [l0, l1, l2, l3, l6]) fin
    · exact call_eq (fun j hj => hm j hj _ G₁ t tt k F I sp (l 7) E Z.inv ht₁ False.elim
        (fun e => h48 ((congrArg (· / 2 ^ 58) ((ez t).trans en)).symm.trans e)) key (f₁.step Z) hF hsp hI32 hk32)
        (by evloc [l0, l1, l2, l3, l6]) fin
  refine wp_seq (wp_set (wp_ite (fun ⟨g1, g2⟩ => wp_set ?_) fun _ => ?_))
  · exact hit (row _ (g1.trans l0) (g2.trans hk)) rfl
  · exact make _ l0 l1 l2 l3 l4 hk

end Soulgem.R
