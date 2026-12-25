module

public import Soulgem.Theory.Native.ShutProg
public import Soulgem.Checker.Records.RecOk
public import Soulgem.Theory.Native.ConvOk
public import Soulgem.Theory.Native.DutyFact

/-! The check of a term without variables shows that it has its type in every world that has their names. -/

@[expose] public section

namespace Soulgem

namespace R

open Metalean

variable {Φ : Table} {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

def Sound (B : Blocks Φ) (a A : Tree) : Prop := ∀ w : World B, w.Declares (A.consts Φ) → w.Declares (a.consts Φ) → w.HasType a A

def ShutSpec (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G T a o A p, Inv m G C.B → G.term T = some A →
  G.term a = some p → o < 2 ^ 32 → Runs P n .nshut [T, a, o] m fun m' r => ∃ G', Step m G C.B m' G' 0 ∧ (r ≠ 0 → Sound C.B p A ∧ p.Closed ∧ A.Closed)

theorem shut_ok (H : RecHost nm C) (hP : P .nshut = nshutP) (hc : ∀ k < n, Callees nm C P k)
    (hs : ∀ k < n, RecSameSpec C.B P k) (hn : ∀ k < n, ConvSpec C.B P k) (hO : Spares P outer own [8, 9, 96, 97]) : ShutSpec C P n := by
  intro m G T a o A p hI hA hp ho
  let _ := seenStat C
  have hO : Spares P outer own (8 :: 9 :: @Stat.gls Φ C.B (seenStat C)) := hO
  unfold Runs; rw [hP]
  refine wp_seq (wp_need fun h1 => wp_seq (wp_need fun h2 => wp_seq (wp_need fun h3 => ?_)))
  simp only [closedE] at h1 h2
  vals at h1; vals at h2; vals at h3
  have R := H.get hI.tabs
  have rA := closed_of_mask (hI.terms _ _ hA) h1
  have rp := closed_of_mask (hI.terms _ _ hp) h2
  have aA := R.atoms _ _ hA
  have ap := R.atoms _ _ hp
  have none : ∀ {t : Tree}, (∀ i, ¬ t.reads i) → ∀ i, t.reads i → i < 0 := fun h i hi => absurd hi (h i)
  have n0 : namesAt nm m o = [] := by simp only [Levels.names, h3, List.range_zero, List.map_nil]
  refine wp_seq (call_of (fun k hk => (hc k hk).self m G o hI ho) ?_)
  rintro m₂ I ⟨G₂, us, S₂, hI32, i₂, hpar⟩
  rw [n0] at i₂ hpar
  obtain rfl : us = [] := List.length_eq_zero_iff.mp hpar.length
  refine wp_seq (call_of (fun k hk => (hc k hk).base m₂ G₂ I (S₂ 0).inv (by rw [i₂]; rfl) hI32) ?_)
  rintro m₃ _ ⟨G₃, E, τ, S₃, rfl, c₃⟩
  have t₃ : G₃.term = G.term := S₃.grow.ghost.term.trans (S₂ 0).grow.ghost.term
  refine wp_seq (call_of (fun k hk => (hc k hk).sort m₃ G₃ T A 0 E τ _ border S₃.inv (by rw [t₃]; exact hA) trivial (none rA) rfl c₃
    (Nat.le_refl _) (by decide)) ?_)
  rintro m₄ x ⟨G₄, S₄, hx, g₄⟩
  have t₄ : G₄.term = G.term := S₄.step.grow.ghost.term.trans t₃
  have i₄ : G₄.inst (rd m₃ .gl 9) = some ([], []) := S₄.step.grow.ghost.inst (S₃.grow.ghost.inst i₂)
  have me₄ : rd m₄ .gl 9 = rd m₃ .gl 9 := S₄.me
  have c₄ : CtxOk m₄ G₄ 0 E τ (rd m₄ .gl 9) := by rw [me₄]; exact c₃.step S₄ (by decide)
  refine wp_seq (call_of (fun k hk => EvalSpec.to (hc k hk).eval hO (t := T) (tt := A) (E := E) (τ := τ) (I := rd m₄ .gl 9) (sp := border) S₄.step.inv
    (by rw [t₄]; exact hA) (none rA) c₄ (Nat.le_refl _) (by decide) (by rw [me₄]; exact hI32)) ?_)
  rintro m₅ D ⟨G₅, S₅, o₅⟩
  have me₅ : rd m₅ .gl 9 = rd m₃ .gl 9 := S₅.me.trans me₄
  have t₅ : G₅.term = G.term := S₅.step.grow.ghost.term.trans t₄
  have c₅ : CtxOk m₅ G₅ 0 E τ (rd m₅ .gl 9) := by rw [me₅, ← me₄]; exact c₄.step S₅ (by decide)
  refine wp_seq (call_of (fun k hk => (hc k hk).check m₅ G₅ a p 0 E τ _ D border S₅.step.inv (by rw [t₅]; exact hp)
    (none rp) me₅ (me₅ ▸ c₅) o₅.1 (Nat.le_refl _) (by decide)) ?_)
  rintro m₆ y ⟨G₆, S₆, g₆⟩
  have S46 := S₅.trans S₆ (Nat.le_refl _) (Nat.le_refl _)
  have i₆ : G₆.inst (rd m₃ .gl 9) = some ([], []) := S46.step.grow.ghost.inst i₄
  have g₄' : Got m₄ G₄ C.B 0 E τ (rd m₃ .gl 9) A fun _ W s => ∃ l, SortV m₄ G₄ x l ∧ W.HasType s (.sort l) := g₄
  have gA := g₄'.step S46 S₄.step.inv (me₄ ▸ c₄) (none rA) fun _ _ _ h => h
  rw [me₄] at o₅
  have o₆ : Ok (B := C.B) m₆ G₆ (Cl m₆ G₆ A E (rd m₃ .gl 9)) D := o₅.fwd S₆.step.grow S₅.step.inv.vals fun W s hs =>
    hs.back S₆.step.grow S₅.step.inv.vals (by rw [S₅.step.grow.ghost.inst i₄]; rfl) fun i hi => absurd hi (rA i)
  have S : Step m G C.B m₆ G₆ 0 := ((S₂ 0).trans S₃ (Nat.le_refl _)).trans ((S₄.step.trans S46.step (Nat.le_refl _)).mono (Nat.zero_le _)) (Nat.le_refl _)
  have fin : Owed m₆ G₆ C.B → Sound C.B p A := fun o w hA' hp' => by
    have h1 := type_fact (gA.2 0 (Nat.le_refl _)) o i₆ rA
    have h2 := value_fact (g₆.2 0 (Nat.le_refl _)) o o₆ i₆ rA rp aA
    have h1 := h1 w
    have h2 := h2 w
    simp only [Tree.instL_nil] at h1 h2
    have sA : w.Sat A := ⟨hA', by simp [aA]⟩
    obtain ⟨l, -, h1⟩ := h1 sA
    obtain ⟨A', T, e1, e2, h1⟩ := h1
    simp only [World.tr, go, Option.some.injEq] at e2
    subst e2
    exact h2 ⟨hp', by simp [ap]⟩ sA ⟨A', e1, _, h1⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop
    (fun m' v => ∃ G', Step m₆ G₆ C.B m' G' 0 ∧ Apart own (8 :: 9 :: @Stat.gls Φ C.B (seenStat C)) m₆ m' ∧
      (v 5 ≠ 0 → ∀ j < v 4, Is m₆ (rd m₆ .oa j) → Is m₆ (rd m₆ .ob j) → PairOk m₆ G₆ C.B (rd m₆ .oa j) (rd m₆ .ob j))) ?_ ?_ ?_)))))
  · exact ⟨G₆, .refl S₆.step.inv _, .refl _, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rintro k hk m' v ⟨G', S', A, h⟩ hv
    have hv : v 4 < rd m' .gl 8 := hv
    have lt : rd m' .gl 8 < 2 ^ 64 := rd_lt m' .gl 8
    refine wp_seq (wp_ask (R := fun m G a b => PairOk m G C.B a b) (fun j hj as => (hn j (by omega) m' G' as S'.inv).spares hO (by decide))
      (fun j hj m G a b hI => hs j (by omega) m G a b hI) (by decide) (by decide) (by decide) rfl ?_)
    rintro m'' G'' v' z T A' e e6 hz
    have S'' := S'.trans (T.mono (Nat.zero_le _)) (Nat.le_refl _)
    have e4 := e 4 (by decide) (by decide) (by decide)
    have e5 := e 5 (by decide) (by decide) (by decide)
    refine wp_seq (wp_when (fun _ => wp_set (wp_set ⟨G'', S'', A.trans A', fun h => absurd rfl h⟩)) fun h6 => wp_set ⟨G'', S'', A.trans A', fun h5 j hj ia ib => ?_⟩)
    have h6 : z ≠ 0 := fun h => h6 (e6.trans h)
    simp only [set, Nat.reduceEqDiff, ite_true, ite_false, Exp.eval, e4, e5] at h5 hj
    rw [Nat.mod_eq_of_lt (by omega)] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h h5 j hj ia ib
    · have := hz h6
      simp only [Exp.eval, A.1 .oa (by decide) (by decide), A.1 .ob (by decide) (by decide)] at this
      exact this.back S''.grow S₆.step.inv.vals ia ib
  · rintro m' v ⟨G', S', A, h⟩ hv
    refine wp_set ⟨G', S.trans S' (Nat.le_refl _), fun h5 => ⟨fin fun j hj => h h5 j ?_, rp, rA⟩⟩
    have e8 : rd m' .gl 8 = rd m₆ .gl 8 := A.2 8 (.head _) (by decide)
    have hv : ¬ v 4 < rd m' .gl 8 := hv
    omega

end R

end Soulgem
