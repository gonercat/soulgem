module

public import Soulgem.Checker.Records.Rec
public import Soulgem.Checker.Records.Prog

@[expose] public section

namespace Soulgem.R

variable {Φ : Table}

theorem gl_wr (m : Mem) (i v j : Nat) (hv : v < 2 ^ 64) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    rd (wr m .gl i v) .gl j = if j = i then v else rd m .gl j := by
  rw [rd_wr, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show v < Col.size .gl from hv)]
  simp

theorem soiled_wr {m : Mem} : soiled (wr m .gl 97 (epoch m)) = epoch (wr m .gl 97 (epoch m)) := by
  have he : epoch m < 2 ^ 64 := rd_lt m .gl 4
  show rd (wr m .gl 97 (epoch m)) .gl 97 = rd (wr m .gl 97 (epoch m)) .gl 4
  rw [gl_wr _ _ _ _ he (by decide) (by decide), gl_wr _ _ _ _ he (by decide) (by decide)]; rfl

section
variable {nm : Nat → Name} {C : Fixed Φ} {m m' : Mem} {G : Ghost}

theorem Edit.si [Tabs C.B] (e : Edit C.B m G m') (S : ∀ F, Step m G C.B m' G F) (h8 : rd m' .gl 8 = rd m .gl 8)
    (F sp : Nat) : @SI Φ m G C.B (seenStat C) _ m' G F sp := by
  let _ := seenStat C
  exact {
    step := S F
    tc := fun i _ => e.col .tc (by decide) (by decide) i
    kept := fun i _ _ _ => e.col .cx (by decide) (by decide) i
    pairs := ⟨Nat.le_of_eq h8.symm, fun j _ =>
      ⟨e.col .oa (by decide) (by decide) j, e.col .ob (by decide) (by decide) j⟩⟩
    me := e.gl 9 (by decide) (by decide) (by decide)
    seen := fun I t (h : Seen C m G I t) => h.mono id e.limit e.soiled }

theorem soil_edit : Edit C.B m G (wr m .gl 97 (epoch m)) := by
  have he : epoch m < 2 ^ 64 := rd_lt m .gl 4
  exact {
    col := fun c h _ i => rd_wr_col h _ _ _ _
    gl := fun i hi h1 h2 => by rw [gl_wr _ _ _ _ he (by decide) hi, ite_eq_right (by omega)]
    owed := .inl (gl_wr _ _ _ _ he (by decide) (by decide))
    limit := Nat.le_of_eq (limit_eq (gl_wr _ _ _ _ he (by decide) (by decide)) (gl_wr _ _ _ _ he (by decide) (by decide))).symm
    soiled := fun _ => soiled_wr }

theorem soil_ok [Tabs C.B] (H : RecHost nm C) (h : Inv m G C.B) : (∀ F, Step m G C.B (wr m .gl 97 (epoch m)) G F) := by
  have e := soil_edit (C := C) (m := m) (G := G)
  have he : epoch m < 2 ^ 64 := rd_lt m .gl 4
  have g : ∀ i < 2 ^ 32, i ≠ 97 → rd (wr m .gl 97 (epoch m)) .gl i = rd m .gl i := fun i hi h1 => by
    rw [gl_wr _ _ _ _ he (by decide) hi, ite_eq_right h1]
  refine H.step h e ((H.get h.tabs).fwd h.toCore (e.core h.toCore).2 rfl (g 4 (by decide) (by decide))
    (Nat.le_of_eq (g 2 (by decide) (by decide)).symm)
    ⟨Nat.le_of_eq (g 8 (by decide) (by decide)).symm, fun j _ => ⟨rd_wr_col (by decide) .., rd_wr_col (by decide) ..⟩⟩
    (fun c hc i => rd_wr_col (by rintro rfl; revert hc; decide) ..) (fun i hi => g i (by revert i; decide) (by revert i; decide)) fun i h1 h2 => g i (by omega) (by omega)) ?_
  exact fun r c _ h1 => .inl (by rwa [rd_wr_col (by decide)] at h1)

end

section
variable (nm : Nat → Name) (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def LevelsSeen : Prop := ∀ m G l I us ps ls, Inv m G B → G.list l = some us → G.inst I = some (ps, ls) →
  Runs P n .levels [l, I] m fun m' _ => (∃ G', ∀ F, Step m G B m' G' F) ∧ us.all (·.levelsIn ps) = true

def LinstSeen : Prop := ∀ m G t l I ps ls, Inv m G B → G.term t = some (.sort l) → rd m .nd t / 2 ^ 58 = 49 →
  G.inst I = some (ps, ls) → Runs P n .linst [idxOf (rd m .nd t), I] m fun m' _ =>
    (∃ G', ∀ F, Step m G B m' G' F) ∧ l.levelsIn ps = true

def InstOf : Prop := ∀ m G a l c us o, Inv m G B → G.con a l = some (c, us) → o < 2 ^ 32 →
  Runs P n .inst [o, l] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    us.length = (namesAt nm m o).length ∧ G'.inst r = some (namesAt nm m o, us)

end

variable {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost} {l : Loc}
  {Q : Mem → Loc → Prop}

theorem closed_of_mask {t tt} (h : TermOk m G t tt) (h0 : rd m .mk t % 2 ^ 31 = 0) : ∀ i, ¬ tt.reads i := by
  have b : ∀ i < 31, (rd m .mk t).testBit i = false := fun i hi => by
    have := congrArg (fun x => Nat.testBit x i) h0
    simpa only [Nat.testBit_mod_two_pow, Nat.zero_testBit, hi, decide_true, Bool.true_and] using this
  intro i hi
  obtain ⟨h1, h2⟩ := (h.mask (b 30 (by decide)) i).mp hi
  rw [b i (by omega)] at h2; cases h2

theorem epoch_lt (h : Inv m G C.B) : epoch m < 2 ^ 32 := Nat.lt_of_le_of_lt (Core.epoch_le h.toCore).2 h.ser

def Edge (m m' : Mem) : Prop := limit m' = limit m ∧ ∀ c, c ≠ .gl → ∀ i, rd m' c i = rd m c i

def RecNoted (C : Fixed Φ) (m : Mem) (a : Name) : Prop :=
  a ∈ Φ.safe ∧ C.rank a < limit m ∧ (C.out a = true → soiled m = epoch m)

theorem wp_soil (H : RecHost nm C) (h : Inv m G C.B) {c : Cnd} (hQ : ∀ m', (∀ F sp, @SI Φ m G C.B (seenStat C) _ m' G F sp) →
    Edge m m' → (c.holds m l → soiled m' = epoch m') → Q m' l) :
    wp P (fun _ => True) n (when c (.store .gl #97 (R.C 4))) Q m l := by
  have he : epoch m < 2 ^ 64 := rd_lt m .gl 4
  let _ := seenStat C
  refine wp_when (fun hc => wp_store ?_) fun hc => hQ m (fun F sp => SI.refl h F sp) ⟨rfl, fun _ _ _ => rfl⟩ fun h => absurd h hc
  have hl : limit (wr m .gl 97 (epoch m)) = limit m := limit_eq (gl_wr _ _ _ _ he (by decide) (by decide)) (gl_wr _ _ _ _ he (by decide) (by decide))
  exact hQ _ (soil_edit.si (soil_ok H h) (gl_wr _ _ _ _ he (by decide) (by decide))) ⟨hl, fun c h i => rd_wr_col h _ _ _ _⟩ fun _ => soiled_wr

theorem wp_note (H : RecHost nm C) (h : Inv m G C.B) {a : Exp} {r : Nat} {c : Name} (hc : G.name (a.eval m l) = some c)
    (hQ : ∀ m' v, (∀ F sp, @SI Φ m G C.B (seenStat C) _ m' G F sp) → Edge m m' → RecNoted C m' (Φ.home c) → Q m' (set l r v)) :
    wp P (fun _ => True) n (note a r) Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, h2⟩ => wp_soil H h fun m' S e k => hQ m' _ S e ?_)))
  evloc [epochRowE] at h1 h2 k
  obtain ⟨a1, a2, a3⟩ := (H.get h.tabs).home _ c hc h1
  exact ⟨a1, e.1 ▸ Nat.lt_of_le_of_lt a2 ((row_lt (epoch_lt h) (rd_lt m .ci _)).mp h2), fun o => k (a3.mp o)⟩

theorem wp_noteLit (H : RecHost nm C) (h : Inv m G C.B) {k : Exp} {r : Nat} {x : Literal} (hx : k.eval m l = x.kind)
    (hQ : ∀ m' v, (∀ F sp, @SI Φ m G C.B (seenStat C) _ m' G F sp) →
      (∀ a ∈ (Φ.expand x).names, RecNoted C m' (Φ.home a)) → LitTyped C.B x → Q m' (set l r v)) :
    wp P (fun _ => True) n (noteLit k r) Q m l := by
  have e1 : (100 + x.kind) % 2 ^ 64 = 100 + x.kind := by cases x <;> rfl
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, h2⟩ => wp_soil H h fun m' S e j => hQ m' _ S (fun a ha => ?_) ?_)))
  all_goals evloc [epochRowE, hx, e1] at h1 h2 j
  rotate_left
  · exact (H.get h.tabs).litTyped x h1
  obtain ⟨a1, a2, a3⟩ := (H.get h.tabs).lits x h1 a ha
  exact ⟨a1, e.1 ▸ Nat.lt_of_lt_of_le a2 (by have := mt (lt_row (epoch_lt h) (by omega)).mpr h2; simp only [litRow]; omega), fun o => j (by have := a3 o; simp only [litRow] at this; omega)⟩

theorem Seen.of {I ps us} {t : Tree} (hi : G.inst I = some (ps, us)) (hl : t.levelsIn ps = true)
    (hu : t.Uses C.use C.sort) (hn : ∀ l ∈ t.lits, LitTyped C.B l) (h : ∀ a ∈ t.consts Φ, RecNoted C m a) : Seen C m G I t := ⟨ps, us, hi, hl, hu, hn, h⟩

theorem part_index {w i : Nat} (hi : i < 3) : (idxOf w * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf w * 3 + i := by
  have : idxOf w < 2 ^ 31 := Nat.mod_lt _ (by decide)
  omega

theorem see_ok (H : RecHost nm C) (hP : P .see = seeP) (h1 : ∀ k < n, LevelsSeen C.B P k) (h2 : ∀ k < n, LinstSeen C.B P k)
    (hS : Spares P outer own [8, 9, 96, 97]) : @SeeSpec Φ C.B (seenStat C) _ P n := by
  let _ := seenStat C
  rintro m G t tt _ hI ht rfl hme hk
  have hS : Spares P outer own (8 :: 9 :: @Stat.gls Φ C.B (seenStat C)) := hS
  have R := H.get hI.tabs
  obtain ⟨⟨ps, us⟩, hme⟩ := Option.isSome_iff_exists.mp hme
  unfold Runs; rw [hP]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h50 => ?_) fun h50 => wp_ite (fun h49 => ?_) fun h49 =>
    wp_ite (fun h52 => ?_) fun h52 => wp_seq (wp_need fun h53 => ?_)))))
  all_goals evloc at *
  · have hn := (hI.terms t tt ht).node
    have : ∃ c vs, tt = .const c vs ∧ G.name (idxOf (rd m .nd t)) = some c ∧ G.list (rd m .nd t % 2 ^ 27) = some vs := by
      cases hn with
      | const _ a b => exact ⟨_, _, rfl, a, b⟩
      | _ => omega
    obtain ⟨c, vs, rfl, hc, hv⟩ := this
    refine wp_seq (call_of (fun k hk => (h1 k hk m G _ _ vs ps us hI hv hme).apart hS) ?_)
    rintro m₁ r₁ ⟨⟨⟨G₁, S₁⟩, hl⟩, a₁⟩
    have S₁' : ∀ F sp, SI m G C.B m₁ G₁ F sp := fun F sp => .all S₁ a₁
    have K := (S₁ 0).grow.ghost
    refine wp_note (c := c) H (S₁ 0).inv (by change G₁.name (idxOf (rd m .nd t)) = _; exact K.name hc) fun m₂ v S₂ _ hN => ⟨G₁, fun F sp =>
      (S₁' F sp).trans (S₂ F sp) (Nat.le_refl _) (Nat.le_refl _), fun _ => ?_⟩
    exact Seen.of (K.inst hme) hl (R.uses _ _ ht) (fun l h => by simp [Tree.lits] at h) fun a ha => by cases ha; exact hN
  · obtain ⟨-, rfl⟩ := R.sort t tt ht h49
    refine call_of (fun k hk => (h2 k hk m G t _ _ ps us hI ht h49 hme).apart hS) ?_
    rintro m₁ r₁ ⟨⟨⟨G₁, S₁⟩, hl⟩, a₁⟩
    exact ⟨G₁, fun F sp => .all S₁ a₁, fun _ => .of ((S₁ 0).grow.ghost.inst hme) hl (R.uses _ _ ht) (fun l h => by simp [Tree.lits] at h) fun a ha => by simp [Tree.consts] at ha⟩
  · obtain ⟨S, i, e, rfl, hs, -⟩ := (hI.terms t tt ht).node.proj_of h52
    have fin : ∀ v, G.name v = some S → wp P (fun _ => True) n (note &3 4) (fun m' _ => ∃ G', (∀ F sp, SI m G C.B m' G' F sp) ∧
        ((∀ S' i' e', Tree.proj S i e = .proj S' i' e' → Stat.seen C.B m' G' (rd m .gl 9) e') →
          Stat.seen C.B m' G' (rd m .gl 9) (.proj S i e))) m (set (set (set (args [t]) 1 (rd m .nd t)) 2 (rd m .nd t / 2 ^ 58)) 3 v) := by
      intro v hv
      refine wp_note (c := S) H hI (by evloc at *; exact hv) fun m₂ v S₂ _ hN => ⟨G, S₂, fun he => ?_⟩
      obtain ⟨ps', us', h3, h4, u1, n1, h5⟩ := he _ _ _ rfl
      exact ⟨ps', us', h3, h4, u1, n1, fun a ha => ha.elim (fun e => by cases e; exact hN) (h5 a)⟩
    refine wp_seq (wp_ite (fun hs' => wp_set (fin _ ?_)) fun hs' => wp_set (fin _ ?_))
    · show G.name (rd m .jt ((idxOf (rd m .nd t) * 3 % 2 ^ 64 + 0) % 2 ^ 64)) = _
      rw [part_index (by decide)]
      rw [pcell, ite_eq_left (show t < 2 ^ 30 from hs')] at hs; exact hs
    · show G.name (rd m .jw ((idxOf (rd m .nd t) * 3 % 2 ^ 64 + 0) % 2 ^ 64)) = _
      rw [part_index (by decide)]
      rw [pcell, ite_eq_right (show ¬ t < 2 ^ 30 from hs')] at hs; exact hs
  · obtain ⟨k, hk3, e⟩ : ∃ k < 3, rd m .nd t / 2 ^ 58 = 53 + k := ⟨rd m .nd t / 2 ^ 58 - 53, by omega, by omega⟩
    obtain ⟨x, rfl, hx⟩ := (hI.terms t tt ht).node.lit_of e hk3
    refine wp_noteLit (x := x) H hI (by evloc at *; rw [e, hx]; omega) fun m₂ v S₂ hN hy => ⟨G, S₂, fun _ => ?_⟩
    refine .of hme rfl trivial (fun l h => by simp only [Tree.lits, Set.mem] at h; exact h ▸ hy) ?_
    rintro a ⟨b, hb, rfl⟩; exact hN b hb

theorem conty_ok (H : RecHost nm C) (hP : P .conty = contyP) (h1 : ∀ k < n, InstOf nm C.B P k) : ContySpec C.B P n := by
  intro m G a r c us hI hc _ _
  unfold Runs; rw [hP]
  refine wp_seq (wp_set (wp_seq (wp_need fun h2 => wp_seq (wp_need fun h3 => ?_))))
  evloc at *
  have hn := hI.con _ _ _ _ hc
  obtain ⟨A, hA, hT⟩ := (H.get hI.tabs).type a c hn h2
  refine call_of (fun k hk => h1 k hk m G a r c us _ hI hc (rd_lt m .cl _)) ?_
  rintro m₁ x ⟨G₁, S₁, hx, hl, hi⟩
  have K := (S₁ 0).grow
  have ci := K.fixed .ci (by simp) a
  obtain ⟨A', hA', hT'⟩ := (H.get (S₁ 0).inv.tabs).type a c (K.ghost.name hn) (by rw [ci]; exact h2)
  cases (Prod.mk.inj (Option.some.inj (hA.symm.trans hA'))).2
  exact ⟨G₁, _, A, S₁, hx, hi, hl, hA, hT', closed_of_mask (hI.terms _ _ hT) h3⟩

end Soulgem.R
