module

public import Soulgem.Checker.Evaluate.ScopeOk

/-! The variable sets of wide terms are made on demand, one word for 64 variables. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

theorem wide_iff {t : Nat} : ¬ rd m .mk t / 2 ^ 30 % 2 ^ 1 = 0 ↔ (rd m .mk t).testBit 30 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp

theorem rng_wide {t : Nat} (h : (rd m .mk t).testBit 30) : rng m t = rd m .mk t / 2 ^ 14 % 2 ^ 16 := ite_eq_left h

theorem setLen_le (t : Nat) : setLen m t ≤ 1024 := by
  unfold setLen rng; split <;> omega

theorem chunks_le (t : Nat) : chunks m t ≤ 128 := by
  unfold chunks rng; split <;> omega

theorem chunksE_eval {l : Loc} {e : Exp} {t : Nat} (he : e.eval m l = rd m .mk t) (hw : (rd m .mk t).testBit 30) :
    (chunksE e).eval m l = chunks m t := by
  evloc [chunksE, rangeE, he, chunks, rng_wide hw]; omega

theorem lenE_eval {l : Loc} {e : Exp} {t : Nat} (he : e.eval m l = rd m .mk t) (hw : (rd m .mk t).testBit 30) :
    (lenE e).eval m l = setLen m t := by
  evloc [lenE, rangeE, he, setLen, rng_wide hw]; omega

section
variable {p q : Nat → Prop} {j a b : Nat}

theorem SetWord.congr (h : SetWord p j a) (hp : ∀ i, p i ↔ q i) : SetWord q j a :=
  ⟨h.1, fun i hi => (h.2 i hi).trans (hp _)⟩

theorem SetWord.or (h : SetWord p j a) (h' : SetWord q j b) : SetWord (fun i => p i ∨ q i) j (a ||| b) :=
  ⟨Nat.or_lt_two_pow h.1 h'.1, fun i hi => by
    rw [Nat.testBit_or, Bool.or_eq_true, h.2 i hi, h'.2 i hi]⟩

theorem SetWord.shift (h : SetWord p j a) (h' : SetWord p (j + 1) b) :
    SetWord (fun i => p (i + 1)) j (a / 2 ^ 1 ||| b * 2 ^ 63 % 2 ^ 64) := by
  refine ⟨Nat.or_lt_two_pow (by have := h.1; omega) (Nat.mod_lt _ (by decide)), fun i hi => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  by_cases e : i = 63
  · subst e
    have h1 : a.testBit (63 + 1) = false := Nat.testBit_lt_two_pow h.1
    have := h'.2 0 (by decide)
    simp only [h1, Bool.false_or, Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.lt_succ_self]
    rw [this, show 64 * (j + 1) + 0 = 64 * j + 63 + 1 by omega]
  · have := h.2 (i + 1) (by omega)
    simp only [show ¬ 63 ≤ i by omega, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
    rw [this, show 64 * j + (i + 1) = 64 * j + i + 1 by omega]

theorem SetWord.none (h : ∀ i < 64, ¬ p (64 * j + i)) : SetWord p j 0 :=
  ⟨by decide, fun i hi => by simpa using h i hi⟩

theorem SetWord.empty (h : SetWord p j 0) {i : Nat} (hi : i / 64 = j) : ¬ p i := fun hp => by
  have := (h.2 (i % 64) (by omega)).mpr (by rwa [show 64 * j + i % 64 = i by omega])
  simp at this

variable {S S' : Nat → Prop} {c : Nat}

theorem ChunkAt.congr (h : ChunkAt m S p c a) (hp : ∀ i, i / 512 = c → (p i ↔ q i)) : ChunkAt m S q c a :=
  h.imp (fun ⟨h0, h⟩ => ⟨h0, fun i hi => mt (hp i hi).mpr (h i hi)⟩) fun ⟨h0, h⟩ => ⟨h0, fun k hk =>
    ⟨(h k hk).1, (h k hk).2.1, fun i hi => ((h k hk).2.2 i hi).trans (hp _ (by omega))⟩⟩

theorem ChunkAt.keep (h : ChunkAt m S p c a) (hs : ∀ i, S i → S' i ∧ rd m' .xw i = rd m .xw i) : ChunkAt m' S' p c a :=
  h.imp id fun ⟨h0, h⟩ => ⟨h0, fun k hk => ⟨(hs _ (h k hk).1).1, by rw [(hs _ (h k hk).1).2]; exact (h k hk).2⟩⟩

theorem ChunkAt.none (h : ∀ i, i / 512 = c → ¬ p i) : ChunkAt m S p c 0 := .inl ⟨rfl, h⟩

theorem ChunkAt.free (h : ChunkAt m S p c 0) : ∀ i, i / 512 = c → ¬ p i := h.elim (·.2) fun h => absurd rfl h.1

end

def setEnd (m : Mem) : Nat := if rd m .xk setRows = epoch m then rd m .xs setRows else 0

structure SetsOnly (m m' : Mem) : Prop where
  same : ∀ c, c ∉ [Col.xt, .xk, .xs, .xw] → ∀ i, rd m' c i = rd m c i
  free : setEnd m ≤ setEnd m'
  word : ∀ i < R.setEnd m, rd m' .xw i = rd m .xw i

def PartAt (m : Mem) (t : Nat) (tt : Tree) (a : Nat) : Prop :=
  (rd m .mk t).testBit 30 → SetAt m t tt a (setEnd m)

def wordAt (m : Mem) (a j : Nat) : Nat :=
  if rd m .xw (a + j / 8) = 0 then 0 else rd m .xw (rd m .xw (a + j / 8) + j % 8)

theorem wordAt_congr (h : ∀ i, rd m' .xw i = rd m .xw i) (a j : Nat) : wordAt m' a j = wordAt m a j := by
  simp only [wordAt, h]

theorem SetAt.word {t : Nat} {tt : Tree} {a e j : Nat} (h : SetAt m t tt a e) (hj : j < setLen m t) :
    SetWord tt.reads j (wordAt m a j) := by
  unfold wordAt
  rcases h.2 (j / 8) (by unfold chunks; unfold setLen at hj; omega) with ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [ite_eq_left h0]; exact .none fun i hi => h _ (by omega)
  · rw [ite_eq_right h0]
    have := (h (j % 8) (by omega)).2
    rwa [show 8 * (j / 8) + j % 8 = j by omega] at this

def WsetSpec (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G t tt, Inv m G B → G.term t = some tt →
  Runs P n .wset [t] m fun m' r => Inv m' G B ∧ SetsOnly m m' ∧ PartAt m' t tt r

theorem SetsOnly.refl (m : Mem) : SetsOnly m m := ⟨fun _ _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem SetsOnly.trans (h : SetsOnly m m') (h' : SetsOnly m' m'') : SetsOnly m m'' :=
  ⟨fun c hc i => (h'.same c hc i).trans (h.same c hc i), Nat.le_trans h.free h'.free,
    fun i hi => (h'.word i (Nat.lt_of_lt_of_le hi h.free)).trans (h.word i hi)⟩

theorem SetsOnly.len (h : SetsOnly m m') (t : Nat) : setLen m' t = setLen m t := by
  unfold R.setLen rng; rw [h.same .mk (by decide)]

theorem SetsOnly.chunks (h : SetsOnly m m') (t : Nat) : chunks m' t = chunks m t := by
  unfold R.chunks rng; rw [h.same .mk (by decide)]

theorem SetAt.keep {t : Nat} {tt : Tree} {a e e' : Nat} (h : SetAt m t tt a e) (hc : R.chunks m' t = R.chunks m t) (he : e ≤ e')
    (hw : ∀ i < e, rd m' .xw i = rd m .xw i) : SetAt m' t tt a e' :=
  ⟨by rw [hc]; exact Nat.le_trans h.1 he, fun c hc' => by
    rw [hc] at hc'; rw [hw _ (by have := h.1; omega)]
    exact (h.2 c hc').keep fun i (hi : i < e) => ⟨Nat.lt_of_lt_of_le hi he, hw i hi⟩⟩

theorem PartAt.keep {t : Nat} {tt : Tree} {a : Nat} (h : PartAt m t tt a) (S : SetsOnly m m') : PartAt m' t tt a := by
  intro hw
  rw [S.same .mk (by decide)] at hw
  exact (h hw).keep (S.chunks t) S.free S.word

theorem sets_inv (h : Inv m G B) (hq : ∀ c, c ∉ [Col.xt, .xk, .xs, .xw] → ∀ i, rd m' c i = rd m c i)
    (hs : SetsOk m' G) : Inv m' G B ∧ Grow m G m' G := by
  have g := hq .gl (by decide)
  have e0 : R.nv m' = R.nv m := g 0
  have K : Grow m G m' G := ⟨.refl G, Nat.le_of_eq e0.symm, Nat.le_of_eq (g 1).symm,
    fun _ c hc => hq c (by revert c; decide) _, fun _ => hq _ (by decide) _, fun c hc => hq c (by revert c; decide),
    fun _ => hq _ (by decide) _⟩
  have is : ∀ {v}, Is m' v → Is m v := fun hv => ⟨hv.1, e0 ▸ hv.2⟩
  have e2 : R.ser m' = R.ser m := g 2
  refine ⟨h.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (g 4) ⟨fun c hc => hq c fun h1 => hc ?_, fun i _ _ => g i,
    fun c hc v hv => .inl ⟨is hv, hq c (by revert c; decide) v⟩⟩ ⟨Nat.le_of_eq e2.symm, fun _ _ h => .inl h⟩ <|
    h.step K ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => .inl)
      (fun v hv => (h.digs v (is hv)).keep (is hv) K (fun _ => id) (hq _ (by decide) v) fun i _ _ => hq _ (by decide) i) (hq _ (by decide)) (hq _ (by decide) 0)
      (fun v hv => .inl (is hv)) (fun _ _ h => .inl h) ⟨Nat.le_of_eq e2.symm, e2 ▸ h.ser⟩ (g 4) (fun i _ _ => g i)
      (fun i => .inl fun c hc => hq c (by revert c; decide) i) (fun v hv => .inl ⟨is hv, hq _ (by decide) v⟩)
      (fun i => .inl fun c hc => hq c (by revert c; decide) i)
      (.inr hs) (Nat.le_trans (Nat.le_of_eq (g 1)) h.nav) (by rw [e0, g 5]; exact h.nv)
      (Nat.le_trans (Nat.le_of_eq (g 3)) h.vsp), K⟩
  exact (by decide : ∀ c ∈ [Col.xt, .xk, .xs, .xw], c ∈ mine) c h1

theorem SetsOnly.step (S : SetsOnly m m') (h : Inv m G B) (h' : Inv m' G B) (F : Nat) : Step m G B m' G F :=
  ⟨h', (sets_inv h S.same h'.sets).2, fun _ _ => S.same _ (by decide) _, fun _ _ => S.same _ (by decide) _,
    S.same .gl (by decide) 3, S.same .gl (by decide) 4⟩

theorem setEnd_lt (m : Mem) : setEnd m < 2 ^ 32 := by
  unfold setEnd; split
  · exact rd_lt m .xs _
  · decide

theorem set_set {l : Loc} {x a b : Nat} : set (set l x a) x b = set l x b := by funext y; simp only [set]; split <;> rfl

theorem readWord_ok {a r A j : Nat} {e : Exp} {l : Loc} {Q : Mem → Loc → Prop} (ha : l a = A) (he : e.eval m l = j)
    (he' : ∀ v, e.eval m (set l r v) = j) (hA : A < 2 ^ 32) (hj : j < 2 ^ 32) (hQ : Q m (set l r (wordAt m A j))) :
    wp (prog X) (fun _ => True) n (readWord a e r) Q m l := by
  have ea : (A + j / 2 ^ 3) % 2 ^ 64 = A + j / 8 := by omega
  refine wp_seq (wp_set (wp_when (fun h => wp_set ?_) fun h => ?_)) <;> evloc [ha, he, ea] at h ⊢
  · rw [set_set]
    simp only [he', rd, Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide)] at h ⊢
    simpa only [wordAt, rd, h, ite_false] using hQ
  · simpa only [wordAt, Classical.not_not.mp h, ite_true] using hQ

theorem wordOf_ok {x a r j t b : Nat} {tt : Tree} {e : Exp} {l : Loc} {Q : Mem → Loc → Prop} (T : TermOk m G t tt)
    (hp : PartAt m t tt b) (hx : l x = t) (ha : l a = b) (he : e.eval m l = j)
    (he' : ∀ v, e.eval m (set l r v) = j) (hj : j < 2 ^ 32) (hQ : ∀ r', SetWord tt.reads j r' → Q m (set l r r')) : wp (prog X) (fun _ => True) n (wordOf x a e r) Q m l := by
  refine wp_ite (fun hw => ?_) fun hw => ?_ <;> evloc [wideE, hx] at hw
  · have hw := wide_iff.mp hw
    have hn := lenE_eval (l := l) (e := L .mk &x) (by evloc [hx]) hw
    refine wp_ite (fun h => readWord_ok ha he he' (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (hp hw).1) (setEnd_lt m)) hj
      (hQ _ ((hp hw).word ?_))) fun h => wp_set ?_ <;> simp only [Cnd.holds, he, hn] at h
    · exact h
    · refine hQ 0 (.none fun i hi hr => ?_)
      have := (T.wide hw _ hr).1; unfold setLen at h; omega
  · have hm := T.mask (by simpa using mt wide_iff.mpr hw)
    refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> evloc [he] at h
    · subst h
      evloc [hx]
      refine hQ _ ⟨by omega, fun i hi => ?_⟩
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, Nat.mul_zero, Nat.zero_add, hm]
    · exact hQ 0 (.none fun i hi hr => by have := ((hm _).mp hr).1; omega)

structure TermParts (m : Mem) (G : Ghost) (tt : Tree) (l : Loc) : Prop where
  one : ∃ t₁ t₂, G.term (l 4) = some t₁ ∧ G.term (l 5) = some t₂ ∧
    (l 7 ≠ 1 ∧ (∀ i, t₁.reads i ∨ t₂.reads i ↔ tt.reads i) ∨
      l 7 = 1 ∧ ∃ t₃, G.term (l 6) = some t₃ ∧ ∀ i, (t₁.reads i ∨ t₂.reads i) ∨ t₃.reads (i + 1) ↔ tt.reads i)

theorem parts_ok {t : Nat} {tt : Tree} {l : Loc} {Q : Mem → Loc → Prop} (T : TermOk m G t tt) (h0 : l 0 = t)
    (h2 : l 2 = rd m .nd t) (hb : rd m .nd t / 2 ^ 58 ≠ 48)
    (hQ : ∀ l', TermParts m G tt l' → (∀ y < 4, l' y = l y) → Q m l') :
    wp (prog X) (fun _ => True) n wsetP.parts Q m l := by
  have t31 := T.id
  have ei : ∀ i < 3, (rd m .nd t / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf (rd m .nd t) * 3 + i := by
    intro i hi; unfold idxOf; omega
  refine wp_seq (wp_set (wp_ite (fun h => ?_) fun h => wp_ite (fun h' => ?_) fun h' => ?_)) <;>
    evloc [h2] at h <;>
    try evloc [h2] at h'
  · refine wp_seq (wp_set (wp_set (hQ _ ⟨?_⟩ fun y hy => ?_)))
    · cases T.node with
      | @app f a _ h3 h4 =>
        exact ⟨f, a, by simpa [set, Exp.eval, fnE, fnOf, h2] using h3, by simpa [set, Exp.eval, argE, argOf, h2] using h4,
          .inl ⟨by simp [set, Exp.eval], fun _ => Iff.rfl⟩⟩
      | _ => omega
    · simp [set, show y ≠ 4 ∧ y ≠ 5 ∧ y ≠ 7 by omega]
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set (hQ _ ⟨?_⟩ fun y hy => ?_)))))))
    · cases T.node with
      | @lam A b _ h3 h4 | @pi A b _ h3 h4 =>
        exact ⟨A, A, by simpa [set, Exp.eval, fnE, fnOf, h2] using h4, by simpa [set, Exp.eval, fnE, fnOf, h2] using h4,
          .inr ⟨by simp [set, Exp.eval], b, by simpa [set, Exp.eval, argE, argOf, h2] using h3, fun i => by
            simp [Tree.reads]⟩⟩
      | _ => omega
    · simp [set, show y ≠ 4 ∧ y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 7 by omega]
  · refine wp_seq (wp_set (wp_ite (fun h3 => wp_seq (wp_set ?_)) fun h3 => wp_seq (wp_need fun h4 => ?_))) <;>
      evloc [idxE, h2] at h3
    · obtain ⟨A, v, b, rfl, p0, p1, p2⟩ : ∃ A v b, tt = .letE A v b ∧ G.term (part m t 0) = some A ∧
          G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
        cases T.node with
        | letE _ h5 h6 h7 => exact ⟨_, _, _, rfl, h7, h5, h6⟩
        | _ => omega
      refine wp_ite (fun h5 => ?_) fun h5 => ?_ <;>
        evloc [h0] at h5 <;>
        simp only [part, h5, ite_true, ite_false] at p0 p1 p2 <;>
        refine wp_seq (wp_set (wp_seq (wp_set (wp_set (hQ _ ⟨?_⟩ fun y hy => ?_))))) <;>
        first
        | (simp only [set, show y ≠ 4 ∧ y ≠ 5 ∧ y ≠ 6 ∧ y ≠ 7 ∧ y ≠ 14 by omega, ite_false]; done)
        | (evloc [idxE, h2, ei _ (by decide : 0 < 3), ei _ (by decide : 1 < 3), ei _ (by decide : 2 < 3)]
           exact ⟨A, v, p0, p1, .inr ⟨trivial, b, p2, fun i => by simp [Tree.reads, or_assoc]⟩⟩)
    · evloc [h2] at h4
      obtain ⟨S, i, e, rfl, p2⟩ : ∃ S i e, tt = .proj S i e ∧ G.term (pcell m t 2) = some e := by
        cases T.node with
        | proj _ _ _ h5 => exact ⟨_, _, _, rfl, h5⟩
        | _ => omega
      refine wp_seq (wp_ite (fun h5 => wp_set (wp_set (hQ _ ⟨?_⟩ fun y hy => ?_))) fun h5 =>
          wp_set (wp_set (hQ _ ⟨?_⟩ fun y hy => ?_))) <;>
        evloc [h0] at h5 <;>
        simp only [pcell, h5, ite_true, ite_false] at p2 <;>
        first
        | (simp only [set, show y ≠ 4 ∧ y ≠ 5 ∧ y ≠ 7 ∧ y ≠ 14 by omega, ite_false]; done)
        | (evloc [idxE, h2, ei _ (by decide : 2 < 3)]
           exact ⟨e, e, p2, p2, .inl ⟨by decide, fun i => by simp [Tree.reads]⟩⟩)

def PartSets (m : Mem) (G : Ghost) (tt : Tree) (l : Loc) : Prop :=
  ∃ t₁ t₂, G.term (l 4) = some t₁ ∧ G.term (l 5) = some t₂ ∧ PartAt m (l 4) t₁ (l 8) ∧ PartAt m (l 5) t₂ (l 9) ∧
    (l 7 ≠ 1 ∧ (∀ i, t₁.reads i ∨ t₂.reads i ↔ tt.reads i) ∨ l 7 = 1 ∧ ∃ t₃, G.term (l 6) = some t₃ ∧
      PartAt m (l 6) t₃ (l 10) ∧ ∀ i, (t₁.reads i ∨ t₂.reads i) ∨ t₃.reads (i + 1) ↔ tt.reads i)

theorem PartSets.keep {tt : Tree} {l l' : Loc} (h : PartSets m G tt l) (S : SetsOnly m m') (hl : ∀ y < 11, l' y = l y) :
    PartSets m' G tt l' := by
  obtain ⟨t₁, t₂, h1, h2, h3, h4, h5⟩ := h
  unfold PartSets
  simp only [hl 4 (by decide), hl 5 (by decide), hl 6 (by decide), hl 7 (by decide), hl 8 (by decide), hl 9 (by decide),
    hl 10 (by decide)]
  exact ⟨t₁, t₂, h1, h2, h3.keep S, h4.keep S, h5.imp id fun ⟨a, t₃, b, c, d⟩ => ⟨a, t₃, b, c.keep S, d⟩⟩

theorem sets_ok (hs : ∀ j < n, WsetSpec B (prog X) j) {tt : Tree} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B)
    (hp : TermParts m G tt l) (hQ : ∀ m' l', Inv m' G B → SetsOnly m m' → (∀ y < 8, l' y = l y) →
      PartSets m' G tt l' → Q m' l') :
    wp (prog X) (fun _ => True) n wsetP.sets Q m l := by
  obtain ⟨t₁, t₂, h1, h2, h3⟩ := hp.one
  refine wp_seq (call_of (fun j hj => hs j hj m G _ t₁ hI h1) fun m₁ r₁ ⟨I₁, S₁, p₁⟩ => wp_seq (call_of (fun j hj =>
    hs j hj m₁ G _ t₂ I₁ (by simpa [set, Exp.eval] using h2)) fun m₂ r₂ ⟨I₂, S₂, p₂⟩ => wp_when (fun h => ?_) fun h => ?_)) <;>
    evloc at h p₁ p₂
  · obtain ⟨-, t₃, h4, h5⟩ := h3.resolve_left fun h' => h'.1 h
    refine call_of (fun j hj => hs j hj m₂ G _ t₃ I₂ (by simpa [set, Exp.eval] using h4)) fun m₃ r₃ ⟨I₃, S₃, p₃⟩ => ?_
    evloc at p₃
    refine hQ m₃ _ I₃ ((S₁.trans S₂).trans S₃) (fun y hy => by simp [set, show y ≠ 8 ∧ y ≠ 9 ∧ y ≠ 10 by omega])
      ⟨t₁, t₂, h1, h2, ?_, ?_, .inr ⟨h, t₃, h4, ?_, h5⟩⟩
    · exact (p₁.keep S₂).keep S₃
    · exact p₂.keep S₃
    · exact p₃
  · obtain ⟨-, h5⟩ := h3.resolve_right fun h' => h h'.1
    refine hQ m₂ _ I₂ (S₁.trans S₂) (fun y hy => by simp [set, show y ≠ 8 ∧ y ≠ 9 by omega])
      ⟨t₁, t₂, h1, h2, ?_, ?_, .inl ⟨h, h5⟩⟩
    · exact p₁.keep S₂
    · exact p₂

theorem placeIn_ok {x a r c t b : Nat} {tt : Tree} {e : Exp} {l : Loc} {Q : Mem → Loc → Prop} (T : TermOk m G t tt)
    (hp : PartAt m t tt b) (hx : l x = t) (ha : l a = b) (he : e.eval m l = c) (hc : c < 2 ^ 32)
    (hQ : ∀ q, (c ≠ 0 ∨ (rd m .mk t).testBit 30 → ChunkAt m (· < setEnd m) tt.reads c q) → Q m (set l r q)) :
    wp (prog X) (fun _ => True) n (placeIn x a e r) Q m l := by
  refine wp_ite (fun h => wp_set (hQ _ fun _ => ?_)) fun h => wp_set (hQ _ fun h' => .none fun i hi hr => ?_) <;>
    simp only [Cnd.holds] at h
  · obtain ⟨h1, h2⟩ := h
    evloc [wideE, hx] at h1
    have hw := wide_iff.mp h1
    obtain ⟨h3, h4⟩ := hp hw
    rw [he, chunksE_eval (l := l) (e := L .mk &x) (by evloc [hx]) hw] at h2
    have := setEnd_lt m
    evloc [ha, he, show (b + c) % 2 ^ 64 = b + c by omega]
    exact h4 c h2
  · evloc [wideE, hx] at h
    by_cases hw : (rd m .mk t).testBit 30
    · refine h ⟨wide_iff.mpr hw, ?_⟩
      rw [he, chunksE_eval (l := l) (e := L .mk &x) (by evloc [hx]) hw]
      have := (T.wide hw _ hr).1; unfold chunks; omega
    · have := ((T.mask (by simpa using hw) _).mp hr).1
      exact h'.elim (by omega) hw

theorem SetsOk.above (h : SetsOk m G) (hq : ∀ c, c ≠ .xw → ∀ i, rd m' c i = rd m c i)
    (hw : ∀ i < setEnd m, rd m' .xw i = rd m .xw i) : SetsOk m' G := by
  obtain ⟨h1, h2⟩ := h
  unfold SetsOk
  simp only [ser, epoch, hq _ (show Col.gl ≠ .xw by decide), hq _ (show Col.xt ≠ .xw by decide),
    hq _ (show Col.xk ≠ .xw by decide), hq _ (show Col.xs ≠ .xw by decide)]
  refine ⟨h1, fun i hi h => ⟨(h2 i hi h).1, fun tt ht => ?_⟩⟩
  obtain ⟨h3, h4⟩ := h2 i hi h
  refine (h4 tt ht).keep (by unfold chunks rng; rw [hq .mk (by decide)]) (Nat.le_refl _) fun j hj => hw _ ?_
  rwa [setEnd, ite_eq_left h3]

theorem row_ok (hO : SetsOk m G) (e1 : epoch m ≤ ser m) (hser : ser m < 2 ^ 32) {t f i k : Nat} {tt : Tree} (hf : f = setEnd m)
    (ht : G.term t = some tt) (t31 : t < 2 ^ 31) (hk : k < 2 ^ 32) (hi : i < setRows) (hfk : f ≤ k)
    (hw : SetAt m t tt f k)
    (hm : m' = wr (wr (wr (wr (wr m .xk setRows (epoch m)) .xs setRows k) .xt i t) .xk i (epoch m)) .xs i f) :
    SetsOnly m m' ∧ PartAt m' t tt f ∧ SetsOk m' G := by
  have e32 : epoch m < 2 ^ 32 := Nat.lt_of_le_of_lt e1 hser
  have q : ∀ c, c ∉ [Col.xt, .xk, .xs, .xw] → ∀ i, rd m' c i = rd m c i := by
    subst hm; intro c hc j; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc; simp [rd_wr, hc]
  have w : ∀ j, rd m' .xw j = rd m .xw j := by subst hm; intro j; simp [rd_wr]
  have ri : i % 2 ^ 32 = i := by unfold setRows at hi; omega
  have rr : setRows % 2 ^ 32 = setRows := by decide
  have rk : ∀ x, rd m' .xk x = if x % 2 ^ 32 = i ∨ x % 2 ^ 32 = setRows then epoch m else rd m .xk x := by
    subst hm; intro x
    simp only [rd_wr, reduceCtorEq, false_and, true_and, ite_false, ri, rr, Col.size, Nat.mod_eq_of_lt e32]
    split <;> split <;> simp_all
  have rx : ∀ x, rd m' .xs x = if x % 2 ^ 32 = i then f else if x % 2 ^ 32 = setRows then k else rd m .xs x := by
    subst hm; intro x
    simp only [rd_wr, reduceCtorEq, false_and, true_and, ite_false, ri, rr, Col.size, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (show f < 2 ^ 32 by omega)]
  have rt : ∀ x, rd m' .xt x = if x % 2 ^ 32 = i then t else rd m .xt x := by
    subst hm; intro x
    simp only [rd_wr, reduceCtorEq, false_and, true_and, ite_false, ri, Col.size,
      Nat.mod_eq_of_lt (show t < 2 ^ 32 by omega)]
  have ni : setRows ≠ i := by omega
  have ep : epoch m' = epoch m := q .gl (by decide) 4
  have k0 : rd m' .xk setRows = epoch m := by rw [rk, rr, ite_eq_left (.inr rfl)]
  have s0 : rd m' .xs setRows = k := by rw [rx, rr, ite_eq_right ni, ite_eq_left rfl]
  have fr : setEnd m' = k := by unfold setEnd; rw [k0, ep, ite_eq_left rfl, s0]
  have S : SetsOnly m m' := ⟨q, by omega, fun j _ => w j⟩
  have at' : ∀ {x tx a e}, e ≤ k → SetAt m x tx a e → SetAt m' x tx a k := fun he h => h.keep (S.chunks _) he fun j _ => w j
  refine ⟨S, fun _ => fr ▸ at' (Nat.le_refl _) hw, fun x => ?_, fun x hx h => ⟨k0.trans ep.symm, ?_⟩⟩
  · rw [show ser m' = ser m from q .gl (by decide) 2, rk]
    split
    · exact e1
    · exact hO.1 x
  · have xx : x % 2 ^ 32 = x := by unfold setRows at hx; omega
    rw [rt, rx, xx, s0]
    split
    · intro tx hx'
      cases ht.symm.trans hx'
      exact at' (Nat.le_refl _) hw
    · next hn =>
      rw [ite_eq_right (by omega)]
      rw [rk, xx, ite_eq_right (by omega), ep] at h
      obtain ⟨h1, h2⟩ := hO.2 x hx h
      intro tx hx'
      have : f = rd m .xs setRows := by rw [hf, setEnd, ite_eq_left h1]
      exact at' (by omega) (h2 tx hx')

theorem bvar_word {i j : Nat} (hi : i < 2 ^ 31) : SetWord (Tree.bvar i).reads j
    (if i / 2 ^ 6 = j then 1 * 2 ^ (i % 2 ^ 6 % 64) % 2 ^ 64 else 0) := by
  split
  · refine ⟨Nat.mod_lt _ (by decide), fun x hx => ?_⟩
    rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.testBit_two_pow,
      decide_eq_true_iff]
    simp only [Tree.reads]; omega
  · exact .none fun x hx h => by simp only [Tree.reads] at h; omega

theorem word_ok {t : Nat} {tt : Tree} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (h2 : l 2 = rd m .nd t)
    (hj : l 23 < 2 ^ 31) (hf : rd m .nd t / 2 ^ 58 = 48 ∧ tt = .bvar (idxOf (rd m .nd t)) ∨
      rd m .nd t / 2 ^ 58 ≠ 48 ∧ PartSets m G tt l)
    (hQ : ∀ l', (∀ y < 20, l' y = l y) → SetWord tt.reads (l 23) (l' 20) → Q m l') :
    wp (prog X) (fun _ => True) n wsetP.word Q m l := by
  refine wp_ite (fun h => ?_) fun h => ?_ <;> evloc [wsetP.bvar, h2] at h
  · obtain ⟨-, rfl⟩ := hf.resolve_right fun h' => h'.1 h
    have b := bvar_word (i := idxOf (rd m .nd t)) (j := l 23) (by unfold idxOf; omega)
    refine wp_seq (wp_set (wp_when (fun h' => wp_set (hQ _ (fun y hy => ?_) ?_)) fun h' => hQ _ (fun y hy => ?_) ?_)) <;>
      try simp only [set, show y ≠ 20 by omega, ite_false]
    all_goals
      evloc [idxE, h2] at h' ⊢
      simp only [idxOf, h', ite_true, ite_false] at b
      exact b
  · obtain ⟨-, t₁, t₂, h4, h5, p₁, p₂, h3⟩ := hf.resolve_left fun h' => h h'.1
    have e1 : (l 23 + 1) % 2 ^ 64 = l 23 + 1 := by omega
    refine wp_seq (wordOf_ok (hI.terms _ _ h4) p₁ rfl rfl rfl (fun _ => rfl) (by evloc; omega) fun r₁ b₁ =>
      wp_seq (wordOf_ok (hI.terms _ _ h5) p₂ rfl rfl rfl (fun _ => rfl) (by evloc; omega)
        fun r₂ b₂ => wp_seq (wp_set (wp_when (fun h7 => ?_) fun h7 => ?_)))) <;>
      evloc at h7 b₁ b₂
    · obtain ⟨-, t₃, h6, p₃, h8⟩ := h3.resolve_left fun h' => h'.1 h7
      refine wp_seq (wordOf_ok (hI.terms _ _ h6) p₃ rfl rfl rfl (fun _ => rfl)
        (by evloc; omega) fun r₃ b₃ =>
          wp_seq (wordOf_ok (hI.terms _ _ h6) p₃ rfl rfl rfl (fun _ => rfl)
            (by evloc; omega) fun r₄ b₄ => wp_set (hQ _ (fun y hy => ?_) ?_)))
      · simp only [set, show y ≠ 20 ∧ y ≠ 21 ∧ y ≠ 22 by omega, ite_false]
      · evloc [e1] at b₃ b₄ ⊢
        exact ((b₁.or b₂).or (b₃.shift b₄)).congr h8
    · obtain ⟨-, h8⟩ := h3.resolve_right fun h' => h7 h'.1
      refine hQ _ (fun y hy => ?_) ?_
      · simp only [set, show y ≠ 20 ∧ y ≠ 21 by omega, ite_false]
      · evloc
        exact (b₁.or b₂).congr h8

end Soulgem.R
