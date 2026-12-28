module

public import Soulgem.Checker.Blocks.BlkFact
public import Soulgem.Checker.Blocks.BlkProg
public import Soulgem.Checker.Records.RecOk
public import Soulgem.Checker.Levels.Bridge

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table}

inductive Found1
  | sort (As : List Tree) (A : Tree) (l : RawLevel)
  | eq (As : List Tree) (A B : Tree)
  | typed (As : List Tree) (A : Tree)
  | le (l u : RawLevel)

/-- What a declaration is checked against: the constants that it may name, and the worlds in which its facts hold. -/
class Need (B : Judge Φ) where
  names : Set Name
  At : World B → Prop

abbrev Need.worlds (B : Judge Φ) [Need B] : Worlds Φ := ⟨B, Need.At⟩

def Found1.Holds (B : Judge Φ) [Need B] (ps : List Name) (us : List RawLevel) : Found1 → Prop
  | sort As A l => l.levelsIn ps = true ∧ SortIn (Need.worlds B) ps us As.reverse A l
  | eq As A A' => EqIn (Need.worlds B) ps us As.reverse A A'
  | typed As A => TypedIn (Need.worlds B) ps us As.reverse A
  | le l u => LevelEq (u.subst ps us) .zero ∨ LevelLe (l.subst ps us) (u.subst ps us)

def Found1.terms : Found1 → List Tree
  | sort _ A _ | typed _ A => [A]
  | eq _ A A' => [A, A']
  | le _ _ => []

def Lies (A : Tree) (k : Nat) : Prop := A.atoms = ∅ ∧ ∀ i, A.reads i → i < k

inductive Did (T : Nat → Option Tree) : Nat → Nat → Nat → Nat → List Tree → List Tree → List Found1 → Prop
  | cut {t l u As} : t ≤ As.length → Did T 0 t l u As (As.drop (As.length - t)) ([])
  | bind {t l As A v} : T t = some A → Lies A As.length → T l = some (.sort v) → Did T 1 t l noBound As (A :: As) [.sort As A v]
  | bound {t l u As A v w} : T t = some A → Lies A As.length → T l = some (.sort v) → T u = some (.sort w) →
      Did T 1 t l u As (A :: As) [.sort As A v, .le v w]
  | sort {t l u As A v} : T t = some A → Lies A As.length → T l = some (.sort v) → Did T 2 t l u As As [.sort As A v]
  | typed {t l u As A} : T t = some A → Lies A As.length → Did T 3 t l u As As [.typed As A]
  | eq {k t l u As A A' v} : T t = some A → Lies A As.length → T l = some (.sort v) → T u = some A' → Lies A' As.length → 3 < k →
      Did T k t l u As As [.sort As A v, .sort As A' v, .eq As A A']

section
variable {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {S : List Fn}

def Listed (B : Judge Φ) [Need B] (m : Mem) (G : Ghost) : Prop :=
  ∀ p < rd m .bs 1, ∀ u, G.term (rd m .bs (rd m .bs 2 + 4 * p)) = some u → u.consts Φ ⊆ Need.names B

def Sees (B : Judge Φ) [Stat B] [Need B] (m : Mem) (G : Ghost) (I : Nat) (t : Tree) : Prop := Stat.seen B m G I t ∧ t.consts Φ ⊆ Need.names B

theorem Did.terms {T : Nat → Option Tree} {k t l u : Nat} {As As' : List Tree} {fs : List Found1} (h : Did T k t l u As As' fs) :
    ∀ f ∈ fs, ∀ A ∈ f.terms, (k ≠ 0 ∧ T t = some A) ∨ (¬ k < 4 ∧ T u = some A) := by
  cases h <;> simp_all [Found1.terms] <;> omega

structure Terms (B : Judge Φ) [Tabs B] : Prop where
  used : ∀ {m G t}, Tabs.holds B m G → t < 2 ^ 31 → Kept m t → rd m .nd t ≠ 0 → (G.term t).isSome
  atoms : ∀ {m G t tt}, Tabs.holds B m G → G.term t = some tt → tt.atoms = ∅

def LinstAt (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G t l I ps ls, Inv m G B → G.term t = some (.sort l) →
  rd m .nd t / 2 ^ 58 = 49 → G.inst I = some (ps, ls) → Runs P n .linst [idxOf (rd m .nd t), I] m fun m' r =>
    ∃ G', (∀ F, Step m G B m' G' F) ∧ l.levelsIn ps = true ∧ ∃ v, (∀ x, G'.leaf 1 r x = some (.sort v)) ∧ LevelEq (l.subst ps ls) v

def LeqvSpec (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a b x y, Inv m G B → (G.leaf 1 a x).isSome →
  (G.leaf 1 b y).isSome → Runs P n .leqv [a, b] m fun m' r => m' = m ∧
    (r = 1 → ∃ u v, G.leaf 1 a x = some (.sort u) ∧ G.leaf 1 b y = some (.sort v) ∧ LevelEq u v)

def LleSpec (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a b x u, Inv m G B → G.leaf 1 a x = some (.sort u) →
  (∀ v y, G.leaf 1 b y = some (.sort v) → Runs P n .lle [a, b] m fun m' r => m' = m ∧ (r = 1 → LevelLe u v)) ∧
  Runs P n .lle [a, 0] m fun m' r => m' = m ∧ (r = 1 → LevelLe u .zero)

structure StepCalls (B : Judge Φ) [Stat B] [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop where
  sort : SortSpec B P n
  infer : InferSpec B P n
  linst : LinstAt B P n
  leqv : LeqvSpec B P n
  lle : LleSpec B P n
  pushvar : PushvarSpec B P n
  eval : EvalSpec B P n .eval
  owe : OweSpec B P n

theorem Pushed.fwd {As E τ} (h : Pushed B m G I As E τ) (K : Grow m G m' G') (hI : Inv m G B) (hi : (G.inst I).isSome)
    (is : ∀ i < As.length, Is m (E i) ∧ Is m (τ i)) : Pushed B m' G' I As E τ := by
  induction h with
  | nil => exact .nil
  | @push A As E τ y D _ ha hr hy hD ih =>
    have i0 := is 0 (Nat.succ_pos _)
    have is' : ∀ i < As.length, Is m (E i) ∧ Is m (τ i) := fun i h => is (i + 1) (Nat.succ_lt_succ h)
    have hy' : VarV m' y D As.length := by
      obtain ⟨h1, h2, h3⟩ := hy
      exact ⟨(K.kind i0.1).trans h1, (K.va i0.1).trans h2, (K.vb i0.1).trans h3⟩
    exact .push (ih is') ha hr hy' (hD.cl_fwd K hI hi fun i h => (is' i (hr i h)).1)

theorem _root_.Soulgem.R.CtxOk.drop {n : Nat} {E τ : Nat → Nat} (h : CtxOk m G n E τ I) {k : Nat} (hk : k ≤ n) :
    CtxOk m G (n - k) (fun i => E (i + k)) (fun i => τ (i + k)) I where
  lt := by have := h.lt; omega
  inst := h.inst
  lt32 := h.lt32
  is i hi := h.is _ (by omega)
  val i hi := by have := h.val (i + k) (by omega); rwa [show n - (i + k) = n - k - i by omega] at this
  ty i hi := by have := h.ty (i + k) (by omega); rwa [show n - (i + k) = n - k - i by omega] at this
  vals i hi := by
    obtain ⟨E', h1, h2⟩ := h.vals (i + k) (by omega)
    rw [show n - (i + k) = n - k - i by omega] at h1
    exact ⟨E', h1, fun j hj => by rw [h2 j (by omega)]; congr 1; omega⟩
  tys i hi := by
    obtain ⟨E', h1, h2, h3⟩ := h.tys (i + k) (by omega)
    rw [show n - (i + k) = n - k - i by omega] at h1 h2
    exact ⟨E', h1, h2, fun j hj => by
      obtain ⟨a, b⟩ := h3 j (by omega)
      rw [a, b]; constructor <;> congr 1 <;> omega⟩

theorem Pushed.drop {As E τ} (h : Pushed B m G I As E τ) : ∀ k ≤ As.length,
    Pushed B m G I (As.drop k) (fun i => E (i + k)) fun i => τ (i + k) := by
  induction h with
  | nil => intro k hk; simp only [List.drop_nil]; exact .nil
  | @push A As E τ y D h0 ha hr hy hD ih =>
    intro k hk
    cases k with
    | zero => exact .push h0 ha hr hy hD
    | succ k => exact ih k (Nat.le_of_succ_le_succ hk)

def At (B : Judge Φ) (m : Mem) (G : Ghost) (I : Nat) (As : List Tree) : Prop :=
  ∃ E τ, CtxOk m G As.length E τ I ∧ Pushed B m G I As E τ

theorem At.step {As F sp} (h : At B m G I As) (hI : Inv m G B) (S : SI m G B m' G' F sp) (hF : As.length + 1 ≤ F) : At B m' G' I As := by
  obtain ⟨E, τ, c, p⟩ := h
  exact ⟨E, τ, c.step S hF, p.fwd S.step.grow hI c.inst c.is⟩

theorem At.drop {As} (h : At B m G I As) {k : Nat} (hk : k ≤ As.length) : At B m G I (As.drop k) := by
  obtain ⟨E, τ, c, p⟩ := h
  exact ⟨_, _, by rw [List.length_drop]; exact c.drop hk, p.drop k hk⟩

theorem wp_below (T : Terms B) (hI : Inv m G B) {t N : Exp} {Q : Mem → Loc → Prop} (hN : N.eval m (set l 7 (rd m .mk (t.eval m l))) = N.eval m l)
    (hQ : ∀ tt, G.term (t.eval m l) = some tt → tt.atoms = ∅ → (∀ i, tt.reads i → i < N.eval m l) →
      Q m (set l 7 (rd m .mk (t.eval m l)))) : wp P (fun _ => True) n (below t N) Q m l := by
  refine wp_seq (wp_need fun ⟨h1, k1, h2⟩ => wp_seq (wp_set ?_))
  have k1 := keptE_ok k1
  simp only [Cnd.holds, Exp.eval] at h1 h2 ⊢
  obtain ⟨tt, ht⟩ := Option.isSome_iff_exists.mp (T.used hI.tabs h1 k1 h2)
  have O := hI.terms _ _ ht
  refine wp_ite (fun hw => wp_need fun h3 => hQ tt ht (T.atoms hI.tabs ht) ?_) fun hw => wp_need fun h3 =>
    hQ tt ht (T.atoms hI.tabs ht) ?_
  · intro i hi
    have hb : (rd m .mk (t.eval m l)).testBit 30 = true := by
      simp only [wideE, Cnd.holds, Exp.eval, set, ite_true] at hw
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    have := (O.wide hb i hi).1
    simp only [rng, hb, ite_true] at this
    simp only [rangeE, Cnd.holds, Exp.eval, hN, set, ite_true] at h3
    omega
  · intro i hi
    have hb : (rd m .mk (t.eval m l)).testBit 30 = false := by
      simp only [wideE, Cnd.holds, Exp.eval, set, ite_true] at hw
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    obtain ⟨h4, h5⟩ := (O.mask hb i).mp hi
    simp only [Cnd.holds, Exp.eval, hN, set, ite_true] at h3
    rcases h3 with h3 | h3
    · omega
    · by_contra hc
      have h6 : (rd m .mk (t.eval m l) % 2 ^ 30).testBit i = true := by rw [Nat.testBit_mod_two_pow]; simp [h4, h5]
      rw [Nat.div_eq_zero_iff, Nat.mod_eq_of_lt (show N.eval m l < 64 by omega)] at h3
      exact absurd (Nat.ge_two_pow_of_testBit h6) (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show N.eval m l ≤ i by omega)
        have := h3.resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
        omega)

def Due (B : Judge Φ) [Stat B] [Need B] (m : Mem) (G : Ghost) (I : Nat) : Prop :=
  Owed m G B ∧ ∀ t ps us, Stat.seen B m G I t → G.inst I = some (ps, us) → t.levelsIn ps = true ∧ ∀ w : World B, Need.At w → w.Sat (t.instL ps us) → w.Fits (t.instL ps us)

theorem Due.back [Need B] {F sp : Nat} (h : Due B m' G' I) (S : SI m G B m' G' F sp) (V : Vals m G) : Due B m G I :=
  ⟨h.1.back S.step.grow V S.pairs, fun t _ _ h1 h2 => h.2 t _ _ (S.seen _ _ h1) (S.step.grow.ghost.inst h2)⟩

theorem wp_sorted [Need B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hI : Inv m G B)
    {As : List Tree} (hA : At B m G I As) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) {t s : Nat} (h1 : l 1 = As.length)
    (ht : t < 5) (hs : s < 5) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' G' l' tt v, SI m G B m' G' (As.length + 1) border → G.term (l t) = some tt → G.term (l s) = some (.sort v) →
      tt.atoms = ∅ → (∀ i, tt.reads i → i < As.length) → (Due B m' G' I → v.levelsIn ps = true ∧ SortIn (Need.worlds B) ps us As.reverse tt v) →
      Stat.seen B m' G' I tt → rd m' .nd (l s) / 2 ^ 58 = 49 → (∀ i < 5, l' i = l i) → Q m' l') :
    wp P (fun _ => True) n (sorted (.var t) (.var s)) Q m l := by
  obtain ⟨E, τ, c, p⟩ := hA
  have hlt := c.lt
  have b64 : border < 2 ^ 63 := by decide
  refine wp_seq (wp_below T hI (by simp [Exp.eval, set]) fun tt h2 h3 h4 => wp_seq (wp_need fun ⟨h5, k5, h6⟩ => ?_))
  have k5 := keptE_ok k5
  simp only [Cnd.holds, Exp.eval, set, show t ≠ 7 by omega, show s ≠ 7 by omega, ite_false] at h2 h4 h5 h6 k5
  have h4 : ∀ i, tt.reads i → i < As.length := fun i h => h1 ▸ h4 i h
  obtain ⟨tl, h7⟩ := Option.isSome_iff_exists.mp (T.used hI.tabs h5 k5 fun h => by rw [h] at h6; simp at h6)
  obtain ⟨v, rfl⟩ : ∃ v, tl = .sort v := by
    cases (hI.terms _ _ h7).node with
    | sort _ => exact ⟨_, rfl⟩
    | _ => omega
  have e1 : (As.length + 1) % 18446744073709551616 = As.length + 1 := by omega
  refine wp_seq (call_of (R := fun m' r => ∃ G', SI m G B m' G' (As.length + 1) border ∧ Is m' r ∧
    Got m' G' B As.length E τ I tt fun N => HasSort m' G' r) (fun k hk => ?_) ?_)
  · have := (C k hk).sort m G (l t) tt As.length E τ I border hI h2 trivial h4 h9 c (Nat.le_refl _) (by decide)
    simpa [Exp.eval, set, h1, e1, show t ≠ 7 by omega] using this
  rintro m₁ r ⟨G₁, S₁, ir, g₁⟩
  refine wp_seq (wp_need fun hk => ?_)
  have hk : kind m₁ r = 1 := by simpa [Cnd.holds, isKind, Exp.eval, set, R.kind] using hk
  have hl : (G₁.leaf 1 (rd m₁ .va r) (rd m₁ .vb r)).isSome := by
    cases (S₁.step.inv.vals r ir).shape with
    | leaf _ _ h => rw [hk] at h; rw [h]; rfl
    | _ => omega
  have t₁ : G₁.term = G.term := S₁.step.grow.ghost.term
  have i₁ := S₁.step.grow.ghost.inst hi
  have n₁ : ∀ x, rd m₁ .nd x = rd m .nd x := S₁.step.grow.fixed .nd (by simp)
  refine wp_seq (call_of (R := fun m' r => ∃ G', SI m₁ G₁ B m' G' (As.length + 1) border ∧ v.levelsIn ps = true ∧
      ∃ w, (∀ x, G'.leaf 1 r x = some (.sort w)) ∧ LevelEq (v.subst ps us) w) (fun k hk' => ?_) ?_)
  · have h9' : rd m₁ .gl 9 = I := S₁.me.trans h9
    have := wp_mono (((C k hk').linst m₁ G₁ (l s) v I ps us S₁.step.inv (by rw [t₁]; exact h7) (by rw [n₁]; exact h6) i₁).apart hO) fun m' l ⟨⟨G', S, w⟩, a⟩ => (⟨G', .all S a, w⟩ : ∃ G', SI m₁ G₁ B m' G' (As.length + 1) border ∧ v.levelsIn ps = true ∧
      ∃ w, (∀ x, G'.leaf 1 (l 0) x = some (Tree.sort w)) ∧ LevelEq (v.subst ps us) w)
    simpa [Runs, Exp.eval, set, idxE, idxOf, me, h9', show s ≠ 7 by omega, show s ≠ 5 by omega] using this
  rintro m₂ q ⟨G₂, S₂, hlv, w, h8, h9'⟩
  have K₂ := S₂.step.grow
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hl
  have hx₂ := K₂.ghost.leaf hx
  refine wp_seq (call_of (R := fun m' r' => m' = m₂ ∧ (r' = 1 → ∃ a b, x = Tree.sort a ∧ w = b ∧ LevelEq a b)) (fun k hk' => ?_) ?_)
  · have := wp_mono ((C k hk').leqv m₂ G₂ (rd m₂ .va r) q (rd m₁ .vb r) 0 S₂.step.inv (by rw [K₂.va ir, hx₂]; rfl) (by rw [h8]; rfl))
      fun m' l ⟨h1, h2⟩ => (⟨h1, fun h => by
        obtain ⟨a, b, h3, h4, h5⟩ := h2 h
        rw [K₂.va ir, hx₂] at h3; rw [h8] at h4
        cases h3; cases h4; exact ⟨_, _, rfl, rfl, h5⟩⟩ : m' = m₂ ∧ (l 0 = 1 → ∃ a b, x = Tree.sort a ∧ w = b ∧ LevelEq a b))
    simpa [Exp.eval, set, Runs] using this
  rintro _ q' ⟨rfl, hq⟩
  refine wp_need fun h10 => ?_
  obtain ⟨a, _, rfl, rfl, hab⟩ := hq (by simpa [Cnd.holds, Exp.eval, set] using h10)
  refine hQ _ G₂ _ tt v (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)) h2 h7 h3 h4 (fun o => ?_) (S₂.seen _ _ g₁.1)
    (by rw [K₂.fixed .nd (by simp), n₁]; exact h6) fun i hi' => by
    simp [set, show i ≠ 7 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]
  have o₁ := o.back S₂ S₁.step.inv.vals
  have p₁ := p.fwd S₁.step.grow hI c.inst c.is
  refine ⟨hlv, ?_⟩
  refine Pushed.sort (Γ := As.reverse) (by rwa [List.reverse_reverse]) i₁ o₁.1 (by rw [List.length_reverse]; exact g₁.2 _ (Nat.le_refl _))
    (by simpa using h4) (o₁.2 _ _ _ g₁.1 i₁).2 (o₁.2 _ _ _ g₁.1 i₁).1 hlv ⟨hk, hx⟩ fun lv => (hab lv).trans (h9' lv).symm

theorem LevelLe.zero {l : RawLevel} (h : LevelLe l .zero) : LevelEq l .zero := fun v => Nat.le_zero.mp (h v)

theorem LevelLe.congr {a b c d : RawLevel} (h : LevelLe b d) (h1 : LevelEq a b) (h2 : LevelEq c d) : LevelLe a c := fun v => by
  rw [h1 v, h2 v]; exact h v

theorem wp_bounded (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hI : Inv m G B)
    (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) {v : RawLevel} (hv : G.term (l 3) = some (.sort v)) (h3 : rd m .nd (l 3) / 2 ^ 58 = 49)
    (F : Nat) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' G' l' w, SI m G B m' G' F border → G.term (l 4) = some (.sort w) →
      LevelEq (w.subst ps us) .zero ∨ LevelLe (v.subst ps us) (w.subst ps us) → (∀ i < 5, l' i = l i) → Q m' l') :
    wp P (fun _ => True) n bounded Q m l := by
  refine wp_seq (wp_need fun ⟨h5, k5, h6⟩ => ?_)
  have k5 := keptE_ok k5
  simp only [Cnd.holds, Exp.eval] at h5 h6
  obtain ⟨tl, h7⟩ := Option.isSome_iff_exists.mp (T.used hI.tabs h5 k5 fun h => by rw [h] at h6; simp at h6)
  obtain ⟨w, rfl⟩ : ∃ v, tl = .sort v := by
    cases (hI.terms _ _ h7).node with
    | sort _ => exact ⟨_, rfl⟩
    | _ => omega
  have call : ∀ k < n, ∀ m₁ G₁ t v, Inv m₁ G₁ B → rd m₁ .gl 9 = I → G₁.inst I = some (ps, us) → G₁.term t = some (.sort v) → rd m₁ .nd t / 2 ^ 58 = 49 →
      Runs P k .linst [idxOf (rd m₁ .nd t), I] m₁ fun m' r => ∃ G', SI m₁ G₁ B m' G' F border ∧
        ∃ w, (∀ x, G'.leaf 1 r x = some (.sort w)) ∧ LevelEq (v.subst ps us) w := fun k hk m₁ G₁ t v h1 h2 h3 h4 h5 =>
    wp_mono (((C k hk).linst m₁ G₁ t v I ps us h1 h4 h5 h3).apart hO) fun m' l ⟨⟨G', S, _, w⟩, a⟩ => ⟨G', .all S a, w⟩
  refine wp_seq (call_of (fun k hk => by simpa [Exp.eval, idxE, idxOf, me, h9] using call k hk m G (l 3) v hI h9 hi hv h3) ?_)
  rintro m₁ q ⟨G₁, S₁, v', h8, h10⟩
  have K₁ := S₁.step.grow
  have n₁ : ∀ x, rd m₁ .nd x = rd m .nd x := K₁.fixed .nd (by simp)
  have g₁ : rd m₁ .gl 9 = I := S₁.me.trans h9
  refine wp_seq (call_of (fun k hk => by
    simpa [Exp.eval, idxE, idxOf, me, set, g₁] using call k hk m₁ G₁ (l 4) w S₁.step.inv g₁ (K₁.ghost.inst hi) (by rw [K₁.ghost.term]; exact h7)
      (by rw [n₁]; exact h6)) ?_)
  rintro m₂ q' ⟨G₂, S₂, w', h11, h12⟩
  have S := S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)
  have h8' := S₂.step.grow.ghost.leaf (h8 0)
  refine wp_seq (call_of (R := fun m' r => m' = m₂ ∧ (r = 1 → LevelLe v' w')) (fun k hk => ?_) ?_)
  · simpa [Exp.eval, set] using ((C k hk).lle m₂ G₂ q q' 0 v' S₂.step.inv h8').1 w' 0 (h11 0)
  rintro m₃ r ⟨e, hr⟩
  cases e
  rename Mem => m₂
  refine wp_when (fun h => ?_) fun h => ?_
  · refine wp_seq (call_of (R := fun m' r => m' = m₂ ∧ (r = 1 → LevelLe w' .zero)) (fun k hk => ?_) ?_)
    · simpa [Exp.eval, set] using ((C k hk).lle m₂ G₂ q' 0 0 w' S₂.step.inv (h11 0)).2
    rintro _ r ⟨rfl, hr⟩
    refine wp_need fun h' => hQ _ G₂ _ w S h7 (.inl fun lv => ?_) fun i hi => by
      simp [set, show i ≠ 7 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]
    exact (h12 lv).trans (LevelLe.zero (hr (by simpa [Cnd.holds, Exp.eval, set] using h')) lv)
  · refine hQ _ G₂ _ w S h7 (.inr (LevelLe.congr (hr (by simpa [Cnd.holds, Exp.eval, set] using h)) h10 h12)) fun i hi => by
      simp [set, show i ≠ 7 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]

def StepLeaves (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (m : Mem) (G : Ghost) (k t s u : Nat) (As : List Tree)
    (m' : Mem) (r : Nat) : Prop :=
  ∃ G' As' fs, SI m G B m' G' 1 border ∧ r = As'.length ∧ At B m' G' I As' ∧ Did G.term k t s u As As' fs ∧
    ∀ f ∈ fs, (Due B m' G' I → f.Holds B ps us) ∧ ∀ A ∈ f.terms, Stat.seen B m' G' I A

theorem wp_step [Need B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hI : Inv m G B)
    {As : List Tree} (hA : At B m G I As) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) {k t s u : Nat} (k0 : k ≠ 0) :
    wp P (fun _ => True) n stepP (fun m' l' => StepLeaves B ps us I m G k t s u As m' (l' 0)) m (args [k, As.length, t, s, u]) := by
  have hlt : As.length + 1 < border := by obtain ⟨_, _, c, _⟩ := hA; exact c.lt
  have e1 : (As.length + 1) % 18446744073709551616 = As.length + 1 := by
    have : border < 2 ^ 63 := by decide
    omega
  have a0 : args [k, As.length, t, s, u] 0 = k := rfl
  have a1 : args [k, As.length, t, s, u] 1 = As.length := rfl
  have a2 : args [k, As.length, t, s, u] 2 = t := rfl
  have a3 : args [k, As.length, t, s, u] 3 = s := rfl
  have a4 : args [k, As.length, t, s, u] 4 = u := rfl
  generalize args [k, As.length, t, s, u] = l at *
  refine wp_ite (fun h3 => ?_) fun h3 => ?_
  · simp only [Cnd.holds, Exp.eval, a0] at h3
    subst h3
    obtain ⟨E, τ, c, p⟩ := id hA
    refine wp_seq (wp_below T hI (by simp [Exp.eval, set]) fun tt h2 h3 h4 => ?_)
    simp only [Exp.eval, a1, a2] at h2 h4
    refine wp_seq (call_of (R := fun m' r => ∃ G', SI m G B m' G' (As.length + 1) border ∧ Is m' r ∧
      Got m' G' B As.length E τ I tt fun N => HasTy m' G' N r) (fun k hk => ?_) ?_)
    · have := (C k hk).infer m G t tt As.length E τ I border hI h2 trivial h4 h9 c (Nat.le_refl _) (by decide)
      simpa [Exp.eval, set, a1, a2, e1] using this
    rintro m₁ r ⟨G₁, S₁, ir, g₁⟩
    refine wp_set ⟨G₁, As, _, S₁.mono (by omega), by simp [set, Exp.eval, a1], hA.step hI S₁ (Nat.le_refl _), .typed h2 ⟨h3, h4⟩, ?_⟩
    simp only [List.mem_singleton, forall_eq, Found1.terms]
    refine ⟨fun o => ?_, g₁.1⟩
    exact Pushed.typed (Γ := As.reverse) (by rw [List.reverse_reverse]; exact p.fwd S₁.step.grow hI c.inst c.is) (S₁.step.grow.ghost.inst hi) o.1
      (by rw [List.length_reverse]; exact g₁.2 _ (Nat.le_refl _)) (by simpa using h4) (o.2 _ _ _ g₁.1 (S₁.step.grow.ghost.inst hi)).2 (o.2 _ _ _ g₁.1 (S₁.step.grow.ghost.inst hi)).1
  simp only [Cnd.holds, Exp.eval, a0] at h3
  refine wp_seq (wp_sorted T C hO hI hA h9 hi a1 (by decide) (by decide) fun m₁ G₁ l₁ A v S₁ t1 t2 t3 t4 t5 t6 t7 hl => ?_)
  have b0 := (hl 0 (by decide)).trans a0
  have b1 := (hl 1 (by decide)).trans a1
  have b2 := (hl 2 (by decide)).trans a2
  have b3 := (hl 3 (by decide)).trans a3
  have b4 := (hl 4 (by decide)).trans a4
  rw [a2] at t1; rw [a3] at t2
  have A₁ := hA.step hI S₁ (Nat.le_refl _)
  have m₁9 := S₁.me.trans h9
  have i₁ := S₁.step.grow.ghost.inst hi
  have T₁ : G₁.term = G.term := S₁.step.grow.ghost.term
  have I₁ := S₁.step.inv
  refine wp_ite (fun h1 => ?_) fun h1 => wp_seq (wp_when (fun h2 => ?_) fun h2 => wp_set ?_)
  · simp only [Cnd.holds, Exp.eval, b0] at h1
    subst h1
    have push : ∀ {m₂ G₂ l₂ v₀} (fs : List Found1), SI m₁ G₁ B m₂ G₂ (As.length + 1) border → (∀ i < 5, l₂ i = l₁ i) →
        Did G.term 1 t s u As (A :: As) (.sort As A v₀ :: fs) → v₀ = v → (∀ f ∈ fs, f.Holds B ps us ∧ f.terms = []) →
        wp P (fun _ => True) n (.call 5 .pushvar [&2, &1 ⊞ #1, #border] ;; 0 ≔ &1 ⊞ #1)
          (fun m' l' => StepLeaves B ps us I m G 1 t s u As m' (l' 0)) m₂ l₂ := by
      rintro m₂ G₂ l₂ v₀ fs S₂ hl₂ hd rfl hf
      have I₂ := S₂.step.inv
      obtain ⟨E, τ, c, p⟩ := A₁.step I₁ S₂ (Nat.le_refl _)
      have d1 := (hl₂ 1 (by decide)).trans b1
      have d2 := (hl₂ 2 (by decide)).trans b2
      refine wp_seq (call_of (R := fun m' y => ∃ G' D, SI m₂ G₂ B m' G' (As.length + 1) border ∧ Is m' y ∧ Is m' D ∧
        VarV m' y D As.length ∧ Ok (B := B) m' G' (Cl m' G' A E I) D ∧ CtxOk m' G' (As.length + 1) (pushN y E) (pushN D τ) I)
        (fun k hk => ?_) ?_)
      · have := (C k hk).pushvar m₂ G₂ t A As.length E τ I border I₂ (by rw [S₂.step.grow.ghost.term, T₁]; exact t1) t4 (S₂.me.trans m₁9) c
          (Nat.le_refl _) (by decide)
        simpa [Exp.eval, set, d1, d2, e1] using this
      rintro m₃ y ⟨G₃, D, S₃, _, _, hy, hD, c₃⟩
      have S₁₃ := S₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _)
      refine wp_set ⟨G₃, A :: As, _, (S₁.trans S₁₃ (Nat.le_refl _) (Nat.le_refl _)).mono (by omega), ?_,
        ⟨_, _, c₃, .push (p.fwd S₃.step.grow I₂ c.inst c.is) t3 t4 hy hD⟩, hd, ?_⟩
      · simp [set, Exp.eval, d1, e1]
      · intro f hf'
        rcases List.mem_cons.mp hf' with rfl | hf'
        · simp only [List.mem_singleton, forall_eq, Found1.terms]
          exact ⟨fun o => t5 (o.back S₁₃ I₁.vals), S₁₃.seen _ _ t6⟩
        · exact ⟨fun _ => (hf f hf').1, by simp [(hf f hf').2]⟩
    refine wp_seq (wp_when (fun h2 => ?_) fun h2 => ?_)
    · refine wp_bounded T C hO I₁ m₁9 i₁ (by rw [b3, T₁]; exact t2) (by rw [b3]; rw [a3] at t7; exact t7) (As.length + 1)
        fun m₂ G₂ l₂ w S₂ h3 h4 hl₂ => ?_
      rw [b4, T₁] at h3
      exact push [.le v w] S₂ hl₂ (.bound t1 ⟨t3, t4⟩ t2 h3) rfl (by simp [Found1.terms, Found1.Holds, h4])
    · simp only [Cnd.holds, Exp.eval, b4, Classical.not_not] at h2
      subst h2
      exact push ([]) (SI.refl I₁ _ _) (fun _ _ => rfl) (.bind t1 ⟨t3, t4⟩ t2) rfl (by simp)
  · simp only [Cnd.holds, Exp.eval, b0] at h1 h2
    refine wp_seq (wp_sorted T C hO I₁ A₁ m₁9 i₁ b1 (by decide) (by decide) fun m₂ G₂ l₂ A' v' S₂ u1 u2 u3 u4 u5 u6 _ hl₂ => ?_)
    have d1 := (hl₂ 1 (by decide)).trans b1
    have d2 := (hl₂ 2 (by decide)).trans b2
    have d4 := (hl₂ 4 (by decide)).trans b4
    rw [b4, T₁] at u1; rw [b3, T₁, t2] at u2
    cases u2
    have I₂ := S₂.step.inv
    have T₂ : G₂.term = G.term := S₂.step.grow.ghost.term.trans T₁
    obtain ⟨E, τ, c₂, p₂⟩ := A₁.step I₁ S₂ (Nat.le_refl _)
    have m₂9 := S₂.me.trans m₁9
    refine wp_seq (call_of (R := fun m' r => ∃ G', SI m₂ G₂ B m' G' (As.length + 1) border ∧ Ok (B := B) m' G' (Cl m' G' A E I) r)
      (fun k hk => ?_) ?_)
    · have := ((C k hk).eval).to hO I₂ (by rw [T₂]; exact t1) t4 c₂ (Nat.le_refl _) (by decide) c₂.lt32
      simpa [Exp.eval, set, d1, d2, e1, me, m₂9] using this
    rintro m₃ a ⟨G₃, S₃, va⟩
    have I₃ := S₃.step.inv
    have c₃ := c₂.step S₃ (Nat.le_refl _)
    refine wp_seq (call_of (R := fun m' r => ∃ G', SI m₃ G₃ B m' G' (As.length + 1) border ∧ Ok (B := B) m' G' (Cl m' G' A' E I) r)
      (fun k hk => ?_) ?_)
    · have := ((C k hk).eval).to hO I₃ (by rw [S₃.step.grow.ghost.term, T₂]; exact u1) u4 c₃ (Nat.le_refl _) (by decide) c₂.lt32
      simpa [Exp.eval, set, d1, d4, e1, me, S₃.me.trans m₂9] using this
    rintro m₄ b ⟨G₄, S₄, vb⟩
    have I₄ := S₄.step.inv
    have va₄ := va.cl_fwd S₄.step.grow I₃ c₃.inst fun i h => (c₃.is i (t4 i h)).1
    refine call_of (R := fun m' _ => SI m₄ G₄ B m' G₄ (As.length + 1) border ∧ (Owed m' G₄ B → PairOk m' G₄ B a b)) (fun k hk => ?_) ?_
    · have := wp_mono ((C k hk).owe m₄ G₄ a b I₄ va₄.1 vb.1) fun m' l h => And.intro (h.1 (As.length + 1) border) h.2
      simpa [Exp.eval, set, Runs] using this
    rintro m₅ _ ⟨S₅, hp⟩
    have S₂₄ := S₃.trans S₄ (Nat.le_refl _) (Nat.le_refl _)
    have S₂₅ := S₂₄.trans S₅ (Nat.le_refl _) (Nat.le_refl _)
    have S₁₅ := S₂.trans S₂₅ (Nat.le_refl _) (Nat.le_refl _)
    refine wp_set ⟨G₄, As, _, (S₁.trans S₁₅ (Nat.le_refl _) (Nat.le_refl _)).mono (by omega), ?_,
      A₁.step I₁ S₁₅ (Nat.le_refl _), .eq t1 ⟨t3, t4⟩ t2 u1 ⟨u3, u4⟩ (by omega), ?_⟩
    · simp [set, Exp.eval, d1]
    have f1 := fun o : Due B m₅ G₄ I => t5 (o.back S₁₅ I₁.vals)
    have f2 := fun o : Due B m₅ G₄ I => u5 (o.back S₂₅ I₂.vals)
    have c₄ := c₃.step S₄ (Nat.le_refl _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Found1.terms]
    refine ⟨⟨f1, S₁₅.seen _ _ t6⟩, ⟨f2, S₂₅.seen _ _ u6⟩, fun o => ?_, S₁₅.seen _ _ t6, S₂₅.seen _ _ u6⟩
    have K₅ := S₅.step.grow
    exact Pushed.eq (Γ := As.reverse) (l := v) (l' := v) (by rw [List.reverse_reverse]; exact p₂.fwd S₂₅.step.grow I₂ c₂.inst c₂.is)
      (S₂₅.step.grow.ghost.inst (S₂.step.grow.ghost.inst i₁)) (f1 o).2 (f2 o).2 t3 u3 (by simpa using t4) (by simpa using u4)
      (va₄.cl_fwd K₅ I₄ c₄.inst fun i h => (c₄.is i (t4 i h)).1) (vb.cl_fwd K₅ I₄ c₄.inst fun i h => (c₄.is i (u4 i h)).1) (hp o.1)
  · simp only [Cnd.holds, Exp.eval, b0, Classical.not_not] at h2
    subst h2
    refine ⟨G₁, As, _, S₁.mono (by omega), by simp [set, Exp.eval, b1], A₁, .sort t1 ⟨t3, t4⟩ t2, ?_⟩
    simp only [List.mem_singleton, forall_eq, Found1.terms]
    exact ⟨t5, t6⟩

theorem wp_inList [Need B] (hN : Listed B m G) {t : Exp} {Q : Mem → Loc → Prop}
    (hQ : (∀ u, G.term (t.eval m l) = some u → u.consts Φ ⊆ Need.names B) → Q m l) : wp P (fun _ => True) n (inList t) Q m l := by
  refine wp_need fun ⟨h1, h2⟩ => hQ fun u hu => ?_
  simp only [Cnd.holds, Exp.eval] at h1 h2
  have b1 : rd m .bs 1 < 2 ^ 32 := rd_lt m .bs 1
  have b2 : rd m .bs 2 < 2 ^ 32 := rd_lt m .bs 2
  exact hN _ h1 u ((congrArg G.term ((congrArg (rd m .bs) (by omega)).trans h2)).trans hu)

def Stepped (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (m : Mem) (G : Ghost) (k t s u : Nat)
    (As : List Tree) (m' : Mem) (r : Nat) : Prop :=
  ∃ G' As' fs, SI m G B m' G' 1 border ∧ r = As'.length ∧ At B m' G' I As' ∧ Did G.term k t s u As As' fs ∧
    ∀ f ∈ fs, (Due B m' G' I → f.Holds B ps us) ∧ ∀ A ∈ f.terms, Sees B m' G' I A

theorem bstep_ok [Need B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hI : Inv m G B) (hN : Listed B m G) {As : List Tree} (hA : At B m G I As) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) (k t s u : Nat) :
    Runs P n .bstep [k, As.length, t, s, u] m (Stepped B ps us I m G k t s u As) := by
  unfold Runs; rw [hP]
  have hlt : As.length + 1 < border := by obtain ⟨_, _, c, _⟩ := hA; exact c.lt
  have b64 : border < 2 ^ 63 := by decide
  refine wp_ite (fun h0 => wp_seq (wp_need fun h1 => wp_set ?_)) fun h0 => wp_seq (wp_inList hN fun n1 => ?_)
  · simp only [Cnd.holds, Exp.eval, args, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    subst h0
    have h1 : t ≤ As.length := by omega
    refine ⟨G, _, _, SI.refl hI _ _, ?_, hA.drop (Nat.sub_le _ _), .cut h1, by simp⟩
    simp only [set, Exp.eval, ite_true, args, List.getD_cons_zero, List.getD_cons_succ, List.length_drop]; omega
  have rest : (¬ k < 4 → ∀ A, G.term u = some A → A.consts Φ ⊆ Need.names B) →
      wp P (fun _ => True) n stepP (fun m' l' => Stepped B ps us I m G k t s u As m' (l' 0)) m (args [k, As.length, t, s, u]) := fun n2 =>
    wp_mono (wp_step T C hO hI hA h9 hi h0) fun m' l' ⟨G', As', fs, h1, h2, h3, h4, h5⟩ => ⟨G', As', fs, h1, h2, h3, h4, fun f hf =>
      ⟨(h5 f hf).1, fun A hA => ⟨(h5 f hf).2 A hA, (h4.terms f hf A hA).elim (fun h => n1 A h.2) fun h => n2 h.1 A h.2⟩⟩⟩
  exact wp_seq (wp_when (fun h => wp_inList hN fun n2 => rest fun _ => n2) fun h => rest fun h' => absurd h' h)

end

end Soulgem.R.Blk
