module

public import Soulgem.Theory.Native.NamesProg
public import Soulgem.Checker.Records.RecOk
public import Soulgem.Theory.Native.DutyFact
public import Soulgem.Checker.Recursors.RedState

/-! The names in the list are those of every world of the duty. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost} {S T U : Set Name}

def Brings (B : Judge Φ) (S T : Set Name) : Prop := ∀ w : World B, w.Declares S → w.Declares T

theorem Brings.union (h : Brings B S T) (h' : Brings B S U) : Brings B S (T ∪ U) :=
  fun w hw c hc => hc.elim (h w hw c) (h' w hw c)

def Names (B : Judge Φ) (S : Set Name) (m : Mem) (G : Ghost) (q c : Nat) : Prop := q + c ≤ vsp m ∧
  ∀ j < c, ∃ x, G.name (rd m .st (q + j)) = some x ∧ Brings B S {Φ.home x}

def StackAbove (q : Nat) (m m' : Mem) : Prop := (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧ ∀ i < q, rd m' .st i = rd m .st i

theorem StackAbove.refl (q : Nat) (m : Mem) : StackAbove q m m := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem StackAbove.trans {q q' : Nat} (h : StackAbove q m m') (h' : StackAbove q' m' m'') (hq : q ≤ q') : StackAbove q m m'' :=
  ⟨fun c hc i => (h'.1 c hc i).trans (h.1 c hc i), fun i hi => (h'.2 i (Nat.lt_of_lt_of_le hi hq)).trans (h.2 i hi)⟩

theorem StackAbove.vsp {q : Nat} (h : StackAbove q m m') : vsp m' = vsp m := h.1 _ (by decide) 3

theorem StackAbove.inv {q : Nat} (h : StackAbove q m m') (hI : Inv m G B) : Inv m' G B :=
  (hI.quiet (fun c _ h1 _ j => h.1 c h1 j) (fun j _ _ => h.1 _ (by decide) j) (by rw [h.vsp]; exact hI.vsp)).1

structure Binders (m : Mem) (G : Ghost) : Prop where
  get : ∀ t A b, G.term t = some (.lam A b) ∨ G.term t = some (.pi A b) → G.term (fnOf (rd m .nd t)) = some A

theorem Binders.above {q : Nat} (h : StackAbove q m m') (hb : Binders m G) : Binders m' G :=
  ⟨fun t A b ht => by rw [h.1 _ (by decide)]; exact hb.get t A b ht⟩

theorem parts_of (R : Binders m G) {t : Nat} {tt : Tree} (ht : G.term t = some tt) (hn : NodeOk m G t tt)
    (h : rd m .nd t < 3 * 2 ^ 62) : ∃ a b, G.term (fnOf (rd m .nd t)) = some a ∧ G.term (argOf (rd m .nd t)) = some b ∧
      tt.consts Φ = a.consts Φ ∪ b.consts Φ := by
  cases hn with
  | @app f a _ h1 h2 => exact ⟨f, a, h1, h2, rfl⟩
  | @lam A b _ h2 => exact ⟨A, b, R.get _ A b (.inl ht), h2, rfl⟩
  | @pi A b _ h2 => exact ⟨A, b, R.get _ A b (.inr ht), h2, rfl⟩
  | _ => omega

class KinHost (B : Judge Φ) [Tabs B] : Prop where
  name : ∀ {m G a}, Tabs.holds B m G → a ≤ rd m .gl 144 → ∃ x, G.name a = some x
  home : ∀ {m G a b x y}, Tabs.holds B m G → G.name a = some x → G.name b = some y → rd m .ci a ≠ 0 → rd m .ci b ≠ 0 →
    rd m .gc (rd m .ci a * 16 - 3) = rd m .gc (rd m .ci b * 16 - 3) → Φ.home x = Φ.home y

def NallSpec (B : Judge Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G t tt q c md S, Inv m G B → Binders m G →
  G.term t = some tt → Names B S m G q c → (md = 1 → Brings B S (tt.consts Φ)) →
  Runs P n .nall [t, q, c, md] m fun m' r => StackAbove (q + c) m m' ∧
    if md = 1 then c ≤ r ∧ Names B S m' G q r else m' = m ∧ (r ≠ 0 → Brings B S (tt.consts Φ))

theorem Names.above {q c : Nat} (h : Names B S m G q c) (a : StackAbove (q + c) m m') : Names B S m' G q c :=
  ⟨by rw [a.vsp]; exact h.1, fun j hj => by rw [a.2 _ (by omega)]; exact h.2 j hj⟩

theorem StackAbove.store {q i v : Nat} (h : q ≤ i) (h32 : i < 2 ^ 32) : StackAbove q m (wr m .st i v) :=
  ⟨fun c hc j => rd_wr_col hc .., fun j hj => by rw [rd_wr, ite_eq_right]; rintro ⟨-, h2⟩; omega⟩

theorem Names.snoc {q c v : Nat} {x : Name} (h : Names B S m G q c) (hq : q + c < vsp m) (hv : vsp m ≤ 2 ^ 31) (h32 : v < 2 ^ 32)
    (hx : G.name v = some x) (hS : Brings B S {Φ.home x}) :
    StackAbove (q + c) m (wr m .st (q + c) v) ∧ Names B S (wr m .st (q + c) v) G q (c + 1) := by
  have a : StackAbove (q + c) m (wr m .st (q + c) v) := .store (Nat.le_refl _) (by omega)
  refine ⟨a, by rw [a.vsp]; omega, fun j hj => ?_⟩
  by_cases h1 : j = c
  · subst h1; rw [rd_wr_same, Nat.mod_eq_of_lt (show v < Col.size .st from h32)]; exact ⟨x, hx, hS⟩
  · exact (h.above a).2 j (by omega)

theorem wp_findName {l : Loc} {Q : Mem → Loc → Prop} {e : Exp} {q c : Nat} (h1 : l 1 = q) (h2 : l 2 = c) (hq : q + c < 2 ^ 64)
    (h : ∀ i, i ≤ c → (i < c → rd m .st (q + i) = e.eval m l) → Q m (set (set l 5 (e.eval m l)) 6 i)) :
    wp P (fun _ => True) n (findName e) Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' v => m' = m ∧ ∃ i, i ≤ c ∧ v = set (set l 5 (e.eval m l)) 6 i)
    ⟨rfl, 0, Nat.zero_le _, rfl⟩ ?_ ?_))))
  · rintro k - m' v ⟨rfl, i, hi, rfl⟩ ⟨h3, -⟩
    vals at h3
    rw [h2] at h3
    refine wp_set ⟨rfl, i + 1, h3, ?_⟩
    simp only [Exp.eval, set]; funext y; vals; split <;> simp_all; omega
  · rintro m' v ⟨rfl, i, hi, rfl⟩ h3
    refine h i hi fun h5 => Classical.byContradiction fun h6 => h3 ⟨?_, ?_⟩
    · vals; rw [h2]; exact h5
    · vals; rw [h1, Nat.mod_eq_of_lt (show q + i < 2 ^ 64 by omega)]; exact h6

def Kin (m : Mem) (a b : Nat) : Prop := a ≤ rd m .gl 144 ∧ rd m .ci a ≠ 0 ∧ rd m .ci b ≠ 0 ∧ rd m .gc (rd m .ci b * 16 - 3) = rd m .gc (rd m .ci a * 16 - 3)

theorem declE_eval {r : Exp} {l : Loc} {k : Nat} (e : r.eval m l = k) (h0 : k ≠ 0) (h : k < 2 ^ 32) : (declE r).eval m l = rd m .gc (k * 16 - 3) := by
  show rd m .gc ((r.eval m l * 16 % 2 ^ 64 + 2 ^ 64 - 3) % 2 ^ 64) = _
  rw [e, show (k * 16 % 2 ^ 64 + 2 ^ 64 - 3) % 2 ^ 64 = k * 16 - 3 by omega]

theorem wp_findKin {l : Loc} {Q : Mem → Loc → Prop} {e : Exp} {q c a cr x y : Nat} (h1 : l 1 = q) (h2 : l cr = c) (ha : e.eval m l = a) (hq : q + c < 2 ^ 64)
    (hx : x ≠ 1 ∧ x ≠ cr ∧ x ≠ y) (hy : y ≠ 1 ∧ y ≠ cr) (h : ∀ i v, (i < c → Kin m a (rd m .st (q + i))) → Q m (set (set l x v) y i)) :
    wp P (fun _ => True) n (findKin e cr x y) Q m l := by
  have twice : ∀ u v w z, set (set (set (set l x u) y w) x v) y z = set (set l x v) y z := fun u v w z => by
    funext k; simp only [set]; split <;> [rfl; (split <;> rfl)]
  have twice' : ∀ v w z, set (set (set l x v) y w) y z = set (set l x v) y z := fun v w z => by
    funext k; simp only [set]; split <;> rfl
  have ec : ∀ u v, set (set l x u) y v cr = c := fun u v => by simp only [set, ite_eq_right hy.2.symm, ite_eq_right hx.2.1.symm, h2]
  have e1 : ∀ u v, set (set l x u) y v 1 = q := fun u v => by simp only [set, ite_eq_right hy.1.symm, ite_eq_right hx.1.symm, h1]
  have ex : ∀ u v, set (set l x u) y v x = u := fun u v => by simp only [set, ite_eq_right hx.2.2, ite_true]
  have ey : ∀ u v, set (set l x u) y v y = v := fun u v => by simp only [set, ite_true]
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  rw [ha, show (Exp.var cr).eval m (set l x a) = c by simp only [Exp.eval, set, ite_eq_right hx.2.1.symm, h2]]
  refine wp_when (fun ⟨h0, h9⟩ => ?_) fun _ => h _ _ fun h => absurd h (Nat.lt_irrefl _)
  have h0 : rd m .ci a ≠ 0 := fun k => h0 ((congrArg (rd m .ci) (ex _ _)).trans k)
  have h9 : a ≤ rd m .gl 144 := Nat.le_of_not_lt fun k => h9 (Nat.lt_of_lt_of_eq k (ex _ _).symm)
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  rw [show Exp.eval m (set (set l x a) y c) (declE (L .ci &x)) = rd m .gc (rd m .ci a * 16 - 3) from declE_eval (congrArg (rd m .ci) (ex a c)) h0 (rd_lt m .ci a), twice, show Exp.eval m _ (.lit 0) = 0 from rfl]
  generalize hv : rd m .gc (rd m .ci a * 16 - 3) = v
  have er : ∀ i, i < c → (L .ci (L .st (&1 ⊞ &y))).eval m (set (set l x v) y i) = rd m .ci (rd m .st (q + i)) := fun i hi => by
    simp only [Exp.eval, e1, ey]; rw [Nat.mod_eq_of_lt (show q + i < 2 ^ 64 by omega)]
  refine wp_loop (fun m' l' => m' = m ∧ ∃ i, i ≤ c ∧ l' = set (set l x v) y i) ⟨rfl, 0, Nat.zero_le _, rfl⟩ ?_ ?_
  · rintro k - m' v' ⟨rfl, i, hi, rfl⟩ ⟨h3, -⟩
    have h3 : i < c := lt_of_lt_of_eq (lt_of_eq_of_lt (ey v i).symm h3) (ec v i)
    refine wp_set ⟨rfl, i + 1, h3, ?_⟩
    rw [show (&y ⊞ #1 : Exp).eval m' (set (set l x v) y i) = i + 1 by simp only [Exp.eval, ey]; omega, twice']
  · rintro m' v' ⟨rfl, i, hi, rfl⟩ h3
    refine h i v fun h5 => Classical.byContradiction fun h6 => h3 ⟨?_, fun h7 => h6 ?_⟩
    · show set (set l x v) y i y < set (set l x v) y i cr; rw [ey, ec]; exact h5
    · obtain ⟨h7, h8⟩ := h7
      have h7 : ¬ (L .ci (L .st (&1 ⊞ &y))).eval m' (set (set l x v) y i) = 0 := h7
      have h8 : (declE (L .ci (L .st (&1 ⊞ &y)))).eval m' (set (set l x v) y i) = set (set l x v) y i x := h8
      rw [er i h5] at h7
      rw [declE_eval (er i h5) h7 (rd_lt m' .ci _), ex] at h8
      exact ⟨h9, h0, h7, h8.trans hv.symm⟩

theorem Kin.brings [KinHost B] {a b : Nat} {x y : Name} (h : Kin m a b) (hI : Inv m G B) (hx : G.name a = some x) (hy : G.name b = some y)
    (hS : Brings B S {Φ.home y}) : Brings B S {Φ.home x} := by
  rw [KinHost.home hI.tabs hx hy h.2.1 h.2.2.1 h.2.2.2.symm]; exact hS

theorem wp_pcell {l : Loc} {Q : Mem → Loc → Prop} {t x w i : Nat} (e : l 0 = t) (hw : l w = rd m .nd t) (hi : i < 3)
    (hQ : Q m (set l x (pcell m t i))) : wp P (fun _ => True) n (partE .jt .jw x w i) Q m l := by
  have h31 : idxOf (l w) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have e1 : (l w / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf (l w) * 3 + i := by unfold idxOf at *; omega
  unfold pcell at hQ
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> simp only [Cnd.holds, Exp.eval, e] at h <;>
    simp only [Exp.eval, idxE, e1]
  · rwa [ite_eq_left h, ← hw] at hQ
  · rwa [ite_eq_right h, ← hw] at hQ

theorem wp_lcell {l : Loc} {Q : Mem → Loc → Prop} {t x w i : Nat} (e : l 0 = t) (hw : l w = rd m .nd t) (hi : i < 3)
    (hQ : Q m (set l x (part m t i))) : wp P (fun _ => True) n (partE .lt .wt x w i) Q m l := by
  have h31 : idxOf (l w) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have e1 : (l w / 2 ^ 27 % 2 ^ 31 * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf (l w) * 3 + i := by unfold idxOf at *; omega
  unfold part at hQ
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> simp only [Cnd.holds, Exp.eval, e] at h <;>
    simp only [Exp.eval, idxE, e1]
  · rwa [ite_eq_left h, ← hw] at hQ
  · rwa [ite_eq_right h, ← hw] at hQ

theorem nall_ok [KinHost B] (ih : ∀ k < n, NallSpec B P k) (hP : P .nall = nallP) : NallSpec B P n := by
  intro m G t tt q c md S hI hb ht hL hS
  unfold Runs; rw [hP]
  have hn := (hI.terms t tt ht).node
  have hv := hI.vsp
  have hq := hL.1
  have hnd := rd_lt m .nd t
  refine wp_seq (wp_set (wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun h2 => ?_) fun h2 =>
    wp_ite (fun h3 => wp_ite (fun h8 => ?_) fun h8 => wp_ite (fun h9 => ?_) fun h9 => wp_set ?_) fun h3 => wp_ite (fun h4 => wp_set ?_) fun h4 => wp_ite (fun h6 => ?_) fun h6 =>
    wp_ite (fun h7 => ?_) fun h7 => wp_ite (fun h10 => ?_) fun h10 => wp_set ?_))
  all_goals locals
  · obtain ⟨a, b, ha, hb', e⟩ := parts_of (Φ := Φ) hb ht hn h1
    rw [e] at hS ⊢
    refine wp_seq (call_of (fun k hk => ih k hk m G _ a q c md S hI hb ha hL fun h => fun w hw x hx => hS h w hw x (.inl hx)) ?_)
    rintro m₁ r ⟨A₁, h₁⟩
    have hb₁ := hb.above A₁
    refine wp_ite (fun h3 => ?_) fun h3 => ?_
    all_goals vals at h3
    · subst h3
      simp only [ite_true] at h₁ ⊢
      refine call_of (fun k hk => ih k hk m₁ G _ b q r 1 S (A₁.inv hI) hb₁ hb' h₁.2 fun h => fun w hw x hx => hS h w hw x (.inr hx)) ?_
      rintro m₂ r₂ ⟨A₂, h₂⟩
      simp only [ite_true] at h₂
      exact ⟨A₁.trans A₂ (by omega), Nat.le_trans h₁.1 h₂.1, h₂.2⟩
    · simp only [ite_eq_right h3] at h₁ ⊢
      obtain ⟨rfl, h₁⟩ := h₁
      refine wp_ite (fun h5 => wp_set ⟨.refl _ _, rfl, fun h => absurd rfl h⟩) fun h5 => ?_
      refine call_of (fun k hk => ih k hk _ G _ b q c md S hI hb hb' hL fun h => absurd h h3) ?_
      rintro m₂ r₂ ⟨A₂, h₂⟩
      simp only [ite_eq_right h3] at h₂
      exact ⟨A₂, h₂.1, fun h => (h₁ h5).union (h₂.2 h)⟩
  · have : ∃ x us, tt = .const x us ∧ G.name (idxOf (rd m .nd t)) = some x := by
      cases hn with
      | const _ a _ => exact ⟨_, _, rfl, a⟩
      | _ => omega
    obtain ⟨x, us, rfl, hx⟩ := this
    refine wp_ite (fun h4 => ?_) fun h4 => wp_seq (wp_findKin (q := q) (c := c) (a := idxOf (rd m .nd t)) rfl rfl rfl (by omega) (by decide) (by decide) fun i v h3 =>
      wp_ite (fun h5 => wp_set ?_) fun h5 => wp_set ?_)
    all_goals locals
    · subst h4
      refine wp_seq (wp_findName (q := q) (c := c) rfl rfl (by omega) fun i hi h3 => ?_)
      refine wp_seq (wp_when (fun h5 => wp_seq (wp_need fun h6 => wp_seq (wp_store (wp_set (wp_set ?_))))) fun h5 => wp_set ?_)
      all_goals locals
      · have h7 : ¬ i < c := h5
        have h8 : q + c < vsp m := by rw [Nat.mod_eq_of_lt (show q + c < 2 ^ 64 by omega)] at h6; exact h6
        have := hL.snoc h8 hv (show idxOf (rd m .nd t) < 2 ^ 32 by unfold idxOf; omega) hx (hS trivial)
        rw [Nat.mod_eq_of_lt (show q + c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega)]
        exact ⟨this.1, Nat.le_succ _, this.2⟩
      · exact ⟨.refl _ _, Nat.le_refl _, hL⟩
    · rw [ite_eq_right h4]
      refine ⟨.refl _ _, trivial, fun _ => ?_⟩
      obtain ⟨y, h7, h8⟩ := hL.2 i h5
      exact (h3 h5).brings hI hx h7 h8
    · rw [ite_eq_right h4]; exact ⟨.refl _ _, trivial, fun h => absurd rfl h⟩
  · subst h3
    have : ∃ A v b, tt = .letE A v b ∧ G.term (part m t 0) = some A ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
      cases hn with
      | letE _ a b c => exact ⟨_, _, _, rfl, c, a, b⟩
      | _ => omega
    obtain ⟨A, v, b, rfl, g0, g1, g2⟩ := this
    have hS := hS rfl
    have same : ∀ {m'}, (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) → rd m' .nd t = rd m .nd t ∧ ∀ i, part m' t i = part m t i := fun e =>
      ⟨e _ (by decide) _, fun i => by unfold part; rw [e _ (by split <;> decide), e .nd (by decide)]⟩
    refine wp_seq (wp_lcell rfl rfl (by decide) (wp_seq (call_of (fun k hk => ih k hk m G _ A q c 1 S hI hb g0 hL fun _ w hw x hx => hS w hw x (.inl (.inl hx))) ?_)))
    rintro m₁ r₁ ⟨A₁, h₁⟩
    simp only [ite_true] at h₁
    obtain ⟨n₁, p₁⟩ := same A₁.1
    refine wp_seq (wp_lcell rfl n₁.symm (by decide) (wp_seq (call_of (fun k hk => ih k hk m₁ G _ v q r₁ 1 S (A₁.inv hI) (hb.above A₁) (by rw [← g1, ← p₁]; rfl) h₁.2
      fun _ w hw x hx => hS w hw x (.inl (.inr hx))) ?_)))
    rintro m₂ r₂ ⟨A₂, h₂⟩
    simp only [ite_true] at h₂
    have A₂ := A₁.trans A₂ (Nat.add_le_add_left h₁.1 q)
    obtain ⟨n₂, p₂⟩ := same A₂.1
    refine wp_seq (wp_lcell rfl n₂.symm (by decide) (call_of (fun k hk => ih k hk m₂ G _ b q r₂ 1 S (A₂.inv hI) (hb.above A₂) (by rw [← g2, ← p₂]; rfl) h₂.2
      fun _ w hw x hx => hS w hw x (.inr hx)) ?_))
    rintro m₃ r₃ ⟨A₃, h₃⟩
    simp only [ite_true] at h₃
    exact ⟨A₂.trans A₃ (by omega), by simpa only [ite_true] using ⟨Nat.le_trans h₁.1 (Nat.le_trans h₂.1 h₃.1), h₃.2⟩⟩
  · subst h3
    have : ∃ x i e, tt = .proj x i e ∧ G.term (pcell m t 2) = some e := by
      cases hn with
      | proj _ _ _ b => exact ⟨_, _, _, rfl, b⟩
      | _ => omega
    obtain ⟨x, i, e, rfl, g2⟩ := this
    refine wp_seq (wp_pcell rfl rfl (by decide) (call_of (fun k hk => ih k hk m G _ e q c 1 S hI hb g2 hL fun h w hw x hx => hS h w hw x (.inr hx)) ?_))
    rintro m₂ r₂ ⟨A₂, h₂⟩
    exact ⟨A₂, h₂⟩
  · rw [ite_eq_left h3]; exact ⟨.refl _ _, Nat.le_refl _, hL⟩
  · rw [ite_eq_right h3]
    refine ⟨.refl _ _, trivial, fun _ => ?_⟩
    cases hn with
    | bvar | sort => exact fun _ _ _ h => h.elim
    | _ => omega
  · have : ∃ k, tt = .lit (.nat k) := by
      cases hn with
      | nat _ => exact ⟨_, rfl⟩
      | _ => omega
    obtain ⟨k, rfl⟩ := this
    have no : ∀ l' : Loc, wp P (fun _ => True) n (0 ≔ #0) (fun m' l => StackAbove (q + c) m m' ∧ if md = 1 then c ≤ l 0 ∧ Names B S m' G q (l 0)
        else m' = m ∧ (l 0 ≠ 0 → Brings B S ((Tree.lit (.nat k)).consts Φ))) m l' := fun l' => wp_set (by
      rw [ite_eq_right h3]; exact ⟨.refl _ _, rfl, fun h => absurd rfl h⟩)
    refine wp_seq (wp_findKin (q := q) (c := c) rfl rfl rfl (by omega) (by decide) (by decide) fun i _ e1 => wp_ite (fun h7 => ?_) fun _ => no _)
    refine wp_seq (wp_findKin (q := q) (c := c) rfl rfl rfl (by omega) (by decide) (by decide) fun j _ e2 => wp_ite (fun h8 => wp_set ?_) fun _ => no _)
    rw [ite_eq_right h3]
    refine ⟨.refl _ _, rfl, fun _ w hw x hx => ?_⟩
    obtain ⟨y1, g1, b1⟩ := hL.2 i h7
    obtain ⟨y2, g2, b2⟩ := hL.2 j h8
    obtain ⟨z1, k1⟩ := KinHost.name hI.tabs (e1 h7).1
    obtain ⟨z2, k2⟩ := KinHost.name hI.tabs (e2 h8).1
    have b1 := (e1 h7).brings hI k1 g1 b1
    have b2 := (e2 h8).brings hI k2 g2 b2
    obtain rfl := hI.lits.1 _ k1
    obtain rfl := hI.lits.2.1 _ k2
    exact (RecCert.num_consts Φ k hx).elim (fun h => b1 w hw _ h) fun h => b2 w hw _ h
  · have : ∃ x i e, tt = .proj x i e ∧ G.name (pcell m t 0) = some x ∧ G.term (pcell m t 2) = some e := by
      cases hn with
      | proj _ a _ b => exact ⟨_, _, _, rfl, a, b⟩
      | _ => omega
    obtain ⟨x, i, e, rfl, g1, g2⟩ := this
    refine wp_seq (wp_pcell rfl rfl (by decide) (wp_seq (wp_findKin (q := q) (c := c) rfl rfl rfl (by omega) (by decide) (by decide) fun j _ e1 =>
      wp_ite (fun h8 => ?_) fun _ => wp_set ?_)))
    · refine wp_seq (wp_pcell rfl rfl (by decide) (call_of (fun k hk => ih k hk m G _ e q c md S hI hb g2 hL fun h => absurd h h3) ?_))
      rintro m₂ r₂ ⟨A₂, h₂⟩
      simp only [ite_eq_right h3] at h₂
      show StackAbove (q + c) m m₂ ∧ if md = 1 then _ else _
      rw [ite_eq_right h3]
      obtain ⟨y, g3, b1⟩ := hL.2 j h8
      exact ⟨A₂, h₂.1, fun h => ((e1 h8).brings hI g1 g3 b1).union (h₂.2 h)⟩
    · show StackAbove (q + c) m m ∧ if md = 1 then _ else _
      rw [ite_eq_right h3]; exact ⟨.refl _ _, rfl, fun h => absurd rfl h⟩
  · have : ∃ A v b, tt = .letE A v b ∧ G.term (part m t 0) = some A ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some b := by
      cases hn with
      | letE _ a b c => exact ⟨_, _, _, rfl, c, a, b⟩
      | _ => omega
    obtain ⟨A, v, b, rfl, g0, g1, g2⟩ := this
    have no : ∀ l' : Loc, wp P (fun _ => True) n (0 ≔ #0) (fun m' l => StackAbove (q + c) m m' ∧ if md = 1 then c ≤ l 0 ∧ Names B S m' G q (l 0)
        else m' = m ∧ (l 0 ≠ 0 → Brings B S ((Tree.letE A v b).consts Φ))) m l' := fun l' => wp_set (by
      rw [ite_eq_right h3]; exact ⟨.refl _ _, rfl, fun h => absurd rfl h⟩)
    refine wp_seq (wp_lcell rfl rfl (by decide) (wp_seq (call_of (fun k hk => ih k hk m G _ A q c md S hI hb g0 hL fun h => absurd h h3) ?_)))
    rintro m₁ r₁ ⟨-, h₁⟩
    simp only [ite_eq_right h3] at h₁
    obtain ⟨rfl, b₁⟩ := h₁
    refine wp_ite (fun _ => no _) fun z₁ => wp_seq (wp_lcell rfl rfl (by decide) (wp_seq (call_of (fun k hk => ih k hk _ G _ v q c md S hI hb g1 hL fun h => absurd h h3) ?_)))
    rintro m₂ r₂ ⟨-, h₂⟩
    simp only [ite_eq_right h3] at h₂
    obtain ⟨rfl, b₂⟩ := h₂
    refine wp_ite (fun _ => no _) fun z₂ => wp_seq (wp_lcell rfl rfl (by decide) (call_of (fun k hk => ih k hk _ G _ b q c md S hI hb g2 hL fun h => absurd h h3) ?_))
    rintro m₃ r₃ ⟨A₃, h₃⟩
    simp only [ite_eq_right h3] at h₃
    show StackAbove (q + c) _ m₃ ∧ if md = 1 then _ else _
    rw [ite_eq_right h3]
    exact ⟨A₃, h₃.1, fun h => ((b₁ z₁).union (b₂ z₂)).union (h₃.2 h)⟩
  · rw [ite_eq_right h3]; exact ⟨.refl _ _, trivial, fun h => absurd rfl h⟩

theorem open_brings {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] [Forms C.B] (R : Stated nm C m G) (hI : Inv m G C.B) {a : Nat} {c : Name}
    (hc : G.name a = some c) (hr : rd m .ci a ≠ 0) : (∃ A, G.term (rd m .ct (rd m .ci a)) = some A ∧ Brings C.B {Φ.home c} (A.consts Φ)) ∧
      (rd m .ck (rd m .ci a) = 4 → rd m .cp (rd m .ci a) ≠ 0 →
        ∃ p, G.term (rd m .cp (rd m .ci a) - 1) = some p ∧ Brings C.B {Φ.home c} (p.consts Φ)) := by
  obtain ⟨A, h1, h2⟩ := R.type a c hc hr
  generalize namesAt nm m (rd m .cl (rd m .ci a)) = ps at h1
  have ty : ∀ w : World C.B, w.Declares {Φ.home c} → w.HasType (.const c (ps.map fun _ => .zero)) (A.instL ps (ps.map fun _ => .zero)) :=
    fun w hw => (C.typed c ps A _ h1 (by simp) (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩ _; rfl)).2 w ⟨hw, by simp [Tree.atoms]⟩
  refine ⟨⟨A, h2, fun w hw => ?_⟩, fun h4 h5 => ?_⟩
  · have a0 := R.atoms _ _ h2
    have := (ty w hw).declares_type C.facts (Tree.atoms_instL _ _ _ a0)
    rwa [Tree.consts_instL Φ _ _ _ a0] at this
  · obtain ⟨⟨x, p, h6, h7, -⟩, h8⟩ := (Forms.get hI.tabs).defs a c hc h4 h5
    refine ⟨p, h7, fun w hw => ?_⟩
    have a0 := R.atoms _ _ h7
    cases h1.symm.trans h6
    have g : w.Good (.const c (ps.map fun _ => .zero)) := ⟨⟨hw, by simp [Tree.atoms]⟩, .inl ⟨_, ty w hw⟩⟩
    have := ((h8 _ _ (.intro h1 h7) w g).1.sat g.1).1
    rwa [Tree.consts_instL Φ _ _ _ a0] at this

theorem wp_names {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] [Forms C.B] {l : Loc} {Q : Mem → Loc → Prop} {a q : Exp} {c r : Nat}
    (hall : ∀ k < n, NallSpec C.B P k) (R : ∀ {m G}, Inv m G C.B → Stated nm C m G) (hI : Inv m G C.B) {q₀ : Nat}
    (hq : ∀ m' v w, q.eval m' (set l r v) = q₀ ∧ q.eval m' (set (set l r v) c w) = q₀) (hcr : c ≠ r)
    {x : Name} (hx : G.name (a.eval m l) = some x) (hS : Brings C.B S {Φ.home x}) (hL : Names C.B S m G q₀ (l c))
    (hQ : ∀ m' v w, StackAbove (q₀ + l c) m m' → l c ≤ w → Names C.B S m' G q₀ w → Q m' (set (set l r v) c w)) :
    wp P (fun _ => True) n (openP a q c r) Q m l := by
  have hrc : r ≠ c := fun h => hcr h.symm
  refine wp_seq (wp_set (wp_seq (wp_need fun h0 => ?_)))
  have h0 : rd m .ci (a.eval m l) ≠ 0 := by simpa only [Cnd.holds, Exp.eval, set, ite_true] using h0
  show wp P _ n _ Q m (set l r (rd m .ci (a.eval m l)))
  obtain ⟨⟨A, hA, bA⟩, hd⟩ := open_brings (R hI) hI hx h0
  generalize rd m .ci (a.eval m l) = v at *
  have last : ∀ m₁ w, StackAbove (q₀ + l c) m m₁ → l c ≤ w → Names C.B S m₁ G q₀ w →
      wp P (fun _ => True) n (.call c .nall [L .ct &r, q, &c, #1]) Q m₁ (set (set l r v) c w) := fun m₁ w a₁ hw hL₁ => by
    refine call_of (R := fun m' r => StackAbove (q₀ + w) m₁ m' ∧ w ≤ r ∧ Names C.B S m' G q₀ r) (fun k hk => ?_) fun m₂ w₂ ⟨a₂, h₂⟩ => ?_
    · have := hall k hk m₁ G (rd m .ct v) A q₀ w 1 S (a₁.inv hI) ⟨(R (a₁.inv hI)).binder⟩ hA hL₁ fun _ w' hw' => bA w' (hS w' hw')
      simp only [List.map_cons, List.map_nil, hq, Exp.eval, set, ite_true, ite_eq_right hrc, a₁.1 .ct (by decide)]
      simpa only [ite_true] using this
    · have : set (set (set l r v) c w) c w₂ = set (set l r v) c w₂ := by funext y; simp only [set]; split <;> rfl
      rw [this]
      exact hQ m₂ v w₂ (a₁.trans a₂ (by omega)) (Nat.le_trans hw h₂.1) h₂.2
  have self : set (set l r v) c (l c) = set l r v := by
    funext y; simp only [set]; split
    · next h => subst h; rw [ite_eq_right hcr]
    · rfl
  refine wp_seq (wp_when (fun ⟨h4, h5⟩ => ?_) fun _ => by rw [← self]; exact last m (l c) (.refl _ _) (Nat.le_refl _) hL)
  simp only [Cnd.holds, Exp.eval, set, ite_true] at h4 h5
  obtain ⟨p, hp, bp⟩ := hd h4 h5
  refine call_of (R := fun m' r => StackAbove (q₀ + l c) m m' ∧ l c ≤ r ∧ Names C.B S m' G q₀ r) (fun k hk => ?_) fun m₂ w₂ ⟨a₂, h₂⟩ =>
    last m₂ w₂ a₂ h₂.1 h₂.2
  have := hall k hk m G (rd m .cp v - 1) p q₀ (l c) 1 S hI ⟨(R hI).binder⟩ hp hL fun _ w' hw' => bp w' (hS w' hw')
  have e : (rd m .cp v + 2 ^ 64 - 1) % 2 ^ 64 = rd m .cp v - 1 := by have : rd m .cp v < 2 ^ 32 := rd_lt m .cp v; omega
  simp only [List.map_cons, List.map_nil, (hq m v 0).1, Exp.eval, set, ite_true, ite_eq_right hcr, e]
  simpa only [ite_true] using this

end Soulgem.R
