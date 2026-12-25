module

public import Soulgem.Checker.Read.Meaning
public import Soulgem.Checker.Gate.Rows
public import Soulgem.Checker.Records.Lev
public import Soulgem.Checker.Numbers.StrLit

@[expose] public section

namespace Soulgem.R

variable {m : Mem} {nm pn : Nat → Name}

structure Numbered (m : Mem) (nm : Nat → Name) : Prop where
  inj : Function.Injective nm
  name : ∀ i ≤ lastName m, nm i = nameOf m i

def topNum : Name → Nat
  | .num _ k => k
  | _ => 0

theorem numbered (h : ∀ i ≤ lastName m, ∀ j ≤ lastName m, nameOf m i = nameOf m j → i = j) : ∃ nm, Numbered m nm := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ≤ lastName m, topNum (nameOf m i) < b := by
    generalize lastName m = n
    induction n with
    | zero => exact ⟨topNum (nameOf m 0) + 1, fun i hi => by obtain rfl : i = 0 := by omega
                                                             exact Nat.lt_succ_self _⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + topNum (nameOf m (n + 1)) + 1, fun i hi => ?_⟩
      by_cases e : i = n + 1
      · subst e; omega
      · have := hb i (by omega); omega
  refine ⟨fun i => if i ≤ lastName m then nameOf m i else .num .anonymous (b + i), fun i j e => ?_, fun i hi => ite_eq_left hi⟩
  by_cases h1 : i ≤ lastName m <;> by_cases h2 : j ≤ lastName m <;> simp only [h1, h2, ite_true, ite_false] at e
  · exact h i h1 j h2 e
  · have := hb i h1; rw [e] at this; simp only [topNum] at this; omega
  · have := hb j h2; rw [← e] at this; simp only [topNum] at this; omega
  · injection e with _ e; omega

abbrev LevelsWf (m : Mem) : Prop := ∀ i, 0 < i → i < levelCount m → LevelWf m i

theorem raw_flev (hn : Numbered m nm) (hw : LevelsWf m) {i : Nat} (hi : i < levelCount m) :
    (Levels.flev m i).raw nm = levelOf m i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h0 : i = 0
    · subst h0; rw [Levels.flev, Levels.tr_zero, levelOf]; simp [Lv.raw]
    have w := hw i (by omega) hi
    unfold LevelWf at w; dsimp only at w
    rw [Levels.flev, Levels.tr_eq _ h0, levelOf]
    simp only [h0, ite_false, Levels.mkNode, show Levels.kd (rd m .rl i) = rd m .rl i / 2 ^ 62 from rfl,
      show Levels.fa (rd m .rl i) = left (rd m .rl i) from rfl, show Levels.fb (rd m .rl i) = right (rd m .rl i) from rfl]
    have ih := fun j (hj : j < i) => ih j hj (Nat.lt_trans hj hi)
    by_cases k1 : rd m .rl i / 2 ^ 62 = 1
    · rw [ite_eq_left k1] at w
      simp [k1, Lv.raw, hn.name _ w]
    rw [ite_eq_right k1] at w
    by_cases k0 : rd m .rl i / 2 ^ 62 = 0
    · simp only [k0, ite_true, w.1, Lv.raw, ih _ w.1]
    have w2 := w.2 k0
    by_cases k2 : rd m .rl i / 2 ^ 62 = 2
    · simp [k2, w.1, w2, Lv.raw, ih _ w.1, ih _ w2]
    · simp [k0, k1, k2, w.1, w2, Lv.raw, ih _ w.1, ih _ w2]

noncomputable def cellGhost (nm : Nat → Name) (m : Mem) : Ghost where
  hist k := if k = epoch m then some (fun _ => 0, 1) else none
  term t := @ite _ (t < 2 ^ 31 ∧ Wf m t) (Classical.propDecidable _) (some (treeOf m t)) none
  con _ _ := none
  leaf k a n := if k = 2 ∧ n = 0 then some (.lit (.nat a)) else if k = 3 then some (textTree m a n)
    else if k = 4 then some (.lit (.bytes (blob m a n))) else none
  inst _ := none
  name a := if a ≤ lastName m then some (nm a) else none
  list l := if l < 2 ^ 32 ∧ ∀ i ∈ items m l, i < levelCount m then some ((items m l).map fun i => (Levels.flev m i).raw nm)
    else none

noncomputable abbrev startGhost (nm pn : Nat → Name) (m : Mem) : Ghost := (cellGhost nm m).now nm pn m

theorem term_some {t : Nat} {tt : Tree} : (startGhost nm pn m).term t = some tt ↔ t < 2 ^ 31 ∧ Wf m t ∧ treeOf m t = tt := by
  show @ite _ _ (Classical.propDecidable _) _ _ = _ ↔ _
  split
  · next h => simp [h]
  · next h => simp only [reduceCtorEq, false_iff]; exact fun h' => h ⟨h'.1, h'.2.1⟩

theorem name_some {a : Nat} {c : Name} : (startGhost nm pn m).name a = some c ↔ a ≤ lastName m ∧ nm a = c := by
  show (if _ then _ else _) = _ ↔ _
  split <;> simp [*]

theorem digits_front (f : Nat → Nat) : ∀ n, digits f (n + 1) = f 0 + 2 ^ 32 * digits (fun i => f (i + 1)) n
  | 0 => by simp [digits]
  | n + 1 => by
    rw [digits, digits_front f n, digits, Nat.mul_add, Nat.pow_succ (n := 2 ^ 32), ← Nat.add_assoc]
    congr 1
    rw [Nat.mul_left_comm (2 ^ 32), Nat.mul_comm (2 ^ 32)]

theorem longOf_digits (n : Nat) : ∀ a, longOf m a n = digits (fun i => rd m .ld (a + i)) n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    rw [longOf, digits_front, ih, Nat.add_zero]
    congr 2; congr 1; funext i; rw [Nat.add_assoc, Nat.add_comm 1]

theorem blob_eq (a n : Nat) : blob m a n = bytesOf m a n := rfl

theorem textTree_eq {a n : Nat} (h : (String.fromUTF8? ⟨(bytesOf m a n).toArray⟩).isSome) :
    textTree m a n = .lit (.str (textOf m a n)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  unfold textTree textOf; rw [blob_eq, hs]; rfl

theorem node_ok (hn : Numbered m nm) (hw : LevelsWf m) {t : Nat} (W : Wf m t) (ht : t < 2 ^ 31) :
    NodeOk m (startGhost nm pn m) t (treeOf m t) := by
  have G : ∀ {i}, i < t → Wf m i → (startGhost nm pn m).term i = some (treeOf m i) := fun hi h =>
    term_some.mpr ⟨Nat.lt_trans hi ht, h, rfl⟩
  cases W with
  | pair _ h1 h2 h3 w1 w2 =>
    obtain k | k | k : rd m .nd t / 2 ^ 62 = 0 ∨ rd m .nd t / 2 ^ 62 = 1 ∨ rd m .nd t / 2 ^ 62 = 2 := by omega
    · rw [tree_app k h2 h3]; exact .app (by omega) (G h2 w1) (G h3 w2)
    · rw [tree_lam k h2 h3]; exact .lam k (G h3 w2) (G h2 w1)
    · rw [tree_pi k h2 h3]; exact .pi k (G h3 w2) (G h2 w1)
  | letE _ h1 h2 w1 =>
    rw [tree_let h1 (h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide))]
    exact .letE h1 (G (h2 1 (by decide)) (w1 1 (by decide))) (G (h2 2 (by decide)) (w1 2 (by decide)))
      (G (h2 0 (by decide)) (w1 0 (by decide)))
  | proj _ h1 h2 h3 w1 =>
    rw [tree_proj h1 h3]
    exact .proj h1 (name_some.mpr ⟨h2, hn.name _ h2⟩) rfl (G h3 w1)
  | leaf _ h1 h2 h3 h4 =>
    rw [tree_leaf h1 h2 h3, leafOf]
    obtain ⟨g0, -, g2, g3⟩ := h4
    by_cases k1 : rd m .nd t / 2 ^ 58 = 48
    · rw [ite_eq_left k1]; exact .bvar k1
    by_cases k2 : rd m .nd t / 2 ^ 58 = 49
    · rw [ite_eq_right k1, ite_eq_left k2]; exact .sort k2
    by_cases k3 : rd m .nd t / 2 ^ 58 = 50
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_left k3]
      obtain ⟨a, b⟩ := g2 k3
      refine .const k3 (name_some.mpr ⟨a, hn.name _ a⟩) ((ite_eq_left ⟨by omega, b⟩).trans (congrArg some ?_))
      exact List.map_congr_left fun i hi => raw_flev hn hw (b i hi)
    by_cases k4 : rd m .nd t / 2 ^ 58 = 53
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_left k4, longOf_digits]; exact .nat k4
    by_cases k5 : rd m .nd t / 2 ^ 58 = 54
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k4, ite_eq_left k5, ← textTree_eq (g3 k5)]
      rw [textTree_eq (g3 k5)]; exact .str k5 (congrArg some (textTree_eq (g3 k5)))
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k4, ite_eq_right k5]
      exact .bytes (by omega) rfl

theorem term_ok (hn : Numbered m nm) (hw : LevelsWf m) {t : Nat} {tt : Tree} (h : (startGhost nm pn m).term t = some tt) :
    TermOk m (startGhost nm pn m) t tt := by
  obtain ⟨ht, W, rfl⟩ := term_some.mp h
  obtain ⟨_, a, b, c⟩ := W.note
  refine ⟨ht, node_ok hn hw W ht, a, fun h i hi => ?_, fun h => c (Nat.testBit_lt_two_pow h)⟩
  rw [rng, ite_eq_left h]; exact b h i hi

theorem tree_atoms (t : Nat) : (treeOf m t).atoms = ∅ := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    rw [treeOf]; dsimp only
    repeat' split
    all_goals try (unfold leafOf; repeat' split)
    all_goals first | rfl | simp [Tree.atoms, *]

theorem node_x {t : Nat} (W : Wf m t) (ht : t < 2 ^ 31) : NodeX m (startGhost nm pn m) t (treeOf m t) := by
  have G : ∀ {i}, i < t → Wf m i → (startGhost nm pn m).term i = some (treeOf m i) := fun hi h =>
    term_some.mpr ⟨Nat.lt_trans hi ht, h, rfl⟩
  cases W with
  | pair _ h1 h2 h3 w1 w2 =>
    obtain k | k | k : rd m .nd t / 2 ^ 62 = 0 ∨ rd m .nd t / 2 ^ 62 = 1 ∨ rd m .nd t / 2 ^ 62 = 2 := by omega
    · rw [tree_app k h2 h3]; exact .app (by omega)
    · rw [tree_lam k h2 h3]; exact .lam k (G h2 w1)
    · rw [tree_pi k h2 h3]; exact .pi k (G h2 w1)
  | letE _ h1 h2 w1 =>
    rw [tree_let h1 (h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide))]
    exact .letE h1 (G (h2 0 (by decide)) (w1 0 (by decide)))
  | proj _ h1 h2 h3 w1 => rw [tree_proj h1 h3]; exact .proj h1 (G h3 w1)
  | leaf _ h1 h2 h3 h4 =>
    rw [tree_leaf h1 h2 h3, leafOf]
    by_cases k1 : rd m .nd t / 2 ^ 58 = 48
    · rw [ite_eq_left k1]; exact .bvar k1
    by_cases k2 : rd m .nd t / 2 ^ 58 = 49
    · rw [ite_eq_right k1, ite_eq_left k2]; exact .sort k2
    by_cases k3 : rd m .nd t / 2 ^ 58 = 50
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_left k3]; exact .const k3
    have := h4.1
    rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3]
    repeat' split
    all_goals exact .lit (by omega)

theorem term_atoms {t : Nat} {tt : Tree} (h : (startGhost nm pn m).term t = some tt) : tt.atoms = ∅ :=
  (term_some.mp h).2.2 ▸ tree_atoms t

theorem term_sort (hn : Numbered m nm) (hw : LevelsWf m) {t : Nat} {tt : Tree} (h : (startGhost nm pn m).term t = some tt)
    (k : rd m .nd t / 2 ^ 58 = 49) : idxOf (rd m .nd t) < Levels.nfile m ∧
      tt = .sort ((Levels.flev m (idxOf (rd m .nd t))).raw nm) := by
  obtain ⟨ht, W, rfl⟩ := term_some.mp h
  cases W with
  | leaf _ h1 h2 h3 h4 =>
    have g := h4.2.1 k
    refine ⟨g, ?_⟩
    rw [tree_leaf h1 h2 h3, leafOf, ite_eq_right (by omega), ite_eq_left k]
    exact congrArg Tree.sort (raw_flev hn hw g).symm
  | pair _ h1 => omega
  | letE _ h1 => omega
  | proj _ h1 => omega

theorem term_binder {t : Nat} {A b : Tree} (h : (startGhost nm pn m).term t = some (.lam A b) ∨
    (startGhost nm pn m).term t = some (.pi A b)) : (startGhost nm pn m).term (fnOf (rd m .nd t)) = some A := by
  rcases h with h | h <;> obtain ⟨ht, W, e⟩ := term_some.mp h <;> have X := node_x (nm := nm) (pn := pn) W ht <;>
    rw [e] at X <;> cases X <;> assumption

theorem term_let {t : Nat} {A v b : Tree} (h : (startGhost nm pn m).term t = some (.letE A v b)) :
    (startGhost nm pn m).term (part m t 0) = some A := by
  obtain ⟨ht, W, e⟩ := term_some.mp h
  have X := node_x (nm := nm) (pn := pn) W ht
  rw [e] at X; cases X; assumption

end Soulgem.R
