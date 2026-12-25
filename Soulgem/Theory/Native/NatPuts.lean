module

public import Soulgem.Theory.Native.NatSetup

/-! Tables put into the store by the code, and what does not depend on the stack. -/

@[expose] public section

namespace Soulgem.R

open Soulgem.Tree

variable {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost} {l : Loc} {σ : Nat → Tree}

def puts : List (Nat × List Nat) → Stmt
  | [] => .skip
  | (b, ws) :: r => putTab b ws (puts r)

def Rising : Nat → List (Nat × List Nat) → Prop
  | _, [] => True
  | a, (b, ws) :: r => a ≤ b ∧ b + ws.length ≤ 2 ^ 32 ∧ (∀ w ∈ ws, w < 2 ^ 32) ∧ Rising (b + ws.length) r

theorem puts_ok {Q : Mem → Loc → Prop} : ∀ {rs : List (Nat × List Nat)} {a : Nat} {m : Mem}, Rising a rs →
    (∀ m', (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) → (∀ i < 2 ^ 32, i < a ∨ (∀ r ∈ rs, i < r.1 ∨ r.1 + r.2.length ≤ i) → rd m' .st i = rd m .st i) →
      (∀ r ∈ rs, TabAt m' r.1 r.2) → Q m' l) → wp P (fun _ => True) n (puts rs) Q m l
  | [], a, m, _, h => wp_skip (h m (fun _ _ _ => rfl) (fun _ _ _ => rfl) nofun)
  | (b, ws) :: r, a, m, ⟨h1, h2, h3, h4⟩, h => by
    refine putTab_ok h2 h3 fun m₁ k1 k2 k3 => puts_ok h4 fun m₂ g1 g2 g3 => h m₂ (fun c hc i => (g1 c hc i).trans (k1 c hc i)) ?_ ?_
    · intro i hi hh
      rcases hh with hh | hh
      · exact (g2 i hi (.inl (by omega))).trans (k2 i hi (.inl (by omega)))
      · exact (g2 i hi (.inr fun r hr => hh r (.tail _ hr))).trans (k2 i hi (hh _ (.head _)))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro k hk
        have hk : k < ws.length := hk
        rw [g2 (b + k) (by omega) (.inl (by omega))]; exact k3 k hk
      · exact g3 r hr

theorem TabAt.append {b : Nat} {xs ys : List Nat} (h : TabAt m b xs) (h' : TabAt m (b + xs.length) ys) : TabAt m b (xs ++ ys) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hx : k < xs.length
  · rw [List.getElem_append_left hx]; exact h k hx
  · rw [List.getElem_append_right (by omega), ← h' (k - xs.length) (by omega)]; congr 1; omega

theorem Ent.code_lt {B : List Nat} {i : Nat} (hi : i ≤ 2 ^ 12) : ∀ {e : Ent}, e.fits B i = true → e.code < 2 ^ 32 := by
  intro e h
  cases e <;> simp only [Ent.fits, Bool.and_eq_true, decide_eq_true_eq] at h <;> simp only [Ent.code, pack] <;> omega

theorem fits_codes {B : List Nat} {es : List Ent} (h : fitsAll B es 0 = true) (hl : es.length ≤ 2 ^ 12) : ∀ w ∈ es.map Ent.code, w < 2 ^ 32 := by
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact Ent.code_lt (by omega) (fitsAll_at h hk)

namespace Tab
variable {T U : Tab}

structure Small (T : Tab) : Prop where
  ents : T.ents.length ≤ 2 ^ 12
  bytes : T.bytes.length ≤ 2 ^ 14
  pairs : T.pairs.length ≤ 2 ^ 10
  items : T.items.length ≤ 2 ^ 10
  rows : T.rows.length ≤ 2 ^ 8
  code : ∀ w ∈ T.ents.map Ent.code, w < 2 ^ 32
  byte : ∀ w ∈ T.bytes, w < 2 ^ 32
  pair : ∀ x ∈ T.pairs, x.1 < T.ents.length ∧ x.2 < T.ents.length
  item : ∀ x ∈ T.items, x.1 < T.ents.length ∧ x.2.1 < T.ents.length ∧ x.2.2 < 2 ^ 8 ∧ x.2.2 / 4 + x.2.2 % 4 ≤ 2 * T.pairs.length
  row : ∀ x ∈ T.rows, x.1 < T.ents.length ∧ x.2.1 < T.ents.length ∧ x.2.2.1 < 2 ^ 4 ∧ x.2.2.2.2 < 2 ^ 4 ∧
    x.2.2.2.1 + 4 * x.2.2.2.2 ≤ 2 * T.pairs.length

theorem small (hf : T.fits = true) : T.Small := by
  simp only [Tab.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩, f11⟩ := hf
  exact ⟨f1, f2, f3, f4, f5, fits_codes f6 f1, f7, f8, f9, f10⟩

theorem words_lt (h : T.Small) : (∀ w ∈ T.pairs.map pairWord, w < 2 ^ 32) ∧ (∀ w ∈ T.items.map itemWord, w < 2 ^ 32) ∧
    (∀ w ∈ T.rows.map rowWord, w < 2 ^ 32) ∧ ∀ w ∈ T.rows.map condWord, w < 2 ^ 32 := by
  have := h.ents; have := h.pairs
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  · have := h.pair x hx; unfold pairWord; omega
  · have := h.item x hx; unfold itemWord; omega
  · have := h.row x hx; unfold rowWord; omega
  · have := h.row x hx; unfold condWord; omega

def empty : Tab := ⟨[], [], [], [], []⟩

structure Words (T : Tab) : Prop where
  ents : T.ents.length ≤ 2 ^ 12
  bytes : T.bytes.length ≤ 2 ^ 14
  pairs : T.pairs.length ≤ 2 ^ 10
  items : T.items.length ≤ 2 ^ 10
  rows : T.rows.length ≤ 2 ^ 8
  code : ∀ w ∈ T.ents.map Ent.code, w < 2 ^ 32
  byte : ∀ w ∈ T.bytes, w < 2 ^ 32
  pair : ∀ w ∈ T.pairs.map pairWord, w < 2 ^ 32
  item : ∀ w ∈ T.items.map itemWord, w < 2 ^ 32
  row : ∀ w ∈ T.rows.map rowWord, w < 2 ^ 32
  cond : ∀ w ∈ T.rows.map condWord, w < 2 ^ 32

theorem Small.words (h : T.Small) : T.Words :=
  let ⟨a, b, c, d⟩ := words_lt h
  ⟨h.ents, h.bytes, h.pairs, h.items, h.rows, h.code, h.byte, a, b, c, d⟩

theorem Words.left {V : Tab} (h : (U.append V).Words) : (empty.append U).Words := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [Tab.append, List.length_append, List.map_append, List.forall_mem_append] at *
  exact ⟨by simp only [empty, List.nil_append]; omega, by simp only [empty, List.nil_append]; omega, by simp only [empty, List.nil_append]; omega,
    by simp only [empty, List.nil_append]; omega, by simp only [empty, List.nil_append]; omega, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1⟩

theorem rising {V : Tab} (h : (U.append V).Words) : Rising entBase (V.cells U) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [Tab.append, List.length_append, List.map_append, List.forall_mem_append] at *
  simp only [Rising, cells, List.length_map, entBase, byteBase, pairBase, itemBase, rowBase, condBase]
  exact ⟨by omega, by omega, h6.2, by omega, by omega, h7.2, by omega, by omega, h8.2, by omega, by omega, h9.2, by omega, by omega, h10.2,
    by omega, by omega, h11.2, trivial⟩

theorem lies_append {V : Tab} (h : (U.append V).Small) (h1 : ∀ r ∈ U.cells empty, TabAt m r.1 r.2)
    (h2 : ∀ i < 2 ^ 32, i < entBase ∨ (∀ r ∈ V.cells U, i < r.1 ∨ r.1 + r.2.length ≤ i) → rd m' .st i = rd m .st i)
    (h3 : ∀ r ∈ V.cells U, TabAt m' r.1 r.2) : (U.append V).Lies m' := by
  obtain ⟨b1, b2, b3, b4, b5, -, -, -, -, -⟩ := h
  simp only [Tab.append, List.length_append] at b1 b2 b3 b4 b5
  simp only [cells, List.forall_mem_cons, List.length_map] at h1 h2 h3
  simp only [empty, List.length_nil, Nat.add_zero, List.not_mem_nil, false_implies, implies_true, and_true, entBase, byteBase, pairBase, itemBase,
    rowBase, condBase] at h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h3
  constructor <;> simp only [Tab.append, List.map_append]
  · refine TabAt.append (fun k hk => ?_) (by rw [List.length_map]; exact c1)
    rw [← a1 k hk]; rw [List.length_map] at hk; exact h2 _ (by unfold entBase; omega) (.inr (by unfold entBase; omega))
  · refine TabAt.append (fun k hk => ?_) (by exact c2)
    rw [← a2 k hk]; exact h2 _ (by unfold byteBase; omega) (.inr (by unfold byteBase; omega))
  · refine TabAt.append (fun k hk => ?_) (by rw [List.length_map]; exact c3)
    rw [← a3 k hk]; rw [List.length_map] at hk; exact h2 _ (by unfold pairBase; omega) (.inr (by unfold pairBase; omega))
  · refine TabAt.append (fun k hk => ?_) (by rw [List.length_map]; exact c4)
    rw [← a4 k hk]; rw [List.length_map] at hk; exact h2 _ (by unfold itemBase; omega) (.inr (by unfold itemBase; omega))
  · refine TabAt.append (fun k hk => ?_) (by rw [List.length_map]; exact c5)
    rw [← a5 k hk]; rw [List.length_map] at hk; exact h2 _ (by unfold rowBase; omega) (.inr (by unfold rowBase; omega))
  · refine TabAt.append (fun k hk => ?_) (by rw [List.length_map]; exact c6)
    rw [← a6 k hk]; rw [List.length_map] at hk; exact h2 _ (by unfold condBase; omega) (.inr (by unfold condBase; omega))

end Tab

def OffStack (m m' : Mem) : Prop := ∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i

theorem OffStack.fixes (h : OffStack m m') : Fixes m m' := .of (fun c hc i => h c (by rintro rfl; revert hc; decide) i) fun i _ => h .gl (by decide) i

theorem OffStack.cells (h : OffStack m m') (i : Nat) : SameCells m m' i := by
  refine ⟨⟨h _ (by decide) i, h _ (by decide) i⟩, fun _ j _ => ?_, fun _ j _ => ?_⟩
  · unfold letCell; split <;> rw [h _ (by decide), h _ (by decide)]
  · unfold projCell; split <;> rw [h _ (by decide), h _ (by decide)]

theorem OffStack.tree (h : OffStack m m') (t : Nat) : treeOf m' t = treeOf m t :=
  tree_same (fun c hc i => h c (by rintro rfl; revert hc; decide) i) t
theorem OffStack.wf (h : OffStack m m') {t : Nat} (w : Wf m t) : Wf m' t := h.fixes.wf w fun i _ => h.cells i

theorem OffStack.terms (h : OffStack m m') (w : TermsAt m) : TermsAt m' := fun c h1 h2 => by
  rw [h .gl (by decide)] at h1; rw [h .nd (by decide)] at h2
  exact ⟨(w c h1 h2).1, h.wf (w c h1 h2).2⟩

theorem OffStack.trans {m'' : Mem} (h : OffStack m m') (h' : OffStack m' m'') : OffStack m m'' := fun c hc i => (h' c hc i).trans (h c hc i)

theorem treeOf_atoms (m : Mem) (t : Nat) : (treeOf m t).atoms = ∅ := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    have s : ∀ i, (if i < t then treeOf m i else Tree.bvar 0).atoms = ∅ := fun i => by split <;> [exact ih i ‹_›; rfl]
    rw [treeOf]; dsimp only
    split; · simp only [atoms, s, Set.union_self]
    split; · simp only [atoms, s, Set.union_self]
    split; · simp only [atoms, s, Set.union_self]
    split; · simp only [atoms, s, Set.union_self]
    split; · simp only [atoms, s]
    unfold leafOf
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    split <;> rfl

theorem OffStack.inv {Φ : Table} {B : Blocks Φ} [Tabs B] (h : OffStack m m') (hI : Inv m G B) : Inv m' G B ∧ Grow m G m' G ∧ vsp m' = vsp m := by
  have v : vsp m' = vsp m := h .gl (by decide) 3
  have := hI.quiet (m' := m') (fun c _ h2 _ i => h c h2 i) (fun i _ _ => h .gl (by decide) i) (by rw [v]; exact hI.vsp)
  exact ⟨this.1, this.2, v⟩

end Soulgem.R
