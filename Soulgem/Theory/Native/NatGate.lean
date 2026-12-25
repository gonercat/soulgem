module

public import Soulgem.Theory.Native.NatSets
public import Soulgem.Theory.Native.NatTells
public import Soulgem.Whole.RStore
public import Soulgem.Checker.StoreFile

/-! The gate's last step: turns on native operations and literals if hints and definitions fit. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)

variable {Φ : Table} {C : Fixed Φ} {P : Fn → Stmt} {n : Nat} {M m m' m'' : Mem} {l : Loc} {nm pn : Nat → Name} {V : Name → Prop} {I : Nat → Nat} {r : Nat} {σ : Nat → Tree}

structure Near (m m' : Mem) : Prop where
  col : ∀ c, c ≠ .na → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ∉ claimGls → rd m' .gl i = rd m .gl i

theorem Sets.near (h : Sets M m) : Near M m := ⟨h.col, h.gl⟩

section
variable (h : Near m m')
include h

theorem Near.last : lastName m' = lastName m := h.gl 144 (by decide) (by decide)

theorem Near.fixes : Fixes m m' :=
  .of (fun c hc => h.col c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)) fun i hi =>
    h.gl i ((by decide : ∀ i ∈ fileCounters, i < 2 ^ 32) i hi) ((by decide : ∀ i ∈ fileCounters, i ∉ claimGls) i hi)

theorem Near.level : levelOf m' = levelOf m := funext fun i => by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have e : ∀ j, (if j < i then levelOf m' j else RawLevel.zero) = if j < i then levelOf m j else .zero :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [levelOf, levelOf]
    simp only [h.col .rl (by decide) (by decide), h.fixes.name, e]

theorem Near.cells (i : Nat) : SameCells m m' i := by
  refine ⟨⟨h.col _ (by decide) (by decide) i, h.col _ (by decide) (by decide) i⟩, fun _ j _ => ?_, fun _ j _ => ?_⟩
  · simp only [letCell, h.col .nd (by decide) (by decide)]; split <;> exact h.col _ (by decide) (by decide) _
  · simp only [projCell, h.col .nd (by decide) (by decide)]; split <;> exact h.col _ (by decide) (by decide) _

theorem Near.wf {t : Nat} (w : Wf m t) : Wf m' t := h.fixes.wf w fun i _ => h.cells i

theorem Near.tree (t : Nat) : treeOf m' t = treeOf m t := by
  have ln : ∀ n a, longOf m' a n = longOf m a n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro a; simp only [longOf, h.col .ld (by decide) (by decide), ih]
  have lf : ∀ w, leafOf m' w = leafOf m w := fun w => by
    simp only [leafOf, items, textOf, bytesOf, h.col .dw (by decide) (by decide), h.col .nb (by decide) (by decide), h.fixes.name, h.level, ln]
  have l : ∀ i j, letCell m' i j = letCell m i j := fun i j => by
    simp only [letCell, h.col .nd (by decide) (by decide)]; split <;> exact h.col _ (by decide) (by decide) _
  have p : ∀ i j, projCell m' i j = projCell m i j := fun i j => by
    simp only [projCell, h.col .nd (by decide) (by decide)]; split <;> exact h.col _ (by decide) (by decide) _
  induction t using Nat.strongRecOn with
  | _ t ih =>
    have e : ∀ j, (if j < t then treeOf m' j else Tree.bvar 0) = if j < t then treeOf m j else .bvar 0 :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [treeOf, treeOf]
    simp only [h.col .nd (by decide) (by decide), h.fixes.name, lf, e, l, p]

theorem Near.hint (i : Nat) : hintOf m' i = hintOf m i := h.col .st (by decide) (by decide) _

theorem Near.id {c : Nat} : ∀ {x : Mean}, IdOf m σ c x → IdOf m' σ c x
  | .tree _, ⟨a, b, e⟩ => ⟨a, h.wf b, (h.tree c).trans e⟩
  | .level _, ⟨a, e⟩ => ⟨a, by rw [h.level]; exact e⟩
  | .levels _, ⟨a, e⟩ => ⟨a, by simp only [items, h.col .dw (by decide) (by decide), h.level]; exact e⟩
  | .name _, ⟨a, e⟩ => ⟨a, (h.fixes.name c).trans e⟩
  | .none, _ => trivial

theorem Near.gone : ∀ {x : Mean}, Gone Φ V m σ x → Gone Φ V m' σ x
  | .tree _, g | .none, g | .level _, g | .levels _, g => g
  | .name _, g => fun a ha => by rw [h.fixes.name a]; exact g a (Nat.le_trans ha (Nat.le_of_eq h.last))

theorem Near.hints {es : List Ent} (H : HintsOk Φ V m σ es) : HintsOk Φ V m' σ es where
  ids a ha := by rw [h.hint]; exact ⟨fun c => h.id ((H.ids a ha).id c), fun c => h.gone ((H.ids a ha).gone c)⟩
  holes a k e := by rw [h.hint, h.col .mk (by decide) (by decide)]; exact H.holes a k e

end

def setEnts : List Nat := [73, 89, 535, 635, 699, 105, 143, 388, 122, 759, 777, 411, 499, 146, 835, 851, 14, 19, 240, 23, 891, 794, 801, 830, 798, 806, 816,
  795, 892, 895, 954, 897, 993]

set_option maxRecDepth 20000 in
theorem setEnts_mean : setEnts.map (meanAt tabU.ents) = setNames.map .name := by rfl

def natC : Cnd :=
  let row (j : Nat) : Exp := L .ci (savedE j)
  .not (savedE 16 ≐ #0) ⋏ .not (savedE 17 ≐ #0) ⋏ hintE #18 ≺ #(2 ^ 31) ⋏ hintE #21 ≺ #(2 ^ 31) ⋏ .not (row 16 ≐ #0) ⋏ .not (row 17 ≐ #0) ⋏ L .ct (row 16) ≐ hintE #18 ⋏ L .dw (L .cl (row 16)) ≐ #0 ⋏ L .ct (row 17) ≐ hintE #21 ⋏ L .dw (L .cl (row 17)) ≐ #0

def earlyGls : List Nat := [60, 61, 62, 63, 100]

/-- Local 20: the answer of the check. -/
def topP : Stmt :=
  tabsP tabU tabA tabB ;; when (.not (&0 ≐ #0)) (
    saveP 0 setEnts ;; litP 0 natPlaces natC ;; idsP ctorPlaces ;; .call 20 .native ([]) ;; .call 23 .again ([]) ;; when (.not (&20 ≐ #0)) setP)

theorem saveP_ok {Q : Mem → Loc → Prop} : ∀ (es : List Nat) (j : Nat) {m : Mem}, j + es.length ≤ 33 → (∀ e ∈ es, e < 2 ^ 14) →
    (∀ m', (∀ c, c ≠ .na → ∀ i, rd m' c i = rd m c i) → (∀ i < 2 ^ 32, i < 2 ^ 31 + j ∨ 2 ^ 31 + j + es.length ≤ i → rd m' .na i = rd m .na i) →
      (∀ k (h : k < es.length), rd m' .na (2 ^ 31 + (j + k)) = if hintOf m es[k] ≤ lastName m then hintOf m es[k] else 0) → Q m' l) →
    wp P (fun _ => True) n (saveP j es) Q m l
  | [], j, m, _, _, hQ => wp_skip (hQ m (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun k h => absurd h (Nat.not_lt_zero _))
  | e :: es, j, m, hj, he, hQ => by
    rw [List.length_cons] at hj
    have h0 := he e (.head _)
    have ev : (hintE #e).eval m l = hintOf m e := by
      show rd m .st ((hintBase + e) % 2 ^ 64) = _; rw [rd_wrap]
    have next : ∀ v, v = (if hintOf m e ≤ lastName m then hintOf m e else 0) → wp P (fun _ => True) n (saveP (j + 1) es) Q (wr m .na (2 ^ 31 + j) v) l := fun v hv => by
      have hs : v < 2 ^ 32 := by have := rd_lt m .st (hintBase + e); subst hv; split <;> [exact this; decide]
      have s1 : rd (wr m .na (2 ^ 31 + j) v) .na (2 ^ 31 + j) = v := (rd_wr_same ..).trans (Nat.mod_eq_of_lt hs)
      have col : ∀ c, c ≠ .na → ∀ i, rd (wr m .na (2 ^ 31 + j) v) c i = rd m c i := fun c hc i => rd_wr_col hc ..
      generalize hm : wr m .na (2 ^ 31 + j) v = m₁ at s1 col ⊢
      have hh : ∀ i, hintOf m₁ i = hintOf m i := fun i => col .st (by decide) _
      have hl : lastName m₁ = lastName m := col .gl (by decide) _
      refine saveP_ok es (j + 1) (by omega) (fun e h => he e (.tail _ h)) fun m' a1 a2 a3 => hQ m' (fun c hc i => (a1 c hc i).trans (col c hc i))
        (fun i hi h => ?_) fun k hk => ?_
      · rw [List.length_cons] at h
        rw [a2 i hi (by omega), ← hm]; exact rd_wr_ne _ _ _ (by omega)
      · match k, hk with
        | 0, _ => exact ((a2 _ (by omega) (.inl (by omega))).trans s1).trans hv
        | k + 1, hk =>
          have := a3 k (Nat.lt_of_succ_lt_succ hk)
          rw [hh, hl, show j + 1 + k = j + (k + 1) by omega] at this
          exact this
    refine wp_seq (wp_ite (fun g => wp_store (next _ ?_)) fun g => wp_store (next _ ?_))
    · have g : rd m .gl 144 < (hintE #e).eval m l := g
      rw [ev] at g; exact (ite_eq_right (Nat.not_le_of_lt g)).symm
    · have g : ¬ rd m .gl 144 < (hintE #e).eval m l := g
      rw [ev] at g; exact ev.trans (ite_eq_left (Nat.le_of_not_lt g)).symm

def Ghost.nums (G : Ghost) (ρ : Nat → Nat) : Ghost :=
  { G with leaf := fun k a b => if k = 13 ∧ a = 0 ∧ b < 3 then some (Tree.num (ρ b)) else G.leaf k a b }

theorem Inv.withNums [Tabs C.B] {G : Ghost} (h : Inv m G C.B) (h0 : ∀ a b, G.leaf 13 a b = none) (ρ : Nat → Nat) : Inv m (G.nums ρ) C.B := by
  have other : ∀ k, k ≠ 13 → (G.nums ρ).leaf k = G.leaf k := fun k hk => by
    funext a b; exact ite_eq_right fun h => hk h.1
  have le : G.Le (G.nums ρ) := ⟨id, rfl, id, fun {k i j x} h => by
    rw [other k (by rintro rfl; rw [h0] at h; cases h)]; exact h, id, id, id⟩
  have K : Grow m G m (G.nums ρ) := ⟨le, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  have S : G.Same (G.nums ρ) := ⟨rfl, rfl, rfl, rfl, other 1 (by decide)⟩
  have c : Core m (G.nums ρ) C.B := h.toCore.step' K S (fun a n t e => .inl (by rwa [other 2 (by decide)] at e))
    (fun v hv => (h.digs v hv).keep hv K (fun k hk => by rwa [other 2 (by decide)] at hk) rfl fun _ _ _ => rfl) h.proofs rfl (fun _ => .inl)
    (fun _ _ => .inl) ⟨Nat.le_refl _, h.ser⟩ rfl (fun _ _ _ => rfl) (fun _ => .inl fun _ _ => rfl) (fun _ h => .inl ⟨h, rfl⟩)
    (fun _ => .inl fun _ _ => rfl) (.inl fun _ _ _ => rfl) h.nav h.nv h.vsp
  exact ⟨c, Tabs.keep h.toCore c K rfl S ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => .inl ⟨h, rfl⟩⟩ ⟨Nat.le_refl _, fun _ _ => .inl⟩ h.tabs⟩

theorem meanAt_append {xs ys : List Ent} {a : Nat} (h : a < xs.length) : meanAt (xs ++ ys) a = meanAt xs a := by
  rw [meanAt_eq (by rw [List.length_append]; omega), meanAt_eq h, List.getElem_append_left h, List.take_append_of_le_length (Nat.le_of_lt h)]

set_option maxRecDepth 20000 in
theorem ents_length : tabU.ents.length = 1072 := by rfl

set_option maxRecDepth 20000 in
theorem mean_nat : meanAt tabU.ents 18 = .tree (.const `Nat ([])) := by rfl
set_option maxRecDepth 20000 in
theorem mean_succ : meanAt tabU.ents 21 = .tree (.pi (.const `Nat ([])) (.const `Nat ([]))) := by rfl

set_option maxRecDepth 20000 in
theorem setEnts_lt : ∀ e ∈ setEnts, e < 1072 := by decide

section
variable {A : Tab} (H : HintsOk Φ V m σ (tabU.append A).ents)
include H

set_option maxRecDepth 20000 in
theorem hint_id {a : Nat} (h : a < 1072) (hs : hintOf m a < 2 ^ 31) : IdOf m σ (hintOf m a) (meanAt tabU.ents a) := by
  have h' : a < tabU.ents.length := ents_length ▸ h
  have := (H.ids a (by show a < (tabU.ents ++ A.ents).length; rw [List.length_append]; omega)).id fun e => by rw [e] at hs; exact absurd hs (by decide)
  rwa [show (tabU.append A).ents = tabU.ents ++ A.ents from rfl, meanAt_append h'] at this

set_option maxRecDepth 20000 in
theorem set_name {j : Nat} (h : j < 33) (hs : hintOf m (setEnts[j]'h) < 2 ^ 31) : nameOf m (hintOf m (setEnts[j]'h)) = setName j := by
  have a := hint_id H (a := setEnts[j]'h) (setEnts_lt _ (List.getElem_mem _)) hs
  have e : meanAt tabU.ents (setEnts[j]'h) = .name (setName j) := by
    have := congrArg (·[j]?) setEnts_mean
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < setEnts.length from h), List.getElem?_eq_getElem (show j < setNames.length from h),
      Option.map_some, Option.some.injEq] at this
    refine Eq.trans this (congrArg _ ?_)
    unfold setName; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < setNames.length from h)]; rfl
  rw [e] at a; exact a.2

end

structure Early (C : Fixed Φ) (m : Mem) : Prop where
  op : ∀ a ≤ lastName m, rd m .na a = 0
  zero : ∀ i ∈ claimGls, 70 ≤ i → i < 100 → rd m .gl i = 0
  fixed : ∀ i (h : i < 4), rd m .gl (60 + i) ≠ 0 → rd m .gl (60 + i) ≤ lastName m ∧ nameOf m (rd m .gl (60 + i)) = fixedNames[i]
  lit : ∀ k < 3, LitClaim C m k

theorem Early.claims (h : Early C m) : Claims C m ∧ One m :=
  have z : ∀ i < 9, rd m .gl (70 + i) = 0 := fun i hi => h.zero _ ((by decide : ∀ i < 9, 70 + i ∈ claimGls) i hi) (by omega) (by omega)
  ⟨⟨fun a ha o hv => by rw [h.op a ha] at hv; omega, h.fixed, h.lit, fun i hi h => absurd (z i hi) h⟩, fun i hi _ h => absurd (z i hi) h⟩

structure Ready (o : Origin C) (pn : Nat → Name) (M : Mem) : Prop where
  rest : Rest C M
  cells : OfFile M
  sure : Sure M
  terms : TermsAt M
  small : lastName M < 2 ^ 31
  home : ∀ a ≤ lastName M, rd M .ci a ≠ 0 → Φ.home (nameOf M a) ∈ Φ.safe ∧ C.rank (Φ.home (nameOf M a)) ≤ rd M .ci a ∧
    (C.out (Φ.home (nameOf M a)) = true ↔ rd M .co (rd M .ci a) ≠ 0)
  type : ∀ a ≤ lastName M, rd M .ci a ≠ 0 →
    Φ.typeOf (nameOf M a) = some (namesAt o.nm M (rd M .cl (rd M .ci a)), treeOf M (rd M .ct (rd M .ci a)))
  names : NamesOk Φ (Away C.B) M
  ops : ∀ a ≤ lastName M, rd M .na a = 0
  claims : ∀ i ∈ claimGls, rd M .gl i = 0
  start : ∀ m, (∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m c i = rd M c i) → (∀ i < 2 ^ 32, i ∉ earlyGls → rd m .gl i = rd M .gl i) → Early C m → @Inv Φ m (startGhost o.nm pn m) C.B (full o pn)

theorem LitClaim.zero {k : Nat} (h : litRow m k = 0) : LitClaim C m k := fun h' => absurd (by rw [h]) h'

theorem names_nil {nm : Nat → Name} {q : Nat} (h : rd m .dw q = 0) : namesAt nm m q = [] := by
  show (List.range (rd m .dw q)).map _ = _
  rw [h]; rfl

set_option maxRecDepth 20000 in
theorem natC_ok {A : Tab} {nm : Nat → Name} (K : Known C I m) (H : HintsOk Φ V m σ (tabU.append A).ents)
    (T : ∀ a ≤ lastName m, rd m .ci a ≠ 0 → Φ.typeOf (nameOf m a) = some (namesAt nm m (rd m .cl (rd m .ci a)), treeOf m (rd m .ct (rd m .ci a))))
    (h : natC.holds m l) (t : Literal) (ht : t.kind = 0) : LitTyped C.B t := by
  have ev : ∀ j, (L .ci (savedE j)).eval m l = rd m .ci (rd m .na (2 ^ 31 + j)) := fun _ => rfl
  obtain ⟨x0, y0, x1, y1, a0, b0, a1, a2, b1, b2⟩ := h
  have hint : ∀ e, (hintE #e).eval m l = hintOf m e := fun e => by show rd m .st ((hintBase + e) % 2 ^ 64) = _; rw [rd_wrap]
  have x1 : (hintE #18).eval m l < 2 ^ 31 := x1
  have y1 : (hintE #21).eval m l < 2 ^ 31 := y1
  rw [hint] at x1 y1
  have a0 : ¬ rd m .ci (rd m .na (2 ^ 31 + 16)) = 0 := a0
  have b0 : ¬ rd m .ci (rd m .na (2 ^ 31 + 17)) = 0 := b0
  have a1 : rd m .ct (rd m .ci (rd m .na (2 ^ 31 + 16))) = (hintE #18).eval m l := a1
  have b1 : rd m .ct (rd m .ci (rd m .na (2 ^ 31 + 17))) = (hintE #21).eval m l := b1
  have a2 : rd m .dw (rd m .cl (rd m .ci (rd m .na (2 ^ 31 + 16)))) = 0 := a2
  have b2 : rd m .dw (rd m .cl (rd m .ci (rd m .na (2 ^ 31 + 17)))) = 0 := b2
  obtain ⟨s1, s2⟩ := K.saved 16 (by decide)
  obtain ⟨u1, u2⟩ := K.saved 17 (by decide)
  obtain ⟨s2, s3⟩ := s2 (s1 ▸ x0)
  obtain ⟨u2, u3⟩ := u2 (u1 ▸ y0)
  rw [s1, hint] at a1; rw [s1] at a0 a2; rw [u1, hint] at b1; rw [u1] at b0 b2
  have i1 := hint_id H (a := 18) (by decide) x1
  have i2 := hint_id H (a := 21) (by decide) y1
  rw [mean_nat] at i1; rw [mean_succ] at i2
  have t1 := T _ s2 a0
  have t2 := T _ u2 b0
  rw [a1, s3, i1.2.2] at t1; rw [b1, u3, i2.2.2] at t2
  have n1 : namesAt nm m (rd m .cl (rd m .ci (I 16))) = [] := names_nil a2
  have n2 : namesAt nm m (rd m .cl (rd m .ci (I 17))) = [] := names_nil b2
  rw [n1] at t1; rw [n2] at t2
  have z := C.typed `Nat.zero ([]) _ ([]) t1 rfl
  have s := C.typed `Nat.succ ([]) _ ([]) t2 rfl
  cases t with
  | nat k => exact Typed.litTyped (nat_typed C.lawful z s k)
  | str s => cases ht
  | bytes b => cases ht

structure Still (m m' : Mem) : Prop where
  col : ∀ c ∈ [Col.na, .nm, .nb, .ci, .co], ∀ i, rd m' c i = rd m c i
  gl : ∀ i ∈ 144 :: claimGls, rd m' .gl i = rd m .gl i

theorem Still.of (h : Apart fileCols fileGls m m') : Still m m' :=
  ⟨fun c hc => h.1 c (by revert c; decide) (by rintro rfl; revert hc; decide), fun i hi => h.2 i ((by decide +kernel : ∀ i ∈ 144 :: claimGls, i ∈ fileGls) i hi)
    ((by decide : ∀ i ∈ 144 :: claimGls, i < 2 ^ 32) i hi)⟩

theorem Still.name (h : Still m m') (i : Nat) : nameOf m' i = nameOf m i := sameName (h.col .nm (by decide)) (h.col .nb (by decide)) i

theorem runs_both {f : Fn} {as : List Nat} {Q Q' : Mem → Nat → Prop} (h : Runs P n f as m Q) (h' : Runs P n f as m Q') :
    Runs P n f as m fun m r => Q m r ∧ Q' m r := by
  unfold Runs wp at *; split at h <;> simp_all

theorem runs_apart {S : List Fn} {f : Fn} {as : List Nat} (hS : Spares P S fileCols fileGls) (hf : f ∈ S) :
    Runs P n f as m fun m' _ => Apart fileCols fileGls m m' := by
  have := spares_fn hS hf (n := n) (m := m) (l := args as)
  unfold Runs wp; split <;> rename_i e <;> rw [e] at this <;> first | exact this _ rfl | trivial

theorem runs_sure {S : List Fn} {f : Fn} {as : List Nat} (hS : AllSure P S givers) (hf : f ∈ S) (h : Sure m) : Runs P n f as m fun m' _ => Sure m' := by
  have := sure_exec hS givers_sure n _ (hS f hf).1 (hS f hf).2 m (args as) h
  unfold Runs wp; split <;> rename_i e <;> rw [e] at this <;> first | exact this _ rfl | trivial

theorem again_runs {as : List Nat} (G : Ghost) (hA : P .again = againP) (hP : P .reset = resetP) (S : Sure m) (F : OfFile m)
    (marks : ∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark C.B C.rank C.out c (C.pf c)) :
    Runs P n .again as m fun m' _ => Rest C m' ∧ Anew m' := by
  unfold Runs; rw [hA]; exact again_rest G hP S F marks

theorem OfFile.move (h : OfFile m) (c : ∀ c ∈ ([.rl, .dw, .ci] : List Col), ∀ i, rd m' c i = rd m c i) (g : ∀ i ∈ [35, 144, 145], rd m' .gl i = rd m .gl i) : OfFile m' where
  levels := by
    have := h.levels
    unfold Levels.FileOk at this ⊢
    simpa only [Levels.nfile, g 35 (by decide), c .rl (by decide)] using this
  none := (c .dw (by decide) 0).trans h.none
  rows := g 145 (by decide) ▸ h.rows
  name := by simpa only [lastName, g 144 (by decide), g 145 (by decide), c .ci (by decide)] using h.name

theorem OfFile.apart (h : OfFile m) (a : Apart fileCols fileGls m m') : OfFile m' :=
  h.move (fun c hc => a.1 c (by revert c; decide) (by rintro rfl; revert hc; decide)) fun i hi => a.2 i ((by decide +kernel : ∀ i ∈ [35, 144, 145], i ∈ fileGls) i hi)
    ((by decide : ∀ i ∈ [35, 144, 145], i < 2 ^ 32) i hi)

theorem Sure.move (h : Sure m) (c : ∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m' c i = rd m c i) (g : ∀ i ∈ [2, 4, 5, 64, 99], rd m' .gl i = rd m .gl i) : Sure m' := by
  have s : ser m' = ser m := g 2 (by decide)
  have n : ∀ c ∈ numCols ++ levTables.map (·.1), ∀ i, rd m' c i = rd m c i := fun d hd => c d (by revert d; decide) (by revert d; decide) (by revert d; decide)
  exact h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g 4 (by decide)]; exact h.first) (fun d hd i => .inl (n d (List.mem_append_left _ hd) i))
    (fun i hi => .inl (by rcases hi with rfl | rfl <;> exact g _ (by decide))) (g 5 (by decide)) fun p hp i _ => n _ (List.mem_append_right _ (List.mem_map_of_mem hp)) i

theorem Known.still (K : Known C I M) (h : Cells C I M m) (S : Still m m') : Known C I m' := by
  have hl : lastName m' = lastName M := (S.gl 144 (by decide)).trans (h.gl 144 (by decide) (by decide))
  have hn : ∀ i, nameOf m' i = nameOf M i := fun i =>
    (S.name i).trans (sameName (h.col .nm (by decide) (by decide)) (h.col .nb (by decide) (by decide)) i)
  exact {
    small := hl ▸ K.small
    saved := fun j hj => by
      rw [hl, hn, S.col .na (by decide)]
      exact ⟨h.saved K hj, (K.saved j hj).2⟩
    home := fun a ha => by
      rw [hn, S.col .ci (by decide), S.col .co (by decide), h.col .ci (by decide) (by decide), h.col .co (by decide) (by decide)]
      exact K.home a (hl ▸ ha) }

theorem Cells.still (h : Cells C I M m) (S : Still m m') : Cells C I m' m' where
  col _ _ _ _ := rfl
  high _ _ _ := rfl
  gl _ _ _ := rfl
  op a ha := by
    rw [S.col .na (by decide)]
    exact h.op a (by rwa [show lastName m' = lastName M from (S.gl 144 (by decide)).trans (h.gl 144 (by decide) (by decide))] at ha)
  ids k j hk := by rw [S.gl k (.tail _ (idPlaces_range _ hk).2.2.1)]; exact h.ids k j hk
  lit k hk := (h.lit k hk).congr (S.gl _ (.tail _ ((by decide : ∀ k < 3, 100 + k ∈ claimGls) k hk)))

theorem Ready.off {o : Origin C} (R : Ready o pn M) (h1 : ∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m c i = rd M c i)
    (h2 : ∀ a ≤ lastName M, rd m .na a = 0) (h3 : ∀ i < 2 ^ 32, rd m .gl i = rd M .gl i) : Rest C m ∧ Claims C m ∧ One m := by
  have z : ∀ i ∈ claimGls, rd m .gl i = 0 := fun i hi => (h3 i ((by decide : ∀ i ∈ claimGls, i < 2 ^ 32) i hi)).trans (R.claims i hi)
  refine ⟨R.rest.other (fun c _ a b d => h1 c d b a) (fun i a _ => h3 i a)
    fun a => .inl (by rw [h1 .pr (by decide) (by decide) (by decide), h1 .ci (by decide) (by decide) (by decide)]),
    Early.claims ⟨fun a ha => h2 a ?_, fun i hi _ _ => z i hi, fun i hi h => ?_, fun k hk => .zero ?_⟩⟩
  · exact Nat.le_trans ha (Nat.le_of_eq (h3 144 (by decide)))
  · exact absurd (z _ ((by decide : ∀ i < 4, 60 + i ∈ claimGls) i hi)) h
  · exact z _ ((by decide : ∀ k < 3, 100 + k ∈ claimGls) k hk)

def Stmt.noEnd : Stmt → Bool
  | refuse | call .. => false
  | seq s t | ite _ s t => s.noEnd && t.noEnd
  | loop _ s => s.noEnd
  | _ => true

theorem noEnd_exec (n : Nat) (s : Stmt) (h : s.noEnd = true) (m : Mem) (l : Loc) (m' : Mem) : s.exec P n m l ≠ .stop m' := by
  induction n generalizing s m l with
  | zero => simp [Stmt.exec]
  | succ n ih =>
    induction s generalizing m l with
    | refuse | call => cases h
    | skip | set | store => simp [Stmt.exec, Stmt.step]
    | seq s t hs ht =>
      simp only [Stmt.noEnd, Bool.and_eq_true] at h
      have hs := hs h.1 m l
      simp only [Stmt.exec, Stmt.step] at hs ⊢
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ => exact ht h.2 m₁ l₁
      | stop m₁ => intro e'; cases e'; exact hs e
      | none => simp
    | ite c s t hs ht =>
      simp only [Stmt.noEnd, Bool.and_eq_true] at h
      simp only [Stmt.exec, Stmt.step]
      split
      · exact hs h.1 m l
      · exact ht h.2 m l
    | loop c s hs =>
      have hs := hs h m l
      simp only [Stmt.exec, Stmt.step] at hs ⊢
      split
      · cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ => exact ih (.loop c s) h m₁ l₁
        | stop m₁ => intro e'; cases e'; exact hs e
        | none => simp
      · simp

theorem wp_noEnd {I : Mem → Prop} {Q : Mem → Loc → Prop} {s : Stmt} (hs : s.noEnd = true) (h : wp P (fun _ => True) n s Q m l) : wp P I n s Q m l := by
  unfold wp at *
  split <;> rename_i e <;> rw [e] at h
  · exact h
  · exact absurd e (noEnd_exec n s hs m l _)
  · trivial

theorem call_ends {I : Mem → Prop} {Q : Mem → Loc → Prop} {x : Nat} {f : Fn} {R : Mem → Nat → Prop} (h : ∀ k < n, Runs P k f ([]) m R)
    (hs : ∀ k l, ∀ m' ∈ ((P f).exec P k m l).mem, I m') (hQ : ∀ m' r, R m' r → Q m' (set l x r)) : wp P I n (.call x f ([])) Q m l := by
  refine wp_call fun k hk => ?_
  have a := h k hk
  have b := hs k (args ([]))
  unfold Runs at a; unfold wp at a ⊢
  cases e : (P f).exec P k m (args ([])) with
  | go m' l' => rw [e] at a; rw [show (P f).exec P k m (args ((([]) : List Exp).map (·.eval m l))) = _ from e]; exact hQ _ _ a
  | stop m' => rw [e] at b; rw [show (P f).exec P k m (args ((([]) : List Exp).map (·.eval m l))) = _ from e]; exact b _ rfl
  | none => rw [show (P f).exec P k m (args ((([]) : List Exp).map (·.eval m l))) = _ from e]; trivial

theorem Early.still (h : Early C m) (S : Still m m') : Early C m' where
  op a ha := by rw [S.col .na (by decide)]; exact h.op a (Nat.le_trans ha (Nat.le_of_eq (S.gl 144 (by decide))))
  zero i hi h1 h2 := (S.gl i (.tail _ hi)).trans (h.zero i hi h1 h2)
  fixed i hi := by
    rw [S.gl _ (.tail _ ((by decide : ∀ i < 4, 60 + i ∈ claimGls) i hi)), S.name, show lastName m' = lastName m from S.gl 144 (by decide)]; exact h.fixed i hi
  lit k hk := (h.lit k hk).congr (S.gl _ (.tail _ ((by decide : ∀ k < 3, 100 + k ∈ claimGls) k hk)))

structure Idle (C : Fixed Φ) (m : Mem) : Prop extends Early C m where
  sure : Sure m
  file : OfFile m
  marks : ∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark C.B C.rank C.out c (C.pf c)

theorem Idle.same (h : Idle C m) (a : Apart fileCols fileGls m m') (b : Apart ([.cm]) ([]) m m') (c : Sure m') : Idle C m' :=
  have S := Still.of a
  { toEarly := h.toEarly.still S
    sure := c, file := h.file.apart a
    marks := fun r c hr hm => h.marks r c hr (by rwa [b.1 .cm (.head _) (by decide)] at hm) }

theorem Idle.stays {S : List Fn} (h : Idle C m) (hq : Spares P S fileCols fileGls) (hk : Spares P S ([.cm]) ([])) (ha : AllSure P S givers) {f : Fn} (hf : f ∈ S) (k : Nat) (l : Loc) :
    ∀ m' ∈ ((P f).exec P k m l).mem, Idle C m' := fun m' hm =>
  h.same (spares_fn hq hf m' hm) (spares_fn hk hf m' hm) (sure_exec ha givers_sure k _ (ha f hf).1 (ha f hf).2 m l h.sure m' hm)

theorem Idle.again (h : Idle C m) (hA : P .again = againP) (hP : P .reset = resetP) {S : List Fn} (hq : Spares P S fileCols fileGls) (hm : .again ∈ S) :
    Runs P n .again ([]) m fun m' _ => Rest C m' ∧ Claims C m' ∧ One m' := by
  refine wp_mono (runs_both (again_runs (startGhost (fun _ => .anonymous) (fun _ => .anonymous) m) hA hP h.sure h.file h.marks) (runs_apart hq hm)) fun m' _ ⟨⟨r, _⟩, a⟩ => ?_
  exact ⟨r, (h.toEarly.still (.of a)).claims⟩

set_option maxRecDepth 20000 in
theorem tabs_noEnd : (tabsP tabU tabA tabB).noEnd = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem topP_ends {Y : Fn → Stmt} {o : Origin C} (R : Ready o pn M) (hP : prog Y .native = nativeAll 16 (tabU.append tabA)) (hA : prog Y .again = againP)
    (H : @RecHost Φ o.nm C (full o pn)) (hc : ∀ k < n, @NativeCalls Φ o.nm C (full o pn) (prog Y) k)
    {S : List Fn} (hq : Spares (prog Y) S fileCols fileGls) (ha : AllSure (prog Y) S givers) (hk : Spares (prog Y) S ([.cm]) ([])) (hm : .native ∈ S ∧ .again ∈ S) :
    wp (prog Y) (Idle C) n topP (fun m' _ => Rest C m' ∧ Claims C m' ∧ One m') M l := by
  obtain ⟨isA, rsA, tA⟩ := tellsA
  obtain ⟨isB, rsB, tB⟩ := tellsB
  obtain ⟨g, hg⟩ := R.names.fresh
  refine wp_seq (wp_noEnd tabs_noEnd (tabs_ok R.names hg tA tB tabs_like R.terms fun V once is rs tV hV m₁ v₁ O₁ s₁ L₁ k₁ R₁ => ?_))
  have cl : ∀ i ∈ claimGls, i < 2 ^ 32 := by decide
  have off₁ := R.off (m := m₁) (fun c h _ _ => O₁ c h) (fun a ha => (O₁ .na (by decide) a).trans (R.ops a ha)) fun i _ => O₁ .gl (by decide) i
  refine wp_ite (fun q => ?_) fun _ => wp_skip off₁
  have R₁ := R₁ q
  refine wp_seq (wp_noEnd (by decide) (saveP_ok setEnts 0 (by decide) (by decide) fun m₂ a1 a2 a3 => ?_))
  have sm := R.small
  have l₁ : lastName m₁ = lastName M := O₁ .gl (by decide) _
  have l₂ : lastName m₂ = lastName M := (a1 .gl (by decide) _).trans l₁
  have c₂ : ∀ c, c ≠ .st → c ≠ .na → ∀ i, rd m₂ c i = rd M c i := fun c h h' i => (a1 c h' i).trans (O₁ c h i)
  have z₂ : ∀ a ≤ lastName M, rd m₂ .na a = 0 := fun a ha => ((a2 a (by omega) (.inl (by omega))).trans (O₁ .na (by decide) a)).trans (R.ops a ha)
  have N₁ : Near m₁ m₂ := ⟨fun c h _ => a1 c h, fun i _ _ => a1 .gl (by decide) i⟩
  obtain ⟨A, hA⟩ : ∃ A : Tab, V = tabU.append A := hV.elim (⟨_, ·⟩) (⟨_, ·⟩)
  subst hA
  have R₂ := N₁.hints R₁
  have n₂ : ∀ i, nameOf m₂ i = nameOf M i := sameName (c₂ .nm (by decide) (by decide)) (c₂ .nb (by decide) (by decide))
  have t₂ : ∀ t, treeOf m₂ t = treeOf M t := fun t => (N₁.tree t).trans (O₁.tree t)
  have K₂ : Known C (fun j => rd m₂ .na (2 ^ 31 + j)) m₂ := {
    small := l₂ ▸ sm
    saved := fun j hj => by
      have b1 := a3 j hj
      rw [Nat.zero_add] at b1
      refine ⟨rfl, fun h0 => ?_⟩
      show rd m₂ .na (2 ^ 31 + j) ≤ _ ∧ nameOf m₂ (rd m₂ .na (2 ^ 31 + j)) = _
      split at b1
      · next b2 =>
        rw [b1, l₂, ← l₁]
        exact ⟨b2, by rw [← N₁.hint]; exact set_name R₂ hj (by rw [N₁.hint]; exact Nat.lt_of_le_of_lt (l₁ ▸ b2) sm)⟩
      · exact absurd b1 h0
    home := fun a ha => by
      rw [n₂, c₂ .ci (by decide) (by decide), c₂ .co (by decide) (by decide)]; exact R.home a (l₂ ▸ ha) }
  have zg : ∀ i ∈ claimGls, rd m₂ .gl i = 0 := fun i hi => (c₂ .gl (by decide) (by decide) i).trans (R.claims i hi)
  have C₂ : Cells C (fun j => rd m₂ .na (2 ^ 31 + j)) m₂ m₂ := {
    col := fun _ _ _ _ => rfl, high := fun _ _ _ => rfl, gl := fun _ _ _ => rfl
    op := fun a ha => .inl (z₂ a (l₂ ▸ ha))
    ids := fun k j hk => .inl (zg k (idPlaces_range _ hk).2.2.1)
    lit := fun k hk => .zero (zg _ ((by decide : ∀ k < 3, 100 + k ∈ claimGls) k hk)) }
  refine wp_seq (wp_noEnd (by decide) (litP_ok K₂ (by decide) (by decide) rfl C₂ (fun l' _ hn => natC_ok K₂ R₂ (nm := o.nm) (fun a ha h0 => ?_) hn) fun m₀ v₃ C₀ d₀ _ => wp_seq (wp_noEnd (by decide) (idsP_ok K₂ ctorPlaces (fun _ h => List.mem_append_left _ h) C₀ fun m₃ C₃ e₃ => ?_))))
  · rw [c₂ .ci (by decide) (by decide)] at h0
    rw [n₂, t₂, c₂ .ct (by decide) (by decide), c₂ .ci (by decide) (by decide), c₂ .cl (by decide) (by decide), R.type a (l₂ ▸ ha) h0]
    simp only [Levels.names, c₂ .dw (by decide) (by decide)]
  have d₃ : ∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ∉ earlyGls → rd m₃ c i = rd m₂ c i := fun c i h =>
    (e₃ c i (h.imp_right fun h q => h (List.mem_append_left ([100]) q))).trans (d₀ c i (h.imp_right fun h q => h (q ▸ by decide)))
  have N₃ : Near m₂ m₃ := C₃.near
  have c₃ : ∀ c, c ≠ .gl → ∀ i, rd m₃ c i = rd m₂ c i := fun c h i => d₃ c i (.inl h)
  have c₀ : ∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m₃ c i = rd M c i := fun c h h' h'' i => (c₃ c h'' i).trans (c₂ c h h' i)
  have g₃ : ∀ i < 2 ^ 32, i ∉ earlyGls → rd m₃ .gl i = rd M .gl i := fun i h h' =>
    (d₃ .gl i (.inr (by rwa [Nat.mod_eq_of_lt h]))).trans (c₂ .gl (by decide) (by decide) i)
  have z₃ : ∀ a ≤ lastName M, rd m₃ .na a = 0 := fun a ha => (c₃ .na (by decide) a).trans (z₂ a ha)
  have l₃ : lastName m₃ = lastName M := g₃ 144 (by decide) (by decide)
  have R₃ := N₃.hints R₂
  have h13 : ∀ a b, (startGhost o.nm pn m₃).leaf 13 a b = none := fun a b => by simp [Ghost.now, cellGhost]
  let _ := full o pn
  have q₃ : Early C m₃ := ⟨fun a ha => z₃ a (l₃ ▸ ha), fun i hi h1 h2 => (g₃ i (cl i hi) ((by decide : ∀ i ∈ claimGls, 70 ≤ i → i < 100 → i ∉ earlyGls) i hi h1 h2)).trans
    (R.claims i hi), C₃.fixed K₂, C₃.lit⟩
  have I₃ : Inv m₃ (startGhost o.nm pn m₃) C.B := R.start m₃ c₀ g₃ q₃
  have u₃ : Sure m₃ := R.sure.move c₀ fun i hi => g₃ i (by revert i; decide) (by revert i; decide)
  have o₃ : OfFile m₃ := R.cells.move (fun c hc => c₀ c (by revert c; decide) (by revert c; decide) (by revert c; decide)) fun i hi => g₃ i (by revert i; decide) (by revert i; decide)
  have tm₃ : ∀ c, c < 2 ^ 30 → Wf m₃ c → (startGhost o.nm pn m₃).term c = some (treeOf m₃ c) := fun c h w => term_some.mpr ⟨by omega, w, rfl⟩
  have i₃ : Idle C m₃ := ⟨q₃, u₃, o₃, fun r c hr hx =>
    R.rest.marks r c hr (by rwa [c₀ .cm (by decide) (by decide) (by decide)] at hx)⟩
  refine wp_seq (call_ends (fun k hk => runs_both (runs_both (native_run (g := g) (fun _ => full o pn) (fun _ => forms_full) (fun _ => kin_full) (fun _ => H) hP tV ?_ ?_ R₃ ?_
    (fun _ k' hk' => hc k' (Nat.lt_trans hk' hk)) fun ρ => ⟨_, I₃.withNums h13 ρ, fun j hj => ite_eq_left ⟨rfl, rfl, hj⟩, tm₃⟩) (runs_apart hq hm.1)) (runs_sure ha hm.1 u₃)) (i₃.stays hq hk ha hm.1) fun m₄ x ⟨⟨⟨a₄, _, _, y₄⟩, S₄⟩, u₄⟩ => ?_)
  · rcases hV with h | h
    · rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h]; exact tabs_like
  · have st : ∀ i, rd m₃ .st i = rd m₁ .st i := fun i => (c₃ .st (by decide) i).trans (a1 .st (by decide) i)
    have at_ : ∀ {b ws}, TabAt m₁ b ws → TabAt m₃ b ws := fun t k hk => (st _).trans (t k hk)
    exact ⟨at_ L₁.ents, at_ L₁.bytes, at_ L₁.pairs, at_ L₁.items, at_ L₁.rows, at_ L₁.conds⟩
  · refine funext fun k => ?_
    unfold holeAt
    rw [c₃ .st (by decide), a1 .st (by decide), N₃.tree, N₁.tree]
  obtain ⟨G₄, I₄, W₄⟩ := a₄ (fun _ => 0) _ (I₃.withNums h13 _) (fun j hj => ite_eq_left ⟨rfl, rfl, hj⟩) tm₃
  have i₄ : Idle C m₄ := ⟨q₃.still (.of S₄), u₄, o₃.apart S₄, I₄.tabs.1⟩
  refine wp_seq (call_ends (fun k _ => runs_both (again_runs G₄ hA rfl u₄ (o₃.apart S₄) I₄.tabs.1) (runs_apart hq hm.2)) (i₄.stays hq hk ha hm.2) fun m₅ _ ⟨⟨rest₅, new₅⟩, S₅⟩ => ?_)
  have S₅ := Still.of (S₄.trans S₅)
  have C₅ := C₃.still S₅
  refine wp_ite (fun q => ?_) fun _ => wp_skip ⟨rest₅, (q₃.still S₅).claims⟩
  · refine wp_noEnd (by decide) <| wp_mono (setP_ok (K₂.still C₃ S₅) C.laws (y₄ q) C₅ ⟨new₅.one.1, new₅.one.2.1, by rw [new₅.one.2.2, Levels.lev, Levels.tr_zero]⟩)
      fun m' _ ⟨s, c⟩ => ⟨rest₅.other (fun c _ a b _ => s.col c b a) (fun i h h' => s.gl i h fun q => h' (List.mem_append_right _ q)) fun a => .inl (by rw [s.col .pr (by decide) (by decide), s.col .ci (by decide) (by decide)]), c⟩

theorem topped {Y : Fn → Stmt} {o : Origin C} (R : Ready o pn M) (hP : prog Y .native = nativeAll 16 (tabU.append tabA)) (hA : prog Y .again = againP)
    (H : @RecHost Φ o.nm C (full o pn)) (hc : ∀ k, @NativeCalls Φ o.nm C (full o pn) (prog Y) k)
    {S : List Fn} (hq : Spares (prog Y) S fileCols fileGls) (ha : AllSure (prog Y) S givers) (hk : Spares (prog Y) S ([.cm]) ([])) (hm : .native ∈ S ∧ .again ∈ S)
    (h : (∃ n l', topP.exec (prog Y) n M l = .go m' l') ∨
      ∃ m₁ n k l', topP.exec (prog Y) n M l = .stop m₁ ∧ (prog Y .again).exec (prog Y) k m₁ (args ([])) = .go m' l') :
    Rest C m' ∧ Claims C m' ∧ One m' := by
  have t := fun n => topP_ends (n := n) (l := l) R hP hA H (fun k _ => hc k) hq ha hk hm
  rcases h with ⟨n, l', e⟩ | ⟨m₁, n, k, l', e, e'⟩
  · have := t n; unfold wp at this; rw [e] at this; exact this
  · have i := t n; unfold wp at i; rw [e] at i
    have := i.again (n := k) hA rfl hq hm.2
    unfold Runs wp at this; rw [e'] at this; exact this

end Soulgem.R
