module

public import Soulgem.Checker.Blocks.BlkLink
public import Soulgem.Theory.Gate.Own

/-! Cell 2 of recursor `x` is its row. Recursors are named as the kernel names them: `T.rec` for type `x`, then
`T.rec_1`, `T.rec_2`, ... of the first type. -/

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {M : Mem} {f : File}

def recRow (b : Nat → Nat) (c x : Nat) : Nat := b (c + 16 * x + 2)

structure RecsAt (b : Nat → Nat) (M : Mem) (r : RawBlock) (N c : Nat) : Prop where
  recs : r.recs = (List.range N).map fun x => recOf M (recRow b c x)
  count : N = r.types.length + r.nnested
  names : r.recs.map (·.name) = recNames (r.types.map (·.name)) r.nnested
  wf : ∀ x < N, RecWf M (recRow b c x)

theorem text_eq {o n : Nat} {s : String} (h : (List.range n).map (fun i => rd M .nb (o + i)) = GateR.spell s) : textOf M o n = s := by
  have e : bytesOf M o n = s.toByteArray.data.toList := by
    have := congrArg (List.map UInt8.ofNat) h
    simpa [bytesOf, GateR.spell, List.map_map, Function.comp_def] using this
  have e' : (⟨(bytesOf M o n).toArray⟩ : ByteArray) = s.toByteArray := by rw [e]
  rw [textOf, e']
  unfold String.fromUTF8?
  split
  · rfl
  · next h => exact absurd s.isValidUTF8 h

theorem name_str {w : Nat → Tree} {ds : List Decl} (h : Stores M w ds) {a : Nat} (ha : a ≤ lastName M) (h1 : rd M .nm (4 * a) = 1) :
    nameOf M a = .str (nameOf M (rd M .nm (4 * a + 1))) (textOf M (rd M .nm (4 * a + 2)) (rd M .nm (4 * a + 3))) := by
  have h0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · have := h.anonymous
      rw [nameOf] at this
      simp only [h1, ite_true] at this
      cases this
    · exact h0
  have := (h.names a h0 ha).1
  rw [nameOf]
  simp only [h1, this, ite_true]

theorem recNames_eq (l : List Name) (k : Nat) : recNames l k = (List.range (l.length + k)).map fun x =>
    if x < l.length then ((l[x]?).getD .anonymous).str "rec" else (l.headD .anonymous).str s!"rec_{x - l.length + 1}" := by
  refine List.ext_getElem (by simp [recNames]) fun x h1 h2 => ?_
  simp only [recNames, List.getElem_append, List.getElem_map, List.getElem_range, List.length_map]
  split
  · next h => simp [List.getElem?_eq_getElem h]
  · rfl

theorem filterMap_all {α β : Type} {g : α → Option β} {a : α → β} : ∀ {l : List α}, (∀ x ∈ l, g x = some (a x)) → l.filterMap g = l.map a
  | [], _ => rfl
  | x :: l, h => by rw [List.filterMap_cons, h x (.head _), List.map_cons, filterMap_all fun y hy => h y (.tail _ hy)]

def nmE (a : Exp) (k : Nat) : Exp := L .nm (.shl 2 a ⊞ #k)

def digitsP (x : Nat) (o n v : Exp) : Stmt :=
  x ≔ #0 ;; x + 1 ≔ #4 ;; .loop (&(x + 1) ≺ n) (x + 2 ≔ L .nb (o ⊞ &(x + 1)) ;;
    need (.not (&(x + 2) ≺ #48) ⋏ &(x + 2) ≺ #58 ⋏ .not (&x ≐ #0 ⋏ &(x + 2) ≐ #48)) ;;
    x ≔ .mul (#10) (&x) ⊞ (&(x + 2) ⊟ #48) ;; x + 1 ≔ &(x + 1) ⊞ #1) ;;
  need (&x ≐ v)

def recsP (x : Nat) (n p N c : Exp) : Stmt :=
  x ≔ L .bs (p ⊞ #11) ;; need (N ≐ n ⊞ gcE (&x) 7) ;;
  forP (x + 1) N (x + 2 ≔ L .bs (c ⊞ .shl 4 (&(x + 1)) ⊞ #2) ;; x + 3 ≔ gcE (&(x + 2)) 0 ;; x + 4 ≔ nmE (&(x + 3)) 2 ;; x + 5 ≔ nmE (&(x + 3)) 3 ;;
    need (&(x + 2) ≺ C 145 ⋏ gcE (&(x + 2)) 1 ≐ #4 ⋏ .low 1 (gcE (&(x + 2)) 10) ≐ #0 ⋏ nmE (&(x + 3)) 0 ≐ #1 ⋏
      L .nb (&(x + 4)) ≐ #114 ⋏ L .nb (&(x + 4) ⊞ #1) ≐ #101 ⋏ L .nb (&(x + 4) ⊞ #2) ≐ #99) ;;
    .ite (&(x + 1) ≺ n) (need (&(x + 5) ≐ #3 ⋏ nmE (&(x + 3)) 1 ≐ gcE (L .bs (p ⊞ .shl 4 (&(x + 1)) ⊞ #11)) 0))
      (need (nmE (&(x + 3)) 1 ≐ gcE (&x) 0 ⋏ L .nb (&(x + 4) ⊞ #3) ≐ #95 ⋏ #4 ≺ &(x + 5) ⋏ &(x + 5) ≺ #15) ;;
        digitsP (x + 6) (&(x + 4)) (&(x + 5)) (&(x + 1) ⊞ #1 ⊟ n)))

theorem nmE_eval {m : Mem} {l : Loc} (a : Exp) (k : Nat) : (nmE a k).eval m l = rd m .nm (4 * a.eval m l + k) := by
  simp only [nmE, Exp.eval]; exact GateR.rd_congr _ (by omega)

variable {P : Fn → Stmt} {m : Mem} {l : Loc} {k : Nat} {b : Nat → Nat}

theorem digits_step {v d : Nat} (hd : 48 ≤ d) (hd' : d < 58) (h : 0 < v) :
    (Nat.toDigits 10 (10 * v + (d - 48))).map (·.toNat) = (Nat.toDigits 10 v).map (·.toNat) ++ [d] := by
  rw [Nat.toDigits_of_base_le (by omega) (by omega), show (10 * v + (d - 48)) / 10 = v by omega, show (10 * v + (d - 48)) % 10 = d - 48 by omega,
    List.map_append, List.map_singleton, GateW.digitChar_toNat _ (by omega), show d - 48 + 48 = d by omega]

theorem digitsP_ok {x : Nat} {oe ne ve : Exp} {o n v : Nat} (ho : ∀ l', Below x l l' → oe.eval m l' = o) (hn : ∀ l', Below x l l' → ne.eval m l' = n)
    (hv : ∀ l', Below x l l' → ve.eval m l' = v) (h4 : 4 < n) (h15 : n < 15) :
    Shows P m x (digitsP x oe ne ve) l ((List.range (n - 4)).map (fun i => rd m .nb (o + (4 + i))) = (Nat.toDigits 10 v).map (·.toNat)) := by
  refine fun fuel => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ Below x l l' ∧ 4 ≤ l' (x + 1) ∧ l' (x + 1) ≤ n ∧
    l' x < 10 ^ (l' (x + 1) - 4) ∧ (l' (x + 1) = 4 ∧ l' x = 0 ∨ 4 < l' (x + 1) ∧ 0 < l' x ∧
      (List.range (l' (x + 1) - 4)).map (fun i => rd m .nb (o + (4 + i))) = (Nat.toDigits 10 (l' x)).map (·.toNat))) ?_ ?_ ?_)))))
  · refine ⟨rfl, Below.trans (.set (Nat.le_refl _)) (.set (by omega)), ?_, ?_, ?_, .inl ⟨?_, ?_⟩⟩ <;> simp [R.set, Exp.eval]; omega
  · rintro fuel' - m₁ l' ⟨rfl, L, h1, h2, h3, h5⟩ hc
    have hc : l' (x + 1) < ne.eval _ l' := hc
    rw [hn l' L] at hc
    refine wp_seq (wp_set (wp_seq (wp_need ?_)))
    have L1 : Below x l (set l' (x + 2) ((Exp.load Col.nb (oe ⊞ &(x + 1))).eval m₁ l')) := L.trans (.set (by omega))
    rintro ⟨g1, g2, g3⟩
    have ev : (Exp.load Col.nb (oe ⊞ &(x + 1))).eval m₁ l' = rd m₁ .nb (o + (4 + (l' (x + 1) - 4))) := by
      simp only [Exp.eval, ho l' L]; exact GateR.rd_congr _ (by omega)
    rw [ev] at g1 g2 g3 ⊢
    generalize hd : rd m₁ .nb (o + (4 + (l' (x + 1) - 4))) = d at g1 g2 g3 ⊢
    simp only [Cnd.holds, Exp.eval, R.set, ite_true, show x ≠ x + 2 by omega, ite_false] at g1 g2 g3
    have hp : (10 : Nat) ^ (l' (x + 1) - 4) ≤ 10 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    refine wp_seq (wp_set (wp_set ?_))
    have e1 : (10 * l' x % 2 ^ 64 + (d + 2 ^ 64 - 48) % 2 ^ 64) % 2 ^ 64 = 10 * l' x + (d - 48) := by omega
    have e2 : l' (x + 1) + 1 - 4 = l' (x + 1) - 4 + 1 := by omega
    refine ⟨rfl, L.trans (Below.trans (.set (by omega)) (Below.trans (.set (Nat.le_refl _)) (.set (by omega)))), ?_⟩
    simp only [R.set, Exp.eval, ite_true, show x ≠ x + 1 by omega, show x + 1 ≠ x by omega, show x + 1 ≠ x + 2 by omega, show x ≠ x + 2 by omega,
      show x + 2 ≠ x by omega, ite_false, e1, Nat.mod_eq_of_lt (show l' (x + 1) + 1 < 2 ^ 64 by omega)]
    rw [e2, Nat.pow_succ, List.range_succ, List.map_append, List.map_singleton, hd]
    refine ⟨by omega, by omega, by omega, .inr ⟨by omega, ?_⟩⟩
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
    · have : d ≠ 48 := fun e => g3 ⟨h6, e⟩
      rw [h5, h6, Nat.mul_zero, Nat.zero_add, Nat.toDigits_of_lt_base (by omega), List.map_singleton, GateW.digitChar_toNat _ (by omega),
        show d - 48 + 48 = d by omega]
      exact ⟨by omega, rfl⟩
    · rw [h7, digits_step (by omega) g2 h6]
      exact ⟨by omega, rfl⟩
  · rintro m₁ l' ⟨rfl, L, h1, h2, h3, h5⟩ hc
    have hc : ¬ l' (x + 1) < ne.eval _ l' := hc
    rw [hn l' L] at hc
    refine wp_need fun g => ?_
    have g : l' x = ve.eval m₁ l' := g
    rw [hv l' L] at g
    obtain h6 : l' (x + 1) = n := by omega
    rcases h5 with ⟨h5, -⟩ | ⟨-, -, h7⟩
    · omega
    · rw [h6, g] at h7; exact ⟨rfl, L, h7⟩

structure RecTest (M : Mem) (n : Nat) (T : Nat → Nat) (x j : Nat) : Prop where
  row : j < constCount M ∧ gcAt M j 1 = 4 ∧ flag M j 0 = false
  str : rd M .nm (4 * gcAt M j 0) = 1
  type : x < n → rd M .nm (4 * gcAt M j 0 + 1) = T x ∧ textOf M (rd M .nm (4 * gcAt M j 0 + 2)) (rd M .nm (4 * gcAt M j 0 + 3)) = "rec"
  nested : ¬ x < n → rd M .nm (4 * gcAt M j 0 + 1) = T 0 ∧
    textOf M (rd M .nm (4 * gcAt M j 0 + 2)) (rd M .nm (4 * gcAt M j 0 + 3)) = s!"rec_{x - n + 1}"

theorem recs_of_tests {w : Nat → Tree} (h : Stores M w f.decls) (hP : Passed f Φ) {hd n p N c : Nat} (hL : LinkOk b Φ M hd n p)
    (hN : N = n + gcAt M (typeRow b p 0) 7) (ht : ∀ x < N, RecTest M n (fun s => gcAt M (typeRow b p s) 0) x (recRow b c x)) {r : RawBlock}
    (hr : Φ.decl (nameOf M hd) = some (.block r)) : RecsAt b M r N c := by
  obtain ⟨h1, r', h2, h3⟩ := hL
  cases h2.symm.trans hr
  have T0 := h3.type_get h3.pos
  have hl := hP.decl_iff.mp hr
  obtain ⟨t, a1, a2, a3, a4⟩ := hP.block_line hl
  have a5 := (hP.block hl).2.1 _ (List.mem_of_getElem? T0)
  cases hP.unique a1 a5 (a3.trans (by rw [← h1]; rfl))
  have nn : r.nnested = gcAt M (typeRow b p 0) 7 := by
    rw [RawBlock.nnested, List.head?_eq_getElem?, T0]; rfl
  have look {x : Nat} (hx : x < N) : f.look (recOf M (recRow b c x)).name = some (.recursor (recOf M (recRow b c x))) := by
    have := info_mem h (ht x hx).row.1
    rw [((info_is h (ht x hx).row.1).recr (ht x hx).row.2.1).1, (ht x hx).row.2.2] at this
    exact hP.look_of_mem (File.mem_safe.mpr this)
  have names : (typeOf M (typeRow b p 0)).all = r.types.map (·.name) := by
    simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a4
    obtain ⟨types, e1, _, _, rfl⟩ := a4
    refine (mapM_map (fun c t ht => ?_) e1).symm
    obtain ⟨i, e2, e3⟩ := Option.bind_eq_some_iff.mp ht
    cases i <;> cases e3
    exact (hP.of_look e2).2
  have rn : recNames (r.types.map (·.name)) r.nnested = (List.range N).map fun x => (recOf M (recRow b c x)).name := by
    rw [recNames_eq, List.length_map, h3.length, nn, ← hN]
    refine List.map_congr_left fun x hx => ?_
    have hx := List.mem_range.mp hx
    have T := ht x hx
    have nw := ((info_is h T.row.1).recr T.row.2.1).2.name
    show _ = nameOf M (gcAt M (recRow b c x) 0)
    rw [name_str h nw T.str]
    split
    · next hx' => rw [(T.type hx').1, (T.type hx').2, List.getElem?_map, h3.type_get hx']; rfl
    · next hx' =>
      rw [(T.nested hx').1, (T.nested hx').2, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_map, T0]; rfl
  have recs : r.recs = (List.range N).map fun x => recOf M (recRow b c x) := by
    have e : r.recs = (recNames (typeOf M (typeRow b p 0)).all (typeOf M (typeRow b p 0)).nnested).filterMap fun c => (f.look c).bind Info.recursor? := by
      simp only [blockOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a4
      obtain ⟨types, e1, _, _, rfl⟩ := a4
      rfl
    rw [e, names, show (typeOf M (typeRow b p 0)).nnested = r.nnested from nn.symm, rn, List.filterMap_map]
    exact filterMap_all fun x hx => by rw [Function.comp_apply, look (List.mem_range.mp hx)]; rfl
  exact ⟨recs, by rw [hN, nn, h3.length], by rw [recs, List.map_map, rn]; rfl, fun x hx => ((info_is h (ht x hx).row.1).recr (ht x hx).row.2.1).2⟩

theorem recsP_ok {B : Judge Φ} [B.Lawful] [Tabs B] [H : FileHost B M f] {G : Ghost} (hT : Tabs.holds B m G) (hb : ∀ i, rd m .bs i = b i)
    {x : Nat} {ne pe Ne ce : Exp} {h n p N c : Nat} (hx : k ≤ x) (hn : ∀ l', Below x l l' → ne.eval m l' = n) (hp : ∀ l', Below x l l' → pe.eval m l' = p)
    (hNe : ∀ l', Below x l l' → Ne.eval m l' = N) (hc : ∀ l', Below x l l' → ce.eval m l' = c) (hs : n < 2 ^ 32) (hs' : N < 2 ^ 32)
    (hL : LinkOk b Φ M h n p) :
    Shows P m k (recsP x ne pe Ne ce) l (∀ r, Φ.decl (nameOf M h) = some (.block r) → RecsAt b M r N c) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have nm : ∀ i, rd m .nm i = rd M .nm i := H.cells hT .nm (by decide)
  have nb : ∀ i, rd m .nb i = rd M .nb i := H.cells hT .nb (by decide)
  have g32 : ∀ j i, gcAt M j i < 2 ^ 32 := fun j i => rd_lt M .gc _
  have n32 : ∀ i, rd M .nm i < 2 ^ 32 := fun i => rd_lt M .nm i
  have row : ∀ l' s, Below x l l' → l' (x + 1) = s → (L .bs (pe ⊞ .shl 4 (&(x + 1)) ⊞ #11)).eval m l' = typeRow b p s := fun l' s L e => by
    rw [typeRow, ← hb]; simp only [Exp.eval, hp l' L, e]; exact GateR.rd_congr _ (by omega)
  refine Shows.lower (k := x) (.let_ (Nat.le_refl _) fun l1 L1 e1 => ?_) hx
  have e1 : l1 x = typeRow b p 0 := by
    rw [e1, typeRow, ← hb]; simp only [Exp.eval, hp l (.refl _ _)]; exact GateR.rd_congr _ (by omega)
  refine Shows.weaken (F := N = n + gcAt M (typeRow b p 0) 7 ∧ ∀ y < N, RecTest M n (fun s => gcAt M (typeRow b p s) 0) y (recRow b c y)) ?_ ?_
  · refine .both (.need fun hc => ?_) fun l2 L2 _ => ?_
    · have hc : Ne.eval m l1 = (ne.eval m l1 + (gcE (&x) 7).eval m l1) % 2 ^ 64 := hc
      rw [hNe l1 L1, hn l1 L1, gcE_eval, show (Exp.var x).eval m l1 = l1 x from rfl, e1, gc] at hc
      have := g32 (typeRow b p 0) 7
      omega
    refine Shows.all (by omega) (fun l' L => hNe l' (L1.trans ((L2.trans L).mono (by omega)))) (by omega) fun y hy l3 L3 e3 => ?_
    have L3' : Below x l l3 := L1.trans ((L2.trans L3).mono (by omega))
    have v0 : l3 x = typeRow b p 0 := by rw [L3 x (by omega), L2 x (by omega), e1]
    refine .let_ (by omega) fun l4 L4 e4 => .let_ (by omega) fun l5 L5 e5 => .let_ (by omega) fun l6 L6 e6 => .let_ (by omega) fun l7 L7 e7 => ?_
    have e4 : l4 (x + 2) = recRow b c y := by
      rw [e4, recRow, ← hb]; simp only [Exp.eval, hc l3 L3', e3]; exact GateR.rd_congr _ (by omega)
    generalize hj : recRow b c y = j at e4
    have e5 : l5 (x + 3) = gcAt M j 0 := by rw [e5, gcE_eval, gc]; exact congrArg (gcAt M · 0) e4
    generalize ha : gcAt M j 0 = a at e5
    have e6 : l6 (x + 4) = rd M .nm (4 * a + 2) := by rw [e6, nmE_eval, nm]; exact congrArg (fun a => rd M .nm (4 * a + 2)) e5
    have e7 : l7 (x + 5) = rd M .nm (4 * a + 3) := by
      rw [e7, nmE_eval, nm]; exact congrArg (fun a => rd M .nm (4 * a + 3)) ((L6 _ (by omega)).trans e5)
    generalize ho : rd M .nm (4 * a + 2) = o at e6
    generalize hq : rd M .nm (4 * a + 3) = q at e7
    have o32 : o < 2 ^ 32 := ho ▸ n32 _
    have w0 : l7 x = typeRow b p 0 := by rw [L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), v0]
    have w1 : l7 (x + 1) = y := by rw [L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), e3]
    have w2 : l7 (x + 2) = j := by rw [L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), e4]
    have w3 : l7 (x + 3) = a := by rw [L7 _ (by omega), L6 _ (by omega), e5]
    have w4 : l7 (x + 4) = o := by rw [L7 _ (by omega), e6]
    have L7' : Below x l l7 := L3'.trans ((L4.trans ((L5.trans ((L6.trans (L7.mono (by omega))).mono (by omega))).mono (by omega))).mono (by omega))
    refine .seq (F := (j < constCount M ∧ gcAt M j 1 = 4 ∧ flag M j 0 = false) ∧ rd M .nm (4 * a) = 1 ∧
      rd M .nb o = 114 ∧ rd M .nb (o + 1) = 101 ∧ rd M .nb (o + 2) = 99) (.need fun g => ?_) fun l8 L8 ⟨g1, g2, g3, g4, g5⟩ => ?_
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
      have g3 : (gcE (&(x + 2)) 10).eval m l7 % 2 ^ 1 = 0 := g3
      simp only [Cnd.holds, gcE_eval, nmE_eval] at g1 g2 g3 g4 g5 g6 g7
      simp only [Exp.eval, w2, w3, w4, gc, nm, nb] at g1 g2 g3 g4 g5 g6 g7
      rw [Nat.mod_eq_of_lt (by omega)] at g6 g7
      exact ⟨⟨by rw [← H.count hT]; exact g1, g2, by simpa [flag, Nat.testBit_zero] using g3⟩, g4, g5, g6, g7⟩
    have L8' : Below x l l8 := L7'.trans (L8.mono (by omega))
    have v : ∀ i ≤ 5, l8 (x + i) = l7 (x + i) := fun i hi => L8 _ (by omega)
    have w0 : l8 x = typeRow b p 0 := (v 0 (by omega)).trans w0
    have w1 := (v 1 (by omega)).trans w1
    have w3 := (v 3 (by omega)).trans w3
    have w4 := (v 4 (by omega)).trans w4
    have w5 := (v 5 (by omega)).trans e7
    refine Shows.weaken (F := (y < n → rd M .nm (4 * a + 1) = gcAt M (typeRow b p y) 0 ∧ textOf M o q = "rec") ∧
      (¬ y < n → rd M .nm (4 * a + 1) = gcAt M (typeRow b p 0) 0 ∧ textOf M o q = s!"rec_{y - n + 1}")) ?_ ?_
    · refine .ite (fun hc => .need fun g => ?_) fun hc => ?_
      · have hc : l8 (x + 1) < ne.eval m l8 := hc
        rw [w1, hn l8 L8'] at hc
        obtain ⟨g6, g7⟩ := g
        have g6 : l8 (x + 5) = 3 := g6
        simp only [Cnd.holds, gcE_eval, nmE_eval, row l8 y L8' w1, gc, nm] at g7
        simp only [Exp.eval, w3] at g7
        refine ⟨fun _ => ⟨g7, text_eq ?_⟩, fun h => absurd hc h⟩
        rw [show q = 3 from w5.symm.trans g6, GateR.spelling.plain _ (by decide)]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, Nat.add_zero, g3, g4, g5]
        rfl
      · have hc : ¬ l8 (x + 1) < ne.eval m l8 := hc
        rw [w1, hn l8 L8'] at hc
        refine .seq (F := rd M .nm (4 * a + 1) = gcAt M (typeRow b p 0) 0 ∧ rd M .nb (o + 3) = 95 ∧ 4 < q ∧ q < 15) (.need fun g => ?_)
          fun l9 L9 ⟨g6, g7, g8, g9⟩ => ?_
        · obtain ⟨g6, g7, g8, g9⟩ := g
          simp only [Cnd.holds, gcE_eval, nmE_eval] at g6 g7 g8 g9
          simp only [Exp.eval, w0, w3, w4, w5, gc, nm, nb] at g6 g7 g8 g9
          rw [Nat.mod_eq_of_lt (by omega)] at g7
          exact ⟨g6, g7, g8, g9⟩
        have D := digitsP_ok (P := P) (m := m) (l := l9) (x := x + 6) (oe := &(x + 4)) (ne := &(x + 5)) (ve := &(x + 1) ⊞ #1 ⊟ ne) (o := o) (n := q)
          (v := y - n + 1) (fun l' L => (L _ (by omega)).trans ((L9 _ (by omega)).trans w4)) (fun l' L => (L _ (by omega)).trans ((L9 _ (by omega)).trans w5))
          (fun l' L => by
            have : l' (x + 1) = y := (L _ (by omega)).trans ((L9 _ (by omega)).trans w1)
            simp only [Exp.eval, this, hn l' (L8'.trans ((L9.trans L).mono (by omega)))]; omega) g8 g9
        refine D.weaken fun D => ⟨fun h => absurd h hc, fun _ => ⟨g6, text_eq ?_⟩⟩
        rw [GateR.spelling.plain _ (GateW.recPlain _), GateW.recText]
        simp only [List.map_cons, ← D, nb]
        rw [show List.range q = List.range (4 + (q - 4)) by rw [Nat.add_sub_cancel' (by omega)], List.range_add, List.map_append, List.map_map]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, Nat.add_zero, g3, g4, g5, g7]
        rfl
    · rintro ⟨i1, i2⟩
      exact ⟨g1, by rw [ha]; exact g2, fun h => by rw [ha, ho, hq]; exact i1 h, fun h => by rw [ha, ho, hq]; exact i2 h⟩
  · rintro ⟨i1, i2⟩ r hr
    obtain ⟨w, hw⟩ := H.rows
    exact recs_of_tests hw H.passed hL i1 i2 hr

end Soulgem.R.Blk
