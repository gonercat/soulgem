module

public import Soulgem.Theory.Native.NatPuts
public import Soulgem.Theory.Native.FillItems

/-! One run of the check for the native operations. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)
open Soulgem.Tree

variable {Φ : Table} {n : Nat} {m m' : Mem} {G : Ghost} {l : Loc} {σ : Nat → Tree}

def holeEnts : List Ent := .replicate 9 (.hole 0)

/-- The bit of a duty's names; every bit in use is below 64. -/
def dutyBit (pl : List (List Name × Nat)) (cs : List Name) : Nat := (pl.lookup cs).getD 63

/-- The place of the names of each item, given that of the item before. -/
def Tab.places : Nat → List (Nat × Nat × Nat) → List Nat
  | _, [] => []
  | p, x :: xs => let q := if x.2.2 % 4 = 0 then p else x.2.2 / 4; q :: places q xs

theorem Tab.places_spec : ∀ {xs : List (Nat × Nat × Nat)} {p : Nat}, (places p xs).length = xs.length ∧ ∀ k (h : k < xs.length) (h' : k < (places p xs).length),
    (places p xs)[k] = if xs[k].2.2 % 4 = 0 then (if k = 0 then p else ((places p xs)[k - 1]?).getD 0) else xs[k].2.2 / 4
  | [], _ => ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | x :: xs, p => by
    obtain ⟨h1, h2⟩ := places_spec (xs := xs) (p := if x.2.2 % 4 = 0 then p else x.2.2 / 4)
    refine ⟨congrArg _ h1, fun k h h' => ?_⟩
    match k with
    | 0 => rfl
    | 1 =>
      have := h2 0 (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
      rw [ite_eq_left rfl] at this
      exact this
    | k + 2 =>
      have := h2 (k + 1) (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
      rw [ite_eq_right (Nat.succ_ne_zero k)] at this
      rw [ite_eq_right (Nat.succ_ne_zero (k + 1))]
      exact this

/-- `pl` has the places of names, `gs` the runs of rows. -/
structure Tab.Tells (T : Tab) (pl : List (List Name × Nat)) (gs : List (Nat × Nat × Nat)) (once : Bool) (is : List Item) (own : List (Duty × SRow)) : Prop where
  fits : T.fits = true
  items : T.itemsFrom none T.items = some is
  rows : T.rowsFrom T.rows = some ((own.map (·.2)).map rawRow)
  allItems : ∀ i ∈ allItems markers once, i ∈ is
  places : places 0 T.items = is.map fun i => dutyBit pl i.names
  small : (∀ i ∈ is, dutyBit pl i.names < 64) ∧ ∀ d ∈ duties markers once, dutyBit pl d.of < 64
  mem : ∀ x ∈ own, x.1 ∈ duties markers once ∧ x.2 ∈ x.1.rows
  allRows : ∀ d ∈ duties markers once, ∀ r ∈ d.rows, (d, r) ∈ own
  runs : ∀ k (h : k < own.length), ∃ rests, pickAt gs k = some (rests, dutyBit pl own[k].1.of) ∧
    ∀ ns ∈ [`Nat.zero] :: [`Nat.succ] :: own[k].1.items.map Item.names, rests.testBit (dutyBit pl ns) = true
  holes : (T.ents.drop 1).take 9 = holeEnts

namespace Tab
variable {T : Tab}

structure ItemMeans (T : Tab) (prev : Option (List Name)) (x : Nat × Nat × Nat) (i : Item) : Prop where
  names : if x.2.2 % 4 = 0 then prev = some i.names else T.namesFrom (x.2.2 / 4) (x.2.2 % 4) = some i.names
  term : T.term x.2.1 = some i.term
  type : if x.1 = 0 then i.type = none else ∃ A, T.term x.1 = some A ∧ i.type = some A

theorem itemsFrom_spec : ∀ {xs : List (Nat × Nat × Nat)} {prev : Option (List Name)} {is : List Item}, T.itemsFrom prev xs = some is →
    is.length = xs.length ∧ ∀ k (h1 : k < xs.length) (h2 : k < is.length), T.ItemMeans (if k = 0 then prev else is[k - 1]?.map Item.names) xs[k] is[k]
  | [], prev, is, h => by cases h; exact ⟨rfl, fun k h1 => absurd h1 (Nat.not_lt_zero k)⟩
  | (a, t, g) :: xs, prev, is, h => by
    rw [itemsFrom] at h
    split at h
    · next cs tt A e1 e2 e3 =>
      obtain ⟨js, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := itemsFrom_spec hj
      refine ⟨by rw [List.length_cons, List.length_cons, h1], fun k k1 k2 => ?_⟩
      match k with
      | 0 =>
        refine ⟨?_, e2, ?_⟩
        · show if g % 4 = 0 then prev = some cs else T.namesFrom (g / 4) (g % 4) = some cs
          split at e1 <;> rename_i h0
          · rw [ite_eq_left h0]; exact e1
          · rw [ite_eq_right h0]; exact e1
        · show if a = 0 then A = none else ∃ A', T.term a = some A' ∧ A = some A'
          split at e3 <;> rename_i h0
          · rw [ite_eq_left h0]; exact (Option.some.inj e3).symm
          · rw [ite_eq_right h0]
            obtain ⟨A', e4, e5⟩ := Option.map_eq_some_iff.mp e3
            exact ⟨A', e4, e5.symm⟩
      | k + 1 =>
        have := h2 k (Nat.lt_of_succ_lt_succ k1) (Nat.lt_of_succ_lt_succ k2)
        rw [ite_eq_right (Nat.succ_ne_zero k)]
        match k with
        | 0 => exact this
        | k + 1 => rw [ite_eq_right (Nat.succ_ne_zero k)] at this; exact this
    · cases h

theorem namesFrom_spec : ∀ {n s : Nat} {cs : List Name}, T.namesFrom s n = some cs →
    ∀ k < n, ∃ c us, c ∈ cs ∧ T.term (T.cellAt (s + k)) = some (.const c us)
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, s, cs, h, k, hk => by
    rw [namesFrom] at h
    split at h
    · next c cs' e1 e2 =>
      cases h
      match k with
      | 0 =>
        unfold constAt at e1
        split at e1
        · next c' us e => cases e1; exact ⟨_, us, .head _, e⟩
        · cases e1
      | k + 1 =>
        obtain ⟨c', us, h1, h2⟩ := namesFrom_spec e2 k (Nat.lt_of_succ_lt_succ hk)
        exact ⟨c', us, .tail _ h1, by rw [show s + (k + 1) = s + 1 + k by omega]; exact h2⟩
    · cases h

theorem condsFrom_spec : ∀ {n s : Nat} {l : List (Tree × Tree × Tree × Tree)}, T.condsFrom s n = some l →
    l.length = n ∧ ∀ k (h : k < l.length), T.term (T.cellAt (s + 4 * k)) = some l[k].1 ∧ T.term (T.cellAt (s + 4 * k + 1)) = some l[k].2.1 ∧
      T.term (T.cellAt (s + 4 * k + 2)) = some l[k].2.2.1 ∧ T.term (T.cellAt (s + 4 * k + 3)) = some l[k].2.2.2
  | 0, _, _, h => by cases h; exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | n + 1, s, l, h => by
    rw [condsFrom] at h
    split at h
    · next o a b c l' e1 e2 e3 e4 e5 =>
      cases h
      obtain ⟨h1, h2⟩ := condsFrom_spec e5
      refine ⟨by rw [List.length_cons, h1], fun k hk => ?_⟩
      match k with
      | 0 => exact ⟨e1, e2, e3, e4⟩
      | k + 1 =>
        have := h2 k (Nat.lt_of_succ_lt_succ hk)
        rwa [show s + 4 + 4 * k = s + 4 * (k + 1) by omega] at this
    · cases h

theorem rowsFrom_spec : ∀ {xs : List (Nat × Nat × Nat × Nat × Nat)} {rs : List RawRow}, T.rowsFrom xs = some rs →
    rs.length = xs.length ∧ ∀ k (h1 : k < xs.length) (h2 : k < rs.length), T.condsFrom xs[k].2.2.2.1 xs[k].2.2.2.2 = some rs[k].conds ∧
      T.term xs[k].1 = some rs[k].lhs ∧ T.term xs[k].2.1 = some rs[k].rhs ∧ xs[k].2.2.1 = rs[k].argc
  | [], _, h => by cases h; exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | (a, b, c, s, n) :: xs, rs, h => by
    rw [rowsFrom] at h
    split at h
    · next l x y r e1 e2 e3 e4 =>
      cases h
      obtain ⟨h1, h2⟩ := rowsFrom_spec e4
      refine ⟨by rw [List.length_cons, List.length_cons, h1], fun k k1 k2 => ?_⟩
      match k with
      | 0 => exact ⟨e1, e2, e3, rfl⟩
      | k + 1 => exact h2 k (Nat.lt_of_succ_lt_succ k1) (Nat.lt_of_succ_lt_succ k2)
    · cases h

theorem cellAt_lt (h : T.Small) {j : Nat} (hj : j < 2 * T.pairs.length) : T.cellAt j < T.ents.length := by
  have hk : j / 2 < T.pairs.length := by omega
  have := h.pair _ (List.getElem_mem hk)
  simp only [cellAt, List.getElem?_eq_getElem hk]
  split <;> [exact this.1; exact this.2]

end Tab

section
variable {T : Tab} {h : Nat → Nat} {s : Nat} {B : Judge Φ} [B.Lawful]

def TermsOf (B : Judge Φ) (T : Tab) (h : Nat → Nat) (σ : Nat → Tree) (G : Ghost) : Prop := ∀ a t, a < T.ents.length → T.term a = some t →
  (h a ≠ absent → G.term (h a) = some (t.fillIn σ)) ∧ (h a = absent → ∃ x ∈ (t.fillIn σ).consts Φ, Away B x)

theorem itemAt_of (hs : T.Small) (hL : Laid T h m s) (hG : TermsOf B T h σ G)
    {is : List Item} (hi : T.itemsFrom none T.items = some is) (k : Nat) (hk : k < (is.map (itemFill σ)).length) :
    ItemAt B m G (s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2) (s + 5 * k)
      (if k = 0 then none else (is.map (itemFill σ))[k - 1]?) (is.map (itemFill σ))[k] := by
  obtain ⟨h1, h2⟩ := Tab.itemsFrom_spec hi
  have k2 : k < is.length := by rwa [List.length_map] at hk
  have k1 : k < T.items.length := h1 ▸ k2
  have M := h2 k k1 k2
  obtain ⟨c0, c1, c2, c3⟩ := hL.item k k1
  obtain ⟨b1, b2, b3, b4⟩ := hs.item _ (List.getElem_mem k1)
  rw [Nat.mul_comm k 5] at c0 c1 c2 c3
  rw [List.getElem_map]
  generalize T.items[k] = x at *
  obtain ⟨a, t, g⟩ := x
  dsimp only at *
  refine ⟨by omega, ?_, by rw [c1]; exact (hG _ _ b2 M.term).1, ?_, ?_⟩
  · have := M.type
    dsimp only at this
    by_cases ha : a = 0
    · rw [ite_eq_left ha] at this c0
      simp only [itemFill, this, Option.map_none]; exact c0
    · rw [ite_eq_right ha] at this c0
      obtain ⟨A, e1, e2⟩ := this
      simp only [itemFill, e2, Option.map_some]
      exact ⟨by omega, by rw [c0, Nat.add_sub_cancel]; exact (hG _ _ b1 e1).1⟩
  · intro hz
    have := M.names
    dsimp only at this
    rw [ite_eq_left (c3.symm.trans hz)] at this
    by_cases h0 : k = 0
    · rw [ite_eq_left h0] at this; cases this
    · rw [ite_eq_right h0] at this ⊢
      obtain ⟨j', e1, e2⟩ := Option.map_eq_some_iff.mp this
      exact ⟨itemFill σ j', by rw [List.getElem?_map, e1]; rfl, e2.symm⟩
  · intro hz
    have := M.names
    dsimp only at this
    rw [ite_eq_right (c3 ▸ hz)] at this
    refine ⟨by omega, fun j hj => ?_⟩
    rw [c3] at hj
    obtain ⟨c, us, e1, e2⟩ := Tab.namesFrom_spec this j hj
    rw [c2, Nat.add_assoc, hL.pair _ (by omega)]
    have H := hG _ _ (Tab.cellAt_lt hs (by omega)) e2
    exact ⟨fun hn => ⟨c, us, e1, H.1 hn⟩, fun hn => by obtain ⟨x, hx, hA⟩ := H.2 hn; obtain rfl : x = Φ.home c := hx; exact ⟨c, e1, hA⟩⟩

theorem rowAt_of (hσ : ∀ i, (σ i).atoms = ∅) (hs : T.Small) (hL : Laid T h m s)
    (hG : TermsOf B T h σ G)
    {rs : List SRow} (hr : T.rowsFrom T.rows = some (rs.map rawRow)) (k : Nat) (hk : k < (rs.map (rowFill σ)).length) :
    SRowAt B m G (s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2) (s + T.items.length * 5 + 5 * k) (rs.map (rowFill σ))[k] := by
  obtain ⟨h1, h2⟩ := Tab.rowsFrom_spec hr
  rw [List.length_map] at h1
  have k2 : k < rs.length := by rwa [List.length_map] at hk
  have k1 : k < T.rows.length := h1 ▸ k2
  obtain ⟨e1, e2, e3, e4⟩ := h2 k k1 (by rw [List.length_map]; exact k2)
  obtain ⟨c0, c1, c2, c3, c4⟩ := hL.row k k1
  obtain ⟨b1, b2, b3, b4, b5⟩ := hs.row _ (List.getElem_mem k1)
  rw [Nat.mul_comm k 5] at c0 c1 c2 c3 c4
  rw [List.getElem_map] at e1 e2 e3 e4 ⊢
  generalize T.rows[k] = x at *
  generalize rs[k] = r at *
  obtain ⟨a, b, c, p, n⟩ := x
  dsimp only at *
  obtain ⟨g1, g2⟩ := Tab.condsFrom_spec e1
  have g1 : r.conds.length = n := by rw [← g1]; exact (List.length_map _).symm
  refine ⟨by omega, by rw [c0]; exact (hG _ _ b1 e2).1, by rw [c1]; exact (hG _ _ b2 e3).1, by rw [c0]; exact (hG _ _ b1 e2).2,
    by rw [c1]; exact (hG _ _ b2 e3).2, c2.trans e4, ?_, ?_, fun i hi => ?_⟩
  · rw [c3]; exact (g1.symm.trans (List.length_map _).symm)
  · rw [c4, show (rowFill σ r).conds.length = n from (List.length_map _).trans g1]; omega
  · have hi' : i < r.conds.length := by rwa [show (rowFill σ r).conds.length = r.conds.length from List.length_map _] at hi
    have := g2 i (by rw [show (rawRow r).conds.length = r.conds.length from List.length_map _]; exact hi')
    simp only [rawRow, List.getElem_map] at this
    simp only [rowFill, List.getElem_map]
    obtain ⟨t1, t2, t3, t4⟩ := this
    have cell : ∀ j < 4, ∀ t, T.term (T.cellAt (p + 4 * i + j)) = some t →
        rd m .st (rd m .st (s + T.items.length * 5 + 5 * k + 4) + 4 * i + j) ≠ absent → G.term (rd m .st (rd m .st (s + T.items.length * 5 + 5 * k + 4) + 4 * i + j)) = some (t.fillIn σ) := fun j hj t ht => by
      rw [c4, show s + T.items.length * 5 + T.rows.length * 5 + p + 4 * i + j = s + T.items.length * 5 + T.rows.length * 5 + (p + 4 * i + j) by omega,
        hL.pair _ (by omega)]
      exact (hG _ _ (Tab.cellAt_lt hs (by omega)) ht).1
    refine fun hn => ⟨cell 0 (by decide) _ t1 (hn 0 (by decide)), ?_, ?_, cell 3 (by decide) _ t4 (hn 3 (by decide))⟩
    · have := cell 1 (by decide) _ t2 (hn 1 (by decide)); rw [fn3_fill hσ] at this; exact this
    · have := cell 2 (by decide) _ t3 (hn 2 (by decide)); rw [fn3_fill hσ] at this; exact this

end

theorem wp_forall {α : Type} {P : Fn → Stmt} {I : Mem → Prop} {s : Stmt} {Q : α → Mem → Loc → Prop} (i : Nonempty α)
    (h : ∀ a, wp P I n s (Q a) m l) : wp P I n s (fun m l => ∀ a, Q a m l) m l := by
  unfold wp at *
  split <;> rename_i e <;> simp only [e] at h
  · exact h
  · exact i.elim h
  · trivial

/-- Not 0: the array of a list of bytes is made byte by byte. -/
def flagCell : Nat := 2 ^ 31 + 2 ^ 17
def tabsP (U A B : Tab) : Stmt :=
  puts (U.cells .empty) ;; .ite (L .st #flagCell ≐ #0) (puts (A.cells U)) (puts (B.cells U)) ;; 12 ≔ #(U.append A).ents.length ;; tableP

/-- The duties that failed; all of them if the check does not run. -/
def nativeAll (e : Nat) (T : Tab) (gs : List (Nat × Nat × Nat)) : Stmt :=
  0 ≔ #(2 ^ 64 - 1) ;; 17 ≔ C 3 ;; when (C 3 ≺ #(2 ^ 31 - 2 ^ 14) ⋏ L .st #hintBase ≐ #0) (
    18 ≔ hintE #e ;; 12 ≔ &17 ;; layP T.items.length T.rows.length T.pairs.length ;; 0 ≔ &12 ;; 1 ≔ &15 ;; 2 ≔ &13 ;; 3 ≔ &18 ;;
    nativeP T.items.length T.rows.length gs)

def Tab.Like (T U : Tab) : Prop := U.ents.length = T.ents.length ∧ U.items.length = T.items.length ∧ U.rows.length = T.rows.length ∧
  U.pairs.length = T.pairs.length

theorem holes_ok {T : Tab} {pl gs once is own} (hT : T.Tells pl gs once is own) {W : Name → Prop} (h : HintsOk Φ W m σ T.ents) {i : Nat} (hi : i < 9)
    (hn : hintOf m (1 + i) ≠ absent) : 1 + i < T.ents.length ∧ T.ents[1 + i]? = some (.hole 0) ∧ rd m .mk (hintOf m (1 + i)) % 2 ^ 31 = 0 := by
  have e : T.ents[1 + i]? = some (.hole 0) := by
    have := congrArg (·[i]?) hT.holes
    simpa only [List.getElem?_take_of_lt hi, List.getElem?_drop, holeEnts, List.getElem?_replicate, hi, ite_true] using this
  exact ⟨(List.getElem?_eq_some_iff.mp e).1, e, Nat.le_zero.mp (h.holes (1 + i) _ e hn)⟩

theorem native_run {Y : Fn → Stmt} {nm : Nat → Name} {C : Fixed Φ} (T : (Nat → Nat) → Tabs C.B)
    (F : ∀ ρ, @Forms Φ C.B _ (T ρ)) (K : ∀ ρ, @KinHost Φ C.B (T ρ)) (H : ∀ ρ, @RecHost Φ nm C (T ρ)) {W V : Tab} {e : Nat} {pl gs} (hP : prog Y .native = nativeAll e W gs)
    {once is own} (hV : V.Tells pl gs once is own) (hWV : W.Like V) (hL : V.Lies m) (hR : HintsOk Φ (Away C.B) m σ V.ents) {g : Name} (hσd : (fun k => holeAt g m k) = σ)
    (hc : ∀ ρ, ∀ k < n, @NativeCalls Φ nm C (T ρ) (prog Y) k)
    (hI : ∀ ρ, ∃ G, @Inv Φ m G C.B (T ρ) ∧ (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) ∧ ∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) :
    Runs (prog Y) n .native [] m fun m' x => (∀ ρ G, @Inv Φ m G C.B (T ρ) → (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) →
        (∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) → ∃ G', @Inv Φ m' G' C.B (T ρ)) ∧ vsp m' = vsp m ∧
      (∀ i < vsp m, rd m' .st i = rd m .st i) ∧ Certs C.B fun cs => x.testBit (dutyBit pl cs) = false := by
  obtain ⟨e1, e2, e3, e4⟩ := hWV
  unfold Runs
  rw [hP]
  unfold nativeAll
  rw [← e2, ← e3, ← e4]
  have none : Certs C.B fun cs => (2 ^ 64 - 1).testBit (dutyBit pl cs) = false :=
    ⟨fun _ => .sort .zero, once, fun _ _ => ⟨rfl, fun _ h => h⟩, fun d hd h => by
      have hd : d.of ∈ (duties markers once).map Duty.of := by
        have := List.mem_map_of_mem (f := Duty.of) hd
        rw [← duties_fill (σ := fun _ => .sort .zero) (fun _ => rfl), List.map_map] at this
        exact this
      obtain ⟨d', hd', e⟩ := List.mem_map.mp hd
      have := hV.small.2 d' hd'
      have h : (2 ^ 64 - 1).testBit (dutyBit pl d.of) = false := h
      rw [Nat.testBit_two_pow_sub_one, ← e, decide_eq_true this] at h; cases h⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨hv, h00⟩ => ?_) fun _ => wp_skip ⟨fun _ G hI _ _ => ⟨G, hI⟩, rfl, fun _ _ => rfl, none⟩))))
  have hv : vsp m < 2 ^ 31 - 2 ^ 14 := hv
  have h00 : hintOf m 0 = 0 := h00
  have S := Tab.small hV.fits
  have hσ : ∀ i, (σ i).atoms = ∅ := fun i => by subst hσd; dsimp only [holeAt]; split <;> [rfl; exact R.tree_atoms ..]
  have ids : ∀ a t, V.term a = some t → meanAt V.ents a = .tree t := fun a t h => by
    unfold Tab.term at h; split at h
    · next e => rw [e]; exact congrArg _ (Option.some.inj h)
    · cases h
  have spec := Tab.itemsFrom_spec hV.items
  have lt31 : ∀ x ∈ V.items, x.1 ≠ 0 → hintOf m x.1 < 2 ^ 32 - 1 := fun x hx h => by
    by_cases ha : hintOf m x.1 = absent
    · rw [ha]; decide
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := (spec.2 k hk (spec.1 ▸ hk)).type
    rw [ite_eq_right h] at this
    obtain ⟨A', e, -⟩ := this
    have := (hR.ids _ (S.item _ hx).1).id ha
    rw [ids _ _ e] at this
    have := this.1; omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (lay_ok (s := vsp m) hV.fits hL h00 lt31 rfl (by omega) fun m₃ v₃ w₃ L₃ z0 z12 z13 z15 z16 => ?_)))))
  have O₃ : OffStack m m₃ := w₃.1
  have s₃ : ∀ i < vsp m, rd m₃ .st i = rd m .st i := fun i hi => w₃.2 i (by omega) (.inl hi)
  have b18 : v₃ 18 < 2 ^ 32 := by rw [z16 18 (by decide)]; exact st_lt ..
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  have hG : ∀ {G : Ghost}, (∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) → TermsOf C.B V (hintOf m) σ G := fun h a t ha ht => by
    have H := hR.ids a ha
    rw [ids a t ht] at H
    exact ⟨fun hn => by have := H.id hn; rw [h _ this.1 this.2.1, this.2.2], H.gone⟩
  have hOk : Holes.Ok σ := fun i hi => ⟨hσ i, by
    by_cases ha : hintOf m (1 + i) = absent
    · rw [← hσd]; dsimp only [holeAt]; rw [ite_eq_left ha]; exact fun _ h => h
    obtain ⟨hl, e, b⟩ := holes_ok hV hR hi ha
    have t : meanAt V.ents (1 + i) = .tree (marker i) := by
      rw [meanAt_eq hl, (List.getElem?_eq_some_iff.mp e).2]
      show Mean.tree (marker (1 + i - 1)) = _; rw [Nat.add_sub_cancel_left]
    have d := (hR.ids _ hl).id ha
    rw [t] at d
    rw [← hσd]; dsimp only [holeAt]; rw [ite_eq_right ha]
    exact d.2.1.closed b⟩
  let is' := is.map (itemFill σ)
  let rs' := (own.map (·.2)).map (rowFill σ)
  let b := fun (k : Nat) => ((is'.map fun i => dutyBit pl i.names)[k]?).getD 0
  let run := fun (k : Nat) => (pickAt gs k).getD (0, 0)
  have eb : ∀ k (hk : k < is'.length), b k = dutyBit pl is'[k].names := fun k hk => by
    show ((is'.map _)[k]?).getD 0 = _
    rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  have li : V.items.length = is'.length := by rw [List.length_map]; exact spec.1.symm
  have lr : V.rows.length = rs'.length := by
    have := (Tab.rowsFrom_spec hV.rows).1; rw [List.length_map] at this ⊢; exact this.symm
  have lo : rs'.length = own.length := by rw [List.length_map, List.length_map]
  have ob : ∀ k (hk : k < own.length), pickAt gs k = some (run k) ∧ (run k).2 = dutyBit pl own[k].1.of ∧
      ∀ ns ∈ [`Nat.zero] :: [`Nat.succ] :: own[k].1.items.map Item.names, (run k).1.testBit (dutyBit pl ns) = true := fun k hk => by
    obtain ⟨rests, h1, h2⟩ := hV.runs k hk
    have e : run k = (rests, dutyBit pl own[k].1.of) := by show (pickAt gs k).getD _ = _; rw [h1]; rfl
    rw [e]; exact ⟨h1, rfl, h2⟩
  have allI : ∀ M : Nat, (∀ k (hk : k < is'.length), M.testBit (b k) = false → is'[k].Passed C.B) → Items C.B σ once fun cs => M.testBit (dutyBit pl cs) = false :=
    fun M h i hi hk => by
      refine Item.Passed.holds ?_ (allItems_closed hOk i hi)
      rw [allItems_fill hσ] at hi
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      obtain ⟨k, hk', e⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := itemFill σ) (hV.allItems i' hi'))
      rw [← e]; exact h k hk' (by rw [eb k hk', e]; exact hk)
  have steady := List.all_eq_true.mp (duties_good once)
  have dm : ∀ d ∈ duties markers once, d.fill σ ∈ duties σ once := fun d hd => by rw [← duties_fill hσ]; exact List.mem_map_of_mem hd
  have fine : ∀ M : Nat, (∀ k (hk : k < is'.length), M.testBit (b k) = false → is'[k].Passed C.B) → ∀ k (hk : k < rs'.length), M &&& (run k).1 = 0 → rs'[k].Fine C.B := fun M h k hk h0 => by
    have hk' : k < own.length := lo ▸ hk
    obtain ⟨-, -, o3⟩ := ob k hk'
    obtain ⟨m1, m2⟩ := hV.mem _ (List.getElem_mem hk')
    refine rows_fine hOk C.facts (allI M h) (dm _ m1) (fun i hi => ?_) (and_off h0 (o3 _ (.head _))) (and_off h0 (o3 _ (.tail _ (.head _)))) _ ?_
    · rw [items_fill hσ (steady _ m1)] at hi
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      show M.testBit (dutyBit pl i'.names) = false
      exact and_off h0 (o3 _ (.tail _ (.tail _ (List.mem_map_of_mem (f := Item.names) hi'))))
    · rw [rows_fill hσ (steady _ m1)]
      simp only [rs', List.getElem_map]
      exact List.mem_map_of_mem m2
  have one : ∀ ρ G, @Inv Φ m G C.B (T ρ) → (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) →
      (∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) →
      wp (prog Y) (fun _ => True) n (nativeP V.items.length V.rows.length gs) (fun m' l => ∃ G', @Inv Φ m' G' C.B (T ρ) ∧ vsp m' = vsp m ∧
        (∀ i < vsp m, rd m' .st i = rd m .st i) ∧ ∃ M, BitsIn M (l 0) ∧ (∀ k (hk : k < is'.length), M.testBit (b k) = false → is'[k].Passed C.B) ∧
          ∀ k (hk : k < rs'.length), (l 0).testBit (run k).2 = false → M &&& (run k).1 = 0 ∧ rs'[k].At C.B ρ) m₃
        (R.set (R.set (R.set (R.set v₃ 0 (v₃ 12)) 1 (v₃ 15)) 2 (v₃ 13)) 3 (v₃ 18)) := by
    intro ρ G hI hnum hT
    let _ := T ρ
    let _ := F ρ
    obtain ⟨I₃, G₃, V₃⟩ := O₃.inv hI
    rw [li, lr]
    refine wp_mono (wp_native (H ρ) (hc ρ) I₃ (h := vsp m) (r := vsp m + V.items.length * 5) (b := b) (W := run)
      (q := vsp m + V.items.length * 5 + V.rows.length * 5 + V.pairs.length * 2) z12 z15 z13
      (by have := S.items; have := S.rows; have := S.pairs; omega) b18 hnum (fun k hk => itemAt_of S L₃ (hG hT) hV.items k hk)
      (fun k hk => rowAt_of hσ S L₃ (hG hT) hV.rows k hk) (fun k hk => ?_) (by rw [← lr]; have := S.items; have := S.rows; omega) (fun k hk => (ob k (lo ▸ hk)).1) fine) ?_
    · have k1 : k < V.items.length := li ▸ hk
      obtain ⟨-, -, c2, c3⟩ := L₃.item k k1
      rw [Nat.mul_comm k 5] at c2 c3
      have k2 : k < is.length := by rwa [List.length_map] at hk
      have hp := (Tab.places_spec (xs := V.items) (p := 0)).2 k k1 (by rw [Tab.places_spec.1]; exact k1)
      have same : is'.map (fun i => dutyBit pl i.names) = Tab.places 0 V.items := by rw [hV.places, List.map_map]; rfl
      have hbk : ∀ j, b j = ((Tab.places 0 V.items)[j]?).getD 0 := fun j => by show ((is'.map _)[j]?).getD 0 = _; rw [same]
      have hbk' : b k = (Tab.places 0 V.items)[k]'(by rw [Tab.places_spec.1]; exact k1) := by
        rw [hbk, List.getElem?_eq_getElem (by rw [Tab.places_spec.1]; exact k1)]; rfl
      rw [← hbk'] at hp
      refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
      · rw [eb k hk]; simp only [is', List.getElem_map]; show dutyBit pl is[k].names < 64; exact hV.small.1 _ (List.getElem_mem k2)
      · have z := c3.symm.trans h0
        rw [ite_eq_left z] at hp
        have hk0 : k ≠ 0 := fun e => by
          subst e
          have := (spec.2 0 k1 k2).names
          rw [ite_eq_left z] at this; cases this
        rw [ite_eq_right hk0, ← hbk] at hp
        exact ⟨hk0, hp⟩
      · have z : ¬ V.items[k].2.2 % 4 = 0 := fun z => h0 (c3.trans z)
        rw [ite_eq_right z] at hp
        rw [c2, hp, ← lr]
    rintro m₄ v₄ ⟨G₄, I₄, V₄, s₄, h₄⟩
    exact ⟨G₄, I₄, V₄.trans V₃, fun i hi => (s₄ i (by omega)).trans (s₃ i hi), h₄⟩
  have ne := fun ρ => Nonempty.intro (Subtype.mk (p := fun G => @Inv Φ m G C.B (T ρ) ∧ (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) ∧
    ∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) _ (hI ρ).choose_spec)
  have all := wp_forall ⟨fun _ => 0⟩ fun ρ => wp_forall (ne ρ) fun G => one ρ G.1 G.2.1 G.2.2.1 G.2.2.2
  refine wp_mono all fun m' l' K => ?_
  have K0 := fun ρ => K ρ ⟨_, (hI ρ).choose_spec⟩
  obtain ⟨_, -, v, s, -⟩ := K0 fun _ => 0
  refine ⟨fun ρ G a b c => let ⟨G', i, _⟩ := K ρ ⟨G, a, b, c⟩; ⟨G', i⟩, v, s, certs_of_items (once := once) C.facts hOk (fun d hd hk => ?_) fun ρ d hd hk r hr => ?_⟩
  all_goals
    rw [← duties_fill hσ] at hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    have at_ : ∀ r ∈ d.rows, ∃ k, ∃ hk : k < own.length, own[k] = (d, r) ∧ (l' 0).testBit (run k).2 = false := fun r hr => by
      obtain ⟨k, hk', e⟩ := List.getElem_of_mem (hV.allRows d hd' r hr)
      exact ⟨k, hk', e, by rw [(ob k hk').2.1, e]; exact hk⟩
  · obtain ⟨_, _, _, _, M, hM, h1, h2⟩ := K0 fun _ => 0
    have I := allI M h1
    refine fun i hi => I i (List.mem_flatMap.mpr ⟨_, dm d hd', hi⟩) ?_
    rw [items_fill hσ (steady d hd')] at hi
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
    show M.testBit (dutyBit pl i'.names) = false
    cases e : d.rows with
    | nil => rw [Duty.own_names e i' hi']; exact hM.off hk
    | cons r rs =>
      obtain ⟨k, hk', e', hb⟩ := at_ r (e ▸ .head _)
      refine and_off (h2 k (lo.symm ▸ hk') hb).1 ((ob k hk').2.2 _ (.tail _ (.tail _ ?_)))
      rw [e']; exact List.mem_map_of_mem hi'
  · obtain ⟨_, _, _, _, M, hM, h1, h2⟩ := K0 ρ
    rw [rows_fill hσ (steady d hd')] at hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨k, hk', e', hb⟩ := at_ r hr'
    have := (h2 k (lo.symm ▸ hk') hb).2
    simpa only [rs', List.getElem_map, e'] using this

theorem NamesOk.off {W : Name → Prop} (h : OffStack m m') (H : NamesOk Φ W m) : NamesOk Φ W m' := by
  have e : ∀ a, nameOf m' a = nameOf m a := fun a => h.fixes.name a
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  constructor <;> simp only [e, h .gl (by decide), h .nm (by decide), h .gc (by decide)] <;> assumption

theorem fresh_num : ∀ L : List Name, ∃ b, ∀ k ≥ b, Name.num .anonymous k ∉ L
  | [] => ⟨0, fun _ _ => List.not_mem_nil⟩
  | x :: L => by
    obtain ⟨b, h⟩ := fresh_num L
    by_cases hx : ∃ j, x = Name.num .anonymous j
    · obtain ⟨j, rfl⟩ := hx
      refine ⟨b + j + 1, fun k hk hm => (List.mem_cons.mp hm).elim (fun e => ?_) (h k (by omega))⟩
      injection e; omega
    · exact ⟨b, fun k hk hm => (List.mem_cons.mp hm).elim (fun e => hx ⟨k, e.symm⟩) (h k hk)⟩

theorem NamesOk.fresh {W : Name → Prop} (H : NamesOk Φ W m) : ∃ g, W (Φ.home g) := by
  obtain ⟨b, hb⟩ := fresh_num ((List.range (rd m .gl 144 + 1)).map (nameOf m) ++ quotNames)
  have hb := hb b (Nat.le_refl _)
  exact ⟨_, H.free _ (fun h => hb (List.mem_append_right _ h)) fun a ha e =>
    absurd (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), e⟩)) hb⟩

theorem tabs_ok {W : Name → Prop} (hN : NamesOk Φ W m) {g : Name} (hg : W (Φ.home g)) {P : Fn → Stmt} {U A B : Tab} {pl gs o₁ o₂ is₁ is₂ rs₁ rs₂} (hA : (U.append A).Tells pl gs o₁ is₁ rs₁) (hB : (U.append B).Tells pl gs o₂ is₂ rs₂)
    (hAB : (U.append A).Like (U.append B)) (hW : TermsAt m) {Q : Mem → Loc → Prop}
    (hQ : ∀ V once is rs, V.Tells pl gs once is rs → (V = U.append A ∨ V = U.append B) → ∀ m₂ v, OffStack m m₂ → (∀ i < entBase, rd m₂ .st i = rd m .st i) → V.Lies m₂ →
      (∀ x, 13 ≤ x → v x = l x) → (v 0 ≠ 0 → HintsOk Φ W m₂ (fun k => holeAt g m₂ k) V.ents) → Q m₂ v) :
    wp P (fun _ => True) n (tabsP U A B) Q m l := by
  have rest : ∀ {V : Tab} {once is rs}, V.Tells pl gs once is rs → (V = U.append A ∨ V = U.append B) → (U.append A).Like V → ∀ {m₂}, OffStack m m₂ →
      (∀ i < entBase, rd m₂ .st i = rd m .st i) → V.Lies m₂ → wp P (fun _ => True) n (12 ≔ #(U.append A).ents.length ;; tableP) Q m₂ l := by
    intro V once is rs hV h ⟨e1, _⟩ m₂ hO hs hL
    have S := Tab.small hV.fits
    have hfit : fitsAll V.bytes V.ents 0 = true := by
      have := hV.fits
      simp only [Tab.fits, Bool.and_eq_true] at this
      exact this.1.1.1.1.1.2
    rw [← e1]
    exact wp_seq (wp_set (table_ok (σ := fun k => holeAt g m₂ k) (hO.terms hW) (hN.off hO) hL.bytes hL.ents (by have := S.ents; omega) hfit
      hg (fun _ => rfl) rfl fun v₂ k0 h0 => hQ V once is rs hV h m₂ v₂ hO hs hL (fun x hx => (k0 x (by omega)).trans (ite_eq_right (by omega))) h0))
  refine wp_seq (puts_ok (Tab.rising (U := .empty) (V := U) (Tab.small hA.fits).words.left) fun m₁ g1 g2 g3 => wp_seq (wp_ite (fun _ => ?_) fun _ => ?_))
  · refine puts_ok (Tab.rising (Tab.small hA.fits).words) fun m₂ f1 f2 f3 => rest hA (.inl rfl) ⟨rfl, rfl, rfl, rfl⟩ (OffStack.trans g1 f1)
      (fun i hi => (f2 i (by unfold entBase at hi; omega) (.inl hi)).trans (g2 i (by unfold entBase at hi; omega) (.inl hi)))
      (Tab.lies_append (Tab.small hA.fits) g3 f2 f3)
  · refine puts_ok (Tab.rising (Tab.small hB.fits).words) fun m₂ f1 f2 f3 => rest hB (.inr rfl) hAB (OffStack.trans g1 f1)
      (fun i hi => (f2 i (by unfold entBase at hi; omega) (.inl hi)).trans (g2 i (by unfold entBase at hi; omega) (.inl hi)))
      (Tab.lies_append (Tab.small hB.fits) g3 f2 f3)

end Soulgem.R
