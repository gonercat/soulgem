module

public import Soulgem.Theory.Native.NatPuts
public import Soulgem.Theory.Native.FillItems

/-! One run of the check for the native operations. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)
open Soulgem.Tree

variable {Φ : Table} {n : Nat} {m m' : Mem} {G : Ghost} {l : Loc} {σ : Nat → Tree}

def holeEnts : List Ent := [.hole 0, .hole 0, .hole 0, .hole 0, .hole 0, .hole 1, .hole 1, .hole 1, .hole 1, .hole 0, .hole 0, .hole 0]

structure Tab.Tells (T : Tab) (once : Bool) (is : List Item) (rs : List SRow) : Prop where
  fits : T.fits = true
  items : T.itemsFrom none T.items = some is
  rows : T.rowsFrom T.rows = some (rs.map rawRow)
  allItems : ∀ i ∈ allItems markers once, i ∈ is
  allRows : ∀ r, r ∈ allRows markers once ↔ r ∈ rs
  holes : (T.ents.drop 1).take 12 = holeEnts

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
variable {T : Tab} {h : Nat → Nat} {s : Nat} {B : Blocks Φ}

def TermsOf (B : Blocks Φ) (T : Tab) (h : Nat → Nat) (σ : Nat → Tree) (G : Ghost) : Prop := ∀ a t, a < T.ents.length → T.term a = some t →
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

def nativeAll (e : Nat) (T : Tab) : Stmt :=
  17 ≔ C 3 ;; when (C 3 ≺ #(2 ^ 31 - 2 ^ 14) ⋏ L .st #hintBase ≐ #0) (
    18 ≔ hintE #e ;; 12 ≔ &17 ;; layP T.items.length T.rows.length T.pairs.length ;; 0 ≔ &12 ;; 1 ≔ &15 ;; 2 ≔ &13 ;; 3 ≔ &18 ;;
    nativeP T.items.length T.rows.length)

def Tab.Like (T U : Tab) : Prop := U.ents.length = T.ents.length ∧ U.items.length = T.items.length ∧ U.rows.length = T.rows.length ∧
  U.pairs.length = T.pairs.length

theorem holes_ok {T : Tab} {once is rs} (hT : T.Tells once is rs) {W : Name → Prop} (h : HintsOk Φ W m σ T.ents) {i : Nat} (hi : i < 12) (hn : hintOf m (1 + i) ≠ absent) :
    rd m .mk (hintOf m (1 + i)) % 2 ^ 31 ≤ if 5 ≤ i ∧ i < 9 then 1 else 0 := by
  have e : T.ents[1 + i]? = holeEnts[i]? := by
    rw [← hT.holes, List.getElem?_take_of_lt hi, List.getElem?_drop]
  refine h.holes (1 + i) _ (e.trans ?_) hn
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

theorem native_run {Y : Fn → Stmt} {nm : Nat → Name} {C : Fixed Φ} (T : (Nat → Nat) → Tabs C.B)
    (F : ∀ ρ, @Forms Φ C.B (T ρ)) (K : ∀ ρ, @KinHost Φ C.B (T ρ)) (H : ∀ ρ, @RecHost Φ nm C (T ρ)) {W V : Tab} {e : Nat} (hP : prog Y .native = nativeAll e W)
    {once is rs} (hV : V.Tells once is rs) (hWV : W.Like V) (hL : V.Lies m) (hR : HintsOk Φ (Away C.B) m σ V.ents) {g : Name} (hσd : (fun k => holeAt g m k) = σ)
    (hc : ∀ ρ, ∀ k < n, @NativeCalls Φ nm C (T ρ) (prog Y) k)
    (hI : ∀ ρ, ∃ G, @Inv Φ m G C.B (T ρ) ∧ (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) ∧ ∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) :
    Runs (prog Y) n .native [] m fun m' x => (∀ ρ G, @Inv Φ m G C.B (T ρ) → (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) →
        (∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) → ∃ G', @Inv Φ m' G' C.B (T ρ) ∧ Grow m G m' G') ∧ vsp m' = vsp m ∧
      (∀ i < vsp m, rd m' .st i = rd m .st i) ∧ (x ≠ 0 → Certs C.B) := by
  obtain ⟨e1, e2, e3, e4⟩ := hWV
  unfold Runs
  rw [hP]
  unfold nativeAll
  rw [← e2, ← e3, ← e4]
  refine wp_seq (wp_set (wp_ite (fun ⟨hv, h00⟩ => ?_) fun _ => wp_skip ⟨fun _ G hI _ _ => ⟨G, hI, .refl m G⟩, rfl, fun _ _ => rfl, fun h => absurd rfl h⟩))
  have hv : vsp m < 2 ^ 31 - 2 ^ 14 := hv
  have h00 : hintOf m 0 = 0 := h00
  have S := Tab.small hV.fits
  have hσ : ∀ i, (σ i).atoms = ∅ := fun i => by subst hσd; dsimp only [holeAt]; split <;> [rfl; exact treeOf_atoms ..]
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
  have reads : ∀ i < 12, ∀ j, (σ i).reads j → 5 ≤ i ∧ i < 9 ∧ j = 0 := fun i hi j hj => by
    by_cases ha : hintOf m (1 + i) = absent
    · rw [← hσd, show (fun k => holeAt g m k) i = holeAt g m i from rfl, holeAt, ite_eq_left ha] at hj; exact hj.elim
    have b := holes_ok hV hR hi ha
    have hl : 1 + i < V.ents.length := by
      have := congrArg List.length hV.holes
      rw [List.length_take, List.length_drop, show holeEnts.length = 12 from rfl] at this; omega
    have e : V.ents[1 + i]? = holeEnts[i]? := by rw [← hV.holes, List.getElem?_take_of_lt hi, List.getElem?_drop]
    have t : meanAt V.ents (1 + i) = .tree (marker i) := by
      rw [meanAt_eq hl]
      rw [List.getElem?_eq_getElem hl] at e
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rw [Option.some.inj e]; rfl
    have d := (hR.ids _ hl).id ha
    rw [t] at d
    obtain ⟨G, hI, -, hT⟩ := hI fun _ => 0
    let _ := T fun _ => 0
    have w := d.2.1
    have M := (hI.terms _ _ (hT _ d.1 w)).mask
    have eσ : σ i = treeOf m (hintOf m (1 + i)) := by rw [← hσd, show (fun k => holeAt g m k) i = holeAt g m i from rfl, holeAt, ite_eq_right ha]
    rw [eσ] at hj
    generalize rd m .mk (hintOf m (1 + i)) = w at *
    have small : w % 2 ^ 31 ≤ 1 := by split at b <;> omega
    have bit : ∀ k < 31, w.testBit k = (w % 2 ^ 31).testBit k := fun k hk => by rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
    have high : ∀ k, 0 < k → k < 31 → w.testBit k = false := fun k h1 h2 => by
      rw [bit k h2]; exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt small (Nat.one_lt_two_pow (by omega)))
    obtain ⟨j1, j2⟩ := (M (high 30 (by decide) (by decide)) j).mp hj
    have j0 : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · rw [high j h (by omega)] at j2; cases j2
    subst j0
    by_cases h5 : 5 ≤ i ∧ i < 9
    · exact ⟨h5.1, h5.2, rfl⟩
    · rw [ite_eq_right h5] at b
      rw [bit 0 (by decide), Nat.le_zero.mp b] at j2; simp at j2
  have hOk : (holesOf σ).Ok := {
    gcd := fun i hi => ⟨hσ _, fun j hj => by have := reads i (by omega) j hj; omega⟩
    dom := ⟨hσ _, fun j hj => by have := reads 4 (by decide) j hj; omega⟩
    bit := fun i hi => ⟨hσ _, fun j hj => (reads (5 + i) (by omega) j hj).2.2⟩
    fn := fun o => by
      cases o
      · exact ⟨hσ _, fun j hj => by have := reads 9 (by decide) j hj; omega⟩
      · exact ⟨hσ _, fun j hj => by have := reads 10 (by decide) j hj; omega⟩
      · exact ⟨hσ _, fun j hj => by have := reads 11 (by decide) j hj; omega⟩ }
  have li : V.items.length = (is.map (itemFill σ)).length := by rw [List.length_map]; exact spec.1.symm
  have lr : V.rows.length = (rs.map (rowFill σ)).length := by
    have := (Tab.rowsFrom_spec hV.rows).1; rw [List.length_map] at this ⊢; exact this.symm
  have allI : (∀ i ∈ is.map (itemFill σ), i.Passed C.B) → ∀ i ∈ allItems (holesOf σ) once, i.Holds C.B := fun h i hi => by
    refine Item.Passed.holds ?_ (allItems_closed hOk i hi)
    rw [allItems_fill hσ] at hi
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
    exact h _ (List.mem_map_of_mem (hV.allItems i' hi'))
  have allR : ∀ r, r ∈ allRows (holesOf σ) once ↔ r ∈ rs.map (rowFill σ) := fun r => by
    rw [allRows_fill hσ, List.mem_map, List.mem_map]
    exact exists_congr fun a => and_congr_left fun _ => hV.allRows a
  have one : ∀ ρ G, @Inv Φ m G C.B (T ρ) → (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) →
      (∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) →
      wp (prog Y) (fun _ => True) n (nativeP V.items.length V.rows.length) (fun m' l => ∃ G', @Inv Φ m' G' C.B (T ρ) ∧ Grow m G m' G' ∧ vsp m' = vsp m ∧
        (∀ i < vsp m, rd m' .st i = rd m .st i) ∧ (l 0 ≠ 0 → (∀ i ∈ is.map (itemFill σ), i.Passed C.B) ∧ ∀ r ∈ rs.map (rowFill σ), r.At C.B ρ)) m₃
        (R.set (R.set (R.set (R.set v₃ 0 (v₃ 12)) 1 (v₃ 15)) 2 (v₃ 13)) 3 (v₃ 18)) := by
    intro ρ G hI hnum hT
    let _ := T ρ
    let _ := F ρ
    obtain ⟨I₃, G₃, V₃⟩ := O₃.inv hI
    rw [li, lr]
    refine wp_mono (wp_native (H ρ) (hc ρ) I₃ (h := vsp m) (r := vsp m + V.items.length * 5)
      (q := vsp m + V.items.length * 5 + V.rows.length * 5 + V.pairs.length * 2) z12 z15 z13
      (by have := S.items; have := S.rows; have := S.pairs; omega) b18 hnum (fun k hk => itemAt_of S L₃ (hG hT) hV.items k hk)
      (fun k hk => rowAt_of hσ S L₃ (hG hT) hV.rows k hk) fun h r hr => allRows_fine hOk C.laws (allI h) r ((allR r).mpr hr)) ?_
    rintro m₄ v₄ ⟨G₄, I₄, W₄, V₄, s₄, h₄⟩
    exact ⟨G₄, I₄, G₃.trans W₄, V₄.trans V₃, fun i hi => (s₄ i (by omega)).trans (s₃ i hi), h₄⟩
  have ne := fun ρ => Nonempty.intro (Subtype.mk (p := fun G => @Inv Φ m G C.B (T ρ) ∧ (∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) ∧
    ∀ c, c < 2 ^ 30 → Wf m c → G.term c = some (treeOf m c)) _ (hI ρ).choose_spec)
  have all := wp_forall ⟨fun _ => 0⟩ fun ρ => wp_forall (ne ρ) fun G => one ρ G.1 G.2.1 G.2.2.1 G.2.2.2
  refine wp_mono all fun m' l' K => ?_
  have K0 := fun ρ => K ρ ⟨_, (hI ρ).choose_spec⟩
  obtain ⟨_, -, -, v, s, -⟩ := K0 fun _ => 0
  exact ⟨fun ρ G a b c => let ⟨G', i, g, _⟩ := K ρ ⟨G, a, b, c⟩; ⟨G', i, g⟩, v, s, fun hx =>
    certs_of_items hOk (let ⟨_, _, _, _, _, h⟩ := K0 fun _ => 0; allI (h hx).1) fun ρ r hr =>
      let ⟨_, _, _, _, _, h⟩ := K0 ρ; (h hx).2 r ((allR r).mp hr)⟩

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

theorem tabs_ok {W : Name → Prop} (hN : NamesOk Φ W m) {g : Name} (hg : W (Φ.home g)) {P : Fn → Stmt} {U A B : Tab} {o₁ o₂ is₁ is₂ rs₁ rs₂} (hA : (U.append A).Tells o₁ is₁ rs₁) (hB : (U.append B).Tells o₂ is₂ rs₂)
    (hAB : (U.append A).Like (U.append B)) (hW : TermsAt m) {Q : Mem → Loc → Prop}
    (hQ : ∀ V once is rs, V.Tells once is rs → (V = U.append A ∨ V = U.append B) → ∀ m₂ v, OffStack m m₂ → (∀ i < entBase, rd m₂ .st i = rd m .st i) → V.Lies m₂ →
      (∀ x, 13 ≤ x → v x = l x) → (v 0 ≠ 0 → HintsOk Φ W m₂ (fun k => holeAt g m₂ k) V.ents) → Q m₂ v) :
    wp P (fun _ => True) n (tabsP U A B) Q m l := by
  have rest : ∀ {V : Tab} {once is rs}, V.Tells once is rs → (V = U.append A ∨ V = U.append B) → (U.append A).Like V → ∀ {m₂}, OffStack m m₂ →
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
