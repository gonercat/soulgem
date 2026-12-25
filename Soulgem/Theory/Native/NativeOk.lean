module

public import Soulgem.Theory.Native.RowsWOk

/-! The whole check: an answer other than 0 means that every item holds, and every row at the numbers `ρ`. -/

@[expose] public section

namespace Soulgem.R

open Metalean Soulgem.Tree

variable {Φ : Table} {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost} {l : Loc} {Q : Mem → Loc → Prop} {ρ : Nat → Nat} {q I : Nat}

section
variable {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {nm : Nat → Name}

def NumAt (B : Blocks Φ) (ρ : Nat → Nat) (q : Nat) (m : Mem) (G : Ghost) (j : Nat) : Prop :=
  Is m (rd m .st (q + j)) ∧ ∀ W : Named B, Fill m G W (rd m .st (q + j)) (Tree.num (ρ j))

theorem NumAt.rest {d j : Nat} (h : NumAt B ρ q m G j) (hI : Inv m G B) (R : StackRest B d m G m' G') (hd : q + j < d) : NumAt B ρ q m' G' j := by
  unfold NumAt
  rw [R.st _ hd]
  exact ⟨R.grow.is h.1, fun W => (h.2 W).fwd R.grow hI.vals h.1⟩

theorem rows_ok (he : ∀ k < n, EvalSpec B (prog Y) k .eval) (ha : ∀ k < n, ApplySpec B (prog Y) k) (hv : ∀ k < n, LevelsSpec B (prog Y) k)
    (hr : ∀ k < n, CredSpec B (prog Y) k) (hn : ∀ k < n, ConvSpec B (prog Y) k) (hs : ∀ k < n, RedSameSpec B (prog Y) k) (hself : ∀ k < n, SelfSpec nm B (prog Y) k)
    (hbase : ∀ k < n, BaseSpec B (prog Y) k) (hin : ∀ k < n, InternSpec B (prog Y) k) (hI : Inv m G B) (room : q + nativeRoom ≤ vsp m)
    {h : Nat} (l1 : l 1 = q) (l2 : l 2 = h) (ho : l 3 < 2 ^ 32) (hnum : ∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j))) {rs : List SRow}
    (hp : ∀ k (hk : k < rs.length), SRowAt B m G q (h + 5 * k) rs[k]) (hf : ∀ r ∈ rs, r.Fine B)
    (hQ : ∀ m' G' l', StackRest B q m G m' G' → LocsEq [0, 1, 2, 3, 16] l l' → (l' 6 ≠ 0 → l 6 ≠ 0 ∧ ∀ r ∈ rs, r.At B ρ) → Q m' l') :
    wp (prog Y) (fun _ => True) n (rowsP rs.length) Q m l := by
  have hv31 := hI.vsp
  have room' : q + 4096 ≤ vsp m := room
  refine wp_seq (wp_need fun h0 => ?_)
  have h0 : rd m .dw (l 3) = 0 := h0
  have n0 : namesAt nm m (l 3) = [] := by simp only [Levels.names, h0, List.range_zero, List.map_nil]
  refine wp_seq (call_of (fun k hk => hself k hk m G (l 3) hI ho) ?_)
  rintro m₁ I ⟨G₁, us, S₁, hI32, i₁, hpar⟩
  rw [n0] at i₁ hpar
  obtain rfl : us = [] := List.length_eq_zero_iff.mp hpar.length
  refine wp_seq (call_of (fun k hk => hbase k hk m₁ G₁ I (S₁ 0).inv (by rw [i₁]; rfl) hI32) ?_)
  rintro m₂ z ⟨G₂, E, τ, S₂, -, c₂⟩
  have S := (S₁ 0).trans S₂ (Nat.le_refl _)
  have g₂ : Rig B q I m₂ G₂ := ⟨S.inv, by rw [S.vsp]; exact room, ⟨E, c₂.frame fun i hi => hi.elim⟩, S₂.grow.ghost.inst i₁, hI32⟩
  have R₂ : StackRest B q m G m₂ G₂ := S.rest (by omega)
  refine wp_seq (wp_set ?_)
  rw [show Exp.eval m₂ (set (set l 4 I) 7 z) #0 = 0 from rfl]
  have K₂ : LocsEq [0, 1, 2, 3, 6, 16] l (set (set (set l 4 I) 7 z) 5 0) :=
    (((LocsEq.refl _ l).set (by decide)).set (by decide)).set (by decide)
  refine wp_seq (wp_loop (fun m' v => ∃ G', Rig B q I m' G' ∧ StackRest B q m G m' G' ∧ LocsEq [0, 1, 2, 3, 6, 16] l v ∧ v 4 = I ∧ v 5 ≤ 3 ∧
    ∀ j < v 5, NumAt B ρ q m' G' j) ⟨G₂, g₂, R₂, K₂, rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ ?_ ?_)
  · rintro k hk m' v ⟨G', g, R, K, v4, -, hN⟩ h5
    have h5 : v 5 < 3 := h5
    have b1 := (K 1 (by decide)).trans l1
    refine wp_seq (call_of (R := fun m'' r => ∃ G'', (∀ F, Step m' G' B m'' G'' F) ∧ Is m'' r ∧ kind m'' r = 13 ∧ rd m'' .va r = 0 ∧
      rd m'' .vb r = v 5) (fun j hj => ?_) ?_)
    · have := hin j (by omega) m' G' (13 * 2 ^ 28) 0 (v 5) 0 0 g.inv (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
        (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun m₀ w _ k1 _ k3 k4 _ _ => by
          have k1 : kind m₀ w = 13 := k1
          exact .leaf (by omega) (.inr k1) (by rw [k1, k3, k4]; exact R.grow.ghost.leaf (hnum _ h5)) (num_closed _))
      exact wp_mono this fun _ _ ⟨G'', S, a, b, _, c, d, _⟩ => ⟨G'', S, a, b, c, d⟩
    rintro m'' r ⟨G'', S, i1, i2, i3, i4⟩
    refine wp_seq (wp_store (wp_set ?_))
    have g' := g.step (S 1)
    have := g'.lt
    rw [show Exp.eval m'' (set v 7 r) (&1 ⊞ &5) = q + v 5 by
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, b1]; omega, show Exp.eval m'' (set v 7 r) &7 = r from rfl,
      show ∀ m₀, Exp.eval m₀ (set v 7 r) (&5 ⊞ #1) = v 5 + 1 from fun m₀ => by simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false]; omega]
    have r32 : r < 2 ^ 32 := by have := g'.inv.is_lt i1; omega
    have R1 : StackRest B (q + v 5) m' G' m'' G'' := (S 0).rest (by have := g.room; unfold nativeRoom at this; omega)
    have R2 : StackRest B (q + v 5) m'' G'' (wr m'' .st (q + v 5) r) G'' := .store g'.inv (Nat.le_refl _) (by omega)
    have R12 := R1.trans R2 (Nat.le_refl _)
    refine ⟨G'', g'.store (by omega), R.trans (R12.mono (by omega)) (Nat.le_refl _), (K.set (by decide)).set (by decide), v4, h5, fun j hj => ?_⟩
    have hj : j < v 5 + 1 := hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (hN j hj).rest g.inv R12 (by omega)
    · unfold NumAt
      rw [rd_wr_same, Nat.mod_eq_of_lt (show r < Col.size .st from r32)]
      refine ⟨R2.grow.is i1, fun W => Fill.fwd R2.grow g'.inv.vals (.leaf (by omega) (.inr i2) ?_ (num_closed _)) i1⟩
      rw [i2, i3, i4]; exact (S 0).grow.ghost.leaf (R.grow.ghost.leaf (hnum _ h5))
  rintro m₃ v ⟨G₃, g₃, R₃, K₃, v4, v5, hN⟩ h5
  have h5 : ¬ v 5 < 3 := h5
  have b1 := (K₃ 1 (by decide)).trans l1
  have lt := g₃.lt
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store ?_)))))
  rw [show Exp.eval m₃ v (&1 ⊞ #3) = q + 3 by simp only [Exp.eval, b1]; omega, show Exp.eval m₃ v #1 = 1 from rfl,
    show ∀ m₀, Exp.eval m₀ v (&1 ⊞ #4) = q + 4 from fun m₀ => by simp only [Exp.eval, b1]; omega, show ∀ m₀, Exp.eval m₀ v #1 = 1 from fun _ => rfl,
    show ∀ m₀, Exp.eval m₀ v (&1 ⊞ #5) = q + 5 from fun m₀ => by simp only [Exp.eval, b1]; omega, show ∀ m₀, Exp.eval m₀ v #1 = 1 from fun _ => rfl]
  have R₄ : StackRest B (q + 3) m₃ G₃ (wr m₃ .st (q + 3) 1) G₃ := .store g₃.inv (Nat.le_refl _) (by omega)
  have g₄ : Rig B q I (wr m₃ .st (q + 3) 1) G₃ := g₃.store (by omega)
  have e₄ : rd (wr m₃ .st (q + 3) 1) .st (q + 3) = 1 := rd_wr_same ..
  generalize wr m₃ .st (q + 3) 1 = m₄ at *
  have R₅ : StackRest B (q + 4) m₄ G₃ (wr m₄ .st (q + 4) 1) G₃ := .store g₄.inv (Nat.le_refl _) (by omega)
  have g₅ : Rig B q I (wr m₄ .st (q + 4) 1) G₃ := g₄.store (by omega)
  have e₅ : rd (wr m₄ .st (q + 4) 1) .st (q + 4) = 1 := rd_wr_same ..
  generalize wr m₄ .st (q + 4) 1 = m₅ at *
  have R₆ : StackRest B (q + 5) m₅ G₃ (wr m₅ .st (q + 5) 1) G₃ := .store g₅.inv (Nat.le_refl _) (by omega)
  have g₆ : Rig B q I (wr m₅ .st (q + 5) 1) G₃ := g₅.store (by omega)
  have e₆ : rd (wr m₅ .st (q + 5) 1) .st (q + 5) = 1 := rd_wr_same ..
  generalize wr m₅ .st (q + 5) 1 = m₆ at *
  have R36 := (R₄.trans R₅ (by omega)).trans R₆ (by omega)
  have f₆ : ArgCells B ρ q m₆ G₃ := ⟨fun j hj => (hN j (by omega)).rest g₃.inv R36 (by omega), fun j hj h3 => by
    rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl
    · rw [R₆.st _ (by omega), R₅.st _ (by omega)]; exact e₄
    · rw [R₆.st _ (by omega)]; exact e₅
    · exact e₆⟩
  have R05 := R₃.trans (R36.mono (d' := q) (by omega)) (Nat.le_refl _)
  refine wp_seq (wp_set ?_)
  rw [show Exp.eval m₆ v #0 = 0 from rfl]
  refine wp_loop (fun m' v => ∃ G', Rig B q I m' G' ∧ ArgCells B ρ q m' G' ∧ StackRest B q m G m' G' ∧ LocsEq [0, 1, 2, 3, 16] l v ∧ v 4 = I ∧
    v 5 ≤ rs.length ∧ (v 6 ≠ 0 → l 6 ≠ 0 ∧ ∀ k (hk : k < rs.length), k < v 5 → rs[k].At B ρ))
    ⟨G₃, g₆, f₆, R05, (K₃.sub (by decide)).set (by decide), v4, Nat.zero_le _, fun h6 =>
      ⟨by rw [← K₃ 6 (by decide)]; exact h6, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩⟩ ?_ ?_
  · rintro k hk m' v ⟨G', g, f, R, K, v4, -, hA⟩ h5
    have h5 : v 5 < rs.length := h5
    have hp := (hp _ h5).rest R
    have := hp.lt
    refine wp_seq (wp_set ?_)
    rw [show Exp.eval m' v (&2 ⊞ .mul &5 #5) = h + 5 * v 5 by simp only [Exp.eval, (K 2 (by decide)).trans l2]; omega]
    have K' : LocsEq [0, 1, 2, 3, 16] l (set v 8 (h + 5 * v 5)) := K.set (by decide)
    refine wp_seq (wp_srow (fun j hj => he j (by omega)) (fun j hj => ha j (by omega)) (fun j hj => hv j (by omega)) (fun j hj => hr j (by omega)) (fun j hj => hn j (by omega))
      (fun j hj => hs j (by omega)) g f ((K' 1 (by decide)).trans l1) v4 rfl hp (hf _ (List.getElem_mem h5)) ?_)
    intro m'' G'' v' g' f' R' K'' hA'
    have e5 : v' 5 = v 5 := K'' 5 (by decide)
    refine wp_set ?_
    rw [show Exp.eval m'' v' (&5 ⊞ #1) = v 5 + 1 by simp only [Exp.eval, e5]; omega]
    refine ⟨G'', g', f', R.trans R' (Nat.le_refl _), (K'.trans K'' (by decide)).set (by decide), (K'' 4 (by decide)).trans v4, h5, fun h6 => ?_⟩
    obtain ⟨h7, h8⟩ := hA' h6
    obtain ⟨h9, h10⟩ := hA h7
    refine ⟨h9, fun k hk hk' => ?_⟩
    have hk' : k < v 5 + 1 := hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · exact h10 k hk hk'
    · exact h8
  · rintro m' v ⟨G', g, f, R, K, v4, -, hA⟩ h5
    have h5 : ¬ v 5 < rs.length := h5
    refine hQ m' G' v R K fun h6 => ⟨(hA h6).1, fun r hr => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact (hA h6).2 k hk (by omega)

end

theorem ItemAt.same {B : Blocks Φ} {p : Nat} {j i} (h : ItemAt B m G q p j i) (e : ∀ i, rd m' .st i = rd m .st i) : ItemAt B m' G q p j i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by simp only [e]; exact h2, by simp only [e]; exact h3, by simp only [e]; exact h4⟩

theorem CondAt.same {p : Nat} {c} (h : CondAt m G p c) (e : ∀ i, rd m' .st i = rd m .st i) : CondAt m' G p c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> simp only [e] <;> assumption

theorem SRowAt.same {B : Blocks Φ} {p : Nat} {r} (h : SRowAt B m G q p r) (e : ∀ i, rd m' .st i = rd m .st i) : SRowAt B m' G q p r := by
  obtain ⟨h1, h2, h3, g1, g2, h4, h5, h6, h7⟩ := h
  exact ⟨h1, by simp only [e]; exact h2, by simp only [e]; exact h3, by simp only [e]; exact g1, by simp only [e]; exact g2, by simp only [e]; exact h4, by simp only [e]; exact h5,
    by simp only [e]; exact h6, fun i hi hn => (h7 i hi (by simp only [e] at hn; exact hn) |>.same e |> fun x => by simp only [e]; exact x)⟩

theorem size_step {B : Blocks Φ} [Tabs B] {x : Nat} (hI : Inv m G B) (hx : x ≤ 2 ^ 31) : Inv (wr m .gl 3 x) G B ∧ Grow m G (wr m .gl 3 x) G ∧
    vsp (wr m .gl 3 x) = x ∧ ∀ i, rd (wr m .gl 3 x) .st i = rd m .st i := by
  have e : vsp (wr m .gl 3 x) = x := (rd_wr_same ..).trans (Nat.mod_eq_of_lt (by show x < 2 ^ 64; omega))
  have := hI.quiet (m' := wr m .gl 3 x) (fun c _ _ h3 j => rd_wr_col h3 ..) (fun i h3 h32 => rd_wr_ne _ _ _ (by omega)) (by rw [e]; exact hx)
  exact ⟨this.1, this.2, e, fun i => rd_wr_col (by decide) ..⟩

structure NativeCalls (nm : Nat → Name) (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (n : Nat) : Prop where
  nall : NallSpec C.B P n
  shut : ShutSpec C P n
  eval : EvalSpec C.B P n .eval
  apply : ApplySpec C.B P n
  levels : LevelsSpec C.B P n
  cred : CredSpec C.B P n
  conv : ConvSpec C.B P n
  same : RedSameSpec C.B P n
  self : SelfSpec nm C.B P n
  base : BaseSpec C.B P n
  intern : InternSpec C.B P n

/-- 0 the items, 1 the first free cell, 2 the rows, 3 an empty list of level parameters. -/
theorem wp_native {Y : Fn → Stmt} {nm : Nat → Name} {C : Fixed Φ} [Tabs C.B] [Forms C.B] [KinHost C.B] (H : RecHost nm C) {is : List Item} {rs : List SRow}
    (hc : ∀ k < n, NativeCalls nm C (prog Y) k) (hI : Inv m G C.B) {h r : Nat} {l₀ : Loc}
    (b0 : l₀ 0 = h) (b1 : l₀ 1 = q) (b2 : l₀ 2 = r) (hq : q < 2 ^ 31) (ho : l₀ 3 < 2 ^ 32) (hnum : ∀ j < 3, G.leaf 13 0 j = some (Tree.num (ρ j)))
    (hi : ∀ k (hk : k < is.length), ItemAt C.B m G q (h + 5 * k) (if k = 0 then none else is[k - 1]?) is[k])
    (hr : ∀ k (hk : k < rs.length), SRowAt C.B m G q (r + 5 * k) rs[k])
    (hf : (∀ i ∈ is, i.Passed C.B) → ∀ r ∈ rs, r.Fine C.B) :
    wp (prog Y) (fun _ => True) n (nativeP is.length rs.length) (fun m' l => ∃ G', Inv m' G' C.B ∧ Grow m G m' G' ∧ vsp m' = vsp m ∧
      (∀ i < q, rd m' .st i = rd m .st i) ∧ (l 0 ≠ 0 → (∀ i ∈ is, i.Passed C.B) ∧ ∀ r ∈ rs, r.At C.B ρ)) m l₀ := by
  have hv := hI.vsp
  refine wp_seq (wp_set ?_)
  rw [show Exp.eval m l₀ (R.C 3) = vsp m from rfl]
  have a16 : set l₀ 16 (vsp m) 16 = vsp m := rfl
  have a1 : set l₀ 16 (vsp m) 1 = q := b1
  have a0 : set l₀ 16 (vsp m) 0 = h := b0
  have a2 : set l₀ 16 (vsp m) 2 = r := b2
  have a3 : set l₀ 16 (vsp m) 3 < 2 ^ 32 := ho
  generalize set l₀ 16 (vsp m) = l at *
  have e1 : ∀ m₀, Exp.eval m₀ l (&1 ⊞ #nativeRoom) = q + nativeRoom := fun m₀ => by
    simp only [Exp.eval, a1, nativeRoom]; omega
  refine wp_seq (wp_need fun h1 => wp_seq (wp_store ?_))
  have h1 : q + nativeRoom < 2 ^ 31 := by simpa only [Cnd.holds, e1, show ∀ k, Exp.eval m l (.lit k) = k from fun _ => rfl] using h1
  rw [e1, show Exp.eval m l #3 = 3 from rfl]
  obtain ⟨I₁, G₁, v₁, s₁⟩ := size_step hI (Nat.le_of_lt h1)
  generalize wr m .gl 3 (q + nativeRoom) = m₁ at *
  refine wp_seq (wp_need fun h2 => wp_seq (wp_store ?_))
  have he := epoch_lt I₁
  have h2 : ¬ (rd m₁ .gl 4 * 2 ^ 32 % 2 ^ 64 + (2 ^ 32 - 1)) % 2 ^ 64 < rd m₁ .gl 96 := h2
  rw [row_lt he (by decide)] at h2
  have S₂ := limit_step H I₁ (r := 2 ^ 32 - 1) (by decide) (Nat.not_lt.mp h2) 0
  rw [show Exp.eval m₁ l (epochRowE #(2 ^ 32 - 1)) = epoch m₁ * 2 ^ 32 + (2 ^ 32 - 1) from
      epochRow_eval (r := 2 ^ 32 - 1) he (by decide),
    show Exp.eval m₁ l #96 = 96 from rfl]
  have s₂ : ∀ i, rd (wr m₁ .gl 96 (epoch m₁ * 2 ^ 32 + (2 ^ 32 - 1))) .st i = rd m .st i := fun i => (rd_wr_col (by decide) ..).trans (s₁ i)
  generalize wr m₁ .gl 96 (epoch m₁ * 2 ^ 32 + (2 ^ 32 - 1)) = m₂ at *
  have v₂ : vsp m₂ = q + nativeRoom := S₂.vsp.trans v₁
  have hall : ∀ {m G}, Inv m G C.B → Stated nm C m G := fun h => (H.get h.tabs).toStated
  have fin : ∀ m' G' l' (X : Prop), StackRest C.B q m₂ G m' G' → l' 16 = vsp m → (l' 6 ≠ 0 → X) →
      wp (prog Y) (fun _ => True) n (.seq (.store .gl #3 &16) (.set 0 &6)) (fun m' l => ∃ G', Inv m' G' C.B ∧ Grow m G m' G' ∧ vsp m' = vsp m ∧
        (∀ i < q, rd m' .st i = rd m .st i) ∧ (l 0 ≠ 0 → X)) m' l' := by
    intro m' G' l' X R h16 hX
    refine wp_seq (wp_store (wp_set ?_))
    rw [show Exp.eval m' l' &16 = vsp m from h16, show Exp.eval m' l' #3 = 3 from rfl]
    obtain ⟨I₃, G₃, v₃, s₃⟩ := size_step R.inv hv
    exact ⟨G', I₃, ((G₁.trans S₂.grow).trans R.grow).trans G₃, v₃, fun i hi => (s₃ i).trans ((R.st i hi).trans (s₂ i)), hX⟩
  refine wp_seq (items_ok (fun k hk => (hc k hk).nall) (fun k hk => (hc k hk).shut) hall S₂.inv a1 a0 hq a3
    (fun k hk => (hi k hk).same s₂) (by rw [v₂]; exact Nat.le_add_right _ _) fun m₃ G₃ l₃ R₃ K₃ h₃ => ?_)
  refine wp_seq (wp_when (fun h6 => ?_) fun h6 => ?_)
  · have h₃ := h₃ h6
    refine rows_ok (fun k hk => (hc k hk).eval) (fun k hk => (hc k hk).apply) (fun k hk => (hc k hk).levels) (fun k hk => (hc k hk).cred)
      (fun k hk => (hc k hk).conv) (fun k hk => (hc k hk).same) (fun k hk => (hc k hk).self) (fun k hk => (hc k hk).base) (fun k hk => (hc k hk).intern) R₃.inv
      (Nat.le_of_eq (R₃.vsp.trans v₂).symm) ((K₃ 1 (by decide)).trans a1) ((K₃ 2 (by decide)).trans a2) (by rw [K₃ 3 (by decide)]; exact a3)
      (fun j hj => ((G₁.trans S₂.grow).trans R₃.grow).ghost.leaf (hnum j hj)) (fun k hk => ((hr k hk).same s₂).rest R₃) (hf h₃)
      fun m₄ G₄ l₄ R₄ K₄ h₄ => ?_
    exact fin m₄ G₄ l₄ _ (R₃.trans R₄ (Nat.le_refl _)) ((K₄ 16 (by decide)).trans ((K₃ 16 (by decide)).trans a16)) fun h => ⟨h₃, (h₄ h).2⟩
  · have h6 : l₃ 6 = 0 := Classical.not_not.mp h6
    exact fin m₃ G₃ l₃ _ R₃ ((K₃ 16 (by decide)).trans a16) fun h => absurd h6 h

end Soulgem.R
