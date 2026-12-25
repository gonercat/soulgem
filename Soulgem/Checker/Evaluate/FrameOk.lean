module

public import Soulgem.Checker.Evaluate.ScopeOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem cx_step (h : Inv m G B) {i F v : Nat} (hi : F ≤ i) (h32 : i < 2 ^ 32) :
    Step m G B (wr m .cx i v) G F := by
  have q := h.quiet (m' := wr m .cx i v) (fun c h1 _ _ j => by simp [rd_wr, h1])
    (fun j _ _ => by simp [rd_wr]) (by simpa [vsp, rd_wr] using h.vsp)
  refine ⟨q.1, q.2, fun j hj => ?_, fun j _ => by simp [rd_wr], by simp [vsp, rd_wr], by
    simp [epoch, rd_wr]⟩
  rw [rd_wr, ite_eq_right]; rintro ⟨-, h2⟩; omega

theorem cx_all (S : ∀ F, Step m G B m' G' F) (i : Nat) : rd m' .cx i = rd m .cx i :=
  (S (i + 1)).cx i (Nat.lt_succ_self i)

theorem st_step (h : Inv m G B) {i F v : Nat} (hi : vsp m ≤ i) (h32 : i < 2 ^ 32) :
    Step m G B (wr m .st i v) G F := by
  have q := h.quiet (m' := wr m .st i v) (fun c _ h1 _ j => by simp [rd_wr, h1])
    (fun j _ _ => by simp [rd_wr]) (by simpa [vsp, rd_wr] using h.vsp)
  refine ⟨q.1, q.2, fun j _ => by simp [rd_wr], fun j hj => ?_, by simp [vsp, rd_wr], by
    simp [epoch, rd_wr]⟩
  rw [rd_wr, ite_eq_right]; rintro ⟨-, h2⟩; omega

theorem wp_noPair {P : Fn → Stmt} {T : Mem → Prop} {n : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (hQ : ∀ m', Inv m' G B → Q m' l) :
    wp P T n noPair Q m l := wp_store (hQ _ (st_step (F := 0) hI hI.vsp (by decide)).inv)

variable {F : Nat} {M M' : Nat → Prop} {E E' : Nat → Nat} {I : Nat}

theorem Frame.bind (h : Frame m G F M E I) (hF : F < 2 ^ 32) {r v : Nat} (hr : r < 2 ^ 32)
    (hv : v < 2 ^ 32) (hh : G.hist r = some (pushN v E', I)) (hE : ∀ j, M j → E' j = E j)
    (h0 : M' 0 → Is m v) (h1 : ∀ i, M' (i + 1) → M i) :
    Frame (wr m .cx F (r * 2 ^ 32 + v)) G (F + 1) M' (pushN v E) I := by
  obtain ⟨-, c1, c2, c3⟩ := cell_eval hr hv
  have top : rd (wr m .cx F (r * 2 ^ 32 + v)) .cx F = r * 2 ^ 32 + v := by
    rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt c3
  have old : ∀ i < F, rd (wr m .cx F (r * 2 ^ 32 + v)) .cx i = rd m .cx i := fun i hi => by
    rw [rd_wr, ite_eq_right]; rintro ⟨-, h2⟩; omega
  have is : ∀ {x}, Is m x → Is (wr m .cx F (r * 2 ^ 32 + v)) x := fun h => by
    simpa [Is, nv, rd_wr] using h
  have ag : ∀ j, M' j → pushN v E' j = pushN v E j
    | 0, _ => rfl
    | j + 1, hj => hE j (h1 j hj)
  refine ⟨Nat.succ_pos F, fun i hi => ?_, ⟨_, by rw [Nat.add_sub_cancel, top, c1]; exact hh, ag⟩⟩
  cases i with
  | zero =>
    refine ⟨by omega, by rw [Nat.add_sub_cancel, Nat.sub_zero, top, c2]; rfl, is (h0 hi), _,
      by rw [Nat.add_sub_cancel, Nat.sub_zero, top, c1]; exact hh, fun j hj => ?_⟩
    rw [Nat.zero_add] at hj ⊢; exact ag j hj
  | succ i =>
    obtain ⟨a1, a2, a3, E₁, a4, a5⟩ := h.var i (h1 i hi)
    rw [show F + 1 - 1 - (i + 1) = F - 1 - i by omega, old _ (by omega)]
    refine ⟨by omega, a2, is a3, E₁, a4, fun j hj => ?_⟩
    rw [show i + 1 + j = i + j + 1 by omega] at hj ⊢
    exact a5 j (h1 _ hj)

def pushes (vs : List Nat) (E : Nat → Nat) : Nat → Nat := vs.foldl (fun E v => pushN v E) E

theorem vec_succ (m : Mem) (p k : Nat) : vec m p (k + 1) = vec m p k ++ [rd m .st (p + k)] := by
  simp [vec, List.range_succ]

theorem pushes_succ (m : Mem) (p k : Nat) (E) :
    pushes (vec m p (k + 1)) E = pushN (rd m .st (p + k)) (pushes (vec m p k) E) := by
  rw [vec_succ, pushes, List.foldl_append]; rfl

theorem vec_step (S : Step m G B m' G' F) {p k : Nat} (h : p + k ≤ vsp m) : vec m' p k = vec m p k := by
  refine List.map_congr_left fun j hj => S.st _ ?_
  have := List.mem_range.mp hj; omega

theorem wp_binds {g p k i v s : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hs : ∀ j < n, ScopeSpec B (prog X) j)
    (hd : [g, p, k, i, v, s].Nodup) (hI : Inv m G B) (Ms : Nat → Nat → Prop)
    (h : Frame m G (l g) (Ms 0) E I) (h31 : l g + l k < 2 ^ 31) (hp : l p + l k ≤ vsp m)
    (h0 : ∀ j < l k, Ms (j + 1) 0 → Is m (rd m .st (l p + j)))
    (h1 : ∀ j < l k, ∀ i, Ms (j + 1) (i + 1) → Ms j i)
    (hQ : ∀ m' G' l', Step m G B m' G' (l g) →
      Frame m' G' (l g + l k) (Ms (l k)) (pushes (vec m (l p) (l k)) E) I →
      l' g = l g + l k → (∀ y, y ∉ [g, i, v, s] → l' y = l y) →
      (∀ i, l g + l k ≤ i → i < 2 ^ 32 → rd m' .cx i = rd m .cx i) → Q m' l') :
    wp (prog X) (fun _ => True) n (binds g p k i v s) Q m l := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true,
    List.nodup_nil] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨d6, d7, d8, d9⟩, ⟨d10, d11, d12⟩, ⟨d13, d14⟩, d15⟩ := hd
  have hv := hI.vsp
  refine wp_seq (wp_set (wp_loop (fun m' l' => ∃ j G', j ≤ l k ∧ l' i = j ∧ l' g = l g + j ∧
    (∀ y, y ∉ [g, i, v, s] → l' y = l y) ∧ Step m G B m' G' (l g) ∧
      Frame m' G' (l g + j) (Ms j) (pushes (vec m (l p) j) E) I ∧
      ∀ i, l g + j ≤ i → i < 2 ^ 32 → rd m' .cx i = rd m .cx i) ?_ ?_ ?_))
  · refine ⟨0, G, Nat.zero_le _, by simp [set, Exp.eval], by simp [set, d3], fun y hy => ?_, .refl hI _, h, fun _ _ _ => rfl⟩
    simp only [List.mem_cons, not_or] at hy; simp [set, hy]
  · rintro n' hn m' l' ⟨j, G', hj, e1, e2, e3, S, f, up⟩ hc
    have ek : l' k = l k := e3 k (by simp [Ne.symm d2, d10, d11, d12])
    have ep : l' p = l p := e3 p (by simp [Ne.symm d1, d7, d8, d9])
    have hj : j < l k := by simpa [Cnd.holds, Exp.eval, e1, ek] using hc
    refine wp_seq (wp_set (wp_seq ?_))
    have hv' := rd_lt m .st (l p + j)
    have est := S.st (l p + j) (by omega)
    have evi : ((l p + j) % 2 ^ 64) % 2 ^ 32 = l p + j := by omega
    have erd : rd m' .st ((l p + j) % 2 ^ 64) = rd m .st (l p + j) := by
      rw [← est, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨E₁, t1, t2⟩ := f.top
    have hpos := f.pos
    have eg : (l' g + 2 ^ 64 - 1) % 2 ^ 64 = l g + j - 1 := by rw [e2]; omega
    refine call_of (R := fun m₂ r => ∃ G₂, (∀ F, Step m' G' B m₂ G₂ F) ∧
      G₂.hist r = some (pushN (rd m .st (l p + j)) E₁, I)) (fun n₂ hn₂ => ?_) ?_
    · have := hs n₂ (by omega) m' G' _ (rd m .st (l p + j)) _ _ S.inv t1 hv'
      evloc [scopeOf, d4, e1, ep, erd, eg]
      exact this
    · rintro m₂ r ⟨G₂, S₂, hr⟩
      refine wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))
      have rlt : r < 2 ^ 32 := by
        have := (S₂ 0).inv.hist _ _ hr; have := (S₂ 0).inv.ser; omega
      have ec := (cell_eval rlt hv').1
      have f₂ := (f.step (S₂ _)).bind (M' := Ms (j + 1)) (by omega) rlt hv' hr t2
        (fun h => (S.trans (S₂ (l g)) (Nat.le_refl _)).grow.is (h0 j hj h)) (h1 j hj)
      have S₃ := (S.trans (S₂ (l g)) (Nat.le_refl _)).trans
        (cx_step (S₂ 0).inv (F := l g) (i := l g + j)
          (v := r * 2 ^ 32 + rd m .st (l p + j)) (by omega) (by omega)) (Nat.le_refl _)
      refine ⟨j + 1, G₂, hj, ?_, ?_, fun y hy => ?_, ?_, ?_, fun a h1 h2 => ?_⟩
      · simp [set, Exp.eval, Ne.symm d3, d13, d14, e1]; omega
      · simp [set, Exp.eval, d3, d4, d5, e2]; omega
      · have := e3 y hy; simp only [List.mem_cons, not_or] at hy; simp [set, hy, this]
      · evloc [cell, d4, d5, d15, e1, ep, erd, ec, e2]; exact S₃
      · rw [pushes_succ]; evloc [cell, d4, d5, d15, e1, ep, erd, ec, e2]
        exact f₂
      · evloc [d4, d5, e2]
        rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega), cx_all S₂]; exact up a (by omega) h2
  · rintro m' l' ⟨j, G', hj, e1, e2, e3, S, f, up⟩ hc
    have ek : l' k = l k := e3 k (by simp [Ne.symm d2, d10, d11, d12])
    obtain rfl : j = l k := by simp [Cnd.holds, Exp.eval, e1, ek] at hc; omega
    exact hQ m' G' l' S f e2 e3 up

end Soulgem.R
