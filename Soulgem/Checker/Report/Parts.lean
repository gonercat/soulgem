module

public import Soulgem.Checker.Report.Adds
public import Soulgem.Checker.Read.Meaning
import all Init.Prelude

/-! What the procedures for words and types find out. `M` is the memory that the gate saw, `m` the memory now. -/

@[expose] public section

namespace Soulgem.Report

open R

variable {P : Fn → Stmt} {n d : Nat} {m m' M : Mem} {l : Loc} {Q : Mem → Loc → Prop} {U : Name → Prop}

/-- Row `e` of the file's terms stands for `t`. -/
def T (M : Mem) (e : Nat) (t : Tree) : Prop := e < 2 ^ 30 ∧ Wf M e ∧ treeOf M e = t

theorem Stage.at {e : Nat} {t : Tree} (H : Stage M d m) (h : T M e t) : rd m .nd e = rd M .nd e := H.nd e h.1

structure Owns (M : Mem) (U : Name → Prop) : Prop where
  none : rd M .dw 0 = 0
  one : rd M .gl 134 < 2 ^ 27 → (∀ i ∈ items M (rd M .gl 134), i < levelCount M) → (items M (rd M .gl 134)).map (levelOf M) = [.succ .zero]
  zero : rd M .gl 135 < 2 ^ 31 → rd M .gl 135 < levelCount M → levelOf M (rd M .gl 135) = .zero
  name : ∀ i c, ownNames[i]? = some c → rd M .gl (128 + i) ≤ lastName M → nameOf M (rd M .gl (128 + i)) = c ∧ U c

def Uses (U : Name → Prop) (t : Tree) : Prop := ∀ c ∈ t.uses, U c

theorem uses_pair {f a : Tree} (h : Uses U f) (h' : Uses U a) : ∀ c ∈ f.uses ++ a.uses, U c :=
  fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)

section
variable {w : Exp} {e : Nat} {t : Tree} (hw : w.eval m l = rd M .nd e) (ht : T M e t)
include hw ht

theorem pair_inv (h : w.eval m l / 2 ^ 62 < 3) : ∃ f a, T M ((fnE w).eval m l) f ∧ T M ((argE w).eval m l) a ∧
    (w.eval m l / 2 ^ 62 = 0 → t = .app f a) ∧ (w.eval m l / 2 ^ 62 = 1 → t = .lam f a) ∧ (w.eval m l / 2 ^ 62 = 2 → t = .pi f a) := by
  obtain ⟨h0, W, rfl⟩ := ht
  show ∃ f a, T M (left (w.eval m l)) f ∧ T M (right (w.eval m l)) a ∧ _
  rw [hw] at h ⊢
  cases W with
  | pair _ _ h1 h2 W1 W2 =>
    exact ⟨_, _, ⟨by omega, W1, rfl⟩, ⟨by omega, W2, rfl⟩, fun h => tree_app h h1 h2, fun h => tree_lam h h1 h2, fun h => tree_pi h h1 h2⟩
  | _ => omega

theorem app_inv (h : (isApp w).holds m l) : ∃ f a, t = .app f a ∧ T M ((fnE w).eval m l) f ∧ T M ((argE w).eval m l) a := by
  have h : w.eval m l < 2 ^ 62 := h
  obtain ⟨f, a, h1, h2, h3, -⟩ := pair_inv hw ht (by omega)
  exact ⟨f, a, h3 (by omega), h1, h2⟩

theorem lam_inv (h : (isLam w).holds m l) : ∃ A b, t = .lam A b ∧ T M ((fnE w).eval m l) A ∧ T M ((argE w).eval m l) b := by
  have h : w.eval m l / 2 ^ 62 = 1 := h
  obtain ⟨f, a, h1, h2, -, h3, -⟩ := pair_inv hw ht (by omega)
  exact ⟨f, a, h3 h, h1, h2⟩

theorem pi_inv (h : (isPi w).holds m l) : ∃ A b, t = .pi A b ∧ T M ((fnE w).eval m l) A ∧ T M ((argE w).eval m l) b := by
  have h : w.eval m l / 2 ^ 62 = 2 := h
  obtain ⟨f, a, h1, h2, -, -, h3⟩ := pair_inv hw ht (by omega)
  exact ⟨f, a, h3 h, h1, h2⟩

theorem leaf_inv (h : 48 ≤ w.eval m l / 2 ^ 58) (h' : w.eval m l / 2 ^ 58 < 51) : t = leafOf M (w.eval m l) ∧ LeafOk M (w.eval m l) := by
  obtain ⟨h0, W, rfl⟩ := ht
  rw [hw] at h h' ⊢
  cases W with
  | leaf _ h1 h2 h3 h4 => exact ⟨tree_leaf h1 h2 h3, h4⟩
  | _ => omega

theorem var_inv (h : (isVar w).holds m l) : t = .bvar ((idxE w).eval m l) := by
  have h : w.eval m l / 2 ^ 58 = 48 := h
  rw [(leaf_inv hw ht (by omega) (by omega)).1, leafOf, ite_eq_left h]; rfl

variable (O : Owns M U) (H : Stage M d m)
include O H

theorem prop_inv (h : (isProp w).holds m l) : t = .sort .zero ∧ Uses U t := by
  obtain ⟨h1, h2⟩ : w.eval m l / 2 ^ 58 = 49 ∧ row (w.eval m l) = rd m .gl 135 := h
  obtain ⟨rfl, k⟩ := leaf_inv hw ht (by omega) (by omega)
  rw [H.gl _ (by decide) (by decide)] at h2
  have hr : row (w.eval m l) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  rw [leafOf, ite_eq_right (by omega), ite_eq_left h1, h2, O.zero (h2 ▸ hr) (h2 ▸ (k.2.1 h1).1)]
  exact ⟨rfl, by simp [Uses, Tree.uses]⟩

theorem own_inv {i : Nat} {one : Bool} {c : Name} (hc : ownNames[i]? = some c) (h : (isOwn i one w).holds m l) :
    t = .const c (if one then [.succ .zero] else []) ∧ Uses U t := by
  obtain ⟨h1, h2, h3⟩ : w.eval m l / 2 ^ 58 = 50 ∧ row (w.eval m l) = rd m .gl (128 + i) ∧
    w.eval m l % 2 ^ 27 = (if one then C 134 else #0 : Exp).eval m l := h
  have hi : i < 6 := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨rfl, k⟩ := leaf_inv hw ht (by omega) (by omega)
  obtain ⟨k1, k2⟩ := k.2.2.1 h1
  rw [H.gl _ (by omega) (by omega)] at h2
  obtain ⟨n1, hu⟩ := O.name i c hc (h2 ▸ k1)
  rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, h2, n1]
  refine ⟨congrArg _ ?_, by simpa [Uses, Tree.uses] using hu⟩
  cases one with
  | false => have h3 : _ = 0 := h3; rw [h3, items, O.none]; rfl
  | true =>
    have h3 : _ = rd m .gl 134 := h3
    rw [H.gl _ (by decide) (by decide)] at h3
    rw [h3] at k2 ⊢
    exact O.one (h3 ▸ Nat.mod_lt _ (by decide)) fun i hi => (k2 i hi).1

end

/-! Words. -/

def Tree.plain : Tree → Bool
  | .app f a | .lam f a | .pi f a => plain f && plain a
  | .const c us => ownNames.contains c && (us == [] || us == [.succ .zero])
  | _ => true

theorem ops_plain : ∀ t ∈ ops.map (·.1), Tree.plain t := by decide +kernel

/-- What a run of `isword` on the term `t` and the number `i` shows. -/
def Found (U : Name → Prop) (t : Tree) (i r : Nat) : Prop := r = 1 → (ops.map (·.1))[i]? = some t ∧ Uses U t

variable (hP : Procs P) (O : Owns M U)
include hP O

/-- `t.code` goes on with `s` only at a term `t`, and leaves the registers up to `x` alone. -/
def Finds (P : Fn → Stmt) (n : Nat) (M : Mem) (U : Name → Prop) (known : List Tree) (t : Tree) (Q : Mem → Loc → Prop) (m : Mem) : Prop :=
  ∀ (x : Nat) (s : Stmt) (l : Loc) (u : Tree), T M (l x) u → (u = t → Uses U u → ∀ l', (∀ y ≤ x, l' y = l y) → wp P n s Q m l') →
    (∀ l', (∀ y ≤ x, l' y = l y) → Q m l') → wp P n (t.code known x s) Q m l

theorem code_ok (H : Stage M d m) {known : List Tree}
    (hk : ∀ i < known.length, known[i]? = (ops.map (·.1))[i]?)
    (W : ∀ k < n, ∀ (l : Loc) t, T M (l 0) t → wp P k iswordP (fun m' l' => m' = m ∧ Found U t (l 1) (l' 0)) m l) :
    ∀ (t : Tree), Tree.plain t → Finds P n M U known t Q m := by
  intro t
  have two : ∀ {f a : Tree} {x : Nat} {s : Stmt} {l : Loc} {f' a' : Tree}, Finds P n M U known f Q m → Finds P n M U known a Q m →
      T M ((fnE (L .nd &x)).eval m l) f' → T M ((argE (L .nd &x)).eval m l) a' →
      (f' = f → a' = a → Uses U f' → Uses U a' → ∀ l', (∀ y ≤ x, l' y = l y) → wp P n s Q m l') → (∀ l', (∀ y ≤ x, l' y = l y) → Q m l') →
      wp P n (x + 1 ≔ fnE (L .nd &x) ;; f.code known (x + 1) (x + 1 ≔ argE (L .nd &x) ;; a.code known (x + 1) s)) Q m l :=
    fun {f a x s l f' a'} hf ha h1 h2 hs hq => by
      have at' : ∀ (l : Loc) v, ∀ y ≤ x, R.set l (x + 1) v y = l y := fun l v y hy => ite_eq_right (by omega)
      refine wp_seq (wp_set (hf _ _ _ f' (by simpa [R.set] using h1) (fun e1 u1 l1 g1 => ?_) fun l1 g1 => hq _ fun y hy => (g1 y (by omega)).trans (at' _ _ y hy)))
      have g1' : ∀ y ≤ x, l1 y = l y := fun y hy => (g1 y (by omega)).trans (at' _ _ y hy)
      have e : (argE (L .nd &x)).eval m l1 = (argE (L .nd &x)).eval m l := by show rd m .nd (l1 x) % 2 ^ 31 = _; rw [g1' x (Nat.le_refl _)]; rfl
      refine wp_seq (wp_set (ha _ _ _ a' (by simpa [R.set, e] using h2) (fun e2 u2 l2 g2 => ?_) fun l2 g2 => hq _ fun y hy => ?_))
      · exact hs e1 e2 u1 u2 l2 fun y hy => ((g2 y (by omega)).trans (at' _ _ y hy)).trans (g1' y hy)
      · exact ((g2 y (by omega)).trans (at' _ _ y hy)).trans (g1' y hy)
  induction t <;> intro hp x s l u hu hs hq <;> rw [Tree.code.eq_def] <;> split
  all_goals first
    | exact wp_skip (hq l fun _ _ => rfl)
    | rename_i hm
      refine wp_seq (wp_call fun k hk' => ?_)
      rw [hP.isword]
      refine wp_mono (W k hk' (R.args [l x, known.idxOf _]) u hu) fun m' l' ⟨e, h⟩ => ?_
      subst e
      refine wp_when (fun c => ?_) fun _ => hq _ fun y hy => ite_eq_right (by omega)
      have c : R.set l (x + 1) (l' 0) (x + 1) = 1 := c
      obtain ⟨h1, h2⟩ := h (by simpa [R.set] using c)
      have hi := List.idxOf_lt_length_of_mem hm
      have h1 : (ops.map (·.1))[known.idxOf _]? = some u := h1
      rw [← hk _ hi, List.getElem?_eq_getElem hi, List.getElem_idxOf hi] at h1
      exact hs (Option.some.inj h1).symm h2 _ fun y hy => ite_eq_right (by omega)
    | skip
  case app f a hf ha hm | lam f a hf ha hm | pi f a hf ha hm =>
    simp only [Tree.plain, Bool.and_eq_true] at hp
    refine wp_when (fun c => ?_) fun _ => hq l fun _ _ => rfl
    obtain ⟨f', a', rfl, h1, h2⟩ := by first | exact app_inv (w := L .nd &x) (H.at hu) hu c | exact lam_inv (w := L .nd &x) (H.at hu) hu c | exact pi_inv (w := L .nd &x) (H.at hu) hu c
    exact two (hf hp.1) (ha hp.2) h1 h2 (fun e1 e2 u1 u2 => hs (by rw [e1, e2]) (uses_pair u1 u2)) hq
  case bvar i hm =>
    refine wp_when (fun c => ?_) fun _ => hq l fun _ _ => rfl
    cases var_inv (w := L .nd &x) (H.at hu) hu c.1
    exact hs (by rw [show (idxE (L .nd &x)).eval m l = i from c.2]) (by simp [Uses, Tree.uses]) l fun _ _ => rfl
  case sort v hm =>
    cases v with
    | zero =>
      refine wp_when (fun c => ?_) fun _ => hq l fun _ _ => rfl
      have h := prop_inv (w := L .nd &x) (H.at hu) hu O H c
      exact hs h.1 h.2 l fun _ _ => rfl
    | _ => exact wp_skip (hq l fun _ _ => rfl)
  case const c us hm =>
    refine wp_when (fun g => ?_) fun _ => hq l fun _ _ => rfl
    simp only [Tree.plain, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] at hp
    have hi := List.idxOf_lt_length_of_mem hp.1
    have h := own_inv (w := L .nd &x) (H.at hu) hu O H (c := c) (by rw [List.getElem?_eq_getElem hi, List.getElem_idxOf hi]) g
    refine hs (h.1.trans ?_) h.2 l fun _ _ => rfl
    rcases hp.2 with rfl | rfl <;> rfl

theorem isword_ok (H : Stage M d m) {t : Tree} (ht : T M (l 0) t) :
    wp P n iswordP (fun m' l' => m' = m ∧ Found U t (l 1) (l' 0)) m l := by
  induction n using Nat.strongRecOn generalizing l t with
  | _ n ih =>
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  have go : ∀ (ts pre : List Tree) (l' : Loc), ops.map (·.1) = pre ++ ts → l' 0 = 0 → l' 1 = l 1 → l' 2 = l 0 →
      wp P n (iswordP.go pre.length ts) (fun m' l' => m' = m ∧ Found U t (l 1) (l' 0)) m l' := by
    intro ts
    induction ts with
    | nil => exact fun pre l' _ h0 _ _ => wp_skip ⟨rfl, fun h => absurd (h0.symm.trans h) (by decide)⟩
    | cons a ts iht =>
      intro pre l' e h0 h1 h2
      refine wp_ite (fun c => ?_) fun _ => ?_
      · have c : l' 1 = pre.length := c
        have ea : (ops.map (·.1))[pre.length]? = some a := by rw [e]; simp
        refine code_ok hP O H (known := (ops.map (·.1)).take pre.length)
          (fun i hi => List.getElem?_take_of_lt (by rw [List.length_take] at hi; omega)) (fun k hk l t h => ih k hk h)
          a (ops_plain a (List.mem_of_getElem? ea)) 2 _ l' t (h2 ▸ ht) (fun hu u l2 g => wp_set ⟨rfl, fun _ => ⟨?_, u⟩⟩) fun l2 g => ⟨rfl, fun h => ?_⟩
        · rw [← h1, c, ea, hu]
        · exact absurd ((g 0 (by decide)).symm.trans h) (by rw [h0]; decide)
      · have := iht (pre ++ [a]) l' (by rw [e]; simp) h0 h1 h2
        rwa [List.length_append] at this
  exact go _ [] _ rfl rfl rfl rfl

omit hP O

/-! Types. -/

/-- The number `t` stands for the type. -/
inductive TyAt (m : Mem) : Nat → Ty → Prop
  | prop : TyAt m 1 .prop
  | nat : TyAt m 2 .nat
  | fn {t a b} : 3 ≤ t → t < 2 ^ 31 → t < rd m .rp 1 → TyAt m (rd m .rp t % 2 ^ 32) a → TyAt m (rd m .rp t / 2 ^ 32) b → TyAt m t (.fn a b)

theorem TyAt.next {t : Nat} {a : Ty} (h : TyAt m t a) (k : Keeps d m m') : TyAt m' t a := by
  induction h with
  | prop => exact .prop
  | nat => exact .nat
  | fn h1 h2 h3 _ _ iha ihb =>
    have e := k.types _ h1 (Nat.lt_trans h2 (by decide)) h3
    exact .fn h1 h2 (Nat.lt_of_lt_of_le h3 k.free) (e ▸ iha) (e ▸ ihb)

theorem TyAt.lt {t : Nat} {a : Ty} (h : TyAt m t a) : t < 2 ^ 31 := by cases h <;> first | decide | assumption
theorem TyAt.ne {t : Nat} {a : Ty} (h : TyAt m t a) : t ≠ 0 := by cases h <;> omega

theorem TyAt.one {a : Ty} (h : TyAt m 1 a) : a = .prop := by cases h <;> first | rfl | omega
theorem TyAt.two {a : Ty} (h : TyAt m 2 a) : a = .nat := by cases h <;> first | rfl | omega

theorem TyAt.arrow {t : Nat} {a : Ty} (h : TyAt m t a) (ht : 2 < t) :
    ∃ b c, a = .fn b c ∧ TyAt m (rd m .rp t % 2 ^ 32) b ∧ TyAt m (rd m .rp t / 2 ^ 32) c := by
  cases h with
  | fn _ _ _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | _ => omega

theorem TyAt.eq {t : Nat} {a b : Ty} (h : TyAt m t a) (h' : TyAt m t b) : a = b := by
  induction h generalizing b with
  | prop => exact h'.one.symm
  | nat => exact h'.two.symm
  | fn h1 _ _ _ _ iha ihb =>
    obtain ⟨c, d, rfl, h2, h3⟩ := h'.arrow (by omega)
    rw [iha h2, ihb h3]

def sp (ws : List Word) : Bytes := (spaced ws).map byte

theorem sp_nil : sp .nil = [] := rfl
theorem sp_cons (w : Word) (ws) : sp (w :: ws) = w.map byte ++ byte ' ' :: sp ws := by simp [sp, spaced]
theorem sp_append (a b) : sp (a ++ b) = sp a ++ sp b := by simp [sp, spaced]

theorem Adds.to {b c : Bytes} (h : Adds d m m' b) (e : b = c) : Adds d m m' c := e ▸ h

/-- Makes the type `a → b`. -/
theorem wp_pair {x : Nat} {a b : Exp} {A B : Ty} (H : Stage M d m) (ha : TyAt m (a.eval m l) A) (hb : TyAt m (b.eval m l) B)
    (h : ∀ m' l' r, (∀ y < 14, l' y = l y) → Adds d m m' [] → TyAt m' r (.fn A B) → Q m' (R.set l' x r)) : wp P n (pair x a b) Q m l := by
  have la := ha.lt
  have lb := hb.lt
  have ec : (a ⊞ .shl 32 b).eval m l = a.eval m l + 2 ^ 32 * b.eval m l := by
    show (a.eval m l + b.eval m l * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 = _; omega
  refine wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq (wp_set ?_))))
  have g : rd m .rp 1 < 2 ^ 31 := g
  generalize hj : (#(2 ^ 31) ⊞ .shr 44 (.mul &14 #k1)).eval m _ = j
  have hj : 2 ^ 31 ≤ j ∧ j < 2 ^ 32 := by
    have : ∀ v, v < 2 ^ 64 → 2 ^ 31 ≤ (2 ^ 31 + v / 2 ^ 44) % 2 ^ 64 ∧ (2 ^ 31 + v / 2 ^ 44) % 2 ^ 64 < 2 ^ 32 := by omega
    rw [← hj]; exact this _ (Nat.mod_lt _ (by decide))
  rw [ec]
  generalize hw : a.eval m l + 2 ^ 32 * b.eval m l = w at *
  have hl : ∀ y < 14, R.set (R.set l 14 w) 15 j y = l y := fun y hy => (ite_eq_right (by omega) : R.set _ 15 _ y = _).trans (ite_eq_right (by omega))
  have e1 : w % 2 ^ 32 = a.eval m l := by omega
  have e2 : w / 2 ^ 32 = b.eval m l := by omega
  have h15 : R.set (R.set l 14 w) 15 j 15 = j := ite_eq_left rfl
  have h14 : R.set (R.set l 14 w) 15 j 14 = w := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
  generalize R.set (R.set l 14 w) 15 j = l' at *
  refine wp_ite (fun c => wp_set ?_) fun _ => ?_
  · simp only [Cnd.holds, Exp.eval, h14, h15] at c ⊢
    obtain ⟨c1, c2, c3⟩ := c
    generalize hv : rd m .rp j = v at *
    exact h _ _ _ hl (.refl d m) (.fn c1 (Nat.lt_trans c2 g) c2 (by rw [c3, e1]; exact ha) (by rw [c3, e2]; exact hb))
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))
  simp only [Exp.eval, h14, h15]
  have r1 : rd (wr m .rp j (rd m .rp 1)) .rp 1 = rd m .rp 1 := by rw [rd_rp (by omega) hj.2 (by decide), ite_eq_right (by omega)]
  have r2 : rd (wr (wr m .rp j (rd m .rp 1)) .rp (rd m .rp 1) w) .rp 1 = rd m .rp 1 := by
    have := H.fine; rw [rd_rp (by omega) (by omega) (by decide), ite_eq_right (by omega), r1]
  rw [r1, r2]
  have h3 := H.fine
  generalize hF : rd m .rp 1 = F at *
  have r : ∀ i < 2 ^ 32, rd (wr (wr (wr m .rp j F) .rp F w) .rp 1 ((F + 1) % 2 ^ 64)) .rp i =
      if i = 1 then F + 1 else if i = F then w else if i = j then F else rd m .rp i := fun i hi => by
    rw [rd_rp (Nat.mod_lt _ (by decide)) (by decide) hi, rd_rp (by omega) (by omega) hi, rd_rp (by omega) hj.2 hi, Nat.mod_eq_of_lt (by omega)]
  have o : ∀ {c}, c ≠ .rp → ∀ i, rd (wr (wr (wr m .rp j F) .rp F w) .rp 1 ((F + 1) % 2 ^ 64)) c i = rd m c i := fun h _ =>
    ((rd_wr_col h ..).trans (rd_wr_col h ..)).trans (rd_wr_col h ..)
  generalize wr (wr (wr m .rp j F) .rp F w) .rp 1 ((F + 1) % 2 ^ 64) = m' at *
  have r0 : rd m' .rp 0 = rd m .rp 0 := by rw [r 0 (by decide), ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_right (by omega)]
  have rF : rd m' .rp 1 = F + 1 := by rw [r 1 (by decide), ite_eq_left rfl]
  have K : Keeps d m m' := ⟨fun _ h _ _ => o h, Nat.le_of_eq r0.symm, fun i _ => o (by decide) i, by omega,
    fun t h1 h2 h4 => by rw [r t h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], fun i _ => o (by decide) i⟩
  have rw' : rd m' .rp F = w := by rw [r F (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [r j hj.2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact h _ _ F hl (K.adds r0) (.fn h3 g (rF ▸ Nat.lt_succ_self _) (by rw [rw', e1]; exact ha.next K) (by rw [rw', e2]; exact hb.next K))

include hP O

theorem typP_ok (H : Stage M d m) {t : Tree} (ht : T M (l 0) t) :
    wp P n typP (fun m' l' => Keeps d m m' ∧
      (l' 0 ≠ 0 → ∃ a, TyAt m' (l' 0) a ∧ t = a.enc ∧ Uses U t ∧ Adds d m m' (sp a.words))) m l := by
  induction n using Nat.strongRecOn generalizing m l t with
  | _ n ih =>
  refine wp_seq (wp_set (wp_seq (wp_set (wp_when (fun _ => ?_) fun _ => ⟨.refl d m, fun h => absurd rfl h⟩))))
  have nd : (&1).eval m (R.set (R.set l 1 (rd m .nd (l 0))) 0 0) = rd M .nd (l 0) := H.at ht
  refine wp_ite (fun c => ?_) fun _ => wp_ite (fun c => ?_) fun _ => wp_when (fun c => ?_) fun _ => ⟨.refl d m, fun h => absurd rfl h⟩
  · have h := prop_inv nd ht O H c
    exact wp_seq (wp_say hP H fun m' v A => wp_set ⟨A.toKeeps, fun _ => ⟨.prop, .prop, h.1, h.2, A⟩⟩)
  · have h := own_inv nd ht O H (c := `Nat) rfl c
    exact wp_seq (wp_say hP H fun m' v A => wp_set ⟨A.toKeeps, fun _ => ⟨.nat, .nat, h.1, h.2, A⟩⟩)
  · obtain ⟨X, Y, rfl, h1, h2⟩ := pi_inv nd ht c
    refine wp_seq (wp_say hP H fun m1 v A => ?_)
    refine wp_seq (wp_call fun k hk => ?_)
    rw [hP.typ]
    refine wp_mono (ih k hk (l := R.args _) (H.next A.toKeeps) h1) fun m2 l2 ⟨K2, r2⟩ => ?_
    refine wp_when (fun c => ?_) fun c => ⟨A.toKeeps.trans K2, fun h => absurd rfl h⟩
    obtain ⟨a, ta, rfl, ua, A2⟩ := r2 c
    have A := A.trans A2
    refine wp_seq (wp_say hP (H.next A.toKeeps) fun m3 v3 A3 => ?_)
    have A := A.trans A3
    refine wp_seq (wp_call fun k hk => ?_)
    rw [hP.typ]
    refine wp_mono (ih k hk (l := R.args _) (H.next A.toKeeps) h2) fun m4 l4 ⟨K4, r4⟩ => ?_
    refine wp_when (fun c => ?_) fun c => ⟨A.toKeeps.trans K4, fun h => absurd rfl h⟩
    obtain ⟨b, tb, rfl, ub, A4⟩ := r4 c
    have A := A.trans A4
    refine wp_seq (wp_say hP (H.next A.toKeeps) fun m5 v5 A5 => ?_)
    refine wp_pair (H.next (A.trans A5).toKeeps) ((ta.next ((A3.toKeeps.trans K4).trans A5.toKeeps))) (tb.next A5.toKeeps)
      fun m6 _ r _ A6 t6 => ⟨((A.trans A5).trans A6).toKeeps, fun _ => ⟨_, t6, rfl, uses_pair ua ub, ((A.trans A5).trans A6).to ?_⟩⟩
    simp [Ty.words, sp_cons, sp_append, sp_nil, word]

theorem fitsP_ok (H : Stage M d m) {t : Tree} (ht : T M (l 0) t) {a : Ty} (ha : TyAt m (l 1) a) :
    wp P n fitsP (fun m' l' => m' = m ∧ (l' 0 = 1 → t = a.enc ∧ Uses U t)) m l := by
  induction n using Nat.strongRecOn generalizing l t a with
  | _ n ih =>
  have nd : (&2).eval m (R.set l 2 (rd m .nd (l 0))) = rd M .nd (l 0) := H.at ht
  have tr : ∀ {c : Cnd} {l' : Loc}, (c.holds m l' → t = a.enc ∧ Uses U t) → wp P n (truth c) (fun m' l' => m' = m ∧ (l' 0 = 1 → t = a.enc ∧ Uses U t)) m l' :=
    fun h => wp_ite (fun c => wp_set ⟨rfl, fun _ => h c⟩) fun _ => wp_set ⟨rfl, fun h => absurd h (by show ¬ 0 = 1; decide)⟩
  have no : ∀ {l'}, wp P n (0 ≔ #0) (fun m' l' => m' = m ∧ (l' 0 = 1 → t = a.enc ∧ Uses U t)) m l' :=
    wp_set ⟨rfl, fun h => absurd h (by show ¬ 0 = 1; decide)⟩
  refine wp_seq (wp_set (wp_ite (fun c => tr fun c' => ?_) fun c1 => wp_ite (fun c => tr fun c' => ?_) fun c2 => wp_ite (fun c => ?_) fun _ => no))
  · have c : l 1 = 1 := c
    rw [c] at ha; cases ha.one
    exact prop_inv nd ht O H c'
  · have c : l 1 = 2 := c
    rw [c] at ha; cases ha.two
    exact own_inv nd ht O H (c := `Nat) rfl c'
  · obtain ⟨X, Y, rfl, h1, h2⟩ := pi_inv nd ht c
    have c1 : ¬ l 1 = 1 := c1
    have c2 : ¬ l 1 = 2 := c2
    have := ha.ne
    obtain ⟨b, d, rfl, hb, hd⟩ := ha.arrow (by omega)
    refine wp_seq (wp_set (wp_seq (wp_call fun k hk => ?_)))
    rw [hP.fits]
    refine wp_mono (ih k hk (t := X) (a := b) (by exact h1) (by exact hb)) fun m' l' ⟨e, r⟩ => ?_
    subst e
    refine wp_ite (fun g => wp_call fun k hk => ?_) fun _ => no
    rw [hP.fits]
    refine wp_mono (ih k hk (t := Y) (a := d) (by exact h2) (by exact hd)) fun m' l'' ⟨e, r'⟩ => ⟨e, fun g' => ?_⟩
    have r := r g
    have r' := r' g'
    exact ⟨by rw [r.1, r'.1]; rfl, uses_pair r.2 r'.2⟩

omit O in
theorem sameP_ok {a b : Ty} (ha : TyAt m (l 0) a) (hb : TyAt m (l 1) b) :
    wp P n sameP (fun m' l' => m' = m ∧ (l' 0 = 1 → a = b)) m l := by
  induction n using Nat.strongRecOn generalizing l a b with
  | _ n ih =>
  have no : ∀ {l'}, wp P n (0 ≔ #0) (fun m' l' => m' = m ∧ (l' 0 = 1 → a = b)) m l' :=
    wp_set ⟨rfl, fun h => absurd h (by show ¬ 0 = 1; decide)⟩
  refine wp_ite (fun c => wp_set ⟨rfl, fun _ => ?_⟩) fun _ => wp_ite (fun c => ?_) fun _ => no
  · have c : l 0 = l 1 := c
    exact ha.eq (c ▸ hb)
  · obtain ⟨a1, a2, rfl, h1, h2⟩ := ha.arrow c.1
    obtain ⟨b1, b2, rfl, h3, h4⟩ := hb.arrow c.2
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_call fun k hk => ?_)))))
    rw [hP.same]
    refine wp_mono (ih k hk (a := a1) (b := b1) (by exact h1) (by exact h3)) fun m' l' ⟨e, r⟩ => ?_
    subst e
    refine wp_ite (fun g => wp_call fun k hk => ?_) fun _ => no
    rw [hP.same]
    exact wp_mono (ih k hk (a := a2) (b := b2) (by exact h2) (by exact h4)) fun m' l'' ⟨e, r'⟩ => ⟨e, fun g' => by rw [r g, r' g']⟩

end Soulgem.Report
