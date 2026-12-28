module

public import Soulgem.Checker.Report.Parts
import all Init.Prelude

/-! `tell` writes the words of a sentence whose term is the given one. -/

@[expose] public section

namespace Soulgem.Report

open R

variable {P : Fn → Stmt} {n d : Nat} {m m' m'' M : Mem} {l l' : Loc} {Q : Mem → Loc → Prop} {U : Name → Prop}

/-- The binders around a term, the last one first; an arrow has no name. -/
abbrev Binders := List (Option Ty)

def Binders.types : Binders → List Ty
  | [] => []
  | none :: Δ => types Δ
  | some a :: Δ => a :: types Δ

def Binders.raw : Binders → Nat → Nat
  | [] => id
  | none :: Δ => fun i => raw Δ i + 1
  | some _ :: Δ => underBinder (raw Δ)

theorem Binders.types_le : ∀ Δ : Binders, Δ.types.length ≤ Δ.length
  | [] => Nat.le_refl _
  | none :: Δ => Nat.le_succ_of_le (types_le Δ)
  | some _ :: Δ => Nat.succ_le_succ (types_le Δ)

def BinderAt (m : Mem) (t : Nat) : Option Ty → Prop
  | none => t = 0
  | some a => TyAt m t a

theorem BinderAt.next {t : Nat} {b : Option Ty} (h : BinderAt m t b) (k : Keeps d m m') : BinderAt m' t b := by
  cases b with
  | none => exact h
  | some a => exact TyAt.next h k

theorem BinderAt.lt {t : Nat} {b : Option Ty} (h : BinderAt m t b) : t < 2 ^ 31 := by
  cases b with
  | none => rw [show t = 0 from h]; decide
  | some a => exact TyAt.lt h

def Ctx (m : Mem) : Binders → Prop
  | [] => True
  | b :: Δ => Ctx m Δ ∧ BinderAt m (rd m .rs (2 * Δ.length)) b ∧ rd m .rs (2 * Δ.length + 1) = (Binders.types Δ).length

theorem Ctx.next : ∀ {Δ : Binders}, Ctx m Δ → Δ.length ≤ d → Keeps d m m' → Ctx m' Δ
  | [], _, _, _ => trivial
  | b :: Δ, ⟨h1, h2, h3⟩, h, k => by
    rw [List.length_cons] at h
    exact ⟨h1.next (by omega) k, by rw [k.stack _ (by omega)]; exact h2.next k, by rw [k.stack _ (by omega)]; exact h3⟩

theorem var_ok : ∀ {Δ : Binders} {i : Nat}, Ctx m Δ → i < Δ.length → rd m .rs (2 * (Δ.length - 1 - i)) ≠ 0 →
    ∃ a, ∃ v : Var (Binders.types Δ) a, Binders.raw Δ v.index = i ∧ TyAt m (rd m .rs (2 * (Δ.length - 1 - i))) a ∧
      (Binders.types Δ).length - 1 - v.index = rd m .rs (2 * (Δ.length - 1 - i) + 1)
  | b :: Δ, 0, ⟨_, h2, h3⟩, _, h => by
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at h ⊢
    cases b with
    | none => exact absurd h2 h
    | some a => exact ⟨a, .here, rfl, h2, by simp [Binders.types, Var.index, h3]⟩
  | b :: Δ, i + 1, ⟨h1, _, _⟩, hi, h => by
    have e : (b :: Δ).length - 1 - (i + 1) = Δ.length - 1 - i := by rw [List.length_cons]; omega
    rw [e] at h ⊢
    obtain ⟨a, v, h4, h5, h6⟩ := var_ok h1 (Nat.lt_of_succ_lt_succ hi) h
    cases b with
    | none => exact ⟨a, v, by rw [← h4]; rfl, h5, h6⟩
    | some c => exact ⟨a, .there v, by rw [← h4]; rfl, h5, by rw [← h6]; simp only [Binders.types, Var.index, List.length_cons]; omega⟩

structure Env (M : Mem) (Δ : Binders) (m : Mem) (l : Loc) : Prop extends Stage M Δ.length m where
  ctx : Ctx m Δ
  l1 : l 1 = Δ.length
  l2 : l 2 = Δ.types.length

variable {Δ : Binders}

theorem Env.next (E : Env M Δ m l) (k : Keeps Δ.length m m') (h1 : l' 1 = l 1) (h2 : l' 2 = l 2) : Env M Δ m' l' :=
  ⟨E.toStage.next k, E.ctx.next (Nat.le_refl _) k, h1.trans E.l1, h2.trans E.l2⟩

def Says (U : Name → Prop) (d : Nat) (Δ : Binders) (t : Tree) (f : Nat) (m m' : Mem) (r : Nat) : Prop :=
  ∃ a, ∃ s : Tm Op Δ.types a, TyAt m' r a ∧ s.expand.enc Δ.raw = t ∧ Uses U t ∧ Adds d m m' (sp (s.words (decide (f ≠ 0)))) ∧
    (f = 2 → s.numeral = none)

structure Tells (U : Name → Prop) (Δ : Binders) (t : Tree) (f : Nat) (m m' : Mem) (r : Nat) : Prop where
  keeps : Keeps Δ.length m m'
  says : r ≠ 0 → Says U Δ.length Δ t f m m' r

theorem Tells.fail {t : Tree} {f r : Nat} (k : Keeps Δ.length m m') (h : r = 0) : Tells U Δ t f m m' r := ⟨k, fun h' => absurd h h'⟩

/-- `tell` is right for runs of less than `n` steps. -/
def IH (P : Fn → Stmt) (U : Name → Prop) (M : Mem) (n : Nat) : Prop :=
  ∀ k < n, ∀ (m : Mem) (l : Loc) (Δ : Binders) (t : Tree), Env M Δ m l → T M (l 0) t →
    wp P k tellP (fun m' l' => Tells U Δ t (l 3) m m' (l' 0)) m l

theorem Procs.of_eq (h : P .tell = tellP) (ih : IH P U M n) {x : Nat} {e d N f : Exp} {t : Tree}
    (E : Env M Δ m (R.args [e.eval m l, d.eval m l, N.eval m l, f.eval m l])) (ht : T M (e.eval m l) t)
    (hq : ∀ m' r, Tells U Δ t (f.eval m l) m m' r → Q m' (R.set l x r)) : wp P n (.call x .tell [e, d, N, f]) Q m l :=
  wp_call fun k hk => by rw [h]; exact wp_mono (ih k hk m _ Δ t E ht) fun m' l' h => hq m' _ h

theorem wp_sub (h : P .tell = tellP) (ih : IH P U M n) (E : Env M Δ m l) {x : Nat} {e : Exp} {t : Tree} (ht : T M (e.eval m l) t)
    (hq : ∀ m' r, Tells U Δ t 1 m m' r → Q m' (R.set l x r)) : wp P n (tellP.sub x e) Q m l :=
  Procs.of_eq h ih ⟨E.toStage, E.ctx, E.l1, E.l2⟩ ht hq

theorem wp_body (h : P .tell = tellP) (ih : IH P U M n) (E : Env M Δ m l) {b : Option Ty} {e tv N f : Exp} {t : Tree} {ev Nv fv : Nat}
    (hb : BinderAt m (tv.eval m l) b) (he : ∀ m', e.eval m' l = ev) (hN : ∀ m', N.eval m' l = Nv) (hf : ∀ m', f.eval m' l = fv)
    (hN' : Nv = (Binders.types (b :: Δ)).length) (ht : T M ev t)
    (hq : ∀ m' r, Keeps Δ.length m m' → (r ≠ 0 → Says U Δ.length (b :: Δ) t fv m m' r) → Q m' (R.set l 8 r)) :
    wp P n (tellP.body e tv N f) Q m l := by
  refine wp_seq (wp_need fun g => wp_seq (wp_store (wp_seq (wp_store ?_))))
  have g : l 1 < 2 ^ 30 := g
  have tl := Δ.types_le
  have hl := E.l1
  have hl2 := E.l2
  show wp P n _ Q (wr (wr m .rs (l 1 * 2 ^ 1 % 2 ^ 64) (tv.eval m l)) .rs ((l 1 * 2 ^ 1 % 2 ^ 64 + 1) % 2 ^ 64) (l 2)) l
  rw [show l 1 * 2 ^ 1 % 2 ^ 64 = 2 * Δ.length by omega, show (2 * Δ.length + 1) % 2 ^ 64 = 2 * Δ.length + 1 by omega]
  generalize hm : wr (wr m .rs (2 * Δ.length) (tv.eval m l)) .rs (2 * Δ.length + 1) (l 2) = m1
  have r : ∀ j < 2 ^ 32, rd m1 .rs j = if j = 2 * Δ.length + 1 then l 2 else if j = 2 * Δ.length then tv.eval m l else rd m .rs j := fun j hj => by
    have := hb.lt
    rw [← hm, rd_rs (by omega) (by omega) hj, rd_rs (by omega) (by omega) hj]
  have rp : ∀ {c}, c ≠ .rs → ∀ j, rd m1 c j = rd m c j := fun hc j => by rw [← hm]; exact (rd_wr_col hc ..).trans (rd_wr_col hc ..)
  have K : Keeps Δ.length m m1 := ⟨fun _ _ hc _ => rp hc, Nat.le_of_eq (rp (by decide) 0).symm, fun i _ => rp (by decide) i,
    Nat.le_of_eq (rp (by decide) 1).symm, fun t _ _ _ => rp (by decide) t, fun i hi => by rw [r i (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  have E1 := E.toStage.next K
  refine Procs.of_eq h ih (Δ := b :: Δ) (t := t) ⟨⟨E1.toSrc, by rw [List.length_cons]; omega, E1.fine⟩, ⟨E.ctx.next (Nat.le_refl _) K, ?_, ?_⟩, ?_, ?_⟩ ((he m1).symm ▸ ht) fun m2 r h2 => ?_
  · rw [r _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]; exact hb.next K
  · rw [r _ (by omega), ite_eq_left rfl]; exact hl2
  · show (l 1 + 1) % 2 ^ 64 = _; rw [List.length_cons]; omega
  · show N.eval m1 l = _; rw [hN]; exact hN'
  · refine hq m2 r (K.trans (h2.keeps.le (Nat.le_succ _))) fun h0 => ?_
    obtain ⟨a, s, h3, h4, h5, h6, h7⟩ := h2.says h0
    rw [hf] at h6 h7
    exact ⟨a, s, h3, h4, h5, (K.adds (rp (by decide) 0)).trans ⟨h6.toKeeps.le (Nat.le_succ _), h6.text⟩, h7⟩

def opened (f : Nat) (s : String) : Bytes := if f = 0 then [] else s.toList.map byte

variable (hP : Procs P)
include hP

theorem wp_edge {s : String} (H : Stage M d m) (hs : Good s.toList)
    (h : ∀ m' l', (∀ y < 15, l' y = l y) → Adds d m m' (opened (l 3) s) → Q m' l') :
    wp P n (tellP.known 3 (say s)) Q m l := by
  refine wp_when (fun c => wp_say hP H (fun m' v A => h m' _ (fun y hy => ite_eq_right (by omega)) ?_) hs) fun c => ?_
  · have c : ¬ l 3 = 0 := c
    rwa [opened, ite_eq_right c]
  · have c : ¬ ¬ l 3 = 0 := c
    exact h m l (fun _ _ => rfl) (by rw [opened, ite_eq_left (Decidable.not_not.mp c)]; exact .refl d m)

/-- The text before the body of a binder. -/
def headText (f N : Nat) (w : List Char) (a : Ty) : Bytes :=
  opened f "( " ++ (w.map byte ++ (digits N ++ (" : ".toList.map byte ++ sp a.words)))

theorem wp_bind (O : Owns M U) (E : Env M Δ m l) {w : List Char} {e : Exp} {A : Tree} (h14 : l 14 = pack w) (hw : Good w)
    (he : ∀ m' l', (∀ y < 15, l' y = l y) → e.eval m' l' = e.eval m l) (ht : T M (e.eval m l) A)
    (h : ∀ m' l', (∀ y < 15, y ≠ 7 → l' y = l y) → Keeps Δ.length m m' →
      (l' 7 ≠ 0 → ∃ a, TyAt m' (l' 7) a ∧ A = a.enc ∧ Uses U A ∧ Adds Δ.length m m' (headText (l 3) (l 2) w a)) → Q m' l') :
    wp P n (tellP.bind e) Q m l := by
  refine wp_seq (wp_edge hP E.toStage (by decide) fun m1 l1 g1 A1 => ?_)
  refine wp_seq (wp_put hP (E.toStage.next A1.toKeeps) hw ((g1 14 (by decide)).trans h14) fun m2 v2 A2 => ?_)
  have A2 := A1.trans A2
  have ll := E.l2
  have := Δ.types_le
  have := E.depth
  have e2 : l1 2 = l 2 := g1 2 (by decide)
  refine wp_seq (wp_num hP (E.toStage.next A2.toKeeps) (by show l1 2 < 2 ^ 64; omega) fun m3 v3 A3 => ?_)
  have A3 := A2.trans A3
  refine wp_seq (wp_say hP (E.toStage.next A3.toKeeps) fun m4 v4 A4 => ?_)
  have A4 := A3.trans A4
  refine wp_call fun k hk => ?_
  have G : ∀ y < 15, R.set (R.set (R.set l1 15 v2) 15 v3) 15 v4 y = l y := fun y hy =>
    ((((ite_eq_right (by omega) : R.set _ 15 v4 y = _)).trans (ite_eq_right (by omega) : R.set _ 15 v3 y = _)).trans (ite_eq_right (by omega) : R.set _ 15 v2 y = _)).trans (g1 y hy)
  rw [hP.typ]
  refine wp_mono (typP_ok (n := k) hP O (E.toStage.next A4.toKeeps) (t := A) (by show T M (e.eval m4 _) A; rw [he m4 _ G]; exact ht)) fun m5 l5 ⟨K5, r5⟩ => ?_
  refine h m5 _ (fun y hy h7 => (ite_eq_right h7 : R.set _ 7 (l5 0) y = _).trans (G y hy)) (A4.toKeeps.trans K5) fun h0 => ?_
  obtain ⟨a, h1, h2, h3, h4⟩ := r5 h0
  refine ⟨a, h1, h2, h3, (A4.trans h4).to ?_⟩
  show opened (l 3) "( " ++ _ ++ digits (l1 2) ++ _ ++ _ = _
  rw [e2]; simp only [headText, List.append_assoc]

theorem wp_say' {s : String} (H : Stage M d m) (h : ∀ m' l', (∀ y < 15, l' y = l y) → Adds d m m' (s.toList.map byte) → Q m' l')
    (hs : Good s.toList := by decide) : wp P n (say s) Q m l := wp_say hP H (fun m' v A => h m' _ (fun y hy => ite_eq_right (by omega)) A) hs

omit hP in
theorem varWord_bytes (k : Nat) : (varWord k).map byte = byte 'x' :: digits k := by simp [varWord, digits]

theorem tell_leaf (O : Owns M U) (E : Env M Δ m l) {t : Tree} {e : Nat} (ht : T M e t) (h4 : l 4 = rd M .nd e) (h5 : l 5 = 0) :
    wp P n tellP.leaf (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m l := by
  have no : Tells U Δ t (l 3) m m (l 5) := .fail (.refl _ m) h5
  refine wp_ite (fun c => wp_when (fun c1 => ?_) fun _ => no) fun _ => wp_ite (fun c => ?_) fun _ => wp_when (fun c => ?_) fun _ => no
  · cases var_inv (w := &4) h4 ht c
    have c1 : l 4 / 2 ^ 27 % 2 ^ 31 < l 1 := c1
    show wp P n _ (fun m' l' => Tells U Δ (.bvar (l 4 / 2 ^ 27 % 2 ^ 31)) _ _ _ _) _ _
    generalize hi : l 4 / 2 ^ 27 % 2 ^ 31 = i at c1 ⊢
    have hl := E.l1
    have := E.depth
    refine wp_seq (wp_set (wp_seq (wp_set (wp_when (fun c2 => ?_) fun _ => hi ▸ no))))
    have e6 : (Exp.shl 1 (&1 ⊟ #1 ⊟ idxE &4)).eval m l = 2 * (Δ.length - 1 - i) := by
      show ((l 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - (l 4 / 2 ^ 27 % 2 ^ 31)) % 2 ^ 64 * 2 ^ 1 % 2 ^ 64 = _
      rw [hi]; omega
    rw [e6] at c2 ⊢
    show wp P n _ _ m (R.set (R.set l 6 (2 * (Δ.length - 1 - i))) 7 (rd m .rs (2 * (Δ.length - 1 - i))))
    have c2 : rd m .rs (2 * (Δ.length - 1 - i)) ≠ 0 := c2
    obtain ⟨a, v, h1, h2, h3⟩ := var_ok E.ctx (hl ▸ c1) c2
    refine wp_seq (wp_say hP E.toStage fun m1 v1 A1 => ?_)
    have en : (L Col.rs (&6 ⊞ #1)).eval m1 (R.set (R.set (R.set l 6 (2 * (Δ.length - 1 - i))) 7 (rd m .rs (2 * (Δ.length - 1 - i)))) 15 v1) =
        Δ.types.length - 1 - v.index := by
      rw [h3]
      show rd m1 .rs ((2 * (Δ.length - 1 - i) + 1) % 2 ^ 64) = _
      rw [Nat.mod_eq_of_lt (by omega)]
      exact A1.stack _ (by omega)
    refine wp_seq (wp_num hP (E.toStage.next A1.toKeeps) (by rw [en]; have := Δ.types_le; omega) fun m2 v2 A2 => ?_)
    rw [en] at A2
    have A2 := A1.trans A2
    refine wp_seq (wp_say hP (E.toStage.next A2.toKeeps) fun m3 v3 A3 => wp_set ⟨(A2.trans A3).toKeeps, fun _ =>
      ⟨a, .var v, h2.next (A2.trans A3).toKeeps, by rw [← h1]; rfl, by simp [Uses, Tree.uses], (A2.trans A3).to ?_, fun _ => rfl⟩⟩)
    simp [Tm.words, sp_cons, sp_nil, varWord_bytes]
  · have h := own_inv (w := &4) h4 ht O E.toStage (c := `False) rfl c
    refine wp_seq (wp_say hP E.toStage fun m1 v1 A1 => wp_set ⟨A1.toKeeps, fun _ => ⟨.prop, .false, .prop, h.1.symm, h.2, A1.to ?_, fun _ => rfl⟩⟩)
    simp [Tm.words, sp_cons, sp_nil, word]
  · have h := own_inv (w := &4) h4 ht O E.toStage (c := `Nat.zero) rfl c.1
    refine wp_seq (wp_say hP E.toStage fun m1 v1 A1 => wp_set ⟨A1.toKeeps, fun _ => ⟨.nat, .zero, .nat, h.1.symm, h.2, A1.to ?_, fun g => absurd g c.2⟩⟩)
    simp [Tm.words, sp_cons, sp_nil, word]

omit hP in
theorem binder_text (f N : Nat) (w c : Word) (a : Ty) (ws : List Word) :
    sp (bracket (decide (f ≠ 0)) (w :: varWord N :: word ":" :: (a.words ++ c :: ws))) =
      headText f N (w ++ " x".toList) a ++ (c ++ [' ']).map byte ++ sp ws ++ opened f ") " := by
  by_cases h : f = 0 <;> simp [h, bracket, headText, opened, sp_cons, sp_append, sp_nil, varWord_bytes, word]

theorem tell_lam (O : Owns M U) (ih : IH P U M n) (E : Env M Δ m l) {t : Tree} {e : Nat} (ht : T M e t) (h4 : l 4 = rd M .nd e) (h5 : l 5 = 0)
    (c : (isLam &4).holds m l) : wp P n tellP.lam (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m l := by
  obtain ⟨A, b, rfl, hA, hb⟩ := lam_inv (w := &4) h4 ht c
  refine wp_seq (wp_set (wp_seq (wp_bind hP O (l := R.set l 14 _) ⟨E.toStage, E.ctx, E.l1, E.l2⟩ (w := "fun x".toList) rfl (by decide)
    (fun m' l' g => by show l' 4 / _ % _ = _; rw [g 4 (by decide)]; rfl) hA fun m1 l1 g1 K1 r1 => ?_)))
  have q : ∀ y < 14, y ≠ 7 → l1 y = l y := fun y h1 h2 => (g1 y (by omega) h2).trans (ite_eq_right (by omega))
  refine wp_when (fun c1 => ?_) fun _ => .fail K1 ((q 5 (by decide) (by decide)).trans h5)
  obtain ⟨a, t1, rfl, u1, A1⟩ := r1 c1
  refine wp_seq (wp_say' hP (E.toStage.next K1) fun m2 l2 g2 A2 => ?_)
  have q : ∀ y < 14, y ≠ 7 → l2 y = l y := fun y h1 h2 => (g2 y (by omega)).trans (q y h1 h2)
  have t2 : TyAt m2 (l2 7) a := g2 7 (by decide) ▸ t1.next A2.toKeeps
  have A2 := A1.trans A2
  have E2 := E.next (l' := l2) A2.toKeeps (q 1 (by decide) (by decide)) (q 2 (by decide) (by decide))
  have h4' : l2 4 = l 4 := q 4 (by decide) (by decide)
  have := Δ.types_le
  have := E.depth
  have := E.l2
  refine wp_seq (wp_body hP.tell ih E2 (b := some a) (ev := (argE &4).eval m l) (Nv := l 2 + 1) (fv := 0) (t := b) t2
    (fun _ => by show l2 4 % _ = _; rw [h4']; rfl) (fun _ => by show (l2 2 + 1) % 2 ^ 64 = _; rw [q 2 (by decide) (by decide)]; omega) (fun _ => rfl)
    (by rw [E.l2]; rfl) hb fun m3 r3 K3 s3 => ?_)
  refine wp_when (fun c3 => ?_) fun _ => .fail (A2.toKeeps.trans K3) ((q 5 (by decide) (by decide)).trans h5)
  obtain ⟨d, s, t3, e3, u3, A3, -⟩ := s3 c3
  have A3' := A2.trans A3
  refine wp_seq (wp_edge hP (E.toStage.next A3'.toKeeps) (by decide) fun m4 l4 g4 A4 => ?_)
  have A4' := A3'.trans A4
  refine wp_pair (E.toStage.next A4'.toKeeps) (A := a) (B := d) (by show TyAt m4 (l4 7) a; rw [g4 7 (by decide)]; exact t2.next (K3.trans A4.toKeeps))
    (by show TyAt m4 (l4 8) d; rw [g4 8 (by decide)]; exact t3.next A4.toKeeps) fun m5 _ r5 _ A5 t5 =>
    ⟨(A4'.trans A5).toKeeps, fun _ =>
      ⟨_, .lam s, t5, by rw [← e3]; rfl, uses_pair u1 u3, (A4'.trans A5).to ?_, fun _ => rfl⟩⟩
  have e3 : R.set l2 8 r3 3 = l 3 := q 3 (by decide) (by decide)
  have e1 : R.set l 14 ((Exp.lit (pack "fun x".toList)).eval m l) 3 = l 3 := rfl
  have e2 : R.set l 14 ((Exp.lit (pack "fun x".toList)).eval m l) 2 = Δ.types.length := E.l2
  rw [e3, e1, e2, List.append_nil]
  exact (binder_text (l 3) Δ.types.length (word "fun") (word "=>") a _).symm

/-- From the body of a binder with the word `w` to the sentence `t`. -/
def Con (U : Name → Prop) (Δ : Binders) (t : Tree) (w : List Char) (a : Ty) (p : Tree) : Prop :=
  ∀ s : Tm Op (a :: Δ.types) .prop, s.expand.enc (underBinder Δ.raw) = p → Uses U p →
    ∃ s' : Tm Op Δ.types .prop, s'.expand.enc Δ.raw = t ∧ Uses U t ∧ s'.numeral = none ∧
      ∀ f, sp (s'.words (decide (f ≠ 0))) = headText f Δ.types.length w a ++ ", ".toList.map byte ++ sp (s.words false) ++ opened f ") "

theorem tell_all (O : Owns M U) (ih : IH P U M n) (E : Env M Δ m l) {t : Tree} {e : Nat} (ht : T M e t) (h4 : l 4 = rd M .nd e) (h5 : l 5 = 0)
    (c : (isPi &4).holds m l) : wp P n tellP.all (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m l := by
  obtain ⟨A, b, rfl, hA, hb⟩ := pi_inv (w := &4) h4 ht c
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  generalize hl0 : R.set (R.set (R.set (R.set l 9 _) 10 _) 11 _) 13 _ = l0
  have h11 : l0 11 = rd M .nd ((argE &4).eval m l) := by rw [← hl0]; exact E.at hb
  have h9 : l0 9 = rd M .nd ((fnE &4).eval m l) := by rw [← hl0]; exact E.at hA
  have h10 : l0 10 = rd m .nd ((argE &9).eval m l0) := by rw [← hl0]; rfl
  have h13 : l0 13 = 0 := by rw [← hl0]; rfl
  have q0 : ∀ y < 6, l0 y = l y := fun y hy => by
    rw [← hl0]; show (if y = 13 then _ else if y = 11 then _ else if y = 10 then _ else if y = 9 then _ else l y) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  clear hl0
  let J : Mem → Loc → Prop := fun m1 l1 => m1 = m ∧ (∀ y < 6, l1 y = l y) ∧ l1 11 = l0 11 ∧ (l1 13 = 0 ∨ ∃ A' w p, T M (l1 6) A' ∧ T M (l1 12) p ∧
    l1 14 = pack w ∧ Good w ∧ ∀ a, A' = a.enc → Uses U A' → Con U Δ (.pi A b) w a p)
  refine wp_seq (wp_mono (Q' := J) (wp_ite (fun c1 => wp_when (fun c2 => ?_) fun _ => ⟨rfl, q0, rfl, .inl h13⟩) fun _ => ?_) fun m1 l1 j => wp_seq (wp_loop J j ?_ ?_))
  · have h := own_inv (w := &11) h11 hb O E.toStage (c := `False) rfl c1
    obtain ⟨c2, c3, c4⟩ := c2
    obtain ⟨A', X, rfl, hA', hX⟩ := pi_inv (w := &9) h9 hA c2
    obtain ⟨p, F, rfl, hp, hF⟩ := pi_inv (w := &10) (h10.trans (E.at hX)) hX c3
    have h' := own_inv (w := L .nd (argE &10)) (E.at hF) hF O E.toStage (c := `False) rfl c4
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, fun y hy => ?_, rfl, .inr ⟨A', "exists x".toList, p, hA', hp, rfl, by decide,
      fun a ea u1 s es us => ⟨.ex a s, ?_, uses_pair (uses_pair u1 (uses_pair us h'.2)) h.2, rfl, fun f => binder_text f Δ.types.length (word "exists") (word ",") a _⟩⟩⟩))))))
    · exact (((ite_eq_right (by omega) : R.set _ 13 _ y = _).trans (ite_eq_right (by omega) : R.set _ 6 _ y = _)).trans
        ((ite_eq_right (by omega) : R.set _ 12 _ y = _).trans (ite_eq_right (by omega) : R.set _ 14 _ y = _))).trans (q0 y hy)
    · rw [h.1, h'.1, ← es, ea]; rfl
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, fun y hy => ?_, rfl, .inr ⟨A, "forall x".toList, b, ?_, ?_, rfl, by decide,
      fun a ea u1 s es us => ⟨.all a s, by rw [← es, ea]; rfl, uses_pair u1 us, rfl, fun f => binder_text f Δ.types.length (word "forall") (word ",") a _⟩⟩⟩))))))
    · exact (((ite_eq_right (by omega) : R.set _ 13 _ y = _).trans (ite_eq_right (by omega) : R.set _ 6 _ y = _)).trans
        ((ite_eq_right (by omega) : R.set _ 12 _ y = _).trans (ite_eq_right (by omega) : R.set _ 14 _ y = _))).trans (q0 y hy)
    · show T M (l0 4 / _ % _) A; rw [q0 4 (by decide)]; exact hA
    · show T M (l0 4 % _) b; rw [q0 4 (by decide)]; exact hb
  · rintro k _ m2 l2 ⟨rfl, q, g11, r⟩ c2
    have c2 : l2 13 / 2 ^ 62 = 2 := c2
    exact wp_set ⟨rfl, fun y hy => (ite_eq_right (by omega) : R.set _ 13 _ y = _).trans (q y hy), g11, .inr (r.resolve_left fun e => by rw [e] at c2; cases c2)⟩
  rintro m2 l1 ⟨em, q, g11, r⟩ _
  have em := em.symm; subst em
  have ef : ∀ (l3 : Loc) m', l3 4 = l 4 → (fnE &4).eval m' l3 = (fnE &4).eval m l := fun l3 m' h => by show l3 4 / _ % _ = _; rw [h]; rfl
  refine wp_ite (fun _ => ?_) fun c1 => ?_
  · refine wp_ite (fun c2 => ?_) fun _ => ?_
    · have h := own_inv (w := &11) (g11.trans h11) hb O E.toStage (c := `False) rfl c2
      cases h.1
      refine wp_seq (wp_say' hP E.toStage fun m3 l3 g3 A3 => ?_)
      have q : ∀ y < 6, l3 y = l y := fun y h1 => (g3 y (by omega)).trans (q y h1)
      have E3 := E.next (l' := l3) A3.toKeeps (q 1 (by decide)) (q 2 (by decide))
      refine wp_seq (wp_sub hP.tell ih E3 (t := A) (by rw [ef _ _ (q 4 (by decide))]; exact hA) fun m4 r4 T4 => ?_)
      refine wp_when (fun c4 => wp_set ?_) fun _ => .fail (A3.toKeeps.trans T4.keeps) ((q 5 (by decide)).trans h5)
      have c4 : r4 = 1 := c4
      obtain ⟨d, s, t4, e4, u4, A4, -⟩ := T4.says (by rw [c4]; decide)
      cases (c4 ▸ t4).one
      have A4 := A3.trans A4
      exact ⟨A4.toKeeps, fun _ => ⟨.prop, .not s, .prop, by rw [← e4]; rfl, uses_pair u4 h.2, A4.to (by simp [Tm.words, sp_cons, word]), fun _ => rfl⟩⟩
    · refine wp_seq (wp_say' hP E.toStage fun m3 l3 g3 A3 => ?_)
      have q : ∀ y < 6, l3 y = l y := fun y h1 => (g3 y (by omega)).trans (q y h1)
      have E3 := E.next (l' := l3) A3.toKeeps (q 1 (by decide)) (q 2 (by decide))
      refine wp_seq (wp_sub hP.tell ih E3 (t := A) (by rw [ef _ _ (q 4 (by decide))]; exact hA) fun m4 r4 T4 => ?_)
      refine wp_when (fun c4 => ?_) fun _ => .fail (A3.toKeeps.trans T4.keeps) ((q 5 (by decide)).trans h5)
      have c4 : r4 = 1 := c4
      obtain ⟨d, s, t4, e4, u4, A4, -⟩ := T4.says (by rw [c4]; decide)
      cases (c4 ▸ t4).one
      have A4 := A3.trans A4
      refine wp_seq (wp_say' hP (E.toStage.next A4.toKeeps) fun m5 l5 g5 A5 => ?_)
      have q : ∀ y < 6, l5 y = l y := fun y h1 => ((g5 y (by omega)).trans (ite_eq_right (by omega))).trans (q y h1)
      have A5 := A4.trans A5
      have E5 := E.next (l' := l5) A5.toKeeps (q 1 (by decide)) (q 2 (by decide))
      refine wp_seq (wp_body hP.tell ih E5 (b := none) (ev := (argE &4).eval m l) (Nv := l 2) (fv := 1) (t := b) rfl
        (fun _ => by show l5 4 % _ = _; rw [q 4 (by decide)]; rfl) (fun _ => q 2 (by decide)) (fun _ => rfl) E.l2 hb fun m6 r6 K6 s6 => ?_)
      refine wp_when (fun c6 => ?_) fun _ => .fail (A5.toKeeps.trans K6) ((q 5 (by decide)).trans h5)
      have c6 : r6 = 1 := c6
      obtain ⟨d, s', t6, e6, u6, A6, -⟩ := s6 (by rw [c6]; decide)
      cases (c6 ▸ t6).one
      have A6 := A5.trans A6
      refine wp_seq (wp_say' hP (E.toStage.next A6.toKeeps) fun m7 l7 g7 A7 => wp_set ?_)
      have A7 := A6.trans A7
      exact ⟨A7.toKeeps, fun _ => ⟨.prop, .imp s s', .prop, by rw [← e4, ← e6]; rfl, uses_pair u4 u6,
        A7.to (by simp [Tm.words, sp_cons, sp_append, sp_nil, word, Binders.types]), fun _ => rfl⟩⟩
  · obtain ⟨A', w, p, hA', hp, h14, hw, con⟩ := r.resolve_left fun e => c1 ⟨fun h => absurd (e ▸ h.1 : 0 / 2 ^ 58 = 49) (by decide),
      fun h => absurd (e ▸ h.1 : 0 / 2 ^ 58 = 50) (by decide)⟩
    refine wp_seq (wp_bind hP O (E.next (.refl _ _) (q 1 (by decide)) (q 2 (by decide))) h14 hw (fun _ _ g => g 6 (by decide)) hA' fun m1 l3 g3 K1 r1 => ?_)
    have q : ∀ y < 6, l3 y = l y := fun y h => (g3 y (by omega) (by omega)).trans (q y h)
    refine wp_when (fun c1 => ?_) fun _ => .fail K1 ((q 5 (by decide)).trans h5)
    obtain ⟨a, t1, ea, u1, A1⟩ := r1 c1
    rw [‹∀ y < 6, l1 y = l y› 3 (by decide), ‹∀ y < 6, l1 y = l y› 2 (by decide)] at A1
    rw [← g3 12 (by decide) (by decide)] at hp
    have con := con a ea u1
    refine wp_seq (wp_say' hP (E.toStage.next A1.toKeeps) fun m2 l2 g2 A2 => ?_)
    have t2 : TyAt m2 (l2 7) a := g2 7 (by decide) ▸ t1.next A2.toKeeps
    have q : ∀ y < 6, l2 y = l y := fun y h1 => (g2 y (by omega)).trans (q y h1)
    have A2 := A1.trans A2
    have E2 := E.next (l' := l2) A2.toKeeps (q 1 (by decide)) (q 2 (by decide))
    have := Δ.types_le
    have := E.depth
    have := E.l2
    refine wp_seq (wp_body hP.tell ih E2 (b := some a) (ev := l2 12) (Nv := l 2 + 1) (fv := 0) (t := p) t2
      (fun _ => rfl) (fun _ => by show (l2 2 + 1) % 2 ^ 64 = _; rw [q 2 (by decide)]; omega) (fun _ => rfl)
      (by rw [E.l2]; rfl) (g2 12 (by decide) ▸ hp) fun m3 r3 K3 s3 => ?_)
    refine wp_when (fun c3 => ?_) fun _ => .fail (A2.toKeeps.trans K3) ((q 5 (by decide)).trans h5)
    have c3 : r3 = 1 := c3
    obtain ⟨d, s, t3, e3, u3, A3, -⟩ := s3 (by rw [c3]; decide)
    cases (c3 ▸ t3).one
    have A3 := A2.trans A3
    refine wp_seq (wp_edge hP (E.toStage.next A3.toKeeps) (by decide) fun m4 l4 g4 A4 => wp_set ?_)
    have A4 := A3.trans A4
    obtain ⟨s', e', u', n', w'⟩ := con s e3 u3
    refine ⟨A4.toKeeps, fun _ => ⟨.prop, s', .prop, e', u', A4.to ?_, fun _ => n'⟩⟩
    rw [w', E.l2, show R.set l2 8 r3 3 = l 3 from q 3 (by decide)]; rfl

end Soulgem.Report
