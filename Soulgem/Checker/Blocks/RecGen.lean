module

public import Soulgem.Theory.Blocks.RecUndo
public import Soulgem.Theory.Blocks.Conds
public import Soulgem.Theory.Blocks.Stored
public import Soulgem.Theory.Blocks.Arrow

@[expose] public section

namespace Soulgem

open Metalean

variable {A : Name → Nat → Prop}

theorem RawLevel.levelsIn_subst {ps qs : List Name} {us : List RawLevel} (hu : ∀ u ∈ us, u.levelsIn qs) (hl : us.length = ps.length) :
    ∀ {l : RawLevel}, l.levelsIn ps → (l.subst ps us).levelsIn qs := by
  intro l
  induction l with
  | zero => exact fun _ => rfl
  | succ a ih => exact ih
  | max a b h1 h2 | imax a b h1 h2 =>
    intro h
    simp only [levelsIn, subst, Bool.and_eq_true] at h ⊢
    exact ⟨h1 h.1, h2 h.2⟩
  | param p =>
    intro h
    have h1 : ps.idxOf p < us.length := hl ▸ List.idxOf_lt_length_iff.mpr (by simpa [levelsIn] using h)
    simp only [subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    exact hu _ (List.getElem_mem h1)

namespace Tree

theorem lift_put_at {W : Nat → Tree} (n h : Nat) (t : Tree) (d : Nat) : (t.put W (d + n)).lift h d =
    t.put (fun i => if i < n then .bvar (i + h) else (W (i - n)).lift (n + h) 0) d := by
  have hL (d : Nat) (x : Tree) : ∀ c, (x.lift (d + n) c).lift h (c + d) = (x.lift (n + h) c).lift d c := by
    induction x with
    | bvar i =>
      intro c
      by_cases h1 : i < c
      · simp [lift, h1, show i < c + d by omega]
      · simp only [lift, ite_eq_right h1, show ¬ i + (d + n) < c + d by omega, show ¬ i + (n + h) < c by omega, ite_false]
        congr 1; omega
    | app a b h1 h2 => intro c; simp only [lift, h1, h2]
    | lam a b h1 h2 | pi a b h1 h2 => intro c; simp only [lift, h1, ← h2, Nat.add_right_comm]
    | letE a v b h1 h2 h3 => intro c; simp only [lift, h1, h2, ← h3, Nat.add_right_comm]
    | proj S i e ih => intro c; simp only [lift, ih]
    | _ => intro c; rfl
  induction t generalizing d with
  | bvar i =>
    by_cases h1 : i < d
    · simp only [put, ite_eq_left h1, ite_eq_left (show i < d + n by omega), lift]
    · by_cases h2 : i < d + n
      · simp only [put, ite_eq_right h1, ite_eq_left h2, ite_eq_left (show i - d < n by omega), lift, Nat.not_lt_zero, ite_false]
        congr 1; omega
      · have := hL d (W (i - (d + n))) 0
        rw [Nat.zero_add] at this
        simp only [put, ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬ i - d < n by omega), show i - d - n = i - (d + n) by omega, this]
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [put, lift, h1, h2]
  | lam a b h1 h2 | pi a b h1 h2 => simp only [put, lift, h1, ← h2, Nat.add_right_comm]
  | letE a v b h1 h2 h3 => simp only [put, lift, h1, h2, ← h3, Nat.add_right_comm]
  | proj S i e ih => simp only [put, lift, ih]

theorem foldr_put {c} (hc : IsBinder c) (W : Nat → Tree) : ∀ (ds : List Tree) (e : Tree) (d : Nat),
    (ds.foldr c e).put W d = (ds.mapIdx fun i a => a.put W (d + i)).foldr c (e.put W (d + ds.length))
  | [], _, _ => rfl
  | a :: ds, e, d => by
    have h1 := foldr_put hc W ds e (d + 1)
    have h2 : (fun (i : Nat) (a : Tree) => a.put W (d + 1 + i)) = fun i a => a.put W (d + (i + 1)) := by funext i a; congr 1; omega
    rw [h2, show d + 1 + ds.length = d + (a :: ds).length by simp; omega] at h1
    rcases hc with rfl | rfl <;> simp only [List.foldr_cons, put, h1, List.mapIdx_cons, Nat.add_zero]

theorem foldr_instL {c} (hc : IsBinder c) (ps ls) (e : Tree) : ∀ ds : List Tree,
    (ds.foldr c e).instL ps ls = (ds.map (·.instL ps ls)).foldr c (e.instL ps ls)
  | [] => rfl
  | a :: ds => by rcases hc with rfl | rfl <;> simp only [List.foldr_cons, List.map_cons, instL, foldr_instL (.inl rfl), foldr_instL (.inr rfl)]

theorem atEnd_foldr (c) (r : Tree → Tree) (e : Tree) : ∀ ds : List Tree, (ds.foldr .pi e).atEnd c ds.length r = ds.foldr c (r e)
  | [] => rfl
  | a :: ds => by simp only [List.foldr_cons, List.length_cons, atEnd, atEnd_foldr]

end Tree

theorem argsAt_lift {P : List Tree} (s : Nat) {i : Nat} (h : i < P.length) : argsAt (P.map (·.lift s 0)) i = (argsAt P i).lift s 0 := by
  have h1 : P.reverse[i]? = some (P.reverse[i]'(by simpa using h)) := List.getElem?_eq_getElem _
  simp only [argsAt, ← List.map_reverse, List.getElem?_map, h1, Option.map_some, Option.getD_some]

theorem Frm.raw_apps {f : Frm} {X : Tree} {P : List Tree} (hw : f.w = X.apps P) (hk : f.k = P.length) {i : Nat} (hi : i < P.length) (hc : f.cut = 0) :
    f.raw i = argsAt (P.map (·.lift f.sh 0)) i := by
  have h1 : P.reverse[i]? = some (P.reverse[i]'(by simpa using hi)) := List.getElem?_eq_getElem _
  rw [argsAt_lift _ hi]
  simp only [Frm.raw, Frm.place, hc, Nat.not_lt_zero, ite_false, Nat.sub_zero, hk, hw, ite_eq_left hi]
  rw [Tree.argR_apps _ _ h1, argsAt, h1]; rfl

end Soulgem
