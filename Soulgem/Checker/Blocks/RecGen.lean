module

public import Soulgem.Theory.Blocks.RecUndo
public import Soulgem.Checker.Blocks.BlkArgs
public import Soulgem.Theory.Blocks.Conds
public import Soulgem.Theory.Blocks.Stored
public import Soulgem.Theory.Blocks.Arrow

@[expose] public section

namespace Soulgem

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

theorem Frm.raw_apps {f : Frm} {X : Tree} {P : List Tree} (hw : f.w = X.apps P) (hk : f.k = P.length) {i : Nat} (hi : i < P.length) (hc : f.cut = 0) :
    f.raw i = argsAt (P.map (·.lift f.sh 0)) i := by
  have h1 : P.reverse[i]? = some (P.reverse[i]'(by simpa using hi)) := List.getElem?_eq_getElem _
  rw [R.Blk.argsAt_map_lift _ _ hi]
  simp only [Frm.raw, Frm.place, hc, Nat.not_lt_zero, ite_false, Nat.sub_zero, hk, hw, ite_eq_left hi]
  rw [Tree.argR_apps _ _ h1, argsAt, h1]; rfl

end Soulgem
