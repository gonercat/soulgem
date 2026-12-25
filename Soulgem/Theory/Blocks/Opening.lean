module

public import Soulgem.Checker.Blocks.PutTerms
public import Soulgem.Theory.Blocks.GenTerms
public import Soulgem.Theory.Blocks.RuleOf

/-! Terms with bound variables opened by atoms that carry their depth as number. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

namespace Tree

def opn (σ : List (Nat × Tree)) (t : Tree) : Tree := t.close (atomAt σ) 0

def Low (σ : List (Nat × Tree)) : Prop := ∀ (i : Nat) x, σ[i]? = some x → ∀ y ∈ (atom x.1 x.2).atoms, y.1 < σ.length - i

theorem Low.nil : Low ([]) := fun _ _ h => by simp at h

theorem Low.cons {σ : List (Nat × Tree)} (h : Low σ) {A : Tree} (hA : ∀ y ∈ A.atoms, y.1 < σ.length) : Low ((σ.length, A) :: σ) := by
  rintro (_ | i) x hx y hy
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    rcases hy with rfl | hy
    · simp
    · have := hA y hy; simp; omega
  · have := h i x (by simpa using hx) y hy
    simp only [List.length_cons]; omega

theorem Low.atomAt {σ : List (Nat × Tree)} (h : Low σ) {i : Nat} {y} (hy : y ∈ (Soulgem.atomAt σ i).atoms) : y.1 < σ.length := by
  unfold Soulgem.atomAt at hy
  split at hy
  · have := h i _ (by assumption) y hy; omega
  · exact hy.elim

theorem Low.close {σ : List (Nat × Tree)} (h : Low σ) {t : Tree} (ht : t.atoms = ∅) {d : Nat} {y}
    (hy : y ∈ (t.close (Soulgem.atomAt σ) d).atoms) : y.1 < σ.length := by
  rcases atoms_close t d y hy with h1 | ⟨j, h1⟩
  · rw [ht] at h1; exact h1.elim
  · exact h.atomAt h1

theorem inst_opn {σ : List (Nat × Tree)} (x : Nat × Tree) (t : Tree) :
    (t.close (atomAt σ) 1).inst (.atom x.1 x.2) = t.opn (x :: σ) := by
  rw [inst_close (closed_atomAt σ), opn]
  congr 1
  funext i
  cases i <;> rfl

theorem opn_put {σ : List (Nat × Tree)} (W : Nat → Tree) (t : Tree) : (t.put W 0).opn σ = t.close (fun i => (W i).opn σ) 0 :=
  close_put (closed_atomAt σ) W t 0

theorem opn_apps {σ : List (Nat × Tree)} (f : Tree) (as : List Tree) : (f.apps as).opn σ = (f.opn σ).apps (as.map (·.opn σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih _

end Tree

def nv (N : Nat) : Nat → List (Nat × Tree)
  | 0 => []
  | m + 1 => (N + m, .sort .zero) :: nv N m

@[simp] theorem nv_length (N m : Nat) : (nv N m).length = m := by induction m <;> simp_all [nv]

theorem nv_mem {N m : Nat} {x} (h : x ∈ nv N m) : N ≤ x.1 ∧ x.1 < N + m ∧ x.2 = .sort .zero := by
  induction m with
  | zero => cases h
  | succ m ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by simp, by simp, rfl⟩
    · have := ih h; exact ⟨this.1, by omega, this.2.2⟩

theorem nv_nodup (N m : Nat) : (nv N m).Nodup := by
  induction m with
  | zero => exact .nil
  | succ m ih => exact List.nodup_cons.mpr ⟨fun h => by have := (nv_mem h).2.1; simp at this, ih⟩

theorem nv_add (N m k : Nat) : nv N (m + k) = nv (N + m) k ++ nv N m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, nv, ih, nv, List.cons_append, Nat.add_assoc]

open Tree in
theorem nv_low {σ : List (Nat × Tree)} (h : Low σ) (m : Nat) : Low (nv σ.length m ++ σ) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have := ih.cons (A := .sort .zero) fun y hy => hy.elim
    simpa [nv, Nat.add_comm] using this

theorem atomsOf_append (xs ys : List (Nat × Tree)) : atomsOf (xs ++ ys) = atomsOf ys ++ atomsOf xs := by simp [atomsOf]

@[simp] theorem atomsOf_length (xs : List (Nat × Tree)) : (atomsOf xs).length = xs.length := by simp [atomsOf]

theorem opn_bvar {σ : List (Nat × Tree)} {a : Nat} (h : a < σ.length) :
    (Tree.bvar (σ.length - 1 - a)).opn σ = (atomsOf σ).getD a (.sort .zero) := by
  have h1 : σ.length - 1 - a < σ.length := by omega
  rw [Tree.opn, Tree.close, ite_eq_right (by omega), atomAt, Nat.sub_zero, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    atomsOf, List.getElem?_reverse (by simpa using h)]
  simp [List.getElem?_eq_getElem h1]

theorem opn_varsAt {σ : List (Nat × Tree)} {a k : Nat} (h : a + k ≤ σ.length) :
    (varsAt σ.length a k).map (·.opn σ) = ((atomsOf σ).drop a).take k := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
    have h1 : a + i < σ.length := by omega
    simp only [varsAt, List.map_map, List.getElem?_map, List.getElem?_range hi, Option.map_some, Function.comp]
    rw [opn_bvar h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl
  · rw [List.getElem?_eq_none (by simp [varsAt]; omega), List.getElem?_eq_none (by simp; omega)]

theorem opn_new {σ τ : List (Nat × Tree)} : (varsAt (τ ++ σ).length σ.length τ.length).map (·.opn (τ ++ σ)) = atomsOf τ := by
  rw [opn_varsAt (by simp; omega), atomsOf_append, List.drop_left' (by simp), List.take_of_length_le (by simp)]

def IsBinder (c : Tree → Tree → Tree) : Prop := c = .pi ∨ c = .lam

theorem IsBinder.close {c} (h : IsBinder c) (A b : Tree) (ρ : Nat → Tree) (d : Nat) :
    (c A b).close ρ d = c (A.close ρ d) (b.close ρ (d + 1)) := by rcases h with rfl | rfl <;> rfl

theorem IsBinder.atoms {c} (h : IsBinder c) (A b : Tree) : (c A b).atoms = A.atoms ∪ b.atoms := by rcases h with rfl | rfl <;> rfl

theorem IsBinder.foldr_atoms {c} (h : IsBinder c) {ds : List Tree} {r : Tree} :
    (ds.foldr c r).atoms = ∅ ↔ (∀ A ∈ ds, A.atoms = ∅) ∧ r.atoms = ∅ := by
  induction ds with
  | nil => simp
  | cons A ds ih => rw [List.foldr_cons, h.atoms, Set.union_empty_iff, ih]; simp [and_assoc]

def openDoms (σ : List (Nat × Tree)) (ds : List Tree) : List Tree :=
  (ds.zipIdx.map fun x => x.1.opn (nv σ.length x.2 ++ σ)).reverse

theorem openDoms_get {σ : List (Nat × Tree)} {ds : List Tree} {i : Nat} (h : i < ds.length) :
    (openDoms σ ds)[ds.length - 1 - i]? = some (ds[i].opn (nv σ.length i ++ σ)) := by
  rw [openDoms, List.getElem?_reverse (by simp; omega)]
  have : (ds.zipIdx.map fun x => x.1.opn (nv σ.length x.2 ++ σ)).length - 1 - (ds.length - 1 - i) = i := by simp; omega
  rw [this]
  simp [List.getElem?_eq_getElem h]

theorem Peel.foldr {c} (hc : IsBinder c) {σ : List (Nat × Tree)} (hσ : Tree.Low σ) (ds : List Tree) : ∀ {r : Tree},
    (ds.foldr c r).atoms = ∅ →
    Peel c ((ds.foldr c r).opn σ) (nv σ.length ds.length) (openDoms σ ds) (r.opn (nv σ.length ds.length ++ σ)) := by
  induction ds using List.reverseRecOn with
  | nil => intro r _; exact .nil
  | append_singleton ds A ih =>
    intro r hr
    have h0 := hr
    rw [List.foldr_append] at hr ⊢
    have h1 := ih hr
    have h2 := (hc.foldr_atoms.mp h0).2
    rw [List.foldr_cons, List.foldr_nil, Tree.opn, Tree.opn, hc.close] at h1
    have h3 := h1.cons (σ.length + ds.length, .sort .zero) fun hx => by
      have := (nv_low hσ ds.length).close h2 hx
      simp at this; omega
    rw [Tree.inst_opn] at h3
    simpa [openDoms, List.zipIdx_append, nv, Tree.opn] using h3

theorem Tree.cut_foldr {k : Nat} : ∀ {t f r : Tree}, t.cut k = some (f, r) →
    ∃ ds : List Tree, ds.length = k ∧ t = ds.foldr .pi r ∧ ∀ c g, t.atEnd c k g = ds.foldr c (g r) := by
  induction k with
  | zero =>
    intro t f r h
    cases h
    exact ⟨[], rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro t f r h
    cases t with
    | pi A b =>
      simp only [Tree.cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      obtain ⟨ds, h3, h4, h5⟩ := ih (f := x.1) (r := x.2) h1
      exact ⟨A :: ds, by simp [h3], by simp [← h4], fun c g => by simp [Tree.atEnd, h5]⟩
    | _ => cases h

theorem Tree.foldr_cut (ds : List Tree) (r : Tree) : (ds.foldr Tree.pi r).cut ds.length = some (ds.foldr .pi (.sort .zero), r) := by
  induction ds with
  | nil => rfl
  | cons A ds ih => simp [Tree.cut, ih]

theorem Tree.cut_close (ρ : Nat → Tree) {k : Nat} : ∀ {t f r : Tree} {d : Nat}, t.cut k = some (f, r) →
    (t.close ρ d).cut k = some (f.close ρ d, r.close ρ (d + k)) := by
  induction k with
  | zero => intro t f r d h; cases h; rfl
  | succ k ih =>
    intro t f r d h
    cases t with
    | pi A b =>
      simp only [Tree.cut, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      cases h2
      simp only [Tree.close, Tree.cut, ih (f := x.1) (r := x.2) h1, Option.map_some]
      rw [Nat.add_right_comm, Nat.add_assoc]
    | _ => cases h

theorem SameCut.foldr (σ : List (Nat × Tree)) (ds : List Tree) (r r' : Tree) :
    SameCut ds.length ((ds.foldr .pi r).opn σ) ((ds.foldr .pi r').opn σ) :=
  ⟨_, _, _, Tree.cut_close _ (Tree.foldr_cut ds r), Tree.cut_close _ (Tree.foldr_cut ds r')⟩

end Soulgem
