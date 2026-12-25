module

public import Soulgem.Checker.Blocks.Place

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} {ζ : Sigs} {ℓ n : Nat}

namespace Tree

def ren (r : Nat → Nat) : Tree → Tree
  | atom k A => atom (r k) (A.ren r)
  | bvar i => bvar i
  | sort l => sort l
  | const c us => const c us
  | app f a => app (f.ren r) (a.ren r)
  | lam A b => lam (A.ren r) (b.ren r)
  | pi A b => pi (A.ren r) (b.ren r)
  | letE A v b => letE (A.ren r) (v.ren r) (b.ren r)
  | proj S i e => proj S i (e.ren r)
  | lit l => lit l

def renVar (r : Nat → Nat) (x : Nat × Tree) : Nat × Tree := (r x.1, x.2.ren r)

theorem consts_ren (t : Tree) : (t.ren r).consts Φ = t.consts Φ := by
  induction t <;> simp_all [ren, consts]

theorem atoms_ren {t : Tree} : ∀ {x}, x ∈ t.atoms → renVar r x ∈ (t.ren r).atoms := by
  induction t with
  | atom k A ih =>
    rintro x (rfl | h)
    · exact .inl rfl
    · exact .inr (ih h)
  | bvar | sort | const | lit => exact fun h => h.elim
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 => rintro x (h | h); exacts [.inl (h1 h), .inr (h2 h)]
  | letE A v b h1 h2 h3 => rintro x ((h | h) | h); exacts [.inl (.inl (h1 h)), .inl (.inr (h2 h)), .inr (h3 h)]
  | proj S i e ih => exact fun h => ih h

theorem ren_of_atoms {t : Tree} (h : t.atoms = ∅) : t.ren r = t := by
  induction t with
  | atom k A => exact absurd (show (k, A) ∈ (atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar | sort | const | lit => rfl
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp h
    simp only [ren, h1 a1, h2 a2]
  | letE A v b h1 h2 h3 =>
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp h
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    simp only [ren, h1 a1, h2 a2, h3 a3]
  | proj S i e ih => simp only [ren, ih h]

theorem ren_close {ρ : Nat → Tree} (t : Tree) (d : Nat) : (t.close ρ d).ren r = (t.ren r).close (fun i => (ρ i).ren r) d := by
  induction t generalizing d <;> simp_all [ren, close]
  split <;> rfl

theorem ren_within {t : Tree} (h : t.atoms = ∅) (σ : List (Nat × Tree)) :
    (t.within ps ls σ).ren r = t.within ps ls (σ.map (renVar r)) := by
  rw [within, ren_close, ren_of_atoms (atoms_instL _ _ t h), within]
  congr 1
  funext i
  simp only [atomAt, List.getElem?_map]
  cases σ[i]? <;> rfl

end Tree

theorem go_ren (I : Interp ζ ℓ) (t : Tree) : ∀ {n : Nat} (v : Val ζ ℓ n) (bv : List (Expr ζ ℓ n)),
    go I (fun x => v (Tree.renVar r x)) bv t = go I v bv (t.ren r) := by
  induction t with
  | atom | bvar | sort | const | lit => intros; rfl
  | app f a h1 h2 => intro n v bv; simp only [go, Tree.ren, h1, h2]
  | lam A b h1 h2 | pi A b h1 h2 =>
    intro n v bv
    simp only [go, Tree.ren, h1]
    have := h2 v.up (upBv bv)
    simp only [← this]; rfl
  | letE A a b h1 h2 h3 =>
    intro n v bv
    simp only [go, Tree.ren, h1, h2]
    have := h3 v.up (upBv bv)
    simp only [← this]; rfl
  | proj S i e ih => intro n v bv; simp only [go, Tree.ren, ih]

def World.ren (r : Nat → Nat) (w : World B) : World B := { w with val := fun x => w.val (Tree.renVar r x) }

theorem World.tr_ren (w : World B) (t : Tree) : (w.ren r).tr t = w.tr (t.ren r) := go_ren _ t _ _

theorem World.sat_ren {w : World B} {t : Tree} (h : w.Sat (t.ren r)) : (w.ren r).Sat t := by
  refine ⟨fun c hc => h.1 c (by rwa [Tree.consts_ren]), fun x hx => ?_⟩
  obtain ⟨t', A', h1, h2, h3⟩ := h.2 _ (Tree.atoms_ren hx)
  exact ⟨t', A', h1, (w.tr_ren x.2).trans h2, h3⟩

theorem Typed.ren {t : Tree} {l : RawLevel} (h : Typed B t (.sort l)) : Typed B (t.ren r) (.sort l) := by
  refine ⟨⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩, fun w hs => ?_⟩
  obtain ⟨t', A', h1, h2, h3⟩ := h.2 _ (World.sat_ren hs)
  exact ⟨t', A', (w.tr_ren t).symm.trans h1, h2, h3⟩

theorem EqF.ren {t u : Tree} (h : EqF B t u) : EqF B (t.ren r) (u.ren r) := fun w h1 h2 a b A C h3 h4 =>
  h (w.ren r) (World.sat_ren h1) (World.sat_ren h2) a b A C ((w.tr_ren t).trans h3) ((w.tr_ren u).trans h4)

theorem vars_go_append (Γ Δ : List Tree) (σ) : cxtVars.go ps ls r σ (Γ ++ Δ) = cxtVars.go ps ls r (cxtVars.go ps ls r σ Γ) Δ := by
  induction Γ generalizing σ with
  | nil => rfl
  | cons A Γ ih => exact ih _

theorem vars_snoc (Γ : List Tree) (A : Tree) :
    cxtVars ps ls r (Γ ++ [A]) = (r (cxtVars ps ls r Γ).length, A.inVars ps ls r Γ) :: cxtVars ps ls r Γ := vars_go_append Γ ([A]) ([])

@[simp] theorem vars_length (Γ : List Tree) : (cxtVars ps ls r Γ).length = Γ.length := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih => rw [vars_snoc, List.length_cons, ih, List.length_append]; rfl

theorem vars_append (Γ As : List Tree) : cxtVars ps ls r (Γ ++ As) = (newVars ps ls r Γ As).reverse ++ cxtVars ps ls r Γ := by
  have h : (cxtVars ps ls r (Γ ++ As)).drop As.length = cxtVars ps ls r Γ := by
    induction As using List.reverseRecOn with
    | nil => simp
    | append_singleton As A ih => rw [← List.append_assoc, vars_snoc, List.length_append]; exact ih
  rw [newVars, List.reverse_reverse, ← h, List.take_append_drop]

@[simp] theorem newVars_length (Γ As : List Tree) : (newVars ps ls r Γ As).length = As.length := by simp [newVars]

theorem vars_get (Γ : List Tree) {d : Nat} {A} (h : Γ[d]? = some A) :
    (cxtVars ps ls r Γ)[Γ.length - 1 - d]? = some (r d, A.inVars ps ls r (Γ.take d)) := by
  induction Γ using List.reverseRecOn with
  | nil => simp at h
  | append_singleton Γ B ih =>
    have hd := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at hd ⊢
    rw [vars_snoc, vars_length]
    by_cases e : d = Γ.length
    · subst e
      rw [List.getElem?_append_right le_rfl] at h
      simp at h
      simp [h]
    · rw [List.getElem?_append_left (by omega)] at h
      rw [show Γ.length + 1 - 1 - d = (Γ.length - 1 - d) + 1 by omega, List.getElem?_cons_succ, ih h, List.take_append_of_le_length (by omega)]

theorem newVars_get (Γ As : List Tree) {f : Nat} {A} (h : As[f]? = some A) :
    (newVars ps ls r Γ As)[f]? = some (r (Γ.length + f), A.inVars ps ls r (Γ ++ As.take f)) := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  have h1 := vars_get (ps := ps) (ls := ls) (r := r) (Γ ++ As) (d := Γ.length + f) (A := A)
    (by rw [List.getElem?_append_right (by omega)]; simpa using h)
  rw [vars_append, List.length_append, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)] at h1
  rw [newVars_length, show As.length - 1 - (Γ.length + As.length - 1 - (Γ.length + f)) = f by omega] at h1
  rw [h1, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem vars_mem {Γ : List Tree} {x} : x ∈ cxtVars ps ls r Γ ↔ ∃ d A, Γ[d]? = some A ∧ x = (r d, A.inVars ps ls r (Γ.take d)) := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [vars_length] at hi
    have h1 := vars_get (ps := ps) (ls := ls) (r := r) Γ (d := Γ.length - 1 - i) (List.getElem?_eq_getElem (by omega))
    rw [show Γ.length - 1 - (Γ.length - 1 - i) = i by omega, List.getElem?_eq_getElem (by simpa using hi)] at h1
    exact ⟨_, _, List.getElem?_eq_getElem (by omega), Option.some.inj h1⟩
  · rintro ⟨d, A, h, rfl⟩
    exact List.mem_of_getElem? (vars_get Γ h)

theorem vars_congr {r' : Nat → Nat} (Γ : List Tree) (h : ∀ d < Γ.length, r d = r' d) : cxtVars ps ls r Γ = cxtVars ps ls r' Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih =>
    rw [List.length_append, List.length_singleton] at h
    have ih := ih fun d hd => h d (by omega)
    rw [vars_snoc, vars_snoc, vars_length, vars_length, h _ (by omega), Tree.inVars, Tree.inVars, ih]

theorem Tree.inVars_congr {r' : Nat → Nat} {Γ : List Tree} (h : ∀ d < Γ.length, r d = r' d) (t : Tree) :
    t.inVars ps ls r Γ = t.inVars ps ls r' Γ := by rw [inVars, vars_congr Γ h, inVars]

def Scoped (Γ : List Tree) : Prop := ∀ (d : Nat) A, Γ[d]? = some A → A.atoms = ∅ ∧ ∀ i, A.reads i → i < d

theorem Scoped.take {Γ : List Tree} (h : Scoped Γ) (k : Nat) : Scoped (Γ.take k) := fun d A hd => by
  rw [List.getElem?_take] at hd
  split at hd
  · exact h d A hd
  · cases hd

theorem binders_snoc (Γ : List Tree) (A : Tree) : binders ps ls ([]) (Γ ++ [A]) =
    ((binders ps ls ([]) Γ).length, A.within ps ls (binders ps ls ([]) Γ)) :: binders ps ls ([]) Γ := binders_append Γ ([A]) ([])

theorem vars_ren {Γ : List Tree} (h : Scoped Γ) : cxtVars ps ls r Γ = (binders ps ls ([]) Γ).map (Tree.renVar r) := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih =>
    have ih := ih (by simpa using h.take Γ.length)
    have hA := (h Γ.length A (by simp)).1
    rw [vars_snoc, binders_snoc, List.map_cons, Tree.renVar, Tree.ren_within hA, ← ih, vars_length]
    have := congrArg List.length ih
    simp only [vars_length, List.length_map] at this
    rw [← this]; rfl

section

variable {Γ : List Tree} (h : Scoped Γ) {t u : Tree}
include h

theorem inVars_ren (ht : t.atoms = ∅) : t.inVars ps ls r Γ = (t.within ps ls (binders ps ls ([]) Γ)).ren r := by
  rw [Tree.ren_within ht, Tree.inVars, vars_ren h]

theorem SortIn.inVars {l} (ht : t.atoms = ∅) (h1 : SortIn B ps ls Γ t l) : Typed B (t.inVars ps ls r Γ) (.sort (l.subst ps ls)) := by
  rw [inVars_ren h ht]; exact Typed.ren h1

theorem EqIn.inVars (ht : t.atoms = ∅) (hu : u.atoms = ∅) (h1 : EqIn B ps ls Γ t u) :
    EqF B (t.inVars ps ls r Γ) (u.inVars ps ls r Γ) := by
  rw [inVars_ren h ht, inVars_ren h hu]; exact EqF.ren h1

theorem TypedIn.inVars (ht : t.atoms = ∅) (h1 : TypedIn B ps ls Γ t) (w : World B) (hs : w.Sat (t.inVars ps ls r Γ)) :
    w.IsTyped (t.inVars ps ls r Γ) := by
  rw [inVars_ren h ht] at hs ⊢
  obtain ⟨t', A', h2, h3⟩ := h1 _ (World.sat_ren hs)
  exact ⟨t', A', (w.tr_ren _).symm.trans h2, h3⟩

end

end Soulgem
