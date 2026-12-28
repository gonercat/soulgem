module

public import Soulgem.Checker.Blocks.InVars
public import Soulgem.Checker.Evaluate.SpineOk

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat}

namespace Tree

variable {ρ : Nat → Tree} (t : Tree) (d : Nat)

theorem lift_instL (s : Nat) : (t.lift s d).instL ps ls = (t.instL ps ls).lift s d := by
  induction t generalizing d <;> simp_all [lift, instL]

end Tree

namespace Cxt

abbrev trees (Δ : Cxt) : List Tree := Δ.map Prod.fst

def locs (ps : List Name) (ls : List RawLevel) (r : Nat → Nat) (Δ : Cxt) : Locals :=
  (cxtVars ps ls r Δ.trees).zip (Δ.map Prod.snd).reverse

def Good (Φ : Table) (D : Set Name) (Δ : Cxt) : Prop := ∀ (d : Nat) x, Δ[d]? = some x → Cxt.Has Φ D (Δ.take d) x.1

variable {Δ : Cxt}

theorem Good.take (h : Δ.Good Φ D) (k : Nat) : Cxt.Good Φ D (Δ.take k) := fun d x hx => by
  rw [List.getElem?_take] at hx
  split at hx
  · next hd => rw [List.take_take, Nat.min_eq_left hd.le]; exact h d x hx
  · cases hx

theorem Good.init {Ε : Cxt} (h : Cxt.Good Φ D (Δ ++ Ε)) : Δ.Good Φ D := by simpa using h.take Δ.length

theorem Good.snoc (h : Δ.Good Φ D) {x} (hx : Δ.Has Φ D x.1) : Cxt.Good Φ D (Δ ++ [x]) := fun d y hy => by
  by_cases e : d < Δ.length
  · rw [List.getElem?_append_left e] at hy
    rw [List.take_append_of_le_length e.le]; exact h d y hy
  · have := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.length_append, List.length_singleton] at this
    obtain rfl : d = Δ.length := by omega
    simp at hy
    subst hy
    simpa using hx

theorem Good.last {x} (h : Cxt.Good Φ D (Δ ++ [x])) : Δ.Has Φ D x.1 := by simpa using h Δ.length x (by simp)

theorem locs_snoc (Δ : Cxt) (x : Tree × RRole) :
    locs ps ls r (Δ ++ [x]) = ((r Δ.length, x.1.inVars ps ls r Δ.trees), x.2) :: locs ps ls r Δ := by
  simp only [locs, trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map, List.reverse_append]
  rfl

theorem locs_fst (Δ : Cxt) : (locs ps ls r Δ).map Prod.fst = cxtVars ps ls r Δ.trees :=
  List.map_fst_zip (by simp [trees])

theorem role_some {i : Nat} (h : i < Δ.length) : ∃ ρ, Δ.role i = some ρ :=
  ⟨_, by rw [role, List.getElem?_eq_getElem (by simpa using h)]; rfl⟩

theorem has_bvar {i : Nat} (h : i < Δ.length) : Δ.Has Φ D (.bvar i) :=
  ⟨fun j hj => by cases hj; exact h, rfl, fun _ h => h.elim⟩

theorem Good.has (h : Δ.Good Φ D) {t : Tree} (ht : Δ.Has Φ D t) : (locs ps ls r Δ).Has (t.inVars ps ls r Δ.trees) := by
  induction Δ using List.reverseRecOn generalizing t with
  | nil =>
    intro x hx
    rcases (Tree.atoms_close_iff _ _ _).mp hx with h1 | ⟨i, h1, _⟩
    · rw [Tree.atoms_instL _ _ _ ht.atoms] at h1; exact h1.elim
    · rw [Tree.reads_instL, Nat.zero_add] at h1; exact absurd (ht.reads _ h1) (Nat.not_lt_zero _)
  | append_singleton Δ y ih =>
    have ih {t} := @ih h.init t
    intro x hx
    rcases (Tree.atoms_close_iff _ _ _).mp hx with h1 | ⟨i, h1, h2⟩
    · rw [Tree.atoms_instL _ _ _ ht.atoms] at h1; exact h1.elim
    · rw [Tree.reads_instL, Nat.zero_add] at h1
      have h3 := ht.reads _ h1
      rw [locs_snoc]
      simp only [trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map] at h2
      cases i with
      | zero =>
        rcases h2 with h2 | h2
        · cases h2; exact ⟨_, List.mem_cons_self, trivial⟩
        · exact (ih h.last).cons _ x h2
      | succ i =>
        rw [List.length_append, List.length_singleton] at h3
        exact (ih (has_bvar (Nat.lt_of_succ_lt_succ h3))).cons _ x h2

theorem Good.consts (h : Δ.Good Φ D) {t : Tree} (ht : Δ.Has Φ D t) : (t.inVars ps ls r Δ.trees).consts Φ ⊆ D := by
  induction Δ using List.reverseRecOn generalizing t with
  | nil =>
    intro x hx
    rcases (Tree.consts_close_iff _ _ _).mp hx with h1 | ⟨i, h1, _⟩
    · rw [Tree.consts_instL _ _ _ _ ht.atoms] at h1; exact ht.consts h1
    · rw [Tree.reads_instL, Nat.zero_add] at h1; exact absurd (ht.reads _ h1) (Nat.not_lt_zero _)
  | append_singleton Δ y ih =>
    have ih {t} := @ih h.init t
    intro x hx
    rcases (Tree.consts_close_iff _ _ _).mp hx with h1 | ⟨i, h1, h2⟩
    · rw [Tree.consts_instL _ _ _ _ ht.atoms] at h1; exact ht.consts h1
    · rw [Tree.reads_instL, Nat.zero_add] at h1
      have h3 := ht.reads _ h1
      simp only [trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map] at h2
      cases i with
      | zero => exact ih h.last h2
      | succ i =>
        rw [List.length_append, List.length_singleton] at h3
        exact ih (has_bvar (Nat.lt_of_succ_lt_succ h3)) h2

end Cxt

theorem Cxt.Has.args {Δ : Cxt} {f : Tree} {as : List Tree} (h : Δ.Has Φ D (f.apps as)) : ∀ a ∈ as, Δ.Has Φ D a := fun a ha =>
  ⟨fun i hi => h.reads i (R.reads_apps_of as f (.inr ⟨a, ha, hi⟩)), Set.eq_empty_of_forall_notMem fun x hx => by
    have : x ∈ (f.apps as).atoms := by rw [Tree.atoms_apps]; exact .inr ⟨a, ha, hx⟩
    rw [h.atoms] at this; exact this, fun c hc => h.consts (by rw [Tree.consts_apps]; exact .inr ⟨a, ha, hc⟩)⟩

end Soulgem
