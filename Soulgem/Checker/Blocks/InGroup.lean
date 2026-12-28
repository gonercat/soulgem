module

public import Soulgem.Checker.Blocks.PutTerms

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat}

theorem double_inj : Function.Injective fun k : Nat => 2 * k := fun a b h => by simp at h; exact h

namespace Tree

theorem lift_atoms (s : Nat) (t : Tree) (c : Nat) : (t.lift s c).atoms = t.atoms := by
  induction t generalizing c <;> simp_all [lift, atoms]

theorem lift_consts (s : Nat) (t : Tree) (c : Nat) : (t.lift s c).consts Φ = t.consts Φ := by
  induction t generalizing c <;> simp_all [lift, consts]

end Tree

theorem zip_get {α β : Type} {xs : List α} {ys : List β} {i : Nat} {a b} (h : xs[i]? = some a) (h' : ys[i]? = some b) :
    (xs.zip ys)[i]? = some (a, b) := List.getElem?_zip_eq_some.mpr ⟨h, h'⟩

namespace Cxt

variable {Δ Ε : Cxt}

theorem Good.append (h : Δ.Good Φ D) (hx : ∀ (f : Nat) x, Ε[f]? = some x → Cxt.Has Φ D (Δ ++ Ε.take f) x.1) :
    Cxt.Good Φ D (Δ ++ Ε) := by
  induction Ε using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton Ε x ih =>
    rw [← List.append_assoc]
    refine (ih fun f y hy => ?_).snoc (by simpa using hx Ε.length x (by simp))
    have hf := (List.getElem?_eq_some_iff.mp hy).1
    have := hx f y (by rw [List.getElem?_append_left hf]; exact hy)
    rwa [List.take_append_of_le_length (Nat.le_of_lt hf)] at this

theorem Has.lift {t : Tree} (h : Δ.Has Φ D t) {s : Nat} (hs : Ε.length = s) : Cxt.Has Φ D (Δ ++ Ε) (t.lift s 0) := by
  refine ⟨fun i hi => ?_, (Tree.lift_atoms ..).trans h.atoms, (Tree.lift_consts (Φ := Φ) ..).symm ▸ h.consts⟩
  rcases Tree.lift_reads.mp hi with ⟨h1, _⟩ | ⟨h1, h2⟩
  · omega
  · have := h.reads _ h2
    rw [List.length_append]; omega

@[simp] theorem types_length (g : Nat) (own : List Tree) : (types g own).length = own.length := by simp [types]

theorem types_get {g : Nat} {own : List Tree} {s : Nat} : (types g own)[s]? = (own[s]?).map fun A => (A.lift s 0, .type (g, s)) := by
  simp [types, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem Good.types (h : Δ.Good Φ D) {g : Nat} {own : List Tree} (ho : ∀ A ∈ own, Δ.Has Φ D A) : Cxt.Good Φ D (Δ ++ types g own) :=
  h.append fun s x hx => by
    rw [types_get] at hx
    obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := (List.getElem?_eq_some_iff.mp hA).1
    exact (ho A (List.mem_of_getElem? hA)).lift (by simp; omega)

end Cxt

def DForm.role : DForm → RRole
  | .const => .plain
  | _ => .recursive

namespace DCtor

variable {C : DCtor} {φs : List DForm}

theorem fields_eq (C : DCtor) (φs : List DForm) (f : Nat) :
    Cxt.fields C φs f = ((C.fields.zip φs).map fun x => (x.1, x.2.role)).take f := by
  unfold Cxt.fields
  congr 2

theorem fields_trees (hl : φs.length = C.fields.length) (f : Nat) : (Cxt.fields C φs f).trees = C.fields.take f := by
  rw [fields_eq, Cxt.trees, List.map_take, List.map_map]
  congr 1
  exact List.map_fst_zip (by omega)

theorem fields_length (hl : φs.length = C.fields.length) (f : Nat) : (Cxt.fields C φs f).length = min f C.fields.length := by
  have := congrArg List.length (fields_trees hl f)
  simpa [Cxt.trees] using this

theorem fields_get {f k : Nat} {t ψ} (hk : k < f) (h : C.fields[k]? = some t) (h' : φs[k]? = some ψ) :
    (Cxt.fields C φs f)[k]? = some (t, ψ.role) := by
  rw [fields_eq, List.getElem?_take, ite_eq_left hk, List.getElem?_map, zip_get h h']; rfl

theorem fields_take {f k : Nat} (h : k ≤ f) : (Cxt.fields C φs f).take k = Cxt.fields C φs k := by
  rw [fields_eq, fields_eq, List.take_take, Nat.min_eq_left h]

end DCtor

end Soulgem
