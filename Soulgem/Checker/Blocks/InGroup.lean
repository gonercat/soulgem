module

public import Soulgem.Checker.Blocks.PutTerms

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {B : Blocks Φ} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat}

theorem double_inj : Function.Injective fun k : Nat => 2 * k := fun a b h => by simp at h; exact h

theorem split_lt {n k : Nat} (h : k < n) : evenOdd n k = 2 * k := ite_eq_left h

theorem split_add (n j : Nat) : evenOdd n (n + j) = 2 * j + 1 := by simp only [evenOdd]; split <;> omega

theorem split_inj (n : Nat) : Function.Injective (evenOdd n) := fun a b h => by
  unfold evenOdd at h; split at h <;> split at h <;> omega

namespace Tree

theorem lift_reads {s : Nat} {t : Tree} : ∀ {c i}, (t.lift s c).reads i → (i < c ∧ t.reads i) ∨ (c + s ≤ i ∧ t.reads (i - s)) := by
  have under {b : Tree} {c i} (h : (i + 1 < c + 1 ∧ b.reads (i + 1)) ∨ (c + 1 + s ≤ i + 1 ∧ b.reads (i + 1 - s))) :
      (i < c ∧ b.reads (i + 1)) ∨ (c + s ≤ i ∧ b.reads (i - s + 1)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, h2⟩
    · exact .inr ⟨by omega, by rwa [show i - s + 1 = i + 1 - s by omega]⟩
  induction t with
  | bvar j =>
    intro c i h
    simp only [lift, reads] at h ⊢
    split at h <;> omega
  | atom | sort | const | lit => exact fun h => h.elim
  | app a b h1 h2 =>
    rintro c i (h | h)
    · exact (h1 h).imp (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1, .inl h.2⟩
    · exact (h2 h).imp (fun h => ⟨h.1, .inr h.2⟩) fun h => ⟨h.1, .inr h.2⟩
  | lam a b h1 h2 | pi a b h1 h2 =>
    rintro c i (h | h)
    · exact (h1 h).imp (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1, .inl h.2⟩
    · exact (under (h2 h)).imp (fun h => ⟨h.1, .inr h.2⟩) fun h => ⟨h.1, .inr h.2⟩
  | letE a v b h1 h2 h3 =>
    rintro c i (h | h | h)
    · exact (h1 h).imp (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1, .inl h.2⟩
    · exact (h2 h).imp (fun h => ⟨h.1, .inr (.inl h.2)⟩) fun h => ⟨h.1, .inr (.inl h.2)⟩
    · exact (under (h3 h)).imp (fun h => ⟨h.1, .inr (.inr h.2)⟩) fun h => ⟨h.1, .inr (.inr h.2)⟩
  | proj S i e ih => exact fun h => ih h

theorem lift_atoms (s : Nat) (t : Tree) (c : Nat) : (t.lift s c).atoms = t.atoms := by
  induction t generalizing c <;> simp_all [lift, atoms]

theorem lift_consts (s : Nat) (t : Tree) (c : Nat) : (t.lift s c).consts Φ = t.consts Φ := by
  induction t generalizing c <;> simp_all [lift, consts]

end Tree

theorem zip_get {α β : Type} {xs : List α} {ys : List β} {i : Nat} {a b} (h : xs[i]? = some a) (h' : ys[i]? = some b) :
    (xs.zip ys)[i]? = some (a, b) := List.getElem?_zip_eq_some.mpr ⟨h, h'⟩

theorem newVars_append (Γ As : List Tree) (A : Tree) : newVars ps ls r Γ (As ++ [A]) =
    newVars ps ls r Γ As ++ [(r (Γ ++ As).length, A.inVars ps ls r (Γ ++ As))] := by
  have := congrArg List.reverse (newVars_snoc (ps := ps) (ls := ls) (r := r) Γ As A)
  simpa using this

theorem newVars_take (Γ As : List Tree) (f : Nat) : (newVars ps ls r Γ As).take f = newVars ps ls r Γ (As.take f) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take]
  split
  · next h =>
    cases e : As[i]? with
    | none =>
      have h1 := List.getElem?_eq_none_iff.mp e
      rw [List.getElem?_eq_none (by simpa using h1), List.getElem?_eq_none (by simp; omega)]
    | some A =>
      rw [newVars_get Γ As e, newVars_get Γ (As.take f) (A := A) (by rw [List.getElem?_take, ite_eq_left h, e]), List.take_take, Nat.min_eq_left h.le]
  · next h => exact (List.getElem?_eq_none (by simp; omega)).symm

namespace Cxt

variable {Δ Ε : Cxt}

theorem locs_append (Δ Ε : Cxt) : locs ps ls r (Δ ++ Ε) =
    ((newVars ps ls r Δ.trees Ε.trees).zip (Ε.map Prod.snd)).reverse ++ locs ps ls r Δ := by
  induction Ε using List.reverseRecOn with
  | nil => simp [newVars]
  | append_singleton Ε x ih =>
    have e : trees (Ε ++ [x]) = trees Ε ++ [x.1] := by simp [trees]
    rw [← List.append_assoc, locs_snoc, ih, e, newVars_append, List.map_append, List.map_singleton,
      List.zip_append (by simp [trees]), List.reverse_append]
    simp [trees]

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
  rcases Tree.lift_reads hi with ⟨h1, _⟩ | ⟨h1, h2⟩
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

theorem typesOf_eq (g : Nat) (own : List Tree) {xs : List (Nat × Tree)} (h : xs.length = own.length) :
    typesOf g xs = (xs.zip ((types g own).map Prod.snd)).reverse := by
  rw [typesOf]
  congr 1
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  by_cases hi : i < xs.length
  · have h1 : ((types g own).map Prod.snd)[i]? = some (.type (g, i)) := by
      rw [List.getElem?_map, types_get, List.getElem?_eq_getElem (h ▸ hi)]; rfl
    have : (xs.zip ((types g own).map Prod.snd))[i]? = some (xs[i], .type (g, i)) :=
      zip_get (List.getElem?_eq_getElem hi) h1
    rw [this, List.getElem?_eq_getElem hi]; rfl
  · rw [List.getElem?_eq_none (Nat.not_lt.mp hi), List.getElem?_eq_none (by simp; omega)]; rfl

theorem locs_types (Δ : Cxt) (g : Nat) (own : List Tree) :
    typesOf g (newVars ps ls r Δ.trees (types g own).trees) ++ locs ps ls r Δ = locs ps ls r (Δ ++ types g own) := by
  rw [locs_append, typesOf_eq g own (by simp [trees])]

theorem own_get {g : Nat} {own : List Tree} {s : Nat} {A} (h : own[s]? = some A) :
    (newVars ps ls r Δ.trees (types g own).trees)[s]? = some (r (Δ.length + s), A.inVars ps ls r Δ.trees) := by
  have hs := (List.getElem?_eq_some_iff.mp h).1
  have h1 : (types g own).trees[s]? = some (A.lift s 0) := by rw [trees, List.getElem?_map, types_get, h]; rfl
  rw [newVars_get _ _ h1]
  have := Tree.inVars_lift (ps := ps) (ls := ls) (r := r) Δ.trees ((types g own).trees.take s) A
  rw [List.length_take, show min s (types g own).trees.length = s by simp [trees]; omega] at this
  rw [this]; simp [trees]

end Cxt

def DForm.role : DForm → RRole
  | .const => .plain
  | _ => .recursive

theorem DForm.role_inVars (Γ : List Tree) (ψ : DForm) : (ψ.inVars ps ls r Γ).role = ψ.role := by cases ψ <;> rfl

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

@[simp] theorem forms_length (Γ : List Tree) : (C.inVars ps ls Γ φs).forms.length = φs.length := by simp [inVars]

@[simp] theorem fields_length' (Γ : List Tree) : (C.inVars ps ls Γ φs).fields.length = C.fields.length := by simp [inVars]

theorem forms_get (Γ : List Tree) (f : Nat) : (C.inVars ps ls Γ φs).forms[f]? =
    (φs[f]?).map (·.inVars ps ls (evenOdd (Γ.length + f)) (Γ ++ C.fields.take f)) := by
  simp [inVars, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem locals_inVars (hl : φs.length = C.fields.length) (Δ : Cxt) (f : Nat) :
    (C.inVars ps ls Δ.trees φs).locals f ++ Δ.locs ps ls (2 * ·) = Cxt.locs ps ls (2 * ·) (Δ ++ Cxt.fields C φs f) := by
  rw [Cxt.locs_append, fields_trees hl, RICtor.locals]
  congr 2
  rw [← newVars_take]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take]
  by_cases h : i < f ∧ i < C.fields.length
  · obtain ⟨h1, h2⟩ := h
    have a1 := List.getElem?_eq_getElem h2
    have a2 := List.getElem?_eq_getElem (hl ▸ h2 : i < φs.length)
    have b1 := newVars_get (ps := ps) (ls := ls) (r := (2 * ·)) Δ.trees C.fields a1
    have b0 : (C.inVars ps ls Δ.trees φs).fields[i]? = _ := b1
    have b2 := forms_get (ps := ps) (ls := ls) (C := C) (φs := φs) Δ.trees i
    rw [a2] at b2
    have b3 : ((Cxt.fields C φs f).map Prod.snd)[i]? = some φs[i].role := by rw [List.getElem?_map, fields_get h1 a1 a2]; rfl
    rw [ite_eq_left h1, List.getElem?_map, zip_get b0 b2]
    rw [zip_get (by rw [List.getElem?_take, ite_eq_left h1]; exact b1) b3]
    simp [DForm.role_inVars]
  · have e : (((newVars ps ls (2 * ·) Δ.trees C.fields).take f).zip ((Cxt.fields C φs f).map Prod.snd))[i]? = none := by
      refine List.getElem?_eq_none ?_
      simp [fields_length hl]; omega
    rw [e]
    split
    · refine List.getElem?_eq_none ?_
      simp [hl]; omega
    · rfl

end DCtor

end Soulgem
