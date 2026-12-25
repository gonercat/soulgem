module

public import Soulgem.Checker.Blocks.InVars
public import Soulgem.Theory.Blocks.Good

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} {Γ As : List Tree}

theorem vars_take_sub (Γ : List Tree) (d : Nat) {x} (h : x ∈ cxtVars ps ls r (Γ.take d)) : x ∈ cxtVars ps ls r Γ := by
  rw [← List.take_append_drop d Γ, vars_append]; exact List.mem_append_right _ h

theorem Scoped.left {Δ : List Tree} (h : Scoped (Γ ++ Δ)) : Scoped Γ := by
  have := h.take Γ.length; rwa [List.take_left] at this

theorem inVars_atoms (h : Scoped Γ) {t : Tree} (ht : t.atoms = ∅) : ∀ y ∈ (t.inVars ps ls r Γ).atoms, y ∈ cxtVars ps ls r Γ := by
  generalize hn : Γ.length = n
  induction n using Nat.strongRecOn generalizing Γ t with
  | _ n ih =>
    intro y hy
    rw [Tree.inVars, Tree.within] at hy
    rcases Tree.atoms_close _ 0 y hy with h1 | ⟨i, h1⟩
    · rw [Tree.atoms_instL _ _ _ ht] at h1; exact h1.elim
    · unfold atomAt at h1
      split at h1
      · next z hz =>
        have hz := List.mem_of_getElem? hz
        rcases h1 with rfl | h1
        · exact hz
        · obtain ⟨d, A, hd, rfl⟩ := vars_mem.mp hz
          have hl := (List.getElem?_eq_some_iff.mp hd).1
          exact vars_take_sub Γ d (ih d (by omega) (h.take d) (h d A hd).1 (by rw [List.length_take]; omega) y h1)
      · exact h1.elim

theorem vars_fresh (hr : Function.Injective r) {A x} (hx : x ∈ cxtVars ps ls r Γ) (T : Tree) : x ≠ (r (Γ ++ A).length, T) := by
  obtain ⟨d, B, hd, rfl⟩ := vars_mem.mp hx
  have := (List.getElem?_eq_some_iff.mp hd).1
  intro e
  have := hr (Prod.mk.inj e).1
  simp at this; omega

theorem newVars_snoc (Γ As : List Tree) (A : Tree) :
    (newVars ps ls r Γ (As ++ [A])).reverse = (r (Γ ++ As).length, A.inVars ps ls r (Γ ++ As)) :: (newVars ps ls r Γ As).reverse := by
  have h1 := vars_append (ps := ps) (ls := ls) (r := r) Γ (As ++ [A])
  rw [← List.append_assoc, vars_snoc, vars_length, vars_append Γ As, ← List.cons_append] at h1
  exact (List.append_cancel_right h1).symm

theorem extends_vars (hr : Function.Injective r) (h : Scoped (Γ ++ As)) {L M : Locals} (hL : L.map (·.1) = cxtVars ps ls r Γ)
    (hM : M.map (·.1) = (newVars ps ls r Γ As).reverse) : L.Extends M := by
  induction As using List.reverseRecOn generalizing M with
  | nil =>
    obtain rfl : M = [] := by simpa [newVars] using hM
    trivial
  | append_singleton As A ih =>
    rw [← List.append_assoc] at h
    have h0 : Scoped (Γ ++ As) := h.left
    rw [newVars_snoc] at hM
    cases M with
    | nil => simp at hM
    | cons z M =>
      obtain ⟨h1, h2⟩ := List.cons.inj hM
      have h3 : (M ++ L).map (·.1) = cxtVars ps ls r (Γ ++ As) := by rw [List.map_append, h2, hL, vars_append]
      have mem : ∀ y, y ∈ cxtVars ps ls r (Γ ++ As) ↔ ∃ ρ, (y, ρ) ∈ M ++ L := fun y => by
        rw [← h3, List.mem_map]
        exact ⟨fun ⟨a, ha, e⟩ => ⟨a.2, by rw [← e]; exact ha⟩, fun ⟨ρ, h⟩ => ⟨_, h, rfl⟩⟩
      have hA := h (Γ ++ As).length A (by simp)
      refine ⟨ih h0 h2, fun ρ hρ => ?_, fun y hy => ?_⟩
      · have := (mem _).mpr ⟨ρ, hρ⟩
        rw [show z.1 = _ from h1] at this
        exact vars_fresh (A := []) hr this (A.inVars ps ls r (Γ ++ As)) (by simp)
      · rw [show z.1 = _ from h1] at hy
        obtain ⟨ρ, h4⟩ := (mem _).mp (inVars_atoms h0 hA.1 y hy)
        exact ⟨ρ, h4, trivial⟩

theorem opens_vars (hr : Function.Injective r) (h : Scoped (Γ ++ As)) {u : Tree} (hu : u.atoms = ∅) :
    OpensTo ((As.foldr .pi u).inVars ps ls r Γ) (newVars ps ls r Γ As).reverse (u.inVars ps ls r (Γ ++ As)) := by
  induction As using List.reverseRecOn generalizing u with
  | nil => simpa [newVars] using OpensTo.nil
  | append_singleton As A ih =>
    rw [← List.append_assoc] at h
    have h0 : Scoped (Γ ++ As) := h.left
    have hA := (h (Γ ++ As).length A (by simp)).1
    have h1 := ih h0 (u := .pi A u) (by simp [Tree.atoms, hA, hu])
    rw [List.foldr_append, newVars_snoc, ← List.append_assoc]
    have e : (u.inVars ps ls r (Γ ++ As ++ [A])) =
        ((u.instL ps ls).close (atomAt (cxtVars ps ls r (Γ ++ As))) 1).inst (.atom (r (Γ ++ As).length) (A.inVars ps ls r (Γ ++ As))) := by
      rw [Tree.inst_close (fun i => by unfold atomAt; split; exacts [fun _ h => h.elim, fun _ h => h.elim]), Tree.inVars, Tree.within, vars_snoc, vars_length]
      congr 1; funext i; cases i <;> rfl
    rw [e]
    refine .cons (r (Γ ++ As).length, A.inVars ps ls r (Γ ++ As)) h1 fun hx => ?_
    rcases Tree.atoms_close _ 1 _ hx with h2 | ⟨i, h2⟩
    · rw [Tree.atoms_instL _ _ _ hu] at h2; exact h2.elim
    · have h3 : (r (Γ ++ As).length, A.inVars ps ls r (Γ ++ As)) ∈ cxtVars ps ls r (Γ ++ As) := by
        unfold atomAt at h2
        split at h2
        · next z hz =>
          have hz := List.mem_of_getElem? hz
          rcases h2 with h2 | h2
          · rw [h2]; exact hz
          · obtain ⟨d, B, hd, rfl⟩ := vars_mem.mp hz
            exact vars_take_sub _ d (inVars_atoms (h0.take d) (h0 d B hd).1 _ h2)
        · exact h2.elim
      exact vars_fresh (A := []) hr h3 (A.inVars ps ls r (Γ ++ As)) (by simp)

end Soulgem
