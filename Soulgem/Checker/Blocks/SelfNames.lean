module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Checker.Blocks.RecRow
public import Soulgem.Theory.Blocks.RecUndo
public import Soulgem.Theory.Blocks.HypOpen
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.Raw
public import Soulgem.Judge.Laws
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Judge.Facts
public import Soulgem.Theory.Typing.Basics

set_option autoImplicit true

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {us : List RawLevel} {Γ : List Tree}

/-- Each `v` on the names `ps` comes from the distinct names in `us`. -/
theorem Params.place (h : Params ps us) {α : Type} (z : α) (v : Name → α) : ∃ v' : Name → α, ∀ p ∈ ps, ∃ u, LevelEq ((RawLevel.param p).subst ps us) (.param u) ∧ v' u = v p := by
  classical
  obtain ⟨pn, inj, e⟩ := h.each
  refine ⟨fun u => if h : ∃ j : Fin ps.length, pn j = u then v ps[h.choose] else z, fun p hp => ?_⟩
  have h1 := List.idxOf_lt_length_iff.mpr hp
  have h2 : ps.idxOf p < us.length := h.length ▸ h1
  have h3 : ∃ j : Fin ps.length, pn j = pn (ps.idxOf p) := ⟨⟨_, h1⟩, rfl⟩
  have h4 : h3.choose = ⟨ps.idxOf p, h1⟩ := Fin.ext (inj h3.choose_spec)
  refine ⟨pn (ps.idxOf p), ?_, ?_⟩
  · rw [RawLevel.subst, List.getD, List.getElem?_eq_getElem h2, Option.getD_some]; exact e _ h2
  · simp only [h3, dite_true, h4]; simp

theorem Params.whole (h : Params ps us) : Whole ps us := fun v =>
  let ⟨v', h⟩ := h.place 0 v
  ⟨v', fun p hp => let ⟨_, h1, h2⟩ := h p hp; (h1 v').trans h2⟩

def Tree.Fine (ps : List Name) (t : Tree) : Prop := t.atoms = ∅ ∧ t.levelsIn ps = true

def entryAt (ps : List Name) (us : List RawLevel) (Γ : List Tree) (d : Nat) (A : Tree) : Nat × Tree :=
  (d, A.within ps us (binders ps us ([]) (Γ.take d)))

theorem binders_vars (Γ : List Tree) : binders ps us ([]) Γ = cxtVars ps us id Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih => rw [binders_snoc, vars_snoc, ih, vars_length]; rfl

theorem atomAt_binders {k i : Nat} (hk : k ≤ Γ.length) (us : List RawLevel) :
    (∃ A, i < k ∧ Γ[k - 1 - i]? = some A ∧ (binders ps us ([]) (Γ.take k))[i]? = some (entryAt ps us Γ (k - 1 - i) A)) ∨
      k ≤ i ∧ (binders ps us ([]) (Γ.take k))[i]? = none := by
  rw [binders_vars]
  have hl : (Γ.take k).length = k := by simp [hk]
  by_cases h : i < k
  · have h1 : k - 1 - i < Γ.length := by omega
    refine .inl ⟨_, h, List.getElem?_eq_getElem h1, ?_⟩
    have := vars_get (ps := ps) (ls := us) (r := id) (Γ.take k) (d := k - 1 - i) (A := Γ[k - 1 - i])
      (by rw [List.getElem?_take_of_lt (by omega)]; exact List.getElem?_eq_getElem h1)
    rw [hl, show k - 1 - (k - 1 - i) = i by omega, List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, entryAt, binders_vars]; rfl
  · exact .inr ⟨by omega, List.getElem?_eq_none (by rw [vars_length, hl]; omega)⟩

namespace Tree

end Tree

section

variable (hΓ : ∀ A ∈ Γ, A.Fine ps) {k : Nat} (hk : k ≤ Γ.length) {t u : Tree}

theorem within_self (σ : List (Nat × Tree)) : t.within ps (selfLevels ps) σ = t.close (atomAt σ) 0 := by rw [Tree.within, Tree.instL_self]

include hk

include hΓ

theorem atoms_twin (ht : t.Fine ps) {x} (hx : x ∈ (t.within ps us (binders ps us ([]) (Γ.take k))).atoms) :
    ∃ d A, d < k ∧ Γ[d]? = some A ∧ x = entryAt ps us Γ d A ∧
      entryAt ps (selfLevels ps) Γ d A ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).atoms := by
  induction k using Nat.strongRecOn generalizing t x with
  | _ k ih =>
    rcases (Tree.atoms_close_iff _ _ _).mp hx with h | ⟨i, h1, h2⟩
    · rw [Tree.atoms_instL _ _ _ ht.1] at h; exact h.elim
    · rw [Nat.zero_add, Tree.reads_instL] at h1
      have up {y} (hy : y ∈ (atomAt (binders ps (selfLevels ps) ([]) (Γ.take k)) i).atoms) :
          y ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).atoms := by
        rw [within_self]; exact Tree.close_sub _ 0 _ (by rwa [Nat.zero_add]) hy
      rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h3, h4, h5⟩ | ⟨_, h5⟩
      · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h4', h5'⟩ | ⟨h1', _⟩
        · cases h4.symm.trans h4'
          rw [atomAt, h5] at h2
          rw [atomAt, h5'] at up
          rcases h2 with h2 | h2
          · exact ⟨_, A, by omega, h4, h2, up (.inl rfl)⟩
          · obtain ⟨d, D, e1, e2, e3, e4⟩ := ih (k - 1 - i) (by omega) (by omega) (hΓ A (List.mem_of_getElem? h4)) h2
            exact ⟨d, D, by omega, e2, e3, up (.inr e4)⟩
        · omega
      · rw [atomAt, h5] at h2; exact h2.elim

theorem consts_twin (ht : t.Fine ps) {x} (hx : x ∈ (t.within ps us (binders ps us ([]) (Γ.take k))).consts Φ) :
    x ∈ (t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) (Γ.take k))).consts Φ := by
  induction k using Nat.strongRecOn generalizing t x with
  | _ k ih =>
    rw [within_self]
    rcases (Tree.consts_close_iff _ _ _).mp hx with h | ⟨i, h1, h2⟩
    · rw [Tree.consts_instL _ _ _ _ ht.1] at h; exact (Tree.consts_close_iff ..).mpr (.inl h)
    · rw [Nat.zero_add, Tree.reads_instL] at h1
      refine (Tree.consts_close_iff ..).mpr (.inr ⟨i, by rwa [Nat.zero_add], ?_⟩)
      rcases atomAt_binders (ps := ps) (i := i) hk us with ⟨A, h3, h4, h5⟩ | ⟨_, h5⟩
      · rcases atomAt_binders (ps := ps) (i := i) hk (selfLevels ps) with ⟨A', _, h4', h5'⟩ | ⟨h1', _⟩
        · cases h4.symm.trans h4'
          rw [atomAt, h5] at h2
          rw [atomAt, h5']
          exact ih (k - 1 - i) (by omega) (by omega) (hΓ A (List.mem_of_getElem? h4)) h2
        · omega
      · rw [atomAt, h5] at h2; exact h2.elim

end

/-- What holds in a context at the levels `us` holds at the level names themselves. -/
class Relevels (Y : Worlds Φ) : Prop where
  sort {ps us Γ t l} : Params ps us → (∀ A ∈ Γ, A.Fine ps) → t.Fine ps → l.levelsIn ps → SortIn Y ps us Γ t l → SortIn Y ps (selfLevels ps) Γ t l
  eq {ps us Γ t u} : Params ps us → (∀ A ∈ Γ, A.Fine ps) → t.Fine ps → u.Fine ps → EqIn Y ps us Γ t u → EqIn Y ps (selfLevels ps) Γ t u
  typed {ps us Γ t} : Params ps us → (∀ A ∈ Γ, A.Fine ps) → t.Fine ps → TypedIn Y ps us Γ t → TypedIn Y ps (selfLevels ps) Γ t

end Soulgem
