module

public import Soulgem.Theory.Blocks.Entries

/-! The containers of a block at its parameters: they read as they are written, and equal the groups of the block. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem IndArgsEq.indexPi (hE : EnvWF E) {a a' : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a') (s : Fin ι.nsorts) :
    ∃ u, E[Γ] ⊢ ((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}) ≡
      ((a'.block E).indexTele a'.levels s a'.params).pi (.sort (a'.block E).level{a'.levels}) : .sort u := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h3 := ((hB.indicesTele s).instLevel (Q := fun _ => True) a.levels fun _ => trivial).substN_congr
    (hB.paramTele.ctxWF.instLevel a.levels) (Inductive.paramSubstEq h.params)
  obtain ⟨η, us, ps⟩ := a
  obtain ⟨η', us', ps'⟩ := a'
  obtain ⟨h4, h5, _⟩ := h
  dsimp only at h4 h5
  subst h4 h5
  exact TeleEq.pi h3 .sortDF

def IndArgs.written (E : Env ζ) (a : IndArgs ζ ℓ n ι) (g : Fin ι.ninsts) : IndArgs ζ ℓ n (ι.insts g) :=
  ((a.block E).inst g){a.levels}.subst (Fin.append a.params (a.applied E))

theorem IndArgs.written_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a : IndArgs ζ ℓ n ι} (ha : IndArgsEq E Γ a a) (g : Fin ι.ninsts) :
    IndArgsEq E Γ (a.written E g) (a.grp E (some g)) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  refine ⟨rfl, rfl, fun p => ?_⟩
  have hi := (((hB.insts g).params p).instLevel a.levels).substitution_congr (hB.ctxWF.instLevel a.levels) (IndArgs.applied_base hE hΓ ha)
  simpa [IndArgs.grp, IndArgs.written] using! hi

end Metalean

namespace Soulgem

open Metalean

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {I : Interp ζ ℓ} {v : Val ζ ℓ n}

theorem InstRead.conv (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a a' : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a') {s J lj ps Q}
    (hr : InstRead E I Γ v a s J lj ps Q) : InstRead E I Γ v a' s J lj ps Q := by
  obtain ⟨_, h1⟩ := h.indexPi hE s
  obtain ⟨h2, h3, e, T, h4, h5⟩ := hr
  obtain ⟨η, us, qs⟩ := a
  obtain ⟨η', us', qs'⟩ := a'
  obtain ⟨h6, h7, h8⟩ := h
  dsimp only at h6 h7 h8
  subst h6 h7
  unfold Matches.Args at h3
  refine ⟨h2, List.forall₂_iff_get.mpr ⟨by simpa using h3.length_eq, fun i i1 i2 => ?_⟩, e, T, h4, h5.trans (h1.retype hE hΓ h5.right)⟩
  obtain ⟨e', T', h9, h10⟩ := h3.get i1 (by simpa using i2)
  simp only [List.get_eq_getElem, List.getElem_ofFn] at h10 ⊢
  exact ⟨e', T', h9, h10.trans ((h8 _).retype hE hΓ h10.right)⟩

theorem CtorRead.conv (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a a' : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a') {s c k lj U}
    (hr : CtorRead E I Γ v a s c k lj U) : CtorRead E I Γ v a' s c k lj U := by
  obtain ⟨_, h1⟩ := h.ctorTele hE hΓ s c
  obtain ⟨h2, e, T, h4, h5⟩ := hr
  refine ⟨?_, e, T, h4, h5.trans (h1.retype hE hΓ h5.right)⟩
  obtain ⟨η, us, qs⟩ := a
  obtain ⟨η', us', qs'⟩ := a'
  obtain ⟨h6, h7, _⟩ := h
  dsimp only at h6 h7
  subst h6 h7
  exact h2

end Soulgem
