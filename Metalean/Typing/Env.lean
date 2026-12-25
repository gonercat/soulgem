/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Inductive.Basic

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

namespace EntryWF

theorem value {entry : Entry ζ (.const .def ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.defValue : entry.constType
  | «def» _ he => he

theorem type {kind : ConstKind} {entry : Entry ζ (.const kind ℓ)} :
    EntryWF E entry →
    E[.nil] ⊢ entry.constType typ
  | «axiom» ht | «opaque» _ ht | «def» ht _ => ht

theorem constType {kind : ConstKind} {ℓ' : Nat}
    {η : Head ζ (.const kind ℓ')} (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed typ :=
  have ⟨l, ht⟩ := h.type
  ⟨l{ls}, by simpa! using (ht.instLevel ls).wkClosed⟩

theorem defValue {ℓ' : Nat} {η : Head ζ (.const .def ℓ')}
    (h : EntryWF E (E.get η)) (ls : Fin ℓ' → Level ℓ) :
    E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed :=
  (h.value.instLevel ls).wkClosed

end EntryWF

theorem EnvWF.eqBlock (η : Head ζ .init_quot) :
    EnvWF E →
    (E.get (E.get η).eqHead).block = Eq.block := by
  intro hE
  have hη := hE.entryWF η
  generalize E.get η = entry at hη
  have .quot heq := hη
  exact heq

theorem EnvWF.block_spec {ι : IndSig} {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E₀)
    (pre : Env.Prefix E₀ E) (η : Head ζ₀ (.inductive ι)) :
    ∃ (ζ₂ : Sigs) (E₂ : Env ζ₂) (pre₂ : Env.Prefix E₂ E₀) (I : Inductive ζ₂ ι),
      ζ₂.length < ζ₀.length ∧ InductiveWF E₂ I ∧
        (E.get (η.map pre.sigs)).block = I.map (pre₂.trans pre).sigs := by
  induction hE with
  | nil => exact nomatch η.valid
  | @snoc ζ₁ sig E₀ entry hE hentry ih =>
    cases η using Head.casesSnoc with
    | here =>
      cases entry with
      | «inductive» I =>
        have .«inductive» hi := hentry
        refine ⟨_, E₀, .step .refl, I, Nat.lt_succ_self _, hi, ?_⟩
        rw [Env.get_map pre, Env.get_here]
        exact Inductive.map_map (.step .refl) pre.sigs I
    | there η =>
      have ⟨ζ₂, E₂, pre₂, I, hlen, hi, hget⟩ := ih (Env.Prefix.trans (.step .refl) pre) η
      refine ⟨ζ₂, E₂, pre₂.step, I, Nat.lt_succ_of_lt hlen, hi, ?_⟩
      rw [← Env.Prefix.trans_assoc] at hget
      exact hget

namespace Defeq

variable {t maj : Expr ζ ℓ n} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  (hE : EnvWF E)
include hE

theorem ind_typed {is : Subst ζ ℓ (ι.nindices s) n} :
    E[Γ] ⊢ a.ind s is : t →
    (∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p) ∧
    ∀ i, E[Γ] ⊢ is i : (a.block E).indexType a.levels s a.params is i := by
  intro h
  obtain ⟨⟩ := a
  have .ind _ hη hl hp hi := h.generation
  dsimp only at hη hl
  subst hη hl
  constructor
  · intro p
    exact Inductive.paramType_conv (hE.entryWF _).block p hp
  · intro i
    exact Inductive.indexType_conv (hE.entryWF _).block i hp hi

theorem ctor_typed {fs : Subst ζ ℓ (ι.nfields s c) n} :
    E[Γ] ⊢ a.ctor s c fs : t →
    (∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p) ∧
    ∀ f, E[Γ] ⊢ fs f : a.fieldType E s c fs f := by
  intro h
  obtain ⟨⟩ := a
  have .ctor _ hη hl hp hf hft _ := h.generation
  refine ⟨fun p => ?_, fun f => .defeqDF (hft f) (hf f).right⟩
  dsimp only at hη hl
  subst hη hl
  exact Inductive.paramType_conv (hE.entryWF _).block p hp

theorem proj_typed {idx : Nat} :
    E[Γ] ⊢ .proj idx maj : t →
    ∃ (ι : IndSig) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (h : Projectible ι s c) (f : Fin (ι.nfields s c)), f.val = idx ∧
    (a.block E).ProjAllowed s c f a.levels ∧
    (∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p) ∧
    E[Γ] ⊢ maj : a.ind s h.indices ∧
    E[Γ] ⊢ t ≡ a.projType E s c maj f typ := by
  intro h
  cases h.generation with
  | @proj _ _ ι a₁ a₂ s c f _ _ _ _ _ hc hw hidx ht hη hl hp hm hres _ =>
    refine ⟨ι, a₂, s, c, hc, f, hidx, ?_, ?_,
      .defeqDF (.indDF hη hl hp fun i => (hc.no_indices i).elim) hm.right, ht.trans (.ofDefEq hres)⟩
    · simp only [IndArgs.block, ← hη, ← hl]
      exact hw
    · intro p
      simp only [IndArgs.block, ← hη, ← hl]
      exact Inductive.paramType_conv (hE.entryWF _).block p hp

end Defeq

end Metalean
