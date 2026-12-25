module

public import Soulgem.Theory.Typing.Laws
public import Metalean.Typing.Structure

/-! Congruence of reduction, proof irrelevance, eta and K. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

theorem red_of_sim {a r : Tree} (hs : Supp B a r)
    (h : ∀ w : World B, w.Sat a → ∀ a', w.tr a = some a' → ∃ r₀ r', w.tr r = some r' ∧
      (w.env ⊢ a' ⤳* r₀) ∧ ∀ A, w.env[w.Γ] ⊢ r₀ : A → w.env[w.Γ] ⊢ r₀ ≡ r' : A) : Red B a r := by
  refine ⟨hs, fun w hw a' A ha hA => ?_⟩
  obtain ⟨r₀, r', hr, h1, h2⟩ := h w hw a' ha
  have h3 := h1.defeq w.builds.envWF w.ctxWF hA
  exact ⟨r', hr, h3.trans (h2 A h3.right)⟩

theorem Red.trans {a b c : Tree} (h1 : Red B a b) (h2 : Red B b c) : Red B a c := by
  refine ⟨h1.1.trans h2.1, fun w hw a' A ha hA => ?_⟩
  obtain ⟨b', hb, e1⟩ := h1.2 w hw a' A ha hA
  obtain ⟨c', hc, e2⟩ := h2.2 w (h1.1.sat hw) b' A hb e1.right
  exact ⟨c', hc, e1.trans e2⟩

theorem red_app {f g a b : Tree} (h1 : Red B f g) (h2 : Red B a b) :
    Red B (.app f a) (.app g b) := by
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  refine ⟨⟨Set.union_subset_union h1.1.atoms h2.1.atoms, fun w h c hc => hc.elim
    ((s1.trans h1.1).consts w h c) ((s2.trans h2.1).consts w h c)⟩, fun w h e T he hT => ?_⟩
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨f', e1, a', e2, rfl⟩ := he
  obtain ⟨_, _, hf, ha, ht⟩ := hT.app_inv
  obtain ⟨g', e3, h3⟩ := h1.2 w (s1.sat h) f' _ e1 hf
  obtain ⟨b', e4, h4⟩ := h2.2 w (s2.sat h) a' _ e2 ha
  simp only [World.tr] at e3 e4
  exact ⟨_, by simp only [World.tr, go, e3, e4]; rfl, ht.symm.conv (h3.app h4)⟩

theorem red_proj {S : Name} {i : Nat} {a b : Tree} (h : Red B a b) :
    Red B (.proj S i a) (.proj S i b) := by
  have s1 : Supp B (.proj S i a) a := .of_sub Set.subset_union_right subset_rfl
  refine ⟨⟨h.1.atoms, fun w hw c hc => hc.elim (fun h => hw c (.inl h))
    ((s1.trans h.1).consts w hw c)⟩, fun w hw e T he hT => ?_⟩
  simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
  obtain ⟨e1, a', e2, rfl⟩ := he
  obtain ⟨A, ha⟩ := proj_major w.builds.envWF hT
  obtain ⟨b', e3, h3⟩ := h.2 w (s1.sat hw) a' A e2 ha
  simp only [World.tr] at e3
  exact ⟨_, by simp only [World.tr, go, e1, e3]; rfl, Defeq.proj_congr_defeq w.builds.envWF hT
    fun hT' => h3.retype w.builds.envWF w.ctxWF hT'⟩

theorem Red.eq {a r : Tree} (h : Red B a r) : EqF B a r := by
  intro w hs _ a' r' A C ha hr hA _
  obtain ⟨r₁, h1, h2⟩ := h.2 w hs a' A ha hA
  rw [hr] at h1; cases h1
  exact h2

theorem Red.of_eq {a r : Tree} (hs : Supp B a r) (h : EqF B a r)
    (ht : ∀ w : World B, w.Sat a → w.IsTyped a → w.IsTyped r) : Red B a r := by
  refine ⟨hs, fun w hw a' A ha hA => ?_⟩
  obtain ⟨r', R, hr, hR⟩ := ht w hw ⟨a', A, ha, hA⟩
  exact ⟨r', hr, h w hw (hs.sat hw) a' r' A R ha hr hA hR⟩

theorem EqF.of_tr {a b : Tree} (h : ∀ w : World B, w.tr a = w.tr b) : EqF B a b := by
  intro w _ _ a' b' A C ha hb hA _
  rw [h w, hb] at ha; cases ha
  exact hA

theorem EqF.refl (a : Tree) : EqF B a a := .of_tr fun _ => rfl

theorem EqF.symm {a b : Tree} (h : EqF B a b) : EqF B b a := by
  intro w hs ht b' a' A C hb ha hA hC
  exact (h w ht hs a' b' C A ha hb hC hA).symm.retype w.builds.envWF w.ctxWF hA

def LevelEq (l₁ l₂ : RawLevel) : Prop :=
  ∀ {ℓ : Nat} (lv : Name → Level ℓ), l₁.eval lv = l₂.eval lv

theorem eq_sort {l₁ l₂ : RawLevel} (h : LevelEq l₁ l₂) : EqF B (.sort l₁) (.sort l₂) :=
  .of_tr fun w => by simp [World.tr, go, interp, h w.lv]

theorem eq_const {c : Name} {ls₁ ls₂ : List RawLevel} (h : List.Forall₂ LevelEq ls₁ ls₂) :
    EqF B (.const c ls₁) (.const c ls₂) := by
  refine .of_tr fun w => ?_
  have : ls₁.map (·.eval w.lv) = ls₂.map (·.eval w.lv) := by
    induction h with
    | nil => rfl
    | cons h _ ih => simp [h w.lv, ih]
  simp only [World.tr, go]
  exact congrArg (fun us => ((trConst B w.env w.place c us).map (·.wkClosed))) this

end Soulgem
