module

public import Soulgem.Checker.Equality.Spec
public import Soulgem.Checker.Infer.App

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m : Mem} {G : Ghost} {a b v r : Nat}

theorem EqV.pairOk (h : EqV m G B a b) : PairOk m G B a b := by
  rintro W n T' f s - ⟨b', e, l, hb⟩
  refine ⟨fun T f' s' _ => ?_, fun ka t f' s' _ => ?_⟩
  · rintro x y e1 e2 ⟨_, h1⟩ h2
    cases e2.symm.trans e
    exact (h W x _ _ _ (.inl ⟨T, f', s', e1⟩) (.inl ⟨T', f, s, e⟩) h1 hb).types ⟨_, h1⟩ h2
  · rintro ⟨t', X, e1, h1⟩
    obtain ⟨_, hX⟩ := h1.regular
    have := (h W X _ _ _ (.inr ⟨ka, t, t', f', s', e1, h1⟩) (.inl ⟨T', f, s, e⟩) hX hb).types ⟨_, hX⟩ ⟨_, hb⟩
    exact ⟨t', b', e1, e, this.conv h1⟩

theorem TypeOfOk.tyV (h : TypeOfOk m G B v r) : TyV m G B v r := by
  intro W t f g
  obtain ⟨n, hn⟩ := t.atoms_bound
  rcases h W n t f g hn with ⟨T, f', s, -, t', T', e1, e2, x⟩ | ⟨k, s, f', st, -, t', s', X, e1, e2, h1, h2⟩
  · exact ⟨T', .inl ⟨T, f', s, e2⟩, t', e1, x⟩
  · exact ⟨X, .inr ⟨k, s, s', f', st, e2, h2⟩, t', e1, h1⟩

end Soulgem.R
