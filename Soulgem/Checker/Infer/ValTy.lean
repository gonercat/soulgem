module

public import Soulgem.Checker.Infer.App
public import Soulgem.Checker.Infer.State
public import Soulgem.Checker.Equality.Mean
public import Soulgem.Judge.Facts

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {W : Named B} {m : Mem} {G : Ghost} {n q k : Nat}

theorem _root_.Soulgem.World.SameTy.arg {w : World B} {f a D C : Tree} (h : w.SameTy f (.lam D C)) (g : w.IsTyped (.app f a)) :
    w.HasType a D := by
  obtain ⟨T, h1, h2⟩ := h
  have hD : w.IsType D := lam_dom (.inl ⟨_, h2⟩)
  obtain ⟨k, -, fr⟩ := Tree.exists_fresh D D C
  obtain ⟨Y, hY⟩ := lam_body hD (.inl ⟨_, h2⟩) hD.refl fr
  exact app_dom (conv h1 (uniq h2 (lam hD hD.refl fr hY))) g

theorem arg_typed {f a D C : Tree} (h : Std n q W f (if q = 2 then .pi D C else .lam D C)) (hq : q = 2 ∨ q = 1)
    (g : W.IsTyped (.app f a)) : W.HasType a D := by
  obtain ⟨-, -, h⟩ := h
  rcases hq with rfl | rfl
  · exact World.HasType.arg h g
  · exact World.SameTy.arg h g

theorem pi_sort {w : World B} {A b P : Tree} {l₁ l₂ : RawLevel} (h1 : w.HasType A (.sort l₁)) (hP : w.IsType P) (he : w.TyEq P A)
    (hb : (k, P) ∉ b.atoms) (h2 : (w.push k P hP).HasType (b.inst (.atom k P)) (.sort l₂)) : w.HasType (.pi A b) (.sort (.imax l₁ l₂)) :=
  have e := he hP (ty_sort h1)
  term (symm (Judge.Lawful.pi hP e hb (ty_sort h2))) (fn_sort (term (symm e) h1) h2)

end Soulgem.R
