namespace V436

theorem WellFounded.fixF.unique {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : ∀ x, (∀ y, r y x → C y) → C x) (G : ∀ x, Acc r x → C x)
    (h : ∀ x (a : Acc r x), G x a = F x (fun y hy => G y (a.inv hy))) :
    G = _root_.WellFounded.fixF F := by
  funext x a
  induction a with
  | intro x _ ih =>
    rw [h, _root_.WellFounded.fixF_eq]
    exact congrArg (F x) (funext fun y => funext fun hy => ih y hy)

end V436
