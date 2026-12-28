module

public import Soulgem.Checker.Recursors.RecLaws
public import Soulgem.Theory.Typing.Literals

/-! What inference reads of the file: the type of a projection, and the types of literals. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

theorem consts_strip : ∀ {n : Nat} {A : Tree} {T : Name} {ls}, A.strip n = some (.const T ls) → Φ.home T ∈ A.consts Φ
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, .pi _ b, _, _, h => .inr (consts_strip (n := n) (A := b) h)

theorem lit_tyOnly (hL : LitExpand B) (l : Literal) {A : Tree} {T : Name} (hc : TyOnly B (.const (litCtor l).1 ([])) A)
    (hA : A.strip (litCtor l).2 = some (.const T ([]))) : TyOnly B (.lit l) (.const T ([])) := by
  obtain ⟨ts, h1, h2⟩ := expand_ctor Φ l
  have hs : Supp B (.lit l) (.const (litCtor l).1 ([])) := .of_sub (fun c hc => by
    have := Tree.consts_eq_names Φ _ (Φ.plain_expand l).2.1
    refine Set.ext_iff.mp this c |>.mp (by rw [h1, Tree.consts_apps]; exact .inl hc : c ∈ (Φ.expand l).consts Φ)) fun _ h => h.elim
  refine ⟨⟨fun _ h => h.elim, fun w hw c h => (show c = _ from h) ▸ (hs.trans hc.1).consts w hw _ (consts_strip hA)⟩, fun w hw hty => ?_⟩
  have e := hL w l (.inl (.inl hty))
  have hg : w.GoodE ((Tree.const (litCtor l).1 ([])).apps ts) := by
    rw [← h1]
    refine ⟨⟨by rw [Tree.consts_eq_names Φ _ (Φ.plain_expand l).2.1]; exact hw.1, by rw [(Φ.plain_expand l).2.2]; exact fun _ h => h.elim⟩, ?_⟩
    obtain ⟨X, hX⟩ := hty; exact ⟨X, Judge.Lawful.term e hX⟩
  have hf := hc.2 w hg.head.1 hg.head.2
  have cA : A.Closed := Judge.Lawful.closed (.inr (Judge.Lawful.regular hf))
  have := World.HasType.spine (P := A) (ρ := Tree.none) (ts := ts) (by rwa [Tree.close_closed _ A 0 fun j hj => absurd hj (cA j)])
    hg.good (h2 ▸ hA) Tree.none_closed fun x hx => Judge.Lawful.closed (hg.good.args x hx).2
  exact Judge.Lawful.term (Judge.Lawful.symm (h1 ▸ e)) this

theorem StructRow.law (hB : B.Facts) {S k : Name} {np : Nat} {big : Prop} (h : StructRow Φ S k np big) : R.ProjLaw B S k np big := by
  obtain ⟨b, t, c, h1, h2, rfl, rfl, h3⟩ := h
  have := hB.projTy h1 h2
  exact ⟨this.ctor, fun w us ps e i D C a b c d f => this.field w us ps e i D C a b c d (f.imp_left h3), this.supp⟩

theorem LitRow.law (hB : B.Facts) (hL : LitExpand B) {p : Literal → Prop} {T : Name} (h : LitRow Φ p T) (l : Literal) (hl : p l) :
    TyOnly B (.lit l) (.const T ([])) := by
  obtain ⟨A, h1, h2⟩ := h l hl
  exact lit_tyOnly hL l (Tree.instL_nil A ▸ hB.const _ _ _ ([]) h1) h2

end Soulgem
