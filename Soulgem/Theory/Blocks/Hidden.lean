module

public import Soulgem.Theory.Blocks.SkelExact

/-! Types whose binders are hidden behind a definition. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m : Nat}

theorem OpensTo.reads_back {I : Interp ζ ℓ} {v : Val ζ ℓ n} {t u : Tree} {xs} (h : OpensTo t xs u) : ∀ {m : Nat} {v' : Val ζ ℓ m}
    {Δ : Ctx ζ ℓ n m} {T}, ReadsTele I v xs v' Δ → go I v' ([]) u = some T → go I v ([]) t = some (Δ.pi T) := by
  induction h with
  | nil => intro m v' Δ T h1 h2; cases h1; exact h2
  | @cons xs b x _ hx ih =>
    intro m v' Δ T h1 h2
    cases h1 with
    | @cons _ _ v' Δ A _ h1 h3 =>
      have h4 := (go_open I v' hx).symm.trans h2
      exact ih h1 (T := .forallE A T) (by simp [go, h3, h4])

namespace Skel

variable {S : Skel} {b : RawBlock} {J : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams}
  {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}

theorem _root_.Soulgem.ReadsTele.full {B : Blocks Φ} {ℓ : Nat} (hE : Builds B E pl) {lv : Name → Level ℓ} {xs : List (Nat × Tree)} {m : Nat} {v : Val ζ ℓ m}
    {Δ : Ctx ζ ℓ 0 m} (h : ReadsTele (interp B E pl lv) noVal xs v Δ) (hn : xs.Nodup) (hΔ : E[Δ] ⊢ ok) :
    (World.mk (B := B) E pl hE Δ hΔ lv v).Full ∧ ∀ x, (∃ a, v x = some a) ↔ x ∈ xs := by
  induction h with
  | nil => exact ⟨fun x a h => (by cases h), fun x => ⟨fun h => h.elim fun a h => (by cases h), fun h => (by cases h)⟩⟩
  | @cons xs m v Δ A x h1 h2 ih =>
    rw [List.nodup_cons] at hn
    cases hΔ with
    | snoc hΔ hA =>
      obtain ⟨i1, i2⟩ := ih hn.2 hΔ
      have hx0 : v x = none := by
        cases h : v x with
        | none => rfl
        | some a => exact absurd ((i2 x).mp ⟨a, h⟩) hn.1
      refine ⟨i1.push hA h2 hx0, fun y => ?_⟩
      rw [List.mem_cons, ← i2 y]
      by_cases e : y = x
      · subst e; simp [pushVal]
      · have : pushVal x.1 x.2 v y = Val.up v y := ite_eq_right e
        simp only [this, e, false_or, Val.up]
        cases v y <;> simp

theorem ReadsAt.type_hidden (h : S.ReadsAt Φ E pl J vP vT) (hE : Builds (theBlocks Φ) E pl) (hJ : InductiveWF E J)
    (hS : S.lps.Nodup ∧ S.pars.Nodup) {s : Fin ι.nsorts} {t f r : Tree} {ps : List Name} {x : Nat × Tree}
    (hps : ps.Nodup ∧ ps.length = ι.nlevels) (hc : t.cut ι.nparams = some (f, r)) (ht : t.atoms = ∅) (hl : r.levelsIn ps)
    (hd : ∀ c ∈ r.consts Φ, (pl c).isSome) (hx : OpensTo x.2 (S.ixOf s.val).reverse (.sort S.level)) {l : RawLevel}
    (hT : Typed (theBlocks Φ) (r.opens ps S.lvls ([]) S.pars.reverse 0) (.sort l))
    (hF : EqF (theBlocks Φ) (r.opens ps S.lvls ([]) S.pars.reverse 0) x.2) :
    ∃ A, readAt Φ E pl ps noVal (paramVars ι.nparams 0) r = some A ∧ E[J.params] ⊢ A ≡ (J.indices s).pi (.sort J.level) typ := by
  obtain ⟨hw, hv⟩ := h.params.full hE (List.nodup_reverse.mpr hS.2) hJ.paramTele.ctxWF
  obtain ⟨v, h1⟩ := h.ix s
  have h2 : go (interp (theBlocks Φ) E pl (levelAt S.lps)) vP ([]) x.2 = some ((J.indices s).pi (.sort J.level)) :=
    hx.reads_back h1 (by rw [← h.level]; rfl)
  have hr := Tree.cut_rest_atoms hc ht
  obtain ⟨A, s', e1, e2, e3⟩ := hT.2 _ (hw.opened (ps := ps) (ls := S.lvls) (fun y hy => (hv y).mpr hy) hr hd)
  cases e2
  have hA := par_vals ⟨hS.2, by simpa [pars] using h.nparams⟩ h.params hr
  have h3 := go_opens (renames_levelAt (Φ := Φ) (E := E) (pl := pl) hps.1 hps.2 hS.1 h.lps) r hl (k := 0) (bs := []) rfl hA
  rw [List.nil_append] at h3
  have h4 : E[J.params] ⊢ (J.indices s).pi (.sort J.level) typ := Ctx.pi_isType ((hJ.indicesTele s).appendCtxWF hJ.paramTele.ctxWF) .sortDF
  obtain ⟨u, h4⟩ := h4
  exact ⟨A, by rw [readAt, ite_eq_left ⟨hl, hps⟩]; exact h3.trans e1, .single ⟨_, hF _ (hw.opened (fun y hy => (hv y).mpr hy) hr hd) (hw.sat h2) _ _ _ _ e1 h2 e3 h4⟩⟩

end Skel

end Soulgem
