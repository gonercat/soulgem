module

public import Soulgem.Theory.Blocks.At

/-! Annotations are the definitions `fun a => a` and `fun a _ => a` of the table. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

/-- `c` is the identity (1) or the first of two arguments (2). -/
inductive Annot (Φ : Table) : Name → Nat → Prop
  | one {c ps A X} : Φ.decl c = some (.def ps A (.lam X (.bvar 0))) → Annot Φ c 1
  | two {c ps A X Y} : Φ.decl c = some (.def ps A (.lam X (.lam Y (.bvar 1)))) → Annot Φ c 2

theorem trConst_length {B : Blocks Φ} {ζ : Sigs} {ℓ₁ ℓ₂ : Nat} {E : Env ζ} {pl : Place} {c us₁ us₂ e₁ e₂}
    (h₁ : trConst (ℓ := ℓ₁) B E pl c us₁ = some e₁) (h₂ : trConst (ℓ := ℓ₂) B E pl c us₂ = some e₂) : us₁.length = us₂.length := by
  simp only [trConst, Option.bind_eq_some_iff, atLevels] at h₁ h₂
  obtain ⟨i, a1, x, a2, y, a3, a4⟩ := h₁
  obtain ⟨j, b1, z, b2, u, b3, b4⟩ := h₂
  rw [a1] at b1; cases b1
  rw [a2] at b2; cases b2
  rw [a3] at b3; cases b3
  split at a4
  · next h => split at b4
              · next h' => exact h.trans h'.symm
              · cases b4
  · cases a4

theorem def_value {B : Blocks Φ} (hB : B.Lawful) {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) {pl₁ pl₂ : Place}
    (hp : ∀ a j, pl₁ a = some j → pl₂ a = some j) (hE : Builds B E₁ pl₁) {c ps A v} (hd : Φ.decl c = some (.def ps A v))
    (hc : (pl₁ c).isSome) {ℓ : Nat} {us : List (Level ℓ)} {e}
    (h : trConst B E₂ pl₂ c us = some e) :
    ∃ (lv : Name → Level ℓ) (ls : List RawLevel) (r T : Expr ζ₁ ℓ 0),
      go (interp B E₁ pl₁ lv) noVal ([]) (v.instL ps ls) = some r ∧ E₂[.nil] ⊢ e ≡ r.map pre.sigs : T.map pre.sigs := by
  let lv : Name → Level ℓ := fun n => match n with
    | .num _ i => us[i]?.getD .zero
    | _ => .zero
  let ls (k : Nat) : List RawLevel := (List.range k).map fun i => .param (.num .anonymous i)
  let w : World B := ⟨E₁, pl₁, hE, .nil, .nil, lv, noVal⟩
  have hh := Φ.home_eq hd rfl
  obtain ⟨kind, η, h1, _, _, h3⟩ := w.tr_const hB hd rfl (ls := ls ps.length) (by simp [ls]) hc
  obtain ⟨rfl, h4, _⟩ := h3 v rfl
  have h1' : trConst B E₁ pl₁ c ((ls ps.length).map (·.eval lv)) = some (.const η (rawLevels lv (ls ps.length) (by simp [ls]))) := by
    simp only [World.tr, go, Option.map_eq_some_iff] at h1
    obtain ⟨x, h5, h6⟩ := h1
    have h7 : x.wkClosed = x := by first | rfl | (unfold Expr.wkClosed; rfl) | simp
    rw [h7] at h6
    exact h6 ▸ h5
  have h2 := (interp_longer hB pre hp lv).const c _ _ h1'
  have hl : us.length = ps.length := (trConst_length h h2).trans (by simp [ls])
  have he : (ls ps.length).map (·.eval lv) = us := by
    refine List.ext_getElem (by simp [ls, hl]) fun i h5 h6 => ?_
    simp [ls, lv, RawLevel.eval, h6]
  rw [he] at h2
  have h8 := h.symm.trans h2
  cases h8
  obtain ⟨u, hu⟩ := (hE.envWF.entryWF η).constType (Γ := (.nil : Ctx ζ₁ ℓ 0 0)) (rawLevels lv (ls ps.length) (by simp [ls]))
  exact ⟨lv, _, _, _, h4, (WHRed.delta_defeq hE.envWF (.constDF hu)).map pre⟩

variable {ζ : Sigs} {E : Env ζ} {pl : Place}

theorem Annot.annots {ι : IndSig} {c₀ : Name} {I : Inductive ζ ι} (hE : Builds (theBlocks Φ) E pl) (hn : pl c₀ = none) {b : RawBlock}
    (hd₀ : Φ.decl c₀ = some (.block b)) {ℓ : Nat} (lv : Name → Level ℓ) :
    Annots (E.snoc (.inductive I)) (interp (blockTerms Φ) (E.snoc (.inductive I)) (Function.update pl c₀ (some E.size)) lv) (Annot Φ) := by
  have key {c ps A v us e} (hd : Φ.decl c = some (.def ps A v))
      (h : trConst (blockTerms Φ) (E.snoc (.inductive I)) (Function.update pl c₀ (some E.size)) c us = some (e : Expr _ ℓ 0)) :=
    def_value (B := theBlocks Φ) theBlocks_lawful (E₁ := E) (.step .refl) (update_mono hn) hE hd (by
      have h1 := trConst_declared h
      rw [Φ.home_eq hd rfl] at h1
      rwa [Function.update_of_ne] at h1
      rintro rfl
      rw [hd₀] at hd; cases hd) h
  constructor
  · rintro c us e (hd | _) h
    obtain ⟨lv', ls, r, T, h1, h2⟩ := key hd h
    simp only [Tree.instL, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨X, _, b', h3, rfl⟩ := h1
    simp [upBv] at h3
    subst h3
    exact ⟨_, _, h2⟩
  · rintro c us e (_ | hd) h
    obtain ⟨lv', ls, r, T, h1, h2⟩ := key hd h
    simp only [Tree.instL, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨X, _, b', ⟨Y, _, d, h3, rfl⟩, rfl⟩ := h1
    simp [upBv, Expr.wk, Expr.rename] at h3
    subst h3
    exact ⟨_, _, _, h2⟩

end Soulgem
