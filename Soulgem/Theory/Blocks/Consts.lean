module

public import Soulgem.Theory.Blocks.Read
public import Soulgem.Theory.Blocks.Check

/-! The constants of a placed block, at the levels of a raw constant. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n : Nat}

structure Placed (Φ : Table) (E : Env ζ) (pl : Place) (b : RawBlock) (η : Head ζ (.inductive ι)) : Prop where
  names : b.names.Nodup
  at_ : ∀ c ∈ b.names, pl (Φ.home c) = some η.position ∧ Φ.decl (Φ.home c) = some (.block b)

variable {b : RawBlock} {η : Head ζ (.inductive ι)} (h : Placed Φ E pl b η)
include h

theorem Placed.const {p : Part ι} {c : Name} (hp : p.name b = some c) {x} (ht : p.term E η b = some x)
    {us : List (Level ℓ)} (hl : us.length = x.1) {lv : Name → Level ℓ} :
    (interp (blockTerms Φ) E pl lv).const c us = some x.2{argLevels us hl} := by
  obtain ⟨h1, h2⟩ := h.at_ c (Part.name_mem hp)
  have h3 : (blockTerms Φ).term E η b c = some x := (blockTerm_of h.names hp E η).trans ht
  simp only [interp, trConst, h1, Option.bind_some, Sigs.lookup_position, headTerm, h2, h3, atLevels, hl, dite_true]

theorem Placed.type_const {s : Fin ι.nsorts} {t : IndType} (ht : b.types[s.val]? = some t) {lv : Name → Level ℓ}
    {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us) :
    (interp (blockTerms Φ) E pl lv).const t.name (ls.map (·.eval lv)) = some (η.formerTerm E s){us} := by
  rw [hl, h.const (p := .type s) (by simp [Part.name, ht]) rfl List.length_ofFn, argLevels_ofFn]

theorem Placed.ctor_const {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {t : IndType} {k : Ctor} (ht : b.types[s.val]? = some t)
    (hk : (b.ctorsOf t.name)[c.val]? = some k) {lv : Name → Level ℓ}
    {ls : List RawLevel} {us : Fin ι.nlevels → Level ℓ} (hl : ls.map (·.eval lv) = List.ofFn us) :
    (interp (blockTerms Φ) E pl lv).const k.name (ls.map (·.eval lv)) = some (η.ctorTerm E s c){us} := by
  rw [hl, h.const (p := .ctor s c) (by simp [Part.name, ht, hk]) rfl List.length_ofFn, argLevels_ofFn]

end Soulgem
