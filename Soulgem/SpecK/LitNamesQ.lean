import Soulgem.SpecK.LitNames
/-!
# The `_litq` literal's readiness without its expansion

`strCQ s` is `strC s` with the template's proof positions replaced by slot constants: per character `n`,
`_litp.fin.n` (the `Fin` bound) and `_litp.chr.n` (the validity proof), with the bound `2 ^ 32` replaced by
`_litp.bnd`. Its constants are `strCQNames s`: three names always, eight more once `s` has a character, `Nat.rec` and
`Nat` once a code point is at or above `natUnaryBelow` (256: below it `natB` is unary), and the two slot names of each
code point of `s`. The set depends on the code points themselves, so a readiness check reads one entry per character
(`ConstsOf.mem_strCQ`); it builds no term.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

/-- The constants of `templCharWith slotPf n` other than its slot names and `natB n`'s doubling names. -/
def charNamesQ : List Name :=
  [``Char.mk, ``UInt32.ofBitVec, ``BitVec.ofFin, ``Fin.mk, bndName, ``Nat.succ, ``Nat.zero]

/-- The constants of `strCQ s`, read from `s` without building it. -/
def strCQNames (s : String) : List Name :=
  [``String.ofList, ``List.nil, ``Char] ++
    (if s.toList = [] then [] else ``List.cons :: charNamesQ) ++
    (if s.toList.any (fun c => decide (natUnaryBelow ≤ c.toNat)) then [``Nat.rec, ``Nat] else []) ++
    s.toList.flatMap (fun c => [(Slot.fin c.toNat).name, (Slot.chr c.toNat).name])

variable {f : VExpr → List Name}

theorem ConstsOf.repeat_lo (hf : ConstsOf f) (n : Nat) :
    ∀ c ∈ f (Nat.repeat natSuccV n natZeroV), c ∈ [``Nat.succ, ``Nat.zero] := by
  induction n with
  | zero => simp [Nat.repeat, natZeroV, hf.const]
  | succ n ih =>
    simp only [Nat.repeat, natSuccV, hf.app, hf.const, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨by simp, ih⟩

theorem ConstsOf.zero_mem_repeat (hf : ConstsOf f) (n : Nat) :
    ``Nat.zero ∈ f (Nat.repeat natSuccV n natZeroV) := by
  induction n with
  | zero => simp [Nat.repeat, natZeroV, hf.const]
  | succ n ih => simp only [Nat.repeat, natSuccV, hf.app, List.mem_append]; exact Or.inr ih

/-- Below `natUnaryBelow` a numeral names only the constructors. -/
theorem ConstsOf.natB_lo (hf : ConstsOf f) {n : Nat} (h : n < natUnaryBelow) :
    ∀ c ∈ f (natB n), c ∈ [``Nat.succ, ``Nat.zero] := by
  cases n with
  | zero => simp [natB, natBGo, natZeroV, hf.const]
  | succ k => simp only [natB, natBGo, h, ite_true]; exact hf.repeat_lo _

theorem ConstsOf.natB_32 (hf : ConstsOf f) : ∀ c ∈ [``Nat.succ, ``Nat.zero], c ∈ f (natB 32) := by
  have h : (32 : Nat) < natUnaryBelow := by unfold natUnaryBelow; omega
  simp only [natB, natBGo, h, ite_true, List.forall_mem_cons]
  exact ⟨by simp only [Nat.repeat, natSuccV, hf.app, hf.const, List.mem_append]; simp,
    hf.zero_mem_repeat 32, fun _ hx => absurd hx List.not_mem_nil⟩

theorem ConstsOf.templCharWith_names (hf : ConstsOf f) (n : Nat) :
    f (templCharWith slotPf n) = [``Char.mk, ``UInt32.ofBitVec, ``BitVec.ofFin] ++ f (natB 32) ++
      [``Fin.mk, bndName] ++ f (natB n) ++ [(Slot.fin n).name, (Slot.chr n).name] := by
  simp [templCharWith, templValWith, slotPf, hf.appN_names, hf.app, hf.const]

/-- The constants of one slotted template character. -/
theorem ConstsOf.mem_templCharWith (hf : ConstsOf f) (n : Nat) (c : Name) :
    c ∈ f (templCharWith slotPf n) ↔ c ∈ charNamesQ ∨
      (natUnaryBelow ≤ n ∧ c ∈ [``Nat.rec, ``Nat]) ∨ c = (Slot.fin n).name ∨ c = (Slot.chr n).name := by
  have h32 := hf.natB_32
  have hs32 : ∀ c ∈ f (natB 32), c ∈ [``Nat.succ, ``Nat.zero] := hf.natB_lo (by unfold natUnaryBelow; omega)
  have hlo : c ∈ f (natB n) → c = ``Nat.succ ∨ c = ``Nat.zero ∨
      (natUnaryBelow ≤ n ∧ (c = ``Nat.rec ∨ c = ``Nat)) := by
    intro hc
    by_cases hlt : n < natUnaryBelow
    · have h := hf.natB_lo hlt c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have h := hf.natB_sub n c hc
      have hle := Nat.not_lt.1 hlt
      simp only [natNames, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr ⟨hle, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨hle, Or.inr h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  have hhi : natUnaryBelow ≤ n → (c = ``Nat.rec ∨ c = ``Nat) → c ∈ f (natB n) := by
    intro hn h
    apply hf.natNames_sub hn
    simp only [natNames, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rw [hf.templCharWith_names]
  simp only [charNamesQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((h | h | h) | h) | h | h) | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · have h := hs32 c h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rcases hlo h with h | h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro ((h | h | h | h | h | h | h) | ⟨hn, h⟩ | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h32 c (by subst h; simp)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h32 c (by subst h; simp)))))
    · exact Or.inl (Or.inr (hhi hn h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem ConstsOf.charsQ (hf : ConstsOf f) (l : List Char) :
    f (l.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
        appN (.const ``List.cons [.zero]) [charTy, templCharWith slotPf c.toNat, e]) =
      l.flatMap (fun x => ``List.cons :: ``Char :: f (templCharWith slotPf x.toNat)) ++
        [``List.nil, ``Char] := by
  induction l with
  | nil => simp [hf.app, hf.const, charTy]
  | cons x l ih =>
    simp only [List.foldr_cons, hf.appN_names, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih]
    simp only [hf.const, charTy, List.cons_append, List.nil_append, List.append_assoc]

theorem ConstsOf.strCQ_eq (hf : ConstsOf f) (s : String) :
    f (strCQ s) = ``String.ofList ::
      (s.toList.flatMap (fun x => ``List.cons :: ``Char :: f (templCharWith slotPf x.toNat)) ++
        [``List.nil, ``Char]) := by
  simp only [strCQ, templCharsWith, hf.app, hf.const, hf.charsQ, List.singleton_append]

theorem mem_strCQNames (s : String) (c : Name) :
    c ∈ strCQNames s ↔ c ∈ [``String.ofList, ``List.nil, ``Char] ∨
      ∃ x ∈ s.toList, c ∈ ``List.cons :: charNamesQ ∨
        (natUnaryBelow ≤ x.toNat ∧ c ∈ [``Nat.rec, ``Nat]) ∨ c = (Slot.fin x.toNat).name ∨
        c = (Slot.chr x.toNat).name := by
  simp only [strCQNames, List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · split at h
      · simp at h
      · next hne =>
        obtain ⟨x, xs, hl⟩ : ∃ x xs, s.toList = x :: xs := by
          cases hl : s.toList with
          | nil => exact absurd hl hne
          | cons x xs => exact ⟨x, xs, rfl⟩
        exact Or.inr ⟨x, by rw [hl]; exact List.mem_cons_self, Or.inl h⟩
    · split at h
      · next ha =>
        obtain ⟨x, hx, hge⟩ := List.any_eq_true.1 ha
        exact Or.inr ⟨x, hx, Or.inr (Or.inl ⟨of_decide_eq_true hge, h⟩)⟩
      · simp at h
    · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inr ⟨x, hx, Or.inr (Or.inr (Or.inl h))⟩
      · exact Or.inr ⟨x, hx, Or.inr (Or.inr (Or.inr h))⟩
  · rintro (h | ⟨x, hx, h | ⟨hge, h⟩ | h | h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · have hne : ¬ s.toList = [] := fun he => by rw [he] at hx; exact List.not_mem_nil hx
      exact Or.inl (Or.inl (Or.inr (by simp only [hne, ↓reduceIte]; exact h)))
    · have ha : s.toList.any (fun c => decide (natUnaryBelow ≤ c.toNat)) = true :=
        List.any_eq_true.2 ⟨x, hx, decide_eq_true hge⟩
      exact Or.inl (Or.inr (by simp only [ha, ↓reduceIte]; exact h))
    · exact Or.inr (List.mem_flatMap.2 ⟨x, hx, by simp [h]⟩)
    · exact Or.inr (List.mem_flatMap.2 ⟨x, hx, by simp [h]⟩)

/-- The constants of `strCQ s` are `strCQNames s`. -/
theorem ConstsOf.mem_strCQ (hf : ConstsOf f) (s : String) (c : Name) :
    c ∈ f (strCQ s) ↔ c ∈ strCQNames s := by
  rw [hf.strCQ_eq, mem_strCQNames]
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, hf.mem_templCharWith, List.not_mem_nil,
    or_false]
  constructor
  · rintro (h | ⟨x, hx, h | h | h | h⟩ | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨x, hx, Or.inl (Or.inl h)⟩
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨x, hx, Or.inl (Or.inr h)⟩
    · exact Or.inr ⟨x, hx, Or.inr h⟩
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | ⟨x, hx, (h | h) | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ⟨x, hx, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inr (Or.inl h))⟩)
    · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inr (Or.inr h))⟩)

/-- The form a readiness check uses: `strCQNames s` in place of the expansion, for any test `p` of a name. -/
theorem ConstsOf.all_strCQ (hf : ConstsOf f) (s : String) (p : Name → Bool) :
    (f (strCQ s)).all p = (strCQNames s).all p := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  exact ⟨fun h c hc => h c ((hf.mem_strCQ s c).2 hc), fun h c hc => h c ((hf.mem_strCQ s c).1 hc)⟩

end Soulgem.SpecK
