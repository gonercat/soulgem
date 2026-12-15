import Soulgem.Spec.Lit
/-!
# A string literal's readiness without its expansion

Spec_K's `litReady env s` (Defs.lean) asks that every constant of `strC s` be a constant of `env`. `strC s` is
`String.ofList` over one template character per character of `s`, and `templChar n` lists thousands of constant
occurrences so a program that builds `strC s` pays that per character.

The constants of `templChar n` depend on `n` only through `n < 0xd800`, the branch its validity proof takes
(`Or.inl` below, `Or.inr` with `And.intro` above): every numeral image `natB k` names a subset of `natNames`, and
`natB 0xd800`, which both branches contain, names all of it. So the constants of `strC s` are `strCNames s`: three
names always, and each branch's names once a character of `s` takes that branch (`ConstsOf.mem_strC`).
`strCNames s` reads each character once and builds no term.

The statements hold for every traversal with `vconstNames`'s equations on the constructors a template uses
(`ConstsOf`), so Spec_K's `vconstNames` and a harness's copy of it both instantiate them.
-/
namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem.Spec

/-- `vconstNames`'s equations on the constructors a template uses. -/
structure ConstsOf (f : VExpr → List Name) : Prop where
  const : ∀ c ls, f (.const c ls) = [c]
  app : ∀ a b, f (.app a b) = f a ++ f b
  lam : ∀ a b, f (.lam a b) = f a ++ f b
  bvar : ∀ i, f (.bvar i) = []

/-- The constants a numeral image `natB k` can name: `Nat.rec` and `Nat` through `dblV`, and the constructors. -/
def natNames : List Name := [``Nat.rec, ``Nat, ``Nat.zero, ``Nat.succ]

/-- The constants of `templChar n` at `lo = decide (n < 0xd800)`. -/
def charNames (lo : Bool) : List Name :=
  [``Char.mk, ``UInt32.ofBitVec, ``BitVec.ofFin, ``Fin.mk, ``HPow.hPow, ``instHPow, ``instPowNat,
    ``instNatPowNat, ``OfNat.ofNat, ``instOfNatNat, ``Nat.le_of_ble_eq_true, ``Eq.refl, ``Bool, ``Bool.true,
    ``LT.lt, ``instLTNat, ``And] ++ natNames ++ (if lo then [``Or.inl] else [``Or.inr, ``And.intro])

/-- The character's template takes the `Or.inl` branch. -/
def isLo (c : Char) : Bool := decide (c.toNat < 0xd800)

/-- The constants of `strC s`, read from `s` without building it. -/
def strCNames (s : String) : List Name :=
  [``String.ofList, ``List.nil, ``Char] ++
    (if s.toList.any isLo then ``List.cons :: charNames true else []) ++
    (if s.toList.any (fun c => !isLo c) then ``List.cons :: charNames false else [])

variable {f : VExpr → List Name}

theorem ConstsOf.appN_names (hf : ConstsOf f) (g : VExpr) (as : List VExpr) :
    f (appN g as) = f g ++ as.flatMap f := by
  induction as generalizing g with
  | nil => show f g = f g ++ []; rw [List.append_nil]
  | cons a as ih =>
    show f (appN (.app g a) as) = _
    rw [ih, hf.app, List.flatMap_cons, List.append_assoc]

theorem ConstsOf.dblV_names (hf : ConstsOf f) :
    f dblV = [``Nat.rec, ``Nat, ``Nat, ``Nat.zero, ``Nat, ``Nat, ``Nat.succ, ``Nat.succ] := by
  simp [dblV, hf.appN_names, hf.app, hf.lam, hf.const, hf.bvar, natTy, natZeroV, natSuccV]

theorem ConstsOf.repeat_sub (hf : ConstsOf f) (n : Nat) :
    ∀ c ∈ f (Nat.repeat natSuccV n natZeroV), c ∈ natNames := by
  induction n with
  | zero => simp [Nat.repeat, natZeroV, hf.const, natNames]
  | succ n ih =>
    simp only [Nat.repeat, natSuccV, hf.app, hf.const, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨by simp [natNames], ih⟩

/-- Every numeral image names only `natNames`, at any fuel. -/
theorem ConstsOf.natBGo_sub (hf : ConstsOf f) (k n : Nat) : ∀ c ∈ f (natBGo k n), c ∈ natNames := by
  induction k generalizing n with
  | zero => simp [natBGo, natZeroV, hf.const, natNames]
  | succ k ih =>
    have hd : ∀ c ∈ f dblV, c ∈ natNames := by rw [hf.dblV_names]; simp [natNames]
    simp only [natBGo]
    split
    · exact hf.repeat_sub n
    · split
      · simp only [hf.app, List.forall_mem_append]; exact ⟨hd, ih _⟩
      · simp only [natSuccV, hf.app, hf.const, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨by simp [natNames], hd, ih _⟩

/-- A numeral at or above `natUnaryBelow` names all of `natNames` (its image starts with `dblV`). -/
theorem ConstsOf.natNames_sub (hf : ConstsOf f) {n : Nat} (h : natUnaryBelow ≤ n) :
    ∀ c ∈ natNames, c ∈ f (natB n) := by
  have hd : ∀ c ∈ natNames, c ∈ f dblV := by rw [hf.dblV_names]; simp [natNames]
  have hn : ¬ n < natUnaryBelow := Nat.not_lt.2 h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by unfold natUnaryBelow at h; omega⟩
  intro c hc
  simp only [natB, natBGo, hn, ite_false]
  split
  · simp only [hf.app, List.mem_append]; exact Or.inl (hd c hc)
  · simp only [natSuccV, hf.app, hf.const, List.mem_append]; exact Or.inr (Or.inl (hd c hc))

theorem ConstsOf.natB_sub (hf : ConstsOf f) (n : Nat) : ∀ c ∈ f (natB n), c ∈ natNames :=
  hf.natBGo_sub n n

theorem natNames_sub_charNames (b : Bool) : ∀ c ∈ natNames, c ∈ charNames b := by
  intro c hc; simp only [charNames, List.mem_append]; exact Or.inl (Or.inr hc)

theorem ConstsOf.templChar_sub (hf : ConstsOf f) (n : Nat) :
    ∀ c ∈ f (templChar n), c ∈ charNames (decide (n < 0xd800)) := by
  by_cases h : n < 0xd800
  · rw [decide_eq_true h]
    have hN : ∀ k, (∀ c ∈ f (natB k), c ∈ charNames true) = True :=
      fun k => eq_true fun c hc => natNames_sub_charNames _ c (hf.natB_sub k c hc)
    simp only [templChar, natTy, h, ite_true, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_append, List.forall_mem_cons,
      hN, and_true, true_and]
    simp [charNames, natNames]
  · rw [decide_eq_false h]
    have hN : ∀ k, (∀ c ∈ f (natB k), c ∈ charNames false) = True :=
      fun k => eq_true fun c hc => natNames_sub_charNames _ c (hf.natB_sub k c hc)
    simp only [templChar, natTy, h, ite_false, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_append, List.forall_mem_cons,
      hN, and_true, true_and]
    simp [charNames, natNames]

theorem ConstsOf.charNames_sub (hf : ConstsOf f) (n : Nat) :
    ∀ c ∈ charNames (decide (n < 0xd800)), c ∈ f (templChar n) := by
  have hN : ∀ c ∈ natNames, c ∈ f (natB 0xd800) := hf.natNames_sub (by unfold natUnaryBelow; omega)
  by_cases h : n < 0xd800
  · have hN' : ∀ c ∈ natNames, c ∈ f (templChar n) := by
      intro c hc
      simp only [templChar, h, ite_true, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons]
      simp [hN c hc]
    rw [decide_eq_true h]
    simp only [charNames, ite_true, List.forall_mem_append, eq_true hN', and_true]
    simp [templChar, h, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd]
  · have hN' : ∀ c ∈ natNames, c ∈ f (templChar n) := by
      intro c hc
      simp only [templChar, h, ite_false, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons]
      simp [hN c hc]
    rw [decide_eq_false h]
    simp only [charNames, List.forall_mem_append, eq_true hN', and_true]
    simp [templChar, h, hf.appN_names, hf.app, hf.const, templLe, templLt, templBnd]

theorem ConstsOf.mem_templChar (hf : ConstsOf f) (n : Nat) (c : Name) :
    c ∈ f (templChar n) ↔ c ∈ charNames (decide (n < 0xd800)) :=
  ⟨hf.templChar_sub n c, hf.charNames_sub n c⟩

theorem ConstsOf.chars (hf : ConstsOf f) (l : List Char) :
    f (l.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
        appN (.const ``List.cons [.zero]) [charTy, templChar c.toNat, e]) =
      l.flatMap (fun x => ``List.cons :: ``Char :: f (templChar x.toNat)) ++ [``List.nil, ``Char] := by
  induction l with
  | nil => simp [hf.app, hf.const, charTy]
  | cons x l ih =>
    simp only [List.foldr_cons, hf.appN_names, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih]
    simp only [hf.const, charTy, List.cons_append, List.nil_append, List.append_assoc]

theorem ConstsOf.strC_eq (hf : ConstsOf f) (s : String) :
    f (strC s) = ``String.ofList ::
      (s.toList.flatMap (fun x => ``List.cons :: ``Char :: f (templChar x.toNat)) ++ [``List.nil, ``Char]) := by
  simp only [strC, templChars, hf.app, hf.const, hf.chars, List.singleton_append]

theorem mem_strCNames (s : String) (c : Name) :
    c ∈ strCNames s ↔ c ∈ [``String.ofList, ``List.nil, ``Char] ∨
      ∃ x ∈ s.toList, c ∈ ``List.cons :: charNames (isLo x) := by
  simp only [strCNames, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · split at h
      · next hl =>
        obtain ⟨x, hx, hlo⟩ := List.any_eq_true.1 hl
        exact Or.inr ⟨x, hx, by rw [hlo]; exact h⟩
      · simp at h
    · split at h
      · next hh =>
        obtain ⟨x, hx, hhi⟩ := List.any_eq_true.1 hh
        have hlo : isLo x = false := by simpa using hhi
        exact Or.inr ⟨x, hx, by rw [hlo]; exact h⟩
      · simp at h
  · rintro (h | ⟨x, hx, h⟩)
    · exact Or.inl (Or.inl h)
    · cases hlo : isLo x
      · rw [hlo] at h
        have hh : s.toList.any (fun c => !isLo c) = true := List.any_eq_true.2 ⟨x, hx, by simp [hlo]⟩
        exact Or.inr (by simp only [hh, ite_true]; exact h)
      · rw [hlo] at h
        have hl : s.toList.any isLo = true := List.any_eq_true.2 ⟨x, hx, hlo⟩
        exact Or.inl (Or.inr (by simp only [hl, ite_true]; exact h))

/-- The constants of `strC s` are `strCNames s`. -/
theorem ConstsOf.mem_strC (hf : ConstsOf f) (s : String) (c : Name) :
    c ∈ f (strC s) ↔ c ∈ strCNames s := by
  rw [hf.strC_eq, mem_strCNames]
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, hf.mem_templChar,
    List.not_mem_nil, or_false, isLo]
  constructor
  · rintro (h | ⟨x, hx, h | h | h⟩ | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨x, hx, Or.inl h⟩
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨x, hx, Or.inr h⟩
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | ⟨x, hx, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ⟨x, hx, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inr h)⟩)

/-- The form a readiness check uses: `strCNames s` in place of the expansion, for any test `p` of a name. -/
theorem ConstsOf.all_strC (hf : ConstsOf f) (s : String) (p : Name → Bool) :
    (f (strC s)).all p = (strCNames s).all p := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  exact ⟨fun h c hc => h c ((hf.mem_strC s c).2 hc), fun h c hc => h c ((hf.mem_strC s c).1 hc)⟩

end Soulgem.SpecK
