import Soulgem.SpecK.Defs
/-!
# The reserved-name escape's lemmas

`escLit` is injective with left inverse `unescLit` (T's Gen `fromV` reads names back through it), no escaped name is a
reserved literal name (what `AdmitsK`'s reservation premises need on `escE E`), it fixes every name whose root
component does not start with `_lit` (every core name among them), and it commutes with the name constructors that
generated names use.
-/
namespace Soulgem.SpecK
open Lean Soulgem.Spec

theorem litPrefix_toList : "_lit".toList = ['_', 'l', 'i', 't'] := rfl

theorem unescRootStr_escRootStr (s : String) : unescRootStr (escRootStr s) = s := by
  unfold escRootStr
  split
  · rename_i r hs
    unfold unescRootStr
    simp only [String.toList_ofList]
    rw [← hs, String.ofList_toList]
  · rename_i hs
    unfold unescRootStr
    split
    · rename_i r h
      exact absurd h (hs ('_' :: r))
    · rfl

theorem escRootStr_ne_lit (t : String) : escRootStr t ≠ "_lit" := by
  unfold escRootStr
  split
  · rename_i r _
    intro he
    have := congrArg String.toList he
    simp only [String.toList_ofList, litPrefix_toList, List.cons.injEq] at this
    exact List.cons_ne_nil _ _ this.2.2.2.2
  · rename_i h
    intro he
    subst he
    exact h [] litPrefix_toList

theorem escLit_isAnonymous : ∀ (n : Name), (escLit n).isAnonymous = n.isAnonymous
  | .anonymous => rfl
  | .str _ _ => rfl
  | .num _ _ => rfl

theorem unescLit_escLit : ∀ (n : Name), unescLit (escLit n) = n
  | .anonymous => rfl
  | .str p s => by
    simp only [escLit, unescLit, escLit_isAnonymous, unescLit_escLit p]
    by_cases h : p.isAnonymous = true
    · simp only [h, if_true, unescRootStr_escRootStr]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, if_false]
  | .num p k => by simp only [escLit, unescLit, unescLit_escLit p]

theorem escLit_injective {a b : Name} (h : escLit a = escLit b) : a = b := by
  rw [← unescLit_escLit a, h, unescLit_escLit]

theorem isLitName_eq {n : Name} (h : IsLitName n = true) : ∃ s, n = litName s := by
  unfold IsLitName at h
  split at h
  · rename_i s; exact ⟨s, rfl⟩
  · cases h

theorem escLit_eq_anonymous : ∀ {n : Name}, escLit n = .anonymous → n = .anonymous
  | .anonymous, _ => rfl

/-- No escaped name is reserved. -/
theorem isLitName_escLit (n : Name) : IsLitName (escLit n) = false := by
  cases hn : IsLitName (escLit n) with
  | false => rfl
  | true =>
    obtain ⟨s, hs⟩ := isLitName_eq hn
    match n, hs with
    | .str p x, hs =>
      simp only [escLit, litName, Name.str.injEq] at hs
      obtain ⟨hp, _⟩ := hs
      match p, hp with
      | .str p' t, hp =>
        simp only [escLit, Name.str.injEq] at hp
        obtain ⟨hp', ht⟩ := hp
        have := escLit_eq_anonymous hp'
        subst this
        simp only [Name.isAnonymous, if_true] at ht
        exact absurd ht (escRootStr_ne_lit t)

/-- A name generated from an escaped name by one more string component (`T.rec`, `S.mk`, `x._proof_1`) is not
reserved either. -/
theorem isLitName_str_escLit (n : Name) (s : String) : IsLitName (.str (escLit n) s) = false := by
  cases hn : IsLitName (.str (escLit n) s) with
  | false => rfl
  | true =>
    obtain ⟨t, ht⟩ := isLitName_eq hn
    simp only [litName, Name.str.injEq] at ht
    obtain ⟨hp, _⟩ := ht
    match n, hp with
    | .str p' u, hp =>
      simp only [escLit, Name.str.injEq] at hp
      obtain ⟨hp', hu⟩ := hp
      have := escLit_eq_anonymous hp'
      subst this
      simp only [Name.isAnonymous, if_true] at hu
      exact absurd hu (escRootStr_ne_lit u)

/-! ### No escaped name is on a literal root

The roots `_lit`, `_litq` (reserved by Spec's `IsLitNameG`), `_litv` and `_litp` (Spec_K's, unreserved) are each
`_lit` followed by nothing or by a character other than `_`; an escaped name's root has `_` there. -/


theorem rootComp_str {p : Name} (hp : p.isAnonymous = false) (s : String) : rootComp (.str p s) = rootComp p := by
  cases p with
  | anonymous => cases hp
  | str => rfl
  | num => rfl

theorem rootComp_escLit : ∀ n : Name, rootComp (escLit n) = (rootComp n).map escRootStr
  | .anonymous => rfl
  | .str .anonymous _ => rfl
  | .str (.str p t) s => by
    have h : escLit (.str (.str p t) s) = .str (escLit (.str p t)) s := rfl
    rw [h, rootComp_str (by rw [escLit_isAnonymous]; rfl), rootComp_escLit (.str p t)]
    rfl
  | .str (.num p k) s => by
    have h : escLit (.str (.num p k) s) = .str (escLit (.num p k)) s := rfl
    rw [h, rootComp_str (by rw [escLit_isAnonymous]; rfl), rootComp_escLit (.num p k)]
    rfl
  | .num p k => rootComp_escLit p

theorem escRootStr_ne_litRoot {t w : String} {r : List Char} (hw : w.toList = '_' :: 'l' :: 'i' :: 't' :: r)
    (hr : r.head? ≠ some '_') : escRootStr t ≠ w := by
  unfold escRootStr
  split
  · rename_i r' _
    intro he
    have := congrArg String.toList he
    simp only [String.toList_ofList, hw, List.cons.injEq] at this
    rw [← this.2.2.2.2] at hr
    exact hr rfl
  · rename_i h
    intro he
    subst he
    exact h r hw

/-- No escaped name has a root that is `_lit` followed by nothing or by a character other than `_`. -/
theorem escLit_ne_of_rootComp {m : Name} {w : String} {r : List Char} (hm : rootComp m = some w)
    (hw : w.toList = '_' :: 'l' :: 'i' :: 't' :: r) (hr : r.head? ≠ some '_') (n : Name) : escLit n ≠ m := by
  intro h
  have := rootComp_escLit n
  rw [h, hm] at this
  cases hn : rootComp n with
  | none => rw [hn] at this; cases this
  | some t => rw [hn] at this; exact escRootStr_ne_litRoot hw hr (Option.some.inj this).symm

theorem isLitNameG_eq {m : Name} (h : IsLitNameG m = true) : (∃ s, m = litName s) ∨ ∃ s, m = litNameQ s := by
  unfold IsLitNameG at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · cases h

/-- No escaped name is reserved under `IsLitNameG` (`_lit` or `_litq`). -/
theorem isLitNameG_escLit (n : Name) : IsLitNameG (escLit n) = false := by
  cases hn : IsLitNameG (escLit n) with
  | false => rfl
  | true =>
    rcases isLitNameG_eq hn with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact absurd hs (escLit_ne_of_rootComp (m := litName s) (r := []) rfl rfl (by decide) n)
    · exact absurd hs (escLit_ne_of_rootComp (m := litNameQ s) (r := ['q']) rfl rfl (by decide) n)

/-- No escaped name is a `_litv` literal, the bound or a slot. -/
theorem escLit_ne_newRoots (n : Name) (s : String) :
    escLit n ≠ litNameV s ∧ escLit n ≠ bndName ∧ ∀ k : Slot, escLit n ≠ k.name :=
  ⟨escLit_ne_of_rootComp (r := ['v']) rfl rfl (by decide) n,
   escLit_ne_of_rootComp (r := ['p']) rfl rfl (by decide) n,
   fun k => by cases k <;> exact escLit_ne_of_rootComp (r := ['p']) rfl rfl (by decide) n⟩

/-- The escape fixes every name whose root component does not start with `_lit`. -/
theorem escLit_of_root : ∀ (n : Name), rootStartsLit n = false → escLit n = n
  | .anonymous, _ => rfl
  | .str p s, h => by
    cases p with
    | anonymous =>
      simp only [rootStartsLit, Name.isAnonymous, if_true] at h
      simp only [escLit, Name.isAnonymous, if_true, Name.str.injEq, true_and]
      unfold escRootStr
      split
      · rename_i r hs; simp only [hs] at h; cases h
      · rfl
    | str q t =>
      simp only [rootStartsLit, Name.isAnonymous, Bool.false_eq_true, if_false] at h
      have ih := escLit_of_root (.str q t) h
      simp only [escLit, Name.isAnonymous, Bool.false_eq_true, if_false] at ih ⊢
      rw [ih]
    | num q k =>
      simp only [rootStartsLit, Name.isAnonymous, Bool.false_eq_true, if_false] at h
      have ih := escLit_of_root (.num q k) h
      simp only [escLit, Name.isAnonymous, Bool.false_eq_true, if_false] at ih ⊢
      rw [ih]
  | .num p k, h => by
    simp only [rootStartsLit] at h
    simp only [escLit, escLit_of_root p h]

theorem escLit_str (n : Name) (s : String) (h : n ≠ .anonymous) : escLit (.str n s) = .str (escLit n) s := by
  cases n with
  | anonymous => exact absurd rfl h
  | _ => simp only [escLit, Name.isAnonymous, Bool.false_eq_true, if_false]

theorem escLit_num (n : Name) (k : Nat) : escLit (.num n k) = .num (escLit n) k := rfl

end Soulgem.SpecK
