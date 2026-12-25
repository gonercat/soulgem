import Soulgem.Statement.TypedBlock

/-! In an environment of declarations, two names never stand for the same constant. -/

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {ℓ n : Nat}

def partNo {ι : IndSig} : Part ι → List Nat
  | .type s => [0, s]
  | .ctor s c => [1, s, c]
  | .recr k => [2, ι.classPos k]

def tag : {n : Nat} → Expr ζ ℓ n → Option (Nat × List Nat)
  | _, .lam _ b => tag b
  | _, .const η _ => some (η.position, [])
  | _, .ind (ι := ι) η s .. => some (η.position, partNo (ι := ι) (.type s))
  | _, .ctor (ι := ι) η s c .. => some (η.position, partNo (ι := ι) (.ctor s c))
  | _, .recr (ι := ι) η k .. => some (η.position, partNo (ι := ι) (.recr k))
  | _, .quot η .. => some (η.position, [0])
  | _, .quotMk η .. => some (η.position, [1])
  | _, .quotLift η .. => some (η.position, [2])
  | _, .quotInd η .. => some (η.position, [3])
  | _, _ => none

theorem no_inj {ι : IndSig} {p q : Part ι} (h : partNo p = partNo q) : p = q := by
  cases p with
  | type s =>
    cases q <;> simp only [partNo, List.cons.injEq, reduceCtorEq, and_false, false_and, and_true, true_and] at h
    · rw [Fin.ext h]
  | ctor s c =>
    cases q <;> simp only [partNo, List.cons.injEq, reduceCtorEq, and_false, and_true, true_and] at h
    · obtain ⟨h1, h2⟩ := h
      obtain rfl := Fin.ext h1
      rw [Fin.ext h2]
  | recr k =>
    cases q <;> simp only [partNo, List.cons.injEq, reduceCtorEq, and_false, false_and, and_true, true_and] at h
    rename_i k'
    have e : ι.classes[(ι.classPos k).val]'(ι.classPos k).isLt = ι.classes[(ι.classPos k').val]'(ι.classPos k').isLt := by
      simp only [h]
    exact congrArg _ ((ι.classes_classPos k).symm.trans (e.trans (ι.classes_classPos k')))

theorem tag_lam {m : Nat} (Δ : Ctx ζ ℓ n m) (e : Expr ζ ℓ m) : tag (Δ.lam e) = tag e := by
  induction Δ with
  | nil => rfl
  | snoc Δ A ih => exact ih _

theorem tag_map {ζ₂ : Sigs} (pre : ζ.Prefix ζ₂) (e : Expr ζ ℓ n) : tag (e.map pre) = tag e := by
  induction e with
  | lam A b _ ih => simpa only [Expr.map, tag] using ih
  | _ => rfl

theorem part_tag {ι : IndSig} {E : Env ζ} {η : Head ζ (.inductive ι)} {b : RawBlock} {p : Part ι} {x} (h : p.term E η b = some x) :
    tag x.2 = some (η.position, partNo p) := by
  cases p with
  | type s => cases h; exact tag_lam _ _
  | ctor s c => cases h; exact tag_lam _ _
  | recr k =>
    obtain ⟨R, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact tag_lam _ _

/-- The constants of `C` stand at places before `N`, and two of them differ in place or number. -/
structure Apart (N : Nat) (C : Scope ζ) : Prop where
  at_ : ∀ {a x}, C.term a = some x → ∃ p, tag x.2 = some p ∧ p.1 < N
  inj : ∀ {a b x y}, C.term a = some x → C.term b = some y → tag x.2 = tag y.2 → a = b

structure New (N : Nat) (D : Scope ζ) : Prop where
  at_ : ∀ {a x}, D.term a = some x → ∃ i, tag x.2 = some (N, i)
  inj : ∀ {a b x y}, D.term a = some x → D.term b = some y → tag x.2 = tag y.2 → a = b

theorem Apart.snoc {sig : Sig} {N : Nat} {C : Scope ζ} {D : Scope (ζ.snoc sig)} (hC : Apart N C) (hD : New N D) :
    Apart (N + 1) (C.snoc D) := by
  have key {a x} (h : (C.snoc D).term a = some x) : D.term a = some x ∨ ∃ y, C.term a = some y ∧ tag x.2 = tag y.2 := by
    simp only [Scope.snoc] at h
    cases h1 : D.term a with
    | some z => rw [h1] at h; exact .inl h
    | none =>
      rw [h1] at h
      obtain ⟨y, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨y, h2, tag_map _ _⟩
  constructor
  · intro a x h
    rcases key h with h | ⟨y, h, e⟩
    · obtain ⟨i, h⟩ := hD.at_ h
      exact ⟨_, h, Nat.lt_succ_self _⟩
    · obtain ⟨p, h, h1⟩ := hC.at_ h
      exact ⟨p, e.trans h, Nat.lt_succ_of_lt h1⟩
  · intro a b x y h h' e
    rcases key h with h | ⟨z, h, e1⟩ <;> rcases key h' with h' | ⟨z', h', e2⟩
    · exact hD.inj h h' e
    · obtain ⟨i, h1⟩ := hD.at_ h
      obtain ⟨p, h2, h3⟩ := hC.at_ h'
      rw [h1, e2, h2] at e
      cases e; exact absurd h3 (Nat.lt_irrefl _)
    · obtain ⟨i, h1⟩ := hD.at_ h'
      obtain ⟨p, h2, h3⟩ := hC.at_ h
      rw [h1, e1, h2] at e
      cases e; exact absurd h3 (Nat.lt_irrefl _)
    · exact hC.inj h h' (e1.symm.trans (e.trans e2))

theorem New.block {ι : IndSig} {E : Env (ζ.snoc (.inductive ι))} {b : RawBlock} (hb : b.names.Nodup) (hr : (b.recs.map (·.name)).Nodup) :
    New ζ.length (blockScope E (.here : Head (ζ.snoc (.inductive ι)) (.inductive ι)) b) := by
  have key {a x} (h : (blockScope E (.here : Head (ζ.snoc (.inductive ι)) (.inductive ι)) b).term a = some x) :
      ∃ p : Part ι, p.name b = some a ∧ tag x.2 = some (ζ.length, partNo p) := by
    rw [blockScope_term hb hr] at h
    obtain ⟨p, h1, h2⟩ := blockTerm_part h
    exact ⟨p, h1, part_tag h2⟩
  constructor
  · intro a x h
    obtain ⟨p, _, h⟩ := key h
    exact ⟨_, h⟩
  · intro a c x y h h' e
    obtain ⟨p, h1, h2⟩ := key h
    obtain ⟨q, h3, h4⟩ := key h'
    rw [h2, h4] at e
    obtain rfl := no_inj (congrArg Prod.snd (Option.some.inj e)).symm
    exact Option.some.inj (h1.symm.trans h3)

theorem New.one {c : Const} {kind : ConstKind} : New ζ.length (oneScope (ζ := ζ) c kind) := by
  have key {a x} (h : (oneScope (ζ := ζ) c kind).term a = some x) : a = c.name ∧ tag x.2 = some (ζ.length, []) := by
    simp only [oneScope] at h
    split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h
  exact ⟨fun h => ⟨[], (key h).2⟩, fun h h' _ => (key h).1.trans (key h').1.symm⟩

theorem New.quot {E : Env (ζ.snoc .init_quot)} : New ζ.length ⟨quotTerm E .here, fun _ => false, fun _ => none⟩ := by
  have key {a x} (h : quotTerm E (.here : Head (ζ.snoc .init_quot) .init_quot) a = some x) :
      (a = `Quot ∧ tag x.2 = some (ζ.length, [0])) ∨ (a = `Quot.mk ∧ tag x.2 = some (ζ.length, [1])) ∨
      (a = `Quot.lift ∧ tag x.2 = some (ζ.length, [2])) ∨ (a = `Quot.ind ∧ tag x.2 = some (ζ.length, [3])) := by
    unfold quotTerm at h
    split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    split at h
    · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    split at h
    · cases h; exact .inr (.inr (.inl ⟨by assumption, rfl⟩))
    split at h
    · cases h; exact .inr (.inr (.inr ⟨by assumption, rfl⟩))
    · cases h
  constructor
  · intro a x h
    rcases key h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact ⟨_, h⟩
  · intro a b x y h h' e
    rcases key h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases key h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at e <;>
      first | exact h1.trans h3.symm | simp at e

theorem Built.one_name {Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ} {v : Version} {ζ : Sigs} {E : Env ζ} {C : Scope ζ}
    {us : List Decl} (h : Built @Defeq v E C us)
    (hr : ∀ ts cs rs, Decl.inductive ts cs rs ∈ us → (RawBlock.names ⟨ts, cs, rs⟩).Nodup ∧ (rs.map (·.name)).Nodup) :
    Apart ζ.length C := by
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | snoc _ _ ha _ ih =>
    refine (ih fun ts cs rs h => hr ts cs rs (.tail _ h)).snoc ?_
    cases ha with
    | block h => exact New.block (hr _ _ _ (.head _)).1 (hr _ _ _ (.head _)).2
    | quot => exact New.quot
    | _ => exact New.one

end Soulgem.Short
