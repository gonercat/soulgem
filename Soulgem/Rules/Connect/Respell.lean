module

public import Soulgem.Rules.Connect.Deep
public import Soulgem.Rules.TAdds

/-! Terms that differ in the spelling of levels and in annotations, and the size of a term with every `let` written out. -/

@[expose] public section

set_option autoImplicit false

namespace Port

open LeanRules LeanRules.Term OwnTheory Laws Needs

variable {E : Env} {n : Nat}

/-- `u` is `t` with other levels of the same value and, anywhere, annotations left out. -/
inductive Respell (E : Env) (n : Nat) : Term → Term → Prop
  | refl {t} : Respell E n t t
  | sort {l l'} : LevelsEquiv [l] [l'] → l'.Scoped n → Respell E n (.sort l) (.sort l')
  | const {c ls ls'} : LevelsEquiv ls ls' → (∀ l ∈ ls', l.Scoped n) → Respell E n (.const c ls) (.const c ls')
  | app {f f' a a'} : Respell E n f f' → Respell E n a a' → Respell E n (.app f a) (.app f' a')
  | lam {A A' b b'} : Respell E n A A' → Respell E n b b' → Respell E n (.lam A b) (.lam A' b')
  | pi {A A' B B'} : Respell E n A A' → Respell E n B B' → Respell E n (.pi A B) (.pi A' B')
  | letE {A A' e e' b b'} : Respell E n A A' → Respell E n e e' → Respell E n b b' → Respell E n (.letE A e b) (.letE A' e' b')
  | proj {T i s s'} : Respell E n s s' → Respell E n (.proj T i s) (.proj T i s')
  | one {c k A D ls X u} : .def c k A (.lam D (.var 0)) ∈ E → Respell E n X u → Respell E n (.app (.const c ls) X) u
  | two {c k A D D' ls X d u} : .def c k A (.lam D (.lam D' (.var 1))) ∈ E → Respell E n X u → Respell E n (.app (.app (.const c ls) X) d) u

namespace Respell

theorem shift {t u : Term} (h : Respell E n t u) : ∀ {m k : Nat}, Respell E n (t.shift m k) (u.shift m k) := by
  induction h with
  | refl => exact .refl
  | sort h h' => exact .sort h h'
  | const h h' => exact .const h h'
  | app _ _ h h' => exact .app h h'
  | lam _ _ h h' => exact .lam h h'
  | pi _ _ h h' => exact .pi h h'
  | letE _ _ _ h h' h'' => exact .letE h h' h''
  | proj _ h => exact .proj h
  | one hc _ h => exact .one hc h
  | two hc _ h => exact .two hc h

theorem up {σ τ : Nat → Term} (h : ∀ i, Respell E n (σ i) (τ i)) : ∀ i, Respell E n (Term.up σ i) (Term.up τ i)
  | 0 => .refl
  | i + 1 => (h i).shift

theorem same (t : Term) : ∀ {σ τ : Nat → Term}, (∀ i, Respell E n (σ i) (τ i)) → Respell E n (t.subst σ) (t.subst τ) := by
  induction t with
  | var i => exact fun h => h i
  | sort | const | lit => exact fun _ => .refl
  | app f a h1 h2 => exact fun h => .app (h1 h) (h2 h)
  | lam A b h1 h2 => exact fun h => .lam (h1 h) (h2 (up h))
  | pi A b h1 h2 => exact fun h => .pi (h1 h) (h2 (up h))
  | letE A e b h1 h2 h3 => exact fun h => .letE (h1 h) (h2 h) (h3 (up h))
  | proj T i s h1 => exact fun h => .proj (h1 h)

theorem subst {t u : Term} (h : Respell E n t u) : ∀ {σ τ : Nat → Term}, (∀ i, Respell E n (σ i) (τ i)) → Respell E n (t.subst σ) (u.subst τ) := by
  induction h with
  | refl => exact same _
  | sort h h' => exact fun _ => .sort h h'
  | const h h' => exact fun _ => .const h h'
  | app _ _ h1 h2 => exact fun h => .app (h1 h) (h2 h)
  | lam _ _ h1 h2 => exact fun h => .lam (h1 h) (h2 (up h))
  | pi _ _ h1 h2 => exact fun h => .pi (h1 h) (h2 (up h))
  | letE _ _ _ h1 h2 h3 => exact fun h => .letE (h1 h) (h2 h) (h3 (up h))
  | proj _ h1 => exact fun h => .proj (h1 h)
  | one hc _ h1 => exact fun h => .one hc (h1 h)
  | two hc _ h1 => exact fun h => .two hc (h1 h)

theorem inst {b b' e e' : Term} (h : Respell E n b b') (h' : Respell E n e e') : Respell E n (b.inst e) (b'.inst e') := by
  rw [inst_eq, inst_eq]
  exact h.subst fun
    | 0 => h'
    | _ + 1 => .refl

/-- A respelled term reads no variable that the term does not read. -/
theorem unshift {m : Nat} {t u : Term} : ∀ {k : Nat}, Respell E n (t.shift m k) u → ∃ u', u = u'.shift m k ∧ Respell E n t u' := by
  have key {s u : Term} (h : Respell E n s u) : ∀ {t : Term} {k : Nat}, t.shift m k = s → ∃ u', u = u'.shift m k ∧ Respell E n t u' := by
    induction h with
    | refl => exact fun e => ⟨_, e.symm, .refl⟩
    | sort h h' =>
      intro t k e; cases t <;> simp only [Term.shift] at e <;> first | (cases e; exact ⟨.sort _, rfl, .sort h h'⟩) | (split at e <;> cases e) | cases e
    | const h h' =>
      intro t k e; cases t <;> simp only [Term.shift] at e <;> first | (cases e; exact ⟨.const _ _, rfl, .const h h'⟩) | (split at e <;> cases e) | cases e
    | app _ _ h1 h2 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      injection e with e1 e2
      obtain ⟨x, rfl, h3⟩ := h1 e1; obtain ⟨y, rfl, h4⟩ := h2 e2
      exact ⟨.app x y, rfl, .app h3 h4⟩
    | lam _ _ h1 h2 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      injection e with e1 e2
      obtain ⟨x, rfl, h3⟩ := h1 e1; obtain ⟨y, rfl, h4⟩ := h2 e2
      exact ⟨.lam x y, rfl, .lam h3 h4⟩
    | pi _ _ h1 h2 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      injection e with e1 e2
      obtain ⟨x, rfl, h3⟩ := h1 e1; obtain ⟨y, rfl, h4⟩ := h2 e2
      exact ⟨.pi x y, rfl, .pi h3 h4⟩
    | letE _ _ _ h1 h2 h3 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      injection e with e1 e2 e3
      obtain ⟨x, rfl, h4⟩ := h1 e1; obtain ⟨y, rfl, h5⟩ := h2 e2; obtain ⟨z, rfl, h6⟩ := h3 e3
      exact ⟨.letE x y z, rfl, .letE h4 h5 h6⟩
    | proj _ h1 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      injection e with e1 e2 e3
      obtain ⟨x, rfl, h4⟩ := h1 e3
      subst e1 e2; exact ⟨.proj _ _ x, rfl, .proj h4⟩
    | one hc _ h1 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      rename_i f a
      injection e with e1 e2
      cases f <;> simp only [Term.shift] at e1 <;> first | (split at e1 <;> cases e1; done) | (cases e1; done) | skip
      cases e1
      obtain ⟨x, rfl, h3⟩ := h1 e2
      exact ⟨x, rfl, .one hc h3⟩
    | two hc _ h1 =>
      intro t k e
      cases t <;> simp only [Term.shift] at e <;> first | (split at e <;> cases e; done) | (cases e; done) | skip
      rename_i f a
      injection e with e1 e2
      cases f <;> simp only [Term.shift] at e1 <;> first | (split at e1 <;> cases e1; done) | (cases e1; done) | skip
      rename_i f b
      injection e1 with e1 e3
      cases f <;> simp only [Term.shift] at e1 <;> first | (split at e1 <;> cases e1; done) | (cases e1; done) | skip
      cases e1
      obtain ⟨x, rfl, h3⟩ := h1 e3
      exact ⟨x, rfl, .two hc h3⟩
  intro k h; exact key h rfl

end Respell

/-! ### Size with every `let` written out -/

def ext1 (w : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => w
  | i + 1 => ρ i

/-- Variable `i` counts `ρ i`. -/
def width (ρ : Nat → Nat) : Term → Nat
  | .var i => ρ i
  | .sort _ | .const .. | .lit _ => 1
  | .app a b => width ρ a + width ρ b + 1
  | .lam A b | .pi A b => width ρ A + width (ext1 1 ρ) b + 1
  | .letE A e b => width ρ A + width ρ e + width (ext1 (width ρ e) ρ) b + 1
  | .proj _ _ s => width ρ s + 1

theorem width_shift {m : Nat} : ∀ {t : Term} {k : Nat} {ρ : Nat → Nat}, width ρ (t.shift m k) = width (fun i => if i < k then ρ i else ρ (i + m)) t := by
  have key {k w : Nat} {ρ : Nat → Nat} : (fun i => if i < k + 1 then ext1 w ρ i else ext1 w ρ (i + m)) = ext1 w fun i => if i < k then ρ i else ρ (i + m) := by
    funext i
    cases i with
    | zero => simp [ext1]
    | succ i => simp [ext1, show i + 1 + m = i + m + 1 by omega]
  intro t
  induction t with
  | var i => intro k ρ; simp only [Term.shift, width]; split <;> rfl
  | sort | const | lit => intros; rfl
  | app _ _ h1 h2 => intros; simp only [Term.shift, width, h1, h2]
  | lam _ _ h1 h2 | pi _ _ h1 h2 => intros; simp only [Term.shift, width, h1, h2, key]
  | letE _ _ _ h1 h2 h3 => intros; simp only [Term.shift, width, h1, h2, h3, key]
  | proj _ _ _ h1 => intros; simp only [Term.shift, width, h1]

theorem width_subst : ∀ {t : Term} {σ : Nat → Term} {ρ : Nat → Nat}, width ρ (t.subst σ) = width (fun i => width ρ (σ i)) t := by
  have key {w : Nat} {σ : Nat → Term} {ρ : Nat → Nat} : (fun i => width (ext1 w ρ) (Term.up σ i)) = ext1 w fun i => width ρ (σ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Term.up, width_shift, Nat.not_lt_zero, ite_false, ext1]
  intro t
  induction t with
  | var i => intros; rfl
  | sort | const | lit => intros; rfl
  | app _ _ h1 h2 => intros; simp only [Term.subst, width, h1, h2]
  | lam _ _ h1 h2 | pi _ _ h1 h2 => intros; simp only [Term.subst, width, h1, h2, key]
  | letE _ _ _ h1 h2 h3 => intros; simp only [Term.subst, width, h1, h2, h3, key]
  | proj _ _ _ h1 => intros; simp only [Term.subst, width, h1]

abbrev size (t : Term) : Nat := width (fun _ => 1) t

theorem ext1_one : ext1 1 (fun _ => 1) = fun _ => 1 := by funext i; cases i <;> rfl

theorem size_inst {b e : Term} : size (b.inst e) = width (ext1 (size e) fun _ => 1) b := by
  rw [size, inst_eq, width_subst]
  congr 1
  funext i
  cases i <;> rfl

end Port
