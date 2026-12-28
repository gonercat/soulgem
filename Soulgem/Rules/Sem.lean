module

public import Soulgem.Rules.Judge
public import Soulgem.Rules.Dom

/-! The interpretation. A term has a value over values `ρ` and closing terms `σ` for its variables. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)

/-- What the labels are taken from: an equality of closing terms, an equality of pairs of a domain and a codomain, an
equality of arguments of a type constructor, the arguments at which a projection has a type, and whether every type has a closing term, in which case sort levels are recorded. -/
structure Sys (E : Sig) (n : Nat) where
  Eq : Term → Term → Term → Prop
  Pair : Term → Term → Term → Term → Prop
  Arg : Name → List Level → List Term → List Level → List Term → Prop
  Prj : Projection → List Level → List Term → Prop
  lv : Bool
  symm : ∀ {a b A}, Eq a b A → Eq b a A
  trans : ∀ {a b c A}, Eq a b A → Eq b c A → Eq a c A
  conv : ∀ {a b A B l}, Eq a b A → Eq A B (.sort l) → Eq a b B
  psymm : ∀ {A B A' B'}, Pair A B A' B' → Pair A' B' A B
  ptrans : ∀ {A B A' B' A'' B''}, Pair A B A' B' → Pair A' B' A'' B'' → Pair A B A'' B''
  asymm : ∀ {c ls Ps ls' Ps'}, Arg c ls Ps ls' Ps' → Arg c ls' Ps' ls Ps
  atrans : ∀ {c ls Ps ls' Ps' ls'' Ps''}, Arg c ls Ps ls' Ps' → Arg c ls' Ps' ls'' Ps'' → Arg c ls Ps ls'' Ps''
  inhab : lv = true → ∀ A, ∃ u, Eq u u A
  app : ∀ {f f' a a' A B}, Eq f f' (.pi A B) → Eq a a' A → Eq (.app f a) (.app f' a') (B.inst a) ∧ ∃ l, Eq (B.inst a) (B.inst a') (.sort l)
  inst : ∀ {A B A' B' a x y}, Pair A B A' B' → Eq a a A → Eq x y (B'.inst a) → Eq x y (B.inst a)
  uniq : ∀ {p p'}, p ∈ E.projections → p' ∈ E.projections → p.typeName = p'.typeName → p.index = p'.index → p = p'
  proj : ∀ {p ls Ps u u'}, p ∈ E.projections → Prj p ls Ps → Eq u u' (apps (.const p.typeName ls) Ps) →
    Eq (.proj p.typeName p.index u) (.proj p.typeName p.index u') (Projection.at p ls Ps u) ∧ ∃ l, Eq (Projection.at p ls Ps u) (Projection.at p ls Ps u') (.sort l)
  args : ∀ {p ls Ps ls' Ps' u x y}, p ∈ E.projections → Prj p ls Ps → Arg p.typeName ls Ps ls' Ps' → Eq u u (apps (.const p.typeName ls) Ps) →
    Eq x y (Projection.at p ls' Ps' u) → Eq x y (Projection.at p ls Ps u)

section
variable {E : Sig} {n : Nat} (S : Sys E n)

/-- The label of `a` as an element of `A`. -/
def Sys.cls (A a : Term) : Lab := fun u => S.Eq u a A

/-- `d` is the label of the element `u` of `A`. -/
def Sys.At (A : Term) (d : Lab) (u : Term) : Prop := S.Eq u u A ∧ d = S.cls A u

variable {S}
theorem Sys.cls_eq {A a b : Term} (h : S.Eq a b A) : S.cls A a = S.cls A b :=
  funext fun u => propext ⟨fun h' => S.trans h' h, fun h' => S.trans h' (S.symm h)⟩

theorem Sys.cls_conv {A B a : Term} {l : Level} (h : S.Eq A B (.sort l)) : S.cls A a = S.cls B a :=
  funext fun u => propext ⟨fun h' => S.conv h' h, fun h' => S.conv h' (S.symm h)⟩

/-- The label of `a` at some type is the label of an element of `A` only if it is the label of `a` at `A`. -/
theorem Sys.At.of {A A' a u : Term} (ha : S.Eq a a A') (h : S.At A (S.cls A' a) u) : S.Eq a u A := by
  have : S.cls A' a a := ha
  rw [h.2] at this; exact this
end

section
variable {E : Sig} {n : Nat} (S : Sys E n)

def Sys.θ (k : Nat) : Nat := if S.lv then k else 0

def Sys.ops : Ops where
  θ := S.θ
  ap L c d := fun w => ∃ A B u v, L A B ∧ c u ∧ d v ∧ S.Eq w (.app u v) (B.inst v)
  pj nm M i c := fun w => ∃ p ∈ E.projections, p.typeName = nm ∧ p.index = i ∧ ∃ ls Ps u, M ls Ps ∧ c u ∧
    S.Eq w (.proj nm i u) (Projection.at p ls Ps u)

variable {S} in
/-- The label of an application comes from the labels of its parts. -/
theorem Sys.ap_cls {A B f a : Term} (hP : S.Pair A B A B) (hf : S.Eq f f (.pi A B)) (ha : S.Eq a a A) :
    S.ops.ap (S.Pair A B) (S.cls (.pi A B) f) (S.cls A a) = S.cls (B.inst a) (.app f a) := funext fun w => propext <| by
  constructor
  · rintro ⟨A', B', u, v, h1, h2, h3, h4⟩
    obtain ⟨h6, _, h7⟩ := S.app h2 h3
    exact S.conv (S.trans (S.inst h1 (S.trans h3 (S.symm h3)) h4) h6) h7
  · exact fun h => ⟨A, B, f, a, hP, hf, ha, h⟩

variable {S} in
/-- The label of a projection comes from the label of the structure. -/
theorem Sys.pj_cls {p : Projection} {ls : List Level} {Ps : List Term} {s : Term} (hp : p ∈ E.projections) (hQ : S.Prj p ls Ps) (hP : S.Arg p.typeName ls Ps ls Ps)
    (hs : S.Eq s s (apps (.const p.typeName ls) Ps)) : S.ops.pj p.typeName (S.Arg p.typeName ls Ps) p.index (S.cls (apps (.const p.typeName ls) Ps) s) =
      S.cls (Projection.at p ls Ps s) (.proj p.typeName p.index s) := funext fun w => propext <| by
  constructor
  · rintro ⟨q, hq, h1, h2, ls', Ps', u, h3, h4, h5⟩
    obtain rfl := S.uniq hq hp h1 h2
    obtain ⟨h7, _, h8⟩ := S.proj hp hQ h4
    exact S.conv (S.trans (S.args hp hQ h3 (S.trans h4 (S.symm h4)) h5) h7) h8
  · exact fun h => ⟨p, hp, rfl, rfl, ls, Ps, s, hP, hs, h⟩

/-- The level of a function type from the levels in its parts. -/
def Sys.piLvl (a : D) (g : D → Lab → D) (k : Nat) : Prop :=
  if S.lv then ∃ i j, a (.lvl i) ∧ (∃ d, g bot d (.lvl j)) ∧ k = if j = 0 then 0 else max i j else k = 0

variable (I : Name → List Level → D) (L : Literal → D) (v : Nat → Nat)

noncomputable def val : Term → (Nat → D) → (Nat → Term) → D
  | .var i, ρ, _ => ρ i
  | .sort l, _, _ => srtC (l.eval v) (S.θ (l.eval v + 1))
  | .const c ls, _, _ => I c ls
  | .app f a, ρ, σ => fun t => ∃ A, S.Eq (a.subst σ) (a.subst σ) A ∧ app (val f ρ σ) (val a ρ σ) (S.cls A (a.subst σ)) t
  | .lam A b, ρ, σ => Lam fun z d t => ∃ u, S.At (A.subst σ) d u ∧ val b (push (R S.ops (val A ρ σ) z d) ρ) (push u σ) t
  | .pi A B, ρ, σ =>
    let g : D → Lab → D := fun z d t => ∃ u, S.At (A.subst σ) d u ∧ val B (push (R S.ops (val A ρ σ) z d) ρ) (push u σ) t
    piC (S.Pair (A.subst σ) (B.subst (up σ))) (S.piLvl (val A ρ σ) g) (val A ρ σ) g
  | .letE _ e b, ρ, σ => val b (push (val e ρ σ) ρ) (push (e.subst σ) σ)
  | .proj _ i s, ρ, σ => fldC i (val s ρ σ)
  | .lit l, _, _ => L l

variable {S I L v}

theorem push_cont {f : D → D} {ρ : D → Nat → D} (hf : Cont f) (hρ : ∀ i, Cont fun X => ρ X i) : ∀ i, Cont fun X => push (f X) (ρ X) i
  | 0 => hf
  | i + 1 => hρ i

/-- Values are finitary in the values of constants, literals and variables. -/
theorem val_cont_all {I : D → Name → List Level → D} {L : D → Literal → D} (hI : ∀ c ls, Cont fun X => I X c ls) (hL : ∀ l, Cont fun X => L X l)
    {t : Term} {ρ : D → Nat → D} {σ : Nat → Term} (hρ : ∀ i, Cont fun X => ρ X i) : Cont fun X => val S (I X) (L X) v t (ρ X) σ := by
  induction t generalizing ρ σ with
  | var i => exact hρ i
  | sort => exact cont_const
  | const c ls => exact hI c ls
  | lit l => exact hL l
  | app f a ihf iha => exact cont_exists fun A => cont_and cont_const (cont_app (ihf hρ) (iha hρ))
  | lam A b ihA ihb =>
    exact cont_Lam fun Y d => cont_exists fun u => cont_and cont_const (ihb (push_cont (cont_R (ihA hρ) cont_const) hρ))
  | pi A B ihA ihB =>
    have hg : ∀ Y d, Cont fun X t => ∃ u, S.At (A.subst σ) d u ∧ val S (I X) (L X) v B (push (R S.ops (val S (I X) (L X) v A (ρ X) σ) Y d) (ρ X)) (push u σ) t :=
      fun Y d => cont_exists fun u => cont_and cont_const (ihB (push_cont (cont_R (ihA hρ) cont_const) hρ))
    refine cont_piC (fun k => ?_) (ihA hρ) hg
    unfold Sys.piLvl
    split
    · exact cont_exists fun i => cont_exists fun j => cont_and (cont_has.comp (ihA hρ)) (cont_and (cont_exists fun d => cont_has.comp (hg bot d)) cont_const)
    · exact cont_const
  | letE A e b _ ihe ihb => exact ihb (push_cont (ihe hρ) hρ)
  | proj _ i s ih => exact cont_fldC (ih hρ)

theorem val_cont {t : Term} {ρ : D → Nat → D} {σ : Nat → Term} (hρ : ∀ i, Cont fun X => ρ X i) : Cont fun X => val S I L v t (ρ X) σ :=
  val_cont_all (I := fun _ => I) (L := fun _ => L) (fun _ _ => cont_const) (fun _ => cont_const) hρ

/-- Variables renamed or substituted. -/
theorem val_ren {t : Term} {ξ : Nat → Nat} : ∀ {ρ : Nat → D} {σ : Nat → Term},
    val S I L v (t.subst fun i => .var (ξ i)) ρ σ = val S I L v t (fun i => ρ (ξ i)) (fun i => σ (ξ i)) := by
  have hup (ξ : Nat → Nat) : up (fun i => .var (ξ i)) = fun i => .var (push 0 (fun i => ξ i + 1) i) := by
    funext i; cases i <;> rfl
  have hp {α : Type} (x : α) (ρ : Nat → α) (ξ : Nat → Nat) : (fun i => push x ρ (push 0 (fun i => ξ i + 1) i)) = push x fun i => ρ (ξ i) := by
    funext i; cases i <;> rfl
  have hs {t : Term} {ξ : Nat → Nat} {σ : Nat → Term} : (t.subst fun i => .var (ξ i)).subst σ = t.subst fun i => σ (ξ i) := subst_subst
  induction t generalizing ξ with
  | var | sort | const | lit => intro ρ σ; rfl
  | app f a ihf iha => intro ρ σ; simp only [Term.subst, val, ihf, iha, hs]
  | lam A b ihA ihb => intro ρ σ; simp only [Term.subst, val, ihA, hup, ihb, hp, hs]
  | pi A B ihA ihB =>
    intro ρ σ
    have : (up fun i => σ (ξ i)) = fun i => up σ (push 0 (fun i => ξ i + 1) i) := by funext i; cases i <;> rfl
    simp only [Term.subst, val, ihA, hup, ihB, hp, hs, this]
  | letE A e b _ ihe ihb => intro ρ σ; simp only [Term.subst, val, ihe, hup, ihb, hp, hs]
  | proj _ i s ih => intro ρ σ; simp only [Term.subst, val, ih]

theorem val_shift1 {t : Term} {x : D} {u : Term} {ρ : Nat → D} {σ : Nat → Term} : val S I L v (t.shift 1 0) (push x ρ) (push u σ) = val S I L v t ρ σ := by
  rw [shift_eq_subst]; simp only [Nat.not_lt_zero, ite_false]
  exact val_ren (ξ := (· + 1))

theorem val_subst {t : Term} : ∀ {τ : Nat → Term} {ρ : Nat → D} {σ : Nat → Term},
    val S I L v (t.subst τ) ρ σ = val S I L v t (fun i => val S I L v (τ i) ρ σ) (fun i => (τ i).subst σ) := by
  have hp {τ : Nat → Term} {x : D} {u : Term} {ρ : Nat → D} {σ : Nat → Term} :
      (fun i => val S I L v (up τ i) (push x ρ) (push u σ)) = push x fun i => val S I L v (τ i) ρ σ := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact val_shift1
  have hq {τ : Nat → Term} {u : Term} {σ : Nat → Term} : (fun i => (up τ i).subst (push u σ)) = push u fun i => (τ i).subst σ := by
    funext i; cases i with
    | zero => rfl
    | succ i => simp only [up, shift0_subst]; rfl
  have hr {τ σ : Nat → Term} : (fun i => (up τ i).subst (up σ)) = up fun i => (τ i).subst σ := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact shift_up
  induction t with
  | var | sort | const | lit => intro τ ρ σ; rfl
  | app f a ihf iha => intro τ ρ σ; simp only [Term.subst, val, ihf, iha, subst_subst]
  | lam A b ihA ihb => intro τ ρ σ; simp only [Term.subst, val, ihA, ihb, hp, hq, subst_subst]
  | pi A B ihA ihB => intro τ ρ σ; simp only [Term.subst, val, ihA, ihB, hp, hq, hr, subst_subst]
  | letE A e b _ ihe ihb => intro τ ρ σ; simp only [Term.subst, val, ihe, ihb, hp, hq, subst_subst]
  | proj _ i s ih => intro τ ρ σ; simp only [Term.subst, val, ih]

theorem val_inst {b a : Term} {ρ : Nat → D} {σ : Nat → Term} :
    val S I L v (b.inst a) ρ σ = val S I L v b (push (val S I L v a ρ σ) ρ) (push (a.subst σ) σ) := by
  rw [inst_eq, val_subst]
  congr 1 <;> funext i <;> cases i <;> rfl

variable (S) in
/-- `F` applied to values with their closing terms. -/
def appD : D → List (D × Term) → D
  | F, [] => F
  | F, (x, a) :: as => appD (fun t => ∃ A, S.Eq a a A ∧ app F x (S.cls A a) t) as

theorem val_apps {as : List Term} {ρ : Nat → D} {σ : Nat → Term} : ∀ {f : Term},
    val S I L v (apps f as) ρ σ = appD S (val S I L v f ρ σ) (as.map fun a => (val S I L v a ρ σ, a.subst σ)) := by
  induction as with
  | nil => exact rfl
  | cons a as ih => exact ih (f := .app _ a)

theorem appD_append {as bs : List (D × Term)} : ∀ {F : D}, appD S F (as ++ bs) = appD S (appD S F as) bs := by
  induction as with
  | nil => exact rfl
  | cons a as ih => exact ih

theorem appD_bot {as : List (D × Term)} : appD S bot as = bot := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [appD, show (fun t => ∃ A, S.Eq a.2 a.2 A ∧ app bot a.1 (S.cls A a.2) t) = bot from D.ext fun t => ⟨fun ⟨_, _, _, _, h⟩ => h, False.elim⟩, ih]
end
end Inj
