module

public import Soulgem.Rules.Sem

/-! Equal terms have equal values, and the value of a term is kept by the retraction onto the value of its type. The
labels are taken from `S : Sys E₀ n`; the terms are typed in an environment `E`, which may be a part of `E₀`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- Levels at which the constant `c` may be used. -/
structure LvOK (E : Sig) (n : Nat) (c : Const) (ls : List Level) : Prop where
  len : ls.length = c.univs
  sc : ∀ l ∈ ls, l.Scoped n
  fit : Fits (E.H.c c.name) E.M ls

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {I : Name → List Level → D} {L : Literal → D} {v : Nat → Nat}

variable (S) in
structure SubE (Δ : Ctx) (σ σ' : Nat → Term) : Prop where
  left : ∀ (i : Nat) (A : Term), Δ[i]? = some A → S.Eq (σ i) (σ i) ((A.shift (i + 1) 0).subst σ)
  right : ∀ (i : Nat) (A : Term), Δ[i]? = some A → S.Eq (σ' i) (σ' i) ((A.shift (i + 1) 0).subst σ')
  eq : ∀ (i : Nat) (A : Term), Δ[i]? = some A → S.Eq (σ i) (σ' i) ((A.shift (i + 1) 0).subst σ)

variable (S E) in
/-- The equalities of `S` contain the instances of typed equality in `E`. -/
structure Closed : Prop where
  sub : ∀ {Δ e e' A σ σ'}, J E n Δ e e' A → SubE S Δ σ σ' → S.Eq (e.subst σ) (e'.subst σ') (A.subst σ)
  pair : ∀ {Δ A A' B B' l l' σ σ'}, J E n Δ A A (.sort l) → J E n Δ A A' (.sort l) → J E n (A :: Δ) B B' (.sort l') → SubE S Δ σ σ' →
    S.Pair (A.subst σ) (B.subst (up σ)) (A'.subst σ') (B'.subst (up σ'))
  beta : ∀ {Δ A b B l l' σ u}, J E n Δ A A (.sort l) → J E n (A :: Δ) B B (.sort l') → J E n (A :: Δ) b b B → SubE S Δ σ σ → S.Eq u u (A.subst σ) →
    S.Eq (.app ((lam A b).subst σ) u) ((b.subst (up σ)).inst u) ((B.subst (up σ)).inst u)
  srt : ∀ {l l' a b}, S.Eq a b (.sort l) → l'.Scoped n → LevelsEquiv [l] [l'] → S.Eq a b (.sort l')
  arg : ∀ {c Δ l ls ls' σ σ'}, c ∈ E.consts → c.type = pis Δ (.sort l) → LvOK E n c ls → (∀ l ∈ ls', l.Scoped n) → LevelsEquiv ls ls' →
    SubE S (Δ.map (·.instL ls)).reverse σ σ' → S.Arg c.name ls ((vars Δ.length 0).map (·.subst σ)) ls' ((vars Δ.length 0).map (·.subst σ'))
  prj : ∀ {Δ p ls Ps l l' σ}, p ∈ E.projections → ls.length = p.univs → FitsIn (E.H.p p) E.M ls → J E n Δ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l) →
    J E n (apps (.const p.typeName ls) Ps :: Δ) (Projection.over p ls Ps) (Projection.over p ls Ps) (.sort l') → SubE S Δ σ σ → S.Prj p ls (Ps.map (·.subst σ))

variable (S I L v) in
/-- Values `ρ` and closing terms `σ`, `σ'` for a context. -/
structure EnvOK (Δ : Ctx) (ρ : Nat → D) (σ σ' : Nat → Term) : Prop extends SubE S Δ σ σ' where
  coh : ∀ (i : Nat) (A : Term), Δ[i]? = some A → Coh (ρ i)
  ok : ∀ (i : Nat) (A : Term), Δ[i]? = some A → R S.ops (val S I L v (A.shift (i + 1) 0) ρ σ) (ρ i) (S.cls ((A.shift (i + 1) 0).subst σ) (σ i)) = ρ i
  ty : ∀ (i : Nat) (A : Term), Δ[i]? = some A → val S I L v (A.shift (i + 1) 0) ρ σ = val S I L v (A.shift (i + 1) 0) ρ σ'
  lab : ∀ (i : Nat) (A : Term), Δ[i]? = some A → S.cls ((A.shift (i + 1) 0).subst σ) (σ i) = S.cls ((A.shift (i + 1) 0).subst σ') (σ' i)

variable (S I L v) in
/-- The arguments at the head of a term have coherent values. -/
def Sp : Term → (Nat → D) → (Nat → Term) → Prop
  | .app f a, ρ, σ => Sp f ρ σ ∧ Coh (val S I L v a ρ σ)
  | _, _, _ => True

variable (S I L v E) in
/-- What the values of constants and literals satisfy. -/
structure IOK : Prop where
  const_eq : ∀ c ∈ E.consts, ∀ ls ls', LvOK E n c ls → (∀ l ∈ ls', l.Scoped n) → LevelsEquiv ls ls' → I c.name ls = I c.name ls'
  const_coh : ∀ c ∈ E.consts, ∀ ls, LvOK E n c ls → Coh (I c.name ls)
  const_ty : ∀ c ∈ E.consts, ∀ ls, LvOK E n c ls → ∀ ρ σ,
    R S.ops (val S I L v (c.type.instL ls) ρ σ) (I c.name ls) (S.cls ((c.type.instL ls).subst σ) (.const c.name ls)) = I c.name ls
  lit : ∀ l ρ σ, L l = val S I L v l.expand ρ σ
  eqn : ∀ q ∈ E.eqns, ∀ ls, ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → FitsIn (E.H.q q) E.M ls → ∀ ρ σ, val S I L v (q.lhs.instL ls) ρ σ = val S I L v (q.rhs.instL ls) ρ σ
  proj : ∀ p ∈ E.projections, ∀ ls (as : List (D × Term)) x s ρ σ, ls.length = p.univs → (∀ l ∈ ls, l.Scoped n) → FitsIn (E.H.p p) E.M ls → S.Prj p ls (as.map (·.2)) → (∀ a ∈ as, Coh a.1) →
    S.Eq s s (apps (.const p.typeName ls) (as.map (·.2))) → Coh x →
    R S.ops (appD S (I p.typeName ls) as) x (S.cls (apps (.const p.typeName ls) (as.map (·.2))) s) = x →
    R S.ops (appD S (val S I L v (p.type.instL ls) ρ σ) (as ++ [(x, s)])) (fldC p.index x)
      (S.cls (Projection.at p ls (as.map (·.2)) s) (.proj p.typeName p.index s)) = fldC p.index x

variable {Δ : Ctx} {ρ : Nat → D} {σ σ' : Nat → Term}

theorem SubE.refl_left (h : SubE S Δ σ σ') : SubE S Δ σ σ := ⟨h.1, h.1, h.1⟩
theorem SubE.refl_right (h : SubE S Δ σ σ') : SubE S Δ σ' σ' := ⟨h.2, h.2, h.2⟩
theorem EnvOK.refl_left (h : EnvOK S I L v Δ ρ σ σ') : EnvOK S I L v Δ ρ σ σ := ⟨h.1.refl_left, h.coh, h.ok, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem EnvOK.refl_right (h : EnvOK S I L v Δ ρ σ σ') : EnvOK S I L v Δ ρ σ' σ' :=
  ⟨h.1.refl_right, h.coh, fun i A hA => by rw [← h.ty i A hA, ← h.lab i A hA]; exact h.ok i A hA, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem SubE.snoc (h : SubE S Δ σ σ') {A a a' : Term} (ha : S.Eq a a (A.subst σ)) (ha' : S.Eq a' a' (A.subst σ')) (h2 : S.Eq a a' (A.subst σ)) :
    SubE S (A :: Δ) (push a σ) (push a' σ') := by
  have e {B : Term} {i : Nat} {σ : Nat → Term} {a : Term} : (B.shift (i + 1) 0).subst (push a σ) = (B.shift i 0).subst σ := by
    rw [shift0_subst, shift0_subst]; rfl
  refine ⟨fun i B hB => ?_, fun i B hB => ?_, fun i B hB => ?_⟩ <;> rw [e] <;> cases i with
  | zero => cases hB; rw [shift_zero]; assumption
  | succ i => first | exact h.left i B hB | exact h.right i B hB | exact h.eq i B hB

theorem shift_push {B : Term} {σ : Nat → Term} {a : Term} : (B.shift 1 0).subst (push a σ) = B.subst σ := by rw [shift0_subst]; rfl

theorem EnvOK.snoc (h : EnvOK S I L v Δ ρ σ σ') {A a a' : Term} {x : D} (hs : SubE S (A :: Δ) (push a σ) (push a' σ')) (hc : Coh x)
    (hx : R S.ops (val S I L v A ρ σ) x (S.cls (A.subst σ) a) = x) (hA : val S I L v A ρ σ = val S I L v A ρ σ')
    (hl : S.cls (A.subst σ) a = S.cls (A.subst σ') a') : EnvOK S I L v (A :: Δ) (push x ρ) (push a σ) (push a' σ') := by
  have e {B : Term} {i : Nat} : B.shift (i + 1 + 1) 0 = (B.shift (i + 1) 0).shift 1 0 := (shift_shift (Nat.le_refl _) (Nat.zero_le _)).symm
  refine ⟨hs, fun i B hB => ?_, fun i B hB => ?_, fun i B hB => ?_, fun i B hB => ?_⟩ <;> cases i with
  | zero => cases hB; try simp only [Nat.zero_add, val_shift1, shift_push]
            assumption
  | succ i =>
    try rw [e]
    try simp only [val_shift1, shift_push]
    first | exact h.ok i B hB | exact h.ty i B hB | exact h.lab i B hB | exact h.coh i B hB

/-- One representative is enough. -/
theorem rep_eq {A u : Term} {d : Lab} {f : Term → D} (h : S.At A d u) (hf : ∀ u', S.At A d u' → S.Eq u' u A → f u' = f u) :
    (fun t => ∃ u, S.At A d u ∧ f u t) = f u := D.ext fun t => by
  refine ⟨fun ⟨u', h1, h2⟩ => ?_, fun h1 => ⟨u, h, h1⟩⟩
  have h3 : S.Eq u' u A := by have : d u' := h1.2 ▸ h1.1; rw [h.2] at this; exact this
  exact hf u' h1 h3 ▸ h2

theorem no_rep {A : Term} {d : Lab} {f : Term → D} (h : ¬ ∃ u, S.At A d u) : (fun t => ∃ u, S.At A d u ∧ f u t) = bot :=
  D.ext fun t => ⟨fun ⟨u, hu, _⟩ => h ⟨u, hu⟩, False.elim⟩

theorem R_bot {O : Ops} {x : D} {c : Lab} : R O bot x c = bot := R_prop fun _ h => h.elim

theorem lev_tok {θ : Nat → Nat} {k : Nat} {x : D} (h : lev θ k x = x) {m : Nat} : x (.lvl m) ↔ m = θ k := by
  have := congrFun h (.lvl m); exact Iff.of_eq this.symm

theorem lev_ok {θ : Nat → Nat} {x : D} (h : lev θ 0 x = x) : Sub x ok := fun t ht => by
  have := congrFun h t
  cases t <;> first | trivial | (rw [← this] at ht; exact ht.2.2 rfl)

variable (S I L v) in
/-- Equal values, coherent and kept by the retraction onto the type. -/
structure VP (e e' A : Term) (ρ : Nat → D) (σ σ' : Nat → Term) : Prop where
  eq : val S I L v e ρ σ = val S I L v e' ρ σ'
  ret : R S.ops (val S I L v A ρ σ) (val S I L v e ρ σ) (S.cls (A.subst σ) (e.subst σ)) = val S I L v e ρ σ
  coh : Coh (val S I L v e ρ σ)
  sp : Sp S I L v e ρ σ
  sp' : Sp S I L v e' ρ σ'

variable (S I L v) in
def V (Δ : Ctx) (e e' A : Term) : Prop := ∀ ⦃ρ σ σ'⦄, EnvOK S I L v Δ ρ σ σ' → VP S I L v e e' A ρ σ σ'

theorem V.left {e e' A : Term} (h : V S I L v Δ e e' A) : V S I L v Δ e e A := fun _ _ _ h1 =>
  have h2 := h h1; have h3 := h h1.refl_right; have h4 := h h1.refl_left; ⟨h2.eq.trans h3.eq.symm, h2.ret, h2.coh, h2.sp, h3.sp⟩

theorem cont_under {A t : Term} {X₀ : D} (d : Lab) : Cont fun X s => ∃ u, S.At (A.subst σ) d u ∧ val S I L v t (push (R S.ops X₀ X d) ρ) (push u σ) s :=
  cont_exists fun u => cont_and cont_const (val_cont (push_cont (cont_R cont_const cont_id) fun _ => cont_const))

/-- Only the label at the domain contributes to an application. -/
theorem app_label {A B : Term} {F X : D} {c : Lab} {b : Term} (hA : Coh (val S I L v A ρ σ)) (hF : R S.ops (val S I L v (.pi A B) ρ σ) F c = F) (hb : S.Eq b b (A.subst σ)) :
    (fun t => ∃ A₀, S.Eq b b A₀ ∧ app F X (S.cls A₀ b) t) = app F X (S.cls (A.subst σ) b) := by
  refine D.ext fun t => ⟨fun ⟨A₀, h3, bs, h4, h5⟩ => ?_, fun h3 => ⟨_, hb, h3⟩⟩
  have h6 := h5
  rw [← hF] at h6
  simp only [val] at h6
  rw [R_piC cont_under hA] at h6
  by_cases hd : ∃ u, S.At (A.subst σ) (S.cls A₀ b) u
  · obtain ⟨u, hu⟩ := hd
    have := Sys.At.of h3 hu
    refine ⟨bs, h4, ?_⟩
    rwa [Sys.cls_eq this, ← hu.2]
  · have h7 := h6.2
    dsimp only at h7
    rw [no_rep hd, R_bot] at h7
    exact h7.elim

theorem app_pi {A B : Term} {F X : D} {c d : Lab} (hA : Coh (val S I L v A ρ σ)) (hXc : Coh X) (hF : R S.ops (val S I L v (.pi A B) ρ σ) F c = F)
    (hX : R S.ops (val S I L v A ρ σ) X d = X) :
    R S.ops (fun t => ∃ u, S.At (A.subst σ) d u ∧ val S I L v B (push X ρ) (push u σ) t) (app F X d) (S.ops.ap (S.Pair (A.subst σ) (B.subst (up σ))) c d) = app F X d := by
  have h3 : app (R S.ops (val S I L v (.pi A B) ρ σ) F c) X d = R S.ops
      (fun t => ∃ u, S.At (A.subst σ) d u ∧ val S I L v B (push (R S.ops (val S I L v A ρ σ) (R S.ops (val S I L v A ρ σ) X d) d) ρ) (push u σ) t)
      (app F (R S.ops (val S I L v A ρ σ) X d) d) (S.ops.ap (S.Pair (A.subst σ) (B.subst (up σ))) c d) := by
    simp only [val]
    rw [R_piC cont_under hA]
    exact app_Lam hXc (cont_R ((cont_under _).comp (cont_R cont_const cont_id)) (cont_app cont_const (cont_R cont_const cont_id)))
  rwa [hF, hX, hX, eq_comm] at h3

/-- The arguments at the head of an instance. -/
theorem Sp.subst {t : Term} {τ : Nat → Term} (h : Sp S I L v t (fun i => val S I L v (τ i) ρ σ) fun i => (τ i).subst σ) (hτ : ∀ i, Sp S I L v (τ i) ρ σ) :
    Sp S I L v (t.subst τ) ρ σ := by
  induction t with
  | var i => exact hτ i
  | app f a ih _ => exact ⟨ih h.1, by rw [val_subst]; exact h.2⟩
  | _ => trivial

theorem Sp.inst {b a : Term} (h : Sp S I L v b (push (val S I L v a ρ σ) ρ) (push (a.subst σ) σ)) (ha : Sp S I L v a ρ σ) : Sp S I L v (b.inst a) ρ σ := by
  have e1 {α : Type} (g : Term → α) (ρ : Nat → α) (hg : ∀ i, g (.var i) = ρ i) : (fun i => g ((fun | 0 => a | i + 1 => .var i : Nat → Term) i)) = push (g a) ρ := by
    funext i; cases i <;> first | rfl | exact hg _
  rw [inst_eq]
  refine Sp.subst ?_ fun i => by cases i <;> first | exact ha | trivial
  have e2 := e1 (fun t => val S I L v t ρ σ) ρ fun _ => rfl
  have e3 := e1 (Term.subst σ) σ fun _ => rfl
  exact Eq.mpr (congr (congrArg (Sp S I L v b) e2) e3) h

theorem Sp.args {as : List Term} : ∀ {f : Term}, Sp S I L v (apps f as) ρ σ → Sp S I L v f ρ σ ∧ ∀ a ∈ as, Coh (val S I L v a ρ σ) := by
  induction as with
  | nil => exact fun h => ⟨h, nofun⟩
  | cons a as ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (f := .app f a) h
    exact ⟨h1.1, fun b hb => by cases hb with | head => exact h1.2 | tail _ hb => exact h2 b hb⟩

variable (hS : Closed E S)
include hS

theorem V.under {A : Term} {l : Level} (hA : J E n Δ A A (.sort l)) (iA : V S I L v Δ A A (.sort l)) (h : EnvOK S I L v Δ ρ σ σ') {u u' : Term}
    (hu : S.Eq u u (A.subst σ)) (hu' : S.Eq u' u' (A.subst σ)) (huu : S.Eq u u' (A.subst σ)) {x : D} (hc : Coh x)
    (hx : R S.ops (val S I L v A ρ σ) x (S.cls (A.subst σ) u) = x) : EnvOK S I L v (A :: Δ) (push x ρ) (push u σ) (push u' σ') :=
  h.snoc (h.1.snoc hu (S.conv hu' (hS.sub hA h.1)) huu) hc hx (iA h).eq ((Sys.cls_eq huu).trans (Sys.cls_conv (hS.sub hA h.1)))

/-- The value of a body at a retracted argument. -/
theorem V.at {A : Term} {l : Level} (hA : J E n Δ A A (.sort l)) (iA : V S I L v Δ A A (.sort l)) (h : EnvOK S I L v Δ ρ σ σ') {u : Term} {d : Lab}
    (hu : S.At (A.subst σ) d u) {z : D} (hz : Coh z) : EnvOK S I L v (A :: Δ) (push (R S.ops (val S I L v A ρ σ) z d) ρ) (push u σ) (push u σ') :=
  V.under hS hA iA h hu.1 hu.1 hu.1 (coh_R (iA h).coh hz) (by rw [← hu.2]; exact R_idem (iA h).coh hz)

theorem V.rep {A t T : Term} {l : Level} (hA : J E n Δ A A (.sort l)) (iA : V S I L v Δ A A (.sort l)) (it : V S I L v (A :: Δ) t t T)
    (h : EnvOK S I L v Δ ρ σ σ) {d : Lab} {u : Term} (hu : S.At (A.subst σ) d u) {x : D} (hc : Coh x) (hx : R S.ops (val S I L v A ρ σ) x d = x) :
    (fun s => ∃ u, S.At (A.subst σ) d u ∧ val S I L v t (push x ρ) (push u σ) s) = val S I L v t (push x ρ) (push u σ) :=
  rep_eq (f := fun u => val S I L v t (push x ρ) (push u σ)) hu fun u' hu' hh => (it (V.under hS hA iA h hu'.1 hu.1 hh hc (hu'.2 ▸ hx))).eq

theorem V.under_coh {A t T : Term} {l : Level} (hA : J E n Δ A A (.sort l)) (iA : V S I L v Δ A A (.sort l)) (it : V S I L v (A :: Δ) t t T)
    (h : EnvOK S I L v Δ ρ σ σ) {d : Lab} {z : D} (hz : Coh z) :
    Coh (fun s => ∃ u, S.At (A.subst σ) d u ∧ val S I L v t (push (R S.ops (val S I L v A ρ σ) z d) ρ) (push u σ) s) := by
  by_cases hd : ∃ u, S.At (A.subst σ) d u
  · obtain ⟨u, hu⟩ := hd
    rw [V.rep hS hA iA it h hu (coh_R (iA h).coh hz) (R_idem (iA h).coh hz)]
    exact (it (V.at hS hA iA h hu hz)).coh
  · rw [no_rep hd]; exact coh_bot

theorem V.app {f f' a a' A B : Term} {l l' : Level} (hA : J E n Δ A A (.sort l)) (hB : J E n (A :: Δ) B B (.sort l')) (hf : J E n Δ f f' (.pi A B)) (ha : J E n Δ a a' A)
    (iA : V S I L v Δ A A (.sort l)) (iB : V S I L v (A :: Δ) B B (.sort l')) (if' : V S I L v Δ f f' (.pi A B)) (ia : V S I L v Δ a a' A) :
    V S I L v Δ (.app f a) (.app f' a') (B.inst a) := by
  intro ρ σ σ' h
  have h1 := if' h; have h2 := ia h
  have ea := hS.sub ha h.1
  have ef := hS.sub hf h.1
  have ea1 : S.Eq (a.subst σ) (a.subst σ) (A.subst σ) := S.trans ea (S.symm ea)
  have ea2 : S.Eq (a'.subst σ') (a'.subst σ') (A.subst σ) := S.trans (S.symm ea) ea
  have ef1 : S.Eq (f.subst σ) (f.subst σ) ((pi A B).subst σ) := S.trans ef (S.symm ef)
  have hAc := (iA h).coh
  have hF' : R S.ops (val S I L v (.pi A B) ρ σ) (val S I L v f' ρ σ') (S.cls ((pi A B).subst σ) (f.subst σ)) = val S I L v f' ρ σ' := by rw [← h1.eq]; exact h1.ret
  have e1 : val S I L v (.app f a) ρ σ = Inj.app (val S I L v f ρ σ) (val S I L v a ρ σ) (S.cls (A.subst σ) (a.subst σ)) := app_label hAc h1.ret ea1
  have e2 : val S I L v (.app f' a') ρ σ' = Inj.app (val S I L v f' ρ σ') (val S I L v a' ρ σ') (S.cls (A.subst σ) (a'.subst σ')) := app_label hAc hF' ea2
  refine ⟨by rw [e1, e2, h1.eq, h2.eq, Sys.cls_eq ea], ?_, by rw [e1]; exact coh_app h1.coh h2.coh, ⟨h1.sp, h2.coh⟩, ⟨h1.sp', h2.eq ▸ h2.coh⟩⟩
  rw [e1, val_inst]
  have h3 := app_pi (d := S.cls (A.subst σ) (a.subst σ)) hAc h2.coh h1.ret h2.ret
  rw [V.rep hS hA iA iB h.refl_left ⟨ea1, rfl⟩ h2.coh h2.ret] at h3
  have h4 := Sys.ap_cls (hS.pair hA hA hB h.refl_left.1) ef1 ea1
  rw [show S.cls (.pi (A.subst σ) (B.subst (up σ))) (f.subst σ) = S.cls ((pi A B).subst σ) (f.subst σ) from rfl, ← inst_subst] at h4
  rwa [h4] at h3

omit hS in
theorem at_iff {A A' : Term} {l : Level} (sA : S.Eq (A.subst σ) (A'.subst σ') (.sort l)) {d : Lab} {u : Term} : S.At (A.subst σ) d u ↔ S.At (A'.subst σ') d u := by
  rw [Sys.At, Sys.At, Sys.cls_conv sA]
  exact and_congr_left fun _ => ⟨fun h => S.conv h sA, fun h => S.conv h (S.symm sA)⟩

theorem V.lam {A A' b b' B : Term} {l l' : Level} (hA : J E n Δ A A (.sort l)) (hAA : J E n Δ A A' (.sort l)) (hB : J E n (A :: Δ) B B (.sort l')) (hb : J E n (A :: Δ) b b B)
    (i0 : V S I L v Δ A A (.sort l)) (i1 : V S I L v Δ A A' (.sort l)) (iB : V S I L v (A :: Δ) B B (.sort l')) (ib : V S I L v (A :: Δ) b b' B) :
    V S I L v Δ (.lam A b) (.lam A' b') (.pi A B) := by
  intro ρ σ σ' h
  have eA := i1 h
  have sA := hS.sub hAA h.1
  have ib1 := ib.left
  refine ⟨?_, ?_, ?_, trivial, trivial⟩
  · simp only [val]
    refine Lam_congr fun z d hz => D.ext fun t => exists_congr fun u => ?_
    rw [← at_iff (A := A) sA, ← eA.eq]
    refine and_congr_right fun hu => ?_
    rw [(ib (V.at hS hA i0 h hu hz)).eq]
  · simp only [val]
    rw [R_piC cont_under eA.coh]
    refine Lam_congr fun z d hz => ?_
    have hx := coh_R (O := S.ops) (c := d) eA.coh hz
    rw [app_Lam hx (cont_under d), R_idem eA.coh hz]
    by_cases hd : ∃ u, S.At (A.subst σ) d u
    · obtain ⟨u, hu⟩ := hd
      rw [V.rep hS hA i0 iB h.refl_left hu hx (R_idem eA.coh hz), V.rep hS hA i0 ib1 h.refl_left hu hx (R_idem eA.coh hz)]
      have h1 := (ib1 (V.at hS hA i0 h.refl_left hu hz)).ret
      have h2 := hS.beta hA hB hb h.refl_left.1 hu.1
      have h3 : S.Eq ((Term.lam A b).subst σ) ((Term.lam A b).subst σ) (.pi (A.subst σ) (B.subst (up σ))) := hS.sub (.lam hA hA hB hb) h.refl_left.1
      have h4 := Sys.ap_cls (hS.pair hA hA hB h.refl_left.1) h3 hu.1
      rw [← hu.2, Sys.cls_eq h2] at h4
      have h5 {t : Term} : (t.subst (up σ)).inst u = t.subst (push u σ) := by rw [Inj.inst_up]; exact subst_congr fun i => by cases i <;> rfl
      rw [h5, h5] at h4
      rw [show S.cls ((pi A B).subst σ) ((Term.lam A b).subst σ) = S.cls (.pi (A.subst σ) (B.subst (up σ))) ((Term.lam A b).subst σ) from rfl, h4]
      exact h1
    · rw [no_rep hd, no_rep hd, R_bot]
  · exact coh_Lam (fun h => ((cont_under _).mono h)) fun z d hz => V.under_coh hS hA i0 ib1 h.refl_left hz

theorem V.pi {A A' B B' : Term} {l l' : Level} (hA : J E n Δ A A (.sort l)) (hAA : J E n Δ A A' (.sort l)) (hB : J E n (A :: Δ) B B' (.sort l'))
    (i0 : V S I L v Δ A A (.sort l)) (i1 : V S I L v Δ A A' (.sort l)) (iB : V S I L v (A :: Δ) B B' (.sort l')) :
    V S I L v Δ (.pi A B) (.pi A' B') (.sort (.imax l l')) := by
  intro ρ σ σ' h
  have eA := i1 h
  have sA := hS.sub hAA h.1
  have hge {z : D} (hz : Coh z) (d : Lab) : (fun t => ∃ u, S.At (A.subst σ) d u ∧ val S I L v B (push (R S.ops (val S I L v A ρ σ) z d) ρ) (push u σ) t) =
      fun t => ∃ u, S.At (A'.subst σ') d u ∧ val S I L v B' (push (R S.ops (val S I L v A' ρ σ') z d) ρ) (push u σ') t := by
    refine D.ext fun t => exists_congr fun u => ?_
    rw [← at_iff (A := A) sA, ← eA.eq]
    refine and_congr_right fun hu => ?_
    rw [(iB (V.at hS hA i0 h hu hz)).eq]
  have hP := hS.pair hA hAA hB h.1
  have hB' {z : D} (hz : Coh z) {d : Lab} {u : Term} (hu : S.At (A.subst σ) d u) := (iB (V.at hS hA i0 h.refl_left hu hz)).ret
  have hA' := eA.ret
  simp only [val, R_srtC] at hA' hB'
  have hθ (hv : S.lv = true) (k : Nat) : S.ops.θ k = k := by simp only [Sys.ops, Sys.θ, hv, ite_true]
  have hlv (k : Nat) : S.piLvl (val S I L v A ρ σ) (fun z d t => ∃ u, S.At (A.subst σ) d u ∧ val S I L v B (push (R S.ops (val S I L v A ρ σ) z d) ρ) (push u σ) t) k ↔
      k = S.ops.θ ((Level.imax l l').eval v) := by
    unfold Sys.piLvl
    split
    · rename_i hv
      rw [hθ hv]
      constructor
      · rintro ⟨i, j, h1, ⟨d, u, hu, h2⟩, rfl⟩
        rw [(lev_tok hA').1 h1, (lev_tok (hB' coh_bot hu)).1 h2, hθ hv, hθ hv]; rfl
      · rintro rfl
        obtain ⟨u, hu⟩ := S.inhab hv (A.subst σ)
        exact ⟨_, l'.eval v, (lev_tok hA').2 (hθ hv _).symm, ⟨_, u, ⟨hu, rfl⟩, (lev_tok (hB' coh_bot ⟨hu, rfl⟩)).2 (hθ hv _).symm⟩, rfl⟩
    · rename_i hv
      simp only [Sys.ops, Sys.θ, hv]; exact .rfl
  refine ⟨?_, ?_, ?_, trivial, trivial⟩
  · simp only [val]
    refine D.ext fun t => ?_
    cases t with
    | pi L =>
      show L = _ ↔ L = _
      rw [show S.Pair (A.subst σ) (B.subst (up σ)) = S.Pair (A'.subst σ') (B'.subst (up σ')) from
        funext fun X => funext fun Y => propext ⟨fun h => S.ptrans (S.psymm hP) h, fun h => S.ptrans hP h⟩]
    | dom t => show val S I L v A ρ σ t ↔ val S I L v A' ρ σ' t; rw [eA.eq]
    | cod bs d t => exact and_congr_right fun hz => iff_of_eq (congrFun (hge hz d) t)
    | lvl k =>
      simp only [piC]
      unfold Sys.piLvl
      split
      · refine exists_congr fun i => exists_congr fun j => and_congr (by rw [eA.eq]) (and_congr_left fun _ => exists_congr fun d => ?_)
        exact iff_of_eq (congrFun (hge coh_bot d) _)
      · exact .rfl
    | _ => exact .rfl
  · simp only [val, R_srtC]
    refine D.ext fun t => ?_
    cases t with
    | lvl k => exact (hlv k).symm
    | pi | dom => simp [lev, ok, head]
    | cod bs d t =>
      refine ⟨fun h => h.1, fun h => ⟨h, by simp [head], fun h0 => ?_⟩⟩
      obtain ⟨hz, u, hu, h1⟩ := h
      have hl : l'.eval v = 0 := by
        simp only [Level.eval] at h0
        split at h0
        · assumption
        · exact Nat.le_zero.1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq h0))
      have h2 := hB' hz hu
      rw [hl] at h2
      exact lev_ok h2 t h1
    | _ => simp [lev, piC]
  · simp only [val]
    refine coh_piC (fun h1 h2 => ((hlv _).1 h1).trans ((hlv _).1 h2).symm) eA.coh (fun h => (cont_under _).mono h) fun z d hz => ?_
    exact V.under_coh hS hA i0 iB.left h.refl_left hz

variable (hI : IOK E S I L v) (hE : ClosedEnv E)
include hI hE

theorem sound {e e' A : Term} (hJ : J E n Δ e e' A) : V S I L v Δ e e' A := by
  induction hJ with
  | var hA _ _ => exact fun _ _ _ h => ⟨rfl, h.ok _ _ hA, h.coh _ _ hA, trivial, trivial⟩
  | sort hl hl' he _ =>
    intro ρ σ σ' h
    have : ∀ l l' : Level, LevelsEquiv [l] [l'] → l.eval v = l'.eval v := fun l l' h => (List.cons.inj (h v)).1
    refine ⟨by simp only [val, this _ _ he], ?_, coh_srtC, trivial, trivial⟩
    simp only [val, R_srtC]
    refine D.ext fun t => ?_
    cases t <;> simp [lev, srtC, Level.eval, Sys.ops, head]
  | const hc hl h1 h2 h3 hf _ _ => exact fun _ _ _ h => ⟨hI.const_eq _ hc _ _ ⟨hl, h1, hf⟩ h2 h3, hI.const_ty _ hc _ ⟨hl, h1, hf⟩ _ _, hI.const_coh _ hc _ ⟨hl, h1, hf⟩, trivial, trivial⟩
  | app hA hB hf ha iA iB if' ia => exact V.app hS hA hB hf ha iA iB if' ia
  | lam hA hAA hB hb i0 i1 iB ib => exact V.lam hS hA hAA hB (.trans hb (.symm hB hb)) i0 i1 iB ib
  | pi hA hAA hB i0 i1 iB => exact V.pi hS hA hAA hB i0 i1 iB
  | @proj Γ p s s' ls Ps l l' hp hl hf h0 h1 h2 i0 i1 _ =>
    intro ρ σ σ' h
    have h3 := i1 h
    have h4 := hS.sub h1 h.1
    have h5 := h3.ret
    simp only [subst_apps, Term.subst] at h4 h5
    rw [val_apps] at h5
    have h6 := hI.proj _ hp _ (Ps.map fun P => (val S I L v P ρ σ, P.subst σ)) (val S I L v s ρ σ) (s.subst σ) ρ σ hl (all_apps.1 h0.levels.1).1 hf
    simp only [List.map_map, Function.comp_def] at h6
    refine ⟨by simp only [val, h3.eq], ?_, coh_fldC h3.coh, trivial, trivial⟩
    rw [at_subst hE hp, Projection.at, val_apps, List.map_append]
    refine h6 (hS.prj hp hl hf h0 h2 h.refl_left.1) (fun a ha => ?_) (S.trans h4 (S.symm h4)) h3.coh h5
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 ha
    exact (i0 h).sp.args.2 _ hP
  | @projP Γ p s s' ls Ps hp _ h0 h1 h2 _ i0 i1 i2 =>
    intro ρ σ σ' h
    have h3 := i1 h
    have hb : val S I L v s ρ σ = bot := by
      have a := (i0 h).ret; have b := h3.ret
      simp only [val, R_srtC, Level.eval] at a
      rwa [R_prop (lev_ok a), eq_comm] at b
    have hf : val S I L v (.proj p.typeName p.index s) ρ σ = bot := by show fldC p.index _ = _; rw [hb]; rfl
    have h4 : Sub (val S I L v (Projection.at p.pj ls Ps s) ρ σ) ok := by
      have h5' := hS.sub h1 h.refl_left.1
      have h5 := S.trans h5' (S.symm h5')
      have h6 := (i2 (V.under hS h0 i0 h.refl_left h5 h5 h5 h3.coh h3.ret)).ret
      rw [← over_instP (hE.prf _ hp.mem), val_inst]
      simp only [val, R_srtC, Level.eval] at h6
      exact lev_ok h6
    refine ⟨congrArg (fldC p.index) h3.eq, ?_, ?_, trivial, trivial⟩
    · rw [hf]; exact R_prop h4
    · rw [hf]; exact nofun
  | symm hA h0 i1 i2 =>
    intro ρ σ σ' h
    have h1 := i2 h; have h2 := i2 h.refl_left; have h3 := i2 h.refl_right
    exact ⟨h2.eq.symm.trans (h1.eq.trans h3.eq.symm), by rw [← h2.eq, ← Sys.cls_eq (hS.sub h0 h.refl_left.1)]; exact h2.ret, h2.eq ▸ h2.coh, h2.sp', h3.sp⟩
  | symmS h0 i2 =>
    intro ρ σ σ' h
    have h1 := i2 h; have h2 := i2 h.refl_left; have h3 := i2 h.refl_right
    exact ⟨h2.eq.symm.trans (h1.eq.trans h3.eq.symm), by rw [← h2.eq, ← Sys.cls_eq (hS.sub h0 h.refl_left.1)]; exact h2.ret, h2.eq ▸ h2.coh, h2.sp', h3.sp⟩
  | @sortc _ _ _ l l' h0 h1 hq i1 =>
    intro ρ σ σ' h
    have h2 := i1 h
    have e : S.cls ((Term.sort l').subst σ) = S.cls ((Term.sort l).subst σ) := funext fun a => funext fun u => propext
      ⟨fun h => hS.srt (l := l') (l' := l) h h0.levels.2.2 (fun v => (hq v).symm), fun h => hS.srt (l := l) (l' := l') h h1 hq⟩
    exact ⟨h2.eq, by rw [e]; simpa only [val, eval_of hq v] using h2.ret, h2.coh, h2.sp, h2.sp'⟩
  | trans _ _ i1 i2 => exact fun _ _ _ h => ⟨(i1 h.refl_left).eq.trans (i2 h).eq, (i1 h).ret, (i1 h).coh, (i1 h).sp, (i2 h).sp'⟩
  | conv _ hAB i1 i2 => exact fun _ _ _ h => ⟨(i1 h).eq, by rw [← (i2 h.refl_left).eq, ← Sys.cls_conv (hS.sub hAB h.refl_left.1)]; exact (i1 h).ret, (i1 h).coh, (i1 h).sp, (i1 h).sp'⟩
  | @beta Δ A b B a l l' hA hB hb ha iA iB ib ia =>
    intro ρ σ σ' h
    have il : V S I L v Δ (.lam A b) (.lam A b) (.pi A B) := fun _ _ _ h => V.lam hS hA hA hB hb iA iA iB ib h
    have ha1 := hS.sub ha h.refl_left.1
    have h1 := V.app hS hA hB (.lam hA hA hB hb) ha iA iB il ia h
    have h2 := ia h
    have h3 := ib (h.snoc (h.1.snoc ha1 (hS.sub ha h.refl_right.1) (hS.sub ha h.1)) h2.coh h2.ret (iA h).eq ((Sys.cls_eq (hS.sub ha h.1)).trans (Sys.cls_conv (hS.sub hA h.1))))
    refine ⟨?_, h1.ret, h1.coh, h1.sp, .inst (by rw [← h2.eq]; exact h3.sp') h2.sp'⟩
    refine Eq.trans (app_label (iA h).coh (il h).ret ha1) ?_
    simp only [val]
    rw [app_Lam h2.coh (cont_under _), h2.ret, V.rep hS hA iA ib h.refl_left ⟨ha1, rfl⟩ h2.coh h2.ret, val_inst, ← h2.eq]
    exact h3.eq
  | @eta Δ e A B l l' hA hB he iA iB ie =>
    intro ρ σ σ' h
    have h1 := ie h
    have hAc := (iA h).coh
    have h0 : val S I L v (.lam A (.app (e.shift 1 0) (.var 0))) ρ σ = val S I L v e ρ σ := by
      refine Eq.trans ?_ h1.ret
      simp only [val]
      rw [R_piC cont_under hAc]
      refine Lam_congr fun z d hz => ?_
      have hx := coh_R (O := S.ops) (c := d) hAc hz
      have hz : R S.ops (val S I L v A ρ σ) (R S.ops (val S I L v A ρ σ) z d) d = R S.ops (val S I L v A ρ σ) z d := R_idem hAc hz
      by_cases hd : ∃ u, S.At (A.subst σ) d u
      · obtain ⟨u, hu⟩ := hd
        rw [hz]
        refine Eq.trans ?_ (app_pi hAc hx h1.ret hz).symm
        refine D.ext fun t => ?_
        have key {u' : Term} (hu' : S.At (A.subst σ) d u') : (fun t => ∃ A₀, S.Eq u' u' A₀ ∧ app (val S I L v e ρ σ) (R S.ops (val S I L v A ρ σ) z d) (S.cls A₀ u') t) =
            app (val S I L v e ρ σ) (R S.ops (val S I L v A ρ σ) z d) d := by rw [app_label hAc h1.ret hu'.1, ← hu'.2]
        constructor
        · rintro ⟨u', hu', A₀, h2, h3⟩
          rw [val_shift1] at h3
          exact (congrFun (key hu') t).mp ⟨A₀, h2, h3⟩
        · intro h3
          obtain ⟨A₀, h2, h4⟩ := (congrFun (key hu) t).mpr h3
          exact ⟨u, hu, A₀, h2, by rw [val_shift1]; exact h4⟩
      · rw [no_rep hd, no_rep hd, R_bot]
    have h2 := hS.sub (.eta hA hB he) h.refl_left.1
    exact ⟨h0.trans h1.eq, by rw [h0, Sys.cls_eq h2]; exact h1.ret, h0 ▸ h1.coh, trivial, h1.sp'⟩
  | proofIrrel _ _ _ i1 i2 i3 =>
    intro ρ σ σ' h
    have h1 := (i1 h).ret; have h1' := (i1 h.refl_right).ret
    simp only [val, R_srtC, Level.eval] at h1 h1'
    have h2 := (i2 h).ret; have h3 := (i3 h.refl_right).ret
    rw [R_prop (lev_ok h1)] at h2
    rw [R_prop (lev_ok h1')] at h3
    exact ⟨h2.symm.trans h3, by rw [R_prop (lev_ok h1)]; exact h2, (i2 h).coh, (i2 h).sp, (i3 h).sp'⟩
  | zeta h0 h1 h2 _ _ i2 =>
    intro ρ σ σ' h
    have h3 := i2 h; have h4 := i2 h.refl_left
    have h5 {ρ : Nat → D} {σ : Nat → Term} {A e b : Term} : val S I L v (.letE A e b) ρ σ = val S I L v (b.inst e) ρ σ := val_inst.symm
    exact ⟨h5.trans h3.eq, by rw [h5, Sys.cls_eq (hS.sub (.zeta h0 h1 h2) h.refl_left.1)]; exact h4.ret, h5 ▸ h4.coh, trivial, h3.sp'⟩
  | @lit Γ l A h0 ih =>
    intro ρ σ σ' h
    have h1 := ih h
    have h2 : val S I L v (.lit l) ρ σ = val S I L v l.expand ρ σ := hI.lit _ ρ σ
    exact ⟨h2.trans h1.eq, by rw [h2, Sys.cls_eq (hS.sub (.lit h0) h.refl_left.1)]; exact h1.ret, h2 ▸ h1.coh, trivial, h1.sp'⟩
  | eqn hq hl hs hf _ _ i1 i2 => exact fun _ _ _ h => ⟨(hI.eqn _ hq _ hl hs hf _ _).trans (i2 h).eq, (i1 h).ret, (i1 h).coh, (i1 h).sp, (i2 h).sp'⟩
end
end Inj
