module

public import Soulgem.Rules.Scoped
public import Soulgem.Rules.Cost

/-! Typed equality. `J Γ e e' A`: `e` and `e'` are equal terms of type `A`; `e` has type `A` when `J Γ e e A`.
A signature carries a budget of universes `M` and the heights of its constants: a constant of height `k` is used at levels that fit `k` into `M`. -/

@[expose] public section

set_option autoImplicit false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits key eval_of equiv_of)

/-- The heights of constants, equations and projections. -/
structure Hts where
  c : Name → Nat
  q : Eqn → Nat → Prop
  p : Projection → Nat → Prop

/-- The constants, equations and projections that a derivation may use, their heights, and the budget. -/
structure Sig where
  consts : List Const
  eqns : List Eqn
  projections : List Projection
  prf : List ProofProjection
  H : Hts
  M : Nat

/-- The signature `E` with another budget. -/
def Sig.at (E : Sig) (M : Nat) : Sig := { E with M := M }

/-- The levels `ls` fit the equation or projection of a height in `h`. -/
def FitsIn (h : Nat → Prop) (M : Nat) (ls : List Level) : Prop := ∃ k, h k ∧ Fits k M ls

/-- The type of the projection `p` of `u`. -/
def Projection.at (p : Projection) (ls : List Level) (Ps : List Term) (u : Term) : Term := apps (p.type.instL ls) (Ps ++ [u])

/-- The type of the projection `p` of the innermost variable. -/
def Projection.over (p : Projection) (ls : List Level) (Ps : List Term) : Term := Projection.at p ls (Ps.map (·.shift 1 0)) (.var 0)

/-- A projection to a proof without its side conditions. -/
abbrev _root_.LeanRules.ProofProjection.pj (p : ProofProjection) : Projection := ⟨p.typeName, p.index, p.univs, p.type⟩

/-- `p` is a projection of the environment, over the parameters of its constant. -/
structure PrfOK (E : Sig) (p : ProofProjection) : Prop where
  mem : p ∈ E.prf
  lev : LScoped p.univs p.type ∧ LScoped p.univs p.family ∧ ∀ l ∈ p.proofs, l.Scoped p.univs
  con : ∃ c ∈ E.consts, c.name = p.typeName ∧ c.univs = p.univs ∧ ∃ Θ w, c.type = pis Θ (.sort w) ∧
    p.family = pis (Θ ++ [apps (.const p.typeName (Level.params p.univs)) (vars Θ.length 0)]) (.sort .zero)

theorem PrfOK.at {E : Sig} {M : Nat} {p : ProofProjection} (h : PrfOK E p) : PrfOK (E.at M) p := ⟨h.mem, h.lev, h.con⟩

/-- `p` may be used at the levels `ls`. -/
structure PUse (E : Sig) (p : ProofProjection) (ls : List Level) : Prop extends PrfOK E p where
  len : ls.length = p.univs
  fits : FitsIn (E.H.p p.pj) E.M ls
  zero : ∀ l ∈ p.proofs, (l.inst ls).AlwaysProp

/-- Typed equality within the budget. The type of a typed term is typed or a sort. -/
inductive J (E : Sig) (n : Nat) : Ctx → Term → Term → Term → Prop
  | var {Γ i A l} : Γ[i]? = some A → J E n Γ (A.shift (i + 1) 0) (A.shift (i + 1) 0) (.sort l) →
      J E n Γ (.var i) (.var i) (A.shift (i + 1) 0)
  | sort {Γ l l'} : l.Scoped n → l'.Scoped n → LevelsEquiv [l] [l'] → Within l E.M → J E n Γ (.sort l) (.sort l') (.sort (.succ l))
  | const {Γ c ls ls' l} : c ∈ E.consts → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → (∀ l ∈ ls', l.Scoped n) →
      LevelsEquiv ls ls' → Fits (E.H.c c.name) E.M ls → J E n Γ (c.type.instL ls) (c.type.instL ls') (.sort l) →
      J E n Γ (.const c.name ls) (.const c.name ls') (c.type.instL ls)
  | app {Γ f f' a a' A B l l'} : J E n Γ A A (.sort l) → J E n (A :: Γ) B B (.sort l') →
      J E n Γ f f' (.pi A B) → J E n Γ a a' A → J E n Γ (.app f a) (.app f' a') (B.inst a)
  | lam {Γ A A' b b' B l l'} : J E n Γ A A (.sort l) → J E n Γ A A' (.sort l) → J E n (A :: Γ) B B (.sort l') → J E n (A :: Γ) b b' B →
      J E n Γ (.lam A b) (.lam A' b') (.pi A B)
  | pi {Γ A A' B B' l l'} : J E n Γ A A (.sort l) → J E n Γ A A' (.sort l) → J E n (A :: Γ) B B' (.sort l') →
      J E n Γ (.pi A B) (.pi A' B') (.sort (.imax l l'))
  | proj {Γ p s s' ls Ps l l'} : p ∈ E.projections → ls.length = p.univs → FitsIn (E.H.p p) E.M ls → J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort l) →
      J E n Γ s s' (apps (.const p.typeName ls) Ps) →
      J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p ls Ps) (Projection.over p ls Ps) (.sort l') →
      J E n Γ (.proj p.typeName p.index s) (.proj p.typeName p.index s') (Projection.at p ls Ps s)
  | projP {Γ p s s' ls Ps} : PUse E p ls → J E n [] (p.type.instL ls) (p.type.instL ls) (p.family.instL ls) →
      J E n Γ (apps (.const p.typeName ls) Ps) (apps (.const p.typeName ls) Ps) (.sort .zero) →
      J E n Γ s s' (apps (.const p.typeName ls) Ps) →
      J E n (apps (.const p.typeName ls) Ps :: Γ) (Projection.over p.pj ls Ps) (Projection.over p.pj ls Ps) (.sort .zero) →
      J E n Γ (.proj p.typeName p.index s) (.proj p.typeName p.index s') (Projection.at p.pj ls Ps s)
  | symm {Γ e e' A l} : J E n Γ A A (.sort l) → J E n Γ e e' A → J E n Γ e' e A
  | symmS {Γ e e' l} : J E n Γ e e' (.sort l) → J E n Γ e' e (.sort l)
  | trans {Γ e e' e'' A} : J E n Γ e e' A → J E n Γ e' e'' A → J E n Γ e e'' A
  | conv {Γ e e' A B l} : J E n Γ e e' A → J E n Γ A B (.sort l) → J E n Γ e e' B
  | sortc {Γ e e' l l'} : J E n Γ e e' (.sort l) → l'.Scoped n → LevelsEquiv [l] [l'] → J E n Γ e e' (.sort l')
  | beta {Γ A b B a l l'} : J E n Γ A A (.sort l) → J E n (A :: Γ) B B (.sort l') → J E n (A :: Γ) b b B → J E n Γ a a A →
      J E n Γ (.app (.lam A b) a) (b.inst a) (B.inst a)
  | eta {Γ e A B l l'} : J E n Γ A A (.sort l) → J E n (A :: Γ) B B (.sort l') → J E n Γ e e (.pi A B) →
      J E n Γ (.lam A (.app (e.shift 1 0) (.var 0))) e (.pi A B)
  | proofIrrel {Γ p h h'} : J E n Γ p p (.sort .zero) → J E n Γ h h p → J E n Γ h' h' p → J E n Γ h h' p
  | zeta {Γ A e b B l} : J E n Γ A A (.sort l) → J E n Γ e e A → J E n Γ (b.inst e) (b.inst e) B → J E n Γ (.letE A e b) (b.inst e) B
  | lit {Γ l A} : J E n Γ l.expand l.expand A → J E n Γ (.lit l) l.expand A
  | eqn {Γ q ls A} : q ∈ E.eqns → ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → FitsIn (E.H.q q) E.M ls →
      J E n Γ (q.lhs.instL ls) (q.lhs.instL ls) A → J E n Γ (q.rhs.instL ls) (q.rhs.instL ls) A →
      J E n Γ (q.lhs.instL ls) (q.rhs.instL ls) A

/-! ### The levels in a derivation -/

/-- What the rules ask of a condition on leaves so that all typed terms meet it. -/
structure Kept (E : Sig) (n : Nat) (Q : Leaf) : Prop where
  sort {l l' : Level} : l.Scoped n → l'.Scoped n → LevelsEquiv [l] [l'] → Within l E.M → Q.sort l ∧ Q.sort l' ∧ Q.sort (.succ l)
  const {c : Const} {ls ls' : List Level} : c ∈ E.consts → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → (∀ l ∈ ls', l.Scoped n) → LevelsEquiv ls ls' →
    Fits (E.H.c c.name) E.M ls → Q.const c.name ls ∧ Q.const c.name ls'
  imax {l l' : Level} : Q.sort l → Q.sort l' → Q.sort (.imax l l')
  equiv {l l' : Level} : Q.sort l → l'.Scoped n → LevelsEquiv [l] [l'] → Q.sort l'
  proj {T : Name} {ls : List Level} {i : Nat} : Q.const T ls → Q.proj T i := by exact fun _ => trivial
  lit {l : Literal} : l.expand.All Q → Q.lit l := by exact fun _ => trivial

/-- The levels of a budget `M`. -/
def Ok (M n : Nat) (l : Level) : Prop := l.Scoped n ∧ Within l (M + 1)

/-- No term of the environment has free variables. -/
structure ClosedEnv (E : Sig) : Prop where
  const : ∀ c ∈ E.consts, ∀ ls σ, (c.type.instL ls).subst σ = c.type.instL ls
  eqn : ∀ q ∈ E.eqns, ∀ ls σ, (q.lhs.instL ls).subst σ = q.lhs.instL ls ∧ (q.rhs.instL ls).subst σ = q.rhs.instL ls
  proj : ∀ p ∈ E.projections, ∀ ls σ, (p.type.instL ls).subst σ = p.type.instL ls
  prf : ∀ p ∈ E.prf, ∀ ls σ, (p.pj.type.instL ls).subst σ = p.pj.type.instL ls

theorem ClosedEnv.at {E : Sig} (h : ClosedEnv E) {M : Nat} : ClosedEnv (E.at M) := ⟨h.1, h.2, h.3, h.4⟩

section
variable {E : Sig} {n : Nat}

variable (hE : ClosedEnv E)
include hE

omit hE in
theorem at_substP {p : Projection} (hp : ∀ ls σ, (p.type.instL ls).subst σ = p.type.instL ls) {ls : List Level} {Ps : List Term} {u : Term} {σ : Nat → Term} :
    (Projection.at p ls Ps u).subst σ = Projection.at p ls (Ps.map (·.subst σ)) (u.subst σ) := by
  simp only [Projection.at, subst_apps, List.map_append, List.map_cons, List.map_nil, hp]

omit hE in
theorem over_upP {p : Projection} (hp : ∀ ls σ, (p.type.instL ls).subst σ = p.type.instL ls) {ls : List Level} {Ps : List Term} {σ : Nat → Term} :
    (Projection.over p ls Ps).subst (up σ) = Projection.over p ls (Ps.map (·.subst σ)) := by
  simp only [Projection.over, at_substP hp, List.map_map]
  congr 1
  exact List.map_congr_left fun P _ => shift_up

omit hE in
theorem over_instP {p : Projection} (hp : ∀ ls σ, (p.type.instL ls).subst σ = p.type.instL ls) {ls : List Level} {Ps : List Term} {u : Term} :
    (Projection.over p ls Ps).inst u = Projection.at p ls Ps u := by
  rw [inst_eq, Projection.over, at_substP hp, List.map_map]
  congr 1
  exact (List.map_congr_left fun P _ => (by rw [Function.comp, ← inst_eq, shift_inst, id] : _ = id P)).trans (List.map_id _)

theorem at_subst {p : Projection} (hp : p ∈ E.projections) {ls : List Level} {Ps : List Term} {u : Term} {σ : Nat → Term} :
    (Projection.at p ls Ps u).subst σ = Projection.at p ls (Ps.map (·.subst σ)) (u.subst σ) := at_substP (hE.proj _ hp)

theorem over_up {p : Projection} (hp : p ∈ E.projections) {ls : List Level} {Ps : List Term} {σ : Nat → Term} :
    (Projection.over p ls Ps).subst (up σ) = Projection.over p ls (Ps.map (·.subst σ)) := over_upP (hE.proj _ hp)

theorem over_inst {p : Projection} (hp : p ∈ E.projections) {ls : List Level} {Ps : List Term} {u : Term} :
    (Projection.over p ls Ps).inst u = Projection.at p ls Ps u := over_instP (hE.proj _ hp)

omit hE in
theorem J.in_ {n : Nat} {Q : Leaf} {b : Prop} (K : Kept E n Q) (hE : b → ClosedEnv E) {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) :
    In Q b Γ.length e ∧ In Q b Γ.length e' ∧ In Q b Γ.length A := by
  induction h with
  | var h _ ih => have h := (List.getElem?_eq_some_iff.1 h).1; exact ⟨⟨trivial, fun _ => h⟩, ⟨trivial, fun _ => h⟩, ih.1⟩
  | sort h h' hq hd => have h := K.sort h h' hq hd; exact ⟨⟨h.1, fun _ => trivial⟩, ⟨h.2.1, fun _ => trivial⟩, h.2.2, fun _ => trivial⟩
  | const hc hl h h' hq hf _ ih => have h := K.const hc hl h h' hq hf; exact ⟨⟨h.1, fun _ => trivial⟩, ⟨h.2, fun _ => trivial⟩, ih.1⟩
  | app _ _ _ _ _ i2 i3 i4 => exact ⟨and_pair.2 ⟨i3.1, i4.1⟩, and_pair.2 ⟨i3.2.1, i4.2.1⟩, In.inst i2.1 i4.1⟩
  | lam _ _ _ _ i0 i1 i2 i3 => exact ⟨and_pair.2 ⟨i0.1, i3.1⟩, and_pair.2 ⟨i1.2.1, i3.2.1⟩, and_pair.2 ⟨i0.1, i2.1⟩⟩
  | pi _ _ _ i0 i1 i2 => exact ⟨and_pair.2 ⟨i0.1, i2.1⟩, and_pair.2 ⟨i1.2.1, i2.2.1⟩, K.imax i0.2.2.1 i2.2.2.1, fun _ => trivial⟩
  | proj hp _ _ _ _ _ i1 i2 i3 =>
    have h {i : Nat} := K.proj (i := i) (all_apps.1 i1.1.1).1
    exact ⟨⟨⟨h, i2.1.1⟩, i2.1.2⟩, ⟨⟨h, i2.2.1.1⟩, i2.2.1.2⟩, all_apps.2 ⟨(all_apps.1 i3.1.1).1, fun a ha => (List.mem_append.1 ha).elim ((all_apps.1 i2.2.2.1).2 _) fun h => List.mem_singleton.1 h ▸ i2.1.1⟩,
      fun x => over_inst (hE x) hp ▸ below_inst (i3.1.2 x) (i2.1.2 x)⟩
  | projP hp _ _ _ _ _ i1 i2 i3 =>
    have h {i : Nat} := K.proj (i := i) (all_apps.1 i1.1.1).1
    exact ⟨⟨⟨h, i2.1.1⟩, i2.1.2⟩, ⟨⟨h, i2.2.1.1⟩, i2.2.1.2⟩, all_apps.2 ⟨(all_apps.1 i3.1.1).1, fun a ha => (List.mem_append.1 ha).elim ((all_apps.1 i2.2.2.1).2 _) fun h => List.mem_singleton.1 h ▸ i2.1.1⟩,
      fun x => over_instP ((hE x).prf _ hp.mem) ▸ below_inst (i3.1.2 x) (i2.1.2 x)⟩
  | symm _ _ _ i2 | symmS _ i2 => exact ⟨i2.2.1, i2.1, i2.2.2⟩
  | trans _ _ i1 i2 => exact ⟨i1.1, i2.2.1, i1.2.2⟩
  | conv _ _ i1 i2 => exact ⟨i1.1, i1.2.1, i2.2.1⟩
  | sortc _ h hq i1 => exact ⟨i1.1, i1.2.1, K.equiv i1.2.2.1 h hq, fun _ => trivial⟩
  | beta _ _ _ _ i1 i2 i3 i4 => exact ⟨and_pair.2 ⟨and_pair.2 ⟨i1.1, i3.1⟩, i4.1⟩, In.inst i3.1 i4.1, In.inst i2.1 i4.1⟩
  | eta _ _ _ i1 i2 i3 =>
    exact ⟨and_pair.2 ⟨i1.1, and_pair.2 ⟨⟨i3.1.1.shift, fun x => (below_shift (Nat.zero_le _)).2 (i3.1.2 x)⟩, trivial, fun _ => Nat.succ_pos _⟩⟩, i3.1, and_pair.2 ⟨i1.1, i2.1⟩⟩
  | proofIrrel _ _ _ i1 i2 i3 => exact ⟨i2.1, i3.1, i1.1⟩
  | zeta _ _ _ _ i1 i2 => exact ⟨and_pair.2 ⟨i1.2.2, and_pair.2 ⟨i1.1, In.of_inst i2.1⟩⟩, i2.1, i2.2.2⟩
  | lit _ ih => exact ⟨⟨K.lit ih.1.1, fun _ => trivial⟩, ih.1, ih.2.2⟩
  | eqn _ _ _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1, i1.2.2⟩

omit hE in
theorem J.all {n : Nat} {Q : Leaf} (K : Kept E n Q) {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : e.All Q ∧ e'.All Q ∧ A.All Q :=
  have h := h.in_ (b := False) K nofun; ⟨h.1.1, h.2.1.1, h.2.2.1⟩

omit hE in
/-- A typed term has the variables of its context. -/
theorem J.free (hE : ClosedEnv E) {n : Nat} {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : Below Γ.length e ∧ Below Γ.length e' ∧ Below Γ.length A :=
  have h := h.in_ (Q := {}) (b := True) { sort := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩, const := fun _ _ _ _ _ _ => ⟨trivial, trivial⟩, imax := fun _ _ => trivial, equiv := fun _ _ _ => trivial } fun _ => hE
  ⟨h.1.2 trivial, h.2.1.2 trivial, h.2.2.2 trivial⟩

section
variable {n : Nat}

omit hE in
theorem J.levels {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : e.LScoped n ∧ e'.LScoped n ∧ A.LScoped n :=
  h.all (Q := .levels (·.Scoped n)) { sort := fun h h' _ _ => ⟨h, h', h⟩, const := fun _ _ h h' _ _ => ⟨h, h'⟩, imax := fun h h' => ⟨h, h'⟩, equiv := fun _ h _ => h }

omit hE in
/-- Every level in a derivation within `M` is at most `M + 1`. -/
theorem J.bounds {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : e.All (.levels (Ok E.M n)) ∧ e'.All (.levels (Ok E.M n)) ∧ A.All (.levels (Ok E.M n)) :=
  h.all (Q := .levels (Ok E.M n)) {
    sort := fun h h' hq hd => ⟨⟨h, hd.mono (Nat.le_succ _)⟩, ⟨h', (hd.equiv hq).mono (Nat.le_succ _)⟩, h, hd.succ⟩
    const := fun _ _ h h' hq hf => ⟨fun l hl => ⟨h l hl, hf.lvl hl⟩, fun l hl => ⟨h' l hl, (hf.equiv hq).lvl hl⟩⟩
    imax := fun h h' => ⟨⟨h.1, h'.1⟩, h.2.imax h'.2⟩
    equiv := fun h h' hq => ⟨h', h.2.equiv hq⟩ }

end

theorem J.subst_of {S : Ctx → Ctx → (Nat → Term) → Prop} (hty : ∀ {Γ Δ σ i A l}, S Γ Δ σ → Δ[i]? = some A →
      J E n Γ ((A.shift (i + 1) 0).subst σ) ((A.shift (i + 1) 0).subst σ) (.sort l) → J E n Γ (σ i) (σ i) ((A.shift (i + 1) 0).subst σ))
    (hup : ∀ {Γ Δ σ A l}, S Γ Δ σ → J E n Γ (A.subst σ) (A.subst σ) (.sort l) → S (A.subst σ :: Γ) (A :: Δ) (up σ))
    {Δ : Ctx} {e e' A : Term} (h : J E n Δ e e' A) : ∀ {Γ σ}, S Γ Δ σ → J E n Γ (e.subst σ) (e'.subst σ) (A.subst σ) := by
  induction h with
  | var h _ ih => intro Γ σ hs; exact hty hs h (ih hs)
  | sort h h' h2 h3 => exact fun _ => .sort h h' h2 h3
  | const hc hl h1 h2 h3 h4 _ ih =>
    intro Γ σ hs; have ih := ih hs
    rw [hE.const _ hc, hE.const _ hc] at ih; rw [hE.const _ hc]; exact .const hc hl h1 h2 h3 h4 ih
  | app _ _ _ _ i1 i2 i3 i4 => intro Γ σ hs; rw [inst_subst]; exact .app (i1 hs) (i2 (hup hs (i1 hs))) (i3 hs) (i4 hs)
  | lam _ _ _ _ i0 i1 i2 i3 =>
    intro Γ σ hs
    have hs' := hup hs (i0 hs)
    exact .lam (i0 hs) (i1 hs) (i2 hs') (i3 hs')
  | pi _ _ _ i0 i1 i2 => exact fun hs => .pi (i0 hs) (i1 hs) (i2 (hup hs (i0 hs)))
  | proj hp hl hf _ _ _ i1 i2 i3 =>
    intro Γ σ hs
    have i1 := i1 hs; have i2 := i2 hs; have i3 := i3 (hup hs i1)
    rw [over_up hE hp] at i3
    simp only [subst_apps, subst] at i1 i2 i3
    rw [at_subst hE hp]
    exact .proj hp hl hf i1 i2 i3
  | projP hp h5 _ _ _ _ i1 i2 i3 =>
    intro Γ σ hs
    have i1 := i1 hs; have i2 := i2 hs; have i3 := i3 (hup hs i1)
    rw [over_upP (hE.prf _ hp.mem)] at i3
    simp only [subst_apps, subst] at i1 i2 i3
    rw [at_substP (hE.prf _ hp.mem)]
    exact .projP hp h5 i1 i2 i3
  | symm _ _ i1 i2 => exact fun hs => .symm (i1 hs) (i2 hs)
  | symmS _ i2 => exact fun hs => .symmS (i2 hs)
  | trans _ _ i1 i2 => exact fun hs => .trans (i1 hs) (i2 hs)
  | conv _ _ i1 i2 => exact fun hs => .conv (i1 hs) (i2 hs)
  | sortc _ h hq i1 => exact fun hs => .sortc (i1 hs) h hq
  | beta _ _ _ _ i1 i2 i3 i4 =>
    intro Γ σ hs; rw [inst_subst, inst_subst]
    have hs' := hup hs (i1 hs)
    exact .beta (i1 hs) (i2 hs') (i3 hs') (i4 hs)
  | eta _ _ _ i1 i2 i3 =>
    intro Γ σ hs
    simp only [subst, shift_up, up]
    exact .eta (i1 hs) (i2 (hup hs (i1 hs))) (i3 hs)
  | proofIrrel _ _ _ i1 i2 i3 => exact fun hs => .proofIrrel (i1 hs) (i2 hs) (i3 hs)
  | zeta _ _ _ i0 i1 i2 =>
    intro Γ σ hs; have i2 := i2 hs; rw [inst_subst] at i2 ⊢; exact .zeta (i0 hs) (i1 hs) i2
  | lit _ ih => intro Γ σ hs; have ih := ih hs; rw [expand_subst] at ih ⊢; exact .lit ih
  | eqn hq hl hs hf _ _ i1 i2 =>
    intro Γ σ h; have i1 := i1 h; have i2 := i2 h
    rw [(hE.eqn _ hq _ _).1] at i1 ⊢; rw [(hE.eqn _ hq _ _).2] at i2 ⊢; exact .eqn hq hl hs hf i1 i2

omit hE in
theorem subst_up_shift {A : Term} {i : Nat} {σ : Nat → Term} : (A.shift (i + 1 + 1) 0).subst (up σ) = ((A.shift (i + 1) 0).subst σ).shift 1 0 := by
  rw [shift0_subst, shift0_subst, subst_shift]; rfl

def Ren (Γ Δ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i A, Δ[i]? = some A → ∃ j A', σ i = .var j ∧ Γ[j]? = some A' ∧ A'.shift (j + 1) 0 = (A.shift (i + 1) 0).subst σ

omit hE in
theorem Ren.up {Γ Δ : Ctx} {σ : Nat → Term} (h : Ren Γ Δ σ) {A : Term} : Ren (A.subst σ :: Γ) (A :: Δ) (up σ) := by
  intro i B hB
  cases i with
  | zero => cases hB; exact ⟨0, _, rfl, rfl, shift_up.symm⟩
  | succ i =>
    obtain ⟨j, A', h1, h2, h3⟩ := h i B hB
    refine ⟨j + 1, A', ?_, h2, ?_⟩
    · simp only [Term.up, h1, shift, Nat.not_lt_zero, ite_false]
    · rw [subst_up_shift, ← h3, shift_shift (Nat.le_refl _) (Nat.zero_le _)]

theorem J.ren {Γ Δ : Ctx} {e e' A : Term} (h : J E n Δ e e' A) {σ : Nat → Term} (hs : Ren Γ Δ σ) : J E n Γ (e.subst σ) (e'.subst σ) (A.subst σ) :=
  h.subst_of hE (S := Ren) (fun {_ _ _ i A _} hs hA hT => by
    obtain ⟨j, A', h1, h2, h3⟩ := hs i A hA
    rw [h1, ← h3]; rw [← h3] at hT; exact .var h2 hT) (fun hs _ => hs.up) hs

theorem J.weaken {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) {B : Term} : J E n (B :: Γ) (e.shift 1 0) (e'.shift 1 0) (A.shift 1 0) := by
  simp only [shift_eq_subst (m := 1)]
  refine h.ren hE fun i A hA => ⟨i + 1, A, rfl, hA, ?_⟩
  rw [← shift_eq_subst, shift_shift (Nat.le_refl _) (Nat.zero_le _)]

/-! ### Substitution -/

omit hE in
/-- Every type in the context is typed in the entries after it. -/
def CtxOK (E : Sig) (n : Nat) : Ctx → Prop
  | [] => True
  | A :: Γ => (∃ l, J E n Γ A A (.sort l)) ∧ CtxOK E n Γ

theorem CtxOK.get {Γ : Ctx} (h : CtxOK E n Γ) {i : Nat} {A : Term} (hA : Γ[i]? = some A) :
    ∃ l, J E n Γ (A.shift (i + 1) 0) (A.shift (i + 1) 0) (.sort l) := by
  induction Γ generalizing i with
  | nil => cases hA
  | cons C Γ ih =>
    cases i with
    | zero => cases hA; exact h.1.imp fun _ h => h.weaken hE
    | succ i =>
      obtain ⟨l, h1⟩ := ih h.2 hA
      have h2 := h1.weaken hE (B := C)
      rw [shift_shift (Nat.le_refl _) (Nat.zero_le _)] at h2
      exact ⟨l, h2⟩

omit hE in
/-- Two convertible lists of terms of the types of `Δ`. -/
structure SubEq (E : Sig) (n : Nat) (Γ Δ : Ctx) (σ σ' : Nat → Term) : Prop where
  ctx : CtxOK E n Γ
  left : ∀ i A, Δ[i]? = some A → J E n Γ (σ i) (σ i) ((A.shift (i + 1) 0).subst σ)
  right : ∀ i A, Δ[i]? = some A → J E n Γ (σ' i) (σ' i) ((A.shift (i + 1) 0).subst σ')
  eq : ∀ i A, Δ[i]? = some A → J E n Γ (σ i) (σ' i) ((A.shift (i + 1) 0).subst σ)

omit hE in
theorem SubEq.refl_left {Γ Δ : Ctx} {σ σ' : Nat → Term} (h : SubEq E n Γ Δ σ σ') : SubEq E n Γ Δ σ σ := ⟨h.1, h.2, h.2, h.2⟩
omit hE in
theorem SubEq.refl_right {Γ Δ : Ctx} {σ σ' : Nat → Term} (h : SubEq E n Γ Δ σ σ') : SubEq E n Γ Δ σ' σ' := ⟨h.1, h.3, h.3, h.3⟩

theorem SubEq.up {Γ Δ : Ctx} {σ σ' : Nat → Term} (h : SubEq E n Γ Δ σ σ') {A : Term} {l : Level}
    (hA : J E n Γ (A.subst σ) (A.subst σ) (.sort l)) (hA' : J E n Γ (A.subst σ) (A.subst σ') (.sort l)) :
    SubEq E n (A.subst σ :: Γ) (A :: Δ) (Term.up σ) (Term.up σ') := by
  have h0 : J E n (A.subst σ :: Γ) (.var 0) (.var 0) ((A.subst σ).shift 1 0) := .var (i := 0) (A := A.subst σ) rfl (hA.weaken hE)
  refine ⟨⟨⟨_, hA⟩, h.1⟩, fun i C hC => ?_, fun i C hC => ?_, fun i C hC => ?_⟩ <;> cases i with
  | zero => cases hC; rw [shift_up]; first | exact h0 | exact .conv h0 (hA'.weaken hE)
  | succ i => rw [subst_up_shift]; first | exact (h.left i C hC).weaken hE | exact (h.right i C hC).weaken hE | exact (h.eq i C hC).weaken hE

theorem J.subst {Γ Δ : Ctx} {σ : Nat → Term} (hs : SubEq E n Γ Δ σ σ) {e e' A : Term} (h : J E n Δ e e' A) :
    J E n Γ (e.subst σ) (e'.subst σ) (A.subst σ) :=
  h.subst_of hE (S := fun Γ Δ σ => SubEq E n Γ Δ σ σ) (fun hs hA _ => hs.left _ _ hA) (fun hs hA => hs.up hE hA hA) hs

theorem SubEq.id {Γ : Ctx} (h : CtxOK E n Γ) : SubEq E n Γ Γ .var .var := by
  have h1 : ∀ i A, Γ[i]? = some A → J E n Γ (.var i) (.var i) ((A.shift (i + 1) 0).subst .var) := fun i A hA => by
    obtain ⟨l, h2⟩ := h.get hE hA; rw [subst_var]; exact .var hA h2
  exact ⟨h, h1, h1, h1⟩

omit hE in
theorem inst_push {b a : Term} : b.inst a = b.subst (push a .var) := by
  rw [inst_eq]; exact subst_congr fun i => by cases i <;> rfl

omit hE in
theorem up_inst {b a : Term} {σ : Nat → Term} : (b.subst (Term.up σ)).inst a = b.subst (push a σ) := by
  rw [Inj.inst_up]; exact subst_congr fun i => by cases i <;> rfl

omit hE in
theorem SubEq.snoc {Γ Δ : Ctx} {σ σ' : Nat → Term} (h : SubEq E n Γ Δ σ σ') {A a a' : Term} (ha : J E n Γ a a (A.subst σ))
    (ha' : J E n Γ a' a' (A.subst σ')) (h2 : J E n Γ a a' (A.subst σ)) : SubEq E n Γ (A :: Δ) (push a σ) (push a' σ') := by
  have e {C : Term} {i : Nat} {σ : Nat → Term} {a : Term} : (C.shift (i + 1) 0).subst (push a σ) = (C.shift i 0).subst σ := by
    rw [shift0_subst, shift0_subst]; rfl
  refine ⟨h.1, fun i C hC => ?_, fun i C hC => ?_, fun i C hC => ?_⟩ <;> rw [e] <;> cases i with
  | zero => cases hC; rw [shift_zero]; assumption
  | succ i => first | exact h.left i C hC | exact h.right i C hC | exact h.eq i C hC

theorem J.inst {Γ : Ctx} {A a e e' T : Term} (hΓ : CtxOK E n Γ) (h : J E n (A :: Γ) e e' T) (ha : J E n Γ a a A) : J E n Γ (e.inst a) (e'.inst a) (T.inst a) := by
  rw [inst_push, inst_push, inst_push]
  exact h.subst hE ((SubEq.id hE hΓ).snoc (by rw [subst_var]; exact ha) (by rw [subst_var]; exact ha) (by rw [subst_var]; exact ha))

omit hE in
/-- What is known of a type. Within a fixed budget the largest sort has no type. -/
def Reg (E : Sig) (n : Nat) (Γ : Ctx) (A : Term) : Prop := (∃ l, J E n Γ A A (.sort l)) ∨ ∃ l, A = .sort l

omit hE in
/-- A type is typed when a term of it is an abstraction or function: it is no sort. -/
theorem Reg.ty {Γ : Ctx} {A : Term} (h : Reg E n Γ A) (h' : ∀ l, A ≠ .sort l) : ∃ l, J E n Γ A A (.sort l) := h.elim id fun ⟨l, e⟩ => (h' l e).elim

omit hE in
theorem J.symm' {Γ : Ctx} {e e' A : Term} (hA : Reg E n Γ A) (h : J E n Γ e e' A) : J E n Γ e' e A := by
  rcases hA with ⟨_, hA⟩ | ⟨_, rfl⟩
  · exact .symm hA h
  · exact .symmS h

/-- Types are typed or sorts, and both sides of an equation are typed. -/
theorem J.regular {Γ : Ctx} {e e' A : Term} (h : J E n Γ e e' A) : CtxOK E n Γ → Reg E n Γ A ∧ J E n Γ e e A ∧ J E n Γ e' e' A := by
  have two {Γ : Ctx} {e e' A : Term} (hA : Reg E n Γ A) (h : J E n Γ e e' A) : Reg E n Γ A ∧ J E n Γ e e A ∧ J E n Γ e' e' A :=
    ⟨hA, .trans h (h.symm' hA), .trans (h.symm' hA) h⟩
  induction h with
  | var h h1 _ => exact fun _ => two (.inl ⟨_, h1⟩) (.var h h1)
  | sort h h' h2 h3 => exact fun _ => two (.inr ⟨_, rfl⟩) (.sort h h' h2 h3)
  | const hc hl h1 h2 h3 h4 h5 _ => exact fun _ => two (.inl ⟨_, .trans h5 (.symmS h5)⟩) (.const hc hl h1 h2 h3 h4 h5)
  | app hA hB hf ha _ _ _ i4 => exact fun hΓ => two (.inl ⟨_, hB.inst hE hΓ (i4 hΓ).2.1⟩) (.app hA hB hf ha)
  | lam hA hAA hB hb _ _ _ _ => exact fun _ => two (.inl ⟨_, .pi hA hA hB⟩) (.lam hA hAA hB hb)
  | pi hA hAA hB _ _ _ => exact fun _ => two (.inr ⟨_, rfl⟩) (.pi hA hAA hB)
  | proj hp hl hf h1 h2 h3 _ i2 _ =>
    intro hΓ
    have := h3.inst hE hΓ (i2 hΓ).2.1
    rw [over_inst hE hp] at this
    exact two (.inl ⟨_, this⟩) (.proj hp hl hf h1 h2 h3)
  | projP hp h0 h1 h2 h3 _ _ i2 _ =>
    intro hΓ
    have := h3.inst hE hΓ (i2 hΓ).2.1
    rw [over_instP (hE.prf _ hp.mem)] at this
    exact two (.inl ⟨_, this⟩) (.projP hp h0 h1 h2 h3)
  | symm hA h _ _ => exact fun _ => two (.inl ⟨_, hA⟩) (.symm hA h)
  | symmS h _ => exact fun _ => two (.inr ⟨_, rfl⟩) (.symmS h)
  | trans h h' i1 _ => exact fun hΓ => two (i1 hΓ).1 (.trans h h')
  | conv h hA _ i2 => exact fun hΓ => two (.inl ⟨_, (i2 hΓ).2.2⟩) (.conv h hA)
  | sortc h h1 h2 _ => exact fun _ => two (.inr ⟨_, rfl⟩) (.sortc h h1 h2)
  | beta hA hB hb ha => exact fun hΓ => two (.inl ⟨_, hB.inst hE hΓ ha⟩) (.beta hA hB hb ha)
  | eta hA hB he => exact fun _ => two (.inl ⟨_, .pi hA hA hB⟩) (.eta hA hB he)
  | proofIrrel hp h1 h2 => exact fun _ => two (.inl ⟨_, hp⟩) (.proofIrrel hp h1 h2)
  | zeta h0 h1 h2 _ _ i2 => exact fun hΓ => two (i2 hΓ).1 (.zeta h0 h1 h2)
  | lit h ih => exact fun hΓ => two (ih hΓ).1 (.lit h)
  | eqn hq hl hs hf h1 h2 i1 _ => exact fun hΓ => two (i1 hΓ).1 (.eqn hq hl hs hf h1 h2)

/-- Substitution respects typed equality of the substituted terms, within the same budget. -/
theorem J.subst_eq {Δ : Ctx} {e e' A : Term} (h : J E n Δ e e' A) :
    ∀ {Γ : Ctx} {σ σ' : Nat → Term}, SubEq E n Γ Δ σ σ' → J E n Γ (e.subst σ) (e'.subst σ') (A.subst σ) := by
  induction h with
  | var hA _ _ => exact fun hs => hs.eq _ _ hA
  | sort h h' h2 h3 => exact fun _ => .sort h h' h2 h3
  | const hc hl h1 h2 h3 h4 h5 _ => exact fun hs => (J.const hc hl h1 h2 h3 h4 h5).subst hE hs.refl_left
  | app hA hB _ _ i1 i2 i3 i4 =>
    intro Γ σ σ' hs; rw [inst_subst]
    have h1 := hA.subst hE hs.refl_left
    exact .app h1 (hB.subst hE (hs.refl_left.up hE h1 h1)) (i3 hs) (i4 hs)
  | lam hA hAA hB _ i0 i1 _ i3 =>
    intro Γ σ σ' hs
    have h1 := hA.subst hE hs.refl_left
    exact .lam h1 (i1 hs) (hB.subst hE (hs.refl_left.up hE h1 h1)) (i3 (hs.up hE h1 (i0 hs)))
  | pi hA hAA hB i0 i1 i2 =>
    intro Γ σ σ' hs
    have h1 := hA.subst hE hs.refl_left
    exact .pi h1 (i1 hs) (i2 (hs.up hE h1 (i0 hs)))
  | proj hp hl hf h1 h2 h3 _ i2 _ =>
    intro Γ σ σ' hs
    have h1 := h1.subst hE hs.refl_left; have h2 := i2 hs; have h3 := h3.subst hE (hs.refl_left.up hE h1 h1)
    rw [over_up hE hp] at h3
    simp only [subst_apps, Term.subst] at h1 h2 h3
    rw [at_subst hE hp]
    exact .proj hp hl hf h1 h2 h3
  | projP hp h0 h1 h2 h3 _ _ i2 _ =>
    intro Γ σ σ' hs
    have h1 := h1.subst hE hs.refl_left; have h2 := i2 hs; have h3 := h3.subst hE (hs.refl_left.up hE h1 h1)
    rw [over_upP (hE.prf _ hp.mem)] at h3
    simp only [subst_apps, Term.subst] at h1 h2 h3
    rw [at_substP (hE.prf _ hp.mem)]
    exact .projP hp h0 h1 h2 h3
  | symm hA h i1 i2 =>
    intro Γ σ σ' hs
    have h1 := hA.subst hE hs.refl_left
    exact .trans (.trans (.symm h1 (h.subst hE hs.refl_left)) (i2 hs)) (.conv (.symm (hA.subst hE hs.refl_right) (h.subst hE hs.refl_right)) (.symmS (i1 hs)))
  | symmS h i2 => exact fun hs => .trans (.trans (.symmS (h.subst hE hs.refl_left)) (i2 hs)) (.symmS (h.subst hE hs.refl_right))
  | trans h _ _ i2 => exact fun hs => .trans (h.subst hE hs.refl_left) (i2 hs)
  | conv _ hA i1 _ => exact fun hs => .conv (i1 hs) (hA.subst hE hs.refl_left)
  | sortc _ h hq i1 => exact fun hs => .sortc (i1 hs) h hq
  | beta hA hB hb ha _ _ i3 i4 =>
    intro Γ σ σ' hs
    refine .trans ((J.beta hA hB hb ha).subst hE hs.refl_left) ?_
    have h1 := i3 (hs.snoc (ha.subst hE hs.refl_left) (ha.subst hE hs.refl_right) (i4 hs))
    rw [inst_subst, inst_subst, inst_subst, up_inst, up_inst, up_inst]; exact h1
  | eta hA hB he _ _ i3 => exact fun hs => .trans ((J.eta hA hB he).subst hE hs.refl_left) (i3 hs)
  | proofIrrel hp h1 h2 _ _ i2 => exact fun hs => .trans ((J.proofIrrel hp h1 h2).subst hE hs.refl_left) (i2 hs)
  | zeta h0 h1 h2 _ _ i2 => exact fun hs => .trans ((J.zeta h0 h1 h2).subst hE hs.refl_left) (i2 hs)
  | lit h ih => exact fun hs => .trans ((J.lit h).subst hE hs.refl_left) (ih hs)
  | eqn hq hl h0 hf h1 h2 _ i2 => exact fun hs => .trans ((J.eqn hq hl h0 hf h1 h2).subst hE hs.refl_left) (i2 hs)

theorem J.inst_congr {Γ : Ctx} {A a a' e e' T : Term} (hΓ : CtxOK E n Γ) (h : J E n (A :: Γ) e e' T) (ha : J E n Γ a a' A) : J E n Γ (e.inst a) (e'.inst a') (T.inst a) := by
  have h1 := ha.regular hE hΓ
  rw [inst_push, inst_push, inst_push]
  exact h.subst_eq hE ((SubEq.id hE hΓ).snoc (by rw [subst_var]; exact h1.2.1) (by rw [subst_var]; exact h1.2.2) (by rw [subst_var]; exact ha))

/-- A context entry is replaced by an equal one. -/
theorem J.ctx {Γ : Ctx} (hΓ : CtxOK E n Γ) {A A' e e' T : Term} {l : Level} (hA : J E n Γ A A' (.sort l)) (h : J E n (A :: Γ) e e' T) : J E n (A' :: Γ) e e' T := by
  obtain ⟨_, _, hA'⟩ := hA.regular hE hΓ
  have h1 : ∀ i C, (A :: Γ)[i]? = some C → J E n (A' :: Γ) (.var i) (.var i) ((C.shift (i + 1) 0).subst .var) := by
    intro i C hC
    rw [subst_var]
    cases i with
    | zero => cases hC; exact .conv (.var (i := 0) (A := A') rfl (hA'.weaken hE)) ((J.symmS hA).weaken hE)
    | succ i =>
      obtain ⟨_, h2⟩ := CtxOK.get hE (Γ := A' :: Γ) ⟨⟨_, hA'⟩, hΓ⟩ (i := i + 1) (A := C) hC
      exact .var (Γ := A' :: Γ) (i := i + 1) hC h2
  have := h.subst hE (σ := .var) ⟨(show CtxOK E n (A' :: Γ) from ⟨⟨_, hA'⟩, hΓ⟩), h1, h1, h1⟩
  rwa [subst_var, subst_var, subst_var] at this

/-- The parts of a typed function type and of a typed application are typed, and a typed sort is below the largest. -/
theorem parts {Δ : Ctx} {e e' T : Term} (h : J E n Δ e e' T) : ∀ {Γ : Ctx} {σ : Nat → Term}, SubEq E n Γ Δ σ σ →
    let P (t : Term) : Prop := (∀ A C, t = .pi A C → ∃ l l', J E n Γ A A (.sort l) ∧ J E n (A :: Γ) C C (.sort l')) ∧
      (∀ l, t = .sort l → l.Scoped n ∧ Within l E.M) ∧ ∀ f a, t = .app f a → ∃ A B, J E n Γ f f (.pi A B) ∧ J E n Γ a a A
    (∀ i A, Δ[i]? = some A → P (σ i)) → P (e.subst σ) ∧ P (e'.subst σ) := by
  induction h with
  | var hA _ _ => exact fun _ hP => ⟨hP _ _ hA, hP _ _ hA⟩
  | sort h h' hq hd => exact fun _ _ => ⟨⟨nofun, fun _ e => by cases e; exact ⟨h, hd⟩, nofun⟩, nofun, fun _ e => by cases e; exact ⟨h', hd.equiv hq⟩, nofun⟩
  | const | lam | proj | projP => exact fun _ _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun⟩
  | app _ _ hf ha =>
    intro Γ σ hs _ _
    have h1 := (hf.subst hE hs).regular hE hs.1; have h2 := (ha.subst hE hs).regular hE hs.1
    exact ⟨⟨nofun, nofun, fun _ _ e => by cases e; exact ⟨_, _, h1.2.1, h2.2.1⟩⟩, nofun, nofun, fun _ _ e => by cases e; exact ⟨_, _, h1.2.2, h2.2.2⟩⟩
  | pi hA hAA hB _ i1 i2 =>
    intro Γ σ hs _ _
    have h1 := hA.subst hE hs; have h2 := hB.subst hE (hs.up hE h1 h1); have h3 := hAA.subst hE hs
    obtain ⟨_, h4, h5⟩ := h2.regular hE (show CtxOK E n (_ :: Γ) from ⟨⟨_, h1⟩, hs.1⟩)
    refine ⟨⟨fun A C e => ?_, nofun, nofun⟩, fun A C e => ?_, nofun, nofun⟩ <;> cases e
    · exact ⟨_, _, h1, h4⟩
    · exact ⟨_, _, (h3.regular hE hs.1).2.2, J.ctx hE hs.1 h3 h5⟩
  | symm _ _ _ i2 => exact fun hs hP => (i2 hs hP).symm
  | symmS _ i2 => exact fun hs hP => (i2 hs hP).symm
  | trans _ _ i1 i2 => exact fun hs hP => ⟨(i1 hs hP).1, (i2 hs hP).2⟩
  | conv _ _ i1 _ => exact fun hs hP => i1 hs hP
  | sortc _ _ _ i1 => exact fun hs hP => i1 hs hP
  | beta hA hB hb ha _ _ i3 i4 =>
    intro Γ σ hs _ hP
    have h1 := ha.subst hE hs
    refine ⟨⟨nofun, nofun, fun _ _ e => by cases e; exact ⟨_, _, (J.lam hA hA hB hb).subst hE hs, h1⟩⟩, ?_⟩
    rw [inst_subst, up_inst]
    refine (i3 (hs.snoc h1 h1 h1) fun i A hA => ?_).1
    cases i with
    | zero => exact (i4 hs hP).1
    | succ i => exact hP i A hA
  | eta _ _ _ _ _ i3 => exact fun hs hP => ⟨⟨nofun, nofun, nofun⟩, (i3 hs hP).1⟩
  | proofIrrel _ _ _ _ i2 i3 => exact fun hs hP => ⟨(i2 hs hP).1, (i3 hs hP).1⟩
  | zeta _ _ _ _ _ i2 => exact fun hs hP => ⟨⟨nofun, nofun, nofun⟩, (i2 hs hP).1⟩
  | lit _ ih => exact fun hs hP => ⟨⟨nofun, nofun, nofun⟩, (ih hs hP).1⟩
  | eqn _ _ _ _ _ _ i1 i2 => exact fun hs hP => ⟨(i1 hs hP).1, (i2 hs hP).1⟩

theorem J.pi_inv {Γ : Ctx} (hΓ : CtxOK E n Γ) {A C e T : Term} (h : J E n Γ (.pi A C) e T) : ∃ l l', J E n Γ A A (.sort l) ∧ J E n (A :: Γ) C C (.sort l') := by
  have h1 := parts hE h (SubEq.id hE hΓ) fun _ _ _ => ⟨nofun, nofun, nofun⟩
  rw [subst_var] at h1
  exact h1.1.1 _ _ rfl

theorem J.sort_inv {Γ : Ctx} (hΓ : CtxOK E n Γ) {l : Level} {e T : Term} (h : J E n Γ (.sort l) e T) : l.Scoped n ∧ Within l E.M := by
  have h1 := parts hE h (SubEq.id hE hΓ) fun _ _ _ => ⟨nofun, nofun, nofun⟩
  exact h1.1.2.1 _ rfl

theorem J.app_inv {Γ : Ctx} (hΓ : CtxOK E n Γ) {f a T : Term} (h : J E n Γ (.app f a) (.app f a) T) :
    ∃ A B, J E n Γ f f (.pi A B) ∧ J E n Γ a a A := by
  have h1 := parts hE h (SubEq.id hE hΓ) fun _ _ _ => ⟨nofun, nofun, nofun⟩
  rw [subst_var] at h1
  exact h1.1.2.2 _ _ rfl

/-- Application without typing the function type. -/
theorem J.ap {Γ : Ctx} (hΓ : CtxOK E n Γ) {f f' a a' A B : Term} (hf : J E n Γ f f' (.pi A B)) (ha : J E n Γ a a' A) :
    J E n Γ (.app f a) (.app f' a') (B.inst a) := by
  obtain ⟨_, h⟩ := (hf.regular hE hΓ).1.ty nofun
  obtain ⟨_, _, h1, h2⟩ := J.pi_inv hE hΓ h
  exact .app h1 h2 hf ha
end
end Inj
