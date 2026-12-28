module

public import Soulgem.Rules.Scoped
public import Soulgem.Rules.Truth.Tele

/-! Scoping: a term declared over an environment uses only its constants and variables in scope, so its
value depends on nothing else. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

/-- `C c m`: the constant `c` with `m` level parameters may be used. -/
def AgreeOn {M : Model.{u}} (C : Name → Nat → Prop) (I I' : Itp M) : Prop := ∀ c m, C c m → I c = I' c

/-- Constants of `t` satisfy `C`, level parameters are below `n`, variables below `k`. -/
def Loc (C : Name → Nat → Prop) (n : Nat) : Nat → Term → Prop
  | k, .var i => i < k
  | _, .sort l => l.Scoped n
  | _, .const c ls => C c ls.length ∧ ∀ l ∈ ls, l.Scoped n
  | k, .app f a => Loc C n k f ∧ Loc C n k a
  | k, .lam A b | k, .pi A b => Loc C n k A ∧ Loc C n (k + 1) b
  | k, .letE A e b => Loc C n k A ∧ Loc C n k e ∧ Loc C n (k + 1) b
  | k, .proj T _ s => (∃ m, C T m) ∧ Loc C n k s
  | _, .lit l => (∀ (M : Model.{u}) (I I' : Itp M), AgreeOn C I I' → litVal I l = litVal I' l) ∧
    ∀ (M : Model.{u}) (I : Itp M), (∀ c, C c 0 → Top (I c [])) → Top (litVal I l)

variable {C : Name → Nat → Prop} {n : Nat}

theorem val_loc {M : Model.{u}} {I I' : Itp M} (hI : AgreeOn C I I') {v v' : Nat → Nat}
    (hv : ∀ i, i < n → v i = v' i) {t : Term} {k : Nat} (h : Loc.{u} C n k t) {ρ ρ' : Nat → M.V}
    (hρ : ∀ i, i < k → ρ i = ρ' i) : val I v t ρ = val I' v' t ρ' := by
  have up {k} {ρ ρ' : Nat → M.V} (hρ : ∀ i, i < k → ρ i = ρ' i) {x : M.V} :
      ∀ i, i < k + 1 → cons x ρ i = cons x ρ' i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact hρ i (Nat.lt_of_succ_lt_succ hi)
  induction t generalizing k ρ ρ' with
  | var i => exact hρ i h
  | sort l => simp only [val, Level.eval_congr h hv]
  | const c ls =>
    simp only [val, hI c _ h.1]
    exact congrArg _ (List.map_congr_left fun l hl => Level.eval_congr (h.2 l hl) hv)
  | app f a ihf iha => simp only [val, ihf h.1 hρ, iha h.2 hρ]
  | lam A b ihA ihb => exact Lam_congr (ihA h.1 hρ) fun x _ => ihb h.2 (up hρ)
  | pi A b ihA ihb => exact Pi_congr (ihA h.1 hρ) fun x _ => ihb h.2 (up hρ)
  | letE A e b _ ihe ihb => simp only [val, ihe h.2.1 hρ]; exact ihb h.2.2 (up hρ)
  | proj _ _ s ih => simp only [val, ih h.2 hρ]
  | lit l => exact h.1 M I I' hI

abbrev locLeaf (C : Name → Nat → Prop) (n : Nat) : Leaf where
  sort := (·.Scoped n)
  const c ls := C c ls.length ∧ ∀ l ∈ ls, l.Scoped n
  proj T _ := ∃ m, C T m
  lit l := (∀ (M : Model.{u}) (I I' : Itp M), AgreeOn C I I' → litVal I l = litVal I' l) ∧
    ∀ (M : Model.{u}) (I : Itp M), (∀ c, C c 0 → Top (I c [])) → Top (litVal I l)

theorem loc_iff {t : Term} : ∀ {k : Nat}, Loc.{u} C n k t ↔ t.In (locLeaf.{u} C n) True k := by
  induction t with
  | var => exact ⟨fun h => ⟨trivial, fun _ => h⟩, fun h => h.2 trivial⟩
  | sort | const | lit => exact ⟨fun h => ⟨h, fun _ => trivial⟩, And.left⟩
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 => exact (and_congr i1 i2).trans LeanRules.Term.and_pair.symm
  | letE _ _ _ i1 i2 i3 => exact (and_congr i1 ((and_congr i2 i3).trans LeanRules.Term.and_pair.symm)).trans LeanRules.Term.and_pair.symm
  | proj _ _ _ ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

theorem Loc.mono {C' : Name → Nat → Prop} (hC : ∀ c m, C c m → C' c m) {t : Term} {k k' : Nat} (hk : k ≤ k')
    (h : Loc.{u} C n k t) : Loc.{u} C' n k' t :=
  have h := loc_iff.1 h
  loc_iff.2 ⟨h.1.mono (hc := fun c _ h => ⟨hC c _ h.1, h.2⟩) (hp := fun _ _ h => h.imp fun _ => hC _ _)
    (hl := fun _ h => ⟨fun M I I' hI => h.1 M I I' fun c m hc => hI c m (hC c m hc), fun M I hI => h.2 M I fun c hc => hI c (hC c _ hc)⟩), fun x => (h.2 x).mono hk⟩

theorem loc_shift {t : Term} {k m c : Nat} (hc : c ≤ k) : Loc.{u} C n (k + m) (t.shift m c) ↔ Loc.{u} C n k t :=
  loc_iff.trans ((and_congr Term.all_shift (forall_congr' fun _ => Term.below_shift hc)).trans loc_iff.symm)

theorem loc_shift0 {t : Term} {k m : Nat} : Loc.{u} C n (k + m) (t.shift m 0) ↔ Loc.{u} C n k t := loc_shift (Nat.zero_le _)

theorem loc_subst {t : Term} {σ : Nat → Term} {k k' : Nat} (h : Loc.{u} C n k t)
    (hσ : ∀ i, i < k → Loc.{u} C n k' (σ i)) : Loc.{u} C n k' (t.subst σ) := by
  have h := loc_iff.1 h
  refine loc_iff.2 ⟨?_, fun x => Term.below_subst (h.2 x) fun i hi => (loc_iff.1 (hσ i hi)).2 x⟩
  rw [(h.2 trivial).congr (τ := fun i => if i < k then σ i else .var 0) fun i hi => (ite_eq_left hi).symm]
  refine h.1.subst fun i => ?_
  split <;> first | exact (loc_iff.1 (hσ i ‹_›)).1 | trivial

theorem loc_instL {t : Term} {ls : List Level} {m k : Nat} (h : Loc.{u} C n k t) (hl : ls.length = n)
    (hs : ∀ l ∈ ls, l.Scoped m) : Loc.{u} C m k (t.instL ls) :=
  have h := loc_iff.1 h
  loc_iff.2 ⟨Term.all_instL.2 (h.1.mono (fun _ h => Level.inst_scoped h hl hs) fun _ us h => ⟨by simpa using h.1, fun l h' => by
    obtain ⟨u, h1, rfl⟩ := List.mem_map.1 h'; exact Level.inst_scoped (h.2 u h1) hl hs⟩), fun x => Term.below_instL.2 (h.2 x)⟩

theorem loc_apps {f : Term} {as : List Term} {k : Nat} : Loc.{u} C n k (f.apps as) ↔
    Loc.{u} C n k f ∧ ∀ a ∈ as, Loc.{u} C n k a := by
  induction as generalizing f with
  | nil => exact ⟨fun h => ⟨h, fun _ h => by cases h⟩, fun h => h.1⟩
  | cons a as ih =>
    refine (ih (f := f.app a)).trans ?_
    simp only [Loc, List.mem_cons, forall_eq_or_imp, and_assoc]

def LocTele (C : Name → Nat → Prop) (n : Nat) : Nat → Tele → Prop
  | _, [] => True
  | k, A :: Δ => Loc.{u} C n k A ∧ LocTele C n (k + 1) Δ

theorem loc_pis {Δ : Tele} {b : Term} {k : Nat} : Loc.{u} C n k (b.pis Δ) ↔
    LocTele.{u} C n k Δ ∧ Loc.{u} C n (k + Δ.length) b := by
  induction Δ generalizing k with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, Nat.add_assoc, Nat.add_comm 1]; exact .rfl

theorem loc_lams {Δ : Tele} {b : Term} {k : Nat} : Loc.{u} C n k (b.lams Δ) ↔
    LocTele.{u} C n k Δ ∧ Loc.{u} C n (k + Δ.length) b := by
  induction Δ generalizing k with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, Nat.add_assoc, Nat.add_comm 1]; exact .rfl

theorem locTele_iff {Δ : Tele} {k : Nat} : LocTele.{u} C n k Δ ↔
    ∀ i A, Δ[i]? = some A → Loc.{u} C n (k + i) A := by
  induction Δ generalizing k with
  | nil => exact ⟨fun _ _ _ h => (nomatch h), fun _ => trivial⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ⟨fun h i B hB => ?_, fun h => ⟨h 0 A rfl, fun i B hB => ?_⟩⟩
    · cases i with
      | zero => cases hB; exact h.1
      | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact h.2 i B hB
    · rw [show k + 1 + i = k + (i + 1) by omega]; exact h (i + 1) B hB

theorem locTele_append {Δ Δ' : Tele} {k : Nat} : LocTele.{u} C n k (Δ ++ Δ') ↔
    LocTele.{u} C n k Δ ∧ LocTele.{u} C n (k + Δ.length) Δ' := by
  induction Δ generalizing k with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, Nat.add_assoc, Nat.add_comm 1]; exact .rfl

theorem loc_vars {a m k : Nat} (h : a + m ≤ k) : ∀ t ∈ vars a m, Loc.{u} C n k t := by
  intro t ht
  simp only [vars, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  exact show i + m < k by omega

theorem loc_lit {l : Literal} {k : Nat} (h : Loc.{u} C n k l.expand) : Loc.{u} C n k (.lit l) := by
  refine ⟨fun M I I' hI => ?_, fun M I hI => ?_⟩
  · rw [val_lit (v := fun _ => 0) (ρ := fun _ => default), val_lit (I := I') (v := fun _ => 0) (ρ := fun _ => default)]
    exact val_loc hI (fun _ _ => rfl) h fun _ _ => rfl
  · match l with
    | .nat 0 => exact hI _ h.1
    | .nat (_ + 1) | .str _ | .bytes _ => exact .ap (hI _ h.1.1)

/-! ### Judgements are scoped -/

def Names (E : Env) (c : Name) (m : Nat) : Prop := ∃ k ∈ E.consts, k.name = c ∧ k.univs = m

structure LocEnv (E : Env) : Prop where
  const : ∀ c ∈ E.consts, Loc.{u} (Names E) c.univs 0 c.type
  eqn : ∀ q ∈ E.eqns, Loc.{u} (Names E) q.univs 0 q.lhs ∧ Loc.{u} (Names E) q.univs 0 q.rhs
  proj : ∀ p ∈ E.projections, Loc.{u} (Names E) p.univs 0 p.type
  arity : ∀ p ∈ E.projections, Names E p.typeName p.univs
  proof : ∀ B, .induct B ∈ E → ∀ p ∈ B.proofProjections, Loc.{u} (Names E) p.univs 0 p.type ∧ Names E p.typeName p.univs
  declared : ∀ B, .proofProjs B ∈ E → .induct B ∈ E
  unique : ∀ c m m', Names E c m → Names E c m' → m = m'

theorem LocEnv.proofs {E : Env} (h : LocEnv.{u} E) {p : ProofProjection} (hp : p ∈ E.proofProjections) :
    Loc.{u} (Names E) p.univs 0 p.type ∧ Names E p.typeName p.univs := by
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
  cases d with
  | proofProjs B => exact h.proof B (h.declared B hd) p hp
  | _ => cases hp

/-- Entry `i` of the context is scoped in the entries after it. -/
def LocCtx (C : Name → Nat → Prop) (n : Nat) : Ctx → Prop
  | [] => True
  | A :: Γ => Loc.{u} C n Γ.length A ∧ LocCtx C n Γ

section
variable {E : Env} (h : LocEnv.{u} E)
include h

theorem LocEnv.leaves (n : Nat) : LeafEnv E n (locLeaf.{u} (Names E) n) True :=
  have at_ {ls : List Level} {t : Term} {m : Nat} (ht : Loc.{u} (Names E) m 0 t) (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) := loc_iff.1 (loc_instL ht hl hs)
  { sort := fun h => h
    imax := fun h h' => ⟨h, h'⟩
    const := fun hc _ hl hs => ⟨⟨⟨_, hc, rfl, hl.symm⟩, hs⟩, at_ (h.const _ hc) hl hs⟩
    eqn := fun hq _ hl hs => ⟨at_ (h.eqn _ hq).1 hl hs, at_ (h.eqn _ hq).2 hl hs⟩
    proj := fun hp _ hc => ⟨⟨_, hc.1⟩, at_ (h.proj _ hp) (h.unique _ _ _ hc.1 (h.arity _ hp)) hc.2⟩
    prf := fun hp _ hc => ⟨⟨_, hc.1⟩, at_ (h.proofs hp).1 (h.unique _ _ _ hc.1 (h.proofs hp).2) hc.2⟩
    lit := fun h => (loc_lit (loc_iff.2 h) :) }

omit h in
theorem LocCtx.inCtx {C : Name → Nat → Prop} : ∀ {Γ : Ctx}, LocCtx.{u} C n Γ → InCtx (locLeaf.{u} C n) True Γ
  | [], _ => ⟨nofun, fun _ => trivial⟩
  | _ :: _, h => InCtx.cons h.2.inCtx (loc_iff.1 h.1)

theorem hasType_loc {Γ : Ctx} {e A : Term} (he : HasType E n Γ e A) (hΓ : LocCtx.{u} (Names E) n Γ) :
    Loc.{u} (Names E) n Γ.length e ∧ Loc.{u} (Names E) n Γ.length A :=
  (hasType_in (h.leaves n) hΓ.inCtx he).imp loc_iff.2 loc_iff.2

theorem defEq_loc {Γ : Ctx} {e e' : Term} (he : DefEq E n Γ e e') (hΓ : LocCtx.{u} (Names E) n Γ) :
    Loc.{u} (Names E) n Γ.length e ∧ Loc.{u} (Names E) n Γ.length e' :=
  (defEq_in (h.leaves n) hΓ.inCtx he).imp loc_iff.2 loc_iff.2

theorem isTele_loc {Γ : Ctx} {Δ : Tele} (ht : IsTele E n Γ Δ) (hΓ : LocCtx.{u} (Names E) n Γ) :
    LocTele.{u} (Names E) n Γ.length Δ ∧ LocCtx.{u} (Names E) n (Δ.reverse ++ Γ) := by
  induction Δ generalizing Γ with
  | nil => exact ⟨trivial, hΓ⟩
  | cons A Δ ih =>
    obtain ⟨⟨l, hA⟩, ht⟩ := ht
    have h1 := (hasType_loc h hA hΓ).1
    obtain ⟨h2, h3⟩ := ih ht ⟨h1, hΓ⟩
    exact ⟨⟨h1, h2⟩, by rwa [List.reverse_cons, List.append_assoc]⟩
end

end OwnTheory
