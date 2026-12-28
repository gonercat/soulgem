module

public import Soulgem.Rules.Scoped
public import Soulgem.Rules.Truth.Junk

/-! Scoping: a term declared over an environment uses only its constants and variables in scope, so its
value depends on nothing else. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model
open Inj TE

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
      ∀ i, i < k + 1 → push x ρ i = push x ρ' i := fun i hi => by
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

theorem locTele_iff {Δ : Tele} {k : Nat} : LocTele.{u} C n k Δ ↔
    ∀ i A, Δ[i]? = some A → Loc.{u} C n (k + i) A := by
  induction Δ generalizing k with
  | nil => exact ⟨fun _ _ _ h => (nomatch h), fun _ => trivial⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ⟨fun h i B hB => ?_, fun h => ⟨h 0 A rfl, fun i B hB => ?_⟩⟩
    · grind
    · rw [show k + 1 + i = k + (i + 1) by omega]; exact h (i + 1) B hB

theorem locTele_append {Δ Δ' : Tele} {k : Nat} : LocTele.{u} C n k (Δ ++ Δ') ↔
    LocTele.{u} C n k Δ ∧ LocTele.{u} C n (k + Δ.length) Δ' := by
  induction Δ generalizing k with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons A Δ ih =>
    refine (and_congr_right fun _ => ih).trans ?_
    rw [← and_assoc, Nat.add_assoc, Nat.add_comm 1]; exact .rfl

theorem exists_below : ∀ t : Term, ∃ k, t.Below k
  | .var i => ⟨i + 1, Nat.lt_succ_self i⟩
  | .sort _ | .const _ _ | .lit _ => ⟨0, trivial⟩
  | .app a b => let ⟨_, h⟩ := exists_below a; let ⟨_, h'⟩ := exists_below b; ⟨_, h.mono (Nat.le_max_left ..), h'.mono (Nat.le_max_right ..)⟩
  | .lam a b | .pi a b => let ⟨_, h⟩ := exists_below a; let ⟨_, h'⟩ := exists_below b; ⟨_, h.mono (Nat.le_max_left ..), h'.mono (Nat.le_succ_of_le (Nat.le_max_right ..))⟩
  | .letE a b c => let ⟨_, h⟩ := exists_below a; let ⟨_, h'⟩ := exists_below b; let ⟨_, h''⟩ := exists_below c
    ⟨_, h.mono (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)), h'.mono (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)), h''.mono (Nat.le_succ_of_le (Nat.le_max_right ..))⟩
  | .proj _ _ s => exists_below s

theorem loc_lit {l : Literal} (h : l.expand.All (locLeaf.{u} C n)) : (locLeaf.{u} C n).lit l := by
  refine ⟨fun M I I' hI => ?_, fun M I hI => ?_⟩
  · obtain ⟨k, hk⟩ := exists_below l.expand
    rw [val_lit (v := fun _ => 0) (ρ := fun _ => default), val_lit (I := I') (v := fun _ => 0) (ρ := fun _ => default)]
    exact val_loc hI (fun _ _ => rfl) (loc_iff.2 ⟨h, fun _ => hk⟩) fun _ _ => rfl
  · match l with
    | .nat 0 => exact hI _ h.1
    | .nat (_ + 1) | .str _ | .bytes _ => exact .ap (hI _ h.1.1)

/-! ### Typed terms are scoped -/

section
variable {S : Sig} (hC : ∀ c ∈ S.consts, C c.name c.univs) (hS : Inj.ClosedEnv S)
include hC hS

/-- What is typed over `S` uses only its constants and the variables of its context. -/
theorem loc_typed {Γ : Ctx} {e e' A : Term} (h : J S n Γ e e' A) : Loc.{u} C n Γ.length e ∧ Loc.{u} C n Γ.length e' ∧ Loc.{u} C n Γ.length A :=
  have h := h.in_ (Q := locLeaf.{u} C n) (b := True) {
    sort := fun h h' _ _ => ⟨h, h', h⟩
    const := fun hc hl h h' hq _ => ⟨⟨hl ▸ hC _ hc, h⟩, hq.len ▸ hl ▸ hC _ hc, h'⟩
    imax := fun h h' => ⟨h, h'⟩
    equiv := fun _ h _ => h
    proj := fun h => ⟨_, h.1⟩
    lit := loc_lit } fun _ => hS
  ⟨loc_iff.2 h.1, loc_iff.2 h.2.1, loc_iff.2 h.2.2⟩

theorem isTel_loc {Δ : Tele} : ∀ {Γ : Ctx}, IsTel S n Γ Δ → LocTele.{u} C n Γ.length Δ := by
  induction Δ with
  | nil => exact fun _ => trivial
  | cons A Δ ih => exact fun h => ⟨(loc_typed hC hS h.1.choose_spec).1, ih h.2⟩
end

def Names (E : Env) (c : Name) (m : Nat) : Prop := ∃ k ∈ E.consts, k.name = c ∧ k.univs = m

theorem Names.top [Bd] {E : Env} {𝓘 : Itps.{u}} (h : Models E 𝓘) (M : Model.{u}) (c : Name) (us : List Nat)
    (hc : Names E c us.length) : Top (𝓘 M c us) := by
  obtain ⟨k, hk, rfl, hu⟩ := hc
  exact h.top k hk M us hu.symm

theorem val_top {M : Model.{u}} {I : Itp M} {C : Name → Nat → Prop} (hI : ∀ c us, C c us.length → Top (I c us)) {n k : Nat} {v : Nat → Nat}
    {t : Term} (ht : Loc.{u} C n k t) {ρ : Nat → M.V} (hρ : ∀ i, i < k → Top (ρ i)) : Top (val I v t ρ) := by
  have up {k} {ρ : Nat → M.V} (hρ : ∀ i, i < k → Top (ρ i)) {x : M.V} (hx : Top x) : ∀ i, i < k + 1 → Top (push x ρ i) := fun i hi => by
    cases i with
    | zero => exact hx
    | succ i => exact hρ i (Nat.lt_of_succ_lt_succ hi)
  induction t generalizing k ρ with
  | var i => exact hρ i ht
  | sort l => exact top_code _
  | const c ls => exact hI c _ (by rw [List.length_map]; exact ht.1)
  | app f a ihf _ => exact (ihf ht.1 hρ).ap
  | lam A b _ _ => exact top_Lam _ _
  | pi A b _ _ => exact top_Pi _ _
  | letE A e b _ ihe ihb => exact ihb ht.2.2 (up hρ (ihe ht.2.1 hρ))
  | proj _ _ s ih => exact Raw.Top.ap (El_top (ih ht.2 hρ))
  | lit l => exact ht.2 M I fun c hc => hI c [] hc

end OwnTheory
