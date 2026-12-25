module

public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Theory.Blocks.Container
public import Soulgem.Theory.Blocks.Spined

/-! The forms of the fields of a block, as facts about raw terms. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {ℓ n m : Nat}

def ReadsArgs {k : Nat} (I : Interp ζ ℓ) (v : Val ζ ℓ n) (ts : List Tree) (xs : Fin k → Expr ζ ℓ n) : Prop :=
  List.Forall₂ (fun t x => go I v ([]) t = some x) ts (List.ofFn xs)

theorem ReadsArgs.append {k j : Nat} {I : Interp ζ ℓ} {v : Val ζ ℓ n} {ts us : List Tree} {xs : Fin k → Expr ζ ℓ n}
    {ys : Fin j → Expr ζ ℓ n} (h : ReadsArgs I v ts xs) (h' : ReadsArgs I v us ys) :
    ReadsArgs I v (ts ++ us) (Fin.append xs ys) := by
  unfold ReadsArgs at *
  rw [List.ofFn_fin_append]
  exact List.Forall₂.append h h'

theorem ReadsArgs.get {k : Nat} {I : Interp ζ ℓ} {v : Val ζ ℓ n} {ts : List Tree} {xs : Fin k → Expr ζ ℓ n}
    (h : ReadsArgs I v ts xs) (i : Fin k) : ∃ t, ts[i.val]? = some t ∧ t ∈ ts ∧ go I v ([]) t = some (xs i) := by
  have hi : i.val < ts.length := by rw [List.Forall₂.length_eq h]; simp
  have := List.Forall₂.get h hi (by simp)
  simp only [List.get_eq_getElem, List.getElem_ofFn] at this
  exact ⟨_, List.getElem?_eq_getElem hi, List.getElem_mem hi, this⟩

theorem ReadsArgs.apps {k : Nat} {I : Interp ζ ℓ} {v : Val ζ ℓ n} {ts : List Tree} {xs : Fin k → Expr ζ ℓ n}
    (h : ReadsArgs I v ts xs) {t : Tree} {f} (hf : go I v ([]) t = some f) :
    go I v ([]) (t.apps ts) = some (f.apps xs) := by
  rw [apps_go I _ _ hf h, appL_eq_apps f _ (List.length_ofFn)]
  congr 2
  funext i
  simp [toFn]

inductive ReadsForm (I : Interp ζ ι.nlevels) : {n : Nat} → Val ζ ι.nlevels n → RForm → Form ζ ι.nlevels ι.ar n → Prop
  | const {n : Nat} {v : Val ζ ι.nlevels n} : ReadsForm I v .const .const
  | pi {n : Nat} {v : Val ζ ι.nlevels n} {x φ A φ'} : go I v ([]) x.2 = some A →
    ReadsForm I (pushVal x.1 x.2 v) φ φ' → ReadsForm I v (.pi x φ) (.pi A φ')
  | recur {n : Nat} {v : Val ζ ι.nlevels n} (k : ι.Cls) {is} {is' : Fin (ι.ar k) → Expr ζ ι.nlevels n} :
    ReadsArgs I v is is' → ReadsForm I v (.recur (clsNo k) is) (.recur k is')

structure Meets (B : Blocks Φ) (D : Set Name) (L : Locals) (t u : Tree) : Prop where
  eq : EqF B t u
  typed : ∃ A, Typed B u A
  consts : u.consts Φ ⊆ D
  has : L.Has u

def RForm.Holds (B : Blocks Φ) (D : Set Name) (F : Nat → Nat → Option Tree) (opens : Nat → List Tree → Prop) :
    Locals → RForm → Tree → Prop
  | L, .const, t => ∃ e, Meets B D L t e ∧ L.Over RRole.Plain e
  | L, .pi x φ, t => ∃ b, Meets B D L t (.pi x.2 b) ∧ L.Over RRole.Plain x.2 ∧ L.Fresh x ∧ (x.1, x.2) ∉ b.atoms ∧
      φ.Holds B D F opens ((x, .plain) :: L) (b.inst (.atom x.1 x.2))
  | L, .recur k is, t => (∀ i ∈ is, L.Over RRole.Fixed i) ∧
      ((∃ x, (x, RRole.type k) ∈ L ∧ Meets B D L t ((Tree.atom x.1 x.2).apps is)) ∨
        ∃ g s C Ds, k = (g + 1, s) ∧ F g s = some C ∧ opens g Ds ∧ Meets B D L t (C.apps (Ds ++ is)))

structure Used (E : Env ζ) (I : Interp ζ ι.nlevels) (Ix : Inductive ζ ι) (F : Nat → Nat → Option Tree)
    (opens' : (g : Fin ι.ninsts) → IndArgs ζ ι.nlevels m (ι.insts g) → Prop) (v₀ : Val ζ ι.nlevels m) (L₀ : Locals)
    (g : Fin ι.ninsts) (Ds : List Tree) (a : IndArgs ζ ι.nlevels m (ι.insts g)) : Prop where
  head : a.head = (Ix.inst g).head
  levels : a.levels = (Ix.inst g).levels
  params : ReadsArgs I v₀ Ds a.params
  has : ∀ D ∈ Ds, L₀.Has D
  opens : opens' g a
  former : ∀ (s : Fin (ι.insts g).nsorts) C, F g.val s.val = some C → ∀ {n : Nat} (v : Val ζ ι.nlevels n),
    go I v ([]) C = some ((a.head.formerTerm E s){a.levels}).wkClosed

section

variable {B : Blocks Φ} {D : Set Name} {F : Nat → Nat → Option Tree} {opens : Nat → List Tree → Prop}
  {lv : Name → Level ι.nlevels} (hE : Builds B E pl) (hD : ∀ c ∈ D, (pl c).isSome)
include hE hD

omit hE in
theorem Meets.here {L : Locals} {t u : Tree} (h : Meets B D L t u) : Scope.Here Φ pl L u := ⟨fun c hc => hD c (h.consts hc), h.has⟩

theorem Meets.conv {Γ : Ctx ζ ι.nlevels 0 n} {v : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n}
    (h : Scope (interp B E pl lv) E Γ v L R) {t u : Tree} (hm : Meets B D L t u) (ht : Scope.Here Φ pl L t) {t'}
    (h1 : go (interp B E pl lv) v ([]) t = some t') : ∃ u', go (interp B E pl lv) v ([]) u = some u' ∧ Conv E Γ t' u' :=
  have ⟨_, hT⟩ := hm.typed
  h.eqf hE ht (hm.here hD) hm.eq hT h1

theorem RForm.Holds.sound {Ix : Inductive ζ ι} {opens' : (g : Fin ι.ninsts) → IndArgs ζ ι.nlevels m (ι.insts g) → Prop}
    {v₀ : Val ζ ι.nlevels m} {L₀ : Locals}
    (ho : ∀ (g : Fin ι.ninsts) Ds, opens g.val Ds → ∃ a, Used E (interp B E pl lv) Ix F opens' v₀ L₀ g Ds a)
    {φ : RForm} : ∀ {n : Nat} {hm : m ≤ n} {Γ : Ctx ζ ι.nlevels 0 n} {v : Val ζ ι.nlevels n} {L : Locals} {R : Roles ζ ι n}
      {t : Tree} {t' A : Expr ζ ι.nlevels n} {φ' : Form ζ ι.nlevels ι.ar n}, Scope (interp B E pl lv) E Γ v L R →
      (∀ D e, L₀.Has D → go (interp B E pl lv) v₀ ([]) D = some e →
        go (interp B E pl lv) v ([]) D = some (e.subst fun i => .var (i.castLE hm))) → (∀ y ∈ L₀, y ∈ L) →
      φ.Holds B D F opens L t → Scope.Here Φ pl L t → go (interp B E pl lv) v ([]) t = some t' → E[Γ] ⊢ t' : A →
      ReadsForm (interp B E pl lv) v φ φ' → HasForm E Ix opens' hm Γ R φ' t' := by
  induction φ with
  | const =>
    intro n hm Γ v L R t t' A φ' h _ _ hφ ht h1 hA hr
    cases hr
    obtain ⟨e, h2, h3⟩ := hφ
    obtain ⟨e', h4, h5⟩ := h2.conv hE hD h ht h1
    exact ⟨e', h5, h.plain h4 h3⟩
  | pi x φ ih =>
    intro n hm Γ v L R t t' A φ' h hv hL hφ ht h1 hA hr
    cases hr with
    | @pi _ _ _ _ X φ' h2 hr =>
    obtain ⟨b, h3, h7, h8, h9, h10⟩ := hφ
    obtain ⟨p', h11, h12⟩ := h3.conv hE hD h ht h1
    have hp := h3.here (pl := pl) hD
    simp only [go, h2, Option.bind_some, Option.map_eq_some_iff] at h11
    obtain ⟨b₁, h13, rfl⟩ := h11
    have hx : Scope.Here Φ pl L x.2 := ⟨fun c hc => hp.consts c (.inl hc), h7.has⟩
    obtain ⟨_, w, h17, h19, _⟩ := (h12 _ hA).right.forallE_ty_inv
    have hs : Scope (interp B E pl lv) E (Γ.snoc X) (pushVal x.1 x.2 v) ((x, .plain) :: L) R.snoc :=
      h.push h8 hx.atoms h2 ⟨_, h17⟩ (fun i r hi => Roles.snoc_cast R i ▸ (RRole.is_subst _).mpr hi) (by rw [Roles.snoc_last]; trivial)
    refine ⟨X, b₁, h12, .refl X, h.plain h2 h7, ih (A := .sort w) hs (fun D e hD he => ?_)
      (fun y hy => List.mem_cons_of_mem _ (hL y hy)) h10 ⟨fun c hc => ?_, fun y hy => ?_⟩
      ((go_open _ v h9).trans h13) ?_ hr⟩
    · have h20 := hv D e hD he
      have hDL : L.Has D := fun y hy => (hD y hy).imp fun _ h => ⟨hL _ h.1, trivial⟩
      rw [go_congr _ D _ _ ([]) (pushVal_eq v (Scope.fresh_atoms h8 hDL))]
      have := go_wk (interp B E pl lv) D v ([])
      rw [h20] at this
      refine this.trans (congrArg some ?_)
      rw [← Expr.subst_wk, Expr.subst_subst]
      rfl
    · rcases Tree.consts_instAt Φ _ b 0 hc with hc | hc
      · exact hp.consts c (.inr hc)
      · exact hx.consts c hc
    · rcases Tree.atoms_instAt _ b 0 hy with hy | hy | hy
      · exact (hp.atoms y (.inr hy)).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, trivial⟩
      · cases hy; exact ⟨_, List.mem_cons_self, trivial⟩
      · exact hx.atoms.cons _ y hy
    · exact h19
  | recur k is =>
    intro n hm Γ v L R t t' A φ' h hv hL hφ ht h1 hA hr
    cases hr with
    | @recur _ _ k _ is' hr =>
    obtain ⟨h2, h3⟩ := hφ
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨_, _, h4, h5⟩ := hr.get i
      exact h.fixed h5 (h2 _ h4)
    · rcases h3 with ⟨x, h4, h5⟩ | ⟨g, s, C, Ds, h4, h5, h6, h7⟩
      · obtain ⟨u', h8, h9⟩ := h5.conv hE hD h ht h1
        obtain ⟨i, h10, h11, _⟩ := h.sees x _ h4
        rw [hr.apps (t := .atom x.1 x.2) h10] at h8
        cases h8
        refine .inl ⟨i, ?_, h9⟩
        cases hR : R i with
        | type k' => rw [hR] at h11; rw [clsNo_inj h11]
        | _ => rw [hR] at h11; exact h11.elim
      · obtain ⟨_ | g', s'⟩ := k
        · simp [clsNo] at h4
        · simp only [clsNo, Prod.mk.injEq, Nat.add_right_cancel_iff] at h4
          obtain ⟨rfl, rfl⟩ := h4
          obtain ⟨a, hu⟩ := ho g' Ds h6
          obtain ⟨u', h8, h9⟩ := h7.conv hE hD h ht h1
          have hp : ReadsArgs (interp B E pl lv) v Ds (a.subst fun i => .var (i.castLE hm)).params := by
            refine List.forall₂_iff_get.mpr ⟨by simpa using List.Forall₂.length_eq hu.params, fun i h1 h2 => ?_⟩
            have h3 := List.Forall₂.get hu.params h1 (by simpa using h2)
            simp only [List.get_eq_getElem, List.getElem_ofFn] at h3 ⊢
            exact hv _ _ (hu.has _ (List.getElem_mem _)) h3
          rw [(hp.append hr).apps (hu.former s' C h5 v)] at h8
          cases h8
          exact .inr ⟨a, hu.head, hu.levels, fun T hT =>
            (h9 T hT).trans (Head.ind_of_apps hE.envWF h.wf (h9 T hT).right), hu.opens⟩

end

end Soulgem
