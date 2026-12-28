module

public import Soulgem.Rules.Connect.Near

/-! Two blocks whose parts are near each other have recursors and rules near each other. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs

variable {X : Inj.Sig} {n : Nat}

/-- Equal up to the spelling of levels, the levels of the second in scope. -/
def Lev (n : Nat) (t u : Term) : Prop := t.EqUpToLevels u ∧ u.LScoped n

theorem Lev.shift {t u : Term} {m k : Nat} (h : Lev n t u) : Lev n (t.shift m k) (u.shift m k) := ⟨eqL_shift h.1, All.shift h.2⟩

theorem Lev.near {Γ : Ctx} {t u : Term} (h : Lev n t u) : Near X n Γ t u := .lev h.1 h.2
theorem Lev.refl {t : Term} (h : t.LScoped n) : Lev n t t := ⟨LeanRules.Term.eqUp_refl, h⟩
theorem _root_.LeanRules.Pts.tele {Δ Δ' : Tele} {m k : Nat} (h : Pts (Lev n) Δ Δ') : Pts (Lev n) (Tele.shift Δ m k) (Tele.shift Δ' m k) := h.mapIdx fun _ _ _ _ h => h.shift

/-! ### Telescopes -/

theorem tshift_snoc {Δ : Tele} {A : Term} {m : Nat} : Tele.shift (Δ ++ [A]) m 0 = Tele.shift Δ m 0 ++ [A.shift m Δ.length] := by
  simp [Tele.shift]

theorem Near.insert (K : Inj.ClosedEnv X) {Ξ Γ Θ : Ctx} {t u : Term} (h : Near X n Θ t u) : ∀ {Δ : Tele}, Θ = Δ.reverse ++ Γ →
    Near X n ((Tele.shift Δ Ξ.length 0).reverse ++ (Ξ ++ Γ)) (t.shift Ξ.length Δ.length) (u.shift Ξ.length Δ.length) := by
  induction h with
  | conv h => rintro Δ rfl; exact .conv (h.insert K)
  | lev h h' => exact fun _ => .lev (eqL_shift h) (All.shift h')
  | app _ _ h1 h2 => exact fun e => .app (h1 e) (h2 e)
  | @lam _ A _ _ _ _ _ h1 h2 =>
    intro Δ e
    have := h2 (Δ := Δ ++ [A]) (by simp [e])
    rw [tshift_snoc] at this
    exact .lam (h1 e) (by simpa using this)
  | @pi _ A _ _ _ _ _ h1 h2 =>
    intro Δ e
    have := h2 (Δ := Δ ++ [A]) (by simp [e])
    rw [tshift_snoc] at this
    exact .pi (h1 e) (by simpa using this)

/-- Telescopes with near entries. -/
def NTel (X : Inj.Sig) (n : Nat) (Γ : Ctx) (Δ Δ' : Tele) : Prop :=
  Δ.length = Δ'.length ∧ ∀ (i : Nat) A A', Δ[i]? = some A → Δ'[i]? = some A' → Near X n ((Δ.take i).reverse ++ Γ) A A'

theorem _root_.LeanRules.Pts.ntel {Γ : Ctx} {Δ Δ' : Tele} (h : Pts (Lev n) Δ Δ') : NTel X n Γ Δ Δ' := ⟨h.1, fun i A A' hA hA' => (h.2 i A A' hA hA').near⟩

theorem NTel.insert (K : Inj.ClosedEnv X) {Γ Ξ : Ctx} {Δ Δ' : Tele} (h : NTel X n Γ Δ Δ') : NTel X n (Ξ ++ Γ) (Tele.shift Δ Ξ.length 0) (Tele.shift Δ' Ξ.length 0) := by
  refine ⟨by simpa [Tele.shift] using h.1, fun i A A' hA hA' => ?_⟩
  simp only [Tele.shift, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hA'
  obtain ⟨A, hA, rfl⟩ := hA
  obtain ⟨A', hA', rfl⟩ := hA'
  have h1 := (h.2 i A A' hA hA').insert K (Ξ := Ξ) (Δ := Δ.take i) rfl
  have hi := (List.getElem?_eq_some_iff.1 hA).1
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at h1
  have e : Tele.shift (Δ.take i) Ξ.length 0 = (Tele.shift Δ Ξ.length 0).take i := by
    refine List.ext_getElem? fun j => ?_
    simp only [Tele.shift, List.getElem?_mapIdx, List.getElem?_take]
    split <;> simp
  rw [e] at h1
  rwa [Nat.zero_add]

/-- Function types over near telescopes, with one more binder. -/
theorem NTel.pis {Γ : Ctx} {Δ Δ' : Tele} (h : NTel X n Γ Δ Δ') {M t : Term} (hM : M.LScoped n) (ht : t.LScoped n) : Near X n Γ (pis (Δ ++ [M]) t) (pis (Δ' ++ [M]) t) := by
  have e (Δ : Tele) : LeanRules.Term.pis (Δ ++ [M]) t = LeanRules.Term.pis Δ (.pi M t) := List.foldr_append
  rw [e, e]
  exact near_pis h.1 h.2 (.pi (.refl hM) (.refl ht))

/-! ### The parts of a block -/

/-- Two readings `∀ γ, Fⱼ is` of one recursive field, after the fields `T` below the parameters `P`. -/
structure RecNear (X : Inj.Sig) (n : Nat) (P T : Tele) (x x' : Nat × Tele × Nat × List Term) : Prop where
  pos : x'.1 = x.1
  bound : x.1 ≤ T.length
  cls : x'.2.2.1 = x.2.2.1
  tele : x.2.1.length = x'.2.1.length ∧ ∀ (e : Nat) A A', x.2.1[e]? = some A → x'.2.1[e]? = some A' →
    Eqv X n ((T.take x.1 ++ x.2.1.take e).reverse ++ P.reverse) A A'
  args : Pts (Eqv X n ((T.take x.1 ++ x.2.1).reverse ++ P.reverse)) x.2.2.2 x'.2.2.2

structure CtorNear (X : Inj.Sig) (n : Nat) (B B' : Block) (C C' : LeanRules.Ctor) : Prop where
  name : C'.name = C.name
  types : Pts (Lev n) (B.types C) (B'.types C')
  indices : Pts (Lev n) C.indices C'.indices
  recs : Pts (RecNear X n B.params (B.types C)) C.recs C'.recs

structure FamNear (X : Inj.Sig) (n : Nat) (B B' : Block) (f f' : Family) : Prop where
  name : f'.name = f.name
  at_ : ∀ c, f'.at B' c = f.at B c
  lsc : ∀ c, (f.at B c).LScoped n
  indices : NTel X n B.params.reverse f.indices f'.indices
  ctors : Pts (CtorNear X n B B') f.ctors f'.ctors

structure BlockNear (X : Inj.Sig) (B B' : Block) : Prop where
  univs : B'.univs = B.univs
  large : B'.largeElim = B.largeElim
  params : B'.params = B.params
  lsc : ∀ A ∈ B.params, A.LScoped B.recUnivs
  names : B'.names = B.names
  fams : Pts (FamNear X B.recUnivs B B') B.fams B'.fams

/-- A term of a reading, moved below the hypotheses. -/
theorem eqv_move (K : Inj.ClosedEnv X) {T γ : Tele} {p e : Nat} {Γ Ξ : Ctx} {Ih : Tele} {A A' : Term} (hp : p ≤ T.length) (he : e ≤ γ.length)
    (h : Eqv X n ((T.take p ++ γ.take e).reverse ++ Γ) A A') :
    Eqv X n (((γ.mapIdx fun i A => Block.move Ξ.length T.length p Ih.length i A).take e).reverse ++ ((Tele.shift T Ξ.length 0 ++ Ih).reverse ++ (Ξ ++ Γ)))
      (Block.move Ξ.length T.length p Ih.length e A) (Block.move Ξ.length T.length p Ih.length e A') := by
  have h1 := h.insert K (Ξ := Ξ)
  have e1 : Tele.shift (T.take p ++ γ.take e) Ξ.length 0 = Tele.shift (T.take p) Ξ.length 0 ++ (γ.take e).mapIdx fun i A => A.shift Ξ.length (p + i) := by
    simp only [Tele.shift, List.mapIdx_append, List.length_take, Nat.min_eq_left hp, Nat.zero_add]
    congr 2; funext i A; rw [Nat.add_comm]
  have e2 : (T.take p ++ γ.take e).length = p + e := by simp [Nat.min_eq_left hp, Nat.min_eq_left he]
  rw [e1, e2, List.reverse_append, List.append_assoc] at h1
  have h2 := h1.insert K (Ξ := ((Tele.shift T Ξ.length 0).drop p ++ Ih).reverse)
  have e3 : (((Tele.shift T Ξ.length 0).drop p ++ Ih).reverse).length = T.length - p + Ih.length := by simp [Tele.shift, Nat.add_comm]
  have e4 : ((γ.take e).mapIdx fun i A => A.shift Ξ.length (p + i)).length = e := by simp [Nat.min_eq_left he]
  rw [e3, e4] at h2
  refine (congrArg (Eqv X n · _ _) ?_).mp h2
  congr 1
  · congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [Tele.shift, List.getElem?_mapIdx, List.getElem?_take, Option.map_map, Nat.zero_add]
    split <;> simp [Block.move, Function.comp_def]
  · have e5 : Tele.shift (T.take p) Ξ.length 0 = (Tele.shift T Ξ.length 0).take p := by
      refine List.ext_getElem? fun i => ?_
      simp only [Tele.shift, List.getElem?_mapIdx, List.getElem?_take]
      split <;> simp
    have e6 : (Tele.shift T Ξ.length 0).take p ++ ((Tele.shift T Ξ.length 0).drop p ++ Ih) = Tele.shift T Ξ.length 0 ++ Ih := by rw [← List.append_assoc, List.take_append_drop]
    rw [e5, ← List.append_assoc, ← List.reverse_append, e6]

section
variable {B B' : Block} (N : BlockNear X B B')
include N

theorem BlockNear.nfams : B'.fams.length = B.fams.length := N.fams.1.symm

theorem level_near : B'.motiveLevel = B.motiveLevel ∧ B.motiveLevel.Scoped B.recUnivs ∧ B'.recUnivs = B.recUnivs ∧ B'.recLevels = B.recLevels ∧ (∀ l ∈ B.recLevels, l.Scoped B.recUnivs) := by
  have h : ∀ l ∈ Level.params B.univs, l.Scoped B.recUnivs := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hi
    show i < B.recUnivs
    unfold Block.recUnivs; split <;> omega
  refine ⟨by simp [Block.motiveLevel, N.large, N.univs], ?_, by simp [Block.recUnivs, N.large, N.univs], by simp [Block.recLevels, N.large, N.univs], ?_⟩
  · unfold Block.motiveLevel Block.recUnivs; split
    · exact Nat.lt_succ_self _
    · trivial
  · unfold Block.recLevels; split
    · next h' =>
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · simp [Block.recUnivs, h', Level.Scoped]
      · exact h l hl
    · exact h

theorem recName_near (j : Nat) : B'.recName j = B.recName j := by
  have h1 : B'.own.length = B.own.length := by simpa [Block.names] using congrArg List.length N.names
  have h2 := congrArg (fun l => l[j]?) N.names
  simp only [Block.names, List.getElem?_map] at h2
  unfold Block.recName
  cases h3 : B.own[j]? with
  | none =>
    rw [h3] at h2
    have h4 : B'.own[j]? = none := by simpa using h2
    rw [h4]; simp only [N.names, h1]
  | some f =>
    rw [h3] at h2
    obtain ⟨f', h4, h5⟩ := Option.map_eq_some_iff.1 h2
    rw [h4]; simp only [h5]

theorem lscoped_vars {k m : Nat} : ∀ t ∈ vars k m, t.LScoped n := fun a ha => by
  simp only [vars, List.mem_map] at ha; obtain ⟨i, -, rfl⟩ := ha; trivial

theorem motives_near (K : Inj.ClosedEnv X) : NTel X B.recUnivs B.params.reverse B.motives B'.motives := by
  obtain ⟨h1, h2, -⟩ := level_near N
  refine ⟨by simp [Block.motives, N.nfams], fun j A A' hA hA' => ?_⟩
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  simp only [Block.motives, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hA'
  obtain ⟨f, hf, rfl⟩ := hA
  obtain ⟨f', hf', rfl⟩ := hA'
  have F := N.fams.2 j f f' hf hf'
  have h3 := F.indices.insert K (Ξ := (B.motives.take j).reverse)
  rw [show (B.motives.take j).reverse.length = j by simp; omega] at h3
  simp only [F.at_, F.name, h1, ← F.indices.1]
  exact h3.pis (all_apps.2 ⟨All.shift (F.lsc _), lscoped_vars N⟩) h2

theorem ctors_near : Pts (fun (x x' : Nat × Family × LeanRules.Ctor) => x'.1 = x.1 ∧ B.fams[x.1]? = some x.2.1 ∧ (∃ i : Nat, x.2.1.ctors[i]? = some x.2.2 ∧ x'.2.1.ctors[i]? = some x'.2.2) ∧ FamNear X B.recUnivs B B' x.2.1 x'.2.1 ∧ CtorNear X B.recUnivs B B' x.2.2 x'.2.2) B.allCtors B'.allCtors := by
  have key : ∀ {fs fs' : List Family} {m : Nat}, Pts (FamNear X B.recUnivs B B') fs fs' → (∀ (i : Nat) f, fs[i]? = some f → B.fams[m + i]? = some f) →
      Pts (fun (x x' : Nat × Family × LeanRules.Ctor) => x'.1 = x.1 ∧ B.fams[x.1]? = some x.2.1 ∧ (∃ i : Nat, x.2.1.ctors[i]? = some x.2.2 ∧ x'.2.1.ctors[i]? = some x'.2.2) ∧ FamNear X B.recUnivs B B' x.2.1 x'.2.1 ∧ CtorNear X B.recUnivs B B' x.2.2 x'.2.2)
        ((fs.zipIdx m).flatMap fun (f, j) => f.ctors.map fun c => (j, f, c)) ((fs'.zipIdx m).flatMap fun (f, j) => f.ctors.map fun c => (j, f, c)) := by
    intro fs
    induction fs with
    | nil => intro fs' m h _; cases fs' with
      | nil => exact .nil
      | cons => cases h.1
    | cons f fs ih =>
      intro fs' m h h'
      cases fs' with
      | nil => cases h.1
      | cons f' fs' =>
        have F := h.2 0 f f' rfl rfl
        simp only [List.zipIdx_cons, List.flatMap_cons]
        refine .append ⟨by simpa using F.ctors.1, fun i x x' hx hx' => ?_⟩ (ih ⟨Nat.succ.inj h.1, fun i a a' ha ha' => h.2 (i + 1) a a' ha ha'⟩ fun i g hg => by
          rw [Nat.add_assoc, Nat.add_comm 1]; exact h' (i + 1) g hg)
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hx'
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨c', hc', rfl⟩ := hx'
        exact ⟨rfl, h' 0 f rfl, ⟨i, hc, hc'⟩, F, F.ctors.2 i c c' hc hc'⟩
  exact key N.fams fun i f h => by rwa [Nat.zero_add]

/-- The hypotheses of one recursive field, for binders `d`. -/
theorem ihs_near (K : Inj.ClosedEnv X) {T : Tele} {x x' : Nat × Tele × Nat × List Term} (h : RecNear X B.recUnivs B.params T x x') {Ξ : Ctx} {Ih : Tele} {f f' : Term} {last : List Term}
    (hf : Lev B.recUnivs f f') (hl : ∀ t ∈ last, t.LScoped B.recUnivs) {pre : List Term} (hpre : ∀ t ∈ pre, t.LScoped B.recUnivs) {Γ : Ctx}
    (hΓ : Γ = (Tele.shift T Ξ.length 0 ++ Ih).reverse ++ (Ξ ++ B.params.reverse)) :
    let mv (e : Nat) := Block.move Ξ.length T.length x.1 Ih.length e
    (x.2.1.mapIdx mv).length = (x'.2.1.mapIdx mv).length ∧ (∀ (i : Nat) A A', (x.2.1.mapIdx mv)[i]? = some A → (x'.2.1.mapIdx mv)[i]? = some A' →
      Near X B.recUnivs (((x.2.1.mapIdx mv).take i).reverse ++ Γ) A A') ∧
    Near X B.recUnivs ((x.2.1.mapIdx mv).reverse ++ Γ) (apps f (pre ++ (x.2.2.2.map (mv x.2.1.length) ++ last))) (apps f' (pre ++ (x'.2.2.2.map (mv x.2.1.length) ++ last))) := by
  subst hΓ
  refine ⟨by simpa using h.tele.1, fun i A A' hA hA' => ?_, near_apps hf.near ?_⟩
  · simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hA'
    obtain ⟨A₀, h1, rfl⟩ := hA
    obtain ⟨A₁, h2, rfl⟩ := hA'
    exact .conv (eqv_move K h.bound (Nat.le_of_lt (List.getElem?_eq_some_iff.1 h1).1) (h.tele.2 i A₀ A₁ h1 h2))
  · refine .append (.refl fun t ht => .refl (hpre t ht)) (.append (h.args.map fun a a' h2 => .conv ?_) (.refl fun t ht => .refl (hl t ht)))
    have := eqv_move K (Ξ := Ξ) (Ih := Ih) (γ := x.2.1) h.bound (Nat.le_refl _) (by rwa [List.take_length])
    rwa [List.take_of_length_le (by simp)] at this

theorem minor_near (K : Inj.ClosedEnv X) {q j : Nat} {f f' : Family} {C C' : LeanRules.Ctor} (F : FamNear X B.recUnivs B B' f f') (hC : CtorNear X B.recUnivs B B' C C') {Ξ : Ctx}
    (hΞ : Ξ.length = B.fams.length + q) : Near X B.recUnivs (Ξ ++ B.params.reverse) (B.minor q j f C) (B'.minor q j f' C') := by
  have hK : C.fields.length = (B.types C).length := by simp [Block.types]
  have hK' : C'.fields.length = (B.types C).length := by rw [hC.types.1]; simp [Block.types]
  simp only [Block.minor, N.nfams, ← hC.recs.1, ← hΞ, F.at_, hC.name, hK, hK']
  refine near_pis ?_ ?_ ?_
  · have := hC.types.tele (m := Ξ.length) (k := 0) |>.1
    simp [this, hC.recs.1]
  · intro i A A' hA hA'
    by_cases hi : i < (B.types C).length
    · rw [List.getElem?_append_left (by simpa [Tele.shift] using hi)] at hA
      rw [List.getElem?_append_left (by simpa [Tele.shift, ← hC.types.1] using hi)] at hA'
      exact (hC.types.tele.2 i A A' hA hA').near
    · have hl : (Tele.shift (B.types C) Ξ.length 0).length = (B.types C).length := by simp [Tele.shift]
      have hl' : (Tele.shift (B'.types C') Ξ.length 0).length = (B.types C).length := by simp [Tele.shift, hC.types.1]
      rw [List.getElem?_append_right (by omega), hl] at hA
      rw [List.getElem?_append_right (by omega), hl'] at hA'
      rw [List.take_append, List.take_of_length_le (by omega), hl]
      generalize i - (B.types C).length = s at hA hA'
      rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hA'
      obtain ⟨x, hx, rfl⟩ := hA
      obtain ⟨x', hx', rfl⟩ := hA'
      have h := hC.recs.2 s x x' hx hx'
      have hs := (List.getElem?_eq_some_iff.1 hx).1
      simp only [h.pos, h.cls, ← h.tele.1]
      have hlen : ∀ {β : Type} (g : Nat → (Nat × Tele × Nat × List Term) → β), ((C.recs.mapIdx g).take s).length = s := fun g => by simp; omega
      obtain ⟨h1, h2, h3⟩ := ihs_near N K h (Ξ := Ξ) (pre := []) (Ih := (C.recs.mapIdx _).take s) (.refl (t := .var (x.2.1.length + s + (B.types C).length + q + (B.fams.length - 1 - x.2.2.1))) trivial)
        (last := [apps (.var (x.2.1.length + s + ((B.types C).length - 1 - x.1))) (vars x.2.1.length 0)])
        (fun t ht => by rw [List.mem_singleton.1 ht]; exact all_apps.2 ⟨trivial, lscoped_vars N⟩) nofun rfl
      rw [hlen] at h1 h2 h3
      exact near_pis h1 h2 h3
  · exact near_apps (Near.refl trivial) (.append (hC.indices.map fun a a' h => Lev.near (Lev.shift (Lev.shift h)))
      (.refl fun t ht => .refl (by rw [List.mem_singleton.1 ht]; exact all_apps.2 ⟨All.shift (F.lsc _), lscoped_vars N⟩)))

theorem prefix_near (K : Inj.ClosedEnv X) : B.recPrefix.length = B'.recPrefix.length ∧ B'.minors.length = B.minors.length ∧
    ∀ (i : Nat) A A', B.recPrefix[i]? = some A → B'.recPrefix[i]? = some A' → Near X B.recUnivs ((B.recPrefix.take i).reverse ++ []) A A' := by
  have hm := motives_near N K
  have hc := ctors_near N
  have hml : B'.minors.length = B.minors.length := by simp [Block.minors, hc.1]
  have hml' : B.motives.length = B.fams.length := by simp [Block.motives]
  refine ⟨by simp [Block.recPrefix, N.params, hm.1, hml], hml, fun i A A' hA hA' => ?_⟩
  rw [Block.recPrefix] at hA hA' ⊢
  rw [N.params] at hA'
  have h1 : (B.params ++ B.motives).length = (B.params ++ B'.motives).length := by simp [hm.1]
  by_cases hi : i < (B.params ++ B.motives).length
  · rw [List.getElem?_append_left hi] at hA
    rw [List.getElem?_append_left (h1 ▸ hi)] at hA'
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
    by_cases hp : i < B.params.length
    · rw [List.getElem?_append_left hp] at hA hA'
      cases hA.symm.trans hA'
      exact .refl (N.lsc A (List.mem_of_getElem? hA))
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hp)] at hA hA'
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hp)]
      simpa using hm.2 _ A A' hA hA'
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hA
    rw [List.getElem?_append_right (h1 ▸ Nat.le_of_not_lt hi), ← h1] at hA'
    have e1 : ((B.params ++ B.motives ++ B.minors).take i).reverse ++ [] = (B.motives ++ B.minors.take (i - (B.params ++ B.motives).length)).reverse ++ B.params.reverse := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hi)]; simp
    rw [e1]
    generalize i - (B.params ++ B.motives).length = q at hA hA'
    have hq := (List.getElem?_eq_some_iff.1 hA).1
    simp only [Block.minors, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA hA'
    obtain ⟨⟨j, f, C⟩, h2, rfl⟩ := hA
    obtain ⟨⟨j', f', C'⟩, h3, rfl⟩ := hA'
    obtain ⟨h4, -, -, F, hC⟩ := hc.2 q _ _ h2 h3
    cases (show j' = j from h4)
    exact minor_near N K F hC (by simp only [List.length_reverse, List.length_append, hml', List.length_take]; omega)

/-- **The type of a recursor**, before its levels are numbered anew. -/
theorem recType_near (K : Inj.ClosedEnv X) {j : Nat} {f f' : Family} (hf : B.fams[j]? = some f) (hf' : B'.fams[j]? = some f') :
    Near X B.recUnivs ([]) (pis (B.recPrefix ++ Tele.shift f.indices (B.fams.length + B.minors.length) 0 ++ [apps ((f.at B f.name).shift (B.fams.length + B.minors.length + f.indices.length) 0) (vars f.indices.length 0)])
        (apps (.var (1 + f.indices.length + B.minors.length + (B.fams.length - 1 - j))) (vars (f.indices.length + 1) 0)))
      (pis (B'.recPrefix ++ Tele.shift f'.indices (B'.fams.length + B'.minors.length) 0 ++ [apps ((f'.at B' f'.name).shift (B'.fams.length + B'.minors.length + f'.indices.length) 0) (vars f'.indices.length 0)])
        (apps (.var (1 + f'.indices.length + B'.minors.length + (B'.fams.length - 1 - j))) (vars (f'.indices.length + 1) 0))) := by
  have F := N.fams.2 j f f' hf hf'
  obtain ⟨h1, h2, h3⟩ := prefix_near N K
  simp only [F.at_, F.name, ← F.indices.1, h2, N.nfams]
  rw [List.append_assoc, List.append_assoc]
  have h4 := F.indices.insert K (Ξ := (B.motives ++ B.minors).reverse)
  rw [show (B.motives ++ B.minors).reverse.length = B.fams.length + B.minors.length by simp [Block.motives, Nat.add_comm]] at h4
  have e (Δ Θ : Tele) t : pis (Δ ++ Θ) t = pis Δ (pis Θ t) := List.foldr_append
  rw [e B.recPrefix, e B'.recPrefix]
  refine near_pis h1 h3 ?_
  rw [show B.recPrefix.reverse ++ [] = (B.motives ++ B.minors).reverse ++ B.params.reverse by simp [Block.recPrefix]]
  exact h4.pis (all_apps.2 ⟨All.shift (F.lsc _), lscoped_vars N⟩) (all_apps.2 ⟨trivial, lscoped_vars N⟩)

/-- **The right side of a rule**, before its levels are numbered anew. -/
def ruleRhs (B : Block) (q : Nat) (C : LeanRules.Ctor) : Term :=
  let N := B.fams.length + B.minors.length
  let K := C.fields.length
  lams (B.recPrefix ++ Tele.shift (B.types C) N 0) <| apps (.var (K + (B.minors.length - 1 - q))) (vars K 0 ++ C.recs.map fun (p, γ, j', is) =>
    lams (γ.mapIdx fun e => Block.move N K p 0 e) <| apps (.const (B.recName j') B.recLevels) (vars (B.params.length + N) (γ.length + K) ++
      (is.map (Block.move N K p 0 γ.length) ++ [apps (.var (γ.length + (K - 1 - p))) (vars γ.length 0)])))

theorem rule_near (K : Inj.ClosedEnv X) {q : Nat} {C C' : LeanRules.Ctor} (hC : CtorNear X B.recUnivs B B' C C') : Near X B.recUnivs ([]) (ruleRhs B q C) (ruleRhs B' q C') := by
  obtain ⟨h1, h2, h3⟩ := prefix_near N K
  obtain ⟨-, -, -, h4, h5⟩ := level_near N
  have hK : C.fields.length = (B.types C).length := by simp [Block.types]
  have hK' : C'.fields.length = (B.types C).length := by rw [hC.types.1]; simp [Block.types]
  simp only [ruleRhs, h2, N.nfams, hK, hK', h4, N.params, recName_near N]
  rw [show ∀ (Δ Θ : Tele) t, lams (Δ ++ Θ) t = lams Δ (lams Θ t) from fun Δ Θ t => List.foldr_append, show ∀ (Δ Θ : Tele) t, lams (Δ ++ Θ) t = lams Δ (lams Θ t) from fun Δ Θ t => List.foldr_append]
  have hΞ : ((B.motives ++ B.minors).reverse).length = B.fams.length + B.minors.length := by simp [Block.motives, Nat.add_comm]
  rw [← hΞ]
  refine near_lams h1 h3 (near_lams (hC.types.tele).1 (fun i A A' hA hA' => (hC.types.tele.2 i A A' hA hA').near) ?_)
  have e1 : B.recPrefix.reverse ++ [] = (B.motives ++ B.minors).reverse ++ B.params.reverse := by simp [Block.recPrefix]
  rw [e1]
  have h6 : Pts (Near X B.recUnivs ((Tele.shift (B.types C) (B.motives ++ B.minors).reverse.length 0).reverse ++ ((B.motives ++ B.minors).reverse ++ B.params.reverse))) _ _ :=
    .append (.refl (l := vars (B.types C).length 0) fun t ht => .refl (lscoped_vars N t ht)) (hC.recs.map (f := fun (p, γ, j', is) =>
      lams (γ.mapIdx fun e => Block.move (B.motives ++ B.minors).reverse.length (B.types C).length p 0 e) <| apps (.const (B.recName j') B.recLevels) (vars (B.params.length + (B.motives ++ B.minors).reverse.length) (γ.length + (B.types C).length) ++
      (is.map (Block.move (B.motives ++ B.minors).reverse.length (B.types C).length p 0 γ.length) ++ [apps (.var (γ.length + ((B.types C).length - 1 - p))) (vars γ.length 0)]))) (f' := fun (p, γ, j', is) =>
      lams (γ.mapIdx fun e => Block.move (B.motives ++ B.minors).reverse.length (B.types C).length p 0 e) <| apps (.const (B.recName j') B.recLevels) (vars (B.params.length + (B.motives ++ B.minors).reverse.length) (γ.length + (B.types C).length) ++
      (is.map (Block.move (B.motives ++ B.minors).reverse.length (B.types C).length p 0 γ.length) ++ [apps (.var (γ.length + ((B.types C).length - 1 - p))) (vars γ.length 0)]))) fun x x' h => by
        simp only [h.pos, h.cls, ← h.tele.1]
        obtain ⟨k1, k2, k3⟩ := ihs_near N K h (Ξ := (B.motives ++ B.minors).reverse) (Ih := []) (.refl (t := .const (B.recName x.2.2.1) B.recLevels) h5)
          (last := [apps (.var (x.2.1.length + ((B.types C).length - 1 - x.1))) (vars x.2.1.length 0)])
          (fun t ht => by rw [List.mem_singleton.1 ht]; exact all_apps.2 ⟨trivial, lscoped_vars N⟩) (pre := vars (B.params.length + (B.motives ++ B.minors).reverse.length) (x.2.1.length + (B.types C).length)) (lscoped_vars N) rfl
        rw [List.append_nil] at k2 k3
        exact near_lams k1 k2 k3)
  exact near_apps (Near.refl trivial) h6

end

end Soulgem.Conn
