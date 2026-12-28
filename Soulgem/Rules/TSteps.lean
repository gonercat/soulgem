module

public import Soulgem.Rules.TBack
public import Soulgem.Rules.TQuot
public import Soulgem.Rules.Heights
public import Soulgem.Rules.ThreeAxioms
public import Soulgem.Rules.Connect.TermSub
import all Init.Prelude

/-! From the premises of the rules and their costs to typed equality, one declaration after the other. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory

/-- The heights of what a declaration adds: the constructors and recursors of a block have one height, and so have the quotient constants. -/
def LevelD (H : Name → Nat) : Decl → Prop
  | .induct B => (∀ f ∈ B.own, H f.name ≤ H (blockKey B)) ∧ ∀ c ∈ B.ctorConsts ++ B.recConsts, H c.name = H (blockKey B)
  | .quot o => ∀ c ∈ Quot.consts o, H c.name = H `Quot
  | _ => True

def Heights (H : Name → Nat) (E : Env) : Prop := ∀ d ∈ E, LevelD H d

theorem typeConst_mem {B : Block} {f : Family} (hf : f ∈ B.own) :
    (⟨f.name, B.univs, .pis B.params (B.famType f)⟩ : Const) ∈ (Decl.induct B).consts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))

theorem name_mem {d : Decl} {E : Env} (hd : d ∈ E) {c : Const} (hc : c ∈ d.consts) : c ∈ E.consts := List.mem_flatMap.2 ⟨d, hd, hc⟩

/-! ### The constant whose height an equation has -/

theorem headName_apps {as : List Term} : ∀ {f : Term}, headName (apps f as) = headName f := by
  induction as with
  | nil => exact rfl
  | cons a as ih => exact ih

theorem headName_lams {Δ : Tele} {t : Term} : headName (lams Δ t) = headName t := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => exact ih

theorem headName_instL {t : Term} {ls : List Level} : headName (t.instL ls) = headName t := by
  induction t with
  | app _ _ ih => exact ih
  | lam _ _ _ ih => exact ih
  | proj _ _ _ ih => exact ih
  | _ => rfl

theorem headName_first {B : Block} {t : Term} : headName (B.motiveFirst t) = headName t := by
  rw [motiveFirst_eq]; split <;> first | exact headName_instL | rfl

theorem headName_at {f : Family} {B : Block} {c : Name} {m : Nat} : headName ((f.at B c).shift m 0) = some c := by
  have h {as : List Term} {ls : List Level} : headName ((apps (.const c ls) as).shift m 0) = some c := by rw [shift_wk, subst_apps, headName_apps]; rfl
  rw [Family.at]; split <;> exact h

theorem recName_own {B : Block} {f : Family} (hf : f ∈ B.own) : ∃ c ∈ B.recConsts, c.name = .str f.name "rec" := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
  have hj' : B.fams[j]? = some f := by rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj
  exact ⟨_, recConst_eq hj', by simp only [Block.recName, hj]⟩

section
variable {H : Name → Nat} {B : Block} (hL : LevelD H (.induct B))
include hL

theorem LevelD.rec {f : Family} (hf : f ∈ B.own) : H (.str f.name "rec") = H (blockKey B) := by
  obtain ⟨c, hc, e⟩ := recName_own hf
  exact e ▸ hL.2 c (List.mem_append_right _ hc)

theorem LevelD.con {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) : H c.name = H (blockKey B) :=
  hL.2 ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ (List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc, rfl⟩⟩))

theorem LevelD.eqn {q : Eqn} (hq : q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns) : H (eqnName q) = H (blockKey B) := by
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
      simp only [Block.iotaEqns, List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
      obtain ⟨⟨j, f, c⟩, h1, rfl⟩ := hi
      obtain ⟨hf, _⟩ := allCtors_mem (List.mem_of_getElem? h1)
      simp only [eqnName, headName_first, headName_lams, headName_apps]
      exact hL.2 _ (List.mem_append_right _ (recConst_eq hf))
    · rw [mem_projEqns] at hq
      grind [eqnName, pjEqn, headName_lams, headName, mkv, headName_apps, headName_at, con]
  · rw [mem_etaEqns] at hq
    grind [eqnName, etaEqn, headName_lams, headName, headName_apps, headName_at, con]

theorem LevelD.proj {p : Projection} (hp : p ∈ B.projections) : H (.str p.typeName "rec") = H (blockKey B) := by
  obtain ⟨f, hf, _, _, _, _, _, _, rfl⟩ := mem_projections.1 hp; exact hL.rec hf
end

/-- A projection to a proof is that of a field of the only constructor. -/
theorem prf_mem {B : Block} {p : ProofProjection} (hp : p ∈ B.proofProjections) : ∃ f ∈ B.own, ¬ f.hasProj ∧ f.indices = [] ∧ ∃ c, f.ctors = [c] ∧ ∃ i A, (B.types c)[i]? = some A ∧
    p = ⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (fam f c i A), pis (B.params ++ [f.at B f.name]) (.sort .zero), Block.proofLevels c i⟩ := by
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  split at hp
  · cases hp
  · rename_i hh
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hh
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 hh.2
    rw [hc, List.flatMap_singleton] at hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
    obtain ⟨A, hA, rfl⟩ := hi
    refine ⟨f, hf, hh.1.1, hh.1.2, c, hc, i, A, hA, ?_⟩
    simp only [fam, prjs_lst, wk]

theorem Heights.keys {H : Name → Nat} {E : Env} (hL : Heights H E) (hP : ∀ B, .proofProjs B ∈ E → .induct B ∈ E) : Keys H E where
  proj d hd p hp := by
    cases d with
    | induct B => exact (LevelD.proj (hL _ hd) hp).symm
    | _ => cases hp
  eqn d hd q hq := by
    cases d with
    | induct B => exact (LevelD.eqn (hL _ hd) hq).symm
    | «def» c n A e => cases List.mem_singleton.1 hq; rfl
    | quot o => cases List.mem_singleton.1 hq; exact (hL _ hd ((Quot.consts o)[2]'(by cases o <;> decide)) (List.getElem_mem _)).symm
    | _ => cases hq
  prf d hd p hp := by
    cases d with
    | proofProjs B => obtain ⟨f, hf, _, _, _, _, _, _, _, rfl⟩ := prf_mem hp; exact (LevelD.rec (hL _ (hP B hd)) hf).symm
    | _ => cases hp

/-! ### The declarations -/

/-- The budget of a block: its height, and two more. -/
abbrev bsg (H : Name → Nat) (E : Env) (B : Block) : Sig := sg H (H (blockKey B) + 2) E

/-- The rule on recursion inside containers, with typed equality. -/
def FollowsJ (E : Env) (S : Sig) (B : Block) : Prop := ∀ f ∈ B.nested, ∀ ls Ds, f.outer = some (ls, Ds) →
  ∃ B₀, .induct B₀ ∈ E ∧ f.name ∈ B₀.names ∧ FollowsBy (fun Γ t t' => ∃ T, J (E₁ S B) B.univs Γ t t' T) B B₀ ls Ds

/-- What a declaration of the rules is within the heights `H`. -/
def DeclJ (H : Name → Nat) (E : Env) : Decl → Prop
  | .axiom c n A => ConstTyped (sg H 0 E) ⟨c, n, A⟩
  | .def c n A e | .opaque c n A e | .theorem c n A e => ConstTyped (sg H 0 E) ⟨c, n, A⟩ ∧ J (sg H (H c + 2) E) n [] e e A
  | .quot o => .induct eqBlock ∈ E ∧ (∀ c ∈ Quot.consts o, H c.name = H `Quot) ∧ H `Eq ≤ H `Quot
  | .proofProjs B => B.level.AlwaysProp ∧ .induct B ∈ E ∧ ∀ f ∈ B.own, f.outer = none
  | .induct B => B.OK true E ∧ LevelD H (.induct B) ∧ ∃ t, BlockJ E (bsg H E B) t B ∧ FollowsJ E (bsg H E B) B ∧ ∃ Con, Ready (E₁ (bsg H E B) B) Con

variable {H : Name → Nat}

theorem TypedEnv.nil : TypedEnv H [] := ⟨⟨⟨nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, nofun, nofun, nofun⟩, nofun, nofun, nofun⟩

/-- A constant with a typed type, and equations at its height. -/
theorem TypedEnv.single {E : Env} (hT : TypedEnv H E) {d : Decl} {c : Const} (hc : d.consts = [c]) (hp : d.projections = []) (hpp : d.proofProjections = []) (h : ConstTyped (sg H 0 E) c)
    (hq : ∀ q ∈ d.eqns, H (eqnName q) = H c.name ∧ EqnTele (axs [c] (sg H (H c.name + 2) E)) q) : TypedEnv H (d :: E) := by
  let S := axs [c] (sg H (H c.name + 2) E)
  have hw : SigOK S := (ok_axs hT.ok fun c' hc => by cases List.mem_singleton.1 hc; exact h).at (M := H c.name + 2)
  have ha : SigOK (addEq S d.eqns) := ok_addEq hw fun q h => ⟨S, hw, le_addEq, (hq q h).2⟩
  have hm : ∀ c', c' ∈ [c] ++ E.consts ↔ c' ∈ d.consts ++ E.consts := fun c' => by rw [hc]
  have hs : (addEq S d.eqns).Same (sg H (H c.name + 2) (d :: E)) :=
    ⟨⟨fun c' h => (hm c').1 h, fun _ h => h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, rfl, Nat.le_refl _⟩,
     ⟨fun c' h => (hm c').2 h, fun _ h => h, fun p h => (List.mem_append.1 h).elim (fun h => by rw [hp] at h; cases h) id, fun p h => (List.mem_append.1 h).elim (fun h => by rw [hpp] at h; cases h) id, rfl, Nat.le_refl _⟩⟩
  refine ⟨(ha.same hs).at (M := 0), fun c' h' => ?_, fun q h' => ?_, fun B h' p hp' => ?_⟩
  · rcases List.mem_append.1 h' with h' | h'
    · rw [hc] at h'; cases List.mem_singleton.1 h'; exact h.mono le_cons
    · exact (hT.const c' h').mono le_cons
  · rcases List.mem_append.1 h' with h' | h'
    · rw [(hq q h').1]; exact (hq q h').2.mono (le_addEq.trans hs.1)
    · exact (hT.eqn q h').mono le_cons
  · cases h' with
    | head =>
      grind [Decl.projections]
    | tail _ h' => exact let ⟨f, C, l, h⟩ := hT.proj B h' p hp'; ⟨f, C, l, h.mono le_cons⟩

theorem keys_types {E : Env} (h : Keys H E) {B : Block} : Keys H (Block.typesEnv E B) := by
  exact ⟨fun d hd p hp => (OwnTheory.mem_typesEnv hd).elim (h.proj d · p hp) fun e => (nomatch e.1 ▸ hp), fun d hd q hq => (OwnTheory.mem_typesEnv hd).elim (h.eqn d · q hq) fun e => (nomatch e.2.1 ▸ hq),
    fun d hd p hp => (OwnTheory.mem_typesEnv hd).elim (h.prf d · p hp) fun e => (nomatch e.2.2 ▸ hp)⟩

theorem eq_mem {E : Env} (h : .induct eqBlock ∈ E) : Q.eqConst ∈ E.consts := List.mem_flatMap.2 ⟨_, h, .head _⟩

theorem quot_known {E : Env} (hT : TypedEnv H E) (h : .induct eqBlock ∈ E) (M : Nat) : Q.Knows (sg H M E) [Q.eqConst] :=
  ⟨hT.at M, fun c hc => by cases List.mem_singleton.1 hc; exact ⟨eq_mem h, hT.const _ (eq_mem h)⟩⟩

theorem quot_new {o : Bool} {E : Env} {M : Nat} (hN : ((Env.consts (.quot o :: E)).map (·.name)).Nodup) : ∀ c ∈ Quot.consts o, ¬ (sg H M E).Has c.name := fun c hc ⟨d, h1, h2⟩ => by
  have h3 : ((Quot.consts o ++ Env.consts E).map (·.name)).Nodup := hN
  rw [List.map_append] at h3
  exact (List.nodup_append.1 h3).2.2 _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem h1) h2.symm

theorem TypedEnv.quot {o : Bool} {E : Env} (hT : TypedEnv H E) (h : .induct eqBlock ∈ E) (h1 : ∀ c ∈ Quot.consts o, H c.name = H `Quot) (h2 : H `Eq ≤ H `Quot)
    (hN : ((Env.consts (.quot o :: E)).map (·.name)).Nodup) : TypedEnv H (.quot o :: E) := by
  have hQ := Q.hq_of h1 h2
  let k := H `Quot + 2
  have hK := Q.kC (o := o) (E := sg H k E) hQ (quot_known hT h k) (quot_new hN)
  have ha := Q.aC (o := o) (E := sg H k E) hQ (quot_known hT h k) (quot_new hN)
  have hs : (sg H k (.quot o :: E)).Same (Q.sD o (sg H k E)) := Q.sD_same
  have eN : H (eqnName Quot.eqn) = H `Quot := h1 ((Quot.consts o)[2]'(by cases o <;> decide)) (List.getElem_mem _)
  have hq : EqnTele (Q.sC o (sg H k E)) Quot.eqn := by
    have h1 : IsTel (Q.sC o (sg H k E)) 2 [] (Quot.liftArgs ++ [.var 4]) := Q.isTel_ok ha trivial (by dec)
    have h2 := Q.tctx ha (n := 2) (Δ := Quot.liftArgs ++ [.var 4]) (by dec)
    exact ⟨Quot.liftArgs ++ [Term.var 4], apps (.const `Quot.lift [.param 0, .param 1]) (vars 5 1 ++ [apps (.const `Quot.mk [.param 0]) [Term.var 5, Term.var 4, Term.var 0]]), .app (.var 2) (.var 0), .var 3,
      rfl, rfl, h1, ⟨.param 1, Q.infer_ok ha h2 (by dec)⟩, Q.infer_ok ha h2 (by dec), Q.infer_ok ha h2 (by dec),
      .const (Q.ck o 2) _ _ (Quot.liftArgs ++ [apps (.const `Quot [.param 0]) [.var 4, .var 3]]) (.var 3) (List.mem_append_right _ (.head _)) rfl (by dec) (by dec)⟩
  have hs' : (Q.sC o (sg H k E)).Le (sg H k (.quot o :: E)) := Sig.le_addEqns.trans hs.2
  have hD : SigOK (Q.sD o (sg H k E)) := by
    have := ok_addEq hK.sig (qs := [Quot.eqn]) fun q h => by cases List.mem_singleton.1 h; exact ⟨_, hK.sig, le_addEq, hq⟩
    exact this.same ⟨⟨fun _ h => h, fun _ h => List.mem_append.2 (List.mem_append.1 h).symm, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩, ⟨fun _ h => h, fun _ h => List.mem_append.2 (List.mem_append.1 h).symm, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩⟩
  refine ⟨(hD.same ⟨hs.2, hs.1⟩).at (M := 0), fun c h => ?_, fun q h => ?_, fun B h p hp => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · have h3 : c ∈ [Q.ck o 2, Q.ck o 3, Q.ck o 1, Q.ck o 0, Q.eqConst] := by
        have : c ∈ Quot.consts o := h
        rw [Q.consts_eq] at this
        grind
      exact ConstTyped.mono (E' := sg H k (.quot o :: E)) hs' (hK.mem c h3).2
    · exact (hT.const c h).mono le_cons
  · rcases List.mem_append.1 h with h | h
    · cases List.mem_singleton.1 h; rw [eN]; exact hq.mono hs'
    · exact (hT.eqn q h).mono le_cons
  · cases h with | tail _ h => exact let ⟨f, C, l, h⟩ := hT.proj B h p hp; ⟨f, C, l, h.mono le_cons⟩

theorem types_nodup {S : Sig} {E : Env} {B : Block} (hS : S.consts = E.consts) (hN : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) : ((E₁ S B).consts.map (·.name)).Nodup := by
  refine List.Nodup.sublist ?_ hN
  show ((B.typeConsts ++ S.consts).map _).Sublist (((B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts).map _)
  grind

theorem below_lams {Δ : Tele} {b : Term} : ∀ {k : Nat}, (∀ (i : Nat) (C : Term), Δ[i]? = some C → Below (k + i) C) → Below (k + Δ.length) b → Below k (lams Δ b) := by
  induction Δ with
  | nil => exact fun _ h => h
  | cons B Δ ih =>
    intro k h h'
    refine ⟨h 0 B rfl, ih (fun i C hC => ?_) (by rw [Nat.add_right_comm]; exact h')⟩
    rw [Nat.add_right_comm]; exact h (i + 1) C hC

/-- The type of a projection to a proof is closed. -/
theorem prf_closed {E : Env} (hT : TypedEnv H E) {B : Block} (hB : .induct B ∈ E) (ho : ∀ f ∈ B.own, f.outer = none) {p : ProofProjection} (hp : p ∈ B.proofProjections) : Below 0 p.type := by
  obtain ⟨f, hf, _, _, c, hc, i, A, hA, rfl⟩ := prf_mem hp
  have hm : ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ ∈ E.consts :=
    List.mem_flatMap.2 ⟨_, hB, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc ▸ .head _, rfl⟩⟩))⟩
  obtain ⟨_, h⟩ := hT.const _ hm
  obtain ⟨h1, h2⟩ := below_pis.1 (h.free (hT.at _).closed).1
  have h3 := (below_pis.1 h2).1 i A hA
  refine below_lams (fun j C hC => ?_) ?_
  · by_cases hj : j < B.params.length
    · rw [List.getElem?_append_left hj] at hC; exact h1 j C hC
    · have : j = B.params.length := by have := (List.getElem?_eq_some_iff.1 hC).1; simp at this; omega
      subst this
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hC
      cases hC
      rw [own_at (ho f hf)]
      refine below_apps.2 ⟨trivial, fun a ha => ?_⟩
      simp only [lst, List.mem_map, List.mem_reverse, List.mem_range] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      show v < _; omega
  · refine below_subst h3 fun v hv => ?_
    rw [prjs_lst, List.length_append, List.length_singleton]
    dsimp only
    split
    · show 0 < _; omega
    · show v - i + 1 < _; simp only [List.length_nil] at hv; omega

theorem TypedEnv.proofs {E : Env} (hT : TypedEnv H E) {B : Block} (h : DeclJ H E (.proofProjs B)) : TypedEnv H (.proofProjs B :: E) where
  ok := ⟨⟨hT.ok.closed.const, hT.ok.closed.eqn, hT.ok.closed.proj, fun p hp ls => (List.mem_append.1 hp).elim (fun hp => (below_instL.2 (prf_closed hT h.2.1 h.2.2 hp)).closed) fun hp => hT.ok.closed.prf p hp ls⟩,
    ⟨hT.ok.lev.const, hT.ok.lev.eqn, hT.ok.lev.proj⟩, hT.ok.const, hT.ok.eqn, hT.ok.proj⟩
  const c h := (hT.const c h).mono le_cons
  eqn q h := (hT.eqn q h).mono le_cons
  proj B h p hp := by cases h with | tail _ h => exact let ⟨f, C, l, h⟩ := hT.proj B h p hp; ⟨f, C, l, h.mono le_cons⟩

/-- Everything that a declaration adds is typed. -/
theorem TypedEnv.cons {E : Env} (hT : TypedEnv H E) {d : Decl} (h : DeclJ H E d) (hN : ((Env.consts (d :: E)).map (·.name)).Nodup) : TypedEnv H (d :: E) := by
  cases d with
  | «axiom» c n A | «opaque» c n A e | «theorem» c n A e => exact hT.single (c := ⟨c, n, A⟩) rfl rfl rfl (by first | exact h.1 | exact h) nofun
  | «def» c n A e =>
    refine hT.single (c := ⟨c, n, A⟩) rfl rfl rfl h.1 fun q hq => ⟨by cases List.mem_singleton.1 hq; rfl, ?_⟩
    cases List.mem_singleton.1 hq
    have hw := (ok_axs hT.ok (cs := [⟨c, n, A⟩]) fun c' hc => by cases List.mem_singleton.1 hc; exact h.1).at (M := H c + 2)
    have hm := h.1.mono (le_axs (cs := [⟨c, n, A⟩]) (E := sg H 0 E))
    have h1 := J.cst (E := axs [⟨c, n, A⟩] (sg H (H c + 2) E)) (Γ := []) hw (c := ⟨c, n, A⟩) (.head _) hm params_length Level.params_scoped (params_fit (Nat.le_refl _))
    rw [instL_params] at h1
    obtain ⟨l, h2⟩ := hm
    exact ⟨[], _, _, A, rfl, rfl, trivial, ⟨l, h2⟩, h1, h.2.mono le_axs, .const ⟨c, n, A⟩ _ [] [] A (.head _) rfl rfl rfl⟩
  | proofProjs B => exact hT.proofs h
  | quot o => exact hT.quot h.1 h.2.1 h.2.2 hN
  | induct B =>
    obtain ⟨_, _, t, h1, _, _, h2⟩ := h
    exact hT.block h1 h2.good (types_nodup rfl hN)
end TE
