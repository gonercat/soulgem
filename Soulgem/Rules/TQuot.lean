module

public import Soulgem.Rules.Infer
public import Soulgem.Rules.TBase
import all Init.Prelude

/-! Values of the quotient constants: a data type with one constructor, a recursor with one rule and one without rules. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits)

namespace Q

/-- `decide`, after a case split on the switch `o` where it occurs. -/
macro "dec" : tactic => `(tactic| first | decide | (cases ‹Bool› <;> decide))

/-- The level of `Quot`. -/
abbrev lv (o : Bool) : Level := if o then .param 0 else .max (.succ .zero) (.param 0)

/-- The types and rules carry a height `k`, which their terms do not depend on. -/
def quotT (o : Bool) (k : Nat) : TyD := ⟨`Quot, 1, [.sort (.param 0), Quot.rel (.var 0)], [], lv o, none, k⟩
def mkC (o : Bool) (k : Nat) : CtD := ⟨`Quot.mk, quotT o k, [.var 1], []⟩
def mkR (o : Bool) (k : Nat) : RuleD := ⟨mkC o k, [.var 4], .app (.var 2) (.var 0), []⟩
def liftR (o : Bool) (k : Nat) : RecD := ⟨`Quot.lift, 2, Quot.liftArgs, [], quotT o k, [.param 0], [.var 4, .var 3], .param 1, .var 3, [mkR o k]⟩
def indR (o : Bool) (k : Nat) : RecD := ⟨`Quot.ind, 1, [.sort (.param 0), Quot.rel (.var 0), .pi (apps (.const `Quot [.param 0]) [.var 1, .var 0]) (.sort .zero),
  .pi (.var 2) (.app (.var 1) (apps (.const `Quot.mk [.param 0]) [.var 3, .var 2, .var 0]))], [], quotT o k, [.param 0], [.var 3, .var 2], .zero, .app (.var 2) (.var 0), []⟩

def eqConst : Const := ⟨`Eq, 1, pis [.sort (.param 0), .var 0] (.pi (.var 1) (.sort .zero))⟩

def ck (o : Bool) (i : Nat) : Const := (Quot.consts o)[i]?.getD eqConst

theorem level_zero {v : Nat → Nat} (hv : ∀ i, 0 < v i) {l : Level} (h : l.eval v = 0) : ∀ v', l.eval v' = 0 := by
  induction l with
  | zero => exact fun _ => rfl
  | succ l _ => cases h
  | param i => exact absurd h (Nat.ne_of_gt (hv i))
  | max a b i j =>
    have h1 : a.eval v = 0 ∧ b.eval v = 0 := Nat.max_eq_zero_iff.1 h
    intro v'; show Nat.max _ _ = 0; rw [i h1.1, j h1.2]; rfl
  | imax a b i j =>
    simp only [Level.eval] at h ⊢
    have hb : b.eval v = 0 := by
      split at h
      · assumption
      · exact (Nat.max_eq_zero_iff.1 h).2
    intro v'; simp [j hb v']

variable {o : Bool}

theorem consts_eq : Quot.consts o = [ck o 0, ck o 1] ++ [ck o 2, ck o 3] := by dec
theorem const_eq {k : Nat} : (quotT o k).const = ck o 0 := (by dec : (quotT o 0).const = ck o 0)
theorem eqn_eq {k : Nat} : (mkR o k).eqn (liftR o k) = Quot.eqn := (by dec : (mkR o 0).eqn (liftR o 0) = Quot.eqn)

/-- The heights: `k` for the constants, their equation and more than what they use. -/
structure Hq (o : Bool) (H : Hts) (k : Nat) : Prop where
  two : 2 ≤ k
  eq : H.c `Eq ≤ k
  all : ∀ c ∈ Quot.consts o, H.c c.name = k
  eqn : ∀ j, H.q Quot.eqn j ↔ j = k

theorem has_add {E : Sig} {cs : List Const} {c : Name} (h : (E.add cs).Has c) : E.Has c ∨ ∃ d ∈ cs, d.name = c := by
  obtain ⟨d, h1, h2⟩ := h
  exact (List.mem_append.1 h1).imp (fun h => ⟨d, h, h2⟩) fun h => ⟨d, h, h2⟩

theorem tctx {E : Sig} {K : Ks} (hK : Known E K) {n : Nat} {Δ : Tele} (h : isTel K n [] Δ) : CtxOK E n Δ.reverse := by
  have : CtxOK E n (Δ.reverse ++ []) := (isTel_ok hK (Γ := []) trivial h).ctx trivial
  rwa [List.append_nil] at this

theorem tctx' {E : Sig} {K : Ks} (hK : Known E K) {n : Nat} {Δ : Tele} (h : isTel K n [] Δ) : CtxOK E n (Δ.reverse ++ []) := (isTel_ok hK (Γ := []) trivial h).ctx trivial

variable (o) (E : Sig)
abbrev sA : Sig := E.add [ck o 0]
abbrev sB : Sig := (sA o E).add [ck o 1]
abbrev sC : Sig := (sB o E).add [ck o 2, ck o 3]
abbrev sD : Sig := (sC o E).addEqns [Quot.eqn]

section
variable {o} {E : Sig} {k : Nat} (hQ : Hq o E.H k) (hE : Knows E [eqConst]) (hnew : ∀ c ∈ Quot.consts o, ¬ E.Has c.name)
include hQ hE hnew

theorem fresh {i : Nat} (hi : i < 4) : ¬ E.Has (ck o i).name := by
  have : ∀ i, i < 4 → ck o i ∈ Quot.consts o := by dec
  exact hnew _ (this i hi)

omit hE hnew in
theorem hk {i : Nat} (hi : i < 4) : E.H.c (ck o i).name = k := by
  have : ∀ i, i < 4 → ck o i ∈ Quot.consts o := by dec
  exact hQ.all _ (this i hi)

omit hE hnew in
theorem hle {c : Const} (h : c ∈ [ck o 2, ck o 3, ck o 1, ck o 0, eqConst]) : E.H.c c.name ≤ k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr => exact hQ.eq
  all_goals exact Nat.le_of_eq (hk hQ (by dec))

theorem nA : New E [ck o 0] := hE.new2 (fun c hc => by
    cases List.mem_singleton.1 hc; rw [hk hQ (by dec)]
    exact ⟨hQ.two, fun d hd => by cases List.mem_singleton.1 hd; exact hQ.eq⟩) (by dec) (fun c hc => by cases List.mem_singleton.1 hc; exact fresh hQ hE hnew (by dec)) (by dec)
theorem kA : Knows (sA o E) [ck o 0, eqConst] := hE.add (nA hQ hE hnew)
theorem nB : New (sA o E) [ck o 1] := (kA hQ hE hnew).new2 (fun c hc => by
    cases List.mem_singleton.1 hc; show 2 ≤ E.H.c _ ∧ ∀ d ∈ _, E.H.c _ ≤ E.H.c _; rw [hk hQ (by dec)]
    exact ⟨hQ.two, fun d hd => hle hQ (List.mem_of_mem_drop (i := 3) hd)⟩) (by dec) (fun c hc h => by
  cases List.mem_singleton.1 hc
  rcases has_add h with h | ⟨d, hd, h⟩
  · exact fresh hQ hE hnew (by dec) h
  · cases List.mem_singleton.1 hd; revert h; dec) (by dec)
theorem kB : Knows (sB o E) [ck o 1, ck o 0, eqConst] := (kA hQ hE hnew).add (nB hQ hE hnew)
theorem nC : New (sB o E) [ck o 2, ck o 3] := (kB hQ hE hnew).new2 (fun c hc => by
    have hc' : c = ck o 2 ∨ c = ck o 3 := by simpa using hc
    have e : E.H.c c.name = k := by rcases hc' with rfl | rfl <;> exact hk hQ (by dec)
    show 2 ≤ E.H.c _ ∧ ∀ d ∈ _, E.H.c _ ≤ E.H.c _; rw [e]
    exact ⟨hQ.two, fun d hd => hle hQ (List.mem_of_mem_drop (i := 2) hd)⟩) (by dec) (fun c hc h => by
  have hc' : c = ck o 2 ∨ c = ck o 3 := by simpa using hc
  rcases has_add h with h | ⟨d, hd, h⟩
  · rcases has_add h with h | ⟨d, hd, h⟩
    · rcases hc' with rfl | rfl <;> exact fresh hQ hE hnew (by dec) h
    · cases List.mem_singleton.1 hd; rcases hc' with rfl | rfl <;> revert h <;> dec
  · cases List.mem_singleton.1 hd; rcases hc' with rfl | rfl <;> revert h <;> dec) (by dec)
theorem kC : Knows (sC o E) [ck o 2, ck o 3, ck o 1, ck o 0, eqConst] := (kB hQ hE hnew).add (nC hQ hE hnew)

theorem aA : Known ((sA o E).at k) ⟨[ck o 0, eqConst], fun _ => 2, 2⟩ := (kA hQ hE hnew).at2 hQ.two fun _ hc => hle hQ (List.mem_of_mem_drop (i := 3) hc)
theorem aB : Known ((sB o E).at k) ⟨[ck o 1, ck o 0, eqConst], fun _ => 2, 2⟩ := (kB hQ hE hnew).at2 hQ.two fun _ hc => hle hQ (List.mem_of_mem_drop (i := 2) hc)
theorem aC : Known ((sC o E).at k) ⟨[ck o 2, ck o 3, ck o 1, ck o 0, eqConst], fun _ => 2, 2⟩ := (kC hQ hE hnew).at2 hQ.two fun _ hc => hle hQ hc

omit hE hnew in
theorem hT : E.H.c `Quot = k := hk hQ (i := 0) (by dec)
omit hE hnew in
theorem hC : E.H.c `Quot.mk = k := hk hQ (i := 1) (by dec)
omit hE hnew in
theorem hL : E.H.c `Quot.lift = k := hk hQ (i := 2) (by dec)
omit hE hnew in
theorem hI : E.H.c `Quot.ind = k := hk hQ (i := 3) (by dec)

variable {E₀ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} (hE₁ : SigOK E₁) (hle' : (sD o E).Le E₁) (hS : Closed E₁ S)

theorem tyOK : TyOK (sA o E) (quotT o k) where
  mem := List.mem_append_right _ (const_eq ▸ .head _)
  tel := by
    show IsTel ((sA o E).at (E.H.c `Quot)) 1 [] (quotT o 0).tele
    rw [hT hQ]; exact isTel_ok (aA hQ hE hnew) trivial (by dec)
  lvl := by cases o <;> first | exact Nat.zero_lt_one | exact ⟨trivial, Nat.zero_lt_one⟩
  wl := by
    show Within _ (E.H.c `Quot)
    rw [hT hQ]; exact .of_depth (Nat.le_trans (by dec : OwnTheory.depth (lv o) ≤ 2) hQ.two)
  le := Nat.le_of_eq (hT hQ)
  hp := nofun
  idx := nofun
  fields := nofun
  field := nofun

theorem ctOK : CtOK (sA o E) (mkC o k) where
  tel := by
    show IsTel ((sA o E).at (E.H.c `Quot.mk)) 1 [] (mkC o 0).tele
    rw [hC hQ]; exact isTel_ok (aA hQ hE hnew) trivial (by dec)
  res := ⟨lv o, by
    show J ((sA o E).at (E.H.c `Quot.mk)) 1 ((mkC o 0).tele.reverse ++ []) (mkC o 0).res (mkC o 0).res _
    rw [hC hQ]; exact infer_ok (aA hQ hE hnew) (tctx' (aA hQ hE hnew) (Δ := (mkC o 0).tele) (by dec)) (by dec)⟩
  fields := nofun
  args := by
    show Args ((sA o E).at (E.H.c `Quot.mk)) 1 (mkC o 0).tele.reverse .var (quotT o 0).tele (vars (mkC o 0).T.params.length (mkC o 0).fields.length ++ (mkC o 0).idx) (vars (mkC o 0).T.params.length (mkC o 0).fields.length ++ (mkC o 0).idx)
    rw [hC hQ]; exact isArgs_ok (aA hQ hE hnew) (tctx (aA hQ hE hnew) (Δ := (mkC o 0).tele) (by dec)) (by dec)
  le := by show E.H.c `Quot ≤ E.H.c `Quot.mk; rw [hT hQ, hC hQ]; exact Nat.le_refl _
  ph := nofun

theorem liftOK (hv : ∀ i, 0 < v i) : RecOK (sB o E) (sC o E) E₁ S v (liftR o k) where
  tel := by
    show IsTel ((sB o E).at (E.H.c `Quot.lift)) 2 [] (liftR o 0).tele
    rw [hL hQ]; exact isTel_ok (aB hQ hE hnew) trivial (by dec)
  res := ⟨.param 1, by
    show J ((sB o E).at (E.H.c `Quot.lift)) 2 ((liftR o 0).tele.reverse ++ []) (liftR o 0).res (liftR o 0).res _
    rw [hL hQ]; exact infer_ok (aB hQ hE hnew) (tctx' (aB hQ hE hnew) (Δ := (liftR o 0).tele) (by dec)) (by dec)⟩
  F r hr := by
    cases List.mem_singleton.1 hr
    show IsTel ((sB o E).at (E.H.c `Quot.lift)) 2 (liftR o 0).pre.reverse (mkR o 0).F
    rw [hL hQ]; exact isTel_ok (aB hQ hE hnew) (tctx (aB hQ hE hnew) (Δ := (liftR o 0).pre) (by dec)) (by dec)
  b r hr := by
    cases List.mem_singleton.1 hr
    refine ⟨.var 3, ?_⟩
    show J ((sC o E).at (E.H.c `Quot.lift)) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) (mkR o 0).b (mkR o 0).b _
    rw [hL hQ]; exact infer_ok (aC hQ hE hnew) (tctx (aC hQ hE hnew) (Δ := (liftR o 0).pre ++ (mkR o 0).F) (by dec)) (by dec)
  uniq r hr r' hr' _ := (List.mem_singleton.1 hr).trans (List.mem_singleton.1 hr').symm
  one _ _ _ r hr r' hr' := (List.mem_singleton.1 hr).trans (List.mem_singleton.1 hr').symm
  prj _ _ _ h := (h rfl).elim
  prf ls hl _ hk _ r hr i A hA _ := by
    cases List.mem_singleton.1 hr
    cases i with
    | succ i => cases hA
    | zero =>
    cases hA
    match ls, hl with
    | [a, b], hl =>
      have hz : a.eval v = 0 := by
        refine Classical.byContradiction fun h => hk ?_
        have : (((quotT o k).level.inst ((liftR o k).lv [a, b])).eval v) ≠ 0 := by
          cases o
          · show max 1 _ ≠ 0; omega
          · exact h
        unfold TyD.kind; exact (ite_eq_right this).trans (ite_eq_right fun h => nomatch h.1)
      have hf : Fits k (sB o E).M [a, b] := by have := hl.3; rwa [show (sB o E).H.c (liftR o k).name = k from hL hQ] at this
      have aB' := aB hQ hE hnew
      have h1 : J ((sB o E).at k) 2 (liftR o 0).pre.reverse (.var 4) (.var 4) (.sort (.param 0)) := infer_ok aB' (tctx aB' (Δ := (liftR o 0).pre) (by dec)) (by dec)
      have gB := (kB hQ hE hnew).sig
      have hp := (isTel_ok aB' (Δ := (liftR o 0).pre) (n := 2) (Γ := []) trivial (by dec)).instL gB.closed gB.lev (ls := [a, b]) hl.1 hl.2 hl.2 .rfl hf (Θ := []) .nil
      have h2 := h1.instL gB.closed gB.lev (ls := [a, b]) hl.1 hl.2 hl.2 .rfl hf (by simpa using hp.2.ctx) (by simpa using hp.2.var)
      exact .sortc h2 trivial fun v' => congrArg (fun x => [x]) (level_zero hv hz v')
  lsc := ⟨fun l hl => by cases List.mem_singleton.1 hl; exact Nat.zero_lt_two, Nat.one_lt_two⟩

theorem indOK : RecOK (sB o E) (sC o E) E₁ S v (indR o k) where
  tel := by
    show IsTel ((sB o E).at (E.H.c `Quot.ind)) 1 [] (indR o 0).tele
    rw [hI hQ]; exact isTel_ok (aB hQ hE hnew) trivial (by dec)
  res := ⟨.zero, by
    show J ((sB o E).at (E.H.c `Quot.ind)) 1 ((indR o 0).tele.reverse ++ []) (indR o 0).res (indR o 0).res _
    rw [hI hQ]; exact infer_ok (aB hQ hE hnew) (tctx' (aB hQ hE hnew) (Δ := (indR o 0).tele) (by dec)) (by dec)⟩
  F := nofun
  b := nofun
  uniq := nofun
  one := nofun
  prj := nofun
  prf := nofun
  lsc := ⟨fun l hl => by cases List.mem_singleton.1 hl; exact Nat.zero_lt_one, trivial⟩

include hE₁ hle'

theorem ruleOK {M : Nat} : RuleOK (sB o E) (sC o E) E₁ M v (liftR o k) (mkR o k) := by
  have tC : IsTel ((sC o E).at k) 2 [] ((liftR o 0).pre ++ (mkR o 0).F) := isTel_ok (aC hQ hE hnew) trivial (by dec)
  have cC : CtxOK ((sC o E).at k) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) := tctx (aC hQ hE hnew) (Δ := (liftR o 0).pre ++ (mkR o 0).F) (by dec)
  have cB : CtxOK ((sB o E).at k) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) := tctx (aB hQ hE hnew) (Δ := (liftR o 0).pre ++ (mkR o 0).F) (by dec)
  have hC' : ((sC o E).at k).Le (E₁.at k) := (Sig.le_addEqns.trans hle').at (Nat.le_refl _)
  have hres : J ((sC o E).at k) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) ((liftR o 0).res.subst (pushes .var ((mkR o 0).rargs (liftR o 0)))) ((liftR o 0).res.subst (pushes .var ((mkR o 0).rargs (liftR o 0)))) (.sort (.param 1)) :=
    infer_ok (aC hQ hE hnew) cC (by dec)
  have hb : J ((sC o E).at k) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) (mkR o 0).b (mkR o 0).b ((liftR o 0).res.subst (pushes .var ((mkR o 0).rargs (liftR o 0)))) := infer_ok (aC hQ hE hnew) cC (by dec)
  have eL : (sB o E).H.c (liftR o k).name = k := hL hQ
  refine ⟨.head _, rfl, rfl, rfl, rfl, rfl, ⟨.var, ?_⟩, fun i A B hA hB => ?_, ⟨.var, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eL]; exact isArgs_ok (Δ := Tele.instL (mkC o 0).tele [.param 0]) (as := (mkR o 0).cargs (liftR o 0)) (aB hQ hE hnew) cB (by dec)
  · rw [eL]
    cases i with
    | succ i => cases hA
    | zero =>
      cases hA; cases hB
      exact ⟨.param 0, (infer_ok (aC hQ hE hnew) (tctx (aC hQ hE hnew) (Δ := (liftR o 0).pre) (by dec)) (by dec) :
        J ((sC o E).at k) 2 (liftR o 0).pre.reverse (.var 4) (.var 4) (.sort (.param 0))).mono hC'⟩
  · rw [eL]; exact isArgs_ok (Δ := (liftR o 0).tele) (as := (mkR o 0).rargs (liftR o 0)) (aC hQ hE hnew) cC (by dec)
  · rw [eL]; exact hres
  · rw [eL]; exact hb
  · rw [eL]
    have hl : J ((sC o E).at k) 2 ((mkR o 0).F.reverse ++ (liftR o 0).pre.reverse) (apps (.const (liftR o 0).name (Level.params (liftR o 0).univs)) ((mkR o 0).rargs (liftR o 0))) (apps (.const (liftR o 0).name (Level.params (liftR o 0).univs)) ((mkR o 0).rargs (liftR o 0)))
      ((liftR o 0).res.subst (pushes .var ((mkR o 0).rargs (liftR o 0)))) := infer_ok (aC hQ hE hnew) cC (by dec)
    have := J.of_eqn hE₁.closed.at (E := E₁.at k) (q := Quot.eqn) (Δ := (liftR o 0).pre ++ (mkR o 0).F) (hle'.eqns _ (List.mem_append_right _ (.head _)))
      ⟨k, hle'.ht ▸ (hQ.eqn k).2 rfl, params_fit (Nat.le_refl _)⟩ (congrArg Eqn.lhs (eqn_eq (k := 0))).symm (congrArg Eqn.rhs (eqn_eq (k := 0))).symm (tC.mono hC')
      (hres.mono hC') (hl.mono hC') (hb.mono hC')
    exact this
  · show Fits (E.H.c `Quot.mk) (E.H.c `Quot.lift) _
    rw [hC hQ, hL hQ]; exact params_fit (u := 1) (Nat.le_refl _)
  · intro j hj
    rw [eL, eqn_eq, ← hle'.ht] at *
    exact (hQ.eqn j).1 hj

include hS

/-- The quotient constants have values, given values for the constants before them. -/
theorem quot_step (hv : ∀ i, 0 < v i) {I : Itp} (hEM : E.M = E₀.M) (hI : IOK E S I (litV S I v) v) :
    ∃ K, (∀ c, E.Has c → K c = I c) ∧ IOK (sD o E) S K (litV S K v) v ∧ TyVal S v K (quotT o k) ∧ DVal S v K ((mkC o k).dc S v) := by
  have lAB : (sA o E).Le (sB o E) := Sig.le_add
  have lBC : (sB o E).Le (sC o E) := Sig.le_add
  have lC : (sC o E).Le E₁ := Sig.le_addEqns.trans hle'
  have lA : (sA o E).Le E₁ := lAB.trans (lBC.trans lC)
  have gA := (kA hQ hE hnew).sig
  have gB := (kB hQ hE hnew).sig
  have gC := (kC hQ hE hnew).sig
  have hT : TyS (sA o E) E₁ S (quotT o k) := ⟨gA, hE₁, lA, tyOK hQ hE hnew, nofun, nofun, hS, hEM⟩
  have hct := ctOK hQ hE hnew
  obtain ⟨K₁, a1, a2, a3⟩ := types_extend (Ts := [quotT o k]) hE.sig (nA hQ hE hnew) (fun T h T' h' _ => (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm) (hS.mono lA)
    (fun T h => by cases List.mem_singleton.1 h; exact ⟨E₁, hT⟩) hI
  have t1 := a3 (quotT o k) (.head _)
  obtain ⟨K₂, b1, b2, b3⟩ := defs_extend (ds := [(mkC o k).dc S v]) gA (nB hQ hE hnew) (fun d h d' h' _ => (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm) (hS.mono (lBC.trans lC)) a2
    (fun d h => by cases List.mem_singleton.1 h; exact hct.dcok gA (hS.mono lA) _)
  have t2 := t1.old (tyOK hQ hE hnew) gA fun c h => (b1 c h).symm
  have d2 := b3 _ (.head _)
  have hL := liftOK (E₁ := E₁) (S := S) (v := v) hQ hE hnew hv
  have hD := indOK (E₁ := E₁) (S := S) (v := v) hQ hE hnew
  obtain ⟨K₃, c1, c2, c3⟩ := defs_extend (ds := [(liftR o k).dc S v, (indR o k).dc S v]) gB (nC hQ hE hnew) (fun d h d' h' e => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | rfl | exact absurd (show (liftR o k).name = (indR o k).name from e) (by dec : `Quot.lift ≠ `Quot.ind) | exact absurd (show (indR o k).name = (liftR o k).name from e) (by dec : `Quot.ind ≠ `Quot.lift)) (hS.mono lC) b2
    (fun d h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hL.dcok gB gC hE₁ lBC lC hS fun K h => h.2
      · exact hD.dcok gB gC hE₁ lBC lC hS fun K h => h.2)
  have t3 := t2.old ((tyOK hQ hE hnew)) gA fun c h => (c1 c (by obtain ⟨d, h, h'⟩ := h; exact ⟨d, lAB.consts _ h, h'⟩)).symm
  have d3 := hct.old d2 gA gB lAB (List.mem_append_right _ (.head _)) fun c h => (c1 c h).symm
  have hc : CtS (sA o E) E₁ (sC o E) S v K₃ (mkC o k) := ⟨hct, hT, nofun, lBC.consts _ (List.mem_append_right _ (.head _)), gC, lAB.trans lBC, lC, c2, t3, d3, rfl⟩
  refine ⟨K₃, fun c h => ?_, c2.addEqns fun q hq => ?_, t3, d3⟩
  · have h1 : (sA o E).Has c := by obtain ⟨d, h, h'⟩ := h; exact ⟨d, List.mem_append_left _ h, h'⟩
    have h2 : (sB o E).Has c := by obtain ⟨d, h, h'⟩ := h1; exact ⟨d, List.mem_append_left _ h, h'⟩
    exact (c1 c h2).trans ((b1 c h1).trans (a1 c h))
  · cases List.mem_singleton.1 hq
    rw [← eqn_eq (k := k)]
    exact (ruleOK (v := v) hQ hE hnew hE₁ hle').eqnC hL gA gB gC hE₁ lBC lC hS hc (c3 _ (.head _)) (List.mem_append_right _ (.head _)) rfl
end

variable {o}

/-- `sD` has the same members as the signature of the environment with the quotient declaration. -/
theorem sD_same {H : Name → Nat} {M : Nat} {E : Env} : (TE.sg H M (.quot o :: E)).Same (sD o (TE.sg H M E)) := by
  have hc (c : Const) : c ∈ (TE.sg H M (.quot o :: E)).consts ↔ c ∈ (sD o (TE.sg H M E)).consts := by
    show c ∈ Quot.consts o ++ E.consts ↔ c ∈ ((E.consts ++ [ck o 0]) ++ [ck o 1]) ++ [ck o 2, ck o 3]
    rw [consts_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind
  have hq (q : Eqn) : q ∈ (TE.sg H M (.quot o :: E)).eqns ↔ q ∈ (sD o (TE.sg H M E)).eqns := by
    show q ∈ [Quot.eqn] ++ E.eqns ↔ q ∈ E.eqns ++ [Quot.eqn]
    simp only [List.mem_append, or_comm]
  exact ⟨⟨fun c => (hc c).1, fun q => (hq q).1, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩, ⟨fun c => (hc c).2, fun q => (hq q).2, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩⟩

theorem hq_of {H : Name → Nat} (h : ∀ c ∈ Quot.consts o, H c.name = H `Quot) (h' : H `Eq ≤ H `Quot) : Hq o (TE.hts H) (H `Quot + 2) where
  two := Nat.le_add_left _ _
  eq := Nat.add_le_add_right h' 2
  all c hc := congrArg (· + 2) (h c hc)
  eqn j := by
    show j = H (TE.eqnName Quot.eqn) + 2 ↔ _
    rw [show TE.eqnName Quot.eqn = (ck o 2).name by dec, h _ (by dec)]
end Q
end Inj
