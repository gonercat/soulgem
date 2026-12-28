module

public import Soulgem.Rules.OwnTypedDef
public import Soulgem.Rules.Connect.FlagRun

/-! An environment with all projections to proofs that the rules of format 3.1.0 allow. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open Classical in
/-- The environment `V` with the declaration `d`, and by the older rules with its projections to proofs. -/
noncomputable def grow (older : Bool) (d : LeanRules.Decl) (V : LeanRules.Env) : LeanRules.Env := match d with
  | .induct B => if older = true ∧ B.level.AlwaysProp then .proofProjs B :: .induct B :: V else .induct B :: V
  | d => d :: V

section
variable {o : Bool} {d : LeanRules.Decl} {V : LeanRules.Env}

theorem grow_is (o : Bool) (d : LeanRules.Decl) (V : LeanRules.Env) : grow o d V = d :: V ∨ ∃ B, d = .induct B ∧ o = true ∧ B.level.AlwaysProp ∧ grow o d V = .proofProjs B :: d :: V := by
  unfold grow
  split
  · split
    · next h => exact .inr ⟨_, rfl, h.1, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem grow_has {B : LeanRules.Block} (h : o = true) (h0 : B.level.AlwaysProp) : .proofProjs B ∈ grow o (.induct B) V := by
  rw [grow, if_pos ⟨h, h0⟩]; exact .head _

theorem grow_suffix : d :: V <:+ grow o d V := by
  rcases grow_is o d V with e | ⟨B, -, -, -, e⟩ <;> rw [e]
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

theorem grow_up {x : LeanRules.Decl} (h : x ∈ d :: V) : x ∈ grow o d V := grow_suffix.subset h

theorem grow_back {x : LeanRules.Decl} (h : x ∈ grow o d V) : x ∈ d :: V ∨ ∃ B, x = .proofProjs B := by
  rcases grow_is o d V with e | ⟨B, -, -, -, e⟩ <;> rw [e] at h
  · exact .inl h
  · exact (List.mem_cons.1 h).elim (fun h => .inr ⟨B, h⟩) .inl

theorem grow_consts : (grow o d V).consts = LeanRules.Env.consts (d :: V) := by
  rcases grow_is o d V with e | ⟨B, -, -, -, e⟩ <;> rw [e] <;> rfl
end

end Soulgem.Rules

namespace Soulgem.Own

open Lean (Name)
open LeanRules hiding Ctor Const Decl
open LeanRules.Term LeanRules.Block OwnTheory Laws Needs Conn Rules
open Port (tm lv)

/-- `E` with the projections to proofs of each block, directly after it. -/
noncomputable def full (o : Bool) : LeanRules.Env → LeanRules.Env
  | [] => []
  | .proofProjs _ :: E => full o E
  | d :: E => grow o d (full o E)

/-- As `Built`, with the projections to proofs directly after each block. -/
inductive Grown (o : Bool) : LeanRules.Env → List Decl → Prop
  | nil : Grown o ([]) ([])
  | cons {E us u d} : Grown o E us → States (recordIn us) E u d → Grown o (grow o d E) (u :: us)

section
variable {E V : LeanRules.Env} (s : ∀ d ∈ E, d ∈ V)
include s

theorem Same.type {n : Nat} {Γ : Ctx} {A B : Term} (h : LeanRules.SameType E n Γ A B) : LeanRules.SameType V n Γ A B :=
  h.imp fun _ h => ⟨hasType_mono (Sub.of s) h.1, hasType_mono (Sub.of s) h.2.1, defEq_mono (Sub.of s) h.2.2⟩

theorem Same.term {n : Nat} {Γ : Ctx} {A B : Term} (h : SameTerm E n Γ A B) : SameTerm V n Γ A B :=
  h.imp fun _ h => ⟨hasType_mono (Sub.of s) h.1, hasType_mono (Sub.of s) h.2.1, defEq_mono (Sub.of s) h.2.2⟩

theorem _root_.LeanRules.HeadStep.mono {t u : Term} (h : HeadStep E t u) : HeadStep V t u := by
  induction h with
  | app _ ih => exact .app ih
  | beta => exact .beta
  | zeta => exact .zeta
  | delta h h1 h2 => exact .delta (s _ h) h1 h2

theorem _root_.LeanRules.Shown.mono {N : Nat → Prop} {t : Term} (h : Shown E N t) : Shown V N t := by
  induction h with
  | free h => exact .free h
  | pi h _ ih => exact .pi h ih
  | type h h' => exact .type h h'
  | step h _ ih => exact .step (h.mono s) ih

theorem _root_.LeanRules.ShownCtor.mono {N : Nat → Prop} {t : Term} (h : ShownCtor E N t) : ShownCtor V N t := by
  induction h with
  | field h _ ih => exact .field (h.mono s) ih
  | result h h' => exact .result h h'

theorem ReadsBlock.mono {find : Name → Option RawBlock} {b : RawBlock} {B : Block} (h : ReadsBlock find E b B) : ReadsBlock find V b B := by
  have s' : ∀ d ∈ (.induct B :: E : LeanRules.Env), d ∈ (.induct B :: V : LeanRules.Env) := fun d h => (List.mem_cons.1 h).elim (fun h => h ▸ .head _) fun h => .tail _ (s d h)
  refine { h with types := fun i t f ht hf => ?_, unnested := ?_, typed := fun m hm => ?_, recs := fun R hR => ?_ }
  · obtain ⟨h1, h2⟩ := h.types i t f ht hf
    exact ⟨{ h1 with type := Same.type s h1.type }, h2⟩
  · obtain ⟨b', L, cs, h1, h2, h3⟩ := h.unnested
    refine ⟨b', L, cs, h1, h2, { h3 with types := fun j f hf => ?_, shown := fun j f hf c hc => (h3.shown j f hf c hc).mono s }⟩
    obtain ⟨t, h4, h5⟩ := h3.types j f hf
    exact ⟨t, h4, Same.type s h5⟩
  · obtain ⟨k, h1, h2, h3, h4⟩ := h.typed m hm
    exact ⟨k, h1, h2, h3, Same.type s' h4⟩
  · obtain ⟨j, f, hf, h1⟩ := h.recs R hR
    refine ⟨j, f, hf, { h1 with major := ?_, rules := fun i r hr => ?_ }⟩
    · obtain ⟨g, us, as, js, C, ls, ps, e1, e2, e3, e4, e5⟩ := h1.major
      exact ⟨g, us, as, js, C, ls, ps, e1, e2, e3, e4, e5.1, fun i a b ha hb => (e5.2 i a b ha hb).imp fun _ h => ⟨h.1, Same.term s' h.2⟩⟩
    · obtain ⟨q, c, e, e1, e2, e3, e4, e5, e6⟩ := h1.rules i r hr
      exact ⟨q, c, e, e1, e2, e3, e4, e5, Same.term s' e6⟩

theorem States.mono {find : Name → Option RawBlock} {u : Decl} {d : LeanRules.Decl} (h : States find E u d) : States find V u d := by
  cases h with
  | block h => exact .block (h.mono s)
  | «axiom» h => exact .axiom h
  | «def» h => exact .def h
  | «opaque» h => exact .opaque h
  | thm h => exact .thm h
  | quot => exact .quot

theorem _root_.LeanRules.Decl.OK.mono (hv : containers V = containers E) {o : Bool} : ∀ {d : LeanRules.Decl}, d.OK o E → d.OK o V
  | .axiom .., h => h.imp fun _ => hasType_mono (Sub.of s)
  | .def .., h | .opaque .., h => ⟨h.1.imp fun _ => hasType_mono (Sub.of s), hasType_mono (Sub.of s) h.2⟩
  | .theorem .., h => ⟨hasType_mono (Sub.of s) h.1, hasType_mono (Sub.of s) h.2⟩
  | .quot _, h => ⟨h.1, s _ h.2⟩
  | .proofProjs _, h => ⟨h.1, h.2.1, s _ h.2.2⟩
  | .induct B, h => by
    have m := Sub.of s
    have h : Block.OK o E B := h
    have t : Sub (typesEnv E B) (typesEnv V B) := Sub.of fun d h => List.mem_append.2 ((List.mem_append.1 h).imp id (s d))
    refine show Block.OK o V B from { h with params := tele_up m h.params, indices := fun f hf => tele_up m (h.indices f hf), ctors := fun j f hf c hc => ?_, nested := fun i f hf => ?_ }
    · obtain ⟨h1, h2⟩ := h.ctors j f hf c hc
      refine ⟨fun p a ha => ?_, hasType_mono m h2⟩
      obtain ⟨g1, g2, g3, g4⟩ := h1 p a ha
      refine ⟨hasType_mono m g1, hv ▸ g2, g3, ?_⟩
      cases hr : a.recur with
      | none => rw [hr] at g4; exact g4.imp fun _ => defEq_mono m
      | some x => rw [hr] at g4; exact ⟨g4.1, defEq_mono m g4.2⟩
    · obtain ⟨ls, Ds, B₀, g, h1, N⟩ := h.nested i f hf
      refine ⟨ls, Ds, B₀, g, h1, { N with outer := ⟨s _ N.outer.1, N.outer.2⟩, typed := hasType_mono t N.typed, follows := ?_ }⟩
      intro f hf g hg hi i c c₀ hc hc₀ p a a₀ ha ha₀ γ j is h e1 e2 e3
      obtain ⟨γ₀, j₀, is₀, h₀, k1, k2, k3, k4⟩ := N.follows f hf g hg hi i c c₀ hc hc₀ p a a₀ ha ha₀ γ j is h e1 e2 e3
      exact ⟨γ₀, j₀, is₀, h₀, k1, k2, k3, defEq_mono t k4⟩

end

section
variable {o : Bool}

/-- `full` adds only projections to proofs, and those that the rules allow. -/
theorem full_wf {E : LeanRules.Env} (w : E.WF o) : (full o E).WF o ∧ (∀ d ∈ E, d ∈ full o E) ∧ (∀ d ∈ full o E, d ∈ E ∨ ∃ B, d = .proofProjs B ∧ o = true ∧ B.level.AlwaysProp ∧ .induct B ∈ E) ∧
    (full o E).consts = E.consts ∧ containers (full o E) = containers E ∧ ∀ B, o = true → B.level.AlwaysProp → .induct B ∈ E → .proofProjs B ∈ full o E := by
  induction w with
  | nil => exact ⟨.nil, nofun, nofun, rfl, rfl, nofun⟩
  | @cons E d w k n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have old {d : LeanRules.Decl} (hd : ∀ B, d ≠ .proofProjs B) : full o (d :: E) = grow o d (full o E) := by cases d <;> first | rfl | exact absurd rfl (hd _)
    by_cases hp : ∃ B, d = .proofProjs B
    · obtain ⟨B, rfl⟩ := hp
      refine ⟨h1, fun d hd => ?_, fun d hd => ?_, h4, h5, fun B' h h' hB => (List.mem_cons.1 hB).elim nofun (h6 B' h h')⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact h6 B k.1 k.2.1 k.2.2
        · exact h2 d hd
      · exact (h3 d hd).imp (.tail _) fun ⟨B, h⟩ => ⟨B, h.1, h.2.1, h.2.2.1, .tail _ h.2.2.2⟩
    · rw [old fun B h => hp ⟨B, h⟩]
      have w' : LeanRules.Env.WF o (d :: full o E) := .cons h1 (k.mono h2 h5) (by rw [LeanRules.Env.consts, List.flatMap_cons] at n ⊢; exact (congrArg (fun l => ((d.consts ++ l).map (·.name)).Nodup) h4).mpr n)
      refine ⟨?_, fun x hx => grow_up ((List.mem_cons.1 hx).elim (fun h => h ▸ .head _) fun h => .tail _ (h2 x h)), ?_, ?_, ?_, ?_⟩
      · rcases grow_is o d (full o E) with e | ⟨B, rfl, e1, e2, e⟩ <;> rw [e]
        · exact w'
        · exact .cons w' ⟨e1, e2, .head _⟩ (by cases w' with | cons _ _ h => exact h)
      · intro x hx
        have low {x : LeanRules.Decl} (hx : x ∈ d :: full o E) : x ∈ d :: E ∨ ∃ B, x = .proofProjs B ∧ o = true ∧ B.level.AlwaysProp ∧ .induct B ∈ d :: E := by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .inl (.head _)
          · exact (h3 x hx).imp (.tail _) fun ⟨B, h⟩ => ⟨B, h.1, h.2.1, h.2.2.1, .tail _ h.2.2.2⟩
        rcases grow_is o d (full o E) with e | ⟨B, rfl, e1, e2, e⟩ <;> rw [e] at hx
        · exact low hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inr ⟨B, rfl, e1, e2, .head _⟩
          · exact low hx
      · rw [grow_consts, LeanRules.Env.consts, List.flatMap_cons]; exact congrArg _ h4
      · have : containers (grow o d (full o E)) = containers (d :: full o E) := by rcases grow_is o d (full o E) with e | ⟨B, -, -, -, e⟩ <;> rw [e] <;> rfl
        rw [this, containers, List.flatMap_cons]; exact congrArg _ h5
      · intro B h h' hB
        rcases List.mem_cons.1 hB with rfl | hB
        · exact grow_has h h'
        · exact grow_up (.tail _ (h6 B h h' hB))

theorem Built.grown {E : LeanRules.Env} {us : List Decl} (h : Built E us) (w : E.WF o) : Grown o (full o E) us := by
  induction h with
  | nil => exact .nil
  | proofs _ ih => exact ih (by cases w; assumption)
  | @cons E us u d _ _ s ih =>
    have w : E.WF o := by cases w; assumption
    have : full o (d :: E) = grow o d (full o E) := by cases s <;> rfl
    rw [this]
    exact .cons (ih w) (s.mono (full_wf w).2.1)

end

end Soulgem.Own
