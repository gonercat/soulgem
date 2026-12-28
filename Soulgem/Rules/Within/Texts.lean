module

public import Soulgem.Rules.Connect.Leads
public import Soulgem.Rules.Connect.Replaced
public import Soulgem.Rules.OwnTypedDef

/-! The constructors that a run shows are shown over the environment of the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {ps : List Name}

theorem all_pis {b : Term} : ∀ {Δ : LeanRules.Tele}, Kn E (pis Δ b) ↔ (∀ A ∈ Δ, Kn E A) ∧ Kn E b
  | [] => by simp [pis]
  | A :: Δ => by
    show Kn E A ∧ Kn E (pis Δ b) ↔ _
    rw [all_pis (Δ := Δ), List.forall_mem_cons, and_assoc]

section
variable (T : Built Φ E D)
include T

theorem head_tm {t u : Tree} (h : t.HeadStep Φ u) : Kn E (tm ps t) → LeanRules.HeadStep E (tm ps t) (tm ps u) := by
  have put {b a : Tree} : tm ps (b.put (argsAt [a]) 0) = (tm ps b).inst (tm ps a) := by rw [tm_put0, tm_args]; rfl
  induction h with
  | app _ ih => exact fun h => .app (ih h.1)
  | beta => intro _; rw [put]; exact .beta
  | zeta => intro _; rw [put]; exact .zeta
  | @delta a us qs A v u hd hu =>
    intro h
    obtain ⟨h1, -, h3⟩ := def_value T h hd
    obtain ⟨d, k1, k2, -⟩ := h
    obtain ⟨X, h4⟩ := T.defs a (decl_home hd ▸ k2 ▸ T.only d k1) qs A v hd
    have hl : us.length = qs.length := by simpa using h1
    have h5 := Port.tm_instL (ps := ps) (us := us) (rest := ([])) hl (levelsIn_of_lscoped h3.scoped)
    rw [List.append_nil] at h5
    exact .delta h4 h1 (h5 ▸ spelt_eqL (ps := ps) (hu hl))

omit T in
theorem free_tm {N : Nat → Prop} {t : Tree} (h : t.Free N) : (tm ps t).Free N := fun i hi => h i (hasVar_reads.1 hi)

omit T in
theorem under_up {N : Nat → Prop} : upVars N = underOne N := funext fun i => by cases i <;> rfl

theorem shown_tm {N : Nat → Prop} {t : Tree} (h : t.Shown Φ N) : Kn E (tm ps t) → LeanRules.Shown E N (tm ps t) := by
  induction h with
  | free h => exact fun _ => .free (free_tm h)
  | pi h _ ih => exact fun k => .pi (free_tm h) (under_up ▸ ih k.2)
  | type hi ha =>
    intro _
    rw [tm_apps]
    exact .type hi fun a h => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; exact free_tm (ha b hb)
  | step h _ ih => exact fun k => .step (head_tm T h k) (ih (step_tm T h k).2)

theorem shownCtor_tm {N : Nat → Prop} {t : Tree} (h : t.ShownCtor Φ N) : Kn E (tm ps t) → LeanRules.ShownCtor E N (tm ps t) := by
  induction h with
  | field h _ ih => exact fun k => .field (shown_tm T h k.1) (under_up ▸ ih k.2)
  | result hi ha =>
    intro _
    rw [tm_apps]
    exact .result hi fun a h => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; exact free_tm (ha b hb)
end

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

/-- The type of a constructor of the block, over a variable for each family, is the text of the second block. -/
theorem openCtor_eq {p i : Nat} {q : Soulgem.Ctor} {G : DCtor} (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    (blockOf Φ r S F).openCtor p (ctorOf r F p i q G) = tm r.params (F.ctorTree p G) := by
  have h1 : (ctorOf r F p i q G).fields.map (·.type) = G.fields.map (tm r.params) := by
    refine List.ext_getElem? fun j => ?_
    simp only [ctorOf, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl
  rw [Block.openCtor, h1, show (ctorOf r F p i q G).fields.length = G.fields.length by simp [ctorOf], target_eq H hG, DSkel.ctorTree, Port.tm_foldr .pi]
  rfl

omit H in
theorem openCtor_shown {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) {C : LeanRules.Ctor} (hC : C ∈ f.ctors) :
    LeanRules.ShownCtor E (· < (blockOf Φ r S F).fams.length) ((blockOf Φ r S F).openCtor p C) := by
  have w := Q.ctor hf hC
  have kn {j : Nat} {t T : Term} (hj : j ≤ C.fields.length) (h : HasType E r.params.length ((blockOf Φ r S F).ctorCtx C j) t T) : Kn E t :=
    kn_of_cnt (Q.built.ok.cnt ((Q.ctorCtx hf hC hj)) h).1
  have key : Kn E ((blockOf Φ r S F).openCtor p C) := by
    refine all_pis.2 ⟨fun A hA => ?_, kn (Nat.le_refl _) w.target⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hA
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    exact kn (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hj).1) (w.fields j a hj).typed
  obtain ⟨k, o, a, e, h1, rfl⟩ := fams_get Q.rules hf
  obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get Q.rules h1 hC
  rw [openCtor_eq Q.rules h3] at key ⊢
  rw [fams_length Q.rules]
  exact shownCtor_tm Q.built (Q.rules.flatCtors p i G h3).2 key

end

end Soulgem.Conn
