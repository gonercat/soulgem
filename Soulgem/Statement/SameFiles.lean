import Soulgem.Statement.TypedRules
import Soulgem.Statement.Determined

/-! Two files that state the same declarations up to an inductive one: what may differ in the records of that one. -/

namespace Soulgem.OneRecord

open Metalean
open Short hiding Defeq

theorem built_unique {v : Version} {us : List Decl} {ζ : Sigs} {E : Env ζ} {C : Scope ζ} (h : Built @Metalean.Defeq v E C us) :
    ∀ {ζ' : Sigs} {E' : Env ζ'} {C' : Scope ζ'}, Built @Metalean.Defeq v E' C' us →
      (⟨ζ, E, C⟩ : (ζ : Sigs) × Env ζ × Scope ζ) = ⟨ζ', E', C'⟩ := by
  have eq_head {ζ : Sigs} {E : Env ζ} {η η' : Head ζ (.inductive Eq.sig)}
      (e : some (⟨_, η.formerTerm E 0⟩ : Σ k, Expr ζ k 0) = some ⟨_, η'.formerTerm E 0⟩) : η = η' := by
    have h1 := congrArg (fun x => x.bind fun y => tag y.2) e
    simp only [Option.bind_some, Head.formerTerm, tag_lam, IndArgs.ind, tag, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨p, h⟩ := η
    obtain ⟨q, h'⟩ := η'
    obtain rfl : p = q := h1.1
    rfl
  induction h with
  | nil => intro ζ' E' C' h; cases h; rfl
  | snoc _ _ ha _ ih =>
    intro ζ' E' C' h
    cases h with
    | snoc h _ ha' _ =>
      cases ih h
      cases ha with
      | «axiom» h1 => cases ha' with | «axiom» h1' => cases h1.symm.trans h1'; rfl
      | «def» h1 h2 => cases ha' with | «def» h1' h2' => cases h1.symm.trans h1'; cases h2.symm.trans h2'; rfl
      | «opaque» h1 h2 => cases ha' with | «opaque» h1' _ => cases h1.symm.trans h1'; rfl
      | thm h1 h2 => cases ha' with | thm h1' _ => cases h1.symm.trans h1'; rfl
      | quot h1 => cases ha' with | quot h1' => cases eq_head (h1.symm.trans h1'); rfl
      | block h1 => cases ha' with | block h1' => rfl

theorem built_types {v : Version} {us : List Decl} {ζ : Sigs} {E : Env ζ} {C : Scope ζ} (h : Built @Metalean.Defeq v E C us)
    (ht : ∀ ts cs rs, Decl.inductive ts cs rs ∈ us → ts ≠ []) : ∀ {κ} (_ : Head ζ (.inductive κ)), κ.nsorts ≠ 0 := by
  induction h with
  | nil => rintro κ ⟨p, v⟩; cases v
  | snoc _ _ ha _ ih =>
    rintro κ ⟨p, w⟩
    cases w with
    | there w => exact ih (fun ts cs rs h => ht ts cs rs (.tail _ h)) ⟨p, w⟩
    | here =>
      cases ha with
      | @block ts cs rs h =>
        intro h0
        exact ht _ _ _ (.head _) (List.eq_nil_of_length_eq_zero ((Classical.choose_spec h).ntypes.trans h0))

theorem units_block {f : File} {v : Version} {us : List Decl} (h : Units f v us) {ts cs rs} (hu : Decl.inductive ts cs rs ∈ us) :
    ts ≠ [] ∧ (∀ t ∈ ts, t.flags.version = v) ∧ RawBlock.Agrees ⟨ts, cs, rs⟩ ∧ (RawBlock.names ⟨ts, cs, rs⟩).Nodup ∧ (rs.map (·.name)).Nodup := by
  obtain ⟨d, hd, _, hg⟩ := h.only _ hu
  cases hg with
  | @block ts₀ cs₀ rs₀ _ _ _ h1 h2 h3 h4 h5 h6 =>
    have n1 : (Decl.inductive ts₀ cs₀ rs₀).names.Nodup := (List.nodup_flatMap.mp h.once.1).1 _ hd
    have n2 : (declares (.inductive ts cs rs)).Nodup := (List.nodup_flatMap.mp h.once.2).1 _ hu
    refine ⟨h1, fun t ht => h2 t (h4.mem_iff.mp ht), h3, n2, (h6.map _).nodup_iff.mpr ?_⟩
    simp only [Decl.names, Decl.consts, List.map_append, List.map_map] at n1
    exact (List.nodup_append.mp n1).2.1

/-- Two files state the declarations `us`, and after them one inductive declaration each, for which Lean is given the same. Then the two
records of it are the same but for what `SameBlock` leaves out. The hypotheses follow from `Short.Typed`, except that `us` is one list, in
one order, for both files. -/
theorem same_files {f₁ f₂ : File} {v : Version} {us₁ us₂ us : List Decl} {ts cs rs ts' cs' rs'}
    (U₁ : Units f₁ v us₁) (U₂ : Units f₂ v us₂) (s₁ : .inductive ts cs rs :: us ⊆ us₁) (s₂ : .inductive ts' cs' rs' :: us ⊆ us₂)
    {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {C₁ C₂} (B₁ : Built @Short.Defeq v E₁ C₁ (.inductive ts cs rs :: us))
    (B₂ : Built @Short.Defeq v E₂ C₂ (.inductive ts' cs' rs' :: us))
    (hg : RawBlock.given ⟨ts, cs, rs⟩ = RawBlock.given ⟨ts', cs', rs'⟩) :
    ∃ (ζ : Sigs) (E : Env ζ) (C : Scope ζ) (x₁ x₂ : Σ ι, Inductive ζ ι), Built @Short.Defeq v E C us ∧
      ReadsBlock @Metalean.Defeq v E C ⟨ts, cs, rs⟩ x₁ ∧ ReadsBlock @Metalean.Defeq v E C ⟨ts', cs', rs'⟩ x₂ ∧
      SameBlock v E C ⟨ts, cs, rs⟩ ⟨ts', cs', rs'⟩ x₁ x₂ := by
  cases (built_change.1 B₁).1 with
  | snoc b₁ _ a₁ _ =>
  cases (built_change.1 B₂).1 with
  | snoc b₂ _ a₂ _ =>
  cases built_unique b₁ b₂
  cases a₁ with
  | block h₁ =>
  cases a₂ with
  | block h₂ =>
  obtain ⟨x₁, h₁⟩ := h₁
  obtain ⟨x₂, h₂⟩ := h₂
  obtain ⟨B, hE⟩ := built_change.2 b₁
  have old {a b c} (h : Decl.inductive a b c ∈ us) := units_block U₁ (s₁ (.tail _ h))
  obtain ⟨p1, p2, p3, p4, p5⟩ := units_block U₁ (s₁ (.head _))
  obtain ⟨_, _, q3, q4, q5⟩ := units_block U₂ (s₂ (.head _))
  exact ⟨_, _, _, x₁, x₂, B, h₁, h₂, ReadsBlock.determined hE (built_types b₁ fun a b c h => (old h).1)
    (b₁.one_name fun a b c h => (old h).2.2.2) h₁ h₂ p3 q3 p4 q4 p5 q5 p1 p2 hg⟩

end Soulgem.OneRecord
