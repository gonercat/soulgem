module

public import Soulgem.Rules.Connect.Opened
public import Soulgem.Rules.Connect.Uniform

/-! The groups of the first block below the parameters: contexts, containers and the fields of each constructor, closed. -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)
open Inj (J SubEq IsTel)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X X' : Inj.Sig} {Con : Inj.TyD → Prop} {Y : Judgements Φ}

theorem types_role {g : Nat} {own : List Tree} {i : Nat} (hi : i < own.length) : Cxt.role (Cxt.types g own) i = some (.type (g, own.length - 1 - i)) := by
  have ho : (Cxt.types g own).length = own.length := by simp [Cxt.types]
  rw [Cxt.role, List.getElem?_reverse (by simpa [ho] using hi), ho]
  simp [Cxt.types, List.getElem?_zipIdx, show own.length - 1 - i < own.length by omega]

theorem ctxOf_types {ps : List Name} {g : Nat} {own : List Tree} : ctxOf ps ((Cxt.types g own).map Prod.fst) = ((own.map (tm ps)).mapIdx fun j A => A.shift j 0).reverse := by
  rw [ctxOf]; congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [Cxt.types, List.map_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_mapIdx, Option.map_map, Nat.zero_add]
  cases own[j]? <;> simp [tm_lift]

theorem ctxOf_append {ps : List Name} {Γ Δ : List Tree} : ctxOf ps (Γ ++ Δ) = ctxOf ps Δ ++ ctxOf ps Γ := by simp [ctxOf]

/-- **What the parts of a block are in a signature that has its types**: the parameters, the families at them, the closed fields and the forms. -/
structure Sits (V : LeanRules.Env) (X X' : Inj.Sig) (Con : Inj.TyD → Prop) (B : Block) : Prop where
  le : X.Le X'
  ready : TE.Ready X' Con
  params : IsTel X' B.univs ([]) B.params
  fam : ∀ f ∈ B.fams, J X' B.univs B.params.reverse (f.at B f.name) (f.at B f.name) (B.famType f)
  ctor : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ C ∈ f.ctors, TE.CtorF X' B B.univs f C
  con : ∀ B₁, .induct B₁ ∈ (.induct B :: V : LeanRules.Env) → ∀ g ∈ B₁.own, ∃ T, Con T ∧ T.name = g.name

theorem Sits.ctx {V : LeanRules.Env} {B : Block} (Q : Sits V X X' Con B) : Inj.CtxOK X' B.univs B.params.reverse := by
  have := Q.params.ctx (Γ := ([])) trivial; rwa [List.append_nil] at this

variable (Φ r S F) in
/-- Class `k` at the block's levels and parameters. -/
def atS (k : Nat × Nat) : Term := match (blockOf Φ r S F).fams[(S.classes Φ r).idxOf k]? with
  | some f => f.at (blockOf Φ r S F) f.name
  | none => .sort .zero

variable (Φ r S F) in
/-- The types of a context replaced by the closed families. -/
def closing (Δ : Cxt) (m i : Nat) : Term := if i < m then match Δ.role i with | some (.type k) => atS Φ r S F k | _ => .sort .zero else .var (i - m)

theorem closing_closes {Δ : Cxt} {m : Nat} (h1 : ∀ i, i < m → ∃ k, Δ.role i = some (.type k)) (h2 : ∀ i k, Δ.role i = some (.type k) → i < m) :
    Closes (atS Φ r S F) Δ m (closing Φ r S F Δ m) :=
  ⟨fun i k h => ⟨h2 i k h, by simp [closing, h2 i k h, h]⟩, h1, fun i hi => by simp [closing, Nat.not_lt.2 hi]⟩

section
variable (H : Delivered Y D c r S F Ms Gs)
include H

theorem atS_eq {p : Nat} {k : Nat × Nat} {f : Family} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f) :
    atS Φ r S F k = f.at (blockOf Φ r S F) f.name := by
  rw [atS, Port.idxOf_get DSkel.classes_nodup hk, hf]

theorem param_role {i : Nat} {k : Nat × Nat} : S.paramCxt.role i ≠ some (.type k) := fun h => by
  simp only [Cxt.role, Option.map_eq_some_iff, DSkel.paramCxt] at h
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_getElem? h1))
  cases h2

theorem base_len : S.base.length = r.types.length + S.params.length := by
  simp [DSkel.base, DSkel.paramCxt, Cxt.types, H.facts.record.ntypes]; omega

theorem base_role {i : Nat} : S.base.role i = if i < r.types.length then some (.type (0, r.types.length - 1 - i)) else S.paramCxt.role (i - r.types.length) := by
  have hl : S.own.length = r.types.length := H.facts.record.ntypes.symm
  rw [DSkel.base, role_append, show (Cxt.types 0 S.own).length = r.types.length by simp [Cxt.types, hl]]
  split
  · next h => rw [types_role (hl ▸ h), hl]
  · rfl

theorem base_closes : Closes (atS Φ r S F) S.base r.types.length (closing Φ r S F S.base r.types.length) :=
  closing_closes (fun i hi => ⟨_, by rw [base_role H, ite_eq_left hi]⟩) fun i k h => by
    by_contra h1
    rw [base_role H, ite_eq_right h1] at h
    exact param_role H h

theorem base_sub {t : Term} : t.subst (closing Φ r S F S.base r.types.length) = t.instMany (selves r S) := by
  refine subst_congr fun i => ?_
  have hl : (selves r S).length = r.types.length := by simp [selves]
  by_cases hi : i < r.types.length
  · rw [closing, ite_eq_left hi, base_role H, ite_eq_left hi]
    have ho : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
    have hj : r.types.length - 1 - i < (blockOf Φ r S F).own.length := by omega
    have hf : (blockOf Φ r S F).fams[r.types.length - 1 - i]? = some (blockOf Φ r S F).own[r.types.length - 1 - i] := by
      rw [Block.fams, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    simp only
    rw [atS_eq H (classes_own (by omega)) hf, List.getElem?_reverse (hl ▸ hi), hl, ← ownTypes_eq H, Block.ownTypes, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · rw [closing, ite_eq_right hi, List.getElem?_eq_none (by simp [hl]; omega), hl]; rfl

variable (Q : Sits E X X' Con (blockOf Φ r S F))
include Q

theorem base_maps : SubEq X' r.params.length (blockOf Φ r S F).params.reverse (ctxOf r.params (S.base.map Prod.fst)) (closing Φ r S F S.base r.types.length)
    (closing Φ r S F S.base r.types.length) := by
  have hl : S.own.length = r.types.length := H.facts.record.ntypes.symm
  have hP : ctxOf r.params (S.paramCxt.map Prod.fst) = (blockOf Φ r S F).params.reverse := by simp [ctxOf, DSkel.paramCxt, blockOf, Function.comp_def]
  rw [DSkel.base, List.map_append, ctxOf_append, ctxOf_types, hP]
  refine sub_types Q.ctx (σ := .var) (SubEq.id Q.ready.cl Q.ctx) (fun i => by rw [List.length_map, hl, closing, ite_eq_right (by omega), Nat.add_sub_cancel]) fun j A hA => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
  obtain ⟨X, hX, rfl⟩ := hA
  have hj : j < r.types.length := hl ▸ (List.getElem?_eq_some_iff.1 hX).1
  obtain ⟨f, hf⟩ : ∃ f, (blockOf Φ r S F).fams[j]? = some f := ⟨_, List.getElem?_eq_getElem (by rw [fams_length H, H.flat.count]; exact Nat.lt_of_lt_of_le hj (own_le H))⟩
  obtain ⟨X', h1, h2⟩ := famType_eq H hf
  rw [H.flat.own j hj, hX] at h1
  cases h1
  rw [subst_var, ← h2, List.length_map, hl, closing, ite_eq_left (by omega), ← DSkel.base, base_role H, ite_eq_left (by omega), show r.types.length - 1 - (r.types.length - 1 - j) = j by omega]
  simp only
  rw [atS_eq H (classes_own hj) hf]
  exact Q.fam f (List.mem_of_getElem? hf)

omit Q in
theorem group_role {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) {i : Nat} : (S.base ++ Cxt.types (g + 1) J.group.own).role i =
    if i < J.group.own.length then some (.type (g + 1, J.group.own.length - 1 - i)) else S.base.role (i - J.group.own.length) := by
  rw [role_append, show (Cxt.types (g + 1) J.group.own).length = J.group.own.length by simp [Cxt.types]]
  split
  · next h => rw [types_role h]
  · rfl

omit Q in
theorem group_closes {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) : Closes (atS Φ r S F) (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length)
    (closing Φ r S F (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length)) :=
  closing_closes (fun i hi => by
    rw [group_role H hJ]; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, by rw [base_role H, ite_eq_left (by omega)]⟩) fun i k h => by
    rw [group_role H hJ] at h
    split at h
    · omega
    · have := ((base_closes H).type _ _ h).1; omega

omit Q in
theorem group_sub {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) (i : Nat) : closing Φ r S F (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length) (i + J.group.own.length) =
    closing Φ r S F S.base r.types.length i := by
  simp only [closing, group_role H hJ, show ¬ i + J.group.own.length < J.group.own.length by omega, ite_false, Nat.add_sub_cancel]
  by_cases hi : i < r.types.length
  · simp only [hi, show i + J.group.own.length < J.group.own.length + r.types.length by omega, ite_true]
  · simp only [hi, show ¬ i + J.group.own.length < J.group.own.length + r.types.length by omega, ite_false]; congr 1; omega

theorem group_maps (T : Built Φ E D) (H' : Delivered (rules Φ E) D c r S F Ms Gs) {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) :
    SubEq X' r.params.length (blockOf Φ r S F).params.reverse (ctxOf r.params ((S.base ++ Cxt.types (g + 1) J.group.own).map Prod.fst))
      (closing Φ r S F (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length))
      (closing Φ r S F (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length)) := by
  rw [List.map_append, ctxOf_append, ctxOf_types]
  refine sub_types Q.ctx (base_maps H Q) (fun i => by rw [List.length_map]; exact group_sub H hJ i) fun j A hA => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
  obtain ⟨X, hX, rfl⟩ := hA
  have hj := (List.getElem?_eq_some_iff.1 hX).1
  obtain ⟨b', h1, h2, h3, -⟩ := (H.facts.groups.insts g J hJ).2.1.block
  have hr : recordOf Φ r J.head = b' := by simp [recordOf, h1]
  have hj' : j < (recordOf Φ r J.head).types.length := by rw [hr, h3]; exact hj
  obtain ⟨b', B₀, gF, t, A', P⟩ := place T H' hJ hj'
  have hp := DSkel.class_get' (S := S) (Φ := Φ) (b := r) (g := g + 1) (s := j) (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.1 hJ).1) (by simpa [DSkel.record, hJ] using hj')
  obtain ⟨f, hf⟩ : ∃ f, (blockOf Φ r S F).fams[S.first Φ r (g + 1) + j]? = some f := ⟨_, List.getElem?_eq_getElem (by rw [fams_length H, H.flat.count]; exact (List.getElem?_eq_some_iff.1 hp).1)⟩
  have h4 := (nest_type H' T hf hp hJ P).1
  cases P.own.symm.trans hX
  rw [base_sub H, ← h4, List.length_map, closing, ite_eq_left (by omega), group_role H hJ, ite_eq_left (by omega), show J.group.own.length - 1 - (J.group.own.length - 1 - j) = j by omega]
  simp only
  rw [atS_eq H hp hf]
  exact Q.fam f (List.mem_of_getElem? hf)

end

end Soulgem.Conn
