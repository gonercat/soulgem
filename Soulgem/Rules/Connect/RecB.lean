module

public import Soulgem.Rules.Connect.GroupText

/-! The block with the texts of the program's recursors: the program's generated recursors are its recursors, and it is near the block of the rules. -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

section
variable (Φ : Table) (r : RawBlock) (S F : DSkel)

/-- The constructor `q`, number `i` of class `k`, with the text of the file and the forms of the first pass. -/
def ctorB (k : Nat × Nat) (i : Nat) (q : Soulgem.Ctor) : LeanRules.Ctor :=
  let x := cutPis q.nfields (ctorText Φ r S k q)
  { name := q.name
    fields := x.1.mapIdx fun j A => ⟨A.shift (S.classes Φ r).length j, .zero,
      (((S.formsAt k i)[j]?).bind (formS r.params (Port.ntypes S Φ r k.1) j)).map fun (γ, k', is) => (γ, (S.classes Φ r).idxOf k', is)⟩
    indices := x.2.spine.2.drop (Port.grp S Φ r k.1).params.length }

def famB (f : Family) (k : Nat × Nat) : Family :=
  { f with
    indices := (cutPis (S.typeAt Φ r k).nindices (tm r.params (S.typeIn Φ r (Port.self r) S.np k (S.typeAt Φ r k)))).1
    ctors := (S.ctorsAt Φ r k).mapIdx (ctorB Φ r S k) }

/-- **The block that the program's recursors belong to.** -/
def recB : Block :=
  let B := blockOf Φ r S F
  { B with
    own := B.own.mapIdx fun p f => famB Φ r S f ((S.classes Φ r).getD p (0, 0))
    nested := B.nested.mapIdx fun p f => famB Φ r S f ((S.classes Φ r).getD (B.own.length + p) (0, 0)) }

end

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E E' : LeanRules.Env}

theorem recB_fams {p : Nat} : (recB Φ r S F).fams[p]? = ((blockOf Φ r S F).fams[p]?).map fun f => famB Φ r S f ((S.classes Φ r).getD p (0, 0)) := by
  simp only [Block.fams, recB]
  by_cases h : p < (blockOf Φ r S F).own.length
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left h, List.getElem?_mapIdx]
  · rw [List.getElem?_append_right (by simpa using h), List.getElem?_append_right (by omega), List.getElem?_mapIdx, List.length_mapIdx]
    rw [show (blockOf Φ r S F).own.length + (p - (blockOf Φ r S F).own.length) = p by omega]

theorem recB_length : (recB Φ r S F).fams.length = (blockOf Φ r S F).fams.length := by simp [Block.fams, recB]

theorem recB_at {f : Family} {k : Nat × Nat} {n : Name} : (famB Φ r S f k).at (recB Φ r S F) n = f.at (blockOf Φ r S F) n := rfl

theorem close_shift {B : Block} {p : Nat} {t : Term} : B.close p (t.shift B.fams.length p) = t := by
  rw [close_ups, shift_eq_subst, subst_subst]
  refine (subst_congr fun v => ?_).trans subst_var
  by_cases h2 : v < p
  · simp only [h2, ite_true, Term.subst, upn_eq]
  · simp only [h2, ite_false, Term.subst, upn_eq, show ¬ v + B.fams.length < p by omega]
    have : TE.clo B (v + B.fams.length - p) = .var (v - p) := by
      simp only [TE.clo, show ¬ v + B.fams.length - p < B.fams.length by omega, ite_false]
      split <;> (congr 1; omega)
    rw [this]
    simp only [Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega

theorem lower_vars {ps : List Name} {m p e np : Nat} {t : Tree} (h : ∀ i, t.reads i → i < e ∨ FormReads S m p (i - e)) (hn : S.np = np) :
    (lower m (p + e) (tm ps t)).shift m (p + e) = tm ps t ∧ (lower m (p + e) (tm ps t)).Below (np + p + e) := by
  subst hn
  have h' : ∀ i, t.reads i → i < p + e ∨ p + e + m ≤ i := fun i hi => by have := h i hi; simp only [FormReads] at this; omega
  have h1 := lower_shift (ps := ps) h'
  refine ⟨h1, below_of_subst (σ := fun i => if i < p + e then .var i else .var (i + m)) (m := p + e + m + S.np) ?_ fun i hi => ?_⟩
  · rw [← shift_eq_subst, h1]
    exact tm_below fun i hi => by have := h i hi; simp only [FormReads] at this; omega
  · rw [ite_eq_right (by omega)]
    show ¬ _ < _; omega

theorem formFits {m p j : Nat} : ∀ {φ : DForm} {e : Nat} {γ k is}, φ.ReadsIn (FormReads S m p) e → φ.LevelsIn r.params → formS r.params m (p + e) φ = some (γ, k, is) →
    (S.classes Φ r)[j]? = some k → Port.FormFits S Φ r m p e φ γ j is
  | .const, _, _, _, _, _, _, h, _ => by cases h
  | .pi A φ, e, γ, k, is, ⟨_, h1, h2⟩, ⟨h3, h4⟩, h, hk => by
    simp only [formS, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨γ', x⟩, h5, rfl, rfl⟩ := h
    obtain ⟨h6, h7⟩ := lower_vars (ps := r.params) h1 rfl
    exact ⟨h3, h6.symm, h7, formFits h2 h4 h5 hk⟩
  | .recur k is', e, γ, _, _, h1, h3, h, hk => by
    cases h
    refine ⟨hk, h3, ?_, fun i hi => ?_⟩
    · rw [List.map_map]
      exact List.map_congr_left fun t ht => (lower_vars (ps := r.params) (h1 t ht).2 rfl).1.symm
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
      exact (lower_vars (ps := r.params) (h1 t ht).2 rfl).2

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D)
include H T

/-- The constructor with the text of the file, read. -/
theorem ctorB_read {p i : Nat} {k : Nat × Nat} {f : Family} {q : Soulgem.Ctor} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hq : (S.ctorsAt Φ r k)[i]? = some q) :
    ctorText Φ r S k q = (recB Φ r S F).ctorType (famB Φ r S f k) (ctorB Φ r S k i q) ∧ (ctorB Φ r S k i q).fields.length = q.nfields ∧
      (ctorB Φ r S k i q).indices.length = (S.typeAt Φ r k).nindices ∧ (ctorText Φ r S k q).LScoped r.params.length := by
  obtain ⟨Δ, is, h1, h2, h3, h4, -⟩ := ctor_read H T hk hf hq
  have G : GroupOK (F := F) E k := group_ok H T hk
  have e : ctorB Φ r S k i q = { name := q.name, fields := Δ.mapIdx fun j A => ⟨A.shift (S.classes Φ r).length j, .zero,
      (((S.formsAt k i)[j]?).bind (formS r.params (Port.ntypes S Φ r k.1) j)).map fun (γ, k', is) => (γ, (S.classes Φ r).idxOf k', is)⟩, indices := is } := by
    unfold ctorB
    rw [h1, ← h2, cutPis_pis]
    simp only [LeanRules.Ctor.mk.injEq, true_and]
    rw [G.at_ p f hk hf, shift_apps, ← apps_append, spine_apps]
    simp [Term.shift, Term.spine]
  have hl : (S.classes Φ r).length = (recB Φ r S F).fams.length := by rw [recB_length, fams_length H, H.flat.count]
  have ht : (recB Φ r S F).types (ctorB Φ r S k i q) = Δ := by
    rw [e]
    refine List.ext_getElem? fun j => ?_
    simp only [Block.types, List.getElem?_mapIdx, Option.map_map]
    cases Δ[j]? with
    | none => rfl
    | some A => simp only [Option.map_some, Function.comp_apply]; rw [hl, close_shift]
  refine ⟨?_, by rw [e]; simpa using h2, by rw [e]; exact h3, h4⟩
  rw [Block.ctorType, ht, h1, recB_at]
  rw [e]; simp only [List.length_mapIdx]; rfl

theorem fits : Port.Fits S Φ r (recB Φ r S F) := by
  have hnp : S.np = (blockOf Φ r S F).params.length := by simp [blockOf]
  refine ⟨H.facts.names, hnp, ?_, fun J hJ => ?_, ?_, fun p k f' hk hf' => ?_⟩
  · obtain ⟨t, R, h1, -, h2⟩ := H.facts.record.first
    have h3 := (H.facts.record.type 0 t h1).1
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
    refine ⟨h3, ?_, tm r.params R, ?_⟩
    · have := (H.levels t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? h1))))).2
      exact h3 ▸ this
    · rw [h2, Port.tm_foldr .pi]
      show _ = pis (S.params.map fun x => tm r.params x.1) _
      rw [List.map_map]; rfl
  · obtain ⟨g, hg⟩ := List.getElem?_of_mem hJ
    refine ⟨fun t ht => ⟨(H.facts.instLevels J hJ).1 t ht, tm_below fun i hi => ?_⟩, (H.facts.instLevels J hJ).2⟩
    have := ((H.facts.groups.insts g J hg).2.1.has t ht).reads i hi
    rwa [base_len H] at this
  · rw [recB_length, fams_length H, H.flat.count]
  · rw [recB_fams, Option.map_eq_some_iff] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    have G : GroupOK (F := F) E k := group_ok H T hk
    obtain ⟨Δ, X, h1, h2, -, -, h3, h4⟩ := type_read H T hk hf
    have hi : (famB Φ r S f k).indices = Δ := by simp only [famB, h1, ← h2, cutPis_pis]
    obtain ⟨k', o, a, e, h5, h6⟩ := fams_get H hf
    cases hk.symm.trans h5
    refine ⟨fun n => (recB_at (F := F)).trans (G.at_ p f hk hf n), by rw [h6]; rfl, by rw [hi, h2], h3, h4, ⟨X, by rw [hi, h1]⟩, by simp [famB], fun i q C hq hC => ?_⟩
    simp only [famB, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq] at hC
    subst hC
    obtain ⟨g1, g2, g3, -⟩ := ctorB_read H T hk hf hq
    obtain ⟨-, -, -, -, -, -, g4, g5, g6⟩ := ctor_read H T hk hf hq
    obtain ⟨C₀, -, -, g7, g8⟩ := H.formsOK.ctor k (List.mem_of_getElem? hk) i q hq
    refine ⟨rfl, g2.symm, by rw [g3, hi, h2], g4, g5, g6, g1, g7.trans g2.symm, fun j φ a hφ ha => ?_⟩
    obtain ⟨-, k1, k2, k3⟩ := g8 j φ hφ
    have : a.recur = (formS r.params (Port.ntypes S Φ r k.1) j φ).map fun (γ, k', is) => (γ, (S.classes Φ r).idxOf k', is) := by
      simp only [ctorB, List.getElem?_mapIdx, Option.map_eq_some_iff] at ha
      obtain ⟨_, -, rfl⟩ := ha
      simp [hφ]
    rw [this]
    have c1 := formS_cls (ps := r.params) (m := Port.ntypes S Φ r k.1) (φ := φ) (k := j)
    cases h7 : formS r.params (Port.ntypes S Φ r k.1) j φ with
    | none =>
      rw [h7] at c1
      cases φ with
      | const => trivial
      | recur => cases c1
      | pi A φ =>
        have : ∀ {φ : DForm}, φ.Rec → φ.cls ≠ none := by
          intro φ
          induction φ with
          | const => exact fun h => h.elim
          | recur => exact fun _ => nofun
          | pi A φ ih => exact fun h => ih h
        exact (this ((g8 j _ hφ).1.elim nofun id) c1).elim
    | some x =>
      obtain ⟨γ, k', is⟩ := x
      rw [h7] at c1
      have c2 : k' ∈ S.classes Φ r := by
        have : ∀ {φ : DForm}, φ.ClassIn (· ∈ S.classes Φ r) → φ.cls = some k' → k' ∈ S.classes Φ r := by
          intro φ
          induction φ with
          | const => exact fun _ => nofun
          | recur => exact fun h e => by cases e; exact h
          | pi A φ ih => exact fun h e => ih h e
        exact this k3 c1
      obtain ⟨j', hj'⟩ := List.getElem?_of_mem c2
      have := formFits (Φ := Φ) (S := S) (r := r) (e := 0) k1 k2 h7 (j := (S.classes Φ r).idxOf k') (by rw [Port.idxOf_get Port.classes_nodup hj']; exact hj')
      cases φ <;> exact this

end

end Soulgem.Conn
