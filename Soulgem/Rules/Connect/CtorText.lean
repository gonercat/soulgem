module

public import Soulgem.Rules.Connect.FieldsOpen

/-! The type of a constructor, as the program's recursors read it, against the constructors of both blocks. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E E' : LeanRules.Env}

variable (Φ r S) in
/-- The type of the constructor `q` of class `k` below the parameters. -/
def ctorText (k : Nat × Nat) (q : Soulgem.Ctor) : Term := tm r.params (DSkel.restIn (Port.grp S Φ r k.1) q.params q.type)

theorem self_eq : Port.self r = selfLevels r.params := rfl

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

theorem class_type {k : Nat × Nat} (hk : k ∈ S.classes Φ r) : ∃ t, (S.record Φ r k.1).types[k.2]? = some t ∧ S.typeAt Φ r k = t := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hk
  have := (DSkel.class_pos hp).2.1
  exact ⟨_, List.getElem?_eq_getElem this, by simp [DSkel.typeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]⟩

theorem ctorText_own {s : Nat} (hs : s < r.types.length) {q : Soulgem.Ctor} (hq : q ∈ S.ctorsAt Φ r (0, s)) : ctorText Φ r S (0, s) q = tm r.params (r.rest q.type) := by
  have ht := List.getElem?_eq_getElem hs
  have e : S.ctorsAt Φ r (0, s) = r.ctorsOf r.types[s].name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
  rw [e] at hq
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨h1, -⟩ := H.facts.record.ctor s _ i q ht hi
  have h2 := (H.records.record 0).ctor _ (List.getElem_mem hs) q hq
  have h3 : ∀ i, (r.rest q.type).reads i → i < S.np := fun i hi => by
    have h5 := h2.2.1 i hi
    rw [show (S.record Φ r 0).nparams = S.np from np_eq H] at h5; exact h5
  simp only [ctorText, DSkel.restIn, Port.grp, DSkel.groupAt, self_eq, h1, Tree.instL_self]
  rw [tm_put0]
  refine (tm_agree (τ := .var) fun i hi => ?_).trans subst_var
  have h4 := h3 i hi
  rw [Port.tm_argsAt, Port.varsAt_vars (by omega)]
  simp [vars, h4]

theorem ctorText_nest {g s : Nat} {J : DInst} (hJ : S.insts[g]? = some J) (q : Soulgem.Ctor) :
    ctorText Φ r S (g + 1, s) q = (tm r.params (((recordOf Φ r J.head).rest q.type).instL q.params J.levels)).instMany (J.params.map fun t => (tm r.params t).instMany (selves r S)) := by
  simp only [ctorText, DSkel.restIn, Port.grp, DSkel.groupAt, hJ, self_eq, Tree.instL_self, RawLevel.subst_self, List.map_id']
  rw [tm_put0, tm_args, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [Function.comp_apply, tm_put0, instMany]
  refine tm_agree fun i hi => ?_
  have hi := ((H.facts.groups.insts g J hJ).2.1.has t ht).reads i hi
  rw [base_len H] at hi
  have hl : (selves r S).length = r.types.length := by simp [selves]
  unfold DSkel.baseAt
  split
  · next h =>
    have hj : r.types.length - 1 - i < r.types.length := by omega
    rw [List.getElem?_reverse (hl ▸ h), hl]
    simp only [selves, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, tm_apps, tm, List.getD_eq_getElem?_getD]
    rw [Port.varsAt_vars (by omega), show selfLevels r.params = r.params.map .param from rfl, Port.params_of_nodup H.facts.names]; simp
  · next h =>
    rw [List.getElem?_eq_none (by simp [hl]; omega), Port.tm_argsAt, Port.varsAt_vars (by omega), hl]
    simp only [Option.getD_none]
    simp [vars, show i - r.types.length < S.params.length by omega]

/-- **The constructor of the block of the rules is this text**, up to the spelling of levels. -/
theorem ctorText_block {p i : Nat} {k : Nat × Nat} {f : Family} {q : Soulgem.Ctor} {C : LeanRules.Ctor} (hk : (S.classes Φ r)[p]? = some k) (hf : (blockOf Φ r S F).fams[p]? = some f)
    (hq : (S.ctorsAt Φ r k)[i]? = some q) (hC : f.ctors[i]? = some C) : ((blockOf Φ r S F).ctorType f C).EqUpToLevels (ctorText Φ r S k q) := by
  obtain ⟨k', o, a, e, h1, rfl⟩ := fams_get H hf
  cases hk.symm.trans h1
  simp only [famOf, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq] at hC
  obtain ⟨Cs, h2, h3⟩ := H.flat.nctors p _ hk
  have h4 : i < Cs.length := by rw [h3]; exact (List.getElem?_eq_some_iff.1 hq).1
  have hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp [DGroup.ctor, h2, h4]
  rw [hG, Option.getD_some] at hC
  subst hC
  rw [ctorType_eq H hf hG]
  obtain ⟨g, s⟩ := k
  obtain ⟨b1, b2, b3⟩ := DSkel.class_pos hk
  cases g with
  | zero =>
    have b2 : s < r.types.length := b2
    have : p = s := b3.trans (Nat.zero_add s)
    subst this
    rw [ctorText_own H b2 (List.mem_of_getElem? hq), ← H.texts.own p i q _ b2 hq hG]
    exact LeanRules.Term.eqUp_refl
  | succ g =>
    have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g) b1
    have hK : (S.nests Φ r)[g]? = some ⟨recordOf Φ r S.insts[g].head, S.insts[g].levels, S.insts[g].params.map (·.put (ownPut r.typeNames r.params S.np) 0)⟩ := by simp [DSkel.nests, hJ]
    rw [ctorText_nest H hJ, ← H.texts.nest p g s i _ q _ hk hK hq hG, Nest.rest]
    have h5 := spelt_eqL (ps := r.params) (Tree.putL_spelt q.params S.insts[g].levels ((recordOf Φ r S.insts[g].head).rest q.type))
    refine (congrArg (EqUpToLevels · _) ?_).mpr (eqL_instMany (Ds := S.insts[g].params.map fun t => (tm r.params t).instMany (selves r S)) h5)
    rw [tm_put0, instMany]
    refine tm_agree fun j hj => ?_
    have hrec : S.record Φ r (g + 1) = recordOf Φ r S.insts[g].head := by simp [DSkel.record, hJ]
    have h7 := H.records.record (g + 1)
    obtain ⟨t, ht, ht'⟩ := class_type H (List.mem_of_getElem? hk)
    have hq' := List.mem_of_getElem? hq
    rw [DSkel.ctorsAt, ht'] at hq'
    have h8 := (h7.ctor t (List.mem_of_getElem? ht) q hq').2.1 j (by rw [hrec]; exact Tree.reads_putL.1 hj)
    rw [hrec, ← (H.records.inst g _ hJ).1] at h8
    rw [List.getD_eq_getElem?_getD, ← List.map_reverse, ← List.map_reverse]
    simp only [List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa using h8)]
    simp only [Option.map_some, Option.getD_some, tm_ownPut H]

/-- What closes the group `g` of the first block, and its context. -/
theorem side_text (T : Built Φ E D) {g s i : Nat} {J : DInst} (hJ : S.insts[g]? = some J) (hs : s < (recordOf Φ r J.head).types.length) {q : Soulgem.Ctor} (hq : (S.ctorsAt Φ r (g + 1, s))[i]? = some q) :
    ∃ C, J.group.ctor s i = some C ∧
      (ctorText Φ r S (g + 1, s) q).EqUpToLevels ((tm r.params (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (J.group.own.length - 1 - s))).apps C.targets))).subst
        (closing Φ r S F (S.base ++ Cxt.types (g + 1) J.group.own) (J.group.own.length + r.types.length))) := by
  obtain ⟨b', h1, h2, h3, -, -, h4⟩ := (H.facts.groups.insts g J hJ).2.1.block
  have hr : recordOf Φ r J.head = b' := by simp [recordOf, h1]
  have hrec : S.record Φ r (g + 1) = b' := by simp [DSkel.record, hJ, hr]
  rw [hr] at hs
  have ht := List.getElem?_eq_getElem hs
  have e : S.ctorsAt Φ r (g + 1, s) = b'.ctorsOf b'.types[s].name := by simp [DSkel.ctorsAt, DSkel.typeAt, hrec, ht]
  rw [e] at hq
  obtain ⟨G, C, ⟨h5, h6, h7⟩, h8, h9, h10⟩ := h4 s _ i q ht hq
  refine ⟨C, h8, ?_⟩
  have hn : (b'.types.map (·.name)).length = b'.types.length := by simp
  have h11 : b'.rest q.type = G.put (ownPut (b'.types.map (·.name)) q.params b'.nparams) 0 := by
    refine Tree.put_of_own (d := 0) h5 h6 ?_
    rw [Nat.add_zero, h7, hn]; rfl
  have h12 := spelt_eqL (ps := r.params) h10
  simp only [show J.levels.map (·.subst r.params (selfLevels r.params)) = J.levels by simp [RawLevel.subst_self], Tree.instL_self] at h12
  rw [tm_put0] at h12
  rw [ctorText_nest H hJ, hr, h11, Tree.put_instL, tm_put0, instMany, subst_subst]
  refine eqL_trans ?_ (eqL_subst h12 fun _ => LeanRules.Term.eqUp_refl)
  rw [subst_subst]
  refine (congrArg (EqUpToLevels · _) (tm_agree fun j hj => ?_)).mpr LeanRules.Term.eqUp_refl
  have hj := h9 j ((Tree.reads_instL ..).1 hj)
  have hp : J.params.length = b'.nparams := h2.symm
  have hnd : q.params.Nodup ∧ J.levels.length = q.params.length := by
    have h13 := H.records.record (g + 1)
    rw [hrec] at h13
    have h13 := h13.ctor b'.types[s] (List.getElem_mem hs) q (List.mem_of_getElem? hq)
    exact ⟨h13.2.2.2.1, by rw [(H.records.inst g J hJ).2, hr, h13.2.2.1]⟩
  unfold ownPut
  rw [hn, Port.tm_argsAt]
  by_cases h13 : j < b'.types.length
  · have hs' : b'.types.length - 1 - j < b'.types.length := by omega
    rw [ite_eq_left h13]
    have h14 : (List.map (tm r.params) (J.params.map (·.lift J.group.own.length 0) ++ (List.range J.group.own.length).map fun j => Tree.bvar (J.group.own.length - 1 - j))).reverse[j]? = some (.var j) := by
      rw [List.map_append, List.reverse_append, List.getElem?_append_left (by simp; omega)]
      rw [List.getElem?_reverse (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (show J.group.own.length - 1 - j < J.group.own.length by omega), Option.map_some, tm]
      congr 2; omega
    rw [h14, Option.getD_some, Term.subst, closing, ite_eq_left (by omega), group_role H hJ, ite_eq_left (by omega)]
    simp only
    have hC : S.former Φ g (J.group.own.length - 1 - j) = some (.const b'.types[J.group.own.length - 1 - j].name J.levels) := by
      simp [DSkel.former, hJ, h1, List.getElem?_eq_getElem (show J.group.own.length - 1 - j < b'.types.length by omega)]
    have h15 : (Tree.const (b'.types.map (·.name) |>.getD ((b'.types.length) - 1 - j) .anonymous) (q.params.map .param)).instL q.params J.levels = .const b'.types[J.group.own.length - 1 - j].name J.levels := by
      rw [Tree.instL, map_param_subst hnd.1 hnd.2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs']
      simp only [Option.map_some, Option.getD_some, h3]
    rw [former_at H hJ hC, Tree.ownApp, Tree.instL_applied, h15, tm_apps, subst_apps]
    congr 1
    · refine List.ext_getElem (by simp [hp]) fun a ha1 ha2 => ?_
      have ha : a < b'.nparams := by simpa using ha1
      simp only [List.getElem_map, List.getElem_range, Tree.instL, tm, Term.subst]
      rw [List.getElem?_reverse (by simp; omega)]
      simp only [List.length_map, List.getElem?_map]
      rw [show J.params.length - 1 - (b'.nparams - 1 - a) = a by omega, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [ite_eq_right h13]
    have hk : j - b'.types.length < J.params.length := by omega
    simp only [Tree.instL, tm, Term.subst]
    rw [List.map_append, List.reverse_append, List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega), List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.length_range, List.length_reverse, List.getElem?_map, ← h3]
    rw [List.getElem?_eq_getElem (show J.params.length - 1 - (j - b'.types.length) < J.params.length by omega)]
    simp only [Option.map_some, Option.getD_some, tm_lift]
    rw [← base_sub H, shift_eq_subst, subst_subst]
    refine subst_congr fun v => ?_
    simp only [Nat.not_lt_zero, ite_false, Term.subst]
    rw [h3]; exact (group_sub H hJ v).symm

end

end Soulgem.Conn
