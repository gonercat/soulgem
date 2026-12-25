module

public import Soulgem.Checker.Blocks.FlatBlock
public import Soulgem.Checker.Blocks.ShownRaw
public import Soulgem.Checker.Gate.BlocksOk

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {c : Name} {b : RawBlock} {S F : DSkel}

namespace DSkel

def flatNames (S : DSkel) (Φ : Table) (b : RawBlock) : List Name :=
  b.typeNames ++ (List.range ((S.classes Φ b).length - b.types.length)).map b.auxName

namespace Facts

variable (hS : S.Facts Φ D c b)
include hS

theorem types_pos : 0 < b.types.length := by
  obtain ⟨t, _, h, -⟩ := hS.record.first
  exact (List.getElem?_eq_some_iff.mp h).1

theorem count_le : b.types.length ≤ (S.classes Φ b).length := by
  rw [← hS.nested]; omega

theorem flatNames_length : (S.flatNames Φ b).length = (S.classes Φ b).length := by
  have := hS.count_le
  simp only [flatNames, RawBlock.typeNames, List.length_append, List.length_map, List.length_range]; omega

theorem group {g : Nat} {K : Nest} (hK : (S.nests Φ b)[g]? = some K) : ∃ J, S.insts[g]? = some J ∧ J.head ∈ D ∧ Φ.decl J.head = some (.block K.block) ∧
    K.levels = J.levels ∧ K.args = J.params.map (·.put (ownPut b.typeNames b.params S.np) 0) ∧ K.args.length = K.block.nparams ∧
    K.block.params.length = K.levels.length ∧ 0 < K.block.types.length := by
  simp only [nests, List.getElem?_map, Option.map_eq_some_iff] at hK
  obtain ⟨J, h1, rfl⟩ := hK
  obtain ⟨b', h2, h3, -, h4, -⟩ := hS.inst h1
  obtain ⟨h5, -, -, h6⟩ := hS.groups.insts g J h1
  obtain ⟨h7, s, t, _, _, h8, -⟩ := h6 b' h2
  simp only [h3]
  exact ⟨J, h1, h5, h2, rfl, rfl, by simpa using h4.symm, h7, Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp h8).1⟩

theorem group_type {g s : Nat} {J : DInst} {K : Nest} {A : Tree} {t : IndType} (hJ : S.insts[g]? = some J) (hK : (S.nests Φ b)[g]? = some K) (hA : J.group.own[s]? = some A)
    (ht : K.block.types[s]? = some t) : Spelt (K.rest t.params t.type) (A.put (ownPut b.typeNames b.params S.np) 0) := by
  obtain ⟨J', h1, -, h2, h3, h4, h5, -⟩ := hS.group hK
  cases hJ.symm.trans h1
  obtain ⟨-, ⟨⟨b', k1, k2, -, -, k3, -⟩, -⟩, -⟩ := hS.groups.insts g J hJ
  cases (h2.symm.trans k1)
  obtain ⟨-, k4, k5⟩ := k3 s t A ht hA
  unfold PutAt at k5
  simp only [RawLevel.subst_self, Tree.instL_self, List.map_id'] at k5
  have k6 := k5.puts (W := ownPut b.typeNames b.params S.np) (fun _ => .refl _) 0
  rw [Tree.put_put] at k6
  refine Spelt.trans ?_ k6
  rw [Nest.rest, h3]
  refine ((Tree.putL_spelt _ _ _).puts (fun _ => .refl _) 0).trans (Eq.mp (congrArg (Spelt _) (Tree.put_congr fun i hi => ?_)) (.refl _))
  have hi : i < J.params.length := k4 i (Tree.reads_instL'.mp (by simpa using hi))
  simp [h4, argsAt, List.getD_eq_getElem?_getD, hi]

theorem group_levels {g : Nat} {K : Nest} {t : Const} (hK : (S.nests Φ b)[g]? = some K) (h1 : t.params.length = K.block.params.length) (h2 : t.type.levelsIn t.params) :
    (K.rest t.params t.type).levelsIn b.params := by
  obtain ⟨J, hJ, -, -, h3, h4, -, h5, -⟩ := hS.group hK
  obtain ⟨l1, l2⟩ := hS.instLevels J (List.mem_of_getElem? hJ)
  refine Tree.levelsIn_put (fun i => ?_) (Tree.putL_levels (fun l hl => RawLevel.levelsIn_subst (h3 ▸ l2) (by omega) hl) (RawBlock.levelsIn_rest h2)) 0
  rw [List.getD_eq_getElem?_getD]
  cases e : K.args.reverse[i]? with
  | none => rfl
  | some a =>
    have := List.mem_reverse.mp (List.mem_of_getElem? e)
    rw [h4] at this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp this
    refine Tree.levelsIn_put (fun i => ?_) (l1 a ha) 0
    unfold ownPut
    split
    · exact (Tree.clean_ownApp (N := fun _ => False) _ _ _).levelsIn
    · rfl

theorem names_unnested : (b.unnestedTypes (S.nests Φ b)).map (·.1) = S.flatNames Φ b := by
  have hn := hS.count_le
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < (S.classes Φ b).length
  · obtain ⟨⟨g, s⟩, h⟩ : ∃ k, (S.classes Φ b)[p]? = some k := ⟨_, List.getElem?_eq_getElem hp⟩
    obtain ⟨h1, h2, -⟩ := class_pos h
    obtain ⟨K, hK⟩ := S.groups_some (Φ := Φ) (b := b) h1
    rw [← (groups_get hK).1] at h2
    rw [List.getElem?_map, unnested_get hS.types_pos h hK (List.getElem?_eq_getElem h2)]
    have e : b.typeNames.length = b.types.length := by simp [RawBlock.typeNames]
    unfold flatNames
    by_cases hq : p < b.types.length
    · rw [List.getElem?_append_left (by omega)]
      simp [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := b.typeNames) (i := p) (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_range (by omega), e]
      simp [hq]
  · rw [List.getElem?_eq_none (by rw [List.length_map, unnested_length]; omega), List.getElem?_eq_none (by rw [hS.flatNames_length]; omega)]

theorem aux_mem {j : Nat} (hj : j < (S.classes Φ b).length - b.types.length) : b.auxName j ∈ recNames b.typeNames b.nnested :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by have := hS.nested; omega), rfl⟩)

section
variable (hd : Φ.decl c = some (.block b))
include hd

theorem flatNames_home {n : Name} (h : n ∈ S.flatNames Φ b) : Φ.home n = c := by
  rcases List.mem_append.mp h with h | h
  · exact home_type hd h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact Φ.home_of_declares hd (List.mem_append_right _ (hS.aux_mem (List.mem_range.mp hj)))

omit hd in
theorem mark_mem : b.mark ∈ recNames b.typeNames b.nnested := by
  obtain ⟨t, _, h, -⟩ := hS.record.first
  refine List.mem_append_left _ (List.mem_map.mpr ⟨b.typeNames.headD .anonymous, ?_, rfl⟩)
  cases e : b.types with
  | nil => rw [e] at h; cases h
  | cons t ts => simp [RawBlock.typeNames, e]

theorem mark_home : Φ.home b.mark = c := Φ.home_of_declares hd (List.mem_append_right _ hS.mark_mem)

theorem mark_flat : b.mark ∉ S.flatNames Φ b := fun h => by
  rcases List.mem_append.mp h with h | h
  · exact (List.nodup_append.mp (Φ.names_nodup hd)).2.2 _ (List.mem_append_left _ h) _ hS.mark_mem rfl
  · obtain ⟨j, -, h⟩ := List.mem_map.mp h
    injection h with _ h
    have h := congrArg String.toList h
    simp only [String.toList_append] at h
    exact absurd (congrArg List.length h) (by simp [show (toString "rec_").toList.length = 4 from rfl]; omega)

theorem unmarked_put (hc : c ∉ D) {t : Tree} (h : t.consts Φ ⊆ D) (np : Nat) : b.mark ∉ (t.put (ownPut b.typeNames b.params np) 0).names := fun hn => by
  rcases Tree.names_put hn with hn | ⟨i, -, hn⟩
  · exact hc (hS.mark_home hd ▸ h (Tree.names_consts hn))
  · unfold ownPut at hn
    split at hn
    · next hi =>
      refine hS.mark_flat hd (List.mem_append_left _ ?_)
      rw [Tree.names_ownApp hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · exact hn.elim

theorem unmarked_own (hc : c ∉ D) {s i : Nat} {t : IndType} {k : Ctor} (ht : b.types[s]? = some t) (hk : (b.ctorsOf t.name)[i]? = some k) : b.mark ∉ (b.rest k.type).names := by
  obtain ⟨-, -, C, hC, G0, h3, h4⟩ := hS.record.ctor s t i k ht hk
  have hG := Tree.put_of_own (Ss := b.types.map (·.name)) (d := 0) G0 h3 (by rw [Nat.add_zero, h4, List.length_map]; rfl)
  rw [hG, (hS.record.ctor s t i k ht hk).1]
  exact hS.unmarked_put hd hc (ctorTree_consts hS.groups hC) _

theorem unmarked_param (hc : c ∉ D) {J : DInst} (hJ : J ∈ S.insts) {t : Tree} (ht : t ∈ J.params) (np : Nat) : b.mark ∉ (t.put (ownPut b.typeNames b.params np) 0).names := by
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hJ
  exact hS.unmarked_put hd hc ((hS.groups.insts g J hg).2.1.has t ht).consts np

theorem flatNames_nodup : (S.flatNames Φ b).Nodup := by
  refine List.nodup_append.mpr ⟨typeNames_nodup hd, List.nodup_range.map fun a b h => by injection h with _ h; exact recName_inj h, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact (List.nodup_append.mp (Φ.names_nodup hd)).2.2 _ (List.mem_append_left _ hx) _ (hS.aux_mem (List.mem_range.mp hj)) rfl

end

end Facts

namespace Flat

variable {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Φ D c b) (hd : Φ.decl c = some (.block b))
include X

theorem mark_get {g : Nat} {K' : Nest} (h : Ms[g]? = some K') : ∃ K, (S.nests Φ b)[g]? = some K ∧ K'.block = K.block ∧ K'.levels = K.levels ∧
    K'.args.map (·.unmark b.mark) = K.args := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have l2 : g < (S.nests Φ b).length := X.marks.length_eq ▸ l
  exact ⟨_, List.getElem?_eq_getElem l2, by simpa using X.marks.get l l2⟩

theorem lengths : Ms.length = S.insts.length := by rw [X.marks.length_eq]; simp [nests]

include hS

theorem var {i : Nat} {k : Nat × Nat} (h : S.flatClass F Φ b i = some k) : i < F.own.length ∧ (S.classes Φ b)[F.own.length - 1 - i]? = some k ∧
    F.own.length - 1 - i = S.first Φ b k.1 + k.2 ∧ ownPut (S.flatNames Φ b) b.params b.nparams i =
        Tree.ownApp (if F.own.length - 1 - i < b.types.length then b.typeNames.getD (F.own.length - 1 - i) .anonymous
          else b.auxName (F.own.length - 1 - i - b.types.length)) b.params b.nparams b.nparams := by
  unfold flatClass at h
  split at h
  · next hi =>
    refine ⟨hi, h, (class_pos h).2.2, ?_⟩
    have e := hS.flatNames_length
    have hc := X.count
    rw [ownPut, ite_eq_left (by omega), e, ← hc]
    congr 1
    have h4 : b.typeNames.length = b.types.length := by simp [RawBlock.typeNames]
    rw [List.getD_eq_getElem?_getD, flatNames]
    split
    · next hq => rw [List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
    · next hq =>
      rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_range (by omega), h4]; rfl
  · cases h

include hd in
theorem closers {pl : Place} (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome) :
    RawBlock.Closers (Φ.recordAt pl) (S.flatClass F Φ b) b Ms (S.flatPut F Φ b Ms) (ownPut (S.flatNames Φ b) b.params b.nparams) where
  homes := homes_recordAt pl
  nodup h := typeNames_nodup (recordAt_iff.mp h).2.1
  self n hn := by
    cases h : Φ.recordAt pl n with
    | none => rfl
    | some k => have := (recordAt_iff.mp h).1; rw [home_type hd hn, hc] at this; cases this
  apart := X.apart
  known K' hK' := by
    obtain ⟨g, hg⟩ := List.getElem?_of_mem hK'
    obtain ⟨K, hK, e1, -, e3⟩ := X.mark_get hg
    obtain ⟨J, -, h2, h3, -, -, h4, -, h5⟩ := hS.group hK
    obtain ⟨n, hn⟩ : ∃ n, n ∈ K.block.typeNames := ⟨_, List.mem_map_of_mem (List.getElem_mem h5)⟩
    refine ⟨⟨n, recordAt_iff.mpr (by rw [home_type h3 hn, e1]; exact ⟨hD _ h2, h3, hn⟩)⟩, by rw [e1, ← h4, ← e3, List.length_map], ?_⟩
    obtain ⟨a, ha, m, hm, h6⟩ := X.named K (List.mem_of_getElem? hK)
    rw [← e3] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact ⟨a', ha', m, hm, (Tree.mem_unmark (r := b.mark) (fun e => hS.mark_flat hd (List.mem_append_left _ (e ▸ hm))) a').mp h6⟩
  plain i h := by
    have hc := X.count
    unfold flatClass at h
    split at h
    · next hi => exact absurd (List.getElem?_eq_none_iff.mp h) (by omega)
    · next hi =>
      have e := hS.flatNames_length
      rw [flatPut, ite_eq_right hi, ownPut, ite_eq_right (by omega), e, ← hc]
      exact ⟨rfl, _, rfl⟩
  own i s h := by
    obtain ⟨h1, h2, h4, h5⟩ := X.var hS h
    obtain ⟨-, h3, -⟩ := class_pos h2
    have h3 : s < b.types.length := h3
    rw [show F.own.length - 1 - i = s by rw [h4]; exact Nat.zero_add _, ite_eq_left h3] at h5
    have hW : S.flatPut F Φ b Ms i = .ownApp (b.typeNames.getD s .anonymous) b.params b.nparams b.nparams := by
      rw [flatPut, ite_eq_left h1, standsFor, h2]
    refine ⟨b.typeNames.getD s .anonymous, ?_, h5.trans hW.symm, hW⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [RawBlock.typeNames] using h3)]
    exact List.getElem_mem _
  nest i g s h := by
    obtain ⟨h1, h2, h4, h5⟩ := X.var hS h
    obtain ⟨h6, h3, -⟩ := class_pos h2
    have hg : g < Ms.length := by rw [X.lengths]; exact h6
    have hK := List.getElem?_eq_getElem hg
    obtain ⟨K, e0, e1, -⟩ := X.mark_get hK
    refine ⟨Ms[g], hK, by rw [e1, (groups_get (g := g + 1) (K := K) e0).1]; exact h3, by rw [flatPut, ite_eq_left h1, standsFor, h2]; simp [hK], h5.trans ?_⟩
    have em : Ms.map (·.block.types.length) = (S.nests Φ b).map (·.block.types.length) := by
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_map]
      cases hj : Ms[j]? with
      | none => rw [List.getElem?_eq_none (X.marks.length_eq ▸ List.getElem?_eq_none_iff.mp hj)]
      | some K' => obtain ⟨K, k1, k2, -⟩ := X.mark_get hj; rw [k1, Option.map_some, Option.map_some, k2]
    have e : S.first Φ b (g + 1) = b.types.length + (((Ms.map (·.block.types.length)).take g)).sum := by rw [em, ← List.map_take]; rfl
    dsimp only at h4
    rw [ite_eq_right (by omega), List.map_take]
    congr 2; omega

section
variable (G : F.Groups Φ D b.params (selfLevels b.params)) {pl : Place} (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome)
include G hc hD

include hd in
theorem unmarked {p i : Nat} {k : Nat × Nat} {T : Tree} (hp : (S.classes Φ b)[p]? = some k) (hT : (Gs p)[i]? = some T) :
    ∃ C, DGroup.ctor ⟨F.own, F.ctors⟩ p i = some C ∧ (F.ctorTrees p)[i]? = some (F.ctorTree p C) ∧ T.unmark b.mark = F.ctorTree p C ∧ T.FreeFns b.mark ∧ c ∉ (F.ctorTree p C).consts Φ := by
  have fresh : c ∉ D := fun h => by have := hD c h; rw [hc] at this; cases this
  obtain ⟨h1, h2⟩ := X.marked p k hp
  have hi := (List.getElem?_eq_some_iff.mp hT).1
  have h3 := List.getElem?_eq_getElem (h1 ▸ hi)
  obtain ⟨Cs, h4, -⟩ := X.nctors p k hp
  have h5 : i < Cs.length := by rw [h1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h4] at hi; exact hi
  have h6 : (F.ctorTrees p)[i]? = some (F.ctorTree p Cs[i]) := by
    rw [ctorTrees, List.getElem?_map, List.getD_eq_getElem?_getD, h4, Option.getD_some, List.getElem?_eq_getElem h5]; rfl
  have hC : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp only [DGroup.ctor, h4, Option.bind_some]; exact List.getElem?_eq_getElem h5
  have hf : c ∉ (F.ctorTree p Cs[i]).consts Φ := fun h => fresh (ctorTree_consts G hC h)
  have hm : b.mark ∉ (F.ctorTree p Cs[i]).names := fun h => hf (hS.mark_home hd ▸ Tree.names_consts h)
  refine ⟨Cs[i], hC, h6, ?_⟩
  rcases h2 i T _ hT h6 with rfl | ⟨h, h'⟩
  · exact ⟨Tree.unmark_self _ hm, Tree.freeFns_of hm, hf⟩
  · exact ⟨h, h', hf⟩

omit X hS G hc hD in
theorem flatCtors_mem {g i : Nat} (hg : g ≤ S.insts.length) {gs} (hgs : gs ∈ S.flatCtors Φ b Gs g) {T : Tree} (hT : gs[i]? = some T) :
    ∃ p k, (S.classes Φ b)[p]? = some k ∧ (Gs p)[i]? = some T := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hgs
  exact ⟨_, _, class_get' hg (List.mem_range.mp hs), hT⟩

end

end Flat

def restOf (S F : DSkel) (Φ : Table) (b : RawBlock) (Ms : List Nest) (Gs : Nat → List Tree) (k : Ctor) : Tree :=
  (((Gs (b.typeNames.idxOf k.induct))[((b.ctorsOf k.induct).map (·.name)).idxOf k.name]?).map (·.put (S.flatPut F Φ b Ms) 0)).getD (b.rest k.type)

def marked (S F : DSkel) (Φ : Table) (b : RawBlock) (Ms : List Nest) (Gs : Nat → List Tree) : RawBlock :=
  { b with ctors := b.ctors.map fun k => { k with type := Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type } }

theorem marked_ctorsOf {Ms : List Nest} {Gs : Nat → List Tree} (n : Name) : (S.marked F Φ b Ms Gs).ctorsOf n =
    (b.ctorsOf n).map fun k => { k with type := Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type } := by
  simp only [RawBlock.ctorsOf, marked, List.filter_map]; rfl

namespace Flat

variable {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Φ D c b) (hd : Φ.decl c = some (.block b))
include X hS hd

omit hS in
theorem restOf_eq {s i : Nat} {t : IndType} {k : Ctor} (ht : b.types[s]? = some t) (hk : (b.ctorsOf t.name)[i]? = some k) :
    ∃ C, (Gs s)[i]? = some C ∧ S.restOf F Φ b Ms Gs k = C.put (S.flatPut F Φ b Ms) 0 := by
  have hs := (List.getElem?_eq_some_iff.mp ht).1
  have hcl : (S.classes Φ b)[s]? = some (0, s) := by have := class_get' (S := S) (Φ := Φ) (b := b) (g := 0) (Nat.zero_le _) hs; rwa [show S.first Φ b 0 = 0 from rfl, Nat.zero_add] at this
  obtain ⟨Cs, h1, h2⟩ := X.nctors _ _ hcl
  have e : S.ctorsAt Φ b (0, s) = b.ctorsOf t.name := by simp [ctorsAt, typeAt, record, ht]
  rw [e] at h2
  have hi := (List.getElem?_eq_some_iff.mp hk).1
  have hin : k.induct = t.name := by simpa [RawBlock.ctorsOf] using (List.mem_filter.mp (List.mem_of_getElem? hk)).2
  have e1 : b.typeNames.idxOf k.induct = s := by
    rw [hin]; exact nodup_idx (typeNames_nodup hd) (by simp [RawBlock.typeNames, ht])
  have hn : ((b.ctorsOf t.name).map (·.name)).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (Φ.names_nodup hd)).1).2.1.sublist (List.filter_sublist.map _)
  have e2 : ((b.ctorsOf k.induct).map (·.name)).idxOf k.name = i := by rw [hin]; exact nodup_idx hn (by simp [hk])
  have hG : i < (Gs s).length := by rw [(X.marked _ _ hcl).1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h1]; exact h2 ▸ hi
  have hC := List.getElem?_eq_getElem hG
  refine ⟨_, hC, ?_⟩
  simp only [restOf, e1, e2, Option.getD_some, hC, Option.map_some]

omit X hd in
theorem _root_.Soulgem.DSkel.Facts.ctor_cut {s i : Nat} {t : IndType} {k : Ctor} (ht : b.types[s]? = some t) (hk : (b.ctorsOf t.name)[i]? = some k) :
    ∃ x, k.type.cut b.nparams = some (x, b.rest k.type) := by
  obtain ⟨-, ⟨Ds, h1, h2, -⟩, -⟩ := hS.record.ctor s t i k ht hk
  generalize b.rest k.type = R at h1 ⊢
  rw [hS.record.nparams, ← List.length_map (f := Prod.fst), ← h2, h1]
  exact ⟨_, Tree.foldr_cut _ _⟩

theorem marked_rest {s i : Nat} {t : IndType} {k : Ctor} (ht : b.types[s]? = some t) (hk : (b.ctorsOf t.name)[i]? = some k) :
    ∃ C, (Gs s)[i]? = some C ∧ (S.marked F Φ b Ms Gs).rest (Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type) = C.put (S.flatPut F Φ b Ms) 0 ∧
      (Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type).unmarkRest b.mark b.nparams = k.type ∧
      (C.put (S.flatPut F Φ b Ms) 0).unmark b.mark = b.rest k.type := by
  obtain ⟨C, hC, e⟩ := X.restOf_eq hd ht hk
  obtain ⟨x, hx⟩ := hS.ctor_cut ht hk
  have e1 : S.ctorsAt Φ b (0, s) = b.ctorsOf t.name := by simp [ctorsAt, typeAt, record, ht]
  have h3 := X.ownTexts s i k C (List.getElem?_eq_some_iff.mp ht).1 (e1 ▸ hk) hC
  obtain ⟨h1, h2⟩ := Tree.cut_setRest (r := b.mark) (u := S.restOf F Φ b Ms Gs k) hx
  refine ⟨C, hC, ?_, h2 (by rw [e]; exact h3.symm), h3⟩
  rw [RawBlock.rest, show (S.marked F Φ b Ms Gs).nparams = b.nparams from rfl, h1, ← e]; rfl

theorem marked_unmark : (S.marked F Φ b Ms Gs).unmark b.mark = b := by
  have key : (b.ctors.map fun k => { k with type := Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type }).map
      (fun k => { k with type := k.type.unmarkRest b.mark b.nparams }) = b.ctors := by
    rw [List.map_map]
    refine (List.map_congr_left fun k hk => ?_).trans (List.map_id _)
    obtain ⟨t, ht, h1⟩ := hS.record.owner k hk
    obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨hk, by simpa using h1⟩ : k ∈ b.ctorsOf t.name)
    obtain ⟨C, -, -, h2, -⟩ := X.marked_rest hS hd hs hi
    simp only [Function.comp_apply, h2, id]
  exact congrArg (fun cs => { b with ctors := cs }) key

theorem marked_texts {g : Nat} {K : Nest} (hK : ((S.marked F Φ b Ms Gs).self :: Ms)[g]? = some K) :
    RawBlock.ctorTexts K = (S.flatCtors Φ b Gs g).map (·.map (·.put (S.flatPut F Φ b Ms) 0)) := by
  have key {s : Nat} {t : IndType} (hg : g ≤ S.insts.length) (hr : (S.record Φ b g).types[s]? = some t) {f : Ctor → Tree}
      (hf : ∀ (i : Nat) q C, ((S.record Φ b g).ctorsOf t.name)[i]? = some q → (Gs (S.first Φ b g + s))[i]? = some C →
        f q = C.put (S.flatPut F Φ b Ms) 0) :
      ((S.record Φ b g).ctorsOf t.name).map f = (Gs (S.first Φ b g + s)).map (·.put (S.flatPut F Φ b Ms) 0) := by
    have hcl := class_get' hg (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨Cs, h1, h2⟩ := X.nctors _ _ hcl
    have e : S.ctorsAt Φ b (g, s) = (S.record Φ b g).ctorsOf t.name := by simp [ctorsAt, typeAt, hr]
    rw [e] at h2
    have h5 : (Gs (S.first Φ b g + s)).length = Cs.length := by rw [(X.marked _ _ hcl).1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h1]; rfl
    refine List.ext_getElem (by simp [h2, h5]) fun i h3 h4 => ?_
    simp only [List.length_map] at h3 h4
    simp only [List.getElem_map]
    exact hf i _ _ (List.getElem?_eq_getElem h3) (List.getElem?_eq_getElem h4)
  cases g with
  | zero =>
    cases hK
    refine List.ext_getElem (by simp [RawBlock.ctorTexts, flatCtors, record, RawBlock.self, DSkel.marked]) fun s h4 h5 => ?_
    have h4 : s < b.types.length := by simpa [RawBlock.ctorTexts, RawBlock.self, DSkel.marked] using h4
    simp only [RawBlock.ctorTexts, flatCtors, List.getElem_map, List.getElem_range]
    have ht := List.getElem?_eq_getElem h4
    refine Eq.trans ?_ (key (Nat.zero_le _) ht (f := fun k => (S.marked F Φ b Ms Gs).self.rest k.params (Tree.setRest (S.restOf F Φ b Ms Gs k) b.nparams k.type))
      fun i q C hq hC => ?_)
    · show ((S.marked F Φ b Ms Gs).ctorsOf _).map _ = _
      rw [marked_ctorsOf, List.map_map]; rfl
    · rw [show S.first Φ b 0 = 0 from rfl, Nat.zero_add] at hC
      obtain ⟨C', h1, h2, -, h3⟩ := X.marked_rest hS hd ht hq
      cases hC.symm.trans h1
      rw [Soulgem.self_rest fun j hj => ?_, h2]
      rw [h2, ← Tree.unmark_reads (r := b.mark), h3] at hj
      exact (hS.own_record.ctor _ (List.mem_of_getElem? ht) q (List.mem_of_getElem? hq)).2.1 j hj
  | succ g =>
    have hK : Ms[g]? = some K := hK
    obtain ⟨K₀, e0, e1, -⟩ := X.mark_get hK
    have hg : g + 1 ≤ S.insts.length := by rw [← X.lengths]; exact (List.getElem?_eq_some_iff.mp hK).1
    have er : K.block = S.record Φ b (g + 1) := e1.trans (groups_get (g := g + 1) (K := K₀) e0).1
    refine List.ext_getElem (by simp [RawBlock.ctorTexts, flatCtors, er]) fun s h4 h5 => ?_
    have h4 : s < (S.record Φ b (g + 1)).types.length := by simpa [RawBlock.ctorTexts, er] using h4
    have ht := List.getElem?_eq_getElem h4
    simp only [RawBlock.ctorTexts, flatCtors, List.getElem_map, List.getElem_range, er]
    refine key hg ht (f := fun k => K.rest k.params k.type) fun i q C hq hC => ?_
    exact X.texts _ g s i K q C (class_get' hg h4) hK (by simpa [ctorsAt, typeAt, ht] using hq) hC

variable (G : F.Groups Φ D b.params (selfLevels b.params)) {pl : Place} (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome)
include G hc hD

theorem unnests : (S.marked F Φ b Ms Gs).Unnests (Φ.recordAt pl) Ms
    (((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b Gs)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0))) := by
  obtain ⟨N, h1, h2, h3⟩ := X.scans
  have C := X.closers hS hd hc hD
  refine RawBlock.unnests_of_scans (b := S.marked F Φ b Ms Gs) (N := N) ⟨C.homes, C.nodup, C.self, C.apart, C.known, C.plain, C.own, C.nest⟩ (fun g K hK => X.marked_texts hS hd hK)
    (fun g hg gs hgs T hT => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hT
      obtain ⟨p, k, hp, hi⟩ := flatCtors_mem (X.lengths ▸ hg) hgs hi
      obtain ⟨C, -, -, h4, h5, h6⟩ := X.unmarked hS hd G hc hD hp hi
      exact ⟨fun m hm h => h6 (home_type hd hm ▸ Tree.names_consts (h4 ▸ (Tree.mem_unmark (r := b.mark) (fun e => hS.mark_flat hd (List.mem_append_left _ (e ▸ hm))) T).mpr h)), h5⟩) h1
    (fun g hg => have ⟨h4, h5⟩ := h3 g (X.lengths ▸ hg)
      ⟨h4, h5.mono fun _ _ _ h => h.mono fun _ _ _ h => h.mono fun _ _ => recordAt_typeRecord⟩) (by rw [X.lengths]; exact h2)

omit hS hd G hc hD in
theorem numbers {ζ : Sigs} {E : Env ζ} {pl : Place} {ι κ : IndSig} {I : Inductive ζ ι} {y : Inductive ζ κ} {vP vT vP' vT'}
    (h : (S.open_ (b := b)).ReadsAt Φ E pl I vP vT) (sz : Sizes S Φ b ι) (h' : (F.skel b.params (selfLevels b.params) b.params).ReadsAt Φ E pl y vP' vT')
    (hr : (∀ j, κ.proj j = false) ∧ κ.elim = false) : κ = ι.flat := by
  have hO : (F.skel b.params (selfLevels b.params) b.params).own.length = F.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have hns : F.own.length = κ.nsorts := by have := h'.own.length; rw [List.length_reverse] at this; omega
  have hnm : κ.nsorts = ι.nmotives := by rw [← hns, X.count, sz.nmotives]
  have cls (j : Fin κ.nsorts) (j' : Fin ι.nmotives) (e : j.val = j'.val) : (S.classes Φ b)[j.val]? = some (clsNo ι.classes[j']) := e ▸ sz.class_get j'
  have type (j : Fin κ.nsorts) (j' : Fin ι.nmotives) (e : j.val = j'.val) : ∃ Cs, F.ctors[j.val]? = some Cs ∧
      Cs.length = (ι.sigOf ι.classes[j'].1).nctors ι.classes[j'].2 ∧ Cs.length = κ.nctors j := by
    obtain ⟨Cs, h1, h2⟩ := X.nctors _ _ (cls j j' e)
    refine ⟨Cs, h1, h2.trans (sz.nctors _).symm, ?_⟩
    obtain ⟨T, hT⟩ : ∃ T, (F.skel b.params (selfLevels b.params) b.params).types[j.val]? = some T := ⟨_, List.getElem?_eq_getElem (h'.types.symm ▸ j.isLt)⟩
    rw [← h'.nctors j T hT]
    rw [types_get', h1, Option.map_some, Option.some.injEq] at hT
    subst hT
    simp
  refine IndSig.eq_flat (h'.lps.symm.trans h.lps) ?_ hnm (fun j j' e => ?_) (fun j j' e => ?_) (fun j j' e c c' ec => ?_) (fun j => ⟨?_, hr.1 j⟩) hr.2 ?_
  · rw [← h'.nparams, ← h.nparams]; simp [skel, withLevels, X.params]
  · obtain ⟨ix, h1, h2⟩ := X.indices _ _ (cls j j' e)
    obtain ⟨Cs, h3, -⟩ := type j j' e
    have hT := types_get' (S := F) (ps := b.params) (ls := selfLevels b.params) (qs := b.params) j.val
    rw [h3, Option.map_some] at hT
    rw [← h'.nindices j, sz.nindices, ← h2, Skel.ixOf, hT]
    simp [List.getD_eq_getElem?_getD, h1, withLevels]
  · obtain ⟨Cs, -, h2, h3⟩ := type j j' e
    exact h3.symm.trans h2
  · obtain ⟨Cs, h1, h2, h3⟩ := type j j' e
    obtain ⟨T, hT⟩ : ∃ T, (F.skel b.params (selfLevels b.params) b.params).types[j.val]? = some T := ⟨_, List.getElem?_eq_getElem (h'.types.symm ▸ j.isLt)⟩
    obtain ⟨K, hK⟩ : ∃ K, T.ctors[c.val]? = some K := ⟨_, List.getElem?_eq_getElem ((h'.nctors j T hT).symm ▸ c.isLt)⟩
    obtain ⟨v, h4, -⟩ := h'.ctors j c T K hT hK
    have h5 : κ.nparams + κ.nsorts + κ.nfields j c = κ.nparams + κ.nsorts + _ := h4.length
    have hC := List.getElem?_eq_getElem (l := Cs) (i := c.val) (by rw [h3]; exact c.isLt)
    rw [types_get', h1, Option.map_some, Option.some.injEq] at hT
    subst hT
    simp only [List.getElem?_map, List.getElem?_zipIdx, hC, Option.map_some, Option.some.injEq] at hK
    subst hK
    simp only [withLevels_fst, List.length_reverse, DCtor.inVars, newVars_length] at h5
    have hq : c.val < (S.ctorsAt Φ b (clsNo ι.classes[j'])).length := by rw [← sz.nctors, ← h2, h3]; exact c.isLt
    have h6 := (X.ctors _ _ c.val _ _ (cls j j' e) (List.getElem?_eq_getElem hq) (by simp only [DGroup.ctor, h1, Option.bind_some]; exact hC)).1
    rw [sz.nfields, ← ec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some, ← h6]
    omega
  · rw [h'.eta]; exact X.eta _
  · rw [← h'.ninsts]; simp [skel, X.insts]

end Flat

namespace Facts

variable (hS : S.Facts Φ D c b) (hd : Φ.decl c = some (.block b))
include hS

variable {ζ : Sigs} {E : Env ζ} {pl : Place} (hE : Builds (theBlocks Φ) E pl) (hc : pl c = none)
include hd hE hc

omit hS hd in
theorem _root_.Soulgem.Table.unmark_record {r : Name} (hr : Φ.home r = c) {a : Name} {k : RawBlock} (h : Φ.decl a = some (.block k)) (ha : (pl a).isSome) : k.unmark r = k := by
  have key : k.ctors.map (fun q => { q with type := q.type.unmarkRest r k.nparams }) = k.ctors := by
    refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
    rw [Tree.unmarkRest_self _ fun hn => ?_, id]
    have := (hE.texts h ha (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq)))).2 _ (Tree.names_consts hn)
    rw [hr, hc] at this; cases this
  exact congrArg (fun cs => { k with ctors := cs }) key

theorem recordAt_unmark (a : Name) : (Φ.recordAt pl a).map (·.unmark b.mark) = Φ.recordAt pl a := by
  cases h : Φ.recordAt pl a with
  | none => rfl
  | some k => rw [Option.map_some, Table.unmark_record hE hc (hS.mark_home hd) (recordAt_iff.mp h).2.1 (recordAt_iff.mp h).1]

end Facts

theorem ownVars_apps {Ss ps : List Name} {np d : Nat} {n : Name} {us : List RawLevel} (h : n ∉ Ss) (as : List Tree) :
    ownVars Ss ps np d ((Tree.const n us).apps as) = (Tree.const n us).apps (as.map (ownVars Ss ps np d)) := by
  have none_ (as : List Tree) : (List.range Ss.length).find? (fun i => decide ((Tree.const n us).apps as = Tree.ownApp (Ss.getD i .anonymous) ps np d)) = none := by
    refine List.find?_eq_none.mpr fun i hi h1 => h ?_
    have h1 := congrArg Tree.head (of_decide_eq_true h1)
    rw [Tree.head_apps, Tree.ownApp_head] at h1
    injection h1 with h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]
    exact List.getElem_mem _
  induction as using List.reverseRecOn with
  | nil => unfold ownVars; rw [none_ []]; rfl
  | append_singleton as a ih =>
    have e : (Tree.const n us).apps (as ++ [a]) = .app ((Tree.const n us).apps as) a := by simp [Tree.apps]
    have h1 := none_ (as ++ [a])
    rw [e] at h1 ⊢
    rw [ownVars, h1]
    dsimp only
    rw [ih]
    simp [Tree.apps]

section
variable {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {I : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}
  (hS : S.Facts Φ D c b) (hd : Φ.decl c = some (.block b)) (hE : Builds (theBlocks Φ) E pl) (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome)
  (hL : b.LevelsOK) (h : (S.open_ (b := b)).ReadsAt Φ E pl I vP vT) (sz : Sizes S Φ b ι)
include hS hd hE hc hD h sz

theorem Facts.reads_nest {g : Fin ι.ninsts} {K : Nest} (hK : (S.nests Φ b)[g.val]? = some K) :
    ReadsNest E (readAt Φ E pl b.params noVal) b ι.nparams ι.nsorts K (I.inst g) := by
  obtain ⟨J, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS.group hK
  have hns : b.typeNames.length = ι.nsorts := by have : ι.nsorts = b.types.length := sz.nsorts none; simp [RawBlock.typeNames, this]
  have hso : S.own.length = ι.nsorts := by rw [← hS.record.ntypes, ← hns]; simp [RawBlock.typeNames]
  have hnp : b.nparams = ι.nparams := hS.np_eq.trans sz.nparams.symm
  have fresh : c ∉ D := fun h => by have := hD c h; rw [hc] at this; cases this
  have hlv : b.params.length = ι.nlevels := h.lps
  have hJ : (S.open_ (b := b)).insts[g.val]? = some (S.openInst b.params (selfLevels b.params) g.val J) := by rw [insts_get, h1]; rfl
  obtain ⟨q1, q2, q3⟩ := h.insts g _ hJ
  have ht : K.block.types.length = (ι.insts g).nsorts := by
    have := sz.nsorts (some g)
    rw [(groups_get (g := g.val + 1) (K := K) hK).1]
    exact this.symm
  refine ⟨ht, fun s => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, K.block.types[s.val]? = some T := ⟨_, List.getElem?_eq_getElem (by rw [ht]; exact s.isLt)⟩
  have hn : K.block.typeNames.getD s.val .anonymous = T.name := by simp [RawBlock.typeNames, List.getD_eq_getElem?_getD, hT]
  have hnT : T.name ∉ b.typeNames := fun hm => by
    have e1 := home_type hd hm
    have e2 := home_type h3 (List.mem_map_of_mem (List.mem_of_getElem? hT))
    exact fresh (by rw [← e1, e2]; exact h2)
  have hF : S.former Φ g.val s.val = some (.const T.name J.levels) := by simp [former, h1, h3, hT]
  obtain ⟨hF', -⟩ := former_skel (S := S) (ps := b.params) (ls := selfLevels b.params) (qs := b.params) hF
  rw [Tree.instL_self] at hF'
  obtain ⟨_, q4⟩ := (S.open_ (b := b)).former_go hE hJ q1 q2 hF'
  rw [Nest.type, hn, ownVars_apps hnT]
  have args : List.Forall₂ (fun a x => readAt Φ E pl b.params noVal (paramVars ι.nparams ι.nsorts ++ List.ofFn fun i : Fin ι.nsorts => .var (i.natAdd ι.nparams)) a = some x)
      (K.args.map (ownVars b.typeNames b.params ι.nparams ι.nparams)) (List.ofFn (I.inst g).params) := by
    have hq := q3.length_eq
    have la : K.args.length = J.params.length := by rw [h5, List.length_map]
    have lq : J.params.length = (ι.insts g).nparams := by simpa [openInst] using hq
    refine List.forall₂_iff_get.mpr ⟨by simp [la, lq], fun i i1 i2 => ?_⟩
    simp only [List.length_map] at i1
    simp only [List.get_eq_getElem, List.getElem_map]
    have i3 : i < J.params.length := la ▸ i1
    have hP := (hS.groups.insts g.val J h1).2.1.has _ (List.getElem_mem i3)
    have hPl := (hS.instLevels J (List.mem_of_getElem? h1)).1 _ (List.getElem_mem i3)
    have ea : K.args[i] = J.params[i].put (ownPut b.typeNames b.params ι.nparams) 0 := by simp only [h5, List.getElem_map, ← hS.np_eq, hnp]
    have hcs : c ∉ (J.params[i]).consts Φ := fun h => fresh (hP.consts h)
    have bl : S.base.length = ι.nsorts + ι.nparams := by simp [base, paramCxt, Cxt.types, hso, sz.nparams, DSkel.np]; omega
    obtain ⟨r1, r2, r3⟩ := ownVars_read (Φ := Φ) (E := E) (pl := pl) (N := Φ.In c) hS.names hlv (typeNames_nodup hd) hns hP.atoms
      (fun j hj => bl ▸ hP.reads j hj) (fun n hn hn' => hcs (home_type hd hn ▸ Tree.names_consts hn')) hPl (fun n hn => home_type hd hn)
      (fun n hn hn' => hcs (hn' ▸ Tree.names_consts hn))
    rw [ea, r1, base_go hS.groups hS.names h hP r2 r3]
    have := List.Forall₂.get q3 (i := i) (by simpa [openInst] using i3) i2
    simp only [List.get_eq_getElem, openInst, List.getElem_map, List.getElem_ofFn] at this ⊢
    exact this
  have hcl : (Tree.const T.name K.levels).levelsIn b.params := by
    rw [h4]; exact List.all_eq_true.mpr (hS.instLevels J (List.mem_of_getElem? h1)).2
  have go' {t : Tree} {x : Expr ζ ι.nlevels (ι.nparams + ι.nsorts)} {bv} (h : readAt Φ E pl b.params noVal bv t = some x) : t.levelsIn b.params ∧
      go (interp (blockTerms Φ) E pl (levelAt b.params)) noVal bv t = some x := readAt_go h
  have lv : ((Tree.const T.name K.levels).apps (K.args.map (ownVars b.typeNames b.params ι.nparams ι.nparams))).levelsIn b.params := by
    refine Tree.levelsIn_apps hcl fun a ha => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact (go' (args.get l (args.length_eq ▸ l))).1
  change readAt Φ E pl b.params noVal _ _ = _
  rw [readAt, ite_eq_left ⟨lv, hS.names, hlv⟩]
  have q5 : go (interp (blockTerms Φ) E pl (levelAt b.params)) noVal (paramVars ι.nparams ι.nsorts ++ List.ofFn fun i : Fin ι.nsorts => .var (i.natAdd ι.nparams))
      (Tree.const T.name K.levels) = some _ := h4 ▸ q4 noVal
  rw [apps_go _ _ _ q5 (args.imp fun _ _ h => (go' h).2)]
  rw [appL_eq_apps _ _ (List.length_ofFn)]
  congr 2
  funext i
  simp [toFn]

end

theorem _root_.Soulgem.DForm.cls_inVars {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} : ∀ {φ : DForm} {Γ : List Tree} {ζ : Sigs} {ι : IndSig}
    {I : Interp ζ ι.nlevels} {n : Nat} {v : Val ζ ι.nlevels n} {ψ}, ReadsForm I v (φ.inVars ps ls r Γ) ψ → φ.cls = ψ.cls.map clsNo
  | .const, _, _, _, _, _, _, _, h => by cases h; rfl
  | .pi _ φ, _, _, _, _, _, _, _, h => by
    cases h with
    | pi _ h => have := DForm.cls_inVars (φ := φ) h; exact this
  | .recur _ _, _, _, _, _, _, _, _, h => by cases h; rfl

theorem _root_.Soulgem.ReadsTele.det {ζ : Sigs} {ℓ n : Nat} {I : Interp ζ ℓ} {v : Val ζ ℓ n} {xs : List (Nat × Tree)} {m : Nat} {v₁ : Val ζ ℓ m} {Δ₁ : Ctx ζ ℓ n m}
    (h : ReadsTele I v xs v₁ Δ₁) : ∀ {m'} {v₂ : Val ζ ℓ m'} {Δ₂ : Ctx ζ ℓ n m'}, ReadsTele I v xs v₂ Δ₂ → m = m' ∧ HEq v₁ v₂ ∧ HEq Δ₁ Δ₂ := by
  induction h with
  | nil => intro _ _ _ h; cases h; exact ⟨rfl, .rfl, .rfl⟩
  | cons x _ ha ih =>
    intro _ _ _ h
    cases h with
    | cons _ h hb =>
      obtain ⟨rfl, e1, e2⟩ := ih h
      cases e1; cases e2
      cases ha.symm.trans hb
      exact ⟨rfl, .rfl, .rfl⟩

theorem forms_cls {ζ : Sigs} {E : Env ζ} {pl : Place} {κ : IndSig} {y : Inductive ζ κ} {vP : Val ζ κ.nlevels κ.nparams} {ps qs : List Name} {ls : List RawLevel}
    (h : (F.skel ps ls qs).ReadsForms Φ E pl y vP) (k : κ.Cls) (c : Fin ((κ.sigOf k.1).nctors k.2)) (f : Fin ((κ.sigOf k.1).nfields k.2 c)) :
    ((F.formsAt (clsNo k) c.val).map DForm.cls)[f.val]? = some ((y.forms k.1 k.2 c f).cls.map clsNo) := by
  obtain ⟨K, h1, h2, h3, h4⟩ := h k c
  obtain ⟨C, Γ, h5⟩ : ∃ C Γ, K = DCtor.inVars ps ls Γ C (F.formsAt (clsNo k) c.val) := by
    obtain ⟨_ | g, s⟩ := k
    · rw [show (clsNo ⟨none, s⟩).1 = 0 from rfl, canon_zero] at h1
      obtain ⟨C, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨C, _, rfl⟩
    · rw [show (clsNo ⟨some g, s⟩).1 = g.val + 1 from rfl, canon_succ] at h1
      obtain ⟨J, h5, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨C, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨C, _, by simp only [formsAt, show (clsNo ⟨some g, s⟩).1 = g.val + 1 from rfl, h5]; rfl⟩
  subst h5
  have h6 := List.getElem?_eq_getElem (l := (DCtor.inVars ps ls Γ C (F.formsAt (clsNo k) c.val)).forms) (i := f.val) (by rw [h2]; exact f.isLt)
  have h7 := h6
  rw [DCtor.forms_get] at h7
  obtain ⟨φ, h8, h9⟩ := Option.map_eq_some_iff.mp h7
  obtain ⟨w, hw⟩ := Pushed.exists (k := f.val) vP ((DCtor.inVars ps ls Γ C (F.formsAt (clsNo k) c.val)).fields.take f.val).reverse (by
    rw [List.length_reverse, List.length_take, h3]; exact Nat.min_eq_left f.isLt.le)
  have h10 := h4 f _ w h6 hw
  rw [← h9] at h10
  rw [List.getElem?_map, h8, Option.map_some, DForm.cls_inVars h10]

section
variable {ζ : Sigs} {E : Env ζ} {pl : Place} {ι : IndSig} {I : Inductive ζ ι} {vP : Val ζ ι.nlevels ι.nparams} {vT : Val ζ ι.nlevels (ι.nparams + ι.nsorts)}
  {y : Inductive ζ ι.flat} {vP' : Val ζ ι.nlevels ι.nparams} {vT' : Val ζ ι.nlevels (ι.nparams + ι.nmotives)}
  {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Φ D c b) (hd : Φ.decl c = some (.block b)) (hE : Builds (theBlocks Φ) E pl) (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome)
  (hL : b.LevelsOK) (h : (S.open_ (b := b)).ReadsAt Φ E pl I vP vT) (sz : Sizes S Φ b ι)
  (G : F.Groups Φ D b.params (selfLevels b.params)) (T : F.Typing Φ D b.params (selfLevels b.params))
  (h' : (F.skel b.params (selfLevels b.params) b.params).ReadsAt Φ E pl y vP' vT')

include X h h' in
theorem Flat.heads : y.params = I.params ∧ y.level = I.level := by
  refine ⟨?_, ?_⟩
  · have h1 := h.params
    have h2 := h'.params
    have e : (F.skel b.params (selfLevels b.params) b.params).params = (S.open_ (b := b)).params := by simp only [skel, X.params]
    rw [e] at h2
    exact eq_of_heq (h2.det h1).2.2
  · rw [← h'.level, ← h.level]
    simp only [skel, X.level]

include X hS hE hD h sz h' G T in
theorem Flat.reads_types (hI : InductiveWF E y) (hx : Exact Φ E pl b I) (l1 : ∀ A ∈ F.own, A.levelsIn b.params)
    (j : Fin ι.nmotives) (t) (ht : (b.unnestedTypes (S.nests Φ b))[j.val]? = some t) : ∃ A, readAt Φ E pl b.params noVal (paramVars ι.nparams 0) t.2 = some A ∧
      SameType (typing E) y.params A ((y.indices j).pi (.sort y.level)) := by
  have hlv : b.params.length = ι.nlevels := h.lps
  have hj : (S.classes Φ b)[j.val]? = some (clsNo ι.classes[j]) := sz.class_get j
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hA := List.getElem?_eq_getElem (l := F.own) (i := j.val) (X.count ▸ hjl)
  have hl := l1 _ (List.mem_of_getElem? hA)
  have r1 := own_go (ι := ι.flat) G T hS.names h' j hA hl
  obtain ⟨p1, p2⟩ := X.heads h h'
  have ty : E[y.params] ⊢ (y.indices j).pi (.sort y.level) typ := Ctx.pi_isType ((hI.indicesTele j).appendCtxWF hI.paramTele.ctxWF) .sortDF
  have ht0 := ht
  rw [RawBlock.unnestedTypes, List.getElem?_mapIdx, Option.map_eq_some_iff] at ht
  obtain ⟨r, hr, rfl⟩ := ht
  dsimp only
  generalize hk : clsNo ι.classes[j] = k at hj
  obtain ⟨g, s⟩ := k
  obtain ⟨g1, g2, g3⟩ := class_pos hj
  obtain ⟨K₀, hK₀⟩ := S.groups_some (Φ := Φ) (b := b) g1
  rw [List.flatMap_cons] at hr
  have hsl : (b.self.block.types.map fun t => b.self.rest t.params t.type).length = b.types.length := List.length_map ..
  have he : S.first Φ b 0 = 0 := rfl
  cases g with
  | zero =>
    have g2 : s < b.types.length := g2
    rw [he, Nat.zero_add] at g3
    have hT := List.getElem?_eq_getElem g2
    rw [List.getElem?_append_left (by omega), List.getElem?_map, g3, show b.self.block.types[s]? = _ from hT, Option.map_some] at hr
    cases hr
    have hns : s < ι.nsorts := by rwa [show ι.nsorts = b.types.length from sz.nsorts none]
    obtain ⟨f, R, A, a1, a2, a3⟩ := hx.types ⟨s, hns⟩ _ hT
    have hp := (hS.record.type s _ hT).1
    have hR : b.rest b.types[s].type = R := by
      rw [RawBlock.rest, hS.np_eq, ← sz.nparams, a1]; rfl
    have ow := (X.own s g2).symm.trans ((congrArg (F.own[·]?) g3.symm).trans hA)
    have r2 := own_go hS.groups hS.typing hS.names h ⟨s, hns⟩ ow hl
    rw [r1] at r2
    rw [self_rest (by rw [hS.np_eq]; exact (hS.type_low hT).2), hR]
    refine ⟨A, hp ▸ a2, ?_⟩
    have a3 : SameType (typing E) I.params A ((I.indices ⟨s, hns⟩).pi (.sort I.level)) := a3
    rw [p1, Option.some.inj r2]
    exact a3
  | succ g =>
    have hs : s < K₀.block.types.length := by rw [(groups_get hK₀).1]; exact g2
    have hT := List.getElem?_eq_getElem hs
    have u1 := unnested_get hS.types_pos hj hK₀ hT
    obtain ⟨J, hJ, -, -, -, -, -, -⟩ := hS.group hK₀
    obtain ⟨A₀, hA₀⟩ : ∃ A₀, J.group.own[s]? = some A₀ := by
      obtain ⟨b', k1, k2, -, -, k3⟩ := hS.inst hJ
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      rw [← k3, ← k2, ← show K₀.block = recordOf Φ b J.head from ?_]
      · exact hs
      · have : (S.nests Φ b)[g]? = some K₀ := hK₀; simp only [nests, List.getElem?_map, hJ, Option.map_some, Option.some.injEq] at this; rw [← this]
    have e := Option.some.inj (hA.symm.trans (X.types _ _ _ J _ hj hJ hA₀))
    have sp := hS.group_type hJ hK₀ hA₀ hT
    rw [← e] at sp
    rw [ht0] at u1
    have u1 := congrArg Prod.snd (Option.some.inj u1)
    dsimp only at u1
    obtain ⟨J₂, -, d1, d2, -⟩ := hS.group hK₀
    have hm : (K₀.block.types[s]).toConst ∈ K₀.block.members := List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
    have l3 := hS.group_levels hK₀ (t := (K₀.block.types[s]).toConst) (hE.params_length d2 (hD _ d1) (List.getElem_mem _)).1 (hE.texts d2 (hD _ d1) hm).1
    refine ⟨_, ?_, .single ty⟩
    rw [u1, ← r1]
    unfold readAt
    rw [ite_eq_left ⟨l3, hS.names, hlv⟩, ite_eq_left ⟨hl, hS.names, hlv⟩]
    exact sp.go _ _ _

include X hS hd sz h' G hc hD in
theorem Flat.reads_ctors (l2 : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → (F.ctorTree s C).levelsIn b.params) {Ss : List Name} (hSs : Ss = S.flatNames Φ b)
    (j : Fin ι.nmotives) (i : Fin (ι.flat.nctors j)) :
    ∃ r, ((((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b F.ctorTrees)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0)))[j.val]?).bind (·[i.val]?) = some r ∧ readAt Φ E pl b.params noVal (paramVars ι.nparams ι.nmotives ++ List.ofFn fun i : Fin ι.nmotives => .var (i.natAdd ι.nparams))
      (ownVars Ss b.params ι.nparams ι.nparams r) =
        some ((y.types.tele j i _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j i))) := by
  subst hSs
  have hO : (F.skel b.params (selfLevels b.params) b.params).own.length = F.own.length := by rw [own_skel, newVars_length]; simp [Cxt.types]
  have hnp : b.nparams = ι.nparams := hS.np_eq.trans sz.nparams.symm
  have fresh : c ∉ D := fun h => by have := hD c h; rw [hc] at this; cases this
  obtain ⟨Cs, h1, h2⟩ := X.nctors _ _ (sz.class_get j)
  have hi : i.val < Cs.length := by rw [h2, ← sz.nctors]; exact i.isLt
  have hC' : DGroup.ctor ⟨F.own, F.ctors⟩ j.val i.val = some Cs[i.val] := by simp only [DGroup.ctor, h1, Option.bind_some]; exact List.getElem?_eq_getElem hi
  have hcs := fun h => fresh (ctorTree_consts G hC' h)
  have e : (((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b F.ctorTrees))[j.val]?) = some (Cs.map (F.ctorTree j.val)) := by
    rw [X.marks.length_eq, flatCtors_get (sz.class_get j), ctorTrees, List.getD_eq_getElem?_getD, h1, Option.getD_some]
  refine ⟨(F.ctorTree j.val Cs[i.val]).put (ownPut (S.flatNames Φ b) b.params ι.nparams) 0, ?_, ctor_reads (ι := ι.flat) (N := Φ.In c) G hS.names h' (hS.flatNames_nodup hd)
    (hS.flatNames_length.trans X.count.symm) j i hC' (fun n hn hn' => hcs (hS.flatNames_home hd hn ▸ Tree.names_consts hn')) (l2 _ _ _ hC')
    (fun n hn => hS.flatNames_home hd hn) (fun n hn hn' => hcs (hn' ▸ Tree.names_consts hn))⟩
  rw [List.getElem?_map, e, Option.map_some, Option.bind_some, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, hnp]
  rfl

include X hS hd hE sz h' G hc hD in
theorem Flat.shows_ctors (l2 : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → (F.ctorTree s C).levelsIn b.params)
    (l3 : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → (F.ctorTree s C).ShownCtor Φ (· < F.own.length))
    (j : Fin ι.nmotives) (i : Fin (ι.flat.nctors j)) : ShownCtor (typing E) E y.ctx (fun v => ι.nparams ≤ v.val)
      ((y.types.tele j i _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j i))) := by
  have fresh : c ∉ D := fun h => by have := hD c h; rw [hc] at this; cases this
  obtain ⟨Cs, h1, h2⟩ := X.nctors _ _ (sz.class_get j)
  have hi : i.val < Cs.length := by rw [h2, ← sz.nctors]; exact i.isLt
  have hC' : DGroup.ctor ⟨F.own, F.ctors⟩ j.val i.val = some Cs[i.val] := by simp only [DGroup.ctor, h1, Option.bind_some]; exact List.getElem?_eq_getElem hi
  have hcs := fun h => fresh (ctorTree_consts G hC' h)
  exact DSkel.ctor_shown (ι := ι.flat) (N := Φ.In c) hE G hS.names h' (hS.flatNames_nodup hd)
    (hS.flatNames_length.trans X.count.symm) j i hC' (fun n hn hn' => hcs (hS.flatNames_home hd hn ▸ Tree.names_consts hn')) (l2 _ _ _ hC')
    (fun n hn => hS.flatNames_home hd hn) (fun n hn hn' => hcs (hn' ▸ Tree.names_consts hn)) (l3 _ _ _ hC')

include X h sz h' in
theorem Flat.reads_forms (j : Fin ι.nmotives) (i) (f) : (I.forms ι.classes[j].1 ι.classes[j].2 i f).cls = (y.forms none j i f).cls.map IndSig.unflat := by
  have h1 := forms_cls h.forms ι.classes[j] i f
  have h2 := forms_cls (κ := ι.flat) h'.forms ⟨none, j⟩ i f
  have hj : (S.classes Φ b)[j.val]? = some (clsNo ι.classes[j]) := sz.class_get j
  obtain ⟨g1, g2, -⟩ := class_pos hj
  obtain ⟨Cs, c1, c2⟩ := X.nctors _ _ hj
  have hi : i.val < (S.ctorsAt Φ b (clsNo ι.classes[j])).length := by rw [← sz.nctors]; exact i.isLt
  have h3 := (X.ctors _ _ i.val _ Cs[i.val] hj (List.getElem?_eq_getElem hi) (by
    simp only [DGroup.ctor, c1, Option.bind_some]; exact List.getElem?_eq_getElem (c2 ▸ hi))).2
  rw [h3, List.getElem?_map] at h1
  rw [List.getElem?_map] at h2
  obtain ⟨φ, h4, h5⟩ := Option.map_eq_some_iff.mp h2
  have h4 : (F.formsAt (0, j.val) i.val)[f.val]? = some φ := h4
  rw [h4, Option.map_some, h5] at h1
  have h6 := Option.some.inj h1
  revert h6
  generalize (I.forms ι.classes[j].1 ι.classes[j].2 i f).cls = u
  generalize (y.forms none j i f).cls = w
  intro h6
  cases w with
  | none => cases u with
    | none => rfl
    | some u => cases h6
  | some w =>
    obtain ⟨_ | g, w⟩ := w
    · have h7 : (S.classes Φ b)[w.val]? = some (clsNo ι.classes[w]) := sz.class_get w
      rw [Option.map_some, Option.bind_some, show (clsNo (ι := ι.flat) ⟨none, w⟩).2 = w.val from rfl, h7] at h6
      cases u with
      | none => cases h6
      | some u => exact congrArg some (clsNo_inj (Option.some.inj h6)).symm
    · exact g.elim0

include X hS hd hE hc hD hL h sz G T in
omit hL in
theorem Flat.unnested (l1 : ∀ A ∈ F.own, A.levelsIn b.params) (l2 : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → (F.ctorTree s C).levelsIn b.params)
    (l3 : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → (F.ctorTree s C).ShownCtor Φ (· < F.own.length)) (l4 : ∀ K ∈ S.nests Φ b, K.block.isK ≠ some true)
    (hx : Exact Φ E pl b I) : Unnested (typing E) E (readAt Φ E pl b.params noVal) b (Φ.recordAt pl) I := by
  obtain ⟨⟨κ, y⟩, ⟨vP', vT', h'⟩, hI, hr⟩ : ∃ x : Σ κ, Inductive ζ κ, (F.skel b.params (selfLevels b.params) b.params).Reads Φ E pl x ∧
      InductiveWF E x.2 ∧ (∀ j, x.1.proj j = false) ∧ x.1.elim = false :=
    have ⟨_, y, h1, h2⟩ := (DSkel.good (qs := b.params) G T).good (fun _ => false) false hE hD
    ⟨⟨_, y⟩, h1, h2, fun _ => rfl, rfl⟩
  obtain rfl := X.numbers h sz h' hr
  obtain ⟨p1, p2⟩ := X.heads h h'
  have hm : Ms.map (·.unmark b.mark) = S.nests Φ b := by
    refine List.ext_getElem (by rw [List.length_map]; exact X.marks.length_eq) fun g h1 h2 => ?_
    have h1 : g < Ms.length := by simpa using h1
    obtain ⟨K, e0, e1, e2, e3⟩ := X.mark_get (List.getElem?_eq_getElem h1)
    obtain ⟨J, -, h3, h4, -⟩ := hS.group e0
    cases (List.getElem?_eq_getElem h2).symm.trans e0
    rw [List.getElem_map, Nest.unmark, e3, e2, e1, Table.unmark_record hE hc (hS.mark_home hd) h4 (hD _ h3)]
  have hcs : ((((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b Gs)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0))).map
      (·.map (·.unmark b.mark))) = ((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b F.ctorTrees)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0)) := by
    rw [List.map_map, List.map_flatMap, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun g hg => ?_)
    have hg : g ≤ S.insts.length := by have := List.mem_range'_1.mp hg; rw [X.lengths] at this; omega
    simp only [flatCtors, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have hp := class_get' hg (List.mem_range.mp hs)
    simp only [Function.comp_apply, List.map_map]
    refine List.ext_getElem (by simp [(X.marked _ _ hp).1]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    obtain ⟨C, -, h3, h4, -⟩ := X.unmarked hS hd G hc hD hp (List.getElem?_eq_getElem h1)
    simp only [List.getElem_map, Function.comp_apply, Tree.unmark_put, h4, Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans h3)]
    refine congrArg (fun W => Tree.put W 0 (F.ctorTree _ C)) (funext fun i => Tree.unmark_self _ fun hn => ?_)
    unfold ownPut at hn
    split at hn
    · next hi =>
      have := Tree.names_ownApp hn
      refine hS.mark_flat hd (this ▸ ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · exact hn.elim
  refine ⟨id, S.marked F Φ b Ms Gs, Ms, _, y, by simpa only [Option.map_id, id_eq] using hS.recordAt_unmark hd hE hc, X.marked_unmark hS hd,
    by simpa only [Option.map_id, id_eq] using X.unnests hS hd G hc hD, ?_⟩
  rw [hm, hcs]
  refine ⟨⟨by rw [sz.ninsts]; simp [nests], fun g K hK => hS.reads_nest hd hE hc hD h sz hK⟩, hI, p1, p2, X.reads_types hS hE hD h sz G T h' hI hx l1,
    X.reads_ctors hS hd hc hD sz G h' l2 (by rw [← hS.names_unnested]), X.reads_forms h sz h',
    X.shows_ctors hS hd hE hc hD sz G h' l2 l3, l4⟩

end

end DSkel

end Soulgem
