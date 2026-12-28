module

public import Soulgem.Checker.Blocks.FlatBlock
public import Soulgem.Checker.Blocks.ShownRaw
public import Soulgem.Checker.Gate.BlocksOk

@[expose] public section

namespace Soulgem

variable {Φ : Table} {Y : Judgements Φ} {D : Set Name} {c : Name} {b : RawBlock} {S F : DSkel}

namespace DSkel

def flatNames (S : DSkel) (Φ : Table) (b : RawBlock) : List Name :=
  b.typeNames ++ (List.range ((S.classes Φ b).length - b.types.length)).map b.auxName

namespace Facts

variable (hS : S.Facts Y D c b)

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
  obtain ⟨b', k1, k2, -, -, k3, -⟩ := (hS.groups.insts g J hJ).2.1.block
  cases (h2.symm.trans k1)
  obtain ⟨-, k4, k5⟩ := k3 s t A ht hA
  unfold PutAt at k5
  simp only [RawLevel.subst_self, Tree.instL_self, List.map_id'] at k5
  have k6 := k5.puts (W := ownPut b.typeNames b.params S.np) (fun _ => .refl _) 0
  rw [Tree.put_put] at k6
  refine Spelt.trans ?_ k6
  rw [Nest.rest, h3]
  refine ((Tree.putL_spelt _ _ _).puts (fun _ => .refl _) 0).trans (Eq.mp (congrArg (Spelt _) (Tree.put_congr fun i hi => ?_)) (.refl _))
  have hi : i < J.params.length := k4 i ((Tree.reads_instL ..).mp (by simpa using hi))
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

section

variable (hd : Φ.decl c = some (.block b))

include hd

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
  rcases (Tree.names_part.put _ _).mp hn with hn | ⟨i, -, hn⟩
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

end

end Facts

namespace Flat

variable {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Y D c b) (hd : Φ.decl c = some (.block b))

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

variable (G : F.Groups Y D b.params (selfLevels b.params)) (hc : c ∉ D)

include G hc

include hd in
theorem unmarked {p i : Nat} {k : Nat × Nat} {T : Tree} (hp : (S.classes Φ b)[p]? = some k) (hT : (Gs p)[i]? = some T) :
    ∃ C, DGroup.ctor ⟨F.own, F.ctors⟩ p i = some C ∧ (F.ctorTrees p)[i]? = some (F.ctorTree p C) ∧ T.unmark b.mark = F.ctorTree p C ∧ T.FreeFns b.mark ∧ c ∉ (F.ctorTree p C).consts Φ := by
  obtain ⟨h1, h2⟩ := X.marked p k hp
  have hi := (List.getElem?_eq_some_iff.mp hT).1
  have h3 := List.getElem?_eq_getElem (h1 ▸ hi)
  obtain ⟨Cs, h4, -⟩ := X.nctors p k hp
  have h5 : i < Cs.length := by rw [h1, ctorTrees, List.length_map, List.getD_eq_getElem?_getD, h4] at hi; exact hi
  have h6 : (F.ctorTrees p)[i]? = some (F.ctorTree p Cs[i]) := by
    rw [ctorTrees, List.getElem?_map, List.getD_eq_getElem?_getD, h4, Option.getD_some, List.getElem?_eq_getElem h5]; rfl
  have hC : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp only [DGroup.ctor, h4, Option.bind_some]; exact List.getElem?_eq_getElem h5
  have hf : c ∉ (F.ctorTree p Cs[i]).consts Φ := fun h => hc (ctorTree_consts G hC h)
  have hm : b.mark ∉ (F.ctorTree p Cs[i]).names := fun h => hf (hS.mark_home hd ▸ Tree.names_consts h)
  refine ⟨Cs[i], hC, h6, ?_⟩
  rcases h2 i T _ hT h6 with rfl | ⟨h, h'⟩
  · exact ⟨Tree.unmark_self _ hm, Tree.freeFns_of hm, hf⟩
  · exact ⟨h, h', hf⟩

omit X hS G hc in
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

variable {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Y D c b) (hd : Φ.decl c = some (.block b))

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

variable (G : F.Groups Y D b.params (selfLevels b.params)) {pl : Place} (hc : pl c = none) (hD : ∀ a ∈ D, (pl a).isSome)

include G hc hD

theorem unnests : (S.marked F Φ b Ms Gs).Unnests (Φ.recordAt pl) Ms
    (((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b Gs)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0))) := by
  obtain ⟨N, h1, h2, h3⟩ := X.scans
  have C := X.closers hS hd hc hD
  refine RawBlock.unnests_of_scans (b := S.marked F Φ b Ms Gs) (N := N) ⟨C.homes, C.nodup, C.self, C.apart, C.known, C.plain, C.own, C.nest⟩ (fun g K hK => X.marked_texts hS hd hK)
    (fun g hg gs hgs T hT => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hT
      obtain ⟨p, k, hp, hi⟩ := flatCtors_mem (X.lengths ▸ hg) hgs hi
      obtain ⟨C, -, -, h4, h5, h6⟩ := X.unmarked hS hd G (fun h => by have := hD c h; rw [hc] at this; cases this) hp hi
      exact ⟨fun m hm h => h6 (home_type hd hm ▸ Tree.names_consts (h4 ▸ (Tree.mem_unmark (r := b.mark) (fun e => hS.mark_flat hd (List.mem_append_left _ (e ▸ hm))) T).mpr h)), h5⟩) h1
    (fun g hg => have ⟨h4, h5⟩ := h3 g (X.lengths ▸ hg)
      ⟨h4, h5.mono fun _ _ _ h => h.mono fun _ _ _ h => h.mono fun _ _ => recordAt_typeRecord⟩) (by rw [X.lengths]; exact h2)

end Flat

namespace Facts

variable (hS : S.Facts Y D c b) (hd : Φ.decl c = some (.block b))

include hS

variable {pl : Place} (hc : pl c = none)

include hd hc

omit hS hd hc in
theorem _root_.Soulgem.RawBlock.ctor_consts {k : RawBlock} {q : Ctor} (h : q ∈ k.ctors) : q.type.consts Φ ⊆ (RawDecl.block k).consts Φ :=
  fun _ hx => ⟨q.type, List.mem_append_left _ (List.mem_map.mpr ⟨q.toConst, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)), rfl⟩), hx⟩

omit hS hd hc in
theorem _root_.Soulgem.Table.unmark_old {r : Name} {k : RawBlock} (hr : Φ.home r = c) (h : c ∉ (RawDecl.block k).consts Φ) : k.unmark r = k := by
  refine congrArg (fun cs => { k with ctors := cs }) ((List.map_congr_left fun q hq => ?_).trans (List.map_id _))
  rw [Tree.unmarkRest_self _ fun hn => h (hr ▸ RawBlock.ctor_consts hq (Tree.names_consts hn)), id]

end Facts

section

variable {Ms : List Nest} {Gs : Nat → List Tree} (X : S.Flat F Φ b Ms Gs) (hS : S.Facts Y D c b) (hd : Φ.decl c = some (.block b)) (G : F.Groups Y D b.params (selfLevels b.params))

include X hS in
theorem Flat.nests_unmark (hu : ∀ J ∈ S.insts, ∀ k, Φ.decl J.head = some (.block k) → k.unmark b.mark = k) : Ms.map (·.unmark b.mark) = S.nests Φ b := by
  refine List.ext_getElem (by rw [List.length_map]; exact X.marks.length_eq) fun g h1 h2 => ?_
  have h1 : g < Ms.length := by simpa using h1
  obtain ⟨K, e0, e1, e2, e3⟩ := X.mark_get (List.getElem?_eq_getElem h1)
  obtain ⟨J, hJ, -, h4, -⟩ := hS.group e0
  cases (List.getElem?_eq_getElem h2).symm.trans e0
  rw [List.getElem_map, Nest.unmark, e3, e2, e1, hu J (List.mem_of_getElem? hJ) _ h4]

include X hS hd G in
theorem Flat.ctors_unmark (hcD : c ∉ D) : ((((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ b Gs)).map (·.map (·.put (ownPut (S.flatNames Φ b) b.params b.nparams) 0))).map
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
  obtain ⟨C, -, h3, h4, -⟩ := X.unmarked hS hd G hcD hp (List.getElem?_eq_getElem h1)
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

end

end DSkel

end Soulgem
