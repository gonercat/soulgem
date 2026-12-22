module

public import Sgcheck.U.NestedUser
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The names a nested step adds, and their disjointness -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The recursor name of member `j` after restoration. -/
def nrecName (b : SBlock) (nuser j : Nat) : Name :=
  if j < nuser then b.recName j else ((auxRecTable b nuser)[j - nuser]!).2

/-- The constants a nested step adds: user types, user constructors at restored types, restored recursors. -/
def nestedNames (tr : Translated) (b : SBlock) (nuser : Nat) : List Name :=
  (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts .k436 tr b nuser).map (·.1)

theorem nestedNames_eq (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedNames tr b nuser = (b.types.take nuser).map (·.name) ++
      ((b.types.take nuser).flatMap (·.ctors)).map (·.name) ++ (List.range b.ntypes).map (nrecName b nuser) := by
  simp [nestedNames, nTypeConsts, nCtorConsts, nRecConsts, nestedRecs, nrecName, List.map_map, Function.comp_def]

theorem nestedNames_eq_consts (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedNames tr b nuser = (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1) := by
  simp [nestedNames, nTypeConsts, nCtorConsts, nRecConsts, nestedRecs, nrecName, List.map_map, Function.comp_def]

theorem mem_nestedNames_consts (kp : Soulgem.Spec.KProfile) {tr : Translated} {b : SBlock} {nuser : Nat} {c : Name}
    (h : c ∈ nestedNames tr b nuser) :
    c ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1) :=
  nestedNames_eq_consts kp tr b nuser ▸ h

end Lean4Lean.VEnv.Glued

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

theorem ex_img {α β : Type} (P : α → Prop) (f : α → β) (Q : β → Prop) :
    (∃ c, (∃ a, P a ∧ f a = c) ∧ Q c) ↔ ∃ a, P a ∧ Q (f a) :=
  ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩

section Rows
variable {tr : Translated} {b : SBlock} {nuser : Nat} {srt srt' : Name → Nat → VLevel}

theorem restoreCtorU_name (n : Nat) (c : SCtor) : (restoreCtorU tr n srt c).name = c.name := rfl
theorem restoreCtorU_len (n : Nat) (c : SCtor) : (restoreCtorU tr n srt c).fields.length = c.fields.length := by
  simp [restoreCtorU]
theorem restoreCtorU_ty (n : Nat) (c : SCtor) {k : Nat} (hk : k < c.fields.length) :
    ((restoreCtorU tr n srt c).fields[k]!).ty = tr.restoreBody [] n (c.fields[k]!).ty (n + k) := by
  simp only [restoreCtorU]
  rw [getElem!_pos _ k (by simpa using hk), getElem!_pos _ k hk]
  simp

theorem typeRow_srt (K : Base) {j : Nat} (hj : j < nuser) (hjb : j < b.ntypes) (O : Oracle) (ls : List VLevel) :
    typeRow K (userView tr b nuser srt) j O ls = typeRow K (userView tr b nuser srt') j O ls := by
  have e := fun s => userView_type (tr := tr) (b := b) (srt := s) hj hjb
  funext τ
  simp only [typeRow, e]
  refine propext (exists_congr fun esP => exists_congr fun esI => exists_congr fun e' => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => or_congr_right ?_)
  simp only [List.mem_map]
  rw [ex_img, ex_img]
  simp only [restoreCtorU_len, restoreCtorU_name]
  refine exists_congr fun c => and_congr_right fun _ => exists_congr fun k => and_congr_right fun hk => ?_
  rw [restoreCtorU_ty _ _ hk, restoreCtorU_ty _ _ hk]

end Rows
end Lean4Lean.VEnv.Glued

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The names of a nested step's constants are distinct, read by member and constructor index. -/
structure UNames (b : SBlock) (nuser : Nat) : Prop where
  type_inj : ∀ {j d}, j < nuser → d < nuser → j < b.ntypes → d < b.ntypes →
    (b.types[j]!).name = (b.types[d]!).name → j = d
  ctor_inj : ∀ {j d q q'}, j < nuser → d < nuser → j < b.ntypes → d < b.ntypes →
    q < (b.types[j]!).ctors.length → q' < (b.types[d]!).ctors.length →
    (iCtor b j q).name = (iCtor b d q').name → j = d ∧ q = q'
  rec_inj : ∀ {j d}, j < b.ntypes → d < b.ntypes → nrecName b nuser j = nrecName b nuser d → j = d
  type_ctor : ∀ {j d q}, j < nuser → d < nuser → j < b.ntypes → d < b.ntypes → q < (b.types[d]!).ctors.length →
    (b.types[j]!).name ≠ (iCtor b d q).name
  type_rec : ∀ {j d}, j < nuser → d < b.ntypes → j < b.ntypes → (b.types[j]!).name ≠ nrecName b nuser d
  ctor_rec : ∀ {j d q}, j < nuser → j < b.ntypes → q < (b.types[j]!).ctors.length → d < b.ntypes →
    (iCtor b j q).name ≠ nrecName b nuser d

theorem UNames.of_nodup {tr : Translated} {b : SBlock} {nuser : Nat} (hu : nuser ≤ b.ntypes)
    (h : (nestedNames tr b nuser).Nodup) : UNames b nuser := by
  rw [nestedNames_eq, List.nodup_append, List.nodup_append] at h
  obtain ⟨⟨hT, hC0, hTC⟩, hR, hX⟩ := h
  have hlen : (b.types.take nuser).length = nuser := by simp [SBlock.ntypes] at hu ⊢; omega
  have tmem : ∀ {j : Nat}, j < nuser → j < b.ntypes → b.types[j]! ∈ b.types.take nuser := fun {j} hj hjb => by
    rw [getElem!_pos b.types j hjb]
    exact List.mem_iff_getElem.2 ⟨j, by simpa [hlen] using hj, List.getElem_take⟩
  have hC : ((b.types.take nuser).flatMap fun t => t.ctors.map (·.name)).Nodup := by
    simpa [List.map_flatMap] using hC0
  have cmem : ∀ {j q : Nat}, j < nuser → j < b.ntypes → q < (b.types[j]!).ctors.length →
      (iCtor b j q).name ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name) := fun {j q} hj hjb hq =>
    List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, tmem hj hjb, iCtor_mem hq⟩)
  have rmem : ∀ {d : Nat}, d < b.ntypes → nrecName b nuser d ∈ (List.range b.ntypes).map (nrecName b nuser) :=
    fun hd => List.mem_map_of_mem (List.mem_range.2 hd)
  refine ⟨fun {j d} hj hd hjb hdb he => ?_, fun {j d q q'} hj hd hjb hdb hq hq' he => ?_,
    fun {j d} hj hd he => ?_, fun {j d q} hj hd hjb hdb hq he => ?_, fun {j d} hj hd hjb he => ?_,
    fun {j d q} hj hjb hq hd he => ?_⟩
  · have h1 := nodup_map_inj (fun t : SType => t.name) hT (i := j) (j := d) (by simp [hlen, hj]) (by simp [hlen, hd])
      (by
        simp only [List.getElem_take]
        rw [getElem!_pos b.types j hjb, getElem!_pos b.types d hdb] at he; exact he)
    exact h1
  · have hj' : j < (b.types.take nuser).length := by simp [hlen, hj]
    have hd' : d < (b.types.take nuser).length := by simp [hlen, hd]
    have hnj := (List.pairwise_flatMap.1 hC).1
    have e1 : j = d := by
      refine flatMap_nodup_idx (f := fun t : SType => t.ctors.map (·.name)) hj' hd' hC (x := (iCtor b j q).name) ?_ ?_
      · simp only [List.getElem_take]
        have := List.mem_map_of_mem (f := (·.name)) (iCtor_mem hq)
        rw [getElem!_pos b.types j hjb] at this; exact this
      · simp only [List.getElem_take]
        have := List.mem_map_of_mem (f := (·.name)) (iCtor_mem hq')
        rw [he]; rw [getElem!_pos b.types d hdb] at this; exact this
    subst e1
    refine ⟨rfl, ?_⟩
    have hn := hnj (b.types.take nuser)[j] (List.getElem_mem hj')
    simp only [List.getElem_take] at hn
    have hn : ((b.types[j]!).ctors.map (·.name)).Nodup := by rw [getElem!_pos b.types j hjb]; exact hn
    exact nodup_map_inj (fun c : SCtor => c.name) hn hq hq' (by
      unfold iCtor at he
      rw [getElem!_pos (b.types[j]!).ctors q hq, getElem!_pos (b.types[j]!).ctors q' hq'] at he
      exact he)
  · have := nodup_map_inj (nrecName b nuser) hR (i := j) (j := d) (by simpa using hj) (by simpa using hd)
      (by simpa using he)
    simpa using this
  · exact hTC _ (List.mem_map_of_mem (tmem hj hjb)) _ (cmem hd hdb hq) he
  · exact hX _ (List.mem_append_left _ (List.mem_map_of_mem (tmem hj hjb))) _ (rmem hd) he
  · exact hX _ (List.mem_append_right _ (cmem hj hjb hq)) _ (rmem hd) he

end Lean4Lean.VEnv.Glued
