module

public import Soulgem.Checker.Blocks.BlkRest
public import Soulgem.Checker.Blocks.RecClass

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {m M : Mem} {G : Ghost} {b : Nat → Nat} {q I : Nat} {us : List RawLevel} {ps : List Name}
  {T : Nat → Option Tree} {r : RawBlock} {fl : File} {k : Nat × Nat}

variable (hI : Inv m G B) [H : FileHost B M fl] (L : Linked Φ M G.term b q r) (N : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g))
  (R : RecordsOK (skelAt G.term b q) Φ r) (F : FormsOK (skelAt G.term b q) Φ r) (Y : ∀ g, ((skelAt G.term b q).record Φ r g).MembersOK)
  (hk : k ∈ (skelAt G.term b q).classes Φ r)

include hI H L R Y hk in
theorem typeKnown (S : BlockSays B r.params us I G.term b q m G) (hL : ∀ t, Sees B m G I t → t.levelsIn r.params = true) {v : RawLevel}
    (C : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) v c ls r') :
    ∃ Tg, TypeKnown Φ m G (skelAt G.term b q) r b k (groupTypes b q k.1 + 16 * k.2) Tg := by
  obtain ⟨h1, h2⟩ := L.mem_classes hk
  have W := L.record h1
  have ht := W.type_get h2
  have e := L.typeAt hk
  have name : G.name (gcAt m (typeRow b (groupTypes b q k.1) k.2) 0) = some ((skelAt G.term b q).typeAt Φ r k).name := by
    rw [e, show gcAt m _ 0 = gcAt M _ 0 from H.cells hI.tabs .gc (by decide) _]
    exact H.name hI.tabs (W.typeWf _ h2).name
  obtain ⟨g, s⟩ := k
  cases g with
  | zero =>
    have h2 : s < b (q + 3) := h2
    obtain ⟨t, h3⟩ := Option.isSome_iff_exists.mp (S.stored s h2)
    have e3 : tmAt G.term (b (b (q + 4) + 16 * s)) = t := by rw [tmAt, h3]; rfl
    have h4 : (skelAt G.term b q).own[s]? = some t := (ownAt_get h2).trans (congrArg some e3)
    have h5 := (R.ownReads t (List.mem_of_getElem? h4)).2
    refine ⟨t, h3, fun _ => by rw [List.getD_eq_getElem?_getD, h4]; rfl, fun h => absurd rfl h, ⟨e3 ▸ (own_fine hL S h2).2, fun i hi => ?_⟩, name⟩
    exact Nat.lt_of_lt_of_eq (h5 i hi) R.nparams.symm
  | succ g =>
    obtain ⟨c, ls, r', K⟩ := C g h1
    have er := K.record (r := r) h1
    have hm := List.mem_of_getElem? ht
    have h3 := (K.type s _ (er ▸ ht)).2.2.2.1
    have h4 := (Y (g + 1) _ hm).1
    refine ⟨_, h3, fun h => absurd h (Nat.succ_ne_zero g), fun _ => ⟨by rw [e, er], by rw [e]; exact h4.1⟩, ?_, name⟩
    rw [← er]
    exact ⟨RawBlock.levelsIn_rest h4.2, ((R.record (g + 1)).type _ hm).2⟩

omit [Stat B] [Need B] in
include hI H L N R F Y hk in
theorem ctorKnown {ci : Nat} {q' : Ctor} (h : ((skelAt G.term b q).ctorsAt Φ r k)[ci]? = some q') : let c := b (groupTypes b q k.1 + 16 * k.2 + 4) + 16 * ci
    CtorKnown Φ m G (skelAt G.term b q) r b ((skelAt G.term b q).record Φ r k.1).nparams k ci c q' ∧
      ∀ i < b c, (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))).ClassIn (· ∈ (skelAt G.term b q).classes Φ r) := by
  intro c
  obtain ⟨h1, h2⟩ := L.mem_classes hk
  have W := L.record h1
  have ht := List.mem_of_getElem? (W.type_get h2)
  have h0 := h
  rw [L.ctorsAt hk] at h
  obtain ⟨hc, rfl⟩ : ci < ctorCount b (groupTypes b q k.1) k.2 ∧ ctorOf M (ctorRow b (groupTypes b q k.1) k.2 ci) = q' := by
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by simpa using h3, by simpa using h4⟩
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have w := W.ctorWf _ h2 _ hc
  have hm : ctorOf M (ctorRow b (groupTypes b q k.1) k.2 ci) ∈ ((skelAt G.term b q).record Φ r k.1).ctorsOf (typeOf M (typeRow b (groupTypes b q k.1) k.2)).name := by
    rw [W.ctorsOf h2]; exact List.mem_map_of_mem (List.mem_range.mpr hc)
  have h5 := (Y k.1 _ ht).2 _ hm
  have h6 := (R.record k.1).ctor _ ht _ hm
  have nf : (ctorOf M (ctorRow b (groupTypes b q k.1) k.2 ci)).nfields = b c := by
    have := (N k.1 h1 k.2 (groupCount_eq (b := b) k.1 ▸ h2)).2 ci
    rw [← groupTypes_eq (b := b) (q := q)] at this
    exact (this hc).1
  have ef : (skelAt G.term b q).formsAt k ci = ctorForms G.term b c := formsAt_get h1 h2 hc
  obtain ⟨-, -, -, -, h7⟩ := F.ctor k hk ci _ h0
  have h7 : ∀ i < b c, _ := fun i hi => h7 i (formAt G.term b (b (c + 4)) (b (b (c + 2) + i))) (by rw [ef, ctorForms, List.getElem?_map, List.getElem?_range hi]; rfl)
  refine ⟨⟨by rw [List.getD_eq_getElem?_getD, h0]; rfl, ?_, ?_, nf, h5.1, rfl, ⟨h5.1.symm ▸ RawBlock.levelsIn_rest h5.2, h6.2.1⟩,
    ef, fun i hi => (h7 i hi).1, fun i hi => ⟨(h7 i hi).2.1, (h7 i hi).2.2.1⟩⟩, fun i hi => (h7 i hi).2.2.2⟩
  · rw [gc]; exact H.name hI.tabs w.name
  · rw [gc]; exact H.term hI.tabs w.type

end Soulgem.R.Blk
