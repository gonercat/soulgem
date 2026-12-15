import Sgcheck.U.EtaSound

/-! # Structure η: a chain entailed by a list of chains (layer 6, part 8)

`ent_join`: a chain `z` whose field `k` converts to the field `k` of each chain of a nonempty list `Cs`, with its
field tokens below the join of theirs, is entailed by `Cs`. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr
variable {K : Base}

/-- The `carg`s of the heads of all chains of `Cs` at the field `t : D`, as one `CJ`. -/
theorem cj_all {D : VExpr} {t : VExpr} {I c : Name} (x : List Tok) :
    ∀ (Cs0 : List (List (VExpr × VExpr × List Tok) × List VLevel)),
    (∀ f ∈ Cs0, ∃ g fs, f.1 = g :: fs ∧ .carg g.1 g.2.1 g.2.2 (mkChain fs (.cnil I c f.2)) ∈ x ∧
      TyEq K K.Γ D g.1 ∧ TmEq K D t g.2.1) →
    CJ K x D t (Cs0.flatMap fun f => (f.1.headD default).2.2) (Cs0.map fun f => mkChain f.1.tail (.cnil I c f.2))
  | [], _ => .nil
  | f :: Cs0, h => by
    obtain ⟨g, fs, hf, hm, h1, h2⟩ := h f (.head _)
    have := cj_all x Cs0 (fun f' hf' => h f' (.tail _ hf'))
    have e : mkChain f.1.tail (.cnil I c f.2) = mkChain fs (.cnil I c f.2) := by rw [hf]; rfl
    simp only [List.flatMap_cons, List.map_cons, hf, e, List.headD_cons]
    exact .cons hm h1 h2 this

theorem ent_join {I c : Name} {L : List VLevel} :
    ∀ (eZ : List (VExpr × VExpr × List Tok)) (Cs : List (List (VExpr × VExpr × List Tok) × List VLevel)), Cs ≠ [] →
    (∀ p ∈ Cs, List.Forall₂ (· ≈ ·) L p.2) → (∀ p ∈ Cs, p.1.length = eZ.length) →
    (∀ p ∈ Cs, ∀ k (hk : k < eZ.length) (hk' : k < p.1.length),
      TyEq K K.Γ (eZ[k]).1 (p.1[k]).1 ∧ TmEq K (eZ[k]).1 (eZ[k]).2.1 (p.1[k]).2.1) →
    (∀ k (hk : k < eZ.length), ∀ u ∈ (eZ[k]).2.2,
      Down K (fun v => ∃ p ∈ Cs, ∃ hk' : k < p.1.length, v ∈ (p.1[k]).2.2) u) →
    Ent K (Cs.map fun p => mkChain p.1 (.cnil I c p.2)) (mkChain eZ (.cnil I c L))
  | [], Cs, hne, hL, hl, _, _ => by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    have : p.1 = [] := List.length_eq_zero_iff.1 (by simpa using hl p hp)
    exact .cnil (List.mem_map.2 ⟨p, hp, by rw [this]; rfl⟩) (hL p hp)
  | e0 :: eZ, Cs, hne, hL, hl, hrel, htok => by
    have hCs : ∀ p ∈ Cs, ∃ g fs, p.1 = g :: fs := fun p hp => by
      have := hl p hp
      cases h : p.1 with
      | nil => rw [h] at this; simp at this
      | cons g fs => exact ⟨g, fs, rfl⟩
    have hcj := cj_all (D := e0.1) (t := e0.2.1) (I := I) (c := c)
      (Cs.map fun p => mkChain p.1 (.cnil I c p.2)) Cs (fun p hp => by
        obtain ⟨g, fs, hg⟩ := hCs p hp
        have hr := hrel p hp 0 (by simp) (by rw [hg]; simp)
        refine ⟨g, fs, hg, List.mem_map.2 ⟨p, hp, ?_⟩, by simpa [hg] using hr.1, by simpa [hg] using hr.2⟩
        rw [hg]; rfl)
    refine .carg hcj (fun u hu => ?_) ?_
    · obtain ⟨x', hx', he⟩ := htok 0 (by simp) u (by simpa using hu)
      refine Ent.weaken (fun v hv => ?_) he
      obtain ⟨p, hp, hk', hv⟩ := hx' v hv
      obtain ⟨g, fs, hg⟩ := hCs p hp
      refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
      simp only [hg, List.headD_cons]
      simpa [hg] using hv
    · have := ent_join (I := I) (c := c) (L := L) eZ (Cs.map fun p => (p.1.tail, p.2)) (by simpa using hne)
        (fun p hp => by
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          exact hL p0 hp0)
        (fun p hp => by
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          simpa [List.length_tail, hl p0 hp0])
        (fun p hp k hk hk' => by
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          obtain ⟨g, fs, hg⟩ := hCs p0 hp0
          have := hrel p0 hp0 (k + 1) (by simpa using hk) (by simpa [hg] using hk')
          simpa [hg] using this)
        (fun k hk u hu => by
          obtain ⟨x', hx', he⟩ := htok (k + 1) (by simpa using hk) u (by simpa using hu)
          refine ⟨x', fun v hv => ?_, he⟩
          obtain ⟨p, hp, hk', hv'⟩ := hx' v hv
          obtain ⟨g, fs, hg⟩ := hCs p hp
          refine ⟨(p.1.tail, p.2), List.mem_map.2 ⟨p, hp, rfl⟩, by simpa [hg] using hk', ?_⟩
          simpa [hg] using hv')
      simpa [Function.comp_def, mkChain] using this

end Glued
end VEnv
end Lean4Lean
