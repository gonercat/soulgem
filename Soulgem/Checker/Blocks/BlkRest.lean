module

public import Soulgem.Checker.Blocks.BlkRun
public import Soulgem.Checker.Blocks.RecDone
public import Soulgem.Checker.Blocks.IsRec
public import Soulgem.Checker.Blocks.BlkOwnLevels

@[expose] public section

namespace Soulgem

open Metalean

theorem Tree.foldr_names {S : Name} : ∀ {Ds : List Tree}, S ∈ (Ds.foldr Tree.pi (.sort .zero)).names → ∃ E ∈ Ds, S ∈ E.names
  | [], h => h.elim
  | E :: Ds, h => h.elim (fun h => ⟨E, .head _, h⟩) fun h => have ⟨E', h1, h2⟩ := foldr_names (Ds := Ds) h; ⟨E', .tail _ h1, h2⟩

namespace R.Blk

section
variable {Φ : Table} [Tabs (theBlocks Φ)] [Stat (theBlocks Φ)] [Need (theBlocks Φ)] {M m : Mem} {G : Ghost} {b : Nat → Nat} {q h : Nat} {r : RawBlock}
  {us : List RawLevel} {I : Nat}

theorem Parts.recursive (S : Parts (theBlocks Φ) M b q h r us I m G) :
    r.recursive ↔ ∃ s < b (q + 3), ∃ c < b (ownType b q s + 3), ∃ j < b (ownCtor b q s c), ∃ o < b (q + 3),
      (tmAt G.term (b (b (ownCtor b q s c + 1) + 2 * j))).reads (j + o) := by
  have R : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := S.link.record (g := 0) (Nat.zero_le _)
  have np : r.nparams = b (q + 1) := (rows_params R).2.trans S.own.first.2
  have hc : nameOf M h ∉ Needs (theBlocks Φ) (nameOf M h) \ {nameOf M h} := fun h => h.2 rfl
  have home : ∀ S ∈ r.types.map (·.name), Φ.home S = nameOf M h := fun S' hS => names_home S.passes.decl
    (List.mem_append_left _ (List.mem_append_left _ hS))
  have key : ∀ s < b (q + 3), ∀ c < ctorCount b (b (q + 4)) s, let k := ctorOf M (ctorRow b (b (q + 4)) s c)
      (∃ x, k.type.cut (r.nparams + k.nfields) = some x ∧ ∃ t ∈ r.types, t.name ∈ x.1.names) ↔ ∃ j < b (ownCtor b q s c), ∃ o < b (q + 3),
        (tmAt G.term (b (b (ownCtor b q s c + 1) + 2 * j))).reads (j + o) := by
    intro s hs c hc' k
    obtain ⟨-, h2, h3⟩ := S.own.ctor s hs c hc'
    obtain ⟨h4, g, g1, -, -, g2, g3⟩ := S.passes.splits s hs c hc'
    have nf : k.nfields = b (ownCtor b q s c) := ((S.passes.nums 0 (Nat.zero_le _) s hs).2 c hc').1
    obtain ⟨Ds, d1, d2, d3⟩ := h3.at_ S.says S.owed S.consts hc
    have d4 := ParsAt.rest (b := r) ⟨Ds, d1, d2, d3⟩ (np.trans params_length.symm)
    have dl : Ds.length = r.nparams := (d2.trans params_length).trans np.symm
    rw [show tmAt G.term (b (b (b (q + 4) + 16 * s + 4) + 16 * c + 7)) = g by simp [tmAt, g1]] at h2
    generalize hF : (teleAt G.term b (b (ownCtor b q s c + 1)) (b (ownCtor b q s c))).map Prod.fst = Fs at *
    have hF' : g = Fs.foldr .pi (tmAt G.term (b (ownCtor b q s c + 3))) := h2.trans (by rw [← hF]; rfl)
    have fl : Fs.length = b (ownCtor b q s c) := by rw [← hF, List.length_map, tele_len]
    have cut : k.type.cut r.nparams = some (Ds.foldr .pi (.sort .zero), (Fs.foldr Tree.pi (tmAt G.term (b (ownCtor b q s c + 3)))).put
        (ownPut (r.types.map (·.name)) k.params r.nparams) 0) := by
      rw [← hF', g2, show r.rest k.type = _ from d4, show k.type = _ from d1, ← dl, cut_pis]
    have := ctor_names cut (fun S' hS hx => ?_) (fun A hA S' hS hx => ?_)
    · rw [nf, ← fl]
      refine Iff.trans (b := ∃ x, k.type.cut (r.nparams + Fs.length) = some x ∧ ∃ S ∈ r.types.map (·.name), S ∈ x.1.names) ?_ (this.trans ?_)
      · simp only [List.mem_map, exists_exists_and_eq_and]
      · have get : ∀ j < Fs.length, Fs[j]? = some (tmAt G.term (b (b (ownCtor b q s c + 1) + 2 * j))) := fun j hj => by
          rw [← hF]; simp [teleAt, fl ▸ hj]
        rw [List.length_map, R.length]
        constructor
        · rintro ⟨j, A, h1, h2⟩
          have hj := (List.getElem?_eq_some_iff.mp h1).1
          cases h1.symm.trans (get j hj)
          exact ⟨j, hj, h2⟩
        · rintro ⟨j, hj, h2⟩
          exact ⟨j, _, get j hj, h2⟩
    · obtain ⟨E, hE, hx⟩ := Tree.foldr_names hx
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hE
      have hi' : i < (paramsAt G.term b q).length := d2 ▸ (List.getElem?_eq_some_iff.mp hi).1
      refine (d3 i E _ hi (List.getElem?_eq_getElem hi')).1 ?_
      rw [← home S' hS]; exact Tree.names_consts hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
      refine g3 t ht (hF' ▸ ?_)
      clear * - hA hx
      induction Fs with
      | nil => cases hA
      | cons B Fs ih =>
        rcases List.mem_cons.mp hA with rfl | hA
        · exact .inl hx
        · exact .inr (ih hA)
  constructor
  · rintro ⟨k, hk, h1⟩
    rw [R.ctors] at hk
    obtain ⟨s, hs, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    have hs := List.mem_range.mp hs
    have hc := List.mem_range.mp hc
    exact ⟨s, hs, c, hc, (key s hs c hc).mp h1⟩
  · rintro ⟨s, hs, c, hc, h1⟩
    refine ⟨_, ?_, (key s hs c hc).mpr h1⟩
    rw [R.ctors]
    exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_map_of_mem (List.mem_range.mpr hc)⟩

structure RecTerms (Φ : Table) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop where
  nodup : (elimNames M b q ++ r.params).Nodup
  types : RecordsOK (skelAt T b q) Φ r → FormsOK (skelAt T b q) Φ r → (∀ g, ((skelAt T b q).record Φ r g).MembersOK) → TypesSame Φ M T b q r
  rules : RecordsOK (skelAt T b q) Φ r → FormsOK (skelAt T b q) Φ r → (∀ g, ((skelAt T b q).record Φ r g).MembersOK) → RulesSame Φ M T b q r

theorem Parts.rest {f : File} (S : Parts (theBlocks Φ) M b q h r us I m G) (hP : Passed f Φ)
    (D : RecDone M r.params us G.term b q) (E : RecTerms Φ M G.term b q r) : Rest Φ G.term b q r where
  recs h0 h1 h2 := by
    have own := own_levels S.says S.levels S.own S.params (S.link.record (g := 0) (Nat.zero_le _)) S.passes.splits
    have h3 : ∀ g, ((skelAt G.term b q).record Φ r g).MembersOK := by
      have mine : r.MembersOK := fun t ht => ⟨own t.toConst (List.mem_append_left _ (List.mem_map_of_mem ht)),
        fun k hk => own k.toConst (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp hk).1))⟩
      intro g
      cases g with
      | zero => exact mine
      | succ g =>
        simp only [DSkel.record]
        split
        · next J hJ => exact h0 J (List.mem_of_getElem? hJ)
        · exact mine
    have E1 := E.types h1 h2 h3
    refine ⟨D.recsOK S.says S.owed S.zero S.whole.length S.whole.whole S.link S.passes.recs hP E1 (E.rules h1 h2 h3), fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := own x hx
      exact h1 ▸ ⟨S.whole.nodup, h2⟩
    · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hx
      exact D.levels_ok S.link S.passes.recs E.nodup E1 R hR
  nested := D.nested S.link S.passes.recs
  isRec t ht := (isRec_iff S.says S.link D.recur ht).trans S.recursive.symm
  flags s t t' ht ht' := D.flags S.says S.owed S.zero S.whole.length S.whole.whole S.link S.passes.recs ht ht'

end

section
variable {Φ : Table} {B : Blocks Φ} [Tabs B] [Stat B] [Need B] {P : Fn → Stmt} {n : Nat} {M : Mem} {S : List Fn} {f : File}

def TermsSpec (B : Blocks Φ) [Tabs B] [Stat B] [Need B] (P : Fn → Stmt) (n : Nat) (M : Mem) (terms : Stmt) : Prop :=
  ∀ {us I b m G l q h r}, (∀ {m G}, In B r.params us I b ([]) m G → ∀ t, Sees B m G I t → t.levelsIn r.params = true) → In B r.params us I b ([]) m G → Whole r.params us → b 6 = q → l 0 = q → Passes Φ B M G.term b q h r →
    (∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r') → Linked Φ M G.term b q r →
    OwnOk B r.params us I G.term b M q m G → BlockSays B r.params us I G.term b q m G → RecDone M r.params us G.term b q →
    wp P (fun _ => True) n terms (fun m' _ => Ends B r.params us I b m G ([]) (fun _ _ => RecTerms Φ M G.term b q r) m') m l

theorem recs_spec (N : Naming) [CmpHost N B] [NameHost N B] {nm : Nat → Name} [LevHost nm B] [FileHost B M f] [ContHost B M] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hG : P .bgroup = bgroupP)
    (hL : P .bplace = bplaceP recP) (hbS : Fn.bstep ∈ S) (Z : ∀ k < n, ZeroSpec B P k) (O : OneSpec B)
    (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S) {terms : Stmt} (hT : TermsSpec B P n M terms) :
    RestSpec B P n M (recChkP ;; terms ;; nestP) fun us T b q r I m G => RecDone M r.params us T b q ∧ RecTerms Φ M T b q r ∧
      NestShown Φ B M us I T b q r m G := by
  rintro _ us I b m G l q h r hV i₀ rfl W h6 Pa hC hK hW hB
  refine wp_seq (wp_mono (wp_recChk N T C Z O hO hb hS i₀ h6) ?_)
  rintro m₁ l₁ ⟨z, G₁, S₁, i₁, d⟩
  have T₁ := S₁.step.grow.ghost.term
  have B₁ := BlockSays.stays _ i₀.inv S₁ hB
  refine wp_seq (wp_mono (hT (h := h) (r := r) hV i₁ W h6 z (by rw [T₁]; exact Pa) (by rw [T₁]; exact hC) (by rw [T₁]; exact hK)
    (by rw [T₁]; exact OwnOk.stays _ i₀.inv S₁ hW) (by rw [T₁]; exact B₁) (by rw [T₁]; exact d)) ?_)
  rintro m₂ l₂ ⟨G₂, S₂, i₂, e⟩
  have T₂ := S₂.step.grow.ghost.term.trans T₁
  refine wp_mono (nest_ok (nm := nm) N T C hO hP hF hG hL hb hbS hS i₂ h6 (by rw [T₂]; exact BlockSays.stays _ i₁.inv S₂ B₁) (by rw [T₂]; exact hK) d.head (by rw [T₂]; exact hC)
    (Pa.recs.wf 0 (by rw [← d.head.total]; exact (d.head.sums.offs _ (Nat.le_refl _)).symm ▸ Nat.lt_of_lt_of_le (hK.record (Nat.le_refl _)).pos (Nat.le_add_left _ _))).name) ?_
  rintro m₃ l₃ ⟨G₃, S₃, i₃, w⟩
  rw [T₁] at e
  rw [T₂] at w
  exact ⟨G₃, (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)).trans S₃ (Nat.le_refl _) (Nat.le_refl _), i₃, d, e, w⟩

end

end R.Blk

end Soulgem
