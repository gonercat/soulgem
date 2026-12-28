module

public import Soulgem.Checker.Blocks.BlkConds
public import Soulgem.Checker.Blocks.BlkClass
public import Soulgem.Checker.Blocks.BlkRecord
public import Soulgem.Checker.Blocks.BlkJoin
public import Soulgem.Checker.Blocks.BlkNeed
public import Soulgem.Checker.Blocks.BlockRule
public import Soulgem.Theory.Blocks.RecordFacts

@[expose] public section

namespace Soulgem

variable {Φ : Table} {c : Name} {r : RawBlock} {S : DSkel} {D : Set Name}

def RawBlock.MembersOK (r : RawBlock) : Prop :=
  ∀ t ∈ r.types, (t.params = r.params ∧ t.type.levelsIn r.params = true) ∧ ∀ k ∈ r.ctorsOf t.name, k.params = r.params ∧ k.type.levelsIn r.params = true

end Soulgem

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {I q : Nat} {m : Mem} {G : Ghost} {M : Mem}
  {b : Nat → Nat} {r : RawBlock} {c : Name} {us : List RawLevel}

structure Rest (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop where
  recs : (∀ J ∈ (skelAt T b q).insts, (recordOf Φ r J.head).MembersOK) → RecordsOK (skelAt T b q) Φ r → FormsOK (skelAt T b q) Φ r → RecsOK (skelAt T b q) Φ r (Annot Φ) ∧ r.LevelsOK
  nested : r.types.length + r.nnested = ((skelAt T b q).classes Φ r).length
  isRec : ∀ t ∈ r.types, (t.isRec = true ↔ r.recursive)
  flags : ∀ (s : Nat) t t', r.types[s]? = some t → ((skelAt T b q).open_ (b := r)).types[s]? = some t' → FlagsSyn ((skelAt T b q).open_ (b := r)) Φ r s t
    (ZeroIn r.params ((skelAt T b q).open_ (b := r)).level ∧ ∃ C, t'.ctors = [C] ∧ C.fields = [])

structure Done (B : Judge Φ) [Stat B] [Need B] [Tabs B] (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat)
    (r : RawBlock) (c : Name) (us : List RawLevel) (I : Nat) (m : Mem) (G : Ghost) : Prop extends Rest Φ T b q r where
  says : BlockSays B r.params us I T b q m G
  own : OwnOk B r.params us I T b M q m G
  link : Linked Φ M T b q r
  nums : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g)
  splits : ∀ s < b (q + 3), ∀ i < ctorCount b (b (q + 4)) s, SplitAt T b M q r s i
  conts : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us T b (b (q + 7) + 16 * g) (lvAt T (b (q + 5))) c ls r'
  name : c = nameOf M (gcAt M (typeRow b (b (q + 4)) 0) 0)
  params : r.params = namesOf M (b q)
  nodup : r.params.Nodup
  owns : OwnTerms T b q r
  head : HeadSays M b q
  nest : NestShown Φ B M us I T b q r m G
  recsAt : RecsAt b M r (b (q + 9)) (b (q + 10))
  eqName : Φ.home `Eq = c → c = `Eq ∨ r.types.length ≠ 1

theorem Done.containers (_ : Done B M G.term b q r c us I m G)
    (C : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r' ∧ r'.LevelsOK) :
    ∀ J ∈ (skelAt G.term b q).insts, (recordOf Φ r J.head).MembersOK := by
  intro J hJ
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hJ
  obtain ⟨c', ls, r', h1, h2⟩ := C g (List.mem_range.mp hg)
  have e : recordOf Φ r (instAt G.term b (instCell b q g)).head = r' := by
    rw [(inst_const h1.head).1, recordOf, h1.decl]
  rw [e]
  intro t ht
  obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
  have p1 := (h1.type s t hs).1
  refine ⟨⟨p1, p1 ▸ (h2 t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)))).2⟩, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
  have p2 := (h1.ctor s t i k hs hi).1
  exact ⟨p2, p2 ▸ (h2 k.toConst (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp hk).1)))).2⟩

theorem Done.facts [Relevels (Need.worlds B)] (h : Done B M G.term b q r c us I m G) (hp : Φ.Proper) (hd : Φ.decl c = some (.block r)) (hO : Due B m G I)
    (h0 : G.term noBound = none) (W : Params r.params us) (hL : ∀ t, Sees B m G I t → t.levelsIn r.params = true)
    (hN : ∀ t, Sees B m G I t → t.consts Φ ⊆ Needs B c \ {c})
    (C : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r' ∧ r'.LevelsOK) :
    (skelAt G.term b q).Facts (Need.worlds B).says (Needs B c \ {c}) c r := by
  have R0 : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := h.link.record (g := 0) (Nat.zero_le _)
  have S := h.says.self W hL hO R0.pos C
  exact {
    groups := S.groups hO hN
    typing := S.typing hO hN h0
    record := record (OwnOk.self W hL h.says h.own) S hO hN (fun h => h.2 rfl) R0 h.name h.params h.splits
    names := h.nodup, recs := h.recs (h.containers C), nested := h.nested, isRec := h.isRec, flags := h.flags, eqName := h.eqName
    forms := forms_ok hL S h.nums
    nindices := fun s t ix ht hx => by
      have hs : s < b (q + 3) := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp ht).1 R0.length
      cases (R0.type_get hs).symm.trans ht
      have e : (skelAt G.term b q).indices[s]? = some (teleAt G.term b (b (b (q + 4) + 16 * s + 2)) (b (b (q + 4) + 16 * s + 1))) := by simp [skelAt, hs]
      cases e.symm.trans hx
      exact (h.nums 0 (Nat.zero_le _) s hs).1.trans (tele_len ..).symm
    nfields := fun s t i k C' ht hk hC => by
      have hs : s < b (q + 3) := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp ht).1 R0.length
      cases (R0.type_get hs).symm.trans ht
      rw [R0.ctorsOf hs] at hk
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hk
      have hi : i < ctorCount b (b (q + 4)) s := by simpa using h1
      have h2 : ctorOf M (ctorRow b (b (q + 4)) s i) = k := by simpa using h2
      subst h2
      cases (eachCtor_at (ctorAt G.term b) hs hi).symm.trans hC
      exact ((h.nums 0 (Nat.zero_le _) s hs).2 i hi).1.trans (ctorAt_length ..).symm
    instLevels := fun J hJ => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hJ
      have h2 := (S.insts g (List.mem_range.mp hg)).toOccSays
      exact (h2.fine hL).symm
    closed := fun x hx => hp.atoms _ (Φ.mem_of_decl hd) _ (List.mem_append_left _ (List.mem_map_of_mem hx)) }

theorem Done.delivered [Relevels (Need.worlds B)] (h : Done B M G.term b q r c us I m G) (hp : Φ.Proper) (hB : B.Facts) (he : B.Earlier)
    (hd : Φ.decl c = some (.block r)) (hO : Due B m G I) (h0 : G.term noBound = none) (W : Params r.params us)
    (hL : ∀ t, Sees B m G I t → t.levelsIn r.params = true) (hN : ∀ t, Sees B m G I t → t.consts Φ ⊆ Needs B c \ {c})
    {w : World B} (hw : w.Declares (ext Φ c none)) (hc : ¬ B.Declared w.at_ c) :
    ∃ S F Ms Gs, Delivered (Need.worlds B).says (Needs B c \ {c}) c r S F Ms Gs := by
  have placed : w.Declares (Needs B c \ {c}) := fun a ha => ha.1.resolve_left ha.2 w hw
  have K : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r' ∧ r'.LevelsOK := fun g hg => by
    obtain ⟨c', ls, r', h1⟩ := h.conts g hg
    refine ⟨c', ls, r', h1, ?_⟩
    have h2 := ((h.says.groups hO hN).insts g _ (inst_get hg)).1
    rw [(inst_const h1.head).1] at h2
    exact he.levels w _ _ (placed _ h2) h1.decl
  exact ⟨_, h.nest.delivered (h.facts hp hd hO h0 W hL hN K) hd (fun h => h.2 rfl) hO h0 W hL hN h.link h.head h.nums h.owns h.recsAt K
    (fun a ha d => he.record w a d (placed a ha)) fun a ha d h1 h2 => hc (hB.uses w a d (placed a ha) h1 c h2)⟩

end Soulgem.R.Blk
