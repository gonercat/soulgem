module

public import Soulgem.Checker.Blocks.Goes
public import Soulgem.Checker.Blocks.Texts

/-! What a run shows of an accepted block. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

/-- `S`: the block with its containers beside it. `F`: the block with one variable for each type, containers included.
`Ms`, `Gs`: the containers and the constructors as the scan of the text finds them. -/
structure Flattened (Φ : Table) (c : Name) (r : RawBlock) (S F : DSkel) (Ms : List Nest) (Gs : Nat → List Tree) : Prop where
  flat : S.Flat F Φ r Ms Gs
  recs : RecsOK S Φ r (Annot Φ)
  levels : r.LevelsOK
  records : RecordsOK S Φ r
  formsOK : FormsOK S Φ r
  flatOwn : ∀ A ∈ F.own, A.levelsIn r.params
  flatCtors : ∀ (s i : Nat) C, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C →
    (F.ctorTree s C).levelsIn r.params ∧ (F.ctorTree s C).ShownCtor Φ (· < F.own.length)
  goes : ∀ (s i : Nat) C φ (f : Nat) A ψ, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C → formsAt F.forms s i = some φ →
    C.fields[f]? = some A → φ[f]? = some ψ → A.Goes Φ F.own.length f ψ
  recNames : r.recs.map (·.name) = Soulgem.recNames (r.types.map (·.name)) r.nnested
  grouped : r.ctors = r.types.flatMap fun t => r.ctorsOf t.name
  texts : DSkel.Closed (c := c) S F Φ r Ms Gs
  noK : ∀ J ∈ S.insts, (recordOf Φ r J.head).isK ≠ some true
  notSelf : ∀ J ∈ S.insts, ∀ (j : Nat) U, J.params[j]? = some U → (U.put (ownPut r.typeNames r.params r.nparams) 0).NotSelfAt (· ∈ (recordOf Φ r J.head).typeNames) J.levels
    (fun i => ((J.params[i]?).getD (.sort .zero)).put (ownPut r.typeNames r.params r.nparams) 0) j

/-- What a run shows of the block over the worlds `Y`. -/
structure Delivered (Y : Judgements Φ) (D : Set Name) (c : Name) (r : RawBlock) (S F : DSkel) (Ms : List Nest) (Gs : Nat → List Tree) : Prop
    extends Flattened Φ c r S F Ms Gs where
  facts : S.Facts Y D c r
  flatGroups : F.Groups Y D r.params (selfLevels r.params)
  flatTyping : F.Typing Y D r.params (selfLevels r.params)

namespace R.Blk

theorem grouped_of {M : Mem} {r : RawBlock} {n : Nat} {R k : Nat → Nat} {Q : Nat → Nat → Nat} (h : RowsOf M r n R k Q) :
    r.ctors = r.types.flatMap fun t => r.ctorsOf t.name := by
  rw [h.types, List.flatMap_map]
  conv => lhs; rw [h.ctors]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact (h.ctorsOf (List.mem_range.1 hs)).symm

section
variable {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] [Relevels (Need.worlds B)] {I q : Nat} {m M : Mem} {G : Ghost} {b : Nat → Nat} {r : RawBlock} {c : Name}
  {us : List RawLevel} {D : Set Name}

theorem NestShown.delivered (H : NestShown Φ B M us I G.term b q r m G) (hf : (skelAt G.term b q).Facts (Need.worlds B).says D c r)
    (hd : Φ.decl c = some (.block r)) (hcD : c ∉ D) (hO : Due B m G I) (h0 : G.term noBound = none) (W : Params r.params us)
    (hL : ∀ t, Sees B m G I t → t.levelsIn r.params = true) (hN : ∀ t, Sees B m G I t → t.consts Φ ⊆ D) (L : Linked Φ M G.term b q r)
    (HH : HeadSays M b q) (nums : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g)) (O : OwnTerms G.term b q r) (hr : RecsAt b M r (b (q + 9)) (b (q + 10)))
    (C : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r' ∧ r'.LevelsOK)
    (old : ∀ a ∈ D, ∀ d, Φ.decl a = some (.block d) → RecordOK d) (fresh : ∀ a ∈ D, ∀ d, Φ.decl a = some d → c ∉ d.consts Φ) :
    ∃ F Ms Gs, Delivered (Need.worlds B).says D c r (skelAt G.term b q) F Ms Gs := by
  obtain ⟨says, flat, pos, noK⟩ := H
  set q' := b (b (q + 20)) with eq'
  have hi : ∀ J ∈ (skelAt G.term b q).insts, ∀ d, Φ.decl J.head = some (.block d) → RecordOK d := fun J hJ d => by
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hJ
    exact old _ (hf.groups.insts g J hg).1 d
  have ho := hf.records hi
  have hk := hf.formsOK hi
  have lv := (hf.recs ho hk).2
  have n0 : b (q' + 6) = 0 := flat.nums.2.2.2.2
  have p0 : 0 < b (q' + 3) := by
    have := class_lt L HH flat (Nat.zero_le _) (L.record (g := 0) (Nat.zero_le _)).pos
    omega
  have S := says.self W hL hO p0 fun g hg => absurd hg (by omega)
  have Go := S.groups hO hN
  have Ty := S.typing hO hN h0
  have G' : (flatSkel G.term b q').Groups (Need.worlds B).says D r.params (selfLevels r.params) := Go.eta _
  have T' : (flatSkel G.term b q').Typing (Need.worlds B).says D r.params (selfLevels r.params) :=
    ⟨Ty.params, Ty.lengths, Ty.own, Ty.indices, Ty.fields, Ty.targets, fun s Cs ix he => absurd he (by simp [flatSkel])⟩
  have l1 : ∀ p < b (q' + 3), (tmAt G.term (b (ownCell b q' p))).levelsIn r.params := fun p hp => (own_fine hL S hp).2
  have l2 : ∀ (s i : Nat) C, DGroup.ctor ⟨(flatSkel G.term b q').own, (flatSkel G.term b q').ctors⟩ s i = some C →
      ((flatSkel G.term b q').ctorTree s C).levelsIn r.params ∧ s < b (q' + 3) := fun s i C hC => by
    obtain ⟨hs, hi, rfl, _, h1⟩ := block_ctor S hC
    have h2 := h1.levels hL
    rw [DSkel.ctorTree, show (flatSkel G.term b q').own.length = b (q' + 3) by simp [flatSkel, skelAt, ownAt]]
    exact ⟨h2, hs⟩
  have C1 : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r' ∧ r'.params.Nodup := fun g hg => by
    obtain ⟨c, ls, r', h, lv⟩ := C g hg
    refine ⟨c, ls, r', h, ?_⟩
    obtain ⟨_, t, _, _, ht, -⟩ := h.sort
    have := (lv t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? ht))))).1
    rwa [show t.toConst.params = r'.params from (h.type _ t ht).1] at this
  have C2 : ∀ g < b (q + 6), ∃ c qs ls, LevNames M b G.term (b (q + 7) + 16 * g) c qs ls ∧ qs.Nodup := fun g hg =>
    have ⟨_, _, _, h, nd⟩ := C1 g hg; ⟨_, _, _, lev_names L hg h, nd⟩
  have en : nameOf M (gcAt M (recRow b (b (q + 10)) 0) 0) = r.mark := by
    have p9 : 0 < b (q + 9) := flat.nums.2.2.2.1 ▸ p0
    have h1 := congrArg (·[0]?) hr.names
    simp only [hr.recs, List.map_map, List.getElem?_map, List.getElem?_range p9, Option.map_some] at h1
    have h2 : 0 < r.types.length := (L.record (g := 0) (Nat.zero_le _)).length ▸ (L.record (g := 0) (Nat.zero_le _)).pos
    cases e : r.types with
    | nil => rw [e] at h2; cases h2
    | cons t ts =>
      rw [e] at h1
      simp only [recNames, List.map_cons, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [RawBlock.mark, RawBlock.typeNames, e]
      exact h1
  have eκ : classVar G.term Φ b q r = (skelAt G.term b q).flatClass (flatSkel G.term b q') Φ r := by
    funext i
    rw [classVar, DSkel.flatClass, flat_len flat]
  have cells : ∀ p < b (q' + 3), ∀ i < b (ownCell b q' p + 3), let e := ctorCell b (ownCell b q' p) i
      tmAt G.term (b (e + 3)) = (Tree.bvar (b e + (b (q' + 3) - 1 - p))).apps (argsOf (b (ownCell b q' p + 1)) (tmAt G.term (b (e + 3)))) ∧
        (tmAt G.term (b (e + 6))).levelsIn r.params := fun p hp i hi => by
    obtain ⟨-, -, -, _, h1⟩ := block_ctor (s := p) (c := i) S (eachCtor_at (ctorAt G.term b) hp hi)
    refine ⟨h1.target.1, ?_⟩
    obtain ⟨⟨g, s⟩, h⟩ : ∃ k, ((skelAt G.term b q).classes Φ r)[p]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by rw [classes_length L HH, ← flat.nums.2.2.2.1]; exact hp)⟩
    obtain ⟨hg, hs, rfl, -⟩ := class_cell L HH h
    obtain ⟨n1, n2⟩ := links HH flat C2 hg hs
    rw [(n2 i (n1.2 ▸ hi)).whole, h1.target.1]
    have := h1.levels hL
    rw [ctorAt_length] at this
    exact this
  have XH : FlatHyp (Need.worlds B).says M G.term b q (b (q + 20)) q' (b (b (q + 20) + 1)) r D c us := {
    link := L, head := HH, says := eκ ▸ en ▸ flat, conts := C1, facts := hf, records := ho, owns := O, nums := nums, decl := hd, fresh := hcD
    terms := ⟨fun p hp i hi => ⟨(cells p hp i hi).2, (cells p hp i hi).1⟩⟩ }
  have X : (skelAt G.term b q).Flat (flatSkel G.term b q') Φ r (markedNests Φ G.term b q (b (q + 20)) r) (rootTrees G.term b (b (b (q + 20) + 16)) (b (b (q + 20)))) := XH.flat
  have l3 : ∀ (s i : Nat) C, DGroup.ctor ⟨(flatSkel G.term b q').own, (flatSkel G.term b q').ctors⟩ s i = some C →
      ((flatSkel G.term b q').ctorTree s C).ShownCtor Φ (· < (flatSkel G.term b q').own.length) := fun s i C hC => by
      obtain ⟨hs, hi, rfl, -⟩ := block_ctor S hC
      have h2 := S.shown n0 pos hs hi
      dsimp only at h2
      rwa [DSkel.ctorTree, show (flatSkel G.term b q').own.length = b (q' + 3) by simp [flatSkel, skelAt, ownAt]]
  have l5 : ∀ (s i : Nat) C φ (f : Nat) A ψ, DGroup.ctor ⟨(flatSkel G.term b q').own, (flatSkel G.term b q').ctors⟩ s i = some C →
      formsAt (flatSkel G.term b q').forms s i = some φ → C.fields[f]? = some A → φ[f]? = some ψ → A.Goes Φ (flatSkel G.term b q').own.length f ψ := fun s i C φ f A ψ hC hφ hA hψ => by
      obtain ⟨hs, hi, rfl, -⟩ := block_ctor S hC
      have h1 : formsAt (flatSkel G.term b q').forms s i = some (ctorForms G.term b (ctorCell b (b (q' + 4) + 16 * s) i)) := eachCtor_at (fun _ => ctorForms G.term b) hs hi
      cases hφ.symm.trans h1
      have hf : f < b (ctorCell b (b (q' + 4) + 16 * s) i) := by have := (List.getElem?_eq_some_iff.1 hψ).1; rwa [ctorForms_length] at this
      rw [ctorForms_get hf] at hψ
      cases hψ
      have eA : A = tmAt G.term (b (b (ctorCell b (b (q' + 4) + 16 * s) i + 1) + 2 * f)) := by
        have hA := hA
        simp only [ctorAt, teleAt, List.map_map, List.getElem?_map] at hA
        rw [List.getElem?_range hf] at hA
        simp only [Option.map_some, Option.some.injEq] at hA
        exact hA.symm
      rw [eA, show (flatSkel G.term b q').own.length = b (q' + 3) by simp [flatSkel, skelAt, ownAt]]
      exact S.goes n0 pos hs hi hf
  have l4 : ∀ J ∈ (skelAt G.term b q).insts, (recordOf Φ r J.head).isK ≠ some true := fun J hJ => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hJ
    have hg := List.mem_range.mp hg
    obtain ⟨n, ls, h1, h2, r', h3, rows⟩ := L.inst g hg
    have e : recordOf Φ r (instAt G.term b (b (q + 7) + 16 * g)).head = r' := by rw [show (instAt G.term b (b (q + 7) + 16 * g)).head = nameOf M n by rw [instAt, h1], recordOf, h3]
    show (recordOf Φ r (instAt G.term b (b (q + 7) + 16 * g)).head).isK ≠ some true
    rw [e, RawBlock.isK, RawBlock.flags, List.head?_eq_getElem?, rows.type_get rows.pos]
    have h4 := flag_false.mpr (noK g hg)
    simp only [Option.map_some, typeOf]
    split <;> simp [h4]
  have rows : ∀ g < b (q + 6), RowsOf M (recordOf Φ r (instAt G.term b (b (q + 7) + 16 * g)).head) (b (b (q + 7) + 16 * g + 3)) (typeRow b (b (b (q + 7) + 16 * g + 4)))
      (ctorCount b (b (b (q + 7) + 16 * g + 4))) (ctorRow b (b (b (q + 7) + 16 * g + 4))) := fun g hg => by
    obtain ⟨n, ls, h1, h2, r', h3, rows⟩ := L.inst g hg
    have e : recordOf Φ r (instAt G.term b (b (q + 7) + 16 * g)).head = r' := by rw [show (instAt G.term b (b (q + 7) + 16 * g)).head = nameOf M n by rw [instAt, h1], recordOf, h3]
    exact e ▸ rows
  have l7 : ∀ J ∈ (skelAt G.term b q).insts, ∀ (j : Nat) U, J.params[j]? = some U → (U.put (ownPut r.typeNames r.params r.nparams) 0).NotSelfAt (· ∈ (recordOf Φ r J.head).typeNames) J.levels
      (fun i => ((J.params[i]?).getD (.sort .zero)).put (ownPut r.typeNames r.params r.nparams) 0) j := by
    intro J hJ j U hU
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hJ
    have hg := List.mem_range.mp hg
    have R := rows g hg
    obtain ⟨_, _, _, _, _, _, A, _⟩ := XH.cont hg
    have par : ∀ i < b (b (q + 7) + 16 * g + 1), (instAt G.term b (b (q + 7) + 16 * g)).params[i]? = some (tmAt G.term (b (b (b (q + 7) + 16 * g + 2) + i))) := fun i hi => by
      simp [instAt, paramsOf, hi]
    have hj : j < b (b (q + 7) + 16 * g + 1) := by simpa [instAt, paramsOf] using (List.getElem?_eq_some_iff.1 hU).1
    cases (par j hj).symm.trans hU
    rw [← (A.args j hj).2]
    intro c us bs e hl hn
    rw [RawBlock.typeNames, R.types, List.map_map] at hn
    obtain ⟨s, hs, h⟩ := List.mem_map.1 hn
    have hs := List.mem_range.1 hs
    have h : nameOf M (gcAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) s) 0) = c := h
    rcases flat.self g hg j hj s hs us bs (by rw [h]; exact e) hl with ⟨i, a, h1, h2⟩ | h2
    · have hi : i < b (b (q + 7) + 16 * g + 1) := Nat.lt_trans (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h1).1 hl) hj
      exact .inl ⟨i, a, h1, by
        dsimp only
        rw [par i hi, Option.getD_some, ← (A.args i hi).2]; exact h2⟩
    · obtain ⟨c', ls, r', K, -⟩ := C g hg
      have e' : recordOf Φ r (instAt G.term b (b (q + 7) + 16 * g)).head = r' := by rw [show (instAt G.term b (b (q + 7) + 16 * g)).head = c' by rw [instAt, K.head], recordOf, K.decl]
      rw [e'] at R
      have ht := R.type_get hs
      have h3 := (K.type s _ ht).2.2.1
      rw [h, tmAt, h3] at h2
      rw [show (instAt G.term b (b (q + 7) + 16 * g)).levels = ls by rw [instAt, K.head]]
      have h4 : (typeOf M (typeRow b (b (b (q + 7) + 16 * g + 4)) s)).name = c := h
      exact .inr (by simpa [h4] using h2)
  exact ⟨_, _, _, {
    facts := hf, flatGroups := G', flatTyping := T', flat := X, recs := (hf.recs ho hk).1, levels := lv, records := ho, formsOK := hk
    flatOwn := fun A hA => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
      exact l1 s (List.mem_range.mp hs)
    flatCtors := fun s i C hC => ⟨(l2 s i C hC).1, l3 s i C hC⟩
    goes := l5
    recNames := hr.names
    grouped := grouped_of (L.record (g := 0) (Nat.zero_le _))
    texts := DSkel.closed_of X hf hd G' hcD fresh
    noK := l4, notSelf := l7 }⟩

end

end R.Blk

end Soulgem
