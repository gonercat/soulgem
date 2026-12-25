module

public import Soulgem.Checker.Gate.Rows

@[expose] public section

namespace Soulgem.R

def fileCols : List Col := [.nd, .mk, .dw, .nb, .nm, .rl, .ld, .lt, .jt, .wt, .jw, .gl, .gc, .gd, .gr]

variable {m m' : Mem} {w : Nat → Tree} {ds : List Decl}

theorem Stores.same (h : Stores m w ds) (r : ∀ c ∈ fileCols, rd m' c = rd m c) : Stores m' w ds := by
  have F : Fixes m m' := .of (fun c hc i => congrFun (r c ((by decide : ∀ c ∈ Col.rl :: meaningCols, c ∈ fileCols) c hc)) i) fun _ _ => congrFun (r .gl (by decide)) _
  have gc := r .gc (by decide)
  have gd := r .gd (by decide)
  have gr := r .gr (by decide)
  have gl := r .gl (by decide)
  have dw := r .dw (by decide)
  have nm := r .nm (by decide)
  have nb := r .nb (by decide)
  have rl := r .rl (by decide)
  have nd := r .nd (by decide)
  have C : ∀ i, SameCells m m' i := fun i => by
    refine ⟨⟨congrFun nd i, congrFun (r .mk (by decide)) i⟩, fun _ j _ => ?_, fun _ j _ => ?_⟩
    · simp only [letCell, nd]; split <;> exact congrFun (r _ (by decide)) _
    · simp only [projCell, nd]; split <;> exact congrFun (r _ (by decide)) _
  have name : nameOf m' = nameOf m := funext F.name
  have tree : treeOf m' = treeOf m := funext (tree_same fun c hc i => congrFun (r c ((by decide : ∀ c ∈ [Col.nd, .wt, .jw, .rl, .gl] ++ meaningCols, c ∈ fileCols) c hc)) i)
  have wf : ∀ {t}, SharedTerm m t → SharedTerm m' t := fun h => ⟨h.1, F.wf h.2 fun i _ => C i⟩
  have eg : gcAt m' = gcAt m := by funext j k; simp only [gcAt, gc]
  have ed : gdAt m' = gdAt m := by funext j k; simp only [gdAt, gd]
  have er : grAt m' = grAt m := by funext j k; simp only [grAt, gr]
  have items : items m' = items m := by funext o; simp only [R.items, dw]
  have flag : flag m' = flag m := by funext j k; simp only [R.flag, eg]
  have names : ∀ {o}, NamesWf m o → NamesWf m' o := fun h => by simpa only [NamesWf, items, lastName, gl] using h
  have head : ∀ {j k}, HeadWf m j k → HeadWf m' j k := fun h =>
    ⟨by simpa only [eg, lastName, gl] using h.name, eg ▸ h.kind, eg ▸ names h.params⟩
  have const : ∀ {j k}, ConstWf m j k → ConstWf m' j k := fun h => ⟨head h.toHeadWf, eg ▸ wf h.type⟩
  have size : size m' = size m := by funext i; simp only [R.size, ed]
  refine ⟨name ▸ h.anonymous, ?_, ?_, ?_, ?_, ed ▸ h.first, ?_, ?_⟩
  · simpa only [NameWf, bytesOf, lastName, nm, nb, gl] using h.names
  · simpa only [LevelWf, lastName, levelCount, rl, gl] using h.levels
  · rw [h.decls]
    have : declOf m' w = declOf m w := by
      funext i
      simp only [declOf, plainOf, termAt, constOf, typeOf, ctorOf, recOf, ruleOf, namesOf, safetyOf, name, tree, eg, ed, er, items, flag]
    rw [this, declCount, declCount, gl]
  · intro i hi
    have hi : i < declCount m := by simpa only [declCount, gl] using hi
    obtain ⟨h1, h2, hl, ht, h3, h4, h5, h6, h7, h8, h9⟩ := h.wf i hi
    refine ⟨by rw [ed, size]; exact h1, fun a => ?_, fun a => ?_, fun a => ?_, by rw [ed]; exact h3, by rw [ed, flag]; exact h4, by rw [ed, flag]; exact h5,
      fun a => ?_, fun a k hk => ?_, fun a k hk => ?_, fun a k hk => ?_⟩ <;> rw [ed] at *
    · exact head (h2 a)
    · rw [eg]; exact wf (hl a)
    · rw [eg]; exact fun l => wf (ht a l)
    · exact fun l => wf (h6 a l)
    · have t := h7 a k hk
      exact ⟨const t.toConstWf, by rw [eg]; exact names t.all, by rw [eg]; exact names t.ctors, by rw [eg, flag]; exact t.bools⟩
    · have t := h8 a k hk
      exact ⟨const t.toConstWf, by simpa only [eg, lastName, gl] using t.induct, by rw [eg]; exact t.bools⟩
    · have t := h9 a k hk
      refine ⟨const t.toConstWf, by rw [eg]; exact names t.all, fun i hi => ?_, by rw [eg]; exact t.bools⟩
      rw [eg] at hi ⊢; rw [er]
      exact ⟨by simpa only [lastName, gl] using (t.rules i hi).1, wf (t.rules i hi).2⟩
  · simpa only [declCount, constCount, ed, gl] using h.last
  · simpa only [lastName, declCount, constCount, gl] using h.small

end Soulgem.R
