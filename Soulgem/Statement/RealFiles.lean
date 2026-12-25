import Soulgem.Statement.RealTexts
import Soulgem.Theory.Gate.Holds
import Soulgem.Theory.Blocks.BlockLaws
import Soulgem.Statement.DenotesIff
import Soulgem.Statement.Meaning

/-! `File.Derived` on files that `lean4export` wrote: `basicDef` and `thmProof` have it, `badDef` and
`selfProof` have not; and what the claim says of a run on them. -/

namespace Soulgem.RealFiles

open Metalean File

theorem Derives.entry {Φ : Table} {B : Blocks Φ} {pf : Name → Option Tree} {ζ : Sigs} {E : Env ζ} {pl : Place} (h : Derives B pf E pl)
    {c : Name} {d : RawDecl} (hc : (pl c).isSome) (hd : Φ.decl c = some d) : ∃ (ζ : Sigs) (E : Env ζ) (pl : Place) (sig : Sig) (e : Entry ζ sig),
      Derives B pf E pl ∧ trEntry B E pl c d = some ⟨sig, e⟩ ∧ EntryWF E e := by
  induction h with
  | nil => cases hc
  | @snoc _ _ _ c₀ _ _ _ h1 _ h2 h3 h4 _ _ ih =>
    by_cases e : c = c₀
    · subst e
      cases h2.symm.trans hd
      exact ⟨_, _, _, _, _, h1, h3, h4⟩
    · exact ih (by rwa [Function.update_of_ne e] at hc)

def basicTable : Table := ⟨.v320, [(`basicDef, .def .nil (.sort (.succ .zero)) prop)], by simp [RawDecl.declares]⟩

def proofTable : Table := ⟨.v320, [(`pImpliesP, .thm .nil idT), (`thmProof, .thm .nil twiceT)], by simp [RawDecl.declares]⟩

theorem basicDef_holds : basicDefFile.Holds basicTable where
  version := by krfl
  once := by simp [basicDefFile, Decl.names, Decl.consts]
  all d hd _ _ := by
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨_, _, .def, .head _⟩
  only c r h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨_, .head _, by decide +kernel, .def⟩

theorem thmProof_holds : thmProofFile.Holds proofTable where
  version := by krfl
  once := by simp [thmProofFile, Decl.names, Decl.consts]
  all d hd _ _ := by
    simp only [thmProofFile, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨_, _, .thm, .head _⟩
    · exact ⟨_, _, .thm, .tail _ (.head _)⟩
  only c r h := by
    simp only [proofTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .head _, by decide +kernel, .thm⟩
    · exact ⟨_, .tail _ (.head _), by decide +kernel, .thm⟩

section
variable {Φ : Table} {B : Blocks Φ}

abbrev x : Tree := .atom 0 prop

theorem prop_typed : Typed B prop (.sort (.succ .zero)) := sort_typed _
theorem x_typed : Typed B x prop := atom_typed 0 _
theorem fresh1 : (1, x) ∉ x.atoms := Tree.not_mem_own 1 x

theorem xx_typed : Typed B (.pi x x) (.sort (.imax .zero .zero)) := pi_typed (k := 1) (A := x) (C := x) x_typed x_typed fresh1

theorem idT_typed : Typed B idT (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
  pi_typed prop_typed xx_typed (by simp [Tree.atoms])

theorem twiceT_typed : Typed B twiceT (.sort (.imax (.succ .zero) (.imax (.imax .zero .zero) (.imax .zero .zero)))) :=
  pi_typed prop_typed (pi_typed (k := 1) (A := .pi x x) (C := .pi x x) xx_typed xx_typed (by simp [Tree.atoms])) (by simp [imp, Tree.atoms])

theorem idP_typed : Typed B idP idT :=
  lam_typed (k := 0) (b := .lam (.bvar 0) (.bvar 0)) (C := .pi (.bvar 0) (.bvar 1)) prop_typed
    (lam_typed (k := 1) (A := x) (b := .bvar 0) (C := x) x_typed (atom_typed 1 x) (by simp [Tree.atoms]) fresh1)
    (by simp [Tree.atoms]) (by simp [Tree.atoms])

theorem prop_eq : EqF B (.sort (.imax .zero .zero)) prop := eq_sort (by simp [LevelEq, RawLevel.eval, Level.imax_zero])
end

theorem basicDef_checked : Checked (theBlocks basicTable) `basicDef none :=
  def_law (l := .succ (.succ .zero)) (by simp [Tree.atoms]) (by decide +kernel) .nil (sort_typed _) (by simp [Tree.atoms]) (by decide +kernel)
    prop_typed.check (by krfl)

theorem basicDef_derived : basicDefFile.Derived := by
  refine ⟨basicTable, basicDef_holds, AllChecked.derivable ⟨fun _ => 0, fun c hc => ?_⟩⟩
  obtain ⟨d, hd⟩ := Table.mem_safe.mp hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hd)
  dsimp only; rw [show basicDefFile.decls.findSome? (Decl.proof `basicDef) = none by krfl]
  refine ⟨basicDef_checked, fun a ha => ?_⟩
  simp [ext, show basicTable.decl `basicDef = some (.def .nil (.sort (.succ .zero)) prop) by krfl, RawDecl.consts, Tree.consts] at ha

noncomputable abbrev B := theBlocks proofTable

theorem decl1 : proofTable.decl `pImpliesP = some (.thm .nil idT) := by krfl
theorem decl2 : proofTable.decl `thmProof = some (.thm .nil twiceT) := by krfl
theorem home1 : proofTable.home `pImpliesP = `pImpliesP := by krfl

theorem pImpliesP_checked : Checked B `pImpliesP (some idP) :=
  value_law (p := idP) (by simp [idT, Tree.atoms]) (by decide +kernel) .nil idT_typed (by simp [idP, Tree.atoms]) (by decide +kernel) idP_typed.check
    decl1 fun lv => by simp [RawLevel.eval, Level.imax_zero]

theorem twiceP_typed : Typed B twiceP twiceT := by
  have h1 : Typed B (.const `pImpliesP .nil) idT := const_typed theBlocks_lawful decl1 rfl (by simp [idT, Tree.atoms]) rfl
  have h2 : Typed B (.app (.const `pImpliesP .nil) (.pi x x)) (.pi (.pi x x) (.pi x x)) :=
    app_check (C := .pi (.bvar 0) (.bvar 1)) h1 (Red.refl _) (check_conv xx_typed prop_eq)
  exact lam_typed (k := 0) (b := .app (.const `pImpliesP .nil) imp) (C := .pi imp (.pi (.bvar 1) (.bvar 2))) prop_typed h2
    (by simp [imp, Tree.atoms]) (by simp [imp, Tree.atoms])

theorem thmProof_checked : Checked B `thmProof (some twiceP) :=
  value_law (p := twiceP) (by simp [twiceT, imp, Tree.atoms]) (by decide +kernel) .nil twiceT_typed (by simp [twiceP, imp, Tree.atoms]) (by decide +kernel)
    twiceP_typed.check decl2 fun lv => by simp [RawLevel.eval, Level.imax_zero]

theorem thmProof_derived : thmProofFile.Derived := by
  refine ⟨proofTable, thmProof_holds, AllChecked.derivable ⟨fun c => if c = `thmProof then 1 else 0, fun c hc => ?_⟩⟩
  obtain ⟨d, hd⟩ := Table.mem_safe.mp hc
  simp only [proofTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only; rw [show thmProofFile.decls.findSome? (Decl.proof `pImpliesP) = some idP by krfl]
    refine ⟨pImpliesP_checked, fun a ha => ?_⟩
    simp [ext, decl1, RawDecl.consts, Tree.consts, idT, idP] at ha
  · dsimp only; rw [show thmProofFile.decls.findSome? (Decl.proof `thmProof) = some twiceP by krfl]
    refine ⟨thmProof_checked, fun a ha => ?_⟩
    simp [ext, decl2, RawDecl.consts, Tree.consts, twiceT, twiceP, imp, home1] at ha
    subst ha
    exact ⟨Table.mem_safe.mpr ⟨_, .head _⟩, by decide +kernel⟩

/-- `theorem selfProof : ∀ p : Prop, p := selfProof` has no derivation, whatever table is chosen. -/
theorem selfProof_refused : ¬ selfProofFile.Derived := by
  rintro ⟨Φ, h, hD⟩
  obtain ⟨c, r, h1, h2⟩ := h.all _ (.head _) (by decide +kernel) (by decide +kernel)
  cases h1
  have hd := h.decl_iff.mpr h2
  refine hD.acyclic (Table.mem_safe.mpr ⟨_, h2⟩) (y := `selfProof) ?_ .refl
  dsimp only; rw [show selfProofFile.decls.findSome? (Decl.proof `selfProof) = some (.const `selfProof .nil) by krfl]
  simp [ext, hd, Tree.consts, Φ.home_eq hd rfl]

theorem sortValue_refused {Φ : Table} {B : Blocks Φ} {pf : Name → Option Tree} {c : Name} (hc : c ∈ Φ.safe)
    (hd : Φ.decl c = some (.def .nil prop (.sort (.succ .zero)))) : ¬ Derivable B pf := by
  intro h
  obtain ⟨_, _, _, h1, h1'⟩ := h.2 _ subset_rfl h.1
  obtain ⟨_, E, pl, _, _, hE, h2, h3⟩ := Derives.entry h1 ((h1' c).mpr hc) hd
  simp [trEntry, trClosed, go, Tree.levelsIn, RawLevel.levelsIn] at h2
  obtain ⟨rfl, h2⟩ := h2
  cases h2
  cases h3 with
  | «def» _ h4 =>
    have h5 := congrArg (Level.eval fun _ => 0) (TypeEq.sort_inj hE.builds.envWF .nil (Defeq.uniqTy hE.builds.envWF .nil h4 .sortDF))
    simp [RawLevel.eval] at h5

/-- `def badDef : Prop := Type` has no derivation. -/
theorem badDef_refused : ¬ badDefFile.Derived := by
  rintro ⟨Φ, h, hD⟩
  obtain ⟨c, r, h1, h2⟩ := h.all _ (.head _) (by decide +kernel) (by decide +kernel)
  cases h1
  exact sortValue_refused (Table.mem_safe.mpr ⟨_, h2⟩) (h.decl_iff.mpr h2) hD

theorem from_bytes : (∃ f, Denotes (textBytes basicDef) f ∧ f.Derived) ∧ (∃ f, Denotes (textBytes thmProof) f ∧ f.Derived) ∧
    (∀ f, Denotes (textBytes badDef) f → ¬ f.Derived) ∧ ∀ f, Denotes (textBytes selfProof) f → ¬ f.Derived :=
  ⟨⟨_, basicDef_denotes, basicDef_derived⟩, ⟨_, thmProof_denotes, thmProof_derived⟩,
    fun _ h => denotes_unique h badDef_denotes ▸ badDef_refused, fun _ h => denotes_unique h selfProof_denotes ▸ selfProof_refused⟩

/-- A run that reads `basicDef` and prints `ACCEPT 371 BYTES 0 LINES` meets the claim. -/
theorem accept_met {x : Run} (hi : x.input = some (textBytes basicDef)) (ho : x.reported = printed [.accept 371 0]) :
    Claim (· = x) File.Derived := by
  rintro _ rfl
  refine ⟨[.accept 371 0], ho ▸ List.prefix_refl _, fun before l after e => ?_, fun _ => ⟨ho, _, _, .head _⟩⟩
  cases before with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    refine ⟨rfl, rfl, _, basicDefFile, lengths.1, hi, (Short.denotes_iff _ _).mpr basicDef_denotes, basicDef_derived, fun d hd t φ hp => ?_, fun a => ?_⟩
    · obtain rfl := List.mem_singleton.mp hd
      obtain ⟨-, hp⟩ := hp
      cases φ <;> first | cases ‹NoWord _› | cases ‹Var _ _› | simp [Tm.enc, Plain.tree] at hp
    · simp only [List.not_mem_nil, iff_false]
      rintro (⟨d, hd, -, h⟩ | ⟨y, -, ⟨c, u, hd, -⟩, -⟩)
      · obtain rfl := List.mem_singleton.mp hd
        cases h
      · simp [basicDefFile] at hd
  | cons m before => simp at e

theorem accept_typed {Runs : Run → Prop} {T : File → Prop} (h : Claim Runs T) {x : Run} (hx : Runs x) (h0 : x.exit = .code 0) {b : Bytes} {f : File}
    (hi : x.input = some b) (hb : Denotes b f) : T f := by
  obtain ⟨ls, _, h2, h3⟩ := h x hx
  obtain ⟨_, n, k, h4⟩ := h3 h0
  obtain ⟨before, after, e⟩ := List.append_of_mem h4
  obtain ⟨_, _, b', f', _, h5, h6, h7, _⟩ := h2 _ _ _ e
  cases h5.symm.trans hi
  exact denotes_unique ((Short.denotes_iff _ _).mp h6) hb ▸ h7

/-- A program with the claim never ends with exit code 0 on `badDef` or `selfProof`. -/
theorem accept_never {Runs : Run → Prop} (h : Claim Runs File.Derived) {x : Run} (hx : Runs x)
    (hi : x.input = some (textBytes badDef) ∨ x.input = some (textBytes selfProof)) : x.exit ≠ .code 0 :=
  fun h0 => hi.elim (fun hi => badDef_refused (accept_typed h hx h0 hi badDef_denotes))
    fun hi => selfProof_refused (accept_typed h hx h0 hi selfProof_denotes)

end Soulgem.RealFiles
