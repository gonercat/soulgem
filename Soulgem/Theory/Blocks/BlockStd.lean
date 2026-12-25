module

public import Soulgem.Theory.Blocks.BlockLaws

/-! The five fixed blocks and their constants are translated as `Blocks.Std` asks. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ : Sigs} {E : Env ζ}

theorem eqRaw_names (v : Version) : (eqRaw v).names.Nodup := by
  simp [RawBlock.names, recNames, eqRaw, RawBlock.nnested]
theorem iffRaw_names (v : Version) : (iffRaw v).names.Nodup := by
  simp [RawBlock.names, recNames, iffRaw, RawBlock.nnested]
theorem nonemptyRaw_names (v : Version) : (nonemptyRaw v).names.Nodup := by
  simp [RawBlock.names, recNames, nonemptyRaw, RawBlock.nnested]
theorem natRaw_names (v : Version) : (natRaw v).names.Nodup := by
  simp [RawBlock.names, recNames, natRaw, RawBlock.nnested]
theorem falseRaw_names (v : Version) : (falseRaw v).names.Nodup := by
  simp [RawBlock.names, recNames, falseRaw, RawBlock.nnested]

theorem fin1_ext {α : Type} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g :=
  funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact h

theorem fin2_ext {α : Type} {f g : Fin 2 → α} (h : f 0 = g 0) (h' : f 1 = g 1) : f = g :=
  funext fun | ⟨0, _⟩ => h | ⟨1, _⟩ => h'

theorem fin0_ext {α : Type} (f g : Fin 0 → α) : f = g := funext fun i => i.elim0

theorem former_eq {η : Head ζ (.inductive Eq.sig)} (h : (E.get η).block = Eq.block) : η.formerTerm E 0 = eqTerm η := by
  simp only [Head.formerTerm, Head.formerCtx, h]
  refine congrArg (fun e => Expr.lam _ (.lam _ (.lam _ e))) ?_
  simp only [IndArgs.ind, IndArgs.subst]
  congr 1
  · exact fin1_ext rfl
  · exact fin2_ext rfl rfl
  · exact fin1_ext rfl

theorem former_iff {η : Head ζ (.inductive Iff.sig)} (h : (E.get η).block = Iff.block) : η.formerTerm E 0 = iffTerm η := by
  simp only [Head.formerTerm, Head.formerCtx, h]
  refine congrArg (fun e => Expr.lam _ (.lam _ e)) ?_
  simp only [IndArgs.ind, IndArgs.subst]
  congr 1
  · exact fin0_ext _ _
  · exact fin2_ext rfl rfl
  · exact fin0_ext _ _

theorem former_nonempty {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))} (h : (E.get η).block = Nonempty.block r) :
    η.formerTerm E 0 = nonemptyTerm η := by
  simp only [Head.formerTerm, Head.formerCtx, h]
  refine congrArg (fun e => Expr.lam _ e) ?_
  simp only [IndArgs.ind, IndArgs.subst]
  congr 1
  · exact fin1_ext rfl
  · exact fin1_ext rfl
  · exact fin0_ext _ _

theorem former_false {η : Head ζ (.inductive falseSig)} (h : (E.get η).block = falseBlock) :
    η.formerTerm E 0 = falseTerm η := by
  simp only [Head.formerTerm, Head.formerCtx, h]
  change Expr.ind _ _ _ _ _ = _
  unfold falseTerm
  congr 1 <;> exact fin0_ext _ _

section
variable {η : Head ζ (.inductive natSig)} {ℓ n m : Nat}

theorem ind_nat (ls ps is) : (Expr.ind η 0 ls ps is : Expr ζ ℓ n) = natTerm η := by
  unfold natTerm
  congr 1 <;> exact fin0_ext _ _

theorem mk_zero (ls ps fs) : (Expr.ctor η 0 0 ls ps fs : Expr ζ ℓ n) = zeroTerm η := by
  unfold zeroTerm
  congr 1 <;> exact fin0_ext _ _

theorem mk_succ (ls ps) (fs : Fin 1 → Expr ζ ℓ n) : (Expr.ctor η 0 1 ls ps fs : Expr ζ ℓ n) = succOf η (fs 0) := by
  unfold succOf
  congr 1
  · exact fin0_ext _ _
  · exact fin0_ext _ _
  · exact fin1_ext rfl

theorem succOf_rename (k : Expr ζ ℓ n) (f : Ren n m) : (succOf η k).rename f = succOf η (k.rename f) := mk_succ ..

variable (h : (E.get η).block = natBlock)
include h

theorem former_natAt (ls ps) : (⟨η, ls, ps⟩ : IndArgs ζ ℓ n natSig).former E 0 = natTerm η := by
  simp only [IndArgs.former, h]
  exact ind_nat ..

theorem fields_succ (ls ps) : (⟨η, ls, ps⟩ : IndArgs ζ ℓ n natSig).fieldTele E 0 1 = #t[natTerm η] := by
  refine Ctx.ext (k := 1) _ _ fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [IndArgs.fieldTele, Ctx.proj_ofEntries, IndArgs.block, h]
  exact former_natAt h ls ps

theorem former_nat : η.formerTerm E 0 = natTerm η := by
  simp only [Head.formerTerm, Head.formerCtx, h]
  exact ind_nat ..

theorem ctor_zero : η.ctorTerm E 0 0 = zeroTerm η := by
  simp only [Head.ctorTerm, Head.ctorCtx, h]
  exact mk_zero ..

theorem ctor_succ : η.ctorTerm E 0 1 = succTerm η := by
  simp only [Head.ctorTerm, Head.ctorCtx, h, fields_succ h]
  exact congrArg (Expr.lam _) (mk_succ ..)

theorem motive_nat (ls ps) (u : Level ℓ) :
    (⟨η, ls, ps⟩ : IndArgs ζ ℓ n natSig).majorPi E 0 u = .forallE (natTerm η) (.sort u) := by
  simp only [IndArgs.majorPi, h]
  exact congrArg (Expr.forallE · _) (ind_nat ..)

theorem minor_zero (ls ps u mo mi) : (⟨⟨η, ls, ps⟩, u, mo, mi⟩ : Eliminator ζ ℓ n natSig).minorType E none 0 0 =
    .app (mo ⟨none, 0⟩) (zeroTerm η) := by
  exact congrArg₂ Expr.app (Expr.wkN_eq_subst _ 0).symm (mk_zero ..)

theorem minor_succ (ls ps u mo mi) : (⟨⟨η, ls, ps⟩, u, mo, mi⟩ : Eliminator ζ ℓ n natSig).minorType E none 0 1 =
    .forallE (natTerm η) (.forallE (.app (mo ⟨none, 0⟩).wk (.var (Fin.last _)))
      (.app (mo ⟨none, 0⟩).wk.wk (succOf η (.var (Fin.last n).castSucc)))) := by
  simp only [Eliminator.minorType, IndArgs.grp, fields_succ h]
  refine congrArg (Expr.forallE _) ?_
  have hi : ∀ (F : Eliminator ζ ℓ (n + 1) natSig) (fs : Fin 1 → Expr ζ ℓ (n + 1)), F.args.head = η →
      F.ihTypes E none 0 1 fs = [.app (F.motive ⟨none, 0⟩) (fs 0)] := by
    rintro ⟨⟨_, _, _⟩, _, _, _⟩ fs rfl
    simp only [Eliminator.ihTypes, Eliminator.form, h]
    rfl
  refine (congrArg (fun l => Expr.arrows l _) (hi _ _ rfl)).trans ?_
  have hv : (Expr.var (Fin.last n) : Expr ζ ℓ (n + 1)).wk = .var (Fin.last n).castSucc := Expr.var_wk _
  exact congrArg₂ Expr.forallE (congrArg₂ Expr.app (Expr.wkN_eq_subst _ 1).symm rfl)
    ((congrArg Expr.wk (congrArg₂ Expr.app (Expr.wkN_eq_subst _ 1).symm (mk_succ ..))).trans
      (congrArg (Expr.app _) ((succOf_rename (η := η) (.var (Fin.last n)) _).trans (congrArg (succOf η) hv))))

theorem rec_nat (ls : Fin natSig.nlevels → Level 1) : η.recTerm E ls (.param 0) ⟨none, 0⟩ = natRecTerm η := by
  have hm : (fun i : Fin natSig.nmotives => ((η.own ls).grp E natSig.classes[i.val].1).majorPi E natSig.classes[i.val].2
      (.param 0)) = fun _ => .forallE (natTerm η) (.sort (.param 0)) := fin1_ext (motive_nat h ..)
  have hn : (fun i : Fin natSig.nminors => (η.motives ls (.param 0)).minorType E natSig.minors[i.val].1.1
      natSig.minors[i.val].1.2 natSig.minors[i.val].2) = ![.app (.var ⟨0, Nat.one_pos⟩) (zeroTerm η),
        .forallE (natTerm η) (.forallE (.app (.var ⟨0, Nat.two_pos⟩) (.var ⟨1, Nat.one_lt_two⟩))
          (.app (.var ⟨0, Nat.succ_pos 2⟩) (succOf η (.var ⟨1, by decide⟩))))] :=
    fin2_ext (minor_zero h ..) (minor_succ h ..)
  simp only [Head.recTerm, Head.recCtx, Head.elimCtx, Head.motiveCtx, hm, hn]
  simp only [h, Head.elim, IndArgs.grp]
  change Expr.lam (.wkN (.forallE (natTerm η) (.sort (.param 0))) 0) (.lam (.wkN (.app (.var ⟨0, _⟩) (zeroTerm η)) 0)
    (.lam (.wkN (.forallE (natTerm η) (.forallE (.app (.var ⟨0, _⟩) (.var ⟨1, _⟩))
          (.app (.var ⟨0, _⟩) (succOf η (.var ⟨1, _⟩))))) 1) (.lam (.ind η 0 _ _ _)
      (.recr η ⟨none, 0⟩ _ _ _ _ _ _ _)))) = _
  refine congrArg₂ Expr.lam rfl (congrArg₂ Expr.lam rfl (congrArg₂ Expr.lam
    (congrArg₂ Expr.forallE (ind_nat ..) (congrArg (Expr.forallE _) (congrArg (Expr.app _) (mk_succ ..))))
    (congrArg₂ Expr.lam (ind_nat ..) ?_)))
  congr 1
  · exact fin0_ext _ _
  · exact fin0_ext _ _
  · exact funext fun | ⟨none, ⟨0, _⟩⟩ => rfl | ⟨some g, _⟩ => g.elim0
  · exact funext fun
      | none => funext fun | ⟨0, _⟩ => fin2_ext rfl rfl
      | some g => g.elim0
  · exact fin0_ext _ _

end

theorem theBlocks_std : (theBlocks Φ).Std where
  own E _ η b c x h := by
    obtain ⟨p, h, _⟩ := blockTerm_part h
    exact Part.name_mem h
  eqBlock E pl c r h := (theBlocks_entry h).1.std (eqRaw _, ⟨_, Eq.block⟩) (by simp [stdBlocks]) rfl
  iffBlock E pl c r h := (theBlocks_entry h).1.std (iffRaw _, ⟨_, Iff.block⟩) (by simp [stdBlocks]) rfl
  nonemptyBlock E pl c r h := (theBlocks_entry h).1.std (nonemptyRaw _, ⟨_, Nonempty.block _⟩) (by simp [stdBlocks]) rfl
  natBlock E pl c r h := (theBlocks_entry h).1.std (natRaw _, ⟨_, natBlock⟩) (by simp [stdBlocks]) rfl
  falseBlock E pl c r h := (theBlocks_entry h).1.std (falseRaw _, ⟨_, falseBlock⟩) (by simp [stdBlocks]) rfl
  eq E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := Eq.sig) (eqRaw_names Φ.version) (p := .type 0) rfl E η)
    cases this; rw [former_eq hb]
  iff E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := Iff.sig) (iffRaw_names Φ.version) (p := .type 0) rfl E η)
    cases this; rw [former_iff hb]
  nonempty E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := Nonempty.sig _) (nonemptyRaw_names Φ.version) (p := .type 0) rfl E η)
    cases this; rw [former_nonempty hb]
  false E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := falseSig) (falseRaw_names Φ.version) (p := .type 0) rfl E η)
    cases this; rw [former_false hb]
  nat E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := natSig) (natRaw_names Φ.version) (p := .type 0) rfl E η)
    cases this; rw [former_nat hb]
  zero E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := natSig) (natRaw_names Φ.version) (p := .ctor 0 0) (by simp [Part.name, natRaw, RawBlock.ctorsOf]) E η)
    cases this; rw [ctor_zero hb]
  succ E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := natSig) (natRaw_names Φ.version) (p := .ctor 0 1) (by simp [Part.name, natRaw, RawBlock.ctorsOf]) E η)
    cases this; rw [ctor_succ hb]
  natRec E η x hb h := by
    have := h.symm.trans (blockTerm_of (ι := natSig) (natRaw_names Φ.version) (p := .recr ⟨none, 0⟩) rfl E η)
    have e : (Part.recr (ι := natSig) ⟨none, 0⟩).term E η (natRaw Φ.version) =
      some ⟨1, η.recTerm E nofun (.param 0 : Level 1) ⟨none, 0⟩⟩ := by
      have hn : (Part.recr (ι := natSig) ⟨none, 0⟩).name (natRaw Φ.version) = some `Nat.rec := rfl
      obtain ⟨R, hR, hl⟩ : ∃ R, (natRaw Φ.version).recs.find? (fun x => decide (x.name = `Nat.rec)) = some R ∧
        R.params.length = 1 := ⟨_, by simp only [natRaw, List.find?_cons, decide_true]; rfl, rfl⟩
      rw [Part.term, recr_find hR hn, Option.bind_some]
      generalize R.params.length = k at hl
      subst hl
      exact congrArg (fun ls => (some ⟨1, η.recTerm E ls (.param 0) ⟨none, 0⟩⟩ : Option (Σ nl, Expr _ nl 0))) (fin0_ext _ _)
    rw [e] at this
    cases this; rw [rec_nat hb]

end Soulgem
