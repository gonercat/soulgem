module

public import Soulgem.Statement.TypedDef
public import Soulgem.Theory.Gate.Derived
public import Soulgem.Theory.Blocks.Agree
public import Soulgem.Theory.Blocks.OwnVars

/-! `read` is the translation of terms that the checker is proved against. -/

@[expose] public section

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {Φ : Table} {E : Env ζ} {pl : Place} {C : Scope ζ}

structure Link (Φ : Table) (E : Env ζ) (pl : Place) (C : Scope ζ) : Prop where
  term : ∀ c, C.term c = constTerm (blockTerms Φ) E pl c
  projects : ∀ c, C.projects c = canProj Φ pl c
  block : ∀ c, C.block c = Φ.recordAt pl c

theorem level_eq {ps : List Name} (hl : ps.length = ℓ) (l : RawLevel) :
    level (ℓ := ℓ) ps l = if l.levelsIn ps then some (l.eval (levelAt ps)) else none := by
  subst hl
  induction l with
  | zero => rfl
  | succ a ih => by_cases h : a.levelsIn ps <;> simp [level, ih, RawLevel.levelsIn, RawLevel.eval, h]
  | max a b i1 i2 | imax a b i1 i2 =>
    simp only [level, i1, i2, RawLevel.levelsIn, RawLevel.eval]
    by_cases h : a.levelsIn ps <;> by_cases h' : b.levelsIn ps <;> simp [h, h']
  | param u =>
    simp only [level, RawLevel.levelsIn, RawLevel.eval, levelAt, List.idxOf_lt_length_iff, decide_eq_true_eq]
    split <;> rfl

theorem levels_eq {ps : List Name} (hl : ps.length = ℓ) (ls : List RawLevel) :
    ls.mapM (level (ℓ := ℓ) ps) =
      if ls.all (·.levelsIn ps) then some (ls.map (·.eval (levelAt ps))) else none := by
  induction ls with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, ih, level_eq hl, List.all_cons, List.map_cons]
    by_cases h : a.levelsIn ps <;> by_cases h' : l.all (·.levelsIn ps) <;> simp [h, h']

theorem trConst_eq (c : Name) (ls : List (Level ℓ)) :
    trConst (blockTerms Φ) E pl c ls = (constTerm (blockTerms Φ) E pl c).bind (atLevels ls) := by
  simp only [trConst, constTerm, Option.bind_assoc]

noncomputable def interpWith (Φ : Table) (E : Env ζ) (pl : Place) (ps : List Name) (lit : Literal → Option (Expr ζ ℓ 0)) :
    Interp ζ ℓ := ⟨levelAt ps, trConst (blockTerms Φ) E pl, lit, canProj Φ pl⟩

theorem readWith_eq (L : Link Φ E pl C) {ps : List Name} (hl : ps.length = ℓ) (lit : Literal → Option (Expr ζ ℓ 0))
    (t : Tree) : ∀ {n : Nat} (bv : List (Expr ζ ℓ n)),
    readWith C ps lit bv t = if t.levelsIn ps then go (interpWith Φ E pl ps lit) noVal bv t else none := by
  induction t with
  | atom | bvar => intros; simp [readWith, go, Tree.levelsIn]
  | sort l => intros; by_cases h : l.levelsIn ps <;> simp [readWith, go, Tree.levelsIn, level_eq hl, interpWith, h]
  | lit l => intros; simp [readWith, go, Tree.levelsIn, interpWith]
  | const c ls =>
    intros
    simp only [readWith, go, Tree.levelsIn, levels_eq hl, L.term, interpWith, trConst_eq]
    cases constTerm (blockTerms Φ) E pl c <;> by_cases h : ls.all (·.levelsIn ps) <;> simp [h]
  | app a b i1 i2 =>
    intros
    simp only [readWith, go, Tree.levelsIn, i1, i2]
    by_cases h : a.levelsIn ps <;> by_cases h' : b.levelsIn ps <;> simp [h, h']
  | lam a b i1 i2 | pi a b i1 i2 =>
    intros
    simp only [readWith, go, Tree.levelsIn, i1, i2, noVal_up]
    by_cases h : a.levelsIn ps <;> by_cases h' : b.levelsIn ps <;> simp [h, h']
  | letE a b c i1 i2 i3 =>
    intros
    simp only [readWith, go, Tree.levelsIn, i1, i2, i3, noVal_up]
    by_cases h : a.levelsIn ps <;> by_cases h' : b.levelsIn ps <;> by_cases h2 : c.levelsIn ps <;> simp [h, h', h2]
  | proj S i e ih =>
    intros
    simp only [readWith, go, Tree.levelsIn, ih, L.projects, interpWith]
    by_cases h : e.levelsIn ps <;> simp [h]
    rfl

theorem levelsIn_level {ps : List Name} {l : RawLevel} (h : l.levelsIn []) : l.levelsIn ps := by
  induction l <;> simp_all [RawLevel.levelsIn]

theorem levelsIn_nil {ps : List Name} {t : Tree} (h : t.levelsIn []) : t.levelsIn ps := by
  induction t with
  | sort l => exact levelsIn_level h
  | const c ls => exact List.all_eq_true.mpr fun l hl => levelsIn_level (List.all_eq_true.mp h l hl)
  | _ => simp_all [Tree.levelsIn]

theorem expand_eq (Φ : Table) (l : Literal) : read.expand l = Φ.expand l := by cases l <;> rfl

theorem lit_eq (L : Link Φ E pl C) {ps : List Name} (hl : ps.length = ℓ) (l : Literal) :
    readWith C ps (fun _ => none) ([] : List (Expr ζ ℓ 0)) (read.expand l) =
      (trLit (blockTerms Φ) E pl l).map fun e => e{(fun p => p.elim0 : Param 0 → Level ℓ)} := by
  have hP := Φ.plain_expand l
  rw [readWith_eq L hl, expand_eq Φ, ite_eq_left (levelsIn_nil hP.1), trLit, ite_eq_left hP.1]
  cases h : go (bareInterp (blockTerms Φ) E pl fun _ => Level.zero (ℓ := 0)) noVal ([]) (Φ.expand l) with
  | some e =>
    have T : Transport (.refl : Sigs.Prefix ζ ζ) ([]) ([]) (fun p => p.elim0 : Param 0 → Level ℓ)
        (bareInterp (blockTerms Φ) E pl fun _ => .zero) (interpWith Φ E pl ps fun _ => none) := by
      refine ⟨fun l hl => ?_, fun c us e h => ?_, fun l e h => by simp [bareInterp] at h, fun S h => h⟩
      · rw [RawLevel.subst_nil]
        induction l with
        | param u => simp [RawLevel.levelsIn] at hl
        | _ => simp_all [RawLevel.eval, RawLevel.levelsIn]
      · have := trConst_transport blockTerms_lawful (.refl : E.Prefix E) (fun _ _ h => h)
          (fun p => p.elim0 : Param 0 → Level ℓ) c us e h
        rw [show (.refl : E.Prefix E).sigs = .refl from rfl, Expr.map_refl] at this
        rwa [Expr.map_refl]
    simpa [Tree.instL_nil] using go_transport T _ ([]) e hP.1 h
  | none =>
    cases h2 : go (interpWith Φ E pl ps fun _ => none) (noVal : Val ζ ℓ 0) ([]) (Φ.expand l) with
    | none => rfl
    | some e =>
      have h3 := go_isSome (ℓ₁ := ℓ) (ℓ₂ := 0) (I₁ := interpWith Φ E pl ps fun _ => none) (I₂ := bareInterp (blockTerms Φ) E pl fun _ => Level.zero (ℓ := 0))
        (fun c us₁ us₂ hu hs => trConst_isSome E pl c us₁ us₂ hu hs) rfl _ (by rw [hP.2.1]; exact fun _ h => h.elim)
        (noVal : Val ζ ℓ 0) (noVal : Val ζ 0 0) (fun _ _ h => by simp at h) ([]) ([]) rfl (h := by rw [h2]; rfl)
      rw [h] at h3
      cases h3

theorem read_eq (L : Link Φ E pl C) (ps : List Name) (bv : List (Expr ζ ℓ n)) (t : Tree) :
    read C ps bv t = readAt Φ E pl ps noVal bv t := by
  unfold read readAt
  by_cases h : ps.Nodup ∧ ps.length = ℓ
  · rw [ite_eq_left h, readWith_eq L h.2, funext (lit_eq L h.2)]
    simp only [h, and_true]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]

theorem read_closed (L : Link Φ E pl C) (ps : List Name) (t : Tree) :
    read C ps ([] : List (Expr ζ ps.length 0)) t = trClosed (blockTerms Φ) E pl ps t := by
  rw [read_eq L]
  simp only [readAt, trClosed, and_true]
  by_cases h : t.levelsIn ps ∧ ps.Nodup
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

end Soulgem.Short
