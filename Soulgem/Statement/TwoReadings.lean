import Soulgem.Statement.FieldClasses
import Soulgem.Theory.Blocks.Nests
import Soulgem.Statement.OneName

/-! Two blocks of the theory that read the same mutual block have the same containers, and their fields recurse into the same classes. -/

namespace Soulgem.Respell

open Metalean Metalean.Inductive
open Soulgem.Short hiding Defeq

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat}

def headInd {n : Nat} : Expr ζ ℓ n → Option ((κ : IndSig) × Head ζ (.inductive κ) × (Fin κ.nlevels → Level ℓ))
  | .lam _ b => headInd b
  | .ind (ι := κ) η _ ls _ _ => some ⟨κ, η, ls⟩
  | _ => none

theorem headInd_rename {m : Nat} (e : Expr ζ ℓ m) : ∀ {n : Nat} (ρ : Ren m n), headInd (e.rename ρ) = headInd e := by
  induction e with
  | lam A b _ ih => exact fun ρ => ih _
  | _ => exact fun _ => rfl

theorem headInd_wkClosed (e : Expr ζ ℓ 0) : ∀ n, headInd (e.wkClosed (n := n)) = headInd e
  | 0 => rfl
  | n + 1 => (headInd_rename _ _).trans (headInd_wkClosed e n)

theorem headInd_instL {ℓ' : Nat} (ls : Metalean.Param ℓ → Level ℓ') (e : Expr ζ ℓ n) :
    headInd (e.instL ls) = (headInd e).map fun x => ⟨x.1, x.2.1, fun i => (x.2.2 i){ls}⟩ := by
  induction e with
  | lam A b _ ih => exact ih
  | _ => rfl

theorem headInd_lam {m : Nat} (Δ : Ctx ζ ℓ n m) (e : Expr ζ ℓ m) : headInd (Δ.lam e) = headInd e := by
  induction Δ with
  | nil => rfl
  | snoc Δ A ih => exact ih _

def argsOf {n : Nat} : Expr ζ ℓ n → List (Expr ζ ℓ n)
  | .app f a => argsOf f ++ [a]
  | _ => []

def funOf {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n
  | .app f _ => funOf f
  | e => e

theorem apps_parts {f : Expr ζ ℓ n} : ∀ {k : Nat} (as : Fin k → Expr ζ ℓ n), argsOf (f.apps as) = argsOf f ++ List.ofFn as ∧ funOf (f.apps as) = funOf f
  | 0, as => by simp
  | k + 1, as => by
    obtain ⟨h1, h2⟩ := apps_parts (f := f) (Fin.init as)
    rw [Expr.apps_last]
    refine ⟨?_, h2⟩
    simp only [argsOf]
    rw [show (f.apps fun i => as i.castSucc) = f.apps (Fin.init as) from rfl, h1, List.ofFn_succ_last, List.append_assoc]
    rfl

theorem headInd_plain {f : Expr ζ ℓ n} {x} (h : headInd f = some x) : argsOf f = [] ∧ funOf f = f := by
  cases f with
  | lam | ind => exact ⟨rfl, rfl⟩
  | _ => cases h

theorem former_head {κ : IndSig} (a : IndArgs ζ ℓ n κ) (s : Fin κ.nsorts) :
    headInd (((a.head.formerTerm E s){a.levels}.wkClosed : Expr ζ ℓ n)) = some ⟨κ, a.head, a.levels⟩ := by
  rw [headInd_wkClosed]
  refine (headInd_instL _ _).trans ?_
  rw [Head.formerTerm, headInd_lam]
  rfl

theorem inst_unique {κ κ' : IndSig} {a : IndArgs ζ ℓ n κ} {a' : IndArgs ζ ℓ n κ'} {s s'}
    (h : ((a.head.formerTerm E s){a.levels}.wkClosed).apps a.params = ((a'.head.formerTerm E s'){a'.levels}.wkClosed).apps a'.params) :
    (⟨κ, a⟩ : Σ κ, IndArgs ζ ℓ n κ) = ⟨κ', a'⟩ := by
  have h1 := former_head (E := E) a s
  have h2 := former_head (E := E) a' s'
  obtain ⟨p1, p2⟩ := headInd_plain h1
  obtain ⟨q1, q2⟩ := headInd_plain h2
  have hf := congrArg funOf h
  have ha := congrArg argsOf h
  rw [(apps_parts _).2, (apps_parts _).2, p2, q2] at hf
  rw [(apps_parts _).1, (apps_parts _).1, p1, q1, List.nil_append, List.nil_append] at ha
  rw [hf, h2] at h1
  obtain ⟨η, us, ps⟩ := a
  obtain ⟨η', us', ps'⟩ := a'
  cases h1
  obtain rfl : ps = ps' := funext fun i => by simpa using congrArg (·[i.val]?) ha
  rfl

theorem nmotives_eq (ι : IndSig) : ι.nmotives = ι.nsorts + ((List.finRange ι.ninsts).map fun g => (ι.insts g).nsorts).sum := by
  simp only [IndSig.nmotives, IndSig.classes, List.sigma, List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
    List.flatMap_map, List.length_flatMap]

section
variable {rd : ∀ {n : Nat}, List (Expr ζ ι.nlevels n) → Tree → Option (Expr ζ ι.nlevels n)} {b : RawBlock}
  {L : List Nest} {cs : List (List Tree)} {I I' : Inductive ζ ι} {y y' : Inductive ζ ι.flat}

theorem count_eq (h : ReadsMutual (typing E) E rd b I L cs y) (hn : b.types.length + b.nnested = ι.nmotives) (ht : b.types.length = ι.nsorts) :
    (L.map fun K => K.block.types.length).sum = b.nnested := by
  have h1 : L.map (fun K => K.block.types.length) = (List.finRange ι.ninsts).map fun g => (ι.insts g).nsorts := by
    refine List.ext_getElem (by simp [h.insts.1]) fun i h1 h2 => ?_
    have h3 : i < ι.ninsts := by simpa using h2
    have h4 : i < L.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange]
    exact (h.insts.2 ⟨i, h3⟩ L[i] (List.getElem?_eq_getElem h4)).1
  rw [h1]
  have := nmotives_eq ι
  omega

theorem types_length (h : ReadsMutual (typing E) E rd b I L cs y) (hn : b.types.length + b.nnested = ι.nmotives) (ht : b.types.length = ι.nsorts) :
    (b.unnestedTypes L).length = ι.nmotives := by
  have h1 := count_eq h hn ht
  simp only [RawBlock.unnestedTypes, List.length_mapIdx, List.length_flatMap, List.map_cons, List.sum_cons, List.length_map, RawBlock.self, h1]
  exact hn

theorem flat_unique (hE : EnvWF E) (h : ReadsMutual (typing E) E rd b I L cs y) (h' : ReadsMutual (typing E) E rd b I' L cs y')
    (hP : I'.params = I.params) (hl : I'.level = I.level) (hn : b.types.length + b.nnested = ι.nmotives) (ht : b.types.length = ι.nsorts) :
    ∃ ind inst forms, y' = other y ind inst forms ∧ ∀ s, TeleEq E y.params (y.indices s) (ind s) := by
  have hw : InductiveWF E y := h.wf
  have hw' : InductiveWF E y' := h'.wf
  have e1 := h'.params.trans (hP.trans h.params.symm)
  have e2 := h'.level.trans (hl.trans h.level.symm)
  have t1 := h.types
  have t2 := h'.types
  have c1 := h.ctors
  have c2 := h'.ctors
  obtain ⟨P, ⟨ind, lv, flv, fty, tgt⟩, inst, forms⟩ := y
  obtain ⟨P', ⟨ind', lv', flv', fty', tgt'⟩, inst', forms'⟩ := y'
  obtain rfl : P = P' := e1.symm
  obtain rfl : lv = lv' := e2.symm
  have hP := hw.paramTele.ctxWF
  have len := types_length h hn ht
  have ty (j : Fin ι.nmotives) : E[P] ⊢ (ind j).pi (.sort lv) ≡ (ind' j).pi (.sort lv) typ := by
    have h1 := List.getElem?_eq_getElem (by rw [len]; exact j.isLt : j.val < _)
    obtain ⟨A, h2, h3⟩ := t1 j _ h1
    obtain ⟨A', h2', h3'⟩ := t2 j _ h1
    cases h2.symm.trans h2'
    exact TypeEq.trans (TypeEq.symm h3) h3'
  have key (j : Fin ι.nmotives) (c) : fty j c = fty' j c ∧ tgt j c = tgt' j c := by
    obtain ⟨r, h1, h2⟩ := c1 j c
    obtain ⟨r', h1', h2'⟩ := c2 j c
    cases h1.symm.trans h1'
    obtain ⟨e1, e2⟩ := pi_inj (Option.some.inj (h2.symm.trans h2'))
    exact ⟨ofEntries_inj e1, (apps_inj e2).2⟩
  obtain rfl : fty = fty' := funext fun s => funext fun c => (key s c).1
  obtain rfl : tgt = tgt' := funext fun s => funext fun c => (key s c).2
  obtain rfl : flv = flv' := funext fun s => funext fun c => funext fun f => by
    have h1 := (hw.tele s c f.val f.isLt.le).appendCtxWF hw.ctxWF
    have hid := (((TeleEq.ofTypes fun s => TypeEq.defeq hE hP (ty s)).append (TeleWF.refl_eq (hw.tele s c f.val f.isLt.le))).append_id
      (SubstWF.id hP) (SubstWF.id hP)).1
    rw [← Tele.append_assoc, ← Tele.append_assoc] at hid
    have h2 := (hw'.fields s c f).substitution hid
    rw [Expr.subst_id, Expr.subst_id] at h2
    exact (Defeq.uniqTy hE h1 (hw.fields s c f) h2).sort_inj hE h1
  exact ⟨ind', inst', forms', rfl, fun s => (tele_of_pi hE hP (ty s)).1⟩

theorem cls_same (hE : EnvWF E) (h : ReadsMutual (typing E) E rd b I L cs y) (h' : ReadsMutual (typing E) E rd b I' L cs y')
    (hP : I'.params = I.params) (hl : I'.level = I.level) (hn : b.types.length + b.nnested = ι.nmotives) (ht : b.types.length = ι.nsorts) (g s c f) :
    (I'.forms g s c f).cls = (I.forms g s c f).cls := by
  obtain ⟨ind, inst, forms, rfl, hi⟩ := flat_unique hE h h' hP hl hn ht
  have hw : InductiveWF E y := h.wf
  have pre : Env.Prefix E (E.snoc (.inductive y)) := .step .refl
  have hE' : EnvWF (E.snoc (.inductive y)) := hE.snoc (.inductive hw)
  have here : ((E.snoc (.inductive y)).get ⟨ζ.length, .here⟩).block = y.map (.step .refl) := congrArg Entry.block (Env.get_here E (.inductive y))
  have key : ∀ (B : Inductive (ζ.snoc (.inductive ι.flat)) ι.flat), ((E.snoc (.inductive y)).get ⟨ζ.length, .here⟩).block = B → ∀ {ind inst forms},
      InductiveWF (E.snoc (.inductive y)) (other B ind inst forms) → (∀ s, TeleEq (E.snoc (.inductive y)) B.params (B.indices s) (ind s)) →
      ∀ s c f, (forms none s c f).cls = (B.forms none s c f).cls := by
    rintro _ rfl ind inst forms h1 h2
    exact cls_unique hE' rfl ⟨ζ.length, .here⟩ h1 h2
  have hc := key _ here (ind := fun s => (ind s).map pre.sigs) (inst := fun g => (inst g).map pre.sigs)
    (forms := fun g s c f => (forms g s c f).map pre.sigs) (InductiveWF.map pre h'.wf) fun s => tele_map pre (hi s)
  have hc (j : Fin ι.nmotives) (c f) : (forms none j c f).cls = (y.forms none j c f).cls :=
    (cls_map _).symm.trans ((hc j c f).trans (cls_map _))
  have hk : ∀ k : ι.Cls, ι.classes[(ι.classPos k).val] = k → ∀ c f, (I'.forms k.1 k.2 c f).cls = (I.forms k.1 k.2 c f).cls := by
    intro k
    generalize ι.classPos k = j
    rintro rfl c f
    exact (h'.forms j c f).trans ((congrArg (·.map IndSig.unflat) (hc j c f)).trans (h.forms j c f).symm)
  exact hk ⟨g, s⟩ (ι.classes_classPos _) c f

end

end Soulgem.Respell
