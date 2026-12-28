module

public import Soulgem.Rules.Connect.CtorText

/-! The recursive fields of both blocks: the same class, and equal binders and indices. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)
open Inj (J SubEq TyD)

section
variable {X : Inj.Sig} {Con : TyD → Prop} {n : Nat} (R : TE.Ready X Con)
include R

/-- Function types that end in one former have equal binders and equal arguments. -/
theorem pis_inj {T : TyD} (hT : Con T) {l1 l2 : List Level} : ∀ {γ γ' : Tele} {Γ : Ctx} {D1 D2 is is' : List Term} {l : Level}, Inj.CtxOK X n Γ → D1.length = D2.length →
    J X n Γ (pis γ (apps (.const T.name l1) (D1 ++ is))) (pis γ' (apps (.const T.name l2) (D2 ++ is'))) (.sort l) →
    γ.length = γ'.length ∧ (∀ (e : Nat) A A', γ[e]? = some A → γ'[e]? = some A' → Eqv X n ((γ.take e).reverse ++ Γ) A A') ∧ Pts (Eqv X n (γ.reverse ++ Γ)) is is'
  | [], [], Γ, D1, D2, is, is', l, hΓ, hl, e =>
    ⟨rfl, nofun, ((Soulgem.Rules.eqs_args (R.inj.tycon hΓ hT e).2).split hl).2⟩
  | [], _ :: _, _, _, _, _, _, _, hΓ, _, e => (R.inj.tycon_pi hΓ hT e).elim
  | _ :: _, [], _, _, _, _, _, _, hΓ, _, e => (R.inj.tycon_pi hΓ hT (.symmS e)).elim
  | A :: γ, A' :: γ', Γ, D1, D2, is, is', l, hΓ, hl, e => by
    obtain ⟨⟨_, e1⟩, _, e2⟩ := R.inj.pi hΓ e
    obtain ⟨h7, h8, h9⟩ := pis_inj hT (γ := γ) (γ' := γ') (Γ := A :: Γ) ⟨⟨_, (e1.regular R.cl hΓ).2.1⟩, hΓ⟩ hl e2
    refine ⟨by simp [h7], fun i B B' hB hB' => ?_, by simpa using h9⟩
    cases i with
    | zero => cases hB; cases hB'; exact ⟨_, e1⟩
    | succ i => simpa using h8 i B B' hB hB'

/-- Contexts whose entries differ in the spelling of levels. -/
theorem sub_eqL {P : Ctx} {Δ Δ' : Tele} (hl : Δ.length = Δ'.length) (h : ∀ (i : Nat) A A', Δ[i]? = some A → Δ'[i]? = some A' → A.EqUpToLevels A')
    (h1 : ∀ i ≤ Δ'.length, Inj.CtxOK X n ((Δ'.take i).reverse ++ P)) (h2 : ∀ (i : Nat) A, Δ[i]? = some A → A.LScoped n) :
    ∀ i ≤ Δ'.length, SubEq X n ((Δ'.take i).reverse ++ P) ((Δ.take i).reverse ++ P) .var .var := by
  intro i
  induction i with
  | zero => intro _; simpa using SubEq.id R.cl (by simpa using h1 0 (Nat.zero_le _))
  | succ i ih =>
    intro hi
    have hX := List.getElem?_eq_getElem (l := Δ) (i := i) (by omega)
    have hX' := List.getElem?_eq_getElem (l := Δ') (i := i) (by omega)
    have h3 := h1 (i + 1) hi
    rw [List.take_add_one, hX'] at h3 ⊢
    rw [List.take_add_one, hX]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] at h3 ⊢
    obtain ⟨⟨_, h4⟩, h5⟩ := h3
    have e := Near.eq R (.lev (eqL_symm (h i _ _ hX hX')) (h2 i _ hX)) h5 h4
    have ih := ih (by omega)
    have key : ∀ v B, (Δ[i] :: ((Δ.take i).reverse ++ P))[v]? = some B → J X n (Δ'[i] :: ((Δ'.take i).reverse ++ P)) (.var v) (.var v) ((B.shift (v + 1) 0).subst .var) := by
      intro v B hB
      rw [subst_var]
      cases v with
      | zero => cases hB; exact .conv (.var rfl (h4.weaken R.cl)) (e.weaken R.cl)
      | succ v =>
        have h5 := ih.left v B hB
        rw [subst_var] at h5
        refine (congrArg (J X n _ (.var (v + 1)) (.var (v + 1))) ?_).mp (h5.weaken R.cl)
        rw [LeanRules.Term.shift_eq_subst, LeanRules.Term.shift_eq_subst, subst_subst, LeanRules.Term.shift_eq_subst]
        refine subst_congr fun w => ?_
        simp only [Term.subst, Nat.not_lt_zero, ite_false]; congr 1
    exact ⟨⟨⟨_, h4⟩, h5⟩, key, key, key⟩

end

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E E' : LeanRules.Env}

theorem formOf_cls {ps : List Name} {m : Nat} : ∀ {φ : DForm} {k : Nat}, match formOf ps m k φ with | none => φ.cls = none | some (_, j, _) => ∃ g, φ.cls = some (g, j)
  | .const, _ => rfl
  | .recur j is, _ => ⟨j.1, rfl⟩
  | .pi A φ, k => by
    have := formOf_cls (ps := ps) (m := m) (φ := φ) (k := k + 1)
    rw [show formOf ps m k (.pi A φ) = (formOf ps m (k + 1) φ).map fun (γ, x) => (lower m k (tm ps A) :: γ, x) from rfl, show (DForm.pi A φ).cls = φ.cls from rfl]
    revert this
    cases formOf ps m (k + 1) φ <;> exact id

theorem formS_cls {ps : List Name} {m : Nat} : ∀ {φ : DForm} {k : Nat}, φ.cls = (formS ps m k φ).map (·.2.1)
  | .const, _ => rfl
  | .recur j is, _ => rfl
  | .pi A φ, k => by
    have := formS_cls (ps := ps) (m := m) (φ := φ) (k := k + 1)
    rw [show formS ps m k (.pi A φ) = (formS ps m (k + 1) φ).map fun (γ, x) => (lower m k (tm ps A) :: γ, x) from rfl, show (DForm.pi A φ).cls = φ.cls from rfl, Option.map_map]
    exact this

/-- A field that repeats a family, closed. -/
theorem close_occurrence {B : Block} {p j : Nat} {γ : Tele} {is : List Term} {f : Family} (hf : B.fams[j]? = some f) :
    B.close p (B.occurrence p γ j is) = pis γ (apps ((f.at B f.name).shift (p + γ.length) 0) is) := by
  have hj := (List.getElem?_eq_some_iff.1 hf).1
  have back {t : Term} {e : Nat} : (t.shift B.fams.length (p + e)).subst (upn e (upn p (TE.clo B))) = t := by
    rw [shift_eq_subst, subst_subst]
    refine (subst_congr fun v => ?_).trans subst_var
    by_cases h1 : v < p + e
    · simp only [h1, ite_true, Term.subst, upn_eq]
      by_cases h2 : v < e
      · simp only [h2, ite_true]
      · simp only [h2, ite_false, show v - e < p by omega, ite_true, Term.shift, Nat.not_lt_zero]; congr 1; omega
    · simp only [h1, ite_false, Term.subst, upn_eq, show ¬ v + B.fams.length < e by omega, show ¬ v + B.fams.length - e < p by omega]
      have : TE.clo B (v + B.fams.length - e - p) = .var (v - e - p) := by
        simp only [TE.clo, show ¬ v + B.fams.length - e - p < B.fams.length by omega, ite_false]
        split <;> (congr 1; omega)
      rw [this]
      simp only [Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega
  rw [close_ups, Block.occurrence, subst_pis]
  congr 1
  · refine List.ext_getElem? fun i => ?_
    simp only [Tele.shift, List.getElem?_mapIdx, Option.map_map]
    cases γ[i]? with
    | none => rfl
    | some X => simp only [Option.map_some, Function.comp_apply, back]
  · simp only [Tele.shift, List.length_mapIdx, subst_apps, Term.subst, List.map_map]
    congr 1
    · simp only [upn_eq, show ¬ γ.length + p + (B.fams.length - 1 - j) < γ.length by omega, show ¬ γ.length + p + (B.fams.length - 1 - j) - γ.length < p by omega, ite_false]
      rw [show γ.length + p + (B.fams.length - 1 - j) - γ.length - p = B.fams.length - 1 - j by omega, TE.clo, show B.fams.length - 1 - (B.fams.length - 1 - j) = j by omega, hf]
      simp only [show B.fams.length - 1 - j < B.fams.length by omega, ite_true]
      simp only [shift_eq_subst, subst_subst]
      refine subst_congr fun v => ?_
      simp only [Term.subst, Nat.not_lt_zero, ite_false]; congr 1; omega
    · refine (List.map_congr_left fun t _ => ?_).trans (List.map_id _)
      exact back

end Soulgem.Conn
