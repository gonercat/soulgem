module

public import Soulgem.Theory.Truth.Truth
public import Soulgem.Theory.Typing.QuotType
public import Metalean.Typing.Env.Within

import Metalean.Meta.Typing

/-! The three axioms as the file writes them convert to the axioms of the theory. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place} {ℓ n : Nat}

theorem app_congr {k : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ k} {C : Expr ζ ℓ (k + 1)}
    {σ : Subst ζ ℓ k n} {f f' a a' : Expr ζ ℓ n} (hf : E[Γ] ⊢ f ≡ f' : (Expr.forallE A C).subst σ)
    (ha : E[Γ] ⊢ a ≡ a' : A.subst σ) : E[Γ] ⊢ .app f a ≡ .app f' a' : C.subst (σ.extend a) := by
  have h := Defeq.app (t' := C.subst σ.lift) hf ha
  rwa [Expr.inst_subst_lift] at h

section
variable {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem eq_congr {ηe : Head ζ (.inductive Eq.sig)} {l : Level ℓ} {α α' a a' b b' : Expr ζ ℓ n}
    (hq : (E.get ηe).block = Eq.block) (hα : E[Γ] ⊢ α ≡ α' : .sort l) (ha : E[Γ] ⊢ a ≡ a' : α)
    (hb : E[Γ] ⊢ b ≡ b' : α) :
    E[Γ] ⊢ .app (.app (.app (qEq ηe l).wkClosed α') a') b' ≡ Quot.eqApp ηe l α a b : .prop := by
  have h := app_congr (app_congr (app_congr (closed_ty (Γ := Γ) (qEq_ty (l := l) hq)) hα)
    (a := a) (a' := a') (by simpa [Subst.extend, Fin.snoc] using ha))
    (a := b) (a' := b') (by simpa [Subst.extend, Fin.snoc] using hb)
  exact ((eq_app3 hE hΓ hq hα.left ha.left hb.left).trans
    (by simpa [Subst.extend, Fin.snoc, Expr.prop] using h)).symm

theorem iff_app {η : Head ζ (.inductive Iff.sig)} (us : Fin 0 → Level ℓ) {a b : Expr ζ ℓ n}
    (hq : (E.get η).block = Iff.block) (ha : E[Γ] ⊢ a : .prop) (hb : E[Γ] ⊢ b : .prop) :
    E[Γ] ⊢ .app (.app ((iffTerm η){us}.wkClosed) a) b ≡
      .ind η 0 nofun ![a, b] nofun : .prop := by
  have ht : E[.nil] ⊢ (.lam .prop (.lam .prop (.ind η 0 nofun ![.var 0, .var 1] nofun)) :
      Expr ζ ℓ 0) : .forallE .prop (.forallE .prop .prop) := by typing
  have he : (iffTerm η){us} =
      (.lam .prop (.lam .prop (.ind η 0 nofun ![.var 0, .var 1] nofun)) : Expr ζ ℓ 0) := by
    simp [iffTerm, funext_iff]
    exact nofun
  rw [he]
  have h := app_sub (app_sub (closed_ty (Γ := Γ) ht) (a := a) (by simpa [Expr.prop] using ha))
    (a := b) (by simpa [Expr.prop] using hb)
  have hr := beta_sub (a := b) (beta_sub (a := a) (closed_start (n := n) E
    (.lam .prop (.lam .prop (.ind η 0 nofun ![.var 0, .var 1] nofun)) : Expr ζ ℓ 0)))
  simp [Subst.extend, Fin.snoc, Fin.fun_vecCons, Fin.const_fin_one] at hr
  convert hr.defeq hE hΓ (by simpa [Expr.prop] using h) using 2
  exact funext nofun

theorem nonempty_app {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))} {l : Level ℓ} {α : Expr ζ ℓ n}
    (hq : (E.get η).block = Nonempty.block r) (hα : E[Γ] ⊢ α : .sort l) :
    E[Γ] ⊢ .app ((nonemptyTerm η){fun _ : Fin 1 => l}.wkClosed) α ≡
      .ind η 0 (fun _ => l) (fun _ => α) nofun : .prop := by
  have ht : E[.nil] ⊢ (.lam (.sort l) (.ind η 0 (fun _ => l) (fun _ => .var 0) nofun) :
      Expr ζ ℓ 0) : .forallE (.sort l) .prop := by typing
  have he : (nonemptyTerm η){fun _ : Fin 1 => l} =
      (.lam (.sort l) (.ind η 0 (fun _ => l) (fun _ => .var 0) nofun) : Expr ζ ℓ 0) := by
    simp [nonemptyTerm, funext_iff]
    exact nofun
  rw [he]
  have h := app_sub (closed_ty (Γ := Γ) ht) (a := α) (by simpa using hα)
  have hr := beta_sub (a := α) (closed_start (n := n) E
    (.lam (.sort l) (.ind η 0 (fun _ => l) (fun _ => .var 0) nofun) : Expr ζ ℓ 0))
  simp [Subst.extend] at hr
  convert hr.defeq hE hΓ (by simpa [Expr.prop] using h) using 2
  all_goals first
    | exact funext nofun
    | exact funext fun i => by obtain rfl := Fin.eq_zero i; rfl

end

theorem ofFn_one {l : Level ℓ} {us : Fin 1 → Level ℓ} (h : ([l]) = List.ofFn us) :
    us = fun _ => l := by
  funext i
  obtain rfl := Fin.eq_zero i
  simpa using h.symm

theorem eq_translated (hS : B.Std) (hE : Builds B E pl) {l : Level ℓ} {e} (ho : Φ.Own `Eq)
    (h : trConst B E pl `Eq ([l]) = some e) :
    ∃ η, (E.get η).block = Eq.block ∧ e = (eqTerm η){fun _ : Fin 1 => l} := by
  obtain ⟨η, x, hb, hx, he⟩ := trConst_block hS hE h ho
    (fun d hd h' => (fixedRecord_of_declares hd h').1 rfl) Eq.block_map hS.eqBlock
  obtain rfl := hS.eq _ _ _ hb hx
  obtain ⟨us, rfl, hu⟩ := exists_of_atLevels he
  exact ⟨η, hb, by rw [ofFn_one hu]⟩

theorem iff_const (hS : B.Std) (hE : Builds B E pl) {e} (ho : Φ.Own `Iff)
    (h : trConst B E pl `Iff ([] : List (Level ℓ)) = some e) :
    ∃ η, (E.get η).block = Iff.block ∧ ∃ us : Fin 0 → Level ℓ, e = (iffTerm η){us} := by
  obtain ⟨η, x, hb, hx, he⟩ := trConst_block hS hE h ho
    (fun d hd h' => (fixedRecord_of_declares hd h').2.1 rfl) Iff.block_map hS.iffBlock
  obtain rfl := hS.iff _ _ _ hb hx
  obtain ⟨us, rfl, -⟩ := exists_of_atLevels he
  exact ⟨η, hb, us, rfl⟩

theorem nonempty_const (hS : B.Std) (hE : Builds B E pl) {l : Level ℓ} {e} (ho : Φ.Own `Nonempty)
    (h : trConst B E pl `Nonempty ([l]) = some e) :
    ∃ (r : Bool) (η : _), (E.get η).block = Nonempty.block r ∧ e = (nonemptyTerm η){fun _ : Fin 1 => l} := by
  obtain ⟨η, x, hb, hx, he⟩ := trConst_block hS hE h ho
    (fun d hd h' => (fixedRecord_of_declares hd h').2.2.1 rfl) (Nonempty.block_map _) hS.nonemptyBlock
  obtain rfl := hS.nonempty _ _ _ hb hx
  obtain ⟨us, rfl, hu⟩ := exists_of_atLevels he
  exact ⟨_, η, hb, by rw [ofFn_one hu]⟩

theorem quot_consts (hE : Builds B E pl) {q : Name} (hq : Φ.decl q = some .quot)
    (hp : (pl q).isSome) : ∃ (η : Head ζ .init_quot) (ηe : _), E.get η = .quot ηe Φ.version.legacy ∧
      ∀ c ∈ quotNames, ∀ us : List (Level ℓ),
        trConst B E pl c us = (quotTerm E η c).bind (atLevels us) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e, η, h1, h2, h3, h4, -⟩ := hE.get hi
  rw [hq] at h1; cases h1
  simp only [trEntry, Option.map_eq_some_iff] at h2
  obtain ⟨ηe, _, h2⟩ := h2
  cases h2
  refine ⟨η, _, h4, fun c hc us => ?_⟩
  simp [trConst, Φ.home_of_declares hq (c := c) hc, hi, h3, headTerm]

theorem quot_pair (hS : B.Std) (hE : Builds B E pl) {l : Level ℓ} {e k} (ho : Φ.Own `Quot)
    (h : trConst B E pl `Quot ([l]) = some e) (h' : trConst B E pl `Quot.mk ([l]) = some k) :
    ∃ (η : Head ζ .init_quot) (ηe : _), E.get η = .quot ηe Φ.version.legacy ∧ e = qQuot η l ∧
      k = qMk η l := by
  obtain ⟨_, _, _, _, d, _, _, _, _, h1, h2, -⟩ := trConst_record hS hE h
  obtain rfl := (fixedRecord_of_declares (ho.symm.trans h1) h2).2.2.2.2.2 (.inl rfl)
  have hp : (pl (Φ.home `Quot)).isSome := by
    cases hp : pl (Φ.home `Quot) with
    | none => simp [trConst, hp] at h
    | some => rfl
  obtain ⟨η, ηe, h3, h4⟩ := quot_consts (ℓ := ℓ) hE h1 hp
  rw [h4 _ (by simp [quotNames])] at h h'
  rw [quotTerm_quot] at h
  rw [quotTerm_mk] at h'
  obtain ⟨us, rfl, hu⟩ := exists_of_atLevels h
  obtain ⟨vs, rfl, hv⟩ := exists_of_atLevels h'
  obtain rfl := ofFn_one hu
  obtain rfl := ofFn_one hv
  exact ⟨η, ηe, h3, qQuot_inst _, qMk_inst _⟩

theorem eqTerm_inst {η : Head ζ (.inductive Eq.sig)} {l : Level ℓ} :
    (eqTerm η){fun _ : Fin 1 => l} = qEq η l := by
  simp [eqTerm, Quot.eqApp, Fin.const_fin_one, funext_iff]

theorem pi_same {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {b b' : Expr ζ ℓ (n + 1)} {l l' : Level ℓ}
    (hA : E[Γ] ⊢ A : .sort l) (hb : E[Γ.snoc A] ⊢ b ≡ b' : .sort l') :
    E[Γ] ⊢ .forallE A b ≡ .forallE A b' : .sort (.imax l l') := .forallEDF hA hb hb

section
variable (hS : B.Std) (hE : Builds B E pl) (lv : Name → Level ℓ)
include hS hE

theorem propext_standard {e} (h1 : Φ.Own `Eq) (h2 : Φ.Own `Iff)
    (h : go (interp B E pl lv) noVal ([]) propextRaw = some e) : StandardAxiom E e := by
  simp [propextRaw, go, upBv, Option.bind_eq_some_iff, interp, RawLevel.eval] at h
  obtain ⟨i, hi, q, hq, rfl⟩ := h
  obtain ⟨η, hη, us, rfl⟩ := iff_const hS hE h2 hi
  obtain ⟨θ, hθ, rfl⟩ := eq_translated hS hE h1 hq
  rw [eqTerm_inst]
  refine .propext (fun i => i.elim0) (u := .imax .one (.imax .one (.imax .zero .zero))) hθ hη ?_
  rw [show (ClassicalEnv.propextType θ η){fun i : Fin 0 => i.elim0} =
      (.forallE .prop (.forallE .prop (.forallE (.ind η 0 nofun ![.var 0, .var 1] nofun)
        (Quot.eqApp θ .one .prop (.var 0) (.var 1)))) : Expr ζ ℓ 0) by
    simp [ClassicalEnv.propextType, Quot.eqApp, funext_iff]
    exact nofun]
  have c1 : E[#t[(.prop : Expr ζ ℓ 0)]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have c2 := c1.snoc (A := .prop) ⟨_, .sortDF⟩
  have hi := iff_app (E := E) hE.envWF c2 us hη (a := .var 0) (b := .var 1) (CtxWF.var 0 c2)
    (CtxWF.var 1 c2)
  have body (X : Expr ζ ℓ 2) (hX : E[#t[.prop, .prop]] ⊢ X : .prop) :
      E[(#t[.prop, .prop] : Ctx ζ ℓ 0 2).snoc X] ⊢
        .app (.app (.app (qEq θ .one).wkClosed .prop) (.var 0)) (.var 1) ≡
          Quot.eqApp θ .one .prop (.var 0) (.var 1) : .prop := by
    have c3 := c2.snoc ⟨_, hX⟩
    exact eq_congr hE.envWF c3 hθ .sortDF (CtxWF.var 0 c3) (CtxWF.var 1 c3)
  exact pi_same .sortDF (pi_same .sortDF (.forallEDF hi (body _ hi.left) (body _ hi.right)))

theorem choice_standard {e} (h1 : Φ.Own `Nonempty)
    (h : go (interp B E pl lv) noVal ([]) choiceRaw = some e) : StandardAxiom E e := by
  simp [choiceRaw, go, upBv, Option.bind_eq_some_iff, interp, RawLevel.eval] at h
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨_, η, hη, rfl⟩ := nonempty_const hS hE h1 hi
  refine .choice (fun _ => lv `u) (u := .imax (.succ (lv `u)) (.imax .zero (lv `u))) hη ?_
  rw [show (ClassicalEnv.classicalChoiceType η){fun _ : Fin 1 => lv `u} =
      (.forallE (.sort (lv `u)) (.forallE (.ind η 0 (fun _ => lv `u) (fun _ => .var 0) nofun)
        (.var 0)) : Expr ζ ℓ 0) by
    simp [ClassicalEnv.classicalChoiceType, funext_iff]
    exact nofun]
  have c1 : E[#t[(.sort (lv `u) : Expr ζ ℓ 0)]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have hi := nonempty_app (E := E) hE.envWF c1 hη (α := .var 0) (CtxWF.var 0 c1)
  exact pi_same .sortDF (.forallEDF hi (CtxWF.var 0 (c1.snoc ⟨_, hi.left⟩))
    (CtxWF.var 0 (c1.snoc ⟨_, hi.right⟩)))

theorem quotSound_standard {e} (h1 : Φ.Own `Eq) (h2 : Φ.Own `Quot)
    (h : go (interp B E pl lv) noVal ([]) (quotSoundRaw Φ.version) = some e) :
    StandardAxiom E e := by
  simp [quotSoundRaw, go, upBv, Option.bind_eq_some_iff, interp, RawLevel.eval] at h
  obtain ⟨_, ⟨_, ⟨q, hq, c, hc, rfl⟩, k, hk, rfl⟩, k', hk', rfl⟩ := h
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
  obtain ⟨θ, hθ, rfl⟩ := eq_translated hS hE h1 hq
  obtain ⟨η, ηe, hη, rfl, rfl⟩ := quot_pair hS hE h2 hc hk
  rw [eqTerm_inst]
  have hl := quotSort_eval hη (.param `u) lv
  simp only [RawLevel.eval] at hl
  rw [hl]
  refine .quotSound (ηquot := η) (fun _ => lv `u) (u := .imax (.succ (lv `u)) (.imax
    (.imax (lv `u) (.imax (lv `u) .one)) (.imax (lv `u) (.imax (lv `u) (.imax .zero .zero))))) hθ ?_
  rw [show (ClassicalEnv.quotSoundType θ η ((E.get η).quotLevel (.param 0))){fun _ : Fin 1 => lv `u} =
      (.forallE (.sort (lv `u)) (.forallE (.forallE (.var 0) (.forallE (.var 0) .prop))
        (.forallE (.var 0) (.forallE (.var 0) (.forallE (.app (.app (.var 1) (.var 2)) (.var 3))
          (Quot.eqApp θ ((E.get η).quotLevel (lv `u)) (.quot η (lv `u) (.var 0) (.var 1))
            (.quotMk η (lv `u) (.var 0) (.var 1) (.var 2))
            (.quotMk η (lv `u) (.var 0) (.var 1) (.var 3))))))) : Expr ζ ℓ 0) by
    simp [ClassicalEnv.quotSoundType, Quot.eqApp, funext_iff]]
  have c1 : E[#t[(.sort (lv `u) : Expr ζ ℓ 0)]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have t1 : E[#t[(.sort (lv `u) : Expr ζ ℓ 0)]] ⊢ .forallE (.var 0) (.forallE (.var 0) .prop) :
    .sort (.imax (lv `u) (.imax (lv `u) .one)) := by typing
  have c2 := c1.snoc ⟨_, t1⟩
  have t2 := CtxWF.var 0 c2
  have c3 := c2.snoc ⟨_, t2⟩
  have t3 := CtxWF.var 0 c3
  have c4 := c3.snoc ⟨_, t3⟩
  have t4 : E[#t[(.sort (lv `u) : Expr ζ ℓ 0), .forallE (.var 0) (.forallE (.var 0) .prop), .var 0,
    .var 0]] ⊢ .app (.app (.var 1) (.var 2)) (.var 3) : .prop := by typing
  have c5 := c4.snoc ⟨_, t4⟩
  have a5 := CtxWF.var 0 c5
  have r5 := CtxWF.var 1 c5
  have hr (i : Fin 5) (hi : E[_] ⊢ .var i : .var 0) :=
    quotMk_app (η := η) hE.envWF c5 a5 r5 hi
  exact pi_same .sortDF (pi_same t1 (pi_same t2 (pi_same t3 (pi_same t4
    (eq_congr hE.envWF c5 hθ (quot_app hE.envWF c5 a5 r5) (hr 2 (CtxWF.var 2 c5))
      (hr 3 (CtxWF.var 3 c5)))))))

end

theorem standard_axiom (hS : B.Std) (hE : Builds B E pl) {c : Name} (hst : IsStandard Φ c)
    {ps : List Name} {A : Tree} (hd : Φ.decl c = some (.axiom ps A)) {A'}
    (hA : trClosed B E pl ps A = some A') : StandardAxiom E A' := by
  have direct (a : Name) (h : Φ.home a ∈ A.consts Φ) : Φ.Own a := hst.2 _ (.single ⟨_, hd, h⟩)
  have hrec := hst.2 c .refl
  rw [hd, Table.fixed] at hrec
  unfold trClosed at hA
  split at hA
  · rcases hst.1 with rfl | rfl | rfl <;>
      simp only [fixedRecord, Lean.Name.str.injEq, reduceCtorEq, String.reduceEq, and_false,
        ite_true, ite_false, Option.some.injEq, RawDecl.axiom.injEq] at hrec <;>
      obtain ⟨rfl, rfl⟩ := hrec
    · exact propext_standard hS hE _ (direct _ (by simp [propextRaw, Tree.consts]))
        (direct _ (by simp [propextRaw, Tree.consts])) hA
    · exact choice_standard hS hE _ (direct _ (by simp [choiceRaw, Tree.consts])) hA
    · exact quotSound_standard hS hE _ (direct _ (by simp [quotSoundRaw, Tree.consts]))
        (direct _ (by simp [quotSoundRaw, Tree.consts])) hA
  · cases hA

end Soulgem
