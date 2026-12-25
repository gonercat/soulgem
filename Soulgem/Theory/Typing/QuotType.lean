/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Syntax/Quot.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
module

public import Soulgem.Theory.Typing.Quot

import Metalean.Meta.Typing

/-! The types of the quotient constants, over the equality of the file. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {ℓ n : Nat}

section
variable {E : Env ζ} {η : Head ζ .init_quot} {ηe : Head ζ (.inductive Eq.sig)} {l l' : Level ℓ}

abbrev qEq (ηe : Head ζ (.inductive Eq.sig)) (l : Level ℓ) : Expr ζ ℓ 0 :=
  .lam (.sort l) (.lam (.var 0) (.lam (.var 0) (Quot.eqApp ηe l (.var 0) (.var 1) (.var 2))))

theorem qEq_ty (hq : (E.get ηe).block = Eq.block) : E[.nil] ⊢ qEq ηe l :
    .forallE (.sort l) (.forallE (.var 0) (.forallE (.var 0) .prop)) := by
  typing

theorem qEq_beta (E : Env ζ) {α a b : Expr ζ ℓ n} :
    E ⊢ .app (.app (.app (qEq ηe l).wkClosed α) a) b ⤳* Quot.eqApp ηe l α a b := by
  have h := beta_sub (a := b) (beta_sub (a := a) (beta_sub (a := α) (closed_start E (qEq ηe l))))
  simp [Subst.extend, Fin.snoc, Fin.fun_vecCons, Fin.const_fin_one] at h
  convert h using 2

theorem eq_app3 {Γ : Ctx ζ ℓ 0 n} {α a b : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hq : (E.get ηe).block = Eq.block) (hα : E[Γ] ⊢ α : .sort l) (ha : E[Γ] ⊢ a : α)
    (hb : E[Γ] ⊢ b : α) :
    E[Γ] ⊢ Quot.eqApp ηe l α a b ≡ .app (.app (.app (qEq ηe l).wkClosed α) a) b : .prop := by
  have h := app_sub (app_sub (app_sub (closed_ty (Γ := Γ) (qEq_ty (l := l) hq)) hα)
    (a := a) (by simpa [Subst.extend, Fin.snoc] using ha))
    (a := b) (by simpa [Subst.extend, Fin.snoc] using hb)
  exact ((qEq_beta E).defeq hE hΓ (by simpa [Subst.extend, Fin.snoc, Expr.prop] using h)).symm

theorem compatType_wk {α r β f : Expr ζ ℓ n} : (Quot.compatType ηe l α r β f).wk =
    Quot.compatType ηe l α.wk r.wk β.wk f.wk := by
  change Expr.wkN _ 1 = Quot.compatType ηe l (α.wkN 1) (r.wkN 1) (β.wkN 1) (f.wkN 1)
  simp only [Expr.wkN_eq_subst, Quot.compatType_subst]

section
variable {Γ : Ctx ζ ℓ 0 n} {α r β f : Expr ζ ℓ n}

theorem compat_var (hΓ : E[Γ.snoc (Quot.compatType ηe l α r β f)] ⊢ ok) (A : Expr ζ ℓ (n + 1)) :
    E[(Γ.snoc (Quot.compatType ηe l α r β f)).snoc A] ⊢ .var (Fin.last n).castSucc :
      Quot.compatType ηe l α.wk.wk r.wk.wk β.wk.wk f.wk.wk := by
  have h := (CtxWF.varLast hΓ).wk A
  rw [compatType_wk, compatType_wk] at h
  rwa [show (Expr.var (Fin.last n) : Expr ζ ℓ _).wk = .var (Fin.last n).castSucc from
    Expr.var_wkN _ 1] at h

theorem relType_wk : (Quot.relType α).wk = Quot.relType α.wk := by
  change Expr.wkN _ 1 = Quot.relType (α.wkN 1)
  rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, relType_subst]

theorem arrow_wk : (Expr.forallE α β.wk).wk = .forallE α.wk β.wk.wk := by
  change Expr.wkN _ 1 = Expr.forallE (α.wkN 1) (β.wkN 1).wk
  simp only [Expr.wkN_eq_subst, Expr.subst, Expr.wk_subst_lift]

abbrev rawCompat (ηe : Head ζ (.inductive Eq.sig)) (l : Level ℓ) (α r β f : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .forallE α (.forallE α.wk (.forallE
    (.app (.app r.wk.wk (.var (Fin.last n).castSucc)) (.var (Fin.last (n + 1))))
    (.app (.app (.app (qEq ηe l).wkClosed β.wk.wk.wk)
      (.app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)))
      (.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)))))

theorem compat_raw (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hq : (E.get ηe).block = Eq.block)
    (hα : E[Γ] ⊢ α : .sort l) (hr : E[Γ] ⊢ r : Quot.relType α) (hβ : E[Γ] ⊢ β : .sort l')
    (hf : E[Γ] ⊢ f : .forallE α β.wk) :
    E[Γ] ⊢ Quot.compatType ηe l' α r β f ≡ rawCompat ηe l' α r β f typ := by
  have c1 := hΓ.snoc ⟨_, hα⟩
  have a1 : E[Γ.snoc α] ⊢ α.wk : .sort l := hα.wk α
  have c2 := c1.snoc ⟨_, a1⟩
  have a2 : E[(Γ.snoc α).snoc α.wk] ⊢ α.wk.wk : .sort l := a1.wk α.wk
  have r1 := hr.wk α
  rw [relType_wk] at r1
  have r2 := r1.wk α.wk
  rw [relType_wk] at r2
  have h2 : E[(Γ.snoc α).snoc α.wk] ⊢ .app (.app r.wk.wk (.var (Fin.last n).castSucc))
    (.var (Fin.last (n + 1))) : .prop := by typing
  have c3 := c2.snoc ⟨_, h2⟩
  have f1 := hf.wk α
  rw [arrow_wk] at f1
  have f2 := f1.wk α.wk
  rw [arrow_wk] at f2
  have f3 := f2.wk (.app (.app r.wk.wk (.var (Fin.last n).castSucc)) (.var (Fin.last (n + 1))))
  rw [arrow_wk] at f3
  have b3 : E[((Γ.snoc α).snoc α.wk).snoc (.app (.app r.wk.wk (.var (Fin.last n).castSucc))
    (.var (Fin.last (n + 1))))] ⊢ β.wk.wk.wk : .sort l' := ((hβ.wk _).wk _).wk _
  have a3 : E[((Γ.snoc α).snoc α.wk).snoc (.app (.app r.wk.wk (.var (Fin.last n).castSucc))
    (.var (Fin.last (n + 1))))] ⊢ α.wk.wk.wk : .sort l := a2.wk _
  exact .forallE_cod hα (.forallE_cod a1 (.forallE_cod h2 (.ofDefEq
    (eq_app3 (l := l') hE c3 hq b3 (by typing) (by typing)))))

end

theorem qLift_raw (hE : EnvWF E) (hq : (E.get (E.get η).eqHead).block = Eq.block) :
    E[.nil] ⊢ qLift E η l l' : .forallE (.sort l) (.forallE (Quot.relType (.var 0))
      (.forallE (.sort l') (.forallE (.forallE (.var 0) (.var 2))
        (.forallE (rawCompat (E.get η).eqHead l' (.var 0) (.var 1) (.var 2) (.var 3))
          (.forallE (.app (.app (qQuot η l).wkClosed (.var 0)) (.var 1)) (.var 2)))))) := by
  have c1 : E[#t[.sort l]] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have t1 : E[#t[.sort l]] ⊢ Quot.relType (.var 0) : .sort (.imax l (.imax l .one)) := by typing
  have c2 := c1.snoc ⟨_, t1⟩
  have c3 := c2.snoc (A := .sort l') ⟨_, .sortDF⟩
  have t3 : E[#t[.sort l, Quot.relType (.var 0), .sort l']] ⊢ .forallE (.var 0) (.var 2) :
    .sort (.imax l l') := by typing
  have c4 := c3.snoc ⟨_, t3⟩
  have mH := compat_raw (α := .var 0) (r := .var 1) (β := .var 2) (f := .var 3) hE c4 hq
    (l := l) (l' := l') (by typing) (by typing) (by typing) (by typing)
  have c5 := c4.snoc mH.left
  have q5 := quot_app (η := η) (l := l) (α := .var 0) (r := .var 1) hE c5
    (CtxWF.var 0 c5) (CtxWF.var 1 c5)
  have c6 := c5.snoc ⟨_, q5.left⟩
  have mQ := TypeEq.forallE_congr (.ofDefEq q5) (IsType.typeEq (t := .var 2) ⟨l', CtxWF.var 2 c6⟩)
  have h6 := Defeq.quotLiftDF (η := η) (l₁ := l) (l₂ := l') (CtxWF.var 0 c6) (CtxWF.var 1 c6)
    (CtxWF.var 2 c6) (CtxWF.var 3 c6) (compat_var c5 _) (CtxWF.var 5 c6)
  have h0 := lam_ty (Γ := .nil) ⟨_, .sortDF⟩ (lam_ty ⟨_, t1⟩ (lam_ty ⟨_, .sortDF⟩ (lam_ty ⟨_, t3⟩
    (lam_ty mH.left (lam_ty ⟨_, q5.left⟩ h6)))))
  exact (TypeEq.forallE_cod .sortDF (.forallE_cod t1 (.forallE_cod .sortDF (.forallE_cod t3
    (.forallE_congr mH mQ))))).conv h0

end

theorem quotSort_eval {E : Env ζ} {η : Head ζ .init_quot} {ηe} {v : Version}
    (h : E.get η = .quot ηe v.legacy) (u : RawLevel) (lv : Name → Level ℓ) :
    (v.quotSort u).eval lv = (E.get η).quotLevel (u.eval lv) := by
  rw [h]
  cases hf : v.legacy
  · simp [Version.quotSort, hf, Entry.quotLevel, RawLevel.eval]; rfl
  · simp [Version.quotSort, hf, Entry.quotLevel]

def EqTerm (B : Blocks Φ) : Prop :=
  ∀ (w : World B) (η : Head w.ζ (.inductive Eq.sig)) b i, w.place (Φ.home `Eq) = some i →
    w.ζ.lookup i = some ⟨_, η⟩ → (w.env.get η).block = Eq.block →
    Φ.decl (Φ.home `Eq) = some (.block b) → B.term w.env η b `Eq = some ⟨1, qEq η (.param 0)⟩

theorem World.quot_consts (hB : EqTerm B) (w : World B) {q : Name}
    (hq : Φ.decl q = some .quot) (hp : (w.place q).isSome) :
    ∃ η : Head w.ζ .init_quot, (w.env.get (w.env.get η).eqHead).block = Eq.block ∧
      w.env.get η = .quot (w.env.get η).eqHead Φ.version.legacy ∧
      (∀ c ∈ quotNames, ∀ us : List (Level w.ℓ),
        trConst B w.env w.place c us = (quotTerm w.env η c).bind (atLevels us)) ∧
      (w.place (Φ.home `Eq)).isSome ∧ ∀ us : List (Level w.ℓ), trConst B w.env w.place `Eq us =
        atLevels us ⟨1, qEq (w.env.get η).eqHead (.param 0)⟩ := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ζ₀, E₀, pl₀, pre, d, sig, e, η, h1, h2, h3, h4, h5⟩ := w.builds.get hi
  rw [hq] at h1; cases h1
  simp only [trEntry, Option.map_eq_some_iff] at h2
  obtain ⟨ηe, he, h2⟩ := h2
  cases h2
  have hb := w.builds.envWF.eqBlock η
  have hη : (w.env.get η).eqHead = ηe.map pre.sigs := by rw [h4]; rfl
  simp only [eqEntry, Option.bind_eq_some_iff] at he
  obtain ⟨j, hj, ⟨sg, x⟩, hx, he⟩ := he
  split at he
  · next hs =>
    dsimp only at hs
    subst hs
    cases he
    have hj' := h5 _ _ hj
    have hx' := Sigs.lookup_map pre.sigs hx
    obtain ⟨_, _, _, _, d', sig', e', η', g1, g2, g3, _, _⟩ := w.builds.get hj'
    rw [hx'] at g3
    cases g3
    have hd : ∃ b, d' = .block b := by
      cases d' with
      | block b => exact ⟨b, rfl⟩
      | _ => simp [trEntry, Option.map_eq_some_iff, Option.bind_eq_some_iff] at g2
    obtain ⟨b, rfl⟩ := hd
    refine ⟨η, hb, by rw [h4]; rfl, fun c hc us => ?_, by simp [hj'], fun us => ?_⟩
    · simp [trConst, Φ.home_of_declares hq (c := c) hc, hi, h3, headTerm]
    · rw [hη] at hb ⊢
      simp [trConst, hj', hx', headTerm, g1, hB w _ b _ hj' hx' hb g1]
  · cases he

theorem quot_typed (hB : EqTerm B) {q c : Name} (hq : Φ.decl q = some .quot)
    (hc : c ∈ quotNames) {ps A ls} (hA : quotType Φ.version c = some (ps, A))
    (hl : ls.length = ps.length) : Typed B (.const c ls) (A.instL ps ls) := by
  have hh : ∀ c ∈ quotNames, Φ.home c = q := fun c hc => Φ.home_of_declares hq hc
  have h1 := hh `Quot (by simp [quotNames])
  have h2 := hh `Quot.mk (by simp [quotNames])
  refine ⟨⟨?_, fun w h a ha => ?_⟩, fun w h => ?_⟩
  · simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [quotType] at hA <;> obtain ⟨rfl, rfl⟩ := hA <;> simp [Tree.instL, Tree.atoms]
  · have hp : (w.place q).isSome := h q (hh c hc).symm
    obtain ⟨_, _, _, _, h3, _⟩ := w.quot_consts hB hq hp
    have : a = q ∨ a = Φ.home `Eq := by
      simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp [quotType] at hA <;> obtain ⟨rfl, rfl⟩ := hA <;>
        simp [Tree.instL, Tree.consts, h1, h2] at ha <;> first | exact .inl ha | exact .inr ha | grind
    rcases this with rfl | rfl
    · exact hp
    · exact h3
  · have hp : (w.place q).isSome := h.1 q (hh c hc).symm
    obtain ⟨η, hb, hl', hc', _, he⟩ := w.quot_consts hB hq hp
    have hQ := hc' `Quot (by simp [quotNames])
    have hM := hc' `Quot.mk (by simp [quotNames])
    have hE := w.builds.envWF
    have fin : ∀ {t T : Expr w.ζ w.ℓ 0}, trConst B w.env w.place c (ls.map (·.eval w.lv)) = some t →
        go (interp B w.env w.place w.lv) noVal [] (A.instL ps ls) = some T →
        w.env[.nil] ⊢ t : T → w.HasType (.const c ls) (A.instL ps ls) := by
      intro t T e1 e2 e3
      exact ⟨_, _, by simp only [World.tr, go]; exact congrArg _ e1,
        go_closed _ _ w.val _ e2, e3.wkClosed⟩
    simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [quotType] at hA <;> obtain ⟨rfl, rfl⟩ := hA
    · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
      refine fin (t := qQuot η (l.eval w.lv)) ?_ ?_ qQuot_ty
      · rw [hQ]; exact (congrArg (Option.bind · _) (quotTerm_quot _ _)).trans (congrArg some (qQuot_inst _))
      · rw [← quotSort_eval hl']
        cases hf : Φ.version.legacy <;>
          simp [Tree.instL, RawLevel.subst, go, upBv, interp, RawLevel.eval, Version.quotSort, hf]
    · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
      refine fin (t := qMk η (l.eval w.lv)) ?_ ?_ (qMk_raw hE)
      · rw [hM]; exact (congrArg (Option.bind · _) (quotTerm_mk _ _)).trans (congrArg some (qMk_inst _))
      · simp [Tree.instL, RawLevel.subst, go, upBv, interp, RawLevel.eval, hQ, quotTerm, atLevels]
        rfl
    · obtain ⟨l, l', rfl⟩ := List.length_eq_two.mp hl
      refine fin (t := qLift w.env η (l.eval w.lv) (l'.eval w.lv)) ?_ ?_ (qLift_raw hE hb)
      · rw [hc' `Quot.lift (by simp [quotNames])]; exact (congrArg (Option.bind · _) (quotTerm_lift _ _)).trans (congrArg some (qLift_inst w.env _))
      · simp [Tree.instL, RawLevel.subst, go, upBv, interp, RawLevel.eval, hQ, he, quotTerm,
          atLevels, show [`u, `v].idxOf `v = 1 by simp [List.idxOf_cons]]
        exact ⟨rfl, rfl⟩
    · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp hl
      refine fin (t := qInd η (l.eval w.lv)) ?_ ?_ (qInd_raw hE)
      · rw [hc' `Quot.ind (by simp [quotNames])]; exact (congrArg (Option.bind · _) (quotTerm_ind _ _)).trans (congrArg some (qInd_inst _))
      · simp [Tree.instL, RawLevel.subst, go, upBv, interp, RawLevel.eval, hQ, hM, quotTerm,
          atLevels]
        exact ⟨rfl, rfl, rfl⟩

end Soulgem
