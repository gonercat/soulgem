module

public import Soulgem.Theory.Blocks.Shown

/-! Fields that `Shown` has, and fields that it has not. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ : Nat} {J : TypingRel ζ ℓ} {E : Env ζ}

theorem shown_redex {Γ : Ctx ζ ℓ 0 1} {A D : Expr ζ ℓ 1} : Shown J E Γ (fun _ => True) (.app (.lam D (.var 0)) A) :=
  .step (.red .beta) (Shown.type (k := 0) (x := 0) (is := nofun) trivial nofun)

theorem Shown.var {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} (x : Var n) : Shown J E Γ N (.var x) := by
  by_cases h : N x
  · exact .type (k := 0) (is := nofun) h nofun
  · exact .free ⟨1, fun _ => x, .var 0, rfl, fun _ => h⟩

theorem no_step_pi {n : Nat} {A : Expr ζ ℓ n} {b u} : ¬ WHRed E (.forallE A b) u := by
  intro h
  generalize e : Expr.forallE A b = t at h
  induction h with
  | frame K _ _ => cases K <;> cases e
  | _ => cases e

theorem not_shown_domain {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {A : Expr ζ ℓ n} {b} (hA : ¬ A.Only (¬ N ·)) : ¬ Shown J E Γ N (.forallE A b) := by
  intro h
  generalize e : Expr.forallE A b = t at h
  induction h with
  | free h =>
    obtain ⟨m, ρ, e₀, h, hN⟩ := h
    cases e₀ <;> cases e.trans h
    exact hA ⟨m, ρ, _, rfl, hN⟩
  | pi h _ _ => cases e; exact hA h
  | @type _ k _ _ is _ _ =>
    cases k with
    | zero => cases e
    | succ k => rw [Expr.apps_last] at e; cases e
  | step h _ _ =>
    subst e
    generalize e : Expr.forallE A b = t at h
    cases h with
    | red h => exact no_step_pi (e ▸ h)
    | major => cases e
    | frame K => cases K <;> cases e

theorem shown_recr {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {ι} {F : Eliminator ζ ℓ n ι} {k is c x v A} (h0 : (ι.sigOf k.1).nfields k.2 c = 0)
    (hx : J Γ x ((F.args.grp E k.1).rebuild k.2 c x) A) (hv : F.minor k.1 k.2 c = .var v) : Shown J E Γ N (F.apply k is x) := by
  refine .step (.major hx (.inr ⟨c, rfl⟩)) (.step (.red (.iota (F := F) (g := k.1))) ?_)
  have h1 : List.finRange ((ι.sigOf k.1).nfields k.2 c) = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, h0])
  have h2 : ∀ {m} (e : m = 0) (fs : Subst ζ ℓ m n), (Expr.var v).apps fs = .var v := by rintro _ rfl _; rfl
  rw [Eliminator.iotaRhs, Eliminator.ihTerms, h1, hv, h2 h0]
  exact .var v

theorem Expr.Only.field {n : Nat} {P : Var n → Prop} {ι : IndSig} {η : Head ζ (.inductive ι)} {s c ls ps fs} (h : (Expr.ctor (ℓ := ℓ) η s c ls ps fs).Only P)
    (f) : (fs f).Only P := by
  obtain ⟨m, ρ, e, h, hP⟩ := h
  cases e <;> simp only [Expr.rename] at h <;> try cases h
  exact ⟨m, ρ, _, rfl, hP⟩

theorem Expr.Only.major {n : Nat} {P : Var n → Prop} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {k is x} (h : (F.apply k is x).Only P) : x.Only P := by
  obtain ⟨m, ρ, e, h, hP⟩ := h
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := F
  cases e <;> simp only [Eliminator.apply, Expr.rename] at h <;> try cases h
  exact ⟨m, ρ, _, rfl, hP⟩

theorem Expr.Only.arg {n : Nat} {P : Var n → Prop} {t a : Expr ζ ℓ n} (h : (Expr.app t a).Only P) : a.Only P := by
  obtain ⟨m, ρ, e, h, hP⟩ := h
  cases e <;> simp only [Expr.rename, Expr.app.injEq, reduceCtorEq] at h
  exact ⟨m, ρ, _, h.2, hP⟩

theorem apply_inj {n : Nat} {ι ι' : IndSig} {F : Eliminator ζ ℓ n ι} {G : Eliminator ζ ℓ n ι'} {k is x k' is' x'} (h : F.apply k is x = G.apply k' is' x') :
    (⟨ι, F, k, is, x⟩ : Σ (ι : IndSig) (_ : Eliminator ζ ℓ n ι) (k : ι.Cls) (_ : Subst ζ ℓ (ι.ar k) n), Expr ζ ℓ n) = ⟨ι', G, k', is', x'⟩ := by
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := F
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := G
  simp only [Eliminator.apply] at h
  cases h
  rfl

theorem Expr.Only.proj {n : Nat} {P : Var n → Prop} {i} {x : Expr ζ ℓ n} (h : (Expr.proj i x).Only P) : x.Only P := by
  obtain ⟨m, ρ, e, h, hP⟩ := h
  cases e <;> simp only [Expr.rename] at h <;> try cases h
  exact ⟨m, ρ, _, rfl, hP⟩

theorem no_step_ctor {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s c ls ps fs} {u : Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} :
    ¬ HeadStep J E Γ N (.ctor η s c ls ps fs) u := by
  intro h
  generalize e : Expr.ctor η s c ls ps fs = t at h
  cases h with
  | red h => cases h <;> try cases e
             next K _ => cases K <;> cases e
  | major => cases e
  | frame K => cases K <;> cases e

theorem not_shown_major {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {ι} {F : Eliminator ζ ℓ n ι} {k is c} (h1 : ∀ d, d = c) (f₀ : Fin ((ι.sigOf k.1).nfields k.2 c))
    (H : ∀ fs, (∀ f, ¬ (fs f).Only (¬ N ·)) → ¬ Shown J E Γ N (F.iotaRhs E k.1 k.2 c fs)) {ls ps fs} (hf : ∀ f, ¬ (fs f).Only (¬ N ·)) :
    ¬ Shown J E Γ N (F.apply k is (.ctor (F.args.grp E k.1).head k.2 c ls ps fs)) := by
  intro h
  generalize e : F.apply k is (.ctor (F.args.grp E k.1).head k.2 c ls ps fs) = t at h
  induction h generalizing ls with
  | free h => subst e; exact hf f₀ (h.major.field f₀)
  | pi => cases e
  | @type _ m _ _ _ is =>
    cases m with
    | zero => cases e
    | succ m => rw [Expr.apps_last] at e; cases e
  | @step _ Γ N _ _ h h' ih =>
    generalize hx : Expr.ctor (F.args.grp E k.1).head k.2 c ls ps fs = x at e
    cases h with
    | red h =>
      cases h <;> try cases e
      case frame K hs =>
        cases K <;> try cases e
        cases apply_inj e
        subst hx
        exact no_step_ctor (Γ := Γ) (N := N) (J := J) (.red hs)
      case iota =>
        cases apply_inj e
        cases hx
        exact H _ hf h'
    | major _ hr =>
      cases apply_inj e
      subst hx
      rcases hr with hr | ⟨d, rfl⟩
      · exact hf f₀ (hr.field f₀)
      · cases h1 d
        exact ih H (fun f hf' => hf f₀ (hf'.proj.field f₀)) rfl
    | frame K hs =>
      cases K <;> try cases e
      cases apply_inj e
      subst hx
      exact no_step_ctor hs

theorem not_shown_arg {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {D a : Expr ζ ℓ n} {b} (ha : ¬ a.Only (¬ N ·)) :
    ¬ Shown J E Γ N (.app (.lam D (.forallE (.var (Fin.last n)) b)) a) := by
  have red : ∀ {u}, HeadStep J E Γ N (.lam D (.forallE (.var (Fin.last n)) b)) u → False := by
    intro u h
    generalize e : Expr.lam D (.forallE (.var (Fin.last n)) b) = t at h
    cases h with
    | red h => cases h <;> try cases e
               next K _ => cases K <;> cases e
    | major => cases e
    | frame K => cases K <;> cases e
  intro h
  generalize e : Expr.app (.lam D (.forallE (.var (Fin.last n)) b)) a = t at h
  cases h with
  | free h => subst e; exact ha h.arg
  | pi => cases e
  | @type _ m _ _ _ is =>
    cases m with
    | zero => cases e
    | succ m =>
      rw [Expr.apps_last] at e
      simp only [Expr.app.injEq] at e
      replace e := e.1
      cases m with
      | zero => cases e
      | succ m => rw [Expr.apps_last] at e; cases e
  | step h h' =>
    cases h with
    | red h =>
      cases h <;> try cases e
      case frame K hs =>
        cases K <;> cases e
        exact red (.red hs)
      case refl =>
        refine not_shown_domain (A := a) ?_ (by simpa [Expr.inst] using h')
        exact ha
    | major => cases e
    | frame K hs =>
      cases K <;> cases e
      exact red hs

theorem not_shown_erased {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {ι} {F : Eliminator ζ ℓ n ι} {k is c} (h1 : ∀ d, d = c)
    (hn : (ι.sigOf k.1).nfields k.2 c = 1) {D b} (hm : F.minor k.1 k.2 c = .lam D (.forallE (.var (Fin.last n)) b)) (hi : ∀ fs, F.ihTerms E k.1 k.2 c fs = [])
    {ls ps fs} (hf : ∀ f, ¬ (fs f).Only (¬ N ·)) : ¬ Shown J E Γ N (F.apply k is (.ctor (F.args.grp E k.1).head k.2 c ls ps fs)) := by
  refine not_shown_major h1 ⟨0, by omega⟩ (fun fs hf => ?_) hf
  rw [Eliminator.iotaRhs, hm, hi]
  have h2 : ∀ {m} (e : m = 1) (fs : Subst ζ ℓ m n) (g : Expr ζ ℓ n), g.apps fs = g.app (fs ⟨0, by omega⟩) := by rintro _ rfl _ _; rfl
  rw [h2 hn]
  exact not_shown_arg (hf _)

theorem shown_unit {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {ι} {F : Eliminator ζ ℓ n ι} {k is c is'} {x v : Var n} (h : IsStructure (ι.sigOf k.1) k.2 c)
    (h0 : (ι.sigOf k.1).nfields k.2 c = 0) (hv : F.minor k.1 k.2 c = .var v)
    (hp : ∀ p, E[Γ] ⊢ (F.args.grp E k.1).params p : ((F.args.grp E k.1).block E).paramType (F.args.grp E k.1).levels (F.args.grp E k.1).params p)
    (hx : E[Γ] ⊢ .var x : (F.args.grp E k.1).ind k.2 is') (hr : E[Γ] ⊢ (F.args.grp E k.1).rebuild k.2 c (.var x) : (F.args.grp E k.1).ind k.2 is') :
    Shown (typing E) E Γ N (F.apply k is (.var x)) :=
  shown_recr h0 (Defeq.etaStruct h hp hx hr).symm hv

end Metalean
