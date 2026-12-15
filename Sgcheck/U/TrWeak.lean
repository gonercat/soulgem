import Sgcheck.U.TypeOfMono

/-! # `TrK` of a projection-free term under weakening

A `TrK` image in Spec context `Γ` lifts to an image of the lifted term in any `Γ'` that inserts binders
(`Ctx.LiftN`): each typing premise moves by `HasType.weakN`, a `let` body by `liftE`/`instE` commutation. The kernel
context `Γk` is read only by a projection's `inferK`, so for a projection-free term it is arbitrary. `TM.tr` uses
this to translate a term once in an outer context and lift the image (`trLow`). -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem liftE_liftE_comm (n m : Nat) : ∀ (e : Expr) (c d D : Nat), c ≤ d → D = d + m →
    liftE n (liftE m e c) D = liftE m (liftE n e d) c
  | .bvar i, c, d, D, h, hD => by
    subst hD
    simp only [liftE, Expr.bvar.injEq]
    by_cases h1 : i < c
    · have h2 : i < d := by omega
      have h3 : i < d + m := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h2 : i < d
      · have h3 : i + m < d + m := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      · have h3 : ¬ i + m < d + m := by omega
        have h4 : ¬ i + n < c := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        omega
  | .app f a, c, d, D, h, hD => by
    simp only [liftE, liftE_liftE_comm n m f c d D h hD, liftE_liftE_comm n m a c d D h hD]
  | .lam _ t b _, c, d, D, h, hD => by
    simp only [liftE, liftE_liftE_comm n m t c d D h hD,
      liftE_liftE_comm n m b (c + 1) (d + 1) (D + 1) (by omega) (by omega)]
  | .forallE _ t b _, c, d, D, h, hD => by
    simp only [liftE, liftE_liftE_comm n m t c d D h hD,
      liftE_liftE_comm n m b (c + 1) (d + 1) (D + 1) (by omega) (by omega)]
  | .letE _ t v b _, c, d, D, h, hD => by
    simp only [liftE, liftE_liftE_comm n m t c d D h hD, liftE_liftE_comm n m v c d D h hD,
      liftE_liftE_comm n m b (c + 1) (d + 1) (D + 1) (by omega) (by omega)]
  | .mdata _ e, c, d, D, h, hD => by simp only [liftE, liftE_liftE_comm n m e c d D h hD]
  | .proj _ _ e, c, d, D, h, hD => by simp only [liftE, liftE_liftE_comm n m e c d D h hD]
  | .fvar _, _, _, _, _, _ | .mvar _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .const .., _, _, _, _, _
  | .lit _, _, _, _, _, _ => by simp only [liftE]

theorem liftE_instE_go (n j : Nat) (v : Expr) : ∀ (b : Expr) (k c : Nat), c = j + k →
    liftE n (instE.go v b k) c = instE.go (liftE n v j) (liftE n b (c + 1)) k
  | .bvar i, k, c, hc => by
    subst hc
    simp only [instE.go, liftE]
    by_cases h1 : i < k
    · have h2 : i < j + k + 1 := by omega
      have h3 : i < j + k := by omega
      simp only [h1, h2, h3, ↓reduceIte, instE.go, liftE]
    · by_cases h2 : i = k
      · subst h2
        have h3 : i < j + i + 1 := by omega
        simp only [h1, h3, ↓reduceIte, instE.go]
        exact liftE_liftE_comm n i v 0 j (j + i) (Nat.zero_le _) rfl
      · by_cases h3 : i < j + k + 1
        · have h4 : i - 1 < j + k := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, instE.go, liftE]
        · have h4 : ¬ i - 1 < j + k := by omega
          have h5 : ¬ i + n < k := by omega
          have h6 : ¬ i + n = k := by omega
          simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, instE.go, liftE, Expr.bvar.injEq]
          omega
  | .app f a, k, c, hc => by
    simp only [instE.go, liftE, liftE_instE_go n j v f k c hc, liftE_instE_go n j v a k c hc]
  | .lam _ t b _, k, c, hc => by
    simp only [instE.go, liftE, liftE_instE_go n j v t k c hc, liftE_instE_go n j v b (k + 1) (c + 1) (by omega)]
  | .forallE _ t b _, k, c, hc => by
    simp only [instE.go, liftE, liftE_instE_go n j v t k c hc, liftE_instE_go n j v b (k + 1) (c + 1) (by omega)]
  | .letE _ t w b _, k, c, hc => by
    simp only [instE.go, liftE, liftE_instE_go n j v t k c hc, liftE_instE_go n j v w k c hc,
      liftE_instE_go n j v b (k + 1) (c + 1) (by omega)]
  | .mdata _ e, k, c, hc => by simp only [instE.go, liftE, liftE_instE_go n j v e k c hc]
  | .proj _ _ e, k, c, hc => by simp only [instE.go, liftE, liftE_instE_go n j v e k c hc]
  | .fvar _, _, _, _ | .mvar _, _, _, _ | .sort _, _, _, _ | .const .., _, _, _ | .lit _, _, _, _ => by
    simp only [instE.go, liftE]

/-- A `let` body after substitution, lifted. -/
theorem liftE_instE (n j : Nat) (b v : Expr) :
    liftE n (instE b v) j = instE (liftE n b (j + 1)) (liftE n v j) := by
  simp only [instE]
  exact liftE_instE_go n j v b 0 j rfl

theorem getElem?_liftN {n : Nat} : ∀ {k : Nat} {Γ Γ' : List VExpr}, Ctx.LiftN n k Γ Γ' →
    ∀ {i : Nat} {A : VExpr}, Γ[i]? = some A → ∃ A', Γ'[liftVar n i k]? = some A'
  | _, _, _, .zero As hl, i, A, h => by
    refine ⟨A, ?_⟩
    simp only [liftVar, Nat.not_lt_zero, ↓reduceIte]
    rw [List.getElem?_append_right (by omega)]
    rw [show n + i - As.length = i by omega]
    exact h
  | _, _, _, .succ (k := k) (A := B) W, i, A, h => by
    cases i with
    | zero => exact ⟨_, by simp [liftVar]; rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨A', h'⟩ := getElem?_liftN W h
      refine ⟨A', ?_⟩
      have e : liftVar n (i + 1) (k + 1) = liftVar n i k + 1 := by simp only [liftVar]; split <;> split <;> omega
      rw [e]
      simpa using h'

/-- `TrK` of a projection-free term moves to a context with binders inserted, the term and image lifted. -/
theorem trK_weakN {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} (hO : env.Ordered) {Γk : List Expr} {Γ : List VExpr} {e : Expr} {img : VExpr}
    (h : TrK look kv env rec Us U Γk Γ e img) :
    noProj e = true → ∀ {n k : Nat} {Γ' : List VExpr}, Ctx.LiftN n k Γ Γ' → ∀ Γk' : List Expr,
      TrK look kv env rec Us U Γk' Γ' (liftE n e k) (img.liftN n k) := by
  induction h with
  | @bvar Γk Γ i A hi =>
    intro _ n k Γ' W Γk'
    obtain ⟨A', hA'⟩ := getElem?_liftN W hi
    have e : liftE n (.bvar i) k = .bvar (liftVar n i k) := by
      simp only [liftE, liftVar, Expr.bvar.injEq]; split <;> omega
    rw [e]
    exact .bvar hA'
  | sort hu => intro _ n k Γ' W Γk'; simp only [liftE, VExpr.liftN]; exact .sort hu
  | const hc hus hsm => intro _ n k Γ' W Γk'; simp only [liftE, VExpr.liftN]; exact .const hc hus hsm
  | app h1 h2 _ _ ihf iha =>
    intro hp n k Γ' W Γk'
    simp only [noProj, Bool.and_eq_true] at hp
    simp only [liftE, VExpr.liftN]
    exact .app (VEnv.HasType.weakN hO W h1) (VEnv.HasType.weakN hO W h2) (ihf hp.1 W Γk') (iha hp.2 W Γk')
  | lam h1 _ _ iht ihb =>
    intro hp n k Γ' W Γk'
    simp only [noProj, Bool.and_eq_true] at hp
    simp only [liftE, VExpr.liftN]
    exact .lam (VEnv.IsType.weakN hO W h1) (iht hp.1 W Γk') (ihb hp.2 W.succ _)
  | forallE h1 h2 _ _ iht ihb =>
    intro hp n k Γ' W Γk'
    simp only [noProj, Bool.and_eq_true] at hp
    simp only [liftE, VExpr.liftN]
    exact .forallE (VEnv.IsType.weakN hO W h1) (VEnv.IsType.weakN hO W.succ h2) (iht hp.1 W Γk')
      (ihb hp.2 W.succ _)
  | @letE Γk Γ x t v b nd t' v' e' h1 h2 _ _ _ iht ihv ihb =>
    intro hp n k Γ' W Γk'
    simp only [noProj, Bool.and_eq_true] at hp
    have hb := ihb (noProj_instE_go hp.1.2 b 0 hp.2) W Γk'
    simp only [instE] at hb
    rw [liftE_instE_go n k v b 0 k rfl] at hb
    simp only [liftE]
    exact .letE (VEnv.IsType.weakN hO W h1) (VEnv.HasType.weakN hO W h2) (iht hp.1.1 W Γk') (ihv hp.1.2 W Γk') hb
  | litNat hn =>
    intro _ n k Γ' W Γk'
    simp only [liftE, (natB_closed _).liftN_eq (Nat.zero_le _)]
    exact .litNat hn
  | litStr hs => intro _ n k Γ' W Γk'; simp only [liftE, VExpr.liftN]; exact .litStr hs
  | litStrQ h0 h1 => intro _ n k Γ' W Γk'; simp only [liftE, VExpr.liftN]; exact .litStrQ h0 h1
  | litStrV h0 h1 h2 => intro _ n k Γ' W Γk'; simp only [liftE, VExpr.liftN]; exact .litStrV h0 h1 h2
  | mdata _ ih => intro hp n k Γ' W Γk'; simp only [liftE]; exact .mdata (ih hp W Γk')
  | proj => intro hp; simp [noProj] at hp
  | projM => intro hp; simp [noProj] at hp
  | projPi => intro hp; simp [noProj] at hp

end Sgcheck.U
