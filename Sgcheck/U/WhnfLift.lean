import Sgcheck.U.TrWeak

/-! # Spec_K's `whnf` and `infer` under weakening

`whnfS`, `inferW` and `whnfAt` read the kernel context only at a bound variable, and splice in terms of the tables
(a definition's value, a recursor rule's right-hand side, a constant's type, a literal's constructor form). When those
terms are closed, every answer in a context `Γ` lifts to the answer of the lifted question in any `Γ'` that inserts
binders (`KLiftN`). `trK_weakK` uses this to move a projection's `TrK` premises, so `TM.tr` may translate a term with
projections once in an outer context and lift the image. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- Every loose bound variable of `e` is below `k`. -/
def closedE : Expr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .app f a, k => closedE f k && closedE a k
  | .lam _ t b _, k => closedE t k && closedE b (k + 1)
  | .forallE _ t b _, k => closedE t k && closedE b (k + 1)
  | .letE _ t v b _, k => closedE t k && closedE v k && closedE b (k + 1)
  | .mdata _ e, k => closedE e k
  | .proj _ _ e, k => closedE e k
  | _, _ => true

theorem liftE_of_closedE (n : Nat) : ∀ (e : Expr) (k j : Nat), closedE e k = true → k ≤ j → liftE n e j = e
  | .bvar i, k, j, h, hj => by
    simp only [closedE, decide_eq_true_eq] at h
    simp only [liftE, Expr.bvar.injEq]
    split <;> omega
  | .app f a, k, j, h, hj => by
    simp only [closedE, Bool.and_eq_true] at h
    simp only [liftE, liftE_of_closedE n f k j h.1 hj, liftE_of_closedE n a k j h.2 hj]
  | .lam _ t b _, k, j, h, hj => by
    simp only [closedE, Bool.and_eq_true] at h
    simp only [liftE, liftE_of_closedE n t k j h.1 hj, liftE_of_closedE n b (k + 1) (j + 1) h.2 (by omega)]
  | .forallE _ t b _, k, j, h, hj => by
    simp only [closedE, Bool.and_eq_true] at h
    simp only [liftE, liftE_of_closedE n t k j h.1 hj, liftE_of_closedE n b (k + 1) (j + 1) h.2 (by omega)]
  | .letE _ t v b _, k, j, h, hj => by
    simp only [closedE, Bool.and_eq_true] at h
    simp only [liftE, liftE_of_closedE n t k j h.1.1 hj, liftE_of_closedE n v k j h.1.2 hj,
      liftE_of_closedE n b (k + 1) (j + 1) h.2 (by omega)]
  | .mdata _ e, k, j, h, hj => by
    simp only [closedE] at h
    simp only [liftE, liftE_of_closedE n e k j h hj]
  | .proj _ _ e, k, j, h, hj => by
    simp only [closedE] at h
    simp only [liftE, liftE_of_closedE n e k j h hj]
  | .fvar _, _, _, _, _ | .mvar _, _, _, _, _ | .sort _, _, _, _, _ | .const .., _, _, _, _
  | .lit _, _, _, _, _ => by simp only [liftE]

/-- A closed term is its own lift. -/
theorem liftE_closed {e : Expr} (h : closedE e 0 = true) (n k : Nat) : liftE n e k = e :=
  liftE_of_closedE n e 0 k h (Nat.zero_le _)

theorem closedE_instLE (ps : List Name) (us : List Level) : ∀ (e : Expr) (k : Nat),
    closedE (instLE ps us e) k = closedE e k
  | .bvar _, _ => by simp only [instLE]
  | .app f a, k => by simp only [instLE, closedE, closedE_instLE ps us f k, closedE_instLE ps us a k]
  | .lam _ t b _, k => by simp only [instLE, closedE, closedE_instLE ps us t k, closedE_instLE ps us b (k + 1)]
  | .forallE _ t b _, k => by
    simp only [instLE, closedE, closedE_instLE ps us t k, closedE_instLE ps us b (k + 1)]
  | .letE _ t v b _, k => by
    simp only [instLE, closedE, closedE_instLE ps us t k, closedE_instLE ps us v k, closedE_instLE ps us b (k + 1)]
  | .mdata _ e, k => by simp only [instLE, closedE, closedE_instLE ps us e k]
  | .proj _ _ e, k => by simp only [instLE, closedE, closedE_instLE ps us e k]
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .lit _, _ => by simp only [instLE, closedE]

theorem closedE_toConstructor : ∀ l : Literal, closedE l.toConstructor 0 = true
  | .natVal n => by
    cases n <;> simp [Literal.toConstructor, Expr.natLitToConstructor, Expr.natZero, Expr.natSucc, closedE]
  | .strVal s => by
    simp only [Literal.toConstructor, Expr.strLitToConstructor, closedE, Bool.true_and]
    induction s.toList with
    | nil => simp [closedE]
    | cons c cs ih => simp only [List.foldr_cons, closedE, Bool.true_and, ih]

/-! ## Lifting commutes with the term builders -/

theorem spine_liftE (n : Nat) : ∀ (e : Expr) (k : Nat),
    spine (liftE n e k) = (liftE n (spine e).1 k, (spine e).2.map (liftE n · k))
  | .app f a, k => by
    simp only [liftE, spine, spine_liftE n f k, List.map_append, List.map_cons, List.map_nil]
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .lam .., _ | .forallE .., _ | .letE .., _
  | .lit _, _ | .mdata .., _ | .proj .., _ => by simp only [liftE, spine, List.map_nil]

theorem liftE_foldl_app (n k : Nat) : ∀ (as : List Expr) (f : Expr),
    liftE n (as.foldl .app f) k = (as.map (liftE n · k)).foldl .app (liftE n f k)
  | [], _ => by simp only [List.foldl_nil, List.map_nil]
  | a :: as, f => by
    simp only [List.foldl_cons, List.map_cons, liftE_foldl_app n k as (.app f a), liftE]

theorem liftE_betaE (n k : Nat) : ∀ (f : Expr) (as : List Expr),
    liftE n (betaE f as) k = betaE (liftE n f k) (as.map (liftE n · k))
  | .lam x t b bi, a :: as => by
    simp only [betaE, liftE, List.map_cons, liftE_betaE n k (instE b a) as, liftE_instE n k b a]
  | .lam x t b bi, [] => by simp only [betaE, liftE, List.foldl_nil, List.map_nil]
  | .bvar _, as | .fvar _, as | .mvar _, as | .sort _, as | .const .., as | .app .., as | .forallE .., as
  | .letE .., as | .lit _, as | .mdata .., as | .proj .., as => by
    simp only [betaE, liftE, liftE_foldl_app]

theorem getElem?_map_liftE (n k : Nat) (as : List Expr) (i : Nat) :
    (as.map (liftE n · k))[i]? = (as[i]?).map (liftE n · k) := by
  simp only [List.getElem?_map]

/-- `liftE` of a `liftE` at a cutoff within its range adds the two amounts. -/
theorem liftE_liftE_add (n m : Nat) : ∀ (e : Expr) (c k : Nat), c ≤ k → k ≤ c + m →
    liftE n (liftE m e c) k = liftE (m + n) e c
  | .bvar i, c, k, h1, h2 => by
    simp only [liftE, Expr.bvar.injEq]
    by_cases hi : i < c
    · have : i < k := by omega
      simp only [hi, this, ↓reduceIte]
    · have : ¬ i + m < k := by omega
      simp only [hi, this, ↓reduceIte]; omega
  | .app f a, c, k, h1, h2 => by
    simp only [liftE, liftE_liftE_add n m f c k h1 h2, liftE_liftE_add n m a c k h1 h2]
  | .lam _ t b _, c, k, h1, h2 => by
    simp only [liftE, liftE_liftE_add n m t c k h1 h2, liftE_liftE_add n m b (c + 1) (k + 1) (by omega) (by omega)]
  | .forallE _ t b _, c, k, h1, h2 => by
    simp only [liftE, liftE_liftE_add n m t c k h1 h2, liftE_liftE_add n m b (c + 1) (k + 1) (by omega) (by omega)]
  | .letE _ t v b _, c, k, h1, h2 => by
    simp only [liftE, liftE_liftE_add n m t c k h1 h2, liftE_liftE_add n m v c k h1 h2,
      liftE_liftE_add n m b (c + 1) (k + 1) (by omega) (by omega)]
  | .mdata _ e, c, k, h1, h2 => by simp only [liftE, liftE_liftE_add n m e c k h1 h2]
  | .proj _ _ e, c, k, h1, h2 => by simp only [liftE, liftE_liftE_add n m e c k h1 h2]
  | .fvar _, _, _, _, _ | .mvar _, _, _, _, _ | .sort _, _, _, _, _ | .const .., _, _, _, _
  | .lit _, _, _, _, _ => by simp only [liftE]

/-! ## Kernel contexts with binders inserted -/

/-- `Γ'` is the kernel context `Γ` with `n` binders inserted below its `k` innermost entries (those lifted). -/
inductive KLiftN (n : Nat) : Nat → List Expr → List Expr → Prop where
  | zero {Γ : List Expr} (As : List Expr) (h : As.length = n) : KLiftN n 0 Γ (As ++ Γ)
  | succ {k : Nat} {Γ Γ' : List Expr} {A : Expr} : KLiftN n k Γ Γ' → KLiftN n (k + 1) (A :: Γ) (liftE n A k :: Γ')

/-- A bound variable's type, read in the lifted context, is the lift of the type read in the original one. -/
theorem KLiftN.bvar {n : Nat} : ∀ {k : Nat} {Γ Γ' : List Expr}, KLiftN n k Γ Γ' → ∀ (i : Nat),
    (Γ'[if i < k then i else i + n]?).map (fun A => liftE ((if i < k then i else i + n) + 1) A) =
      (Γ[i]?).map (fun A => liftE n (liftE (i + 1) A) k)
  | _, _, _, .zero (Γ := Γ) As hl, i => by
    simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), show i + n - As.length = i by omega]
    cases Γ[i]? with
    | none => rfl
    | some A =>
      simp only [Option.map_some, Option.some.injEq]
      rw [liftE_liftE_add n (i + 1) A 0 0 (Nat.le_refl _) (Nat.zero_le _)]
      congr 1; omega
  | _, _, _, .succ (k := k) (A := B) W, 0 => by
    simp only [Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
    exact (liftE_liftE_comm n 1 B 0 k (k + 1) (Nat.zero_le _) rfl).symm
  | _, _, _, .succ (k := k) (Γ := Γ) (Γ' := Γ') (A := B) W, i + 1 => by
    have ih := W.bvar i
    have e1 : (if i + 1 < k + 1 then i + 1 else i + 1 + n) = (if i < k then i else i + n) + 1 := by
      split <;> split <;> omega
    rw [e1, List.getElem?_cons_succ, List.getElem?_cons_succ]
    cases h1 : Γ[i]? with
    | none =>
      rw [h1] at ih
      cases h2 : Γ'[if i < k then i else i + n]? with
      | none => rfl
      | some _ => rw [h2] at ih; cases ih
    | some A =>
      rw [h1] at ih
      cases h2 : Γ'[if i < k then i else i + n]? with
      | none => rw [h2] at ih; cases ih
      | some A' =>
        rw [h2] at ih
        simp only [Option.map_some, Option.some.injEq] at ih ⊢
        rw [← liftE_liftE_add 1 ((if i < k then i else i + n) + 1) A' 0 0 (Nat.le_refl _) (Nat.zero_le _), ih,
          ← liftE_liftE_add 1 (i + 1) A 0 0 (Nat.le_refl _) (Nat.zero_le _)]
        exact (liftE_liftE_comm n 1 (liftE (i + 1) A) 0 k (k + 1) (Nat.zero_le _) rfl).symm

/-- `f` answers every lifted question with the lifted answer. -/
abbrev LiftOK (f : List Expr → Expr → Option Expr) : Prop :=
  ∀ {n k : Nat} {Γ Γ' : List Expr}, KLiftN n k Γ Γ' → ∀ {e r : Expr}, f Γ e = some r →
    f Γ' (liftE n e k) = some (liftE n r k)

/-- The tables' terms are closed. -/
def LookClosed (look : Name → Option (List Name × Expr)) : Prop :=
  ∀ c p, look c = some p → closedE p.2 0 = true

def IotaClosed (kv : RecView) : Prop :=
  ∀ c I, kv.iota c = some I → ∀ r ∈ I.rules, closedE r.2.2 0 = true

def TypeClosed (typeOf : Name → Option (List Name × Expr)) : Prop :=
  ∀ c p, typeOf c = some p → closedE p.2 0 = true

/-! ## `whnfS` -/

/-- `whnfS`'s quotient step (`Quot.lift`, `Quot.ind` on `Quot.mk`). -/
def quotStep (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (as : List Expr) (k : Nat) : Option Expr :=
  match as[k]?, as[3]? with
  | some q, some f => do
    let q' ← whnfS look kv inf n Γ q
    match spine q' with
    | (.const cn _, [_, _, a]) =>
      if cn == ``Quot.mk then whnfS look kv inf n Γ ((as.drop (k + 1)).foldl .app (.app f a)) else some e
    | _ => some e
  | _, _ => some e

/-- `whnfS`'s reading of a recursor's major after K: a literal's constructor form, else structure eta. -/
def majorNorm (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (I : IotaK) (m' : Expr) : Option Expr :=
  match m' with
  | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
  | .lit l => some l.toConstructor
  | _ => (etaMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m').map (·.getD m')

/-- `whnfS`'s iota step on the normalized major `m''`. -/
def iotaFin (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (us : List Level) (as : List Expr) (I : IotaK) (m'' : Expr) :
    Option Expr :=
  match spine m'' with
  | (.const cn _, margs) => match I.rules.find? (·.1 == cn) with
    | some (_, nf, rhs) =>
      if margs.length == I.nparams + nf then
        whnfS look kv inf n Γ (betaE (instLE I.lps us rhs)
          (as.take I.npre ++ margs.drop I.nparams ++ as.drop (I.npre + I.nidx + 1)))
      else some e
    | none => some e
  | _ => some e

def iotaStep (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (us : List Level) (as : List Expr) (I : IotaK) : Option Expr :=
  match as[I.npre + I.nidx]? with
  | none => some e
  | some m => do
    let m1 ← if I.isK then (kMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m).map (·.getD m) else some m
    let m' ← whnfS look kv inf n Γ m1
    let m'' ← match m' with
      | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
      | .lit l => some l.toConstructor
      | _ => (etaMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m').map (·.getD m')
    match spine m'' with
    | (.const cn _, margs) => match I.rules.find? (·.1 == cn) with
      | some (_, nf, rhs) =>
        if margs.length == I.nparams + nf then
          whnfS look kv inf n Γ (betaE (instLE I.lps us rhs)
            (as.take I.npre ++ margs.drop I.nparams ++ as.drop (I.npre + I.nidx + 1)))
        else some e
      | none => some e
    | _ => some e

def projStep (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (i : Nat) (m : Expr) (as : List Expr) : Option Expr := do
  let m' ← whnfS look kv inf n Γ m
  let c ← match m' with
    | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
    | x => some x
  match spine c with
  | (.const cn _, margs) => match kv.ctor cn with
    | some np => match margs[np + i]? with
      | some f => whnfS look kv inf n Γ (as.foldl .app f)
      | none => some e
    | none => some e
  | _ => some e

/-- `whnfS`'s step at fuel `n + 1` on `e`, neither `mdata` nor `let`, given `e`'s spine `p` (`whnfS_succ`); a
verbatim copy of `whnfS`'s third case, so the two share their matchers. -/
def whnfSB (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (p : Expr × List Expr) : Option Expr :=
  match p with
  | (.const c us, as) => match look c with
    | some p => whnfS look kv inf n Γ (betaE (instLE p.1 us p.2) as)
    | none => match quotMkPos kv.quotOn c with
      | some k => match as[k]?, as[3]? with
        | some q, some f => do
          let q' ← whnfS look kv inf n Γ q
          match spine q' with
          | (.const cn _, [_, _, a]) =>
            if cn == ``Quot.mk then whnfS look kv inf n Γ ((as.drop (k + 1)).foldl .app (.app f a)) else some e
          | _ => some e
        | _, _ => some e
      | none => match kv.iota c with
        | none => some e
        | some I => match as[I.npre + I.nidx]? with
          | none => some e
          | some m => do
            let m1 ← if I.isK then (kMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m).map (·.getD m) else some m
            let m' ← whnfS look kv inf n Γ m1
            let m'' ← match m' with
              | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
              | .lit l => some l.toConstructor
              | _ => (etaMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m').map (·.getD m')
            match spine m'' with
            | (.const cn _, margs) => match I.rules.find? (·.1 == cn) with
              | some (_, nf, rhs) =>
                if margs.length == I.nparams + nf then
                  whnfS look kv inf n Γ (betaE (instLE I.lps us rhs)
                    (as.take I.npre ++ margs.drop I.nparams ++ as.drop (I.npre + I.nidx + 1)))
                else some e
              | none => some e
            | _ => some e
  | (h@(.lam ..), as@(_ :: _)) => whnfS look kv inf n Γ (betaE h as)
  | (.mdata _ h, as) => whnfS look kv inf n Γ (as.foldl .app h)
  | (.letE _ _ v b _, as@(_ :: _)) => whnfS look kv inf n Γ (as.foldl .app (instE b v))
  | (.proj _ i m, as) => do
    let m' ← whnfS look kv inf n Γ m
    let c ← match m' with
      | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
      | x => some x
    match spine c with
    | (.const cn _, margs) => match kv.ctor cn with
      | some np => match margs[np + i]? with
        | some f => whnfS look kv inf n Γ (as.foldl .app f)
        | none => some e
      | none => some e
    | _ => some e
  | _ => some e

theorem whnfSB_quot {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
    {n : Nat} {Γ : List Expr} {e : Expr} {c : Name} {us : List Level} {as : List Expr} {kk : Nat}
    (hl : look c = none) (hq : quotMkPos kv.quotOn c = some kk) :
    whnfSB look kv inf n Γ e (.const c us, as) = quotStep look kv inf n Γ e as kk := by
  simp only [whnfSB, hl, hq]; rfl

theorem whnfSB_iota {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
    {n : Nat} {Γ : List Expr} {e : Expr} {c : Name} {us : List Level} {as : List Expr} {I : IotaK}
    (hl : look c = none) (hq : quotMkPos kv.quotOn c = none) (hi : kv.iota c = some I) :
    whnfSB look kv inf n Γ e (.const c us, as) = iotaStep look kv inf n Γ e us as I := by
  simp only [whnfSB, hl, hq, hi]; rfl

theorem whnfSB_proj {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
    {n : Nat} {Γ : List Expr} {e : Expr} {S : Name} {i : Nat} {m : Expr} {as : List Expr} :
    whnfSB look kv inf n Γ e (.proj S i m, as) = projStep look kv inf n Γ e i m as := by
  simp only [whnfSB]; rfl

theorem whnfS_succ {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
    {n : Nat} {Γ : List Expr} {e : Expr} (h1 : ∀ d x, e ≠ .mdata d x) (h2 : ∀ x t v b nd, e ≠ .letE x t v b nd) :
    whnfS look kv inf (n + 1) Γ e = whnfSB look kv inf n Γ e (spine e) := by
  cases e with
  | mdata d x => exact absurd rfl (h1 d x)
  | letE x t v b nd => exact absurd rfl (h2 x t v b nd)
  | _ => rfl

/-- `kMajor` under a lift: its type reads lift, so its answer does. -/
theorem kMajor_lift {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr} {I : IotaK}
    {Γ Γ' : List Expr} {nn k : Nat} {m : Expr} {o : Option Expr}
    (hinf : ∀ {e r}, inf Γ e = some r → inf' Γ' (liftE nn e k) = some (liftE nn r k))
    (hw : ∀ {e r}, w e = some r → w' (liftE nn e k) = some (liftE nn r k))
    (h : kMajor inf w I Γ m = some o) : kMajor inf' w' I Γ' (liftE nn m k) = some (o.map (liftE nn · k)) := by
  unfold kMajor at h ⊢
  cases h1 : inf Γ m with
  | none => simp only [h1, bind, Option.bind] at h; cases h
  | some T0 =>
    cases h2 : w T0 with
    | none => simp only [h1, h2, bind, Option.bind] at h; cases h
    | some T =>
      simp only [h1, h2, bind, Option.bind, pure, Option.some.injEq] at h
      simp only [hinf h1, hw h2, bind, Option.bind, pure, Option.some.injEq, spine_liftE]
      subst h
      rcases hs : spine T with ⟨hd, targs⟩
      cases hd <;> simp only [liftE, Option.map_none]
      split
      · simp only [Option.map_map, Function.comp_def, liftE_foldl_app, liftE, List.map_take]
      · rfl

theorem liftE_foldl_proj (nn k : Nat) (S : Name) (m : Expr) : ∀ (l : List Nat) (acc : Expr),
    liftE nn (l.foldl (fun acc i => .app acc (.proj S i m)) acc) k =
      l.foldl (fun acc i => .app acc (.proj S i (liftE nn m k))) (liftE nn acc k)
  | [], _ => rfl
  | i :: l, acc => by simp only [List.foldl_cons, liftE_foldl_proj nn k S m l, liftE]

/-- `etaMajor`'s guard: the major is not an application of the constructor `cn`. -/
def headNe (cn : Name) (m : Expr) : Bool :=
  match spine m with
  | (.const c _, _) => c != cn
  | _ => true

theorem headNe_liftE (cn : Name) (m : Expr) (nn k : Nat) : headNe cn (liftE nn m k) = headNe cn m := by
  unfold headNe; rw [spine_liftE]; rcases spine m with ⟨hd, _⟩; cases hd <;> rfl

/-- `etaMajor`'s body past its guard. -/
def etaIn (inf : List Expr → Expr → Option Expr) (w : Expr → Option Expr) (I : IotaK) (Γ : List Expr)
    (m : Expr) (cn : Name) (nf : Nat) : Option (Option Expr) := do
  let T ← w (← inf Γ m)
  match spine T with
  | (.const S ls, targs) =>
    if S == I.indName then do
      let s ← w (← inf Γ T)
      return match s with
      | .sort l => if levelAlwaysZero l then none else
        some ((List.range nf).foldl (fun acc i => .app acc (.proj S i m))
          ((targs.take I.nparams).foldl .app (.const cn ls)))
      | _ => none
    else some none
  | _ => some none

theorem etaMajor_eq (inf : List Expr → Expr → Option Expr) (w : Expr → Option Expr) (I : IotaK) (Γ : List Expr)
    (m : Expr) : etaMajor inf w I Γ m = match I.structLike, I.rules.head? with
      | true, some (cn, nf, _) => if headNe cn m then etaIn inf w I Γ m cn nf else some none
      | _, _ => some none := by
  unfold etaMajor; rfl

theorem etaIn_lift {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr} {I : IotaK}
    {Γ Γ' : List Expr} {nn k : Nat} {m : Expr} {cn : Name} {nf : Nat} {o : Option Expr}
    (hinf : ∀ {e r}, inf Γ e = some r → inf' Γ' (liftE nn e k) = some (liftE nn r k))
    (hw : ∀ {e r}, w e = some r → w' (liftE nn e k) = some (liftE nn r k))
    (h : etaIn inf w I Γ m cn nf = some o) : etaIn inf' w' I Γ' (liftE nn m k) cn nf = some (o.map (liftE nn · k)) := by
  unfold etaIn at h ⊢
  cases h1 : inf Γ m with
  | none => simp only [h1, bind, Option.bind] at h; cases h
  | some T0 =>
  cases h2 : w T0 with
  | none => simp only [h1, h2, bind, Option.bind] at h; cases h
  | some T =>
  simp only [h1, h2, bind, Option.bind] at h
  simp only [hinf h1, hw h2, bind, Option.bind, spine_liftE]
  rcases hs : spine T with ⟨hd, targs⟩
  rw [hs] at h
  cases hd <;> simp only [liftE] at h ⊢ <;> try (cases h; rfl)
  split at h
  · rename_i hS
    simp only [hS, ↓reduceIte]
    cases h3 : inf Γ T with
    | none => simp only [h3, bind, Option.bind] at h; cases h
    | some s0 =>
    cases h4 : w s0 with
    | none => simp only [h3, h4, bind, Option.bind] at h; cases h
    | some s =>
    simp only [h3, h4, bind, Option.bind, pure, Option.some.injEq] at h
    simp only [hinf h3, hw h4, bind, Option.bind, pure, Option.some.injEq]
    subst h
    cases s <;> simp only [liftE, Option.map_none]
    split <;> simp only [Option.map_some, Option.map_none, liftE_foldl_proj, liftE_foldl_app, liftE, List.map_take]
  · rename_i hS
    simp only [hS]; cases h; rfl

/-- `etaMajor` under a lift. -/
theorem etaMajor_lift {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr} {I : IotaK}
    {Γ Γ' : List Expr} {nn k : Nat} {m : Expr} {o : Option Expr}
    (hinf : ∀ {e r}, inf Γ e = some r → inf' Γ' (liftE nn e k) = some (liftE nn r k))
    (hw : ∀ {e r}, w e = some r → w' (liftE nn e k) = some (liftE nn r k))
    (h : etaMajor inf w I Γ m = some o) : etaMajor inf' w' I Γ' (liftE nn m k) = some (o.map (liftE nn · k)) := by
  rw [etaMajor_eq] at h ⊢
  cases hsl : I.structLike <;> cases hhd : I.rules.head? <;> simp only [hsl, hhd] at h ⊢
  all_goals try (cases h; rfl)
  rename_i p
  obtain ⟨cn, nf, rhs⟩ := p
  dsimp only at h ⊢
  rw [headNe_liftE]
  cases hb : headNe cn m <;> simp only [hb] at h ⊢
  · cases h; rfl
  · exact etaIn_lift hinf hw h

/-! ## Option helpers -/

theorem obind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', h1, h2⟩ => by cases h1; exact h2⟩

theorem omap_eq_some {α β : Type} {x : Option α} {f : α → β} {b : β} :
    x.map f = some b ↔ ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some a => exact ⟨fun h => ⟨a, rfl, Option.some.inj h⟩, fun ⟨a', h1, h2⟩ => by cases h1; rw [← h2]; rfl⟩

theorem take_map' (f : Expr → Expr) (l : List Expr) (n : Nat) : (l.map f).take n = (l.take n).map f := by simp
theorem drop_map' (f : Expr → Expr) (l : List Expr) (n : Nat) : (l.map f).drop n = (l.drop n).map f := by simp

/-! ## `whnfS`'s steps under a lift -/

section
variable {look : Name → Option (List Name × Expr)} {kv : RecView} {inf : List Expr → Expr → Option Expr}
  {n nn k : Nat} {Γ Γ' : List Expr}

theorem quotStep_lift
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {as : List Expr} {kk : Nat} {r : Expr} (h : quotStep look kv inf n Γ e as kk = some r) :
    quotStep look kv inf n Γ' (liftE nn e k) (as.map (liftE nn · k)) kk = some (liftE nn r k) := by
  unfold quotStep at h ⊢
  rw [getElem?_map_liftE, getElem?_map_liftE]
  cases h1 : as[kk]? <;> cases h3 : as[3]? <;> simp only [h1, h3, Option.map_none, Option.map_some] at h ⊢ <;>
    first | (cases h; rfl) | skip
  rename_i q f
  obtain ⟨q', hq', h⟩ := obind_eq_some.mp h
  refine obind_eq_some.mpr ⟨liftE nn q' k, hw hq', ?_⟩
  rw [spine_liftE]
  generalize spine q' = p at h ⊢
  rcases p with ⟨hd, args⟩
  dsimp only at h ⊢
  cases hd <;> simp only [liftE] at h ⊢ <;> first | (cases h; rfl) | skip
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, args⟩⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons] at h ⊢ <;> first | (cases h; rfl) | skip
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    have := hw h
    rw [liftE_foldl_app] at this
    rw [drop_map']; exact this
  · rename_i hc
    simp only [hc]; cases h; rfl

theorem majorNorm_lift
    (hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k))
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {I : IotaK} {m' m'' : Expr} (h : majorNorm look kv inf n Γ I m' = some m'') :
    majorNorm look kv inf n Γ' I (liftE nn m' k) = some (liftE nn m'' k) := by
  cases m' with
  | lit l =>
    cases l with
    | strVal s =>
      simp only [majorNorm] at h; simp only [liftE, majorNorm]
      have := hw h; rwa [liftE_closed (closedE_toConstructor _)] at this
    | natVal v =>
      simp only [majorNorm] at h; simp only [liftE, majorNorm]
      cases h; rw [liftE_closed (closedE_toConstructor _)]
  | _ =>
    simp only [majorNorm] at h
    obtain ⟨o, ho, rfl⟩ := omap_eq_some.mp h
    have := etaMajor_lift hi hw ho
    simp only [liftE] at this ⊢
    simp only [majorNorm, this, Option.map_some]
    cases o <;> rfl

theorem iotaFin_lift
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {us : List Level} {as : List Expr} {I : IotaK} {m'' r : Expr}
    (hIr : ∀ x ∈ I.rules, closedE x.2.2 0 = true) (h : iotaFin look kv inf n Γ e us as I m'' = some r) :
    iotaFin look kv inf n Γ' (liftE nn e k) us (as.map (liftE nn · k)) I (liftE nn m'' k) = some (liftE nn r k) := by
  unfold iotaFin at h ⊢
  rw [spine_liftE]
  generalize spine m'' = p at h ⊢
  rcases p with ⟨hd, margs⟩
  dsimp only at h ⊢
  cases hd <;> simp only [liftE] at h ⊢ <;> first | (cases h; rfl) | skip
  rename_i cn ls
  cases hf : I.rules.find? (fun x => x.1 == cn) with
  | none => simp only [hf] at h ⊢; cases h; rfl
  | some x =>
    obtain ⟨y, nf, rhs⟩ := x
    simp only [hf, List.length_map] at h ⊢
    split at h
    · rename_i hl
      simp only [hl, ↓reduceIte]
      have hc : closedE rhs 0 = true := hIr _ (List.mem_of_find?_eq_some hf)
      have := hw h
      rw [liftE_betaE, liftE_closed (by rw [closedE_instLE]; exact hc), List.map_append, List.map_append,
        ← take_map', ← drop_map', ← drop_map'] at this
      exact this
    · rename_i hl
      simp only [hl]; cases h; rfl

/-- `whnfS`'s iota step after K on the major `m1`. -/
def iotaRest (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (us : List Level) (as : List Expr) (I : IotaK) (m1 : Expr) :
    Option Expr := do
  let m' ← whnfS look kv inf n Γ m1
  let m'' ← majorNorm look kv inf n Γ I m'
  iotaFin look kv inf n Γ e us as I m''

theorem iotaRest_lift
    (hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k))
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {us : List Level} {as : List Expr} {I : IotaK} {m1 r : Expr}
    (hIr : ∀ x ∈ I.rules, closedE x.2.2 0 = true) (h : iotaRest look kv inf n Γ e us as I m1 = some r) :
    iotaRest look kv inf n Γ' (liftE nn e k) us (as.map (liftE nn · k)) I (liftE nn m1 k) = some (liftE nn r k) := by
  unfold iotaRest at h ⊢
  obtain ⟨m', hm', h⟩ := obind_eq_some.mp h
  obtain ⟨m'', hm'', h⟩ := obind_eq_some.mp h
  exact obind_eq_some.mpr ⟨_, hw hm', obind_eq_some.mpr ⟨_, majorNorm_lift hi hw hm'', iotaFin_lift hw hIr h⟩⟩

theorem iotaStep_lift
    (hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k))
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {us : List Level} {as : List Expr} {I : IotaK} {r : Expr}
    (hIr : ∀ x ∈ I.rules, closedE x.2.2 0 = true) (h : iotaStep look kv inf n Γ e us as I = some r) :
    iotaStep look kv inf n Γ' (liftE nn e k) us (as.map (liftE nn · k)) I = some (liftE nn r k) := by
  unfold iotaStep at h ⊢
  rw [getElem?_map_liftE]
  cases hm : as[I.npre + I.nidx]? with
  | none => simp only [hm, Option.map_none] at h ⊢; cases h; rfl
  | some m =>
    simp only [hm, Option.map_some] at h ⊢
    cases hK : I.isK <;> simp only [hK, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨m1, hm1, h⟩ := obind_eq_some.mp h
      cases hm1
      refine obind_eq_some.mpr ⟨_, rfl, ?_⟩
      have hR : iotaRest look kv inf n Γ e us as I m = some r := by
        unfold iotaRest
        obtain ⟨m', hm', h'⟩ := obind_eq_some.mp h
        refine obind_eq_some.mpr ⟨m', hm', ?_⟩
        cases m' with
        | lit l => cases l <;> exact h'
        | _ => exact h'
      have hR' := iotaRest_lift hi hw hIr hR
      unfold iotaRest at hR'
      obtain ⟨m', hm', h'⟩ := obind_eq_some.mp hR'
      refine obind_eq_some.mpr ⟨m', hm', ?_⟩
      cases m' with
      | lit l => cases l <;> exact h'
      | _ => exact h'
    · obtain ⟨m1, hm1, h⟩ := obind_eq_some.mp h
      obtain ⟨o, ho, rfl⟩ := omap_eq_some.mp hm1
      refine obind_eq_some.mpr ⟨liftE nn (o.getD m) k, ?_, ?_⟩
      · rw [kMajor_lift hi hw ho]; cases o <;> rfl
      have hR : iotaRest look kv inf n Γ e us as I (o.getD m) = some r := by
        unfold iotaRest
        obtain ⟨m', hm', h'⟩ := obind_eq_some.mp h
        refine obind_eq_some.mpr ⟨m', hm', ?_⟩
        cases m' with
        | lit l => cases l <;> exact h'
        | _ => exact h'
      have hR' := iotaRest_lift hi hw hIr hR
      unfold iotaRest at hR'
      obtain ⟨m', hm', h'⟩ := obind_eq_some.mp hR'
      refine obind_eq_some.mpr ⟨m', hm', ?_⟩
      cases m' with
      | lit l => cases l <;> exact h'
      | _ => exact h'

/-- `whnfS`'s projection step after the major's whnf (`projStep`'s join point). -/
def projFin (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr)
    (n : Nat) (Γ : List Expr) (e : Expr) (i : Nat) (as : List Expr) (c : Expr) : Option Expr :=
  match spine c with
  | (.const cn _, margs) => match kv.ctor cn with
    | some np => match margs[np + i]? with
      | some f => whnfS look kv inf n Γ (as.foldl .app f)
      | none => some e
    | none => some e
  | _ => some e

theorem projFin_lift
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {i : Nat} {as : List Expr} {c r : Expr} (h : projFin look kv inf n Γ e i as c = some r) :
    projFin look kv inf n Γ' (liftE nn e k) i (as.map (liftE nn · k)) (liftE nn c k) = some (liftE nn r k) := by
  unfold projFin at h ⊢
  rw [spine_liftE]
  generalize spine c = p at h ⊢
  rcases p with ⟨hd, margs⟩
  dsimp only at h ⊢
  cases hd <;> simp only [liftE] at h ⊢ <;> first | (cases h; rfl) | skip
  rename_i cn ls
  cases hct : kv.ctor cn with
  | none => simp only [hct] at h ⊢; cases h; rfl
  | some np =>
    simp only [hct, getElem?_map_liftE] at h ⊢
    cases hf : margs[np + i]? with
    | none => simp only [hf, Option.map_none] at h ⊢; cases h; rfl
    | some f =>
      simp only [hf, Option.map_some] at h ⊢
      have := hw h; rw [liftE_foldl_app] at this; exact this

theorem projStep_lift
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e : Expr} {i : Nat} {m : Expr} {as : List Expr} {r : Expr} (h : projStep look kv inf n Γ e i m as = some r) :
    projStep look kv inf n Γ' (liftE nn e k) i (liftE nn m k) (as.map (liftE nn · k)) = some (liftE nn r k) := by
  unfold projStep at h ⊢
  obtain ⟨m', hm', h⟩ := obind_eq_some.mp h
  refine obind_eq_some.mpr ⟨liftE nn m' k, hw hm', ?_⟩
  have key : ∀ c, projFin look kv inf n Γ e i as c = some r →
      projFin look kv inf n Γ' (liftE nn e k) i (as.map (liftE nn · k)) (liftE nn c k) = some (liftE nn r k) :=
    fun _ hc => projFin_lift hw hc
  cases m' with
  | lit l =>
    cases l with
    | strVal s =>
      dsimp only at h ⊢
      obtain ⟨c, hc, h⟩ := obind_eq_some.mp h
      refine obind_eq_some.mpr ⟨liftE nn c k, ?_, key c h⟩
      have := hw hc; rwa [liftE_closed (closedE_toConstructor _)] at this
    | natVal v =>
      dsimp only at h ⊢
      obtain ⟨c, hc, h⟩ := obind_eq_some.mp h
      refine obind_eq_some.mpr ⟨liftE nn c k, ?_, key c h⟩
      cases hc; rfl
  | _ =>
    dsimp only [liftE] at h ⊢
    obtain ⟨c, hc, h⟩ := obind_eq_some.mp h
    refine obind_eq_some.mpr ⟨liftE nn c k, ?_, key c h⟩
    cases hc; rfl

theorem whnfSB_lift (hL : LookClosed look) (hI : IotaClosed kv)
    (hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k))
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e hd r : Expr} {as : List Expr} (h : whnfSB look kv inf n Γ e (hd, as) = some r) :
    whnfSB look kv inf n Γ' (liftE nn e k) (liftE nn hd k, as.map (liftE nn · k)) = some (liftE nn r k) := by
  cases hd with
  | const c us =>
    simp only [liftE]
    cases hl : look c with
    | some p =>
      simp only [whnfSB, hl] at h ⊢
      have := hw h
      rwa [liftE_betaE, liftE_closed (by rw [closedE_instLE]; exact hL c p hl)] at this
    | none =>
      cases hq : quotMkPos kv.quotOn c with
      | some kk => rw [whnfSB_quot hl hq] at h ⊢; exact quotStep_lift hw h
      | none =>
        cases hio : kv.iota c with
        | none => simp only [whnfSB, hl, hq, hio] at h ⊢; cases h; rfl
        | some I => rw [whnfSB_iota hl hq hio] at h ⊢; exact iotaStep_lift hi hw (hI c I hio) h
  | lam x t b bi =>
    cases as with
    | nil => simp only [whnfSB, liftE, List.map_nil] at h ⊢; cases h; rfl
    | cons a as =>
      simp only [whnfSB] at h; simp only [liftE, List.map_cons, whnfSB]
      have := hw h; rw [liftE_betaE] at this; simpa only [liftE, List.map_cons] using this
  | mdata d x =>
    simp only [whnfSB] at h; simp only [liftE, whnfSB]
    have := hw h; rwa [liftE_foldl_app] at this
  | letE x t v b nd =>
    cases as with
    | nil => simp only [whnfSB, liftE, List.map_nil] at h ⊢; cases h; rfl
    | cons a as =>
      simp only [whnfSB] at h; simp only [liftE, List.map_cons, whnfSB]
      have := hw h; rw [liftE_foldl_app, liftE_instE] at this; simpa only [List.map_cons] using this
  | proj S i m => rw [whnfSB_proj] at h; simp only [liftE]; rw [whnfSB_proj]; exact projStep_lift hw h
  | _ => simp only [whnfSB, liftE] at h ⊢; cases h; rfl

theorem whnfS_succ_lift (hL : LookClosed look) (hI : IotaClosed kv)
    (hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k))
    (hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k))
    {e r : Expr} (h1 : ∀ d x, e ≠ .mdata d x) (h2 : ∀ x t v b nd, e ≠ .letE x t v b nd)
    (h : whnfS look kv inf (n + 1) Γ e = some r) :
    whnfS look kv inf (n + 1) Γ' (liftE nn e k) = some (liftE nn r k) := by
  have h1' : ∀ d x, liftE nn e k ≠ .mdata d x := by
    intro d x hc; cases e <;> simp only [liftE] at hc <;> first | exact Expr.noConfusion hc | exact h1 _ _ rfl
  have h2' : ∀ x t v b nd, liftE nn e k ≠ .letE x t v b nd := by
    intro x t v b nd hc; cases e <;> simp only [liftE] at hc <;>
      first | exact Expr.noConfusion hc | exact h2 _ _ _ _ _ rfl
  rw [whnfS_succ h1 h2] at h
  rw [whnfS_succ h1' h2', spine_liftE]
  generalize spine e = p at h ⊢
  rcases p with ⟨hd, as⟩
  exact whnfSB_lift hL hI hi hw h

theorem whnfS_lift (hL : LookClosed look) (hI : IotaClosed kv) (hinf : LiftOK inf) :
    ∀ fuel, LiftOK (whnfS look kv inf fuel) := by
  intro fuel
  induction fuel with
  | zero => unfold LiftOK; intro nn k Γ Γ' hK e r h; simp [whnfS] at h
  | succ n ih =>
    unfold LiftOK; intro nn k Γ Γ' hK e r h
    have hw : ∀ {x y}, whnfS look kv inf n Γ x = some y → whnfS look kv inf n Γ' (liftE nn x k) = some (liftE nn y k) :=
      fun hx => ih hK hx
    have hi : ∀ {x y}, inf Γ x = some y → inf Γ' (liftE nn x k) = some (liftE nn y k) := fun hx => hinf hK hx
    cases e with
    | mdata d x => simp only [whnfS] at h; simp only [liftE, whnfS]; exact hw h
    | letE x t v b nd =>
      simp only [whnfS] at h; simp only [liftE, whnfS]
      have := hw h; rwa [liftE_instE] at this
    | _ => exact whnfS_succ_lift hL hI hi hw (by intro _ _ hc; cases hc) (by intro _ _ _ _ _ hc; cases hc) h

end

/-! ## `inferW` and `whnfAt` -/

section
variable {w : List Expr → Expr → Option Expr} {nn k : Nat} {Γ Γ' : List Expr}

theorem asSort_lift (hw : LiftOK w) (hK : KLiftN nn k Γ Γ') {e : Expr} {u : Level}
    (h : asSort w Γ e = some u) : asSort w Γ' (liftE nn e k) = some u := by
  unfold asSort at h ⊢
  cases hW : w Γ e with
  | none => simp only [hW] at h; cases h
  | some s =>
    rw [hw hK hW]
    cases s <;> simp only [hW, liftE] at h ⊢ <;> first | exact h | cases h

theorem instParamsK_lift (hw : LiftOK w) (hK : KLiftN nn k Γ Γ') :
    ∀ (as : List Expr) (ty r : Expr), instParamsK w Γ ty as = some r →
      instParamsK w Γ' (liftE nn ty k) (as.map (liftE nn · k)) = some (liftE nn r k)
  | [], ty, r, h => by simp only [instParamsK] at h; cases h; rfl
  | a :: as, ty, r, h => by
    simp only [instParamsK] at h
    simp only [instParamsK, List.map_cons]
    cases hW : w Γ ty with
    | none => simp only [hW] at h; cases h
    | some W =>
      rw [hw hK hW]
      simp only [hW] at h
      cases W <;> simp only [liftE] at h ⊢ <;> first | (cases h; done) | skip
      have := instParamsK_lift hw hK as _ r h
      rw [liftE_instE] at this; exact this

theorem fieldTypeK_lift (hw : LiftOK w) (hK : KLiftN nn k Γ Γ') (S : Name) (e : Expr) :
    ∀ (kk : Nat) (ty : Expr) (j : Nat) (r : Expr), fieldTypeK w Γ S e ty j kk = some r →
      fieldTypeK w Γ' S (liftE nn e k) (liftE nn ty k) j kk = some (liftE nn r k)
  | 0, ty, j, r, h => by
    simp only [fieldTypeK] at h ⊢
    cases hW : w Γ ty with
    | none => simp only [hW] at h; cases h
    | some W =>
      rw [hw hK hW]; simp only [hW] at h
      cases W <;> simp only [liftE] at h ⊢ <;> first | (cases h; done) | (cases h; rfl) | skip
  | kk + 1, ty, j, r, h => by
    simp only [fieldTypeK] at h ⊢
    cases hW : w Γ ty with
    | none => simp only [hW] at h; cases h
    | some W =>
      rw [hw hK hW]; simp only [hW] at h
      cases W <;> simp only [liftE] at h ⊢ <;> first | (cases h; done) | skip
      have := fieldTypeK_lift hw hK S e kk _ (j + 1) r h
      rw [liftE_instE] at this; exact this

theorem inferW_lift (hw : LiftOK w) {small : Name → Bool} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} (hT : TypeClosed typeOf) :
    ∀ fuel, LiftOK (inferW w small typeOf site fuel) := by
  intro fuel
  induction fuel with
  | zero => unfold LiftOK; intro nn k Γ Γ' hK e r h; simp [inferW] at h
  | succ n ihn =>
    unfold LiftOK; intro nn k Γ Γ' hK e r h
    have ih : ∀ {k' : Nat} {Γ1 Γ1' : List Expr}, KLiftN nn k' Γ1 Γ1' → ∀ {x y : Expr},
        inferW w small typeOf site n Γ1 x = some y →
        inferW w small typeOf site n Γ1' (liftE nn x k') = some (liftE nn y k') :=
      @fun _ _ _ hK' _ _ hx => ihn hK' hx
    cases e with
    | bvar i =>
      simp only [inferW] at h; simp only [liftE, inferW]
      rw [hK.bvar i]
      obtain ⟨A, hA, rfl⟩ := omap_eq_some.mp h
      rw [hA]; rfl
    | sort u => simp only [inferW] at h; cases h; rfl
    | const c us =>
      simp only [inferW] at h; simp only [liftE, inferW]
      obtain ⟨p, hp, rfl⟩ := omap_eq_some.mp h
      rw [hp, Option.map_some, liftE_closed (by rw [closedE_instLE]; exact hT c p hp)]
    | app f a =>
      simp only [inferW] at h; simp only [liftE, inferW]
      obtain ⟨F, hF, h⟩ := obind_eq_some.mp h
      obtain ⟨W, hW, h⟩ := obind_eq_some.mp h
      refine obind_eq_some.mpr ⟨_, ih hK hF, obind_eq_some.mpr ⟨_, hw hK hW, ?_⟩⟩
      cases W <;> simp only [liftE] at h ⊢ <;> first | (cases h; done) | skip
      cases h; rw [liftE_instE]
    | lam x t b bi =>
      simp only [inferW] at h; simp only [liftE, inferW]
      obtain ⟨B, hB, h⟩ := obind_eq_some.mp h
      cases h
      exact obind_eq_some.mpr ⟨_, ih hK.succ hB, rfl⟩
    | forallE x t b bi =>
      simp only [inferW] at h; simp only [liftE, inferW]
      obtain ⟨T1, hT1, h⟩ := obind_eq_some.mp h
      obtain ⟨u, hu, h⟩ := obind_eq_some.mp h
      obtain ⟨T2, hT2, h⟩ := obind_eq_some.mp h
      obtain ⟨v, hv, h⟩ := obind_eq_some.mp h
      cases h
      exact obind_eq_some.mpr ⟨_, ih hK hT1, obind_eq_some.mpr ⟨u, asSort_lift hw hK hu,
        obind_eq_some.mpr ⟨_, ih hK.succ hT2, obind_eq_some.mpr ⟨v, asSort_lift hw hK.succ hv, rfl⟩⟩⟩⟩
    | letE x t v b nd =>
      simp only [inferW] at h; simp only [liftE, inferW]
      have := ih hK h; rwa [liftE_instE] at this
    | mdata d x => simp only [inferW] at h; simp only [liftE, inferW]; exact ih hK h
    | lit l => cases l <;> simp only [inferW] at h <;> cases h <;> rfl
    | proj S i m =>
      simp only [inferW] at h; simp only [liftE, inferW]
      obtain ⟨T0, hT0, h⟩ := obind_eq_some.mp h
      obtain ⟨T, hTT, h⟩ := obind_eq_some.mp h
      refine obind_eq_some.mpr ⟨_, ih hK hT0, obind_eq_some.mpr ⟨_, hw hK hTT, ?_⟩⟩
      rw [spine_liftE]
      generalize spine T = p at h ⊢
      rcases p with ⟨hd, as⟩
      dsimp only at h ⊢
      cases hd <;> simp only [liftE] at h ⊢ <;> first | (cases h; done) | skip
      obtain ⟨_, hg1, h⟩ := obind_eq_some.mp h
      obtain ⟨⟨cn, np, ni⟩, hsite, h⟩ := obind_eq_some.mp h
      dsimp only at h
      obtain ⟨_, hg2, h⟩ := obind_eq_some.mp h
      obtain ⟨⟨lps, cty⟩, hty, h⟩ := obind_eq_some.mp h
      dsimp only at h
      obtain ⟨P, hP, h⟩ := obind_eq_some.mp h
      refine obind_eq_some.mpr ⟨(), hg1, obind_eq_some.mpr ⟨(cn, np, ni), hsite, ?_⟩⟩
      dsimp only
      refine obind_eq_some.mpr ⟨(), by rw [List.length_map]; exact hg2, obind_eq_some.mpr ⟨(lps, cty), hty, ?_⟩⟩
      dsimp only
      refine obind_eq_some.mpr ⟨liftE nn P k, ?_, fieldTypeK_lift hw hK S m i P 0 r h⟩
      have := instParamsK_lift hw hK (as.take np) _ P hP
      rw [liftE_closed (by rw [closedE_instLE]; exact hT cn (lps, cty) hty), ← take_map'] at this
      exact this
    | fvar _ => simp [inferW] at h
    | mvar _ => simp [inferW] at h

end

theorem whnfAt_lift {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {site : Name → Option (Name × Nat × Nat)}
    (hL : LookClosed look) (hI : IotaClosed kv) (hT : TypeClosed typeOf) (n : Nat) :
    ∀ d, LiftOK (whnfAt look kv typeOf site d n)
  | 0 => whnfS_lift hL hI (by unfold LiftOK; intro _ _ _ _ _ _ _ h; cases h) n
  | d + 1 => whnfS_lift hL hI (inferW_lift (whnfAt_lift hL hI hT n d) hT n) n

theorem whnfK_lift {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {site : Name → Option (Name × Nat × Nat)}
    (hL : LookClosed look) (hI : IotaClosed kv) (hT : TypeClosed typeOf) (n : Nat) :
    LiftOK (whnfK look kv typeOf site n) :=
  whnfAt_lift hL hI hT n n

theorem inferK_lift {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {site : Name → Option (Name × Nat × Nat)}
    (hL : LookClosed look) (hI : IotaClosed kv) (hT : TypeClosed typeOf) (n : Nat) :
    LiftOK (inferK look kv typeOf site n) :=
  inferW_lift (whnfAt_lift hL hI hT n n) hT n

end Sgcheck.U
