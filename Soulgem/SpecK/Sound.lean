module

public import Soulgem.SpecK.Defs
import all Init.Control.StateRef
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Dynamic
import all Init.Meta.Defs
import all Init.MetaTypes
import all Init.Prelude
import all Init.System.IO
import all Init.System.IOError
import all Init.System.ST
import all Init.WFExtrinsicFix
import all Lean.CoreM
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Data.Options
import all Lean.Data.PersistentHashMap
import all Lean.Elab.Exception
import all Lean.Elab.Tactic.Basic
import all Lean.Environment
import all Lean.Exception
import all Lean.Expr
import all Lean.InternalExceptionId
import all Lean.Level
import all Lean.Message
import all Lean.Meta.Basic
import all Lean.Meta.InferType
import all Lean.Meta.Tactic.Util
import all Lean.MetavarContext
import all Lean.Util.FindExpr
import all Lean.Util.MonadCache
import all Lean.Util.PPExt
import all Lean.Util.Recognizers
import all Lean.Util.Sorry
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Raw
public import Soulgem.CoreModel
public import Soulgem.Model.Admits

@[expose] public section

/-! # Spec_K: proved facts about the translation front end (steps 0 to 2) -/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockSem Soulgem.BlockModel ConLeche
  ConLeche.SetTheory

universe u

/-! ## Proof tools

The declarations the proofs below use that are not theorems; split.py copies this region to the head of
Sound.lean. -/

/-- `a`'s result, if it has one, is `b`'s: the flat order with "no result" at the bottom. A structure, so `intro`
does not open it. -/
structure OLe {α : Type} (a b : Option α) : Prop where
  le : ∀ r, a = some r → b = some r

set_option hygiene false in
/-- One step of `omono`: split a match both sides share, step through a bind or a map, or close a leaf (no result
on the left, a hypothesis `hm1`-`hm6` of the caller, or the same term on both sides). -/
macro "ostep" : tactic => `(tactic| first
  | split
  | with_reducible refine OLe.bind ?_ (fun _ => ?_)
  | with_reducible refine OLe.map _ ?_
  | with_reducible refine OLe.mapM (fun _ => ?_) _
  | (intro)
  | with_reducible exact OLe.none' _
  | with_reducible apply hm1
  | with_reducible apply hm2
  | with_reducible apply hm3
  | with_reducible apply hm4
  | with_reducible apply hm5
  | with_reducible apply hm6
  | with_reducible exact OLe.refl _)
/-- Monotonicity of a body whose two sides differ only in functions the caller's `hm1`-`hm6` relate. -/
macro "omono" : tactic => `(tactic| repeat' ostep)

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl a`, checked by the kernel alone (no `Meta` defeq), as `decide +kernel` does for a
closed `Decidable` goal; here the goal may hold free variables, such as a fuel `k + N`, which the kernel's
evaluation passes through by `Nat.succ` steps. A goal the kernel cannot reduce to `a = a` fails at the declaration. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  let some (α, a, _) := ty.eq? | throwError "kernel_rfl: the goal is not an equation: {ty}"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)
  return []

theorem OLe.refl {α : Type} (a : Option α) : OLe a a := ⟨fun _ h => h⟩

theorem OLe.none' {α : Type} (b : Option α) : OLe none b := ⟨fun _ h => nomatch h⟩

theorem OLe.bind {α β : Type} {a a' : Option α} {f f' : α → Option β} (h : OLe a a')
    (hf : ∀ x, OLe (f x) (f' x)) : OLe (a >>= f) (a' >>= f') := by
  refine ⟨fun r hr => ?_⟩
  cases ha : a with
  | none => rw [ha] at hr; exact nomatch hr
  | some x => rw [ha] at hr; rw [h.le x ha]; exact (hf x).le r hr

theorem OLe.map {α β : Type} {a a' : Option α} (f : α → β) (h : OLe a a') : OLe (a.map f) (a'.map f) := by
  refine ⟨fun r hr => ?_⟩
  cases ha : a with
  | none => rw [ha] at hr; exact nomatch hr
  | some x => rw [ha] at hr; rw [h.le x ha]; exact hr

theorem OLe.mapM {α β : Type} {f f' : α → Option β} (h : ∀ x, OLe (f x) (f' x)) :
    ∀ l : List α, OLe (l.mapM f) (l.mapM f')
  | [] => OLe.refl _
  | x :: l => by
    simp only [List.mapM_cons]
    exact OLe.bind (h x) fun y => OLe.bind (OLe.mapM h l) fun _ => OLe.refl _

/-- Two fuels' results of a function monotone in its fuel are equal. -/
theorem OLe.eq_of_mono {α : Type} {f : Nat → Option α} (hf : ∀ {n m}, n ≤ m → OLe (f n) (f m)) {n₁ n₂ : Nat}
    {x y : α} (h₁ : f n₁ = some x) (h₂ : f n₂ = some y) : x = y := by
  have h₁' := (hf (Nat.le_max_left n₁ n₂)).le x h₁
  rw [(hf (Nat.le_max_right n₁ n₂)).le y h₂] at h₁'
  exact (Option.some.inj h₁').symm

theorem kMajor_mono {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr}
    (hm1 : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (hm2 : ∀ e, OLe (w e) (w' e)) (I : IotaK) (Γ : List Expr) (m : Expr) :
    OLe (kMajor inf w I Γ m) (kMajor inf' w' I Γ m) := by
  unfold kMajor; omono

theorem etaMajor_mono {inf inf' : List Expr → Expr → Option Expr} {w w' : Expr → Option Expr}
    (hm1 : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (hm2 : ∀ e, OLe (w e) (w' e)) (I : IotaK) (Γ : List Expr) (m : Expr) :
    OLe (etaMajor inf w I Γ m) (etaMajor inf' w' I Γ m) := by
  unfold etaMajor; omono

theorem whnfS_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {inf inf' : List Expr → Expr → Option Expr}
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) :
    ∀ {n m : Nat}, n ≤ m → ∀ Γ e, OLe (whnfS look kv inf n Γ e) (whnfS look kv inf' m Γ e) := by
  intro n
  induction n with
  | zero => intro m _ Γ e; exact OLe.none' _
  | succ n ih =>
    intro m hm Γ e
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm1 : ∀ Γ e, OLe (whnfS look kv inf n Γ e) (whnfS look kv inf' m Γ e) := ih (by omega)
    have hm2 := fun I Γ' m => kMajor_mono hinf (hm1 Γ') I Γ' m
    have hm3 := fun I Γ' m => etaMajor_mono hinf (hm1 Γ') I Γ' m
    cases e <;> simp only [whnfS] <;> omono

/-- A match on `w`'s result, closed by the result's case analysis: `w ⊑ w'` and the same arms after `some`. -/
theorem asSort_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (Γ : List Expr) (e : Expr) : OLe (asSort w Γ e) (asSort w' Γ e) := by
  refine ⟨fun r h => ?_⟩
  unfold asSort at h ⊢
  cases hx : w Γ e with
  | none => rw [hx] at h; exact nomatch h
  | some x => rw [hx] at h; rw [(hw Γ e).le x hx]; exact h

theorem instParamsK_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (Γ : List Expr) : ∀ ty as, OLe (instParamsK w Γ ty as) (instParamsK w' Γ ty as)
  | ty, [] => OLe.refl _
  | ty, a :: as => by
    refine ⟨fun r h => ?_⟩
    simp only [instParamsK] at h ⊢
    cases hx : w Γ ty with
    | none => rw [hx] at h; exact nomatch h
    | some x =>
      rw [hx] at h; rw [(hw Γ ty).le x hx]
      split at h
      · exact (instParamsK_mono hw Γ _ as).le r h
      · exact nomatch h

theorem fieldTypeK_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (Γ : List Expr) (S : Name) (e : Expr) : ∀ ty j k, OLe (fieldTypeK w Γ S e ty j k) (fieldTypeK w' Γ S e ty j k)
  | ty, j, 0 => by
    refine ⟨fun r h => ?_⟩
    simp only [fieldTypeK] at h ⊢
    cases hx : w Γ ty with
    | none => rw [hx] at h; exact nomatch h
    | some x => rw [hx] at h; rw [(hw Γ ty).le x hx]; exact h
  | ty, j, k + 1 => by
    refine ⟨fun r h => ?_⟩
    simp only [fieldTypeK] at h ⊢
    cases hx : w Γ ty with
    | none => rw [hx] at h; exact nomatch h
    | some x =>
      rw [hx] at h; rw [(hw Γ ty).le x hx]
      split at h
      · exact (fieldTypeK_mono hw Γ S e _ _ k).le r h
      · exact nomatch h

theorem inferW_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (small : Name → Bool) (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat)) :
    ∀ {n m : Nat}, n ≤ m → ∀ Γ e, OLe (inferW w small typeOf site n Γ e) (inferW w' small typeOf site m Γ e) := by
  intro n
  induction n with
  | zero => intro m _ Γ e; exact OLe.none' _
  | succ n ih =>
    intro m hm Γ e
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm1 : ∀ Γ e, OLe (inferW w small typeOf site n Γ e) (inferW w' small typeOf site m Γ e) := ih (by omega)
    have hm2 := hw
    have hm3 := asSort_mono hw
    have hm4 := instParamsK_mono hw
    have hm5 := fieldTypeK_mono hw
    cases e with
    | lit l => cases l <;> exact OLe.refl _
    | _ => first | (simp only [inferW]; omono) | exact OLe.none' _

theorem whnfAt_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} :
    ∀ {d d' n m : Nat}, d ≤ d' → n ≤ m → ∀ Γ e,
      OLe (whnfAt look kv typeOf site d n Γ e) (whnfAt look kv typeOf site d' m Γ e) := by
  intro d
  induction d with
  | zero =>
    intro d' n m _ hnm Γ e
    cases d' <;> exact whnfS_mono (fun _ _ => OLe.none' _) hnm Γ e
  | succ d ih =>
    intro d' n m hd hnm Γ e
    obtain ⟨d', rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
    exact whnfS_mono (fun Γ e => inferW_mono (ih (by omega) hnm) _ _ _ hnm Γ e) hnm Γ e

theorem whnfK_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {n m : Nat} (h : n ≤ m) (Γ : List Expr) (e : Expr) :
    OLe (whnfK look kv typeOf site n Γ e) (whnfK look kv typeOf site m Γ e) :=
  whnfAt_mono h h Γ e

theorem inferK_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {n m : Nat} (h : n ≤ m) (Γ : List Expr) (e : Expr) :
    OLe (inferK look kv typeOf site n Γ e) (inferK look kv typeOf site m Γ e) :=
  inferW_mono (whnfK_mono h) _ _ _ h Γ e

theorem trGo_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {rec : List RBlock} {Us : List Name} {n m : Nat} (hnm : n ≤ m) {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e)) :
    ∀ Γ e, OLe (trGo look kv typeOf rec Us n tr Γ e) (trGo look kv typeOf rec Us m tr' Γ e) := by
  intro Γ e
  induction e generalizing Γ with
  | app f a hm1 hm2 => simp only [trGo]; omono
  | lam _ t b _ hm1 hm2 => simp only [trGo]; omono
  | forallE _ t b _ hm1 hm2 => simp only [trGo]; omono
  | mdata _ e hm1 => simp only [trGo]; omono
  | letE _ t v b _ hm1 hm2 _ => have hm3 := htr; simp only [trGo]; omono
  | proj S i e hm1 =>
    have hm2 := htr; have hm3 := whnfK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := siteInfo kv.core rec) hnm
    have hm4 := inferK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := siteInfo kv.core rec) hnm
    simp only [trGo]; omono
  | _ => first | exact OLe.none' _ | (simp only [trGo]; omono)

theorem trF_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {rec : List RBlock} {Us : List Name} :
    ∀ {n m : Nat}, n ≤ m → ∀ Γ e, OLe (trF look kv typeOf rec Us n Γ e) (trF look kv typeOf rec Us m Γ e) := by
  intro n
  induction n with
  | zero => intro m _ Γ e; exact OLe.none' _
  | succ n ih =>
    intro m hm Γ e
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact trGo_mono (by omega) (ih (by omega)) Γ e

theorem trTel_mono {tr tr' : List Expr → Expr → Option VExpr} (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e)) :
    ∀ Γ ds, OLe (trTel tr Γ ds) (trTel tr' Γ ds)
  | _, [] => OLe.refl _
  | Γ, d :: ds => by
    have hm1 := htr; have hm2 := trTel_mono htr (d :: Γ) ds
    simp only [trTel]; omono

theorem teleK_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e)) :
    ∀ {n m : Nat}, n ≤ m → ∀ Γ e, OLe (teleK w n Γ e) (teleK w' m Γ e) := by
  intro n
  induction n with
  | zero => intro m _ Γ e; exact OLe.none' _
  | succ n ih =>
    intro m hm Γ e
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨fun r h => ?_⟩
    simp only [teleK] at h ⊢
    cases hx : w Γ e with
    | none => rw [hx] at h; exact nomatch h
    | some x =>
      rw [hx] at h; rw [(hw Γ e).le x hx]
      split at h
      · exact (OLe.map _ (ih (by omega) _ _)).le r h
      · exact h
      · exact nomatch h

theorem certWalk_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (lps ns : List Name) (nidx : List Nat) (nps : Nat) (Γ : List Expr) :
    ∀ {n m : Nat}, n ≤ m → ∀ D xs t, OLe (certWalk w lps ns nidx nps Γ n D xs t) (certWalk w' lps ns nidx nps Γ m D xs t) := by
  intro n
  induction n with
  | zero => intro m _ D xs t; exact OLe.none' _
  | succ n ih =>
    intro m hm D xs t
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨fun r h => ?_⟩
    simp only [certWalk] at h ⊢
    cases hx : w (xs.reverse ++ Γ) t with
    | none => rw [hx] at h; exact nomatch h
    | some x =>
      rw [hx] at h; rw [(hw _ t).le x hx]
      split at h
      · exact (ih (by omega) _ _ _).le r h
      · exact h
      · exact nomatch h

theorem fieldCertK_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    {tr tr' : List Expr → Expr → Option VExpr} (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e))
    (lps ns : List Name) (nidx : List Nat) (nps : Nat) {n m : Nat} (hnm : n ≤ m) (D : Nat) (Γ : List Expr)
    (dom : Expr) : OLe (fieldCertK w tr lps ns nidx nps n D Γ dom) (fieldCertK w' tr' lps ns nidx nps m D Γ dom) := by
  have hm1 := htr; have hm2 := trTel_mono htr; have hm3 := hw
  have hm4 := certWalk_mono hw lps ns nidx nps Γ hnm
  unfold fieldCertK; omono

theorem sortOfK_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {n m : Nat} (hnm : n ≤ m) (Γ : List Expr) (e : Expr) :
    OLe (sortOfK look kv typeOf site n Γ e) (sortOfK look kv typeOf site m Γ e) := by
  have hm1 := inferK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := site) hnm
  have hm2 := asSort_mono (whnfK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := site) hnm)
  unfold sortOfK; omono

theorem ctorFields_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {n m : Nat} (hnm : n ≤ m) {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e)) (lps ns : List Name) (nidx : List Nat) (nps : Nat) :
    ∀ D Γ t, OLe (ctorFields look kv typeOf site n tr lps ns nidx nps D Γ t)
      (ctorFields look kv typeOf site m tr' lps ns nidx nps D Γ t) := by
  intro D Γ t
  induction t generalizing D Γ with
  | forallE _ d b _ _ hm1 =>
    have hm2 := htr; have hm3 := sortOfK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := site) hnm
    have hm4 := fieldCertK_mono (whnfK_mono (look := look) (kv := kv) (typeOf := typeOf) (site := site) hnm) htr
      lps ns nidx nps hnm
    simp only [ctorFields]; omono
  | _ => have hm1 := htr; simp only [ctorFields]; omono

theorem buildK_mono {n m : Nat} (hnm : n ≤ m) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) : OLe (buildK n look kv typeOf rec lps nps tys) (buildK m look kv typeOf rec lps nps tys) := by
  unfold buildK
  dsimp only
  have hm1 := fun typeOf' => trF_mono (look := look) (kv := kv) (typeOf := typeOf') (rec := rec) (Us := lps) hnm
  have hm2 := fun typeOf' => trTel_mono (trF_mono (look := look) (kv := kv) (typeOf := typeOf') (rec := rec) (Us := lps) hnm)
  have hm3 := fun typeOf' => teleK_mono (whnfK_mono (look := look) (kv := kv) (typeOf := typeOf') (site := siteInfo kv.core rec) hnm) hnm
  have hm4 := fun typeOf' => ctorFields_mono (look := look) (kv := kv) (typeOf := typeOf') (site := siteInfo kv.core rec) hnm
    (trF_mono (look := look) (kv := kv) (typeOf := typeOf') (rec := rec) (Us := lps) hnm)
  omono

theorem udOfK_mono {n m : Nat} (hnm : n ≤ m) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) : OLe (udOfK n look kv typeOf rec lps nps tys) (udOfK m look kv typeOf rec lps nps tys) := by
  unfold udOfK
  dsimp only
  have hm1 := fun typeOf' => trF_mono (look := look) (kv := kv) (typeOf := typeOf') (rec := rec) (Us := lps) hnm []
  omono

theorem buildE_mono {core : Name → Bool} {n m : Nat} (hnm : n ≤ m) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) : OLe (buildE core n E env rec lps nps tys) (buildE core m E env rec lps nps tys) :=
  buildK_mono hnm _ _ _ _ _ _ _

theorem firstK_mono {α β : Type} {f f' : β → Option (Option α)} (h : ∀ x, OLe (f x) (f' x)) :
    ∀ l : List β, OLe (firstK (l.map f)) (firstK (l.map f'))
  | [] => OLe.refl _
  | x :: l => by
    refine ⟨fun r hr => ?_⟩
    simp only [List.map_cons] at hr ⊢
    cases hx : f x with
    | none => rw [hx] at hr; simp only [firstK] at hr; exact nomatch hr
    | some y =>
      rw [(h x).le y hx]; rw [hx] at hr
      cases y with
      | none => simp only [firstK] at hr ⊢; exact (firstK_mono h l).le r hr
      | some c => simp only [firstK] at hr ⊢; exact hr

theorem fixArgsK_mono {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    {fx fx' : Nat → Expr → Expr → Option (Option Expr)} (hfx : ∀ i d a, OLe (fx i d a) (fx' i d a))
    (Γ : List Expr) : ∀ i T as, OLe (fixArgsK w fx Γ i T as) (fixArgsK w' fx' Γ i T as)
  | _, _, [] => OLe.refl _
  | i, T, a :: as => by
    have hm1 := hw; have hm2 := hfx; have hm3 := fun i T => fixArgsK_mono hw hfx Γ i T as
    simp only [fixArgsK]; omono

theorem typedK_mono {w w' inf inf' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (bad : Expr → Bool) (Γ : List Expr) (τ e : Expr) :
    OLe (typedK w inf bad Γ τ e) (typedK w' inf' bad Γ τ e) := by
  have hm1 := hw; have hm2 := hinf
  unfold typedK; refine firstK_mono (fun _ => ?_) _; omono

theorem fixHeadK_mono {w w' inf inf' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (bad : Expr → Bool)
    {fx fx' : List Expr → Option Expr → Expr → Option (Option Expr)} (hfx : ∀ Γ τ e, OLe (fx Γ τ e) (fx' Γ τ e))
    (Γ : List Expr) (τ : Option Expr) (e : Expr) :
    OLe (fixHeadK w inf bad fx Γ τ e) (fixHeadK w' inf' bad fx' Γ τ e) := by
  have hm1 := hinf; have hm2 := hfx
  have hm3 := fun Γ' => fixArgsK_mono hw (fun _ d a => hfx Γ' (some d) a) Γ'
  have hm4 : ∀ Γ e, OLe (fixAppK w inf bad fx Γ e) (fixAppK w' inf' bad fx' Γ e) := by
    intro Γ e; unfold fixAppK; omono
  have hm5 : ∀ Γ e, OLe (fixInK w inf bad fx Γ e) (fixInK w' inf' bad fx' Γ e) := by
    intro Γ e; unfold fixInK; omono
  unfold fixHeadK; omono

theorem fixStepK_mono {w w' inf inf' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (bad : Expr → Bool)
    {fx fx' : List Expr → Option Expr → Expr → Option (Option Expr)} (hfx : ∀ Γ τ e, OLe (fx Γ τ e) (fx' Γ τ e))
    (Γ : List Expr) (τ : Option Expr) (e : Expr) :
    OLe (fixStepK w inf bad fx Γ τ e) (fixStepK w' inf' bad fx' Γ τ e) := by
  have hm1 := hw; have hm2 := hinf; have hm3 := typedK_mono hw hinf bad
  have hm4 := fixHeadK_mono hw hinf bad hfx
  have hm5 : ∀ τ?, OLe (whnfOptK w Γ τ?) (whnfOptK w' Γ τ?) := by intro τ?; unfold whnfOptK; omono
  have hm6 : ∀ τ?, OLe (proofCertK w inf bad Γ e τ?) (proofCertK w' inf' bad Γ e τ?) := by
    intro τ?; unfold proofCertK; omono
  unfold fixStepK; omono

theorem fixK_mono {w w' inf inf' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (bad : Expr → Bool) :
    ∀ {n m : Nat}, n ≤ m → ∀ Γ τ e, OLe (fixK w inf bad n Γ τ e) (fixK w' inf' bad m Γ τ e) := by
  intro n
  induction n with
  | zero => intro m _ Γ τ e; exact OLe.none' _
  | succ n ih =>
    intro m hm Γ τ e
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [fixK]
    split
    · exact OLe.refl _
    · exact fixStepK_mono hw hinf bad (ih (m := m) (by omega)) Γ τ e

theorem certArgK_mono {w w' inf inf' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (hinf : ∀ Γ e, OLe (inf Γ e) (inf' Γ e)) (bad : Expr → Bool) (heads : List Name)
    {n m : Nat} (hnm : n ≤ m) (Γ : List Expr) (i : Nat) (τ D : Expr) :
    OLe (certArgK w inf bad heads n Γ i τ D) (certArgK w' inf' bad heads m Γ i τ D) := by
  unfold certArgK; exact firstK_mono (fun e => fixK_mono hw hinf bad hnm Γ (some τ) e) _

theorem certK_mono {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {rec : List RBlock} {lps : List Name} {n m : Nat} (hnm : n ≤ m) (Γ : List Expr) (tys : List InductiveType)
    (tr : Translated) (b : SBlock) (nuser : Nat) (k : Expr) :
    OLe (certK look kv typeOf rec lps n Γ tys tr b nuser k) (certK look kv typeOf rec lps m Γ tys tr b nuser k) := by
  have hw := fun typeOf' => whnfK_mono (look := look) (kv := kv) (typeOf := typeOf') (site := siteInfo kv.core rec) hnm
  have hinf := fun typeOf' => inferK_mono (look := look) (kv := kv) (typeOf := typeOf') (site := siteInfo kv.core rec) hnm
  have hm1 := hinf
  have hm2 := fun typeOf' Γ' => trF_mono (look := look) (kv := kv) (typeOf := typeOf') (rec := rec) (Us := lps) hnm Γ'
  have hm3 := fun typeOf' bad heads Γ' => fixArgsK_mono (hw typeOf')
    (fun i d D => certArgK_mono (hw typeOf') (hinf typeOf') bad heads hnm Γ' i d D) Γ'
  unfold certK; dsimp only; omono

theorem nestedE_mono {core : Name → Bool} {n m : Nat} (hnm : n ≤ m) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    OLe (nestedE core n E env rec lps nps tys recs) (nestedE core m E env rec lps nps tys recs) := by
  have hm1 := udOfK_mono hnm (defValOf E) (recViewG core E rec) (typeOfEnvV (recViewG core E rec).small env) rec lps nps tys
  have hm2 := fun tys' => buildK_mono hnm (defValOf E) (recViewG core E rec)
    (typeOfEnvV (recViewG core E rec).small env) rec lps nps tys'
  have hm3 := fun typeOf' Γ => trF_mono (look := defValOf E) (kv := recViewG core E rec) (typeOf := typeOf')
    (rec := rec) (Us := lps) hnm Γ
  have hm4 := fun typeOf' Γ tys tr b nuser k => certK_mono (look := defValOf E) (kv := recViewG core E rec)
    (typeOf := typeOf') (rec := rec) (lps := lps) hnm Γ tys tr b nuser k
  unfold nestedE; dsimp only; omono

theorem whnfK_eq {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {Γ : List Expr} {e a b : Expr} {n₁ n₂ : Nat}
    (h₁ : whnfK look kv typeOf site n₁ Γ e = some a) (h₂ : whnfK look kv typeOf site n₂ Γ e = some b) : a = b :=
  OLe.eq_of_mono (f := fun n => whnfK look kv typeOf site n Γ e) (fun h => whnfK_mono h Γ e) h₁ h₂

theorem inferK_eq {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {site : Name → Option (Name × Nat × Nat)} {Γ : List Expr} {e a b : Expr} {n₁ n₂ : Nat}
    (h₁ : inferK look kv typeOf site n₁ Γ e = some a) (h₂ : inferK look kv typeOf site n₂ Γ e = some b) : a = b :=
  OLe.eq_of_mono (f := fun n => inferK look kv typeOf site n Γ e) (fun h => inferK_mono h Γ e) h₁ h₂

theorem buildE_eq {core : Name → Bool} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {b₁ b₂ : SBlock} {n₁ n₂ : Nat} (h₁ : buildE core n₁ E env rec lps nps tys = some b₁)
    (h₂ : buildE core n₂ E env rec lps nps tys = some b₂) : b₁ = b₂ :=
  OLe.eq_of_mono (f := fun n => buildE core n E env rec lps nps tys) (fun h => buildE_mono h _ _ _ _ _ _) h₁ h₂

theorem nestedE_eq {core : Name → Bool} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {x₁ x₂ : UDecl × Translated × SBlock × List Fam} {n₁ n₂ : Nat}
    (h₁ : nestedE core n₁ E env rec lps nps tys recs = some x₁)
    (h₂ : nestedE core n₂ E env rec lps nps tys recs = some x₂) : x₁ = x₂ :=
  OLe.eq_of_mono (f := fun n => nestedE core n E env rec lps nps tys recs) (fun h => nestedE_mono h _ _ _ _ _ _ _) h₁ h₂

/-- The nested step's translation extends its user declaration (`trOfK`), as `Admits.nested` requires. -/
theorem trOfK_trExtends {ud : UDecl} {b : SBlock} {aux : List Aux} (h : ud.types.length ≤ b.types.length) :
    TrExtends ud (trOfK ud b aux) := by
  have hz : (ud.types.zip b.types).length = ud.types.length := by simp; omega
  refine ⟨by simp [trOfK]; omega, fun i hi => ?_⟩
  have hi' : i < ((ud.types.zip b.types).map (fun (p : UType × SType) =>
      ({ p.1 with ctors := p.2.ctors.map fun c => (c.name, c.type) } : UType))).length := by simp; omega
  simp only [trOfK]
  rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hi']
  simp

theorem nestedE_trExtends {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {ud : UDecl} {tr : Translated} {b : SBlock}
    {recs : List KRec} {fams : List Fam} (h : nestedE core n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
    TrExtends ud tr := by
  unfold nestedE at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨ud', -, et, -, b', -, u, hg, Ps, -, aux, -, -, -, certs, -, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  split at hg
  · exact trOfK_trExtends ‹_›
  · exact nomatch hg

/-- A block of at least two types eliminates into every universe exactly when its level is never zero, the
kernel's rule for more than one type (`elim_only_at_universe_zero`, inductive.cpp 510-520: `m_is_not_zero` first,
then `m_ind_types.size() > 1`). -/
theorem large_of_two_le {b : SBlock} (h : 2 ≤ b.ntypes) : b.large = b.level.isNeverZero := by
  unfold SBlock.ntypes at h
  unfold SBlock.large
  rcases hb : b.types with _ | ⟨t, _ | ⟨t2, ts⟩⟩
  · rw [hb] at h; simp at h
  · rw [hb] at h; simp at h
  · simp

theorem none_of_shift {α : Type} {f : Nat → Option α} (hf : ∀ {n m : Nat}, n ≤ m → OLe (f n) (f m)) (N : Nat)
    (h : ∀ k, f (k + N) = none) (n : Nat) : f n = none := by
  cases hn : f n with
  | none => rfl
  | some x =>
    have h' := (hf (Nat.le_add_right n N)).le x hn
    rw [h n] at h'
    exact nomatch h'

theorem false_of_shift {P : Nat → Bool} (hP : ∀ {n m : Nat}, n ≤ m → P n = true → P m = true) (N : Nat)
    (h : ∀ k, P (k + N) = false) (n : Nat) : P n = false := by
  cases hn : P n with
  | false => rfl
  | true =>
    have h' := hP (Nat.le_add_right n N) hn
    rw [h n] at h'
    exact nomatch h'

theorem OLe.beq_some {α : Type} {_ : BEq α} {a b : Option α} {x : α} (h : OLe a b) (ha : (a == some x) = true) :
    (b == some x) = true := by
  cases hc : a with
  | none => rw [hc] at ha; exact Bool.noConfusion ha
  | some v => rw [h.le v hc, ← hc]; exact ha

/-- `OLe.beq_some` for the pins' comparison. -/
theorem OLe.pinEq {a b : Option VExpr} {y : VExpr} (h : OLe a b) (ha : pinEq a y = true) : pinEq b y = true := by
  cases hc : a with
  | none => rw [hc] at ha; exact Bool.noConfusion ha
  | some v => rw [h.le v hc, ← hc]; exact ha

theorem recPinG_mono {tr₁ tr₂ : List Name → Expr → Option VExpr} (htr : ∀ Us e, OLe (tr₁ Us e) (tr₂ Us e))
    {b : SBlock} {recs : List KRec} {uv : Nat} {f : VExpr → VExpr} (h : recPinG tr₁ b recs uv f = true) :
    recPinG tr₂ b recs uv f = true := by
  unfold recPinG at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun r hr => ?_⟩
  have h2 := h.2 r hr
  revert h2
  cases (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
  | none => exact id
  | some d =>
    simp only [Bool.and_eq_true, List.all_eq_true]
    rintro ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩
    refine ⟨⟨⟨⟨h4, h5⟩, ((htr _ _).map _).pinEq h6⟩, h7⟩, fun q hq => ?_⟩
    have h9 := h8 q hq
    revert h9
    cases r.rules[q]? with
    | none => exact id
    | some x =>
      obtain ⟨cn, nf, rhs⟩ := x
      simp only [Bool.and_eq_true]
      exact fun h9 => ⟨h9.1, ((htr _ _).map _).pinEq h9.2⟩

theorem coreRecPinB_mono {tr₁ tr₂ : List Name → Expr → Option VExpr} (htr : ∀ Us e, OLe (tr₁ Us e) (tr₂ Us e))
    {base : VEnv} {d : Declaration} {recs : List KRec} (h : coreRecPinB tr₁ base d recs = true) :
    coreRecPinB tr₂ base d recs = true := by
  unfold coreRecPinB at h ⊢
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨⟨⟨h1, h2⟩, (htr _ _).pinEq h3⟩, ?_⟩
      split at h4
      · simp only [Bool.and_eq_true] at h4 ⊢
        exact ⟨h4.1, (htr _ _).pinEq h4.2⟩
      · exact absurd h4 (by simp)
    · exact absurd h (by simp)
  · exact h

theorem KDecl.build_mono {core : Name → Bool} {n m : Nat} (hnm : n ≤ m) (E : List KDecl) (env : VEnv) (rec : List RBlock) (k : KDecl) :
    OLe (k.build core n E env rec) (k.build core m E env rec) := by
  unfold KDecl.build
  split
  · exact buildE_mono hnm _ _ _ _ _ _
  · exact OLe.refl _

theorem recPinB_mono {tr₁ tr₂ : List Name → Expr → Option VExpr} (htr : ∀ Us e, OLe (tr₁ Us e) (tr₂ Us e))
    {tys : List InductiveType} {nps : Nat} {b : SBlock} {recs : List KRec} (h : recPinB tr₁ tys nps b recs = true) :
    recPinB tr₂ tys nps b recs = true := by
  unfold recPinB at h ⊢
  split <;> split at h <;> first | exact recPinG_mono htr h | contradiction

theorem nestedPinB_mono {tk₁ tk₂ : List Name → Expr → Option VExpr} (htk : ∀ Us e, OLe (tk₁ Us e) (tk₂ Us e))
    {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat} (h : nestedPinB tk₁ recs tr b nuser = true) :
    nestedPinB tk₂ recs tr b nuser = true := by
  unfold nestedPinB at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun r hr => ?_⟩
  have h2 := h.2 r hr
  revert h2
  cases (List.range (nestedRecs tr b nuser).length).find?
      (fun d => ((nestedRecs tr b nuser)[d]?.map (·.name)) == some r.name) with
  | none => exact id
  | some d =>
  dsimp only
  cases (nestedRecs tr b nuser)[d]?
  case some o =>
    simp only [Bool.and_eq_true, List.all_eq_true]
    rintro ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h7'⟩, h8⟩
    refine ⟨⟨⟨⟨⟨h4, h5⟩, ((htk _ _).map _).pinEq h6⟩, h7⟩, h7'⟩, fun q hq => ?_⟩
    have h9 := h8 q hq
    revert h9
    cases r.rules[q]? <;> cases o.rules[q]?
    case some.some x y =>
      obtain ⟨cn, nf, rhs⟩ := x
      obtain ⟨cn', rhs'⟩ := y
      simp only [Bool.and_eq_true]
      exact fun h9 => ⟨h9.1, ((htk _ _).map _).pinEq h9.2⟩
    all_goals exact id
  all_goals exact id

theorem trClosed_mono {n m : Nat} (hnm : n ≤ m) (E : List KDecl) (kv : RecView) (env : VEnv) (rec : List RBlock) :
    ∀ Us e, OLe (trClosed n E kv env rec Us e) (trClosed m E kv env rec Us e) :=
  fun _ e => trF_mono hnm [] e

theorem plainPin_mono {core : Name → Bool} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {b : SBlock} {n m : Nat} (hnm : n ≤ m)
    (h : plainPin core n E env rec lps nps tys recs b = true) : plainPin core m E env rec lps nps tys recs b = true :=
  recPinB_mono (trClosed_mono hnm _ _ _ _) h

theorem nestedPin_mono {core : Name → Bool} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock} {nuser n m : Nat} (hnm : n ≤ m)
    (h : nestedPin core n E env rec lps nps tys recs tr b nuser = true) :
    nestedPin core m E env rec lps nps tys recs tr b nuser = true :=
  nestedPinB_mono (trClosed_mono hnm _ _ _ _) h

theorem recPinG_perm {tr : List Name → Expr → Option VExpr} {b : SBlock} {recs recs' : List KRec} {uv : Nat}
    {f : VExpr → VExpr} (h : recs.Perm recs') : recPinG tr b recs uv f = recPinG tr b recs' uv f := by
  unfold recPinG
  simp only [h.length_eq, h.any_eq, h.all_eq]

theorem recPinB_perm {tr : List Name → Expr → Option VExpr} {tys : List InductiveType} {nps : Nat} {b : SBlock}
    {recs recs' : List KRec} (h : recs.Perm recs') : recPinB tr tys nps b recs = recPinB tr tys nps b recs' := by
  unfold recPinB
  split <;> exact recPinG_perm h

theorem nestedPinB_perm {tk : List Name → Expr → Option VExpr} {recs recs' : List KRec} {tr : Translated} {b : SBlock}
    {nuser : Nat} (h : recs.Perm recs') : nestedPinB tk recs tr b nuser = nestedPinB tk recs' tr b nuser := by
  unfold nestedPinB
  simp only [h.length_eq, h.any_eq, h.all_eq]

/-- The view reads the log's stated declarations only, never its kernel recursors. -/
theorem recViewG_decls {core : Name → Bool} {E E' : List KDecl} (rec : List RBlock)
    (h : E.map KDecl.decl = E'.map KDecl.decl) : recViewG core E rec = recViewG core E' rec := by
  have h1 : smallRec E rec = smallRec E' rec := by funext c; simp only [smallRec, h]
  have h2 : isRecK E = isRecK E' := by funext c; simp only [isRecK, h]
  have h3 : hasCoreDecl E = hasCoreDecl E' := by funext c; simp only [hasCoreDecl, h]
  have h4 : coreIota core E = coreIota core E' := by funext c; unfold coreIota; rw [h3]
  have h5 : coreCtorParams core E = coreCtorParams core E' := by funext c; unfold coreCtorParams; rw [h3]
  have h6 : quotInK E = quotInK E' := by simp only [quotInK, h]
  simp only [recViewG, h1, h2, h4, h5, h6]

theorem plainPin_perm {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs recs' : List KRec} {b : SBlock} (h : recs.Perm recs') :
    plainPin core n E env rec lps nps tys recs b = plainPin core n E env rec lps nps tys recs' b := by
  unfold plainPin
  rw [recViewG_decls (E' := E ++ [⟨.inductDecl lps nps tys false, recs'⟩]) _ (by simp only [List.map_append, List.map])]
  exact recPinB_perm h

theorem nestedPin_perm {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs recs' : List KRec} {tr : Translated} {b : SBlock}
    {nuser : Nat} (h : recs.Perm recs') :
    nestedPin core n E env rec lps nps tys recs tr b nuser = nestedPin core n E env rec lps nps tys recs' tr b nuser := by
  unfold nestedPin
  dsimp only
  rw [recViewG_decls (E' := E ++ [⟨.inductDecl lps nps tys false, recs'⟩]) _ (by simp only [List.map_append, List.map])]
  exact nestedPinB_perm h

/-- `plainEnvK` extends the block's environment. -/
theorem plainEnvK_le (tys : List InductiveType) (b : SBlock) (env' : VEnv) : env' ≤ plainEnvK tys b env' := by
  unfold plainEnvK
  split
  · exact .rfl
  · exact addEta_le _ _

/-- A monadic fold whose every step only grows the environment. -/
theorem foldlM_le {α : Type} {f : VEnv → α → Option VEnv} (hf : ∀ e a e', f e a = some e' → e ≤ e') :
    ∀ (l : List α) {e e' : VEnv}, l.foldlM f e = some e' → e ≤ e'
  | [], e, e', h => by
    simp only [List.foldlM_nil] at h
    obtain rfl := Option.some.inj h
    exact .rfl
  | a :: l, e, e', h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e₁, h₁, h₂⟩ := h
    exact (hf _ _ _ h₁).trans (foldlM_le hf l h₂)

theorem piEnvK_le {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (h : piEnvK tys r env = some env') :
    env ≤ env' := by
  unfold piEnvK at h
  refine foldlM_le (fun e j e' hs => ?_) _ h
  split at hs
  · obtain rfl := Option.some.inj hs
    exact .rfl
  · split at hs
    · cases hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨e₁, h₁, h₂⟩ := hs
    refine (addPiProj_le h₁).trans ?_
    split at h₂
    · obtain rfl := Option.some.inj h₂
      exact VEnv.addDefEq_le
    · obtain rfl := Option.some.inj h₂
      exact .rfl

/-- A monadic fold whose every step keeps `P` keeps it. -/
theorem foldlM_inv {α : Type} {P : VEnv → Prop} {f : VEnv → α → Option VEnv} :
    ∀ (l : List α), (∀ a ∈ l, ∀ e e', P e → f e a = some e' → P e') →
      ∀ {e e' : VEnv}, P e → l.foldlM f e = some e' → P e'
  | [], _, e, e', he, h => by
    simp only [List.foldlM_nil] at h
    exact Option.some.inj h ▸ he
  | a :: l, hf, e, e', he, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e₁, h₁, h₂⟩ := h
    exact foldlM_inv l (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (hf a (List.mem_cons.mpr (.inl rfl)) _ _ he h₁) h₂

/-- `piEnvK` is Spec's `Admits.smallProj` per π member, then `Admits.smallEta` where it adds the eta rule: on the
record just added, its π names neither literal names (`.num` names) nor restored ones (its guard). -/
theorem piEnvK_admits {base env envπ : VEnv} {rec : List RBlock} {tys : List InductiveType} {r : RBlock}
    (H : Admits base env (rec ++ [r])) (h : piEnvK tys r env = some envπ) : Admits base envπ (rec ++ [r]) := by
  unfold piEnvK at h
  refine foldlM_inv (P := fun e => Admits base e (rec ++ [r])) _ (fun j hj e e' he hs => ?_) H h
  have hj := List.mem_range.mp hj
  have hr : r ∈ rec ++ [r] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  split at hs
  · exact Option.some.inj hs ▸ he
  rename_i c hc
  split at hs
  · cases hs
  rename_i hfree
  have hrn : ∀ i < c.fields.length, piNames r j i ∉ r.restoredNames := fun i hi hm =>
    hfree (List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, decide_eq_true hm⟩)
  have hsc : r.b.smallCtor? j = some c := (Option.filter_eq_some_iff.mp hc).1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨e₁, h₁, h₂⟩ := hs
  have H₁ : Admits base e₁ (rec ++ [r]) := .smallProj he hr hj hsc (fun _ _ => rfl) hrn h₁
  split at h₂
  · rename_i hη
    obtain rfl := Option.some.inj h₂
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hη
    obtain ⟨⟨-, hnr⟩, hix⟩ := hη
    obtain ⟨e₀, h₀, rfl⟩ := addPiProj_spec h₁
    refine .smallEta H₁ hr hj hsc hnr (List.isEmpty_iff.mp hix) hrn (fun i hi => ?_) (fun i hi => ?_)
    · rw [constants_foldl_addDefEq]
      exact addFold_get h₀ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    · exact defeqs_foldl _ _ _ (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  · exact Option.some.inj h₂ ▸ H₁

theorem BndIntro.functional {env e₁ e₂ : VEnv} (h₁ : BndIntro env e₁) (h₂ : BndIntro env e₂) : e₁ = e₂ := by
  cases h₁ with
  | old ho => cases h₂ with
    | old _ => rfl
    | new hn _ _ _ => simp [hn] at ho
  | new hn hX _ ha => cases h₂ with
    | old ho => simp [hn] at ho
    | new _ hX' _ ha' => rw [hX] at hX'; cases hX'; rw [ha] at ha'; cases ha'; rfl

/-- The slots' environment is a function of the slots: a slot's type is read from the environment, its proof is not
recorded. -/
theorem SlotsIntro.functional {env e₁ e₂ : VEnv} {ks : List Slot} (h₁ : SlotsIntro env ks e₁)
    (h₂ : SlotsIntro env ks e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | nil => cases h₂; rfl
  | old ho _ ih => cases h₂ with
    | old _ h => exact ih h
    | new hn _ _ _ _ _ => simp [hn] at ho
  | new hn hT _ _ ha _ ih => cases h₂ with
    | old ho _ => simp [hn] at ho
    | new _ hT' _ _ ha' h => rw [hT] at hT'; cases hT'; rw [ha] at ha'; cases ha'; exact ih h

/-- The arms are exclusive by their premises (a root present, `_lit`'s template typed,
`_litq`'s), so a literal gets one root and the environment is a function of the log. -/
theorem LitsIntro.functional {env e₁ e₂ : VEnv} {ss : List String} (h₁ : LitsIntro env ss e₁)
    (h₂ : LitsIntro env ss e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | nil => cases h₂; rfl
  | old ho _ ih =>
    cases h₂ with
    | old _ h => exact ih h
    | new hn _ _ _ => exact absurd hn ho
    | newQ hn _ _ _ _ _ _ => exact absurd hn ho
    | newV hn _ _ _ _ _ => exact absurd hn ho
  | new hn hw ha _ ih =>
    cases h₂ with
    | old ho _ => exact absurd hn ho
    | new _ _ ha' h => rw [ha] at ha'; cases ha'; exact ih h
    | newQ _ hw' _ _ _ _ _ => exact absurd hw hw'
    | newV _ hw' _ _ _ _ => exact absurd hw hw'
  | newQ hn hw hB hS hq ha _ ih =>
    cases h₂ with
    | old ho _ => exact absurd hn ho
    | new _ hw' _ _ => exact absurd hw' hw
    | newQ _ _ hB' hS' _ ha' h =>
      obtain rfl := hB.functional hB'; obtain rfl := hS.functional hS'
      rw [ha] at ha'; cases ha'; exact ih h
    | newV _ _ hq' _ _ _ => exact absurd ⟨_, _, hB, hS, hq⟩ hq'
  | newV hn hw hq _ ha _ ih =>
    cases h₂ with
    | old ho _ => exact absurd hn ho
    | new _ hw' _ _ => exact absurd hw' hw
    | newQ _ _ hB' hS' hq' _ _ => exact absurd ⟨_, _, hB', hS', hq'⟩ hq
    | newV _ _ _ _ ha' h => rw [ha] at ha'; cases ha'; exact ih h

theorem LitsEq.functional {env e₁ e₂ : VEnv} {ss : List String} (h₁ : LitsEq env ss e₁)
    (h₂ : LitsEq env ss e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | nil => cases h₂; rfl
  | cons hc _ _ ih => cases h₂ with
    | cons _ _ h => exact ih h
    | consQ hn _ _ _ => rw [hn] at hc; cases hc
  | consQ hn _ _ _ ih => cases h₂ with
    | cons hc _ _ => rw [hn] at hc; cases hc
    | consQ _ _ _ h => exact ih h

/-- The literals a step equates are a function of the log's declarations. -/
theorem litsNew_congr {E₁ E₂ : List KDecl} {d : Declaration} {env env' : VEnv}
    (h : E₁.map KDecl.decl = E₂.map KDecl.decl) : litsNew E₁ d env env' = litsNew E₂ d env env' := by
  unfold litsNew; rw [h]

theorem LitsPre.functional {E₁ E₂ : List KDecl} {d : Declaration} {env e₁ e₂ : VEnv}
    (h : E₂.map KDecl.decl = E₁.map KDecl.decl) (h₁ : LitsPre E₁ d env e₁) (h₂ : LitsPre E₂ d env e₂) :
    e₁ = e₂ := by
  obtain ⟨i₁, hI₁, hE₁⟩ := h₁
  obtain ⟨i₂, hI₂, hE₂⟩ := h₂
  obtain rfl := hI₁.functional hI₂
  rw [litsNew_congr h] at hE₂
  exact hE₁.functional hE₂

theorem BndIntro.le {env env' : VEnv} (h : BndIntro env env') : env ≤ env' := by
  cases h with
  | old _ => exact VEnv.LE.rfl
  | new _ _ _ ha => exact (VEnv.addConst_le ha).trans VEnv.addDefEq_le

theorem SlotsIntro.le {env env' : VEnv} {ks : List Slot} (h : SlotsIntro env ks env') : env ≤ env' := by
  induction h with
  | nil => exact VEnv.LE.rfl
  | old _ _ ih => exact ih
  | new _ _ _ _ ha _ ih => exact (VEnv.addConst_le ha).trans ih

theorem LitsIntro.le {env env' : VEnv} {ss : List String} (h : LitsIntro env ss env') : env ≤ env' := by
  induction h with
  | nil => exact VEnv.LE.rfl
  | old _ _ ih => exact ih
  | new _ _ ha _ ih => exact (VEnv.addConst_le ha).trans ih
  | newQ _ _ hB hS _ ha _ ih => exact hB.le.trans (hS.le.trans ((VEnv.addConst_le ha).trans ih))
  | newV _ _ _ _ ha _ ih => exact (VEnv.addConst_le ha).trans ih

theorem LitsEq.le {env env' : VEnv} {ss : List String} (h : LitsEq env ss env') : env ≤ env' := by
  induction h with
  | nil => exact VEnv.LE.rfl
  | cons _ _ _ ih => exact VEnv.addDefEq_le.trans ih
  | consQ _ _ _ _ ih => exact VEnv.addDefEq_le.trans ih

/-- `LitsEq` adds rules only. -/
theorem LitsEq.constants {env env' : VEnv} {ss : List String} (h : LitsEq env ss env') :
    env'.constants = env.constants := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih
  | consQ _ _ _ _ ih => exact ih

theorem isLitNameG_slot (k : Slot) : IsLitNameG k.name = false := by cases k <;> rfl

theorem isLitNameG_bndName : IsLitNameG bndName = false := rfl

theorem isLitNameG_litNameV (s : String) : IsLitNameG (litNameV s) = false := rfl

/-- Each slot is `Admits.opaque` at some proof of its type (a slot name is not reserved). -/
theorem SlotsIntro.admits {base env env' : VEnv} {rec : List RBlock} {ks : List Slot}
    (h : SlotsIntro env ks env') : Admits base env rec → Admits base env' rec := by
  induction h with
  | nil => exact id
  | old _ _ ih => exact ih
  | @new env env₁ env' k ks T _ _ _ hp hadd _ ih =>
    obtain ⟨p, hp⟩ := hp
    exact fun H => ih (.opaque (ci := { name := k.name, uvars := 0, type := T, value := p }) H hp hadd
      fun h => absurd h (by rw [isLitNameG_slot]; exact Bool.false_ne_true))

/-- The bound is `Admits.def`. -/
theorem BndIntro.admits {base env env' : VEnv} {rec : List RBlock} (h : BndIntro env env') :
    Admits base env rec → Admits base env' rec := by
  cases h with
  | old _ => exact id
  | new _ _ hwf hadd => exact fun H => .def H hwf hadd isLitNameG_bndName

/-- Each introduction is `Admits.opaque`: at `litVal s` (`_lit`), at `litValQ s` after the bound's `Admits.def` and
the slots' `Admits.opaque` (`_litq`), at a closed `String` (`_litv`, not reserved). -/
theorem LitsIntro.admits {base env env' : VEnv} {rec : List RBlock} {ss : List String}
    (h : LitsIntro env ss env') : Admits base env rec → Admits base env' rec := by
  induction h with
  | nil => exact id
  | old _ _ ih => exact ih
  | new _ hwf hadd _ ih => exact fun H => ih (.opaque H hwf hadd fun _ => .inl ⟨_, rfl⟩)
  | newQ _ _ hB hS hwf hadd _ ih =>
    exact fun H => ih (.opaque (hS.admits (hB.admits H)) hwf hadd fun _ => .inr ⟨_, rfl⟩)
  | @newV env env₁ env' s ss _ _ _ hv hadd _ ih =>
    obtain ⟨v, hv⟩ := hv
    exact fun H => ih (.opaque (ci := { name := litNameV s, uvars := 0, type := strTy, value := v }) H hv hadd
      fun h => absurd h (by rw [isLitNameG_litNameV]; exact Bool.false_ne_true))

theorem LitsEq.admits {base env env' : VEnv} {rec : List RBlock} {ss : List String}
    (h : LitsEq env ss env') : Admits base env rec → Admits base env' rec := by
  induction h with
  | nil => exact id
  | cons hc hd _ ih => exact fun H => ih (.litEq H hc hd)
  | consQ _ hc hd _ ih => exact fun H => ih (.litEqQ H hc hd)

theorem LitsPre.le {E : List KDecl} {d : Declaration} {env env' : VEnv} (h : LitsPre E d env env') :
    env ≤ env' := by
  obtain ⟨_, hI, hE⟩ := h
  exact hI.le.trans hE.le

theorem LitsPre.admits {base : VEnv} {E : List KDecl} {d : Declaration} {env env' : VEnv} {rec : List RBlock}
    (h : LitsPre E d env env') : Admits base env rec → Admits base env' rec :=
  fun H => by
    obtain ⟨_, hI, hE⟩ := h
    exact hE.admits (hI.admits H)

theorem litName_ne_litNameV (s t : String) : litName s ≠ litNameV t := by
  intro h; unfold litName litNameV at h; injection h with h1; injection h1 with _ h2
  exact absurd h2 (by decide)

theorem NoNewRoots.addLit {env env₁ : VEnv} {s : String} (hN : NoNewRoots env)
    (ha : env.addConst (litVal s).name (litVal s).toVConstant = some env₁) : NoNewRoots env₁ := by
  intro t
  rw [addConst_constants ha]
  have h1 : (litVal s).name ≠ litNameQ t := litName_ne_litNameQ s t
  have h2 : (litVal s).name ≠ litNameV t := litName_ne_litNameV s t
  exact ⟨by simp only [h1, ↓reduceIte]; exact (hN t).1, by simp only [h2, ↓reduceIte]; exact (hN t).2⟩

/-- Where every `_lit` template types and no new root is a constant, an introduction is `LitsIntroP`'s, and it adds none. -/
theorem LitsIntro.toP {env env' : VEnv} {ss : List String} (h : LitsIntro env ss env') :
    (∀ s, DefWF env (litVal s)) → NoNewRoots env → LitsIntroP env ss env' ∧ NoNewRoots env' := by
  induction h with
  | nil => exact fun _ hN => ⟨.nil, hN⟩
  | @old env _ s _ ho _ ih =>
    intro hW hN
    obtain ⟨h1, h2⟩ := ih hW hN
    refine ⟨.old ?_ h1, h2⟩
    cases hc : env.constants (litName s) with
    | none => exact absurd ⟨hc, (hN s).1, (hN s).2⟩ ho
    | some _ => rfl
  | new hn hw ha _ ih =>
    intro hW hN
    obtain ⟨h1, h2⟩ := ih (fun t => VEnv.HasType.mono (VEnv.addConst_le ha) (hW t)) (hN.addLit ha)
    exact ⟨.new hn.1 hw ha h1, h2⟩
  | newQ _ hw _ _ _ _ _ _ => exact fun hW _ => absurd (hW _) hw
  | newV _ hw _ _ _ _ _ => exact fun hW _ => absurd (hW _) hw

/-- The converse: `LitsIntroP`'s introduction is `LitsIntro`'s where no new root is a constant. -/
theorem LitsIntroP.toLitsIntro {env env' : VEnv} {ss : List String} (h : LitsIntroP env ss env') :
    NoNewRoots env → LitsIntro env ss env' ∧ NoNewRoots env' := by
  induction h with
  | nil => exact fun hN => ⟨.nil, hN⟩
  | old ho _ ih =>
    intro hN
    obtain ⟨h1, h2⟩ := ih hN
    exact ⟨.old (fun hA => by rw [hA.1] at ho; cases ho) h1, h2⟩
  | new hn hw ha _ ih =>
    intro hN
    obtain ⟨h1, h2⟩ := ih (hN.addLit ha)
    exact ⟨.new ⟨hn, (hN _).1, (hN _).2⟩ hw ha h1, h2⟩

/-- Where no new root is a constant, an equation is `LitsEqP`'s (`consQ` needs `_litq s`). -/
theorem LitsEq.toP {env env' : VEnv} {ss : List String} (h : LitsEq env ss env') :
    NoNewRoots env → LitsEqP env ss env' ∧ NoNewRoots env' := by
  induction h with
  | nil => exact fun hN => ⟨.nil, hN⟩
  | cons hc hd _ ih =>
    intro hN
    obtain ⟨h1, h2⟩ := ih hN
    exact ⟨.cons hc hd h1, h2⟩
  | consQ _ hq _ _ _ => intro hN; rw [(hN _).1] at hq; cases hq

theorem LitsEqP.toLitsEq {env env' : VEnv} {ss : List String} (h : LitsEqP env ss env') :
    NoNewRoots env → LitsEq env ss env' ∧ NoNewRoots env' := by
  induction h with
  | nil => exact fun hN => ⟨.nil, hN⟩
  | cons hc hd _ ih =>
    intro hN
    obtain ⟨h1, h2⟩ := ih hN
    exact ⟨.cons hc hd h1, h2⟩

theorem litReadyG_of_noNewRoots {env : VEnv} (hN : NoNewRoots env) (s : String) :
    litReadyG env s = litReady env s := by
  simp only [litReadyG, litReadyQ, (hN s).1, Option.isSome_none, Bool.false_and, Bool.or_false]

theorem litsNew_eq_P {E : List KDecl} {d : Declaration} {envA envB : VEnv} (hA : NoNewRoots envA)
    (hB : NoNewRoots envB) : litsNew E d envA envB = litsNewP E d envA envB := by
  unfold litsNew litsNewP
  simp only [litReadyG_of_noNewRoots hA, litReadyG_of_noNewRoots hB]

/-- A step's literal work is `LitsPreP`'s where every `_lit` template types and no new root is a constant, both ways:
K's derivations in an environment holding the template carry over (`LitsPre.toP_templ` in Templ.lean). -/
theorem LitsPre.toP {E : List KDecl} {d : Declaration} {envP env : VEnv} (hW : ∀ s, DefWF envP (litVal s))
    (hN : NoNewRoots envP) (h : LitsPre E d envP env) : LitsPreP E d envP env ∧ NoNewRoots env := by
  obtain ⟨envI, hI, hE⟩ := h
  obtain ⟨hI', hNI⟩ := hI.toP hW hN
  rw [litsNew_eq_P hN hNI] at hE
  obtain ⟨hE', hN'⟩ := hE.toP hNI
  exact ⟨⟨envI, hI', hE'⟩, hN'⟩

theorem LitsPreP.toLitsPre {E : List KDecl} {d : Declaration} {envP env : VEnv} (hN : NoNewRoots envP)
    (h : LitsPreP E d envP env) : LitsPre E d envP env ∧ NoNewRoots env := by
  obtain ⟨envI, hI, hE⟩ := h
  obtain ⟨hI', hNI⟩ := hI.toLitsIntro hN
  obtain ⟨hE', hN'⟩ := hE.toLitsEq hNI
  rw [← litsNew_eq_P hN hNI] at hE'
  exact ⟨⟨envI, hI', hE'⟩, hN'⟩

/-- Spec_K's judgment forgets to Spec's (row 0): each step is the literals' introductions
(`Admits.opaque`), the declaration's step, and the literals' equations (`Admits.litEq`). -/
theorem AdmitsK.toAdmits {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK base E env rec) : Admits base env rec := by
  induction H with
  | base => exact .base
  | @core E env rec k n _ _ _ _ hNe ih =>
    unfold coreRecK
    split
    · obtain ⟨h1, h2⟩ := hNe ‹_›
      exact .coreRecord ih h1 (recNamedK_false h2)
    · exact ih
  | defn _ _ hd hwf hadd _ hI hn hE ih => exact hE.admits (.def (hI.admits ih) hwf hadd (hd.1 ▸ hn))
  | thm _ hd hwf hadd _ hI hn hE ih => exact hE.admits (.def (hI.admits ih) hwf hadd (hd.1 ▸ hn))
  | opaq _ _ hd hwf hadd _ hI hn hE ih =>
    exact hE.admits (.opaque (hI.admits ih) hwf hadd fun h => by rw [hd.1, hn] at h; cases h)
  | plain _ _ _ hwf hadd _ _ _ _ hI hn hπ hE ih =>
    unfold plainEnvK at hπ
    split at hπ
    · exact hE.admits (piEnvK_admits (.plainNoEta (hI.admits ih) hwf hadd (newNotLit_plainNoEta hadd hn)) hπ)
    · exact hE.admits (piEnvK_admits (.plain (hI.admits ih) hwf hadd (newNotLit_plain hadd hn)) hπ)
  | nested _ hne _ _ hnwf hadd _ _ _ _ _ _ hI hn hπ hE ih =>
    exact hE.admits (piEnvK_admits
      (.nested (hI.admits ih) (nestedE_trExtends hne) hnwf hadd (newNotLit_nested hadd hn)) hπ)
  | quotU _ _ _ _ _ hR hA ih => exact .quot ih hR hA
  | quotAgain _ _ _ ih => exact ih

/-- `AdmitsK.core` on a core entry other than `Nonempty`'s: the record is unchanged. -/
theorem AdmitsK.core_other {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {n : Nat}
    (H : AdmitsK base E env rec) (hc : CoreMatches (defValOf E) (recViewG (coreAt base) E rec) env rec base k.decl)
    (hp : coreRecPinB (trClosed n E (recViewG (coreAt base) E rec) env rec) base k.decl k.recs = true) (hl : coreLogK E k = true)
    (hne : isNonemptyDecl k.decl = false) : AdmitsK base (E ++ [k]) env rec := by
  have h := AdmitsK.core H hc hp hl (fun h => absurd (hne.symm.trans h) Bool.false_ne_true)
  rwa [coreRecK, ite_eq_right (by simp [hne])] at h

/-- `AdmitsK.core` on `Nonempty`'s entry: Core's literal block joins the record. -/
theorem AdmitsK.core_nonempty {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl}
    {n : Nat} (H : AdmitsK base E env rec) (hc : CoreMatches (defValOf E) (recViewG (coreAt base) E rec) env rec base k.decl)
    (hp : coreRecPinB (trClosed n E (recViewG (coreAt base) E rec) env rec) base k.decl k.recs = true) (hl : coreLogK E k = true)
    (hne : isNonemptyDecl k.decl = true) (hNe : Core.NonemptyIn base) (hr : recNamedK rec `Nonempty = false) :
    AdmitsK base (E ++ [k]) env (rec ++ [RBlock.plain Core.nonemptyBlock]) := by
  have h := AdmitsK.core H hc hp hl (fun _ => ⟨hNe, hr⟩)
  rwa [coreRecK, ite_eq_left hne] at h

/-- `AdmitsK.plain` on a declaration with no `is_rec`, where `plainEnvK` adds the block's eta rules (the controls'
form). -/
theorem AdmitsK.plain_nonRec {base : VEnv} {E : List KDecl} {envP env env' envπ envQ : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock}
    (H : AdmitsK base E envP rec)
    (hb : buildE (coreAt base) n E env rec lps nps tys = some b) (hnn : notNested E nps tys = true) (hwf : b.WF env)
    (hadd : b.add env = some env') (hpin : plainPin (coreAt base) n E env rec lps nps tys recs b = true)
    (hlet : LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b tys) (huni : uniformK lps nps tys = true)
    (hst : stagesK E (.inductDecl lps nps tys false) = true) (hrec : isRecTys tys = false)
    (hI : LitsPre E (.inductDecl lps nps tys false) envP env)
    (hn : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false)
    (hπ : piEnvK tys (RBlock.plain b) (b.addEta env') = some envπ)
    (hE : LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ) :
    AdmitsK base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b]) := by
  have hk : plainEnvK tys b env' = b.addEta env' := by rw [plainEnvK, ite_eq_right (by simp [hrec])]
  exact AdmitsK.plain H hb hnn hwf hadd hpin hlet huni hst hI hn (by rw [hk]; exact hπ) hE

/-- `AdmitsK.plain` for a block with the kernel's `is_rec`: no eta rule is added. -/
theorem AdmitsK.plain_rec {base : VEnv} {E : List KDecl} {envP env env' envπ envQ : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock}
    (H : AdmitsK base E envP rec)
    (hb : buildE (coreAt base) n E env rec lps nps tys = some b) (hnn : notNested E nps tys = true) (hwf : b.WF env)
    (hadd : b.add env = some env') (hpin : plainPin (coreAt base) n E env rec lps nps tys recs b = true)
    (hlet : LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b tys) (huni : uniformK lps nps tys = true)
    (hst : stagesK E (.inductDecl lps nps tys false) = true) (hrec : isRecTys tys = true)
    (hI : LitsPre E (.inductDecl lps nps tys false) envP env)
    (hn : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false)
    (hπ : piEnvK tys (RBlock.plain b) env' = some envπ)
    (hE : LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ) :
    AdmitsK base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b]) := by
  have hk : plainEnvK tys b env' = env' := by rw [plainEnvK, ite_eq_left hrec]
  exact AdmitsK.plain H hb hnn hwf hadd hpin hlet huni hst hI hn (by rw [hk]; exact hπ) hE

/-- No environment Spec_K admits over `Core.coreEnv` proves `VExpr.false`. -/
theorem specK_consistent (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false :=
  Core.consistency_nested V H.toAdmits U

/-- Every image of the kernel's `∀ p : Prop, p` is `VExpr.false`, so `specK_consistent` is about that kernel term.
The kernel's `False` constant is `specK_no_false_const`'s. -/
theorem trK_false {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock} {Us : List Name}
    {U : Nat} {x : Name} {bi : BinderInfo} {e' : VExpr}
    (h : TrK look kv env rec Us U [] [] (.forallE x (.sort .zero) (.bvar 0) bi) e') : e' = VExpr.false := by
  cases h with
  | forallE _ _ ht hb =>
    cases ht with
    | sort hu =>
      cases hb with
      | bvar _ => simp only [VLevel.ofLevel] at hu; cases hu; rfl

theorem instTel_length (x : VExpr) : ∀ (As : List VExpr) (k : Nat), (instTel As x k).length = As.length
  | [], _ => rfl
  | _ :: As, k => by simp [instTel, instTel_length x As (k + 1)]

theorem lamTel_inst (x : VExpr) : ∀ (As : List VExpr) (b : VExpr) (k : Nat),
    (Spec.lamTel As b).inst x k = Spec.lamTel (instTel As x k) (b.inst x (k + As.length))
  | [], _, _ => rfl
  | A :: As, b, k => by
    simp only [Spec.lamTel, VExpr.inst, instTel, lamTel_inst x As b (k + 1), List.length_cons]
    rw [show k + 1 + As.length = k + (As.length + 1) by omega]

theorem lamTel_instL (us : List VLevel) : ∀ (As : List VExpr) (b : VExpr),
    (Spec.lamTel As b).instL us = Spec.lamTel (As.map (·.instL us)) (b.instL us)
  | [], _ => rfl
  | A :: As, b => by simp only [Spec.lamTel, VExpr.instL, List.map_cons, lamTel_instL us As b]

theorem appBeta_nil (f : VExpr) : appBeta f [] = f := by cases f <;> rfl

/-- `appBeta` over a lambda telescope substitutes the arguments: its value is the body's at the arguments' values.
No membership premise (the substitution is syntactic; `interp_instN`). -/
theorem interp_appBeta_lamTel {V : Type u} [SetTheory V] (M : CInterp V) (ls : List Nat) :
    ∀ (xs tel : List VExpr) (body : VExpr) (ρ : List V), xs.length = tel.length →
      interp M ls (appBeta (Spec.lamTel tel body) xs) ρ = interp M ls body ((xs.map (interp M ls · ρ)).reverse ++ ρ)
  | [], [], body, ρ, _ => by simp [Spec.lamTel, appBeta_nil]
  | x :: xs, A :: As, body, ρ, h => by
    simp only [Spec.lamTel, appBeta]
    have hl : (xs.map (interp M ls · ρ)).reverse.length = As.length := by simp at h; simp [h]
    rw [lamTel_inst, interp_appBeta_lamTel M ls xs _ _ ρ (by rw [instTel_length]; simpa using h), Nat.zero_add,
      interp_instN M ls body x _ _ ρ hl]
    simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- A projection image's value: the site's body at the structure's levels, read at the parameters' and the major's
values. -/
theorem interp_projImage {V : Type u} [SetTheory V] (M : CInterp V) (ls : List Nat) (st : PSite) (i : Nat)
    (us : List VLevel) (ps : List VExpr) (e : VExpr) (ρ : List V) (hlen : ps.length + 1 = st.tel.length) :
    interp M ls (projImage st i us ps e) ρ =
      interp M (us.map (VLevel.eval ls)) (st.body i) (((ps ++ [e]).map (interp M ls · ρ)).reverse ++ ρ) := by
  unfold projImage PSite.fn
  rw [lamTel_instL, interp_appBeta_lamTel M ls _ _ _ ρ (by simpa using hlen), interp_instL]

theorem interp_closedN_append {V : Type u} [SetTheory V] (M : CInterp V) (ls : List Nat) {e : VExpr}
    {σ : List V} (h : e.ClosedN σ.length) (ρ : List V) : interp M ls e (σ ++ ρ) = interp M ls e σ := by
  have := interp_liftN M ls ρ.length e σ.length σ ρ [] rfl rfl
  rwa [h.liftN_eq (Nat.le_refl _), List.append_nil, List.append_nil] at this

/-- Row 1 at a block site (`siteOf` = `.block b c`, an eta record): in the block's canonical model `M₃` (the one
`Admits.model` extends), the image of field `i` of a major whose value is the constructor value `enc fs` (every
value of the structure is one: `mem_carrier_inv`) is `fs`'s entry `i`, the kernel's projection of that value. The
parameters' values fit the block's telescope (`Ext`) and the fields fit the constructor (`FFit`). Uses `proj_val`
(Soulgem/Model/BlockEta.lean). -/
theorem projImage_val {V : Type u} [SetTheory V] {M : CInterp V} {env env₁ env₂ env₃ : VEnv} {b : SBlock}
    (S : Setting M env env₁ b) (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃) {c : SCtor} (hc : b.etaCtor? = some c) {ls : List Nat}
    {us : List VLevel} (hl : us.length = b.uvars) {pv : List VExpr} (hpl : pv.length = b.nparams) {e : VExpr}
    {ρ : List V} {fs : List V} {i : Nat}
    (hps : Ext M (us.map (VLevel.eval ls)) b.params [] (pv.map (interp (M₃ M b) ls · ρ)))
    (hfit : FFit M (us.map (VLevel.eval ls)) (carrier M (us.map (VLevel.eval ls)) b
      (pv.map (interp (M₃ M b) ls · ρ)).reverse) c.fields (pv.map (interp (M₃ M b) ls · ρ)).reverse fs)
    (he : interp (M₃ M b) ls e ρ = enc (us.map (VLevel.eval ls)) b 0 fs) (hi : i < c.fields.length) :
    interp (M₃ M b) ls (projImage (.block b c) i us pv e) ρ = fs.getD i pt := by
  rw [interp_projImage _ _ _ _ _ _ _ _ (by simp [PSite.tel, hpl, SBlock.nparams])]
  simp only [PSite.body, List.map_append, List.map_cons, List.map_nil, he]
  have hcl := (S.projV_scoped h2 h3 hc hi).1
  rw [interp_closedN_append _ _ (by simpa [hpl] using hcl)]
  exact S.proj_val h2 h3 hc (by simpa using hl) hps hfit hi

/-- Row 1 at a proof site (`needsProof`: a block without an eta constructor, `Iff`, `Nonempty`), where `TrK.proj`
types the image's type as a proposition: the image denotes `pt` in every model, the only element of a
proposition's set (`mem_univ_zero`). A kernel projection of that type is a proof as well and denotes `pt`. The
kernel also accepts data projections at some proof sites (`PSite`'s docstring); `TrK.proj` has no image for them. -/
theorem projImage_proof_val {V : Type u} [SetTheory V] {M : CInterp V} {env : VEnv} (hM : IsModel M env)
    {U : Nat} {Γ : List VExpr} {st : PSite} {i : Nat} {us : List VLevel} {ps : List VExpr} {e A : VExpr}
    (ht : env.HasType U Γ (projImage st i us ps e) A) (hA : env.HasType U Γ A (.sort .zero))
    (ls : List Nat) (ρ : List V) (hρ : Sat M ls Γ ρ) : interp M ls (projImage st i us ps e) ρ = pt :=
  mem_univ_zero (by simpa [interp, VLevel.eval] using (hM.sound hA ls ρ hρ).2) (hM.sound ht ls ρ hρ).2

/-- A block site's constructor is the block's only one, so an eta constructor, if any, is it. -/
theorem siteOfBlock_ctor {S : Name} {r : RBlock} {st : PSite} (h : siteOfBlock S r = some st) :
    ∃ c, st = .block r.b c ∧ ∀ c', r.b.etaCtor? = some c' → c' = c := by
  unfold siteOfBlock at h
  split at h
  · split at h
    · rename_i t ht
      split at h
      · split at h
        · rename_i c hc
          split at h
          · cases h
            refine ⟨c, rfl, fun c' h' => ?_⟩
            simp only [SBlock.etaCtor?, ht, hc] at h'
            split at h'
            · split at h'
              · exact (Option.some.inj h').symm
              · cases h'
            · cases h'
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Every site `siteOf` gives is an eta site, where `projImage_val` gives an image's value, or a proof site, where
`projImage_proof_val` does: no site falls between the two meaning theorems. -/
theorem site_cases {core : Name → Bool} {rec : List RBlock} {S : Name} {st : PSite} (h : siteOf core rec S = some st) :
    st.needsProof = true ∨ ∃ b c, st = .block b c ∧ b.etaCtor? = some c := by
  unfold siteOf at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inl rfl
    · obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c, rfl, hc⟩ := siteOfBlock_ctor hr
      cases he : r.b.etaCtor? with
      | none => exact .inl (by simp [PSite.needsProof, he])
      | some c' => exact .inr ⟨r.b, c, rfl, by rw [he, hc c' he]⟩

/-- The value-level core of `projImage_val_tel`: parameter values `ps` and a major's value `x` that fit the site's
telescope in `M₃` make `x` a constructor value `enc fs`, and the site body of field `i` read at them is `fs`'s entry
(`proj_val`). Stated on values, so a model that agrees with `M₃` on the telescope and the bodies can use it
(`projImage_val_canon`). -/
theorem body_val_tel {V : Type u} [SetTheory V] {M : CInterp V} {env env₁ env₂ env₃ : VEnv} {b : SBlock}
    (S : Setting M env env₁ b) (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃) {c : SCtor} (hc : b.etaCtor? = some c) {L : List Nat}
    (hL : L.length = b.uvars) {ps : List V} {x : V}
    (hws : Ext (M₃ M b) L (PSite.tel (.block b c)) [] (ps ++ [x])) :
    ∃ fs, x = enc L b 0 fs ∧
      ∀ i < c.fields.length, interp (M₃ M b) L (PSite.body (.block b c) i) (ps ++ [x]).reverse = fs.getD i pt := by
  obtain ⟨hnt, -, hcs, hidx, -, -, -⟩ := etaCtor_facts hc
  have hd0 : 0 < b.ntypes := by omega
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hplen : ps.length = b.nparams := by
    have := Ext.length_eq (M₃ M b) L hws
    simp [PSite.tel] at this
    simpa [SBlock.nparams] using this
  have hsp := BlockModel.Ext.split (As := b.params)
    (Bs := [appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars b.nparams 0 b.nparams)]) hws
  rw [List.take_left' (by simpa [SBlock.nparams] using hplen),
    List.drop_left' (by simpa [SBlock.nparams] using hplen)] at hsp
  obtain ⟨hP, hX⟩ := hsp
  have hps : Ext M L b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mpr hP
  have hown := ownLevels_eval (b := b) hL
  have hSv : interp (M₃ M b) L
      (appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars b.nparams 0 b.nparams)) ps.reverse =
      app (carrier M L b ps.reverse 0) (SetTheory.Tower.mkTower []) := by
    rw [interp_appN, interp_vars _ _ hplen (by omega)]
    simp only [interp, hown, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hplen)]
    exact S.type_apps h2 h3 hc hps
  have hxS : x ∈ˢ app (carrier M L b ps.reverse 0) (SetTheory.Tower.mkTower []) := by
    cases hX with
    | cons hx _ => simp only [List.append_nil] at hx; rw [hSv] at hx; exact hx
  have hi0 : SetTheory.Tower.mkTower [] ∈ˢ Is M L b ps.reverse 0 :=
    mkTower_mem_extSet M _ (by rw [hidx]; exact .nil :
      Ext M L (b.types[0]!).indices ps.reverse [])
  obtain ⟨q, c', fs, hq, hfit, -, hxe⟩ := S.mem_carrier_inv hL hps hd0 hi0 hxS
  obtain ⟨rfl, rfl⟩ : q = 0 ∧ c' = c := by
    rw [hcs] at hq
    cases q with
    | zero => simp at hq; exact ⟨rfl, hq.symm⟩
    | succ q => simp at hq
  refine ⟨fs, hxe, fun i hi => ?_⟩
  subst hxe
  exact S.proj_val h2 h3 hc hL hps hfit hi

/-- `projImage_val` from typing alone: when the parameters' and the major's values fit the site's telescope in
`M₃` (as `Sat` gives for typed arguments), the major is a constructor value `enc fs` and every field image denotes
`fs`'s entry (`body_val_tel` at the arguments' values). -/
theorem projImage_val_tel {V : Type u} [SetTheory V] {M : CInterp V} {env env₁ env₂ env₃ : VEnv} {b : SBlock}
    (S : Setting M env env₁ b) (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃) {c : SCtor} (hc : b.etaCtor? = some c) {ls : List Nat}
    {us : List VLevel} (hl : us.length = b.uvars) {pv : List VExpr} (hpl : pv.length = b.nparams) {e : VExpr}
    {ρ : List V}
    (hws : Ext (M₃ M b) (us.map (VLevel.eval ls)) (PSite.tel (.block b c)) []
      ((pv ++ [e]).map (interp (M₃ M b) ls · ρ))) :
    ∃ fs, interp (M₃ M b) ls e ρ = enc (us.map (VLevel.eval ls)) b 0 fs ∧
      ∀ i < c.fields.length, interp (M₃ M b) ls (projImage (.block b c) i us pv e) ρ = fs.getD i pt := by
  have hL : (us.map (VLevel.eval ls)).length = b.uvars := by simpa using hl
  rw [List.map_append, List.map_cons, List.map_nil] at hws
  obtain ⟨fs, hx, hv⟩ := body_val_tel S h2 h3 hc hL hws
  refine ⟨fs, hx, fun i hi => ?_⟩
  rw [interp_projImage _ _ _ _ _ _ _ _ (by simp [PSite.tel, hpl, SBlock.nparams])]
  simp only [PSite.body, List.map_append, List.map_cons, List.map_nil]
  have hcl := (S.projV_scoped h2 h3 hc hi).1
  rw [interp_closedN_append _ _ (by simpa [hpl] using hcl)]
  exact hv i hi

theorem ConstsL.mono {P Q : Name → List VLevel → Prop} (h : ∀ c us, P c us → Q c us) :
    ∀ {e : VExpr}, ConstsL P e → ConstsL Q e
  | .bvar _, _ | .sort _, _ => trivial
  | .const _ _, hp => h _ _ hp
  | .app .., ⟨h1, h2⟩ | .lam .., ⟨h1, h2⟩ | .forallE .., ⟨h1, h2⟩ =>
    ⟨ConstsL.mono h h1, ConstsL.mono h h2⟩

theorem constsL_of_constsIn {Q : Name → Prop} {P : Name → List VLevel → Prop} (h : ∀ c us, Q c → P c us) :
    ∀ {e : VExpr}, ConstsIn Q e → ConstsL P e
  | .bvar _, _ | .sort _, _ => trivial
  | .const _ _, hq => h _ _ hq
  | .app .., ⟨h1, h2⟩ | .lam .., ⟨h1, h2⟩ | .forallE .., ⟨h1, h2⟩ =>
    ⟨constsL_of_constsIn h h1, constsL_of_constsIn h h2⟩

theorem constsL_remap {P : Name → List VLevel → Prop} (g : Nat → Nat) :
    ∀ (e : VExpr) (k : Nat), ConstsL P (remap g e k) ↔ ConstsL P e
  | .bvar i, k => by simp only [remap]; split <;> simp [ConstsL]
  | .sort _, _ | .const _ _, _ => by simp only [remap]
  | .app f a, k | .lam f a, k | .forallE f a, k => by
    simp only [remap, ConstsL, constsL_remap g f, constsL_remap g a]

theorem constsL_liftN {P : Name → List VLevel → Prop} {n : Nat} :
    ∀ {e : VExpr} {k : Nat}, ConstsL P (e.liftN n k) ↔ ConstsL P e
  | .bvar _, _ => by simp [VExpr.liftN, ConstsL]
  | .sort _, _ | .const _ _, _ => by simp only [VExpr.liftN]
  | .app .., _ | .lam .., _ | .forallE .., _ => by simp only [VExpr.liftN, ConstsL, constsL_liftN]

theorem constsL_subst {P : Name → List VLevel → Prop} {f : Nat → VExpr} (hf : ∀ i, ConstsL P (f i)) :
    ∀ {e : VExpr} {k : Nat}, ConstsL P e → ConstsL P (Spec.subst f e k)
  | .bvar i, k, _ => by
    simp only [Spec.subst]; split
    · trivial
    · exact constsL_liftN.mpr (hf _)
  | .sort _, _, _ => trivial
  | .const _ _, _, h => h
  | .app .., _, ⟨h1, h2⟩ | .lam .., _, ⟨h1, h2⟩ | .forallE .., _, ⟨h1, h2⟩ =>
    ⟨constsL_subst hf h1, constsL_subst hf h2⟩

theorem constsL_appN {P : Name → List VLevel → Prop} : ∀ (f : VExpr) (as : List VExpr),
    ConstsL P (appN f as) ↔ ConstsL P f ∧ ∀ a ∈ as, ConstsL P a
  | f, [] => by simp [appN]
  | f, a :: as => by
    have := constsL_appN (P := P) (.app f a) as
    simp only [appN, List.foldl] at this ⊢
    rw [this]; simp only [ConstsL, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · intro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem constsL_lamTel {P : Name → List VLevel → Prop} : ∀ (As : List VExpr) (b : VExpr),
    ConstsL P (Spec.lamTel As b) ↔ (∀ A ∈ As, ConstsL P A) ∧ ConstsL P b
  | [], b => by simp [Spec.lamTel]
  | A :: As, b => by
    simp only [Spec.lamTel, ConstsL, constsL_lamTel As b, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem constsL_consumeAnn {P : Name → List VLevel → Prop} (e : VExpr) (h : ConstsL P e) :
    ConstsL P (consumeAnn e) := by
  unfold consumeAnn
  split
  · exact constsL_consumeAnn _ h.1.2
  · exact constsL_consumeAnn _ h.1.2
  · exact constsL_consumeAnn _ h.2
  · exact constsL_consumeAnn _ h.2
  · exact h

/-- Two interpretations give a term one value at `ls` when they agree on its constants at the level lists the term
applies them at. -/
theorem interp_congrL {V : Type u} [SetTheory V] {M M' : CInterp V} {ls : List Nat} :
    ∀ {e : VExpr}, ConstsL (fun c us => M c (us.map (VLevel.eval ls)) = M' c (us.map (VLevel.eval ls))) e →
      ∀ ρ, interp M ls e ρ = interp M' ls e ρ
  | .bvar _, _, _ | .sort _, _, _ => rfl
  | .const _ _, h, _ => by simp only [interp]; exact h
  | .app .., h, ρ => by simp only [interp, interp_congrL h.1, interp_congrL h.2]
  | .lam .., h, ρ => by simp only [interp, interp_congrL h.1, interp_congrL h.2]
  | .forallE .., h, ρ => by simp only [interp, interp_congrL h.1, interp_congrL h.2]

theorem Ext.congrL {V : Type u} [SetTheory V] {M M' : CInterp V} {ls : List Nat} :
    ∀ {As : List VExpr} {ρ xs : List V},
    (∀ A ∈ As, ConstsL (fun c us => M c (us.map (VLevel.eval ls)) = M' c (us.map (VLevel.eval ls))) A) →
    (Ext M ls As ρ xs ↔ Ext M' ls As ρ xs)
  | [], ρ, xs, _ => by simp [Ext_nil_iff]
  | A :: As, ρ, xs, h => by
    simp only [Ext_cons_iff]
    rw [interp_congrL (h A (.head _))]
    constructor
    · intro ⟨x, xs', e, hx, hxs⟩
      exact ⟨x, xs', e, hx, (Ext.congrL fun B hB => h B (.tail _ hB)).mp hxs⟩
    · intro ⟨x, xs', e, hx, hxs⟩
      exact ⟨x, xs', e, hx, (Ext.congrL fun B hB => h B (.tail _ hB)).mpr hxs⟩

/-- `projV` names only `SiteConst` constants (the recursion of `projV_scoped'`, with levels kept). -/
theorem projV_constsL {V : Type u} [SetTheory V] {MJ : CInterp V} {envJ envJ₁ : VEnv} {b : SBlock}
    {t : SType} {c : SCtor} (S : Setting MJ envJ envJ₁ b) (ht : b.types = [t]) (hct : t.ctors = [c])
    (hc : b.etaCtor? = some c) (i : Nat) :
    ∀ {d : Nat}, i < c.fields.length → ConstsL (SiteConst envJ b) (b.projV c (d + 1) (var (d + 1) d) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro d hi
  obtain ⟨-, -, -, -, -, -, hlg⟩ := etaCtor_facts hc
  have hfs : ∀ a < c.fields.length, ConstsL (SiteConst envJ b) (c.fields[a]!).ty := fun a ha => by
    have e : c.fields[a]! = c.fields[a] := by simp [ha]
    refine constsL_of_constsIn (fun _ _ h => .inl h) (fields_consts S ht hct hc _ (List.mem_map.mpr ⟨_, ?_, rfl⟩))
    rw [e]; exact List.getElem_mem ha
  have hS : ∀ d, ConstsL (SiteConst envJ b)
      (appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)) := fun d =>
    (constsL_appN _ _).mpr ⟨.inr (.inr ⟨rfl, rfl⟩), fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; trivial⟩
  have hR : ∀ us, ConstsL (SiteConst envJ b) (.const (b.recName 0) us) := fun _ => .inr (.inl rfl)
  have hEF : ∀ d, ∀ A ∈ b.etaFields c d, ConstsL (SiteConst envJ b) A := by
    intro d A hA
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
    exact constsL_consumeAnn _ ((constsL_remap _ _ 0).mpr (hfs a (List.mem_range.mp ha)))
  let nf := c.fields.length
  let ty := (c.fields[i]!).ty
  let g : Nat → VExpr := fun j => if h : j < i then
      have : i - 1 - j < i := by omega
      b.projV c (d + 1 + 1) (var (d + 1 + 1) (d + 1)) (i - 1 - j)
    else var (d + 1 + 1) (b.nparams - 1 - (j - i))
  let F := if !c.fieldDep i then b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty
    else if b.level.isNeverZero && !c.substField i then
      b.etaFieldTy c (d + 1 + 1) (var (d + 1 + 1) (d + 1)) i
    else subst g ty
  have hproj : b.projV c (d + 1) (var (d + 1) d) i =
      appN (.const (b.recName 0) ((c.fields[i]!).sort :: ownLevels b.uvars))
        (vars (d + 1) 0 b.nparams ++ [.lam (appN (.const (b.types[0]!).name (ownLevels b.uvars))
          (vars (d + 1) 0 b.nparams)) F, Spec.lamTel (b.etaFields c (d + 1))
              (var (d + 1 + nf) (d + 1 + i)),
          var (d + 1) d]) := by
    rw [SBlock.projV]; simp only [hlg, ite_true, Bool.true_and]; rfl
  have hF : ConstsL (SiteConst envJ b) F := by
    by_cases hdep : c.fieldDep i
    · by_cases heta : (b.level.isNeverZero && !c.substField i) = true
      · have e : F = b.etaFieldTy c (d + 1 + 1) (var (d + 1 + 1) (d + 1)) i := by
          simp only [F, hdep, heta]; rfl
        rw [e]
        unfold SBlock.etaFieldTy
        refine (constsL_appN _ _).mpr ⟨hR _, fun a ha => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with ha | rfl | rfl | rfl
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; trivial
        · exact ⟨hS _, trivial⟩
        · exact (constsL_lamTel _ _).mpr ⟨hEF _, (constsL_remap _ _ 0).mpr (hfs i hi)⟩
        · trivial
      · have e : F = subst g ty := by
          simp only [F, hdep, heta]; rfl
        rw [e]
        refine constsL_subst (fun j => ?_) (hfs i hi)
        by_cases hji : j < i
        · simp only [g, dite_eq_left hji]; exact ih (i - 1 - j) (by omega) (by omega)
        · simp only [g, dite_eq_right hji]; trivial
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have e : F = b.place' (b.nparams + i) (d + 1) (d + 1 + 1) ty := by
        simp only [F, hnd]; rfl
      rw [e]
      exact (constsL_remap _ _ 0).mpr (hfs i hi)
  rw [hproj]
  refine (constsL_appN _ _).mpr ⟨hR _, fun a ha => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with ha | rfl | rfl | rfl
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; trivial
  · exact ⟨hS _, hF⟩
  · exact (constsL_lamTel _ _).mpr ⟨hEF _, trivial⟩
  · trivial

/-- A member of a Pi telescope's set is the function its applications give (`clam_app_eta`, binder by binder). -/
theorem eq_lamTel_of_apps {V : Type u} [SetTheory V] {M : CInterp V} {ls : List Nat} {R : VExpr}
    {body : List V → V} : ∀ {As : List VExpr} {ρ : List V} {f : V},
    f ∈ˢ interp M ls (Spec.forallTel As R) ρ →
    (∀ xs, Ext M ls As ρ xs → xs.foldl app f = body (xs.reverse ++ ρ)) → f = Soulgem.lamTel M ls As body ρ
  | [], ρ, f, _, h => by simpa [Soulgem.lamTel] using h [] .nil
  | A :: As, ρ, f, hf, h => by
    simp only [Spec.forallTel, interp] at hf
    simp only [Soulgem.lamTel]
    rw [← clam_app_eta hf]
    exact clam_congr fun x hx => eq_lamTel_of_apps (app_mem_cpi hf hx) fun xs hxs => by
      have := h (x :: xs) (.cons hx hxs)
      simpa using this

/-- At a plain eta block, a model of the whole environment carrying the block's `CanonR` gives the structure the
value `M₃` gives it, at every level list of the block's length: both are functions over the parameters, equal at
every fitting parameter list (`CanonR.slots`, `type_apps`). -/
theorem canon_type_eq {V : Type u} [SetTheory V] {M MJ : CInterp V} {env envJ envJ₁ e₂ e₃ : VEnv} {b : SBlock}
    {t : SType} {c : SCtor} (hM : IsModel M env) (hC : CanonR M env (RBlock.plain b) MJ envJ envJ₁)
    (htc : env.constants t.name = some ⟨b.uvars, t.type⟩)
    (h2 : addFold envJ₁ (ctorConsts b) = some e₂) (h3 : addFold e₂ (recConsts b) = some e₃)
    (ht : b.types = [t]) (hc : b.etaCtor? = some c) {L : List Nat} (hL : L.length = b.uvars) :
    M t.name L = M₃ MJ b t.name L := by
  have S : Setting MJ envJ envJ₁ b := hC.setting
  obtain ⟨hnt, -, -, hidx, -, -, -⟩ := etaCtor_facts hc
  have hd0 : 0 < b.ntypes := by omega
  have h0 : b.types[0]! = t := by simp [ht]
  have h0' : b.types[0]'hd0 = t := by simp [ht]
  have hpar : ∀ qs, Ext M L b.params [] qs →
      qs.foldl app (M t.name L) = app (carrier MJ L b qs.reverse 0) (SetTheory.Tower.mkTower []) := by
    intro qs hq
    have hql : qs.length = b.nparams := Ext.length_eq M L hq
    have hqJ : Ext MJ L b.params [] qs := (Ext.congrM (fun k h => hC.agree k h) S.params_consts').mp hq
    obtain ⟨k, hk', -, -, -, hread⟩ := hC.slots 0 (by simpa [RBlock.plain] using hd0)
    simp only [RBlock.slotKey, RBlock.plain, ht, ite_eq_left hd0, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq] at hk'
    subst hk'
    have := hread L qs hL hqJ
    rw [interp_sApp hL _ hql] at this
    rw [this, ← S.type_apps h2 h3 hc hqJ,
      BlockModel.Setting.hag₃₁ (M := MJ) (b := b) h2 h3 _ (S.type_dom hd0)]
    rfl
  have hmem : M t.name L ∈ˢ interp M L (Spec.forallTel b.params (.sort b.level)) [] := by
    obtain ⟨u, hd⟩ := S.types_defeq 0 hd0
    have e := (hM.sound (hd.mono hC.le) L [] trivial).1
    have hc' : M t.name L ∈ˢ interp M L t.type [] := hM.const htc L hL []
    rw [h0'] at e
    rw [e, show t.indices = [] by rw [← h0]; exact hidx, List.append_nil] at hc'
    exact hc'
  have h1 : M t.name L = Soulgem.lamTel M L b.params
      (fun ρp => app (carrier MJ L b ρp 0) (SetTheory.Tower.mkTower [])) [] :=
    eq_lamTel_of_apps hmem fun xs hxs => by rw [hpar xs hxs]; simp
  have e3 := BlockModel.Setting.hag₃₁ (M := MJ) (b := b) h2 h3 _ (S.type_dom hd0)
  rw [h0] at e3
  rw [h1, e3, show t.name = (b.types[0]'hd0).name by rw [h0']]
  unfold BlockModel.Setting.Mc
  rw [M₁_type S.nodup hd0 L]
  unfold former
  rw [lamTel_congrM' (fun k h => (hC.agree k h).symm) S.params_consts']
  simp only [hidx, Soulgem.lamTel, nidx, List.length_nil, List.take_zero, List.reverse_nil]

/-- Every record without auxiliary types in an admitted log is a plain step's: `AdmitsK.nested` requires
auxiliary types. -/
theorem AdmitsK.plain_of_aux {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK base E env rec) : ∀ r ∈ rec, r.tr.aux = [] → r = RBlock.plain r.b := by
  induction H with
  | base => intro r hr; cases hr
  | core _ _ _ _ _ ih =>
    unfold coreRecK
    split
    · intro r hr ha
      rcases List.mem_append.mp hr with hr | hr
      · exact ih r hr ha
      · obtain rfl := List.mem_singleton.mp hr; rfl
    · exact ih
  | defn _ _ _ _ _ _ _ _ _ ih => exact ih
  | thm _ _ _ _ _ _ _ _ ih => exact ih
  | opaq _ _ _ _ _ _ _ _ _ ih => exact ih
  | plain _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro r hr ha
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr ha
    · obtain rfl := List.mem_singleton.mp hr; rfl
  | nested _ _ hax _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro r hr ha
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr ha
    · rw [List.mem_singleton.mp hr] at ha; exact absurd ha hax
  | quotU _ _ _ _ _ _ _ ih => exact ih
  | quotAgain _ _ _ ih => exact ih

theorem siteOfBlock_aux {S : Name} {r : RBlock} {st : PSite} (h : siteOfBlock S r = some st) :
    r.tr.aux = [] := by
  unfold siteOfBlock at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact hc.1.2
  · cases h

/-- A block site of an admitted log is a plain step's record. -/
theorem siteOf_block_plain {core : Name → Bool} {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK base E env rec) {S : Name} {b : SBlock} {c : SCtor} (h : siteOf core rec S = some (.block b c)) :
    RBlock.plain b ∈ rec := by
  unfold siteOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨r, hr, hs⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c', he, -⟩ := siteOfBlock_ctor hs
      cases he
      have := H.plain_of_aux r hr (siteOfBlock_aux hs)
      rw [this] at hr
      exact hr

/-- Row 1 at a block site, in a model of the whole environment carrying the block's `CanonR`: the major is a
constructor value `enc fs` and the image of field `i` is `fs`'s entry. -/
theorem projImage_val_canon {V : Type u} [SetTheory V] {base env : VEnv} {rec : List RBlock}
    {M MJ : CInterp V} {envJ envJ₁ : VEnv} (H : Admits base env rec) (hM : IsModel M env) {b : SBlock}
    (hb : RBlock.plain b ∈ rec) (hC : CanonR M env (RBlock.plain b) MJ envJ envJ₁) {c : SCtor}
    (hc : b.etaCtor? = some c) {ls : List Nat} {us : List VLevel} (hl : us.length = b.uvars)
    {pv : List VExpr} (hpl : pv.length = b.nparams) {e : VExpr} {ρ : List V}
    (hws : Ext M (us.map (VLevel.eval ls)) (PSite.tel (.block b c)) [] ((pv ++ [e]).map (interp M ls · ρ))) :
    ∃ fs, interp M ls e ρ = enc (us.map (VLevel.eval ls)) b 0 fs ∧
      ∀ i < c.fields.length, interp M ls (projImage (.block b c) i us pv e) ρ = fs.getD i pt := by
  have S : Setting MJ envJ envJ₁ b := hC.setting
  obtain ⟨t, ht, -, -, hct, -⟩ := etaCtor_spec hc
  obtain ⟨hnt, -, -, -, -, -, hlg⟩ := etaCtor_facts hc
  have hd0 : 0 < b.ntypes := by omega
  obtain ⟨e₂, e₃, h2, h3, -, hrec⟩ := hC.recs rfl hd0 hlg
  have hL : (us.map (VLevel.eval ls)).length = b.uvars := by simpa using hl
  have htc := plain_type_const H hb (by simp [ht] : t ∈ b.types)
  have hagr : ∀ k vs, SiteConst envJ b k vs → M k (vs.map (VLevel.eval (us.map (VLevel.eval ls)))) =
      M₃ MJ b k (vs.map (VLevel.eval (us.map (VLevel.eval ls)))) := by
    rintro k vs (hk | rfl | ⟨rfl, rfl⟩)
    · exact congrFun ((hC.agree k hk).trans ((S.agree hk).symm.trans
        (BlockModel.Setting.hag₃₁ h2 h3 k (Dom.mono S.le₁ hk)).symm)) _
    · exact congrFun hrec _
    · rw [ownLevels_eval (b := b) hL, show b.types[0]! = t by simp [ht]]
      exact canon_type_eq hM hC htc h2 h3 ht hc hL
  have htel : ∀ A ∈ PSite.tel (.block b c), ConstsL (SiteConst envJ b) A := by
    intro A hA
    simp only [PSite.tel, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact constsL_of_constsIn (fun _ _ h => .inl h) (S.params_consts' A hA)
    · exact (constsL_appN _ _).mpr ⟨.inr (.inr ⟨rfl, rfl⟩), fun a ha => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; trivial⟩
  rw [List.map_append, List.map_cons, List.map_nil] at hws
  have hws' := (Ext.congrL fun A hA => (htel A hA).mono hagr).mp hws
  obtain ⟨fs, hx, hv⟩ := body_val_tel S h2 h3 hc hL hws'
  refine ⟨fs, hx, fun i hi => ?_⟩
  rw [interp_projImage _ _ _ _ _ _ _ _ (by simp [PSite.tel, hpl, SBlock.nparams])]
  simp only [PSite.body, List.map_append, List.map_cons, List.map_nil]
  have hcl := (S.projV_scoped h2 h3 hc hi).1
  rw [interp_closedN_append _ _ (by simpa [hpl] using hcl),
    interp_congrL ((projV_constsL S ht hct hc i hi).mono hagr)]
  exact hv i hi

/-- Row 1 at every block site of an admitted log, in every model of its environment that carries `RecInv` (the
model `Admits.model` builds does, so `specK_consistent`'s model is one). -/
theorem projImage_val_final {core : Name → Bool} {V : Type u} [SetTheory V] {base : VEnv} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} {M : CInterp V} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
    (H : AdmitsK base E env rec) (hM : IsModel M env) (I : RecInv M env rec MJf envJf envJ₁f)
    {S : Name} {b : SBlock} {c : SCtor} (hs : siteOf core rec S = some (.block b c)) (hc : b.etaCtor? = some c)
    {ls : List Nat} {us : List VLevel} (hl : us.length = b.uvars) {pv : List VExpr}
    (hpl : pv.length = b.nparams) {e : VExpr} {ρ : List V}
    (hws : Ext M (us.map (VLevel.eval ls)) (PSite.tel (.block b c)) [] ((pv ++ [e]).map (interp M ls · ρ))) :
    ∃ fs, interp M ls e ρ = enc (us.map (VLevel.eval ls)) b 0 fs ∧
      ∀ i < c.fields.length, interp M ls (projImage (.block b c) i us pv e) ρ = fs.getD i pt :=
  have hb := siteOf_block_plain H hs
  projImage_val_canon H.toAdmits hM hb (I.canon _ hb) hc hl hpl hws

/-- Every log Spec_K admits over `Core.coreEnv` has a model of its environment carrying `RecInv` (`Admits.model`
from the core model), so `projImage_val_final`'s model hypotheses are met. -/
theorem specK_model (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) :
    ∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f :=
  let ⟨M, MJf, envJf, envJ₁f, hM, _, I, _, _, _⟩ :=
    Admits.model_core (V := V) H.toAdmits
  ⟨M, MJf, envJf, envJ₁f, hM, I⟩

/-- The eta rule (`etaRule`, one of the rules `addEta` adds) for a block site is stated over the site's telescope and
reads each field with the site's body: `x ≡ mk params (body 0) … (body (n-1))` under `PSite.tel`, where
`PSite.body (.block b c) j` is the term `projImage` substitutes into. So the projections Spec_K translates to are the
ones its structure eta is stated with. -/
theorem projFn_etaRule {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c) :
    ∃ r, b.etaRule = some r ∧ r.lhs = Spec.lamTel (PSite.tel (.block b c)) (var (b.nparams + 1) b.nparams) ∧
      r.rhs = Spec.lamTel (PSite.tel (.block b c)) (appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + 1) 0 b.nparams ++
          (List.range c.fields.length).map fun j => PSite.body (.block b c) j)) := by
  unfold SBlock.etaRule
  rw [hc]
  exact ⟨_, rfl, rfl, rfl⟩

/-- One kernel declaration over one prefix and environment has at most one canonical record, at any two fuels
(7.R: the record is a function). -/
theorem plain_record_unique {core : Name → Bool} {E : List KDecl} {env : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {rec : List RBlock} {b₁ b₂ : SBlock} {n₁ n₂ : Nat} (h₁ : buildE core n₁ E env rec lps nps tys = some b₁)
    (h₂ : buildE core n₂ E env rec lps nps tys = some b₂) : b₁ = b₂ :=
  buildE_eq h₁ h₂

/-- Two `buildK` records of one declaration over one
prefix and environment, each added, give equal `large` (hence the recursor's universe count and elimination
strength), one environment after `addEta`, and one canonical model of the block. The proof is
`plain_record_unique` (the records are equal). -/
theorem blockModel_agree {core : Name → Bool} (V : Type u) [SetTheory V] {E : List KDecl} {env env₁ env₂ : VEnv} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {rec : List RBlock} {b₁ b₂ : SBlock} {n₁ n₂ : Nat} (M : CInterp V)
    (h₁ : buildE core n₁ E env rec lps nps tys = some b₁)
    (h₂ : buildE core n₂ E env rec lps nps tys = some b₂)
    (a₁ : b₁.add env = some env₁) (a₂ : b₂.add env = some env₂) :
    b₁.large = b₂.large ∧ b₁.addEta env₁ = b₂.addEta env₂ ∧ BlockModel.M₃ M b₁ = BlockModel.M₃ M b₂ := by
  obtain rfl := plain_record_unique h₁ h₂
  rw [a₁, Option.some.injEq] at a₂
  subst a₂
  exact ⟨rfl, rfl, rfl⟩

/-- `siteOfAll` extends `siteOf`: every step-1 site is kept, so a member site is never a step-1 site. -/
theorem siteOfAll_of_siteOf {core : Name → Bool} {rec : List RBlock} {S : Name} {st : PSite} (h : siteOf core rec S = some st) :
    siteOfAll core rec S = some (.inl st) := by
  simp [siteOfAll, h]

theorem siteOfAll_none_of_piSiteOf {core : Name → Bool} {rec : List RBlock} {S : Name} {s : MSite}
    (h : piSiteOf core rec S = some s) : siteOfAll core rec S = none := by
  unfold piSiteOf at h
  split at h
  · cases h
  · next hn => exact Option.not_isSome_iff_eq_none.mp hn

/-- A π site is never a step-1 or member site (`piSiteOf` asks `siteOfAll` for none). -/
theorem piSiteOf_none_of_siteOfAll {core : Name → Bool} {rec : List RBlock} {S : Name} {x : PSite ⊕ MSite}
    (h : siteOfAll core rec S = some x) : piSiteOf core rec S = none := by
  simp [piSiteOf, h]

/-- Every case of `TrK` fixes the image by the term, the inputs and its subterms' images: `let` and literals by
the image of what they unfold to, `proj` by the major's image, the major's inferred kernel type (`inferK`, `whnfK`,
functions of `look`, `env`, `rec` and `Γk`, at any fuel: `inferK_eq`, `whnfK_eq`), that type's image, and the site
`siteOf core rec S`. Typing premises and
the Spec context `Γ` do not enter the image. -/
theorem trK_functional {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U₁ : Nat} {Γk : List Expr} {Γ₁ : List VExpr} {t : Expr} {t₁ : VExpr}
    (h₁ : TrK look kv env rec Us U₁ Γk Γ₁ t t₁) :
    ∀ {U₂ : Nat} {Γ₂ : List VExpr} {t₂ : VExpr}, TrK look kv env rec Us U₂ Γk Γ₂ t t₂ → t₁ = t₂ := by
  induction h₁ with
  | bvar => intro _ _ _ h₂; cases h₂; rfl
  | sort h => intro _ _ _ h₂; cases h₂ with | sort h' => rw [h] at h'; cases h'; rfl
  | const _ h _ => intro _ _ _ h₂; cases h₂ with | const _ h' _ => rw [h] at h'; cases h'; rfl
  | app _ _ _ _ ihf iha => intro _ _ _ h₂; cases h₂ with | app _ _ hf ha => rw [ihf hf, iha ha]
  | lam _ _ _ iht ihb => intro _ _ _ h₂; cases h₂ with | lam _ ht hb => rw [iht ht, ihb hb]
  | forallE _ _ _ _ iht ihb => intro _ _ _ h₂; cases h₂ with | forallE _ _ ht hb => rw [iht ht, ihb hb]
  | letE _ _ _ _ _ _ _ ihb => intro _ _ _ h₂; cases h₂ with | letE _ _ _ _ hb => exact ihb hb
  | litNat _ => intro _ _ _ h₂; cases h₂ with | litNat _ => rfl
  | litStr h => intro _ _ _ h₂; cases h₂ with
    | litStr _ => rfl
    | litStrQ hn _ => rw [hn] at h; cases h
    | litStrV hn _ _ => rw [hn] at h; cases h
  | litStrQ hn h => intro _ _ _ h₂; cases h₂ with
    | litStr h' => rw [hn] at h'; cases h'
    | litStrQ _ _ => rfl
    | litStrV _ hq _ => rw [hq] at h; cases h
  | litStrV hn hq _ => intro _ _ _ h₂; cases h₂ with
    | litStr h' => rw [hn] at h'; cases h'
    | litStrQ _ h' => rw [hq] at h'; cases h'
    | litStrV _ _ _ => rfl
  | mdata _ ih => intro _ _ _ h₂; cases h₂ with | mdata h => exact ih h
  | proj _ hinf hw _ hsp hst _ _ _ _ _ _ ihe ihT =>
    intro _ _ _ h₂
    cases h₂ with
    | proj he' hinf' hw' hT' hsp' hst' _ _ _ _ _ _ =>
      obtain rfl := inferK_eq hinf hinf'
      obtain rfl := whnfK_eq hw hw'
      obtain rfl := ihT hT'
      rw [hsp, Prod.mk.injEq, VExpr.const.injEq] at hsp'
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hsp'
      rw [hst, Option.some.injEq] at hst'; subst hst'
      rw [ihe he']
    | projM _ _ _ _ _ hsa' _ _ _ _ _ _ => rw [siteOfAll_of_siteOf hst] at hsa'; cases hsa'
    | projPi _ _ _ _ _ hps' _ _ _ _ _ =>
      rw [piSiteOf_none_of_siteOfAll (siteOfAll_of_siteOf hst)] at hps'; cases hps'
  | projM _ hinf hw _ hsp hsa _ _ _ _ _ _ ihe ihT =>
    intro _ _ _ h₂
    cases h₂ with
    | proj _ _ _ _ _ hst' _ _ _ _ _ _ => rw [siteOfAll_of_siteOf hst'] at hsa; cases hsa
    | projM he' hinf' hw' hT' hsp' hsa' _ _ _ _ _ _ =>
      obtain rfl := inferK_eq hinf hinf'
      obtain rfl := whnfK_eq hw hw'
      obtain rfl := ihT hT'
      rw [hsp, Prod.mk.injEq, VExpr.const.injEq] at hsp'
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hsp'
      rw [hsa, Option.some.injEq, Sum.inr.injEq] at hsa'; subst hsa'
      rw [ihe he']
    | projPi _ _ _ _ _ hps' _ _ _ _ _ => rw [piSiteOf_none_of_siteOfAll hsa] at hps'; cases hps'
  | projPi _ hinf hw _ hsp hps _ _ _ _ _ ihe ihT =>
    intro _ _ _ h₂
    cases h₂ with
    | proj _ _ _ _ _ hst' _ _ _ _ _ _ =>
      rw [piSiteOf_none_of_siteOfAll (siteOfAll_of_siteOf hst')] at hps; cases hps
    | projM _ _ _ _ _ hsa' _ _ _ _ _ _ => rw [piSiteOf_none_of_siteOfAll hsa'] at hps; cases hps
    | projPi he' hinf' hw' hT' hsp' hps' _ _ _ _ _ =>
      obtain rfl := inferK_eq hinf hinf'
      obtain rfl := whnfK_eq hw hw'
      obtain rfl := ihT hT'
      rw [hsp, Prod.mk.injEq, VExpr.const.injEq] at hsp'
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hsp'
      rw [hps, Option.some.injEq] at hps'; subst hps'
      rw [ihe he']

theorem natB_lt {n : Nat} (h : n < natUnaryBelow) : natB n = Nat.repeat natSuccV n natZeroV := by
  unfold natB; cases n with
  | zero => rfl
  | succ k => simp only [natBGo, ite_eq_left h]

theorem natB_succ_lt {k : Nat} (h : k + 1 < natUnaryBelow) : natB (k + 1) = natSuccV (natB k) := by
  rw [natB_lt h, natB_lt (by omega)]; rfl

theorem natBGo_fuel : ∀ (f g n : Nat), n ≤ f → n ≤ g → natBGo f n = natBGo g n
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, n, hf, _ => by
    obtain rfl : n = 0 := by omega
    simp only [natBGo, ite_eq_left (show (0 : Nat) < natUnaryBelow by decide)]; rfl
  | f + 1, 0, n, _, hg => by
    obtain rfl : n = 0 := by omega
    simp only [natBGo, ite_eq_left (show (0 : Nat) < natUnaryBelow by decide)]; rfl
  | f + 1, g + 1, n, hf, hg => by
    simp only [natBGo]
    by_cases h : n < natUnaryBelow
    · simp only [ite_eq_left h]
    · have hn : n / 2 ≤ f := by unfold natUnaryBelow at h; omega
      have hn' : n / 2 ≤ g := by unfold natUnaryBelow at h; omega
      simp only [ite_eq_right h, natBGo_fuel f g (n / 2) hn hn']

/-- The unfolding at and above the threshold (what the recognizer and the meaning proof read). -/
theorem natB_ge {n : Nat} (h : natUnaryBelow ≤ n) :
    natB n = if n % 2 = 0 then .app dblV (natB (n / 2)) else natSuccV (.app dblV (natB (n / 2))) := by
  unfold natB
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by unfold natUnaryBelow at h; omega⟩
  have hk : (k + 1) / 2 ≤ k := by unfold natUnaryBelow at h; omega
  simp only [natBGo, ite_eq_right (show ¬ k + 1 < natUnaryBelow by omega), natBGo_fuel k ((k + 1) / 2) _ hk (Nat.le_refl _)]

theorem repeatSucc_closed (n : Nat) : (Nat.repeat natSuccV n natZeroV).ClosedN 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

theorem repeatSucc_instL (n : Nat) (us : List VLevel) :
    (Nat.repeat natSuccV n natZeroV).instL us = Nat.repeat natSuccV n natZeroV := by
  induction n with
  | zero => rfl
  | succ n ih => show VExpr.app _ ((Nat.repeat natSuccV n natZeroV).instL us) = _; rw [ih]; rfl

theorem dblV_closed : dblV.ClosedN 0 := by
  simp [dblV, appN, natTy, natZeroV, natSuccV, VExpr.ClosedN]

theorem dblV_instL (us : List VLevel) : dblV.instL us = dblV := rfl

theorem natB_closed (n : Nat) : (natB n).ClosedN 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < natUnaryBelow
    · rw [natB_lt h]; exact repeatSucc_closed n
    · have h' : natUnaryBelow ≤ n := by omega
      have hc := ih (n / 2) (by unfold natUnaryBelow at h'; omega)
      rw [natB_ge h']
      split
      · exact ⟨dblV_closed, hc⟩
      · exact ⟨trivial, dblV_closed, hc⟩

theorem natB_instL (n : Nat) (us : List VLevel) : (natB n).instL us = natB n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < natUnaryBelow
    · rw [natB_lt h]; exact repeatSucc_instL n us
    · have h' : natUnaryBelow ≤ n := by omega
      have hc := ih (n / 2) (by unfold natUnaryBelow at h'; omega)
      rw [natB_ge h']
      split
      · show VExpr.app (dblV.instL us) _ = _; rw [dblV_instL, hc]
      · show VExpr.app _ (VExpr.app (dblV.instL us) _) = _; rw [dblV_instL, hc]; rfl

/-- Lifting commutes with translation. -/
theorem trCore_liftE (Us : List Name) (n : Nat) (e : Expr) (k : Nat) :
    trCore small has Us (liftE n e k) = (trCore small has Us e).map (·.liftN n k) := by
  induction e generalizing k with
  | bvar i =>
    simp only [liftE, trCore, Option.map_some, VExpr.liftN, liftVar]
    by_cases h : i < k
    · simp [h]
    · simp [h, Nat.add_comm]
  | sort u => cases h : VLevel.ofLevel Us u <;> simp [liftE, trCore, h, VExpr.liftN]
  | const c us => cases h : us.mapM (VLevel.ofLevel Us) <;> simp [liftE, trCore, h, VExpr.liftN]
  | app f a ihf iha =>
    simp only [liftE, trCore, ihf, iha]
    cases trCore small has Us f <;> cases trCore small has Us a <;> simp [VExpr.liftN]
  | lam x t b bi iht ihb =>
    simp only [liftE, trCore, iht, ihb]
    cases trCore small has Us t <;> cases trCore small has Us b <;> simp [VExpr.liftN]
  | forallE x t b bi iht ihb =>
    simp only [liftE, trCore, iht, ihb]
    cases trCore small has Us t <;> cases trCore small has Us b <;> simp [VExpr.liftN]
  | letE x t v b nd iht ihv ihb =>
    simp only [liftE, trCore, iht, ihv, ihb]
    cases trCore small has Us t <;> cases trCore small has Us b <;> cases trCore small has Us v <;> simp
    exact (VExpr.liftN_instN_hi _ _ n k 0).symm
  | lit l =>
    cases l <;> simp [liftE, trCore, litImage, (natB_closed _).liftN_eq (Nat.zero_le _), VExpr.liftN]
  | mdata d e ih => simp only [liftE, trCore, ih]
  | proj s i e _ => simp [liftE, trCore]
  | fvar _ => simp [liftE, trCore]
  | mvar _ => simp [liftE, trCore]

/-- Substitution commutes with translation, at every depth. -/
theorem trCore_instE_go (Us : List Name) {v : Expr} {v' : VExpr} (hv : trCore small has Us v = some v') (b : Expr)
    (k : Nat) : trCore small has Us (instE.go v b k) = (trCore small has Us b).map (·.inst v' k) := by
  induction b generalizing k with
  | bvar i =>
    simp only [instE.go, trCore, Option.map_some, VExpr.inst, VExpr.instVar]
    by_cases h₁ : i < k
    · simp [h₁, trCore]
    · by_cases h₂ : i = k
      · subst h₂; simp [trCore_liftE, hv]
      · simp [h₁, h₂, trCore]
  | sort u => cases h : VLevel.ofLevel Us u <;> simp [instE.go, trCore, h, VExpr.inst]
  | const c us => cases h : us.mapM (VLevel.ofLevel Us) <;> simp [instE.go, trCore, h, VExpr.inst]
  | app f a ihf iha =>
    simp only [instE.go, trCore, ihf, iha]
    cases trCore small has Us f <;> cases trCore small has Us a <;> simp [VExpr.inst]
  | lam x t b bi iht ihb =>
    simp only [instE.go, trCore, iht, ihb]
    cases trCore small has Us t <;> cases trCore small has Us b <;> simp [VExpr.inst]
  | forallE x t b bi iht ihb =>
    simp only [instE.go, trCore, iht, ihb]
    cases trCore small has Us t <;> cases trCore small has Us b <;> simp [VExpr.inst]
  | letE x t w c nd iht ihw ihc =>
    simp only [instE.go, trCore, iht, ihw, ihc]
    cases trCore small has Us t <;> cases trCore small has Us c <;> cases trCore small has Us w <;> simp
    exact (VExpr.inst_inst_hi _ _ _ 0 k).symm
  | lit l =>
    cases l <;> simp [instE.go, trCore, litImage, (natB_closed _).instN_eq (Nat.zero_le _), VExpr.inst]
  | mdata d e ih => simp only [instE.go, trCore, ih]
  | proj s i e _ => simp [instE.go, trCore]
  | fvar _ => simp [instE.go, trCore]
  | mvar _ => simp [instE.go, trCore]

/-- Translation commutes with substitution. -/
theorem trCore_instE {Us : List Name} {b v : Expr} {b' v' : VExpr} (hb : trCore small has Us b = some b')
    (hv : trCore small has Us v = some v') : trCore small has Us (instE b v) = some (b'.inst v') := by
  rw [show instE b v = instE.go v b 0 from rfl, trCore_instE_go Us hv, hb]
  rfl

theorem noProj_liftE (n : Nat) (e : Expr) (k : Nat) : noProj (liftE n e k) = noProj e := by
  induction e generalizing k <;> simp [liftE, noProj, *]

theorem noProj_instE_go {v : Expr} (hv : noProj v = true) (b : Expr) (k : Nat) (hb : noProj b = true) :
    noProj (instE.go v b k) = true := by
  induction b generalizing k with
  | bvar i =>
    simp only [instE.go]
    by_cases h₁ : i < k
    · simp [h₁, noProj]
    · by_cases h₂ : i = k
      · simp [h₂, noProj_liftE, hv]
      · simp [h₁, h₂, noProj]
  | app f a ihf iha =>
    simp only [noProj, Bool.and_eq_true] at hb; simp [instE.go, noProj, ihf _ hb.1, iha _ hb.2]
  | lam x t b bi iht ihb =>
    simp only [noProj, Bool.and_eq_true] at hb; simp [instE.go, noProj, iht _ hb.1, ihb _ hb.2]
  | forallE x t b bi iht ihb =>
    simp only [noProj, Bool.and_eq_true] at hb; simp [instE.go, noProj, iht _ hb.1, ihb _ hb.2]
  | letE x t w c nd iht ihw ihc =>
    simp only [noProj, Bool.and_eq_true] at hb
    simp [instE.go, noProj, iht _ hb.1.1, ihw _ hb.1.2, ihc _ hb.2]
  | mdata d e ih => simp only [noProj] at hb; simp [instE.go, noProj, ih _ hb]
  | proj => simp [noProj] at hb
  | _ => simp [instE.go, noProj]

/-- Off projections `TrK`'s image is `trCore`'s: every case but `proj` fixes the image by the subterms' images,
`let` through `trCore_instE` and literals through `litImage`; typing premises and both contexts do not enter. -/
theorem trK_eq_trCore {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {t : Expr} {t' : VExpr}
    (h : TrK look kv env rec Us U Γk Γ t t') (hp : noProj t = true) : trCore kv.small (envHas env) Us t = some t' := by
  induction h with
  | bvar => rfl
  | sort h => simp [trCore, h]
  | const _ h _ => simp [trCore, h]
  | app _ _ _ _ ihf iha =>
    simp only [noProj, Bool.and_eq_true] at hp; simp [trCore, ihf hp.1, iha hp.2]
  | lam _ _ _ iht ihb =>
    simp only [noProj, Bool.and_eq_true] at hp; simp [trCore, iht hp.1, ihb hp.2]
  | forallE _ _ _ _ iht ihb =>
    simp only [noProj, Bool.and_eq_true] at hp; simp [trCore, iht hp.1, ihb hp.2]
  | @letE Γk Γ x t v b nd t' v' e' _ _ _ _ _ iht ihv ihb =>
    simp only [noProj, Bool.and_eq_true] at hp
    have hv := ihv hp.1.2
    have hb := ihb (noProj_instE_go hp.1.2 b 0 hp.2)
    rw [show instE b v = instE.go v b 0 from rfl, trCore_instE_go Us hv] at hb
    cases hc : trCore kv.small (envHas env) Us b with
    | none => simp [hc] at hb
    | some b' =>
      simp only [hc, Option.map_some, Option.some.injEq] at hb
      simp [trCore, iht hp.1.1, hv, hc, hb]
  | litNat _ => rfl
  | litStr h => simp [trCore, litImage, litRoot, envHas, h]
  | litStrQ hn h => simp [trCore, litImage, litRoot, envHas, hn, h]
  | litStrV hn hq h => simp [trCore, litImage, litRoot, envHas, hn, hq, h]
  | mdata _ ih => simp only [noProj] at hp; simpa [trCore] using ih hp
  | proj => simp [noProj] at hp
  | projM => simp [noProj] at hp
  | projPi => simp [noProj] at hp

/-- A `let`'s image is the image of its zeta reduct, with the type and value translated and the value typed at the
type (`TrK.letE`'s premises). -/
theorem trK_letE_inv {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {x : Name} {t v b : Expr} {nd : Bool}
    {e' : VExpr} (h : TrK look kv env rec Us U Γk Γ (.letE x t v b nd) e') :
    ∃ t' v', env.IsType U Γ t' ∧ env.HasType U Γ v' t' ∧ TrK look kv env rec Us U Γk Γ t t' ∧
      TrK look kv env rec Us U Γk Γ v v' ∧ TrK look kv env rec Us U Γk Γ (instE b v) e' := by
  cases h with
  | letE ht hv htt hvv hb => exact ⟨_, _, ht, hv, htt, hvv, hb⟩

/-- With no projection in the body or the value, a `let`'s image is the body's image with the value's image
substituted, whatever its type (the type does not occur in the zeta reduct). The body's image may be read in any
context, since off projections no context enters it; upstream's `vlet` reads it in the context the let's type
extends. -/
theorem trK_letE_inst {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U U₁ U₂ : Nat} {Γk Γk₁ Γk₂ : List Expr} {Γ Γ₁ Γ₂ : List VExpr} {x : Name}
    {t v b : Expr} {nd : Bool} {e' b' v' : VExpr} (h : TrK look kv env rec Us U Γk Γ (.letE x t v b nd) e')
    (hb : TrK look kv env rec Us U₁ Γk₁ Γ₁ b b') (hv : TrK look kv env rec Us U₂ Γk₂ Γ₂ v v')
    (pb : noProj b = true) (pv : noProj v = true) : e' = b'.inst v' := by
  obtain ⟨-, -, -, -, -, -, hz⟩ := trK_letE_inv h
  have he := trK_eq_trCore hz (noProj_instE_go pv b 0 pb)
  rw [trCore_instE (trK_eq_trCore hb pb) (trK_eq_trCore hv pv)] at he
  exact (Option.some.inj he).symm

/-- Off projections, a `let`'s image denotes the body's image at the value's denotation, in every interpretation. -/
theorem trK_letE_val {V : Type u} [SetTheory V] (M : CInterp V) (ls : List Nat)
    {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U U₁ U₂ : Nat} {Γk Γk₁ Γk₂ : List Expr} {Γ Γ₁ Γ₂ : List VExpr} {x : Name}
    {t v b : Expr} {nd : Bool} {e' b' v' : VExpr} (h : TrK look kv env rec Us U Γk Γ (.letE x t v b nd) e')
    (hb : TrK look kv env rec Us U₁ Γk₁ Γ₁ b b') (hv : TrK look kv env rec Us U₂ Γk₂ Γ₂ v v')
    (pb : noProj b = true) (pv : noProj v = true) (ρ : List V) :
    interp M ls e' ρ = interp M ls b' (interp M ls v' ρ :: ρ) := by
  rw [trK_letE_inst h hb hv pb pv]
  exact interp_instN M ls b' v' 0 [] ρ rfl

/-- A declaration with no `let` in its stated types meets `LetTyped` with nothing to check. -/
theorem LetTyped.of_noLet {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {b : SBlock} {tys : List InductiveType}
    (h : (declTypes tys).all (fun e => !hasLet e) = true) : LetTyped look kv env rec lps b tys := by
  have hn : ∀ e ∈ declTypes tys, hasLet e = false := fun e he => by
    simpa using List.all_eq_true.1 h e he
  refine ⟨fun t ht hl => ?_, fun _ _ t ht c hc hl => ?_⟩
  · rw [hn _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)] at hl
    cases hl
  · rw [hn _ (List.mem_flatMap.2 ⟨t, ht, List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩)⟩)] at hl
    cases hl

theorem mapM_some_map {α β γ : Type _} (f : α → Option β) (g : α → γ) (h : β → γ)
    (hf : ∀ a b, f a = some b → h b = g a) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.map h = l.map g
  | [], l', e => by simp [List.mapM_nil, pure] at e; subst e; rfl
  | a :: l, l', e => by
    rw [List.mapM_cons] at e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨b, hb, bs, hbs, rfl⟩ := e
    simp [hf a b hb, mapM_some_map f g h hf hbs]

/-- The nested step's certified block has at least two types (a user type and an auxiliary one), so its
recursors eliminate into `Prop` only exactly when the kernel's do (`large_of_two_le`). -/
theorem nested_large {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {ud : UDecl} {tr : Translated} {b : SBlock}
    {recs : List KRec} {fams : List Fam} (h : nestedE core n E env rec lps nps tys recs = some (ud, tr, b, fams))
    (haux : tr.aux ≠ [])
    (hnn : notNested E nps tys = false) (hnwf : NestedWF tr b ud.types.length rec env ud fams) :
    b.large = b.level.isNeverZero := by
  have hm : (b.types.drop ud.types.length).map (·.name) = tr.aux.map (·.name) := by
    have h0 := hnwf.2.2.2.2.1
    unfold AuxMembers at h0
    exact beq_iff_eq.mp h0
  have hlen := congrArg List.length hm
  simp only [List.length_map, List.length_drop] at hlen
  have hpos : 0 < tr.aux.length := List.length_pos_iff.mpr haux
  have hu : 0 < ud.types.length := by
    unfold nestedE at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    obtain ⟨ud', hud, et, -, b', -, u, -, Ps, ⟨t, ht, -⟩, aux, -, -, -, certs, -, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, -⟩ := h
    unfold udOfK at hud
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hud
    obtain ⟨types, htypes, rfl⟩ := hud
    have hl := congrArg List.length (mapM_some_map _ (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) htypes)
    simp only [List.length_map] at hl
    cases tys with
    | nil => simp at ht
    | cons _ _ => simp only [hl, List.length_cons]; omega
  exact large_of_two_le (by unfold SBlock.ntypes; omega)

/-- `buildK`'s record has the kernel declaration's type names. -/
theorem buildK_names {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {b : SBlock} {n : Nat} (h : buildK n look kv typeOf rec lps nps tys = some b) :
    b.types.map (·.name) = tys.map (·.name) := by
  unfold buildK at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨teles, hteles, _, _, _, _, types, htypes, _, _, _, _, rfl⟩ := h
  have hlen : teles.length = tys.length := by
    simpa using congrArg List.length
      (mapM_some_map (fun t => teleK (whnfK look kv _ (siteInfo kv.core rec) n) n [] t.type) (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) hteles)
  rw [mapM_some_map _ (fun x => x.1.name) (·.name) ?_ htypes]
  · show (tys.zip teles).map ((·.name) ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq hlen.symm)]
  · intro x y e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨-, -, -, -, -, -, rfl⟩ := e
    rfl

/-- The empty log admits `base` only. -/
theorem AdmitsK.nil {base env : VEnv} {rec : List RBlock} (H : AdmitsK base [] env rec) :
    env = base ∧ rec = [] := by
  generalize hE : ([] : List KDecl) = E at H
  cases H with
  | base => exact ⟨rfl, rfl⟩
  | _ => simp at hE

/-- The base environment sits below every admitted one (each step only adds constants and equations). -/
theorem AdmitsK.le_base {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK base E env rec) : base ≤ env := by
  induction H with
  | base => exact .rfl
  | core _ _ _ _ _ ih => exact ih
  | defn _ _ _ _ hadd _ hI _ hE ih =>
    exact (((ih.trans hI.le).trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le
  | thm _ _ _ hadd _ hI _ hE ih =>
    exact (((ih.trans hI.le).trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le
  | opaq _ _ _ _ hadd _ hI _ hE ih => exact ((ih.trans hI.le).trans (VEnv.addConst_le hadd)).trans hE.le
  | plain _ _ _ _ hadd _ _ _ _ hI _ hπ hE ih =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
    rw [withTypes_eq] at h1
    exact ((((ih.trans hI.le).trans (addFold_spec h1).2.2.1).trans (addFold_spec h2).2.2.1).trans
      (addFold_spec h3).2.2.1).trans ((((le_iotaFold _ _).trans (plainEnvK_le _ _ _)).trans (piEnvK_le hπ)).trans hE.le)
  | nested _ _ _ _ _ hadd _ _ _ _ _ _ hI _ hπ hE ih =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := addNested_spec hadd
    exact (((((ih.trans hI.le).trans (addFold_spec h1).2.2.1).trans (addFold_spec h2).2.2.1).trans
      (addFold_spec h3).2.2.1).trans ((le_foldl_addDefEq _ _).trans (le_foldl_addDefEq _ _))).trans ((piEnvK_le hπ).trans hE.le)
  | quotU _ _ _ _ _ _ hA ih => exact ih.trans (QuotId.addQuot_le hA)
  | quotAgain _ _ _ ih => exact ih

/-- The core step takes `.quotDecl` only over a base that holds the quotient, so never beside `quotU` or
`quotAgain`, whose base lacks it. -/
theorem CoreMatches.quot_absent {base : VEnv} {d : Declaration} {lkC : Name → Option (List Name × Expr)}
    {kvC : RecView} {envC : VEnv} {recC : List RBlock} (h : CoreMatches lkC kvC envC recC base d)
    (hd : d = .quotDecl) (hq : ∀ c ∈ quotNamesK, base.constants c = none) : False := by
  subst hd
  rcases h with ⟨-, h⟩ | ⟨h, -, -⟩
  · exact h `Quot (by simp [quotNamesK]) (hq _ (by simp [quotNamesK]))
  · exact h rfl

/-- Whether a log holds `.quotDecl` reads its declarations only. -/
theorem anyQuot_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) :
    quotInK E₁ = quotInK E₂ := by
  unfold quotInK; rw [h]

/-- A core declaration is a quotient, an axiom or an inductive, never a definition, theorem or opaque. -/
theorem CoreMatches.not_def {base : VEnv} {d : Declaration} {lkC : Name → Option (List Name × Expr)} {kvC : RecView} {envC : VEnv} {recC : List RBlock}
    (h : CoreMatches lkC kvC envC recC base d) :
    (∀ v, d ≠ .defnDecl v) ∧ (∀ v, d ≠ .thmDecl v) ∧ (∀ v, d ≠ .opaqueDecl v) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro v rfl <;> rcases h with ⟨h, -⟩ | ⟨h, -, -⟩ <;> first | cases h | exact h rfl

/-- `plain` cannot take a core inductive: its first type is already a constant of `base ≤ env`, so `b.add` fails. -/
theorem core_plain_absurd {base env env' : VEnv} {look : Name → Option (List Name × Expr)} {kv : RecView} {typeOf : Name → Option (List Name × Expr)}
    {rec : List RBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool} {b : SBlock} {n : Nat}
    (hle : base ≤ env) {lkC : Name → Option (List Name × Expr)} {kvC : RecView} {envC : VEnv} {recC : List RBlock}
    (hc : CoreMatches lkC kvC envC recC base (.inductDecl lps nps tys u))
    (hb : buildK n look kv typeOf rec lps nps tys = some b)
    (hadd : b.add env = some env') : False := by
  rcases hc with ⟨hc, -⟩ | ⟨-, hc, hshape⟩
  · cases hc
  obtain ⟨-, t, rfl, -⟩ := hshape
  obtain ⟨ci, hci, -⟩ := hc (t.name, lps, t.type) (by simp [declConsts])
  obtain ⟨e₁, -, -, h1, -, -, -⟩ := add_spec hadd
  rw [withTypes_eq] at h1
  have hnames := buildK_names hb
  obtain ⟨bt, hbt, hbn⟩ : ∃ bt ∈ b.types, bt.name = t.name := by
    have : t.name ∈ b.types.map (·.name) := by rw [hnames]; simp
    simpa using this
  have hfresh := (addFold_spec h1).1 (bt.name, { uvars := b.uvars, type := bt.type })
    (List.mem_map.mpr ⟨bt, hbt, rfl⟩)
  rw [hbn, hle.1 hci] at hfresh
  cases hfresh

/-- `nested` cannot take a core inductive either: its first user type is the core
type's name (`UDeclImage`), which is a constant of `base ≤ env`, so `addNested`'s first fold fails. -/
theorem core_nested_absurd {base env env' : VEnv} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {rec : List RBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool} {ud : UDecl}
    {b : SBlock} {tr : Translated} {fams : List Fam}
    (hle : base ≤ env) {lkC : Name → Option (List Name × Expr)} {kvC : RecView} {envC : VEnv} {recC : List RBlock}
    (hc : CoreMatches lkC kvC envC recC base (.inductDecl lps nps tys u))
    (hel : TrExtends ud tr) (hnwf : NestedWF tr b ud.types.length rec env ud fams)
    (hadd : addNested tr b ud.types.length env = some env')
    {envI : VEnv} (himg : UDeclImage look kv envI rec lps nps tys ud) : False := by
  rcases hc with ⟨hc, -⟩ | ⟨-, hc, hshape⟩
  · cases hc
  obtain ⟨-, t, rfl, -⟩ := hshape
  obtain ⟨ci, hci, -⟩ := hc (t.name, lps, t.type) (by simp [declConsts])
  obtain ⟨_, _, hlen, hk⟩ := himg
  simp only [List.length_singleton] at hlen
  obtain ⟨t', ht', v, hv, hvn, -⟩ := hk 0 (by simp)
  simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at ht'
  subst ht'
  have hu0 : 0 < ud.types.length := by omega
  rw [Option.mem_def, List.getElem?_eq_getElem hu0, Option.some.injEq] at hv
  subst hv
  obtain ⟨hlt, hpre⟩ := hel
  have htr0 : 0 < tr.types.length := by omega
  have htrn := (hpre 0 hu0).1
  rw [getElem!_pos tr.types 0 htr0] at htrn
  have hnames : b.types.map (·.name) = tr.types.map (·.name) := by
    have := congrArg (List.map Prod.fst) hnwf.1.2.2
    simpa [List.map_map, Function.comp_def] using this
  have hb0 : 0 < b.types.length := by
    have := congrArg List.length hnames
    simp only [List.length_map] at this
    omega
  have hbn : (b.types[0]'hb0).name = t.name := by
    have := congrArg (·[0]?) hnames
    simp only [List.getElem?_map, List.getElem?_eq_getElem hb0, List.getElem?_eq_getElem htr0,
      Option.map_some, Option.some.injEq] at this
    rw [this, htrn, hvn]
  obtain ⟨e₁, -, -, h1, -, -, -⟩ := addNested_spec hadd
  have hmem : ((b.types[0]'hb0).name, ({ uvars := b.uvars, type := (b.types[0]'hb0).type } : VConstant)) ∈
      nTypeConsts b ud.types.length := by
    unfold nTypeConsts
    refine List.mem_map.mpr ⟨b.types[0]'hb0, ?_, rfl⟩
    rw [hlen]
    exact List.mem_of_getElem? (l := b.types.take 1) (i := 0) (by simp [List.getElem?_eq_getElem hb0])
  have hfresh := (addFold_spec h1).1 _ hmem
  rw [hbn, hle.1 hci] at hfresh
  cases hfresh

/-- `DefImage` is a function of the declaration and the inputs (`trK_functional`). -/
theorem defImage_unique {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock} {n : Name}
    {lps : List Name} {ty val : Expr} {ci₁ ci₂ : VDefVal} (h₁ : DefImage look kv env rec n lps ty val ci₁)
    (h₂ : DefImage look kv env rec n lps ty val ci₂) : ci₁ = ci₂ := by
  obtain ⟨⟨⟨u₁, t₁⟩, n₁⟩, v₁⟩ := ci₁
  obtain ⟨⟨⟨u₂, t₂⟩, n₂⟩, v₂⟩ := ci₂
  obtain ⟨hn₁, hu₁, ht₁, hv₁⟩ := h₁
  obtain ⟨hn₂, hu₂, ht₂, hv₂⟩ := h₂
  simp only at hn₁ hu₁ hn₂ hu₂ ht₁ hv₁ ht₂ hv₂
  subst hn₁ hu₁ hn₂ hu₂
  rw [trK_functional ht₁ ht₂, trK_functional hv₁ hv₂]

/-- `defValOf` reads only the declarations of a log. -/
theorem defValOf_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) :
    defValOf E₁ = defValOf E₂ := by
  funext c; unfold defValOf; rw [h]

/-- `smallRec` and so `recView` read the declarations of a log only. -/
theorem smallRec_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) (rec : List RBlock) :
    smallRec E₁ rec = smallRec E₂ rec := by
  funext c; unfold smallRec; rw [h]

theorem isRecK_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) :
    isRecK E₁ = isRecK E₂ := by
  funext J; unfold isRecK; rw [h]

theorem hasCoreDecl_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) (n : Name) :
    hasCoreDecl E₁ n = hasCoreDecl E₂ n := by
  unfold hasCoreDecl; rw [h]

theorem recViewG_congr {core : Name → Bool} {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) (rec : List RBlock) :
    recViewG core E₁ rec = recViewG core E₂ rec := by
  have hi : coreIota core E₁ = coreIota core E₂ := by
    funext c; unfold coreIota; split <;> simp only [hasCoreDecl_congr h]
  have hc : coreCtorParams core E₁ = coreCtorParams core E₂ := by
    funext c; unfold coreCtorParams; simp only [hasCoreDecl_congr h]
  unfold recViewG; rw [smallRec_congr h, isRecK_congr h, hi, hc, anyQuot_congr h]

theorem buildE_congr {core : Name → Bool} {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) (n : Nat) (env : VEnv)
    (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    buildE core n E₁ env rec lps nps tys = buildE core n E₂ env rec lps nps tys := by
  unfold buildE; rw [defValOf_congr h, recViewG_congr h]

theorem notNested_congr {E₁ E₂ : List KDecl} (h : E₁.map KDecl.decl = E₂.map KDecl.decl) (nps : Nat)
    (tys : List InductiveType) : notNested E₁ nps tys = notNested E₂ nps tys := by
  unfold notNested; rw [h]

/-- `nestedE` reads a log entry's recursors only through `recOvK`. -/
theorem nestedE_recs_congr {core : Name → Bool} {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs recs' : List KRec}
    (h : recOvK recs tys nps = recOvK recs' tys nps) :
    nestedE core n E env rec lps nps tys recs = nestedE core n E env rec lps nps tys recs' := by
  unfold nestedE elimE; rw [h]

/-- Recursors without the block's first `T.rec` supply no level (`recOvK` reads none). -/
theorem recOvK_eq_nil {recs : List KRec} {tys : List InductiveType} {nps : Nat} {t : InductiveType}
    (ht : tys.head? = some t) (h : recs.find? (·.name == t.name.str "rec") = none) :
    recOvK recs tys nps = recOvK [] tys nps := by
  unfold recOvK; rw [ht]; simp only [Option.bind_some, h, List.find?_nil]

theorem map_decl_snoc {E E' : List KDecl} {k k' : KDecl}
    (h : (E' ++ [k']).map KDecl.decl = (E ++ [k]).map KDecl.decl) :
    E'.map KDecl.decl = E.map KDecl.decl ∧ k'.decl = k.decl := by
  simp only [List.map_append, List.map_cons, List.map_nil] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

/-- One log's last entry and prefix. -/
theorem snoc_inj {E E' : List KDecl} {k k' : KDecl} (h : E' ++ [k'] = E ++ [k]) : E' = E ∧ k' = k := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

/-- `specK_env_unique` with the second log as a variable, so that `cases` can split its last entry. -/
theorem specK_env_unique_aux {base : VEnv} {E : List KDecl} {env₁ : VEnv} {rec₁ : List RBlock}
    (H₁ : AdmitsK base E env₁ rec₁) :
    ∀ {E₂ : List KDecl} {env₂ : VEnv} {rec₂ : List RBlock}, AdmitsK base E₂ env₂ rec₂ →
      E₂ = E → env₁ = env₂ ∧ rec₁ = rec₂ := by
  induction H₁ with
  | base =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => exact ⟨rfl, rfl⟩
    | _ => simp at hE
  | core h hc _ _ _ ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ _ _ =>
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      exact ⟨rfl, by simp only [(map_decl_snoc hE).2]⟩
    | defn h₂ _ _ _ _ _ _ _ _ => exact absurd (map_decl_snoc hE).2.symm (hc.not_def.1 _)
    | thm h₂ _ _ _ _ _ _ _ => exact absurd (map_decl_snoc hE).2.symm (hc.not_def.2.1 _)
    | opaq h₂ _ _ _ _ _ _ _ _ => exact absurd (map_decl_snoc hE).2.symm (hc.not_def.2.2 _)
    | plain h₂ hb₂ _ _ hadd₂ _ _ _ _ hI₂ _ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      rw [← hk] at hc
      obtain ⟨rfl, -⟩ := ih h₂ (snoc_inj hE₀).1
      exact (core_plain_absurd (h.le_base.trans hI₂.le) hc hb₂ hadd₂).elim
    | nested h₂ hne₂ _ _ hnwf₂ hadd₂ himg₂ _ _ _ _ _ hI₂ _ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      rw [← hk] at hc
      obtain ⟨rfl, -⟩ := ih h₂ (snoc_inj hE₀).1
      exact (core_nested_absurd (h.le_base.trans hI₂.le) hc (nestedE_trExtends hne₂) hnwf₂ hadd₂ himg₂).elim
    | quotU _ hq₂ _ _ _ _ _ => exact (hc.quot_absent (map_decl_snoc hE).2.symm hq₂).elim
    | quotAgain _ hq₂ _ => exact (hc.quot_absent (map_decl_snoc hE).2.symm hq₂).elim
  | quotU _ hq _ hnq _ _ hA ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core _ hc₂ _ => exact (hc₂.quot_absent (map_decl_snoc hE).2 hq).elim
    | quotU h₂ _ _ _ _ _ hA₂ =>
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      rw [hA, Option.some.injEq] at hA₂
      exact ⟨hA₂, rfl⟩
    | quotAgain _ _ hhas₂ =>
      have := (anyQuot_congr (map_decl_snoc hE).1).symm.trans hhas₂
      rw [hnq] at this; cases this
    | _ => cases (map_decl_snoc hE).2
  | quotAgain _ hq hhas ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core _ hc₂ _ => exact (hc₂.quot_absent (map_decl_snoc hE).2 hq).elim
    | quotU _ _ _ hnq₂ _ _ _ =>
      have := (anyQuot_congr (map_decl_snoc hE).1).symm.trans hnq₂
      rw [hhas] at this; cases this
    | quotAgain h₂ _ _ => exact ih h₂ (snoc_inj hE₀).1
    | _ => cases (map_decl_snoc hE).2
  | defn h _ hdi _ hadd _ hI _ hL ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ hc₂ _ => exact absurd (map_decl_snoc hE).2 (hc₂.not_def.1 _)
    | defn h₂ _ hdi₂ _ hadd₂ _ hI₂ _ hL₂ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      obtain rfl : _ := Declaration.defnDecl.inj hk
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      obtain rfl := LitsPre.functional hd hI hI₂
      rw [defValOf_congr hd, recViewG_congr hd] at hdi₂
      obtain rfl := defImage_unique hdi hdi₂
      rw [hadd, Option.some.injEq] at hadd₂; subst hadd₂
      rw [litsNew_congr hd] at hL₂
      exact ⟨hL.functional hL₂, rfl⟩
    | _ => cases (map_decl_snoc hE).2
  | thm h hdi _ hadd _ hI _ hL ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ hc₂ _ => exact absurd (map_decl_snoc hE).2 (hc₂.not_def.2.1 _)
    | thm h₂ hdi₂ _ hadd₂ _ hI₂ _ hL₂ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      obtain rfl : _ := Declaration.thmDecl.inj hk
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      obtain rfl := LitsPre.functional hd hI hI₂
      rw [defValOf_congr hd, recViewG_congr hd] at hdi₂
      obtain rfl := defImage_unique hdi hdi₂
      rw [hadd, Option.some.injEq] at hadd₂; subst hadd₂
      rw [litsNew_congr hd] at hL₂
      exact ⟨hL.functional hL₂, rfl⟩
    | _ => cases (map_decl_snoc hE).2
  | opaq h _ hdi _ hadd _ hI _ hL ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ hc₂ _ => exact absurd (map_decl_snoc hE).2 (hc₂.not_def.2.2 _)
    | opaq h₂ _ hdi₂ _ hadd₂ _ hI₂ _ hL₂ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      obtain rfl : _ := Declaration.opaqueDecl.inj hk
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      obtain rfl := LitsPre.functional hd hI hI₂
      rw [defValOf_congr hd, recViewG_congr hd] at hdi₂
      obtain rfl := defImage_unique hdi hdi₂
      rw [hadd, Option.some.injEq] at hadd₂; subst hadd₂
      rw [litsNew_congr hd] at hL₂
      exact ⟨hL.functional hL₂, rfl⟩
    | _ => cases (map_decl_snoc hE).2
  | plain h hb hnn _ hadd _ _ _ _ hI _ hπ hL ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ hc₂ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      rw [hk] at hc₂
      exact (core_plain_absurd (h.le_base.trans hI.le) hc₂ hb hadd).elim
    | plain h₂ hb₂ _ _ hadd₂ _ _ _ _ hI₂ _ hπ₂ hL₂ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      simp only [Declaration.inductDecl.injEq] at hk
      obtain ⟨rfl, rfl, rfl, -⟩ := hk
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      obtain rfl := LitsPre.functional hd hI hI₂
      rw [buildE_congr hd] at hb₂; obtain rfl := buildE_eq hb hb₂
      rw [hadd, Option.some.injEq] at hadd₂; subst hadd₂
      rw [hπ, Option.some.injEq] at hπ₂; subst hπ₂
      rw [litsNew_congr hd] at hL₂
      exact ⟨hL.functional hL₂, rfl⟩
    | nested _ _ _ hnn₂ _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      simp only [Declaration.inductDecl.injEq] at hk
      obtain ⟨rfl, rfl, rfl, -⟩ := hk
      rw [← notNested_congr hd] at hnn
      exact absurd (hnn.symm.trans hnn₂) (by decide)
    | _ => cases (map_decl_snoc hE).2
  | nested h hne hax hnn hnwf hadd himg _ _ _ _ _ hI _ hπ hL ih =>
    intro E₂ env₂ rec₂ H₂ hE₀
    have hE := congrArg (List.map KDecl.decl) hE₀
    cases H₂ with
    | base => simp at hE
    | core h₂ hc₂ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      rw [hk] at hc₂
      exact (core_nested_absurd (h.le_base.trans hI.le) hc₂ (nestedE_trExtends hne) hnwf hadd himg).elim
    | plain _ _ hnn₂ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      simp only [Declaration.inductDecl.injEq] at hk
      obtain ⟨rfl, rfl, rfl, -⟩ := hk
      rw [← notNested_congr hd] at hnn
      exact absurd (hnn.symm.trans hnn₂) (by decide)
    | nested h₂ hne₂ _ _ _ hadd₂ _ _ _ _ _ _ hI₂ _ hπ₂ hL₂ =>
      obtain ⟨hd, hk⟩ := map_decl_snoc hE
      simp only [Declaration.inductDecl.injEq] at hk
      obtain ⟨rfl, rfl, rfl, -⟩ := hk
      obtain ⟨rfl, rfl⟩ := ih h₂ (snoc_inj hE₀).1
      obtain rfl := LitsPre.functional hd hI hI₂
      obtain rfl : _ := (KDecl.mk.inj (snoc_inj hE₀).2).2
      obtain rfl := (snoc_inj hE₀).1
      have hne₂ := nestedE_eq hne hne₂
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hne₂
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hne₂
      rw [hadd, Option.some.injEq] at hadd₂; subst hadd₂
      rw [hπ, Option.some.injEq] at hπ₂; subst hπ₂
      rw [litsNew_congr hd] at hL₂
      exact ⟨hL.functional hL₂, rfl⟩
    | _ => cases (map_decl_snoc hE).2

/-- Determinism: Spec_K's
environment and records are functions of the kernel's log: one log gives one environment and one record list. A log's
recursors gate admission (`recPinB`, `coreRecPinB`, `nestedPin`) and, for a nested block, supply its auxiliary types'
universe levels (`recOvK`), so the log entry's recursors are part of the input. Each step is a function of it: `defn`, `thm`, `opaq` by
`DefImage` and `trK_functional`; `plain` by `buildK` over `E`'s definitions and Spec's own environment; `nested` by
`nestedE`, over the same inputs, at any fuel (`buildE_eq`, `nestedE_eq`); `core` changes nothing, and neither `plain`
nor `nested` can take a core declaration (its names are already constants, so `b.add` and `addNested` fail); the
declaration's kind picks the step, and `buildK`'s verdict at every fuel picks between `plain` and `nested`. -/
theorem specK_env_unique {base : VEnv} {E₁ E₂ : List KDecl} {env₁ env₂ : VEnv} {rec₁ rec₂ : List RBlock}
    (H₁ : AdmitsK base E₁ env₁ rec₁) (H₂ : AdmitsK base E₂ env₂ rec₂)
    (hd : E₁ = E₂) :
    env₁ = env₂ ∧ rec₁ = rec₂ :=
  specK_env_unique_aux H₁ H₂ hd.symm

/-- Row F's core: one environment, one model extending the core model, and any two images of
a kernel term over the same definitions are one term (`trK_functional`), so they have one value; no image need
exist. -/
theorem specK_faithful_core (V : Type u) [SetTheory V] {E : List KDecl} {env₁ env₂ : VEnv}
    {rec₁ rec₂ : List RBlock} (H₁ : AdmitsK Core.coreEnv E env₁ rec₁) (H₂ : AdmitsK Core.coreEnv E env₂ rec₂) :
    env₁ = env₂ ∧ rec₁ = rec₂ ∧ ∃ M : CInterp V, IsModel M env₁ ∧
      (∀ c, Dom Core.coreEnv c → M c = Core.coreM c) ∧
      ∀ {Us : List Name} {U₁ U₂ : Nat} {t : Expr} {t₁ t₂ : VExpr},
        TrK (defValOf E) (recView E rec₁) env₁ rec₁ Us U₁ [] [] t t₁ → TrK (defValOf E) (recView E rec₂) env₂ rec₂ Us U₂ [] [] t t₂ →
        ∀ ls ρ, interp M ls t₁ ρ = interp M ls t₂ ρ := by
  obtain ⟨he, hr⟩ := specK_env_unique H₁ H₂ rfl
  obtain ⟨M, -, -, -, hM, -, -, -, -, hag⟩ :=
    Admits.model_core (V := V) H₁.toAdmits
  subst he hr
  exact ⟨rfl, rfl, M, hM, hag, fun h₁ h₂ ls ρ => by rw [trK_functional h₁ h₂]⟩

/-- A plain record's recursors stay in every later environment, at their `recType`, or at its restoration under
the empty translation when a nested step produced a record equal to a plain one. -/
theorem admits_recConst {base env : VEnv} {rec : List RBlock} (H : Admits base env rec) :
    ∀ b, RBlock.plain b ∈ rec → ∀ d < b.ntypes, ∃ ty,
      env.constants (b.recName d) = some ⟨b.recUvars, ty⟩ ∧
        (ty = b.recType d ∨ ty = (⟨[], []⟩ : Translated).restore [] b.nparams (b.recType d)) := by
  induction H with
  | base => intro b hb; cases hb
  | «def» _ _ hadd _ ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, (VEnv.LE.trans (VEnv.addConst_le hadd) VEnv.addDefEq_le).constants h, hty⟩
  | litEq _ _ _ ih | litEqQ _ _ _ ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, VEnv.addDefEq_le.constants h, hty⟩
  | quot _ _ hadd ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, (QuotId.addQuot_le hadd).constants h, hty⟩
  | «opaque» _ _ hadd _ ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, (VEnv.addConst_le hadd).constants h, hty⟩
  | etaProj _ _ _ _ _ _ ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, VEnv.addDefEq_le.constants h, hty⟩
  | smallProj _ _ _ _ _ _ hadd ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, (addPiProj_le hadd).constants h, hty⟩
  | smallEta _ _ _ _ _ _ _ _ _ ih =>
    intro b hb d hd
    obtain ⟨ty, h, hty⟩ := ih b hb d hd
    exact ⟨ty, VEnv.addDefEq_le.constants h, hty⟩
  | @plain env env' rec b' _ _ hadd _ ih =>
    intro b hb d hd
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
    rw [withTypes_eq] at h1
    have h3le : e₃ ≤ b'.addEta (iotaFold b' e₃) := (le_iotaFold b' e₃).trans (addEta_le b' _)
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ty, h, hty⟩ := ih b hb d hd
      exact ⟨ty, ((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans
        (addFold_spec h3).2.2.1).trans h3le).constants h, hty⟩
    · have hbb : b = b' := congrArg RBlock.b (List.mem_singleton.mp hb)
      subst hbb
      exact ⟨_, h3le.constants (addFold_get h3 (x := (b.recName d, _))
        (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)), .inl rfl⟩
  | @plainNoEta env env' rec b' _ _ hadd _ ih =>
    intro b hb d hd
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
    rw [withTypes_eq] at h1
    have h3le : e₃ ≤ iotaFold b' e₃ := le_iotaFold b' e₃
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ty, h, hty⟩ := ih b hb d hd
      exact ⟨ty, ((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans
        (addFold_spec h3).2.2.1).trans h3le).constants h, hty⟩
    · have hbb : b = b' := congrArg RBlock.b (List.mem_singleton.mp hb)
      subst hbb
      exact ⟨_, h3le.constants (addFold_get h3 (x := (b.recName d, _))
        (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)), .inl rfl⟩
  | @coreRecord env rec H hNe _ ih =>
    intro b hb d hd
    rcases List.mem_append.mp hb with hb | hb
    · exact ih b hb d hd
    · have hbb : b = Core.nonemptyBlock := congrArg RBlock.b (List.mem_singleton.mp hb)
      subst hbb
      obtain ⟨e, he, hle⟩ := hNe
      exact ⟨_, (hle.trans (admits_le H)).constants (add_rec_const he hd), .inl rfl⟩
  | @nested env env' rec u b' tr fams _ _ _ hadd _ ih =>
    intro b hb d hd
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := addNested_spec hadd
    have h3le : e₃ ≤ addCertified tr b' u.types.length rec fams (nIotaFold tr b' u.types.length e₃) :=
      (le_foldl_addDefEq _ _).trans (le_foldl_addDefEq _ _)
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ty, h, hty⟩ := ih b hb d hd
      exact ⟨ty, ((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans
        (addFold_spec h3).2.2.1).trans h3le).constants h, hty⟩
    · have he := List.mem_singleton.mp hb
      have hbb : b = b' := congrArg RBlock.b he
      have htr : tr = ⟨[], []⟩ := (congrArg RBlock.tr he).symm
      have hnu : u.types.length = b.ntypes := (congrArg RBlock.nuser he).symm
      subst hbb htr
      have hd' : d < (nestedRecs ⟨[], []⟩ b u.types.length).length := by
        rw [nestedRecs_length]; exact hd
      have hget := addFold_get h3 (List.mem_map.mpr ⟨_, List.getElem_mem hd', rfl⟩)
      rw [nestedRecs_name _ _ _ hd, ite_eq_left (hnu ▸ hd), nestedRecs_type _ _ _ hd] at hget
      refine ⟨_, h3le.constants hget, .inr ?_⟩
      rw [hnu]
      simp [shiftTr, auxRecTable]

/-- The kernel's `False` is empty under `Admits`: once a plain record holds the block `inductive False : Prop` (no
parameters, no level parameters, no constructors), no closed term has type `False`. A proof `e` of `False` gives
`False.rec.{0} (fun _ => ∀ p : Prop, p) e : ∀ p : Prop, p`, which `Core.consistency_nested` refutes. -/
theorem admits_no_false_const (V : Type u) [SetTheory V] {env : VEnv} {rec : List RBlock}
    (H : Admits Core.coreEnv env rec) {b : SBlock} (hb : RBlock.plain b ∈ rec)
    (ht : b.types = [⟨`False, .sort .zero, [], []⟩]) (hp : b.params = []) (hu : b.uvars = 0) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e (.const `False []) := by
  rintro ⟨e, he⟩
  let F : VExpr := .const `False []
  have hF : env.constants `False = some ⟨0, .sort .zero⟩ := by
    have := plain_type_const H hb (t := ⟨`False, .sort .zero, [], []⟩) (by simp [ht])
    simpa [hu] using this
  have hl : b.large = true := by simp [SBlock.large, ht]
  have hrt : b.recType 0 =
      .forallE (.forallE F (.sort (.param 0))) (.forallE F (.app (.bvar 1) (.bvar 0))) := by
    obtain ⟨uv, ps, lv, tys⟩ := b
    simp only at ht hp hu hl
    subst ht hp hu
    simp [SBlock.recType, SBlock.pre, SBlock.preTel, SBlock.motiveTy, SBlock.nparams, SBlock.ntypes,
      SBlock.nctors, SBlock.ctors, SBlock.tconst, SBlock.blockLevels, SBlock.elimSort, hl, appN, var,
      vars, F, Spec.forallTel]
  obtain ⟨ty, hR, hty⟩ := admits_recConst H b hb 0 (by simp [SBlock.ntypes, ht])
  have hty' : ty = .forallE (.forallE F (.sort (.param 0))) (.forallE F (.app (.bvar 1) (.bvar 0))) := by
    rcases hty with rfl | rfl
    · exact hrt
    · rw [hrt, show b.nparams = 0 by simp [SBlock.nparams, hp]]; rfl
  have hR' : env.constants `False.rec = some ⟨1, .forallE (.forallE F (.sort (.param 0)))
      (.forallE F (.app (.bvar 1) (.bvar 0)))⟩ := by
    have hn : b.recName 0 = `False.rec := by simp [SBlock.recName, ht]
    have hru : b.recUvars = 1 := by simp [SBlock.recUvars, hl, hu]
    rw [← hn, hR, hru, hty']
  have wf0 : VLevel.WF U .zero := trivial
  have hFty : env.HasType U [] F (.sort .zero) := .constDF hF (by simp) (by simp) rfl .nil
  have hS : env.HasType U [F] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF wf0 wf0 (VLevel.equiv_def'.2 rfl)
  have hB : env.HasType U [.sort .zero, F] (.bvar 0) (.sort .zero) := .bvar .zero
  have hFalse : env.HasType U [F] VExpr.false (.sort .zero) :=
    .defeqDF (.sortDF (by exact ⟨trivial, trivial⟩) wf0 VLevel.imax_zero) (.forallEDF hS hB)
  let m : VExpr := .lam F VExpr.false
  have hm : env.HasType U [] m (.forallE F (.sort .zero)) := .lamDF hFty hFalse
  have hRc : env.HasType U [] (.const `False.rec [.zero])
      (.forallE (.forallE F (.sort .zero)) (.forallE F (.app (.bvar 1) (.bvar 0)))) :=
    .constDF hR' (fun l hl => List.mem_singleton.mp hl ▸ wf0) (fun l hl => List.mem_singleton.mp hl ▸ wf0)
      rfl (.cons (VLevel.equiv_def'.2 rfl) .nil)
  have h1 : env.HasType U [] (.app (.const `False.rec [.zero]) m) (.forallE F (.app m (.bvar 0))) :=
    .appDF hRc hm
  have h2 : env.HasType U [] (.app (.app (.const `False.rec [.zero]) m) e) (.app m e) := by
    have h := VEnv.IsDefEq.appDF h1 he
    rwa [show (VExpr.app m (.bvar 0)).inst e = .app m e by
      simp [m, F, VExpr.inst, VExpr.false, VExpr.instVar]] at h
  have hβ : env.IsDefEq U [] (.app m e) VExpr.false (.sort .zero) := .beta hFalse he
  exact Core.consistency_nested V H U ⟨_, .defeqDF hβ h2⟩

/-- The claim's False is Init's `False` constant. Once the kernel's `inductive False : Prop`
is admitted with a record of one type of type `Sort 0`, no parameters, no level parameters and no constructors,
no closed term has type `False`. That `buildK` gives the kernel's `False` exactly this record is a kernel-decided
control (`kfalse_build`, not in this repository), not a hypothesis discharged here. -/
theorem specK_no_false_const (V : Type u) [SetTheory V] {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) {b : SBlock} (hb : RBlock.plain b ∈ rec)
    (ht : b.types = [⟨`False, .sort .zero, [], []⟩]) (hp : b.params = []) (hu : b.uvars = 0) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e (.const `False []) :=
  admits_no_false_const V H.toAdmits hb ht hp hu U

/-- Environment-level faithfulness: two Spec_K admissions of one kernel environment have models,
extending the core model, under which every kernel term's typed images in the two environments agree, at level
lists of the right length (off the typed domain `IsModel` says nothing). -/
theorem specK_faithful (V : Type u) [SetTheory V] {E : List KDecl} {env₁ env₂ : VEnv}
    {rec₁ rec₂ : List RBlock} (H₁ : AdmitsK Core.coreEnv E env₁ rec₁) (H₂ : AdmitsK Core.coreEnv E env₂ rec₂) :
    ∃ M₁ M₂ : CInterp V, IsModel M₁ env₁ ∧ IsModel M₂ env₂ ∧
      (∀ c, Dom Core.coreEnv c → M₁ c = Core.coreM c ∧ M₂ c = Core.coreM c) ∧
      ∀ {Us : List Name} {t : Expr} {t₁ t₂ A₁ A₂ : VExpr},
        TrK (defValOf E) (recView E rec₁) env₁ rec₁ Us Us.length [] [] t t₁ → TrK (defValOf E) (recView E rec₂) env₂ rec₂ Us Us.length [] [] t t₂ →
        env₁.HasType Us.length [] t₁ A₁ → env₂.HasType Us.length [] t₂ A₂ →
        ∀ ls : List Nat, ls.length = Us.length → interp M₁ ls t₁ [] = interp M₂ ls t₂ [] := by
  obtain ⟨he, hr⟩ := specK_env_unique H₁ H₂ rfl
  subst he hr
  obtain ⟨M, -, -, -, hM, -, -, -, -, hag⟩ :=
    Admits.model_core (V := V) H₁.toAdmits
  exact ⟨M, M, hM, hM, fun c hc => ⟨hag c hc, hag c hc⟩,
    fun h₁ h₂ _ _ ls _ => by rw [trK_functional h₁ h₂]⟩

theorem natIn_consts {env : VEnv} (hN : NatIn env) :
    env.constants `Nat = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants `Nat.zero = some ⟨0, natTy⟩ ∧
    env.constants `Nat.succ = some ⟨0, .forallE natTy natTy⟩ ∧
    env.constants `Nat.rec = some ⟨1, natBlock.recType 0⟩ ∧
    env.defeqs (natBlock.iota 0 0) ∧
    env.defeqs (natBlock.iota 0 1) := by
  obtain ⟨env₀, env₁, hadd, hle⟩ := hN
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  rw [withTypes_eq] at h1
  have h1le := (addFold_spec h1).2.2.1
  have h2le := (addFold_spec h2).2.2.1
  have h3le := (addFold_spec h3).2.2.1
  have h4le := le_iotaFold natBlock e₃
  have hNat : (iotaFold natBlock e₃).constants `Nat = some ⟨0, .sort (.succ .zero)⟩ := by
    have hg := addFold_get h1 (x := (`Nat, ⟨0, .sort (.succ .zero)⟩)) (by simp [typeConsts, natBlock])
    exact (h2le.trans (h3le.trans h4le)).constants hg
  have hZero : (iotaFold natBlock e₃).constants `Nat.zero = some ⟨0, natTy⟩ := by
    have hg := addFold_get h2 (x := (`Nat.zero, ⟨0, natTy⟩)) (by simp [ctorConsts, SBlock.ctors, natBlock, natTy])
    exact (h3le.trans h4le).constants hg
  have hSucc : (iotaFold natBlock e₃).constants `Nat.succ = some ⟨0, .forallE natTy natTy⟩ := by
    have hg := addFold_get h2 (x := (`Nat.succ, ⟨0, .forallE natTy natTy⟩)) (by simp [ctorConsts, SBlock.ctors, natBlock, natTy])
    exact (h3le.trans h4le).constants hg
  have hRec : (iotaFold natBlock e₃).constants `Nat.rec = some ⟨1, natBlock.recType 0⟩ := by
    have hg := addFold_get h3 (x := (`Nat.rec, ⟨1, natBlock.recType 0⟩)) (by simp [recConsts, SBlock.ntypes, SBlock.recName, SBlock.recUvars, SBlock.large, VLevel.isNeverZero, natBlock])
    exact h4le.constants hg
  have hI0 : (iotaFold natBlock e₃).defeqs (natBlock.iota 0 0) := by
    change ((iotaFold natBlock e₃).defeqs (natBlock.iota 0 0))
    unfold iotaFold
    have h1 : natBlock.ntypes = 1 := rfl
    have h2 : (natBlock.types[0]!).ctors.length = 2 := rfl
    rw [h1]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, h2]
    exact .inr (.inl rfl)
  have hI1 : (iotaFold natBlock e₃).defeqs (natBlock.iota 0 1) := by
    unfold iotaFold
    have h1 : natBlock.ntypes = 1 := rfl
    have h2 : (natBlock.types[0]!).ctors.length = 2 := rfl
    rw [h1]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, h2]
    exact .inl rfl
  exact ⟨hle.constants hNat, hle.constants hZero, hle.constants hSucc, hle.constants hRec,
    hle.defeqs hI0, hle.defeqs hI1⟩

theorem natBlock_recType_eq :
    natBlock.recType 0 =
      .forallE (motTy (.param 0))
        (.forallE zeroMinorTy
          (.forallE succMinorTy
            (.forallE natTy (.app (.bvar 3) (.bvar 0))))) := rfl

theorem natBlock_iota0_eq :
    natBlock.iota 0 0 =
      { uvars := 1,
        lhs := .lam (motTy (.param 0)) (.lam zeroMinorTy (.lam succMinorTy
          (appN (.const `Nat.rec [.param 0]) [.bvar 2, .bvar 1, .bvar 0, natZeroV]))),
        rhs := .lam (motTy (.param 0)) (.lam zeroMinorTy (.lam succMinorTy (.bvar 1))),
        type := .forallE (motTy (.param 0)) (.forallE zeroMinorTy (.forallE succMinorTy
          (.app (.bvar 2) natZeroV))) } := rfl

theorem natBlock_iota1_eq :
    natBlock.iota 0 1 =
      { uvars := 1,
        lhs := .lam (motTy (.param 0)) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy
          (appN (.const `Nat.rec [.param 0]) [.bvar 3, .bvar 2, .bvar 1, natSuccV (.bvar 0)])))),
        rhs := .lam (motTy (.param 0)) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy
          (appN (.bvar 1) [.bvar 0, appN (.const `Nat.rec [.param 0]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]])))),
        type := .forallE (motTy (.param 0)) (.forallE zeroMinorTy (.forallE succMinorTy (.forallE natTy
          (.app (.bvar 3) (natSuccV (.bvar 0)))))) } := rfl

theorem natTy_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ natTy (.sort (.succ .zero)) :=
  .constDF (natIn_consts hN).1 nofun nofun rfl .nil

theorem natZero_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ natZeroV natTy :=
  .constDF (natIn_consts hN).2.1 nofun nofun rfl .nil

theorem natSucc_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ (.const `Nat.succ []) (.forallE natTy natTy) :=
  .constDF (natIn_consts hN).2.2.1 nofun nofun rfl .nil

theorem unary_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : ∀ n, env.HasType U Γ ((Nat.repeat natSuccV n natZeroV)) natTy
  | 0 => natZero_hasType hN Γ
  | n + 1 => .appDF (natSucc_hasType hN Γ) (unary_hasType hN Γ n)

theorem natRec_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) {u : VLevel} (hu : u.WF U) :
    env.HasType U Γ (.const `Nat.rec [u])
      (.forallE (motTy u) (.forallE zeroMinorTy (.forallE succMinorTy (.forallE natTy (.app (.bvar 3) (.bvar 0)))))) := by
  have h := VEnv.IsDefEq.constDF (uvars := U) (Γ := Γ) (natIn_consts hN).2.2.2.1
    (ls := [u]) (ls' := [u]) (fun l hl => List.mem_singleton.mp hl ▸ hu)
    (fun l hl => List.mem_singleton.mp hl ▸ hu) rfl (.cons (VLevel.equiv_def'.2 rfl) .nil)
  rw [natBlock_recType_eq] at h
  change env.IsDefEq U Γ _ _ _
  simpa [VExpr.instL, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VLevel.inst] using h

theorem dblC_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ dblC (motTy (.succ .zero)) :=
  .lamDF (natTy_hasType hN Γ) (natTy_hasType hN (natTy :: Γ))

theorem dblC_beta {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) {a : VExpr} (ha : env.HasType U Γ a natTy) :
    env.IsDefEq U Γ (.app dblC a) natTy (.sort (.succ .zero)) :=
  .beta (natTy_hasType hN (natTy :: Γ)) ha

theorem dblZ_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ natZeroV (.app dblC natZeroV) :=
  .defeqDF (.symm (dblC_beta hN Γ (natZero_hasType hN Γ))) (natZero_hasType hN Γ)

theorem dblS_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) :
    env.HasType U Γ dblS
      (.forallE natTy (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1))))) := by
  have h0 : env.HasType U (natTy :: Γ) (.bvar 0) natTy := .bvar .zero
  have hb1 : env.IsDefEq U (natTy :: Γ) natTy (.app dblC (.bvar 0)) (.sort (.succ .zero)) :=
    .symm (dblC_beta hN (natTy :: Γ) h0)
  have h1 : env.HasType U (natTy :: natTy :: Γ) (.bvar 1) natTy := .bvar (.succ .zero)
  have h2 : env.HasType U (natTy :: natTy :: Γ) (.bvar 0) natTy := .bvar .zero
  have hs0 : env.HasType U (natTy :: natTy :: Γ) (natSuccV (natSuccV (.bvar 0))) natTy :=
    .appDF (natSucc_hasType hN _) (.appDF (natSucc_hasType hN _) h2)
  have hbody : env.HasType U (natTy :: natTy :: Γ) (natSuccV (natSuccV (.bvar 0)))
      (.app dblC (natSuccV (.bvar 1))) :=
    .defeqDF (.symm (dblC_beta hN _ (.appDF (natSucc_hasType hN _) h1))) hs0
  have hlam1 : env.HasType U (natTy :: Γ) (.lam natTy (natSuccV (natSuccV (.bvar 0))))
      (.forallE natTy (.app dblC (natSuccV (.bvar 1)))) :=
    .lamDF (natTy_hasType hN _) hbody
  have htyeq : env.IsDefEq U (natTy :: Γ)
      (.forallE natTy (.app dblC (natSuccV (.bvar 1))))
      (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1))))
      (.sort (.imax (.succ .zero) (.succ .zero))) := by
    refine .forallEDF hb1 ?_
    exact .appDF (dblC_hasType hN _) (.appDF (natSucc_hasType hN _) (.bvar (.succ .zero)))
  have hlam1' : env.HasType U (natTy :: Γ) (.lam natTy (natSuccV (natSuccV (.bvar 0))))
      (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1)))) :=
    .defeqDF htyeq hlam1
  exact .lamDF (natTy_hasType hN Γ) hlam1'

theorem dblV_hasType {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.HasType U Γ dblV (.forallE natTy natTy) := by
  have hR := natRec_hasType (U := U) hN Γ (u := .succ .zero) trivial
  have h1 : env.HasType U Γ (.app (.const `Nat.rec [.succ .zero]) dblC) _ :=
    .appDF hR (dblC_hasType hN Γ)
  have h2 : env.HasType U Γ (appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV]) _ :=
    .appDF h1 (dblZ_hasType hN Γ)
  have h3 : env.HasType U Γ dblV (.forallE natTy (.app dblC (.bvar 0))) := by
    have := VEnv.IsDefEq.appDF h2 (dblS_hasType hN Γ)
    change env.IsDefEq U Γ _ _ _
    simpa [dblV, appN, dblC, dblS, VExpr.inst, VExpr.instVar, VExpr.liftN, zeroMinorTy, succMinorTy,
      natTy, natZeroV, natSuccV] using this
  have hty : env.IsDefEq U Γ (.forallE natTy (.app dblC (.bvar 0))) (.forallE natTy natTy)
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (natTy_hasType hN Γ) (dblC_beta hN (natTy :: Γ) (.bvar .zero))
  exact .defeqDF hty h3

theorem dbl_zero {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) : env.IsDefEq U Γ (.app dblV natZeroV) natZeroV natTy := by
  have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF U := by
    intro l hl; rw [List.mem_singleton.mp hl]; trivial
  have hI0 := VEnv.IsDefEq.extra (uvars := U) (Γ := Γ) (natIn_consts hN).2.2.2.2.1 hwf1 rfl
  rw [natBlock_iota0_eq] at hI0
  dsimp only [VExpr.instL, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, appN, List.foldl,
    List.map, VLevel.inst] at hI0
  have h1 := VEnv.IsDefEq.appDF hI0 (dblC_hasType hN Γ)
  have h2 := VEnv.IsDefEq.appDF h1 (dblZ_hasType hN Γ)
  have h3 := VEnv.IsDefEq.appDF h2 (dblS_hasType hN Γ)
  have h_zTy : env.HasType U (motTy (.succ .zero) :: Γ) zeroMinorTy (.sort (.succ .zero)) := by
    have h0 : env.HasType U (motTy (.succ .zero) :: Γ) (.bvar 0) (motTy (.succ .zero)) := .bvar .zero
    exact .appDF h0 (natZero_hasType hN _)
  have h_sTy : env.HasType U (zeroMinorTy :: motTy (.succ .zero) :: Γ) succMinorTy
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) := by
    have hb2 : env.HasType U (natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ) (.bvar 2) (motTy (.succ .zero)) :=
      .bvar (.succ (.succ .zero))
    have hb3 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
        (.bvar 3) (motTy (.succ .zero)) := .bvar (.succ (.succ (.succ .zero)))
    have hb1 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
        (.bvar 1) natTy := .bvar (.succ .zero)
    exact .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF hb2 (.bvar .zero)) (.appDF hb3 (.appDF (natSucc_hasType hN _) hb1)))
  have h_lhs0 : env.HasType U (succMinorTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
      (appN (.const `Nat.rec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0, natZeroV])
      (.app (.bvar 2) natZeroV) := by
    have hR := natRec_hasType (U := U) hN (succMinorTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ) (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero))
      (natZero_hasType hN _)
  have h_rhs0 : env.HasType U (succMinorTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
      (.bvar 1) (.app (.bvar 2) natZeroV) := .bvar (.succ .zero)
  have hbL1 := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy h_lhs0)) (dblC_hasType hN Γ)
  have hbR1 := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy h_rhs0)) (dblC_hasType hN Γ)
  let zTy1 : VExpr := .app dblC natZeroV
  let sTy1 : VExpr := .forallE natTy (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1))))
  have h_sTy1 : env.HasType U (zTy1 :: Γ) sTy1
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
    .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF (dblC_hasType hN _) (.bvar .zero))
        (.appDF (dblC_hasType hN _) (.appDF (natSucc_hasType hN _) (.bvar (.succ .zero)))))
  have h_lhs1 : env.HasType U (sTy1 :: zTy1 :: Γ)
      (appN (.const `Nat.rec [.succ .zero]) [dblC, .bvar 1, .bvar 0, natZeroV]) (.app dblC natZeroV) := by
    have hR := natRec_hasType (U := U) hN (sTy1 :: zTy1 :: Γ) (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _)) (.bvar (.succ .zero))) (.bvar .zero))
      (natZero_hasType hN _)
  have h_rhs1 : env.HasType U (sTy1 :: zTy1 :: Γ) (.bvar 1) (.app dblC natZeroV) := .bvar (.succ .zero)
  have hbL2 := VEnv.IsDefEq.beta (.lamDF h_sTy1 h_lhs1) (dblZ_hasType hN Γ)
  have hbR2 := VEnv.IsDefEq.beta (.lamDF h_sTy1 h_rhs1) (dblZ_hasType hN Γ)
  have h_lhs2 : env.HasType U (sTy1 :: Γ)
      (appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, .bvar 0, natZeroV]) (.app dblC natZeroV) := by
    have hR := natRec_hasType (U := U) hN (sTy1 :: Γ) (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _)) (dblZ_hasType hN _)) (.bvar .zero))
      (natZero_hasType hN _)
  have h_rhs2 : env.HasType U (sTy1 :: Γ) natZeroV (.app dblC natZeroV) := dblZ_hasType hN _
  have hbL3 := VEnv.IsDefEq.beta h_lhs2 (dblS_hasType hN Γ)
  have hbR3 := VEnv.IsDefEq.beta h_rhs2 (dblS_hasType hN Γ)
  have hL : env.IsDefEq U Γ
      (appN (.lam (motTy (.succ .zero)) (.lam zeroMinorTy (.lam succMinorTy
        (appN (.const `Nat.rec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0, natZeroV])))) [dblC, natZeroV, dblS])
      (.app dblV natZeroV) (.app dblC natZeroV) := by
    have h := (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbL1 (dblZ_hasType hN Γ)) (dblS_hasType hN Γ)).trans
      ((VEnv.IsDefEq.appDF hbL2 (dblS_hasType hN Γ)).trans hbL3)
    simpa [dblV, appN, dblC, dblS, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV,
      VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  have hR : env.IsDefEq U Γ
      (appN (.lam (motTy (.succ .zero)) (.lam zeroMinorTy (.lam succMinorTy (.bvar 1)))) [dblC, natZeroV, dblS])
      natZeroV (.app dblC natZeroV) := by
    have h := (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbR1 (dblZ_hasType hN Γ)) (dblS_hasType hN Γ)).trans
      ((VEnv.IsDefEq.appDF hbR2 (dblS_hasType hN Γ)).trans hbR3)
    simpa [dblV, appN, dblC, dblS, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV,
      VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  have h3' : env.IsDefEq U Γ
      (appN (.lam (motTy (.succ .zero)) (.lam zeroMinorTy (.lam succMinorTy
        (appN (.const `Nat.rec [.succ .zero]) [.bvar 2, .bvar 1, .bvar 0, natZeroV])))) [dblC, natZeroV, dblS])
      (appN (.lam (motTy (.succ .zero)) (.lam zeroMinorTy (.lam succMinorTy (.bvar 1)))) [dblC, natZeroV, dblS])
      (.app dblC natZeroV) := by
    simpa [appN, dblC, dblS, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV,
      VExpr.inst, VExpr.instVar, VExpr.liftN] using h3
  exact .defeqDF (dblC_beta hN Γ (natZero_hasType hN Γ)) (hL.symm.trans (h3'.trans hR))

theorem dbl_succ {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) (n : Nat) :
    env.IsDefEq U Γ (.app dblV (natSuccV ((Nat.repeat natSuccV n natZeroV)))) (natSuccV (natSuccV (.app dblV ((Nat.repeat natSuccV n natZeroV))))) natTy := by
  have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF U := by
    intro l hl; rw [List.mem_singleton.mp hl]; trivial
  have hI1 := VEnv.IsDefEq.extra (uvars := U) (Γ := Γ) (natIn_consts hN).2.2.2.2.2 hwf1 rfl
  rw [natBlock_iota1_eq] at hI1
  dsimp only [VExpr.instL, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, appN, List.foldl,
    List.map, VLevel.inst] at hI1
  have h1 := VEnv.IsDefEq.appDF hI1 (dblC_hasType hN Γ)
  have h2 := VEnv.IsDefEq.appDF h1 (dblZ_hasType hN Γ)
  have h3 := VEnv.IsDefEq.appDF h2 (dblS_hasType hN Γ)
  have h4 := VEnv.IsDefEq.appDF h3 (unary_hasType hN Γ n)
  have h_zTy : env.HasType U (motTy (.succ .zero) :: Γ) zeroMinorTy (.sort (.succ .zero)) := by
    have h0 : env.HasType U (motTy (.succ .zero) :: Γ) (.bvar 0) (motTy (.succ .zero)) := .bvar .zero
    exact .appDF h0 (natZero_hasType hN _)
  have h_sTy : env.HasType U (zeroMinorTy :: motTy (.succ .zero) :: Γ) succMinorTy
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) := by
    have hb2 : env.HasType U (natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ) (.bvar 2) (motTy (.succ .zero)) :=
      .bvar (.succ (.succ .zero))
    have hb3 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
        (.bvar 3) (motTy (.succ .zero)) := .bvar (.succ (.succ (.succ .zero)))
    have hb1 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ)
        (.bvar 1) natTy := .bvar (.succ .zero)
    exact .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF hb2 (.bvar .zero)) (.appDF hb3 (.appDF (natSucc_hasType hN _) hb1)))
  let Δ0 := natTy :: succMinorTy :: zeroMinorTy :: motTy (.succ .zero) :: Γ
  have h_lhs0 : env.HasType U Δ0
      (appN (.const `Nat.rec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, natSuccV (.bvar 0)])
      (.app (.bvar 3) (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ0 (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs0 : env.HasType U Δ0
      (appN (.bvar 1) [.bvar 0, appN (.const `Nat.rec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]])
      (.app (.bvar 3) (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ0 (u := .succ .zero) trivial
    have hrec : env.HasType U Δ0
        (appN (.const `Nat.rec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.app (.bvar 3) (.bvar 0)) := by
      have h := VEnv.IsDefEq.appDF (.appDF (.appDF (.appDF hR (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
      simpa [VEnv.HasType, appN, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
    have hs1 : env.HasType U Δ0 (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (natSuccV (.bvar 1)))) := by
      have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ0) (.succ .zero))
        (VEnv.IsDefEq.bvar .zero)
      simpa [VEnv.HasType, Δ0, succMinorTy, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift, VExpr.liftN, liftVar] using h
    have h := VEnv.IsDefEq.appDF hs1 hrec
    simpa [VEnv.HasType, appN, natSuccV, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  have hbL1 := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy (.lamDF (natTy_hasType hN _) h_lhs0))) (dblC_hasType hN Γ)
  have hbR1 := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy (.lamDF (natTy_hasType hN _) h_rhs0))) (dblC_hasType hN Γ)
  let zTy1 : VExpr := .app dblC natZeroV
  let sTy1 : VExpr := .forallE natTy (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1))))
  have h_sTy1 : env.HasType U (zTy1 :: Γ) sTy1
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
    .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF (dblC_hasType hN _) (.bvar .zero))
        (.appDF (dblC_hasType hN _) (.appDF (natSucc_hasType hN _) (.bvar (.succ .zero)))))
  let Δ1 := natTy :: sTy1 :: zTy1 :: Γ
  have h_lhs1 : env.HasType U Δ1
      (appN (.const `Nat.rec [.succ .zero]) [dblC, .bvar 2, .bvar 1, natSuccV (.bvar 0)])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ1 (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _)) (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero))) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs1 : env.HasType U Δ1
      (appN (.bvar 1) [.bvar 0, appN (.const `Nat.rec [.succ .zero]) [dblC, .bvar 2, .bvar 1, .bvar 0]])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ1 (u := .succ .zero) trivial
    have hrec : env.HasType U Δ1
        (appN (.const `Nat.rec [.succ .zero]) [dblC, .bvar 2, .bvar 1, .bvar 0])
        (.app dblC (.bvar 0)) := by
      have h := VEnv.IsDefEq.appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
      simpa [VEnv.HasType, appN, dblC, natTy, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
    have hs1 : env.HasType U Δ1 (.app (.bvar 1) (.bvar 0))
        (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1)))) := by
      have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ1) (.succ .zero))
        (VEnv.IsDefEq.bvar .zero)
      simpa [VEnv.HasType, Δ1, sTy1, dblC, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift, VExpr.liftN, liftVar] using h
    have h := VEnv.IsDefEq.appDF hs1 hrec
    simpa [VEnv.HasType, appN, dblC, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  have hbL2 := VEnv.IsDefEq.beta (.lamDF h_sTy1 (.lamDF (natTy_hasType hN _) h_lhs1)) (dblZ_hasType hN Γ)
  have hbR2 := VEnv.IsDefEq.beta (.lamDF h_sTy1 (.lamDF (natTy_hasType hN _) h_rhs1)) (dblZ_hasType hN Γ)
  let Δ2 := natTy :: sTy1 :: Γ
  have h_lhs2 : env.HasType U Δ2
      (appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, .bvar 1, natSuccV (.bvar 0)])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ2 (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _)) (dblZ_hasType hN _))
      (.bvar (.succ .zero))) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs2 : env.HasType U Δ2
      (appN (.bvar 1) [.bvar 0, appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, .bvar 1, .bvar 0]])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ2 (u := .succ .zero) trivial
    have hrec : env.HasType U Δ2
        (appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, .bvar 1, .bvar 0])
        (.app dblC (.bvar 0)) := by
      have h := VEnv.IsDefEq.appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _))
        (dblZ_hasType hN _)) (.bvar (.succ .zero))) (.bvar .zero)
      simpa [VEnv.HasType, appN, dblC, natTy, natZeroV, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
    have hs1 : env.HasType U Δ2 (.app (.bvar 1) (.bvar 0))
        (.forallE (.app dblC (.bvar 0)) (.app dblC (natSuccV (.bvar 1)))) := by
      have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ2) (.succ .zero))
        (VEnv.IsDefEq.bvar .zero)
      simpa [VEnv.HasType, Δ2, sTy1, dblC, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift, VExpr.liftN, liftVar] using h
    have h := VEnv.IsDefEq.appDF hs1 hrec
    simpa [VEnv.HasType, appN, dblC, natTy, natZeroV, natSuccV, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  have hbL3 := VEnv.IsDefEq.beta (.lamDF (natTy_hasType hN _) h_lhs2) (dblS_hasType hN Γ)
  have hbR3 := VEnv.IsDefEq.beta (.lamDF (natTy_hasType hN _) h_rhs2) (dblS_hasType hN Γ)
  let Δ3 := natTy :: Γ
  have h_lhs3 : env.HasType U Δ3
      (appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, dblS, natSuccV (.bvar 0)])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ3 (u := .succ .zero) trivial
    exact .appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _)) (dblZ_hasType hN _))
      (dblS_hasType hN _)) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs3 : env.HasType U Δ3
      (appN dblS [.bvar 0, appN (.const `Nat.rec [.succ .zero]) [dblC, natZeroV, dblS, .bvar 0]])
      (.app dblC (natSuccV (.bvar 0))) := by
    have hR := natRec_hasType (U := U) hN Δ3 (u := .succ .zero) trivial
    have hrec := VEnv.IsDefEq.appDF (.appDF (.appDF (.appDF hR (dblC_hasType hN _))
      (dblZ_hasType hN _)) (dblS_hasType hN _)) (.bvar .zero)
    exact .appDF (.appDF (dblS_hasType hN _) (.bvar .zero)) hrec
  have hbL4 := VEnv.IsDefEq.beta h_lhs3 (unary_hasType hN Γ n)
  have hbR4 := VEnv.IsDefEq.beta h_rhs3 (unary_hasType hN Γ n)
  have hL := (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbL1 (dblZ_hasType hN Γ)) (dblS_hasType hN Γ)) (unary_hasType hN Γ n)).trans
    ((VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbL2 (dblS_hasType hN Γ)) (unary_hasType hN Γ n)).trans
      ((VEnv.IsDefEq.appDF hbL3 (unary_hasType hN Γ n)).trans hbL4))
  have hR := (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbR1 (dblZ_hasType hN Γ)) (dblS_hasType hN Γ)) (unary_hasType hN Γ n)).trans
    ((VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hbR2 (dblS_hasType hN Γ)) (unary_hasType hN Γ n)).trans
      ((VEnv.IsDefEq.appDF hbR3 (unary_hasType hN Γ n)).trans hbR4))
  have hStep0 : env.IsDefEq U Γ (.app dblV (natSuccV ((Nat.repeat natSuccV n natZeroV))))
      (appN dblS [(Nat.repeat natSuccV n natZeroV), .app dblV ((Nat.repeat natSuccV n natZeroV))]) (.app dblC (natSuccV ((Nat.repeat natSuccV n natZeroV)))) := by
    have h := hL.symm.trans (h4.trans hR)
    simpa [dblV, appN, dblC, dblS, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV,
      VExpr.inst, VExpr.instVar, VExpr.liftN, (repeatSucc_closed n).instN_eq (Nat.zero_le _)] using h
  have hStep : env.IsDefEq U Γ (.app dblV (natSuccV ((Nat.repeat natSuccV n natZeroV))))
      (appN dblS [(Nat.repeat natSuccV n natZeroV), .app dblV ((Nat.repeat natSuccV n natZeroV))]) natTy :=
    .defeqDF (dblC_beta hN Γ (.appDF (natSucc_hasType hN Γ) (unary_hasType hN Γ n))) hStep0
  have h_dblS_body : env.HasType U (natTy :: natTy :: Γ) (natSuccV (natSuccV (.bvar 0))) natTy :=
    .appDF (natSucc_hasType hN _) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_dblS_lam : env.HasType U (natTy :: Γ) (.lam natTy (natSuccV (natSuccV (.bvar 0)))) (.forallE natTy natTy) :=
    .lamDF (natTy_hasType hN _) h_dblS_body
  have h_arg : env.HasType U Γ (.app dblV ((Nat.repeat natSuccV n natZeroV))) natTy := .appDF (dblV_hasType hN Γ) (unary_hasType hN Γ n)
  have hs1 : env.IsDefEq U Γ (appN dblS [(Nat.repeat natSuccV n natZeroV), .app dblV ((Nat.repeat natSuccV n natZeroV))])
      (.app (.lam natTy (natSuccV (natSuccV (.bvar 0)))) (.app dblV ((Nat.repeat natSuccV n natZeroV)))) natTy := by
    have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.beta h_dblS_lam (unary_hasType hN Γ n)) h_arg
    simpa [appN, dblS, natTy, natSuccV, VExpr.inst, VExpr.instVar] using h
  have hs2 : env.IsDefEq U Γ (.app (.lam natTy (natSuccV (natSuccV (.bvar 0)))) (.app dblV ((Nat.repeat natSuccV n natZeroV))))
      (natSuccV (natSuccV (.app dblV ((Nat.repeat natSuccV n natZeroV))))) natTy := by
    have h := VEnv.IsDefEq.beta (.appDF (natSucc_hasType hN _) (.appDF (natSucc_hasType hN _) (.bvar .zero))) h_arg
    simpa [natTy, natSuccV, VExpr.inst, VExpr.instVar] using h
  exact hStep.trans (hs1.trans hs2)

theorem dbl_unary_p {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) (n : Nat) :
    env.IsDefEq U Γ (.app dblV ((Nat.repeat natSuccV n natZeroV))) ((Nat.repeat natSuccV (2 * n) natZeroV)) natTy := by
  induction n with
  | zero => exact dbl_zero (U := U) hN Γ
  | succ n ih =>
    have h1 := dbl_succ (U := U) hN Γ n
    have h2 : env.IsDefEq U Γ (natSuccV (natSuccV (.app dblV ((Nat.repeat natSuccV n natZeroV)))))
        (natSuccV (natSuccV ((Nat.repeat natSuccV (2 * n) natZeroV)))) natTy :=
      .appDF (natSucc_hasType hN Γ) (.appDF (natSucc_hasType hN Γ) ih)
    have heq : natSuccV (natSuccV ((Nat.repeat natSuccV (2 * n) natZeroV))) = (Nat.repeat natSuccV (2 * (n + 1)) natZeroV) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl
    rw [heq] at h2
    exact h1.trans h2

theorem natB_defeq_unary_p {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) (n : Nat) :
    env.IsDefEq U Γ (natB n) (Nat.repeat natSuccV n natZeroV) natTy := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hlt : n < natUnaryBelow
    · rw [natB_lt hlt]; exact unary_hasType hN Γ n
    · have hge : natUnaryBelow ≤ n := by omega
      have hh : n / 2 < n := Nat.div_lt_self (by unfold natUnaryBelow at hge; omega) (by decide)
      have hq := ih (n / 2) hh
      have hd := (VEnv.IsDefEq.appDF (dblV_hasType hN Γ) hq).trans (dbl_unary_p (U := U) hN Γ (n / 2))
      rw [natB_ge hge]
      split
      · rename_i hmod
        rwa [show 2 * (n / 2) = n by omega] at hd
      · rename_i hmod
        have hs : env.IsDefEq U Γ (natSuccV (.app dblV (natB (n / 2))))
            (natSuccV (Nat.repeat natSuccV (2 * (n / 2)) natZeroV)) natTy :=
          VEnv.IsDefEq.appDF (natSucc_hasType hN Γ) hd
        have heq : natSuccV (Nat.repeat natSuccV (2 * (n / 2)) natZeroV) = Nat.repeat natSuccV n natZeroV := by
          have hk : n = 2 * (n / 2) + 1 := by omega
          conv => rhs; rw [hk]
          rfl
        rwa [heq] at hs

theorem natB_hasType_p {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) (n : Nat) :
    env.HasType U Γ (natB n) natTy :=
  (natB_defeq_unary_p hN Γ n).trans (natB_defeq_unary_p hN Γ n).symm

theorem natB_succ_p {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) (n : Nat) :
    env.IsDefEq U Γ (natSuccV (natB n)) (natB (n + 1)) natTy :=
  (VEnv.IsDefEq.appDF (natSucc_hasType hN Γ) (natB_defeq_unary_p hN Γ n)).trans
    (natB_defeq_unary_p hN Γ (n + 1)).symm

theorem natRec_succ_closed {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) {u : VLevel} (hu : u.WF U) {C z s a : VExpr}
    (hCc : C.ClosedN 0) (hzc : z.ClosedN 0) (hsc : s.ClosedN 0) (hac : a.ClosedN 0)
    (hC : ∀ Δ, env.HasType U Δ C (motTy u)) (hz : ∀ Δ, env.HasType U Δ z (.app C natZeroV))
    (hs : ∀ Δ, env.HasType U Δ s
      (.forallE natTy (.forallE (.app C (.bvar 0)) (.app C (natSuccV (.bvar 1))))))
    (ha : env.HasType U Γ a natTy) :
    env.IsDefEq U Γ (appN (.const `Nat.rec [u]) [C, z, s, natSuccV a])
      (appN s [a, appN (.const `Nat.rec [u]) [C, z, s, a]]) (.app C (natSuccV a)) := by
  have lC : ∀ n j, C.liftN n j = C := fun _ _ => hCc.liftN_eq (Nat.zero_le _)
  have iC : ∀ e j, C.inst e j = C := fun _ _ => hCc.instN_eq (Nat.zero_le _)
  have lz : ∀ n j, z.liftN n j = z := fun _ _ => hzc.liftN_eq (Nat.zero_le _)
  have iz : ∀ e j, z.inst e j = z := fun _ _ => hzc.instN_eq (Nat.zero_le _)
  have ls : ∀ n j, s.liftN n j = s := fun _ _ => hsc.liftN_eq (Nat.zero_le _)
  have is : ∀ e j, s.inst e j = s := fun _ _ => hsc.instN_eq (Nat.zero_le _)
  have ia : ∀ e j, a.inst e j = a := fun _ _ => hac.instN_eq (Nat.zero_le _)
  let R : VExpr := .const `Nat.rec [u]
  have hRt (Δ : List VExpr) := natRec_hasType (U := U) hN Δ hu
  -- the rule, instantiated at `u`
  have hwf : ∀ l ∈ ([u] : List VLevel), l.WF U := by
    intro l hl; rw [List.mem_singleton.mp hl]; exact hu
  have hI1 := VEnv.IsDefEq.extra (uvars := U) (Γ := Γ) (natIn_consts hN).2.2.2.2.2 hwf rfl
  rw [natBlock_iota1_eq] at hI1
  let L0 : VExpr := appN R [.bvar 3, .bvar 2, .bvar 1, natSuccV (.bvar 0)]
  let R0 : VExpr := appN (.bvar 1) [.bvar 0, appN R [.bvar 3, .bvar 2, .bvar 1, .bvar 0]]
  have hI1' : env.IsDefEq U Γ
      (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy L0))))
      (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy R0))))
      (.forallE (motTy u) (.forallE zeroMinorTy (.forallE succMinorTy (.forallE natTy
        (.app (.bvar 3) (natSuccV (.bvar 0))))))) := by
    simpa [VEnv.HasType, VExpr.instL, motTy, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, appN, L0, R0, R,
      VLevel.inst] using hI1
  -- contexts of the rule's binders (no C yet)
  have h_zTy : env.HasType U (motTy u :: Γ) zeroMinorTy (.sort u) := by
    have h0 : env.HasType U (motTy u :: Γ) (.bvar 0) (motTy u) := .bvar .zero
    exact .appDF h0 (natZero_hasType hN _)
  have h_sTy : env.HasType U (zeroMinorTy :: motTy u :: Γ) succMinorTy
      (.sort (.imax (.succ .zero) (.imax u u))) := by
    have hb2 : env.HasType U (natTy :: zeroMinorTy :: motTy u :: Γ) (.bvar 2) (motTy u) :=
      .bvar (.succ (.succ .zero))
    have hb3 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy u :: Γ)
        (.bvar 3) (motTy u) := .bvar (.succ (.succ (.succ .zero)))
    have hb1 : env.HasType U (.app (.bvar 2) (.bvar 0) :: natTy :: zeroMinorTy :: motTy u :: Γ)
        (.bvar 1) natTy := .bvar (.succ .zero)
    exact .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF hb2 (.bvar .zero)) (.appDF hb3 (.appDF (natSucc_hasType hN _) hb1)))
  let Δ0 := natTy :: succMinorTy :: zeroMinorTy :: motTy u :: Γ
  have h_lhs0 : env.HasType U Δ0 L0 (.app (.bvar 3) (natSuccV (.bvar 0))) :=
    .appDF (.appDF (.appDF (.appDF (hRt Δ0) (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs0 : env.HasType U Δ0 R0 (.app (.bvar 3) (natSuccV (.bvar 0))) := by
    have hrec : env.HasType U Δ0 (appN R [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.app (.bvar 3) (.bvar 0)) := by
      have h := VEnv.IsDefEq.appDF (.appDF (.appDF (.appDF (hRt Δ0) (.bvar (.succ (.succ (.succ .zero)))))
        (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
      simpa [VEnv.HasType, appN, R, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
    have hs1 : env.HasType U Δ0 (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (natSuccV (.bvar 1)))) := by
      have h := VEnv.IsDefEq.appDF (VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ0) (.succ .zero))
        (VEnv.IsDefEq.bvar .zero)
      simpa [VEnv.HasType, Δ0, succMinorTy, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift,
        VExpr.liftN, liftVar] using h
    have h := VEnv.IsDefEq.appDF hs1 hrec
    simpa [VEnv.HasType, R0, appN, natSuccV, VExpr.inst, VExpr.instVar, VExpr.liftN] using h
  -- after C
  let zTy1 : VExpr := .app C natZeroV
  let sTy1 : VExpr := .forallE natTy (.forallE (.app C (.bvar 0)) (.app C (natSuccV (.bvar 1))))
  let L1 : VExpr := appN R [C, .bvar 2, .bvar 1, natSuccV (.bvar 0)]
  let R1 : VExpr := appN (.bvar 1) [.bvar 0, appN R [C, .bvar 2, .bvar 1, .bvar 0]]
  have hbL1 : env.IsDefEq U Γ (.app (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy L0)))) C)
      (.lam zTy1 (.lam sTy1 (.lam natTy L1)))
      (.forallE zTy1 (.forallE sTy1 (.forallE natTy (.app C (natSuccV (.bvar 0)))))) := by
    have h := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy (.lamDF (natTy_hasType hN _) h_lhs0))) (hC Γ)
    simpa [VEnv.HasType, zTy1, sTy1, L1, L0, R, appN, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VExpr.inst,
      VExpr.instVar, lC] using h
  have hbR1 : env.IsDefEq U Γ (.app (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy R0)))) C)
      (.lam zTy1 (.lam sTy1 (.lam natTy R1)))
      (.forallE zTy1 (.forallE sTy1 (.forallE natTy (.app C (natSuccV (.bvar 0)))))) := by
    have h := VEnv.IsDefEq.beta (.lamDF h_zTy (.lamDF h_sTy (.lamDF (natTy_hasType hN _) h_rhs0))) (hC Γ)
    simpa [VEnv.HasType, zTy1, sTy1, R1, R0, R, appN, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VExpr.inst,
      VExpr.instVar, lC] using h
  have h_sTy1 : env.HasType U (zTy1 :: Γ) sTy1 (.sort (.imax (.succ .zero) (.imax u u))) :=
    .forallEDF (natTy_hasType hN _)
      (.forallEDF (.appDF (hC _) (.bvar .zero)) (.appDF (hC _) (.appDF (natSucc_hasType hN _) (.bvar (.succ .zero)))))
  let Δ1 := natTy :: sTy1 :: zTy1 :: Γ
  have hb2_1 : env.HasType U Δ1 (.bvar 2) zTy1 := by
    have h := VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ1) (.succ (.succ .zero))
    simpa [VEnv.HasType, Δ1, zTy1, natZeroV, VExpr.lift, VExpr.liftN, lC] using h
  have hb1_1 : env.HasType U Δ1 (.bvar 1) sTy1 := by
    have h := VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ1) (.succ .zero)
    simpa [VEnv.HasType, Δ1, sTy1, natTy, natSuccV, VExpr.lift, VExpr.liftN, liftVar, lC] using h
  -- `Nat.rec C` at any context, with its type cleaned
  have hRC (Δ : List VExpr) : env.HasType U Δ (.app R C)
      (.forallE zTy1 (.forallE sTy1 (.forallE natTy (.app C (.bvar 0))))) := by
    have h := VEnv.IsDefEq.appDF (hRt Δ) (hC Δ)
    simpa [VEnv.HasType, zTy1, sTy1, R, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VExpr.inst, VExpr.instVar,
      lC] using h
  have hrec1 (Δ : List VExpr) (zz ss : VExpr) (hzz : env.HasType U Δ zz zTy1) (hss : env.HasType U Δ ss sTy1)
      (nn : VExpr) (hnn : env.HasType U Δ nn natTy) :
      env.HasType U Δ (appN R [C, zz, ss, nn]) (.app C nn) := by
    have h1 := VEnv.IsDefEq.appDF (hRC Δ) hzz
    have h1' : env.HasType U Δ (.app (.app R C) zz) (.forallE sTy1 (.forallE natTy (.app C (.bvar 0)))) := by
      simpa [VEnv.HasType, sTy1, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] using h1
    have h2 := VEnv.IsDefEq.appDF h1' hss
    have h2' : env.HasType U Δ (.app (.app (.app R C) zz) ss) (.forallE natTy (.app C (.bvar 0))) := by
      simpa [VEnv.HasType, natTy, VExpr.inst, VExpr.instVar, iC] using h2
    have h3 := VEnv.IsDefEq.appDF h2' hnn
    simpa [VEnv.HasType, appN, VExpr.inst, VExpr.instVar, iC] using h3
  have hsApp (Δ : List VExpr) (ss : VExpr) (hss : env.HasType U Δ ss sTy1) (nn : VExpr)
      (hnn : env.HasType U Δ nn natTy) (rr : VExpr) (hrr : env.HasType U Δ rr (.app C nn)) :
      env.HasType U Δ (appN ss [nn, rr]) (.app C (natSuccV nn)) := by
    have h1 := VEnv.IsDefEq.appDF hss hnn
    have h1' : env.HasType U Δ (.app ss nn) (.forallE (.app C nn) (.app C (natSuccV nn.lift))) := by
      simpa [VEnv.HasType, sTy1, natTy, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift, iC] using h1
    have h2 := VEnv.IsDefEq.appDF h1' hrr
    simpa [VEnv.HasType, appN, natSuccV, VExpr.inst, VExpr.instVar, VExpr.lift, iC, VExpr.inst_liftN] using h2
  have h_lhs1 : env.HasType U Δ1 L1 (.app C (natSuccV (.bvar 0))) :=
    hrec1 Δ1 _ _ hb2_1 hb1_1 _ (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs1 : env.HasType U Δ1 R1 (.app C (natSuccV (.bvar 0))) :=
    hsApp Δ1 (.bvar 1) hb1_1 (.bvar 0) (.bvar .zero) _ (hrec1 Δ1 _ _ hb2_1 hb1_1 _ (.bvar .zero))
  -- after z
  let L2 : VExpr := appN R [C, z, .bvar 1, natSuccV (.bvar 0)]
  let R2 : VExpr := appN (.bvar 1) [.bvar 0, appN R [C, z, .bvar 1, .bvar 0]]
  have hbL2 : env.IsDefEq U Γ (.app (.lam zTy1 (.lam sTy1 (.lam natTy L1))) z) (.lam sTy1 (.lam natTy L2))
      (.forallE sTy1 (.forallE natTy (.app C (natSuccV (.bvar 0))))) := by
    have h := VEnv.IsDefEq.beta (.lamDF h_sTy1 (.lamDF (natTy_hasType hN _) h_lhs1)) (hz Γ)
    simpa [VEnv.HasType, sTy1, L1, L2, R, appN, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC, lz] using h
  have hbR2 : env.IsDefEq U Γ (.app (.lam zTy1 (.lam sTy1 (.lam natTy R1))) z) (.lam sTy1 (.lam natTy R2))
      (.forallE sTy1 (.forallE natTy (.app C (natSuccV (.bvar 0))))) := by
    have h := VEnv.IsDefEq.beta (.lamDF h_sTy1 (.lamDF (natTy_hasType hN _) h_rhs1)) (hz Γ)
    simpa [VEnv.HasType, sTy1, R1, R2, R, appN, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC, lz] using h
  let Δ2 := natTy :: sTy1 :: Γ
  have hb1_2 : env.HasType U Δ2 (.bvar 1) sTy1 := by
    have h := VEnv.IsDefEq.bvar (env := env) (uvars := U) (Γ := Δ2) (.succ .zero)
    simpa [VEnv.HasType, Δ2, sTy1, natTy, natSuccV, VExpr.lift, VExpr.liftN, liftVar, lC] using h
  have h_lhs2 : env.HasType U Δ2 L2 (.app C (natSuccV (.bvar 0))) :=
    hrec1 Δ2 _ _ (hz _) hb1_2 _ (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs2 : env.HasType U Δ2 R2 (.app C (natSuccV (.bvar 0))) :=
    hsApp Δ2 (.bvar 1) hb1_2 (.bvar 0) (.bvar .zero) _ (hrec1 Δ2 _ _ (hz _) hb1_2 _ (.bvar .zero))
  -- after s
  let L3 : VExpr := appN R [C, z, s, natSuccV (.bvar 0)]
  let R3 : VExpr := appN s [.bvar 0, appN R [C, z, s, .bvar 0]]
  have hbL3 : env.IsDefEq U Γ (.app (.lam sTy1 (.lam natTy L2)) s) (.lam natTy L3)
      (.forallE natTy (.app C (natSuccV (.bvar 0)))) := by
    have h := VEnv.IsDefEq.beta (.lamDF (natTy_hasType hN _) h_lhs2) (hs Γ)
    simpa [VEnv.HasType, L2, L3, R, appN, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC, iz, ls] using h
  have hbR3 : env.IsDefEq U Γ (.app (.lam sTy1 (.lam natTy R2)) s) (.lam natTy R3)
      (.forallE natTy (.app C (natSuccV (.bvar 0)))) := by
    have h := VEnv.IsDefEq.beta (.lamDF (natTy_hasType hN _) h_rhs2) (hs Γ)
    simpa [VEnv.HasType, R2, R3, R, appN, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC, iz, ls] using h
  let Δ3 := natTy :: Γ
  have h_lhs3 : env.HasType U Δ3 L3 (.app C (natSuccV (.bvar 0))) :=
    hrec1 Δ3 _ _ (hz _) (hs _) _ (.appDF (natSucc_hasType hN _) (.bvar .zero))
  have h_rhs3 : env.HasType U Δ3 R3 (.app C (natSuccV (.bvar 0))) :=
    hsApp Δ3 s (hs _) (.bvar 0) (.bvar .zero) _ (hrec1 Δ3 _ _ (hz _) (hs _) _ (.bvar .zero))
  -- after a
  have hbL4 : env.IsDefEq U Γ (.app (.lam natTy L3) a) (appN R [C, z, s, natSuccV a]) (.app C (natSuccV a)) := by
    have h := VEnv.IsDefEq.beta h_lhs3 ha
    simpa [VEnv.HasType, L3, R, appN, natSuccV, VExpr.inst, VExpr.instVar, iC, iz, is] using h
  have hbR4 : env.IsDefEq U Γ (.app (.lam natTy R3) a) (appN s [a, appN R [C, z, s, a]]) (.app C (natSuccV a)) := by
    have h := VEnv.IsDefEq.beta h_rhs3 ha
    simpa [VEnv.HasType, R3, R, appN, natSuccV, VExpr.inst, VExpr.instVar, iC, iz, is] using h
  -- assemble: rule applied to C z s a, both sides beta-reduced
  have hA1 := VEnv.IsDefEq.appDF hI1' (hC Γ)
  have hA1' : env.IsDefEq U Γ
      (.app (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy L0)))) C)
      (.app (.lam (motTy u) (.lam zeroMinorTy (.lam succMinorTy (.lam natTy R0)))) C)
      (.forallE zTy1 (.forallE sTy1 (.forallE natTy (.app C (natSuccV (.bvar 0)))))) := by
    simpa [VEnv.HasType, zTy1, sTy1, zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VExpr.inst, VExpr.instVar, lC]
      using hA1
  have hA2 := VEnv.IsDefEq.appDF hA1' (hz Γ)
  simp [sTy1, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] at hA2
  have hA3 := VEnv.IsDefEq.appDF hA2 (hs Γ)
  simp [VExpr.inst, VExpr.instVar, iC] at hA3
  have hA4 := VEnv.IsDefEq.appDF hA3 ha
  simp [VExpr.inst, VExpr.instVar, iC] at hA4
  have hL1 := VEnv.IsDefEq.appDF hbL1 (hz Γ)
  simp [sTy1, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] at hL1
  have hL2 := VEnv.IsDefEq.appDF hL1 (hs Γ)
  simp [VExpr.inst, VExpr.instVar, iC] at hL2
  have hL3 := VEnv.IsDefEq.appDF hL2 ha
  simp [VExpr.inst, VExpr.instVar, iC] at hL3
  have hM1 := VEnv.IsDefEq.appDF hbL2 (hs Γ)
  simp [natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] at hM1
  have hM2 := VEnv.IsDefEq.appDF hM1 ha
  simp [VExpr.inst, VExpr.instVar, iC] at hM2
  have hN1 := VEnv.IsDefEq.appDF hbL3 ha
  simp [natSuccV, VExpr.inst, VExpr.instVar, iC] at hN1
  have hL := hL3.trans (hM2.trans (hN1.trans hbL4))
  have hR1 := VEnv.IsDefEq.appDF hbR1 (hz Γ)
  simp [sTy1, natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] at hR1
  have hR2 := VEnv.IsDefEq.appDF hR1 (hs Γ)
  simp [VExpr.inst, VExpr.instVar, iC] at hR2
  have hR3 := VEnv.IsDefEq.appDF hR2 ha
  simp [VExpr.inst, VExpr.instVar, iC] at hR3
  have hP1 := VEnv.IsDefEq.appDF hbR2 (hs Γ)
  simp [natTy, natSuccV, VExpr.inst, VExpr.instVar, iC] at hP1
  have hP2 := VEnv.IsDefEq.appDF hP1 ha
  simp [VExpr.inst, VExpr.instVar, iC] at hP2
  have hQ1 := VEnv.IsDefEq.appDF hbR3 ha
  simp [natSuccV, VExpr.inst, VExpr.instVar, iC] at hQ1
  have hR := hR3.trans (hP2.trans (hQ1.trans hbR4))
  exact hL.symm.trans (hA4.trans hR)

theorem natB_iota_succ_closed_s {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) {u : VLevel} (hu : u.WF U) {C z s : VExpr}
    (hCc : C.ClosedN 0) (hzc : z.ClosedN 0) (hsc : s.ClosedN 0)
    (hC : ∀ Δ, env.HasType U Δ C (motTy u)) (hz : ∀ Δ, env.HasType U Δ z (.app C natZeroV))
    (hs : ∀ Δ, env.HasType U Δ s
      (.forallE natTy (.forallE (.app C (.bvar 0)) (.app C (natSuccV (.bvar 1)))))) (n : Nat) :
    env.IsDefEq U Γ (appN (.const `Nat.rec [u]) [C, z, s, natB (n + 1)])
      (appN s [natB n, appN (.const `Nat.rec [u]) [C, z, s, natB n]]) (.app C (natB (n + 1))) := by
  have iC : ∀ e j, C.inst e j = C := fun _ _ => hCc.instN_eq (Nat.zero_le _)
  have lC : ∀ n j, C.liftN n j = C := fun _ _ => hCc.liftN_eq (Nat.zero_le _)
  have hsucc := natB_succ_p (U := U) hN Γ n
  have hRC : env.HasType U Γ (appN (.const `Nat.rec [u]) [C, z, s]) (.forallE natTy (.app C (.bvar 0))) := by
    have h1 := VEnv.IsDefEq.appDF (natRec_hasType (U := U) hN Γ hu) (hC Γ)
    simp [zeroMinorTy, succMinorTy, natTy, natZeroV, natSuccV, VExpr.inst, VExpr.instVar, lC] at h1
    have h2 := VEnv.IsDefEq.appDF h1 (hz Γ)
    simp [VExpr.inst, VExpr.instVar, iC] at h2
    have h3 := VEnv.IsDefEq.appDF h2 (hs Γ)
    simpa [VEnv.HasType, appN, natTy, VExpr.inst, VExpr.instVar, iC] using h3
  have hcong := VEnv.IsDefEq.appDF hRC hsucc.symm
  have hcong' : env.IsDefEq U Γ (appN (.const `Nat.rec [u]) [C, z, s, natB (n + 1)])
      (appN (.const `Nat.rec [u]) [C, z, s, natSuccV (natB n)]) (.app C (natB (n + 1))) := by
    simpa [VEnv.HasType, appN, VExpr.inst, VExpr.instVar, iC] using hcong
  have hiota := natRec_succ_closed (U := U) hN Γ hu hCc hzc hsc (natB_closed n) hC hz hs
    (natB_hasType_p hN Γ n)
  have hty : env.IsDefEq U Γ (.app C (natSuccV (natB n))) (.app C (natB (n + 1))) (.sort u) := by
    have h := VEnv.IsDefEq.appDF (hC Γ) hsucc
    simpa [VEnv.HasType, motTy, natTy, VExpr.inst] using h
  exact hcong'.trans (.defeqDF hty hiota)

theorem dbl_unary {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.IsDefEq U Γ (.app dblV (Nat.repeat natSuccV n natZeroV)) (Nat.repeat natSuccV (2 * n) natZeroV) natTy :=
  dbl_unary_p hN Γ n

/-- The meaning lemma: the kernel's `nat_lit_to_constructor` chain, by the Nat block's iota alone. -/
theorem natB_defeq_unary {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.IsDefEq U Γ (natB n) (Nat.repeat natSuccV n natZeroV) natTy := natB_defeq_unary_p hN Γ n

theorem natB_hasType {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.HasType U Γ (natB n) natTy := natB_hasType_p hN Γ n

theorem natB_succ {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : NatIn env) (n : Nat) :
    env.IsDefEq U Γ (natSuccV (natB n)) (natB (n + 1)) natTy := natB_succ_p hN Γ n

theorem natB_val {V : Type u} [SetTheory V] {M : CInterp V} {env : VEnv} (hM : IsModel M env)
    (hN : NatIn env) {Γ : List VExpr} {ls : List Nat} {ρ : List V} (hρ : Sat M ls Γ ρ) (n : Nat) :
    interp M ls (natB n) ρ = interp M ls (Nat.repeat natSuccV n natZeroV) ρ :=
  (hM.sound (natB_defeq_unary (U := ls.length) hN n) ls ρ hρ).1

/-- For hand-built exhibits: closed motive and minors typed in every context, no `Closed env`. -/
theorem natB_iota_succ_closed {env : VEnv} {U : Nat} (hN : NatIn env) (Γ : List VExpr) {u : VLevel}
    (hu : u.WF U) {C z s : VExpr} (hCc : C.ClosedN 0) (hzc : z.ClosedN 0) (hsc : s.ClosedN 0)
    (hC : ∀ Δ, env.HasType U Δ C (.forallE natTy (.sort u))) (hz : ∀ Δ, env.HasType U Δ z (.app C natZeroV))
    (hs : ∀ Δ, env.HasType U Δ s (.forallE natTy (.forallE (.app C (.bvar 0)) (.app C (natSuccV (.bvar 1))))))
    (n : Nat) :
    env.IsDefEq U Γ (appN (.const ``Nat.rec [u]) [C, z, s, natB (n + 1)])
      (appN s [natB n, appN (.const ``Nat.rec [u]) [C, z, s, natB n]]) (.app C (natB (n + 1))) :=
  natB_iota_succ_closed_s hN Γ hu hCc hzc hsc hC hz hs n

theorem strCore_char {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.const ``Char []) (.sort (.succ .zero)) :=
  .constDF (hC (``Char, ⟨0, .sort (.succ .zero)⟩) (by simp [strCoreConsts])) nofun nofun rfl .nil

theorem strCore_nil {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.const ``List.nil [.zero])
      (.forallE (.sort (.succ .zero)) (.app (.const ``List [.zero]) (.bvar 0))) := by
  have h := hC (``List.nil, ⟨1, .forallE (.sort (.succ (.param 0))) (.app (.const ``List [.param 0]) (.bvar 0))⟩)
    (by simp [strCoreConsts])
  have := VEnv.IsDefEq.constDF (uvars := U) (Γ := Γ) (h : env.constants ``List.nil = _)
    (ls := [.zero]) (ls' := [.zero]) (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons (VLevel.equiv_def'.2 rfl) .nil)
  exact this

theorem strCore_cons {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.const ``List.cons [.zero])
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
        (.forallE (.app (.const ``List [.zero]) (.bvar 1)) (.app (.const ``List [.zero]) (.bvar 2))))) := by
  have h := hC (``List.cons, ⟨1, .forallE (.sort (.succ (.param 0))) (.forallE (.bvar 0)
      (.forallE (.app (.const ``List [.param 0]) (.bvar 1)) (.app (.const ``List [.param 0]) (.bvar 2))))⟩)
    (by simp [strCoreConsts])
  have := VEnv.IsDefEq.constDF (uvars := U) (Γ := Γ) (h : env.constants ``List.cons = _)
    (ls := [.zero]) (ls' := [.zero]) (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons (VLevel.equiv_def'.2 rfl) .nil)
  exact this

theorem strCore_ofNat {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.const ``Char.ofNat []) (.forallE natTy (.const ``Char [])) :=
  .constDF (hC (``Char.ofNat, ⟨0, .forallE natTy (.const ``Char [])⟩) (by simp [strCoreConsts])) nofun nofun rfl .nil

theorem strCore_ofList {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.const ``String.ofList []) (.forallE (.app (.const ``List [.zero]) (.const ``Char [])) strTy) :=
  .constDF (hC (``String.ofList, ⟨0, .forallE (.app (.const ``List [.zero]) (.const ``Char [])) strTy⟩)
    (by simp [strCoreConsts])) nofun nofun rfl .nil

theorem strCore_nilChar {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.app (.const ``List.nil [.zero]) (.const ``Char [])) lstTy :=
  .appDF (strCore_nil hC) (strCore_char hC)

theorem strCore_consChar {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) :
    env.HasType U Γ (.app (.const ``List.cons [.zero]) (.const ``Char []))
      (.forallE (.const ``Char []) (.forallE lstTy lstTy)) :=
  .appDF (strCore_cons hC) (strCore_char hC)

theorem strList_defeq {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) (hN : NatIn env) (f f' : Nat → VExpr)
    (hf : ∀ n, env.IsDefEq U Γ (f n) (f' n) natTy) : ∀ cs : List Char,
    env.IsDefEq U Γ
      (cs.foldr (init := .app (.const ``List.nil [.zero]) (.const ``Char [])) fun c e =>
        .app (.app (.app (.const ``List.cons [.zero]) (.const ``Char [])) (.app (.const ``Char.ofNat []) (f c.toNat))) e)
      (cs.foldr (init := .app (.const ``List.nil [.zero]) (.const ``Char [])) fun c e =>
        .app (.app (.app (.const ``List.cons [.zero]) (.const ``Char [])) (.app (.const ``Char.ofNat []) (f' c.toNat))) e)
      lstTy
  | [] => strCore_nilChar hC
  | c :: cs =>
    .appDF (.appDF (strCore_consChar hC) (.appDF (strCore_ofNat hC) (hf c.toNat))) (strList_defeq hC hN f f' hf cs)

theorem strG_defeq {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) (hN : NatIn env) (f f' : Nat → VExpr)
    (hf : ∀ n, env.IsDefEq U Γ (f n) (f' n) natTy) (s : String) :
    env.IsDefEq U Γ (strG f s) (strG f' s) strTy :=
  .appDF (strCore_ofList hC) (strList_defeq hC hN f f' hf s.toList)

/-- A string literal's image has type `String` (no premise beyond the seven pins and the Nat block). -/
theorem strB_hasType {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) (hN : NatIn env) (s : String) :
    env.HasType U Γ (strB s) strTy :=
  strG_defeq hC hN natB natB (fun n => natB_hasType hN n) s

/-- The meaning lemma: the image is the kernel's `string_lit_to_constructor` chain, by `natB_defeq_unary` and congruence. -/
theorem strB_defeq_strU {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : StrCore env) (hN : NatIn env) (s : String) :
    env.IsDefEq U Γ (strB s) (strU s) strTy :=
  strG_defeq hC hN natB _ (fun n => natB_defeq_unary hN n) s

/-- `SBlock.add` only grows the environment. -/
theorem SBlock.add_le' {b : SBlock} {env env' : VEnv} (hadd : b.add env = some env') : env ≤ env' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  rw [withTypes_eq] at h1
  exact (((((addFold_spec h1).2.2.1).trans (addFold_spec h2).2.2.1).trans
      (addFold_spec h3).2.2.1)).trans (le_iotaFold _ _)

theorem foldl_addDefEq_le (l : List VDefEq) (e : VEnv) : e ≤ l.foldl (fun e df => e.addDefEq df) e := by
  induction l generalizing e with
  | nil => exact .rfl
  | cons df l ih => exact VEnv.addDefEq_le.trans (ih _)

/-- Re-proved at step 2b's head (the proof reads `AdmitsK.plain` and `.nested`): an admitted environment whose record list
holds the Nat block holds the Nat block as `SBlock.add` adds it. -/
theorem AdmitsK.natIn {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK base E env rec) (h : NatRec rec) : NatIn env := by
  have mono : ∀ {e e' : VEnv}, e ≤ e' → NatIn e → NatIn e' :=
    fun hle ⟨e₀, e₁, ha, hl⟩ => ⟨e₀, e₁, ha, hl.trans hle⟩
  induction H with
  | base => exact absurd h (by decide)
  | core _ _ _ _ _ ih =>
    unfold coreRecK at h
    split at h
    · rcases List.mem_append.mp h with hr | hb
      · exact ih hr
      · have := congrArg (fun r : RBlock => r.b.uvars) (List.mem_singleton.mp hb)
        simp [natBlock, Core.nonemptyBlock, RBlock.plain] at this
    · exact ih h
  | defn _ _ _ _ hadd _ hI _ hE ih =>
    exact mono (((hI.le.trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le) (ih h)
  | thm _ _ _ hadd _ hI _ hE ih =>
    exact mono (((hI.le.trans (VEnv.addConst_le hadd)).trans VEnv.addDefEq_le).trans hE.le) (ih h)
  | opaq _ _ _ _ hadd _ hI _ hE ih => exact mono ((hI.le.trans (VEnv.addConst_le hadd)).trans hE.le) (ih h)
  | @plain E envP env env' envπ envQ rec lps nps tys recs _ b _ _ _ _ hadd _ _ _ _ hI _ hπ hE ih =>
    rcases List.mem_append.mp h with hr | hb
    · exact mono ((((hI.le.trans (SBlock.add_le' hadd)).trans (plainEnvK_le _ _ _)).trans (piEnvK_le hπ)).trans hE.le) (ih hr)
    · obtain rfl : natBlock = b := by
        have := List.mem_singleton.mp hb
        injection this
      exact ⟨env, env', hadd, ((plainEnvK_le _ _ _).trans (piEnvK_le hπ)).trans hE.le⟩
  | @nested E envP env env' envπ envQ rec lps nps tys recs _ ud b tr fams _ _ haux _ _ hadd _ _ _ _ _ _ hI _ hπ hE ih =>
    rcases List.mem_append.mp h with hr | hb
    · refine mono ?_ (ih hr)
      obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := addNested_spec hadd
      exact (hI.le.trans (((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans
        (addFold_spec h3).2.2.1).trans (foldl_addDefEq_le _ _)).trans (foldl_addDefEq_le _ _))).trans ((piEnvK_le hπ).trans hE.le)
    · exfalso
      have := congrArg (fun r : RBlock => r.tr.aux) (List.mem_singleton.mp hb)
      exact haux this.symm
  | quotU _ _ _ _ _ _ hA ih => exact mono (QuotId.addQuot_le hA) (ih h)
  | quotAgain _ _ _ ih => exact ih h

theorem trK_lit_inv {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {n : Nat} {e' : VExpr}
    (h : TrK look kv env rec Us U Γk Γ (.lit (.natVal n)) e') : e' = natB n ∧ NatRec rec := by
  cases h with | litNat hr => exact ⟨rfl, hr⟩

/-- A Nat literal's image denotes the unary chain in every model of an admitted environment. -/
theorem trK_lit_val {V : Type u} [SetTheory V] {M : CInterp V} {base : VEnv} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} {look : Name → Option (List Name × Expr)} {kv : RecView} {Us : List Name} {U : Nat}
    {Γk : List Expr} {Γ : List VExpr} {n : Nat} {e' : VExpr} {ls : List Nat} {ρ : List V}
    (H : AdmitsK base E env rec) (hM : IsModel M env) (hρ : Sat M ls Γ ρ)
    (h : TrK look kv env rec Us U Γk Γ (.lit (.natVal n)) e') :
    interp M ls e' ρ = interp M ls (Nat.repeat natSuccV n natZeroV) ρ := by
  obtain ⟨rfl, hr⟩ := trK_lit_inv h
  exact natB_val hM (H.natIn hr) hρ n

theorem addConst_of_fresh {e : VEnv} {n : Name} {ci : VConstant} (h : e.constants n = none) :
    e.addConst n ci = some (e.addClo n ci) := by
  unfold VEnv.addConst VEnv.addClo
  rw [h]

theorem addClo_le {e : VEnv} {n : Name} {ci : VConstant} (h : e.constants n = none) :
    e ≤ e.addClo n ci := by
  refine ⟨fun {m a} hm => ?_, fun hd => hd⟩
  show (if n = m then some ci else e.constants m) = some a
  split
  · next hnm => subst hnm; rw [h] at hm; cases hm
  · exact hm

theorem tableEnv_le {base env : VEnv} {tbl : List (Name × VConstant)} (hb : base ≤ env)
    (ht : ∀ p ∈ tbl, env.constants p.1 = some p.2) : tableEnv base tbl ≤ env := by
  refine ⟨fun {m a} hm => ?_, fun hd => hb.2 hd⟩
  simp only [tableEnv] at hm
  split at hm
  · next c hc =>
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hc
    have := ht (m, c) (by rw [hl]; simp)
    cases hm; exact this
  · exact hb.1 hm

theorem addFold_of_fresh : ∀ (cs : List (Name × VConstant)) (env : VEnv), (cs.map (·.1)).Nodup →
    (∀ p ∈ cs, env.constants p.1 = none) →
    addFold env cs = some (cs.foldl (fun e p => e.addClo p.1 p.2) env)
  | [], _, _, _ => rfl
  | x :: cs, env, hnd, hf => by
    rw [addFold_cons, addConst_of_fresh (hf x (.head _))]
    simp only [Option.bind_some, List.foldl_cons]
    refine addFold_of_fresh cs _ (List.nodup_cons.mp hnd).2 fun p hp => ?_
    have hne : x.1 ≠ p.1 := fun h => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨p, hp, h.symm⟩)
    show (if x.1 = p.1 then some x.2 else env.constants p.1) = none
    simp only [hne, ↓reduceIte]; exact hf p (.tail _ hp)

/-- The block step in closure form: with distinct, fresh names `SBlock.add` returns the written-out term, so a decide
never forces `SBlock.add`, `withTypes` or `addConst`. -/
theorem _root_.Soulgem.Spec.SBlock.add_of_fresh (b : SBlock) (env : VEnv)
    (hd : (b.addedConsts.map (·.1)).Nodup) (hf : ∀ p ∈ b.addedConsts, env.constants p.1 = none) :
    b.add env = some (b.addClo env) := by
  have h := addFold_of_fresh b.addedConsts env hd hf
  simp only [SBlock.addedConsts, addFold, List.foldlM_append, List.foldlM_map, List.foldl_append, List.foldl_map] at h
  unfold SBlock.add SBlock.withTypes SBlock.addClo
  simp only [SBlock.addedConsts, List.foldl_append, List.foldl_map]
  simp only [bind_assoc] at h ⊢
  obtain ⟨e₁, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, hB, h⟩ := Option.bind_eq_some_iff.mp h
  simp [hA, hB, h]

end Soulgem.SpecK
