module

public import Sgcheck.U.TypeOfMono
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level
public import Soulgem.Spec.Lit

@[expose] public section

/-! # Spec_K's readers are monotone in the constants' types -/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec

/-- The hypotheses on a pair of `typeOf` functions. -/
structure TyLE (typeOf typeOf' : Name → Option (List Name × Expr)) : Prop where
  le : ∀ c, OLe (typeOf c) (typeOf' c)
  lit : ∀ s, (typeOf (litName s)).isSome = (typeOf' (litName s)).isSome ∧
      (typeOf (litNameQ s)).isSome = (typeOf' (litNameQ s)).isSome ∧
      (typeOf (litNameV s)).isSome = (typeOf' (litNameV s)).isSome

theorem TyLE.ext {typeOf typeOf' : Name → Option (List Name × Expr)} (h : TyLE typeOf typeOf') (lps : List Name)
    (tys : List InductiveType) :
    TyLE (fun c => match tys.find? (·.name == c) with | some t => some (lps, t.type) | none => typeOf c)
      (fun c => match tys.find? (·.name == c) with | some t => some (lps, t.type) | none => typeOf' c) where
  le c := by
    cases tys.find? (·.name == c) with
    | some t => exact OLe.refl _
    | none => exact h.le c
  lit s := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · cases tys.find? (·.name == _) with
      | some t => rfl
      | none => simp only []; first | exact (h.lit s).1 | exact (h.lit s).2.1 | exact (h.lit s).2.2

theorem TyLE.ctor {typeOf typeOf' : Name → Option (List Name × Expr)} (h : TyLE typeOf typeOf') (lps : List Name)
    (tys : List InductiveType) : TyLE (ctorTypeOfK tys lps typeOf) (ctorTypeOfK tys lps typeOf') where
  le c := by
    unfold ctorTypeOfK
    cases (tys.flatMap (·.ctors)).find? (·.name == c) with
    | some t => exact OLe.refl _
    | none => exact h.le c
  lit s := by
    unfold ctorTypeOfK
    refine ⟨?_, ?_, ?_⟩ <;>
    · cases (tys.flatMap (·.ctors)).find? (·.name == _) with
      | some t => rfl
      | none => simp only []; first | exact (h.lit s).1 | exact (h.lit s).2.1 | exact (h.lit s).2.2

theorem sortOfK_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : TyLE typeOf typeOf')
    {site : Name → Option (Name × Nat × Nat)} (n : Nat) (Γ : List Expr) (e : Expr) :
    OLe (sortOfK look kv typeOf site n Γ e) (sortOfK look kv typeOf' site n Γ e) := by
  have hm1 := inferK_monoT (look := look) (kv := kv) hT.le (site := site) n
  have hm2 := asSort_mono (whnfK_monoT (look := look) (kv := kv) hT.le (site := site) n)
  unfold sortOfK; omono

theorem ctorFields_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : TyLE typeOf typeOf')
    {site : Name → Option (Name × Nat × Nat)} (n : Nat) {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e)) (lps ns : List Name) (nidx : List Nat) (nps : Nat) :
    ∀ D Γ t, OLe (ctorFields look kv typeOf site n tr lps ns nidx nps D Γ t)
      (ctorFields look kv typeOf' site n tr' lps ns nidx nps D Γ t) := by
  intro D Γ t
  induction t generalizing D Γ with
  | forallE _ d b _ _ hm1 =>
    have hm2 := htr; have hm3 := sortOfK_monoT (look := look) (kv := kv) hT (site := site) n
    have hm4 := fieldCertK_mono (whnfK_monoT (look := look) (kv := kv) hT.le (site := site) n) htr
      lps ns nidx nps (Nat.le_refl n)
    simp only [ctorFields]; omono
  | _ => have hm1 := htr; simp only [ctorFields]; omono

theorem buildK_monoT {kp : Soulgem.Spec.KProfile} (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView)
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : TyLE typeOf typeOf') (rec : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    OLe (buildK kp n look kv typeOf rec lps nps tys) (buildK kp n look kv typeOf' rec lps nps tys) := by
  unfold buildK
  dsimp only
  have hm1 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    trF_monoT (kp := kp) (look := look) (kv := kv) (rec := rec) (Us := lps) h.le h.lit n
  have hm2 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    trTel_mono (trF_monoT (kp := kp) (look := look) (kv := kv) (rec := rec) (Us := lps) h.le h.lit n)
  have hm3 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    teleK_mono (whnfK_monoT (look := look) (kv := kv) h.le (site := siteInfo kp kv.core rec) n) (Nat.le_refl n)
  have hm4 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    ctorFields_monoT (look := look) (kv := kv) h (site := siteInfo kp kv.core rec) n
      (trF_monoT (kp := kp) (look := look) (kv := kv) (rec := rec) (Us := lps) h.le h.lit n)
  have hE := hT.ext lps tys
  omono
  all_goals exact hE

theorem udOfK_monoT {kp : Soulgem.Spec.KProfile} (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView)
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : TyLE typeOf typeOf') (rec : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    OLe (udOfK kp n look kv typeOf rec lps nps tys) (udOfK kp n look kv typeOf' rec lps nps tys) := by
  unfold udOfK
  dsimp only
  have hm1 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    trF_monoT (kp := kp) (look := look) (kv := kv) (rec := rec) (Us := lps) h.le h.lit n []
  have hE := hT.ext lps tys
  omono
  all_goals exact hE

theorem certK_monoT {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : TyLE typeOf typeOf')
    {rec : List RBlock} {lps : List Name} (n : Nat) (Γ : List Expr) (tys : List InductiveType)
    (tr : Translated) (b : SBlock) (nuser : Nat) (k : Expr) :
    OLe (certK kp look kv typeOf rec lps n Γ tys tr b nuser k) (certK kp look kv typeOf' rec lps n Γ tys tr b nuser k) := by
  have hw := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    whnfK_monoT (look := look) (kv := kv) h.le (site := siteInfo kp kv.core rec) n
  have hinf := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    inferK_monoT (look := look) (kv := kv) h.le (site := siteInfo kp kv.core rec) n
  have hm1 := hinf
  have hm2 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') Γ' =>
    trF_monoT (kp := kp) (look := look) (kv := kv) (rec := rec) (Us := lps) h.le h.lit n Γ'
  have hm3 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') bad heads Γ' => fixArgsK_mono (hw g g' h)
    (fun i d D => certArgK_mono (hw g g' h) (hinf g g' h) bad heads (Nat.le_refl n) Γ' i d D) Γ'
  have hE := hT.ctor lps tys
  unfold certK; dsimp only
  omono
  all_goals first | exact hE | exact hT

theorem nestedE_monoT {core : Name → Bool} (n : Nat) (E : List KDecl) {env env' : VEnv} (rec : List RBlock)
    (hT : TyLE (typeOfEnvV (recViewG km core E rec).small env) (typeOfEnvV (recViewG km core E rec).small env'))
    (hc : ∀ c, (env.constants c).isSome = (env'.constants c).isSome)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    OLe (nestedE km core n E env rec lps nps tys recs) (nestedE km core n E env' rec lps nps tys recs) := by
  have hel : elimE E env = elimE E env' := by
    funext lps nps tys recs
    unfold elimE
    rw [show (fun c => (env.constants c).isSome) = (fun c => (env'.constants c).isSome) from funext hc]
  have hm1 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') (tys' : List InductiveType) =>
    buildK_monoT (kp := km.prof) n (defValOf E) (recViewG km core E rec) h rec lps nps tys'
  have hm2 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    udOfK_monoT (kp := km.prof) n (defValOf E) (recViewG km core E rec) h rec lps nps tys
  have hm3 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') Γ' =>
    trF_monoT (kp := km.prof) (look := defValOf E) (kv := recViewG km core E rec) (rec := rec) (Us := lps) h.le h.lit n Γ'
  have hm4 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') Γ' tys' tr b nuser k =>
    certK_monoT (kp := km.prof) (look := defValOf E) (kv := recViewG km core E rec) (rec := rec) (lps := lps) h n Γ' tys' tr b nuser k
  unfold nestedE; dsimp only
  rw [hel]
  omono
  all_goals first | exact hT | exact hT.ext _ _

end Soulgem.SpecK
