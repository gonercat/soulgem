import Examples.Checker.CheckWFConv
import Soulgem.SpecK.Defs

/-! # `TrK` decided over a typing oracle

`tab_val` needs, per value, `DefImage` (`TrK` of the type and of the value) and `DefWF`. `TrK` is `trGo`'s image walk
with a typing premise at every application, binder, `let` and projection node, and a few lookups. `trKF` runs the
walk and asks each node's premise of an oracle: `isType`/`hasType` (`Oracle`, as `checkWFBy`), an inferred type `ty`
and a Π view `pi`. Its soundness (`trKF_sound`) needs only that the oracle's answers hold (`KCtx.Sound`); the oracle
is Spec's certificate checker under an untrusted search (`convKCtx`), or a list of given judgments, or both. -/

namespace Soulgem.Checker
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.NatOps

/-- What `trKF` reads: `TrK`'s parameters and the oracle. -/
structure KCtx where
  look : Name → Option (List Name × Expr)
  kv : RecView
  env : VEnv
  recs : List RBlock
  Us : List Name
  U : Nat
  o : Oracle
  ty : List VExpr → VExpr → Option VExpr
  pi : List VExpr → VExpr → Option (VExpr × VExpr)

/-- Every answer of the oracle holds in `env` at `U` levels. -/
structure KCtx.Sound (c : KCtx) : Prop where
  o : c.o.Sound c.env c.U
  ty : ∀ {Γ e T}, c.ty Γ e = some T → c.env.HasType c.U Γ e T
  pi : ∀ {Γ f A B}, c.pi Γ f = some (A, B) → c.env.HasType c.U Γ f (.forallE A B)

/-- `env` states `c` as a string literal constant. -/
def strConstB (env : VEnv) (c : Name) : Option Bool :=
  (env.constants c).map fun ci => ci.uvars == 0 && ci.type == strTy

/-- A string literal's image by `litRoot`'s order, read from `env` as `TrK`'s three literal cases do. -/
def litK (env : VEnv) (s : String) : Option VExpr :=
  match strConstB env (litName s) with
  | some true => some (.const (litName s) [])
  | some false => none
  | none => match strConstB env (litNameQ s) with
    | some true => some (.const (litNameQ s) [])
    | some false => none
    | none => match strConstB env (litNameV s) with
      | some true => some (.const (litNameV s) [])
      | _ => none

/-- A projection's image from its major's image `e'` and the image `Timg` of the major's type, by the site kind,
with `TrK`'s premises on the site and the image's type. -/
def projK (c : KCtx) (Γ : List VExpr) (S : Name) (i : Nat) (e' Timg : VExpr) : Option VExpr :=
  match spineV Timg with
  | (.const S' ls, ps) =>
    if S' = S ∧ c.o.hasType Γ e' Timg = true then
      match siteOf c.kv.core c.recs S with
      | some st =>
        if i < st.nfields ∧ ls.length = st.uvars ∧ ps.length = st.nparams then
          match c.ty Γ (projImage st i ls ps e') with
          | some A =>
            if st.needsProof = true → c.o.hasType Γ A (.sort .zero) = true then some (projImage st i ls ps e')
            else none
          | none => none
        else none
      | none => match siteOfAll c.kv.core c.recs S with
        | some (.inr s) =>
          if i < s.nfields ∧ ls.length = s.uvars ∧ ps.length = s.nparams + s.nidx then
            match c.ty Γ (mImage s i ls (ps.take s.nparams) (ps.drop s.nparams) e') with
            | some A =>
              if s.needsProof = true → c.o.hasType Γ A (.sort .zero) = true then
                some (mImage s i ls (ps.take s.nparams) (ps.drop s.nparams) e')
              else none
            | none => none
          else none
        | _ => match piSiteOf c.kv.core c.recs S with
          | some s =>
            if i < s.nfields ∧ ls.length = s.uvars ∧ ps.length = s.nparams + s.nidx then
              match c.ty Γ (piImage s i ls ps e') with
              | some _ => some (piImage s i ls ps e')
              | none => none
            else none
          | none => none
    else none
  | _ => none

/-- `trGo` with `TrK`'s premises asked of the oracle at each node; `tr` translates a `let` body and a projection's
major type, as in `trGo`. -/
def trKG (c : KCtx) (n : Nat) (tr : List Expr → List VExpr → Expr → Option VExpr) :
    List Expr → List VExpr → Expr → Option VExpr
  | _, _, .lit (.natVal m) => if NatRec c.recs then some (natB m) else none
  | _, _, .lit (.strVal s) => litK c.env s
  | _, Γ, .bvar i => if (Γ[i]?).isSome then some (.bvar i) else none
  | _, _, .sort u => (VLevel.ofLevel c.Us u).map .sort
  | _, _, .const k us =>
    match c.env.constants k, us.mapM (VLevel.ofLevel c.Us) with
    | some ci, some us' =>
      if c.kv.small k = true → ci.uvars = us.length + 1 then some (.const k (padL c.kv.small k .zero us'))
      else none
    | _, _ => none
  | Γk, Γ, .app f a =>
    match trKG c n tr Γk Γ f, trKG c n tr Γk Γ a with
    | some f', some a' => match c.pi Γ f' with
      | some (A, _) => if c.o.hasType Γ a' A = true then some (.app f' a') else none
      | none => none
    | _, _ => none
  | Γk, Γ, .lam _ t b _ =>
    match trKG c n tr Γk Γ t with
    | some t' =>
      if c.o.isType Γ t' = true then (trKG c n tr (t :: Γk) (t' :: Γ) b).map (.lam t') else none
    | none => none
  | Γk, Γ, .forallE _ t b _ =>
    match trKG c n tr Γk Γ t with
    | some t' => match trKG c n tr (t :: Γk) (t' :: Γ) b with
      | some b' => if c.o.isType Γ t' = true ∧ c.o.isType (t' :: Γ) b' = true then some (.forallE t' b') else none
      | none => none
    | none => none
  | Γk, Γ, .mdata _ e => trKG c n tr Γk Γ e
  | Γk, Γ, .letE _ t v b _ =>
    match trKG c n tr Γk Γ t, trKG c n tr Γk Γ v with
    | some t', some v' =>
      if c.o.isType Γ t' = true ∧ c.o.hasType Γ v' t' = true then tr Γk Γ (instE b v) else none
    | _, _ => none
  | Γk, Γ, .proj S i e =>
    match trKG c n tr Γk Γ e with
    | some e' =>
      match inferK c.look c.kv (typeOfEnvV c.kv.small c.env) (siteInfo c.kv.core c.recs) n Γk e with
      | some Tk =>
        match whnfK c.look c.kv (typeOfEnvV c.kv.small c.env) (siteInfo c.kv.core c.recs) n Γk Tk with
        | some T => match tr Γk Γ T with
          | some Timg => projK c Γ S i e' Timg
          | none => none
        | none => none
      | none => none
    | none => none
  | _, _, _ => none

/-- `trKG` with `n` levels of fuel, as `trF`. -/
def trKF (c : KCtx) : Nat → List Expr → List VExpr → Expr → Option VExpr
  | 0 => fun _ _ _ => none
  | n + 1 => trKG c n (trKF c n)

/-- The relation `trKF` decides. -/
abbrev TrKc (c : KCtx) := TrK c.look c.kv c.env c.recs c.Us c.U

theorem strConstB_true {env : VEnv} {k : Name} (h : strConstB env k = some true) :
    env.constants k = some ⟨0, strTy⟩ := by
  unfold strConstB at h
  obtain ⟨ci, hci, hb⟩ := Option.map_eq_some_iff.mp h
  rw [hci]; cases ci; simp only [Bool.and_eq_true, beq_iff_eq] at hb; rw [hb.1, hb.2]

theorem strConstB_none {env : VEnv} {k : Name} (h : strConstB env k = none) : env.constants k = none := by
  unfold strConstB at h; simpa using h

theorem litK_sound {c : KCtx} {Γk Γ} {s : String} {e' : VExpr} (h : litK c.env s = some e') :
    TrKc c Γk Γ (.lit (.strVal s)) e' := by
  unfold litK at h
  split at h
  · rename_i h1; cases h; exact .litStr (strConstB_true h1)
  · cases h
  · rename_i h1; split at h
    · rename_i h2; cases h; exact .litStrQ (strConstB_none h1) (strConstB_true h2)
    · cases h
    · rename_i h2; split at h
      · rename_i h3; cases h; exact .litStrV (strConstB_none h1) (strConstB_none h2) (strConstB_true h3)
      · cases h

theorem projK_sound {c : KCtx} (hc : c.Sound) {Γk Γ} {S : Name} {i : Nat} {e : Expr} {e' Timg out : VExpr}
    {n : Nat} {Tk' T' : Expr}
    (he : TrKc c Γk Γ e e')
    (hi : inferK c.look c.kv (typeOfEnvV c.kv.small c.env) (siteInfo c.kv.core c.recs) n Γk e = some Tk')
    (hw : whnfK c.look c.kv (typeOfEnvV c.kv.small c.env) (siteInfo c.kv.core c.recs) n Γk Tk' = some T')
    (hT : TrKc c Γk Γ T' Timg) (h : projK c Γ S i e' Timg = some out) : TrKc c Γk Γ (.proj S i e) out := by
  unfold projK at h
  split at h
  · rename_i S' ls ps hsp
    split at h
    · rename_i hS
      obtain ⟨rfl, hty⟩ := hS
      have hTy := hc.o.hasType hty
      split at h
      · rename_i st hst
        split at h
        · rename_i hc3
          split at h
          · rename_i A hA
            split at h
            · rename_i hp
              cases h
              exact .proj he hi hw hT hsp hst hc3.1 hc3.2.1 hc3.2.2 hTy (hc.ty hA)
                (fun hn => hc.o.hasType (hp hn))
            · cases h
          · cases h
        · cases h
      · rename_i hst0
        split at h
        · rename_i s hs
          split at h
          · rename_i hc3
            split at h
            · rename_i A hA
              split at h
              · rename_i hp
                cases h
                exact .projM he hi hw hT hsp hs hc3.1 hc3.2.1 hc3.2.2 hTy (hc.ty hA)
                  (fun hn => hc.o.hasType (hp hn))
              · cases h
            · cases h
          · cases h
        · split at h
          · rename_i s hs
            split at h
            · rename_i hc3
              split at h
              · rename_i A hA
                cases h
                exact .projPi he hi hw hT hsp hs hc3.1 hc3.2.1 hc3.2.2 hTy (hc.ty hA)
              · cases h
            · cases h
          · cases h
    · cases h
  · cases h

theorem trKG_sound {c : KCtx} (hc : c.Sound) {n : Nat} {tr : List Expr → List VExpr → Expr → Option VExpr}
    (htr : ∀ {Γk Γ e e'}, tr Γk Γ e = some e' → TrKc c Γk Γ e e') :
    ∀ {Γk Γ e e'}, trKG c n tr Γk Γ e = some e' → TrKc c Γk Γ e e' := by
  intro Γk Γ e
  induction e generalizing Γk Γ with
  | bvar i =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i hi; cases h; obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hi; exact .bvar hA
    · cases h
  | fvar => intro e' h; simp [trKG] at h
  | mvar => intro e' h; simp [trKG] at h
  | sort u =>
    intro e' h; simp only [trKG] at h
    obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h; exact .sort hu
  | const k us =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i ci us' hci hus
      split at h
      · rename_i hs; cases h
        exact .const (by rw [hci]; rfl) hus (fun h1 => ⟨ci, hci, hs h1⟩)
      · cases h
    · cases h
  | app f a ihf iha =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i f' a' hf ha
      split at h
      · rename_i A B hpi
        split at h
        · rename_i hat; cases h
          exact .app (hc.pi hpi) (hc.o.hasType hat) (ihf hf) (iha ha)
        · cases h
      · cases h
    · cases h
  | lam x t b bi iht ihb =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i t' ht
      split at h
      · rename_i hty
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .lam (hc.o.isType hty) (iht ht) (ihb hb)
      · cases h
    · cases h
  | forallE x t b bi iht ihb =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i t' ht
      split at h
      · rename_i b' hb
        split at h
        · rename_i hty; cases h
          exact .forallE (hc.o.isType hty.1) (hc.o.isType hty.2) (iht ht) (ihb hb)
        · cases h
      · cases h
    · cases h
  | letE x t v b nd iht ihv _ =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i t' v' ht hv
      split at h
      · rename_i hty
        exact .letE (hc.o.isType hty.1) (hc.o.hasType hty.2) (iht ht) (ihv hv) (htr h)
      · cases h
    · cases h
  | lit l =>
    intro e' h
    cases l with
    | natVal m =>
      simp only [trKG] at h; split at h
      · rename_i hr; cases h; exact .litNat hr
      · cases h
    | strVal s => simp only [trKG] at h; exact litK_sound h
  | mdata d e ih => intro e' h; simp only [trKG] at h; exact .mdata (ih h)
  | proj S i e ih =>
    intro e' h; simp only [trKG] at h; split at h
    · rename_i e₁ he
      split at h
      · rename_i Tk hi
        split at h
        · rename_i T hw
          split at h
          · rename_i Timg hT
            exact projK_sound hc (ih he) hi hw (htr hT) h
          · cases h
        · cases h
      · cases h
    · cases h

theorem trKF_sound {c : KCtx} (hc : c.Sound) :
    ∀ {n Γk Γ e e'}, trKF c n Γk Γ e = some e' → TrKc c Γk Γ e e'
  | 0, _, _, _, _, h => by simp [trKF] at h
  | n + 1, _, _, _, _, h => trKG_sound hc (fun h' => trKF_sound hc h') h

/-! ## Declarations -/

/-- `DefImage` and `DefWF` of a value decided at fuel `n`. -/
def defImageB (c : KCtx) (fuel : Nat) (nm : Name) (lps : List Name) (ty val : Expr) (ci : VDefVal) : Bool :=
  ci.name == nm && ci.uvars == lps.length && trKF c fuel [] [] ty == some ci.type &&
    trKF c fuel [] [] val == some ci.value

theorem defImageB_sound {c : KCtx} (hc : c.Sound) {fuel nm lps ty val ci} (hU : c.U = lps.length)
    (hUs : c.Us = lps) (h : defImageB c fuel nm lps ty val ci = true) :
    DefImage c.look c.kv c.env c.recs nm lps ty val ci := by
  simp only [defImageB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have t3 := trKF_sound hc h3; have t4 := trKF_sound hc h4
  simp only [TrKc, hU, hUs] at t3 t4
  exact ⟨h1, h2, t3, t4⟩

theorem defWF_of_oracle {c : KCtx} (hc : c.Sound) {ci : VDefVal} (hU : c.U = ci.uvars)
    (h : c.o.hasType [] ci.value ci.type = true) : DefWF c.env ci := by
  have := hc.o.hasType h; rw [hU] at this; exact this

/-! ## The oracle of Spec's certificate checker -/

/-- A Π view of `f`'s inferred type: syntactic, or through the search's head normal form and a certificate. -/
def piOfC (env : VEnv) (U : Nat) (cv : Conv) (Γ : List VExpr) (f : VExpr) : Option (VExpr × VExpr) :=
  match inferC env U cv Γ f with
  | some (.forallE A B) => some (A, B)
  | some T => match cv.whnf Γ T with
    | (.forallE A B, _) => if convTyB env U cv Γ T (.forallE A B) = true then some (A, B) else none
    | _ => none
  | none => none

theorem piOfC_sound {env : VEnv} {U : Nat} {cv : Conv} (hcv : cv.Sound env) {Γ f A B}
    (h : piOfC env U cv Γ f = some (A, B)) : env.HasType U Γ f (.forallE A B) := by
  unfold piOfC at h
  split at h
  · rename_i A' B' hT; cases h; exact inferC_sound hcv hT
  · rename_i T _ hT
    split at h
    · rename_i A' B' _ _
      split at h
      · rename_i hc; cases h
        obtain ⟨u, hu⟩ := convTyB_sound hcv hc
        exact .defeqDF hu (inferC_sound hcv hT)
      · cases h
    · cases h
  · cases h

/-- `trKF`'s context with Spec's certificate checker under the search `cv` as the oracle. -/
def convKCtx (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock)
    (Us : List Name) (cv : Conv) : KCtx where
  look := look
  kv := kv
  env := env
  recs := rec
  Us := Us
  U := Us.length
  o := convOracle env Us.length cv
  ty := inferC env Us.length cv
  pi := piOfC env Us.length cv

theorem convKCtx_sound {look kv env rec Us} {cv : Conv} (hcv : cv.Sound env) :
    (convKCtx look kv env rec Us cv).Sound where
  o := convOracle_sound hcv
  ty h := inferC_sound hcv h
  pi h := piOfC_sound hcv h

/-! ## A value decided (nonvacuity) and a refusal

`v : A := (fun x : A => x) a` over `A : Type`, `a : A`: the walk passes a constant, a binder, a variable and an
application node, each premise answered by the certificate checker. The plant applies the identity to `A` itself, so
the application node's argument premise fails. -/

namespace TrKBEx

def env : VEnv where
  constants n := if n = `A then some ⟨0, .sort (.succ .zero)⟩ else if n = `a then some ⟨0, .const `A []⟩ else none
  defeqs _ := False

def ctx : KCtx := convKCtx (fun _ => none) RecView.empty env [] [] (annConv fun _ => none)

theorem ctx_sound : ctx.Sound := convKCtx_sound (annConv_sound fun _ _ h => by cases h)

def idA : Expr := .lam `x (.const `A []) (.bvar 0) .default

def ci : VDefVal := { name := `v, uvars := 0, type := .const `A [], value := .app (.lam (.const `A []) (.bvar 0)) (.const `a []) }

theorem v_defImageB : defImageB ctx 1 `v [] (.const `A []) (.app idA (.const `a [])) ci = true := by decide +kernel

theorem v_defImage : DefImage ctx.look ctx.kv ctx.env ctx.recs `v [] (.const `A []) (.app idA (.const `a [])) ci :=
  defImageB_sound ctx_sound rfl rfl v_defImageB

theorem v_defWF : DefWF env ci := defWF_of_oracle ctx_sound rfl (by decide +kernel)

/-- The plant: `(fun x : A => x) A` has no image (`A : Type`, not `A`). -/
theorem plant_refused : trKF ctx 1 [] [] (.app idA (.const `A [])) = none := by decide +kernel

end TrKBEx

/-! ## A rule step of the search (nonvacuity of `ruleStep`)

A rule `g (k x) ≡ x` (left side `lamTel [B] (g (k #0))`) offered under `ruleKey g 0`: the search proves
`P (g (k a)) ≡ P a` through it, and refuses without it. -/

namespace RuleEx

def B : VExpr := .const `B []

def rule : VDefEq :=
  { uvars := 0, lhs := .lam B (.app (.const `g []) (.app (.const `k []) (.bvar 0))), rhs := .lam B (.bvar 0),
    type := .forallE B B }

def env : VEnv where
  constants n :=
    if n = `B then some ⟨0, .sort (.succ .zero)⟩
    else if n = `g ∨ n = `k then some ⟨0, .forallE B B⟩
    else if n = `a then some ⟨0, B⟩
    else if n = `P then some ⟨0, .forallE B (.sort (.succ .zero))⟩
    else none
  defeqs d := d = rule

def ds (n : Name) : Option VDefEq := if n = ruleKey `g 0 then some rule else none

theorem ds_sound : ∀ c df, ds c = some df → env.defeqs df := by
  intro c df h; unfold ds at h; split at h
  · cases h; rfl
  · cases h

def lhsT : VExpr := .app (.const `P []) (.app (.const `g []) (.app (.const `k []) (.const `a [])))
def rhsT : VExpr := .app (.const `P []) (.const `a [])

theorem rule_conv : convTyB env 0 (annConv ds) [] lhsT rhsT = true := by decide +kernel

theorem rule_conv_noRule : convTyB env 0 (annConv fun _ => none) [] lhsT rhsT = false := by decide +kernel

theorem rule_defEq : DefEqTy env 0 [] lhsT rhsT := convTyB_sound (annConv_sound ds_sound) rule_conv

/-! A major that reaches the rule's pattern only by a step of its own: `c` unfolds to `k a`, so `P (g c) ≡ P a`
goes through `c`'s equation under the rule (`majorsW`). Refused when `c`'s equation is missing. -/

def cdef : VDefEq := { uvars := 0, lhs := .const `c [], rhs := .app (.const `k []) (.const `a []), type := B }

def envM : VEnv where
  constants n := if n = `c then some ⟨0, B⟩ else env.constants n
  defeqs d := d = rule ∨ d = cdef

def dsM (n : Name) : Option VDefEq := if n = `c then some cdef else ds n

theorem dsM_sound : ∀ c df, dsM c = some df → envM.defeqs df := by
  intro c df h; unfold dsM at h; split at h
  · cases h; exact Or.inr rfl
  · unfold ds at h; split at h
    · cases h; exact Or.inl rfl
    · cases h

def lhsM : VExpr := .app (.const `P []) (.app (.const `g []) (.const `c []))

theorem major_conv : convTyB envM 0 (annConv dsM) [] lhsM rhsT = true := by decide +kernel

theorem major_conv_noDef : convTyB envM 0 (annConv ds) [] lhsM rhsT = false := by decide +kernel

theorem major_defEq : DefEqTy envM 0 [] lhsM rhsT := convTyB_sound (annConv_sound dsM_sound) major_conv

end RuleEx

end Soulgem.Checker
