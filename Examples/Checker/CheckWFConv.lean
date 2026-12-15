import Examples.Checker.CheckWF
import Soulgem.SpecK.NatOps.Conv

/-! # `SBlock.WF` decided with conversion certificates

`checkWFBy` (CheckWF.lean) takes an oracle for the judgments the conversion-free checks miss. `convOracle` answers
them with Spec's certificate checker (`inferC`, `sortOfC`, `convTyB`, sound for any `Conv` whose equations are the
environment's: `Conv.Sound`). The certificates come from `annConv`, a small search that unfolds definitions through a
given equation lookup `ds` and contracts beta redexes; the search is untrusted (a wrong certificate is refused by
`checkEq`), so only `ds`'s equations are a hypothesis (`checkWFConv_sound`). Init's plain blocks that need conversion
mostly need exactly this: `outParam`, `optParam` and other definitions in binder domains. -/

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec Soulgem.SpecK.NatOps

/-- The oracle of Spec's certificate checker under the search `cv`. -/
def convOracle (env : VEnv) (U : Nat) (cv : Conv) : Oracle where
  isType Γ A := match inferC env U cv Γ A with
    | some S => (sortOfC env U cv Γ S).isSome
    | none => false
  hasType Γ e A := match inferC env U cv Γ e with
    | some T => convTyB env U cv Γ T A
    | none => false
  defEqTy Γ A B := convTyB env U cv Γ A B
  sortOf Γ e := match inferC env U cv Γ e with
    | some S => sortOfC env U cv Γ S
    | none => none

theorem convOracle_sound {env : VEnv} {U : Nat} {cv : Conv} (hcv : cv.Sound env) :
    (convOracle env U cv).Sound env U where
  isType {Γ A} h := by
    simp only [convOracle] at h
    split at h
    · rename_i S hS
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      exact ⟨u, sortOfC_sound hcv hu (inferC_sound hcv hS)⟩
    · cases h
  hasType {Γ e A} h := by
    simp only [convOracle] at h
    split at h
    · rename_i T hT
      obtain ⟨_, hd⟩ := convTyB_sound hcv h
      exact hd.defeqDF (inferC_sound hcv hT)
    · cases h
  defEqTy h := convTyB_sound hcv h
  sortOf {Γ e u} h := by
    simp only [convOracle] at h
    split at h
    · rename_i S hS; exact sortOfC_sound hcv h (inferC_sound hcv hS)
    · cases h

/-! ## The search (untrusted) -/

/-- `e`'s head and arguments, outermost application last. -/
def spine : VExpr → VExpr × List VExpr
  | .app f a => let (h, as) := spine f; (h, as ++ [a])
  | e => (e, [])

/-- A certificate `c` of the head's step, carried through `n` arguments by congruence. -/
def congN (c : Cert) : Nat → Cert
  | 0 => c
  | n + 1 => .app (congN c n) .refl

/-- One head beta step. -/
def betaHead (e : VExpr) : Option (VExpr × Cert) :=
  match spine e with
  | (.lam _ b, a :: rest) => some (rest.foldl .app (b.inst a), congN (.beta .refl .refl) rest.length)
  | _ => none

/-- `n` head beta steps at most, with the certificate when a step was taken. -/
def betaS : Nat → VExpr → VExpr × Option Cert
  | 0, e => (e, none)
  | n + 1, e => match betaHead e with
    | none => (e, none)
    | some (e', c) => match betaS n e' with
      | (e'', none) => (e'', some c)
      | (e'', some c') => (e'', some (.trans e' c c'))

/-- The name under which an equation lookup offers the `i`-th rule headed by `r` whose left side is a telescope
`lamTel Δ (r pats)` (recursor and projection rules, Spec/Induct.lean `iota`), not `r`'s own definition. -/
def ruleKey (r : Name) (i : Nat) : Name := .num (.str r "_rule") i

def lamDepth : VExpr → Nat
  | .lam _ b => lamDepth b + 1
  | _ => 0

def lamBody : VExpr → VExpr
  | .lam _ b => lamBody b
  | e => e

/-- First-order match of a rule's pattern (its `D` telescope variables are `bvar`s below `D`) against a term:
variables bind on first occurrence, applications and constants must agree, anything else is left to the final
comparison. -/
def pmatch (D : Nat) : VExpr → VExpr → Array (Option VExpr) → Option (Array (Option VExpr))
  | .bvar i, t, σ => if i < D then (if (σ[i]?).join.isSome then some σ else some (σ.set! i (some t))) else none
  | .app f a, .app g b, σ => (pmatch D f g σ).bind (pmatch D a b)
  | .app .., _, _ => none
  | .const c _, .const c' _, σ => if c = c' then some σ else none
  | .const .., _, _ => none
  | _, _, σ => some σ

/-- A certificate, or reflexivity when no step was taken. -/
def certOr : Option Cert → Cert
  | some c => c
  | none => .refl

/-- The certificate of `r a₁ … aₙ ≡ r a₁' … aₙ'` from one certificate per argument (`none`: unchanged). -/
def argsCert (cs : List (Option Cert)) : Cert :=
  cs.foldl (fun acc c => .app acc (certOr c)) .refl

/-- The arguments a rule's pattern does not bind as a variable (a constructor application, a constant) put in head
normal form by `wa`, with a certificate per argument; `none` when none of them moved. -/
def majorsW (wa : VExpr → VExpr × Option Cert) (pats args : List VExpr) : Option (List VExpr × List (Option Cert)) :=
  let rs := (args.zip (pats ++ List.replicate (args.length - pats.length) (.bvar 0))).map fun (a, p) =>
    match p with
    | .bvar _ => (a, none)
    | _ => wa a
  if rs.all (·.2.isNone) then none else some (rs.map (·.1), rs.map (·.2))

/-- One rule `df` at the head `r ls args`: its pattern, instantiated by matching and contracted by beta, is the
term's head part syntactically. The certificate: back through the betas, then the rule's equation by `delta` under
the name `nm`, carried through the remaining arguments. -/
def ruleAt (nm : Name) (df : VDefEq) (r : Name) (ls : List VLevel) (args : List VExpr) : Option (VExpr × Cert) :=
  let D := lamDepth df.lhs
  let m := (spine (lamBody df.lhs)).2.length
  let t := (args.take m).foldl .app (.const r ls)
  if m ≤ args.length then
    match pmatch D (lamBody df.lhs) t (Array.replicate D none) with
    | some σ => match (List.range D).mapM (fun j => (σ[D - 1 - j]?).join) with
      | some δ =>
        let lhsA := δ.foldl .app (df.lhs.instL ls)
        match betaS D lhsA with
        | (lhsI, cB) =>
          if lhsI = t then
            some ((args.drop m).foldl .app (δ.foldl .app (df.rhs.instL ls)),
              congN (.trans lhsA (.symm (certOr cB)) (congN (.delta nm ls) D)) (args.length - m))
          else none
      | none => none
    | none => none
  else none

/-- A rule step at the head `r ls args`: the first rule `ruleKey r i` (`i` below `fuel`) that matches the term
(`ruleAt`), or matches once the arguments at the pattern's non-variable positions (the majors) are put in head
normal form by `wa`; then the certificate goes through the rewritten arguments by congruence first. -/
def ruleStep (ds : Name → Option VDefEq) (wa : VExpr → VExpr × Option Cert) (r : Name) (ls : List VLevel)
    (args : List VExpr) : Nat → Nat → Option (VExpr × Cert)
  | 0, _ => none
  | fuel + 1, i => match ds (ruleKey r i) with
    | none => none
    | some df =>
      let tried : Option (VExpr × Cert) := match ruleAt (ruleKey r i) df r ls args with
        | some x => some x
        | none => match majorsW wa (spine (lamBody df.lhs)).2 args with
          | some (args', cs) => match ruleAt (ruleKey r i) df r ls args' with
            | some (e', c) => some (e', .trans (args'.foldl .app (.const r ls)) (argsCert cs) c)
            | none => none
          | none => none
      match tried with
      | some x => some x
      | none => ruleStep ds wa r ls args fuel (i + 1)

/-- Rules tried per head. -/
def ruleFuel : Nat := 64

/-- One head step: beta, a definition's equation from `ds` at the occurrence's levels, or a rule (`ruleStep`,
whose majors `wa` normalizes). -/
def headStep (ds : Name → Option VDefEq) (wa : VExpr → VExpr × Option Cert) (e : VExpr) : Option (VExpr × Cert) :=
  match spine e with
  | (.lam _ b, a :: rest) => some (rest.foldl .app (b.inst a), congN (.beta .refl .refl) rest.length)
  | (.const c ls, args) => match ds c with
    | some df => some (args.foldl .app (df.rhs.instL ls), congN (.delta c ls) args.length)
    | none => ruleStep ds wa c ls args ruleFuel 0
  | _ => none

/-- Head normal form by `headStep`, with the certificate when a step was taken; a rule's majors are normalized at
one less fuel. -/
def whnfS (ds : Name → Option VDefEq) : Nat → VExpr → VExpr × Option Cert
  | 0, e => (e, none)
  | n + 1, e => match headStep ds (whnfS ds n) e with
    | none => (e, none)
    | some (e', c) => match whnfS ds n e' with
      | (e'', none) => (e'', some c)
      | (e'', some c') => (e'', some (.trans e' c c'))

/-- Same head: one syntax, or one constant at levels `checkEq` compares up to equivalence (`.const`). -/
def sameHead : VExpr → VExpr → Bool
  | .const c _, .const c' _ => c == c'
  | h, h' => h == h'

/-- A certificate of `A ≡ B`: syntax, congruence on binders and on applications with one head, else both sides to
head normal form; two sides that stay apart there are offered as two proofs of one proposition (`pirr`), which
`checkEq` refuses unless they are. -/
def eqS (ds : Name → Option VDefEq) : Nat → VExpr → VExpr → Cert
  | 0, _, _ => .refl
  | n + 1, A, B =>
    if A = B then .refl else
    match A, B with
    | .forallE A₁ B₁, .forallE A₂ B₂ => .pi (eqS ds n A₁ A₂) (eqS ds n B₁ B₂)
    | .lam A₁ b₁, .lam A₂ b₂ => .lam (eqS ds n A₁ A₂) (eqS ds n b₁ b₂)
    | .sort _, .sort _ => .sort
    | _, _ =>
      if sameHead (spine A).1 (spine B).1 ∧ (spine A).2.length = (spine B).2.length then
        match A, B with
        | .app f a, .app f' a' => .app (eqS ds n f f') (eqS ds n a a')
        | _, _ => .const
      else
        match whnfS ds n A, whnfS ds n B with
        | (_, none), (_, none) => .pirr
        | (A', cA), (B', cB) => .trans A' (certOr cA) (.trans B' (eqS ds n A' B') (.symm (certOr cB)))

/-- Rounds of head steps and of nested comparisons. Both bounds steer only the untrusted search (a low value loses
completeness, never soundness: `checkWFConv_sound` reads only the certificate). Chosen, not derived; the depth the hardest block needs is not known. -/
def searchFuel : Nat := 64

/-- The search over the equations `ds`. -/
def annConv (ds : Name → Option VDefEq) : Conv where
  fuel := 100000
  whnf _ e := let (e', c) := whnfS ds searchFuel e; (e', certOr c)
  eq _ A B := eqS ds searchFuel A B
  ds := ds

theorem annConv_sound {env : VEnv} {ds : Name → Option VDefEq} (h : ∀ c df, ds c = some df → env.defeqs df) :
    (annConv ds).Sound env :=
  ⟨h, fun _ hf => by simp [annConv] at hf, fun hl => by simp [annConv] at hl,
    fun hk => by simp [annConv] at hk, fun _ _ _ _ hs => by simp [annConv] at hs⟩

end Soulgem.Checker

namespace Soulgem.Spec.SBlock
open Lean4Lean Soulgem.Checker Soulgem.SpecK.NatOps
variable (b : SBlock)

/-- `SBlock.WF` decided with Spec's certificate checker under the search over `ds`. -/
def checkWFConv (env : VEnv) (ds : Name → Option VDefEq) : Bool :=
  b.checkWFBy env (convOracle env b.uvars (annConv ds)) fun env₁ => convOracle env₁ b.uvars (annConv ds)

theorem foldlM_addConst_le {α} (g : α → Name × VConstant) : ∀ (ts : List α) {e e' : VEnv},
    ts.foldlM (fun x t => x.addConst (g t).1 (g t).2) e = some e' → e ≤ e'
  | [], _, _, h => by simp only [List.foldlM_nil] at h; cases h; exact VEnv.LE.rfl
  | t :: ts, e, e', h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e₁, h₁, h'⟩ := h
    exact (VEnv.addConst_le h₁).trans (foldlM_addConst_le g ts h')

theorem withTypes_le {env env₁ : VEnv} (h : b.withTypes env = some env₁) : env ≤ env₁ :=
  foldlM_addConst_le (fun t : SType => (t.name, { uvars := b.uvars, type := t.type })) b.types h

/-- Every equation `ds` gives is `env`'s: the decision is then `WF`. -/
theorem checkWFConv_sound {env : VEnv} {ds : Name → Option VDefEq}
    (hds : ∀ c df, ds c = some df → env.defeqs df) (h : b.checkWFConv env ds = true) : b.WF env :=
  b.checkWFBy_sound (convOracle_sound (annConv_sound hds))
    (fun _ hw _ => convOracle_sound (annConv_sound fun c df hc => (b.withTypes_le hw).2 (hds c df hc))) h

end Soulgem.Spec.SBlock
