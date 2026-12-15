import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.NumFix

/-!
# A well-founded operation's rows, proved by a proof-producing replay

`theorem NAME : RowsOk OP.env OP.rows := by replay_rows OP` proves every row `(Δ, l, r, T)` of the operation (its family's
template equations over the compiled bodies' subterms) holds as `Δ.reverse ⊢ l ≡ r : T` in the operation's own
environment (Spec_K's core groups and the closure pins, `wfEnv`).

The proof is a lean4lean `IsDefEq` derivation, built at elaboration time and checked by the kernel like any proof
term. An untrusted search finds a certificate for each question (head β, the pins' definitions unfolded lazily,
recursor and η rules matched at the head, congruence, proof irrelevance, η); `check` turns a certificate into a
derivation, inferring every type it needs (`infer`), and fails where a certificate is wrong. Neither the search nor
`check` is trusted: the kernel checks the emitted term against the rows' statement, and a wrong derivation is a
rejected declaration.

The rule lemmas `r_*` state each lean4lean rule with every index explicit and computed indices (`B.inst a`,
`ci.type.instL ls`) as equations, so the emitted term carries concrete indices and the kernel evaluates each
substitution once, at the node that makes it.
-/

namespace Soulgem.SpecK.NatOps.Replay
open Lean4Lean Op

/-! ## The rules, every index explicit -/

section
variable (env : VEnv) (U : Nat) (Γ : List VExpr)

theorem r_bvar (i : Nat) (T : VExpr) (h : lookupTy Γ i = some T) : env.IsDefEq U Γ (.bvar i) (.bvar i) T :=
  .bvar (lookupTy_sound h)

theorem r_sort (l l' : VLevel) (h : (wfB U l && wfB U l' && levelEqB l l') = true) :
    env.IsDefEq U Γ (.sort l) (.sort l') (.sort l.succ) := by
  simp only [Bool.and_eq_true] at h
  exact .sortDF (wfB_sound h.1.1) (wfB_sound h.1.2) (levelEqB_sound h.2)

theorem r_const (c : Lean.Name) (ci : VConstant) (ls ls' : List VLevel) (R : VExpr)
    (hc : env.constants c = some ci)
    (h : (ls.length == ci.uvars && ls.all (wfB U) && levelsEqB U ls ls') = true)
    (hR : ci.type.instL ls = R) : env.IsDefEq U Γ (.const c ls) (.const c ls') R := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hw⟩, he⟩ := h
  obtain ⟨hw', hf⟩ := levelsEqB_sound he
  subst hR
  exact .constDF hc (fun l hl' => wfB_sound (hw l hl')) hw' hl hf

theorem r_app (f f' a a' A B R : VExpr) (h1 : env.IsDefEq U Γ f f' (.forallE A B))
    (h2 : env.IsDefEq U Γ a a' A) (hR : B.inst a = R) : env.IsDefEq U Γ (.app f a) (.app f' a') R :=
  hR ▸ .appDF h1 h2

theorem r_lam (A A' b b' B : VExpr) (u : VLevel) (h1 : env.IsDefEq U Γ A A' (.sort u))
    (h2 : env.IsDefEq U (A :: Γ) b b' B) : env.IsDefEq U Γ (.lam A b) (.lam A' b') (.forallE A B) :=
  .lamDF h1 h2

theorem r_pi (A A' B B' : VExpr) (u v : VLevel) (h1 : env.IsDefEq U Γ A A' (.sort u))
    (h2 : env.IsDefEq U (A :: Γ) B B' (.sort v)) :
    env.IsDefEq U Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)) :=
  .forallEDF h1 h2

theorem r_conv (e e' A B : VExpr) (u : VLevel) (h1 : env.IsDefEq U Γ A B (.sort u))
    (h2 : env.IsDefEq U Γ e e' A) : env.IsDefEq U Γ e e' B :=
  .defeqDF h1 h2

theorem r_symm (e e' A : VExpr) (h : env.IsDefEq U Γ e e' A) : env.IsDefEq U Γ e' e A := .symm h

theorem r_trans (e₁ e₂ e₃ A : VExpr) (h1 : env.IsDefEq U Γ e₁ e₂ A) (h2 : env.IsDefEq U Γ e₂ e₃ A) :
    env.IsDefEq U Γ e₁ e₃ A :=
  .trans h1 h2

theorem r_beta (A e a B r R : VExpr) (h1 : env.IsDefEq U (A :: Γ) e e B) (h2 : env.IsDefEq U Γ a a A)
    (hr : e.inst a = r) (hR : B.inst a = R) : env.IsDefEq U Γ (.app (.lam A e) a) r R :=
  hr ▸ hR ▸ .beta h1 h2

theorem r_eta (A B e f : VExpr) (h : env.IsDefEq U Γ e e (.forallE A B)) (hf : e.lift = f) :
    env.IsDefEq U Γ (.lam A (.app f (.bvar 0))) e (.forallE A B) :=
  hf ▸ .eta h

theorem r_pirr (p x y : VExpr) (u : VLevel) (hp : env.IsDefEq U Γ p p (.sort u))
    (hu : (wfB U u && levelEqB u .zero) = true) (h1 : env.IsDefEq U Γ x x p)
    (h2 : env.IsDefEq U Γ y y p) : env.IsDefEq U Γ x y p := by
  simp only [Bool.and_eq_true] at hu
  have hz : env.IsDefEq U Γ (.sort u) (.sort .zero) (.sort u.succ) :=
    .sortDF (wfB_sound hu.1) (wfB_sound (U := U) (l := .zero) rfl) (levelEqB_sound hu.2)
  exact .proofIrrel (.defeqDF hz hp) h1 h2

theorem r_extra (df : VDefEq) (ls : List VLevel) (L R T : VExpr) (hd : env.defeqs df)
    (h : (ls.length == df.uvars && ls.all (wfB U)) = true)
    (hL : df.lhs.instL ls = L) (hR : df.rhs.instL ls = R) (hT : df.type.instL ls = T) :
    env.IsDefEq U Γ L R T := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  subst hL hR hT
  exact .extra hd (fun l hl => wfB_sound (h.2 l hl)) h.1

end

/-- An equation of the operation's pins is one of its environment's. -/
theorem defeq_of_lookup (o : WFOp) {n : Lean.Name} {df : VDefEq} (h : o.defs.lookup n = some df) :
    o.env.defeqs df :=
  Or.inr ⟨(n, df), lookup_mem h, rfl⟩

theorem rowsOk_nil (env : VEnv) : RowsOk env [] := fun _ h => nomatch h

theorem rowsOk_cons (env : VEnv) (Δ : List VExpr) (l r T : VExpr) (rs : List Row)
    (h : env.IsDefEq 0 Δ.reverse l r T) (t : RowsOk env rs) : RowsOk env ((Δ, l, r, T) :: rs) := by
  intro x hx
  cases hx with
  | head => exact h
  | tail _ hx => exact t x hx

theorem rowsOk_of_eq {env : VEnv} {rs rs' : List Row} (e : rs = rs') (h : RowsOk env rs') : RowsOk env rs :=
  e ▸ h

/-! ## Certificates (the search's answers; `check` verifies each one) -/

/-- A conversion certificate: which rule proves `e₁ ≡ e₂` at each node. -/
inductive RC where
  | refl | symm (c : RC) | trans (m : VExpr) (c₁ c₂ : RC) | sort | const | app (f a : RC) | lam (A b : RC)
  | pi (A B : RC) | beta | delta (n : Lean.Name) (ls : List VLevel) | pirr | eta
  deriving Inhabited

/-! ## Reading the generated pins back as values (the data modules are `noncomputable`) -/

open Lean Meta Elab

def defValue? (n : Name) : MetaM (Option Expr) := do
  match (← getEnv).find? n with
  | some (.defnInfo d) => return some d.value
  | _ => return none

/-- The head with metadata, `let`/`have` bindings and β-redexes removed (long list literals elaborate to `have`
chains). -/
partial def norm (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => norm (b.instantiate1 v)
  | e => if e.isHeadBetaTarget then norm e.headBeta else e

/-- `e`'s value, read as data: Soulgem's `noncomputable` constants (the generated data) unfolded, the rest compiled
and run. Core's own uncompiled definitions stay folded: `Bool.and` is `macro_inline` with no code, and unfolding it
leaves a `Bool.rec` the compiler refuses (the land and lor rows pass `and`). -/
unsafe def evalDataImpl (α : Type) (e : Expr) : MetaM α := do
  let env ← getEnv
  let ours (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Soulgem
    | none => true
  let e ← Meta.transform e (post := fun x => do
    if let .const c us := x then
      if isNoncomputable env c && ours c then
        if let some (.defnInfo d) := env.find? c then
          return .visit (d.value.instantiateLevelParams d.levelParams us)
    return .continue)
  Meta.evalExpr α (← inferType e) e

@[implemented_by evalDataImpl] opaque evalData (α : Type) (e : Expr) : MetaM α

structure DecState where
  nm : Std.HashMap Name Name := {}
  lv : Std.HashMap Name VLevel := {}
  ex : Std.HashMap Name VExpr := {}

abbrev DecM := StateRefT DecState MetaM

partial def decNat (e : Expr) : MetaM Nat := do
  match norm e with
  | .lit (.natVal n) => pure n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => decNat n
    | (``Nat.zero, #[]) => pure 0
    | (``Nat.succ, #[n]) => return (← decNat n) + 1
    | (n, #[]) => match ← defValue? n with
      | some v => decNat v
      | none => throwError "decNat: {e}"
    | _ => throwError "decNat: {e}"

/-- A constant reference to a generated definition, decoded once. -/
def viaConst {α} (n : Name) (get : DecState → Option α) (put : α → DecState → DecState)
    (k : Expr → DecM α) : DecM α := do
  if let some a := get (← getThe DecState) then return a
  let some v ← defValue? n | throwError "not a definition: {n}"
  let a ← k v
  modify (put a)
  return a

partial def decName (e : Expr) : DecM Name := do
  let e := norm e
  match e.getAppFnArgs with
  | (``Name.anonymous, #[]) => pure .anonymous
  | (``Name.str, #[p, s]) => match norm s with
    | .lit (.strVal s) => return .str (← decName p) s
    | s => throwError "decName: {s}"
  | (``Name.num, #[p, n]) => return .num (← decName p) (← decNat n)
  | (n, #[]) => viaConst n (·.nm[n]?) (fun a s => { s with nm := s.nm.insert n a }) decName
  | _ => throwError "decName: {e}"

partial def decLevel (e : Expr) : DecM VLevel := do
  let e := norm e
  match e.getAppFnArgs with
  | (``VLevel.zero, #[]) => pure .zero
  | (``VLevel.succ, #[l]) => return .succ (← decLevel l)
  | (``VLevel.max, #[a, b]) => return .max (← decLevel a) (← decLevel b)
  | (``VLevel.imax, #[a, b]) => return .imax (← decLevel a) (← decLevel b)
  | (``VLevel.param, #[n]) => return .param (← decNat n)
  | (n, #[]) => viaConst n (·.lv[n]?) (fun a s => { s with lv := s.lv.insert n a }) decLevel
  | _ => throwError "decLevel: {e}"

partial def decList {α} (f : Expr → DecM α) (e : Expr) : DecM (List α) := do
  let e := norm e
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => pure []
  | (``List.cons, #[_, x, xs]) => return (← f x) :: (← decList f xs)
  | (n, #[]) => do
    let some v ← defValue? n | throwError "decList: {e}"
    decList f v
  | _ => throwError "decList: {e}"

partial def decExpr (e : Expr) : DecM VExpr := do
  let e := norm e
  match e.getAppFnArgs with
  | (``VExpr.bvar, #[i]) => return .bvar (← decNat i)
  | (``VExpr.sort, #[u]) => return .sort (← decLevel u)
  | (``VExpr.const, #[c, ls]) => return .const (← decName c) (← decList decLevel ls)
  | (``VExpr.app, #[f, a]) => return .app (← decExpr f) (← decExpr a)
  | (``VExpr.lam, #[A, b]) => return .lam (← decExpr A) (← decExpr b)
  | (``VExpr.forallE, #[A, b]) => return .forallE (← decExpr A) (← decExpr b)
  | (n, #[]) => viaConst n (·.ex[n]?) (fun a s => { s with ex := s.ex.insert n a }) decExpr
  | _ => throwError "decExpr: {e}"

partial def decPair {α β} (f : Expr → DecM α) (g : Expr → DecM β) (e : Expr) : DecM (α × β) := do
  match (norm e).getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return (← f a, ← g b)
  | (n, #[]) => do
    let some v ← defValue? n | throwError "decPair: {e}"
    decPair f g v
  | _ => throwError "decPair: {e}"

/-- The positional fields of a structure literal (after unfolding constant references). -/
partial def ctorArgs (ctor : Name) (e : Expr) : MetaM (Array Expr) := do
  let e := norm e
  match e.getAppFnArgs with
  | (n, args) => if n == ctor then return args else
    match args.size, ← defValue? n with
    | 0, some v => ctorArgs ctor v
    | _, _ => throwError "ctorArgs {ctor}: {e}"

def decConstant (e : Expr) : DecM VConstant := do
  let a ← ctorArgs ``VConstant.mk e
  return { uvars := ← decNat a[0]!, type := ← decExpr a[1]! }

def decDefEq (e : Expr) : DecM VDefEq := do
  let a ← ctorArgs ``VDefEq.mk e
  return { uvars := ← decNat a[0]!, lhs := ← decExpr a[1]!, rhs := ← decExpr a[2]!, type := ← decExpr a[3]! }

/-! ## The search's term operations -/

/-- `f a₁ … aₙ` as `(f, [a₁, …, aₙ])`. -/
def spine (e : VExpr) : VExpr × List VExpr :=
  go e []
where go : VExpr → List VExpr → VExpr × List VExpr
  | .app f a, as => go f (a :: as)
  | e, as => (e, as)

def mkSpine (f : VExpr) (as : List VExpr) : VExpr := as.foldl .app f

/-- A certificate for `f a₁ … aₙ ≡ f' a₁ … aₙ` from one for `f ≡ f'`. -/
def appWrap (c : RC) (n : Nat) : RC := n.fold (fun _ _ c => .app c .refl) c

/-- One β step at the head of a spine, with its certificate. -/
def betaHead (e : VExpr) : Option (VExpr × RC) :=
  match spine e with
  | (.lam _ b, a :: as) => some (mkSpine (b.inst a) as, appWrap .beta as.length)
  | _ => none

/-- `c₁ : a ≡ b` then `c₂ : b ≡ c`. -/
def transC (a b c : VExpr) (c₁ c₂ : RC) : RC :=
  if a == b then c₂ else if b == c then c₁ else .trans b c₁ c₂

/-- Up to `n` head β steps, chained. -/
def betaN : Nat → VExpr → VExpr × RC
  | 0, e => (e, .refl)
  | n + 1, e => match betaHead e with
    | some (e', c) => let (e'', c') := betaN n e'; (e'', transC e e' e'' c c')
    | none => (e, .refl)

/-- The pins' equations indexed for the search: definitions by constant, lambda-wrapped rules (recursor and η rules)
by the head of their left side's body. -/
structure EqIndex where
  unf : Std.HashMap Name (Name × VDefEq) := {}
  pats : Std.HashMap Name (List (Name × VDefEq)) := {}

def lams : VExpr → Nat × VExpr
  | .lam _ b => let (n, b') := lams b; (n + 1, b')
  | e => (0, e)

/-- `e`'s node count from `n`, capped at `cap` (for the trace: shared subterms count each time, so the cap bounds
the walk). -/
partial def vsize (cap : Nat) (e : VExpr) (n : Nat := 0) : Nat :=
  if n ≥ cap then n else match e with
  | .app f a => vsize cap a (vsize cap f (n + 1))
  | .lam A b | .forallE A b => vsize cap b (vsize cap A (n + 1))
  | _ => n + 1

def EqIndex.ofDefs (D : List (Name × VDefEq)) : EqIndex := D.foldl (init := {}) fun ix (n, df) =>
  match df.lhs with
  | .const c _ => { ix with unf := ix.unf.insert c (n, df) }
  | lhs => match spine (lams lhs).2 with
    | (.const r _, _) => { ix with pats := ix.pats.insert r ((ix.pats.getD r []) ++ [(n, df)]) }
    | _ => ix

/-- First-order match of a rule body under `n` binders against a term: the binders' and level parameters'
values. A repeated binder takes its first value; the congruence step before the rule bridges the others. -/
partial def matchP (n : Nat) (σ : Array (Option VExpr)) (lv : Array (Option VLevel)) :
    VExpr → VExpr → Option (Array (Option VExpr) × Array (Option VLevel))
  | .bvar i, t => if i < n then
      let k := n - 1 - i
      match σ[k]! with
      | none => some (σ.set! k (some t), lv)
      | some _ => some (σ, lv)
    else none
  | .const c ls, .const c' ls' => if c != c' || ls.length != ls'.length then none else
      some (σ, (ls.zip ls').foldl (fun lv (p, l) => match p with
        | .param j => if j < lv.size && lv[j]!.isNone then lv.set! j (some l) else lv
        | _ => lv) lv)
  | .app f a, .app f' a' => do let (σ, lv) ← matchP n σ lv f f'; matchP n σ lv a a'
  | .sort _, .sort _ => some (σ, lv)
  | _, _ => none

/-- A congruence certificate for two terms equal up to equivalent universe levels, if they are. -/
partial def congCert : VExpr → VExpr → Option RC
  | .bvar i, .bvar j => if i == j then some .refl else none
  | .sort l, .sort l' => if wfB 0 l && wfB 0 l' && levelEqB l l' then some .sort else none
  | .const c ls, .const c' ls' =>
    if c == c' && ls.all (wfB 0) && levelsEqB 0 ls ls' then some .const else none
  | .app f a, .app f' a' => return .app (← congCert f f') (← congCert a a')
  | .lam A b, .lam A' b' => return .lam (← congCert A A') (← congCert b b')
  | .forallE A b, .forallE A' b' => return .pi (← congCert A A') (← congCert b b')
  | _, _ => none

/-! ## Values back to terms, with maximal sharing -/

private unsafe def ptrImpl {α : Type} (x : α) : USize := ptrAddrUnsafe x
@[implemented_by ptrImpl] private opaque ptrOf {α : Type} (x : α) : USize
private unsafe def ptrEqImpl {α : Type} (x y : α) : Bool := ptrEq x y
@[implemented_by ptrEqImpl] private opaque samePtr {α : Type} (x y : α) : Bool

structure RState where
  canon : Std.HashMap Expr Expr := {}
  vx : Std.HashMap USize (VExpr × Expr) := {}
  ctx : Std.HashMap USize (List VExpr × Expr) := {}
  nm : Std.HashMap Name Expr := {}
  /-- `(Γ, a, b) ↦ (T, proof of Γ ⊢ a ≡ b : T)`, keyed by the canonical terms. -/
  memo : Std.HashMap (Expr × Expr × Expr) (VExpr × Expr) := {}
  /-- The search's answers, keyed as `memo`. -/
  smemo : Std.HashMap (Expr × Expr × Expr) (Option RC) := {}
  /-- Lookup facts already stated, by name: the free variable that stands for each (see `haves`). -/
  hc : Std.HashMap Name (VConstant × Expr) := {}
  hd : Std.HashMap Name (VDefEq × Expr) := {}
  /-- The lookup facts, in order: free variable, its (closed) statement and its proof. `replayRows` binds them in one
  lambda telescope applied to the proofs, so the kernel checks each once. -/
  haves : Array (FVarId × Expr × Expr) := #[]
  nodes : Nat := 0
  searches : Nat := 0

structure Ctx where
  /-- The operation (a `WFOp` constant) and its environment `op.env`. -/
  opE : Expr
  envE : Expr
  consts : Name → Option VConstant
  defs : Name → Option VDefEq
  ix : EqIndex
  /-- Log each searched question to `$REPLAY_LOG` (`$REPLAY_TRACE` set): for a search that does not end. -/
  trace : Bool := false

abbrev RM := ReaderT Ctx (StateRefT RState MetaM)

def canon (e : Expr) : RM Expr := do
  if let some e' := (← get).canon[e]? then return e'
  modify fun s => { s with canon := s.canon.insert e e }
  return e

partial def rName (n : Name) : RM Expr := do
  if let some e := (← get).nm[n]? then return e
  let e ← match n with
    | .anonymous => pure (mkConst ``Name.anonymous)
    | .str p s => return mkApp2 (mkConst ``Name.str) (← rName p) (mkStrLit s)
    | .num p k => return mkApp2 (mkConst ``Name.num) (← rName p) (mkRawNatLit k)
  let e ← canon e
  modify fun s => { s with nm := s.nm.insert n e }
  return e

partial def rLevel : VLevel → RM Expr
  | .zero => canon (mkConst ``VLevel.zero)
  | .succ l => do canon (mkApp (mkConst ``VLevel.succ) (← rLevel l))
  | .max a b => do canon (mkApp2 (mkConst ``VLevel.max) (← rLevel a) (← rLevel b))
  | .imax a b => do canon (mkApp2 (mkConst ``VLevel.imax) (← rLevel a) (← rLevel b))
  | .param i => canon (mkApp (mkConst ``VLevel.param) (mkRawNatLit i))

def rList {α} (ty : Expr) (f : α → RM Expr) (xs : List α) : RM Expr := do
  let mut e ← canon (mkApp (mkConst ``List.nil [.zero]) ty)
  for x in xs.reverse do
    e ← canon (mkApp3 (mkConst ``List.cons [.zero]) ty (← f x) e)
  return e

def vexprTy : Expr := mkConst ``VExpr
def vlevelTy : Expr := mkConst ``VLevel

partial def rx (e : VExpr) : RM Expr := do
  let k := ptrOf e
  if let some (e', x) := (← get).vx[k]? then
    if samePtr e e' then return x
  let x ← match e with
    | .bvar i => canon (mkApp (mkConst ``VExpr.bvar) (mkRawNatLit i))
    | .sort u => do canon (mkApp (mkConst ``VExpr.sort) (← rLevel u))
    | .const c ls => do canon (mkApp2 (mkConst ``VExpr.const) (← rName c) (← rList vlevelTy rLevel ls))
    | .app f a => do canon (mkApp2 (mkConst ``VExpr.app) (← rx f) (← rx a))
    | .lam A b => do canon (mkApp2 (mkConst ``VExpr.lam) (← rx A) (← rx b))
    | .forallE A b => do canon (mkApp2 (mkConst ``VExpr.forallE) (← rx A) (← rx b))
  modify fun s => { s with vx := s.vx.insert k (e, x) }
  return x

partial def rCtx (Γ : List VExpr) : RM Expr := do
  let k := ptrOf Γ
  if let some (Γ', x) := (← get).ctx[k]? then
    if samePtr Γ Γ' then return x
  let x ← match Γ with
    | [] => canon (mkApp (mkConst ``List.nil [.zero]) vexprTy)
    | A :: Γ' => do canon (mkApp3 (mkConst ``List.cons [.zero]) vexprTy (← rx A) (← rCtx Γ'))
  modify fun s => { s with ctx := s.ctx.insert k (Γ, x) }
  return x

def vEq (a b : VExpr) : RM Bool := do return (← rx a) == (← rx b)

def rConst (ci : VConstant) : RM Expr := do
  return mkApp2 (mkConst ``VConstant.mk) (mkRawNatLit ci.uvars) (← rx ci.type)

def rDefEq (df : VDefEq) : RM Expr := do
  return mkApp4 (mkConst ``VDefEq.mk) (mkRawNatLit df.uvars) (← rx df.lhs) (← rx df.rhs) (← rx df.type)

/-- `Eq.refl x` at type `ty`: the kernel checks it against the stated equation by evaluation. -/
def eqRefl (ty x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x
def trueRefl : Expr := eqRefl (mkConst ``Bool) (mkConst ``Bool.true)

/-- A named fact of the final term: a fresh free variable bound by `replayRows`' lambda telescope. -/
def newHave (ty val : Expr) : RM Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with haves := s.haves.push (id, ty, val) }
  return mkFVar id

/-- `env.constants c = some ci`, proved once per constant (by evaluation). -/
def constPf (c : Name) : RM (VConstant × Expr) := do
  if let some r := (← get).hc[c]? then return r
  let some ci := (← read).consts c | throwError "replay: unknown constant {c}"
  let ciE ← rConst ci
  let optTy := mkApp (mkConst ``Option [.zero]) (mkConst ``VConstant)
  let rhs := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``VConstant) ciE
  let lhs := mkApp2 (mkConst ``VEnv.constants) (← read).envE (← rName c)
  let r := (ci, ← newHave (mkApp3 (mkConst ``Eq [.succ .zero]) optTy lhs rhs) (eqRefl optTy rhs))
  modify fun s => { s with hc := s.hc.insert c r }
  return r

/-- `env.defeqs df` for the pin equation named `c`, once per name. -/
def defeqPf (c : Name) : RM (VDefEq × Expr) := do
  if let some r := (← get).hd[c]? then return r
  let ctx ← read
  let some df := ctx.defs c | throwError "replay: no equation {c}"
  let dfE ← rDefEq df
  let h := eqRefl (mkApp (mkConst ``Option [.zero]) (mkConst ``VDefEq))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``VDefEq) dfE)
  let r := (df, ← newHave (mkApp2 (mkConst ``VEnv.defeqs) ctx.envE dfE)
    (mkApp4 (mkConst ``defeq_of_lookup) ctx.opE (← rName c) dfE h))
  modify fun s => { s with hd := s.hd.insert c r }
  return r

def lvlStr : VLevel → String
  | .zero => "0" | .succ l => s!"S({lvlStr l})" | .max a b => s!"max({lvlStr a},{lvlStr b})"
  | .imax a b => s!"imax({lvlStr a},{lvlStr b})" | .param i => s!"p{i}"

/-- Where two terms first differ (a path of child indices and the two heads), for error messages. -/
partial def firstDiff : VExpr → VExpr → String
  | .app f a, .app f' a' => if f == f' then "1." ++ firstDiff a a' else "0." ++ firstDiff f f'
  | .lam A b, .lam A' b' => if A == A' then "1." ++ firstDiff b b' else "0." ++ firstDiff A A'
  | .forallE A b, .forallE A' b' => if A == A' then "1." ++ firstDiff b b' else "0." ++ firstDiff A A'
  | x, y => s!"[{head x} vs {head y}]"
where head : VExpr → String
  | .bvar i => s!"bvar {i}" | .sort _ => "sort" | .const c ls => s!"const {c} {ls.map lvlStr}" | .app .. => "app"
  | .lam .. => "lam" | .forallE .. => "forallE"

/-- A rule lemma applied to `env`, `U = 0`, `Γ` and the rest. -/
def rule (n : Name) (Γ : List VExpr) (args : Array Expr) : RM Expr := do
  modify fun s => { s with nodes := s.nodes + 1 }
  return mkAppN (mkConst n) (#[(← read).envE, mkNatLit 0, ← rCtx Γ] ++ args)

/-- `some T = some T`, the equation `lookupTy` is checked against. -/
def trueReflOpt (T : Expr) : Expr :=
  eqRefl (mkApp (mkConst ``Option [.zero]) vexprTy) (mkApp2 (mkConst ``Option.some [.zero]) vexprTy T)

/-- A progress line appended to the file `$REPLAY_LOG` (if set), flushed: a run killed for memory still shows the
stage it was in. Not stderr: a command's streams are captured into its messages, printed when it ends. -/
def progress (s : String) : IO Unit := do
  let some p ← IO.getEnv "REPLAY_LOG" | return
  let h ← IO.FS.Handle.mk p .append
  h.putStrLn s
  h.flush

def failR {α} (msg : String) : RM α := throwError "replay: {msg}"

/-- Reduction rounds a search may take: a bound on its loops, not a tuned value (a question it cannot answer within
the bound fails the replay, loudly). -/
def searchBudget : Nat := 256

/-! ## The replay: typing, conversion and the search, emitting the derivation -/

mutual
/-- `Γ ⊢ e : T`, with its proof. -/
partial def infer (Γ : List VExpr) (e : VExpr) : RM (VExpr × Expr) := do
  let key := (← rCtx Γ, ← rx e, ← rx e)
  if let some r := (← get).memo[key]? then return r
  let r ← match e with
    | .bvar i => do
      let some T := lookupTy Γ i | failR s!"loose bvar {i}"
      pure (T, ← rule ``r_bvar Γ #[mkRawNatLit i, ← rx T, trueReflOpt (← rx T)])
    | .sort _ => check Γ e e .sort
    | .const .. => check Γ e e .const
    | .app f a => do
      let (Tf, hf) ← infer Γ f
      let (A, B, hf) ← toPi Γ f f Tf hf
      let (Ta, ha) ← infer Γ a
      let ha ← rety Γ a a Ta A ha
      let R := B.inst a
      pure (R, ← rule ``r_app Γ #[← rx f, ← rx f, ← rx a, ← rx a, ← rx A, ← rx B, ← rx R, hf, ha,
        eqRefl vexprTy (← rx R)])
    | .lam A body => do
      let (TA, hA) ← infer Γ A
      let (u, hA) ← toSort Γ A A TA hA
      let (B, hb) ← infer (A :: Γ) body
      pure (.forallE A B, ← rule ``r_lam Γ #[← rx A, ← rx A, ← rx body, ← rx body, ← rx B, ← rLevel u, hA, hb])
    | .forallE A B => do
      let (TA, hA) ← infer Γ A
      let (u, hA) ← toSort Γ A A TA hA
      let (TB, hB) ← infer (A :: Γ) B
      let (v, hB) ← toSort (A :: Γ) B B TB hB
      pure (.sort (.imax u v), ← rule ``r_pi Γ #[← rx A, ← rx A, ← rx B, ← rx B, ← rLevel u, ← rLevel v, hA, hB])
  modify fun s => { s with memo := s.memo.insert key r }
  return r

/-- `Γ ⊢ a ≡ b : S` (proof `h`) at a sort, through `S`'s head normal form. -/
partial def toSort (Γ : List VExpr) (a b S : VExpr) (h : Expr) : RM (VLevel × Expr) := do
  match S with
  | .sort u => pure (u, h)
  | _ =>
    match ← whnfS Γ S searchBudget with
    | (.sort u, c) => do
      let (S', hS) ← check Γ S (.sort u) c
      match S' with
      | .sort v => pure (u, ← rule ``r_conv Γ #[← rx a, ← rx b, ← rx S, ← rx (.sort u), ← rLevel v, hS, h])
      | _ => failR "a sort's retype is not at a sort"
    | _ => failR "not a sort"

/-- `Γ ⊢ a ≡ b : T` (proof `h`) at a Π, through `T`'s head normal form. -/
partial def toPi (Γ : List VExpr) (a b T : VExpr) (h : Expr) : RM (VExpr × VExpr × Expr) := do
  match T with
  | .forallE A B => pure (A, B, h)
  | _ =>
    match ← whnfS Γ T searchBudget with
    | (.forallE A B, c) => do
      let (S, hT) ← check Γ T (.forallE A B) c
      let (u, hT) ← toSort Γ T (.forallE A B) S hT
      pure (A, B, ← rule ``r_conv Γ #[← rx a, ← rx b, ← rx T, ← rx (.forallE A B), ← rLevel u, hT, h])
    | _ => failR "not a Π"

/-- Retype `Γ ⊢ a ≡ b : X` (proof `h`) to `Y` through a certificate for `X ≡ Y` that the search finds. -/
partial def rety (Γ : List VExpr) (a b X Y : VExpr) (h : Expr) : RM Expr := do
  if ← vEq X Y then return h
  let (S, hXY) ← check Γ X Y .refl
  let (u, hXY) ← toSort Γ X Y S hXY
  rule ``r_conv Γ #[← rx a, ← rx b, ← rx X, ← rx Y, ← rLevel u, hXY, h]

/-- `Γ ⊢ e₁ ≡ e₂ : T` through the certificate `c`, with its proof (`refl` between different terms: the search's). -/
partial def check (Γ : List VExpr) (e₁ e₂ : VExpr) (c : RC) : RM (VExpr × Expr) := do
  let key := (← rCtx Γ, ← rx e₁, ← rx e₂)
  if let some r := (← get).memo[key]? then return r
  let r ← match c with
    | .refl =>
      if ← vEq e₁ e₂ then infer Γ e₁ else
      match ← eqS Γ e₁ e₂ searchBudget with
      | some c => check Γ e₁ e₂ c
      | none => failR s!"no certificate found for a pair that differs at {firstDiff e₁ e₂}"
    | .symm c => do
      let (T, h) ← check Γ e₂ e₁ c
      pure (T, ← rule ``r_symm Γ #[← rx e₂, ← rx e₁, ← rx T, h])
    | .trans m c₁ c₂ => do
      let (T₁, h₁) ← check Γ e₁ m c₁
      let (T₂, h₂) ← check Γ m e₂ c₂
      let h₂ ← rety Γ m e₂ T₂ T₁ h₂
      pure (T₁, ← rule ``r_trans Γ #[← rx e₁, ← rx m, ← rx e₂, ← rx T₁, h₁, h₂])
    | .sort => match e₁, e₂ with
      | .sort l, .sort l' => do
        unless wfB 0 l && wfB 0 l' && levelEqB l l' do failR "sort levels"
        pure (.sort l.succ, ← rule ``r_sort Γ #[← rLevel l, ← rLevel l', trueRefl])
      | _, _ => failR "sort cert"
    | .const => match e₁, e₂ with
      | .const n ls, .const n' ls' => do
        unless n == n' do failR "const names"
        let (ci, hc) ← constPf n
        unless ls.length == ci.uvars && ls.all (wfB 0) && levelsEqB 0 ls ls' do failR s!"const levels {n}"
        let R := ci.type.instL ls
        pure (R, ← rule ``r_const Γ #[← rName n, ← rConst ci, ← rList vlevelTy rLevel ls,
          ← rList vlevelTy rLevel ls', ← rx R, hc, trueRefl, eqRefl vexprTy (← rx R)])
      | _, _ => failR "const cert"
    | .app cf ca => match e₁, e₂ with
      | .app f a, .app f' a' => do
        let (Tf, hf) ← check Γ f f' cf
        let (A', ha) ← check Γ a a' ca
        let (A, B, hf) ← toPi Γ f f' Tf hf
        let ha ← rety Γ a a' A' A ha
        let R := B.inst a
        pure (R, ← rule ``r_app Γ #[← rx f, ← rx f', ← rx a, ← rx a', ← rx A, ← rx B, ← rx R, hf, ha,
          eqRefl vexprTy (← rx R)])
      | _, _ => failR "app cert"
    | .lam cA cb => match e₁, e₂ with
      | .lam A b, .lam A' b' => do
        let (S, hA) ← check Γ A A' cA
        let (B, hb) ← check (A :: Γ) b b' cb
        let (u, hA) ← toSort Γ A A' S hA
        pure (.forallE A B, ← rule ``r_lam Γ #[← rx A, ← rx A', ← rx b, ← rx b', ← rx B, ← rLevel u, hA, hb])
      | _, _ => failR "lam cert"
    | .pi cA cB => match e₁, e₂ with
      | .forallE A B, .forallE A' B' => do
        let (S, hA) ← check Γ A A' cA
        let (S', hB) ← check (A :: Γ) B B' cB
        let (u, hA) ← toSort Γ A A' S hA
        let (v, hB) ← toSort (A :: Γ) B B' S' hB
        pure (.sort (.imax u v), ← rule ``r_pi Γ #[← rx A, ← rx A', ← rx B, ← rx B', ← rLevel u, ← rLevel v,
          hA, hB])
      | _, _ => failR "pi cert"
    | .beta => match e₁ with
      | .app (.lam A e) a => do
        let r := e.inst a
        unless ← vEq e₂ r do failR "beta result"
        let (B, hb) ← infer (A :: Γ) e
        let (A', ha) ← infer Γ a
        let ha ← rety Γ a a A' A ha
        let R := B.inst a
        pure (R, ← rule ``r_beta Γ #[← rx A, ← rx e, ← rx a, ← rx B, ← rx r, ← rx R, hb, ha,
          eqRefl vexprTy (← rx r), eqRefl vexprTy (← rx R)])
      | _ => failR "beta cert"
    | .delta n ls => do
      let (df, hd) ← defeqPf n
      let L := df.lhs.instL ls
      let R := df.rhs.instL ls
      unless ls.length == df.uvars && ls.all (wfB 0) do failR s!"delta {n}: levels"
      unless (← vEq e₁ L) && (← vEq e₂ R) do failR s!"delta {n}: sides {firstDiff e₁ L} / {firstDiff e₂ R}"
      let T := df.type.instL ls
      pure (T, ← rule ``r_extra Γ #[← rDefEq df, ← rList vlevelTy rLevel ls, ← rx L, ← rx R, ← rx T, hd,
        trueRefl, eqRefl vexprTy (← rx L), eqRefl vexprTy (← rx R), eqRefl vexprTy (← rx T)])
    | .pirr => do
      let (P, h₁) ← infer Γ e₁
      let (P', h₂) ← infer Γ e₂
      let h₂ ← rety Γ e₂ e₂ P' P h₂
      let (S, hP) ← infer Γ P
      let (u, hP) ← toSort Γ P P S hP
      unless wfB 0 u && levelEqB u .zero do failR "pirr at a non-proposition"
      pure (P, ← rule ``r_pirr Γ #[← rx P, ← rx e₁, ← rx e₂, ← rLevel u, hP, trueRefl, h₁, h₂])
    | .eta => match e₁ with
      | .lam A (.app f (.bvar 0)) => do
        unless ← vEq f e₂.lift do failR "eta shape"
        let (T, h) ← infer Γ e₂
        let (A', B, h) ← toPi Γ e₂ e₂ T h
        let h ← rety Γ e₂ e₂ (.forallE A' B) (.forallE A B) h
        pure (.forallE A B, ← rule ``r_eta Γ #[← rx A, ← rx B, ← rx e₂, ← rx f, h, eqRefl vexprTy (← rx f)])
      | _ => failR "eta cert"
  modify fun s => { s with memo := s.memo.insert key r }
  return r

/-- One head step that unfolds no definition: β, or a rule of the pins (a recursor or η rule) at the head, its
non-binder arguments (the major premise) first brought to head normal form. -/
partial def stepCore (Γ : List VExpr) (e : VExpr) (k : Nat) : RM (Option (VExpr × RC)) := do
  if let some r := betaHead e then return some r
  let (.const r ls, as) := spine e | return none
  let some rules := (← read).ix.pats[r]? | return none
  for (nm, df) in rules do
    let (n, body) := lams df.lhs
    let pas := (spine body).2
    if pas.length > as.length then continue
    let rest := as.drop pas.length
    let mut pre : List VExpr := []
    for (p, a) in pas.zip (as.take pas.length) do
      match p with
      | .bvar _ => pre := pre ++ [a]
      | _ => pre := pre ++ [(← whnfS Γ a k).1]
    let some (σ, lv) := matchP n (Array.replicate n none) (Array.replicate df.uvars none) body
      (mkSpine (.const r ls) pre) | continue
    unless σ.all (·.isSome) do continue
    let ls' := lv.toList.map (·.getD .zero)
    let σs := σ.toList.map (·.getD (.bvar 0))
    let t2 := mkSpine (df.lhs.instL ls') (σs ++ rest)
    let (t1, c21) := betaN n t2
    let t3 := mkSpine (df.rhs.instL ls') (σs ++ rest)
    let (t4, c34) := betaN n t3
    let some c01 ← eqS Γ e t1 k | continue
    let c23 := appWrap (.delta nm ls') (σs.length + rest.length)
    return some (t4, transC e t1 t4 c01 (transC t1 t2 t4 (.symm c21) (transC t2 t3 t4 c23 c34)))
  return none

/-- Head steps that unfold no definition, chained. -/
partial def whnfCoreS (Γ : List VExpr) (e : VExpr) (k : Nat) : RM (VExpr × RC) := do
  match ← stepCore Γ e k with
  | some (e', c) => do let (e'', c') ← whnfCoreS Γ e' k; pure (e'', transC e e' e'' c c')
  | none => pure (e, .refl)

/-- A head normal form: core steps, then the head definition unfolded, repeated. -/
partial def whnfS (Γ : List VExpr) (e : VExpr) (k : Nat) : RM (VExpr × RC) := do
  let (e₁, c₁) ← whnfCoreS Γ e k
  match ← unfold1 e₁ with
  | some (e₂, c₂) => do let (e₃, c₃) ← whnfS Γ e₂ k; pure (e₃, transC e e₁ e₃ c₁ (transC e₁ e₂ e₃ c₂ c₃))
  | none => pure (e₁, c₁)

/-- The head constant's definition unfolded once. -/
partial def unfold1 (e : VExpr) : RM (Option (VExpr × RC)) := do
  let (.const c ls, as) := spine e | return none
  let some (nm, df) := (← read).ix.unf[c]? | return none
  unless ls.length == df.uvars do return none
  return some (mkSpine (df.rhs.instL ls) as, appWrap (.delta nm ls) as.length)

/-- Which of two δ-heads to unfold first, as Lean's kernel orders them (`compare` on reducibility hints,
kernel/declaration.cpp): an abbreviation first, then the greater regular height; `.lt` unfolds the left side, `.gt`
the right, `.eq` both. The hints are the running environment's for the same names (Init's, as the pins' are). The
order only steers the search: every certificate it yields is checked. -/
partial def unfoldFirst (a b : VExpr) : RM Ordering := do
  let env ← getEnv
  let hint (e : VExpr) : ReducibilityHints := match spine e with
    | (.const c _, _) => match env.find? c with | some (.defnInfo d) => d.hints | _ => .regular 0
    | _ => .regular 0
  return match hint a, hint b with
    | .regular h₁, .regular h₂ => if h₁ > h₂ then .lt else if h₁ < h₂ then .gt else .eq
    | .abbrev, .abbrev | .opaque, .opaque => .eq
    | .opaque, _ => .gt
    | _, .opaque => .lt
    | .abbrev, _ => .lt
    | _, .abbrev => .gt

/-- `a` is a proof: its type's type is `Prop`. -/
partial def isProof (Γ : List VExpr) (a : VExpr) : RM Bool := do
  try
    let (T, _) ← infer Γ a
    let (S, _) ← infer Γ T
    match (← whnfS Γ S 8).1 with
    | .sort u => pure (wfB 0 u && levelEqB u .zero)
    | _ => pure false
  catch _ => pure false

/-- A certificate for `Γ ⊢ a ≡ b`, searched with `k` reduction rounds left (`none`: not found). -/
partial def eqS (Γ : List VExpr) (a b : VExpr) (k : Nat) : RM (Option RC) := do
  if a == b then return some .refl
  if let some c := congCert a b then return some c
  let key := (← rCtx Γ, ← rx a, ← rx b)
  if let some r := (← get).smemo[key]? then return r
  modify fun s => { s with searches := s.searches + 1 }
  if (← read).trace then
    let hd (e : VExpr) : String := match spine e with
      | (.const c _, as) => s!"{c}/{as.length}" | (.lam .., as) => s!"lam/{as.length}"
      | (.bvar i, as) => s!"#{i}/{as.length}" | (.sort _, as) => s!"sort/{as.length}" | (_, as) => s!"pi/{as.length}"
    progress s!"eqS k={k} |Γ|={Γ.length} {hd a} ~ {hd b} sizes {vsize 100000 a} {vsize 100000 b}"
  let r ← eqS' Γ a b k
  modify fun s => { s with smemo := s.smemo.insert key r }
  return r

partial def eqS' (Γ : List VExpr) (a b : VExpr) (k : Nat) : RM (Option RC) := do
  -- congruence first
  match a, b with
  | .lam A x, .lam B y =>
    if let some cA ← eqS Γ A B k then
      if let some cx ← eqS (A :: Γ) x y k then return some (.lam cA cx)
  | .forallE A x, .forallE B y =>
    if let some cA ← eqS Γ A B k then
      if let some cx ← eqS (A :: Γ) x y k then return some (.pi cA cx)
  | _, _ => pure ()
  let (fa, as) := spine a
  let (fb, bs) := spine b
  if as.length == bs.length && 0 < as.length && (congCert fa fb).isSome then
    let mut c := (congCert fa fb).get!
    let mut ok := true
    for (x, y) in as.zip bs do
      match ← eqS Γ x y k with
      | some cx => c := .app c cx
      | none => ok := false; break
    if ok then return some c
  if k == 0 then return none
  let k := k - 1
  -- reduction that unfolds no definition
  let (a', ca) ← whnfCoreS Γ a k
  let (b', cb) ← whnfCoreS Γ b k
  if a' != a || b' != b then
    let some c ← eqS Γ a' b' k | return none
    return some (transC a a' b ca (transC a' b' b c (.symm cb)))
  if ← isProof Γ a then return some .pirr
  -- δ: unfold the side(s) with a definition at the head; of two, in the kernel's lazy δ order (`unfoldFirst`)
  match ← unfold1 a, ← unfold1 b with
  | some (a', ca), some (b', cb) =>
    match ← unfoldFirst a b with
    | .lt =>
      let some c ← eqS Γ a' b k | return none
      return some (transC a a' b ca c)
    | .gt =>
      let some c ← eqS Γ a b' k | return none
      return some (transC a b' b c (.symm cb))
    | .eq =>
      let some c ← eqS Γ a' b' k | return none
      return some (transC a a' b ca (transC a' b' b c (.symm cb)))
  | some (a', ca), none =>
    let some c ← eqS Γ a' b k | return none
    return some (transC a a' b ca c)
  | none, some (b', cb) =>
    let some c ← eqS Γ a b' k | return none
    return some (transC a b' b c (.symm cb))
  | none, none =>
    -- η: a λ against a non-λ
    match a, b with
    | .lam A _, _ =>
      let bη := VExpr.lam A (.app b.lift (.bvar 0))
      let some c ← eqS Γ a bη k | return none
      return some (transC a bη b c .eta)
    | _, .lam B _ =>
      let aη := VExpr.lam B (.app a.lift (.bvar 0))
      let some c ← eqS Γ aη b k | return none
      return some (transC a aη b (.symm .eta) c)
    | _, _ => return none
end

/-- A row `(Δ, l, r, T)`: `Δ.reverse ⊢ l ≡ r : T`, with its proof. -/
def row (Δ : List VExpr) (l r T : VExpr) : RM Expr := do
  let Γ := Δ.reverse
  let (T₁, h) ← check Γ l r .refl
  rety Γ l r T₁ T h

/-! ## The tactic -/

/-- The proof of `RowsOk op.env op.rows` as one term: every row's derivation inline, the lookup facts they share bound
once in a lambda telescope applied to their proofs. The term goes to the goal; Lean's own declaration path (the
`theorem` that holds the tactic) adds it, so the kernel checks it and no metaprogram declares anything. -/
def replayRows (op : Name) : MetaM Expr := do
  let t0 ← IO.monoMsNow
  let opE := mkConst op
  let some ov ← defValue? op | throwError "replay_rows: {op} is not a definition"
  let a ← ctorArgs ``WFOp.mk ov
  progress s!"{op}: evaluating groups and rows"
  let groups ← evalData (List Core.CoreGroup) a[0]!
  let rows ← evalData (List Row) a[3]!
  progress s!"{op}: decoding pins"
  let (C, D) ← (do
    return (← decList (decPair decName decConstant) a[1]!, ← decList (decPair decName decDefEq) a[2]!) : DecM _).run' {}
  let core := Core.coreEnvOf groups
  let ctx : Ctx := { opE, envE := mkApp (mkConst ``WFOp.env) opE,
                     consts := fun n => match core.constants n with | some c => some c | none => List.lookup n C,
                     defs := (List.lookup · D), ix := EqIndex.ofDefs D,
                     trace := (← IO.getEnv "REPLAY_TRACE").isSome }
  let t1 ← IO.monoMsNow
  logInfo s!"{op}: decode {t1 - t0} ms; {rows.length} rows, {C.length} constants, {D.length} equations"
  let mut st : RState := {}
  let mut pfs : Array Expr := #[]
  for ((Δ, l, r, T), i) in rows.zipIdx do
    progress s!"row {i}: start"
    let ta ← IO.monoMsNow
    let n0 := st.nodes
    let (pf, st') ← (row Δ l r T : RM _).run ctx |>.run st
    st := st'
    pfs := pfs.push pf
    logInfo s!"row {i}: replay {(← IO.monoMsNow) - ta} ms ({st.nodes - n0} rule nodes)"
  -- `op.rows = [row₀, …]` by evaluation, and that list's `RowsOk` from the rows' derivations
  let rowTy ← inferType a[3]!
  let (lit, hs) ← (do
      let mut lit := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Row)
      let mut hs := mkApp (mkConst ``rowsOk_nil) ctx.envE
      for ((Δ, l, r, T), h) in (rows.zip pfs.toList).reverse do
        let (ΔE, lE, rE, TE) := (← rList vexprTy rx Δ, ← rx l, ← rx r, ← rx T)
        hs := mkAppN (mkConst ``rowsOk_cons) #[ctx.envE, ΔE, lE, rE, TE, lit, h, hs]
        let rowE ← mkAppM ``Prod.mk #[ΔE, ← mkAppM ``Prod.mk #[lE, ← mkAppM ``Prod.mk #[rE, TE]]]
        lit := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Row) rowE lit
      return (lit, hs) : RM _).run ctx |>.run' st
  let rowsE := mkApp (mkConst ``WFOp.rows) opE
  let body := mkAppN (mkConst ``rowsOk_of_eq) #[ctx.envE, rowsE, lit, eqRefl rowTy lit, hs]
  -- the shared facts: `(fun h₀ … hₖ => body) p₀ … pₖ`, one telescope the kernel reads in a loop
  let hv := st.haves
  let fvs := hv.map fun (id, _, _) => mkFVar id
  let mut tel := body.abstract fvs
  for k in [0:hv.size] do
    let i := hv.size - 1 - k
    let ty := hv[i]!.2.1
    unless !ty.hasFVar do throwError "replay_rows: fact {i}'s statement mentions another fact"
    tel := Expr.lam (Name.mkSimple s!"h{i}") ty tel .default
  let t2 ← IO.monoMsNow
  logInfo s!"{op}: {rows.length} rows, {hv.size} shared facts, {st.nodes} rule nodes, {st.searches} searches, {t2 - t0} ms in all"
  return mkAppN tel (hv.map fun (_, _, v) => v)

open Elab Tactic in
/-- `theorem NAME : RowsOk OP.env OP.rows := by replay_rows OP`. -/
elab "replay_rows " op:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let o ← realizeGlobalConstNoOverloadWithInfo op
    g.assign (← replayRows o)

end Soulgem.SpecK.NatOps.Replay
