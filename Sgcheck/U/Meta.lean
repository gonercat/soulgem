import Lean4Lean.Theory.Typing.Strong
import Sgcheck.U.Check
import Sgcheck.U.OpsSpec
import Sgcheck.U.Det
import Sgcheck.U.GenAdm

/-! # The untyped checker's hypothesis and invariants

The checker (`Check.lean`) runs lean4lean's untyped conversion. Its soundness needs uniqueness of typing and
Π-injectivity of Spec_K's judgment, which are open (upstream lean4lean leaves `IsDefEqU.sort_inv` and
`IsDefEqU.forallE_inv_stratified` as `sorry`, Theory/Typing/Injectivity.lean at 23fd034, and derives `IsDefEq.uniq`
from them). They enter as the named Prop `PiInjK`, an argument of every soundness theorem below; nothing here assumes
them as axioms.

`PiInjK` ranges over the environments in which `AdmitsK` checks a declaration's typing (`CheckEnvK`): an admitted
prefix's environment with the declaration's literals introduced (`LitsPre`). A general form over every `VEnv` would be
false (an environment may declare `Π Nat Nat ≡ Π Bool Nat` as a definitional equation), so a proof of Π-injectivity for
Spec_K's judgment in its own environments discharges `PiInjK` directly. Its last two fields are upstream's statements
(`IsDefEq.uniq`, `IsDefEqU.forallE_inv`) at those environments.

Subject reduction needs no field: every reduction the checker takes is justified by a derivation of `IsDefEq`, and
`IsDefEq.hasType` (vendored Lemmas.lean) types both sides of any derivation. Inversion of typing (`HasType.app_inv`,
`lam_inv`, `const_inv`, `bvar_inv`) is upstream's `Strong.lean`, proved without Π-injectivity for `Ordered`
environments. That Spec_K's environments are `Ordered` is the field `ordered`: Spec_K types definitions (`DefWF`) and
a block's types and constructors (`SBlock.WF`) but not its generated recursors, ι, η and projection rules, literal
constants or the core base (the model's `rec_typed` is semantic), so `Ordered` is the recursor-typing theorem for every
block kind. It is a hypothesis here, never an axiom. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK Soulgem.SpecK.Transfer Lean4Lean.VEnv Soulgem.BlockModel


/-- `env` is a typing environment of the walk whose records are `rec`: `AdmitsKT`'s `defn`, `thm`, `opaq`, `plain` and
`nested` steps check their judgments in a `LitsPre` environment. -/
def TypingEnvKR (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ E envP d, AdmitsKT baseU E envP rec ∧ LitsPre E d envP env

/-- The environments of a plain step after its block is well formed (`PlainPrem`): the types and constructors
declared (`env₂`), then a typed prefix `gs` of what the step generates (`plainGen`: recursors, ι, η, π). The sweep types
each generated declaration in the environment before it. -/
def PlainStage (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ (E : List KDecl) (envP env₀ env' envπ env₁ env₂ : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) (n : Nat) (b : Spec.SBlock) (gs : List Gen),
    AdmitsKT baseU E envP rec ∧ PlainPrem baseU E envP env₀ env' envπ rec lps nps tys recs n b ∧
    plainRefusedB tys b = true ∧
    b.withTypes env₀ = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
    gs <+: plainGen tys b ∧ Typed env₂ gs env

/-- The environments of a nested step after its block is well formed (`NestedPrem`): a typed prefix of what the step
generates (`nestedGen`). -/
def NestedStage (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ (E : List KDecl) (envP env₀ env' envπ : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) (n : Nat) (ud : Spec.UDecl) (b : Spec.SBlock) (tr : Spec.Translated) (fams : List Spec.Fam)
    (gs : List Gen),
    AdmitsKT baseU E envP rec ∧ NestedPrem baseU E envP env₀ env' envπ rec lps nps tys recs n ud b tr fams ∧
    gs <+: nestedGen tys tr b ud.types.length rec fams ∧ Typed env₀ gs env ∧
      nestedDataB tr b ud.types.length = true ∧ Glued.NestedRefused tys tr b ud.types.length rec fams ∧
      Glued.NestedExtra tr b ud.types.length rec env₀

/-- Spec_K's typing environments and the others the sweep asks a judgment in: a typing environment with the block's
types declared, once they are checked to be types there (`checkWFBy` asks about the constructors only then; without
that clause a block `S : #0` would give an environment with no `VEnv.Ordered` derivation, `MetaK` false there and
`PiInjK` false), and the stages of a block step after its block is well formed (`PlainStage`,
`NestedStage`), each generated declaration typed at its stage. -/
def CheckEnvKR (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  TypingEnvKR env rec ∨ (∃ (env₀ : VEnv) (b : Spec.SBlock), TypingEnvKR env₀ rec ∧
    (∀ t ∈ b.types, env₀.IsType b.uvars [] t.type) ∧ b.withTypes env₀ = some env) ∨
  PlainStage env rec ∨ NestedStage env rec

/-- `CheckEnvKR` with the records forgotten. -/
def TypingEnvK (env : VEnv) : Prop := ∃ rec, TypingEnvKR env rec
def CheckEnvK (env : VEnv) : Prop := ∃ rec, CheckEnvKR env rec

/-- The environment is in order, with uniqueness of typing and Π-injectivity (upstream `VEnv.Ordered`,
`IsDefEq.uniq`, `IsDefEqU.forallE_inv`). -/
structure MetaK (env : VEnv) : Prop where
  ordered : env.Ordered
  uniq {U : Nat} {Γ : List VExpr} {e₁ e₂ e₃ A B : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEq U Γ e₁ e₂ A → env.IsDefEq U Γ e₂ e₃ B → ∃ u, env.IsDefEq U Γ A B (.sort u)
  forallE_inv {U : Nat} {Γ : List VExpr} {A A' B B' : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEqU U Γ (.forallE A B) (.forallE A' B') →
    (∃ u, env.IsDefEq U Γ A A' (.sort u)) ∧ ∃ u, env.IsDefEq U (A :: Γ) B B' (.sort u)

/-! ### Injectivity of inductive type formers

The projection comparison (`projEq`) reads that two applications of one inductive type former, convertible at a
sort, have convertible arguments. That is false for a constant that merely has the shape of a block's former: a
definition `S (_ : Type) : Type := E0` with a hand-written `S.rec` matches a phantom empty block `S (α : Type)` added
to some earlier environment, while `S Bool ≡ S Nat` by δ. So the formers are named by the walk that built the
environment: the blocks its `plain` steps added. In `rec` those are the `RBlock.plain` records other than the core
step's `Nonempty` record (`coreRecK`); a nested step's record has auxiliary types, so it is never `RBlock.plain`. -/

/-- `S` is a member of a block that a `plain` step of the walk added. -/
def FormerOf (rec : List Spec.RBlock) (S : Name) : Prop :=
  ∃ b : Spec.SBlock, Spec.RBlock.plain b ∈ rec ∧ (∃ t ∈ b.types, t.name = S) ∧ S ≠ `Nonempty

/-- `S`'s applications, convertible at a sort, have pairwise convertible arguments (levels not compared). -/
def InjAt (env : VEnv) (S : Name) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} {ls ls' : List VLevel} {as as' : List VExpr} {u : VLevel}, OnCtx Γ (env.IsType U) →
    env.IsDefEq U Γ (as.foldl .app (.const S ls)) (as'.foldl .app (.const S ls')) (.sort u) →
    List.Forall₂ (env.IsDefEqU U Γ) as as'

/-- Former injectivity for every walk: in each environment Spec_K checks a typing in, each former of the walk's
`plain` blocks is injective. The Π-injectivity line's exit gives more (each pair at `A_i[as_<i]` over the former's
telescope, the `ind` token's `ArgsEq`); `InjAt` asks only some type per pair. -/
def FormerInjK : Prop := ∀ env rec, CheckEnvKR env rec → ∀ S, FormerOf rec S → InjAt env S

/-- The hypothesis: every environment Spec_K checks a typing in is in order, Spec_K's judgment has unique typing and
Π-injectivity there, and the walk's plain formers are injective. -/
def PiInjK : Prop := (∀ env, CheckEnvK env → MetaK env) ∧ FormerInjK

/-! ## The state's meaning -/

/-- Context `c`'s terms: entry `c` is `(binder type, outer context)`, the outer context below `c`. -/
def ctxOf (cs : Array (Nat × Nat)) (s : Store) (c : Nat) : List VExpr :=
  match c, cs[c]? with
  | 0, _ => []
  | _ + 1, none => []
  | c + 1, some (A, p) => if p < c + 1 then s.tm A :: ctxOf cs s p else []
termination_by c

/-- Context `c` of `st` under outer binders `Δ`. Every answer below holds for every `Δ`: a question about a closed
term is asked in the empty context (`ctxFor`), and its answer then covers the context it came from with no
strengthening lemma. -/
def Γx (st : St) (c : Nat) (Δ : List VExpr) : List VExpr := ctxOf st.cx st.s c ++ Δ

/-- Every level in `e` is well formed at `U` universes. The checker does not re-check level well-formedness, so a
checked input carries it (the translator's images are built by `VLevel.ofLevel` over the declaration's parameters). -/
def LevelsWF (U : Nat) : VExpr → Prop
  | .sort u => u.WF U
  | .const _ ls => ∀ l ∈ ls, l.WF U
  | .app f a => LevelsWF U f ∧ LevelsWF U a
  | .lam A b | .forallE A b => LevelsWF U A ∧ LevelsWF U b
  | .bvar _ => True

/-- `LevelsWF` decided. -/
def levelsWFB (U : Nat) : VExpr → Bool
  | .sort u => decide (u.WF U)
  | .const _ ls => ls.all fun l => decide (l.WF U)
  | .app f a => levelsWFB U f && levelsWFB U a
  | .lam A b | .forallE A b => levelsWFB U A && levelsWFB U b
  | .bvar _ => true

theorem levelsWFB_sound {U : Nat} : ∀ {e : VExpr}, levelsWFB U e = true → LevelsWF U e
  | .sort _, h => by simpa [levelsWFB, LevelsWF] using h
  | .const _ _, h => by simpa [levelsWFB, LevelsWF] using h
  | .app _ _, h => by
    simp only [levelsWFB, Bool.and_eq_true] at h; exact ⟨levelsWFB_sound h.1, levelsWFB_sound h.2⟩
  | .lam _ _, h => by
    simp only [levelsWFB, Bool.and_eq_true] at h; exact ⟨levelsWFB_sound h.1, levelsWFB_sound h.2⟩
  | .forallE _ _, h => by
    simp only [levelsWFB, Bool.and_eq_true] at h; exact ⟨levelsWFB_sound h.1, levelsWFB_sound h.2⟩
  | .bvar _, _ => trivial

section
variable (env : VEnv) (U : Nat)

/-! Each meaning holds in every context that `c` (under outer binders `Δ`) embeds into, an order-preserving
embedding `l` (lean4lean's `Ctx.Lift'`, the terms carried by `VExpr.lift'`), with its premises read in the target.
The computing context is the case `l = .refl` (`RedQ.base` ...). So an answer
computed `j` binders out serves a question in `c` whose terms are its lifts by weakening alone: a premise is never
moved outward, which would be strengthening (lean4lean UniqueTyping.lean `IsDefEqU.weakN_iff`, a `sorry` upstream). -/

/-- `r` is a reduct of `e`: well-typed `e` is definitionally equal to `r`. -/
def RedQ (c e r : Nat) (st : St) : Prop :=
  r < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm e).lift' l) → env.IsDefEqU U Γ' ((st.s.tm e).lift' l) ((st.s.tm r).lift' l)

/-- `t` is the type of well-typed `e` (arguments unchecked, lean4lean's `inferOnly`). -/
def InferQ (c e t : Nat) (st : St) : Prop :=
  t < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm e).lift' l) → env.HasType U Γ' ((st.s.tm e).lift' l) ((st.s.tm t).lift' l)

/-- `t` is the type of `e`, checked: only the levels are taken on trust. -/
def CheckQ (c e t : Nat) (st : St) : Prop :=
  t < st.s.size ∧ ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    LevelsWF U (st.s.tm e) → env.HasType U Γ' ((st.s.tm e).lift' l) ((st.s.tm t).lift' l)

/-- `true` means the two well-typed terms are definitionally equal. -/
def EqQ (c t s : Nat) (b : Bool) (st : St) : Prop :=
  b = true → ∀ Δ l Γ', Ctx.Lift' l (Γx st c Δ) Γ' → OnCtx Γ' (env.IsType U) →
    VExpr.WF env U Γ' ((st.s.tm t).lift' l) → VExpr.WF env U Γ' ((st.s.tm s).lift' l) →
      env.IsDefEqU U Γ' ((st.s.tm t).lift' l) ((st.s.tm s).lift' l)

end

/-- The checker's reading of the environment is faithful: constant types, equations, the numeral constants. The store
keeps levels in `lnorm` form, so a type or an equation side is held as `normLvE` of the environment's. -/
structure CxOK (env : VEnv) (cx : Cx) (st : St) : Prop where
  cty {n u t} : cx.cty n = some (u, t) → t < st.s.size ∧
    ∃ ci, env.constants n = some ci ∧ ci.uvars = u ∧ st.s.tm t = normLvE ci.type
  ds {n u l r} : cx.ds n = some (u, l, r) → l < st.s.size ∧ r < st.s.size ∧
    ∃ df, env.defeqs df ∧ df.uvars = u ∧ st.s.tm l = normLvE df.lhs ∧ st.s.tm r = normLvE df.rhs
  /-- An ι rule is offered only when its variables occur determinately (the sweep's `ruleSlot`
  runs `detB` in the rule's block environment, and `Det` is monotone in the environment). -/
  iota {r q u l rr} : cx.ds (Search.iotaName r q) = some (u, l, rr) →
    ∃ df, env.defeqs df ∧ df.uvars = u ∧ st.s.tm l = normLvE df.lhs ∧ st.s.tm rr = normLvE df.rhs ∧
      Det env u (lamSplit df.lhs).1 (lamSplit df.lhs).2
  /-- A structure recursor's projection templates (`Cx.projs`): each is a
  closed typed λ telescope over the former `S = r.getPrefix`'s parameters and a major `S ps`, whose variables occur
  determinately. `projEq` reads nothing else (with `ProjInj`): a wrong template only makes it refuse. -/
  projs {r u fns} : cx.projs r = some (u, fns) → ∀ f, some f ∈ fns.toList → f < st.s.size ∧
    ∃ fe Cs, st.s.tm f = normLvE fe ∧ (∃ T, env.HasType u [] (st.s.tm f) T) ∧
      (lamSplit fe).1 = Cs ++ [(varsL Cs.length).foldl .app (.const r.getPrefix ((List.range u).map .param))] ∧
      Det env u (lamSplit fe).1 (lamSplit fe).2
  fams : ∀ f ∈ cx.fams, f.Facts env
  zero : st.zero < st.s.size ∧ st.s.tm st.zero = .const ``Nat.zero []
  succ : st.succ < st.s.size ∧ st.s.tm st.succ = .const ``Nat.succ []
  btrue : st.btrue < st.s.size ∧ st.s.tm st.btrue = .const ``Bool.true []
  dbl : st.dbl < st.s.size ∧ st.s.tm st.dbl = normLvE Soulgem.Spec.dblV

/-- The formers of `cx`'s projection templates are injective in `env` (`InjAt`). Not part of `CxOK`: `InjAt` is not
monotone in the environment, so it is re-derived from `FormerInjK` for each checking environment (the walk's records
name the formers), while `CxOK` is carried through `withConsts`' intermediate environments, which no walk checks. -/
def ProjInj (env : VEnv) (cx : Cx) : Prop := ∀ {r u fns}, cx.projs r = some (u, fns) → InjAt env r.getPrefix

/-- What the state's tables mean in environment `env` at `U` universes: the context table is well formed as syntax
(a context's well-formedness is a premise at each use, since `infer` pushes binder types unchecked), and each cache
entry names a context of the table and ids of the store (so its meaning survives the state's growth, `St.Ext`) and
holds its function's postcondition. The failure set claims nothing. -/
structure StOK (env : VEnv) (U : Nat) (st : St) : Prop where
  store : st.s.Inv
  cx0 : 0 < st.cx.size
  ctx {c A p} : st.cx[c]? = some (A, p) → 0 < c → A < st.s.size ∧ p < c
  wc {c e r} : st.wc[(c, e)]? = some r → c < st.cx.size ∧ e < st.s.size ∧ RedQ env U c e r st
  wh {c e r} : st.wh[(c, e)]? = some r → c < st.cx.size ∧ e < st.s.size ∧ RedQ env U c e r st
  inf {c e t} : st.inf[(c, e)]? = some t → c < st.cx.size ∧ e < st.s.size ∧ InferQ env U c e t st
  chk {c e t} : st.chk[(c, e)]? = some t → c < st.cx.size ∧ e < st.s.size ∧ CheckQ env U c e t st
  eqv {c a b} : (c, a, b) ∈ st.eqv → c < st.cx.size ∧ a < st.s.size ∧ b < st.s.size ∧ EqQ env U c a b true st
  /-- A level instance of a stored term: its id is the store's `instL` of the cached one (a term's id never changes,
  `Store.Le`), so the entry survives the state's growth. -/
  il {i ls j} : st.il[(i, ls)]? = some j → i < st.s.size ∧ j < st.s.size ∧
    st.s.tm j = if ls.isEmpty then st.s.tm i else normLvE ((st.s.tm i).instL ls)
  /-- The store operations' `liftN` memo (carried across calls: an id keeps its term, so an entry stays true). -/
  lm : LiftMemoOK st.s st.lm

end Sgcheck.U
