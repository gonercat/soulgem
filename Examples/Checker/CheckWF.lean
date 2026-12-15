import Examples.Checker.LevelDec
import Checks.KReduce
import Examples.Checker.Restored
import Soulgem.Spec.WF
import Soulgem.Model.Level

/-! # A verified checker for `SBlock.WF` without conversion (`checkWF_sound`), and with given judgments
(`checkWFWith_sound`) for the judgments that need conversion -/

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec Soulgem.Checks

variable (env : VEnv) (U : Nat)

/-- The sort of `e`'s inferred type, when that type is a sort. -/
def sortOfInfer (Γ : List VExpr) (e : VExpr) : Option VLevel :=
  match Checks.infer env U Γ e with
  | some (.sort u) => some u
  | _ => none

variable {env U} in
theorem sortOfInfer_sound {Γ : List VExpr} {e : VExpr} {u : VLevel}
    (h : sortOfInfer env U Γ e = some u) : env.HasType U Γ e (.sort u) := by
  unfold sortOfInfer at h
  split at h
  · rename_i hT; cases h; exact Checks.infer_sound hT
  · cases h

/-- `e : Sort u`, its inferred sort equivalent to `u`. -/
def hasSortB (Γ : List VExpr) (e : VExpr) (u : VLevel) : Bool :=
  match sortOfInfer env U Γ e with
  | some u' => decide (u'.WF U) && decide (u.WF U) && levelEqB u' u
  | none => false

variable {env U} in
theorem hasSortB_sound {Γ : List VExpr} {e : VExpr} {u : VLevel}
    (h : hasSortB env U Γ e u = true) : env.HasType U Γ e (.sort u) := by
  unfold hasSortB at h
  split at h
  · rename_i u' hu
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨w', w⟩, he⟩ := h
    exact .defeqDF (.sortDF (of_decide_eq_true w') (of_decide_eq_true w) (levelEqB_sound he))
        (sortOfInfer_sound hu)
  · cases h

/-- Π-telescopes with equal binders ending in sorts of equivalent levels. -/
def sortTelB : VExpr → VExpr → Bool
  | .forallE A B, .forallE A' B' => decide (A = A') && sortTelB B B'
  | .sort l, .sort l' => decide (l'.WF U) && leN l l' && leN l' l
  | _, _ => false

theorem sortTelB_sound : ∀ {Γ : List VExpr} {A B T : VExpr}, Checks.infer env U Γ A = some T →
    sortTelB U A B = true → DefEqTy env U Γ A B := by
  intro Γ A
  induction A generalizing Γ with
  | forallE A B _ ihB =>
    intro B' T hi h
    cases B' with
    | forallE A' B'' =>
      simp only [sortTelB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Checks.infer] at hi
      split at hi
      · rename_i u v hA hB
        obtain ⟨w, hw⟩ := ihB hB h
        exact ⟨_, .forallEDF (Checks.infer_sound hA) hw⟩
      · cases hi
    | _ => simp [sortTelB] at h
  | sort l =>
    intro B' T hi h
    cases B' with
    | sort l' =>
      simp only [sortTelB, Bool.and_eq_true] at h
      obtain ⟨⟨hw, h1⟩, h2⟩ := h
      simp only [Checks.infer] at hi
      split at hi
      · rename_i hl
        exact ⟨_, .sortDF hl (of_decide_eq_true hw)
          (funext fun ls => Nat.le_antisymm (leN_sound h1 ls) (leN_sound h2 ls))⟩
      · cases hi
    | _ => simp [sortTelB] at h
  | _ => intro B' T _ h; cases B' <;> simp [sortTelB] at h

/-- `DefEqTy` by `defEqTyB` or `sortTelB`. -/
def defEqTyLB (Γ : List VExpr) (A B : VExpr) : Bool :=
  defEqTyB env U Γ A B || (match Checks.infer env U Γ A with
      | some _ => sortTelB U A B | none => false)

variable {env U} in
theorem defEqTyLB_sound {Γ : List VExpr} {A B : VExpr} (h : defEqTyLB env U Γ A B = true) :
    DefEqTy env U Γ A B := by
  unfold defEqTyLB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact defEqTyB_sound h
  · split at h
    · rename_i T hT; exact sortTelB_sound env U hT h
    · cases h

/-- `e : A` by inference, then syntax or `sortTelB`. -/
def typedAsB (Γ : List VExpr) (e A : VExpr) : Bool :=
  match Checks.infer env U Γ e with
  | some T => decide (T = A) || (match Checks.infer env U Γ T with
      | some _ => sortTelB U T A | none => false)
  | none => false

variable {env U} in
theorem typedAsB_sound {Γ : List VExpr} {e A : VExpr} (h : typedAsB env U Γ e A = true) :
    env.HasType U Γ e A := by
  unfold typedAsB at h
  split at h
  · rename_i T hT
    have he := Checks.infer_sound hT
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [← of_decide_eq_true h]; exact he
    · split at h
      · rename_i T' hT'
        obtain ⟨_, hd⟩ := sortTelB_sound env U hT' h
        exact .defeqDF hd he
      · cases h
  · cases h

theorem eval_of_isAlwaysZero' : ∀ {l : VLevel}, l.isAlwaysZero = true → ∀ ls, l.eval ls = 0
  | .zero, _, _ => rfl
  | .max a b, h, ls => by
    simp only [VLevel.isAlwaysZero, Bool.and_eq_true] at h
    simp [VLevel.eval, eval_of_isAlwaysZero' h.1 ls, eval_of_isAlwaysZero' h.2 ls]
  | .imax _ b, h, ls => by
    simp only [VLevel.isAlwaysZero] at h
    simp [VLevel.eval, Lean.Nat.imax, eval_of_isAlwaysZero' h ls]
  | .succ _, h, _ | .param _, h, _ => by simp [VLevel.isAlwaysZero] at h

/-! ## Judgments decided another way

The decider above has no conversion, so it refuses a block whose judgments need one (for example
  binder domains
under `outParam`). Each check below falls back to an oracle whose `true` answers hold in `env`
(`Oracle.Sound`): a list of judgments proved elsewhere (`Oracle.ofList`), or a checker with conversion certificates
(`convOracle`, Examples/Checker/CheckWFConv.lean). One decision then covers the block. -/

/-- A typing judgment of `SBlock.WF`. `AnnOK` is the `defEqTy` judgment against `consumeAnn`, `e : Sort u` the
`hasType` one. -/
inductive WJ where
  | isType (Γ : List VExpr) (A : VExpr)
  | hasType (Γ : List VExpr) (e A : VExpr)
  | defEqTy (Γ : List VExpr) (A B : VExpr)
  deriving DecidableEq

def WJ.Holds : WJ → Prop
  | .isType Γ A => env.IsType U Γ A
  | .hasType Γ e A => env.HasType U Γ e A
  | .defEqTy Γ A B => DefEqTy env U Γ A B

/-- Every judgment of `fs` holds in `env`. -/
def AllHold (fs : List WJ) : Prop := ∀ j ∈ fs, WJ.Holds env U j

theorem allHold_nil : AllHold env U [] := fun _ h => nomatch h

/-- The judgments the conversion-free checks miss, answered another way; `sortOf` gives some sort of a term. -/
structure Oracle where
  isType : List VExpr → VExpr → Bool
  hasType : List VExpr → VExpr → VExpr → Bool
  defEqTy : List VExpr → VExpr → VExpr → Bool
  sortOf : List VExpr → VExpr → Option VLevel

/-- Every `true` (or `some`) answer of `o` holds in `env`. -/
structure Oracle.Sound (o : Oracle) : Prop where
  isType : ∀ {Γ A}, o.isType Γ A = true → env.IsType U Γ A
  hasType : ∀ {Γ e A}, o.hasType Γ e A = true → env.HasType U Γ e A
  defEqTy : ∀ {Γ A B}, o.defEqTy Γ A B = true → DefEqTy env U Γ A B
  sortOf : ∀ {Γ e u}, o.sortOf Γ e = some u → env.HasType U Γ e (.sort u)

/-- The sort a given `e : Sort u` judgment names. -/
def sortOfJ (Γ : List VExpr) (e : VExpr) : WJ → Option VLevel
  | .hasType Γ' e' (.sort u) => if Γ' = Γ ∧ e' = e then some u else none
  | _ => none

/-- A list of judgments as an oracle: membership. -/
def Oracle.ofList (fs : List WJ) : Oracle where
  isType Γ A := fs.contains (.isType Γ A)
  hasType Γ e A := fs.contains (.hasType Γ e A)
  defEqTy Γ A B := fs.contains (.defEqTy Γ A B)
  sortOf Γ e := fs.findSome? (sortOfJ Γ e)

variable {env U} in
theorem Oracle.ofList_sound {fs : List WJ} (hf : AllHold env U fs) : (Oracle.ofList fs).Sound env U where
  isType h := hf _ (List.contains_iff_mem.mp h)
  hasType h := hf _ (List.contains_iff_mem.mp h)
  defEqTy h := hf _ (List.contains_iff_mem.mp h)
  sortOf {Γ e u} h := by
    obtain ⟨j, hj, hs⟩ := List.exists_of_findSome?_eq_some h
    unfold sortOfJ at hs
    split at hs
    · rename_i Γ' e' u'
      split at hs
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases hs; exact hf _ hj
      · cases hs
    · cases hs

def isTypeW (o : Oracle) (Γ : List VExpr) (A : VExpr) : Bool :=
  isTypeB env U Γ A || o.isType Γ A

variable {env U} in
theorem isTypeW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {A : VExpr}
    (h : isTypeW env U o Γ A = true) : env.IsType U Γ A := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact isTypeB_sound h
  · exact hf.isType h

def defEqTyW (o : Oracle) (Γ : List VExpr) (A B : VExpr) : Bool :=
  defEqTyB env U Γ A B || o.defEqTy Γ A B

variable {env U} in
theorem defEqTyW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {A B : VExpr}
    (h : defEqTyW env U o Γ A B = true) : DefEqTy env U Γ A B := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact defEqTyB_sound h
  · exact hf.defEqTy h

def defEqTyLW (o : Oracle) (Γ : List VExpr) (A B : VExpr) : Bool :=
  defEqTyLB env U Γ A B || o.defEqTy Γ A B

variable {env U} in
theorem defEqTyLW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {A B : VExpr}
    (h : defEqTyLW env U o Γ A B = true) : DefEqTy env U Γ A B := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact defEqTyLB_sound h
  · exact hf.defEqTy h

def annW (o : Oracle) (Γ : List VExpr) (A : VExpr) : Bool :=
  annB env U Γ A || o.defEqTy Γ A (consumeAnn A)

variable {env U} in
theorem annW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {A : VExpr}
    (h : annW env U o Γ A = true) : AnnOK env U Γ A := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact annB_sound h
  · exact hf.defEqTy h

def hasTypeW (o : Oracle) (Γ : List VExpr) (e A : VExpr) : Bool :=
  hasTypeB env U Γ e A || o.hasType Γ e A

variable {env U} in
theorem hasTypeW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {e A : VExpr}
    (h : hasTypeW env U o Γ e A = true) : env.HasType U Γ e A := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact hasTypeB_sound h
  · exact hf.hasType h

def hasSortW (o : Oracle) (Γ : List VExpr) (e : VExpr) (u : VLevel) : Bool :=
  hasSortB env U Γ e u || o.hasType Γ e (.sort u)

variable {env U} in
theorem hasSortW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {e : VExpr} {u : VLevel}
    (h : hasSortW env U o Γ e u = true) : env.HasType U Γ e (.sort u) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact hasSortB_sound h
  · exact hf.hasType h

/-- Some sort `u` of `e` with `ok u`: the inferred one, else the oracle's. -/
def sortWithW (o : Oracle) (Γ : List VExpr) (e : VExpr) (ok : VLevel → Bool) : Bool :=
  (match sortOfInfer env U Γ e with
    | some u => ok u
    | none => false) ||
  (match o.sortOf Γ e with
    | some u => ok u
    | none => false)

variable {env U} in
theorem sortWithW_sound {o : Oracle} (hf : o.Sound env U) {Γ : List VExpr} {e : VExpr}
    {ok : VLevel → Bool} (h : sortWithW env U o Γ e ok = true) :
    ∃ u, env.HasType U Γ e (.sort u) ∧ ok u = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · rename_i u hu; exact ⟨u, sortOfInfer_sound hu, h⟩
    · cases h
  · split at h
    · rename_i u hu; exact ⟨u, hf.sortOf hu, h⟩
    · cases h

end Soulgem.Checker

namespace Soulgem.Spec.SBlock
open Lean4Lean Soulgem.Checker Soulgem.Checks
variable (b : SBlock)

def fieldB (env : VEnv) (o : Oracle) (Γ : List VExpr) (d : Nat) (f : SField) : Bool :=
  match f.cert with
  | .plain w => defEqTyW env b.uvars o Γ f.ty w
  | .recursive xs k idx =>
    defEqTyW env b.uvars o Γ f.ty (forallTel xs (b.indApp k (d + xs.length) idx)) &&
    (List.range xs.length).all (fun e => annW env b.uvars o ((xs.take e).reverse ++ Γ) xs[e]!) &&
    (List.range idx.length).all (fun l => hasTypeW env b.uvars o (xs.reverse ++ Γ) idx[l]!
      (b.idxType k (d - b.nparams + xs.length) idx l)) &&
    (List.range xs.length).all fun e =>
      sortWithW env b.uvars o ((xs.take e).reverse ++ Γ) xs[e]! fun u => b.level.isAlwaysZero || leN u b.level

def ctorB (env : VEnv) (o : Oracle) (j : Nat) (c : SCtor) : Bool :=
  isTypeW env b.uvars o [] c.type &&
  (List.range b.nparams).all (fun i =>
    defEqTyW env b.uvars o (b.params.take i).reverse (c.paramTys b.nparams)[i]! b.params[i]!) &&
  (List.range c.idx.length).all (fun l =>
    hasTypeW env b.uvars o (b.params ++ c.fields.map (·.ty)).reverse c.idx[l]!
      (b.idxType j c.fields.length c.idx l)) &&
  (List.range c.fields.length).all fun a =>
    hasSortW env b.uvars o (b.fieldCtx c a) (c.fields[a]!).ty (c.fields[a]!).sort &&
    annW env b.uvars o (b.fieldCtx c a) (c.fields[a]!).ty &&
    (b.level.isAlwaysZero || leN (c.fields[a]!).sort b.level) &&
    b.fieldB env o (b.fieldCtx c a) (b.nparams + a) (c.fields[a]!)

/-- `SBlock.WF` decided, each judgment by the conversion-free checks or by the oracle `o` (judgments in `env`) or
`o₁ env₁` (judgments in `env₁ = b.withTypes env`, where the constructors are checked). -/
def checkWFBy (env : VEnv) (o : Oracle) (o₁ : VEnv → Oracle) : Bool :=
  decide b.Syn && decide (b.level.WF b.uvars) &&
  (List.range b.nparams).all (fun i =>
    isTypeW env b.uvars o (b.params.take i).reverse b.params[i]! &&
    annW env b.uvars o (b.params.take i).reverse b.params[i]!) &&
  b.types.all (fun t =>
    (List.range t.indices.length).all (fun a =>
      isTypeW env b.uvars o ((b.params ++ t.indices.take a).reverse) t.indices[a]! &&
      annW env b.uvars o ((b.params ++ t.indices.take a).reverse) t.indices[a]!) &&
    defEqTyLW env b.uvars o [] t.type (forallTel (b.params ++ t.indices) (.sort b.level))) &&
  match b.withTypes env with
  | some env₁ => (List.range b.ntypes).all fun j => (b.types[j]!).ctors.all (b.ctorB env₁ (o₁ env₁) j ·)
  | none => false

/-- With given judgments: `fs` in `env`, `fs₁` in `b.withTypes env`. -/
def checkWFWith (env : VEnv) (fs fs₁ : List WJ) : Bool := b.checkWFBy env (.ofList fs) fun _ => .ofList fs₁

def checkWF (env : VEnv) : Bool := b.checkWFWith env [] []

theorem fieldB_sound {env : VEnv} {o : Oracle} (hf : o.Sound env b.uvars) {Γ : List VExpr} {d : Nat}
    {f : SField} (h : b.fieldB env o Γ d f = true) : b.FieldOK env Γ d f := by
  unfold fieldB at h; unfold Spec.SBlock.FieldOK
  split at h
  · rename_i w hc; rw [hc]; exact defEqTyW_sound hf h
  · rename_i xs k idx hc
    rw [hc]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨defEqTyW_sound hf h1, fun e he => annW_sound hf (h2 e he),
      fun l hl => hasTypeW_sound hf (h3 l hl), fun e he => ?_⟩
    obtain ⟨u, hu, h4⟩ := sortWithW_sound hf (h4 e he)
    refine ⟨u, hu, fun ls hne => ?_⟩
    simp only [Bool.or_eq_true] at h4
    rcases h4 with hz | hle
    · exact absurd (eval_of_isAlwaysZero' hz ls) hne
    · exact leN_sound hle ls

theorem ctorB_sound {env : VEnv} {o : Oracle} (hf : o.Sound env b.uvars) {j : Nat} {c : SCtor}
    (h : b.ctorB env o j c = true) : b.CtorOK env j c := by
  unfold ctorB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨isTypeW_sound hf h1, fun i hi => defEqTyW_sound hf (h2 i hi),
    fun l hl => hasTypeW_sound hf (h3 l hl), fun a ha => ?_⟩
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h4 a ha
  refine ⟨hasSortW_sound hf g1, annW_sound hf g2, ?_, b.fieldB_sound hf g4⟩
  simp only [Bool.or_eq_true] at g3
  exact g3.imp id leN_sound

/-- The decision with oracles: `o` sound in `env`, `o₁ env₁` in the environment with the block's types. The decision
asks `o₁` only after the block's types are checked, so `o₁` need be sound only where they are types (an environment
declaring an unchecked type has no `VEnv.Ordered` derivation, and a hypothesis about all of them is false). -/
theorem checkWFBy_sound {env : VEnv} {o : Oracle} {o₁ : VEnv → Oracle} (hf : o.Sound env b.uvars)
    (hf₁ : ∀ env₁, b.withTypes env = some env₁ → (∀ t ∈ b.types, env.IsType b.uvars [] t.type) →
      (o₁ env₁).Sound env₁ b.uvars)
    (h : b.checkWFBy env o o₁ = true) : b.WF env := by
  unfold checkWFBy at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hs, hl⟩, hp⟩, ht⟩, hc⟩ := h
  refine ⟨hs, hl, fun i hi => ?_, fun t ht' => ?_, ?_⟩
  · obtain ⟨a, c⟩ := hp i hi; exact ⟨isTypeW_sound hf a, annW_sound hf c⟩
  · obtain ⟨hi, hd⟩ := ht t ht'
    exact ⟨fun a ha => ⟨isTypeW_sound hf (hi a ha).1, annW_sound hf (hi a ha).2⟩,
      defEqTyLW_sound hf hd⟩
  · split at hc
    · rename_i env₁ hw
      simp only [List.all_eq_true, List.mem_range] at hc
      have hT : ∀ t ∈ b.types, env.IsType b.uvars [] t.type := fun t ht' =>
        let ⟨u, hu⟩ := defEqTyLW_sound hf (ht t ht').2
        ⟨u, hu.hasType.1⟩
      exact ⟨env₁, hw, fun j hj c hc' => b.ctorB_sound (hf₁ env₁ hw hT) (hc j hj c hc')⟩
    · cases hc

/-- The decision with given judgments: `fs` must hold in `env`, `fs₁` in the environment with the block's types. -/
theorem checkWFWith_sound {env : VEnv} {fs fs₁ : List WJ} (hf : AllHold env b.uvars fs)
    (hf₁ : ∀ env₁, b.withTypes env = some env₁ → AllHold env₁ b.uvars fs₁)
    (h : b.checkWFWith env fs fs₁ = true) : b.WF env :=
  b.checkWFBy_sound (Oracle.ofList_sound hf) (fun env₁ hw _ => Oracle.ofList_sound (hf₁ env₁ hw)) h

theorem checkWF_sound {env : VEnv} (h : b.checkWF env = true) : b.WF env :=
  b.checkWFWith_sound (allHold_nil env b.uvars) (fun env₁ _ => allHold_nil env₁ b.uvars) h


end Soulgem.Spec.SBlock
