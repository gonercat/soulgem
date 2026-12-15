import Sgcheck.U.Sound
import Examples.Checker.CheckNested
import Sgcheck.U.FamsU

/-! # A block's typing judgments asked of the U checker

`SBlock.checkWFBy` decides `SBlock.WF` with every judgment its conversion-free checks miss answered by an `Oracle`
(Examples/Checker/CheckWF.lean). `uOracle` answers them with the U checker, so a plain block meets the same
conversion as a definition's value. Each answer runs from one given state and keeps nothing.

The checker does not check that levels are well formed, so each answer decides `LevelsWF` itself (`levelsWFB`). -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Checker

namespace M

/-- The context id of `Γ` (innermost binder first, as `List VExpr` contexts are), each entry checked to be a type in
the context before it: the oracle's `Γ` is any list, and the checker's judgments need a well-typed context. -/
def ctxOfList (cx : Cx) : List VExpr → M Nat
  | [] => pure 0
  | A :: Γ => do
    let c ← ctxOfList cx Γ
    let a ← ofV A
    let _ ← checkSort cx depth c a
    push c a

/-- `A` a type in `Γ`. -/
def isTypeQ (cx : Cx) (Γ : List VExpr) (A : VExpr) : M Unit := do
  let c ← ctxOfList cx Γ
  let _ ← checkSort cx depth c (← ofV A)

/-- `e : A` in `Γ`: `A` a type, `e`'s checked type defeq to `A` (lean4lean's order, expected type first). -/
def hasTypeQ (cx : Cx) (Γ : List VExpr) (e A : VExpr) : M Unit := do
  let c ← ctxOfList cx Γ
  let a ← ofV A
  let _ ← checkSort cx depth c a
  let t ← check cx depth c (← ofV e)
  unless ← defeq cx depth c a t do throw "type mismatch"

/-- `A ≡ B` as types in `Γ`. -/
def defEqTyQ (cx : Cx) (Γ : List VExpr) (A B : VExpr) : M Unit := do
  let c ← ctxOfList cx Γ
  let a ← ofV A
  let b ← ofV B
  let _ ← checkSort cx depth c a
  let _ ← checkSort cx depth c b
  unless ← defeq cx depth c a b do throw "types differ"

/-- The sort of `e`'s checked type in `Γ`. -/
def sortOfQ (cx : Cx) (Γ : List VExpr) (e : VExpr) : M VLevel := do
  let c ← ctxOfList cx Γ
  let t ← check cx depth c (← ofV e)
  match ← node (← whnf cx depth c t) with
  | .sort u => return u
  | _ => throw "type expected"

end M

/-- Whether `m` succeeds from `st` (its state is dropped). -/
def okFrom {α : Type} (m : M α) (st : St) : Bool := m st matches .ok ..

/-- The judgments answered by the U checker from state `st`, at `U` universes; an answer whose terms carry an
ill-formed level is `false`. -/
def uOracle (cx : Cx) (st : St) (U : Nat) : Oracle where
  isType Γ A := (Γ.all (levelsWFB U) && levelsWFB U A) && okFrom (M.isTypeQ cx Γ A) st
  hasType Γ e A := (Γ.all (levelsWFB U) && levelsWFB U e && levelsWFB U A) && okFrom (M.hasTypeQ cx Γ e A) st
  defEqTy Γ A B := (Γ.all (levelsWFB U) && levelsWFB U A && levelsWFB U B) && okFrom (M.defEqTyQ cx Γ A B) st
  sortOf Γ e :=
    if Γ.all (levelsWFB U) && levelsWFB U e then
      match M.sortOfQ cx Γ e st with
      | .ok u _ => if u.WF U then some u else none
      | .error .. => none
    else none

/-- One constant declared: its type interned and `cty` extended, and the answer caches dropped (their entries were
proved in the smaller environment; a larger one makes `OnCtx`/`WF` premises weaker to meet, so they would need
conservativity of adding constants, and the oracle's questions are new terms anyway). `ofV` never fails. -/
def withConst (p : Cx × St) (c : Name × VConstant) : Cx × St :=
  let (j, st) := match M.ofV c.2.type p.2 with
    | .ok j st' => (j, st')
    | .error _ st' => (0, st')
  ({ p.1 with cty := fun x => if x == c.1 then some (c.2.uvars, j) else p.1.cty x },
   { st with wc := {}, wh := {}, inf := {}, chk := {}, eqv := {} })

/-- `cx` and `st` with constants `cs` declared (their types interned): the view of `b.withTypes env`. -/
def withConsts (cx : Cx) (st : St) (cs : List (Name × VConstant)) : Cx × St :=
  cs.foldl withConst (cx, st)

/-- The block's types as constants, as `SBlock.withTypes` declares them. -/
def typeConstsOf (b : SBlock) : List (Name × VConstant) :=
  b.types.map fun t => (t.name, { uvars := b.uvars, type := t.type })

/-- `SBlock.WF` decided with the U checker: judgments in `env` from `(cx, st)`, the constructors' in
`b.withTypes env` from the same state with the block's types declared. -/
def checkWFU (b : SBlock) (env : VEnv) (cx : Cx) (st : St) : Bool :=
  let (cx₁, st₁) := withConsts cx st (typeConstsOf b)
  b.checkWFBy env (uOracle cx st b.uvars) fun _ => uOracle cx₁ st₁ b.uvars

/-- `nestedWFB` (Examples/Checker/CheckNested.lean) with `SBlock.WF` decided by `checkWFU`. -/
def nestedWFU (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (env : VEnv) (u : UDecl)
    (fams : List Fam) (cx : Cx) (st : St) : Bool :=
  let (cx₁, st₁) := withConsts cx st (typeConstsOf b)
  decide (b.Certifies u.uvars u.nparams tr.types) && checkWFU b env cx st && RestoreSafe tr b nuser &&
  ((b.types.drop nuser).all fun t => t.ctors.all fun c => (env.constants c.name).isNone) &&
  ((List.range (b.ntypes - nuser)).all fun i => (env.constants (b.recName (nuser + i))).isNone) &&
  AuxMembers tr b nuser && RecNames b nuser && fams.all (·.kernelDs.isNone) &&
  match b.add env with
  | some envT => famsOKU tr b nuser (uOracle cx₁ st₁ b.uvars) rec env envT fams
  | none => false

theorem levelsWF_normLvE {U : Nat} : ∀ {e : VExpr}, LevelsWF U e → LevelsWF U (normLvE e)
  | .sort _, h => by simpa only [LevelsWF, normLvE] using lnorm_wf h
  | .const _ _, h => fun l hl => by
    obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl; exact lnorm_wf (h l0 h0)
  | .app _ _, h => ⟨levelsWF_normLvE h.1, levelsWF_normLvE h.2⟩
  | .lam _ _, h => ⟨levelsWF_normLvE h.1, levelsWF_normLvE h.2⟩
  | .forallE _ _, h => ⟨levelsWF_normLvE h.1, levelsWF_normLvE h.2⟩
  | .bvar _, _ => trivial

section
variable {env : VEnv} {U : Nat} {cx : Cx}

/-- `ctxOfList`'s answer: `c` is the table's context of `Γ`'s level-normalised entries, a well-typed context. -/
def CtxOfQ (env : VEnv) (U : Nat) (Γ : List VExpr) (c : Nat) (st : St) : Prop :=
  c < st.cx.size ∧ Γx st c [] = Γ.map normLvE ∧ OnCtx (Γ.map normLvE) (env.IsType U)

theorem ok_ctxOfList (hM : MetaK env) (hI : ProjInj env cx) :
    ∀ (Γ : List VExpr) (st : St), StOK env U st → CxOK env cx st → (∀ A ∈ Γ, LevelsWF U A) →
      Ok env U (M.ctxOfList cx Γ) st (CtxOfQ env U Γ)
  | [], st, hS, _, _ => by
    simp only [M.ctxOfList]
    exact ok_pure 0 hS ⟨hS.cx0, by simp only [Γx_zero, List.map_nil], trivial⟩
  | A :: Γ, st, hS, hx, hA => by
    simp only [M.ctxOfList]
    refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx fun B hB => hA B (List.mem_cons_of_mem _ hB)) ?_
    intro c st₁ hS₁ hE₁ ⟨hc, hΓ, hon⟩
    refine ok_bind _ (ok_ofV hS₁ A) ?_
    intro a st₂ hS₂ hE₂ ⟨ha, hta⟩
    have hE₁₂ := hE₁.trans hE₂
    have hc₂ : c < st₂.cx.size := Nat.lt_of_lt_of_le hc hE₂.cxSize
    refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort c a st₂ hS₂ (hx.ext hE₁₂) hc₂ ha) ?_
    intro u st₃ hS₃ hE₃ hq
    have hE := hE₁₂.trans hE₃
    have hc₃ : c < st₃.cx.size := Nat.lt_of_lt_of_le hc₂ hE₃.cxSize
    have ha₃ : a < st₃.s.size := Nat.lt_of_lt_of_le ha hE₃.store.size
    have hΓ₂ : Γx st₂ c [] = Γ.map normLvE := by rw [Γx_ext hS₁ hE₂ hc]; exact hΓ
    have hΓ₃ : Γx st₃ c [] = Γ.map normLvE := by rw [Γx_ext hS₂ hE₃ hc₂]; exact hΓ₂
    have hta₃ : st₃.s.tm a = normLvE A := (hE₃.store.tm a ha).trans hta
    have hty : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u) := by
      have := CheckSortQ.base hq [] (by rw [hΓ₃]; exact hon)
        (by rw [hta₃]; exact levelsWF_normLvE (hA A (List.mem_cons_self ..)))
      rwa [hΓ₃, hta₃] at this
    refine ok_weaken (ok_push hS₃ hc₃ ha₃) ?_
    intro j st₄ hS₄ hE₄ ⟨hj, hg⟩
    have hta₄ : st₄.s.tm a = normLvE A := (hE₄.store.tm a ha₃).trans hta₃
    have hg0 := hg []
    refine ⟨hj, ?_, ?_⟩
    · rw [hg0, hta₄, Γx_ext hS₃ hE₄ hc₃, hΓ₃]; rfl
    · exact ⟨hon, _, hty⟩

/-! ### Back from the normalised context -/

theorem forall₂_norm_lnorm : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) (ls.map Soulgem.SpecK.NatOps.lnorm) ls
  | [] => .nil
  | l :: ls => .cons (funext fun ls' => Soulgem.SpecK.NatOps.eval_lnorm l ls') (forall₂_norm_lnorm ls)

/-- `normLvE e` is `e` up to levels. -/
theorem eqUpTo_of_norm {U : Nat} : ∀ {e : VExpr}, LevelsWF U e → VEnv.EqUpToLevels U (normLvE e) e
  | .bvar _, _ => .bvar
  | .sort _, h => .sort (lnorm_wf h) h (funext fun ls => Soulgem.SpecK.NatOps.eval_lnorm _ ls)
  | .const _ ls, h => .const (fun l hl => by
      obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl; exact lnorm_wf (h l0 h0)) h (forall₂_norm_lnorm ls)
  | .app _ _, h => .app (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)
  | .lam _ _, h => .lam (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)
  | .forallE _ _, h => .forallE (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)

/-- Judgments about `normLvE`-ed terms in a well-typed context return to the terms. -/
theorem back_eq {env : VEnv} {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {a b T : VExpr} (ha : LevelsWF U a) (hb : LevelsWF U b)
    (h : env.IsDefEq U Γ (normLvE a) (normLvE b) T) : env.IsDefEq U Γ a b T := by
  have h1 := VEnv.IsDefEq.eqUpToLevels hO hΓ h.symm (eqUpTo_of_norm ha)
  exact VEnv.IsDefEq.eqUpToLevels hO hΓ h1.symm (eqUpTo_of_norm hb)

/-- The normalised context of `Γ` is convertible to `Γ`. -/
theorem ctx_back {env : VEnv} {U : Nat} (hO : env.Ordered) :
    ∀ {Γ : List VExpr}, (∀ A ∈ Γ, LevelsWF U A) → OnCtx (Γ.map normLvE) (env.IsType U) →
      VEnv.IsDefEqCtx env U [] (Γ.map normLvE) Γ
  | [], _, _ => .zero
  | A :: Γ, hl, ⟨hon, u, hu⟩ => by
    refine VEnv.IsDefEqCtx.succ (u := u) (ctx_back hO (fun B hB => hl B (List.mem_cons_of_mem _ hB)) hon) ?_
    exact VEnv.IsDefEq.eqUpToLevels hO hon hu (eqUpTo_of_norm (hl A (List.mem_cons_self ..)))

theorem back_hasType {env : VEnv} {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hl : ∀ A ∈ Γ, LevelsWF U A)
    (hΓ : OnCtx (Γ.map normLvE) (env.IsType U)) {e A : VExpr} {u : VLevel} (he : LevelsWF U e) (hA : LevelsWF U A)
    (hu : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u))
    (h : env.HasType U (Γ.map normLvE) (normLvE e) (normLvE A)) : env.HasType U Γ e A := by
  have hAA := VEnv.IsDefEq.eqUpToLevels hO hΓ hu (eqUpTo_of_norm hA)
  exact (back_eq hO hΓ he he (.defeqDF hAA h)).defeqDFC hO (ctx_back hO hl hΓ)

/-! ### The four questions -/

theorem okFrom_ok {α : Type} {m : M α} {st : St} (h : okFrom m st = true) : ∃ a st', m st = .ok a st' := by
  unfold okFrom at h
  cases hm : m st with
  | ok a st' => exact ⟨a, st', rfl⟩
  | error e st' => rw [hm] at h; simp at h

theorem ok_isTypeQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {A : VExpr} (hl : ∀ B ∈ Γ, LevelsWF U B) (hA : LevelsWF U A) :
    Ok env U (M.isTypeQ cx Γ A) st (fun _ _ => env.IsType U Γ A) := by
  simp only [M.isTypeQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro c st₁ hS₁ hE₁ ⟨hc, hΓ, hon⟩
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  intro a st₂ hS₂ hE₂ ⟨ha, hta⟩
  have hc₂ : c < st₂.cx.size := Nat.lt_of_lt_of_le hc hE₂.cxSize
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort c a st₂ hS₂ (hx.ext (hE₁.trans hE₂)) hc₂ ha) ?_
  intro u st₃ hS₃ hE₃ hq
  have hΓ₃ : Γx st₃ c [] = Γ.map normLvE := by
    rw [Γx_ext hS₂ hE₃ hc₂, Γx_ext hS₁ hE₂ hc]; exact hΓ
  have hta₃ : st₃.s.tm a = normLvE A := (hE₃.store.tm a ha).trans hta
  have := CheckSortQ.base hq [] (by rw [hΓ₃]; exact hon) (by rw [hta₃]; exact levelsWF_normLvE hA)
  rw [hΓ₃, hta₃] at this
  refine ok_pure () hS₃ ?_
  exact ⟨u, (back_eq hM.ordered hon hA hA this).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)⟩

theorem ok_hasTypeQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {e A : VExpr} (hl : ∀ B ∈ Γ, LevelsWF U B) (he : LevelsWF U e) (hA : LevelsWF U A) :
    Ok env U (M.hasTypeQ cx Γ e A) st (fun _ _ => env.HasType U Γ e A) := by
  simp only [M.hasTypeQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro c st₁ hS₁ hE₁ ⟨hc, hΓ, hon⟩
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  intro a st₂ hS₂ hE₂ ⟨ha, hta⟩
  have hc₂ : c < st₂.cx.size := Nat.lt_of_lt_of_le hc hE₂.cxSize
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort c a st₂ hS₂ (hx.ext (hE₁.trans hE₂)) hc₂ ha) ?_
  intro u st₃ hS₃ hE₃ hq
  have hc₃ : c < st₃.cx.size := Nat.lt_of_lt_of_le hc₂ hE₃.cxSize
  have hΓ₃ : Γx st₃ c [] = Γ.map normLvE := by
    rw [Γx_ext hS₂ hE₃ hc₂, Γx_ext hS₁ hE₂ hc]; exact hΓ
  have hta₃ : st₃.s.tm a = normLvE A := (hE₃.store.tm a ha).trans hta
  have hu : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u) := by
    have := CheckSortQ.base hq [] (by rw [hΓ₃]; exact hon) (by rw [hta₃]; exact levelsWF_normLvE hA)
    rwa [hΓ₃, hta₃] at this
  refine ok_bind _ (ok_ofV hS₃ e) ?_
  intro x st₄ hS₄ hE₄ ⟨hx₄, htx⟩
  have hE₃₄ := hE₃.trans hE₄
  have hc₄ : c < st₄.cx.size := Nat.lt_of_lt_of_le hc₃ hE₄.cxSize
  refine ok_bind _ ((checksOK hM M.depth cx hI).check c x st₄ hS₄ (hx.ext ((hE₁.trans hE₂).trans hE₃₄)) hc₄ hx₄) ?_
  intro t st₅ hS₅ hE₅ hq₅
  have hE₄₅ := hE₄.trans hE₅
  have hc₅ : c < st₅.cx.size := Nat.lt_of_lt_of_le hc₄ hE₅.cxSize
  have ha₅ : a < st₅.s.size := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha hE₃.store.size) hE₄₅.store.size
  have hΓ₅ : Γx st₅ c [] = Γ.map normLvE := by
    rw [Γx_ext hS₄ hE₅ hc₄, Γx_ext hS₃ hE₄ hc₃]; exact hΓ₃
  have hte : env.HasType U (Γ.map normLvE) (normLvE e) (st₅.s.tm t) := by
    have htx₅ : st₅.s.tm x = normLvE e := (hE₅.store.tm x hx₄).trans htx
    have := CheckQ.base hq₅ [] (by rw [hΓ₅]; exact hon) (by rw [htx₅]; exact levelsWF_normLvE he)
    rwa [hΓ₅, htx₅] at this
  refine ok_bind _ ((checksOK hM M.depth cx hI).defeq c a t st₅ hS₅
    (hx.ext (((hE₁.trans hE₂).trans hE₃₄).trans hE₅)) hc₅ ha₅ hq₅.1) ?_
  intro b st₆ hS₆ hE₆ hqe
  split
  · rename_i hb
    refine ok_pure () hS₆ ?_
    have hΓ₆ : Γx st₆ c [] = Γ.map normLvE := by rw [Γx_ext hS₅ hE₆ hc₅]; exact hΓ₅
    have hta₆ : st₆.s.tm a = normLvE A := by
      rw [hE₆.store.tm a ha₅, hE₄₅.store.tm a (Nat.lt_of_lt_of_le ha hE₃.store.size), hta₃]
    have ht₆ : st₆.s.tm t = st₅.s.tm t := hE₆.store.tm t hq₅.1
    have hWa : VExpr.WF env U (Γ.map normLvE) (normLvE A) := ⟨_, hu⟩
    have hTt : env.IsType U (Γ.map normLvE) (st₅.s.tm t) := VEnv.IsDefEq.isType hM.ordered hon hte
    have heq := EqQ.base (fun _ => hqe hb) [] (by rw [hΓ₆]; exact hon) (by rw [hΓ₆, hta₆]; exact hWa)
      (by rw [hΓ₆, ht₆]; exact let ⟨_, h⟩ := hTt; ⟨_, h⟩)
    rw [hΓ₆, hta₆, ht₆] at heq
    obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hu⟩ heq
    have hne : env.HasType U (Γ.map normLvE) (normLvE e) (normLvE A) := .defeqDF hd.symm hte
    exact back_hasType hM.ordered hl hon he hA hu hne
  · exact ok_throw _ _ _

theorem ok_defEqTyQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {A B : VExpr} (hl : ∀ C ∈ Γ, LevelsWF U C) (hA : LevelsWF U A) (hB : LevelsWF U B) :
    Ok env U (M.defEqTyQ cx Γ A B) st (fun _ _ => DefEqTy env U Γ A B) := by
  simp only [M.defEqTyQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro c st₁ hS₁ hE₁ ⟨hc, hΓ, hon⟩
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  intro a st₂ hS₂ hE₂ ⟨ha, hta⟩
  refine ok_bind _ (ok_ofV hS₂ B) ?_
  intro b st₃ hS₃ hE₃ ⟨hb, htb⟩
  have hE₁₂₃ := (hE₁.trans hE₂).trans hE₃
  have hc₃ : c < st₃.cx.size := Nat.lt_of_lt_of_le hc (Nat.le_trans hE₂.cxSize hE₃.cxSize)
  have ha₃ : a < st₃.s.size := Nat.lt_of_lt_of_le ha hE₃.store.size
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort c a st₃ hS₃ (hx.ext hE₁₂₃) hc₃ ha₃) ?_
  intro u st₄ hS₄ hE₄ hqa
  have hc₄ : c < st₄.cx.size := Nat.lt_of_lt_of_le hc₃ hE₄.cxSize
  have hb₄ : b < st₄.s.size := Nat.lt_of_lt_of_le hb hE₄.store.size
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort c b st₄ hS₄ (hx.ext (hE₁₂₃.trans hE₄)) hc₄ hb₄) ?_
  intro v st₅ hS₅ hE₅ hqb
  have hc₅ : c < st₅.cx.size := Nat.lt_of_lt_of_le hc₄ hE₅.cxSize
  have ha₅ : a < st₅.s.size := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha₃ hE₄.store.size) hE₅.store.size
  have hb₅ : b < st₅.s.size := Nat.lt_of_lt_of_le hb₄ hE₅.store.size
  refine ok_bind _ ((checksOK hM M.depth cx hI).defeq c a b st₅ hS₅ (hx.ext (hE₁₂₃.trans (hE₄.trans hE₅))) hc₅ ha₅ hb₅) ?_
  intro r st₆ hS₆ hE₆ hqe
  split
  · rename_i hr
    refine ok_pure () hS₆ ?_
    have hΓ₂ : Γx st₂ c [] = Γ.map normLvE := by rw [Γx_ext hS₁ hE₂ hc]; exact hΓ
    have hΓ₃ : Γx st₃ c [] = Γ.map normLvE := by rw [Γx_ext hS₂ hE₃ (Nat.lt_of_lt_of_le hc hE₂.cxSize)]; exact hΓ₂
    have hΓ₄ : Γx st₄ c [] = Γ.map normLvE := by rw [Γx_ext hS₃ hE₄ hc₃]; exact hΓ₃
    have hΓ₅ : Γx st₅ c [] = Γ.map normLvE := by rw [Γx_ext hS₄ hE₅ hc₄]; exact hΓ₄
    have hΓ₆ : Γx st₆ c [] = Γ.map normLvE := by rw [Γx_ext hS₅ hE₆ hc₅]; exact hΓ₅
    have ha₄ : a < st₄.s.size := Nat.lt_of_lt_of_le ha₃ hE₄.store.size
    have ta4 : st₄.s.tm a = normLvE A := by rw [hE₄.store.tm a ha₃, hE₃.store.tm a ha, hta]
    have tb4 : st₄.s.tm b = normLvE B := by rw [hE₄.store.tm b hb, htb]
    have ta6 : st₆.s.tm a = normLvE A := by rw [(hE₅.trans hE₆).store.tm a ha₄, ta4]
    have tb6 : st₆.s.tm b = normLvE B := by rw [(hE₅.trans hE₆).store.tm b hb₄, tb4]
    have tb5 : st₅.s.tm b = normLvE B := by rw [hE₅.store.tm b hb₄, tb4]
    have hua : env.HasType U (Γ.map normLvE) (normLvE A) (.sort u) := by
      have := CheckSortQ.base hqa [] (by rw [hΓ₄]; exact hon) (by rw [ta4]; exact levelsWF_normLvE hA)
      rwa [hΓ₄, ta4] at this
    have hub : env.HasType U (Γ.map normLvE) (normLvE B) (.sort v) := by
      have := CheckSortQ.base hqb [] (by rw [hΓ₅]; exact hon) (by rw [tb5]; exact levelsWF_normLvE hB)
      rwa [hΓ₅, tb5] at this
    have heq := EqQ.base (fun _ => hqe hr) [] (by rw [hΓ₆]; exact hon) (by rw [hΓ₆, ta6]; exact ⟨_, hua⟩)
      (by rw [hΓ₆, tb6]; exact ⟨_, hub⟩)
    rw [hΓ₆, ta6, tb6] at heq
    obtain ⟨w, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hua⟩ heq
    exact ⟨w, (back_eq hM.ordered hon hA hB hd).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)⟩
  · exact ok_throw _ _ _

theorem ok_sortOfQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {e : VExpr} (hl : ∀ C ∈ Γ, LevelsWF U C) (he : LevelsWF U e) :
    Ok env U (M.sortOfQ cx Γ e) st (fun u _ => env.HasType U Γ e (.sort u)) := by
  simp only [M.sortOfQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro c st₁ hS₁ hE₁ ⟨hc, hΓ, hon⟩
  refine ok_bind _ (ok_ofV hS₁ e) ?_
  intro x st₂ hS₂ hE₂ ⟨hxx, htx⟩
  have hc₂ : c < st₂.cx.size := Nat.lt_of_lt_of_le hc hE₂.cxSize
  have hΓ₂ : Γx st₂ c [] = Γ.map normLvE := by rw [Γx_ext hS₁ hE₂ hc]; exact hΓ
  refine ok_bind _ ((checksOK hM M.depth cx hI).check c x st₂ hS₂ (hx.ext (hE₁.trans hE₂)) hc₂ hxx) ?_
  intro t st₃ hS₃ hE₃ hq₃
  have hc₃ : c < st₃.cx.size := Nat.lt_of_lt_of_le hc₂ hE₃.cxSize
  refine ok_bind _ ((checksOK hM M.depth cx hI).whnf c t st₃ hS₃ (hx.ext ((hE₁.trans hE₂).trans hE₃)) hc₃ hq₃.1) ?_
  intro r st₄ hS₄ hE₄ hq₄
  refine ok_bind _ (ok_node hS₄) ?_
  intro nx st₅ hS₅ hE₅ hnx
  split
  · rename_i u
    have hrm : st₄.s.tm r = .sort u := (hE₅.store.tm r hq₄.1).symm.trans (tm_node hS₅ (.refl _) hnx).2.2
    refine ok_pure _ hS₅ ?_
    have hΓ₃ : Γx st₃ c [] = Γ.map normLvE := by rw [Γx_ext hS₂ hE₃ hc₂]; exact hΓ₂
    have hi : env.HasType U (Γx st₂ c []) (st₂.s.tm x) (st₃.s.tm t) := by
      have := CheckQ.base hq₃ [] (by rw [hΓ₃]; exact hon) (by rw [hE₃.store.tm x hxx, htx]; exact levelsWF_normLvE he)
      rwa [hΓ₃, hE₃.store.tm x hxx, ← hΓ₂] at this
    have := hasType_sort_of_whnf hM hS₂ hc₂ hE₃ hE₄ hq₃.1 hq₄ hrm (Δ := []) .refl (by rw [hΓ₂]; exact hon)
      (by simpa only [VExpr.lift'_refl] using hi)
    simp only [VExpr.lift'_refl] at this
    rw [hΓ₂, htx] at this
    exact (back_eq hM.ordered hon he he this).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)
  · exact ok_throw _ _ _

theorem uOracle_sound {env : VEnv} {U : Nat} {cx : Cx} {st : St}
    (hP : PiInjK) (hE : CheckEnvK env) (hI : ProjInj env cx) (hx : CxOK env cx st) (hS : StOK env U st) :
    (uOracle cx st U).Sound env U := by
  have hM := hP.1 env hE
  have hlv : ∀ {Γ : List VExpr}, Γ.all (levelsWFB U) = true → ∀ B ∈ Γ, LevelsWF U B := fun h B hB =>
    (levelsWFB_sound (List.all_eq_true.mp h B hB))
  constructor
  · intro Γ A h
    simp only [uOracle, Bool.and_eq_true] at h
    obtain ⟨⟨hΓ, hA⟩, hok⟩ := h
    obtain ⟨a, st', hr⟩ := okFrom_ok hok
    exact (ok_isTypeQ hM hI hS hx (hlv hΓ) (levelsWFB_sound hA) a st' hr).2.2
  · intro Γ e A h
    simp only [uOracle, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hΓ, he⟩, hA⟩, hok⟩ := h
    obtain ⟨a, st', hr⟩ := okFrom_ok hok
    exact (ok_hasTypeQ hM hI hS hx (hlv hΓ) (levelsWFB_sound he) (levelsWFB_sound hA) a st' hr).2.2
  · intro Γ A B h
    simp only [uOracle, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hΓ, hA⟩, hB⟩, hok⟩ := h
    obtain ⟨a, st', hr⟩ := okFrom_ok hok
    exact (ok_defEqTyQ hM hI hS hx (hlv hΓ) (levelsWFB_sound hA) (levelsWFB_sound hB) a st' hr).2.2
  · intro Γ e u h
    simp only [uOracle] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      generalize hm : M.sortOfQ cx Γ e st = r at h
      cases r with
      | ok u' st' =>
        simp only at h
        split at h
        · cases h
          exact (ok_sortOfQ hM hI hS hx (hlv hc.1) (levelsWFB_sound hc.2) _ st' hm).2.2
        · cases h
      | error _ _ => cases h
    · cases h

end

/-! ## Soundness

`uOracle_sound` reads `PiInjK` through `MetaK`, as `checkValue_sound`; `withConsts_ok` is weakening by constants with
no equation, `VEnv.LE`. The rest is composed from Spec's proved deciders. -/

/-- One declared constant keeps the state's meaning in the extended environment. -/
theorem withConst_ok {env env' : VEnv} {U : Nat} {cx : Cx} {st : St} {c : Name × VConstant}
    (hw : env.addConst c.1 c.2 = some env') (hx : CxOK env cx st) (hS : StOK env U st) :
    CxOK env' (withConst (cx, st) c).1 (withConst (cx, st) c).2 ∧ StOK env' U (withConst (cx, st) c).2 := by
  have hle : env ≤ env' := VEnv.addConst_le hw
  obtain ⟨j, st₁, he⟩ : ∃ j st₁, M.ofV c.2.type st = .ok j st₁ := ⟨_, _, rfl⟩
  obtain ⟨hS₁, hE, hj, htj⟩ := ok_ofV hS c.2.type j st₁ he
  have hx1 := hx.ext hE
  have e : withConst (cx, st) c = ({ cx with cty := fun x => if x == c.1 then some (c.2.uvars, j) else cx.cty x },
      { st₁ with wc := {}, wh := {}, inf := {}, chk := {}, eqv := {} }) := by
    simp only [withConst, he]
  rw [e]
  refine ⟨⟨fun {n' u t} h => ?_, fun {n' u l r} h => ?_, fun {r q u l rr} h => ?_, fun {r u fns} h f hf => ?_, fun f hf => ?_, hx1.zero,
    hx1.succ, hx1.btrue, hx1.dbl⟩, ⟨hS₁.store, hS₁.cx0, hS₁.ctx, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, hS₁.il, hS₁.lm⟩⟩
  · simp only at h
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have := beq_iff_eq.1 hn
      subst this
      exact ⟨hj, c.2, VEnv.addConst_self hw, rfl, htj⟩
    · obtain ⟨ht, ci', hc, hu, htm⟩ := hx1.cty h
      exact ⟨ht, ci', hle.1 hc, hu, htm⟩
  · obtain ⟨hl, hr, df, hdf, hu, htl, htr⟩ := hx1.ds h
    exact ⟨hl, hr, df, hle.2 hdf, hu, htl, htr⟩
  · obtain ⟨df, hdf, hu, htl, htr, hD⟩ := hx1.iota h
    refine ⟨df, hle.2 hdf, hu, htl, htr, fun i hi => ?_⟩
    obtain ⟨h0, T, qs, rest, hh, hs, hd⟩ := hD i hi
    exact ⟨h0, T, qs, rest, hh.mono hle, hs, hd⟩
  · obtain ⟨hlt, fe, Cs, h1, ⟨T, hT⟩, h3, hD⟩ := hx1.projs h f hf
    refine ⟨hlt, fe, Cs, h1, ⟨T, hT.mono hle⟩, h3, fun i hi => ?_⟩
    obtain ⟨h0, T, qs, rest, hh, hs, hd⟩ := hD i hi
    exact ⟨h0, T, qs, rest, hh.mono hle, hs, hd⟩
  · exact Soulgem.SpecK.NatOps.NumFam.Facts.mono hle (hx1.fams f hf)
  all_goals first | (simp at h; done) | skip

theorem withConsts_ok {env env₁ : VEnv} {U : Nat} {cx : Cx} {st : St} {cs : List (Name × VConstant)}
    (hw : cs.foldlM (fun e p => e.addConst p.1 p.2) env = some env₁)
    (hx : CxOK env cx st) (hS : StOK env U st) :
    CxOK env₁ (withConsts cx st cs).1 (withConsts cx st cs).2 ∧ StOK env₁ U (withConsts cx st cs).2 := by
  induction cs generalizing env cx st with
  | nil => simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hw; subst hw; exact ⟨hx, hS⟩
  | cons c cs ih =>
    rw [List.foldlM_cons] at hw
    obtain ⟨e', h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    have h := withConst_ok h1 hx hS
    exact ih h2 h.1 h.2

theorem withConsts_projs (cs : List (Name × VConstant)) : ∀ (cx : Cx) (st : St),
    (cs.foldl withConst (cx, st)).1.projs = cx.projs := by
  induction cs with
  | nil => intro cx st; rfl
  | cons c cs ih => intro cx st; simp only [List.foldl]; rw [ih]; rfl

/-- `checkWFU_sound` with the projection templates' formers needed only at the block's types once they are typed (what a
row can supply: `CheckEnvKR`'s second disjunct). -/
theorem checkWFU_sound' {b : SBlock} {env : VEnv} {cx : Cx} {st : St}
    (hP : PiInjK) (hE : TypingEnvK env) (hI : ProjInj env cx)
    (hI₁ : ∀ env₁, (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ →
      (∀ t ∈ b.types, env.IsType b.uvars [] t.type) → ProjInj env₁ cx)
    (hx : CxOK env cx st) (hS : StOK env b.uvars st)
    (h : checkWFU b env cx st = true) : b.WF env := by
  unfold checkWFU at h
  refine b.checkWFBy_sound (uOracle_sound hP (hE.elim fun rec h => ⟨rec, .inl h⟩) hI hx hS) (fun env₁ hw hT => ?_) h
  have hw' : (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ := by
    simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw
  obtain ⟨hx₁, hS₁⟩ := withConsts_ok hw' hx hS
  exact uOracle_sound hP (hE.elim fun rec h => ⟨rec, .inr (.inl ⟨env, b, h, hT, hw⟩)⟩)
    (by unfold ProjInj; rw [withConsts_projs]; exact hI₁ env₁ hw' hT) hx₁ hS₁

theorem checkWFU_sound {b : SBlock} {env : VEnv} {cx : Cx} {st : St}
    (hP : PiInjK) (hE : TypingEnvK env) (hI : ProjInj env cx)
    (hI₁ : ∀ env₁, (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ → ProjInj env₁ cx)
    (hx : CxOK env cx st) (hS : StOK env b.uvars st)
    (h : checkWFU b env cx st = true) : b.WF env := by
  exact checkWFU_sound' hP hE hI (fun e hw _ => hI₁ e hw) hx hS h

theorem nestedWFU_sound {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {env : VEnv}
    {u : UDecl} {fams : List Fam} {cx : Cx} {st : St}
    (hP : PiInjK) (hE : TypingEnvK env) (hI : ProjInj env cx)
    (hI₁ : ∀ env₁, (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ → ProjInj env₁ cx)
    (hx : CxOK env cx st) (hS : StOK env b.uvars st)
    (h : nestedWFU tr b nuser rec env u fams cx st = true) : NestedWF tr b nuser rec env u fams := by
  unfold nestedWFU at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, ha1⟩, ha2⟩, hm⟩, hr⟩, hk⟩, hy⟩ := h
  have hnone : ∀ F ∈ fams, F.kernelDs = none := fun F hF => by simpa using List.all_eq_true.mp hk F hF
  have hW := checkWFU_sound hP hE hI hI₁ hx hS hw
  refine ⟨hc, hW, hs, ⟨ha1, ha2⟩, hm, hr, ?_⟩
  split at hy
  · rename_i envT he
    -- the arguments' typings are asked of U in the environment with the block's types declared, which `envT` extends
    obtain ⟨env₁, hw₁, hle⟩ := withTypes_le_add b he
    have hT : ∀ t ∈ b.types, env.IsType b.uvars [] t.type := fun t ht =>
      let ⟨u, hu⟩ := (hW.types t ht).2
      ⟨u, hu.hasType.1⟩
    have hw' : (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ := by
      simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw₁
    obtain ⟨hx₁, hS₁⟩ := withConsts_ok hw' hx hS
    have ho := uOracle_sound hP (hE.elim fun rec h => ⟨rec, .inr (.inl ⟨env, b, h, hT, hw₁⟩)⟩)
      (by unfold ProjInj withConsts; rw [withConsts_projs]; exact hI₁ env₁ hw') hx₁ hS₁
    refine ⟨envT, he, ?_, fun j hj Ks hK => ?_⟩
    · rw [certTr_of_none tr hnone]
      exact famsOKU_sound tr b nuser ho hle hy
    · simp [hnone _ (List.getElem_mem hj)] at hK
  · cases hy

end Sgcheck.U
