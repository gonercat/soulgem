module

public import Sgcheck.U.SoundFuel
public import Examples.Checker.CheckNested
public import Sgcheck.U.FamsU
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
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
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Lean4Lean.Theory.Typing.Strong
public import Sgcheck.U.Check
public import Sgcheck.U.Meta
public import Sgcheck.U.Store

@[expose] public section

/-! # A block's typing judgments asked of the U checker -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Checker

namespace M

def ctxOfList (cx : Cx) : List VExpr → M (Array Nat)
  | [] => pure #[]
  | A :: Γ => do
    let xs ← ctxOfList cx Γ
    let a ← openL (← ofV A) xs
    let _ ← checkSort cx depth 0 a
    let x ← intern (.fvar xs.size a)
    pure (#[x] ++ xs)

/-- `A` a type in `Γ`. -/
def isTypeQ (cx : Cx) (Γ : List VExpr) (A : VExpr) : M Unit := do
  let xs ← ctxOfList cx Γ
  let _ ← checkSort cx depth 0 (← openL (← ofV A) xs)

/-- `e : A` in `Γ`: `A` a type, `e`'s checked type defeq to `A` (lean4lean's order, expected type first). -/
def hasTypeQ (cx : Cx) (Γ : List VExpr) (e A : VExpr) : M Unit := do
  let xs ← ctxOfList cx Γ
  let c := 0
  let a ← openL (← ofV A) xs
  let _ ← checkSort cx depth c a
  let t ← check cx depth c (← openL (← ofV e) xs)
  unless ← defeq cx depth c a t do throw "type mismatch"

/-- `A ≡ B` as types in `Γ`. -/
def defEqTyQ (cx : Cx) (Γ : List VExpr) (A B : VExpr) : M Unit := do
  let xs ← ctxOfList cx Γ
  let c := 0
  let a ← openL (← ofV A) xs
  let b ← openL (← ofV B) xs
  let _ ← checkSort cx depth c a
  let _ ← checkSort cx depth c b
  unless ← defeq cx depth c a b do throw "types differ"

/-- `l ≡ r : T` in `Γ` (checked at type `T`; skips the second check when `l == r`). -/
def eqAtQ (cx : Cx) (Γ : List VExpr) (l r T : VExpr) : M Unit := do
  let xs ← ctxOfList cx Γ
  let c := 0
  let tt ← openL (← ofV T) xs
  let _ ← checkSort cx depth c tt
  let lt ← openL (← ofV l) xs
  let tl ← check cx depth c lt
  unless ← defeq cx depth c tt tl do throw "lhs type mismatch"
  if l == r then return ()
  let rt ← openL (← ofV r) xs
  let tr ← check cx depth c rt
  unless ← defeq cx depth c tt tr do throw "rhs type mismatch"
  unless ← defeq cx depth c lt rt do throw "not defeq"

/-- The sort of `e`'s checked type in `Γ`. -/
def sortOfQ (cx : Cx) (Γ : List VExpr) (e : VExpr) : M VLevel := do
  let xs ← ctxOfList cx Γ
  let c := 0
  let t ← check cx depth c (← openL (← ofV e) xs)
  match ← node (← whnf cx depth c t) with
  | .sort u => return u
  | _ => throw "type expected"

end M

/-- Whether `m` succeeds from `st` (its state is dropped). -/
def okFrom {α : Type} (m : M α) (st : St) : Bool := m st matches .ok ..

/-- `l ≡ r : T` in `Γ` at `U = 0`, decided directly by the U checker (for NatOps family certification). -/
def uDefEq (cx : Cx) (st : St) (Γ : List VExpr) (l r T : VExpr) : Bool :=
  Γ.all (levelsWFB 0) && levelsWFB 0 l && levelsWFB 0 r && levelsWFB 0 T &&
    okFrom (M.eqAtQ cx Γ l r T) st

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


def CtxOfQ (env : VEnv) (U : Nat) (Γ : List VExpr) (xs : Array Nat) (st : St) : Prop :=
  xs.size = Γ.length ∧ (∀ x ∈ xs, x < st.s.size ∧ st.s.rng x = 0 ∧ st.s.Fits (Γ.map normLvE) x) ∧
    (∀ i (h : i < xs.size), st.s.tm xs[i] Γ.length 0 = .bvar i) ∧ OnCtx (Γ.map normLvE) (env.IsType U)

theorem CtxOfQ.ext {Γ : List VExpr} {xs : Array Nat} {st st' : St} (hS : StOK env U st) (h : st.Ext st')
    (hq : CtxOfQ env U Γ xs st) : CtxOfQ env U Γ xs st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨h1, fun x hx => ?_, fun i hi => ?_, h4⟩
  · obtain ⟨hlt, hr, hf⟩ := h2 x hx
    exact ⟨h.lt hlt, (h.store.rng x hlt).trans hr, (Store.Fits.le_iff hS.store h.store hlt).2 hf⟩
  · rw [h.store.tm _ (h2 _ (Array.getElem_mem hi)).1]; exact h3 i hi

theorem Store.Fits.cons {s : Store} (hs : s.Inv) {Γ : List VExpr} {e : Nat} (B : VExpr) (h : s.Fits Γ e) :
    s.Fits (B :: Γ) e := by
  refine ⟨by simp only [List.length_cons]; have := h.1; omega, fun {i l A} hr hn => ?_⟩
  have hl := Store.reach_lvl hs hr hn
  have := h.1
  rw [List.length_cons, show Γ.length + 1 - 1 - l = (Γ.length - 1 - l) + 1 by omega, List.getElem?_cons_succ]
  exact h.2 hr hn

theorem CtxOfQ.cons {Γ : List VExpr} {xs : Array Nat} {st : St} {x a : Nat} {A : VExpr} (hs : st.s.Inv)
    (hq : CtxOfQ env U Γ xs st) (hx : st.s.nodes[x]? = some (.fvar Γ.length a)) (ha : a < st.s.size)
    (haf : st.s.Fits (Γ.map normLvE) a) (hat : st.s.tm a Γ.length 0 = normLvE A)
    (hon : OnCtx (normLvE A :: Γ.map normLvE) (env.IsType U)) : CtxOfQ env U (A :: Γ) (#[x] ++ xs) st := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
  have hxl : x < st.s.size := CArr.lt_size_of_getElem? hx
  have hxlv : st.s.lvl x ≤ Γ.length + 1 := by
    have h := hs.lv_eq x _ hx; have := haf.1
    simp only [Node.level] at h
    rw [show st.s.lv[a]?.getD 0 = st.s.lvl a from rfl] at h; omega
  have hxf : st.s.Fits (List.map normLvE (A :: Γ)) x := by
    have h := Store.Fits.open hs hlen haf haf hx (by rw [hlen] at *; exact hxlv)
      (fun hr hn => ⟨x, by simp, _, hr, hn⟩)
    rw [hat] at h; simpa only [List.map_cons] using h
  have hxs : (#[x] ++ xs).size = xs.size + 1 := by simp only [Array.size_append]; simp; omega
  refine ⟨by rw [hxs, h1]; rfl, fun y hy => ?_, fun i hi => ?_, by simpa only [List.map_cons] using hon⟩
  · rcases Array.mem_append.1 hy with hy | hy
    · have : y = x := by simpa using hy
      subst this
      exact ⟨hxl, (hs.r_eq y _ hx).trans rfl, hxf⟩
    · obtain ⟨hlt, hr, hf⟩ := h2 y hy
      exact ⟨hlt, hr, by simpa only [List.map_cons] using Store.Fits.cons hs (normLvE A) hf⟩
  · rcases i with _ | i
    · rw [Array.getElem_append_left (by simp), show (#[x] : Array Nat)[0] = x from rfl, Store.tm_node hs hx]
      simp [Node.denote]
    · have hi' : i < xs.size := by rw [hxs] at hi; omega
      rw [Array.getElem_append_right (by simp)]
      have e : i + 1 - #[x].size = i := by simp
      simp only [e, List.length_cons]
      obtain ⟨-, hr, hf⟩ := h2 _ (Array.getElem_mem hi')
      rw [Store.tm_weak hs 1 _ Γ.length 0 (by have := hf.1; rw [hlen] at this; exact this) (by omega), h3 i hi']
      simp [VExpr.liftN]

theorem instSeq_ids (as : List VExpr) (hid : ∀ t (h : t < as.length), as.reverse[t]'(by simpa using h) = .bvar t) :
    ∀ (e : VExpr) (k : Nat), e.ClosedN (k + as.length) → instSeq e as k = e
  | .bvar b, k, h => by
    rw [instSeq_bvar]
    split
    · rfl
    · split
      · rename_i h1 h2
        rw [hid _ h2]; simp only [VExpr.liftN, liftVar]; congr 1; split <;> omega
      · rename_i h1 h2; exact absurd h (by simp only [VExpr.ClosedN]; omega)
  | .sort _, _, h => instSeq_closed as h
  | .const _ _, _, h => instSeq_closed as h
  | .app f a, k, h => by rw [instSeq_app, instSeq_ids as hid f k h.1, instSeq_ids as hid a k h.2]
  | .lam A b, k, h => by
    rw [instSeq_lam, instSeq_ids as hid A k h.1, instSeq_ids as hid b (k + 1) (by
      have := h.2; rwa [Nat.add_right_comm] at this)]
  | .forallE A b, k, h => by
    rw [instSeq_forallE, instSeq_ids as hid A k h.1, instSeq_ids as hid b (k + 1) (by
      have := h.2; rwa [Nat.add_right_comm] at this)]

theorem ManyArgs_ctx {Γ : List VExpr} {xs : Array Nat} {st : St} (hq : CtxOfQ env U Γ xs st) :
    ∀ t (h : t < (ManyArgs st.s xs Γ.length).length),
      (ManyArgs st.s xs Γ.length).reverse[t]'(by simpa using h) = .bvar t := by
  intro t h
  simp only [ManyArgs, List.reverse_reverse, List.getElem_map, Array.getElem_toList]
  exact hq.2.2.1 t (by simpa [ManyArgs] using h)

theorem ok_openL {Γ : List VExpr} {xs : Array Nat} {st : St} {e : Nat} {A : VExpr} (hS : StOK env U st)
    (hq : CtxOfQ env U Γ xs st) (he : e < st.s.size) (hte : ∀ L k, st.s.tm e L k = normLvE A)
    (hle : st.s.lvl e = 0) :
    Ok env U (M.openL e xs) st (fun a st' => a < st'.s.size ∧ st'.s.rng a = 0 ∧ st'.s.Fits (Γ.map normLvE) a ∧
      st'.s.tm a Γ.length 0 = normLvE A) := by
  unfold M.openL
  refine ok_bind _ (ok_rng hS) ?_
  rintro r st1 hS1 hE1 rfl
  have he1 := hE1.lt he
  have hq1 := hq.ext hS hE1
  have hte1 : ∀ L k, st1.s.tm e L k = normLvE A := fun L k => by rw [hE1.store.tm e he]; exact hte L k
  have hle1 : st1.s.lvl e = 0 := (hE1.store.lvl e he).trans hle
  split
  · rename_i hr
    have hcl : (normLvE A).ClosedN Γ.length := by
      have h := hS1.store.closed e 0 0 (by omega)
      rw [hte1] at h
      exact h.mono (by rw [← hq.1]; omega)
    split
    · rename_i hxe
      have hx0 := Array.isEmpty_iff_size_eq_zero.1 hxe
      exact ok_pure e hS1 ⟨he1, by omega, Store.Fits.of_lvl0 hS1.store hle1, hte1 _ _⟩
    · refine ok_weaken (ok_instMany hS1 he1 fun x hx => (hq1.2.1 x hx).1) ?_
      rintro j st2 hS2 hE2 ⟨hj, htm, hrj, hlj, hfj⟩
      have hq2 := hq1.ext hS1 hE2
      have hte2 : ∀ L k, st2.s.tm e L k = normLvE A := fun L k => by rw [hE2.store.tm e he1]; exact hte1 L k
      have hle2 : st2.s.lvl e = 0 := (hE2.store.lvl e he1).trans hle1
      have hre2 : st2.s.rng e ≤ xs.size := (hE2.store.rng e he1).symm ▸ hr
      have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
      refine ⟨hj, by omega, ?_, ?_⟩
      · refine Store.Fits.of_from (fun y hy => ?_) ?_ hfj
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Store.Fits.of_lvl0 hS2.store hle2
          · exact (hq2.2.1 y (Array.mem_toList_iff.1 hy)).2.2
        · rw [hlen]
          exact hlj _ (by omega) fun y hy => by have := (hq2.2.1 y hy).2.2.1; rwa [hlen] at this
      · have hml : (ManyArgs st2.s xs Γ.length).length = xs.size := by simp [ManyArgs]
        rw [htm, hte2, instSeq_ids _ (ManyArgs_ctx hq2) _ 0 (by rw [hml, hq.1]; simpa using hcl)]
  · exact ok_throw _ _ _

def ImgAt (s : Store) (Γ : List VExpr) (j : Nat) (v : VExpr) : Prop :=
  j < s.size ∧ s.rng j = 0 ∧ s.Fits (Γ.map normLvE) j ∧ s.tm j Γ.length 0 = v

theorem ImgAt.le {s t : Store} (hs : s.Inv) (hle : s.Le t) {Γ : List VExpr} {j : Nat} {v : VExpr}
    (h : ImgAt s Γ j v) : ImgAt t Γ j v :=
  ⟨Nat.lt_of_lt_of_le h.1 hle.size, (hle.rng j h.1).trans h.2.1, (Store.Fits.le_iff hs hle h.1).2 h.2.2.1,
    by rw [hle.tm j h.1]; exact h.2.2.2⟩

theorem ImgAt.of_closed {s : Store} (hs : s.Inv) {Γ : List VExpr} {j : Nat} {v : VExpr} (hj : j < s.size)
    (hr : s.rng j = 0) (hl : s.lvl j = 0) (ht : s.tm j Γ.length 0 = v) : ImgAt s Γ j v :=
  ⟨hj, hr, Store.Fits.of_lvl0 hs hl, ht⟩

theorem ImgAt.of_leaf {s : Store} (hs : s.Inv) {Γ : List VExpr} {j : Nat} {y : Node} (hn : s.nodes[j]? = some y)
    (hr : y.range s.r = 0) (hl : y.level s.lv = 0) : ImgAt s Γ j (s.tm j Γ.length 0) :=
  ImgAt.of_closed hs (CArr.lt_size_of_getElem? hn) ((hs.r_eq j y hn).trans hr) ((hs.lv_eq j y hn).trans hl) rfl

theorem ImgAt.of_from {s : Store} (hs : s.Inv) {Γ : List VExpr} {e j : Nat} {v : VExpr} (he : ImgAt s Γ e v)
    (hj : j < s.size) (hr : s.rng j = 0) (hf : s.FvFrom j [e]) : ImgAt s Γ j (s.tm j Γ.length 0) :=
  ⟨hj, hr, Store.Fits.of_from (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact he.2.2.1)
    (Nat.le_trans (Store.lvl_le_of_from hs hf) he.2.2.1.1) hf, rfl⟩

section
variable (hM : MetaK env) (hI : ProjInj env cx) (n c : Nat)
include hM hI

theorem ok_checkSort_at {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {Γ : List VExpr} {a : Nat} {v : VExpr}
    (ha : ImgAt st.s Γ a v) (hv : LevelsWF U v) (hon : OnCtx (Γ.map normLvE) (env.IsType U)) :
    Ok env U (M.checkSort cx n c a) st (fun u _ => env.HasType U (Γ.map normLvE) v (.sort u)) := by
  refine ok_weaken ((checksOK hM n cx hI).checkSort c a st hS hx ha.1) ?_
  rintro u st' hS' hE hq
  have ha' := ha.le hS.store hE.store
  have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
  have h := CheckSortQ.hit hS'.store hq ha'.2.1 ha'.2.2.1 Ctx.Lift'.refl hon (by rw [hlen, ha'.2.2.2]; exact hv)
  simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2] using h

theorem ok_check_at {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {Γ : List VExpr} {a : Nat} {v : VExpr}
    (ha : ImgAt st.s Γ a v) (hv : LevelsWF U v) (hon : OnCtx (Γ.map normLvE) (env.IsType U)) :
    Ok env U (M.check cx n c a) st (fun t st' => ImgAt st'.s Γ t (st'.s.tm t Γ.length 0) ∧
      env.HasType U (Γ.map normLvE) v (st'.s.tm t Γ.length 0)) := by
  refine ok_weaken ((checksOK hM n cx hI).check c a st hS hx ha.1) ?_
  rintro t st' hS' hE ⟨ht, hq⟩
  have ha' := ha.le hS.store hE.store
  have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
  obtain ⟨htr, hfr, -⟩ := hq ha'.2.1
  refine ⟨ImgAt.of_from hS'.store ha' ht htr hfr, ?_⟩
  have h := CheckQ.hit hS'.store ⟨ht, hq⟩ ha'.2.1 ha'.2.2.1 Ctx.Lift'.refl hon (by rw [hlen, ha'.2.2.2]; exact hv)
  simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2] using h

theorem ok_defeq_at {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {Γ : List VExpr} {a b : Nat}
    {va vb : VExpr} (ha : ImgAt st.s Γ a va) (hb : ImgAt st.s Γ b vb) (hon : OnCtx (Γ.map normLvE) (env.IsType U)) :
    Ok env U (M.defeq cx n c a b) st (fun r _ => r = true → VExpr.WF env U (Γ.map normLvE) va →
      VExpr.WF env U (Γ.map normLvE) vb → env.IsDefEqU U (Γ.map normLvE) va vb) := by
  refine ok_weaken ((checksOK hM n cx hI).defeq c a b st hS hx ha.1 hb.1) ?_
  rintro r st' hS' hE hq rfl hwa hwb
  have ha' := ha.le hS.store hE.store
  have hb' := hb.le hS.store hE.store
  have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
  have h := EqQ.hit hS'.store hq ha'.2.1 hb'.2.1 ha'.2.2.1 hb'.2.2.1 Ctx.Lift'.refl hon
    (by simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2] using hwa) (by simpa only [VExpr.lift'_refl, hlen, hb'.2.2.2] using hwb)
  simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2, hb'.2.2.2] using h

theorem ok_whnf_at {st : St} (hS : StOK env U st) (hx : CxOK env cx st) {Γ : List VExpr} {a : Nat} {v : VExpr}
    (ha : ImgAt st.s Γ a v) (hon : OnCtx (Γ.map normLvE) (env.IsType U)) :
    Ok env U (M.whnf cx n c a) st (fun r st' => ImgAt st'.s Γ r (st'.s.tm r Γ.length 0) ∧
      (VExpr.WF env U (Γ.map normLvE) v → env.IsDefEqU U (Γ.map normLvE) v (st'.s.tm r Γ.length 0))) := by
  refine ok_weaken ((checksOK hM n cx hI).whnf c a st hS hx ha.1) ?_
  rintro r st' hS' hE ⟨hr, hq⟩
  have ha' := ha.le hS.store hE.store
  have hlen : (Γ.map normLvE).length = Γ.length := List.length_map ..
  obtain ⟨hrr, hfr, -⟩ := hq ha'.2.1
  refine ⟨ImgAt.of_from hS'.store ha' hr hrr hfr, fun hw => ?_⟩
  have h := RedQ.hit hS'.store ⟨hr, hq⟩ ha'.2.1 ha'.2.2.1 Ctx.Lift'.refl hon
    (by simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2] using hw)
  simpa only [VExpr.lift'_refl, hlen, ha'.2.2.2] using h

end

theorem ok_ctxOfList (hM : MetaK env) (hI : ProjInj env cx) :
    ∀ (Γ : List VExpr) (st : St), StOK env U st → CxOK env cx st → (∀ A ∈ Γ, LevelsWF U A) →
      Ok env U (M.ctxOfList cx Γ) st (CtxOfQ env U Γ)
  | [], st, hS, _, _ => by
    simp only [M.ctxOfList]
    exact ok_pure #[] hS ⟨rfl, fun x hx => by simp at hx, fun i hi => by simp at hi, trivial⟩
  | A :: Γ, st, hS, hx, hA => by
    simp only [M.ctxOfList]
    refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx fun B hB => hA B (List.mem_cons_of_mem _ hB)) ?_
    intro xs st₁ hS₁ hE₁ hq
    refine ok_bind _ (ok_ofV hS₁ A) ?_
    rintro e st₂ hS₂ hE₂ ⟨he, hte, hle, -⟩
    refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he hte hle) ?_
    intro a st₃ hS₃ hE₃ ha
    have hx₃ := hx.ext ((hE₁.trans hE₂).trans hE₃)
    have hA0 := levelsWF_normLvE (hA A (List.mem_cons_self ..))
    have hon := hq.2.2.2
    refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₃ hx₃ (Γ := Γ) ha hA0 hon) ?_
    intro u st₄ hS₄ hE₄ hu
    have ha₄ : ImgAt st₄.s Γ a (normLvE A) := ImgAt.le hS₃.store hE₄.store ha
    refine ok_bind _ (ok_internN hS₄ (x := .fvar xs.size a) ha₄.1) ?_
    rintro x st₅ hS₅ hE₅ ⟨-, -, hn⟩
    refine ok_pure _ hS₅ ?_
    have ha₅ : ImgAt st₅.s Γ a (normLvE A) := ImgAt.le hS₄.store hE₅.store ha₄
    have hq₅ := ((hq.ext hS₁ hE₂).ext hS₂ hE₃ |>.ext hS₃ hE₄).ext hS₄ hE₅
    rw [hq.1] at hn
    exact CtxOfQ.cons hS₅.store hq₅ hn ha₅.1 ha₅.2.2.1 ha₅.2.2.2 ⟨hon, u, hu⟩

/-! ### Back from the normalised context -/

theorem forall₂_norm_lnorm : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) (ls.map Soulgem.SpecK.NatOps.lnorm) ls
  | [] => .nil
  | l :: ls => .cons (funext fun ls' => Soulgem.SpecK.NatOps.eval_lnorm l ls') (forall₂_norm_lnorm ls)

theorem eqUpTo_of_norm {U : Nat} : ∀ {e : VExpr}, LevelsWF U e → VEnv.EqUpToLevels U (normLvE e) e
  | .bvar _, _ => .bvar
  | .sort _, h => .sort (lnorm_wf h) h (funext fun ls => Soulgem.SpecK.NatOps.eval_lnorm _ ls)
  | .const _ ls, h => .const (fun l hl => by
      obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl; exact lnorm_wf (h l0 h0)) h (forall₂_norm_lnorm ls)
  | .app _ _, h => .app (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)
  | .lam _ _, h => .lam (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)
  | .forallE _ _, h => .forallE (eqUpTo_of_norm h.1) (eqUpTo_of_norm h.2)

theorem back_eq {env : VEnv} {U : Nat} (hO : env.Ordered) {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {a b T : VExpr} (ha : LevelsWF U a) (hb : LevelsWF U b)
    (h : env.IsDefEq U Γ (normLvE a) (normLvE b) T) : env.IsDefEq U Γ a b T := by
  have h1 := VEnv.IsDefEq.eqUpToLevels hO hΓ h.symm (eqUpTo_of_norm ha)
  exact VEnv.IsDefEq.eqUpToLevels hO hΓ h1.symm (eqUpTo_of_norm hb)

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
  intro xs st₁ hS₁ hE₁ hq
  have hon := hq.2.2.2
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  rintro e st₂ hS₂ hE₂ ⟨he, hte, hle, -⟩
  refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he hte hle) ?_
  intro a st₃ hS₃ hE₃ ha
  refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₃ (hx.ext ((hE₁.trans hE₂).trans hE₃)) (Γ := Γ) ha
    (levelsWF_normLvE hA) hon) ?_
  intro u st₄ hS₄ _ h
  exact ok_pure () hS₄ ⟨u, (back_eq hM.ordered hon hA hA h).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)⟩

theorem ok_hasTypeQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {e A : VExpr} (hl : ∀ B ∈ Γ, LevelsWF U B) (he : LevelsWF U e) (hA : LevelsWF U A) :
    Ok env U (M.hasTypeQ cx Γ e A) st (fun _ _ => env.HasType U Γ e A) := by
  simp only [M.hasTypeQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro xs st₁ hS₁ hE₁ hq
  have hon := hq.2.2.2
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  rintro e₁ st₂ hS₂ hE₂ ⟨he₁, hte₁, hle₁, -⟩
  refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he₁ hte₁ hle₁) ?_
  intro a st₃ hS₃ hE₃ ha
  have hE₁₃ := (hE₁.trans hE₂).trans hE₃
  refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₃ (hx.ext hE₁₃) (Γ := Γ) ha (levelsWF_normLvE hA) hon) ?_
  intro u st₄ hS₄ hE₄ hu
  refine ok_bind _ (ok_ofV hS₄ e) ?_
  rintro e₂ st₅ hS₅ hE₅ ⟨he₂, hte₂, hle₂, -⟩
  refine ok_bind _ (ok_openL hS₅ (hq.ext hS₁ (((hE₂.trans hE₃).trans hE₄).trans hE₅)) he₂ hte₂ hle₂) ?_
  intro b st₆ hS₆ hE₆ hb
  have hE₁₆ := ((hE₁₃.trans hE₄).trans hE₅).trans hE₆
  refine ok_bind _ (ok_check_at hM hI M.depth 0 hS₆ (hx.ext hE₁₆) (Γ := Γ) hb (levelsWF_normLvE he) hon) ?_
  rintro t st₇ hS₇ hE₇ ⟨ht, hte⟩
  have ha₇ : ImgAt st₇.s Γ a (normLvE A) :=
    ImgAt.le hS₃.store ((((hE₄.trans hE₅).trans hE₆).trans hE₇).store) ha
  refine ok_bind _ (ok_defeq_at hM hI M.depth 0 hS₇ (hx.ext (hE₁₆.trans hE₇)) ha₇ ht hon) ?_
  intro r st₈ hS₈ _ hr
  split
  · rename_i hrt
    refine ok_pure () hS₈ ?_
    have hTt := VEnv.IsDefEq.isType hM.ordered hon hte
    obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hu⟩
      (hr hrt ⟨_, hu⟩ (let ⟨_, h⟩ := hTt; ⟨_, h⟩))
    exact back_hasType hM.ordered hl hon he hA hu (.defeqDF hd.symm hte)
  · exact ok_throw _ _ _

theorem ok_eqAtQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {l r T : VExpr} (hl : ∀ B ∈ Γ, LevelsWF U B) (hlW : LevelsWF U l) (hrW : LevelsWF U r)
    (hTW : LevelsWF U T) :
    Ok env U (M.eqAtQ cx Γ l r T) st (fun _ _ => env.IsDefEq U Γ l r T) := by
  simp only [M.eqAtQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro xs st₁ hS₁ hE₁ hq
  have hon := hq.2.2.2
  have hO := hM.ordered
  refine ok_bind _ (ok_ofV hS₁ T) ?_
  rintro e₁ st₂ hS₂ hE₂ ⟨he₁, hte₁, hle₁, -⟩
  refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he₁ hte₁ hle₁) ?_
  intro tt st₃ hS₃ hE₃ htt
  have hE₁₃ := (hE₁.trans hE₂).trans hE₃
  refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₃ (hx.ext hE₁₃) (Γ := Γ) htt (levelsWF_normLvE hTW) hon) ?_
  intro u st₄ hS₄ hE₄ hTu
  refine ok_bind _ (ok_ofV hS₄ l) ?_
  rintro e₂ st₅ hS₅ hE₅ ⟨he₂, hte₂, hle₂, -⟩
  refine ok_bind _ (ok_openL hS₅ (hq.ext hS₁ (((hE₂.trans hE₃).trans hE₄).trans hE₅)) he₂ hte₂ hle₂) ?_
  intro lt st₆ hS₆ hE₆ hlt
  have hE₁₆ := ((hE₁₃.trans hE₄).trans hE₅).trans hE₆
  refine ok_bind _ (ok_check_at hM hI M.depth 0 hS₆ (hx.ext hE₁₆) (Γ := Γ) hlt (levelsWF_normLvE hlW) hon) ?_
  rintro tl st₇ hS₇ hE₇ ⟨htlI, htl⟩
  have hE₃₇ := ((hE₄.trans hE₅).trans hE₆).trans hE₇
  have htt₇ : ImgAt st₇.s Γ tt (normLvE T) := ImgAt.le hS₃.store hE₃₇.store htt
  refine ok_bind _ (ok_defeq_at hM hI M.depth 0 hS₇ (hx.ext (hE₁₆.trans hE₇)) htt₇ htlI hon) ?_
  intro bL st₈ hS₈ hE₈ hqL
  have hL : bL = true → env.HasType U (Γ.map normLvE) (normLvE l) (normLvE T) := fun hb => by
    have hTt := VEnv.IsDefEq.isType hO hon htl
    obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hTu⟩ (hqL hb ⟨_, hTu⟩ (let ⟨_, h⟩ := hTt; ⟨_, h⟩))
    exact .defeqDF hd.symm htl
  split
  · rename_i hbL
    have hL' := hL hbL
    split
    · rename_i hlr
      have hlr' : l = r := beq_iff_eq.mp hlr
      subst hlr'
      exact ok_pure () hS₈ (back_hasType hO hl hon hlW hTW hTu hL')
    · have hE₁₈ := ((hE₁₆.trans hE₇).trans hE₈)
      refine ok_bind _ (ok_ofV hS₈ r) ?_
      rintro e₃ st₉ hS₉ hE₉ ⟨he₃, hte₃, hle₃, -⟩
      refine ok_bind _ (ok_openL hS₉ (hq.ext hS₁ ((((hE₂.trans hE₃).trans hE₄).trans (hE₅.trans hE₆)).trans
        ((hE₇.trans hE₈).trans hE₉))) he₃ hte₃ hle₃) ?_
      intro rt st₁₀ hS₁₀ hE₁₀ hrt
      have hE₁₁₀ := (hE₁₈.trans hE₉).trans hE₁₀
      refine ok_bind _ (ok_check_at hM hI M.depth 0 hS₁₀ (hx.ext hE₁₁₀) (Γ := Γ) hrt (levelsWF_normLvE hrW) hon) ?_
      rintro tr st₁₁ hS₁₁ hE₁₁ ⟨htrI, htr⟩
      have htt₁₁ : ImgAt st₁₁.s Γ tt (normLvE T) :=
        ImgAt.le hS₇.store ((((hE₈.trans hE₉).trans hE₁₀).trans hE₁₁).store) htt₇
      refine ok_bind _ (ok_defeq_at hM hI M.depth 0 hS₁₁ (hx.ext (hE₁₁₀.trans hE₁₁)) htt₁₁ htrI hon) ?_
      intro bR st₁₂ hS₁₂ hE₁₂ hqR
      split
      · rename_i hbR
        have hR : env.HasType U (Γ.map normLvE) (normLvE r) (normLvE T) := by
          have hTr := VEnv.IsDefEq.isType hO hon htr
          obtain ⟨_, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hTu⟩ (hqR hbR ⟨_, hTu⟩ (let ⟨_, h⟩ := hTr; ⟨_, h⟩))
          exact .defeqDF hd.symm htr
        have hlt₁₂ : ImgAt st₁₂.s Γ lt (normLvE l) :=
          ImgAt.le hS₆.store (((((hE₇.trans hE₈).trans hE₉).trans hE₁₀).trans hE₁₁).trans hE₁₂).store hlt
        have hrt₁₂ : ImgAt st₁₂.s Γ rt (normLvE r) := ImgAt.le hS₁₀.store (hE₁₁.trans hE₁₂).store hrt
        refine ok_bind _ (ok_defeq_at hM hI M.depth 0 hS₁₂
          (hx.ext (((hE₁₁₀.trans hE₁₁).trans hE₁₂))) hlt₁₂ hrt₁₂ hon) ?_
        intro bE st₁₃ hS₁₃ _ hqE
        split
        · rename_i hbE
          refine ok_pure () hS₁₃ ?_
          obtain ⟨A, hLR⟩ := hqE hbE ⟨_, hL'⟩ ⟨_, hR⟩
          obtain ⟨_, hAT⟩ := hM.uniq hon hLR hR
          have hLRT : env.IsDefEq U (Γ.map normLvE) (normLvE l) (normLvE r) (normLvE T) := .defeqDF hAT hLR
          have hTT := VEnv.IsDefEq.eqUpToLevels hO hon hTu (eqUpTo_of_norm hTW)
          exact (back_eq hO hon hlW hrW (.defeqDF hTT hLRT)).defeqDFC hO (ctx_back hO hl hon)
        · exact ok_throw _ _ _
      · exact ok_throw _ _ _
  · exact ok_throw _ _ _

theorem uDefEq_sound {env : VEnv} {cx : Cx} {st : St} (hM : MetaK env) (hI : ProjInj env cx)
    (hS : StOK env 0 st) (hx : CxOK env cx st) {Γ : List VExpr} {l r T : VExpr}
    (h : uDefEq cx st Γ l r T = true) : env.IsDefEq 0 Γ l r T := by
  simp only [uDefEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hΓ, hl⟩, hr⟩, hT⟩, hok⟩ := h
  obtain ⟨_, _, hm⟩ := okFrom_ok hok
  have hΓ' : ∀ B ∈ Γ, LevelsWF 0 B := fun B hB => levelsWFB_sound (List.all_eq_true.1 hΓ B hB)
  exact (ok_eqAtQ hM hI hS hx hΓ' (levelsWFB_sound hl) (levelsWFB_sound hr) (levelsWFB_sound hT) _ _ hm).2.2

theorem ok_defEqTyQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {A B : VExpr} (hl : ∀ C ∈ Γ, LevelsWF U C) (hA : LevelsWF U A) (hB : LevelsWF U B) :
    Ok env U (M.defEqTyQ cx Γ A B) st (fun _ _ => DefEqTy env U Γ A B) := by
  simp only [M.defEqTyQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro xs st₁ hS₁ hE₁ hq
  have hon := hq.2.2.2
  refine ok_bind _ (ok_ofV hS₁ A) ?_
  rintro e₁ st₂ hS₂ hE₂ ⟨he₁, hte₁, hle₁, -⟩
  refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he₁ hte₁ hle₁) ?_
  intro a st₃ hS₃ hE₃ ha
  refine ok_bind _ (ok_ofV hS₃ B) ?_
  rintro e₂ st₄ hS₄ hE₄ ⟨he₂, hte₂, hle₂, -⟩
  refine ok_bind _ (ok_openL hS₄ (hq.ext hS₁ ((hE₂.trans hE₃).trans hE₄)) he₂ hte₂ hle₂) ?_
  intro b st₅ hS₅ hE₅ hb
  have hE₁₅ := (((hE₁.trans hE₂).trans hE₃).trans hE₄).trans hE₅
  have ha₅ : ImgAt st₅.s Γ a (normLvE A) := ImgAt.le hS₃.store (hE₄.trans hE₅).store ha
  refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₅ (hx.ext hE₁₅) (Γ := Γ) ha₅ (levelsWF_normLvE hA) hon) ?_
  intro u st₆ hS₆ hE₆ hua
  have hb₆ : ImgAt st₆.s Γ b (normLvE B) := ImgAt.le hS₅.store hE₆.store hb
  refine ok_bind _ (ok_checkSort_at hM hI M.depth 0 hS₆ (hx.ext (hE₁₅.trans hE₆)) (Γ := Γ) hb₆
    (levelsWF_normLvE hB) hon) ?_
  intro v st₇ hS₇ hE₇ hub
  refine ok_bind _ (ok_defeq_at hM hI M.depth 0 hS₇ (hx.ext ((hE₁₅.trans hE₆).trans hE₇))
    (ImgAt.le hS₅.store (hE₆.trans hE₇).store ha₅) (ImgAt.le hS₆.store hE₇.store hb₆) hon) ?_
  intro r st₈ hS₈ _ hqe
  split
  · rename_i hr
    refine ok_pure () hS₈ ?_
    obtain ⟨w, hd⟩ := IsDefEqU.toSort hM hon ⟨u, hua⟩ (hqe hr ⟨_, hua⟩ ⟨_, hub⟩)
    exact ⟨w, (back_eq hM.ordered hon hA hB hd).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)⟩
  · exact ok_throw _ _ _

theorem ok_sortOfQ (hM : MetaK env) (hI : ProjInj env cx) {st : St} (hS : StOK env U st) (hx : CxOK env cx st)
    {Γ : List VExpr} {e : VExpr} (hl : ∀ C ∈ Γ, LevelsWF U C) (he : LevelsWF U e) :
    Ok env U (M.sortOfQ cx Γ e) st (fun u _ => env.HasType U Γ e (.sort u)) := by
  simp only [M.sortOfQ]
  refine ok_bind _ (ok_ctxOfList hM hI Γ st hS hx hl) ?_
  intro xs st₁ hS₁ hE₁ hq
  have hon := hq.2.2.2
  refine ok_bind _ (ok_ofV hS₁ e) ?_
  rintro e₁ st₂ hS₂ hE₂ ⟨he₁, hte₁, hle₁, -⟩
  refine ok_bind _ (ok_openL hS₂ (hq.ext hS₁ hE₂) he₁ hte₁ hle₁) ?_
  intro a st₃ hS₃ hE₃ ha
  have hE₁₃ := (hE₁.trans hE₂).trans hE₃
  refine ok_bind _ (ok_check_at hM hI M.depth 0 hS₃ (hx.ext hE₁₃) (Γ := Γ) ha (levelsWF_normLvE he) hon) ?_
  rintro t st₄ hS₄ hE₄ ⟨ht, hte⟩
  refine ok_bind _ (ok_whnf_at hM hI M.depth 0 hS₄ (hx.ext (hE₁₃.trans hE₄)) ht hon) ?_
  rintro w st₅ hS₅ hE₅ ⟨hw, hred⟩
  refine ok_bind _ (ok_node hS₅) ?_
  intro nx st₆ hS₆ hE₆ hnx
  split
  · rename_i u
    refine ok_pure _ hS₆ ?_
    have hn5 : st₅.s.nodes[w]? = some (.sort u) := by rw [← hE₆.store.nodes w hw.1]; exact hnx
    have hwt : st₅.s.tm w Γ.length 0 = .sort u := by rw [Store.tm_node hS₅.store hn5]; rfl
    have h := hasType_sort_of_red hM hon (T := st₄.s.tm t Γ.length 0) hte (u := u) fun hwf => by
      rw [← hwt]; exact hred hwf
    exact (back_eq hM.ordered hon he he h).defeqDFC hM.ordered (ctx_back hM.ordered hl hon)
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

/-! ## Soundness -/

theorem withConst_ok {env env' : VEnv} {U : Nat} {cx : Cx} {st : St} {c : Name × VConstant}
    (hw : env.addConst c.1 c.2 = some env') (hx : CxOK env cx st) (hS : StOK env U st) :
    CxOK env' (withConst (cx, st) c).1 (withConst (cx, st) c).2 ∧ StOK env' U (withConst (cx, st) c).2 := by
  have hle : env ≤ env' := VEnv.addConst_le hw
  obtain ⟨j, st₁, he⟩ : ∃ j st₁, M.ofV c.2.type st = .ok j st₁ := ⟨_, _, rfl⟩
  obtain ⟨hS₁, hE, hj, htj, -⟩ := ok_ofV hS c.2.type j st₁ he
  have hx1 := hx.ext hE
  have e : withConst (cx, st) c = ({ cx with cty := fun x => if x == c.1 then some (c.2.uvars, j) else cx.cty x },
      { st₁ with wc := {}, wh := {}, inf := {}, chk := {}, eqv := {} }) := by
    simp only [withConst, he]
  rw [e]
  refine ⟨⟨fun {n' u t} h => ?_, fun {n' u l r} h => ?_, fun {r q u l rr} h => ?_, fun {r u fns} h f hf => ?_,
    fun f hf => ?_, hx1.zero, hx1.succ, hx1.btrue, hx1.dbl⟩,
    ⟨hS₁.store, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, hS₁.il⟩⟩
  · simp only at h
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have := beq_iff_eq.1 hn
      subst this
      exact ⟨hj, c.2, VEnv.addConst_self hw, rfl, funext fun L => funext fun k => htj L k⟩
    · obtain ⟨ht, ci', hc, hu, htm⟩ := hx1.cty h
      exact ⟨ht, ci', hle.1 hc, hu, htm⟩
  · obtain ⟨hl, hr, df, hdf, hu, htl, htr⟩ := hx1.ds h
    exact ⟨hl, hr, df, hle.2 hdf, hu, htl, htr⟩
  · obtain ⟨df, hdf, hu, htl, htr, hD⟩ := hx1.iota h
    exact ⟨df, hle.2 hdf, hu, htl, htr, hD.mono hle⟩
  · obtain ⟨hlt, fe, Cs, h1, ⟨T, hT⟩, h3, hD⟩ := hx1.projs h f hf
    exact ⟨hlt, fe, Cs, h1, ⟨T, hT.mono hle⟩, h3, hD.mono hle⟩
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
