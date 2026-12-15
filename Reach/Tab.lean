import Reach.StepInv
import Soulgem.SpecK.LitReady

/-!
# A step's prefix reads from a static table at a bound

`AdmitsK`'s `defn`, `thm` and `opaq` steps read the prefix `E.take k` through folds (`defValOf`, `declaredK`,
`recViewG`) and read the environment `env` the chain has built. A kernel that evaluates those reads walks the whole
prefix per read. Here every read is a lookup into one static table `T` over the whole log, restricted to rows whose
log position is below the literal bound `k`; `TInv` states that the table's reads equal the prefix's, as functions,
and each step carries it one entry further.

A step's certificate is then checked at the table's functions (`T.lookT k`, `T.kvOf k`, `T.envT base k`,
`T.recOf k`): the kernel looks up only the names the certificate cites. `defImage_of_tinv` moves the certificate to the
prefix by rewriting, and `defImage_transfer` at `P := True` moves it from `T.envT base k` to `env`, whose constants
are the table's by `TInv`. No closure is printed or replayed, so `item_image_at_prefix`'s `hN`, `hL` and `hcov` do not
arise.

The table's only static obligation is `TabSound`: a row at position `p` names something entry `p` declares. Every
other fact is per step and local: the new name's row, its position `k`, and the certificate.
-/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK
open Soulgem.SpecK.NatOps hiding natTy

/-! ## The inductive sublog

Every read of the prefix other than `defValOf`, `declaredK` and its literals (`declLits`) reads only its inductive
and quotient entries: the record view (`smallRec`, `isRecK`, `hasCoreDecl`, `quotInK`), `indParamsOf` and `indKOf`.
The table carries that sublog per bound (`Tab.indOf`, at most a few hundred entries on Init), so a view read scans it
and not the whole prefix. -/

/-- An inductive or quotient declaration. -/
def isIndQ : Declaration → Bool
  | .inductDecl .. => true
  | .quotDecl => true
  | _ => false

/-- The inductive and quotient entries of a log, in order. -/
def indSub (E : List KDecl) : List KDecl := E.filter fun e => isIndQ e.decl

theorem indSub_append (E F : List KDecl) : indSub (E ++ F) = indSub E ++ indSub F := List.filter_append ..

theorem indSub_single_of {e : KDecl} (h : isIndQ e.decl = true) : indSub [e] = [e] := by
  simp [indSub, h]

theorem indSub_single_not {e : KDecl} (h : isIndQ e.decl = false) : indSub [e] = [] := by
  simp [indSub, h]

theorem map_decl_indSub (E : List KDecl) :
    (indSub E).map KDecl.decl = (E.map KDecl.decl).filter isIndQ := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [indSub, List.filter_cons, List.map_cons] at ih ⊢
    split <;> simp [ih]

/-- A fold that skips the entries outside the sublog. -/
theorem any_filter_of {l : List Declaration} {f : Declaration → Bool}
    (hf : ∀ d, isIndQ d = false → f d = false) : (l.filter isIndQ).any f = l.any f := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.filter_cons]
    cases hd : isIndQ d
    · simp [ih, hf d hd]
    · simp [ih]

theorem findSome?_filter_of {α : Type} {l : List Declaration} {f : Declaration → Option α}
    (hf : ∀ d, isIndQ d = false → f d = none) : (l.filter isIndQ).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.filter_cons]
    cases hd : isIndQ d
    · simp [ih, List.findSome?_cons, hf d hd]
    · simp [ih, List.findSome?_cons]

theorem foldl_filter_of {α : Type} {l : List Declaration} {f : α → Declaration → α}
    (hf : ∀ a d, isIndQ d = false → f a d = a) (a : α) : (l.filter isIndQ).foldl f a = l.foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    rw [List.filter_cons]
    cases hd : isIndQ d
    · simp [ih, hf a d hd]
    · simp [ih]

theorem smallRec_indSub (E : List KDecl) (rec : List RBlock) : smallRec (indSub E) rec = smallRec E rec := by
  funext c; unfold smallRec; rw [map_decl_indSub]
  exact any_filter_of fun d hd => by cases d <;> simp_all [isIndQ]

theorem isRecK_indSub (E : List KDecl) : isRecK (indSub E) = isRecK E := by
  funext J; unfold isRecK; rw [map_decl_indSub, findSome?_filter_of fun d hd => by cases d <;> simp_all [isIndQ]]

theorem hasCoreDecl_indSub (E : List KDecl) : hasCoreDecl (indSub E) = hasCoreDecl E := by
  funext n; unfold hasCoreDecl; rw [map_decl_indSub]
  exact any_filter_of fun d hd => by cases d <;> simp_all [isIndQ]

theorem quotInK_indSub (E : List KDecl) : quotInK (indSub E) = quotInK E := by
  unfold quotInK; rw [map_decl_indSub]
  exact any_filter_of fun d hd => by cases d <;> simp_all [isIndQ]

theorem coreIota_indSub (core : Name → Bool) (E : List KDecl) : coreIota core (indSub E) = coreIota core E := by
  funext c; unfold coreIota; rw [hasCoreDecl_indSub]

theorem coreCtorParams_indSub (core : Name → Bool) (E : List KDecl) :
    coreCtorParams core (indSub E) = coreCtorParams core E := by
  funext c; unfold coreCtorParams; rw [hasCoreDecl_indSub]

theorem recViewG_indSub (core : Name → Bool) (E : List KDecl) (rec : List RBlock) :
    recViewG core (indSub E) rec = recViewG core E rec := by
  unfold recViewG
  rw [smallRec_indSub, isRecK_indSub, coreIota_indSub, coreCtorParams_indSub, quotInK_indSub]

theorem indParamsOf_indSub (E : List KDecl) :
    indParamsOf ((indSub E).map KDecl.decl) = indParamsOf (E.map KDecl.decl) := by
  funext c; unfold indParamsOf; rw [map_decl_indSub]
  exact foldl_filter_of (fun a d hd => by cases d <;> simp_all [isIndQ]) none

theorem indKOf_indSub (E : List KDecl) :
    indKOf ((indSub E).map KDecl.decl) = indKOf (E.map KDecl.decl) := by
  funext I; unfold indKOf; rw [map_decl_indSub]
  exact foldl_filter_of (fun a d hd => by cases d <;> simp_all [isIndQ]) none

/-- One name's row: the log position of the entry that declares it, and what the prefix reads of it once that entry
is in (`defValOf`, `declaredK`, the environment's constant). -/
structure Row where
  pos : Nat
  dval : Option (List Name × Expr)
  decl : Bool
  const : Option VConstant

/-- A static table over a whole log: the rows by name, and by position the inductive sublog and records before it
(they change only at inductive, quotient and core entries) and the equations each entry adds, its literals' before
its check (`LitsPre`) and its own after. -/
structure Tab where
  find : Name → Option Row
  indOf : Nat → List KDecl
  recOf : Nat → List RBlock
  ldqAt : Nat → List VDefEq
  dqAt : Nat → List VDefEq
  /-- The names entry `j` brings (its declared names, its literals' constants, and what Spec adds with them). -/
  namesAt : Nat → List Name

namespace Tab

/-- `defValOf` at the bound. -/
def lookT (T : Tab) (k : Nat) (c : Name) : Option (List Name × Expr) :=
  match T.find c with
  | some r => if r.pos < k then r.dval else none
  | none => none

/-- `declaredK` at the bound. -/
def declT (T : Tab) (k : Nat) (c : Name) : Bool :=
  match T.find c with
  | some r => r.decl && decide (r.pos < k)
  | none => false

/-- The record view at the bound, read from the inductive sublog. -/
def kvOf (T : Tab) (base : VEnv) (k : Nat) : RecView := recViewG (coreAt base) (T.indOf k) (T.recOf k)

/-- The environment's constants at the bound; a name without a row, or whose row is not yet in, is `base`'s. -/
def constT (T : Tab) (base : VEnv) (k : Nat) (c : Name) : Option VConstant :=
  match T.find c with
  | some r => if r.pos < k then r.const else base.constants c
  | none => base.constants c

/-- The equations the entries before the bound added. -/
def dqBelow (T : Tab) (k : Nat) (d : VDefEq) : Prop := ∃ j < k, d ∈ T.ldqAt j ∨ d ∈ T.dqAt j

/-- The environment at the bound: by `TInv`, the prefix's environment itself. -/
def envT (T : Tab) (base : VEnv) (k : Nat) : VEnv where
  constants := T.constT base k
  defeqs d := base.defeqs d ∨ T.dqBelow k d

/-- The constants a step's certificate reads at `k`: the rows below `k`, and the literal rows at `k` (the entry's
literals are introduced before its own check, `LitsPre`). -/
def constL (T : Tab) (base : VEnv) (k : Nat) (c : Name) : Option VConstant :=
  match T.find c with
  | some r => if r.pos < k ∨ (r.pos = k ∧ IsLitNameG c = true) then r.const else base.constants c
  | none => base.constants c

/-- The environment a step's certificate reads. -/
def envL (T : Tab) (base : VEnv) (k : Nat) : VEnv where
  constants := T.constL base k
  defeqs d := base.defeqs d ∨ T.dqBelow k d ∨ d ∈ T.ldqAt k

/-- The equation literal `s` brings at `k`: its row is at `k`. -/
def newLit (T : Tab) (k : Nat) (s : String) : Option VDefEq :=
  match T.find (litName s) with
  | some r => if r.pos = k then some (litRule s) else none
  | none => none

end Tab

theorem mem_filterMap_newLit {T : Tab} {k : Nat} {L : List String} {dd : VDefEq} :
    dd ∈ L.filterMap (T.newLit k) ↔
      ∃ s ∈ L, (∃ rs, T.find (litName s) = some rs ∧ rs.pos = k) ∧ dd = litRule s := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    unfold Tab.newLit at h
    cases hf : T.find (litName s) with
    | none => rw [hf] at h; cases h
    | some rs =>
      rw [hf] at h
      by_cases hp : rs.pos = k
      · simp only [hp, if_true] at h; cases h; exact ⟨s, hs, ⟨rs, hf, hp⟩, rfl⟩
      · simp [hp] at h
  · rintro ⟨s, hs, ⟨rs, hf, hp⟩, rfl⟩
    exact ⟨s, hs, by simp [Tab.newLit, hf, hp]⟩

theorem dqBelow_succ {T : Tab} {k : Nat} {d : VDefEq} :
    T.dqBelow (k + 1) d ↔ T.dqBelow k d ∨ d ∈ T.ldqAt k ∨ d ∈ T.dqAt k := by
  unfold Tab.dqBelow
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hjk : j = k
    · subst hjk; exact Or.inr h
    · exact Or.inl ⟨j, by omega, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem venv_ext {a b : VEnv} (hc : ∀ c, a.constants c = b.constants c) (hd : ∀ d, a.defeqs d ↔ b.defeqs d) :
    a = b := by
  cases a; cases b
  congr
  · funext c; exact hc c
  · funext d; exact propext (hd d)

/-- The table's one static obligation: a row sits at a position that lists its name. Each step checks that its
position lists only names it brings. -/
def TabSound (T : Tab) : Prop := ∀ c r, T.find c = some r → c ∈ T.namesAt r.pos

/-- The table's reads are the prefix's after `k` entries, with environment `env` and records `rec`. -/
structure TInv (T : Tab) (base : VEnv) (E : List KDecl) (k : Nat) (env : VEnv) (rec : List RBlock) : Prop where
  look : ∀ c, defValOf (E.take k) c = T.lookT k c
  decl : ∀ c, declaredK (E.take k) c = T.declT k c
  env : env = T.envT base k
  ind : indSub (E.take k) = T.indOf k
  recEq : rec = T.recOf k

theorem TInv.consts {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) (c : Name) : env.constants c = T.constT base k c := by
  rw [h.env]; rfl

theorem TInv.defeqs {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) (d : VDefEq) (hd : (T.envT base k).defeqs d) : env.defeqs d := by
  rw [h.env]; exact hd

theorem TInv.view {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) : recViewG (coreAt base) (E.take k) rec = T.kvOf base k := by
  rw [← recViewG_indSub, h.ind, h.recEq]; rfl

theorem tinv_zero {T : Tab} {base : VEnv} {E : List KDecl} (hi : T.indOf 0 = []) (hr : T.recOf 0 = []) :
    TInv T base E 0 base [] := by
  refine ⟨fun c => ?_, fun c => ?_, venv_ext (fun c => ?_) (fun d => ?_), ?_, hr.symm⟩
  · rw [List.take_zero]; unfold Tab.lookT; cases T.find c <;> simp [defValOf]
  · rw [List.take_zero]; unfold Tab.declT; cases T.find c <;> simp [declaredK]
  · show base.constants c = T.constT base 0 c
    unfold Tab.constT; cases T.find c <;> simp
  · show base.defeqs d ↔ base.defeqs d ∨ T.dqBelow 0 d
    simp [Tab.dqBelow]
  · rw [List.take_zero, hi]; rfl

/-! ## The certificate at the table is the step's premise at the prefix -/

theorem envT_le {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) : T.envT base k ≤ env :=
  ⟨fun hc => (h.consts _).trans hc, fun hd => h.defeqs _ hd⟩

theorem good_true : ∀ e : Expr, Good (fun _ => True) e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. => by simp only [Good]
  | .app f a => by simp only [Good]; exact ⟨good_true f, good_true a⟩
  | .lam _ t b _ => by simp only [Good]; exact ⟨good_true t, good_true b⟩
  | .forallE _ t b _ => by simp only [Good]; exact ⟨good_true t, good_true b⟩
  | .letE _ t v b _ => by simp only [Good]; exact ⟨good_true t, good_true v, good_true b⟩
  | .mdata _ e => by simp only [Good]; exact good_true e
  | .proj _ _ e => by simp only [Good]; exact ⟨trivial, good_true e⟩
  | .lit (.natVal _) => by simp only [Good, GoodL]; exact ⟨trivial, trivial, trivial⟩
  | .lit (.strVal _) => by simp only [Good, GoodL, and_self]

theorem defImage_of_tinv {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) {envC envX : VEnv} (hcon : ∀ c, envX.constants c = envC.constants c)
    (hle : envC ≤ envX) {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal}
    (himg : DefImage (T.lookT k) (T.kvOf base k) envC (T.recOf k) n lps ty val ci) :
    DefImage (defValOf (E.take k)) (recViewG (coreAt base) (E.take k) rec) envX rec n lps ty val ci := by
  have hl : defValOf (E.take k) = T.lookT k := funext h.look
  rw [hl, h.view, h.recEq]
  have hty : typeOfEnvV (T.kvOf base k).small envX = typeOfEnvV (T.kvOf base k).small envC := by
    funext c; simp only [typeOfEnvV, hcon c]
  have hA : Agree (fun _ => True) (T.lookT k) (T.lookT k) (T.kvOf base k) (T.kvOf base k)
      (typeOfEnvV (T.kvOf base k).small envC) (typeOfEnvV (T.kvOf base k).small envX)
      (siteInfo (T.kvOf base k).core (T.recOf k)) (siteInfo (T.kvOf base k).core (T.recOf k)) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => good_true _, fun _ _ => rfl, fun _ _ _ _ _ _ => ⟨trivial, good_true _⟩,
      fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun c _ => by rw [hty], fun _ _ _ _ => good_true _,
      fun _ _ => rfl, fun _ _ _ _ => trivial, fun s => by rw [hty]⟩
  exact defImage_transfer hA hle id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (good_true _)
    (good_true _) himg

theorem stagesK_of_tinv {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) {d : Declaration} (hst : stagesKP (T.declT k) d = true) :
    stagesK (E.take k) d = true := by
  have hd : declaredK (E.take k) = T.declT k := funext h.decl
  unfold stagesK; rw [hd]; exact hst

/-! ## Literals at a step that brings none and adds no template name -/

/-- Every name a literal's readiness reads that is not a root or a slot (`strCNames`, `strCQNames`). -/
def templNames : List Name :=
  [``String.ofList, ``List.nil, ``Char, ``List.cons, ``Nat.rec, ``Nat] ++ charNames true ++ charNames false ++
    charNamesQ

/-- A `_litp` slot name (`Slot.name` at `fin` and `chr`). -/
def isSlotB : Name → Bool
  | .num (.str (.str .anonymous "_litp") _) _ => true
  | _ => false

/-- A name whose addition changes no literal's readiness: decided per step. -/
def templFreeB (n : Name) : Bool := !(templNames.contains n) && !IsLitNameG n && !isSlotB n

/-- Readiness reads only names that are not template-free. -/
theorem litReadyG_congr {env env' : VEnv} (hc : ∀ c, templFreeB c = false → env'.constants c = env.constants c)
    (s : String) : litReadyG env' s = litReadyG env s := by
  have hT : ∀ c, c ∈ templNames → templFreeB c = false := fun c h => by
    unfold templFreeB; rw [List.contains_iff_mem.mpr h]; rfl
  have hL : ∀ s, templFreeB (litName s) = false := fun s => by simp [templFreeB, isLitNameG_litName]
  have hLQ : ∀ s, templFreeB (litNameQ s) = false := fun s => by simp [templFreeB, isLitNameG_litNameQ]
  have hall : ∀ L : List Name, (∀ c ∈ L, templFreeB c = false) →
      (L.all fun c => (env'.constants c).isSome) = (L.all fun c => (env.constants c).isSome) := by
    intro L hL'
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.all_cons]
      rw [hc a (hL' a (List.mem_cons_self ..)), ih (fun c hcm => hL' c (List.mem_cons_of_mem _ hcm))]
  have memA : ∀ c, c ∈ [``String.ofList, ``List.nil, ``Char, ``List.cons, ``Nat.rec, ``Nat] → c ∈ templNames :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have memB : ∀ c b, c ∈ charNames b → c ∈ templNames := by
    intro c b h
    cases b
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have memQ : ∀ c, c ∈ charNamesQ → c ∈ templNames := fun _ h => List.mem_append_right _ h
  have mem3 : ∀ c, c ∈ [``String.ofList, ``List.nil, ``Char] → c ∈ templNames := by
    intro c h
    apply memA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]
  have hcons : ∀ c, c = ``List.cons → c ∈ templNames := fun c h => memA c (by simp [h])
  have hC : ∀ c ∈ strCNames s, templFreeB c = false := by
    intro c hcm
    rcases (mem_strCNames s c).mp hcm with h3 | ⟨x, -, hx⟩
    · exact hT c (mem3 c h3)
    · rcases List.mem_cons.mp hx with h | h
      · exact hT c (hcons c h)
      · exact hT c (memB c _ h)
  have hCQ : ∀ c ∈ strCQNames s, templFreeB c = false := by
    intro c hcm
    rcases (mem_strCQNames s c).mp hcm with h3 | ⟨x, -, hx | ⟨-, hx⟩ | hx | hx⟩
    · exact hT c (mem3 c h3)
    · rcases List.mem_cons.mp hx with h | h
      · exact hT c (hcons c h)
      · exact hT c (memQ c h)
    · apply hT; apply memA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h <;> simp [h]
    · have hsl : isSlotB c = true := by rw [hx]; rfl
      simp [templFreeB, hsl]
    · have hsl : isSlotB c = true := by rw [hx]; rfl
      simp [templFreeB, hsl]
  rw [litReadyG_eq_fast, litReadyG_eq_fast]
  unfold litReadyGFast litReadyFast litReadyQFast
  rw [hc _ (hL s), hc _ (hLQ s), hall _ hC, hall _ hCQ]

theorem litReadyG_addConst {env env' : VEnv} {n : Name} {ci : VConstant} (hadd : env.addConst n ci = some env')
    (hf : templFreeB n = true) (s : String) : litReadyG env' s = litReadyG env s := by
  refine litReadyG_congr (fun c hcf => ?_) s
  have hcn : c ≠ n := fun he => by rw [he, hf] at hcf; cases hcf
  unfold VEnv.addConst at hadd
  split at hadd
  · cases hadd
  · cases hadd; exact if_neg (Ne.symm hcn)

theorem litsNew_nil_of_ready {E : List KDecl} {d : Declaration} {envA envB : VEnv}
    (h : ∀ s, litReadyG envB s = litReadyG envA s) : litsNew E d envA envB = [] := by
  unfold litsNew
  simp only [h, Bool.and_not_self]
  exact List.filter_eq_nil_iff.mpr (fun _ _ => by simp)

theorem litsPre_of_nil {E : List KDecl} {d : Declaration} {env : VEnv} (hl : declLits d = []) :
    LitsPre E d env env :=
  ⟨env, hl ▸ .nil, by rw [litsNew_nil_of_ready (fun _ => rfl)]; exact .nil⟩

/-! ## The steps -/

theorem addConst_const {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env')
    (c : Name) : env'.constants c = if n = c then some ci else env.constants c := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · cases h; rfl

theorem addConst_defeqs {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env') :
    env'.defeqs = env.defeqs := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  · cases h; rfl

/-! A name whose row is not at `k` reads the same at `k + 1` as at `k`. -/

theorem lookT_succ {T : Tab} {k : Nat} {c : Name} (h : ∀ r, T.find c = some r → r.pos ≠ k) :
    T.lookT (k + 1) c = T.lookT k c := by
  unfold Tab.lookT
  cases hf : T.find c with
  | none => rfl
  | some r =>
    have := h r hf
    by_cases hlt : r.pos < k
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬ r.pos < k + 1 := by omega
      simp [hlt, this]

theorem declT_succ {T : Tab} {k : Nat} {c : Name} (h : ∀ r, T.find c = some r → r.pos ≠ k) :
    T.declT (k + 1) c = T.declT k c := by
  unfold Tab.declT
  cases hf : T.find c with
  | none => rfl
  | some r =>
    have := h r hf
    have : (r.pos < k + 1) ↔ r.pos < k := by omega
    simp [this]

theorem constT_succ {T : Tab} {base : VEnv} {k : Nat} {c : Name} (h : ∀ r, T.find c = some r → r.pos ≠ k) :
    T.constT base (k + 1) c = T.constT base k c := by
  unfold Tab.constT
  cases hf : T.find c with
  | none => rfl
  | some r =>
    have := h r hf
    have : (r.pos < k + 1) ↔ r.pos < k := by omega
    simp [this]

/-- Entry `k` of `E` is `e`: the prefix grows by it. -/
theorem take_succ_of {E : List KDecl} {k : Nat} {e : KDecl} (hk : E[k]? = some e) :
    E.take (k + 1) = E.take k ++ [e] := by
  rw [List.take_add_one, hk]; rfl

/-! ## One entry further, for any entry: the invariant from the entry's rows

`N` is the set of names whose rows sit at position `k`; every other name reads at `k + 1` what it read at `k`. -/

theorem tinv_succ {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {e : KDecl} (hk : E[k]? = some e)
    (N : Name → Prop) (hN : ∀ c r, T.find c = some r → r.pos = k → N c)
    {env env' : VEnv} {rec rec' : List RBlock} (hT : TInv T base E k env rec)
    (hlookN : ∀ c, N c → defValOf (E.take k ++ [e]) c = T.lookT (k + 1) c)
    (hlook : ∀ c, ¬ N c → defValOf (E.take k ++ [e]) c = defValOf (E.take k) c)
    (hdeclN : ∀ c, N c → declaredK (E.take k ++ [e]) c = T.declT (k + 1) c)
    (hdecl : ∀ c, ¬ N c → declaredK (E.take k ++ [e]) c = declaredK (E.take k) c)
    (hcN : ∀ c, N c → env'.constants c = T.constT base (k + 1) c)
    (hc : ∀ c, ¬ N c → env'.constants c = env.constants c)
    (hdq : ∀ d, env'.defeqs d ↔ env.defeqs d ∨ d ∈ T.ldqAt k ∨ d ∈ T.dqAt k)
    (hind : indSub (E.take k ++ [e]) = T.indOf (k + 1)) (hrec : rec' = T.recOf (k + 1)) :
    TInv T base E (k + 1) env' rec' := by
  have htk := take_succ_of hk
  have hne : ∀ c, ¬ N c → ∀ r, T.find c = some r → r.pos ≠ k := fun c hc r hf hp => hc (hN c r hf hp)
  refine ⟨fun c => ?_, fun c => ?_, venv_ext (fun c => ?_) (fun d => ?_), by rw [htk]; exact hind, hrec⟩
  · rw [htk]
    by_cases h : N c
    · exact hlookN c h
    · rw [hlook c h, hT.look c, lookT_succ (hne c h)]
  · rw [htk]
    by_cases h : N c
    · exact hdeclN c h
    · rw [hdecl c h, hT.decl c, declT_succ (hne c h)]
  · show env'.constants c = T.constT base (k + 1) c
    by_cases h : N c
    · exact hcN c h
    · rw [hc c h, hT.consts c, constT_succ (hne c h)]
  · show env'.defeqs d ↔ base.defeqs d ∨ T.dqBelow (k + 1) d
    rw [hdq, hT.env, dqBelow_succ]
    show (base.defeqs d ∨ T.dqBelow k d) ∨ _ ↔ _
    simp only [or_assoc]

theorem lookT_at {T : Tab} {k : Nat} {c : Name} {r : Row} (hf : T.find c = some r) (hp : r.pos = k) :
    T.lookT (k + 1) c = r.dval ∧ T.lookT k c = none := by
  simp [Tab.lookT, hf, hp]

theorem declT_at {T : Tab} {k : Nat} {c : Name} {r : Row} (hf : T.find c = some r) (hp : r.pos = k) :
    T.declT (k + 1) c = r.decl ∧ T.declT k c = false := by
  simp [Tab.declT, hf, hp]

theorem constT_at {T : Tab} {base : VEnv} {k : Nat} {c : Name} {r : Row} (hf : T.find c = some r)
    (hp : r.pos = k) : T.constT base (k + 1) c = r.const ∧ T.constT base k c = base.constants c := by
  simp [Tab.constT, hf, hp]

/-! ## Literals once the template is in -/

/-- Every name a literal's expansion `strC s` reads (`mem_strCNames`). -/
def templAll : List Name := [``String.ofList, ``List.nil, ``Char, ``List.cons] ++ charNames true ++ charNames false

theorem templAll_pinned : templAll.all (fun c => c == ``Eq.refl || (natCoreConsts.map (·.1)).contains c ||
    (templConsts.map (·.1)).contains c) = true := by decide

theorem templCore_isSome {env : VEnv} (hT : TemplCore env) {c : Name} (hc : c ∈ templAll) :
    (env.constants c).isSome = true := by
  have h := List.all_eq_true.mp templAll_pinned c hc
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · subst h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      (show (Soulgem.Core.coreEnv.constants ``Eq.refl).isSome = true by decide)
    rw [hT.1.1 hx]; rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    rw [hT.2.1.1 p hp]; rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    rw [hT.2.2.1 p hp]; rfl

theorem strCNames_sub {s : String} {c : Name} (hc : c ∈ strCNames s) : c ∈ templAll := by
  have hA : ∀ x, x ∈ [``String.ofList, ``List.nil, ``Char, ``List.cons] → x ∈ templAll :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  rcases (mem_strCNames s c).mp hc with h | ⟨x, -, hx⟩
  · apply hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]
  · rcases List.mem_cons.mp hx with h | h
    · apply hA; simp [h]
    · cases hlo : isLo x <;> rw [hlo] at h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ (List.mem_append_right _ h)

/-- Under the template a literal is ready exactly when its constant is in. -/
theorem litReady_templ {env : VEnv} (hT : TemplCore env) (s : String) :
    litReady env s = (env.constants (litName s)).isSome := by
  rw [litReady_eq_fast]; unfold litReadyFast
  rw [List.all_eq_true.mpr fun c hc => templCore_isSome hT (strCNames_sub hc), Bool.and_true]

theorem TemplCore.mono {env env' : VEnv} (h : TemplCore env) (hle : env ≤ env') : TemplCore env' :=
  ⟨h.1.trans hle, ⟨fun p hp => hle.1 (h.2.1.1 p hp), fun p hp => hle.2 (h.2.1.2 p hp)⟩,
    fun p hp => hle.1 (h.2.2.1 p hp), fun p hp => hle.2 (h.2.2.2 p hp)⟩

/-- Under the template a step's literals are introduced under `_lit`: each absent one gets its constant. -/
theorem litsIntroP_templ : ∀ (ss : List String) {env : VEnv}, TemplCore env →
    ∃ envI, LitsIntroP env ss envI ∧ env ≤ envI ∧ envI.defeqs = env.defeqs ∧
      (∀ c, (∀ s ∈ ss, c ≠ litName s) → envI.constants c = env.constants c) ∧
      ∀ s ∈ ss, env.constants (litName s) = none → envI.constants (litName s) = some ⟨0, strTy⟩
  | [], env, _ => ⟨env, .nil, .rfl, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | s :: ss, env, hT => by
    cases hs : env.constants (litName s) with
    | some x =>
      obtain ⟨envI, hI, hle, hd, hc, hn⟩ := litsIntroP_templ ss hT
      refine ⟨envI, .old (by rw [hs]; rfl) hI, hle, hd,
        fun c hc' => hc c fun s' hs' => hc' s' (List.mem_cons_of_mem _ hs'), ?_⟩
      intro s' hs' hnone
      rcases List.mem_cons.mp hs' with rfl | hs'
      · rw [hs] at hnone; cases hnone
      · exact hn s' hs' hnone
    | none =>
      have hs' : env.constants (litVal s).name = none := hs
      obtain ⟨env₁, hadd⟩ : ∃ env₁, env.addConst (litVal s).name (litVal s).toVConstant = some env₁ :=
        ⟨_, by unfold VEnv.addConst; rw [hs']⟩
      have hle₁ := VEnv.addConst_le hadd
      have hc₁ := addConst_const hadd
      obtain ⟨envI, hI, hle, hd, hc, hn⟩ := litsIntroP_templ ss (TemplCore.mono hT hle₁)
      have hin : env₁.constants (litName s) = some ⟨0, strTy⟩ := by rw [hc₁]; exact if_pos rfl
      refine ⟨envI, .new hs (litVal_typed_of_templ hT.core0 s) hadd hI, hle₁.trans hle,
        by rw [hd, addConst_defeqs hadd], ?_, ?_⟩
      · intro c hc'
        rw [hc c fun s' hs' => hc' s' (List.mem_cons_of_mem _ hs'), hc₁, if_neg]
        exact fun h => hc' s (List.mem_cons_self ..) h.symm
      · intro s' hs' hnone
        by_cases he : s' = s
        · subst he; exact hle.1 hin
        · rcases List.mem_cons.mp hs' with h | hs'
          · exact absurd h he
          · have hne : (litVal s).name ≠ litName s' := fun h => he (Name.str.inj h).2.symm
            exact hn s' hs' (by rw [hc₁, if_neg hne]; exact hnone)

/-- Under the template any list of present literals is equated with its expansions. -/
theorem litsEqP_templ : ∀ (L : List String) {env : VEnv}, TemplCore env →
    (∀ s ∈ L, env.constants (litName s) = some ⟨0, strTy⟩) →
    ∃ env', LitsEqP env L env' ∧ env'.constants = env.constants ∧ env ≤ env' ∧ (∀ s ∈ L, env'.defeqs (litRule s)) ∧
      ∀ dd, env'.defeqs dd ↔ env.defeqs dd ∨ ∃ s ∈ L, dd = litRule s
  | [], env, _, _ => ⟨env, .nil, rfl, .rfl, (fun _ h => nomatch h), fun dd => by simp⟩
  | s :: L, env, hT, hc => by
    obtain ⟨env', h, hcon, hle, hd, hex⟩ := litsEqP_templ L (env := env.addDefEq (litRule s)) (TemplCore.mono hT VEnv.addDefEq_le)
      (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs'))
    refine ⟨env', .cons (hc s (List.mem_cons_self ..)) (strC_defeq_templ hT s) h, hcon,
      VEnv.addDefEq_le.trans hle, ?_, fun dd => ?_⟩
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hle.2 (Or.inl rfl)
      · exact hd s' hs'
    · rw [hex dd]
      show ((dd = litRule s ∨ env.defeqs dd) ∨ ∃ s' ∈ L, dd = litRule s') ↔
        env.defeqs dd ∨ ∃ s' ∈ s :: L, dd = litRule s'
      constructor
      · rintro ((h | h) | ⟨s', hs', h⟩)
        · exact Or.inr ⟨s, List.mem_cons_self .., h⟩
        · exact Or.inl h
        · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', h⟩
      · rintro (hh | ⟨s', hs', hh⟩)
        · exact Or.inl (Or.inr hh)
        · rcases List.mem_cons.mp hs' with rfl | hs'
          · exact Or.inl (Or.inl hh)
          · exact Or.inr ⟨s', hs', hh⟩

/-- A step's literal work under the template: `LitsPre` from `env` to `envL`, which adds exactly the step's absent
literals, each with its equation. -/
theorem litsPre_templ {E : List KDecl} {d : Declaration} {env : VEnv} (hT : TemplCore env) (hI : LitInvK env) :
    ∃ envL, LitsPre E d env envL ∧ env ≤ envL ∧
      (∀ c, (∀ s ∈ declLits d, c ≠ litName s) → envL.constants c = env.constants c) ∧
      (∀ s ∈ declLits d, env.constants (litName s) = none →
        envL.constants (litName s) = some ⟨0, strTy⟩ ∧ envL.defeqs (litRule s)) ∧
      ∀ dd, envL.defeqs dd ↔ env.defeqs dd ∨ ∃ s ∈ declLits d, env.constants (litName s) = none ∧ dd = litRule s := by
  obtain ⟨envI, hIn, hle, hdI, hc, hn⟩ := litsIntroP_templ (declLits d) hT
  have hTI := TemplCore.mono hT hle
  have hII := (litsIntroP_litInv hIn hI).1
  obtain ⟨envL, hEq, hcon, hle', hdq, hex⟩ := litsEqP_templ (litsNewP E d env envI) hTI (by
    intro s hs
    have hr := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    rw [litReady_templ hTI] at hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr.1
    rw [hx, hII.ty s x hx])
  obtain ⟨hP, -⟩ := LitsPreP.toLitsPre hI.nnr ⟨envI, hIn, hEq⟩
  have hmemL : ∀ s, s ∈ litsNewP E d env envI ↔ s ∈ declLits d ∧ env.constants (litName s) = none := by
    intro s
    constructor
    · intro hs
      have hr := (List.mem_filter.mp hs).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
      rw [litReady_templ hTI, litReady_templ hT] at hr
      have hnone : env.constants (litName s) = none := by
        cases h : env.constants (litName s) with
        | none => rfl
        | some x => rw [h] at hr; exact absurd hr.2 (by simp)
      refine ⟨?_, hnone⟩
      refine Classical.byContradiction fun hns => ?_
      have heq := hc (litName s) fun s' hs' h => hns ((Name.str.inj h).2 ▸ hs')
      rw [heq, hnone] at hr; exact absurd hr.1 (by simp)
    · rintro ⟨hs, hnone⟩
      unfold litsNewP
      refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_append_right _ hs), ?_⟩
      rw [litReady_templ hTI, litReady_templ hT, hn s hs hnone, hnone]; rfl
  refine ⟨envL, hP, hle.trans hle', fun c hc' => by rw [hcon]; exact hc c hc',
    fun s hs hnone => ⟨by rw [hcon]; exact hn s hs hnone, hdq s ((hmemL s).2 ⟨hs, hnone⟩)⟩, fun dd => ?_⟩
  rw [hex dd, hdI]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, ((hmemL s).1 hs).1, ((hmemL s).1 hs).2, rfl⟩
  · rintro (h | ⟨s, hs, hnone, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, (hmemL s).2 ⟨hs, hnone⟩, rfl⟩

/-! ## The definition, theorem and opaque steps -/

/-- What such a step adds after its constant: its unfolding equation, or nothing. -/
def addDq (env : VEnv) : Option VDefEq → VEnv
  | none => env
  | some d => env.addDefEq d

theorem addDq_defeqs (env : VEnv) (dq : Option VDefEq) (dd : VDefEq) :
    (addDq env dq).defeqs dd ↔ dd ∈ dq.toList ∨ env.defeqs dd := by
  cases dq <;> simp [addDq, VEnv.addDefEq]

theorem addDq_constants (env : VEnv) (dq : Option VDefEq) : (addDq env dq).constants = env.constants := by
  cases dq <;> rfl

theorem le_addDq (env : VEnv) (dq : Option VDefEq) : env ≤ addDq env dq := by
  cases dq
  · exact .rfl
  · exact VEnv.addDefEq_le

theorem litReadyG_addDq (env : VEnv) (dq : Option VDefEq) (s : String) :
    litReadyG (addDq env dq) s = litReadyG env s := by
  cases dq <;> rfl

theorem LitInvK.addDq {env : VEnv} (h : LitInvK env) (dq : Option VDefEq) : LitInvK (addDq env dq) := by
  cases dq
  · exact h
  · exact h.addDefEq _

/-- An `AdmitsK` step of kind defn, thm or opaq for `d`, its kind's own premise applied. -/
def ValStepK (base : VEnv) (E : List KDecl) (d : Declaration) (n : Name) (lps : List Name) (ty val : Expr)
    (ci : VDefVal) (dq : Option VDefEq) : Prop :=
  ∀ {envP env env' envQ : VEnv} {rec : List RBlock}, AdmitsK base E envP rec →
    DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec n lps ty val ci → DefWF env ci →
    env.addConst ci.name ci.toVConstant = some env' → stagesK E d = true → LitsPre E d envP env →
    IsLitNameG n = false → LitsEq (addDq env' dq) (litsNew E d env (addDq env' dq)) envQ →
    AdmitsK base (E ++ [⟨d, []⟩]) envQ rec

theorem valStepK_defn {base : VEnv} {E : List KDecl} {dv : DefinitionVal} {ci : VDefVal}
    (hs : dv.safety = .safe) :
    ValStepK base E (.defnDecl dv) dv.name dv.levelParams dv.type dv.value ci (some ci.toDefEq) :=
  fun hA himg hwf hadd hst hP hn hQ => AdmitsK.defn hA hs himg hwf hadd hst hP hn hQ

theorem valStepK_thm {base : VEnv} {E : List KDecl} {tv : TheoremVal} {ci : VDefVal} :
    ValStepK base E (.thmDecl tv) tv.name tv.levelParams tv.type tv.value ci (some ci.toDefEq) :=
  fun hA himg hwf hadd hst hP hn hQ => AdmitsK.thm hA himg hwf hadd hst hP hn hQ

theorem valStepK_opaq {base : VEnv} {E : List KDecl} {ov : OpaqueVal} {ci : VDefVal}
    (hu : ov.isUnsafe = false) :
    ValStepK base E (.opaqueDecl ov) ov.name ov.levelParams ov.type ov.value ci none :=
  fun hA himg hwf hadd hst hP hn hQ => AdmitsK.opaq hA hu himg hwf hadd hst hP hn hQ

/-- A one-name entry other than a definition or theorem leaves `defValOf` as it was at other names. -/
theorem defValOf_append_ne {E : List KDecl} {d : Declaration} {n c : Name}
    (hdn : declNamesK ⟨d, []⟩ = [n]) (hc : n ≠ c) : defValOf (E ++ [⟨d, []⟩]) c = defValOf E c := by
  rw [defValOf_append]
  cases d <;> simp_all [declNamesK]

/-- The state carried along the log: the table invariant; below the first literal entry `kL` no literal; from `kL` on
the template's pins (TemplCore). -/
structure TI (T : Tab) (base : VEnv) (E : List KDecl) (kL k : Nat) (env : VEnv) (rec : List RBlock) : Prop where
  tinv : TInv T base E k env rec
  nolit : k ≤ kL → ((E.take k).map KDecl.decl).flatMap declLits = []
  templ : kL ≤ k → TemplCore env

theorem ti_zero {T : Tab} {base : VEnv} {E : List KDecl} {kL : Nat} (hkL : 0 < kL)
    (hi : T.indOf 0 = []) (hr : T.recOf 0 = []) : TI T base E kL 0 base [] :=
  ⟨tinv_zero hi hr, fun _ => by simp, fun h => absurd h (by omega)⟩

/-- The template's pins read at the table make `TemplCore` of the prefix's environment. -/
theorem templCore_of_tinv {T : Tab} {base : VEnv} {E : List KDecl} {k : Nat} {env : VEnv} {rec : List RBlock}
    (h : TInv T base E k env rec) (hA : AdmitsK base (E.take k) env rec) (hcore : Soulgem.Core.coreEnv ≤ base)
    (hc : (natCoreConsts ++ templConsts).all (Soulgem.SpecK.constB (T.envT base k)) = true)
    (hd : ∀ p ∈ natCoreDefs ++ templDefs, (T.envT base k).defeqs p.2) : TemplCore env := by
  have hle := envT_le h
  have hc' : ∀ p ∈ natCoreConsts ++ templConsts, env.constants p.1 = some p.2 :=
    fun p hp => hle.1 (Soulgem.SpecK.constB_sound (List.all_eq_true.mp hc p hp))
  exact ⟨hcore.trans hA.le_base,
    ⟨fun p hp => hc' p (List.mem_append_left _ hp), fun p hp => hle.2 (hd p (List.mem_append_left _ hp))⟩,
    fun p hp => hc' p (List.mem_append_right _ hp), fun p hp => hle.2 (hd p (List.mem_append_right _ hp))⟩

/-- The literal phase of a step at `k`, read at the table: `LitsPre` over the entry's literals reaches exactly
`T.envL base k`, the prefix's environment plus the literal rows at `k` and their equations (`T.ldqAt k`). Below `kL`
the entry has no literal; from `kL` on `TemplCore` makes every literal ready under `_lit`. Shared by `tab_val` and
`tab_plain`. -/
theorem lit_phase {T : Tab} {base : VEnv} {E : List KDecl} {kL k : Nat} {env : VEnv} {rec : List RBlock}
    {d : Declaration} (hTI : TI T base E kL k env rec) (hI : LitInvK env)
    (hlit : k < kL ∧ declLits d = [] ∨ kL ≤ k)
    (hlitrow : ∀ c rc, T.find c = some rc → rc.pos = k → IsLitNameG c = true → ∃ s ∈ declLits d, c = litName s)
    (hrows : ∀ s ∈ declLits d, ∃ rs, T.find (litName s) = some rs ∧ rs.const = some ⟨0, strTy⟩ ∧
      rs.dval = none ∧ rs.decl = false ∧
      (rs.pos < k ∨ rs.pos = k ∧ base.constants (litName s) = none))
    (hldq : T.ldqAt k = (declLits d).filterMap (T.newLit k)) :
    LitsPre (E.take k) d env (T.envL base k) ∧ env ≤ T.envL base k ∧
      ∀ c, (∀ s ∈ declLits d, c ≠ litName s) → (T.envL base k).constants c = env.constants c := by
  have hT := hTI.tinv
  obtain ⟨envL, hP, hleL, hcL, hnL, hdL⟩ : ∃ envL, LitsPre (E.take k) d env envL ∧ env ≤ envL ∧
      (∀ c, (∀ s ∈ declLits d, c ≠ litName s) → envL.constants c = env.constants c) ∧
      (∀ s ∈ declLits d, env.constants (litName s) = none →
        envL.constants (litName s) = some ⟨0, strTy⟩ ∧ envL.defeqs (litRule s)) ∧
      ∀ dd, envL.defeqs dd ↔ env.defeqs dd ∨
        ∃ s ∈ declLits d, env.constants (litName s) = none ∧ dd = litRule s := by
    rcases hlit with ⟨-, hl⟩ | hkL
    · exact ⟨env, litsPre_of_nil (E := E.take k) hl, .rfl, fun _ _ => rfl, fun s hs => by simp [hl] at hs,
        fun dd => by simp [hl]⟩
    · exact litsPre_templ (hTI.templ hkL) hI
  -- the entry's literals: absent from `env` exactly when their row is at `k`
  have hold : ∀ s ∈ declLits d, ∀ rs, T.find (litName s) = some rs → rs.pos < k →
      env.constants (litName s) = rs.const := by
    intro s _ rs hf hp; rw [hT.consts]; simp [Tab.constT, hf, hp]
  have hnew : ∀ s ∈ declLits d, ∀ rs, T.find (litName s) = some rs → rs.pos = k →
      env.constants (litName s) = none := by
    intro s hs rs hf hp
    obtain ⟨rs', hf', -, -, -, hp'⟩ := hrows s hs
    rw [hf] at hf'; cases hf'
    have hb : base.constants (litName s) = none := hp'.elim (fun h => absurd h (by omega)) And.right
    rw [hT.consts]; simp [Tab.constT, hf, hp, hb]
  have hLc : ∀ c, envL.constants c = T.constL base k c := by
    intro c
    by_cases hc : ∃ s ∈ declLits d, c = litName s
    · obtain ⟨s, hs, rfl⟩ := hc
      obtain ⟨rs, hf, hcst, -, -, hp⟩ := hrows s hs
      rcases hp with hp | ⟨hp, -⟩
      · rw [hleL.1 ((hold s hs rs hf hp).trans hcst)]; simp [Tab.constL, hf, hp, hcst]
      · rw [(hnL s hs (hnew s hs rs hf hp)).1]; simp [Tab.constL, hf, hp, hcst, isLitNameG_litName]
    · rw [hcL c (fun s hs h => hc ⟨s, hs, h⟩), hT.consts c]
      unfold Tab.constT Tab.constL
      cases hf : T.find c with
      | none => rfl
      | some rc =>
        by_cases hlt : rc.pos < k
        · simp [hlt]
        · have hno : ¬ (rc.pos = k ∧ IsLitNameG c = true) := by
            rintro ⟨hp, hl⟩
            obtain ⟨s, hs, rfl⟩ := hlitrow c rc hf hp hl
            exact hc ⟨s, hs, rfl⟩
          simp [hlt, hno]
  have hiff : ∀ s ∈ declLits d,
      (env.constants (litName s) = none ↔ ∃ rs, T.find (litName s) = some rs ∧ rs.pos = k) := by
    intro s hs
    obtain ⟨rs, hf, hcst, -, -, hp⟩ := hrows s hs
    constructor
    · intro hnone
      rcases hp with hp | ⟨hp, -⟩
      · rw [hold s hs rs hf hp, hcst] at hnone; cases hnone
      · exact ⟨rs, hf, hp⟩
    · rintro ⟨rs', hf', hp'⟩
      exact hnew s hs rs' hf' hp'
  have hEq : envL = T.envL base k := by
    refine venv_ext hLc fun dd => ?_
    rw [hdL, hT.env]
    show (base.defeqs dd ∨ T.dqBelow k dd) ∨ _ ↔ base.defeqs dd ∨ T.dqBelow k dd ∨ dd ∈ T.ldqAt k
    rw [hldq, mem_filterMap_newLit, ← hT.env]
    constructor
    · rintro ((h | h) | ⟨s, hs, hnone, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨s, hs, (hiff s hs).1 hnone, rfl⟩)
    · rintro (h | h | ⟨s, hs, hrw, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨s, hs, (hiff s hs).2 hrw, rfl⟩
  subst hEq
  exact ⟨hP, hleL, hcL⟩

/-- A definition, theorem or opaque entry at position `k`, from its row, its literals' rows and its certificate at
the table (`T.envL base k`: the prefix's constants and the entry's own literals). Below `kL` the entry has no
literal; from `kL` on its name is template-free and its literals come under `_lit`. -/
theorem tab_val {T : Tab} {base : VEnv} {E : List KDecl} {kL k : Nat} (hS : TabSound T)
    {d : Declaration} {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal} {dq : Option VDefEq} {r : Row}
    (hstep : ValStepK base (E.take k) d n lps ty val ci dq)
    (hk : E[k]? = some ⟨d, []⟩) (hdn : declNamesK ⟨d, []⟩ = [n]) (hname : ci.name = n)
    (hiq : isIndQ d = false) (hnames : ∀ c ∈ T.namesAt k, c = n ∨ ∃ s ∈ declLits d, c = litName s)
    (hlookn : defValOf (E.take k ++ [⟨d, []⟩]) n = r.dval ∨
      (r.dval = none ∧ defValOf (E.take k ++ [⟨d, []⟩]) n = defValOf (E.take k) n))
    (hrow : T.find n = some r) (hpos : r.pos = k) (hdecl : r.decl = true)
    (hconst : r.const = some ci.toVConstant) (hbase : base.constants n = none)
    (hio : T.indOf (k + 1) = T.indOf k) (hrec : T.recOf (k + 1) = T.recOf k)
    (hdqk : T.dqAt k = dq.toList) (hldq : T.ldqAt k = (declLits d).filterMap (T.newLit k))
    (hnG : IsLitNameG n = false) (hv : isLitVB n = false)
    (hlit : k < kL ∧ declLits d = [] ∨ kL ≤ k ∧ templFreeB n = true)
    (hrows : ∀ s ∈ declLits d, ∃ rs, T.find (litName s) = some rs ∧ rs.const = some ⟨0, strTy⟩ ∧
      rs.dval = none ∧ rs.decl = false ∧
      (rs.pos < k ∨ rs.pos = k ∧ base.constants (litName s) = none))
    (hTk : k + 1 = kL → Soulgem.Core.coreEnv ≤ base ∧ (natCoreConsts ++ templConsts).all (Soulgem.SpecK.constB (T.envT base (k + 1))) = true ∧
      ∀ p ∈ natCoreDefs ++ templDefs, (T.envT base (k + 1)).defeqs p.2)
    (himg : DefImage (T.lookT k) (T.kvOf base k) (T.envL base k) (T.recOf k) n lps ty val ci)
    (hwf : DefWF (T.envL base k) ci) (hst : stagesKP (T.declT k) d = true) :
    PK (TI T base E kL) base E k → PK (TI T base E kL) base E (k + 1) := by
  rintro ⟨env, rec, hA, hI, hTI⟩
  have hT := hTI.tinv
  have htk := take_succ_of hk
  have hatk : ∀ c rc, T.find c = some rc → rc.pos = k → c ∈ T.namesAt k := fun c rc hf hp => hp ▸ hS c rc hf
  have hnl : ∀ s, n ≠ litName s := fun s h => by rw [h, isLitNameG_litName] at hnG; cases hnG
  -- the literal phase
  have hlitrow : ∀ c rc, T.find c = some rc → rc.pos = k → IsLitNameG c = true →
      ∃ s ∈ declLits d, c = litName s := by
    intro c rc hf hp hl
    rcases hnames c (hatk c rc hf hp) with rfl | h
    · rw [hnG] at hl; cases hl
    · exact h
  obtain ⟨hP, hleL, hcL⟩ := lit_phase hTI hI (hlit.imp id And.left) hlitrow hrows hldq
  have hold : ∀ s ∈ declLits d, ∀ rs, T.find (litName s) = some rs → rs.pos < k →
      env.constants (litName s) = rs.const := by
    intro s _ rs hf hp; rw [hT.consts]; simp [Tab.constT, hf, hp]
  -- the constant and its equation
  have hfresh : (T.envL base k).constants ci.name = none := by
    rw [hname, hcL n (fun s _ => hnl s), hT.consts]; unfold Tab.constT; rw [hrow]; simp [hpos, hbase]
  obtain ⟨env', hadd⟩ : ∃ env', (T.envL base k).addConst ci.name ci.toVConstant = some env' :=
    ⟨_, by unfold VEnv.addConst; rw [hfresh]⟩
  have hnil : litsNew (E.take k) d (T.envL base k) (addDq env' dq) = [] := by
    rcases hlit with ⟨hkL, hl⟩ | ⟨-, hfree⟩
    · unfold litsNew; rw [hTI.nolit (Nat.le_of_lt hkL), hl]; rfl
    · exact litsNew_nil_of_ready fun s =>
        (litReadyG_addDq env' dq s).trans (litReadyG_addConst hadd (hname ▸ hfree) s)
  have hQ : LitsEq (addDq env' dq) (litsNew (E.take k) d (T.envL base k) (addDq env' dq)) (addDq env' dq) := by
    rw [hnil]; exact .nil
  have hA' : AdmitsK base (E.take k ++ [⟨d, []⟩]) (addDq env' dq) rec :=
    hstep hA (defImage_of_tinv hT (fun _ => rfl) .rfl himg) hwf hadd (stagesK_of_tinv hT hst) hP
      hnG hQ
  have hTW : declLits d = [] ∨ ∀ s, DefWF env (litVal s) := by
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact Or.inl hl
    · exact Or.inr (litVal_typed_of_templ (hTI.templ hkL).core0)
  have hI' : LitInvK (addDq env' dq) :=
    ((hI.litsPre hP hTW).1.addConst hadd ⟨hname ▸ hnG, hname ▸ hv⟩).addDq dq
  have hle'' : (T.envL base k) ≤ addDq env' dq := (VEnv.addConst_le hadd).trans (le_addDq env' dq)
  have hcon : ∀ c, (addDq env' dq).constants c = if n = c then some ci.toVConstant else (T.envL base k).constants c := by
    intro c; rw [addDq_constants, addConst_const hadd c, hname]
  -- the invariant one entry further
  have hT' : TInv T base E (k + 1) (addDq env' dq) rec := by
    refine tinv_succ hk (fun c => ∃ rc, T.find c = some rc ∧ rc.pos = k) (fun c rc hf hp => ⟨rc, hf, hp⟩) hT
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [indSub_append, indSub_single_not hiq, List.append_nil, hT.ind, hio]) (hT.recEq.trans hrec.symm)
    · rintro c ⟨rc, hf, hp⟩
      rw [(lookT_at hf hp).1]
      rcases hnames c (hatk c rc hf hp) with rfl | ⟨s, hs, rfl⟩
      · rw [hrow] at hf; cases hf
        rcases hlookn with h | ⟨h1, h2⟩
        · exact h
        · rw [h2, hT.look, (lookT_at hrow hpos).2, h1]
      · obtain ⟨rs, hf', -, hdv, -, -⟩ := hrows s hs
        rw [hf] at hf'; cases hf'
        rw [defValOf_append_ne hdn (hnl s), hT.look, (lookT_at hf hp).2, hdv]
    · rintro c hc
      exact defValOf_append_ne hdn fun h => hc ⟨r, h ▸ hrow, hpos⟩
    · rintro c ⟨rc, hf, hp⟩
      rw [(declT_at hf hp).1]
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hdn]
      have h1 := hT.decl c
      simp only [declaredK] at h1
      rw [h1, (declT_at hf hp).2]
      rcases hnames c (hatk c rc hf hp) with rfl | ⟨s, hs, rfl⟩
      · rw [hrow] at hf; cases hf; simp [hdecl]
      · obtain ⟨rs, hf', -, -, hdc, -⟩ := hrows s hs
        rw [hf] at hf'; cases hf'
        simp [hdc, Ne.symm (hnl s)]
    · rintro c hc
      have hcn : n ≠ c := fun h => hc ⟨r, h ▸ hrow, hpos⟩
      simp only [declaredK, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hdn]
      simp [Ne.symm hcn]
    · rintro c ⟨rc, hf, hp⟩
      rw [hcon, (constT_at hf hp).1]
      rcases hnames c (hatk c rc hf hp) with rfl | ⟨s, hs, rfl⟩
      · rw [hrow] at hf; cases hf; simp [hconst]
      · rw [if_neg (hnl s)]
        simp [Tab.envL, Tab.constL, hf, hp, isLitNameG_litName]
    · rintro c hc
      have hcn : n ≠ c := fun h => hc ⟨r, h ▸ hrow, hpos⟩
      rw [hcon, if_neg hcn]
      by_cases hl : ∃ s ∈ declLits d, c = litName s
      · obtain ⟨s, hs, rfl⟩ := hl
        obtain ⟨rs, hf, hcst, -, -, hp⟩ := hrows s hs
        rcases hp with hp | ⟨hp, -⟩
        · have he := (hold s hs rs hf hp).trans hcst
          rw [hleL.1 he, he]
        · exact absurd ⟨rs, hf, hp⟩ hc
      · exact hcL c fun s hs h => hl ⟨s, hs, h⟩
    · intro dd
      rw [addDq_defeqs, addConst_defeqs hadd, hdqk, hT.env]
      simp only [Tab.envL, Tab.envT, or_assoc]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
  refine ⟨_, rec, htk ▸ hA', hI', hT', fun hk1 => ?_, fun hk1 => ?_⟩
  · rw [htk, List.map_append, List.flatMap_append, hTI.nolit (by omega)]
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · simp [hl]
    · omega
  · by_cases hkk : kL ≤ k
    · exact TemplCore.mono (hTI.templ hkk) (hleL.trans hle'')
    · obtain ⟨hcore, hc, hd⟩ := hTk (by omega)
      exact templCore_of_tinv hT' (htk ▸ hA') hcore hc hd

/-! ## Not vacuous: a one-entry log through `tab_val`

`foo : Type := Prop` over the empty core, with a one-row table and no literal (`kL` past the log). The base case, the
table's soundness, the step's row facts and its certificate are decided or built here, so `TI`, `tab_val` and
`acceptsK_of_steps` meet on a real log. -/

def exDv : DefinitionVal :=
  { name := `foo, levelParams := [], type := .sort (.succ .zero), value := .sort .zero, hints := .opaque,
    safety := .safe }

def exCi : VDefVal := { name := `foo, uvars := 0, type := .sort (.succ .zero), value := .sort .zero }

def exRow : Row := ⟨0, some ([], .sort .zero), true, some exCi.toVConstant⟩

def exTab : Tab where
  find c := if c = `foo then some exRow else none
  indOf _ := []
  recOf _ := []
  ldqAt _ := []
  dqAt _ := [exCi.toDefEq]
  namesAt _ := [`foo]

theorem acceptsK_tab_one : AcceptsK [⟨.defnDecl exDv, []⟩] := by
  have hS : TabSound exTab := by
    intro c r hf
    simp only [exTab] at hf
    split at hf
    · cases hf; subst_vars; simp [exTab]
    · cases hf
  refine acceptsK_of_steps (S := []) (fun _ h => nomatch h) (E := [⟨.defnDecl exDv, []⟩])
    (Inv := TI exTab (Core.coreEnvOf []) [⟨.defnDecl exDv, []⟩] 2) (ti_zero (by decide) rfl rfl) ?_
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  exact tab_val (r := exRow) hS (valStepK_defn (ci := exCi) rfl) rfl rfl rfl
    (by decide) (by simp [exTab, exDv]) (Or.inl rfl)
    (by simp [exTab, exDv]) rfl rfl rfl (by decide) rfl rfl rfl
    (by rw [show declLits (.defnDecl exDv) = [] by decide]; rfl) (by decide) (by decide)
    (Or.inl ⟨by decide, by decide⟩) (fun s hs => absurd hs (by rw [show declLits (.defnDecl exDv) = [] by decide]; simp)) (fun h => absurd h (by decide))
    ⟨rfl, rfl, .sort rfl, .sort rfl⟩ (.sortDF trivial trivial rfl) (by decide)

end Soulgem.SpecK.Transfer
