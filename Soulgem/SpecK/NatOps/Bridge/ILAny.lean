-- Placed from a generated file (sha256 95f5f7e2cdee3a4e),
-- then edited here in place for core entries (natops-wf ilcore, spec eb94354): this file is the source now, and
-- the soulgem r7 copy is history; re-placing it would drop the core-entry cases.
module

public import Soulgem.SpecK.NatOps.Bridge.ILPerm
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

@[expose] public section

/-! # IL in any order (kname r8, H2 route R1c)

`beq_pins_inOrder` (inorder.lean) carries the decided closure chain to an admitted log that lists the closure as a
sublist in GenItem's order. An export lists it in its own dependencies-first order, interleaved with other entries.
This file proves the pinned environment below the admitted one for every such order, by induction over `AdmitsK`
against the full pinned state `(X, xenv, xrec)` (linkB's run). The invariant `InvR` holds at the closure names whose
entry the log has admitted (`PrE`): the readers there equal the pinned state's, and so do the constants and the
equations each admitted entry adds. A closure entry's image is the pinned one because the readers it reads agree on
the names present on both sides, and they return terms over those names: on the chain's side by the chain's own
closedness (`CG`), on the log's side by `Fine`, a decided closedness of the pinned readers at each name over its own
entry's names and direct references (`good_and` intersects the two). The order premise is that each closure entry's
direct references are declared by earlier closure entries of the log (`OrdOK`), which an export satisfies.

A closure may hold core entries: `Eq` and `Iff` blocks and axioms such as `propext` (every well-founded NatOps
closure holds `Eq`). Their names are `base`'s, and two states that both hold the entry
agree on the readers there (`same_base`), so `InvR.corePost` keeps the invariant at their step. `Nonempty`'s names
are refused (`Fine.noNe`): its recursor's iota reads the stated declaration (`isRecK`). -/

namespace Soulgem.SpecK.Transfer

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.BlockModel

/-! ## An entry's own names, its terms, and its direct references -/

/-- The names an entry declares, read off the declaration: a constant's or an axiom's name; a block's types,
constructors and recursors (Spec's `recName`). -/
def ownN (k : KDecl) : List Name :=
  match k.decl with
  | .defnDecl v => [v.name]
  | .thmDecl v => [v.name]
  | .opaqueDecl v => [v.name]
  | .axiomDecl v => [v.name]
  | .inductDecl _ _ tys _ =>
    tys.map (·.name) ++ (tys.flatMap (·.ctors)).map (·.name) ++ tys.map (fun t => Name.str t.name "rec")
  | _ => []

/-- The kernel terms of an entry: a constant's type and value, an axiom's type, a block's types and constructor
types. -/
def termsOf (k : KDecl) : List Expr :=
  match k.decl with
  | .defnDecl v => [v.type, v.value]
  | .thmDecl v => [v.type, v.value]
  | .opaqueDecl v => [v.type, v.value]
  | .axiomDecl v => [v.type]
  | .inductDecl _ _ tys _ => tys.flatMap fun t => t.type :: t.ctors.map (·.type)
  | _ => []

/-- `e` reads `d` where `stagesK` looks: as a constant or a projection's structure (`scopeKP`). -/
def stRef (d : Name) (e : Expr) : Bool := !scopeKP (· != d) [] e

/-- `e` holds a Nat literal. -/
def natLitIn : Expr → Bool
  | .lit (.natVal _) => true
  | .app f a => natLitIn f || natLitIn a
  | .lam _ t b _ => natLitIn t || natLitIn b
  | .forallE _ t b _ => natLitIn t || natLitIn b
  | .letE _ t v b _ => natLitIn t || natLitIn v || natLitIn b
  | .mdata _ e => natLitIn e
  | .proj _ _ e => natLitIn e
  | _ => false

/-- The names a Nat literal reads (`goodF`'s `.natVal` case). -/
def natBlock : List Name := [``Nat, ``Nat.zero, ``Nat.succ]

/-- The closure names an entry's terms read, other than its own: its direct references. These are `stagesK`'s
references and, for a Nat literal, the Nat block's names. A string literal's names are not among
them, so `Fine.terms` (`fineB`) fails for a closure holding one. -/
def refsN (zNs : List Name) (k : KDecl) : List Name :=
  zNs.filter fun d => !(ownN k).contains d &&
    (termsOf k).any fun e => stRef d e || (natLitIn e && natBlock.contains d)

/-- The names `Fine` allows the readers at an entry's names to return. -/
def nbrN (zNs : List Name) (k : KDecl) (d : Name) : Prop := d ∈ ownN k ∨ d ∈ refsN zNs k

/-! ## What a step adds to an environment -/

/-- A step adds the constants `cs`, fresh before it, and the equations `ds`. -/
structure Delta (e e' : VEnv) (cs : List (Name × VConstant)) (ds : List VDefEq) : Prop where
  fresh : ∀ x ∈ cs, e.constants x.1 = none
  has : ∀ x ∈ cs, e'.constants x.1 = some x.2
  dq : ∀ d, e'.defeqs d → d ∈ ds ∨ e.defeqs d
  dq' : ∀ d ∈ ds, e'.defeqs d
  le : e ≤ e'

theorem foldl_addDefEq_cases : ∀ (dfs : List VDefEq) {e : VEnv} {d : VDefEq},
    (dfs.foldl VEnv.addDefEq e).defeqs d → d ∈ dfs ∨ e.defeqs d
  | [], _, _, h => .inr h
  | x :: dfs, _, _, h => by
    rcases foldl_addDefEq_cases dfs h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases h with rfl | h
      · exact .inl (List.mem_cons.mpr (.inl rfl))
      · exact .inr h

theorem foldl_addDefEq_le : ∀ (dfs : List VDefEq) (e : VEnv), e ≤ dfs.foldl VEnv.addDefEq e
  | [], _ => .rfl
  | _ :: dfs, _ => VEnv.addDefEq_le.trans (foldl_addDefEq_le dfs _)

theorem nodup_fst_inj {α : Type} : ∀ {cs : List (Name × α)}, (cs.map Prod.fst).Nodup → ∀ {x y : Name × α},
    x ∈ cs → y ∈ cs → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | z :: cs, hnd, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (by rw [he]; exact List.mem_map_of_mem (f := Prod.fst) h2) hnd.1
    · subst h2; exact absurd (by rw [← he]; exact List.mem_map_of_mem (f := Prod.fst) h1) hnd.1
    · exact nodup_fst_inj hnd.2 h1 h2 he

theorem addFold_has {e e' : VEnv} {cs : List (Name × VConstant)} (h : addFold e cs = some e') :
    ∀ x ∈ cs, e'.constants x.1 = some x.2 := by
  obtain ⟨hf, -, -, hnew, hnd, hpres⟩ := addFold_spec h
  intro x hx
  obtain ⟨ci, hci⟩ := hpres x hx
  rcases hnew _ _ hci with ⟨y, hy, h1, h2⟩ | hold
  · rw [hci, ← h2, nodup_fst_inj hnd hy hx h1]
  · rw [hf x hx] at hold; cases hold

theorem delta_addConst {e e₁ : VEnv} {n : Name} {ci : VConstant} (h : e.addConst n ci = some e₁)
    (ds : List VDefEq) : Delta e (ds.foldl VEnv.addDefEq e₁) [(n, ci)] ds := by
  have hdq : e₁.defeqs = e.defeqs := by
    unfold VEnv.addConst at h; split at h
    · cases h
    · cases h; rfl
  refine ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact addConst_fresh h, fun x hx => ?_,
    fun d hd => ?_, fun d hd => foldl_addDefEq_new ds hd, (VEnv.addConst_le h).trans (foldl_addDefEq_le ds _)⟩
  · rw [List.mem_singleton.mp hx, foldl_addDefEq_constants]
    unfold VEnv.addConst at h; split at h
    · cases h
    · cases h; simp
  · rcases foldl_addDefEq_cases ds hd with h | h
    · exact .inl h
    · rw [hdq] at h; exact .inr h

/-- The constants a plain block adds. -/
def blockConsts (b : SBlock) : List (Name × VConstant) := typeConsts b ++ ctorConsts b ++ recConsts b

theorem delta_plain {e e₁ : VEnv} {b : SBlock} (h : b.add e = some e₁) (tys : List InductiveType) :
    Delta e (plainEnvK tys b e₁) (blockConsts b) (iotaList b ++ plainEtas tys b) := by
  obtain ⟨e₂, e₃, e₄, h1, h2, h3, rfl⟩ := BlockModel.add_spec h
  rw [BlockModel.withTypes_eq] at h1
  have hall : addFold e (blockConsts b) = some e₄ := by
    unfold blockConsts addFold
    rw [List.foldlM_append, List.foldlM_append]
    unfold addFold at h1 h2 h3
    simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨hf, hdq, hle, -, -, -⟩ := addFold_spec hall
  have hpe : ∀ x, plainEnvK tys b (iotaFold b x) = (iotaList b ++ plainEtas tys b).foldl VEnv.addDefEq x := by
    intro x
    rw [List.foldl_append, BlockModel.iotaFold_eq]
    unfold plainEnvK plainEtas SBlock.addEta iotaList
    split <;> rfl
  rw [hpe]
  refine ⟨hf, fun x hx => by rw [foldl_addDefEq_constants]; exact addFold_has hall x hx, fun d hd => ?_,
    fun d hd => foldl_addDefEq_new _ hd, hle.trans (foldl_addDefEq_le _ _)⟩
  rcases foldl_addDefEq_cases _ hd with h | h
  · exact .inl h
  · rw [hdq] at h; exact .inr h

/-! ## The pinned state, the decided facts, and the invariant -/

/-- The closure names whose entry the log `E` has admitted. -/
def PrE (zNs : List Name) (X E : List KDecl) (c : Name) : Prop := c ∈ zNs ∧ ∃ j ∈ E, j ∈ X ∧ c ∈ ownN j

/-- The closure entries' kinds: constants, safe blocks and axioms. A core block (`Eq`, `Iff`) and an axiom
(`propext`) enter an admitted log only as core entries, which `coreLogK` asks to be fresh in the log, so each name
is declared once (`admitsK_noRep`). The quotient is refused: a repeated `.quotDecl` is admitted (`quotK`). -/
def kindOK (k : KDecl) : Bool :=
  match k.decl with
  | .defnDecl _ | .thmDecl _ | .opaqueDecl _ => k.recs.isEmpty
  | .inductDecl _ _ _ u => !u
  | .axiomDecl _ => true
  | _ => false

/-- The names of its own an entry's terms may read: a block's types. -/
def ownT (k : KDecl) : List Name :=
  match k.decl with
  | .inductDecl _ _ tys _ => tys.map (·.name)
  | _ => []

/-- `notNested`'s reader at the full pinned log, with a block's own types not yet declared. -/
def npX (X : List KDecl) (tys : List InductiveType) (c : Name) : Option Nat :=
  if c ∈ tys.map (·.name) then none else indParamsOf (X.map KDecl.decl) c

/-- What is decided of the pinned state `(X, xenv, xrec)` (section "beq" for closure(`Nat.beq`)). `fine` is the
closedness of each name's readers over its own entry's names and direct references. -/
structure Fine (base : VEnv) (zNs : List Name) (X : List KDecl) (xenv : VEnv) (xrec : List RBlock) : Prop where
  fine : ∀ j ∈ X, ∀ c ∈ ownN j, ClosedOne (nbrN zNs j) (defValOf X) (recView X xrec)
    (typeOfEnvV (recView X xrec).small xenv) (siteInfo (fun _ => true) xrec) c
  terms : ∀ j ∈ X, ∀ e ∈ termsOf j, Good (fun d => d ∈ refsN zNs j ∨ d ∈ ownT j) e
  nn : ∀ j ∈ X, ∀ lps nps tys u, j.decl = .inductDecl lps nps tys u → notNestedP (npX X tys) nps tys = true
  own : ∀ j ∈ X, ∀ c ∈ ownN j, c ∈ zNs
  cover : ∀ c ∈ zNs, ∃ j ∈ X, c ∈ ownN j
  /-- A name with core readers (`coreDep`) is owned by its core declaration, which those readers read. -/
  core : ∀ j ∈ X, ∀ c ∈ ownN j, ∀ m, coreDep c = some m → hasCoreDecl [j] m = true
  /-- No closure name is `Nonempty`'s: its recursor's iota reads the stated declaration (`isRecK`), which two logs
  may state differently, so `same_base` does not cover it. -/
  noNe : ∀ c ∈ zNs, c ∉ neNames
  pres : ∀ c ∈ zNs, xenv.constants c ≠ none
  kind : ∀ j ∈ X, kindOK j = true
  /-- `String` is not a closure name, so a term over closure names holds no string literal (`GoodL`) and the
  readers' literal roots are never read (`AgreeS`, in place of TrCN's `Agree.rootEq`). -/
  noStr : ``String ∉ zNs

/-- The order premise: a closure entry's direct references are declared by earlier closure entries of the log. -/
def OrdOK (zNs : List Name) (X E : List KDecl) : Prop :=
  ∀ E₁ j E₂, E = E₁ ++ j :: E₂ → j ∈ X → ∀ d ∈ refsN zNs j, ∃ i ∈ E₁, i ∈ X ∧ d ∈ ownN i

theorem OrdOK.init {zNs : List Name} {X E : List KDecl} {k : KDecl} (h : OrdOK zNs X (E ++ [k])) : OrdOK zNs X E :=
  fun E₁ j E₂ hE => h E₁ j (E₂ ++ [k]) (by rw [hE]; simp)

theorem PrE.mono {zNs : List Name} {X E : List KDecl} (l : List KDecl) {c : Name} (h : PrE zNs X E c) :
    PrE zNs X (E ++ l) c :=
  let ⟨hz, j, hj, hjX, hc⟩ := h
  ⟨hz, j, List.mem_append_left _ hj, hjX, hc⟩

theorem prE_snoc {zNs : List Name} {X E : List KDecl} {k : KDecl} {c : Name} (h : PrE zNs X (E ++ [k]) c) :
    PrE zNs X E c ∨ (k ∈ X ∧ c ∈ ownN k ∧ c ∈ zNs) := by
  obtain ⟨hz, j, hj, hjX, hc⟩ := h
  rcases List.mem_append.mp hj with hj | hj
  · exact .inl ⟨hz, j, hj, hjX, hc⟩
  · rw [List.mem_singleton.mp hj] at hjX hc; exact .inr ⟨hjX, hc, hz⟩

theorem hasCoreDecl_of_single {E : List KDecl} {j : KDecl} (hj : j ∈ E) {m : Name} (h : hasCoreDecl [j] m = true) :
    hasCoreDecl E m = true := by
  unfold hasCoreDecl at h ⊢
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false] at h
  exact List.any_eq_true.mpr ⟨j.decl, List.mem_map_of_mem hj, h⟩

/-- A core block's type is a constant of `base`. -/
theorem CoreLike.ind_base {base : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (h : CoreLike base (.inductDecl lps nps tys u)) : ∃ t ∈ tys, base.constants t.name ≠ none := by
  rcases h with h | ⟨_, h⟩ | ⟨_, _, t, h, -, hb⟩
  · cases h
  · cases h
  · cases h; exact ⟨t, List.mem_singleton_self _, hb⟩

/-- A core entry's own names are constants of `base` (`CoreMatches`; a core recursor's name by `HBase`). -/
theorem core_own_base {base : VEnv} (hbase : HBase base) {look : Name → Option (List Name × Expr)} {kv : RecView}
    {env : VEnv} {rec : List RBlock} {k : KDecl} (hcm : CoreMatches look kv env rec base k.decl) :
    ∀ c ∈ ownN k, base.constants c ≠ none := by
  obtain ⟨d, recs⟩ := k
  have hb : ∀ c ∈ declConsts d, base.constants c.1 ≠ none := by
    intro c hc
    rcases hcm with ⟨h, -⟩ | ⟨-, hcs, -⟩
    · subst h; cases hc
    obtain ⟨ci, h1, -⟩ := hcs c hc
    rw [h1]; exact Option.some_ne_none _
  intro x hx
  dsimp only at hcm
  cases d with
  | axiomDecl v =>
    simp only [ownN, List.mem_singleton] at hx
    subst hx; exact hb _ (List.mem_singleton_self _)
  | inductDecl lps nps tys u =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    obtain ⟨-, t, rfl, hrow⟩ := hm
    simp only [ownN, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_singleton, List.mem_map] at hx
    rcases hx with (rfl | ⟨c, hc, rfl⟩) | rfl
    · exact hb (t.name, lps, t.type) (by simp [declConsts])
    · exact hb (c.name, lps, c.type) (by simp only [declConsts, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc, rfl⟩)
    · simp only [coreShape, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hrow
      rcases hrow with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] <;> exact hbase.1 _ (by decide)
  | quotDecl => simp [ownN] at hx
  | mutualDefnDecl => simp [ownN] at hx
  | defnDecl => rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩ <;> [cases h; exact hm.elim]
  | thmDecl => rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩ <;> [cases h; exact hm.elim]
  | opaqueDecl => rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩ <;> [cases h; exact hm.elim]

/-! ## Agreement on string-literal-free terms

TrCN's `Agree` carries `rootEq`: both sides read every string literal under the same root. A closure
state and an admitted log need not: the log may hold `_litq`/`_litv` roots (`LitsIntro.newQ`, `newV`). The terms
here hold no string literal (`Fine.noStr`), so `AgreeS` drops `rootEq` for `¬ P String`, and the lemmas below are
TrCN's (`whnfAt_agree` to `agree_extend_fresh`) at `AgreeS`; only the string literal cases differ. -/

section AgreeS
variable {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
  {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
  {rec rec' : List RBlock}

/-- The closure's data (unprimed) and the other side's: TrCN's `Agree` with `noStr` in place of `rootEq`. -/
structure AgreeS (P : Name → Prop) (look look' : Name → Option (List Name × Expr)) (kv kv' : RecView)
    (typeOf typeOf' : Name → Option (List Name × Expr)) (site site' : Name → Option (Name × Nat × Nat)) : Prop where
  lookEq : ∀ c, P c → look' c = look c
  lookGood : ∀ c, P c → ∀ p, look c = some p → Good P p.2
  iotaEq : ∀ c, P c → kv'.iota c = kv.iota c
  iotaGood : ∀ c, P c → ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  ctorEq : ∀ c, P c → kv'.ctor c = kv.ctor c
  smallEq : ∀ c, P c → kv'.small c = kv.small c
  /-- The views share the gate and the quotient's initialization. -/
  coreEq : kv'.core = kv.core
  quotEq : kv'.quotOn = kv.quotOn
  typeOfEq : ∀ c, P c → typeOf' c = typeOf c
  typeOfGood : ∀ c, P c → ∀ p, typeOf c = some p → Good P p.2
  siteEq : ∀ c, P c → site' c = site c
  siteGood : ∀ c, P c → ∀ r, site c = some r → P r.1
  /-- In place of `Agree.rootEq`: `String` is not a name of `P`, so a `Good P` term holds no string literal (`GoodL`
  asks for `String`), and no reader's literal root is read. -/
  noStr : ¬ P ``String

/-- `whnfS` reads no `typeOf`: the fields it uses, at an empty `typeOf` on both sides (`rootEq` is then `rfl`). -/
theorem AgreeS.toAgree0 {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') :
    Agree P look look' kv kv' (fun _ => none) (fun _ => none) site site' :=
  ⟨hA.lookEq, hA.lookGood, hA.iotaEq, hA.iotaGood, hA.ctorEq, hA.smallEq, hA.coreEq, hA.quotEq, fun _ _ => rfl,
    fun _ _ _ h => (nomatch h), hA.siteEq, hA.siteGood, fun _ => rfl⟩

theorem whnfAt_agreeS {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') :
    ∀ d n Γ e, GoodC P Γ → Good P e →
      Ag (Good P) (whnfAt look kv typeOf site d n Γ e) (whnfAt look' kv' typeOf' site' d n Γ e) := by
  intro d
  induction d with
  | zero => intro n; exact whnfS_agree hA.toAgree0 (fun _ _ _ _ => Ag.none _) n
  | succ d ih =>
    intro n
    exact whnfS_agree hA.toAgree0 (inferW_agree (fun c hc => hA.smallEq c hc) hA.typeOfEq hA.typeOfGood hA.siteEq
      hA.siteGood (fun Γ x hΓ hx => ih n Γ x hΓ hx) n) n

theorem whnfK_agreeS {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr} {e : Expr}
    (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (Good P) (whnfK look kv typeOf site n Γ e) (whnfK look' kv' typeOf' site' n Γ e) :=
  whnfAt_agreeS hA n n Γ e hΓ he

theorem inferK_agreeS {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr} {e : Expr}
    (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (Good P) (inferK look kv typeOf site n Γ e) (inferK look' kv' typeOf' site' n Γ e) :=
  inferW_agree (fun c hc => hA.smallEq c hc) hA.typeOfEq hA.typeOfGood hA.siteEq hA.siteGood
    (fun _ _ hΓ hx => whnfK_agreeS hA n hΓ hx) n Γ e hΓ he

theorem trGo_agreeS (hA : AgreeS P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {Us : List Name} {n : Nat}
    {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x)) :
    ∀ (e : Expr) {Γ : List Expr}, GoodC P Γ → Good P e →
      Ag (fun _ => True) (trGo look kv typeOf rec Us n tr Γ e) (trGo look' kv' typeOf' rec' Us n tr' Γ e)
  | .bvar _, _, _, _ => by simp only [trGo]; exact Ag.true _
  | .fvar _, _, _, _ => by simp only [trGo]; exact Ag.none _
  | .mvar _, _, _, _ => by simp only [trGo]; exact Ag.none _
  | .sort _, _, _, _ => by simp only [trGo]; exact Ag.true _
  | .lit (.natVal _), _, _, _ => by simp only [trGo, litImage]; exact Ag.true _
  | .lit (.strVal _), _, _, he => absurd he.2.2.2.1 hA.noStr
  | .const c _, _, _, he => by
    have hs : kv'.small c = kv.small c := hA.smallEq c he
    simp only [trGo, padL, hs]
    exact Ag.true _
  | .app f a, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agreeS hA hsiteAll hpi htr f hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agreeS hA hsiteAll hpi htr a hΓ he.2) fun _ _ => Ag.true _
  | .lam _ t b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agreeS hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agreeS hA hsiteAll hpi htr b (goodC_cons hΓ he.1) he.2) fun _ _ => Ag.true _
  | .forallE _ t b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agreeS hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agreeS hA hsiteAll hpi htr b (goodC_cons hΓ he.1) he.2) fun _ _ => Ag.true _
  | .mdata _ e, Γ, hΓ, he => by
    simp only [trGo]
    exact trGo_agreeS hA hsiteAll hpi htr e hΓ he
  | .letE _ t v b _, Γ, hΓ, he => by
    simp only [trGo]
    exact Ag.bind (trGo_agreeS hA hsiteAll hpi htr t hΓ he.1) fun _ _ =>
      Ag.bind (trGo_agreeS hA hsiteAll hpi htr v hΓ he.2.1) fun _ _ =>
        htr Γ _ hΓ (good_instE he.2.2 he.2.1)
  | .proj S _ e, Γ, hΓ, he => by
    simp only [trGo]
    refine Ag.bind (trGo_agreeS hA hsiteAll hpi htr e hΓ he.2) fun _ _ => ?_
    refine Ag.bind (inferK_agreeS hA n hΓ he.2) fun Tk hTk => ?_
    refine Ag.bind (whnfK_agreeS hA n hΓ hTk) fun T hT => ?_
    refine Ag.bind (htr Γ T hΓ hT) fun _ _ => ?_
    rw [hsiteAll S he.1, hpi S he.1]
    exact Ag.true _

theorem trF_agreeS (hA : AgreeS P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {Us : List Name} :
    ∀ (n : Nat) (Γ : List Expr) (e : Expr), GoodC P Γ → Good P e →
      Ag (fun _ => True) (trF look kv typeOf rec Us n Γ e) (trF look' kv' typeOf' rec' Us n Γ e)
  | 0, _, _, _, _ => by simp only [trF]; exact Ag.none _
  | n + 1, Γ, e, hΓ, he => by
    simp only [trF]
    exact trGo_agreeS hA hsiteAll hpi (fun Γ x hΓ hx => trF_agreeS hA hsiteAll hpi n Γ x hΓ hx) e hΓ he

theorem sortOfK_agreeS (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') (n : Nat) {Γ : List Expr}
    {e : Expr} (hΓ : GoodC P Γ) (he : Good P e) :
    Ag (fun _ => True) (sortOfK look kv typeOf site n Γ e) (sortOfK look' kv' typeOf' site' n Γ e) := by
  unfold sortOfK
  exact Ag.bind (inferK_agreeS hA n hΓ he) fun _ hT => asSort_agree (fun _ hx => whnfK_agreeS hA n hΓ hx) hT

theorem ctorFields_agreeS (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') {n : Nat}
    {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ x, GoodC P Γ → Good P x → Ag (fun _ => True) (tr Γ x) (tr' Γ x))
    {lps ns : List Name} {nidx : List Nat} {nps : Nat} :
    ∀ (t : Expr) (D : Nat) (Γ : List Expr), GoodC P Γ → Good P t →
      Ag (fun _ => True) (ctorFields look kv typeOf site n tr lps ns nidx nps D Γ t)
        (ctorFields look' kv' typeOf' site' n tr' lps ns nidx nps D Γ t) := by
  intro t
  induction t
  case forallE nm d b bi ihd ihb =>
    intro D Γ hΓ ht
    simp only [ctorFields]
    exact Ag.bind (sortOfK_agreeS hA n hΓ ht.1) fun _ _ =>
      Ag.bind (htr Γ d hΓ ht.1) fun _ _ => Ag.bind (Ag.true _) fun _ _ =>
        Ag.bind (fieldCertK_agree (fun _ _ hΓ' hx => whnfK_agreeS hA n hΓ' hx) htr hΓ ht.1) fun _ _ =>
          Ag.bind (ihb (D + 1) (d :: Γ) (goodC_cons hΓ ht.1) ht.2) fun _ _ => Ag.true _
  all_goals
    intro D Γ hΓ ht
    unfold ctorFields
    refine Ag.bind (Ag.true _) fun _ _ => ?_
    refine Ag.bind (Ag.mapM _ fun a ha => htr Γ a hΓ ((good_spine ht).2 a (List.mem_of_mem_drop ha))) fun _ _ => ?_
    exact Ag.true _

theorem agreeS_withTys {tys : List InductiveType} {lps : List Name} (htys : ∀ t ∈ tys, Good P t.type)
    (hA : AgreeS P look look' kv kv' typeOf typeOf' site site') :
    AgreeS P look look' kv kv' (withTys tys lps typeOf) (withTys tys lps typeOf') site site' where
  lookEq := hA.lookEq
  lookGood := hA.lookGood
  iotaEq := hA.iotaEq
  iotaGood := hA.iotaGood
  ctorEq := hA.ctorEq
  smallEq := hA.smallEq
  coreEq := hA.coreEq
  quotEq := hA.quotEq
  typeOfEq c hc := by simp only [withTys]; rw [hA.typeOfEq c hc]
  typeOfGood c hc p h := by
    simp only [withTys] at h
    cases hf : tys.find? (·.name == c) with
    | none => rw [hf] at h; exact hA.typeOfGood c hc p h
    | some t =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact htys t (List.mem_of_find?_eq_some hf)
  siteEq := hA.siteEq
  siteGood := hA.siteGood
  noStr := hA.noStr

theorem buildK_agreeS (hA : AgreeS P look look' kv kv' typeOf typeOf' (siteInfo kv.core rec) (siteInfo kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kv'.core rec' S = siteOfAll kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kv'.core rec' S = piSiteOf kv.core rec S) {n : Nat} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) :
    Ag (fun _ => True) (buildK n look kv typeOf rec lps nps tys) (buildK n look' kv' typeOf' rec' lps nps tys) := by
  have hA' := agreeS_withTys (lps := lps) (fun t ht => (htys t ht).1) hA
  have hnil : GoodC P [] := fun _ h => nomatch h
  have htr := trF_agreeS (Us := lps) hA' hsiteAll hpi n
  have hw : ∀ Γ x, GoodC P Γ → Good P x → Ag (Good P)
      (whnfK look kv (withTys tys lps typeOf) (siteInfo kv.core rec) n Γ x)
      (whnfK look' kv' (withTys tys lps typeOf') (siteInfo kv'.core rec') n Γ x) :=
    fun _ _ hΓ hx => whnfK_agreeS hA' n hΓ hx
  unfold buildK
  dsimp only
  refine Ag.bind (Ag.mapM tys fun t ht => teleK_agree hw n [] t.type hnil (htys t ht).1) fun teles hteles => ?_
  refine Ag.bind (G := fun p => p ∈ teles) (Ag.refl fun p hp => List.mem_of_mem_head? hp) fun p hp => ?_
  obtain ⟨tele0, l0⟩ := p
  have hparams : GoodC P (tele0.take nps).reverse := fun A hA =>
    hteles _ hp A (List.mem_of_mem_take (List.mem_reverse.mp hA))
  refine Ag.bind (Ag.true _) fun _ _ => ?_
  refine Ag.bind (Ag.mapM (G := fun _ => True) _ fun q hq => ?_) fun _ _ => ?_
  · obtain ⟨t, ds, l⟩ := q
    have ht := List.of_mem_zip hq
    have hgt := htys t ht.1
    have hds : ∀ d ∈ ds, Good P d := hteles _ ht.2
    refine Ag.bind (Ag.mapM (G := fun _ => True) _ fun c hc => ?_) fun _ _ => ?_
    · refine Ag.bind (G := Good P) (Ag.refl fun x hx => good_dropPis nps (hgt.2 c hc) hx) fun body hb => ?_
      refine Ag.bind (ctorFields_agreeS hA' htr body 0 _ hparams hb) fun _ _ => ?_
      exact Ag.bind (htr [] c.type hnil (hgt.2 c hc)) fun _ _ => Ag.true _
    · exact Ag.bind (htr [] t.type hnil hgt.1) fun _ _ =>
        Ag.bind (trTel_agree htr _ hparams fun d hd => hds d (List.mem_of_mem_drop hd)) fun _ _ => Ag.true _
  · exact Ag.bind (trTel_agree htr _ hnil fun d hd => hteles _ hp d (List.mem_of_mem_take hd)) fun _ _ =>
      Ag.bind (Ag.true _) fun _ _ => Ag.true _

theorem agreeS_extend_fresh {base : VEnv} (hbase : HBase base) {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hzI : Inv base zE zenv zrec) (hzJ : Inv2 base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec) {P F : Name → Prop}
    (hA : AgreeS P (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
      (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec) (siteInfo (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S)
    (hpa : ∀ S, P S → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S)
    (hF : ∀ x, F x → zenv.constants x = none ∧ env.constants x = none) (hFS : ¬ F ``String) :
    AgreeS (fun c => P c ∨ F c) (defValOf zE) (defValOf E) (recView zE zrec) (recView E rec)
        (typeOfEnvV (recView zE zrec).small zenv) (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) zrec)
        (siteInfo (fun _ => true) rec) ∧
      (∀ S, (P S ∨ F S) → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) zrec S) ∧
      ∀ S, (P S ∨ F S) → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) zrec S := by
  have hm : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have rz := fun x (hx : F x) => readers_fresh hbase hzI hzJ (hF x hx).1
  have rp := fun x (hx : F x) => readers_fresh hbase hI hJ (hF x hx).2
  have pz : ∀ x, F x → piSiteOf (fun _ => true) zrec x = none := fun x hx => by
    have hf := foreign_fresh hzI hzJ (hF x hx).1
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have pp : ∀ x, F x → piSiteOf (fun _ => true) rec x = none := fun x hx => by
    have hf := foreign_fresh hI hJ (hF x hx).2
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have sz : ∀ x, F x → siteInfo (fun _ => true) zrec x = none := fun x hx => by
    unfold siteInfo; rw [(rz x hx).2.2.2.2.2, pz x hx]; rfl
  have sp : ∀ x, F x → siteInfo (fun _ => true) rec x = none := fun x hx => by
    unfold siteInfo; rw [(rp x hx).2.2.2.2.2, pp x hx]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hA.coreEq, hA.quotEq, ?_, ?_, ?_, ?_, fun h => h.elim hA.noStr hFS⟩, ?_, ?_⟩
  · rintro c (hc | hc)
    · exact hA.lookEq c hc
    · rw [(rz c hc).1, (rp c hc).1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.lookGood c hc p hp)
    · rw [(rz c hc).1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.iotaEq c hc
    · rw [(rz c hc).2.1, (rp c hc).2.1]
  · rintro c (hc | hc) I hI' r hr
    · obtain ⟨h1, h2⟩ := hA.iotaGood c hc I hI' r hr
      exact ⟨.inl h1, good_mono hm h2⟩
    · rw [(rz c hc).2.1] at hI'; cases hI'
  · rintro c (hc | hc)
    · exact hA.ctorEq c hc
    · rw [(rz c hc).2.2.1, (rp c hc).2.2.1]
  · rintro c (hc | hc)
    · exact hA.smallEq c hc
    · rw [(rz c hc).2.2.2.1, (rp c hc).2.2.2.1]
  · rintro c (hc | hc)
    · exact hA.typeOfEq c hc
    · rw [(rz c hc).2.2.2.2.1, (rp c hc).2.2.2.2.1]
  · rintro c (hc | hc) p hp
    · exact good_mono hm (hA.typeOfGood c hc p hp)
    · rw [(rz c hc).2.2.2.2.1] at hp; cases hp
  · rintro c (hc | hc)
    · exact hA.siteEq c hc
    · rw [sz c hc, sp c hc]
  · rintro c (hc | hc) r hr
    · exact .inl (hA.siteGood c hc r hr)
    · rw [sz c hc] at hr; cases hr
  · rintro S (hS | hS)
    · exact hsa S hS
    · rw [(rz S hS).2.2.2.2.2, (rp S hS).2.2.2.2.2]
  · rintro S (hS | hS)
    · exact hpa S hS
    · rw [pz S hS, pp S hS]


end AgreeS

section
variable {base : VEnv} {zNs : List Name} {X : List KDecl} {xenv : VEnv} {xrec : List RBlock}

/-- R1c's invariant at an admitted state: the readers, the constants and the equations at the admitted closure
entries are the pinned ones, and the admitted entries' direct references are admitted. -/
structure InvR (base : VEnv) (zNs : List Name) (X : List KDecl) (xenv : VEnv) (xrec : List RBlock) (E : List KDecl)
    (env : VEnv) (rec : List RBlock) : Prop where
  same : Same (PrE zNs X E) X xrec E rec
  cst : ∀ c, PrE zNs X E c → env.constants c = xenv.constants c
  pc : ∀ j ∈ E, j ∈ X → ∀ d ∈ refsN zNs j, PrE zNs X E d
  dq : ∀ j ∈ E, j ∈ X → ∀ Xa Xb envK recK, X = Xa ++ j :: Xb → ZSteps base (· ∈ zNs) (Xa ++ [j]) envK recK →
    PRel (· ∈ zNs) (Xa ++ [j]) envK recK X xenv xrec → ∀ d, envK.defeqs d → env.defeqs d ∨
      ∃ envA recA, ZSteps base (· ∈ zNs) Xa envA recA ∧ PRel (· ∈ zNs) Xa envA recA X xenv xrec ∧ envA.defeqs d

theorem nbr_pre (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) {j : KDecl} (hj : j ∈ E) (hjX : j ∈ X) :
    ∀ d, nbrN zNs j d → PrE zNs X E d
  | d, .inl h => ⟨hF.own j hjX d h, j, hj, hjX, h⟩
  | d, .inr h => hR.pc j hj hjX d h

/-- The log's readers at its admitted closure names return terms over those names (`Fine`, `pc`). -/
theorem InvR.closed (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) :
    ClosedAt (PrE zNs X E) (defValOf E) (recView E rec) (typeOfEnvV (recView E rec).small env)
      (siteInfo (fun _ => true) rec) := by
  refine ClosedAt.of_one fun c hc => ?_
  have ⟨_, j, hj, hjX, hcj⟩ := hc
  have f := hF.fine j hjX c hcj
  have hm := nbr_pre hF hR hj hjX
  refine ⟨fun p hp => good_mono hm (f.look p ((hR.same.look c hc).symm.trans hp)), fun I hI r hr => ?_,
    fun p hp => ?_, fun r hr => ?_⟩
  · have a := f.iota I ((hR.same.iota c hc).symm.trans hI) r hr
    exact ⟨hm _ a.1, good_mono hm a.2⟩
  · have hx := hR.cst c hc
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (hF.pres c hc.1)
    simp only [typeOfEnvV, hx, hci, Option.map_some, Option.some.injEq] at hp
    subst hp
    have := f.type _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
    exact good_mono hm (good_toExprK_swap this)
  · have e : siteInfo (fun _ => true) xrec c = some r := by
      unfold siteInfo at hr ⊢; rw [← hR.same.siteAll c hc, ← hR.same.piSite c hc]; exact hr
    exact hm _ (f.site r e)

/-- Two states whose readers equal one fuller state's on `QA` and `QC`, each closed on its own names, agree on the
names in both, and the readers there return terms over those names (`hop_agree` for any two such states). -/
theorem hop' {QA QC : Name → Prop} {A C : List KDecl} {envA envC : VEnv} {recA recC : List RBlock}
    (sA : Same QA A recA X xrec) (sC : Same QC C recC X xrec)
    (gA : ClosedAt QA (defValOf A) (recView A recA) (typeOfEnvV (recView A recA).small envA)
      (siteInfo (fun _ => true) recA))
    (gC : ClosedAt QC (defValOf C) (recView C recC) (typeOfEnvV (recView C recC).small envC)
      (siteInfo (fun _ => true) recC))
    (eA : ∀ c, QA c → envA.constants c = xenv.constants c) (eC : ∀ c, QC c → envC.constants c = xenv.constants c)
    (pA : ∀ c, QA c → envA.constants c ≠ none) (nS : ¬ QA ``String) :
    AgreeS (fun c => QA c ∧ QC c) (defValOf A) (defValOf C) (recView A recA) (recView C recC)
        (typeOfEnvV (recView A recA).small envA) (typeOfEnvV (recView C recC).small envC)
        (siteInfo (fun _ => true) recA) (siteInfo (fun _ => true) recC) ∧
      (∀ S, (QA S ∧ QC S) → siteOfAll (fun _ => true) recC S = siteOfAll (fun _ => true) recA S) ∧
      ∀ S, (QA S ∧ QC S) → piSiteOf (fun _ => true) recC S = piSiteOf (fun _ => true) recA S := by
  have hlook : ∀ c, QA c → QC c → defValOf C c = defValOf A c := fun c h1 h2 =>
    (sC.look c h2).symm.trans (sA.look c h1)
  have hiota : ∀ c, QA c → QC c → (recView C recC).iota c = (recView A recA).iota c :=
    fun c h1 h2 => (sC.iota c h2).symm.trans (sA.iota c h1)
  have hsmall : ∀ c, QA c → QC c → smallRec C recC c = smallRec A recA c :=
    fun c h1 h2 => (sC.small c h2).symm.trans (sA.small c h1)
  have hall : ∀ c, QA c → QC c → siteOfAll (fun _ => true) recC c = siteOfAll (fun _ => true) recA c :=
    fun c h1 h2 => (sC.siteAll c h2).symm.trans (sA.siteAll c h1)
  have hpi : ∀ c, QA c → QC c → piSiteOf (fun _ => true) recC c = piSiteOf (fun _ => true) recA c :=
    fun c h1 h2 => (sC.piSite c h2).symm.trans (sA.piSite c h1)
  have hconst : ∀ c, QA c → QC c → envC.constants c = envA.constants c := fun c h1 h2 =>
    (eC c h2).trans (eA c h1).symm
  refine ⟨⟨fun c hc => hlook c hc.1 hc.2, fun c hc p hp => ?_, fun c hc => hiota c hc.1 hc.2,
    fun c hc I hI r hr => ?_, fun c hc => (sC.ctor c hc.2).symm.trans (sA.ctor c hc.1),
    fun c hc => hsmall c hc.1 hc.2, rfl, rfl, fun c hc => ?_, fun c hc p hp => ?_, fun c hc => ?_,
    fun c hc r hr => ?_, fun h => nS h.1⟩, fun S hS => hall S hS.1 hS.2, fun S hS => hpi S hS.1 hS.2⟩
  · have h2 : defValOf C c = some p := (hlook c hc.1 hc.2).trans hp
    exact good_and (gA.lookGood c hc.1 p hp) (gC.lookGood c hc.2 p h2)
  · have h2 : (recView C recC).iota c = some I := (hiota c hc.1 hc.2).trans hI
    have a := gA.iotaGood c hc.1 I hI r hr
    have b := gC.iotaGood c hc.2 I h2 r hr
    exact ⟨⟨a.1, b.1⟩, good_and a.2 b.2⟩
  · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (pA c hc.1)
    have hg := gA.typeOfGood c hc.1 _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
    have hci' : envC.constants c = some ci := (hconst c hc.1 hc.2).trans hci
    have hg' := gC.typeOfGood c hc.2 _ (by simp only [typeOfEnvV, hci', Option.map_some]; rfl)
    simp only [typeOfEnvV, hci, hci', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact toExprK_congr (fun y hy => hsmall y hy.1 hy.2) (good_and hg (good_toExprK_swap hg'))
  · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (pA c hc.1)
    have hci' : envC.constants c = some ci := (hconst c hc.1 hc.2).trans hci
    have hga := gA.typeOfGood c hc.1 p hp
    simp only [typeOfEnvV, hci, Option.map_some, Option.some.injEq] at hp
    subst hp
    have hg' := gC.typeOfGood c hc.2 _ (by simp only [typeOfEnvV, hci', Option.map_some]; rfl)
    exact good_and hga (good_toExprK_swap hg')
  · unfold siteInfo
    rw [hall c hc.1 hc.2, hpi c hc.1 hc.2]
  · have e : siteInfo (fun _ => true) recC c = some r := by
      unfold siteInfo at hr ⊢; rw [hall c hc.1 hc.2, hpi c hc.1 hc.2]; exact hr
    exact ⟨gA.siteGood c hc.1 r hr, gC.siteGood c hc.2 r e⟩

/-- The environment grows (a literal step): the invariant stays. -/
theorem InvR.grow (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env env' : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) (hle : env ≤ env') : InvR base zNs X xenv xrec E env' rec := by
  refine ⟨hR.same, fun c hc => ?_, hR.pc, fun j hj hjX Xa Xb envK recK hX hz hr d hd => ?_⟩
  · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (hF.pres c hc.1)
    rw [hci]; exact hle.1 ((hR.cst c hc).trans hci)
  · exact (hR.dq j hj hjX Xa Xb envK recK hX hz hr d hd).imp_left hle.2

/-- A step keeps the readers at the admitted closure names. -/
theorem InvR.stepSame (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env env' : VEnv} {rec rec' : List RBlock}
    {k : KDecl} (hR : InvR base zNs X xenv xrec E env rec) (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hs : Step base E env rec (E ++ [k]) env' rec') : Same (PrE zNs X E) E rec (E ++ [k]) rec' :=
  hs.same hI hJ (fun c hc => by rw [hR.cst c hc]; exact hF.pres c hc.1)
    (fun c hc m hm => let ⟨_, j, hj, hjX, hcj⟩ := hc; hasCoreDecl_of_single hj (hF.core j hjX c hcj m hm))
    fun c hc I hI' r hr => ((hR.closed hF).iotaGood c hc I hI' r hr).2

theorem InvR.cst_step (hF : Fine base zNs X xenv xrec) {E E' : List KDecl} {env env' : VEnv} {rec rec' : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) (hs : Step base E env rec E' env' rec') {c : Name}
    (hc : PrE zNs X E c) : env'.constants c = xenv.constants c := by
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (hF.pres c hc.1)
  rw [← hR.cst c hc] at hci
  rw [hs.le.1 hci, ← hci, hR.cst c hc]

/-- A step of an entry outside the closure keeps the invariant. -/
theorem InvR.foreign (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env env' : VEnv} {rec rec' : List RBlock}
    {k : KDecl} (hR : InvR base zNs X xenv xrec E env rec) (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hs : Step base E env rec (E ++ [k]) env' rec') (hk : k ∉ X) : InvR base zNs X xenv xrec (E ++ [k]) env' rec' := by
  have hback : ∀ c, PrE zNs X (E ++ [k]) c → PrE zNs X E c := fun c hc =>
    (prE_snoc hc).resolve_right fun h => hk h.1
  refine ⟨(hR.same.trans (hR.stepSame hF hI hJ hs)).mono hback, fun c hc => hR.cst_step hF hs (hback c hc),
    fun j hj hjX d hd => ?_, fun j hj hjX Xa Xb envK recK hX hz hr d hd => ?_⟩
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.pc j hj hjX d hd).mono _
    · exact absurd (List.mem_singleton.mp hj ▸ hjX) hk
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.dq j hj hjX Xa Xb envK recK hX hz hr d hd).imp_left hs.le.2
    · exact absurd (List.mem_singleton.mp hj ▸ hjX) hk

/-! ## A closure entry's step -/

theorem refs_pre {E : List KDecl} {k : KDecl} (hord : OrdOK zNs X (E ++ [k])) (hkX : k ∈ X) {d : Name}
    (hd : d ∈ refsN zNs k) : PrE zNs X E d :=
  let ⟨i, hi, hiX, hdi⟩ := hord E k [] rfl hkX d hd
  ⟨(List.mem_filter.mp hd).1, i, hi, hiX, hdi⟩

/-- An entry's terms read admitted closure names and its own types (`Fine.terms`, `OrdOK`). -/
theorem good_pre (hF : Fine base zNs X xenv xrec) {E : List KDecl} {k : KDecl} (hord : OrdOK zNs X (E ++ [k]))
    (hkX : k ∈ X) : ∀ e ∈ termsOf k, Good (fun d => PrE zNs X E d ∨ d ∈ ownT k) e := fun e he =>
  good_mono (fun _ hd => hd.imp_left (refs_pre hord hkX)) (hF.terms k hkX e he)

theorem good_both {P R : Name → Prop} {F : List Name} {e : Expr} (h1 : Good (fun c => P c ∨ c ∈ F) e)
    (h2 : Good (fun c => R c ∨ c ∈ F) e) : Good (fun c => (P c ∧ R c) ∨ c ∈ F) e :=
  good_mono (fun _ ⟨a, b⟩ => a.elim (fun a => b.elim (fun b => .inl ⟨a, b⟩) .inr) .inr) (good_and h1 h2)

theorem good_nil {P R : Name → Prop} {e : Expr} (h1 : Good P e) (h2 : Good (fun c => R c ∨ c ∈ ([] : List Name)) e) :
    Good (fun c => P c ∧ R c) e :=
  good_mono (fun _ h => h.resolve_right (by simp)) (good_both (good_mono (fun _ => .inl) h1) h2)

/-- A state whose `notNested` reader agrees with the full log's on a block's names decides the route as `npX` does. -/
theorem notNested_eq {S : List KDecl} {Q : Name → Prop} {nps : Nat} {tys : List InductiveType}
    (hsame : ∀ c, Q c → indParamsOf (S.map KDecl.decl) c = indParamsOf (X.map KDecl.decl) c)
    (hfr : ∀ c ∈ tys.map (·.name), indParamsOf (S.map KDecl.decl) c = none)
    (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good (fun d => Q d ∨ d ∈ tys.map (·.name)) c.type) :
    notNested S nps tys = notNestedP (npX X tys) nps tys := by
  unfold notNested
  refine notNestedP_congr (fun c hc => ?_) htys
  unfold npX
  by_cases h : c ∈ tys.map (·.name)
  · rw [hfr c h, ite_eq_left h]
  · rw [ite_eq_right h, hsame c (hc.resolve_right h)]

/-- A plain block declares an entry's own names. -/
theorem own_mem_plain {b : SBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    {recs : List KRec} (hn : b.types.map (·.name) = tys.map (·.name))
    (hc : b.types.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name))) :
    ∀ x ∈ ownN ⟨.inductDecl lps nps tys u, recs⟩, x ∈ (blockConsts b).map Prod.fst := by
  intro x hx
  simp only [ownN, List.mem_append] at hx
  simp only [blockConsts, typeConsts, ctorConsts, recConsts, List.map_append, List.map_map, List.mem_append]
  rcases hx with (hx | hx) | hx
  · rw [← hn] at hx; exact .inl (.inl (by simpa using hx))
  · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.name ∈ (tys.map fun t => t.ctors.map (·.name)).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, List.mem_map_of_mem hct⟩
    rw [← hc] at h1
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hl
    obtain ⟨c', hc', he⟩ := List.mem_map.mp hcl
    refine .inl (.inr ?_)
    simp only [SBlock.ctors, List.mem_map, List.mem_flatMap, Function.comp]
    exact ⟨c', ⟨t', ht', hc'⟩, he⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hd, he⟩ := recName_of_mem hn ht
    exact .inr (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, he⟩)

/-- A closure name fresh in a state above `base` is no core or gated name (`HBase`), so `PAt` asks only that it be
present. -/
theorem pAt_of (hbase : HBase base) {E : List KDecl} {env env₀ : VEnv} {c : Name} (hz : c ∈ zNs)
    (hle : base ≤ env₀) (hfr : env₀.constants c = none) (h : env.constants c ≠ none) :
    PAt (· ∈ zNs) E env c :=
  have hb := fresh_of_le hle hfr
  ⟨hz, h, fun _ hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
    fun _ hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩

theorem tr_eq' {P : Name → Prop} {A E : List KDecl} {envA env : VEnv} {recA rec : List RBlock}
    (hA : AgreeS P (defValOf A) (defValOf E) (recView A recA) (recView E rec) (typeOfEnvV (recView A recA).small envA)
      (typeOfEnvV (recView E rec).small env) (siteInfo (fun _ => true) recA) (siteInfo (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) recA S)
    (hpi : ∀ S, P S → piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) recA S)
    {n : Nat} {Us : List Name} {e : Expr} {x x' : VExpr} (hg : Good P e)
    (hz : trClosed n A (recView A recA) envA recA Us e = some x)
    (hp : TrK (defValOf E) (recView E rec) env rec Us Us.length [] [] e x') : x = x' :=
  trF_trK_eq hp ((trF_agreeS hA hsa hpi n [] e (fun _ h => nomatch h) hg x hz).1)

/-- A closure prefix state and the log's state agree on the names present in both (`hop'`). -/
theorem hopX (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) {Xa : List KDecl} {envA : VEnv} {recA : List RBlock}
    (hz0 : ZSteps base (· ∈ zNs) Xa envA recA) (hRA : PRel (· ∈ zNs) Xa envA recA X xenv xrec) :
    AgreeS (fun c => PAt (· ∈ zNs) Xa envA c ∧ PrE zNs X E c) (defValOf Xa) (defValOf E) (recView Xa recA)
        (recView E rec) (typeOfEnvV (recView Xa recA).small envA) (typeOfEnvV (recView E rec).small env)
        (siteInfo (fun _ => true) recA) (siteInfo (fun _ => true) rec) ∧
      (∀ S, (PAt (· ∈ zNs) Xa envA S ∧ PrE zNs X E S) →
        siteOfAll (fun _ => true) rec S = siteOfAll (fun _ => true) recA S) ∧
      ∀ S, (PAt (· ∈ zNs) Xa envA S ∧ PrE zNs X E S) →
        piSiteOf (fun _ => true) rec S = piSiteOf (fun _ => true) recA S :=
  hop' hRA.same hR.same.symm hz0.cg (hR.closed hF) (fun c hc => by
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    rw [hci, hRA.le.1 hci]) hR.cst (fun _ hc => hc.2.1) fun h => hF.noStr h.1

/-- A realization of entry `k`'s step in the closure's chain after the prefix `Xa`: it adds the constants `cs`, some
of the equations `ds`, and the records `l`. -/
def RealAt (base : VEnv) (zNs : List Name) (Xa : List KDecl) (k : KDecl) (envK : VEnv) (recK : List RBlock)
    (cs : List (Name × VConstant)) (ds : List VDefEq) (l : List RBlock) : Prop :=
  ∃ envA recA ds', ZSteps base (· ∈ zNs) Xa envA recA ∧ Step base Xa envA recA (Xa ++ [k]) envK recK ∧
    recK = recA ++ l ∧ Delta envA envK cs ds' ∧ ∀ d ∈ ds', d ∈ ds

/-- Every realization of `k`'s step in the closure's chain. -/
def RealAll (base : VEnv) (zNs : List Name) (X : List KDecl) (xenv : VEnv) (xrec : List RBlock) (k : KDecl)
    (cs : List (Name × VConstant)) (ds : List VDefEq) (l : List RBlock) : Prop :=
  ∀ Xa Xb envK recK, X = Xa ++ k :: Xb → ZSteps base (· ∈ zNs) (Xa ++ [k]) envK recK →
    PRel (· ∈ zNs) (Xa ++ [k]) envK recK X xenv xrec → RealAt base zNs Xa k envK recK cs ds l

theorem post_fresh' (hbase : HBase base) {E : List KDecl} {env env' : VEnv} {rec : List RBlock} {k : KDecl}
    {l : List RBlock} (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hs : Step base E env rec (E ++ [k]) env' (rec ++ l)) (hpl : ∀ r ∈ l, r.tr.aux = []) {x : Name}
    (hx : env.constants x = none) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧ smallRec (E ++ [k]) (rec ++ l) x = smallRec [k] l x ∧
      (recView (E ++ [k]) (rec ++ l)).iota x = iotaOfPlain (smallRec (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) l x ∧
      (recView (E ++ [k]) (rec ++ l)).ctor x = ctorParamsOf l x ∧
      siteOf (fun _ => true) (rec ++ l) x = siteOf (fun _ => true) l x ∧
      siteOfAll (fun _ => true) (rec ++ l) x = siteOfAll (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x :=
  have hf := foreign_fresh hI hJ hx
  have hsm := hs.fresh_small hI hJ hf rfl rfl hpl
  post_fresh (k := k) hf (coreNames_base hbase hI.le hx) (indParamsOf_fresh hI.ent hx) hpl hsm.1 hsm.2

/-- Two states taking the same step agree at a name fresh before it on both sides (`Rel.stepB`'s fresh case). -/
theorem same_fresh (hbase : HBase base) {A E : List KDecl} {envA envA' env env' : VEnv} {recA rec : List RBlock}
    {k : KDecl} {l : List RBlock} (hzI : Inv base A envA recA) (hzJ : Inv2 base A envA recA)
    (hI : Inv base E env rec) (hJ : Inv2 base E env rec)
    (hzs : Step base A envA recA (A ++ [k]) envA' (recA ++ l)) (hs : Step base E env rec (E ++ [k]) env' (rec ++ l))
    (hpl : ∀ r ∈ l, r.tr.aux = []) {Q : Name → Prop}
    (hsmall : ∀ c, Q c → smallRec (E ++ [k]) (rec ++ l) c = smallRec (A ++ [k]) (recA ++ l) c)
    {x : Name} (hxA : envA.constants x = none) (hx : env.constants x = none) (hQ : Q x)
    (hg : ∀ I, (recView (A ++ [k]) (recA ++ l)).iota x = some I → ∀ r ∈ I.rules, Good Q r.2.2) :
    Same (· = x) (A ++ [k]) (recA ++ l) (E ++ [k]) (rec ++ l) := by
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  obtain ⟨a1, -, a3, a4, a5, a6, a7⟩ := post_fresh' hbase hI hJ hs hpl hx
  obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := post_fresh' hbase hzI hzJ hzs hpl hxA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;> subst hy
  · rw [a1, b1]
  · exact hsmall y hQ
  · rw [a3, b3]
    exact iotaOfPlain_congr (ir := isRecK (A ++ [k])) (ir' := isRecK (E ++ [k])) hsmall (hsmall y hQ)
      (fun r hr ha t ht => by
        rw [hs.isRecK_new hI hJ hbNe rfl r hr ha t ht, hzs.isRecK_new hzI hzJ hbNe rfl r hr ha t ht])
      fun I hI' r hr => hg I (by rw [b3]; exact hI') r hr
  · rw [a4, b4]
  · rw [a5, b5]
  · rw [a6, b6]
  · rw [a7, b7]
  · rw [indOf_append_foreign (foreign_fresh hI hJ hx).shape (foreign_fresh hI hJ hx).names,
      indOf_append_foreign (foreign_fresh hzI hzJ hxA).shape (foreign_fresh hzI hzJ hxA).names]
  · exact indKOf_step_fresh hzI.ent hI.ent hxA hx
  · rw [piSiteOf_congr a6 (piFind_append_foreign (foreign_fresh hI hJ hx).names),
      piSiteOf_congr b6 (piFind_append_foreign (foreign_fresh hzI hzJ hxA).names)]

/-- A closure entry's step keeps the invariant, given its realizations in the closure's chain. -/
theorem InvR.post (hbase : HBase base) (hF : Fine base zNs X xenv xrec) (hZ : ZSteps base (· ∈ zNs) X xenv xrec)
    {E : List KDecl} {env env' : VEnv} {rec rec' : List RBlock} {k : KDecl} {cs : List (Name × VConstant)}
    {ds : List VDefEq} {l : List RBlock} (hR : InvR base zNs X xenv xrec E env rec) (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) (hord : OrdOK zNs X (E ++ [k])) (hkX : k ∈ X)
    (hs : Step base E env rec (E ++ [k]) env' rec') (hrl : rec' = rec ++ l) (hpl : ∀ r ∈ l, r.tr.aux = [])
    (hD : Delta env env' cs ds) (hown : ∀ c ∈ ownN k, c ∈ cs.map Prod.fst)
    (hreal : RealAll base zNs X xenv xrec k cs ds l) : InvR base zNs X xenv xrec (E ++ [k]) env' rec' := by
  subst hrl
  obtain ⟨Xa, Xb, hX⟩ := List.append_of_mem hkX
  have hX' : (Xa ++ [k]) ++ Xb = X := by rw [hX]; simp
  obtain ⟨envK, recK, hK, hRK⟩ := ZSteps.split (A := Xa ++ [k]) (B := Xb) (hX' ▸ hZ)
  rw [hX'] at hRK
  obtain ⟨envA, recA, ds', hz0, hzs, rfl, hDZ, -⟩ := hreal Xa Xb envK _ hX hK hRK
  have hzI := hz0.steps.inv
  have hzJ := hz0.steps.inv2
  have hSE := hR.stepSame hF hI hJ hs
  have hfr : ∀ c ∈ ownN k, envA.constants c = none ∧ env.constants c = none ∧
      ∃ v, envK.constants c = some v ∧ env'.constants c = some v := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hown c hc)
    exact ⟨hDZ.fresh p hp, hD.fresh p hp, p.2, hDZ.has p hp, hD.has p hp⟩
  have hPK : ∀ c, c ∈ zNs → c ∈ ownN k → PAt (· ∈ zNs) (Xa ++ [k]) envK c := fun c hz hc =>
    pAt_of hbase hz hzI.le (hfr c hc).1
      (by obtain ⟨v, hv, -⟩ := (hfr c hc).2.2; rw [hv]; exact Option.some_ne_none _)
  have hnb : ∀ d, nbrN zNs k d → PrE zNs X (E ++ [k]) d
    | d, .inl h => ⟨hF.own k hkX d h, k, List.mem_append_right _ (List.mem_singleton_self _), hkX, h⟩
    | _, .inr h => (refs_pre hord hkX h).mono _
  have hsmall : ∀ c, (PAt (· ∈ zNs) (Xa ++ [k]) envK c ∧ PrE zNs X (E ++ [k]) c) →
      smallRec (E ++ [k]) (rec ++ l) c = smallRec (Xa ++ [k]) (recA ++ l) c := fun c hc =>
    (prE_snoc hc.2).elim (fun h => (hSE.small c h).trans ((hR.same.small c h).trans (hRK.same.small c hc.1)))
      fun h => by
        rw [(post_fresh' hbase hI hJ hs hpl (hfr c h.2.1).2.1).2.1,
          (post_fresh' hbase hzI hzJ hzs hpl (hfr c h.2.1).1).2.1]
  have hSN : ∀ c, c ∈ zNs → c ∈ ownN k → Same (· = c) X xrec (E ++ [k]) (rec ++ l) := fun c hz hc =>
    (hRK.same.mono fun y hy => hy ▸ hPK c hz hc).symm.trans
      (same_fresh hbase hzI hzJ hI hJ hzs hs hpl hsmall (hfr c hc).1 (hfr c hc).2.1
        ⟨hPK c hz hc, hnb c (.inl hc)⟩ fun I hI' r hr =>
          good_and (hK.cg.iotaGood c (hPK c hz hc) I hI' r hr).2
            (good_mono hnb ((hF.fine k hkX c hc).iota I ((hRK.same.iota c (hPK c hz hc)).trans hI') r hr).2))
  refine ⟨Same.of_pointwise fun c hc => ?_, fun c hc => ?_, fun j hj hjX d hd => ?_,
    fun j hj hjX Xa' Xb' envK' recK' hX'' hz' hr' d hd => ?_⟩
  · rcases prE_snoc hc with h | ⟨-, hc', hz⟩
    · exact (hR.same.trans hSE).mono fun y hy => hy ▸ h
    · exact hSN c hz hc'
  · rcases prE_snoc hc with h | ⟨-, hc', -⟩
    · exact hR.cst_step hF hs h
    · obtain ⟨-, -, v, hv, hv'⟩ := hfr c hc'
      rw [hv', hRK.le.1 hv]
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.pc j hj hjX d hd).mono _
    · rw [List.mem_singleton.mp hj] at hd; exact (refs_pre hord hkX hd).mono _
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.dq j hj hjX Xa' Xb' envK' recK' hX'' hz' hr' d hd).imp_left hs.le.2
    · obtain rfl := List.mem_singleton.mp hj
      obtain ⟨envA', recA', ds'', hz0', hzs', -, hDZ', hds'⟩ := hreal Xa' Xb' envK' recK' hX'' hz' hr'
      rcases hDZ'.dq d hd with h | h
      · exact .inl (hD.dq' d (hds' d h))
      · exact .inr ⟨envA', recA', hz0', PRel.of_step hz0' hzs' hr', h⟩

/-- A core entry declaring `c` is the type's `indKOf` record, however the chain went on (`Step.indKOf_eq`). -/
theorem hasCoreDecl_single_form {k : KDecl} {c : Name} (h : hasCoreDecl [k] c = true) :
    ∃ lps nps t u, k.decl = .inductDecl lps nps [t] u ∧ t.name = c := by
  rw [hasCoreDecl_single] at h
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u =>
    rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
    · simp at h
    · exact ⟨lps, nps, t, u, rfl, by simpa using h⟩
    · simp at h
  | _ => simp at h

theorem Steps.indKOf_core {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hS : Steps base E env rec) {c : Name} (hdep : coreDep c = some c) (hb : base.constants c ≠ none) :
    ∀ k ∈ E, hasCoreDecl [k] c = true → indKOf (E.map KDecl.decl) c = indKOf [k.decl] c := by
  induction hS with
  | base => intro k hk; cases hk
  | step hS' hs ih =>
    rename_i E env rec E' env' rec'
    intro k hk hkc
    obtain ⟨k', rfl, -⟩ := hs.shape
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨lps, nps, t, u, hd, ht⟩ := hasCoreDecl_single_form hkc
      have hE : hasCoreDecl E c = true := ht ▸ hasCoreDecl_of_mem hk hd
      rw [hs.indKOf_eq (present_of_le hS'.inv.le hb) (fun m hm => by rw [hdep] at hm; cases hm; exact hE),
        ih k hk hkc]
    · obtain rfl := List.mem_singleton.mp hk
      obtain ⟨lps, nps, t, u, hd, ht⟩ := hasCoreDecl_single_form hkc
      have h1 := indKOf_append (E.map KDecl.decl) k.decl c
      have h2 := indKOf_append [] k.decl c
      rw [List.map_append, List.map_singleton, h1]
      rw [show [k.decl] = [] ++ [k.decl] from rfl, h2]
      simp [hd, ht]
  | grow hS' hg ih => exact ih

/-- A core entry of the closure keeps the invariant. Its names are `base`'s, whose readers two states agree on once
both hold the entry (`same_base`); both chains' steps at it leave the environment as it was. -/
theorem InvR.corePost (hF : Fine base zNs X xenv xrec) (hZ : ZSteps base (· ∈ zNs) X xenv xrec)
    {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} (hR : InvR base zNs X xenv xrec E env rec)
    (hS : Steps base E env rec) (hord : OrdOK zNs X (E ++ [k])) (hkX : k ∈ X) (hc : CoreLike base k.decl)
    (hneok : neOk E env k.decl = true) (hown : ∀ c ∈ ownN k, base.constants c ≠ none) :
    InvR base zNs X xenv xrec (E ++ [k]) env (coreRecK k.decl rec) := by
  have hs : Step base E env rec (E ++ [k]) env (coreRecK k.decl rec) := .core hc hneok
  have hS' := hS.step hs
  have hSE := hR.stepSame hF hS.inv hS.inv2 hs
  have hXI := hZ.steps.inv
  have hXJ := hZ.steps.inv2
  refine ⟨Same.of_pointwise fun c hc' => ?_, fun c hc' => ?_, fun j hj hjX d hd => ?_,
    fun j hj hjX Xa Xb envK recK hX hz hr d hd => ?_⟩
  · rcases prE_snoc hc' with h | ⟨-, hck, hz⟩
    · exact (hR.same.trans hSE).mono fun y hy => hy ▸ h
    · have hk1 := fun m hm => hF.core k hkX c hck m hm
      exact same_base hXI hXJ hS'.inv hS'.inv2 (hown c hck)
        (fun m hm => by
          rw [hasCoreDecl_of_single hkX (hk1 m hm),
            hasCoreDecl_of_single (List.mem_append_right _ (List.mem_singleton_self _)) (hk1 m hm)])
        (.inl (hF.noNe c hz)) (by
          have hb := hown c hck
          by_cases hrow : ∃ a l, (c, a, l) ∈ coreShape
          · obtain ⟨a, l, hr⟩ := hrow
            have hdep := (coreShape_row hr).2
            have hkc := hF.core k hkX c hck c hdep
            rw [(hS.step hs).indKOf_core hdep hb k (List.mem_append_right _ (List.mem_singleton_self _)) hkc,
              hZ.steps.indKOf_core hdep hb k hkX hkc]
          · have hrow' : ∀ a l, (c, a, l) ∉ coreShape := fun a l h => hrow ⟨a, l, h⟩
            rw [indKOf_base_none hS'.inv2.entCore hb hrow', indKOf_base_none hXJ.entCore hb hrow'])
  · rcases prE_snoc hc' with h | ⟨-, hck, -⟩

    · exact hR.cst_step hF hs h
    · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp (hown c hck)
      rw [hS.inv.le.1 hci, hXI.le.1 hci]
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.pc j hj hjX d hd).mono _
    · rw [List.mem_singleton.mp hj] at hd; exact (refs_pre hord hkX hd).mono _
  · rcases List.mem_append.mp hj with hj | hj
    · exact (hR.dq j hj hjX Xa Xb envK recK hX hz hr d hd).imp_left hs.le.2
    · obtain rfl : k = j := (List.mem_singleton.mp hj).symm
      -- the closure's chain took `k` as a core entry too: a block step would add `base`'s names fresh
      generalize hZ' : Xa ++ [k] = Z at hz hr
      cases hz with
      | core hz0 hc0 hne0 _ =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        exact .inr ⟨_, _, hz0, PRel.of_step hz0 (.core hc0 hne0) hr, hd⟩
      | base => exact absurd (List.append_eq_nil_iff.mp hZ').2 (List.cons_ne_nil _ _)
      | defn =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
      | thm =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
      | opaq =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
      | plain hz0 hbz _ _ haddz _ =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        obtain ⟨t, ht, htb⟩ := CoreLike.ind_base hc
        exact absurd (plain_tys_fresh haddz (buildK_names hbz) (List.mem_map_of_mem ht))
          (present_of_le hz0.steps.inv.le htb)
      | nested hz0 _ hauxz _ hnmz _ _ _ _ haddz _ =>
        obtain ⟨rfl, hk⟩ := List.append_inj' hZ' rfl
        cases List.singleton_inj.mp hk
        obtain ⟨t, ht, htb⟩ := CoreLike.ind_base hc
        exact absurd (nested_tys_fresh hauxz haddz hnmz (List.mem_map_of_mem ht))
          (present_of_le hz0.steps.inv.le htb)

/-! ## Each kind's realizations: the closure's chain takes the log's step -/

theorem vconst_eq {ci' : VConstant} {ci : VDefVal} {lps : List Name} (hu : ci'.uvars = lps.length)
    (hu' : ci.uvars = lps.length) (e : ci'.type = ci.type) : ci' = ci.toVConstant := by
  obtain ⟨u, t⟩ := ci'
  simp only at hu e
  subst hu e
  rw [← hu']

theorem real_defn (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) {dv : DefinitionVal} {ci : VDefVal}
    (hord : OrdOK zNs X (E ++ [⟨.defnDecl dv, []⟩])) (hkX : ⟨.defnDecl dv, []⟩ ∈ X)
    (himg : DefImage (defValOf E) (recView E rec) env rec dv.name dv.levelParams dv.type dv.value ci) :
    RealAll base zNs X xenv xrec ⟨.defnDecl dv, []⟩ [(ci.name, ci.toVConstant)] [ci.toDefEq] [] := by
  intro Xa _ envK recK _ hK hRK
  have hg := good_pre hF hord hkX
  generalize hZ : Xa ++ [(⟨.defnDecl dv, []⟩ : KDecl)] = Z at hK hRK
  cases hK with
  | defn hz0 hn hu hty hval hgty hgval haddz _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    obtain ⟨hA, hsa, hpi⟩ := hopX hF hR hz0 (PRel.of_step hz0 (.defn hn haddz) hRK)
    have e := vdefval_ext (hn.trans himg.1.symm) (hu.trans himg.2.1.symm)
      (tr_eq' hA hsa hpi (good_nil hgty (hg _ (.head _))) hty himg.2.2.1)
      (tr_eq' hA hsa hpi (good_nil hgval (hg _ (.tail _ (.head _)))) hval himg.2.2.2)
    subst e
    exact ⟨_, _, _, hz0, .defn hn haddz, (List.append_nil _).symm, delta_addConst haddz [_], fun _ h => h⟩
  | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
  | core _ hc _ _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
  | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk

theorem real_thm (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) {tv : TheoremVal} {ci : VDefVal}
    (hord : OrdOK zNs X (E ++ [⟨.thmDecl tv, []⟩])) (hkX : ⟨.thmDecl tv, []⟩ ∈ X)
    (himg : DefImage (defValOf E) (recView E rec) env rec tv.name tv.levelParams tv.type tv.value ci) :
    RealAll base zNs X xenv xrec ⟨.thmDecl tv, []⟩ [(ci.name, ci.toVConstant)] [ci.toDefEq] [] := by
  intro Xa _ envK recK _ hK hRK
  have hg := good_pre hF hord hkX
  generalize hZ : Xa ++ [(⟨.thmDecl tv, []⟩ : KDecl)] = Z at hK hRK
  cases hK with
  | @thm _ _ _ _ _ _ ci' hz0 hu hty hgty haddz _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    obtain ⟨hA, hsa, hpi⟩ := hopX hF hR hz0 (PRel.of_step hz0 (Step.thm (dfs := []) rfl haddz rfl) hRK)
    have e := vconst_eq hu himg.2.1 (tr_eq' hA hsa hpi (good_nil hgty (hg _ (.head _))) hty himg.2.2.1)
    refine ⟨_, _, [], hz0, Step.thm (dfs := []) rfl haddz rfl, (List.append_nil _).symm, ?_, fun _ h => nomatch h⟩
    rw [himg.1, ← e]
    exact delta_addConst haddz []
  | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
  | core _ hc _ _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
  | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk

theorem real_opaq (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hR : InvR base zNs X xenv xrec E env rec) {ov : OpaqueVal} {ci : VDefVal}
    (hord : OrdOK zNs X (E ++ [⟨.opaqueDecl ov, []⟩])) (hkX : ⟨.opaqueDecl ov, []⟩ ∈ X)
    (himg : DefImage (defValOf E) (recView E rec) env rec ov.name ov.levelParams ov.type ov.value ci) :
    RealAll base zNs X xenv xrec ⟨.opaqueDecl ov, []⟩ [(ci.name, ci.toVConstant)] [] [] := by
  intro Xa _ envK recK _ hK hRK
  have hg := good_pre hF hord hkX
  generalize hZ : Xa ++ [(⟨.opaqueDecl ov, []⟩ : KDecl)] = Z at hK hRK
  cases hK with
  | @opaq _ _ _ _ _ _ ci' hz0 hu hty hgty haddz _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    obtain ⟨hA, hsa, hpi⟩ := hopX hF hR hz0 (PRel.of_step hz0 (Step.opaq rfl haddz) hRK)
    have e := vconst_eq hu himg.2.1 (tr_eq' hA hsa hpi (good_nil hgty (hg _ (.head _))) hty himg.2.2.1)
    refine ⟨_, _, [], hz0, Step.opaq rfl haddz, (List.append_nil _).symm, ?_, fun _ h => nomatch h⟩
    rw [himg.1, ← e]
    exact delta_addConst haddz []
  | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
  | core _ hc _ _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    rcases hc with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h
  | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk

theorem good_tys (hF : Fine base zNs X xenv xrec) {E : List KDecl} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hord : OrdOK zNs X (E ++ [⟨.inductDecl lps nps tys false, recs⟩]))
    (hkX : ⟨.inductDecl lps nps tys false, recs⟩ ∈ X) :
    ∀ t ∈ tys, Good (fun d => PrE zNs X E d ∨ d ∈ tys.map (·.name)) t.type ∧
      ∀ c ∈ t.ctors, Good (fun d => PrE zNs X E d ∨ d ∈ tys.map (·.name)) c.type := fun t ht =>
  have hg := good_pre hF hord hkX
  ⟨hg _ (List.mem_flatMap.mpr ⟨t, ht, .head _⟩),
    fun _c hc => hg _ (List.mem_flatMap.mpr ⟨t, ht, .tail _ (List.mem_map_of_mem hc)⟩)⟩

theorem real_plain (hbase : HBase base) (hF : Fine base zNs X xenv xrec) {E : List KDecl} {env env₁ : VEnv}
    {rec : List RBlock} (hR : InvR base zNs X xenv xrec E env rec) (hI : Inv base E env rec)
    (hJ : Inv2 base E env rec) {lps : List Name} {nps n : Nat} {tys : List InductiveType} {recs : List KRec}
    {b : SBlock} (hord : OrdOK zNs X (E ++ [⟨.inductDecl lps nps tys false, recs⟩]))
    (hkX : ⟨.inductDecl lps nps tys false, recs⟩ ∈ X)
    (hb : buildE (fun _ => true) n E env rec lps nps tys = some b) (hadd : b.add env = some env₁) :
    RealAll base zNs X xenv xrec ⟨.inductDecl lps nps tys false, recs⟩ (blockConsts b)
      (iotaList b ++ plainEtas tys b) [RBlock.plain b] := by
  intro Xa _ envK recK _ hK hRK
  have hgE := good_tys hF hord hkX
  generalize hZ : Xa ++ [(⟨.inductDecl lps nps tys false, recs⟩ : KDecl)] = Z at hK hRK
  cases hK with
  | plain hz0 hbz _ hgood haddz _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    have hzI := hz0.steps.inv
    obtain ⟨hA, hsa, hpi⟩ := hopX hF hR hz0 (PRel.of_step hz0 (.plain (buildK_names hbz) haddz) hRK)
    obtain ⟨hA', hsa', hpa'⟩ := agreeS_extend_fresh hbase hzI hz0.steps.inv2 hI hJ hA hsa hpi (F := (· ∈ tys.map (·.name)))
      (fun x hx => ⟨plain_tys_fresh haddz (buildK_names hbz) hx, plain_tys_fresh hadd (buildK_names hb) hx⟩)
      fun h => hF.noStr (hF.own _ hkX _ (List.mem_append_left _ (List.mem_append_left _ h)))
    have hbe := buildE_eq ((buildK_agreeS hA' hsa' hpa' fun t ht => ⟨good_both (hgood t ht).1 (hgE t ht).1,
      fun c hc => good_both ((hgood t ht).2 c hc) ((hgE t ht).2 c hc)⟩) _ hbz).1 hb
    subst hbe
    exact ⟨_, _, _, hz0, .plain (buildK_names hbz) haddz, rfl, delta_plain haddz tys, fun _ h => h⟩
  | nested hz0 hne hauxz hnnz hnmz hnu hgood _ _ haddz _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    have hRA := PRel.of_step hz0 (.nested hauxz (nestedE_auxHeads hne) hnmz hnu haddz) hRK
    rw [notNested_eq (fun c hc => (hRA.same.np c hc).symm)
      (fun c hc => indParamsOf_fresh hz0.steps.inv.ent (nested_tys_fresh hauxz haddz hnmz hc))
      (fun t ht c hc => (hgood t ht).2 c hc), hF.nn _ hkX _ _ _ _ rfl] at hnnz
    cases hnnz
  | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
  | core _ hc _ _ =>
    -- a core block's type is `base`'s, and the log's step added the block's types fresh
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    cases List.singleton_inj.mp hk
    obtain ⟨t, ht, htb⟩ := CoreLike.ind_base hc
    exact absurd (plain_tys_fresh hadd (buildK_names hb) (List.mem_map_of_mem ht)) (present_of_le hI.le htb)
  | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk

/-! ## The induction over the admitted log, and R1c -/

theorem invR_of (hbase : HBase base) (hF : Fine base zNs X xenv xrec) (hZ : ZSteps base (· ∈ zNs) X xenv xrec)
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hA : AdmitsK base E env rec) :
    OrdOK zNs X E → InvR base zNs X xenv xrec E env rec := by
  induction hA with
  | base =>
    intro _
    exact ⟨Same.of_pointwise (fun _ ⟨_, _, h, _⟩ => nomatch h), (fun _ ⟨_, _, h, _⟩ => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | @core E env rec k n hprev hcm _ hlog hne ih =>
    intro hord
    have hS := AdmitsK.steps hbase hprev
    have hc := CoreMatches.coreLike hcm
    have hneok := coreLogK_neOk hS.inv.le hlog hne
    by_cases hk : k ∈ X
    · exact (ih hord.init).corePost hF hZ hS hord hk hc hneok (core_own_base hbase hcm)
    · exact (ih hord.init).foreign hF hS.inv hS.inv2 (.core hc hneok) hk
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    intro hord
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hR := (ih hord.init).grow hF (litsPre_grow hpre).1
    have hs : Step base E env rec (E ++ [⟨.defnDecl dv, []⟩]) (env'.addDefEq ci.toDefEq) rec := .defn himg.1 hadd
    refine InvR.grow hF ?_ (litsEq_grow heq).1
    by_cases hk : (⟨.defnDecl dv, []⟩ : KDecl) ∈ X
    · exact hR.post hbase hF hZ hS.inv hS.inv2 hord hk hs (List.append_nil _).symm (fun _ h => nomatch h)
        (delta_addConst hadd [_]) (fun c hc => by rw [List.mem_singleton.mp hc, ← himg.1]; exact .head _)
        (real_defn hF hR hord hk himg)
    · exact hR.foreign hF hS.inv hS.inv2 hs hk
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    intro hord
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hR := (ih hord.init).grow hF (litsPre_grow hpre).1
    have hs : Step base E env rec (E ++ [⟨.thmDecl tv, []⟩]) (env'.addDefEq ci.toDefEq) rec :=
      Step.thm (dfs := [ci.toDefEq]) himg.1 hadd rfl
    refine InvR.grow hF ?_ (litsEq_grow heq).1
    by_cases hk : (⟨.thmDecl tv, []⟩ : KDecl) ∈ X
    · exact hR.post hbase hF hZ hS.inv hS.inv2 hord hk hs (List.append_nil _).symm (fun _ h => nomatch h)
        (delta_addConst hadd [_]) (fun c hc => by rw [List.mem_singleton.mp hc, ← himg.1]; exact .head _)
        (real_thm hF hR hord hk himg)
    · exact hR.foreign hF hS.inv hS.inv2 hs hk
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    intro hord
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hR := (ih hord.init).grow hF (litsPre_grow hpre).1
    have hs : Step base E env rec (E ++ [⟨.opaqueDecl ov, []⟩]) env' rec := .opaq himg.1 hadd
    refine InvR.grow hF ?_ (litsEq_grow heq).1
    by_cases hk : (⟨.opaqueDecl ov, []⟩ : KDecl) ∈ X
    · exact hR.post hbase hF hZ hS.inv hS.inv2 hord hk hs (List.append_nil _).symm (fun _ h => nomatch h)
        (delta_addConst hadd []) (fun c hc => by rw [List.mem_singleton.mp hc, ← himg.1]; exact .head _)
        (real_opaq hF hR hord hk himg)
    · exact hR.foreign hF hS.inv hS.inv2 hs hk
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb hnnp _ hadd hpin _ _ _ hpre _ hpiE heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    intro hord
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hR := (ih hord.init).grow hF (litsPre_grow hpre).1
    have hs : Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK tys b env')
        (rec ++ [RBlock.plain b]) := .plain (buildK_names hb) hadd
    refine InvR.grow hF ?_ ((piEnvK_grow hpiE).trans (litsEq_grow heq)).1
    by_cases hk : (⟨.inductDecl lps nps tys false, recs⟩ : KDecl) ∈ X
    · exact hR.post hbase hF hZ hS.inv hS.inv2 hord hk hs rfl
        (fun r hr => by rw [List.mem_singleton.mp hr]; rfl) (delta_plain hadd tys)
        (own_mem_plain (buildK_names hb) (buildK_ctorNames hb)) (real_plain hbase hF hR hS.inv hS.inv2 hord hk hb hadd)
    · exact hR.foreign hF hS.inv hS.inv2 hs hk
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux hnn hnwf hadd himg _ _ hpin _ _
      hpre _ hpiE heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    intro hord
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hR := (ih hord.init).grow hF (litsPre_grow hpre).1
    have hnm := nested_names hne
    refine InvR.grow hF ?_ ((piEnvK_grow hpiE).trans (litsEq_grow heq)).1
    by_cases hk : (⟨.inductDecl lps nps tys false, recs⟩ : KDecl) ∈ X
    · rw [notNested_eq hR.same.np
        (fun c hc => indParamsOf_fresh hS.inv.ent (nested_tys_fresh haux hadd hnm hc))
        (fun t ht c hc => (good_tys hF hord hk t ht).2 c hc), hF.nn _ hk _ _ _ _ rfl] at hnn
      cases hnn
    · exact hR.foreign hF hS.inv hS.inv2
        (.nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg) hadd) hk
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-- R1c: an admitted log that holds every closure entry, each after the entries declaring its direct references,
has the pinned state's constants at the closure names and every equation of the pinned state. -/
theorem il_any (hbase : HBase base) (hF : Fine base zNs X xenv xrec) (hZ : ZSteps base (· ∈ zNs) X xenv xrec)
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hA : AdmitsK base E env rec) (hord : OrdOK zNs X E)
    (hsub : ∀ j ∈ X, j ∈ E) :
    (∀ c ∈ zNs, env.constants c = xenv.constants c) ∧ ∀ d, xenv.defeqs d → env.defeqs d := by
  have hR := invR_of hbase hF hZ hA hord
  have hle := (AdmitsK.steps hbase hA).inv.le
  have h : ∀ n A B envA recA, A.length = n → X = A ++ B → ZSteps base (· ∈ zNs) A envA recA →
      PRel (· ∈ zNs) A envA recA X xenv xrec → ∀ d, envA.defeqs d → env.defeqs d := by
    intro n
    induction n with
    | zero =>
      intro A B envA recA hn _ hz _ d hd
      obtain rfl := List.eq_nil_of_length_eq_zero hn
      obtain ⟨rfl, rfl⟩ := hz.nil
      exact hle.2 hd
    | succ n ih =>
      intro A B envA recA hn hX hz hr d hd
      rcases List.eq_nil_or_concat A with rfl | ⟨A, j, rfl⟩
      · cases hn
      simp only [List.concat_eq_append] at hn hX hz hr
      have hX' : X = A ++ j :: B := by rw [hX]; simp
      have hjX : j ∈ X := by rw [hX']; simp
      rcases hR.dq j (hsub j hjX) hjX A B envA recA hX' hz hr d hd with h | ⟨envA', recA', hz', hr', h⟩
      · exact h
      · exact ih A (j :: B) envA' recA' (by simpa using hn) hX' hz' hr' d h
  refine ⟨fun c hc => ?_, h _ X [] xenv xrec rfl (List.append_nil _).symm hZ ⟨Same.refl _ _ _, .rfl, fun _ h => h⟩⟩
  obtain ⟨j, hj, hcj⟩ := hF.cover c hc
  exact hR.cst c ⟨hc, j, hsub j hj, hj, hcj⟩


/-! ## `Fine` decided from the closure's data -/

/-- `Fine`'s facts at one entry `j` of the closure's log `zE`. -/
def fineJ (zE : List KDecl) (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq)) (zRcs : List RBlock)
    (j : KDecl) : Bool :=
  let zNs := zConsts.map Prod.fst
  kindOK j &&
    (ownN j).all (fun c => zNs.contains c && (coreDep c).all (hasCoreDecl [j]) &&
      oneB (fun d => (ownN j).contains d || (refsN zNs j).contains d) zE (zEnvOf zConsts zDefs) zRcs c) &&
    (termsOf j).all (goodF fun d => (refsN zNs j).contains d || (ownT j).contains d) &&
    match j.decl with
    | .inductDecl _ nps tys _ => notNestedP (npX zE tys) nps tys
    | _ => true

/-- `Fine`'s facts as one Boolean over the closure's data: its log, pinned constants and equations, and records. -/
def fineB (zE : List KDecl) (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq)) (zRcs : List RBlock) :
    Bool :=
  zE.all (fineJ zE zConsts zDefs zRcs) && (zConsts.map Prod.fst).all fun c => zE.any (fun j => (ownN j).contains c) &&
    !neNames.contains c

/-- `Fine.noStr`, decided: `String` is not a closure name. -/
def noStrB (zConsts : List (Name × VConstant)) : Bool := !(zConsts.map Prod.fst).contains ``String

/-- `fineB` decided in parts: the kernel's peak on one `decide` grows with the entries it walks, so a link decides
`fineJ` on slices `(l.drop a).take k`. -/
theorem all_of_take_drop {α : Type} {p : α → Bool} {l : List α} (k : Nat) (h₁ : (l.take k).all p = true)
    (h₂ : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h₁, h₂]; rfl

theorem fine_of {base : VEnv} {zE : List KDecl} {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)}
    {zRcs : List RBlock} {zenv : VEnv} (h : fineB zE zConsts zDefs zRcs = true) (hS : noStrB zConsts = true)
    (hle : zEnvOf zConsts zDefs ≤ zenv) (hP : ∀ c, zNames zConsts c → PAt (zNames zConsts) zE zenv c) :
    Fine base (zConsts.map Prod.fst) zE zenv zRcs := by
  unfold fineB fineJ at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨hj, hc⟩ := h
  refine ⟨fun j hjX c hcj => ?_, fun j hjX e he => ?_, fun j hjX lps nps tys u hd => ?_,
    fun j hjX c hcj => ((hj j hjX).1.1.2 c hcj).1.1, fun c hc' => (hc c hc').1, fun j hjX c hcj m hm => ?_,
    fun c hc' hn => ?_, fun c hc' => (hP c hc').2.1, fun j hjX => (hj j hjX).1.1.1,
    fun hs => absurd hS (by rw [noStrB, List.contains_iff_mem.mpr hs]; decide)⟩
  · have o := oneB_sound (P := nbrN _ j) (fun d hd => by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hd; exact hd) ((hj j hjX).1.1.2 c hcj).2
    obtain ⟨ci, hci⟩ := lookup_some_of_mem ((hj j hjX).1.1.2 c hcj).1.1
    have h1 : (zEnvOf zConsts zDefs).constants c = some ci := hci
    have hty : typeOfEnvV (recView zE zRcs).small zenv c = typeOfEnvV (recView zE zRcs).small (zEnvOf zConsts zDefs) c :=
      by simp only [typeOfEnvV, h1, hle.1 h1]
    exact ⟨o.look, o.iota, fun q hq => o.type q (hty ▸ hq), o.site⟩
  · exact goodF_sound (fun d hd => by simpa only [Bool.or_eq_true, List.contains_iff_mem] using hd)
      ((hj j hjX).1.2 e he)
  · have := (hj j hjX).2
    rw [hd] at this
    exact this
  · have h2 := ((hj j hjX).1.1.2 c hcj).1.2
    rw [hm] at h2
    exact h2
  · have h2 := (hc c hc').2
    simp at h2
    exact h2 hn


/-- `OrdOK` decided for a concrete log of closure entries (`KDecl` has no decidable equality): each entry's direct
references are declared by an earlier entry. `pre` holds the entries before. -/
def ordB (zNs : List Name) : List KDecl → List KDecl → Bool
  | _, [] => true
  | pre, j :: E => (refsN zNs j).all (fun d => pre.any fun i => (ownN i).contains d) && ordB zNs (pre ++ [j]) E

theorem ordB_sound {zNs : List Name} {X : List KDecl} : ∀ (E pre : List KDecl), (∀ i ∈ pre ++ E, i ∈ X) →
    ordB zNs pre E = true → ∀ E₁ j E₂, pre ++ E = E₁ ++ j :: E₂ → pre.length ≤ E₁.length →
      ∀ d ∈ refsN zNs j, ∃ i ∈ E₁, i ∈ X ∧ d ∈ ownN i
  | [], pre, _, _, E₁, j, E₂, he, hl => by
    have := congrArg List.length he
    simp only [List.append_nil, List.length_append, List.length_cons] at this
    omega
  | j' :: E, pre, hX, h, E₁, j, E₂, he, hl => by
    simp only [ordB, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hl with hl | hl
    · exact ordB_sound E (pre ++ [j']) (by simpa using hX) h.2 E₁ j E₂ (by rw [← he]; simp) (by simp; omega)
    · obtain ⟨rfl, he2⟩ := List.append_inj he hl
      cases he2
      intro d hd
      have h1 := h.1
      simp only [List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h1
      obtain ⟨i, hi, hdi⟩ := h1 d hd
      exact ⟨i, hi, hX i (List.mem_append_left _ hi), hdi⟩

theorem ordOK_of {zNs : List Name} {X E : List KDecl} (hX : ∀ i ∈ E, i ∈ X) (h : ordB zNs [] E = true) :
    OrdOK zNs X E :=
  fun E₁ j E₂ he _ => ordB_sound E [] (by simpa using hX) h E₁ j E₂ (by simpa using he) (Nat.zero_le _)

end

end Soulgem.SpecK.Transfer
