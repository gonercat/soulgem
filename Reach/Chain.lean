module

public import Reach.NestAgree
public meta import Reach.CertAgree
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
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.VDecl
public import Lean4Lean.Theory.VEnv
public import Lean4Lean.Theory.VExpr
public import Lean4Lean.Theory.VLevel
public import Soulgem.Base
public import Soulgem.Model.EnvExt
public import Soulgem.Spec.Cert
public import Soulgem.Spec.CoreBlock
public import Soulgem.Spec.Env
public import Soulgem.Spec.Eta
public import Soulgem.Spec.Induct
public import Soulgem.Spec.Lit
public import Soulgem.Spec.Nested
public import Soulgem.Spec.WF
public import Soulgem.SpecK.Defs

@[expose] public section

/-! # `chain_agree`: the closure's data agrees with `AdmitsK`'s prefix -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem bind_eq_some' {α β : Type} {a : Option α} {f : α → Option β} {r : β} (h : a.bind f = some r) :
    ∃ x, a = some x ∧ f x = some r := by
  cases a with
  | none => exact nomatch h
  | some x => exact ⟨x, rfl, h⟩

theorem trF_trK_eq {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    {Us : List Name} {U : Nat} {Γk : List Expr} {Γ : List VExpr} {e : Expr} {e' : VExpr}
    (h : TrK kp look kv env rec Us U Γk Γ e e') :
    ∀ {m : Nat} {x : VExpr}, trF kp look kv (typeOfEnvV kv.small env) rec Us m Γk e = some x → x = e' := by
  induction h with
  | bvar =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, Option.some.injEq] at hx; exact hx.symm
  | sort hu =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, hu, Option.map_some, Option.some.injEq] at hx; exact hx.symm
  | const _ hus _ =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, hus, Option.map_some, Option.some.injEq] at hx; exact hx.symm
  | app _ _ _ _ ihf iha =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨f₁, hf, hx⟩ := bind_eq_some' hx
      obtain ⟨a₁, ha, hx⟩ := bind_eq_some' hx
      cases hx
      rw [ihf (m := m + 1) hf, iha (m := m + 1) ha]
  | lam _ _ _ iht ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨t₁, ht, hx⟩ := bind_eq_some' hx
      obtain ⟨b₁, hb, hx⟩ := bind_eq_some' hx
      cases hx
      rw [iht (m := m + 1) ht, ihb (m := m + 1) hb]
  | forallE _ _ _ _ iht ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨t₁, ht, hx⟩ := bind_eq_some' hx
      obtain ⟨b₁, hb, hx⟩ := bind_eq_some' hx
      cases hx
      rw [iht (m := m + 1) ht, ihb (m := m + 1) hb]
  | letE _ _ _ _ _ _ _ ihb =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨_, _, hx⟩ := bind_eq_some' hx
      obtain ⟨_, _, hx⟩ := bind_eq_some' hx
      exact ihb hx
  | litNat _ =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo, litImage, Option.some.injEq] at hx; exact hx.symm
  | litStr h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h, Option.map_some, Option.isSome_some, ↓reduceIte,
        Option.some.injEq] at hx
      exact hx.symm
  | litStrQ h0 h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h0, h, Option.map_none, Option.map_some,
        Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
      exact hx.symm
  | litStrV h0 hq h =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo, litImage, litRoot, typeOfEnvV, h0, hq, h, Option.map_none, Option.map_some,
        Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
      exact hx.symm
  | mdata _ ih =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m => simp only [trF, trGo] at hx; exact ih (m := m + 1) hx
  | @proj Γk Γ S i e e' Tk T Timg ls ps A n st _ hinf hwh _ hsp hst hi hls hps _ _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, siteOfAll_of_siteOf hst, hi, hls, hps, BEq.rfl, decide_true, Bool.and_self, 
        guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hx
      exact hx.symm
  | @projM Γk Γ S i e e' Tk T Timg ls args A n s _ hinf hwh _ hsp hst hi hls hps _ _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, hst, hi, hls, hps, BEq.rfl, decide_true, Bool.and_self, 
        guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hx
      exact hx.symm
  | @projPi Γk Γ S i e e' Tk T Timg ls args A n s _ hinf hwh _ hsp hps hi hls hargs _ _ ihe ihT =>
    intro m x hx; cases m with
    | zero => exact nomatch hx
    | succ m =>
      simp only [trF, trGo] at hx
      obtain ⟨e₁, he, hx⟩ := bind_eq_some' hx
      obtain ⟨Tk₁, hTk, hx⟩ := bind_eq_some' hx
      obtain ⟨T₁, hT, hx⟩ := bind_eq_some' hx
      obtain ⟨Ti₁, hTi, hx⟩ := bind_eq_some' hx
      obtain rfl := ihe (m := m + 1) he
      obtain rfl : Tk₁ = Tk := OLe.eq_of_mono (fun hnm => inferK_mono hnm Γk e) hTk hinf
      obtain rfl : T₁ = T := OLe.eq_of_mono (fun hnm => whnfK_mono hnm Γk Tk₁) hT hwh
      obtain rfl := ihT hTi
      simp only [hsp, siteOfAll_none_of_piSiteOf hps, hps, hi, hls, hargs, BEq.rfl, decide_true, Bool.and_self,
        guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at hx
      exact hx.symm

/-! ## Chain shape -/

def rbNames (kp : Soulgem.Spec.KProfile) (r : RBlock) : List Name :=
  (r.b.types.take r.nuser).map (·.name) ++ ((r.b.types.take r.nuser).flatMap (·.ctors)).map (·.name) ++
    (if r.tr.aux.isEmpty then (List.range r.b.ntypes).map r.b.recName else (nestedRecs kp r.tr r.b r.nuser).map (·.name))

def CoreLike (base : VEnv) (d : Declaration) : Prop :=
  d = .quotDecl ∨ (∃ v, d = .axiomDecl v) ∨
    ∃ lps nps t, d = .inductDecl lps nps [t] false ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape ∧
      base.constants t.name ≠ none

theorem CoreMatches.coreLike {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv}
    {rec : List RBlock} {base : VEnv} {d : Declaration} (h : CoreMatches kp look kv env rec base d) : CoreLike base d := by
  rcases h with ⟨h, -⟩ | ⟨-, hcs, hm⟩
  · exact .inl h
  · cases d with
    | axiomDecl v => exact .inr (.inl ⟨v, rfl⟩)
    | inductDecl lps nps tys u =>
      obtain ⟨hu, t, rfl, hrow⟩ := hm
      subst hu
      obtain ⟨ci, hci, -⟩ := hcs (t.name, lps, t.type) (by simp [declConsts])
      exact .inr (.inr ⟨lps, nps, t, rfl, hrow, by rw [hci]; exact Option.some_ne_none _⟩)
    | _ => exact hm.elim

theorem CoreLike.not_def {base : VEnv} {d : Declaration} (h : CoreLike base d) :
    (∀ v, d ≠ .defnDecl v) ∧ (∀ v, d ≠ .thmDecl v) ∧ (∀ v, d ≠ .opaqueDecl v) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro v rfl <;> rcases h with h | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases h

/-- `Nonempty`'s core record (`coreRecK`) and the names it records. -/
abbrev neR : RBlock := RBlock.plain Core.nonemptyBlock

def neNames : List Name := [`Nonempty, `Nonempty.intro, `Nonempty.rec]

/-- The core inductive a name's core readers (`coreIota`, `coreCtorParams`, `indParamsOf` at a core type) read. -/
def coreDep (c : Name) : Option Name :=
  if c = `Eq ∨ c = `Eq.refl ∨ c = `Eq.rec then some `Eq
  else if c = `Iff ∨ c = `Iff.intro ∨ c = `Iff.rec then some `Iff
  else if c = `Nonempty ∨ c = `Nonempty.intro ∨ c = `Nonempty.rec then some `Nonempty
  else none

/-- The names the core readers can return something at: all in `base` (`HBase`). -/
def coreNames : List Name :=
  [`Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec]


def coreFirstP (has : Name → Bool) : Declaration → Bool
  | .inductDecl _ _ [t] _ => !has t.name
  | _ => true

abbrev coreFirst (E : List KDecl) : Declaration → Bool := coreFirstP (hasCoreDecl E)

def neOk (E : List KDecl) (env : VEnv) (d : Declaration) : Bool :=
  coreFirst E d && (!isNonemptyDecl d || (!hasCoreDecl E `Nonempty && neNames.all fun y => (env.constants y).isSome))

theorem neOk_spec {E : List KDecl} {env : VEnv} {d : Declaration} (h : neOk E env d = true)
    (hd : isNonemptyDecl d = true) : hasCoreDecl E `Nonempty = false ∧ ∀ y ∈ neNames, env.constants y ≠ none := by
  simp only [neOk, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Option.isSome_iff_ne_none] at h
  exact h.2

theorem neOk_first {E : List KDecl} {env : VEnv} {d : Declaration} (h : neOk E env d = true) : coreFirst E d = true := by
  simp only [neOk, Bool.and_eq_true] at h; exact h.1

inductive Step (kp : Soulgem.Spec.KProfile) (base : VEnv) : List KDecl → VEnv → List RBlock → List KDecl → VEnv → List RBlock → Prop where
  | core {E env rec k} : CoreLike base k.decl → neOk E env k.decl = true →
      Step kp base E env rec (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E env env₁ rec} {dv : DefinitionVal} {ci : VDefVal} : ci.name = dv.name →
      env.addConst ci.name ci.toVConstant = some env₁ →
      Step kp base E env rec (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec
  | thm {E env env₁ env' rec} {tv : TheoremVal} {ci : VConstant} {nm : Name} {dfs : List VDefEq} : nm = tv.name →
      env.addConst nm ci = some env₁ → env' = dfs.foldl VEnv.addDefEq env₁ →
      Step kp base E env rec (E ++ [⟨.thmDecl tv, []⟩]) env' rec
  | opaq {E env env₁ rec} {ov : OpaqueVal} {ci : VConstant} {nm : Name} : nm = ov.name →
      env.addConst nm ci = some env₁ → Step kp base E env rec (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec
  | plain {E env env₁ rec lps nps tys recs} {b : SBlock} : b.types.map (·.name) = tys.map (·.name) →
      b.add kp env = some env₁ →
      Step kp base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK kp tys b env₁)
        (rec ++ [RBlock.plain b])
  | nested {E env env₁ rec lps nps tys recs} {b : SBlock} {tr : Translated} {nuser : Nat} {fams : List Fam} :
      tr.aux ≠ [] → (∀ a ∈ tr.aux, AuxHeadIn rec a) → (b.types.take nuser).map (·.name) = tys.map (·.name) →
      nuser ≤ b.ntypes → addNested kp tr b nuser env = some env₁ → Step kp base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
        (addCertified kp tr b nuser rec fams env₁) (rec ++ [({ b := b, nuser := nuser, tr := tr } : RBlock)])

/-! G29 R3 -/

/-- A name under a stand-in family's root (`standIns`). -/
def IsStandIn (x : Name) : Bool :=
  match rootP x with
  | some r => (standInOf? r).isSome
  | none => false

theorem isStandIn_of_litStep {x : Name} (h : IsLitStep x = true) : IsStandIn x = true := by
  unfold IsLitStep at h
  unfold IsStandIn
  revert h
  cases rootP x with
  | none => intro h; simp at h
  | some r =>
    intro h
    simp only at h ⊢
    cases hf : standInOf? r with
    | none => simp [hf] at h
    | some f => rfl

theorem rootS_prefixRoot (r : String) : ∀ I : Name, rootS (prefixRoot r I) = some r
  | .anonymous => rfl
  | .str p _ => by
    have ih := rootS_prefixRoot r p
    cases p with
    | anonymous => rfl
    | str q t => exact ih
    | num q k => exact ih
  | .num p _ => rootS_prefixRoot r p

theorem isStandIn_piNames (r : RBlock) (j i : Nat) : IsStandIn (piNames r j i) = true := by
  unfold IsStandIn
  rw [show rootP (piNames r j i) = some "_litj" from rootS_prefixRoot _ _]
  rfl

theorem addConst_new {e e' : VEnv} {n x : Name} {ci : VConstant} (h : e.addConst n ci = some e')
    (hx : e.constants x = none) (hx' : e'.constants x ≠ none) : x = n := by
  unfold VEnv.addConst at h
  split at h
  · cases h
  cases h
  by_cases hne : x = n
  · exact hne
  · exfalso; apply hx'
    show (if n = x then some ci else e.constants x) = none
    rw [ite_eq_right (Ne.symm hne)]; exact hx

def LitGrow (env env' : VEnv) : Prop :=
  env ≤ env' ∧ ∀ x, env'.constants x ≠ none → env.constants x = none → IsStandIn x = true

theorem LitGrow.refl (env : VEnv) : LitGrow env env := ⟨.rfl, fun _ h h' => absurd h' h⟩

theorem LitGrow.trans {a b c : VEnv} (h1 : LitGrow a b) (h2 : LitGrow b c) : LitGrow a c := by
  refine ⟨h1.1.trans h2.1, fun x hc ha => ?_⟩
  cases hb : b.constants x with
  | none => exact h2.2 x hc hb
  | some _ => exact h1.2 x (by rw [hb]; exact Option.some_ne_none _) ha

theorem LitGrow.addConst {env env' : VEnv} {n : Name} {ci : VConstant} (hadd : env.addConst n ci = some env')
    (hn : IsLitStep n = true) : LitGrow env env' :=
  ⟨VEnv.addConst_le hadd, fun x hc ha => by rw [addConst_new hadd ha hc]; exact isStandIn_of_litStep hn⟩

theorem LitGrow.addDefEq (env : VEnv) (df : VDefEq) : LitGrow env (env.addDefEq df) :=
  ⟨VEnv.addDefEq_le, fun _ hc ha => absurd ha hc⟩

theorem bndIntro_grow {env env' : VEnv} (h : BndIntro env env') : LitGrow env env' := by
  cases h with
  | old _ => exact LitGrow.refl _
  | new _ _ _ hadd => exact (LitGrow.addConst hadd rfl).trans (LitGrow.addDefEq _ _)

theorem slotsIntro_grow : ∀ {env : VEnv} {ks : List Slot} {env' : VEnv}, SlotsIntro env ks env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .old _ h => slotsIntro_grow h
  | _, k :: _, _, .new _ _ _ _ hadd h =>
    (LitGrow.addConst hadd (by cases k <;> rfl)).trans (slotsIntro_grow h)

theorem litsIntro_grow : ∀ {env : VEnv} {ss : List String} {env' : VEnv}, LitsIntro env ss env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .old _ h => litsIntro_grow h
  | _, _, _, .new _ _ hadd h => (LitGrow.addConst hadd rfl).trans (litsIntro_grow h)
  | _, _, _, .newQ _ _ hB hS _ hadd h =>
    (bndIntro_grow hB).trans ((slotsIntro_grow hS).trans ((LitGrow.addConst hadd rfl).trans (litsIntro_grow h)))
  | _, _, _, .newV _ _ _ _ hadd h => (LitGrow.addConst hadd rfl).trans (litsIntro_grow h)

theorem litsEq_grow : ∀ {env : VEnv} {ss : List String} {env' : VEnv}, LitsEq env ss env' → LitGrow env env'
  | _, _, _, .nil => LitGrow.refl _
  | _, _, _, .cons _ _ h => (LitGrow.addDefEq _ _).trans (litsEq_grow h)
  | _, _, _, .consQ _ _ _ h => (LitGrow.addDefEq _ _).trans (litsEq_grow h)

theorem litsPre_grow {E : List KDecl} {d : Declaration} {env env' : VEnv} (h : LitsPre E d env env') :
    LitGrow env env' :=
  let ⟨_, h1, h2⟩ := h
  (litsIntro_grow h1).trans (litsEq_grow h2)

inductive Steps (kp : Soulgem.Spec.KProfile) (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : Steps kp base [] base []
  | step {E env rec E' env' rec'} : Steps kp base E env rec → Step kp base E env rec E' env' rec' → Steps kp base E' env' rec'
  | grow {E env env' rec} : Steps kp base E env rec → LitGrow env env' → Steps kp base E env' rec

theorem foldl_addDefEq_constants (dfs : List VDefEq) (e : VEnv) : (dfs.foldl VEnv.addDefEq e).constants = e.constants := by
  induction dfs generalizing e with
  | nil => rfl
  | cons d ds ih => exact ih (e.addDefEq d)

theorem addPiProj_grow {r : RBlock} {j : Nat} {c : SCtor} {env env' : VEnv}
    (h : r.addPiProj (piNames r j) j c env = some env') : LitGrow env env' := by
  obtain ⟨e, he, rfl⟩ := Nested.addPiProj_spec h
  obtain ⟨-, -, hle, hcs, -, -⟩ := addFold_spec he
  refine ⟨hle.trans (Nested.le_foldl_addDefEq _ _), fun x hx hn => ?_⟩
  rw [foldl_addDefEq_constants] at hx
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases hcs x ci hci with ⟨p, hp, hpx, -⟩ | h0
  · subst hpx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact isStandIn_piNames r j i
  · rw [hn] at h0; cases h0

theorem piEnvK_grow {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (h : piEnvK kp tys r env = some env') :
    LitGrow env env' := by
  unfold piEnvK at h
  refine foldlM_inv (P := LitGrow env) _ (fun j _ e e' he hs => he.trans ?_) (LitGrow.refl env) h
  split at hs
  · obtain rfl := Option.some.inj hs
    exact LitGrow.refl _
  · split at hs
    · cases hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨e₁, h₁, h₂⟩ := hs
    refine (addPiProj_grow h₁).trans ?_
    split at h₂
    · obtain rfl := Option.some.inj h₂
      exact LitGrow.addDefEq _ _
    · obtain rfl := Option.some.inj h₂
      exact LitGrow.refl _

theorem addEta_constants {kp : Soulgem.Spec.KProfile} (b : SBlock) (e : VEnv) : (b.addEta kp e).constants = e.constants :=
  foldl_addDefEq_constants _ e

theorem plainEnvK_constants {kp : Soulgem.Spec.KProfile} (tys : List InductiveType) (b : SBlock) (e : VEnv) :
    (plainEnvK kp tys b e).constants = e.constants := by
  unfold plainEnvK; split
  · rfl
  · exact addEta_constants b e

theorem addCertified_constants {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam)
    (e : VEnv) : (addCertified kp tr b nuser rec fams e).constants = e.constants :=
  foldl_addDefEq_constants _ e

theorem iotaFold_constants {kp : Soulgem.Spec.KProfile} (b : SBlock) (e : VEnv) : (BlockModel.iotaFold kp b e).constants = e.constants := by
  unfold BlockModel.iotaFold
  induction List.range b.ntypes generalizing e with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih]
    induction List.range (b.types[d]!).ctors.length generalizing e with
    | nil => rfl
    | cons q qs ih' => exact ih' (e.addDefEq _)

theorem nIotaFold_constants {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) (e : VEnv) :
    (Nested.nIotaFold kp tr b nuser e).constants = e.constants :=
  foldl_addDefEq_constants _ e

theorem Step.le {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') : env ≤ env' := by
  cases h with
  | core => exact .rfl
  | defn _ hadd => exact (VEnv.addConst_le hadd).trans VEnv.addDefEq_le
  | thm _ hadd he => subst he; exact (VEnv.addConst_le hadd).trans (Nested.le_foldl_addDefEq _ _)
  | opaq _ hadd => exact VEnv.addConst_le hadd
  | plain _ hadd =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.withTypes_eq] at h1
    exact ((((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans (addFold_spec h3).2.2.1).trans
      (Nested.le_iotaFold _ e₃)).trans (plainEnvK_le _ _ _)
  | nested _ _ _ _ hadd =>
    obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
    refine (((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans (addFold_spec h3).2.2.1).trans ?_
    exact (Nested.le_foldl_addDefEq _ _).trans (Nested.le_foldl_addDefEq _ _)

/-! ## Part 3: a step keeps every reader at a name present before it -/

theorem list_snoc_induction {α : Type} {motive : List α → Prop} (l : List α) (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) : motive l := by
  have h : ∀ m : List α, motive m.reverse := by
    intro m
    induction m with
    | nil => exact nil
    | cons a m ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using h l.reverse

theorem fresh_of_le {e e' : VEnv} (h : e ≤ e') {x : Name} (hx : e'.constants x = none) : e.constants x = none := by
  cases hc : e.constants x with
  | none => rfl
  | some ci => rw [h.1 hc] at hx; cases hx

theorem addConst_fresh {e e' : VEnv} {x : Name} {ci : VConstant} (h : e.addConst x ci = some e') :
    e.constants x = none := by
  unfold VEnv.addConst at h; split at h <;> simp_all

theorem ne_of_fresh {e : VEnv} {x y : Name} (hx : e.constants x ≠ none) (hy : e.constants y = none) : y ≠ x := by
  rintro rfl; exact hx hy

/-- A record a step adds: its user types, their constructors and its recursors are fresh. -/
structure RFresh (kp : Soulgem.Spec.KProfile) (env : VEnv) (r : RBlock) : Prop where
  types : ∀ t ∈ r.b.types.take r.nuser, env.constants t.name = none
  ctors : ∀ t ∈ r.b.types.take r.nuser, ∀ c ∈ t.ctors, env.constants c.name = none
  shape : (r.tr.types = [] ∧ r.tr.aux = [] ∧ r.nuser = r.b.ntypes ∧ ∀ d < r.b.ntypes, env.constants (r.b.recName d) = none)
    ∨ (r.tr.aux ≠ [] ∧ ∀ o ∈ nestedRecs kp r.tr r.b r.nuser, env.constants o.name = none)

theorem plain_fresh {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) : RFresh kp env (RBlock.plain b) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, -⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  have s1 := addFold_spec h1
  have s2 := addFold_spec h2
  have s3 := addFold_spec h3
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  refine ⟨?_, ?_, .inl ⟨rfl, rfl, rfl, ?_⟩⟩
  · rw [hnt]; intro t ht
    exact s1.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · rw [hnt]; intro t ht c hc
    exact fresh_of_le s1.2.2.1 (s2.1 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))
  · intro d hd
    exact fresh_of_le s1.2.2.1 (fresh_of_le s2.2.2.1 (s3.1 _ (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)))

theorem nested_fresh {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested kp tr b nuser env = some env₁) :
    RFresh kp env ({ b := b, nuser := nuser, tr := tr } : RBlock) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, -⟩ := Nested.addNested_spec hadd
  have s1 := addFold_spec h1
  have s2 := addFold_spec h2
  have s3 := addFold_spec h3
  refine ⟨?_, ?_, .inr ⟨haux, ?_⟩⟩
  · intro t ht
    exact s1.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · intro t ht c hc
    exact fresh_of_le s1.2.2.1 (s2.1 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))
  · intro o ho
    exact fresh_of_le s1.2.2.1 (fresh_of_le s2.2.2.1 (s3.1 _ (List.mem_map.mpr ⟨o, ho, rfl⟩)))

theorem RFresh.rbNames {kp : Soulgem.Spec.KProfile} {env : VEnv} {r : RBlock} (hr : RFresh kp env r) :
    ∀ y ∈ rbNames kp r, env.constants y = none := by
  intro y hy
  unfold Transfer.rbNames at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | hy
  · exact hr.types t ht
  · exact hr.ctors t ht c hc
  · split at hy
    · next ha =>
      rcases hr.shape with ⟨-, -, -, hd⟩ | ⟨h1, -⟩
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hy
        exact hd d (List.mem_range.mp hd')
      · exact absurd (List.isEmpty_iff.mp ha) h1
    · next ha =>
      rcases hr.shape with ⟨-, h2, -, -⟩ | ⟨-, ho⟩
      · exact absurd (List.isEmpty_iff.mpr h2) ha
      · obtain ⟨o, ho', rfl⟩ := List.mem_map.mp hy
        exact ho o ho'

def RShape (r : RBlock) : Prop :=
  (r.tr.types = [] ∧ r.tr.aux = [] ∧ r.nuser = r.b.ntypes) ∨ (r.tr.aux ≠ [] ∧ r.nuser ≤ r.b.ntypes)

/-- A record a step appends: fresh (a block), or `Nonempty`'s core record before any `Nonempty` entry. -/
def RNew (kp : Soulgem.Spec.KProfile) (E : List KDecl) (env : VEnv) (r : RBlock) : Prop :=
  RShape r ∧ (RFresh kp env r ∨ (r = neR ∧ hasCoreDecl E `Nonempty = false))

/-- A name a step keeps every reader at: present, with its core declaration taken. -/
def Kept (E : List KDecl) (env : VEnv) (x : Name) : Prop :=
  env.constants x ≠ none ∧ ∀ m, coreDep x = some m → hasCoreDecl E m = true

theorem rbNames_neR {kp : Soulgem.Spec.KProfile} : rbNames kp neR = neNames := rfl

theorem coreDep_neNames {x : Name} (hx : x ∈ neNames) : coreDep x = some `Nonempty := by
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem RFresh.not_mem {kp : Soulgem.Spec.KProfile} {env : VEnv} {r : RBlock} (hr : RFresh kp env r) {x : Name} (hx : env.constants x ≠ none) :
    x ∉ Transfer.rbNames kp r := fun hm => hx (hr.rbNames x hm)

theorem RNew.not_mem {kp : Soulgem.Spec.KProfile} {E : List KDecl} {env : VEnv} {r : RBlock} (hr : RNew kp E env r) {x : Name}
    (hx : Kept E env x) : x ∉ rbNames kp r := by
  rcases hr.2 with hr | ⟨rfl, hne⟩
  · exact hr.not_mem hx.1
  · intro hm
    rw [rbNames_neR] at hm
    rw [hx.2 _ (coreDep_neNames hm)] at hne; cases hne

theorem coreRecK_eq (d : Declaration) (rec : List RBlock) :
    coreRecK d rec = if isNonemptyDecl d then rec ++ [neR] else rec := rfl

theorem coreRecK_split (d : Declaration) (rec : List RBlock) : coreRecK d rec = rec ++ coreRecK d [] := by
  unfold coreRecK; split <;> simp

theorem coreRecK_nil_plain (d : Declaration) : ∀ r ∈ coreRecK d [], r.tr.aux = [] := by
  intro r hr
  unfold coreRecK at hr; split at hr
  · obtain rfl := List.mem_singleton.mp (by simpa using hr); rfl
  · cases hr

theorem Step.shape {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') :
    ∃ k, E' = E ++ [k] ∧ (rec' = rec ∨ ∃ r, rec' = rec ++ [r] ∧ RNew kp E env r) := by
  cases h with
  | core _ hne =>
    rw [coreRecK_eq]; split
    · next h => exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, (neOk_spec hne h).1⟩⟩⟩
    · exact ⟨_, rfl, .inl rfl⟩
  | defn => exact ⟨_, rfl, .inl rfl⟩
  | thm => exact ⟨_, rfl, .inl rfl⟩
  | opaq => exact ⟨_, rfl, .inl rfl⟩
  | plain _ hadd => exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨rfl, rfl, rfl⟩, .inl (plain_fresh hadd)⟩⟩
  | nested haux _ _ hnu hadd => exact ⟨_, rfl, .inr ⟨_, rfl, .inr ⟨haux, hnu⟩, .inl (nested_fresh haux hadd)⟩⟩

theorem hasCoreDecl_single (k : KDecl) (c : Name) :
    hasCoreDecl [k] c = (match k.decl with | .inductDecl _ _ [t] _ => t.name == c | _ => false) := by
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u => rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩ <;> simp [hasCoreDecl]
  | _ => simp [hasCoreDecl]

theorem hasCoreDecl_append (E : List KDecl) (k : KDecl) (n : Name) :
    hasCoreDecl (E ++ [k]) n = (hasCoreDecl E n || hasCoreDecl [k] n) := by
  simp only [hasCoreDecl, List.map_append, List.any_append]

theorem hasCoreDecl_single_ne {k : KDecl} (h : isNonemptyDecl k.decl = true) : hasCoreDecl [k] `Nonempty = true := by
  rw [hasCoreDecl_single]
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u =>
    rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩ <;> simp_all [isNonemptyDecl]
  | _ => simp [isNonemptyDecl] at h

theorem Step.hasCoreDecl_mono {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {m : Name} (hm : hasCoreDecl E m = true) : hasCoreDecl E' m = true := by
  obtain ⟨k, rfl, -⟩ := h.shape
  rw [hasCoreDecl_append, hm, Bool.true_or]

theorem defValOf_append (E : List KDecl) (k : KDecl) (x : Name) :
    defValOf (E ++ [k]) x = (match k.decl with
      | .defnDecl v => if v.name = x then some (v.levelParams, v.value) else defValOf E x
      | .thmDecl v => if v.name = x then some (v.levelParams, v.value) else defValOf E x
      | _ => defValOf E x) := by
  simp only [defValOf, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rcases k with ⟨d, rs⟩
  cases d <;> rfl

theorem Step.defValOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') {x : Name}
    (hx : env.constants x ≠ none) : defValOf E' x = defValOf E x := by
  cases h with
  | core hc =>
    rw [defValOf_append]
    obtain ⟨h1, h2, -⟩ := hc.not_def
    split
    next v hv => exact absurd hv (h1 v)
    next v hv => exact absurd hv (h2 v)
    next => rfl
  | defn hn hadd =>
    rw [defValOf_append]; dsimp only
    rw [ite_eq_right (by rw [← hn]; exact ne_of_fresh hx (addConst_fresh hadd))]
  | thm hn hadd _ =>
    rw [defValOf_append]; dsimp only
    rw [ite_eq_right (by rw [← hn]; exact ne_of_fresh hx (addConst_fresh hadd))]
  | opaq => rw [defValOf_append]
  | plain => rw [defValOf_append]
  | nested => rw [defValOf_append]

theorem take_nuser {r : RBlock} (h : r.nuser = r.b.ntypes) : r.b.types.take r.nuser = r.b.types := by
  rw [h]; simp [SBlock.ntypes]

theorem RShape.plain_take {r : RBlock} (h : RShape r) (ha : r.tr.aux = []) :
    r.b.types.take r.nuser = r.b.types := by
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩
  · exact take_nuser h
  · exact absurd ha h

theorem RFresh.plain_take {kp : Soulgem.Spec.KProfile} {env : VEnv} {r : RBlock} (hr : RFresh kp env r) (ha : r.tr.aux = []) :
    r.b.types.take r.nuser = r.b.types := by
  rcases hr.shape with ⟨-, -, h, -⟩ | ⟨h, -⟩
  · exact take_nuser h
  · exact absurd ha h

structure Inv (base : VEnv) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop where
  le : base ≤ env
  ent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none
  recs : ∀ r ∈ rec, RShape r ∧
    ∀ t ∈ r.b.types.take r.nuser, (base.constants t.name = none ∨ r = neR) ∧ env.constants t.name ≠ none
  auxHead : ∀ i (hi : i < rec.length), ∀ a ∈ (rec[i]'hi).tr.aux, AuxHeadIn (rec.take i) a

/-- The constant a definition, theorem or opaque entry declares. -/
def declDefName : Declaration → Option Name
  | .defnDecl v => some v.name
  | .thmDecl v => some v.name
  | .opaqueDecl v => some v.name
  | _ => none

structure Inv2 (kp : Soulgem.Spec.KProfile) (base : VEnv) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop where
  names : ∀ r ∈ rec, ∀ y ∈ rbNames kp r, env.constants y ≠ none ∧
    (base.constants y = none ∨ (r = neR ∧ hasCoreDecl E `Nonempty = true))
  defs : ∀ k ∈ E, ∀ y, declDefName k.decl = some y → env.constants y ≠ none ∧ base.constants y = none
  entCore : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
    base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape

theorem plain_present' {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) :
    ∀ t ∈ b.types, env₁.constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ BlockModel.iotaFold kp b e₃ :=
    ((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_iotaFold _ _)
  have h' : (BlockModel.iotaFold kp b e₃).constants t.name = some ci := hle.1 hci
  rw [hn] at h'; cases h'

theorem plain_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) :
    ∀ t ∈ b.types, (b.addEta kp env₁).constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ b.addEta kp (BlockModel.iotaFold kp b e₃) :=
    (((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_iotaFold _ _)).trans
      (BlockModel.addEta_le _ _)
  have h' : (b.addEta kp (BlockModel.iotaFold kp b e₃)).constants t.name = some ci := hle.1 hci
  rw [hn] at h'; cases h'

theorem nested_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat}
    (hadd : addNested kp tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ t ∈ b.types.take nuser, (addCertified kp tr b nuser rec fams env₁).constants t.name ≠ none := by
  intro t ht hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  obtain ⟨ci, hci⟩ := (addFold_spec h1).2.2.2.2.2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hle : e₁ ≤ addCertified kp tr b nuser rec fams (Nested.nIotaFold kp tr b nuser e₃) :=
    (((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (Nested.le_foldl_addDefEq _ _)).trans
      (Nested.le_foldl_addDefEq _ _)
  have h' : (addCertified kp tr b nuser rec fams (Nested.nIotaFold kp tr b nuser e₃)).constants t.name = some ci :=
    hle.1 hci
  rw [hn] at h'; cases h'

theorem nested_ctor_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat}
    (hadd : addNested kp tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ c ∈ (b.types.take nuser).flatMap (·.ctors), (addCertified kp tr b nuser rec fams env₁).constants c.name ≠ none := by
  intro c hc hn
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  obtain ⟨ci, hci⟩ := (addFold_spec h2).2.2.2.2.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hle : e₂ ≤ addCertified kp tr b nuser rec fams (Nested.nIotaFold kp tr b nuser e₃) :=
    ((addFold_spec h3).2.2.1.trans (Nested.le_foldl_addDefEq _ _)).trans (Nested.le_foldl_addDefEq _ _)
  have h' : (addCertified kp tr b nuser rec fams (Nested.nIotaFold kp tr b nuser e₃)).constants c.name = some ci :=
    hle.1 hci
  rw [hn] at h'; cases h'

theorem qvFreeC_of_present {env : VEnv} (hN : NoNewRoots env) {tys : List InductiveType}
    (hp : ∀ t ∈ tys, ∀ c ∈ t.ctors, env.constants c.name ≠ none) : QVFreeC tys := fun t ht c hc s =>
  have hx := hp t ht c hc
  ⟨fun he => hx (he ▸ (hN s).1), fun he => hx (he ▸ (hN s).2)⟩

theorem name_mem_of_map {α : Type} {f : α → Name} {l : List α} {l' : List InductiveType}
    (hn : l.map f = l'.map (·.name)) {t : InductiveType} (ht : t ∈ l') : ∃ a ∈ l, f a = t.name := by
  have : t.name ∈ l.map f := by rw [hn]; exact List.mem_map_of_mem ht
  exact List.mem_map.mp this

theorem coreMatches_ind {base : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (hc : CoreLike base (.inductDecl lps nps tys u)) : ∀ t ∈ tys, base.constants t.name ≠ none := by
  rcases hc with h | ⟨_, h⟩ | ⟨_, _, t', h, -, hb⟩
  · cases h
  · cases h
  · cases h; intro t ht; rw [List.mem_singleton.mp ht]; exact hb

theorem present_of_le {e e' : VEnv} (h : e ≤ e') {x : Name} (hx : e.constants x ≠ none) : e'.constants x ≠ none := by
  intro hn
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rw [h.1 hci] at hn; cases hn

theorem Step.auxHead {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) : ∀ i (hi : i < rec'.length), ∀ a ∈ (rec'[i]'hi).tr.aux, AuxHeadIn (rec'.take i) a := by
  have old : ∀ (r : RBlock) i (hi : i < (rec ++ [r]).length), i < rec.length →
      ∀ a ∈ ((rec ++ [r])[i]'hi).tr.aux, AuxHeadIn ((rec ++ [r]).take i) a := by
    intro r i hi hlt a ha
    rw [List.getElem_append_left hlt] at ha
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hI.auxHead i hlt a ha
  have last : ∀ (r : RBlock) i (hi : i < (rec ++ [r]).length), ¬ i < rec.length →
      (∀ a ∈ r.tr.aux, AuxHeadIn rec a) → ∀ a ∈ ((rec ++ [r])[i]'hi).tr.aux, AuxHeadIn ((rec ++ [r]).take i) a := by
    intro r i hi hlt hr a ha
    have hi' : i = rec.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)] at ha
    simp only [Nat.sub_self, List.getElem_cons_zero] at ha
    rw [List.take_left' rfl]
    exact hr a ha
  cases h with
  | core =>
    rw [coreRecK_eq]; split
    · intro i hi a ha
      by_cases hlt : i < rec.length
      · exact old _ i hi hlt a ha
      · exact last _ i hi hlt (fun a ha => nomatch ha) a ha
    · exact hI.auxHead
  | defn => exact hI.auxHead
  | thm => exact hI.auxHead
  | opaq => exact hI.auxHead
  | plain =>
    intro i hi a ha
    by_cases hlt : i < rec.length
    · exact old _ i hi hlt a ha
    · exact last _ i hi hlt (fun a ha => nomatch ha) a ha
  | nested _ hah =>
    intro i hi a ha
    by_cases hlt : i < rec.length
    · exact old _ i hi hlt a ha
    · exact last _ i hi hlt hah a ha

theorem Step.inv3 {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) : base ≤ env' ∧
      (∀ k ∈ E', ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env'.constants t.name ≠ none) ∧
      ∀ r ∈ rec', RShape r ∧
        ∀ t ∈ r.b.types.take r.nuser, (base.constants t.name = none ∨ r = neR) ∧ env'.constants t.name ≠ none := by
  have hle := h.le
  have old_ent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u →
      ∀ t ∈ tys, env'.constants t.name ≠ none := fun k hk lps nps tys u hd t ht =>
    present_of_le hle (hI.ent k hk lps nps tys u hd t ht)
  have old_rec : ∀ r ∈ rec, RShape r ∧ ∀ t ∈ r.b.types.take r.nuser,
      (base.constants t.name = none ∨ r = neR) ∧ env'.constants t.name ≠ none := fun r hr =>
    ⟨(hI.recs r hr).1, fun t ht => ⟨((hI.recs r hr).2 t ht).1, present_of_le hle ((hI.recs r hr).2 t ht).2⟩⟩
  cases h with
  | core hc hne =>
    refine ⟨hI.le, fun k hk lps nps tys u hd => ?_, ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · obtain rfl := List.mem_singleton.mp hk
        rw [hd] at hc
        exact fun t ht => present_of_le hI.le (coreMatches_ind hc t ht)
    · rw [coreRecK_eq]; split
      · next hn =>
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact old_rec r hr
        · rw [List.mem_singleton.mp hr]
          refine ⟨.inl ⟨rfl, rfl, rfl⟩, fun t ht => ⟨.inr rfl, ?_⟩⟩
          have ht' : t.name = `Nonempty := by
            simp [neR, RBlock.plain, Core.nonemptyBlock, SBlock.ntypes] at ht; rw [ht]
          rw [ht']; exact (neOk_spec hne hn).2 _ (.head _)
      · exact old_rec
  | defn _ _ | thm _ _ _ | opaq _ _ =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, old_rec⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact old_ent k hk lps nps tys u hd
    · rw [List.mem_singleton.mp hk] at hd; cases hd
  | plain hnm hadd =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        intro t ht
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        rw [← he]; exact present_of_le (plainEnvK_le _ _ _) (plain_present' hadd t' ht')
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_rec r hr
      · rw [List.mem_singleton.mp hr]
        have hf := plain_fresh hadd
        refine ⟨.inl ⟨rfl, rfl, rfl⟩, fun t ht => ⟨.inl (fresh_of_le hI.le (hf.types t ht)), ?_⟩⟩
        rw [take_nuser rfl] at ht
        exact present_of_le (plainEnvK_le _ _ _) (plain_present' hadd t ht)
  | nested haux _ hnm hnu hadd =>
    refine ⟨hI.le.trans hle, fun k hk lps nps tys u hd => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_ent k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        intro t ht
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        rw [← he]; exact nested_present hadd _ _ t' ht'
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_rec r hr
      · rw [List.mem_singleton.mp hr]
        have hf := nested_fresh haux hadd
        exact ⟨.inr ⟨haux, hnu⟩, fun t ht => ⟨.inl (fresh_of_le hI.le (hf.types t ht)), nested_present hadd _ _ t ht⟩⟩

theorem Step.inv {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) : Inv base E' env' rec' :=
  have h3 := h.inv3 hI
  ⟨h3.1, h3.2.1, h3.2.2, h.auxHead hI⟩

theorem Inv.grow {base : VEnv} {E env env' rec} (hI : Inv base E env rec) (h : env ≤ env') : Inv base E env' rec :=
  ⟨hI.le.trans h, fun k hk lps nps tys u hd t ht => present_of_le h (hI.ent k hk lps nps tys u hd t ht),
   fun r hr => ⟨(hI.recs r hr).1, fun t ht => ⟨((hI.recs r hr).2 t ht).1, present_of_le h ((hI.recs r hr).2 t ht).2⟩⟩,
   hI.auxHead⟩

theorem Steps.inv {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (h : Steps kp base E env rec) : Inv base E env rec := by
  induction h with
  | base => exact ⟨.rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | step _ hs ih => exact hs.inv ih
  | grow _ hg ih => exact ih.grow hg.1

/-! ### Sites -/

/-! ### `toExprK` and `smallRec` -/

theorem toExprK_congr {s s' : Name → Bool} {Q : Name → Prop} (hs : ∀ y, Q y → s' y = s y) :
    ∀ {v : VExpr}, Good Q (toExprK s v) → toExprK s' v = toExprK s v
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const c us, h => by
    rw [toExprK_const] at h
    rw [toExprK_const, toExprK_const]
    cases hl : litC? c us with
    | some _ => rfl
    | none =>
      rw [hl] at h
      have hc : Q c := h
      have hu : unpadV s' c us = unpadV s c us := by unfold unpadV; rw [hs c hc]
      simp only [hu]
  | .app f a, h => by
    cases hp : piHead? f with
    | none =>
      simp only [toExprK, hp, Good] at h ⊢
      rw [toExprK_congr hs h.1, toExprK_congr hs h.2]
    | some p =>
      simp only [toExprK, hp, Good] at h ⊢
      rw [toExprK_congr hs h.2]
  | .lam t b, h => by
    simp only [toExprK, Good] at h ⊢
    rw [toExprK_congr hs h.1, toExprK_congr hs h.2]
  | .forallE t b, h => by
    simp only [toExprK, Good] at h ⊢
    rw [toExprK_congr hs h.1, toExprK_congr hs h.2]

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem nestedRecs_urec {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser j : Nat} (hj : j < b.ntypes)
    (hju : j < nuser) : ∃ o ∈ nestedRecs kp tr b nuser, o.name = b.recName j := by
  unfold nestedRecs
  exact ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simp [hju]⟩

theorem smallCond_cases {r : RBlock} {tys : List InductiveType} {nps : Nat} (hc : smallCond km r tys nps = true) :
    (r.tr.aux ≠ [] ∧ (r.b.types.take r.nuser).map (·.name) = tys.map (·.name)) ∨
    (r.tr.aux = [] ∧ r.b.types.map (·.name) = tys.map (·.name)) := by
  unfold smallCond at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨-, ha⟩, hn⟩, -⟩ | ⟨⟨⟨⟨-, ha⟩, -⟩, hn⟩, -⟩
  · refine .inl ⟨fun h => ?_, hn⟩
    simp [h] at ha
  · exact .inr ⟨ha, hn⟩

theorem smallCond_types {r : RBlock} {tys : List InductiveType} {nps : Nat} (hc : smallCond km r tys nps = true) :
    ∀ t ∈ tys, ∃ t' ∈ r.b.types, t'.name = t.name := by
  intro t ht
  rcases smallCond_cases hc with ⟨-, hn⟩ | ⟨-, hn⟩
  · obtain ⟨t', ht', he⟩ := name_mem_of_map hn ht
    exact ⟨t', List.mem_of_mem_take ht', he⟩
  · exact name_mem_of_map hn ht

theorem smallCond_take {r : RBlock} {tys : List InductiveType} {nps : Nat}
    (hpt : r.tr.aux = [] → r.b.types.take r.nuser = r.b.types) (hc : smallCond km r tys nps = true) :
    ∀ t ∈ tys, ∃ t' ∈ r.b.types.take r.nuser, t'.name = t.name := by
  intro t ht
  rcases smallCond_cases hc with ⟨-, hn⟩ | ⟨ha, hn⟩
  · exact name_mem_of_map hn ht
  · rw [hpt ha]; exact name_mem_of_map hn ht

theorem recName_of_mem {b : SBlock} {t : InductiveType} {tys : List InductiveType}
    (hn : b.types.map (·.name) = tys.map (·.name)) (ht : t ∈ tys) :
    ∃ d < b.ntypes, b.recName d = .str t.name "rec" := by
  obtain ⟨t', ht', he⟩ := name_mem_of_map hn ht
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem ht'
  refine ⟨d, hd, ?_⟩
  simp only [SBlock.recName, getElem!_pos b.types d hd, he]

theorem smallRec_append (E : List KDecl) (k : KDecl) (rec : List RBlock) (x : Name) :
    smallRec km (E ++ [k]) rec x = (smallRec km E rec x || smallRec km [k] rec x) := by
  simp only [smallRec, List.map_append, List.any_append]

theorem smallRec_rec_append {E : List KDecl} {rec : List RBlock} {r : RBlock} {x : Name}
    (h : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      smallCond km r tys nps = false) :
    smallRec km E (rec ++ [r]) x = smallRec km E rec x := by
  unfold smallRec
  apply any_congr'
  intro d hd
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  split
  · next lps nps tys u hdk =>
    apply any_congr'
    intro t ht
    simp only [List.any_append, List.any_cons, List.any_nil]
    rw [h k hk lps nps tys u hdk t ht]
    simp only [Bool.or_false]
  · rfl

theorem smallRec_single_false {k : KDecl} {rec : List RBlock} {x : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, x ≠ .str t.name "rec" ∨
      ∀ r ∈ rec, smallCond km r tys nps = false) :
    smallRec km [k] rec x = false := by
  unfold smallRec
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  split
  · next lps nps tys u hdk =>
    rw [List.any_eq_false]
    intro t ht hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases h lps nps tys u hdk t ht with h1 | h1
    · exact h1 hc.1
    · obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hc.2
      rw [h1 r hr] at hcr; cases hcr
  · rfl

theorem isNonemptyDecl_mem {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (h : isNonemptyDecl (.inductDecl lps nps tys u) = true) {t : InductiveType} (ht : t ∈ tys) : t.name = `Nonempty := by
  rcases tys with _ | ⟨t0, _ | ⟨t1, tys⟩⟩
  · cases ht
  · rw [List.mem_singleton.mp ht]; simpa [isNonemptyDecl] using h
  · simp [isNonemptyDecl] at h

theorem isNonemptyDecl_single {lps : List Name} {nps : Nat} {t : InductiveType} {u : Bool}
    (h : t.name = `Nonempty) : isNonemptyDecl (.inductDecl lps nps [t] u) = true := by
  simp [isNonemptyDecl, h]

theorem neR_types {t : SType} (ht : t ∈ neR.b.types) : t.name = `Nonempty := by
  simp [neR, RBlock.plain, Core.nonemptyBlock] at ht; rw [ht]

theorem hasCoreDecl_of_mem {E : List KDecl} {k : KDecl} (hk : k ∈ E) {lps : List Name} {nps : Nat}
    {t : InductiveType} {u : Bool} (hd : k.decl = .inductDecl lps nps [t] u) : hasCoreDecl E t.name = true := by
  unfold hasCoreDecl
  exact List.any_eq_true.mpr ⟨k.decl, List.mem_map_of_mem hk, by rw [hd]; simp⟩

theorem ne_undeclared {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hJ : Inv2 kp base E env rec) (hE : hasCoreDecl E `Nonempty = false)
    (hb : base.constants `Nonempty ≠ none) :
    ∀ k' ∈ E, ∀ lps nps tys u, k'.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ `Nonempty := by
  intro k' hk' lps nps tys u hd t ht he
  obtain ⟨rfl, -⟩ := hJ.entCore k' hk' lps nps tys u hd t ht (he ▸ hb)
  have := hasCoreDecl_of_mem hk' hd
  rw [he, hE] at this; cases this

theorem neR_not_mem {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hJ : Inv2 kp base E env rec) (hE : hasCoreDecl E `Nonempty = false)
    (hb : base.constants `Nonempty ≠ none) : neR ∉ rec := fun hr => by
  rcases (hJ.names neR hr `Nonempty (by rw [rbNames_neR]; exact .head _)).2 with h | ⟨-, h⟩
  · exact hb h
  · rw [hE] at h; cases h

theorem Step.smallRec_eq {base : VEnv} {E env rec E' env' rec'} (h : Step km.prof base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {x : Name} (hx : Kept E env x) :
    smallRec km E' rec' x = smallRec km E rec x := by
  have hold : ∀ {r : RBlock}, RFresh km.prof env r → ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u →
      ∀ t ∈ tys, smallCond km r tys nps = false := by
    intro r hf k hk lps nps tys u hd t ht
    cases hc : smallCond km r tys nps
    · rfl
    · exfalso
      obtain ⟨t', ht', he⟩ := smallCond_take hf.plain_take hc t ht
      apply hI.ent k hk lps nps tys u hd t ht
      rw [← he]
      exact hf.types t' ht'
  have hrec : ∀ r ∈ rec, ∀ {tys : List InductiveType} {nps : Nat}, (∃ t ∈ tys,
      (base.constants t.name ≠ none ∧ t.name ≠ `Nonempty) ∨
      env.constants t.name = none) → smallCond km r tys nps = false := by
    intro r hr tys nps ⟨t, ht, hb⟩
    cases hc : smallCond km r tys nps
    · rfl
    · exfalso
      obtain ⟨t', ht', he⟩ := smallCond_take (hI.recs r hr).1.plain_take hc t ht
      have := (hI.recs r hr).2 t' ht'
      rw [he] at this
      rcases hb with ⟨hb, hne⟩ | hb
      · rcases this.1 with hb' | rfl
        · exact hb hb'
        · exact hne (he ▸ neR_types ht')
      · exact this.2 hb
  cases h with
  | core hc hne =>
    rw [smallRec_append, coreRecK_eq]
    split
    · next hn =>
      have hne' := (neOk_spec hne hn).1
      rw [smallRec_rec_append, smallRec_single_false, Bool.or_false]
      · intro lps nps tys u hd t ht
        refine .inl fun hxe => ?_
        rw [hd] at hn
        have := hx.2 `Nonempty (by rw [hxe, isNonemptyDecl_mem hn ht]; decide)
        rw [this] at hne'; cases hne'
      · intro k' hk' lps nps tys u hd t ht
        cases hc' : smallCond km neR tys nps
        · rfl
        · exfalso
          obtain ⟨t', ht', he⟩ := smallCond_types hc' t ht
          have htn : t.name = `Nonempty := he ▸ neR_types ht'
          rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, hb₀⟩
          · rw [hq] at hn; cases hn
          · rw [hv] at hn; cases hn
          · have ht₀ : t₀.name = `Nonempty := by rw [hd₀] at hn; exact isNonemptyDecl_mem hn (.head _)
            obtain ⟨rfl, -⟩ := hJ.entCore k' hk' lps nps tys u hd t ht (by rw [htn, ← ht₀]; exact hb₀)
            have := hasCoreDecl_of_mem hk' hd
            rw [htn, hne'] at this; cases this
    · next hn =>
      rw [smallRec_single_false, Bool.or_false]
      intro lps nps tys u hd t ht
      rw [hd] at hc hn
      refine .inr fun r hr => hrec r hr ⟨t, ht, .inl ⟨coreMatches_ind hc t ht, fun htn => ?_⟩⟩
      rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, -⟩
      · cases hq
      · cases hv
      · cases hd₀
        obtain rfl := List.mem_singleton.mp ht
        exact hn (isNonemptyDecl_single htn)
  | defn | thm | opaq =>
    rw [smallRec_append, smallRec_single_false, Bool.or_false]
    intro lps nps tys u hd; cases hd
  | plain hnm hadd =>
    have hf := plain_fresh hadd
    rw [smallRec_append, smallRec_rec_append (hold hf), smallRec_single_false, Bool.or_false]
    intro lps nps tys u hd t ht
    cases hd
    refine .inl fun hxe => ?_
    obtain ⟨d, hd, hrn⟩ := recName_of_mem hnm ht
    rcases hf.shape with ⟨-, -, -, hr⟩ | ⟨h1, -⟩
    · exact hx.1 (by rw [hxe, ← hrn]; exact hr d hd)
    · exact h1 rfl
  | @nested _ _ _ _ _ _ b tr nuser _ haux _ hnm hnu hadd =>
    have hf := nested_fresh haux hadd
    rw [smallRec_append, smallRec_rec_append (hold hf), smallRec_single_false, Bool.or_false]
    intro lps nps tys u hd t ht
    cases hd
    refine .inl fun hxe => hx.1 ?_
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
    have hjt : j < b.types.length := by simp only [List.length_take] at hj; omega
    obtain ⟨o, ho, hon⟩ := nestedRecs_urec (kp := km.prof) (tr := tr) (nuser := nuser) (by unfold SBlock.ntypes; exact hjt)
      (by simp only [List.length_take] at hj; omega)
    rcases hf.shape with ⟨-, h1, -⟩ | ⟨-, hr⟩
    · exact absurd h1 haux
    · rw [hxe, ← he, List.getElem_take]
      have := hr o ho
      rwa [hon, SBlock.recName, getElem!_pos b.types j hjt] at this

/-! ### Iota and constructor views -/

theorem findSome?_ext {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (.head _), findSome?_ext fun b hb => h b (.tail _ hb)]

theorem findSome?_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = none → g a = none) →
      (∀ b, l.findSome? f = some b → ∀ a ∈ l, f a = some b → g a = some b) → l.findSome? g = l.findSome? f
  | [], _, _ => rfl
  | a :: l, h1, h2 => by
    rw [List.findSome?_cons, List.findSome?_cons]
    cases hf : f a with
    | some b =>
      have : List.findSome? f (a :: l) = some b := by rw [List.findSome?_cons, hf]
      rw [h2 b this a (.head _) hf]
    | none =>
      rw [h1 a (.head _) hf]
      refine findSome?_congr' (fun c hc => h1 c (.tail _ hc)) fun b hb c hc => h2 b ?_ c (.tail _ hc)
      rw [List.findSome?_cons, hf]; exact hb

theorem iotaOfNested_none {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {rec : List RBlock} {x : Name}
    (h : ∀ r ∈ rec, r.tr.aux ≠ [] → ∀ o ∈ nestedRecs kp r.tr r.b r.nuser, o.name ≠ x) :
    iotaOfNested kp s ir rec x = none := by
  unfold iotaOfNested
  rw [List.findSome?_eq_none_iff]
  intro r hr
  split
  · rfl
  · next ha =>
    dsimp only
    split
    · rfl
    · rw [List.findSome?_eq_none_iff]
      intro d hd
      simp only [bind, Option.bind]
      cases ho : (nestedRecs kp r.tr r.b r.nuser)[d]? with
      | none => rfl
      | some o =>
        simp only [guard]
        have hne := h r hr (by simpa using ha) o (List.mem_of_getElem? ho)
        rw [ite_eq_right (by simp only [beq_iff_eq]; exact hne)]
        rfl

theorem iotaOfPlain_congr {kp : Soulgem.Spec.KProfile} {s s' ir ir' : Name → Bool} {Q : Name → Prop} (hs : ∀ y, Q y → s' y = s y) {x : Name}
    (hx : s' x = s x) {rec : List RBlock} (hir : ∀ r ∈ rec, r.tr.aux = [] → ∀ t ∈ r.b.types, ir' t.name = ir t.name)
    (hg : ∀ I, iotaOfPlain kp s ir rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2) :
    iotaOfPlain kp s' ir' rec x = iotaOfPlain kp s ir rec x := by
  unfold iotaOfPlain at hg ⊢
  apply findSome?_congr'
  · intro r _ hn
    split at hn
    · rw [ite_eq_left (by assumption)]
    · rw [ite_eq_right (by assumption)]
      rw [List.findSome?_eq_none_iff] at hn ⊢
      intro d hd
      have := hn d hd
      split at this
      · cases this
      · rw [ite_eq_right (by assumption)]
  · intro I hI r hrm hr
    split at hr
    · cases hr
    · next hne =>
      have hpl : r.tr.aux = [] := by
        cases ha : r.tr.aux with
        | nil => rfl
        | cons a l => simp [ha] at hne
      rw [ite_eq_right (by assumption)]
      have hr' := hr
      rw [← hr]
      apply findSome?_congr'
      · intro d _ hn
        split at hn
        · cases hn
        · rw [ite_eq_right (by assumption)]
      · intro J hJ d _ hd
        rw [hr'] at hJ
        cases hJ
        split at hd
        · next hrn =>
          rw [ite_eq_left hrn]
          have hgI := hg _ hI
          simp only [Option.some.injEq] at hd
          subst hd
          have hdl : d < r.b.types.length := List.mem_range.mp ‹_›
          have htm : r.b.types[d]! ∈ r.b.types := by
            rw [getElem!_pos r.b.types d hdl]; exact List.getElem_mem hdl
          simp only [hx, hir r hrm hpl _ htm, Option.some.injEq]
          congr 1
          apply List.map_congr_left
          intro q hq
          simp only [Prod.mk.injEq, true_and]
          apply toExprK_congr hs
          exact hgI _ (List.mem_map_of_mem hq)
        · cases hd

theorem Step.natRec {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') :
    NatRec rec → NatRec rec' := by
  obtain ⟨_, _, hr | ⟨r, rfl, _⟩⟩ := h.shape
  · subst hr; exact id
  · exact fun hn => List.mem_append_left _ hn

/-! ## Part 4: more invariants, and what every reader finds at a name a step keeps -/

theorem addFold_present {e e' e'' : VEnv} {cs : List (Name × VConstant)} (h : addFold e cs = some e')
    (hle : e' ≤ e'') : ∀ x ∈ cs, e''.constants x.1 ≠ none := by
  intro x hx hn
  obtain ⟨ci, hci⟩ := (addFold_spec h).2.2.2.2.2 x hx
  rw [hle.1 hci] at hn; cases hn

theorem plain_rb_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (tys : List InductiveType) (hadd : b.add kp env = some env₁) :
    ∀ y ∈ rbNames kp (RBlock.plain b), (plainEnvK kp tys b env₁).constants y ≠ none := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  have l3 : e₃ ≤ plainEnvK kp tys b (BlockModel.iotaFold kp b e₃) :=
    (Nested.le_iotaFold _ _).trans (plainEnvK_le _ _ _)
  have l2 := (addFold_spec h3).2.2.1.trans l3
  have l1 := (addFold_spec h2).2.2.1.trans l2
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  intro y hy
  unfold Transfer.rbNames at hy
  rw [ite_eq_left (show (RBlock.plain b).tr.aux.isEmpty = true from rfl), hnt] at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | ⟨d, hd, rfl⟩
  · exact addFold_present h1 l1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · exact addFold_present h2 l2 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩)
  · exact addFold_present h3 l3 _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

theorem nested_rb_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested kp tr b nuser env = some env₁) (rec : List RBlock) (fams : List Fam) :
    ∀ y ∈ rbNames kp ({ b := b, nuser := nuser, tr := tr } : RBlock),
      (addCertified kp tr b nuser rec fams env₁).constants y ≠ none := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  have l3 : e₃ ≤ addCertified kp tr b nuser rec fams (Nested.nIotaFold kp tr b nuser e₃) :=
    (Nested.le_foldl_addDefEq _ _).trans (Nested.le_foldl_addDefEq _ _)
  have l2 := (addFold_spec h3).2.2.1.trans l3
  have l1 := (addFold_spec h2).2.2.1.trans l2
  intro y hy
  unfold Transfer.rbNames at hy
  rw [ite_eq_right (by simpa using haux)] at hy
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (⟨t, ht, rfl⟩ | ⟨c, ⟨t, ht, hc⟩, rfl⟩) | ⟨o, ho, rfl⟩
  · exact addFold_present h1 l1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · exact addFold_present h2 l2 _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩)
  · exact addFold_present h3 l3 _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

theorem addConst_self {e e' : VEnv} {x : Name} {ci : VConstant} (h : e.addConst x ci = some e') :
    e'.constants x = some ci := by
  unfold VEnv.addConst at h; split at h
  · cases h
  · cases h; simp

theorem Step.inv2 {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) : Inv2 kp base E' env' rec' := by
  have hle := h.le
  have hcm : ∀ {m}, hasCoreDecl E m = true → hasCoreDecl E' m = true := fun hm => h.hasCoreDecl_mono hm
  have old_names : ∀ r ∈ rec, ∀ y ∈ rbNames kp r, env'.constants y ≠ none ∧
      (base.constants y = none ∨ (r = neR ∧ hasCoreDecl E' `Nonempty = true)) :=
    fun r hr y hy => ⟨present_of_le hle (hJ.names r hr y hy).1,
      (hJ.names r hr y hy).2.imp_right fun h' => ⟨h'.1, hcm h'.2⟩⟩
  have old_defs : ∀ k ∈ E, ∀ y, declDefName k.decl = some y →
      env'.constants y ≠ none ∧ base.constants y = none :=
    fun k hk y hy => ⟨present_of_le hle (hJ.defs k hk y hy).1, (hJ.defs k hk y hy).2⟩
  cases h with
  | core hc hne =>
    refine ⟨?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rw [coreRecK_eq]; split
      · next hn =>
        intro r hr y hy
        rcases List.mem_append.mp hr with hr | hr
        · exact old_names r hr y hy
        · obtain rfl := List.mem_singleton.mp hr
          rw [rbNames_neR] at hy
          refine ⟨(neOk_spec hne hn).2 y hy, .inr ⟨rfl, ?_⟩⟩
          rw [hasCoreDecl_append, hasCoreDecl_single_ne hn, Bool.or_true]
      · exact old_names
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        rcases hc with h | ⟨v, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [h] at hy <;> cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        rw [hd] at hc
        rcases hc with h | ⟨v, h⟩ | ⟨lps', nps', t', h, hrow, -⟩
        · cases h
        · cases h
        · cases h; rw [List.mem_singleton.mp ht]; exact ⟨rfl, hrow⟩
  | defn hn hadd =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        exact fun h' => Option.some_ne_none _ ((addConst_self hadd).symm.trans h')
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | thm hn hadd he =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        subst he
        rw [foldl_addDefEq_constants, addConst_self hadd]
        exact Option.some_ne_none _
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | opaq hn hadd =>
    refine ⟨old_names, fun k hk y hy => ?_, fun k hk lps nps tys u hd => ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy
        simp only [declDefName, Option.some.injEq] at hy
        subst hy
        rw [← hn]
        refine ⟨?_, fresh_of_le hI.le (addConst_fresh hadd)⟩
        rw [addConst_self hadd]
        exact Option.some_ne_none _
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd
      · rw [List.mem_singleton.mp hk] at hd; cases hd
  | plain hnm hadd =>
    have hf := plain_fresh hadd
    refine ⟨fun r hr => ?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_names r hr
      · rw [List.mem_singleton.mp hr]
        exact fun y hy => ⟨plain_rb_present _ hadd y hy, .inl (fresh_of_le hI.le (hf.rbNames y hy))⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy; cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        exfalso
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        apply hb; rw [← he]
        exact fresh_of_le hI.le (hf.types t' (by rw [take_nuser rfl]; exact ht'))
  | nested haux _ hnm hnu hadd =>
    have hf := nested_fresh haux hadd
    refine ⟨fun r hr => ?_, fun k hk y hy => ?_, fun k hk lps nps tys u hd t ht hb => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact old_names r hr
      · rw [List.mem_singleton.mp hr]
        exact fun y hy => ⟨nested_rb_present haux hadd _ _ y hy, .inl (fresh_of_le hI.le (hf.rbNames y hy))⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact old_defs k hk y hy
      · rw [List.mem_singleton.mp hk] at hy; cases hy
    · rcases List.mem_append.mp hk with hk | hk
      · exact hJ.entCore k hk lps nps tys u hd t ht hb
      · rw [List.mem_singleton.mp hk] at hd
        cases hd
        exfalso
        obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
        apply hb; rw [← he]
        exact fresh_of_le hI.le (hf.types t' ht')

theorem Inv2.grow {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env env' rec} (hJ : Inv2 kp base E env rec) (h : env ≤ env') :
    Inv2 kp base E env' rec :=
  ⟨fun r hr y hy => ⟨present_of_le h (hJ.names r hr y hy).1, (hJ.names r hr y hy).2⟩,
   fun k hk y hy => ⟨present_of_le h (hJ.defs k hk y hy).1, (hJ.defs k hk y hy).2⟩, hJ.entCore⟩

theorem Steps.inv2 {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (h : Steps kp base E env rec) : Inv2 kp base E env rec := by
  induction h with
  | base => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | step hs h ih => exact h.inv2 hs.inv ih
  | grow _ hg ih => exact ih.grow hg.1

/-! ### Foreign names -/

/-- `x` is no definition's name and no record's name, and the records are plain or nested. -/
structure Foreign (kp : Soulgem.Spec.KProfile) (E : List KDecl) (rec : List RBlock) (x : Name) : Prop where
  defs : ∀ k ∈ E, declDefName k.decl ≠ some x
  names : ∀ r ∈ rec, x ∉ rbNames kp r
  shape : ∀ r ∈ rec, RShape r

theorem foreign_fresh {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {x : Name}
    (hx : env.constants x = none) : Foreign kp E rec x :=
  ⟨fun k hk h => (hJ.defs k hk x h).1 hx, fun r hr h => (hJ.names r hr x h).1 hx, fun r hr => (hI.recs r hr).1⟩

theorem foreign_base {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {x : Name}
    (hx : base.constants x ≠ none) (hne : x ∉ neNames ∨ hasCoreDecl E `Nonempty = false) : Foreign kp E rec x := by
  refine ⟨fun k hk h => hx (hJ.defs k hk x h).2, fun r hr h => ?_, fun r hr => (hI.recs r hr).1⟩
  rcases (hJ.names r hr x h).2 with hb | ⟨rfl, hc⟩
  · exact hx hb
  · rcases hne with hn | hn
    · exact hn h
    · rw [hn] at hc; cases hc

theorem defValOf_foreign {E : List KDecl} {x : Name} (h : ∀ k ∈ E, declDefName k.decl ≠ some x) :
    defValOf E x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have hk := h k (List.mem_append_right _ (.head _))
    have ih := ih fun k' hk' => h k' (List.mem_append_left _ hk')
    rw [defValOf_append]
    split
    · next v hv => rw [ite_eq_right (fun e => hk (by rw [hv]; simp [declDefName, e]))]; exact ih
    · next v hv => rw [ite_eq_right (fun e => hk (by rw [hv]; simp [declDefName, e]))]; exact ih
    · exact ih

theorem mem_rbNames_rec {kp : Soulgem.Spec.KProfile} {r : RBlock} (ha : r.tr.aux = []) {j : Nat} (hj : j < r.b.ntypes) :
    r.b.recName j ∈ rbNames kp r := by
  unfold Transfer.rbNames
  rw [ite_eq_left (List.isEmpty_iff.mpr ha)]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

theorem mem_rbNames_type {kp : Soulgem.Spec.KProfile} {r : RBlock} {t : SType} (ht : t ∈ r.b.types.take r.nuser) :
    t.name ∈ rbNames kp r := by
  unfold Transfer.rbNames
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem mem_rbNames_ctor {kp : Soulgem.Spec.KProfile} {r : RBlock} {t : SType} (ht : t ∈ r.b.types.take r.nuser) {c : SCtor}
    (hc : c ∈ t.ctors) : c.name ∈ rbNames kp r := by
  unfold Transfer.rbNames
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩))

theorem mem_rbNames_nested {kp : Soulgem.Spec.KProfile} {r : RBlock} (ha : r.tr.aux ≠ []) {o : RecOut} (ho : o ∈ nestedRecs kp r.tr r.b r.nuser) :
    o.name ∈ rbNames kp r := by
  unfold Transfer.rbNames
  rw [ite_eq_right (by simpa using ha)]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

theorem mem_rbNames_urec {kp : Soulgem.Spec.KProfile} {r : RBlock} (ha : r.tr.aux ≠ []) {j : Nat} (hj : j < r.b.ntypes)
    (hju : j < r.nuser) : r.b.recName j ∈ rbNames kp r := by
  obtain ⟨o, ho, he⟩ := nestedRecs_urec (kp := kp) (tr := r.tr) hj hju
  exact he ▸ mem_rbNames_nested ha ho

theorem rec_mem_rbNames_of_smallCond {r : RBlock} {tys : List InductiveType} {nps : Nat}
    (hc : smallCond km r tys nps = true) {t : InductiveType} (ht : t ∈ tys) : Name.str t.name "rec" ∈ rbNames km.prof r := by
  rcases smallCond_cases hc with ⟨ha, hn⟩ | ⟨ha, hn⟩
  · obtain ⟨t', ht', he⟩ := name_mem_of_map hn ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
    have hjt : j < r.b.types.length := by simp only [List.length_take] at hj; omega
    have hrn : r.b.recName j = .str t.name "rec" := by
      rw [List.getElem_take] at he
      simp only [SBlock.recName, getElem!_pos r.b.types j hjt, he]
    exact hrn ▸ mem_rbNames_urec ha (by unfold SBlock.ntypes; exact hjt)
      (by simp only [List.length_take] at hj; omega)
  · obtain ⟨t', ht', he⟩ := name_mem_of_map hn ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
    have hrn : r.b.recName j = .str t.name "rec" := by
      simp only [SBlock.recName, getElem!_pos r.b.types j hj, he]
    exact hrn ▸ mem_rbNames_rec ha (by unfold SBlock.ntypes; exact hj)

theorem smallRec_foreign {E : List KDecl} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames km.prof r) :
    smallRec km E rec x = false := by
  unfold smallRec
  rw [List.any_eq_false]
  intro d _ hd
  split at hd
  · obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hxt, hr⟩ := hc
    obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hr
    exact hx r hr (hxt ▸ rec_mem_rbNames_of_smallCond hcr ht)
  · cases hd

theorem iotaOfPlain_foreign {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    iotaOfPlain kp s ir rec x = none := by
  unfold iotaOfPlain
  rw [List.findSome?_eq_none_iff]
  intro r hr
  split
  · rfl
  · next hpl =>
    have ha : r.tr.aux = [] := by
      cases h1 : r.tr.types.isEmpty <;> cases h2 : r.tr.aux.isEmpty <;> simp_all
    rw [List.findSome?_eq_none_iff]
    intro d hd
    rw [ite_eq_right]
    intro he
    apply hx r hr
    rw [← beq_iff_eq.mp he]
    exact mem_rbNames_rec ha (List.mem_range.mp hd)

theorem iotaOfNested_foreign {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    iotaOfNested kp s ir rec x = none :=
  iotaOfNested_none fun r hr ha _o ho he => hx r hr (he ▸ mem_rbNames_nested ha ho)

theorem iotaOf_foreign {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    iotaOf kp s ir rec x = none := by
  unfold iotaOf; rw [iotaOfPlain_foreign hx, iotaOfNested_foreign hx]; rfl

theorem ctorParamsOf_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {x : Name} (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    ctorParamsOf rec x = none := by
  unfold ctorParamsOf
  rw [List.findSome?_eq_none_iff]
  intro r hr
  rw [ite_eq_right]
  intro hc
  obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hc
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hc
  exact hx r hr (beq_iff_eq.mp he ▸ mem_rbNames_ctor ht hc)

theorem siteOfBlock_foreign {kp : Soulgem.Spec.KProfile} {r : RBlock} (hs : RShape r) {S : Name} (hx : S ∉ rbNames kp r) :
    siteOfBlock kp S r = none := by
  unfold siteOfBlock
  split
  · next hpl =>
    have ha : r.tr.aux = [] := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hpl; exact hpl.1.2
    split
    · next t ht =>
      split
      · next hc =>
        exfalso
        have htn : t.name = S := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
        apply hx
        rw [← htn]
        apply mem_rbNames_type
        rw [hs.plain_take ha, ht]; exact List.mem_singleton_self t
      · rfl
    · rfl
  · rfl

theorem msiteOfBlock_foreign {kp : Soulgem.Spec.KProfile} {r : RBlock} {S : Name} (hx : S ∉ rbNames kp r) : msiteOfBlock kp S r = none := by
  unfold msiteOfBlock
  split
  · rfl
  · split
    · next j hj =>
      exfalso
      have hp := List.find?_some hj
      have hjr := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
      obtain ⟨t, htj, htn⟩ := hp
      apply hx
      rw [← htn]
      apply mem_rbNames_type
      have : (r.b.types.take r.nuser)[j]? = some t := by rw [List.getElem?_take, ite_eq_left hjr, htj]
      exact List.mem_of_getElem? this
    · rfl

theorem piSiteOfBlock_foreign {kp : Soulgem.Spec.KProfile} {r : RBlock} {S : Name} (hx : S ∉ rbNames kp r) : piSiteOfBlock kp S r = none := by
  unfold piSiteOfBlock
  split
  · next j hj =>
    exfalso
    have hp := List.find?_some hj
    have hjr := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
    obtain ⟨t, htj, htn⟩ := hp
    apply hx
    rw [← htn]
    apply mem_rbNames_type
    have : (r.b.types.take r.nuser)[j]? = some t := by rw [List.getElem?_take, ite_eq_left hjr, htj]
    exact List.mem_of_getElem? this
  · rfl

theorem piSiteOf_congr {kp : Soulgem.Spec.KProfile} {rec rec' : List RBlock} {S : Name}
    (hsa : siteOfAll kp (fun _ => true) rec' S = siteOfAll kp (fun _ => true) rec S)
    (hf : rec'.findSome? (piSiteOfBlock kp S) = rec.findSome? (piSiteOfBlock kp S)) :
    piSiteOf kp (fun _ => true) rec' S = piSiteOf kp (fun _ => true) rec S := by
  unfold piSiteOf; rw [hsa, hf]

theorem piFind_append_foreign {kp : Soulgem.Spec.KProfile} {rec l : List RBlock} {S : Name} (hx : ∀ r ∈ rec, S ∉ rbNames kp r) :
    (rec ++ l).findSome? (piSiteOfBlock kp S) = l.findSome? (piSiteOfBlock kp S) := by
  rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => piSiteOfBlock_foreign (hx r hr)]
  rfl

theorem piFind_snoc_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {r : RBlock} {S : Name} (hx : S ∉ rbNames kp r) :
    (rec ++ [r]).findSome? (piSiteOfBlock kp S) = rec.findSome? (piSiteOfBlock kp S) := by
  rw [List.findSome?_append, List.findSome?_cons, piSiteOfBlock_foreign hx]
  simp only [List.findSome?_nil, Option.or_none]

theorem piSiteOf_nil {kp : Soulgem.Spec.KProfile} (S : Name) : piSiteOf kp (fun _ => true) [] S = none := by
  unfold piSiteOf; split <;> rfl

theorem piSiteOf_none_of_indOf {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {x : Name} (h : indOf rec x = none) :
    piSiteOf kp (fun _ => true) rec x = none := by
  have hf : rec.findSome? (piSiteOfBlock kp x) = none := by
    unfold indOf RBlock.find at h
    rw [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
    rw [List.findSome?_eq_none_iff]
    intro r hr
    have h1 := h r hr
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h1
    unfold piSiteOfBlock
    split
    · next j hj =>
      exfalso
      have hp := List.find?_some hj
      simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
      obtain ⟨t, htj, htn⟩ := hp
      apply h1 j (List.mem_of_find?_eq_some hj)
      rw [getElem!_def, htj, htn]; exact beq_self_eq_true _
    · rfl
  unfold piSiteOf; split
  · rfl
  · exact hf

theorem siteOf_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, S ∉ rbNames kp r) :
    siteOf kp (fun _ => true) rec S = siteOf kp (fun _ => true) [] S := by
  unfold siteOf
  split; · rfl
  split; · rfl
  rw [List.findSome?_eq_none_iff.mpr fun r hr => siteOfBlock_foreign (hs r hr) (hx r hr)]
  rfl

theorem Step.siteOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') {S : Name}
    (hS : Kept E env S) : siteOf kp (fun _ => true) rec' S = siteOf kp (fun _ => true) rec S ∧ siteOfAll kp (fun _ => true) rec' S = siteOfAll kp (fun _ => true) rec S := by
  obtain ⟨_, _, hr | ⟨r, rfl, hf⟩⟩ := h.shape
  · subst hr; exact ⟨rfl, rfl⟩
  · have hn : S ∉ rbNames kp r := hf.not_mem hS
    have h1 : siteOf kp (fun _ => true) (rec ++ [r]) S = siteOf kp (fun _ => true) rec S := by
      unfold siteOf
      split; · rfl
      split; · rfl
      rw [List.findSome?_append, List.findSome?_cons, siteOfBlock_foreign hf.1 hn]
      simp only [List.findSome?_nil, Option.or_none]
    refine ⟨h1, ?_⟩
    unfold siteOfAll
    rw [h1, List.findSome?_append, List.findSome?_cons, msiteOfBlock_foreign hn]
    simp only [List.findSome?_nil, Option.or_none]

theorem Step.piSiteOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') {S : Name}
    (hS : Kept E env S) : piSiteOf kp (fun _ => true) rec' S = piSiteOf kp (fun _ => true) rec S := by
  obtain ⟨_, _, hr | ⟨r, rfl, hf⟩⟩ := h.shape
  · subst hr; rfl
  · exact piSiteOf_congr (h.siteOf_eq hS).2 (piFind_snoc_foreign (hf.not_mem hS))

theorem siteOfAll_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, S ∉ rbNames kp r) : siteOfAll kp (fun _ => true) rec S = siteOfAll kp (fun _ => true) [] S := by
  unfold siteOfAll
  rw [siteOf_foreign hs hx, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hx r hr)]
  rfl

theorem piSiteOf_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {S : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, S ∉ rbNames kp r) : piSiteOf kp (fun _ => true) rec S = piSiteOf kp (fun _ => true) [] S :=
  piSiteOf_congr (siteOfAll_foreign hs hx) (by
    rw [List.findSome?_eq_none_iff.mpr fun r hr => piSiteOfBlock_foreign (hx r hr)]; rfl)

/-! ### Core names -/

def typeDeps (c : Name) : List Name :=
  if c = `propext then [`Iff, `Eq]
  else if c = `Classical.choice then [`Nonempty]
  else if c = `Quot.lift ∨ c = `Quot.sound then [`Eq]
  else []

/-- The names `typeDeps` gates. -/
def gatedNames : List Name := [`propext, `Classical.choice, `Quot.lift, `Quot.sound]

theorem typeDeps_mem {c m : Name} (h : m ∈ typeDeps c) : c ∈ gatedNames := by
  unfold typeDeps at h
  split at h
  · next hc => subst hc; decide
  split at h
  · next hc => subst hc; decide
  split at h
  · next hc => rcases hc with rfl | rfl <;> decide
  · nomatch h

def HBase (base : VEnv) : Prop :=
  (∀ c ∈ coreNames ++ gatedNames, base.constants c ≠ none) ∧ ∀ x, AuxName x → base.constants x = none

theorem coreAt_of_hbase {base : VEnv} (hb : HBase base) : coreAt base = fun _ => true :=
  coreAt_of_holds fun n hn => hb.1 n (by
    simp only [gateNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide)

theorem recViewG_open {E : List KDecl} {rec : List RBlock} : recViewG km (fun _ => true) E rec = recView km E rec := rfl

theorem recView_core {E : List KDecl} {rec : List RBlock} : (recView km E rec).core = fun _ => true := rfl

theorem hbase_quot {base : VEnv} (hb : HBase base) (hq : ∀ c ∈ quotNamesK, base.constants c = none) : False :=
  hb.1 `Quot.lift (by decide) (hq _ (by decide))

theorem coreDep_mem {c m : Name} (h : coreDep c = some m) : c ∈ coreNames := by
  unfold coreDep at h
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  split at h
  · next hc => rcases hc with rfl | rfl | rfl <;> decide
  cases h

theorem coreIotaOf_some {c : Name} {I : IotaK} (h : coreIotaOf c = some I) : c ∈ coreNames := by
  refine Classical.byContradiction fun hm => ?_
  have hf : ∀ n : Name, Name.str n "rec" ∈ coreNames → (c == Name.str n "rec") = false := by
    intro n hn
    cases hb : (c == Name.str n "rec")
    · rfl
    · exact absurd (beq_iff_eq.mp hb ▸ hn) hm
  unfold coreIotaOf at h
  simp only [coreIotaRows, List.findSome?_cons, List.findSome?_nil, hf `Eq (by decide), hf `Iff (by decide),
    hf `Nonempty (by decide)] at h
  simp at h

theorem coreIota_none {E : List KDecl} {c : Name} (hn : coreIotaOf c = none) : coreIota (fun _ => true) E c = none := by
  unfold coreIota
  split
  · split
    · simp_all
    · rfl
  · rfl

theorem coreIota_congr {E E' : List KDecl} {c : Name}
    (h : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m) : coreIota (fun _ => true) E' c = coreIota (fun _ => true) E c := by
  cases hn : coreIotaOf c with
  | none => rw [coreIota_none hn, coreIota_none hn]
  | some I =>
    have hm := coreIotaOf_some hn
    simp only [coreNames, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (show (if hasCoreDecl E' `Eq then _ else _) = (if hasCoreDecl E `Eq then _ else _)
         rw [h `Eq (by decide)])
      | (show (if hasCoreDecl E' `Iff then _ else _) = (if hasCoreDecl E `Iff then _ else _)
         rw [h `Iff (by decide)])
      | (show (if hasCoreDecl E' `Nonempty then _ else _) = (if hasCoreDecl E `Nonempty then _ else _)
         rw [h `Nonempty (by decide)])

theorem beq_false_of_ne' {a b : Name} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (beq_iff_eq.mp hb) h

theorem coreCtorParams_unfold (E : List KDecl) (c : Name) : coreCtorParams (fun _ => true) E c =
    ((if (c == `Eq.refl && hasCoreDecl E `Eq) = true then some 2 else none).orElse fun _ =>
      (if (c == `Iff.intro && hasCoreDecl E `Iff) = true then some 2 else none).orElse fun _ =>
      (if (c == `Nonempty.intro && hasCoreDecl E `Nonempty) = true then some 1 else none)) := by
  unfold coreCtorParams
  simp only [coreIotaRows, List.findSome?_cons, List.findSome?_nil]
  have e1 : coreRecRule `Eq = some (`Eq.refl, 0, Core.Eq_rec_iota0.rhs) := rfl
  have e2 : coreRecRule `Iff = some (`Iff.intro, 2, Core.Iff_rec_iota0.rhs) := rfl
  have e3 : coreRecRule `Nonempty = some (`Nonempty.intro, 1, Core.Nonempty_rec_iota0.rhs) := rfl
  rw [e1, e2, e3]
  simp only [Bool.true_and]
  cases (c == `Eq.refl && hasCoreDecl E `Eq) <;> cases (c == `Iff.intro && hasCoreDecl E `Iff) <;>
    cases (c == `Nonempty.intro && hasCoreDecl E `Nonempty) <;> rfl

theorem coreCtorParams_some {E : List KDecl} {c : Name} {n : Nat} (h : coreCtorParams (fun _ => true) E c = some n) :
    c = `Eq.refl ∨ c = `Iff.intro ∨ c = `Nonempty.intro := by
  refine Classical.byContradiction fun hm => ?_
  have n1 : c ≠ `Eq.refl := fun e => hm (.inl e)
  have n2 : c ≠ `Iff.intro := fun e => hm (.inr (.inl e))
  have n3 : c ≠ `Nonempty.intro := fun e => hm (.inr (.inr e))
  rw [coreCtorParams_unfold, beq_false_of_ne' n1, beq_false_of_ne' n2, beq_false_of_ne' n3] at h
  simp at h

theorem coreCtorParams_congr {E E' : List KDecl} {c : Name}
    (h : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m) :
    coreCtorParams (fun _ => true) E' c = coreCtorParams (fun _ => true) E c := by
  have d1 : ((`Eq.refl : Name) == `Iff.intro) = false := by decide
  have d2 : ((`Eq.refl : Name) == `Nonempty.intro) = false := by decide
  have d3 : ((`Iff.intro : Name) == `Eq.refl) = false := by decide
  have d4 : ((`Iff.intro : Name) == `Nonempty.intro) = false := by decide
  have d5 : ((`Nonempty.intro : Name) == `Eq.refl) = false := by decide
  have d6 : ((`Nonempty.intro : Name) == `Iff.intro) = false := by decide
  by_cases hc : c = `Eq.refl ∨ c = `Iff.intro ∨ c = `Nonempty.intro
  · rcases hc with rfl | rfl | rfl <;> simp only [coreCtorParams_unfold, d1, d2, d3, d4, d5, d6, Bool.false_and]
    · rw [h `Eq (by decide)]
    · rw [h `Iff (by decide)]
    · rw [h `Nonempty (by decide)]
  · cases h1 : coreCtorParams (fun _ => true) E' c with
    | some n => exact absurd (coreCtorParams_some h1) hc
    | none =>
      cases h2 : coreCtorParams (fun _ => true) E c with
      | some n => exact absurd (coreCtorParams_some h2) hc
      | none => rfl

/-- The parameter count `coreShape` gives a core type. -/
def coreNps (c : Name) : Option Nat := (coreShape.find? (·.1 == c)).map (·.2.1)

theorem coreShape_row {n : Name} {a : Nat} {l : List Name} (h : (n, a, l) ∈ coreShape) :
    coreNps n = some a ∧ coreDep n = some n := by
  simp only [coreShape, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem indParamsOf_append (ds : List Declaration) (d : Declaration) (c : Name) :
    indParamsOf (ds ++ [d]) c = (match d with
      | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else indParamsOf ds c
      | _ => indParamsOf ds c) := by
  unfold indParamsOf
  rw [List.foldl_append]
  cases d <;> rfl

theorem indParamsOf_base {base : VEnv} {E : List KDecl}
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    {c : Name} (hc : base.constants c ≠ none) :
    indParamsOf (E.map KDecl.decl) c = if hasCoreDecl E c then coreNps c else none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hJ k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indParamsOf_append, hasCoreDecl_append]
    rcases k with ⟨d, rs⟩
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only
      split
      · next hany =>
        obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hany
        have he := beq_iff_eq.mp he
        obtain ⟨rfl, hrow⟩ := hJ _ (List.mem_append_right _ (.head _)) lps nps tys u rfl t ht
          (by rw [he]; exact hc)
        rw [he] at hrow
        have hh : hasCoreDecl [⟨.inductDecl lps nps [t] u, rs⟩] c = true := by simp [hasCoreDecl, he]
        rw [hh, Bool.or_true, ite_eq_left rfl, (coreShape_row hrow).1]
      · next hany =>
        have h1 : hasCoreDecl [⟨.inductDecl lps nps tys u, rs⟩] c = false := by
          rcases tys with _ | ⟨t, _ | ⟨t2, tl⟩⟩
          · rfl
          · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true] at hany
            simp only [hasCoreDecl, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
            exact hany
          · rfl
        rw [h1, Bool.or_false, ih]
    | _ => simp only [hasCoreDecl_single, Bool.or_false, ih]

theorem indKOf_append (ds : List Declaration) (d : Declaration) (c : Name) :
    indKOf (ds ++ [d]) c = (match d with
      | .inductDecl lps nps tys _ => match tys.find? (·.name == c) with
        | some t => some { lps, nparams := nps, all := tys.map (·.name), type := t.type,
                           ctors := t.ctors.map fun c => (c.name, c.type) }
        | none => indKOf ds c
      | _ => indKOf ds c) := by
  unfold indKOf
  rw [List.foldl_append]
  cases d <;> rfl

theorem indKOf_append_other (ds : List Declaration) (d : Declaration) {c : Name}
    (h : ∀ lps nps tys u, d = .inductDecl lps nps tys u → (tys.any fun t => t.name == c) = false) :
    indKOf (ds ++ [d]) c = indKOf ds c := by
  rw [indKOf_append]
  cases d with
  | inductDecl lps nps tys u =>
    dsimp only
    rw [List.find?_eq_none.mpr fun t ht he => by
      have := List.any_eq_false.mp (h lps nps tys u rfl) t ht; exact this he]
  | _ => rfl

theorem indKOf_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) : indKOf (E.map KDecl.decl) x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hent k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indKOf_append_other _ _ fun lps nps tys u hd => List.any_eq_false.mpr
      fun t ht he => hent _ (List.mem_append_right _ (.head _)) lps nps tys u hd t ht (beq_iff_eq.mp he ▸ hx), ih]

/-! ## Part 5: a step keeps every reader at the names it is asked to keep (`Step.same`) -/

/-- The readers `Agree` and `notNested` take, equal at `P` between two states. -/
structure Same (km : Soulgem.SpecK.KMode) (P : Name → Prop) (E : List KDecl) (rec : List RBlock) (E' : List KDecl) (rec' : List RBlock) :
    Prop where
  look : ∀ c, P c → defValOf E' c = defValOf E c
  small : ∀ c, P c → smallRec km E' rec' c = smallRec km E rec c
  iota : ∀ c, P c → (recView km E' rec').iota c = (recView km E rec).iota c
  ctor : ∀ c, P c → (recView km E' rec').ctor c = (recView km E rec).ctor c
  site : ∀ c, P c → siteOf km.prof (fun _ => true) rec' c = siteOf km.prof (fun _ => true) rec c
  siteAll : ∀ c, P c → siteOfAll km.prof (fun _ => true) rec' c = siteOfAll km.prof (fun _ => true) rec c
  np : ∀ c, P c → indParamsOf (E'.map KDecl.decl) c = indParamsOf (E.map KDecl.decl) c
  ind : ∀ c, P c → indOf rec' c = indOf rec c
  indK : ∀ c, P c → indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c
  piSite : ∀ c, P c → piSiteOf km.prof (fun _ => true) rec' c = piSiteOf km.prof (fun _ => true) rec c

theorem Same.refl (P : Name → Prop) (E : List KDecl) (rec : List RBlock) : Same km P E rec E rec :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Same.trans {P : Name → Prop} {E₁ E₂ E₃ : List KDecl} {r₁ r₂ r₃ : List RBlock} (h₁ : Same km P E₁ r₁ E₂ r₂)
    (h₂ : Same km P E₂ r₂ E₃ r₃) : Same km P E₁ r₁ E₃ r₃ :=
  ⟨fun c hc => (h₂.look c hc).trans (h₁.look c hc), fun c hc => (h₂.small c hc).trans (h₁.small c hc),
   fun c hc => (h₂.iota c hc).trans (h₁.iota c hc), fun c hc => (h₂.ctor c hc).trans (h₁.ctor c hc),
   fun c hc => (h₂.site c hc).trans (h₁.site c hc), fun c hc => (h₂.siteAll c hc).trans (h₁.siteAll c hc),
   fun c hc => (h₂.np c hc).trans (h₁.np c hc), fun c hc => (h₂.ind c hc).trans (h₁.ind c hc),
   fun c hc => (h₂.indK c hc).trans (h₁.indK c hc), fun c hc => (h₂.piSite c hc).trans (h₁.piSite c hc)⟩

theorem Same.symm {P : Name → Prop} {E E' : List KDecl} {rec rec' : List RBlock} (h : Same km P E rec E' rec') :
    Same km P E' rec' E rec :=
  ⟨fun c hc => (h.look c hc).symm, fun c hc => (h.small c hc).symm, fun c hc => (h.iota c hc).symm,
   fun c hc => (h.ctor c hc).symm, fun c hc => (h.site c hc).symm, fun c hc => (h.siteAll c hc).symm,
   fun c hc => (h.np c hc).symm, fun c hc => (h.ind c hc).symm, fun c hc => (h.indK c hc).symm,
   fun c hc => (h.piSite c hc).symm⟩

theorem Same.mono {P Q : Name → Prop} (hPQ : ∀ c, Q c → P c) {E E' : List KDecl} {rec rec' : List RBlock}
    (h : Same km P E rec E' rec') : Same km Q E rec E' rec' :=
  ⟨fun c hc => h.look c (hPQ c hc), fun c hc => h.small c (hPQ c hc), fun c hc => h.iota c (hPQ c hc),
   fun c hc => h.ctor c (hPQ c hc), fun c hc => h.site c (hPQ c hc), fun c hc => h.siteAll c (hPQ c hc),
   fun c hc => h.np c (hPQ c hc), fun c hc => h.ind c (hPQ c hc), fun c hc => h.indK c (hPQ c hc),
   fun c hc => h.piSite c (hPQ c hc)⟩

theorem findSome?_append_none {α β : Type} {f : α → Option β} {l₂ : List α} (h : l₂.findSome? f = none) :
    ∀ l₁ : List α, (l₁ ++ l₂).findSome? f = l₁.findSome? f
  | [] => h
  | a :: l => by rw [List.cons_append, List.findSome?_cons, List.findSome?_cons, findSome?_append_none h l]

theorem not_mem_rbNames_of_present {kp : Soulgem.Spec.KProfile} {env : VEnv} {r : RBlock} (hr : RFresh kp env r) {x : Name}
    (hx : env.constants x ≠ none) : ∀ r' ∈ [r], x ∉ rbNames kp r' := by
  intro r' hr' hm
  rw [List.mem_singleton.mp hr'] at hm
  exact hx (hr.rbNames x hm)

theorem iotaOfPlain_append_fresh {kp : Soulgem.Spec.KProfile} {r : RBlock} {x : Name} (hxr : x ∉ rbNames kp r) (s ir : Name → Bool)
    (rec : List RBlock) : iotaOfPlain kp s ir (rec ++ [r]) x = iotaOfPlain kp s ir rec x := by
  have h := iotaOfPlain_foreign (s := s) (ir := ir) (rec := [r])
    fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hxr
  unfold iotaOfPlain at h ⊢
  exact findSome?_append_none h rec

theorem ctorParamsOf_append_fresh {kp : Soulgem.Spec.KProfile} {r : RBlock} {x : Name} (hxr : x ∉ rbNames kp r) (rec : List RBlock) :
    ctorParamsOf (rec ++ [r]) x = ctorParamsOf rec x := by
  have h := ctorParamsOf_foreign (rec := [r]) fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hxr
  unfold ctorParamsOf at h ⊢
  exact findSome?_append_none h rec

theorem Step.newShape {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') :
    rec' = rec ∨ ∃ r, rec' = rec ++ [r] ∧ RNew kp E env r := by
  obtain ⟨_, _, h⟩ := h.shape
  exact h

theorem RShape.getElem_mem_take {r : RBlock} (hs : RShape r) {d : Nat} (hd : d < r.nuser) :
    r.b.types[d]! ∈ r.b.types.take r.nuser := by
  have hle : r.nuser ≤ r.b.types.length := by
    rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
  have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
  have hm := List.getElem_mem hdt'
  rw [List.getElem_take] at hm
  rw [getElem!_pos r.b.types d (by omega)]
  exact hm

theorem find_some_spec {rec : List RBlock} {x : Name} {r : RBlock} {d : Nat}
    (h : RBlock.find rec x = some (r, d)) : r ∈ rec ∧ d < r.nuser ∧ (r.b.types[d]!).name = x := by
  unfold RBlock.find at h
  obtain ⟨r', hr', hrd⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.mp hrd
  cases he
  have hn := List.find?_some hd'
  exact ⟨hr', List.mem_range.mp (List.mem_of_find?_eq_some hd'), beq_iff_eq.mp hn⟩

theorem findSome?_congr'' {α β : Type} {f g : α → Option β} {P : β → Prop} {l : List α}
    (h : ∀ a ∈ l, (∀ b, f a = some b → P b) → g a = f a) (hP : ∀ b, l.findSome? f = some b → P b) :
    l.findSome? g = l.findSome? f :=
  findSome?_congr' (fun a ha hn => (h a ha fun b hb => by rw [hn] at hb; cases hb).trans hn)
    fun b hb a ha hf => (h a ha fun b' hb' => by rw [hf] at hb'; cases hb'; exact hP b hb).trans hf

theorem filterMap_congr_good {α : Type} {Q : Name → Prop} {f g : α → Option (Name × Nat × Expr)} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ y, f a = some y → Good Q y.2.2 → g a = some y) → (∀ a ∈ l, f a = none → g a = none) →
      (∀ q ∈ l.filterMap f, Good Q q.2.2) → l.filterMap g = l.filterMap f
  | [], _, _, _ => rfl
  | a :: l, h1, h2, h3 => by
    rw [List.filterMap_cons, List.filterMap_cons]
    have ih := filterMap_congr_good (l := l) (fun b hb => h1 b (.tail _ hb)) (fun b hb => h2 b (.tail _ hb))
    cases hf : f a with
    | none => rw [h2 a (.head _) hf]; exact ih fun q hq => h3 q (by rw [List.filterMap_cons, hf]; exact hq)
    | some y =>
      have hy : Good Q y.2.2 := h3 y (by rw [List.filterMap_cons, hf]; exact .head _)
      rw [h1 a (.head _) y hf hy, ih fun q hq => h3 q (by rw [List.filterMap_cons, hf]; exact .tail _ hq)]

theorem iotaOfNested_congr {kp : Soulgem.Spec.KProfile} {s s' ir ir' : Name → Bool} {R T : List RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name}
    (hir : ∀ r ∈ R, ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ r ∈ R, ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us →
      indFactsOf ir' (R ++ T) C = indFactsOf ir R C)
    (hT : ∀ r ∈ T, x ∉ rbNames kp r)
    (hg : ∀ I, iotaOfNested kp s ir R x = some I → ∀ q ∈ I.rules, Good Q q.2.2) (hx : s' x = s x) :
    iotaOfNested kp s' ir' (R ++ T) x = iotaOfNested kp s ir R x := by
  unfold iotaOfNested at hg ⊢
  rw [hx]
  rw [List.findSome?_append, (List.findSome?_eq_none_iff (l := T)).mpr ?hT, Option.or_none]
  case hT =>
    intro r hr
    split
    · rfl
    · next ha =>
      dsimp only
      split
      · rfl
      · rw [List.findSome?_eq_none_iff]
        intro d hd
        simp only [bind, Option.bind]
        cases ho : (nestedRecs kp r.tr r.b r.nuser)[d]? with
        | none => rfl
        | some o =>
          simp only [guard]
          have hne : o.name ≠ x := fun he => hT r hr (he ▸ mem_rbNames_nested (by simpa using ha)
            (List.mem_of_getElem? ho))
          rw [ite_eq_right (by simp only [beq_iff_eq]; exact hne)]
          rfl
  refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hg
  intro r hr hP
  split
  · rfl
  · next ha =>
    dsimp only at hP ⊢
    rw [ite_eq_right (by simpa using ha)] at hP
    split
    · rfl
    · next hn =>
      rw [ite_eq_right hn] at hP
      refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hP
      intro d hd hPd
      simp only [bind, Option.bind] at hPd ⊢
      revert hPd
      cases (nestedRecs kp r.tr r.b r.nuser)[d]? with
      | none => intro; rfl
      | some o =>
        simp only
        cases (guard ((o.name == x) = true) : Option Unit) with
        | none => intro; rfl
        | some u =>
          simp only
          cases ht : r.b.types[d]? with
          | none => intro; rfl
          | some t =>
            simp only
            split
            · next hdn =>
              intro hPd
              have hg' := hPd _ rfl
              rw [hir r hr d hdn t ht]
              congr 2
              refine filterMap_congr_good ?_ ?_ hg'
              · intro q _ y hy hgy
                revert hy
                cases o.rules[q]? with
                | none => intro hy; cases hy
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro hy; cases hy
                  | some sc =>
                    simp only [Option.some.injEq]
                    intro hy; subst hy
                    rw [toExprK_congr hs hgy]
              · intro q _ hy
                revert hy
                cases o.rules[q]? with
                | none => intro; rfl
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro; rfl
                  | some sc => intro hy; cases hy
            · cases ha' : r.tr.aux[d - r.nuser]? with
              | none => intro; rfl
              | some a =>
                simp only
                have ham := List.mem_of_getElem? ha'
                cases hh : (headArgs a.key).fst with
                | const C us =>
                  simp only
                  rw [hin r hr a ham C us hh]
                  cases indFactsOf ir R C with
                  | none => intro; rfl
                  | some p =>
                      obtain ⟨np, sl⟩ := p
                      simp only
                      intro hPd
                      have hg' := hPd _ rfl
                      congr 2
                      refine filterMap_congr_good ?_ ?_ hg'
                      · intro q _ y hy hgy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro hy; cases hy
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro hy; cases hy
                          | some sc =>
                            simp only [Option.some.injEq]
                            intro hy; subst hy
                            rw [toExprK_congr hs hgy]
                      · intro q _ hy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro; rfl
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro; rfl
                          | some sc => intro hy; cases hy
                | _ => intro; rfl

theorem Inv.auxHead_present {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {r : RBlock} (hr : r ∈ rec) {a : Aux} (ha : a ∈ r.tr.aux) {C : Name} {us : List VLevel}
    (hh : (headArgs a.key).1 = .const C us) : env.constants C ≠ none := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨C', us', hh', hf⟩ := hI.auxHead i hi a ha
  rw [hh] at hh'
  cases hh'
  obtain ⟨⟨r1, d⟩, hfd⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hr1, hd, hn⟩ := find_some_spec hfd
  have hr1' : r1 ∈ rec := List.mem_of_mem_take hr1
  have := ((hI.recs r1 hr1').2 _ ((hI.recs r1 hr1').1.getElem_mem_take hd)).2
  rwa [hn] at this

theorem isRecK_append_foreign (E : List KDecl) (k : KDecl) {J : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ J) :
    isRecK (E ++ [k]) J = isRecK E J := by
  unfold isRecK
  rw [List.map_append, findSome?_append_none]
  rcases k with ⟨d, rs⟩
  cases d with
  | inductDecl lps nps tys u =>
    have hn : tys.any (·.name == J) = false := by
      rw [List.any_eq_false]; intro t ht; simpa using h lps nps tys u rfl t ht
    simp only [List.map_cons, List.map_nil, List.findSome?_cons, List.findSome?_nil, hn, Bool.false_eq_true,
      ↓reduceIte]
  | _ => simp

theorem findSome?_append_isSome {α β : Type} {f : α → Option β} {l₁ l₂ : List α} (h : (l₁.findSome? f).isSome) :
    (l₁ ++ l₂).findSome? f = l₁.findSome? f := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [List.findSome?_append, hv]; rfl

theorem isRecK_append_core (E : List KDecl) (k : KDecl) {J : Name} (h : hasCoreDecl E J = true) :
    isRecK (E ++ [k]) J = isRecK E J := by
  unfold isRecK
  rw [List.map_append, findSome?_append_isSome]
  rw [List.findSome?_isSome_iff]
  obtain ⟨d, hd, hdJ⟩ := List.any_eq_true.mp h
  refine ⟨d, hd, ?_⟩
  split at hdJ
  · simp_all
  · cases hdJ

theorem Step.isRecK_of {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') {J : Name}
    (hp : env.constants J ≠ none) (hc : base.constants J ≠ none → coreDep J = some J → hasCoreDecl E J = true) :
    isRecK E' J = isRecK E J := by
  cases h with
  | core hcl _ =>
    rcases hcl with hq | ⟨v, hv⟩ | ⟨lps, nps, t, hd, hrow, hb⟩
    · exact isRecK_append_foreign E _ fun _ _ _ _ hd' => by rw [hq] at hd'; cases hd'
    · exact isRecK_append_foreign E _ fun _ _ _ _ hd' => by rw [hv] at hd'; cases hd'
    · by_cases hJ : t.name = J
      · subst hJ; exact isRecK_append_core E _ (hc hb (coreShape_row hrow).2)
      · refine isRecK_append_foreign E _ fun _ _ _ _ hd' t' ht' => ?_
        rw [hd] at hd'; cases hd'
        rw [List.mem_singleton.mp ht']; exact hJ
  | defn | thm | opaq => exact isRecK_append_foreign E _ fun _ _ _ _ hd' => nomatch hd'
  | plain hnm hadd =>
    refine isRecK_append_foreign E _ fun _ _ _ _ hd' t ht hJ => ?_
    cases hd'
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
    apply hp; rw [← hJ, ← he]
    exact (plain_fresh hadd).types t' (by rw [take_nuser rfl]; exact ht')
  | nested haux _ hnm _ hadd =>
    refine isRecK_append_foreign E _ fun _ _ _ _ hd' t ht hJ => ?_
    cases hd'
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm ht
    apply hp; rw [← hJ, ← he]
    exact (nested_fresh haux hadd).types t' ht'

theorem Step.isRecK_rec {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {r : RBlock} (hr : r ∈ rec) {t : SType}
    (ht : t ∈ r.b.types.take r.nuser) : isRecK E' t.name = isRecK E t.name :=
  h.isRecK_of ((hI.recs r hr).2 t ht).2 fun hb _ => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with hb' | ⟨rfl, hc⟩
    · exact absurd hb' hb
    · rw [neR_types (List.mem_of_mem_take ht)]; exact hc

theorem find_append_some {R T : List RBlock} {x : Name} {p : RBlock × Nat} (h : RBlock.find R x = some p) :
    RBlock.find (R ++ T) x = some p := by
  unfold RBlock.find at h ⊢
  rw [List.findSome?_append, h]; rfl

theorem Step.indFactsOf_aux {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {r : RBlock} (hr : r ∈ rec) {a : Aux} (ha : a ∈ r.tr.aux)
    {C : Name} {us : List VLevel} (hh : (headArgs a.key).1 = .const C us) (T : List RBlock) :
    indFactsOf (isRecK E') (rec ++ T) C = indFactsOf (isRecK E) rec C := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨C', us', hh', hf⟩ := hI.auxHead i hi a ha
  rw [hh] at hh'
  cases hh'
  obtain ⟨⟨r1, d⟩, hfd⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hr1, hd, hn⟩ := find_some_spec hfd
  have hr1' : r1 ∈ rec := List.mem_of_mem_take hr1
  have h1 : RBlock.find rec C = some (r1, d) := by
    rw [← List.take_append_drop i rec]; exact find_append_some hfd
  have hmem := (hI.recs r1 hr1').1.getElem_mem_take hd
  have hir := h.isRecK_rec hI hJ hr1' hmem
  rw [hn] at hir
  unfold indFactsOf
  rw [find_append_some h1, h1, hir]

theorem Step.iotaOf_eq {base : VEnv} {E env rec E' env' rec'} (h : Step km.prof base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {x : Name} (hx : Kept E env x) {Q : Name → Prop}
    (hQ : ∀ y, Q y → Kept E env y)
    (hg : ∀ I, iotaOf km.prof (smallRec km E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2) :
    iotaOf km.prof (smallRec km E' rec') (isRecK E') rec' x = iotaOf km.prof (smallRec km E rec) (isRecK E) rec x := by
  have hs : ∀ y, Q y → smallRec km E' rec' y = smallRec km E rec y := fun y hy => h.smallRec_eq hI hJ (hQ y hy)
  have hsx := h.smallRec_eq hI hJ hx
  have hgP : ∀ I, iotaOfPlain km.prof (smallRec km E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2 :=
    fun I hI' => hg I (by unfold iotaOf; rw [hI']; rfl)
  have hirP : ∀ r ∈ rec, r.tr.aux = [] → ∀ t ∈ r.b.types, isRecK E' t.name = isRecK E t.name :=
    fun r hr ha t ht => h.isRecK_rec hI hJ hr (by rw [(hI.recs r hr).1.plain_take ha]; exact ht)
  obtain ⟨T, hT, hTn⟩ : ∃ T, rec' = rec ++ T ∧ ∀ r ∈ T, RNew km.prof E env r := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · exact ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
    · exact ⟨[r], rfl, fun r' hr' => List.mem_singleton.mp hr' ▸ hrn⟩
  have hP : iotaOfPlain km.prof (smallRec km E' rec') (isRecK E') rec' x =
      iotaOfPlain km.prof (smallRec km E rec) (isRecK E) rec x := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · exact iotaOfPlain_congr hs hsx hirP hgP
    · rw [iotaOfPlain_append_fresh (hrn.not_mem hx), iotaOfPlain_congr hs hsx hirP hgP]
  unfold iotaOf
  rw [hP]
  cases hp : iotaOfPlain km.prof (smallRec km E rec) (isRecK E) rec x with
  | some I => simp only [Option.orElse]
  | none =>
    have hgN : ∀ I, iotaOfNested km.prof (smallRec km E rec) (isRecK E) rec x = some I → ∀ r ∈ I.rules, Good Q r.2.2 :=
      fun I hI' => hg I (by unfold iotaOf; rw [hp]; exact hI')
    show iotaOfNested km.prof _ _ rec' x = iotaOfNested km.prof _ _ rec x
    subst hT
    refine iotaOfNested_congr hs (fun r hr d hd t ht => ?_)
      (fun r hr a ha C us hh => h.indFactsOf_aux hI hJ hr ha hh T) (fun r hr => (hTn r hr).not_mem hx) hgN hsx
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ht
    have hm := (hI.recs r hr).1.getElem_mem_take hd
    rw [getElem!_pos r.b.types d hlt, heq] at hm
    exact h.isRecK_rec hI hJ hr hm

theorem find_none_of_foreign {kp : Soulgem.Spec.KProfile} {r : RBlock} {x : Name} (hs : RShape r) (hx : x ∉ rbNames kp r) :
    ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
  rw [List.find?_eq_none]
  intro d hd heq
  have hle : r.nuser ≤ r.b.types.length := by
    rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
  have hd' := List.mem_range.mp hd
  have hdt : d < r.b.types.length := by omega
  rw [getElem!_pos r.b.types d hdt] at heq
  apply hx
  unfold rbNames
  have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
  have hm := List.getElem_mem hdt'
  rw [List.getElem_take] at hm
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, beq_iff_eq.mp heq⟩))

theorem find_none_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r)
    (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    rec.findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·)) = none :=
  List.findSome?_eq_none_iff.mpr fun r hr => by rw [find_none_of_foreign (hs r hr) (hx r hr)]; rfl

theorem Step.indOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : indOf rec' x = indOf rec x := by
  rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
  · rfl
  · have hn : [r].findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
        = none := find_none_foreign (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.1)
          (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.not_mem hx)
    unfold indOf RBlock.find
    rw [findSome?_append_none hn rec]

theorem Step.indFactsOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : indFactsOf (isRecK E') rec' x = indFactsOf (isRecK E) rec x := by
  have hir := h.isRecK_of hx.1 fun _ hd => hx.2 x hd
  have hfind : RBlock.find rec' x = RBlock.find rec x := by
    rcases h.newShape with rfl | ⟨r, rfl, hrn⟩
    · rfl
    · have hn : [r].findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
          = none := find_none_foreign (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.1)
            (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hrn.not_mem hx)
      unfold RBlock.find
      rw [findSome?_append_none hn rec]
  unfold indFactsOf
  rw [hfind, hir]

theorem indOf_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, x ∉ rbNames kp r) :
    indOf rec x = none := by
  unfold indOf RBlock.find
  rw [find_none_foreign hs hx]; rfl

theorem indOf_append_foreign {kp : Soulgem.Spec.KProfile} {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r) (hx : ∀ r ∈ rec, x ∉ rbNames kp r)
    (l : List RBlock) :
    indOf (rec ++ l) x = indOf l x := by
  unfold indOf RBlock.find
  rw [List.findSome?_append, find_none_foreign hs hx]; rfl

theorem Step.ctorParamsOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hx : Kept E env x) : ctorParamsOf rec' x = ctorParamsOf rec x := by
  obtain ⟨k, -, hr⟩ := h.shape
  rcases hr with rfl | ⟨r, rfl, hrn⟩
  · rfl
  · exact ctorParamsOf_append_fresh (hrn.not_mem hx) rec

theorem Step.coreIota_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) : coreIota (fun _ => true) E' x = coreIota (fun _ => true) E x :=
  coreIota_congr fun m hm => by rw [hcore m hm, h.hasCoreDecl_mono (hcore m hm)]

theorem Step.coreCtorParams_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    coreCtorParams (fun _ => true) E' x = coreCtorParams (fun _ => true) E x :=
  coreCtorParams_congr fun m hm => by rw [hcore m hm, h.hasCoreDecl_mono (hcore m hm)]

theorem Step.indParamsOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (_hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {x : Name} (hx : env.constants x ≠ none)
    (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    indParamsOf (E'.map KDecl.decl) x = indParamsOf (E.map KDecl.decl) x := by
  have hfresh : ∀ (tys : List InductiveType) (ns : List Name), tys.map (·.name) = ns →
      (∀ n ∈ ns, env.constants n = none) → (tys.any fun t => t.name == x) = false := by
    intro tys ns hns hf
    rw [List.any_eq_false]
    intro t ht he
    apply hx
    rw [← beq_iff_eq.mp he]
    exact hf _ (hns ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  cases h with
  | core hc =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    rcases hc with hq | ⟨v, hv⟩ | ⟨lps, nps, t, hd, hrow, hb⟩
    · rw [hq]
    · rw [hv]
    · rw [hd]
      dsimp only
      split
      · next hany =>
        have htx : t.name = x := by simpa using hany
        obtain ⟨hnps, hdep⟩ := coreShape_row hrow
        rw [indParamsOf_base hJ.entCore (htx ▸ hb), ite_eq_left (hcore _ (htx ▸ hdep)), ← htx, hnps]
      · rfl
  | defn => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | thm => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | opaq => rw [List.map_append, List.map_singleton, indParamsOf_append]
  | plain hn hadd =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    dsimp only
    rw [hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (plain_fresh hadd).types t (by rw [take_nuser rfl]; exact ht))]
    rfl
  | nested haux _ hn _ hadd =>
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    dsimp only
    rw [hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (nested_fresh haux hadd).types t ht)]
    rfl

theorem Step.indKOf_eq {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    {x : Name} (hx : env.constants x ≠ none) (hcore : ∀ m, coreDep x = some m → hasCoreDecl E m = true) :
    indKOf (E'.map KDecl.decl) x = indKOf (E.map KDecl.decl) x := by
  have hfresh : ∀ (tys : List InductiveType) (ns : List Name), tys.map (·.name) = ns →
      (∀ n ∈ ns, env.constants n = none) → (tys.any fun t => t.name == x) = false := by
    intro tys ns hns hf
    rw [List.any_eq_false]
    intro t ht he
    apply hx
    rw [← beq_iff_eq.mp he]
    exact hf _ (hns ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  cases h with
  | core hc hne =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    rcases hc with hq | ⟨v, hv⟩ | ⟨lps', nps', t, hd', hrow, -⟩
    · rw [hq] at hd; cases hd
    · rw [hv] at hd; cases hd
    · rw [hd'] at hd
      cases hd
      cases htx : t.name == x
      · simp [htx]
      · have htx' := beq_iff_eq.mp htx
        have hfirst := neOk_first hne
        rw [hd'] at hfirst
        simp only [coreFirst, coreFirstP, Bool.not_eq_true'] at hfirst
        rw [htx', hcore x (htx' ▸ (coreShape_row hrow).2)] at hfirst
        cases hfirst
  | defn => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | thm => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | opaq => rw [List.map_append, List.map_singleton]; exact indKOf_append_other _ _ fun _ _ _ _ h => by cases h
  | plain hn hadd =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    cases hd
    exact hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (plain_fresh hadd).types t (by rw [take_nuser rfl]; exact ht))
  | nested haux _ hn _ hadd =>
    rw [List.map_append, List.map_singleton]
    refine indKOf_append_other _ _ fun lps nps tys u hd => ?_
    cases hd
    exact hfresh _ _ hn.symm (fun n hn' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
      exact (nested_fresh haux hadd).types t ht)

theorem Step.same {base : VEnv} {E env rec E' env' rec'} (h : Step km.prof base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {P : Name → Prop}
    (hpres : ∀ c, P c → env.constants c ≠ none)
    (hcore : ∀ c, P c → ∀ m, coreDep c = some m → hasCoreDecl E m = true)
    (hg : ∀ c, P c → ∀ I, (recView km E rec).iota c = some I → ∀ r ∈ I.rules, Good P r.2.2) :
    Same km P E rec E' rec' := by
  refine ⟨fun c hc => h.defValOf_eq (hpres c hc), fun c hc => h.smallRec_eq hI hJ ⟨hpres c hc, hcore c hc⟩, fun c hc => ?_,
    fun c hc => ?_, fun c hc => (h.siteOf_eq ⟨hpres c hc, hcore c hc⟩).1,
    fun c hc => (h.siteOf_eq ⟨hpres c hc, hcore c hc⟩).2,
    fun c hc => h.indParamsOf_eq hI hJ (hpres c hc) (hcore c hc), fun c hc => h.indOf_eq ⟨hpres c hc, hcore c hc⟩,
    fun c hc => h.indKOf_eq (hpres c hc) (hcore c hc), fun c hc => h.piSiteOf_eq ⟨hpres c hc, hcore c hc⟩⟩
  · show ((iotaOf km.prof (smallRec km E' rec') (isRecK E') rec' c).orElse fun _ => coreIota (fun _ => true) E' c) =
      ((iotaOf km.prof (smallRec km E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c)
    rw [h.coreIota_eq (hcore c hc), h.iotaOf_eq hI hJ ⟨hpres c hc, hcore c hc⟩ (fun y hy => ⟨hpres y hy, hcore y hy⟩)
      fun I hI' => hg c hc I (by
      show ((iotaOf km.prof (smallRec km E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c) = some I
      rw [hI']; rfl)]
  · show ((ctorParamsOf rec' c).orElse fun _ => coreCtorParams (fun _ => true) E' c) =
      ((ctorParamsOf rec c).orElse fun _ => coreCtorParams (fun _ => true) E c)
    rw [h.coreCtorParams_eq (hcore c hc), h.ctorParamsOf_eq ⟨hpres c hc, hcore c hc⟩]

/-! ## Part 6: `AdmitsK` steps are `Step`s; the closure chain `ZSteps`; the relation `Rel` and its `Agree` -/

theorem good_mono {P Q : Name → Prop} (h : ∀ c, P c → Q c) : ∀ {e : Expr}, Good P e → Good Q e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const c _, hc => h c hc
  | .app _f _a, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .lam _ _t _b _, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .forallE _ _t _b _, ⟨h1, h2⟩ => ⟨good_mono h h1, good_mono h h2⟩
  | .letE _ _t _v _b _, ⟨h1, h2, h3⟩ => ⟨good_mono h h1, good_mono h h2, good_mono h h3⟩
  | .mdata _ e, h1 => good_mono h (e := e) h1
  | .proj S _ _e, ⟨h1, h2⟩ => ⟨h S h1, good_mono h h2⟩
  | .lit (.natVal _), ⟨h1, h2, h3⟩ => ⟨h _ h1, h _ h2, h _ h3⟩
  | .lit (.strVal _), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h _ h1, h _ h2, h _ h3, h _ h4, h _ h5, h _ h6, h _ h7, h _ h8, h _ h9⟩
  | .lit (.byteArrayVal _), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h _ h1, h _ h2, h _ h3, h _ h4, h _ h5, h _ h6, h _ h7, h _ h8, h _ h9⟩

theorem nested_names {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps n : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE km (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams)) :
    (b.types.take ud.types.length).map (·.name) = tys.map (·.name) :=
  nestedE_names hne

theorem nested_nuser_le {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps n : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE km (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams))
    (_hnwf : NestedWF km.prof tr b ud.types.length rec env ud fams)
    {env' : VEnv} (himg : UDeclImage km.prof (defValOf E) (recView km E rec) env' rec lps nps tys ud) :
    ud.types.length ≤ b.ntypes := by
  have h := congrArg List.length (nested_names hne)
  have hl := himg.2.2.1
  simp only [List.length_map, List.length_take] at h
  unfold SBlock.ntypes; omega

theorem isNonemptyDecl_eq {d : Declaration} (h : isNonemptyDecl d = true) :
    ∃ lps nps t u, d = .inductDecl lps nps [t] u ∧ t.name = `Nonempty := by
  unfold isNonemptyDecl at h
  split at h
  · exact ⟨_, _, _, _, rfl, beq_iff_eq.mp h⟩
  · cases h

theorem isNonemptyDecl_of_hasCoreDecl {k : KDecl} (h : hasCoreDecl [k] `Nonempty = true) :
    isNonemptyDecl k.decl = true := by
  rw [hasCoreDecl_single] at h
  unfold isNonemptyDecl
  split at h <;> simp_all

theorem hasCoreDecl_declared {E : List KDecl} {n : Name} (h : hasCoreDecl E n = true) : declaredK E n = true := by
  obtain ⟨d, hd, hdn⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  refine List.any_eq_true.mpr ⟨k, hk, ?_⟩
  unfold declNamesK
  split at hdn
  · next lps nps t u heq =>
    rw [heq]
    simp [beq_iff_eq.mp hdn]
  · cases hdn

theorem add_rb_present {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) :
    ∀ y ∈ rbNames kp (RBlock.plain b), env₁.constants y ≠ none := by
  intro y hy
  have h := plain_rb_present [] hadd y hy
  unfold plainEnvK at h
  split at h
  · exact h
  · rwa [addEta_constants] at h

theorem coreLogK_neOk {kp : Soulgem.Spec.KProfile} {base env : VEnv} {E : List KDecl} {rec : List RBlock} {k : KDecl} (hle : base ≤ env)
    (hlog : coreLogK E k = true)
    (hne : isNonemptyDecl k.decl = true → Core.NonemptyIn kp base ∧ recNamedK rec `Nonempty = false) :
    neOk E env k.decl = true := by
  have hfirst : coreFirst E k.decl = true := by
    rcases hk : k with ⟨d, rs⟩
    rw [hk] at hlog
    cases d with
    | inductDecl lps nps tys u =>
      rcases tys with _ | ⟨t, _ | ⟨t2, tl⟩⟩ <;> try rfl
      have hf : freshK E ⟨.inductDecl lps nps [t] u, rs⟩ = true := by
        unfold coreLogK at hlog; simp only [Bool.and_eq_true] at hlog; exact hlog.1.1.1
      have hdec : declaredK E t.name = false := by
        unfold freshK freshKP at hf
        have := List.all_eq_true.mp hf t.name (by unfold declNamesK; simp)
        simpa using this
      cases hh : hasCoreDecl E t.name
      · simp only [coreFirst, coreFirstP, hh, Bool.not_false]
      · rw [hasCoreDecl_declared hh] at hdec; cases hdec
    | _ => rfl
  unfold neOk
  rw [hfirst, Bool.true_and]
  cases hd : isNonemptyDecl k.decl
  · rfl
  · obtain ⟨⟨e, he, hle'⟩, -⟩ := hne hd
    obtain ⟨lps, nps, t, u, hdk, ht⟩ := isNonemptyDecl_eq hd
    have hf : freshK E k = true := by
      unfold coreLogK at hlog; rw [hdk] at hlog; simp only [Bool.and_eq_true] at hlog; exact hlog.1.1.1
    have hdec : declaredK E `Nonempty = false := by
      unfold freshK freshKP at hf
      have := List.all_eq_true.mp hf `Nonempty (by unfold declNamesK; rw [hdk]; simp [ht])
      simpa using this
    have hc : hasCoreDecl E `Nonempty = false := by
      cases hh : hasCoreDecl E `Nonempty
      · rfl
      · rw [hasCoreDecl_declared hh] at hdec; cases hdec
    simp only [hc, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or, List.all_eq_true]
    intro y hy
    have h1 := add_rb_present he y (show y ∈ rbNames kp neR by rw [rbNames_neR]; exact hy)
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp h1
    rw [(hle'.trans hle).1 hci]; rfl

theorem AdmitsK.steps {base : VEnv} (hbase : HBase base) {E env rec} (h : AdmitsK km base E env rec) :
    Steps km.prof base E env rec := by
  induction h with
  | base => exact .base
  | core _ hc _ hlog hne ih => exact .step ih (.core (CoreMatches.coreLike hc) (coreLogK_neOk ih.inv.le hlog hne))
  | defn _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.defn himg.1 hadd)) (litsEq_grow heq)
  | thm _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (Step.thm (dfs := [_]) himg.1 hadd rfl)) (litsEq_grow heq)
  | opaq _ _ himg _ hadd _ hpre _ heq ih =>
    exact .grow (.step (.grow ih (litsPre_grow hpre)) (.opaq himg.1 hadd)) (litsEq_grow heq)
  | plain _ hb _ _ hadd _ _ _ _ hpre _ hpi heq ih =>
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.plain (buildK_names hb) hadd)) (piEnvK_grow hpi))
      (litsEq_grow heq)
  | nested _ hne haux _ hnwf hadd himg _ _ _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    exact .grow (.grow (.step (.grow ih (litsPre_grow hpre)) (.nested haux (nestedE_auxHeads hne)
      (nested_names hne) (nested_nuser_le hne hnwf himg) hadd)) (piEnvK_grow hpi)) (litsEq_grow heq)
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-- The closure environment over a link module's `zConsts` and `zDefs`. -/
def zEnvOf (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq)) : VEnv where
  constants n := zConsts.lookup n
  defeqs d := ∃ p ∈ zDefs, p.2 = d

/-- The closure's names: `Agree`'s `P`. -/
def zNames (zConsts : List (Name × VConstant)) (c : Name) : Prop := c ∈ zConsts.map Prod.fst

/-- `Agree`'s four closedness fields, at the closure's data alone. -/
structure ClosedAt (P : Name → Prop) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat)) : Prop where
  lookGood : ∀ c, P c → ∀ p, look c = some p → Good P p.2
  iotaGood : ∀ c, P c → ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  typeOfGood : ∀ c, P c → ∀ p, typeOf c = some p → Good P p.2
  siteGood : ∀ c, P c → ∀ r, site c = some r → P r.1

/-- The closure's names at a closure state: printed (`zN`), present, and with their core declaration taken. -/
def PAt (zN : Name → Prop) (E : List KDecl) (env : VEnv) (c : Name) : Prop :=
  zN c ∧ env.constants c ≠ none ∧ (∀ m, coreDep c = some m → hasCoreDecl E m = true) ∧
    ∀ m ∈ typeDeps c, hasCoreDecl E m = true

/-- A closure state's readers return only terms over its own names. -/
def CG (km : Soulgem.SpecK.KMode) (zN : Name → Prop) (E : List KDecl) (env : VEnv) (rec : List RBlock) : Prop :=
  ClosedAt (PAt zN E env) (defValOf E) (recView km E rec) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) rec)

inductive ZSteps (km : Soulgem.SpecK.KMode) (base : VEnv) (zN : Name → Prop) : List KDecl → VEnv → List RBlock → Prop where
  | base : CG km zN [] base [] → ZSteps km base zN [] base []
  | core {E env rec k} : ZSteps km base zN E env rec → CoreLike base k.decl → neOk E env k.decl = true →
      CG km zN (E ++ [k]) env (coreRecK k.decl rec) → ZSteps km base zN (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E env env₁ rec n} {dv : DefinitionVal} {ci : VDefVal} : ZSteps km base zN E env rec →
      ci.name = dv.name → ci.uvars = dv.levelParams.length →
      trClosed km.prof n E (recView km E rec) env rec dv.levelParams dv.type = some ci.type →
      trClosed km.prof n E (recView km E rec) env rec dv.levelParams dv.value = some ci.value →
      Good (PAt zN E env) dv.type → Good (PAt zN E env) dv.value →
      env.addConst ci.name ci.toVConstant = some env₁ →
      CG km zN (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec →
      ZSteps km base zN (E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq ci.toDefEq) rec
  | thm {E env env₁ rec n} {tv : TheoremVal} {ci : VConstant} : ZSteps km base zN E env rec →
      ci.uvars = tv.levelParams.length → trClosed km.prof n E (recView km E rec) env rec tv.levelParams tv.type = some ci.type →
      Good (PAt zN E env) tv.type → env.addConst tv.name ci = some env₁ →
      CG km zN (E ++ [⟨.thmDecl tv, []⟩]) env₁ rec → ZSteps km base zN (E ++ [⟨.thmDecl tv, []⟩]) env₁ rec
  | opaq {E env env₁ rec n} {ov : OpaqueVal} {ci : VConstant} : ZSteps km base zN E env rec →
      ci.uvars = ov.levelParams.length → trClosed km.prof n E (recView km E rec) env rec ov.levelParams ov.type = some ci.type →
      Good (PAt zN E env) ov.type → env.addConst ov.name ci = some env₁ →
      CG km zN (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec → ZSteps km base zN (E ++ [⟨.opaqueDecl ov, []⟩]) env₁ rec
  | plain {E env env₁ rec lps nps tys recs n} {b : SBlock} : ZSteps km base zN E env rec →
      buildE km (fun _ => true) n E env rec lps nps tys = some b → notNested E nps tys = true →
      (∀ t ∈ tys, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) t.type ∧
        ∀ c ∈ t.ctors, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) c.type) →
      b.add km.prof env = some env₁ →
      CG km zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK km.prof tys b env₁) (rec ++ [RBlock.plain b]) →
      ZSteps km base zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK km.prof tys b env₁)
        (rec ++ [RBlock.plain b])
  | nested {E env env₁ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam} :
      ZSteps km base zN E env rec →
      nestedE km (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams) → tr.aux ≠ [] → notNested E nps tys = false →
      (b.types.take ud.types.length).map (·.name) = tys.map (·.name) → ud.types.length ≤ b.ntypes →
      (∀ t ∈ tys, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) t.type ∧
        ∀ c ∈ t.ctors, Good (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) c.type) →
      IndKClosed (fun c => PAt zN E env c ∨ c ∈ tys.map (·.name)) E →
      (∀ a ∈ tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ PAt zN E env C) →
      addNested km.prof tr b ud.types.length env = some env₁ →
      CG km zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (addCertified km.prof tr b ud.types.length rec [] env₁)
        (rec ++ [({ b := b, nuser := ud.types.length, tr := tr } : RBlock)]) →
      ZSteps km base zN (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (addCertified km.prof tr b ud.types.length rec [] env₁)
        (rec ++ [({ b := b, nuser := ud.types.length, tr := tr } : RBlock)])

theorem ZSteps.steps {base : VEnv} {zN : Name → Prop} {E env rec} (h : ZSteps km base zN E env rec) :
    Steps km.prof base E env rec := by
  induction h with
  | base => exact .base
  | core _ hc hne _ ih => exact .step ih (.core hc hne)
  | defn _ hn _ _ _ _ _ hadd _ ih => exact .step ih (.defn hn hadd)
  | thm _ _ _ _ hadd _ ih => exact .step ih (Step.thm (dfs := []) rfl hadd rfl)
  | opaq _ _ _ _ hadd _ ih => exact .step ih (.opaq rfl hadd)
  | plain _ hb _ _ hadd _ ih => exact .step ih (.plain (buildK_names hb) hadd)
  | nested _ hne haux _ hnm hnu _ _ _ hadd _ ih =>
    exact .step ih (.nested haux (nestedE_auxHeads hne) hnm hnu hadd)

theorem ZSteps.cg {base : VEnv} {zN : Name → Prop} {E env rec} (h : ZSteps km base zN E env rec) :
    CG km zN E env rec := by
  cases h with
  | base h => exact h
  | core _ _ _ h => exact h
  | defn _ _ _ _ _ _ _ _ h => exact h
  | thm _ _ _ _ _ h => exact h
  | opaq _ _ _ _ _ h => exact h
  | plain _ _ _ _ _ h => exact h
  | nested _ _ _ _ _ _ _ _ _ _ h => exact h

/-- The closure state `(zE, zenv, zrec)` against the prefix state `(E, env, rec)`. -/
structure Rel (km : Soulgem.SpecK.KMode) (zN : Name → Prop) (zE : List KDecl) (zenv : VEnv) (zrec : List RBlock) (E : List KDecl) (env : VEnv)
    (rec : List RBlock) : Prop where
  same : Same km (PAt zN zE zenv) zE zrec E rec
  le : zenv ≤ env
  core : ∀ m, hasCoreDecl zE m = true → hasCoreDecl E m = true
  nat : NatRec zrec → NatRec rec
  facts : ∀ C, PAt zN zE zenv C → indFactsOf (isRecK E) rec C = indFactsOf (isRecK zE) zrec C

/-! #### Literal roots at a prefix with no new root -/

theorem NoNewRoots.of_le {e e' : VEnv} (h : NoNewRoots e') (hle : e ≤ e') : NoNewRoots e :=
  fun s => ⟨fresh_of_le hle (h s).1, fresh_of_le hle (h s).2⟩

theorem rootEq_of_nnr {sm sm' : Name → Bool} {env env' : VEnv} (h : NoNewRoots env) (h' : NoNewRoots env')
    (s : String) : litRoot (fun c => (typeOfEnvV sm' env' c).isSome) s =
      litRoot (fun c => (typeOfEnvV sm env c).isSome) s :=
  rootEq_of_qv (fun s => by simp only [typeOfEnvV_isSome, (h s).1, (h s).2, Option.isSome_none, and_self])
    (fun s => by simp only [typeOfEnvV_isSome, (h' s).1, (h' s).2, Option.isSome_none, and_self]) s

theorem qvFree_of_names {env : VEnv} (hN : NoNewRoots env) {tys : List InductiveType} {L : List Name}
    (h : L = tys.map (·.name)) (hp : ∀ x ∈ L, env.constants x ≠ none) : QVFree tys := fun t ht s =>
  have hx := hp t.name (h ▸ List.mem_map_of_mem ht)
  ⟨fun he => hx (he ▸ (hN s).1), fun he => hx (he ▸ (hN s).2)⟩

theorem Rel.agree {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env : VEnv} {rec : List RBlock} (hR : Rel km zN zE zenv zrec E env rec) (hcg : CG km zN zE zenv zrec)
    (hN : NoNewRoots env) :
    Agree (PAt zN zE zenv) (defValOf zE) (defValOf E) (recView km zE zrec) (recView km E rec)
      (typeOfEnvV (recView km zE zrec).small zenv) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) zrec)
      (siteInfo km.prof (fun _ => true) rec) := by
  refine ⟨hR.same.look, hcg.lookGood, hR.same.iota, hcg.iotaGood, hR.same.ctor, hR.same.small, rfl, rfl, ?_, hcg.typeOfGood,
    ?_, hcg.siteGood, rootEq_of_nnr (NoNewRoots.of_le hN hR.le) hN⟩
  · intro c hc
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    have hg := hcg.typeOfGood c hc _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
    simp only [typeOfEnvV, hci, hR.le.1 hci, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact toExprK_congr (fun y hy => hR.same.small y hy) hg
  · intro c hc
    unfold siteInfo
    rw [hR.same.siteAll c hc, hR.same.piSite c hc]

/-! ## Part 7: readers at base and at fresh names; a prefix step the closure skips (case A) -/

theorem Same.of_pointwise {P : Name → Prop} {E E' : List KDecl} {rec rec' : List RBlock}
    (h : ∀ c, P c → Same km (· = c) E rec E' rec') : Same km P E rec E' rec' :=
  ⟨fun c hc => (h c hc).look c rfl, fun c hc => (h c hc).small c rfl, fun c hc => (h c hc).iota c rfl,
   fun c hc => (h c hc).ctor c rfl, fun c hc => (h c hc).site c rfl, fun c hc => (h c hc).siteAll c rfl,
   fun c hc => (h c hc).np c rfl, fun c hc => (h c hc).ind c rfl, fun c hc => (h c hc).indK c rfl,
   fun c hc => (h c hc).piSite c rfl⟩

theorem hasCoreDecl_base {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hJ : Inv2 kp base E env rec) {c : Name}
    (h : hasCoreDecl E c = true) (hc : base.constants c ≠ none) : coreDep c = some c := by
  unfold hasCoreDecl at h
  obtain ⟨d, hd, hm⟩ := List.any_eq_true.mp h
  obtain ⟨⟨d', rs⟩, hk, rfl⟩ := List.mem_map.mp hd
  cases d' with
  | inductDecl lps nps tys u =>
    rcases tys with _ | ⟨t, _ | ⟨t', tys⟩⟩
    · simp at hm
    · have he : t.name = c := by simpa using hm
      obtain ⟨-, hrow⟩ := hJ.entCore _ hk lps nps [t] u rfl t (.head _) (he ▸ hc)
      exact he ▸ (coreShape_row hrow).2
    · simp at hm
  | _ => simp at hm

theorem readers_base {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {c : Name}
    (hc : base.constants c ≠ none) (hne : c ∉ neNames ∨ hasCoreDecl E `Nonempty = false) :
    defValOf E c = none ∧ smallRec km E rec c = false ∧ (recView km E rec).iota c = coreIota (fun _ => true) E c ∧
      (recView km E rec).ctor c = coreCtorParams (fun _ => true) E c ∧ siteOf km.prof (fun _ => true) rec c = siteOf km.prof (fun _ => true) [] c ∧ siteOfAll km.prof (fun _ => true) rec c = siteOfAll km.prof (fun _ => true) [] c ∧
      indParamsOf (E.map KDecl.decl) c = (if hasCoreDecl E c then coreNps c else none) := by
  have hf := foreign_base hI hJ hc hne
  refine ⟨defValOf_foreign hf.defs, smallRec_foreign hf.names, ?_, ?_, siteOf_foreign hf.shape hf.names,
    siteOfAll_foreign hf.shape hf.names, indParamsOf_base hJ.entCore hc⟩
  · show ((iotaOf km.prof (smallRec km E rec) (isRecK E) rec c).orElse fun _ => coreIota (fun _ => true) E c) = coreIota (fun _ => true) E c
    rw [iotaOf_foreign hf.names]; rfl
  · show ((ctorParamsOf rec c).orElse fun _ => coreCtorParams (fun _ => true) E c) = coreCtorParams (fun _ => true) E c
    rw [ctorParamsOf_foreign hf.names]; rfl

theorem same_base {base : VEnv} {E env rec E' env' rec'} (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec)
    (hI' : Inv base E' env' rec') (hJ' : Inv2 km.prof base E' env' rec') {c : Name} (hc : base.constants c ≠ none)
    (hcd : ∀ m, coreDep c = some m → hasCoreDecl E' m = hasCoreDecl E m)
    (hne : c ∉ neNames ∨ (hasCoreDecl E `Nonempty = false ∧ hasCoreDecl E' `Nonempty = false))
    (hK : indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c) :
    Same km (· = c) E rec E' rec' := by
  have hne₁ : c ∉ neNames ∨ hasCoreDecl E `Nonempty = false := hne.imp_right (·.1)
  have hne₂ : c ∉ neNames ∨ hasCoreDecl E' `Nonempty = false := hne.imp_right (·.2)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := readers_base hI hJ hc hne₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := readers_base hI' hJ' hc hne₂
  have hcc : hasCoreDecl E' c = hasCoreDecl E c := by
    cases h : hasCoreDecl E c with
    | true => rw [hcd c (hasCoreDecl_base hJ h hc), h]
    | false =>
      cases h' : hasCoreDecl E' c with
      | true => have := hcd c (hasCoreDecl_base hJ' h' hc); rw [h, h'] at this; exact this
      | false => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => hx ▸ hK, ?_⟩ <;> intro x hx <;> subst hx
  · rw [a1, b1]
  · rw [a2, b2]
  · rw [a3, b3, coreIota_congr hcd]
  · rw [a4, b4, coreCtorParams_congr hcd]
  · rw [a5, b5]
  · rw [a6, b6]
  · rw [a7, b7, hcc]
  · rw [indOf_foreign (foreign_base hI' hJ' hc hne₂).shape (foreign_base hI' hJ' hc hne₂).names,
      indOf_foreign (foreign_base hI hJ hc hne₁).shape (foreign_base hI hJ hc hne₁).names]
  · rw [piSiteOf_foreign (foreign_base hI' hJ' hc hne₂).shape (foreign_base hI' hJ' hc hne₂).names,
      piSiteOf_foreign (foreign_base hI hJ hc hne₁).shape (foreign_base hI hJ hc hne₁).names]

theorem indParamsOf_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) : indParamsOf (E.map KDecl.decl) x = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hent k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indParamsOf_append]
    rcases k with ⟨d, rs⟩
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only
      rw [ite_eq_right, ih]
      intro hany
      obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hany
      exact hent _ (List.mem_append_right _ (.head _)) lps nps tys u rfl t ht (beq_iff_eq.mp he ▸ hx)
    | _ => exact ih

theorem coreNames_base {base : VEnv} (hbase : HBase base) {env : VEnv} (hle : base ≤ env) {x : Name}
    (hx : env.constants x = none) : x ∉ coreNames := fun hm => hbase.1 x (List.mem_append_left _ hm) (fresh_of_le hle hx)

theorem coreIota_fresh {x : Name} (hx : x ∉ coreNames) (E : List KDecl) : coreIota (fun _ => true) E x = none := by
  cases h : coreIotaOf x with
  | none => exact coreIota_none h
  | some I => exact absurd (coreIotaOf_some h) hx

theorem coreCtorParams_fresh {x : Name} (hx : x ∉ coreNames) (E : List KDecl) : coreCtorParams (fun _ => true) E x = none := by
  cases h : coreCtorParams (fun _ => true) E x with
  | none => rfl
  | some n =>
    exfalso; apply hx
    rcases coreCtorParams_some h with rfl | rfl | rfl <;> decide

theorem Rel.stepA {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} {E' env' rec'} (hR : Rel km zN zE zenv zrec E env rec)
    (hcg : CG km zN zE zenv zrec) (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec)
    (h : Step km.prof base E env rec E' env' rec') : Rel km zN zE zenv zrec E' env' rec' := by
  have hpres : ∀ c, PAt zN zE zenv c → env.constants c ≠ none := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    rw [hR.le.1 hci]; exact Option.some_ne_none _
  refine ⟨hR.same.trans (h.same hI hJ hpres (fun c hc m hm => hR.core m (hc.2.2.1 m hm)) ?_),
    hR.le.trans h.le, fun m hm => h.hasCoreDecl_mono (hR.core m hm),
    fun hn => h.natRec (hR.nat hn), fun c hc => by
      rw [h.indFactsOf_eq ⟨hpres c hc, fun m hm => hR.core m (hc.2.2.1 m hm)⟩]; exact hR.facts c hc⟩
  intro c hc I hI' r hr
  rw [hR.same.iota c hc] at hI'
  exact (hcg.iotaGood c hc I hI' r hr).2

/-! ## Part 8: environment monotonicity, the names a step adds, and a step both chains take (case B) -/

theorem addConst_mono {e f e' f' : VEnv} {n : Name} {ci : VConstant} (hle : e ≤ f)
    (he : e.addConst n ci = some e') (hf : f.addConst n ci = some f') : e' ≤ f' := by
  unfold VEnv.addConst at he hf
  split at he
  · cases he
  split at hf
  · cases hf
  cases he; cases hf
  refine ⟨fun {x a} h => ?_, fun h => hle.2 h⟩
  dsimp only at h ⊢
  by_cases hnx : n = x
  · rw [ite_eq_left hnx] at h ⊢; exact h
  · rw [ite_eq_right hnx] at h ⊢; exact hle.1 h

theorem addDefEq_mono {e f : VEnv} (hle : e ≤ f) (d : VDefEq) : e.addDefEq d ≤ f.addDefEq d :=
  ⟨fun h => hle.1 h, fun h => Or.imp id hle.2 h⟩

theorem foldl_addDefEq_mono : ∀ (dfs : List VDefEq) {e f : VEnv}, e ≤ f →
    dfs.foldl VEnv.addDefEq e ≤ dfs.foldl VEnv.addDefEq f
  | [], _, _, h => h
  | d :: ds, _, _, h => foldl_addDefEq_mono ds (addDefEq_mono h d)

theorem addFold_mono : ∀ {cs : List (Name × VConstant)} {e f e' f' : VEnv}, e ≤ f → addFold e cs = some e' →
    addFold f cs = some f' → e' ≤ f'
  | [], e, f, e', f', hle, he, hf => by
    have he : some e = some e' := he
    have hf : some f = some f' := hf
    cases he; cases hf; exact hle
  | x :: cs, e, f, e', f', hle, he, hf => by
    rw [addFold_cons, Option.bind_eq_some_iff] at he hf
    obtain ⟨e₁, he₁, he'⟩ := he
    obtain ⟨f₁, hf₁, hf'⟩ := hf
    exact addFold_mono (addConst_mono hle he₁ hf₁) he' hf'

theorem add_mono {kp : Soulgem.Spec.KProfile} {b : SBlock} {e f e' f' : VEnv} (hle : e ≤ f) (he : b.add kp e = some e')
    (hf : b.add kp f = some f') : e' ≤ f' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec he
  obtain ⟨f₁, f₂, f₃, g1, g2, g3, rfl⟩ := BlockModel.add_spec hf
  rw [BlockModel.withTypes_eq] at h1 g1
  rw [BlockModel.iotaFold_eq, BlockModel.iotaFold_eq]
  exact foldl_addDefEq_mono _ (addFold_mono (addFold_mono (addFold_mono hle h1 g1) h2 g2) h3 g3)

theorem addEta_mono {kp : Soulgem.Spec.KProfile} (b : SBlock) {e f : VEnv} (hle : e ≤ f) : b.addEta kp e ≤ b.addEta kp f :=
  foldl_addDefEq_mono _ hle

theorem plainEnvK_mono {kp : Soulgem.Spec.KProfile} (tys : List InductiveType) (b : SBlock) {e f : VEnv} (hle : e ≤ f) :
    plainEnvK kp tys b e ≤ plainEnvK kp tys b f := by
  unfold plainEnvK; split
  · exact hle
  · exact addEta_mono b hle

theorem plain_new {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) {x : Name}
    (hx : env.constants x = none) (hx' : (b.addEta kp env₁).constants x ≠ none) : x ∈ rbNames kp (RBlock.plain b) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  rw [BlockModel.withTypes_eq] at h1
  rw [addEta_constants, BlockModel.iotaFold_eq, foldl_addDefEq_constants] at hx'
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx'
  have hnt : (RBlock.plain b).b.types.take (RBlock.plain b).nuser = b.types := by
    simp [RBlock.plain, SBlock.ntypes]
  unfold Transfer.rbNames
  rw [ite_eq_left (show (RBlock.plain b).tr.aux.isEmpty = true from rfl), hnt]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases (addFold_spec h3).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact .inr ⟨d, hd, hyx⟩
  rcases (addFold_spec h2).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact .inl (.inr ⟨c, ⟨t, ht, hct⟩, hyx⟩)
  rcases (addFold_spec h1).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact .inl (.inl ⟨t, ht, hyx⟩)
  · rw [hx] at h; cases h

/-! ### Readers at a name fresh before a step -/

theorem smallCond_fresh {base : VEnv} {E env rec} (hI : Inv base E env rec) {r : RBlock} (hf : RFresh km.prof env r)
    {k : KDecl} (hk : k ∈ E) {lps nps tys u} (hd : k.decl = .inductDecl lps nps tys u) {t : InductiveType}
    (ht : t ∈ tys) : smallCond km r tys nps = false := by
  cases hc : smallCond km r tys nps
  · rfl
  · exfalso
    obtain ⟨t', ht', he⟩ := smallCond_take hf.plain_take hc t ht
    apply hI.ent k hk lps nps tys u hd t ht
    rw [← he]
    exact hf.types t' ht'

theorem smallCond_old {base : VEnv} {E env rec} (hI : Inv base E env rec) {r : RBlock} (hr : r ∈ rec)
    {tys : List InductiveType} {nps : Nat} {t : InductiveType} (ht : t ∈ tys)
    (hb : (base.constants t.name ≠ none ∧ (t.name ≠ `Nonempty ∨ neR ∉ rec)) ∨ env.constants t.name = none) :
    smallCond km r tys nps = false := by
  cases hc : smallCond km r tys nps
  · rfl
  · exfalso
    obtain ⟨t', ht', he⟩ := smallCond_take (hI.recs r hr).1.plain_take hc t ht
    have := (hI.recs r hr).2 t' ht'
    rw [he] at this
    rcases hb with ⟨hb, hne⟩ | hb
    · rcases this.1 with hb' | rfl
      · exact hb hb'
      · rcases hne with hne | hne
        · exact hne (he ▸ neR_types ht')
        · exact hne hr
    · exact this.2 hb

theorem smallRec_single_drop {k : KDecl} {rec l : List RBlock} {x : Name}
    (h : ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, x = .str t.name "rec" →
      ∀ r ∈ rec, smallCond km r tys nps = false) :
    smallRec km [k] (rec ++ l) x = smallRec km [k] l x := by
  unfold smallRec
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  split
  · next lps nps tys u hdk =>
    apply any_congr'
    intro t ht
    cases hx : (x == .str t.name "rec")
    · simp only [Bool.false_and]
    · simp only [Bool.true_and, List.any_append]
      rw [List.any_eq_false.mpr fun r hr hc => by
        (rw [h lps nps tys u hdk t ht (beq_iff_eq.mp hx) r hr] at hc; cases hc), Bool.false_or]
  · rfl

theorem Step.fresh_small {base : VEnv} {E env rec E' env' rec'} (h : Step km.prof base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {x : Name} (hf : Foreign km.prof E rec x) {k : KDecl}
    {l : List RBlock} (hE : E' = E ++ [k]) (hr : rec' = rec ++ l) (hpl : ∀ r ∈ l, r.tr.aux = []) :
    smallRec km E (rec ++ l) x = false ∧ smallRec km [k] (rec ++ l) x = smallRec km [k] l x := by
  cases h with
  | core hc hne =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    rw [coreRecK_eq] at hr
    split at hr
    · next hn =>
      obtain rfl := (List.append_cancel_left hr).symm
      have hE' := (neOk_spec hne hn).1
      obtain ⟨lps₀, nps₀, t₀, u₀, hd₀, ht₀⟩ := isNonemptyDecl_eq hn
      have hb : base.constants `Nonempty ≠ none := by
        rw [hd₀] at hc; exact ht₀ ▸ coreMatches_ind hc t₀ (.head _)
      refine ⟨?_, smallRec_single_drop ?_⟩
      · rw [smallRec_rec_append]
        · exact smallRec_foreign hf.names
        intro k' hk' lps nps tys u hd t ht
        cases hc' : smallCond km neR tys nps
        · rfl
        · exfalso
          obtain ⟨t', ht', he⟩ := smallCond_types hc' t ht
          exact ne_undeclared hJ hE' hb k' hk' lps nps tys u hd t ht (he ▸ neR_types ht')
      · intro lps nps tys u hd t ht _ r hr
        rw [hd] at hc
        exact smallCond_old hI hr ht (.inl ⟨coreMatches_ind hc t ht, .inr (neR_not_mem hJ hE' hb)⟩)
    · next hn =>
      obtain rfl := (List.append_right_eq_self.mp hr.symm)
      refine ⟨by rw [List.append_nil]; exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
      intro lps nps tys u hd t ht _ r hr
      rw [hd] at hc hn
      refine smallCond_old hI hr ht (.inl ⟨coreMatches_ind hc t ht, .inl fun htn => ?_⟩)
      rcases hc with hq | ⟨v, hv⟩ | ⟨lps₀, nps₀, t₀, hd₀, -, -⟩
      · cases hq
      · cases hv
      · cases hd₀
        obtain rfl := List.mem_singleton.mp ht
        exact hn (isNonemptyDecl_single htn)
  | defn | thm | opaq =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    obtain rfl := (List.append_right_eq_self.mp hr.symm)
    refine ⟨by rw [List.append_nil]; exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
    intro lps nps tys u hd; cases hd
  | plain hnm hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    obtain rfl := (List.append_cancel_left hr).symm
    have hfr := plain_fresh hadd
    refine ⟨by
      rw [smallRec_rec_append fun k hk lps nps tys u hd t ht => smallCond_fresh hI hfr hk hd ht]
      exact smallRec_foreign hf.names, smallRec_single_drop ?_⟩
    intro lps nps tys u hd t ht _ r hr
    cases hd
    refine smallCond_old hI hr ht (.inr ?_)
    have hm := List.mem_map_of_mem (f := fun t : InductiveType => t.name) ht
    rw [← hnm] at hm
    obtain ⟨t', ht', he⟩ := List.mem_map.mp hm
    rw [← he]
    exact hfr.types t' (by simpa [RBlock.plain, SBlock.ntypes] using ht')
  | nested haux =>
    obtain rfl := (List.append_cancel_left hr).symm
    exact absurd (hpl _ (.head _)) haux

theorem orElse_none' {α : Type} (a : Option α) : (a.orElse fun _ => none) = a := by cases a <;> rfl

theorem iotaOfPlain_append_foreign {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {rec l : List RBlock} {x : Name}
    (hx : ∀ r ∈ rec, x ∉ rbNames kp r) : iotaOfPlain kp s ir (rec ++ l) x = iotaOfPlain kp s ir l x := by
  have h0 := iotaOfPlain_foreign (s := s) (ir := ir) hx
  unfold iotaOfPlain at h0 ⊢
  rw [List.findSome?_append, h0]; rfl

theorem post_foreign {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign km.prof E rec x) (hnp : indParamsOf (E.map KDecl.decl) x = none)
    (hpl : ∀ r ∈ l, r.tr.aux = []) (hs1 : smallRec km E (rec ++ l) x = false)
    (hs2 : smallRec km [k] (rec ++ l) x = smallRec km [k] l x) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧ smallRec km (E ++ [k]) (rec ++ l) x = smallRec km [k] l x ∧
      (recView km (E ++ [k]) (rec ++ l)).iota x = (iotaOfPlain km.prof (smallRec km (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) l x).orElse
        (fun _ => coreIota (fun _ => true) (E ++ [k]) x) ∧
      (recView km (E ++ [k]) (rec ++ l)).ctor x = (ctorParamsOf l x).orElse (fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) ∧ siteOf km.prof (fun _ => true) (rec ++ l) x = siteOf km.prof (fun _ => true) l x ∧
      siteOfAll km.prof (fun _ => true) (rec ++ l) x = siteOfAll km.prof (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x := by
  have hsite : siteOf km.prof (fun _ => true) (rec ++ l) x = siteOf km.prof (fun _ => true) l x := by
    unfold siteOf
    split; · rfl
    split; · rfl
    rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr =>
      siteOfBlock_foreign (hf.shape r hr) (hf.names r hr)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, hsite, ?_, ?_⟩
  · rw [defValOf_append, show defValOf [k] x = defValOf ([] ++ [k]) x from rfl, defValOf_append,
      defValOf_foreign hf.defs]
    rfl
  · rw [smallRec_append, hs1, hs2]; rfl
  · show ((iotaOf km.prof (smallRec km (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) (rec ++ l) x).orElse
      fun _ => coreIota (fun _ => true) (E ++ [k]) x) = _
    unfold iotaOf
    rw [iotaOfNested_none fun r hr ha o ho he => ?_, iotaOfPlain_append_foreign hf.names, orElse_none']
    rcases List.mem_append.mp hr with hr | hr
    · exact hf.names r hr (he ▸ mem_rbNames_nested ha ho)
    · exact ha (hpl r hr)
  · show ((ctorParamsOf (rec ++ l) x).orElse fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) = _
    have h0 := ctorParamsOf_foreign hf.names
    unfold ctorParamsOf at h0 ⊢
    rw [List.findSome?_append, h0]; rfl
  · unfold siteOfAll
    rw [hsite, List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hf.names r hr)]
    rfl
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [indParamsOf_append, show [k.decl] = [] ++ [k.decl] from rfl, indParamsOf_append, hnp]
    rfl

theorem post_fresh {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign km.prof E rec x) (hxc : x ∉ coreNames) (hnp : indParamsOf (E.map KDecl.decl) x = none)
    (hpl : ∀ r ∈ l, r.tr.aux = []) (hs1 : smallRec km E (rec ++ l) x = false)
    (hs2 : smallRec km [k] (rec ++ l) x = smallRec km [k] l x) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧ smallRec km (E ++ [k]) (rec ++ l) x = smallRec km [k] l x ∧
      (recView km (E ++ [k]) (rec ++ l)).iota x = iotaOfPlain km.prof (smallRec km (E ++ [k]) (rec ++ l)) (isRecK (E ++ [k])) l x ∧
      (recView km (E ++ [k]) (rec ++ l)).ctor x = ctorParamsOf l x ∧ siteOf km.prof (fun _ => true) (rec ++ l) x = siteOf km.prof (fun _ => true) l x ∧
      siteOfAll km.prof (fun _ => true) (rec ++ l) x = siteOfAll km.prof (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := post_foreign (k := k) hf hnp hpl hs1 hs2
  rw [coreIota_fresh hxc, orElse_none'] at a3
  rw [coreCtorParams_fresh hxc, orElse_none'] at a4
  exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

theorem post_freshN {E : List KDecl} {rec : List RBlock} {k : KDecl} {l : List RBlock} {x : Name}
    (hf : Foreign km.prof E rec x) (hxc : x ∉ coreNames) (hnp : indParamsOf (E.map KDecl.decl) x = none) :
    defValOf (E ++ [k]) x = defValOf [k] x ∧
      (recView km (E ++ [k]) (rec ++ l)).ctor x = ctorParamsOf l x ∧ siteOf km.prof (fun _ => true) (rec ++ l) x = siteOf km.prof (fun _ => true) l x ∧
      siteOfAll km.prof (fun _ => true) (rec ++ l) x = siteOfAll km.prof (fun _ => true) l x ∧
      indParamsOf ((E ++ [k]).map KDecl.decl) x = indParamsOf [k.decl] x ∧ indOf (rec ++ l) x = indOf l x := by
  have hsite : siteOf km.prof (fun _ => true) (rec ++ l) x = siteOf km.prof (fun _ => true) l x := by
    unfold siteOf
    split; · rfl
    split; · rfl
    rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr =>
      siteOfBlock_foreign (hf.shape r hr) (hf.names r hr)]
    rfl
  refine ⟨?_, ?_, hsite, ?_, ?_, indOf_append_foreign hf.shape hf.names l⟩
  · rw [defValOf_append, show defValOf [k] x = defValOf ([] ++ [k]) x from rfl, defValOf_append,
      defValOf_foreign hf.defs]
    rfl
  · show ((ctorParamsOf (rec ++ l) x).orElse fun _ => coreCtorParams (fun _ => true) (E ++ [k]) x) = _
    rw [coreCtorParams_fresh hxc, orElse_none']
    have h0 := ctorParamsOf_foreign hf.names
    unfold ctorParamsOf at h0 ⊢
    rw [List.findSome?_append, h0]; rfl
  · unfold siteOfAll
    rw [hsite, List.findSome?_append, List.findSome?_eq_none_iff.mpr fun r hr => msiteOfBlock_foreign (hf.names r hr)]
    rfl
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [indParamsOf_append, show [k.decl] = [] ++ [k.decl] from rfl, indParamsOf_append, hnp]
    rfl

theorem smallRec_fresh_nested {base : VEnv} {E env rec} (hI : Inv base E env rec) {x : Name}
    (hf : Foreign km.prof E rec x) {k : KDecl} {r : RBlock} (hfr : RFresh km.prof env r) :
    smallRec km (E ++ [k]) (rec ++ [r]) x = smallRec km [k] [r] x := by
  rw [smallRec_append, smallRec_rec_append fun k hk lps nps tys u hd t ht => smallCond_fresh hI hfr hk hd ht,
    smallRec_foreign hf.names, Bool.false_or]
  refine smallRec_single_drop fun lps nps tys u _ t ht hx r' hr' => ?_
  cases hc : smallCond km r' tys nps
  · rfl
  · exact absurd (hx ▸ rec_mem_rbNames_of_smallCond hc ht) (hf.names r' hr')

theorem iotaOfPlain_single_nested {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {r : RBlock} (haux : r.tr.aux ≠ []) (x : Name) :
    iotaOfPlain kp s ir [r] x = none := by
  unfold iotaOfPlain
  rw [List.findSome?_eq_none_iff]
  intro r' hr'
  obtain rfl := List.mem_singleton.mp hr'
  have ha : r'.tr.aux.isEmpty = false := by
    cases h : r'.tr.aux with
    | nil => exact absurd h haux
    | cons _ _ => rfl
  dsimp only
  rw [ite_eq_left (by rw [ha, Bool.and_false]; rfl)]

theorem iota_fresh_nested {E : List KDecl} {rec : List RBlock} {x : Name} (hf : Foreign km.prof E rec x)
    (hxc : x ∉ coreNames) {k : KDecl} {r : RBlock} (haux : r.tr.aux ≠ []) :
    (recView km (E ++ [k]) (rec ++ [r])).iota x =
      iotaOfNested km.prof (smallRec km (E ++ [k]) (rec ++ [r])) (isRecK (E ++ [k])) (rec ++ [r]) x := by
  show ((iotaOf km.prof (smallRec km (E ++ [k]) (rec ++ [r])) (isRecK (E ++ [k])) (rec ++ [r]) x).orElse
    fun _ => coreIota (fun _ => true) (E ++ [k]) x) = _
  rw [coreIota_fresh hxc, orElse_none']
  unfold iotaOf
  rw [iotaOfPlain_append_foreign hf.names, iotaOfPlain_single_nested haux]
  rfl

def nestedAt (kp : Soulgem.Spec.KProfile) (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) (r : RBlock) :
    Option IotaK :=
    if r.tr.aux.isEmpty then none else
    let b := r.b
    let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
    if !names.contains c then none else
    let outs := nestedRecs kp r.tr b r.nuser
    (List.range outs.length).findSome? fun d => do
      let o ← outs[d]?
      guard (o.name == c)
      let t ← b.types[d]?
      let sm := kp.statedFlags && small c
      let lps := (List.range (if sm then b.uvars else b.recUvars kp)).map (.num `_u ·)
      let rules := (List.range t.ctors.length).filterMap fun q => do
        let (cn, rhs) ← o.rules[q]?
        let sc ← t.ctors[q]?
        some (cn, sc.fields.length, toExprK small (if sm then rhs.instL (.zero :: ownLevels b.uvars) else rhs))
      if d < r.nuser then
        some { lps, nparams := b.nparams, npre := b.pre, nidx := t.indices.length, rules, indName := t.name,
               isK := false, structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else
        let a ← r.tr.aux[d - r.nuser]?
        let .const C _ := (headArgs a.key).1 | none
        let (np, sl) ← indFactsOf isRec rec C
        some { lps, nparams := np, npre := b.pre, nidx := t.indices.length, rules, indName := C,
               isK := false, structLike := sl }

theorem iotaOfNested_eq {kp : Soulgem.Spec.KProfile} (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) :
    iotaOfNested kp small isRec rec c = rec.findSome? (nestedAt kp small isRec rec c) := rfl

theorem findSome?_single {α β : Type} (f : α → Option β) (a : α) : [a].findSome? f = f a := by
  simp only [List.findSome?_cons, List.findSome?_nil]
  cases f a <;> rfl

theorem nestedAt_foreign {kp : Soulgem.Spec.KProfile} {s ir : Name → Bool} {W : List RBlock} {x : Name} {r : RBlock} (hx : x ∉ rbNames kp r) :
    nestedAt kp s ir W x r = none := by
  unfold nestedAt
  split
  · rfl
  · next ha =>
    dsimp only
    split
    · rfl
    · rw [List.findSome?_eq_none_iff]
      intro d hd
      simp only [bind, Option.bind]
      cases ho : (nestedRecs kp r.tr r.b r.nuser)[d]? with
      | none => rfl
      | some o =>
        simp only [guard]
        have hne : o.name ≠ x := fun he => hx (he ▸ mem_rbNames_nested (by simpa using ha)
          (List.mem_of_getElem? ho))
        rw [ite_eq_right (by simp only [beq_iff_eq]; exact hne)]
        rfl

theorem nestedAt_congr {kp : Soulgem.Spec.KProfile} {s s' ir ir' : Name → Bool} {W W' : List RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name} {r : RBlock}
    (hir : ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us → indFactsOf ir' W' C = indFactsOf ir W C)
    (hP : ∀ I, nestedAt kp s ir W x r = some I → ∀ q ∈ I.rules, Good Q q.2.2) (hx : s' x = s x) :
    nestedAt kp s' ir' W' x r = nestedAt kp s ir W x r := by
  unfold nestedAt at hP ⊢
  rw [hx]
  split
  · rfl
  · next ha =>
    dsimp only at hP ⊢
    rw [ite_eq_right (by simpa using ha)] at hP
    split
    · rfl
    · next hn =>
      rw [ite_eq_right hn] at hP
      refine findSome?_congr'' (P := fun I => ∀ q ∈ I.rules, Good Q q.2.2) ?_ hP
      intro d hd hPd
      simp only [bind, Option.bind] at hPd ⊢
      revert hPd
      cases (nestedRecs kp r.tr r.b r.nuser)[d]? with
      | none => intro; rfl
      | some o =>
        simp only
        cases (guard ((o.name == x) = true) : Option Unit) with
        | none => intro; rfl
        | some u =>
          simp only
          cases ht : r.b.types[d]? with
          | none => intro; rfl
          | some t =>
            simp only
            split
            · next hdn =>
              intro hPd
              have hg' := hPd _ rfl
              rw [hir d hdn t ht]
              congr 2
              refine filterMap_congr_good ?_ ?_ hg'
              · intro q _ y hy hgy
                revert hy
                cases o.rules[q]? with
                | none => intro hy; cases hy
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro hy; cases hy
                  | some sc =>
                    simp only [Option.some.injEq]
                    intro hy; subst hy
                    rw [toExprK_congr hs hgy]
              · intro q _ hy
                revert hy
                cases o.rules[q]? with
                | none => intro; rfl
                | some cr =>
                  simp only
                  cases t.ctors[q]? with
                  | none => intro; rfl
                  | some sc => intro hy; cases hy
            · cases ha' : r.tr.aux[d - r.nuser]? with
              | none => intro; rfl
              | some a =>
                simp only
                have ham := List.mem_of_getElem? ha'
                cases hh : (headArgs a.key).fst with
                | const C us =>
                  simp only
                  rw [hin a ham C us hh]
                  cases indFactsOf ir W C with
                  | none => intro; rfl
                  | some p =>
                      obtain ⟨np, sl⟩ := p
                      simp only
                      intro hPd
                      have hg' := hPd _ rfl
                      congr 2
                      refine filterMap_congr_good ?_ ?_ hg'
                      · intro q _ y hy hgy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro hy; cases hy
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro hy; cases hy
                          | some sc =>
                            simp only [Option.some.injEq]
                            intro hy; subst hy
                            rw [toExprK_congr hs hgy]
                      · intro q _ hy
                        revert hy
                        cases o.rules[q]? with
                        | none => intro; rfl
                        | some cr =>
                          simp only
                          cases t.ctors[q]? with
                          | none => intro; rfl
                          | some sc => intro hy; cases hy
                | _ => intro; rfl

theorem iotaOfNested_congr2 {kp : Soulgem.Spec.KProfile} {s s' ir ir' : Name → Bool} {L L' : List RBlock} {r : RBlock} {Q : Name → Prop}
    (hs : ∀ y, Q y → s' y = s y) {x : Name} (hL : ∀ r ∈ L, x ∉ rbNames kp r) (hL' : ∀ r ∈ L', x ∉ rbNames kp r)
    (hir : ∀ d < r.nuser, ∀ t, r.b.types[d]? = some t → ir' t.name = ir t.name)
    (hin : ∀ a ∈ r.tr.aux, ∀ C us, (headArgs a.key).1 = .const C us →
      indFactsOf ir' (L' ++ [r]) C = indFactsOf ir (L ++ [r]) C)
    (hg : ∀ I, iotaOfNested kp s ir (L ++ [r]) x = some I → ∀ q ∈ I.rules, Good Q q.2.2) (hx : s' x = s x) :
    iotaOfNested kp s' ir' (L' ++ [r]) x = iotaOfNested kp s ir (L ++ [r]) x := by
  have h1 : L.findSome? (nestedAt kp s ir (L ++ [r]) x) = none :=
    List.findSome?_eq_none_iff.mpr fun r' hr' => nestedAt_foreign (hL r' hr')
  have h2 : L'.findSome? (nestedAt kp s' ir' (L' ++ [r]) x) = none :=
    List.findSome?_eq_none_iff.mpr fun r' hr' => nestedAt_foreign (hL' r' hr')
  have hz : iotaOfNested kp s ir (L ++ [r]) x = nestedAt kp s ir (L ++ [r]) x r := by
    rw [iotaOfNested_eq, List.findSome?_append, h1, Option.none_or, findSome?_single]
  rw [hz, iotaOfNested_eq, List.findSome?_append, h2, Option.none_or, findSome?_single]
  exact nestedAt_congr hs hir hin (fun I hI => hg I (hz ▸ hI)) hx

theorem isRecK_undeclared {E : List KDecl} {x : Name}
    (h : ∀ k' ∈ E, ∀ lps nps tys u, k'.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, t.name ≠ x) (k : KDecl) :
    isRecK (E ++ [k]) x = isRecK [k] x := by
  unfold isRecK
  rw [List.map_append, List.findSome?_append, List.findSome?_eq_none_iff.mpr ?_]
  · rfl
  · intro d hd
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hd
    rcases k' with ⟨d', rs⟩
    cases d' with
    | inductDecl lps nps tys u =>
      have hn : tys.any (·.name == x) = false :=
        List.any_eq_false.mpr fun t ht he => h _ hk' lps nps tys u rfl t ht (beq_iff_eq.mp he)
      simp [hn]
    | _ => rfl

theorem isRecK_fresh {E : List KDecl} {env : VEnv}
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {x : Name} (hx : env.constants x = none) (k : KDecl) : isRecK (E ++ [k]) x = isRecK [k] x :=
  isRecK_undeclared (fun k' hk' lps nps tys u hd t ht he => hent k' hk' lps nps tys u hd t ht (he ▸ hx)) k

theorem find_none_of_types {rec : List RBlock} {x : Name} (hs : ∀ r ∈ rec, RShape r)
    (h : ∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ x) : RBlock.find rec x = none := by
  have hf : ∀ r ∈ rec, ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
    intro r hr
    rw [List.find?_eq_none]
    intro d hd heq
    have hle : r.nuser ≤ r.b.types.length := by
      rcases hs r hr with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
    have hd' := List.mem_range.mp hd
    have hdt : d < r.b.types.length := by omega
    rw [getElem!_pos r.b.types d hdt] at heq
    have hdt' : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
    have hm := List.getElem_mem hdt'
    rw [List.getElem_take] at hm
    exact h r hr _ hm (beq_iff_eq.mp heq)
  unfold RBlock.find
  exact List.findSome?_eq_none_iff.mpr fun r hr => by rw [hf r hr]; rfl

theorem find_base_none {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {c : Name}
    (hb : ¬base.constants c = none) (hcN : c ≠ `Nonempty) : RBlock.find rec c = none :=
  find_none_of_types (fun r hr => (hI.recs r hr).1) fun r hr t ht he => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with h | ⟨rfl, -⟩
    · exact hb (he ▸ h)
    · exact hcN (he ▸ neR_types (List.mem_of_mem_take ht))

theorem find_ne_none {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec)
    (hE : hasCoreDecl E `Nonempty = false) (hb : base.constants `Nonempty ≠ none) :
    RBlock.find rec `Nonempty = none :=
  find_none_of_types (fun r hr => (hI.recs r hr).1) fun r hr t ht he => by
    rcases (hJ.names r hr t.name (mem_rbNames_type ht)).2 with h | ⟨-, h⟩
    · exact hb (he ▸ h)
    · rw [hE] at h; cases h

theorem indFactsOf_split {ir : Name → Bool} {rec l : List RBlock} {x : Name} (h : RBlock.find rec x = none) :
    indFactsOf ir (rec ++ l) x = indFactsOf ir l x := by
  unfold indFactsOf RBlock.find at *
  rw [List.findSome?_append, h]; rfl

theorem indFactsOf_congr_ir {ir ir' : Name → Bool} {l : List RBlock} {x : Name} (h : ir' x = ir x) :
    indFactsOf ir' l x = indFactsOf ir l x := by
  unfold indFactsOf; rw [h]

theorem indFactsOf_none {ir : Name → Bool} {rec : List RBlock} {x : Name} (h : RBlock.find rec x = none) :
    indFactsOf ir rec x = none := by
  unfold indFactsOf; rw [h]; rfl

theorem Step.ne_new {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec') {k : KDecl}
    {l : List RBlock} (hE : E' = E ++ [k]) (hr : rec' = rec ++ l) (hI : Inv base E env rec)
    (hk : isNonemptyDecl k.decl = true) (hb : base.constants `Nonempty ≠ none) :
    hasCoreDecl E `Nonempty = false ∧ l = [neR] := by
  obtain ⟨lps₀, nps₀, t₀, u₀, hd₀, ht₀⟩ := isNonemptyDecl_eq hk
  cases h with
  | core _ hne =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    refine ⟨(neOk_spec hne hk).1, ?_⟩
    rw [coreRecK_eq, ite_eq_left hk] at hr
    exact (List.append_cancel_left hr).symm
  | defn | thm | opaq =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
  | plain hnm hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
    exfalso
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm (List.mem_singleton_self t₀)
    apply hb; rw [← ht₀, ← he]
    exact fresh_of_le hI.le ((plain_fresh hadd).types t' (by rw [take_nuser rfl]; exact ht'))
  | nested haux _ hnm _ hadd =>
    obtain rfl := List.singleton_inj.mp (List.append_cancel_left hE.symm)
    cases hd₀
    exfalso
    obtain ⟨t', ht', he⟩ := name_mem_of_map hnm (List.mem_singleton_self t₀)
    apply hb; rw [← ht₀, ← he]
    exact fresh_of_le hI.le ((nested_fresh haux hadd).types t' ht')

theorem Rel.facts_step {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {l : List RBlock}
    {zenv' env' : VEnv} (hR : Rel km zN zE zenv zrec E env rec)
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec) (hI : Inv base E env rec)
    (hJ : Inv2 km.prof base E env rec) (hzJ' : Inv2 km.prof base (zE ++ [k]) zenv' (zrec ++ l))
    (hJ' : Inv2 km.prof base (E ++ [k]) env' (rec ++ l))
    (hzs : Step km.prof base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step km.prof base E env rec (E ++ [k]) env' (rec ++ l))
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none) :
    ∀ c, PAt zN (zE ++ [k]) zenv' c → indFactsOf (isRecK (E ++ [k])) (rec ++ l) c =
      indFactsOf (isRecK (zE ++ [k])) (zrec ++ l) c := by
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  intro c hc
  by_cases hb : base.constants c = none
  · by_cases hz : zenv.constants c = none
    · have hx := hnew c hz hc.2.1
      have hfp := foreign_fresh hI hJ hx
      have hfz := foreign_fresh hzI hzJ hz
      rw [indFactsOf_split (find_none_foreign hfp.shape hfp.names),
        indFactsOf_split (find_none_foreign hfz.shape hfz.names),
        indFactsOf_congr_ir (isRecK_fresh hI.ent hx k), indFactsOf_congr_ir (isRecK_fresh hzI.ent hz k)]
    · have hp : PAt zN zE zenv c := ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
      rw [hs.indFactsOf_eq ⟨present_of_le hR.le hz, fun m hm => hR.core m (hp.2.2.1 m hm)⟩,
        hzs.indFactsOf_eq ⟨hz, hp.2.2.1⟩]
      exact hR.facts c hp
  · by_cases hcN : c = `Nonempty
    · subst hcN
      have hdep : coreDep `Nonempty = some `Nonempty := by decide
      have hzc' := hc.2.2.1 _ hdep
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · have hp : PAt zN zE zenv `Nonempty := ⟨hc.1, present_of_le hzI.le hb,
          fun m hm => by rw [hdep] at hm; cases hm; exact hzc, fun m hm => by simp [typeDeps] at hm⟩
        rw [hs.indFactsOf_eq ⟨present_of_le hR.le hp.2.1, fun m hm => hR.core m (hp.2.2.1 m hm)⟩,
          hzs.indFactsOf_eq ⟨hp.2.1, hp.2.2.1⟩]
        exact hR.facts _ hp
      · have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        have hk := isNonemptyDecl_of_hasCoreDecl hkc
        obtain ⟨hE, rfl⟩ := hs.ne_new rfl rfl hI hk hbNe
        obtain ⟨hzE, -⟩ := hzs.ne_new rfl rfl hzI hk hbNe
        rw [indFactsOf_split (find_ne_none hI hJ hE hbNe), indFactsOf_split (find_ne_none hzI hzJ hzE hbNe),
          indFactsOf_congr_ir (isRecK_undeclared (ne_undeclared hJ hE hbNe) k),
          indFactsOf_congr_ir (isRecK_undeclared (ne_undeclared hzJ hzE hbNe) k)]
    · rw [indFactsOf_none (find_base_none (hs.inv hI) hJ' hb hcN),
        indFactsOf_none (find_base_none (hzs.inv hzI) hzJ' hb hcN)]

theorem Step.isRecK_new {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (h : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) (hb : base.constants `Nonempty ≠ none) {k : KDecl}
    {l : List RBlock} (hr : rec' = rec ++ l) :
    ∀ r ∈ l, r.tr.aux = [] → ∀ t ∈ r.b.types, isRecK (E ++ [k]) t.name = isRecK [k] t.name := by
  intro r hrl ha t ht
  rcases h.newShape with h0 | ⟨r', h1, -, hn⟩
  · rw [h0] at hr
    have : l = [] := List.append_right_eq_self.mp hr.symm
    subst this; cases hrl
  · rw [h1] at hr
    obtain rfl := (List.append_cancel_left hr).symm
    obtain rfl := List.mem_singleton.mp hrl
    rcases hn with hf | ⟨rfl, hE⟩
    · exact isRecK_fresh hI.ent (hf.types t (by rw [hf.plain_take ha]; exact ht)) k
    · exact isRecK_undeclared (fun k' hk' lps nps tys u hd t' ht' he =>
        ne_undeclared hJ hE hb k' hk' lps nps tys u hd t' ht' (he.trans (neR_types ht))) k

/-! ### `indKOf` after a step both chains take -/

theorem indKOf_snoc_congr {ds ds' : List Declaration} (d : Declaration) {c : Name}
    (h : (∀ lps nps tys u, d = .inductDecl lps nps tys u → (tys.any fun t => t.name == c) = false) →
      indKOf ds' c = indKOf ds c) :
    indKOf (ds' ++ [d]) c = indKOf (ds ++ [d]) c := by
  rw [indKOf_append, indKOf_append]
  cases d with
  | inductDecl lps nps tys u =>
    dsimp only
    cases hf : tys.find? (·.name == c) with
    | some t => rfl
    | none =>
      exact h fun lps' nps' tys' u' he => by
        cases he
        exact List.any_eq_false.mpr fun t ht he => (List.find?_eq_none.mp hf t ht) he
  | _ => exact h fun _ _ _ _ he => by cases he

theorem indKOf_base_none {base : VEnv} {E : List KDecl}
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    {c : Name} (hc : base.constants c ≠ none) (hrow : ∀ a l, (c, a, l) ∉ coreShape) :
    indKOf (E.map KDecl.decl) c = none := by
  induction E using list_snoc_induction with
  | nil => rfl
  | snoc E k ih =>
    have ih := ih fun k' hk' => hJ k' (List.mem_append_left _ hk')
    rw [List.map_append, List.map_singleton, indKOf_append_other _ _ fun lps nps tys u hd => ?_, ih]
    refine List.any_eq_false.mpr fun t ht he => ?_
    have htc := beq_iff_eq.mp he
    obtain ⟨-, hr⟩ := hJ k (List.mem_append_right _ (.head _)) lps nps tys u hd t ht (htc ▸ hc)
    exact hrow _ _ (htc ▸ hr)

theorem indKOf_step_base {base : VEnv} {zN : Name → Prop} {zE E : List KDecl} {zenv zenv' : VEnv} {k : KDecl}
    (hzJ : ∀ k ∈ zE, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    (hJ : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys,
      base.constants t.name ≠ none → tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
    (hle : base ≤ zenv) (hS : ∀ c, PAt zN zE zenv c → indKOf (E.map KDecl.decl) c = indKOf (zE.map KDecl.decl) c)
    {c : Name} (hb : base.constants c ≠ none) (hc : PAt zN (zE ++ [k]) zenv' c) :
    indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c := by
  rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
  refine indKOf_snoc_congr _ fun hk => ?_
  by_cases hrow : ∃ a l, (c, a, l) ∈ coreShape
  · obtain ⟨a, l, hr⟩ := hrow
    have hdep := (coreShape_row hr).2
    have hz := hc.2.2.1 c hdep
    have hk1 : hasCoreDecl [k] c = false := by
      rw [hasCoreDecl_single]
      rcases k with ⟨d, rs⟩
      cases d with
      | inductDecl lps nps tys u =>
        rcases tys with _ | ⟨t, _ | ⟨t2, tys⟩⟩
        · rfl
        · simpa using hk lps nps [t] u rfl
        · rfl
      | _ => rfl
    rw [hasCoreDecl_append, hk1, Bool.or_false] at hz
    have htd : typeDeps c = [] := by
      simp only [coreShape, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hr
      rcases hr with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide
    exact hS c ⟨hc.1, present_of_le hle hb, fun m hm => by rw [hdep] at hm; cases hm; exact hz,
      fun m hm => by rw [htd] at hm; cases hm⟩
  · have hrow' : ∀ a l, (c, a, l) ∉ coreShape := fun a l h => hrow ⟨a, l, h⟩
    rw [indKOf_base_none hJ hb hrow', indKOf_base_none hzJ hb hrow']

theorem indKOf_step_fresh {zE E : List KDecl} {zenv env : VEnv} {k : KDecl}
    (hzent : ∀ k ∈ zE, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, zenv.constants t.name ≠ none)
    (hent : ∀ k ∈ E, ∀ lps nps tys u, k.decl = .inductDecl lps nps tys u → ∀ t ∈ tys, env.constants t.name ≠ none)
    {c : Name} (hz : zenv.constants c = none) (hx : env.constants c = none) :
    indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c := by
  rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
  exact indKOf_snoc_congr _ fun _ => by rw [indKOf_fresh hent hx, indKOf_fresh hzent hz]

theorem same_post {base : VEnv} {Q : Name → Prop} {zE E : List KDecl} {zenv env zenv' env' : VEnv}
    {zrec rec : List RBlock} {k : KDecl} {l : List RBlock} {c : Name}
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec) (hI : Inv base E env rec)
    (hJ : Inv2 km.prof base E env rec) (hb : base.constants `Nonempty ≠ none)
    (hzs : Step km.prof base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step km.prof base E env rec (E ++ [k]) env' (rec ++ l)) (hpl : ∀ r ∈ l, r.tr.aux = [])
    (hfz : Foreign km.prof zE zrec c) (hfp : Foreign km.prof E rec c) (hnpz : indParamsOf (zE.map KDecl.decl) c = none)
    (hnp : indParamsOf (E.map KDecl.decl) c = none)
    (hcd : ∀ m, coreDep c = some m → hasCoreDecl (E ++ [k]) m = hasCoreDecl (zE ++ [k]) m)
    (hsmall : ∀ y, Q y → smallRec km (E ++ [k]) (rec ++ l) y = smallRec km (zE ++ [k]) (zrec ++ l) y) (hc : Q c)
    (hg : ∀ I, (recView km (zE ++ [k]) (zrec ++ l)).iota c = some I → ∀ r ∈ I.rules, Good Q r.2.2)
    (hK : indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c) :
    Same km (· = c) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) := by
  have hsz := hzs.fresh_small hzI hzJ hfz rfl rfl hpl
  have hsp := hs.fresh_small hI hJ hfp rfl rfl hpl
  obtain ⟨a1, -, a3, a4, a5, a6, a7⟩ := post_foreign (k := k) hfp hnp hpl hsp.1 hsp.2
  obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := post_foreign (k := k) hfz hnpz hpl hsz.1 hsz.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx <;> subst hx
  · rw [a1, b1]
  · exact hsmall x hc
  · rw [a3, b3, coreIota_congr hcd]
    rw [iotaOfPlain_congr (ir := isRecK (zE ++ [k])) (ir' := isRecK (E ++ [k])) hsmall (hsmall x hc)
      (fun r hr ha t ht => by
        rw [hs.isRecK_new hI hJ hb rfl r hr ha t ht, hzs.isRecK_new hzI hzJ hb rfl r hr ha t ht])
      fun I hI' r hr => hg I (by rw [b3, hI']; rfl) r hr]
  · rw [a4, b4, coreCtorParams_congr hcd]
  · rw [a5, b5]
  · rw [a6, b6]
  · rw [a7, b7]
  · rw [indOf_append_foreign hfp.shape hfp.names, indOf_append_foreign hfz.shape hfz.names]
  · exact hK
  · rw [piSiteOf_congr a6 (piFind_append_foreign hfp.names), piSiteOf_congr b6 (piFind_append_foreign hfz.names)]

theorem hasCoreDecl_neNames {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec} (hJ : Inv2 kp base E env rec)
    (hE : hasCoreDecl E `Nonempty = false) {c : Name} (hc : c ∈ neNames) (hb : base.constants c ≠ none) :
    hasCoreDecl E c = false := by
  cases h : hasCoreDecl E c
  · rfl
  · have h1 := hasCoreDecl_base hJ h hb
    rw [coreDep_neNames hc] at h1
    obtain rfl := (Option.some.inj h1).symm
    rw [hE] at h; cases h

theorem typeDeps_neNames {c : Name} (hc : c ∈ neNames) : typeDeps c = [] := by
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem Rel.stepB {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {l : List RBlock}
    {zenv' env' : VEnv} (hR : Rel km zN zE zenv zrec E env rec) (hcg : CG km zN zE zenv zrec)
    (hcg' : CG km zN (zE ++ [k]) zenv' (zrec ++ l))
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec)
    (hzs : Step km.prof base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ l))
    (hs : Step km.prof base E env rec (E ++ [k]) env' (rec ++ l)) (hpl : ∀ r ∈ l, r.tr.aux = [])
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') :
    Rel km zN (zE ++ [k]) zenv' (zrec ++ l) (E ++ [k]) env' (rec ++ l) := by
  have hzI' := hzs.inv hzI
  have hzJ' := hzs.inv2 hzI hzJ
  have hI' := hs.inv hI
  have hJ' := hs.inv2 hI hJ
  have hcoreP : ∀ m, hasCoreDecl (zE ++ [k]) m = true → hasCoreDecl (E ++ [k]) m = true := by
    intro m hm
    rw [hasCoreDecl_append] at hm ⊢
    cases h : hasCoreDecl zE m
    · rw [h, Bool.false_or] at hm; rw [hm, Bool.or_true]
    · rw [hR.core m h]; rfl
  have hpre : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c = none → zenv.constants c ≠ none →
      PAt zN zE zenv c := fun c hc hb hz => ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
  have hSB : Same km (PAt zN zE zenv) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) :=
    (hzs.same hzI hzJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)).symm.trans (hR.stepA hcg hI hJ hs).same
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  have hKB : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c :=
    fun c hc hb => indKOf_step_base hzJ.entCore hJ.entCore hzI.le hR.same.indK hb hc
  have hcase : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      (c ∈ neNames ∧ hasCoreDecl zE `Nonempty = true ∧ PAt zN zE zenv c) ∨
      (c ∈ neNames ∧ isNonemptyDecl k.decl = true ∧ hasCoreDecl E `Nonempty = false ∧
        hasCoreDecl zE `Nonempty = false ∧ l = [neR]) ∨ c ∉ neNames := by
    intro c hc hb
    by_cases hn : c ∈ neNames
    · have hdep := coreDep_neNames hn
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · exact .inl ⟨hn, hzc, hc.1, present_of_le hzI.le hb, fun m hm => by rw [hdep] at hm; cases hm; exact hzc,
          fun m hm => by rw [typeDeps_neNames hn] at hm; cases hm⟩
      · have hzc' := hc.2.2.1 _ hdep
        have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        have hk := isNonemptyDecl_of_hasCoreDecl hkc
        obtain ⟨hE, rfl⟩ := hs.ne_new rfl rfl hI hk hbNe
        exact .inr (.inl ⟨hn, hk, hE, (hzs.ne_new rfl rfl hzI hk hbNe).1, rfl⟩)
    · exact .inr (.inr hn)
  have hfz : ∀ x, zenv.constants x = none → _ := fun x hx =>
    have hf := foreign_fresh hzI hzJ hx
    have hsm := hzs.fresh_small hzI hzJ hf rfl rfl hpl
    post_fresh (k := k) hf (coreNames_base hbase hzI.le hx) (indParamsOf_fresh hzI.ent hx) hpl hsm.1 hsm.2
  have hfp : ∀ x, env.constants x = none → _ := fun x hx =>
    have hf := foreign_fresh hI hJ hx
    have hsm := hs.fresh_small hI hJ hf rfl rfl hpl
    post_fresh (k := k) hf (coreNames_base hbase hI.le hx) (indParamsOf_fresh hI.ent hx) hpl hsm.1 hsm.2
  have hnpne : ∀ {E env rec}, Inv2 km.prof base E env rec → hasCoreDecl E `Nonempty = false → ∀ c ∈ neNames,
      base.constants c ≠ none → indParamsOf (E.map KDecl.decl) c = none := fun hJ hE c hn hb => by
    rw [indParamsOf_base hJ.entCore hb, hasCoreDecl_neNames hJ hE hn hb]; rfl
  have hsmall : ∀ c, PAt zN (zE ++ [k]) zenv' c →
      smallRec km (E ++ [k]) (rec ++ l) c = smallRec km (zE ++ [k]) (zrec ++ l) c := by
    intro c hc
    by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · rw [(hfp c (hnew c hz hc.2.1)).2.1, (hfz c hz).2.1]
      · exact hSB.small c (hpre c hc hb hz)
    · rcases hcase c hc hb with ⟨-, -, hp⟩ | ⟨hn, -, hE, hzE, -⟩ | hne
      · exact hSB.small c hp
      · have hfp' := foreign_base hI hJ hb (.inr hE)
        have hfz' := foreign_base hzI hzJ hb (.inr hzE)
        have hsp := hs.fresh_small hI hJ hfp' rfl rfl hpl
        have hsz := hzs.fresh_small hzI hzJ hfz' rfl rfl hpl
        rw [(post_foreign (k := k) hfp' (hnpne hJ hE c hn hb) hpl hsp.1 hsp.2).2.1,
          (post_foreign (k := k) hfz' (hnpne hzJ hzE c hn hb) hpl hsz.1 hsz.2).2.1]
      · exact (same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)])
          (.inl hne) (hKB c hc hb)).small c rfl
  have hSA : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      Same km (· = c) (zE ++ [k]) (zrec ++ l) (E ++ [k]) (rec ++ l) := fun c hc hb => by
    rcases hcase c hc hb with ⟨-, -, hp⟩ | ⟨hn, hk, hE, hzE, -⟩ | hne
    · exact hSB.mono (fun y hy => hy ▸ hp)
    · have hcd : ∀ m, coreDep c = some m → hasCoreDecl (E ++ [k]) m = hasCoreDecl (zE ++ [k]) m := by
        intro m hm
        rw [coreDep_neNames hn] at hm; cases hm
        rw [hasCoreDecl_append, hasCoreDecl_append, hasCoreDecl_single_ne hk, Bool.or_true, Bool.or_true]
      exact same_post hzI hzJ hI hJ hbNe hzs hs hpl (foreign_base hzI hzJ hb (.inr hzE))
        (foreign_base hI hJ hb (.inr hE)) (hnpne hzJ hzE c hn hb) (hnpne hJ hE c hn hb) hcd hsmall hc
        (fun I hI' r hr => (hcg'.iotaGood c hc I hI' r hr).2) (hKB c hc hb)
    · exact same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)]) (.inl hne)
        (hKB c hc hb)
  refine ⟨Same.of_pointwise fun c hc => ?_, hle, hcoreP, fun hn => ?_,
    Rel.facts_step hbase hR hzI hzJ hI hJ hzJ' hJ' hzs hs hnew⟩
  · by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · obtain ⟨a1, -, a3, a4, a5, a6, a7⟩ := hfp c (hnew c hz hc.2.1)
        obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := hfz c hz
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx <;> subst hx
        · rw [a1, b1]
        · exact hsmall x hc
        · rw [a3, b3]
          exact iotaOfPlain_congr (ir := isRecK (zE ++ [k])) (ir' := isRecK (E ++ [k])) hsmall (hsmall x hc)
            (fun r hr ha t ht => by
              rw [hs.isRecK_new hI hJ hbNe rfl r hr ha t ht, hzs.isRecK_new hzI hzJ hbNe rfl r hr ha t ht])
            fun I hI' r hr => (hcg'.iotaGood x hc I (by rw [b3]; exact hI') r hr).2
        · rw [a4, b4]
        · rw [a5, b5]
        · rw [a6, b6]
        · rw [a7, b7]
        · rw [indOf_append_foreign (foreign_fresh hI hJ (hnew _ hz hc.2.1)).shape
              (foreign_fresh hI hJ (hnew _ hz hc.2.1)).names,
            indOf_append_foreign (foreign_fresh hzI hzJ hz).shape (foreign_fresh hzI hzJ hz).names]
        · exact indKOf_step_fresh hzI.ent hI.ent hz (hnew _ hz hc.2.1)
        · rw [piSiteOf_congr a6 (piFind_append_foreign (foreign_fresh hI hJ (hnew _ hz hc.2.1)).names),
            piSiteOf_congr b6 (piFind_append_foreign (foreign_fresh hzI hzJ hz).names)]
      · exact hSB.mono (fun y hy => hy ▸ hpre c hc hb hz)
    · exact hSA c hc hb
  · rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (hR.nat h)
    · exact List.mem_append_right _ h

/-! ## Part 9: the kind matrix of a step both chains take, and `chain_rel` -/

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons]; rw [h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem nestedAppK_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    {ns : List Name} {e : Expr} (he : Good Q e) : nestedAppK np' ns e = nestedAppK np ns e := by
  unfold nestedAppK
  have hf := (good_spine he).1
  generalize spine e = p at hf ⊢
  obtain ⟨f, as⟩ := p
  cases f with
  | const c us => dsimp only at hf ⊢; rw [h c hf]
  | _ => rfl

theorem hasNestedK_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    (ns : List Name) : ∀ {e : Expr}, Good Q e → hasNestedK np' ns e = hasNestedK np ns e
  | .app f a, he => by
    simp only [hasNestedK]
    rw [nestedAppK_congr h he, hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .lam _ t b _, he => by
    simp only [hasNestedK]; rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .forallE _ t b _, he => by
    simp only [hasNestedK]; rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2]
  | .letE _ t v b _, he => by
    simp only [hasNestedK]
    rw [hasNestedK_congr h ns he.1, hasNestedK_congr h ns he.2.1, hasNestedK_congr h ns he.2.2]
  | .mdata _ e, he => by simp only [hasNestedK]; exact hasNestedK_congr h ns he
  | .proj _ _ e, he => by simp only [hasNestedK]; exact hasNestedK_congr h ns he.2
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl

theorem notNestedP_congr {np np' : Name → Option Nat} {Q : Name → Prop} (h : ∀ c, Q c → np' c = np c)
    {nps : Nat} {tys : List InductiveType} (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good Q c.type) :
    notNestedP np' nps tys = notNestedP np nps tys := by
  unfold notNestedP
  apply all_congr'
  intro t ht
  apply all_congr'
  intro c hc
  cases hd : dropPis nps c.type with
  | none => rfl
  | some e => dsimp only; rw [hasNestedK_congr h _ (good_dropPis nps (htys t ht c hc) hd)]

theorem siteOfAll_nil_none {kp : Soulgem.Spec.KProfile} {x : Name} (hx : x ∉ coreNames) : siteOfAll kp (fun _ => true) [] x = none := by
  have h1 : (x == `Iff) = false := beq_false_of_ne' fun h => hx (by rw [h]; decide)
  have h2 : (x == `Nonempty) = false := beq_false_of_ne' fun h => hx (by rw [h]; decide)
  unfold siteOfAll siteOf
  rw [h1, h2]; rfl

theorem readers_fresh {base : VEnv} (hbase : HBase base) {E env rec} (hI : Inv base E env rec)
    (hJ : Inv2 km.prof base E env rec) {x : Name} (hx : env.constants x = none) :
    defValOf E x = none ∧ (recView km E rec).iota x = none ∧ (recView km E rec).ctor x = none ∧
      (recView km E rec).small x = false ∧ typeOfEnvV (recView km E rec).small env x = none ∧ siteOfAll km.prof (fun _ => true) rec x = none := by
  have hf := foreign_fresh hI hJ hx
  have hxc := coreNames_base hbase hI.le hx
  refine ⟨defValOf_foreign hf.defs, ?_, ?_, smallRec_foreign hf.names, by unfold typeOfEnvV; rw [hx]; rfl, ?_⟩
  · show ((iotaOf km.prof (smallRec km E rec) (isRecK E) rec x).orElse fun _ => coreIota (fun _ => true) E x) = none
    rw [iotaOf_foreign hf.names, coreIota_fresh hxc]; rfl
  · show ((ctorParamsOf rec x).orElse fun _ => coreCtorParams (fun _ => true) E x) = none
    rw [ctorParamsOf_foreign hf.names, coreCtorParams_fresh hxc]; rfl
  · rw [siteOfAll_foreign hf.shape hf.names, siteOfAll_nil_none hxc]

theorem agree_extend_fresh {base : VEnv} (hbase : HBase base) {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {P F : Name → Prop}
    (hA : Agree P (defValOf zE) (defValOf E) (recView km zE zrec) (recView km E rec)
      (typeOfEnvV (recView km zE zrec).small zenv) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) zrec) (siteInfo km.prof (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll km.prof (fun _ => true) rec S = siteOfAll km.prof (fun _ => true) zrec S)
    (hpa : ∀ S, P S → piSiteOf km.prof (fun _ => true) rec S = piSiteOf km.prof (fun _ => true) zrec S)
    (hF : ∀ x, F x → zenv.constants x = none ∧ env.constants x = none) :
    Agree (fun c => P c ∨ F c) (defValOf zE) (defValOf E) (recView km zE zrec) (recView km E rec)
        (typeOfEnvV (recView km zE zrec).small zenv) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) zrec)
        (siteInfo km.prof (fun _ => true) rec) ∧
      (∀ S, (P S ∨ F S) → siteOfAll km.prof (fun _ => true) rec S = siteOfAll km.prof (fun _ => true) zrec S) ∧
      ∀ S, (P S ∨ F S) → piSiteOf km.prof (fun _ => true) rec S = piSiteOf km.prof (fun _ => true) zrec S := by
  have hm : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have rz := fun x (hx : F x) => readers_fresh hbase hzI hzJ (hF x hx).1
  have rp := fun x (hx : F x) => readers_fresh hbase hI hJ (hF x hx).2
  have pz : ∀ x, F x → piSiteOf km.prof (fun _ => true) zrec x = none := fun x hx => by
    have hf := foreign_fresh hzI hzJ (hF x hx).1
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have pp : ∀ x, F x → piSiteOf km.prof (fun _ => true) rec x = none := fun x hx => by
    have hf := foreign_fresh hI hJ (hF x hx).2
    rw [piSiteOf_foreign hf.shape hf.names, piSiteOf_nil]
  have sz : ∀ x, F x → siteInfo km.prof (fun _ => true) zrec x = none := fun x hx => by
    unfold siteInfo; rw [(rz x hx).2.2.2.2.2, pz x hx]; rfl
  have sp : ∀ x, F x → siteInfo km.prof (fun _ => true) rec x = none := fun x hx => by
    unfold siteInfo; rw [(rp x hx).2.2.2.2.2, pp x hx]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hA.coreEq, hA.quotEq, ?_, ?_, ?_, ?_, hA.rootEq⟩, ?_, ?_⟩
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

/-! ### The closure chain's shape -/

theorem ZSteps.nil {base : VEnv} {zN : Name → Prop} {zenv : VEnv} {zrec : List RBlock}
    (h : ZSteps km base zN [] zenv zrec) : zenv = base ∧ zrec = [] := by
  generalize hZ : ([] : List KDecl) = Z at h
  cases h
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact absurd (List.append_eq_nil_iff.mp hZ.symm).2 (List.cons_ne_nil _ _)

theorem sublist_snoc {α : Type} {l E : List α} {a : α} (h : l.Sublist (E ++ [a])) :
    l.Sublist E ∨ ∃ l', l = l' ++ [a] ∧ l'.Sublist E := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, rfl, hr⟩
  · rw [List.sublist_nil.mp h2, List.append_nil]; exact .inl h1
  · rw [List.sublist_nil.mp hr]; exact .inr ⟨l₁, rfl, h1⟩

/-! ### Refutations: a core entry is not a block, a plain block is not a nested one -/

theorem coreLike_ind {base : VEnv} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    (hc : CoreLike base (.inductDecl lps nps tys u)) : ∃ t, tys = [t] ∧ base.constants t.name ≠ none := by
  rcases hc with h | ⟨_, h⟩ | ⟨_, _, t, h, -, hb⟩
  · cases h
  · cases h
  · cases h; exact ⟨t, rfl, hb⟩

theorem plain_tys_fresh {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) {tys : List InductiveType}
    (hnm : b.types.map (·.name) = tys.map (·.name)) {c : Name} (hc : c ∈ tys.map (·.name)) :
    env.constants c = none := by
  rw [← hnm] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact (plain_fresh hadd).types t (by simpa [RBlock.plain, SBlock.ntypes] using ht)

theorem nested_tys_fresh {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested kp tr b nuser env = some env₁) {tys : List InductiveType}
    (hnm : (b.types.take nuser).map (·.name) = tys.map (·.name)) {c : Name} (hc : c ∈ tys.map (·.name)) :
    env.constants c = none := by
  rw [← hnm] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact (nested_fresh haux hadd).types t ht

theorem plain_core_absurd' {kp : Soulgem.Spec.KProfile} {base env env₁ : VEnv} (hle : base ≤ env) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {u : Bool} (hc : CoreLike base (.inductDecl lps nps tys u)) {b : SBlock}
    (hnm : b.types.map (·.name) = tys.map (·.name)) (hadd : b.add kp env = some env₁) : False := by
  obtain ⟨t, rfl, hb⟩ := coreLike_ind hc
  exact hb (fresh_of_le hle (plain_tys_fresh hadd hnm (List.mem_map_of_mem (f := fun t : InductiveType => t.name) (List.mem_singleton_self t))))

theorem nested_core_absurd' {kp : Soulgem.Spec.KProfile} {base env env₁ : VEnv} (hle : base ≤ env) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {u : Bool} (hc : CoreLike base (.inductDecl lps nps tys u)) {b : SBlock}
    {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ []) (hnm : (b.types.take nuser).map (·.name) = tys.map (·.name))
    (hadd : addNested kp tr b nuser env = some env₁) : False := by
  obtain ⟨t, rfl, hb⟩ := coreLike_ind hc
  exact hb (fresh_of_le hle (nested_tys_fresh haux hadd hnm (List.mem_map_of_mem (f := fun t : InductiveType => t.name) (List.mem_singleton_self t))))

theorem vdefval_ext {a b : VDefVal} (h1 : a.name = b.name) (h2 : a.uvars = b.uvars) (h3 : a.type = b.type)
    (h4 : a.value = b.value) : a = b := by
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := a
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := b
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

theorem vconstant_ext {a b : VConstant} (h1 : a.uvars = b.uvars) (h2 : a.type = b.type) : a = b := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  dsimp only at h1 h2
  subst h1 h2; rfl

theorem Rel.stepN {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {r : RBlock}
    {zenv' env' : VEnv} (hR : Rel km zN zE zenv zrec E env rec) (hcg : CG km zN zE zenv zrec)
    (hcg' : CG km zN (zE ++ [k]) zenv' (zrec ++ [r]))
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec)
    (hzs : Step km.prof base zE zenv zrec (zE ++ [k]) zenv' (zrec ++ [r]))
    (hs : Step km.prof base E env rec (E ++ [k]) env' (rec ++ [r])) (haux : r.tr.aux ≠ [])
    (hrecs : ∀ a ∈ r.tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ PAt zN zE zenv C)
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') :
    Rel km zN (zE ++ [k]) zenv' (zrec ++ [r]) (E ++ [k]) env' (rec ++ [r]) := by
  have hzI' := hzs.inv hzI
  have hzJ' := hzs.inv2 hzI hzJ
  have hI' := hs.inv hI
  have hJ' := hs.inv2 hI hJ
  have hrfz : RFresh km.prof zenv r := by
    rcases hzs.newShape with h | ⟨r', h, -, hrf | ⟨rfl, -⟩⟩
    · exact absurd (congrArg List.length h) (by simp)
    · rwa [List.singleton_inj.mp (List.append_cancel_left h)]
    · exact absurd (by rw [List.singleton_inj.mp (List.append_cancel_left h)]; rfl) haux
  have hrfp : RFresh km.prof env r := by
    rcases hs.newShape with h | ⟨r', h, -, hrf | ⟨rfl, -⟩⟩
    · exact absurd (congrArg List.length h) (by simp)
    · rwa [List.singleton_inj.mp (List.append_cancel_left h)]
    · exact absurd (by rw [List.singleton_inj.mp (List.append_cancel_left h)]; rfl) haux
  have hcoreP : ∀ m, hasCoreDecl (zE ++ [k]) m = true → hasCoreDecl (E ++ [k]) m = true := by
    intro m hm
    rw [hasCoreDecl_append] at hm ⊢
    cases h : hasCoreDecl zE m
    · rw [h, Bool.false_or] at hm; rw [hm, Bool.or_true]
    · rw [hR.core m h]; rfl
  have hpre : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c = none → zenv.constants c ≠ none →
      PAt zN zE zenv c := fun c hc hb hz => ⟨hc.1, hz,
        fun m hm => absurd hb (hbase.1 c (List.mem_append_left _ (coreDep_mem hm))),
        fun m hm => absurd hb (hbase.1 c (List.mem_append_right _ (typeDeps_mem hm)))⟩
  have hSB : Same km (PAt zN zE zenv) (zE ++ [k]) (zrec ++ [r]) (E ++ [k]) (rec ++ [r]) :=
    (hzs.same hzI hzJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)).symm.trans (hR.stepA hcg hI hJ hs).same
  have hbNe : base.constants `Nonempty ≠ none := hbase.1 _ (by decide)
  have hKB : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      indKOf ((E ++ [k]).map KDecl.decl) c = indKOf ((zE ++ [k]).map KDecl.decl) c :=
    fun c hc hb => indKOf_step_base hzJ.entCore hJ.entCore hzI.le hR.same.indK hb hc
  have hSA : ∀ c, PAt zN (zE ++ [k]) zenv' c → base.constants c ≠ none →
      Same km (· = c) (zE ++ [k]) (zrec ++ [r]) (E ++ [k]) (rec ++ [r]) := fun c hc hb => by
    by_cases hn : c ∈ neNames
    · have hdep := coreDep_neNames hn
      by_cases hzc : hasCoreDecl zE `Nonempty = true
      · exact hSB.mono (fun y hy => hy ▸ ⟨hc.1, present_of_le hzI.le hb,
          fun m hm => by rw [hdep] at hm; cases hm; exact hzc, fun m hm => by rw [typeDeps_neNames hn] at hm; cases hm⟩)
      · exfalso
        have hzc' := hc.2.2.1 _ hdep
        have hkc : hasCoreDecl [k] `Nonempty = true := by
          rw [hasCoreDecl_append] at hzc'; simpa [hzc] using hzc'
        obtain ⟨-, hl⟩ := hzs.ne_new rfl rfl hzI (isNonemptyDecl_of_hasCoreDecl hkc) hbNe
        exact haux (by rw [List.singleton_inj.mp hl]; rfl)
    · exact same_base hzI' hzJ' hI' hJ' hb (fun m hm => by rw [hc.2.2.1 m hm, hcoreP m (hc.2.2.1 m hm)]) (.inl hn)
        (hKB c hc hb)
  have hsmall : ∀ c, PAt zN (zE ++ [k]) zenv' c →
      smallRec km (E ++ [k]) (rec ++ [r]) c = smallRec km (zE ++ [k]) (zrec ++ [r]) c := by
    intro c hc
    by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · rw [smallRec_fresh_nested hI (foreign_fresh hI hJ (hnew c hz hc.2.1)) hrfp,
          smallRec_fresh_nested hzI (foreign_fresh hzI hzJ hz) hrfz]
      · exact hSB.small c (hpre c hc hb hz)
    · exact (hSA c hc hb).small c rfl
  refine ⟨Same.of_pointwise fun c hc => ?_, hle, hcoreP, fun hn => ?_,
    Rel.facts_step hbase hR hzI hzJ hI hJ hzJ' hJ' hzs hs hnew⟩
  · by_cases hb : base.constants c = none
    · by_cases hz : zenv.constants c = none
      · have hx := hnew c hz hc.2.1
        have hfp := foreign_fresh hI hJ hx
        have hfz := foreign_fresh hzI hzJ hz
        obtain ⟨a1, a4, a5, a6, a7, a8⟩ :=
          post_freshN (k := k) (l := [r]) hfp (coreNames_base hbase hI.le hx) (indParamsOf_fresh hI.ent hx)
        obtain ⟨b1, b4, b5, b6, b7, b8⟩ :=
          post_freshN (k := k) (l := [r]) hfz (coreNames_base hbase hzI.le hz) (indParamsOf_fresh hzI.ent hz)
        have hiz := iota_fresh_nested hfz (coreNames_base hbase hzI.le hz) (k := k) haux
        have hip := iota_fresh_nested hfp (coreNames_base hbase hI.le hx) (k := k) haux
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;> subst hy
        · rw [a1, b1]
        · exact hsmall y hc
        · rw [hip, hiz]
          refine iotaOfNested_congr2 (Q := PAt zN (zE ++ [k]) zenv') hsmall hfz.names hfp.names
            (fun d hd t ht => ?_) (fun a ha C us hh => ?_) (fun I hI'' q hq => ?_) (hsmall y hc)
          · have htk : t ∈ r.b.types.take r.nuser := by
              have : (r.b.types.take r.nuser)[d]? = some t := by rw [List.getElem?_take, ite_eq_left hd, ht]
              exact List.mem_of_getElem? this
            rw [isRecK_fresh hI.ent (hrfp.types t htk) k, isRecK_fresh hzI.ent (hrfz.types t htk) k]
          · obtain ⟨C', us', hh', hC⟩ := hrecs a ha
            rw [hh] at hh'; cases hh'
            rw [hs.indFactsOf_eq ⟨present_of_le hR.le hC.2.1, fun m hm => hR.core m (hC.2.2.1 m hm)⟩,
              hzs.indFactsOf_eq ⟨hC.2.1, hC.2.2.1⟩]
            exact hR.facts C hC
          · exact (hcg'.iotaGood y hc I (by rw [hiz]; exact hI'') q hq).2
        · rw [a4, b4]
        · rw [a5, b5]
        · rw [a6, b6]
        · rw [a7, b7]
        · rw [a8, b8]
        · exact indKOf_step_fresh hzI.ent hI.ent hz hx
        · rw [piSiteOf_congr a6 (piFind_append_foreign hfp.names), piSiteOf_congr b6 (piFind_append_foreign hfz.names)]
      · exact hSB.mono (fun y hy => hy ▸ hpre c hc hb hz)
    · exact hSA c hc hb
  · rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (hR.nat h)
    · exact List.mem_append_right _ h

theorem addCertified_nil {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {env : VEnv} :
    addCertified kp tr b nuser rec [] env = env := rfl

theorem addCertified_le {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {fams : List Fam}
    {env : VEnv} : env ≤ addCertified kp tr b nuser rec fams env :=
  Nested.le_foldl_addDefEq _ _

def kNames (k : KDecl) : List Name := k.decl.getNames ++ k.recs.map (·.name)

def AuxCover (zE E : List KDecl) : Prop := ∀ k ∈ E, (∃ x ∈ kNames k, AuxName x) → k ∈ zE

def NestedIn (km : Soulgem.SpecK.KMode) (rec : List RBlock) : Prop := ∃ r ∈ rec, r.tr.aux ≠ []

theorem NestedIn.snoc {rec : List RBlock} {r : RBlock} (h : r.tr.aux ≠ []) : NestedIn km (rec ++ [r]) :=
  ⟨r, List.mem_append_right _ (List.mem_singleton_self _), h⟩

theorem not_nestedIn {rec : List RBlock} (h : rec.all (fun r => r.tr.aux.isEmpty) = true) : ¬ NestedIn km rec := by
  rintro ⟨r, hr, ha⟩
  exact ha (List.isEmpty_iff.mp (List.all_eq_true.mp h r hr))

/-! #### A log that declares no auxiliary name covers every closure -/

def nestedRootB (r : String) : Bool := r.toList.take 7 == "_nested".toList

/-- No auxiliary name has this name's root. -/
def auxFreeNameB (x : Name) : Bool :=
  match rootS x with
  | some r => !nestedRootB r
  | none => true

/-- An entry that declares no auxiliary name. -/
def auxFreeB (k : KDecl) : Bool := (kNames k).all auxFreeNameB

theorem nestedRootB_nested (t : String) : nestedRootB ("_nested" ++ t) = true := by
  unfold nestedRootB
  rw [String.toList_append, List.take_left' (by decide)]
  exact beq_self_eq_true _

theorem auxName_root {x : Name} (h : AuxName x) : ∃ r, rootS x = some r ∧ nestedRootB r = true := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    cases p with
    | anonymous =>
      simp only [rootS, Option.some.injEq] at hr
      subst hr
      refine ⟨_, rfl, ?_⟩
      rw [String.append_assoc]
      exact nestedRootB_nested _
    | str q u => exact ⟨"_nested", hr, nestedRootB_nested ""⟩
    | num q k => exact ⟨"_nested", hr, nestedRootB_nested ""⟩
  · next hb =>
    cases hB : (`_nested ++ J) with
    | str q u => exact absurd hB (hb q u)
    | anonymous => rw [hB] at hr; cases hr
    | num q k => rw [hB] at hr; exact ⟨"_nested", hr, nestedRootB_nested ""⟩

theorem not_auxName_of_free {x : Name} (h : auxFreeNameB x = true) : ¬ AuxName x := fun ha => by
  obtain ⟨r, hr, hn⟩ := auxName_root ha
  simp only [auxFreeNameB, hr, hn, Bool.not_true] at h
  cases h

theorem auxCover_of_free {E : List KDecl} (h : E.all auxFreeB = true) (zE : List KDecl) : AuxCover zE E :=
  fun k hk ⟨x, hx, ha⟩ =>
    absurd ha (not_auxName_of_free (List.all_eq_true.mp (List.all_eq_true.mp h k hk) x hx))

theorem cov_skip {zrec : List RBlock} {zE E : List KDecl} {k : KDecl}
    (h : NestedIn km zrec → AuxCover zE (E ++ [k])) : NestedIn km zrec → AuxCover zE E :=
  fun hn k' hk' ha => h hn k' (List.mem_append_left _ hk') ha

def AuxNoRepeat (E : List KDecl) : Prop :=
  ∀ E₁ k E₂, E = E₁ ++ k :: E₂ → ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E₁, x ∉ kNames k'

theorem AuxNoRepeat.last {E : List KDecl} {k : KDecl} (h : AuxNoRepeat (E ++ [k])) :
    ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k' :=
  h E k [] rfl

theorem AuxNoRepeat.init {E : List KDecl} {k : KDecl} (h : AuxNoRepeat (E ++ [k])) : AuxNoRepeat E :=
  fun E₁ k₁ E₂ he => h E₁ k₁ (E₂ ++ [k]) (by rw [he]; simp)

theorem AuxCover.pop {zE E : List KDecl} {k : KDecl} (hnr : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k')
    (h : AuxCover (zE ++ [k]) (E ++ [k])) : AuxCover zE E := by
  intro k' hk' ⟨x, hx, ha⟩
  rcases List.mem_append.mp (h k' (List.mem_append_left _ hk') ⟨x, hx, ha⟩) with h1 | h1
  · exact h1
  · obtain rfl := List.mem_singleton.mp h1
    exact absurd hx (hnr x hx ha k' hk')

theorem cov_take {zrec0 zrec : List RBlock} {zE E : List KDecl} {k : KDecl}
    (hnr : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k')
    (hsub : ∀ r ∈ zrec0, r ∈ zrec) (h : NestedIn km zrec → AuxCover (zE ++ [k]) (E ++ [k])) :
    NestedIn km zrec0 → AuxCover zE E :=
  fun ⟨r, hr, ha⟩ => (h ⟨r, hsub r hr, ha⟩).pop hnr

theorem indOf_absent {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {x : Name} (hx : env.constants x = none) : indOf rec x = none := by
  have hn : rec.findSome? (fun r => ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x).map (r, ·))
      = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    obtain ⟨hs, hp⟩ := hI.recs r hr
    have hle : r.nuser ≤ r.b.types.length := by
      rcases hs with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp only [SBlock.ntypes] at h <;> omega
    have hf : ((List.range r.nuser).find? fun d => (r.b.types[d]!).name == x) = none := by
      rw [List.find?_eq_none]
      intro d hd heq
      have hd' := List.mem_range.mp hd
      rw [getElem!_pos r.b.types d (by omega)] at heq
      have hdt : d < (r.b.types.take r.nuser).length := by simp only [List.length_take]; omega
      have hm := (hp _ (List.getElem_mem hdt)).2
      rw [List.getElem_take, beq_iff_eq.mp heq] at hm
      exact hm hx
    rw [hf]; rfl
  unfold indOf RBlock.find
  rw [hn]; rfl

theorem Rel.indOf_agree {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hR : Rel km zN zE zenv zrec E env rec)
    (_hcg : CG km zN zE zenv zrec) (hzI : Inv base zE zenv zrec) (hI : Inv base E env rec) {tys : List InductiveType}
    (hF : ∀ c, c ∈ tys.map (·.name) → zenv.constants c = none ∧ env.constants c = none) :
    ∀ c, PAt zN zE zenv c ∨ c ∈ tys.map (·.name) → indOf rec c = indOf zrec c := by
  rintro c (hc | hc)
  · exact hR.same.ind c hc
  · rw [indOf_absent hI (hF c hc).2, indOf_absent hzI (hF c hc).1]

theorem Rel.indKOf_agree {base : VEnv} {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock}
    {E : List KDecl} {env : VEnv} {rec : List RBlock} (hR : Rel km zN zE zenv zrec E env rec)
    (hzI : Inv base zE zenv zrec) (hI : Inv base E env rec) {tys : List InductiveType}
    (hF : ∀ c, c ∈ tys.map (·.name) → zenv.constants c = none ∧ env.constants c = none) :
    ∀ c, PAt zN zE zenv c ∨ c ∈ tys.map (·.name) →
      indKOf (E.map KDecl.decl) c = indKOf (zE.map KDecl.decl) c := by
  rintro c (hc | hc)
  · exact hR.same.indK c hc
  · rw [indKOf_fresh hI.ent (hF c hc).2, indKOf_fresh hzI.ent (hF c hc).1]

theorem readers_absent {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hI : Inv base E env rec)
    {x : Name} (hx : env.constants x = none) : indOf rec x = none := by
  unfold indOf
  cases h : RBlock.find rec x with
  | none => rfl
  | some p =>
    obtain ⟨r, d⟩ := p
    obtain ⟨hr, hd, hn⟩ := find_some_spec h
    have := ((hI.recs r hr).2 _ ((hI.recs r hr).1.getElem_mem_take hd)).2
    rw [hn] at this
    exact absurd hx this

theorem readersNone_fresh {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec) {x : Name} (hx : env.constants x = none) :
    ReadersNone km (fun _ => true) E env rec x :=
  have h := readers_fresh hbase hI hJ hx
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, readers_absent hI hx, indKOf_fresh hI.ent hx⟩

/-! ### `nestedE_agree`: the nested record at the closure's data is the prefix's -/

/-! G29 R3, G33 -/


theorem isStandIn_of_rootP {x : Name} (h : rootP x = some "_nested") : IsStandIn x = false := by
  unfold IsStandIn; rw [h]; rfl

theorem auxName_not_standIn {x : Name} (h : AuxName x) : IsStandIn x = false := by
  obtain ⟨J, i, rfl⟩ := h
  have hr := rootS_nested J
  unfold appendIdx
  split
  · next p t heq =>
    rw [heq] at hr
    cases p with
    | anonymous => rfl
    | str q u => exact isStandIn_of_rootP hr
    | num q k => exact isStandIn_of_rootP hr
  · next hb =>
    cases hB : (`_nested ++ J) with
    | str q u => exact absurd hB (hb q u)
    | anonymous => rfl
    | num q k => rw [hB] at hr; exact isStandIn_of_rootP hr

/-! ### `udOfK`, the readers at absent auxiliary names, and the rendering -/

theorem udOfK_agree {kp : Soulgem.Spec.KProfile} {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} {rec rec' : List RBlock}
    (hA : Agree P look look' kv kv' typeOf typeOf' (siteInfo kp kv.core rec) (siteInfo kp kv'.core rec'))
    (hsiteAll : ∀ S, P S → siteOfAll kp kv'.core rec' S = siteOfAll kp kv.core rec S)
    (hpi : ∀ S, P S → piSiteOf kp kv'.core rec' S = piSiteOf kp kv.core rec S) {n : Nat} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) (htq : QVFree tys) :
    Ag (fun _ => True) (udOfK kp n look kv typeOf rec lps nps tys) (udOfK kp n look' kv' typeOf' rec' lps nps tys) := by
  have hA' := agree_withTys (lps := lps) (fun t ht => (htys t ht).1) htq hA
  have hnil : GoodC P [] := fun _ h => nomatch h
  have htr := trF_agree (Us := lps) hA' hsiteAll hpi n []
  unfold udOfK
  refine Ag.bind (Ag.mapM (G := fun _ => True) tys fun t ht => ?_) fun _ _ => Ag.true _
  refine Ag.bind (htr t.type hnil (htys t ht).1) fun _ _ => ?_
  refine Ag.bind (Ag.mapM (G := fun _ => True) t.ctors fun c hc => ?_) fun _ _ => Ag.true _
  exact Ag.bind (htr c.type hnil ((htys t ht).2 c hc)) fun _ _ => Ag.true _

theorem agree_extend_none {zE E : List KDecl} {zenv env : VEnv} {zrec rec : List RBlock} {P F : Name → Prop}
    (hA : Agree P (defValOf zE) (defValOf E) (recView km zE zrec) (recView km E rec)
      (typeOfEnvV (recView km zE zrec).small zenv) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) zrec) (siteInfo km.prof (fun _ => true) rec))
    (hsa : ∀ S, P S → siteOfAll km.prof (fun _ => true) rec S = siteOfAll km.prof (fun _ => true) zrec S)
    (hpa : ∀ S, P S → piSiteOf km.prof (fun _ => true) rec S = piSiteOf km.prof (fun _ => true) zrec S)
    (hF : ∀ x, F x → ReadersNone km (fun _ => true) zE zenv zrec x ∧ ReadersNone km (fun _ => true) E env rec x) :
    Agree (fun c => P c ∨ F c) (defValOf zE) (defValOf E) (recView km zE zrec) (recView km E rec)
        (typeOfEnvV (recView km zE zrec).small zenv) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) zrec)
        (siteInfo km.prof (fun _ => true) rec) ∧
      (∀ S, (P S ∨ F S) → siteOfAll km.prof (fun _ => true) rec S = siteOfAll km.prof (fun _ => true) zrec S) ∧
      ∀ S, (P S ∨ F S) → piSiteOf km.prof (fun _ => true) rec S = piSiteOf km.prof (fun _ => true) zrec S := by
  have hm : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have rz := fun x (hx : F x) => (hF x hx).1
  have rp := fun x (hx : F x) => (hF x hx).2
  simp only [ReadersNone, recViewG_open] at rz rp
  have pz : ∀ x, F x → piSiteOf km.prof (fun _ => true) zrec x = none := fun x hx =>
    piSiteOf_none_of_indOf (rz x hx).2.2.2.2.2.2.1
  have pp : ∀ x, F x → piSiteOf km.prof (fun _ => true) rec x = none := fun x hx =>
    piSiteOf_none_of_indOf (rp x hx).2.2.2.2.2.2.1
  have sz : ∀ x, F x → siteInfo km.prof (fun _ => true) zrec x = none := fun x hx => by
    unfold siteInfo; rw [(rz x hx).2.2.2.2.2.1, pz x hx]; rfl
  have sp : ∀ x, F x → siteInfo km.prof (fun _ => true) rec x = none := fun x hx => by
    unfold siteInfo; rw [(rp x hx).2.2.2.2.2.1, pp x hx]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hA.coreEq, hA.quotEq, ?_, ?_, ?_, ?_, hA.rootEq⟩, ?_, ?_⟩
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
    · rw [(rz S hS).2.2.2.2.2.1, (rp S hS).2.2.2.2.2.1]
  · rintro S (hS | hS)
    · exact hpa S hS
    · rw [pz S hS, pp S hS]

theorem piHead?_some {f : VExpr} {I : Name} {i : Nat} (h : piHead? f = some (I, i)) :
    ∃ c n k, constArity? f = some (c, n) ∧ piDecode? c = some (I, k, i) := by
  unfold piHead? at h
  cases hc : constArity? f with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨c, n⟩ := p
    rw [hc] at h
    simp only at h
    cases hd : piDecode? c with
    | none => rw [hd] at h; cases h
    | some q =>
      obtain ⟨I', k, i'⟩ := q
      rw [hd] at h
      simp only at h
      split at h
      · cases h; exact ⟨c, n, k, rfl, hd⟩
      · cases h

theorem nestedE_agree {P : Name → Prop} {E E' : List KDecl} {env env' : VEnv} {rec rec' : List RBlock}
    {n : Nat} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (hA : Agree P (defValOf E) (defValOf E') (recView km E rec) (recView km E' rec')
      (typeOfEnvV (recView km E rec).small env) (typeOfEnvV (recView km E' rec').small env') (siteInfo km.prof (fun _ => true) rec)
      (siteInfo km.prof (fun _ => true) rec'))
    (hsiteAll : ∀ S, P S → siteOfAll km.prof (fun _ => true) rec' S = siteOfAll km.prof (fun _ => true) rec S)
    (hpi : ∀ S, P S → piSiteOf km.prof (fun _ => true) rec' S = piSiteOf km.prof (fun _ => true) rec S)
    (hind : ∀ c, P c → indOf rec' c = indOf rec c)
    (hindK : ∀ c, P c → indKOf (E'.map KDecl.decl) c = indKOf (E.map KDecl.decl) c)
    (hindKG : IndKClosed P E)
    (haux : ∀ x, AuxName x → (env'.constants x).isSome = (env.constants x).isSome)
    (hauxR : ∀ x, AuxName x → env.constants x = none → env'.constants x = none →
      ReadersNone km (fun _ => true) E env rec x ∧ ReadersNone km (fun _ => true) E' env' rec' x)
    (hhead : ∀ x, nestedCore (nestedE km (fun _ => true) n E env rec lps nps tys recs) = some x →
      ∀ a ∈ x.2.1.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ P C)
    (htys : ∀ t ∈ tys, Good P t.type ∧ ∀ c ∈ t.ctors, Good P c.type) (htq : QVFree tys) (htqc : QVFreeC tys) :
    Ag (fun _ => True) (nestedCore (nestedE km (fun _ => true) n E env rec lps nps tys recs))
      (nestedCore (nestedE km (fun _ => true) n E' env' rec' lps nps tys recs)) := by
  intro x hx
  have hhx := hhead x hx
  unfold nestedCore at hx
  cases hN : nestedE km (fun _ => true) n E env rec lps nps tys recs with
  | none => rw [hN] at hx; cases hx
  | some q =>
  rw [hN] at hx
  obtain ⟨ud, tr, b, fams⟩ := q
  simp only [Option.map_some, Option.some.injEq] at hx
  subst hx
  refine ⟨?_, trivial⟩
  unfold nestedE at hN
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hN
  obtain ⟨ud₀, hu, et, he, b₀, hb, u, hg1, Ps, hPs, aux, haux', u', hg2, certs, hcerts, hq⟩ := hN
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl, rfl, -⟩ := hq
  let F : Name → Prop := fun c => AuxName c ∧ env.constants c = none ∧ env'.constants c = none
  have hF : ∀ x, F x → ReadersNone km (fun _ => true) E env rec x ∧ ReadersNone km (fun _ => true) E' env' rec' x :=
    fun x hx => hauxR x hx.1 hx.2.1 hx.2.2
  obtain ⟨hA', hsa', hpa'⟩ := agree_extend_none (F := F) hA hsiteAll hpi hF
  have hmono : ∀ c, P c → P c ∨ F c := fun c h => .inl h
  have hu' := (udOfK_agree hA hsiteAll hpi htys htq ud₀ hu).1
  have hE : ECongK (fun c => P c ∨ F c) (indKOf (E.map KDecl.decl)) (indKOf (E'.map KDecl.decl))
      (fun c => (env.constants c).isSome) (fun c => (env'.constants c).isSome) := by
    refine ⟨?_, ?_, fun x hx => haux x hx, ?_⟩
    · rintro c (hc | hc)
      · exact hindK c hc
      · rw [(hF c hc).1.2.2.2.2.2.2.2, (hF c hc).2.2.2.2.2.2.2.2]
    · rintro c (hc | hc) info hi
      · obtain ⟨h1, h2, h3⟩ := hindKG c hc info hi
        exact ⟨fun J hJ => .inl (h1 J hJ), good_mono hmono h2, fun ct hct => good_mono hmono (h3 ct hct)⟩
      · rw [(hF c hc).1.2.2.2.2.2.2.2] at hi; cases hi
    · intro x hx hc
      have h1 : env.constants x = none := Option.not_isSome_iff_eq_none.mp (by simp [hc])
      have h2 : env'.constants x = none := by
        have := haux x hx
        rw [h1] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      exact .inr ⟨hx, h1, h2⟩
  have htysQ : ∀ t ∈ tys, Good (fun c => P c ∨ F c) t.type ∧ ∀ c ∈ t.ctors, Good (fun c => P c ∨ F c) c.type :=
    fun t ht => ⟨good_mono hmono (htys t ht).1, fun c hc => good_mono hmono ((htys t ht).2 c hc)⟩
  obtain ⟨helim, hgel⟩ := elimK_cg hE (lps := lps) (nps := nps) htysQ htq (recOvK recs tys nps) 100000
  have hel : elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) = .ok et := by
    unfold elimE at he
    revert he
    cases elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) with
    | error e => intro h; cases h
    | ok t => intro h; cases h; rfl
  have he' : elimE E' env' lps nps tys recs = some et := by
    unfold elimE; rw [helim, hel]; rfl
  obtain ⟨hgT, hgA, hgQ⟩ := hgel et hel
  have hb' := (buildK_agree hA' hsa' hpa' (n := n) (lps := lps) (nps := nps) hgT hgQ b₀ hb).1
  obtain ⟨t0, ht0, hp0⟩ := hPs
  have hPs0 : (tys.head?.bind fun t => paramsK nps t.type) = some Ps := by rw [ht0]; exact hp0
  have hPsG : ∀ p ∈ Ps.1, Good (fun c => P c ∨ F c) p.2.1 :=
    (good_paramsK nps (htysQ t0 (List.mem_of_mem_head? ht0)).1 hp0).1
  have hΓ : GoodC (fun c => P c ∨ F c) (Ps.1.map (·.2.1)).reverse := fun A hA => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hA)
    exact hPsG p hp
  have hA2 := agree_withTys (lps := lps) (fun t ht => (hgT t ht).1) hgQ hA'
  unfold nestedCore nestedE
  simp only [Option.bind_eq_bind, recViewG_open]
  rw [hu', Option.bind_some, he', Option.bind_some, hb', Option.bind_some]
  have hkeys := Ag.mapM (G := fun _ => True) et.aux fun p hp =>
    Ag.bind (trF_agree (Us := lps) hA2 hsa' hpa' n _ p.1 hΓ (hgA p hp).1)
      fun r _ => Ag.true (pure ({ key := r, name := p.2 } : Aux))
  have hheads : ∀ a ∈ aux, ∃ C us, (headArgs a.key).fst = .const C us ∧ (RBlock.find rec' C).isSome = true := by
    simp only [guard] at hg2
    split at hg2
    · next hall =>
      intro a ha
      have h1 := List.all_eq_true.mp hall a ha
      obtain ⟨C, us, hC, hP⟩ := hhx a ha
      rw [hC] at h1
      have h1' : (RBlock.find rec C).isSome = true := h1
      have h2 := congrArg Option.isSome (hind C hP)
      unfold indOf at h2
      simp only [Option.isSome_map] at h2
      exact ⟨C, us, hC, h2 ▸ h1'⟩
    · exact nomatch hg2
  have hindQ : ∀ c, P c ∨ F c → indOf rec' c = indOf rec c := by
    rintro c (hc | hc)
    · exact hind c hc
    · rw [(hF c hc).2.2.2.2.2.2.2.1, (hF c hc).1.2.2.2.2.2.2.1]
  have hcertsAg := Ag.mapM (G := fun _ => True) et.aux fun p hp =>
    certK_agree hA2 hsa' hpa' hindQ (tys := tys) (lps := lps) (fun t ht c hc => (htysQ t ht).2 c hc) htqc n hΓ
      (trOfK ud₀ b₀ aux) b₀ ud₀.types.length (hgA p hp).1
  rw [hg1, Option.bind_some, hPs0, Option.bind_some]
  erw [(hkeys aux haux').1]
  simp only [Option.bind_some, guard]
  rw [ite_eq_left (List.all_eq_true.mpr fun a ha => ?_)]
  · erw [(hcertsAg certs hcerts).1]
    rfl
  · obtain ⟨C, us, hC, h⟩ := hheads a ha
    rw [hC]
    exact h

theorem nestedE_fuel {n n' : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {x y : UDecl × Translated × SBlock}
    (h : nestedCore (nestedE km (fun _ => true) n E env rec lps nps tys recs) = some x)
    (h' : nestedCore (nestedE km (fun _ => true) n' E env rec lps nps tys recs) = some y) : x = y := by
  unfold nestedCore at h h'
  cases h1 : nestedE km (fun _ => true) n E env rec lps nps tys recs with
  | none => rw [h1] at h; cases h
  | some a =>
    cases h2 : nestedE km (fun _ => true) n' E env rec lps nps tys recs with
    | none => rw [h2] at h'; cases h'
    | some b =>
      rw [h1] at h; rw [h2] at h'
      cases h; cases h'
      rw [nestedE_eq h1 h2]

theorem addNested_mono {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {e f e' f' : VEnv} (hle : e ≤ f)
    (he : addNested kp tr b nuser e = some e') (hf : addNested kp tr b nuser f = some f') : e' ≤ f' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec he
  obtain ⟨f₁, f₂, f₃, g1, g2, g3, rfl⟩ := Nested.addNested_spec hf
  exact foldl_addDefEq_mono _ (addFold_mono (addFold_mono (addFold_mono hle h1 g1) h2 g2) h3 g3)

theorem nested_new {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hadd : addNested kp tr b nuser env = some env₁) {x : Name} (hx : env.constants x = none)
    (hx' : env₁.constants x ≠ none) : x ∈ rbNames kp ({ b := b, nuser := nuser, tr := tr } : RBlock) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
  rw [Nested.nIotaFold, foldl_addDefEq_constants] at hx'
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx'
  unfold Transfer.rbNames
  rw [ite_eq_right (by simpa using haux)]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases (addFold_spec h3).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    exact .inr ⟨o, ho, hyx⟩
  rcases (addFold_spec h2).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact .inl (.inr ⟨c, ⟨t, ht, hct⟩, hyx⟩)
  rcases (addFold_spec h1).2.2.2.1 x ci h with ⟨y, hy, hyx, -⟩ | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact .inl (.inl ⟨t, ht, hyx⟩)
  · rw [hx] at h; cases h

theorem Rel.stepB0 {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {zenv' env' : VEnv}
    (hR : Rel km zN zE zenv zrec E env rec) (hcg : CG km zN zE zenv zrec) (hcg' : CG km zN (zE ++ [k]) zenv' zrec)
    (hzI : Inv base zE zenv zrec) (hzJ : Inv2 km.prof base zE zenv zrec)
    (hI : Inv base E env rec) (hJ : Inv2 km.prof base E env rec)
    (hzs : Step km.prof base zE zenv zrec (zE ++ [k]) zenv' zrec) (hs : Step km.prof base E env rec (E ++ [k]) env' rec)
    (hnew : ∀ x, zenv.constants x = none → zenv'.constants x ≠ none → env.constants x = none)
    (hle : zenv' ≤ env') : Rel km zN (zE ++ [k]) zenv' zrec (E ++ [k]) env' rec := by
  have h := Rel.stepB (l := []) hbase hR hcg (by rw [List.append_nil]; exact hcg') hzI hzJ hI hJ
    (by rw [List.append_nil]; exact hzs) (by rw [List.append_nil]; exact hs) (fun _ h => nomatch h) hnew hle
  rwa [List.append_nil, List.append_nil] at h

theorem Rel.tr_eq {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env : VEnv} {rec : List RBlock} (hR : Rel km zN zE zenv zrec E env rec) (hcg : CG km zN zE zenv zrec)
    {n : Nat} {Us : List Name} {e : Expr} {x x' : VExpr} (hg : Good (PAt zN zE zenv) e)
    (hz : trClosed km.prof n zE (recView km zE zrec) zenv zrec Us e = some x)
    (hp : TrK km.prof (defValOf E) (recView km E rec) env rec Us Us.length [] [] e x') (hN : NoNewRoots env) : x = x' :=
  trF_trK_eq hp ((trF_agree (hR.agree hcg hN) (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) n [] e (fun _ h => nomatch h) hg
    x hz).1)

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

theorem appendIdx_last (b : Name) (i : Nat) : '_' ∈ (lastStr (appendIdx b i)).toList := by
  unfold appendIdx
  split <;> simp [lastStr, String.toList_append]

/-! ### The auxiliary names an entry declares are the names its step gains -/

theorem auxName_underscore {x : Name} (h : AuxName x) : (lastStr x).toList.contains '_' = true := by
  obtain ⟨J, i, rfl⟩ := h
  exact List.elem_eq_true_of_mem (appendIdx_last _ i)

theorem not_auxName_rec (p : Name) : ¬ AuxName (.str p "rec") := fun h => by
  have := auxName_underscore h
  revert this
  show ("rec".toList.contains '_' = true) → False
  decide

theorem appendCore_rec (n : Name) : n.appendCore `rec = .str n "rec" := rfl

theorem neNames_noAux : ∀ x ∈ neNames, ¬ AuxName x := by
  intro x hx ha
  have h := auxName_underscore ha
  simp only [neNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> revert h <;> decide

theorem quot_noAux : ∀ x ∈ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind], ¬ AuxName x := by
  intro x hx ha
  have h := auxName_underscore ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem declDefName_mem {d : Declaration} {y : Name} (h : declDefName d = some y) : y ∈ d.getNames := by
  cases d <;> simp only [declDefName, reduceCtorEq, Option.some.injEq] at h <;>
    simp [Declaration.getNames, h]

/-- The names a step gains: its records' names, or its definition's name. -/
def gainOf (kp : Soulgem.Spec.KProfile) (k : KDecl) (rs : List RBlock) (x : Name) : Prop :=
  (∃ r ∈ rs, x ∈ rbNames kp r) ∨ declDefName k.decl = some x

theorem coreRecPinB_name {tr : List Name → Expr → Option VExpr} {base : VEnv} {lps : List Name} {nps : Nat}
    {t : InductiveType} {u : Bool} {recs : List KRec}
    (h : coreRecPinB km tr base (.inductDecl lps nps [t] u) recs = true) : ∀ r ∈ recs, r.name = .str t.name "rec" := by
  intro r hr
  match recs, h with
  | [], _ => cases hr
  | r0 :: r1 :: rs, h =>
    revert h
    unfold coreRecPinB
    cases hb : base.constants (.str t.name "rec") <;> cases hc : coreRecRule t.name <;> simp
  | [r0], h =>
    simp only [List.mem_singleton] at hr
    subst hr
    revert h
    unfold coreRecPinB
    cases hb : base.constants (.str t.name "rec") with
    | none => simp [hb]
    | some ci =>
      cases hc : coreRecRule t.name with
      | none => simp [hb, hc]
      | some p =>
        obtain ⟨cn, nf, rhsV⟩ := p
        simp only [hb, hc, Bool.and_eq_true, beq_iff_eq]
        intro h
        exact h.1.1.1

theorem core_noAux {base : VEnv} (hbase : HBase base) {k : KDecl} {tr : List Name → Expr → Option VExpr}
    {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    (hcm : CoreMatches km.prof look kv env rec base k.decl) (hpin : coreRecPinB km tr base k.decl k.recs = true) :
    ∀ x ∈ kNames k, ¬ AuxName x := by
  obtain ⟨d, recs⟩ := k
  intro x hx ha
  have hb : ∀ c ∈ declConsts d, c.1 ≠ x := by
    intro c hc he
    rcases hcm with ⟨h, -⟩ | ⟨-, hcs, -⟩
    · subst h; cases hc
    obtain ⟨ci, h1, -⟩ := hcs c hc
    rw [he, hbase.2 x ha] at h1; cases h1
  simp only [kNames, List.mem_append, List.mem_map] at hx
  dsimp only at hpin hcm
  cases d with
  | quotDecl =>
    have hr : recs = [] := by simpa [coreRecPinB] using hpin
    subst hr
    rcases hx with hx | ⟨r, hr, -⟩
    · exact quot_noAux x hx ha
    · cases hr
  | axiomDecl v =>
    have hr : recs = [] := by simpa [coreRecPinB] using hpin
    subst hr
    rcases hx with hx | ⟨r, hr, -⟩
    · simp only [Declaration.getNames, List.mem_singleton] at hx
      exact hb _ (List.mem_singleton_self _) hx.symm
    · cases hr
  | inductDecl lps nps tys u =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    obtain ⟨-, t, rfl, -⟩ := hm
    rcases hx with hx | ⟨r, hr, rfl⟩
    · simp only [Declaration.getNames, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨c, hc, rfl⟩
      · exact hb (t.name, lps, t.type) (by
          simp only [declConsts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_cons.mpr (Or.inl rfl)) rfl
      · exact not_auxName_rec _ ha
      · exact hb (c.name, lps, c.type) (by
          simp only [declConsts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))) rfl
    · rw [coreRecPinB_name hpin r hr] at ha
      exact not_auxName_rec _ ha
  | defnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | thmDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | opaqueDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | mutualDefnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm

theorem flatMap_ctors_names (ts : List SType) :
    (ts.flatMap (·.ctors)).map (·.name) = (ts.map fun t => t.ctors.map (·.name)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]

theorem flatMap_ctors_names' (ts : List InductiveType) :
    (ts.flatMap (·.ctors)).map (·.name) = (ts.map fun t => t.ctors.map (·.name)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]

theorem kNames_ind {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ts : List SType}
    {R : List Name} (hnm : ts.map (·.name) = tys.map (·.name))
    (hcn : ts.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)))
    {x : Name} (ha : AuxName x) (hR : x ∈ recs.map (·.name) ↔ x ∈ R) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      x ∈ ts.map (·.name) ++ (ts.flatMap (·.ctors)).map (·.name) ++ R := by
  rw [flatMap_ctors_names, hnm, hcn]
  simp only [kNames, List.mem_append, ← hR]
  simp only [Declaration.getNames, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_flatten]
  constructor
  · rintro (⟨t, ht, rfl | rfl | hc⟩ | h)
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact absurd ha (not_auxName_rec _)
    · exact Or.inl (Or.inr ⟨_, ⟨t, ht, rfl⟩, List.mem_map.mpr hc⟩)
    · exact Or.inr h
  · rintro ((⟨t, ht, rfl⟩ | ⟨l, ⟨t, ht, rfl⟩, hc⟩) | h)
    · exact Or.inl ⟨t, ht, Or.inl rfl⟩
    · exact Or.inl ⟨t, ht, Or.inr (Or.inr (List.mem_map.mp hc))⟩
    · exact Or.inr h

theorem recPinG_names {m : KMode} {tr : List Name → Expr → Option VExpr} {b : SBlock} {recs : List KRec} {uv : Nat}
    {f : VExpr → VExpr} (h : recPinG m tr b recs uv f hd = true) : ∀ r ∈ recs, ∃ d, r.name = b.recName d := by
  intro r hr
  unfold recPinG at h
  simp only [Bool.and_eq_true] at h
  have h2 := (List.all_eq_true.mp h.2) r hr
  revert h2
  cases hf : (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
  | none => simp
  | some d => intro _; exact ⟨d, by simpa using List.find?_some hf⟩

theorem plainPin_names {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {b : SBlock} (h : plainPin km (fun _ => true) n E env rec lps nps tys recs b = true) :
    ∀ r ∈ recs, ∃ d, r.name = b.recName d := by
  unfold plainPin recPinB at h
  split at h <;> exact recPinG_names h

theorem nestedPin_names {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : nestedPin km (fun _ => true) n E env rec lps nps tys recs tr b nuser = true) (x : Name) :
    x ∈ recs.map (·.name) ↔ x ∈ (nestedRecs km.prof tr b nuser).map (·.name) := by
  unfold nestedPin nestedPinB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hs⟩, hk⟩ := h
  simp only [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h2 := (List.all_eq_true.mp hk) r hr
    revert h2
    cases hf : (List.range (nestedRecs km.prof tr b nuser).length).find?
        (fun d => ((nestedRecs km.prof tr b nuser)[d]?.map (·.name)) == some r.name) with
    | none => simp
    | some d =>
      intro _
      have hd := List.find?_some hf
      cases ho : (nestedRecs km.prof tr b nuser)[d]? with
      | none => simp [ho] at hd
      | some o =>
        rw [ho] at hd
        simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hd
        exact ⟨o, List.mem_of_getElem? ho, hd⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hs) o ho)
    exact ⟨r, hr, by simpa using he⟩

theorem kgain_plain {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    (hb : buildE km (fun _ => true) n E env rec lps nps tys = some b) (hpin : plainPin km (fun _ => true) n E env rec lps nps tys recs b = true)
    {x : Name} (ha : AuxName x) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      gainOf km.prof ⟨.inductDecl lps nps tys false, recs⟩ [RBlock.plain b] x := by
  have hrec : ∀ d, x ≠ b.recName d := fun d h => not_auxName_rec _ (h ▸ ha)
  rw [kNames_ind (ts := b.types) (R := []) (buildK_names hb) (buildK_ctorNames hb) ha]
  · simp only [gainOf, List.mem_singleton, exists_eq_left, declDefName, reduceCtorEq, or_false, rbNames,
      RBlock.plain, List.mem_append, List.take_length, SBlock.ntypes]
    simp only [List.isEmpty_nil, ite_true, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨d, -, rfl⟩)
      · exact h
      · exact absurd rfl (hrec d)
  · simp only [List.mem_map, List.not_mem_nil, iff_false]
    rintro ⟨r, hr, rfl⟩
    obtain ⟨d, hd⟩ := plainPin_names hpin r hr
    exact hrec d hd

theorem kgain_nested {n : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock} {tr : Translated} {fams : List Fam}
    (hne : nestedE km (fun _ => true) n E env rec lps nps tys recs = some (ud, tr, b, fams)) (haux : tr.aux ≠ [])
    (hnm : (b.types.take ud.types.length).map (·.name) = tys.map (·.name))
    (hpin : nestedPin km (fun _ => true) n E env rec lps nps tys recs tr b ud.types.length = true) {x : Name} (ha : AuxName x) :
    x ∈ kNames ⟨.inductDecl lps nps tys false, recs⟩ ↔
      gainOf km.prof ⟨.inductDecl lps nps tys false, recs⟩ [{ b := b, nuser := ud.types.length, tr := tr }] x := by
  rw [kNames_ind (ts := b.types.take ud.types.length) (R := (nestedRecs km.prof tr b ud.types.length).map (·.name)) hnm
    (nestedE_ctorNames hne) ha (nestedPin_names hpin x)]
  have hne' : tr.aux.isEmpty = false := by cases h : tr.aux <;> simp_all
  simp only [gainOf, List.mem_singleton, exists_eq_left, declDefName, reduceCtorEq, or_false, rbNames, hne']
  simp

theorem kgain_def {kp : Soulgem.Spec.KProfile} {k : KDecl} {x : Name} (h : gainOf kp k [] x) : x ∈ kNames k := by
  rcases h with ⟨r, hr, -⟩ | h
  · cases hr
  · exact List.mem_append_left _ (declDefName_mem h)


theorem CoreLike.declDefName {base : VEnv} {d : Declaration} (h : CoreLike base d) : declDefName d = none := by
  rcases h with h | ⟨v, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [h] <;> rfl

theorem rs_nil {rec rs : List RBlock} (h : rec = rec ++ rs) : rs = [] :=
  (List.append_cancel_left ((List.append_nil rec).trans h)).symm

theorem Step.gain_iff {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (hs : Step kp base E env rec E' env' rec')
    (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec) {k : KDecl} {rs : List RBlock} (hE : E' = E ++ [k])
    (hR : rec' = rec ++ rs) (x : Name) : env'.constants x ≠ none ↔ env.constants x ≠ none ∨ gainOf kp k rs x := by
  have hJ' := hs.inv2 hI hJ
  constructor
  · intro hx'
    by_cases hx0 : env.constants x ≠ none
    · exact Or.inl hx0
    have hx : env.constants x = none := Classical.not_not.mp hx0
    right
    cases hs with
    | core => exact absurd hx hx'
    | defn hn hadd =>
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | thm hn hadd he =>
      subst he
      rw [foldl_addDefEq_constants] at hx'
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | opaq hn hadd =>
      cases List.singleton_inj.mp (List.append_cancel_left hE)
      exact Or.inr (by rw [show declDefName _ = some _ from rfl, ← hn, addConst_new hadd hx hx'])
    | plain _ hadd =>
      cases List.append_cancel_left hR
      exact Or.inl ⟨_, List.mem_singleton_self _,
        plain_new hadd hx (by rw [addEta_constants]; rwa [plainEnvK_constants] at hx')⟩
    | nested haux _ _ _ hadd =>
      cases List.append_cancel_left hR
      exact Or.inl ⟨_, List.mem_singleton_self _, nested_new haux hadd hx (by rwa [addCertified_constants] at hx')⟩
  · rintro (hx | (⟨r, hr, hx⟩ | hd))
    · exact present_of_le hs.le hx
    · exact (hJ'.names r (by rw [hR]; exact List.mem_append_right _ hr) x hx).1
    · exact (hJ'.defs k (by rw [hE]; exact List.mem_append_right _ (List.mem_singleton_self _)) x hd).1

theorem Step.gain_fresh {kp : Soulgem.Spec.KProfile} {base : VEnv} {E env rec E' env' rec'} (hs : Step kp base E env rec E' env' rec')
    {k : KDecl} {rs : List RBlock} (hE : E' = E ++ [k]) (hR : rec' = rec ++ rs) {x : Name} (ha : AuxName x)
    (hg : gainOf kp k rs x) : env.constants x = none := by
  cases hs with
  | core hc =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    rw [coreRecK_eq] at hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · split at hR
      · obtain rfl := (List.append_cancel_left hR).symm
        obtain rfl := List.mem_singleton.mp hr
        exact absurd ha (neNames_noAux x (by rw [← rbNames_neR]; exact hx))
      · cases rs_nil hR; cases hr
    · rw [hc.declDefName] at hd; cases hd
  | defn hn hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | thm hn hadd _ =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | opaq hn hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases rs_nil hR
    rcases hg with ⟨r, hr, -⟩ | hd
    · cases hr
    · cases hd; rw [← hn]; exact addConst_fresh hadd
  | plain _ hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases List.append_cancel_left hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · obtain rfl := List.mem_singleton.mp hr; exact RFresh.rbNames (plain_fresh hadd) x hx
    · cases hd
  | nested haux _ _ _ hadd =>
    cases List.singleton_inj.mp (List.append_cancel_left hE)
    cases List.append_cancel_left hR
    rcases hg with ⟨r, hr, hx⟩ | hd
    · obtain rfl := List.mem_singleton.mp hr; exact RFresh.rbNames (nested_fresh haux hadd) x hx
    · cases hd

theorem AuxNoRepeat.snoc {E : List KDecl} {k : KDecl} (h : AuxNoRepeat E)
    (hk : ∀ x ∈ kNames k, AuxName x → ∀ k' ∈ E, x ∉ kNames k') : AuxNoRepeat (E ++ [k]) := by
  intro E₁ k₁ E₂ he x hx ha k' hk'
  rcases List.eq_nil_or_concat E₂ with rfl | ⟨L, b, rfl⟩
  · obtain ⟨rfl, hk1⟩ := List.append_inj' he rfl
    cases List.singleton_inj.mp hk1
    exact hk x hx ha k' hk'
  · have he' : E ++ [k] = (E₁ ++ k₁ :: L) ++ [b] := by rw [he]; simp
    obtain ⟨hE, -⟩ := List.append_inj' he' rfl
    exact h E₁ k₁ L hE x hx ha k' hk'

theorem auxNR_step {kp : Soulgem.Spec.KProfile} {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {env' : VEnv}
    {rec' rs : List RBlock} (hs : Step kp base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec)
    (hJ : Inv2 kp base E env rec) (hR : rec' = rec ++ rs) (hk : ∀ x ∈ kNames k, AuxName x → gainOf kp k rs x)
    (ih : AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none) :
    AuxNoRepeat (E ++ [k]) ∧ ∀ k' ∈ E ++ [k], ∀ x ∈ kNames k', AuxName x → env'.constants x ≠ none := by
  refine ⟨ih.1.snoc fun x hx ha k' hk' hx' => ?_, fun k' hk' x hx ha => ?_⟩
  · exact ih.2 k' hk' x hx' ha (hs.gain_fresh rfl hR ha (hk x hx ha))
  · rcases List.mem_append.mp hk' with hk' | hk'
    · exact present_of_le hs.le (ih.2 k' hk' x hx ha)
    · obtain rfl := List.mem_singleton.mp hk'
      exact (hs.gain_iff hI hJ rfl hR x).mpr (Or.inr (hk x hx ha))

theorem kgain_core {kp : Soulgem.Spec.KProfile} {k : KDecl} {x : Name} (ha : AuxName x) (hg : gainOf kp k (coreRecK k.decl []) x) : x ∈ kNames k := by
  rcases hg with ⟨r, hr, hx⟩ | hd
  · unfold coreRecK at hr; split at hr
    · obtain rfl := List.mem_singleton.mp (by simpa using hr)
      exact absurd ha (neNames_noAux x (by rw [← rbNames_neR]; exact hx))
    · cases hr
  · exact kgain_def (kp := kp) (.inr hd)

theorem kNames_def {kp : Soulgem.Spec.KProfile} {d : Declaration} {y x : Name} (hd : declDefName d = some y) (hn : d.getNames = [y])
    (hx : x ∈ kNames ⟨d, []⟩) : gainOf kp ⟨d, []⟩ [] x := by
  simp only [kNames, hn, List.map_nil, List.append_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inr hd

theorem auxNR_grow {E : List KDecl} {env env' : VEnv}
    (h : AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none) (hle : env ≤ env') :
    AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env'.constants x ≠ none :=
  ⟨h.1, fun k hk x hx ha => present_of_le hle (h.2 k hk x hx ha)⟩

theorem AdmitsK.auxNR {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK km base E env rec) :
    AuxNoRepeat E ∧ ∀ k ∈ E, ∀ x ∈ kNames k, AuxName x → env.constants x ≠ none := by
  induction hA with
  | base => exact ⟨fun E₁ k E₂ h => absurd h (by simp), fun k hk => by cases hk⟩
  | @core E env rec k n hprev hcm hpin hlog hne ih =>
    have hst := AdmitsK.steps hbase hprev
    have hs : Step km.prof base E env rec (E ++ [k]) env (coreRecK k.decl rec) :=
      .core (CoreMatches.coreLike hcm) (coreLogK_neOk hst.inv.le hlog hne)
    rw [coreRecK_eq] at hs
    split at hs
    · exact auxNR_step hs hst.inv hst.inv2 rfl
        (fun x hx ha => absurd ha (core_noAux hbase hcm hpin x hx)) ih
    · exact auxNR_step hs hst.inv hst.inv2 (List.append_nil rec).symm
        (fun x hx ha => absurd ha (core_noAux hbase hcm hpin x hx)) ih
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (.defn himg.1 hadd) hS.inv hS.inv2
      (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (Step.thm (dfs := [ci.toDefEq]) himg.1 hadd rfl) hS.inv
      hS.inv2 (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_step (.opaq himg.1 hadd) hS.inv hS.inv2
      (List.append_nil rec).symm (fun x hx _ => kNames_def rfl rfl hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (litsEq_grow heq).1
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb _ _ hadd hpin _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_grow (auxNR_step (.plain (buildK_names hb) hadd) hS.inv hS.inv2 rfl
      (fun x hx ha => (kgain_plain hb hpin ha).mp hx) (auxNR_grow ih (litsPre_grow hpre).1)) (piEnvK_grow hpi).1)
      (litsEq_grow heq).1
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux _ hnwf hadd himg _ _ hpin _ _
      hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hnm := nested_names hne
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    exact auxNR_grow (auxNR_grow (auxNR_step (.nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg)
      hadd) hS.inv hS.inv2 rfl
      (fun x hx ha => (kgain_nested hne haux hnm hpin ha).mp hx) (auxNR_grow ih (litsPre_grow hpre).1))
      (piEnvK_grow hpi).1) (litsEq_grow heq).1
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-- An admitted step's gained auxiliary names are its entry's (`kgain_*` read backward). -/
def AuxPres (zenv env : VEnv) : Prop := ∀ x, AuxName x → (env.constants x ≠ none ↔ zenv.constants x ≠ none)

theorem AuxPres.grow {zenv env env' : VEnv} (h : AuxPres zenv env) (hg : LitGrow env env') : AuxPres zenv env' :=
  fun x hx => by
    rw [← h x hx]
    refine ⟨fun h' hn => ?_, present_of_le hg.1⟩
    have := hg.2 x h' hn
    rw [auxName_not_standIn hx] at this; cases this

theorem Rel.grow {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env env' : VEnv} {rec : List RBlock} (hR : Rel km zN zE zenv zrec E env rec) (h : env ≤ env') :
    Rel km zN zE zenv zrec E env' rec :=
  ⟨hR.same, hR.le.trans h, hR.core, hR.nat, hR.facts⟩

theorem crGrow {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv} {zrec : List RBlock} {E : List KDecl}
    {env env' : VEnv} {rec : List RBlock}
    (h : Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env)) (hg : LitGrow env env') :
    Rel km zN zE zenv zrec E env' rec ∧ (AuxCover zE E → AuxPres zenv env') :=
  ⟨h.1.grow hg.1, fun hc => (h.2 hc).grow hg⟩

theorem auxPres_skip {zenv env env' : VEnv} {G : Name → Prop} (h : AuxPres zenv env)
    (he : ∀ x, env'.constants x ≠ none ↔ env.constants x ≠ none ∨ G x) (hG : ∀ x, AuxName x → G x → False) :
    AuxPres zenv env' := fun x hx => by
  rw [he x, ← h x hx]
  exact ⟨fun h' => h'.resolve_right (hG x hx), Or.inl⟩

theorem auxPres_both {zenv env zenv' env' : VEnv} {G : Name → Prop} (h : AuxPres zenv env)
    (he : ∀ x, env'.constants x ≠ none ↔ env.constants x ≠ none ∨ G x)
    (hz : ∀ x, zenv'.constants x ≠ none ↔ zenv.constants x ≠ none ∨ G x) : AuxPres zenv' env' := fun x hx => by
  rw [he x, hz x, h x hx]

theorem cr_skip {kp : Soulgem.Spec.KProfile} {base : VEnv} {P Q : Prop} {zE E : List KDecl} {k : KDecl} {zenv env env' : VEnv}
    {rec rec' rs : List RBlock} (ih : P ∧ (AuxCover zE E → AuxPres zenv env)) (hq : P → Q)
    (hs : Step kp base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec)
    (hR : rec' = rec ++ rs) (hsub : zE.Sublist E) (hnr : AuxNoRepeat (E ++ [k]))
    (hkg : ∀ x, AuxName x → gainOf kp k rs x → x ∈ kNames k) :
    Q ∧ (AuxCover zE (E ++ [k]) → AuxPres zenv env') := by
  refine ⟨hq ih.1, fun hc => ?_⟩
  refine auxPres_skip (ih.2 fun k' hk' ha => hc k' (List.mem_append_left _ hk') ha) (hs.gain_iff hI hJ rfl hR)
    fun x ha hg => ?_
  have hx := hkg x ha hg
  have hkz := hc k (List.mem_append_right _ (List.mem_singleton_self _)) ⟨x, hx, ha⟩
  exact hnr.last x hx ha k (hsub.subset hkz) hx

theorem cr_both {kp : Soulgem.Spec.KProfile} {base : VEnv} {zE E : List KDecl} {k : KDecl} {zenv env zenv' env' : VEnv}
    {zrec rec zrec' rec' rs : List RBlock} (ihP : AuxCover zE E → AuxPres zenv env) (hnr : AuxNoRepeat (E ++ [k]))
    (hs : Step kp base E env rec (E ++ [k]) env' rec') (hI : Inv base E env rec) (hJ : Inv2 kp base E env rec)
    (hR : rec' = rec ++ rs) (hzs : Step kp base zE zenv zrec (zE ++ [k]) zenv' zrec') (hzI : Inv base zE zenv zrec)
    (hzJ : Inv2 kp base zE zenv zrec) (hzR : zrec' = zrec ++ rs) :
    AuxCover (zE ++ [k]) (E ++ [k]) → AuxPres zenv' env' := fun hc =>
  auxPres_both (ihP (hc.pop hnr.last)) (hs.gain_iff hI hJ rfl hR) (hzs.gain_iff hzI hzJ rfl hzR)

theorem auxPres_isSome {zenv env : VEnv} (h : AuxPres zenv env) :
    ∀ x, AuxName x → (env.constants x).isSome = (zenv.constants x).isSome := fun x hx => by
  have := h x hx
  cases h1 : env.constants x <;> cases h2 : zenv.constants x <;> simp_all

theorem AdmitsK.auxNoRepeat {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK km base E env rec) : AuxNoRepeat E :=
  (AdmitsK.auxNR hbase hA).1

theorem chain_rel_nr {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (hA : AdmitsK km base E env rec) : AuxNoRepeat E → NoNewRoots env →
    ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E → (NestedIn km zrec → AuxCover zE E) →
      Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) := by
  induction hA with
  | base =>
    intro hnr hN zE zenv zrec hz hsub hax
    obtain rfl := List.sublist_nil.mp hsub
    obtain ⟨rfl, rfl⟩ := hz.nil
    exact ⟨⟨Same.refl _ _ _, .rfl, fun _ h => h, id, fun _ _ => rfl⟩, fun _ _ _ => Iff.rfl⟩
  | @core E env rec k n hprev hcm _ hlog hne ih =>
    intro hnr hN zE zenv zrec hz hsub hax
    have hI := (AdmitsK.steps hbase hprev).inv
    have hJ := (AdmitsK.steps hbase hprev).inv2
    have hs : Step km.prof base E env rec (E ++ [k]) env (rec ++ coreRecK k.decl []) := by
      rw [← coreRecK_split]; exact .core (CoreMatches.coreLike hcm) (coreLogK_neOk hI.le hlog hne)
    rw [coreRecK_split]
    have hNe := hN
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => kgain_core ha hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [k] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | @core _ _ zrec0 _ hz0 hc hzne _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by
        rw [coreRecK_split]; exact List.mem_append_left _ hr) hax)
      have hR := hR0.1
      have hzs : Step km.prof base zE' zenv zrec0 (zE' ++ [k]) zenv (zrec0 ++ coreRecK k.decl []) := by
        rw [← coreRecK_split]; exact .core hc hzne
      rw [coreRecK_split] at hcg' ⊢
      exact ⟨Rel.stepB hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ hzs hs (coreRecK_nil_plain _)
        (fun _ h1 h2 => absurd h1 h2) hR.le,
        cr_both hR0.2 hnr hs hI hJ rfl hzs hz0.steps.inv hz0.steps.inv2 rfl⟩
    | defn =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).1 _ rfl).elim
    | thm =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).2.1 _ rfl).elim
    | opaq =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreMatches.not_def hcm).2.2 _ rfl).elim
    | plain hz0 hb _ _ hadd _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (plain_core_absurd' hz0.steps.inv.le (CoreMatches.coreLike hcm) (buildK_names hb) hadd).elim
    | nested hz0 _ hauxz _ hnmz _ _ _ _ haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (nested_core_absurd' hz0.steps.inv.le (CoreMatches.coreLike hcm) hauxz hnmz haddz).elim
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E →
        (NestedIn km zrec → AuxCover zE E) → Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step km.prof base E env rec (E ++ [⟨.defnDecl dv, []⟩]) (env'.addDefEq ci.toDefEq) rec := .defn himg.1 hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.defnDecl dv, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).1 _ rfl).elim
    | defn hz0 hn hu hty hval hgty hgval haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vdefval_ext (hn.trans himg.1.symm) (hu.trans himg.2.1.symm)
        (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe) (hR.tr_eq hz0.cg hgval hval himg.2.2.2 hNe)
      subst hci
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (.defn hn haddz) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ (.defn hn haddz) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        (addDefEq_mono (addConst_mono hR.le haddz hadd) _)
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E →
        (NestedIn km zrec → AuxCover zE E) → Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step km.prof base E env rec (E ++ [⟨.thmDecl tv, []⟩]) (env'.addDefEq ci.toDefEq) rec :=
      Step.thm (dfs := [ci.toDefEq]) himg.1 hadd rfl
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.thmDecl tv, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).2.1 _ rfl).elim
    | thm hz0 hu hty hgty haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vconstant_ext (hu.trans himg.2.1.symm) (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe)
      subst hci
      rw [himg.1] at hadd
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (Step.thm (dfs := []) rfl haddz rfl) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ
        (Step.thm (dfs := []) rfl haddz rfl) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        ((addConst_mono hR.le haddz hadd).trans VEnv.addDefEq_le)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E →
        (NestedIn km zrec → AuxCover zE E) → Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow ?_ (litsEq_grow heq)
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step km.prof base E env rec (E ++ [⟨.opaqueDecl ov, []⟩]) env' rec := .opaq himg.1 hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hN (hs.le.trans (litsEq_grow heq).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        (List.append_nil rec).symm hsub hnr (fun x _ hg => kgain_def hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.opaqueDecl ov, []⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact ((CoreLike.not_def hc).2.2 _ rfl).elim
    | opaq hz0 hu hty hgty haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hci := vconstant_ext (hu.trans himg.2.1.symm) (hR.tr_eq hz0.cg hgty hty himg.2.2.1 hNe)
      subst hci
      rw [himg.1] at hadd
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ (List.append_nil rec).symm
        (.opaq rfl haddz) hz0.steps.inv hz0.steps.inv2 (List.append_nil _).symm⟩
      exact Rel.stepB0 hbase hR hz0.cg hcg' hz0.steps.inv hz0.steps.inv2 hI hJ
        (.opaq rfl haddz) hs
        (fun x hx hx' => by rw [addConst_new haddz hx hx']; exact addConst_fresh hadd)
        (addConst_mono hR.le haddz hadd)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | plain => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | nested => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb hnnp _ hadd hpin _ _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E →
        (NestedIn km zrec → AuxCover zE E) → Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow (crGrow ?_ (piEnvK_grow hpi)) (litsEq_grow heq)
    have hNQ : NoNewRoots _ := NoNewRoots.of_le hN (litsEq_grow heq).1
    have hI := hS.inv
    have hJ := hS.inv2
    have hs : Step km.prof base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK km.prof tys b env')
        (rec ++ [RBlock.plain b]) := .plain (buildK_names hb) hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hNQ (hs.le.trans (piEnvK_grow hpi).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => (kgain_plain hb hpin ha).mpr hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.inductDecl lps nps tys false, recs⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (plain_core_absurd' hI.le hc (buildK_names hb) hadd).elim
    | plain hz0 hbz _ hgood haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have hzJ := hz0.steps.inv2
      obtain ⟨hA', hsa', hpa'⟩ := agree_extend_fresh hbase hzI hzJ hI hJ (hR.agree hz0.cg hNe)
        (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) (F := (· ∈ tys.map (·.name)))
        fun x hx => ⟨plain_tys_fresh haddz (buildK_names hbz) hx, plain_tys_fresh hadd (buildK_names hb) hx⟩
      have htq : QVFree tys := qvFree_of_names
        (NoNewRoots.of_le (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) (plainEnvK_le tys b env')) (buildK_names hb)
        fun x hx => let ⟨t, ht, he⟩ := List.mem_map.mp hx; he ▸ plain_present' hadd t ht
      have hbe := buildE_eq ((buildK_agree hA' hsa' hpa' hgood htq) _ hbz).1 hb
      subst hbe
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ rfl
        (.plain (buildK_names hbz) haddz) hz0.steps.inv hz0.steps.inv2 rfl⟩
      exact Rel.stepB hbase hR hz0.cg hcg' hzI hzJ hI hJ (.plain (buildK_names hbz) haddz) hs
        (fun r hr => by rw [List.mem_singleton.mp hr]; rfl)
        (fun x hx hx' => RFresh.rbNames (plain_fresh hadd) x
          (plain_new haddz hx (by rw [addEta_constants]; rwa [plainEnvK_constants] at hx')))
        (plainEnvK_mono _ _ (add_mono hR.le haddz hadd))
    | nested hz0 _ hauxz hnnz hnmz _ hgood _ _ haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have htys := fun t ht c hc => (hgood t ht).2 c hc
      have heq : notNested E nps tys = notNested zE' nps tys := by
        unfold notNested
        refine notNestedP_congr (fun c hc => ?_) htys
        rcases hc with hc | hc
        · exact hR.same.np c hc
        · rw [indParamsOf_fresh hI.ent (plain_tys_fresh hadd (buildK_names hb) hc),
            indParamsOf_fresh hzI.ent (nested_tys_fresh hauxz haddz hnmz hc)]
      rw [heq, hnnz] at hnnp
      cases hnnp
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux hnn hnwf hadd himg _ _ hpin
      _ _ hpre _ hpi heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have ih : AuxNoRepeat E → NoNewRoots env → ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E →
        (NestedIn km zrec → AuxCover zE E) → Rel km zN zE zenv zrec E env rec ∧ (AuxCover zE E → AuxPres zenv env) :=
      fun hnr' hN' _ _ _ hz' hs' hx' =>
        crGrow (ih hnr' (NoNewRoots.of_le hN' (litsPre_grow hpre).1) hz' hs' hx') (litsPre_grow hpre)
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    intro hnr hN zE zenv zrec hz hsub hax
    refine crGrow (crGrow ?_ (piEnvK_grow hpi)) (litsEq_grow heq)
    have hNQ : NoNewRoots _ := NoNewRoots.of_le hN (litsEq_grow heq).1
    have hI := hS.inv
    have hJ := hS.inv2
    have hnm := nested_names hne
    have hs : Step km.prof base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
        (addCertified km.prof tr b ud.types.length rec fams env') (rec ++ [{ b, nuser := ud.types.length, tr }]) :=
      .nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg) hadd
    have hNe : NoNewRoots env := NoNewRoots.of_le hNQ (hs.le.trans (piEnvK_grow hpi).1)
    rcases sublist_snoc hsub with hsub | ⟨zE', rfl, hsub'⟩
    · exact cr_skip (ih hnr.init hNe hz hsub (cov_skip hax)) (fun hR => hR.stepA hz.cg hI hJ hs) hs hI hJ
        rfl hsub hnr (fun x ha hg => (kgain_nested hne haux hnm hpin ha).mpr hg)
    have hcg' := hz.cg
    generalize hZ : zE' ++ [⟨.inductDecl lps nps tys false, recs⟩] = Z at hz
    cases hz with
    | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
    | core _ hc _ _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      obtain rfl := List.singleton_inj.mp hk
      exact (nested_core_absurd' hI.le hc haux hnm hadd).elim
    | plain hz0 hbz hnnz hgood haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have htys := fun t ht c hc => (hgood t ht).2 c hc
      have heq : notNested E nps tys = notNested zE' nps tys := by
        unfold notNested
        refine notNestedP_congr (fun c hc => ?_) htys
        rcases hc with hc | hc
        · exact hR.same.np c hc
        · rw [indParamsOf_fresh hI.ent (nested_tys_fresh haux hadd hnm hc),
            indParamsOf_fresh hzI.ent (plain_tys_fresh haddz (buildK_names hbz) hc)]
      rw [heq, hnnz] at hnn
      cases hnn
    | nested hz0 hnez hauxz _ hnmz hnuz hgood hiGz hrecz haddz _ =>
      obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
      cases List.singleton_inj.mp hk
      have hR0 := ih hnr.init hNe hz0 hsub' (cov_take hnr.last (fun r hr => by simp [hr]) hax)
      have hR := hR0.1
      have hzI := hz0.steps.inv
      have hzJ := hz0.steps.inv2
      obtain ⟨hA', hsa', hpa'⟩ := agree_extend_fresh hbase hzI hzJ hI hJ (hR.agree hz0.cg hNe)
        (fun S hS => hR.same.siteAll S hS) (fun S hS => hR.same.piSite S hS) (F := (· ∈ tys.map (·.name)))
        fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩
      have hpres := auxPres_isSome (hR0.2 ((hax (NestedIn.snoc hauxz)).pop hnr.last))
      obtain ⟨hcore, -⟩ := nestedE_agree hA' hsa' hpa' (Rel.indOf_agree hR hz0.cg hzI hI
          fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩)
        (Rel.indKOf_agree hR hzI hI
          fun x hx => ⟨nested_tys_fresh hauxz haddz hnmz hx, nested_tys_fresh haux hadd hnm hx⟩) hiGz hpres
        (fun x _ hzx hx => ⟨readersNone_fresh hbase hzI hzJ hzx, readersNone_fresh hbase hI hJ hx⟩)
        (fun x hx => by
          rw [hnez] at hx; cases hx
          exact fun a ha => let ⟨C, us, h1, h2⟩ := hrecz a ha; ⟨C, us, h1, .inl h2⟩) hgood
        (qvFree_of_names (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) hnm
          fun x hx => let ⟨t, ht, he⟩ := List.mem_map.mp hx; he ▸ nested_present hadd rec fams t ht)
        (qvFreeC_of_present (NoNewRoots.of_le hNQ (piEnvK_grow hpi).1) fun t ht c hc => by
          have hm : c.name ∈ ((b.types.take ud.types.length).flatMap (·.ctors)).map (·.name) := by
            rw [flatMap_ctors_names, nestedE_ctorNames hne, ← flatMap_ctors_names']
            exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨t, ht, hc⟩)
          obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
          exact he ▸ nested_ctor_present hadd rec fams c' hc') _
        (by rw [hnez]; rfl)
      have he := nestedE_fuel hcore (by rw [hne]; rfl)
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨?_, cr_both hR0.2 hnr hs hI hJ rfl
        (.nested (fams := []) hauxz (nestedE_auxHeads hnez) hnmz hnuz haddz) hz0.steps.inv hz0.steps.inv2 rfl⟩
      exact Rel.stepN hbase hR hz0.cg hcg' hzI hzJ hI hJ
        (.nested (fams := []) hauxz (nestedE_auxHeads hnez) hnmz hnuz haddz) hs haux hrecz
        (fun x hx hx' => RFresh.rbNames (nested_fresh haux hadd) x
          (nested_new hauxz haddz hx (by rwa [addCertified_nil] at hx')))
        (by rw [addCertified_nil]; exact (addNested_mono hR.le haddz hadd).trans addCertified_le)
    | defn => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | thm => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
    | opaq => obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl; cases List.singleton_inj.mp hk
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

theorem chain_rel {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (hA : AdmitsK km base E env rec) (hN : NoNewRoots env) :
    ∀ {zE zenv zrec}, ZSteps km base zN zE zenv zrec → zE.Sublist E → (NestedIn km zrec → AuxCover zE E) →
      Rel km zN zE zenv zrec E env rec :=
  fun hz hsub hax => (chain_rel_nr hbase hA (AdmitsK.auxNoRepeat hbase hA) hN hz hsub hax).1

theorem aux_presence {base : VEnv} (hbase : HBase base) {zN : Name → Prop} {zE : List KDecl} {zenv : VEnv}
    {zrec : List RBlock} {E : List KDecl} {env : VEnv} {rec : List RBlock} (hA : AdmitsK km base E env rec)
    (hz : ZSteps km base zN zE zenv zrec) (hsub : zE.Sublist E) (hcov : AuxCover zE E) (_hle : zenv ≤ env)
    (hN : NoNewRoots env) : ∀ x, AuxName x → (env.constants x).isSome = (zenv.constants x).isSome :=
  auxPres_isSome ((chain_rel_nr hbase hA (AdmitsK.auxNoRepeat hbase hA) hN hz hsub (fun _ => hcov)).2 hcov)


/-! ## Part 10: the link, one Bool over the printed closure data whose truth gives `ZSteps` -/

#check @List.contains_iff_mem
#check @List.elem_iff
#check @List.all_eq_true
#check @List.any_eq_true
#check @Option.isSome_iff_ne_none
#check @Option.ne_none_iff_isSome

/-- `Good` as a Bool over a Bool predicate. -/
def goodF (p : Name → Bool) : Expr → Bool
  | .const c _ => p c
  | .app f a => goodF p f && goodF p a
  | .lam _ t b _ => goodF p t && goodF p b
  | .forallE _ t b _ => goodF p t && goodF p b
  | .letE _ t v b _ => goodF p t && goodF p v && goodF p b
  | .mdata _ e => goodF p e
  | .proj S _ e => p S && goodF p e
  | .lit (.natVal _) => p ``Nat && p ``Nat.zero && p ``Nat.succ
  | .lit (.strVal _) => p ``Nat && p ``Nat.zero && p ``Nat.succ && p ``String && p ``Char && p ``List.nil &&
      p ``List.cons && p ``String.ofList && p ``Char.ofNat
  | .lit (.byteArrayVal _) => p ``ByteArray.mk && p ``Array.mk && p ``UInt8 && p ``UInt8.ofNat && p ``List.nil &&
      p ``List.cons && p ``Nat && p ``Nat.zero && p ``Nat.succ
  | _ => true

theorem goodF_sound {p : Name → Bool} {P : Name → Prop} (hp : ∀ c, p c = true → P c) :
    ∀ {e : Expr}, goodF p e = true → Good P e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, h => hp _ h
  | .app f a, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .lam _ t b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .forallE _ t b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1, goodF_sound hp h.2⟩
  | .letE _ t v b _, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨goodF_sound hp h.1.1, goodF_sound hp h.1.2, goodF_sound hp h.2⟩
  | .mdata _ e, h => goodF_sound hp (e := e) h
  | .proj _ _ e, h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨hp _ h.1, goodF_sound hp h.2⟩
  | .lit (.natVal _), h => by
    simp only [goodF, Bool.and_eq_true] at h
    exact ⟨hp _ h.1.1, hp _ h.1.2, hp _ h.2⟩
  | .lit (.strVal _), h => by
    simp only [goodF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨hp _ h1, hp _ h2, hp _ h3, hp _ h4, hp _ h5, hp _ h6, hp _ h7, hp _ h8, hp _ h9⟩
  | .lit (.byteArrayVal _), h => by
    simp only [goodF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨hp _ h1, hp _ h2, hp _ h3, hp _ h4, hp _ h5, hp _ h6, hp _ h7, hp _ h8, hp _ h9⟩

/-- `c`'s core declaration, if it reads one, is taken in `E`. -/
def coreClosedB (E : List KDecl) (c : Name) : Bool :=
  match coreDep c with
  | some m => hasCoreDecl E m
  | none => true

theorem coreClosedB_sound {E : List KDecl} {c : Name} (h : coreClosedB E c = true) :
    ∀ m, coreDep c = some m → hasCoreDecl E m = true := by
  intro m hm
  unfold coreClosedB at h
  rw [hm] at h
  exact h

theorem coreClosedB_of {E : List KDecl} {c : Name} (h : ∀ m, coreDep c = some m → hasCoreDecl E m = true) :
    coreClosedB E c = true := by
  unfold coreClosedB
  split
  · next m hm => exact h m hm
  · rfl

/-- `PAt` as a Bool, at the printed names `zNs`. -/
def PAtB (zNs : List Name) (E : List KDecl) (env : VEnv) (c : Name) : Bool :=
  zNs.contains c && (env.constants c).isSome && coreClosedB E c && (typeDeps c).all (hasCoreDecl E)

theorem PAtB_sound {zNs : List Name} {E : List KDecl} {env : VEnv} {c : Name} (h : PAtB zNs E env c = true) :
    PAt (fun c => c ∈ zNs) E env c := by
  unfold PAtB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨List.contains_iff_mem.mp h.1.1.1, Option.isSome_iff_ne_none.mp h.1.1.2, coreClosedB_sound h.1.2,
    List.all_eq_true.mp h.2⟩

theorem PAtB_of {zNs : List Name} {E : List KDecl} {env : VEnv} {c : Name} (h : PAt (fun c => c ∈ zNs) E env c) :
    PAtB zNs E env c = true := by
  unfold PAtB
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨List.contains_iff_mem.mpr h.1, Option.isSome_iff_ne_none.mpr h.2.1⟩, coreClosedB_of h.2.2.1⟩,
    List.all_eq_true.mpr h.2.2.2⟩

/-- `ClosedAt`'s four fields at one name. -/
structure ClosedOne (P : Name → Prop) (look : Name → Option (List Name × Expr)) (kv : RecView)
    (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat)) (c : Name) : Prop where
  look : ∀ p, look c = some p → Good P p.2
  iota : ∀ I, kv.iota c = some I → ∀ r ∈ I.rules, P r.1 ∧ Good P r.2.2
  type : ∀ p, typeOf c = some p → Good P p.2
  site : ∀ r, site c = some r → P r.1

theorem ClosedAt.of_one {P : Name → Prop} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {site : Name → Option (Name × Nat × Nat)}
    (h : ∀ c, P c → ClosedOne P look kv typeOf site c) : ClosedAt P look kv typeOf site :=
  ⟨fun c hc => (h c hc).look, fun c hc => (h c hc).iota, fun c hc => (h c hc).type, fun c hc => (h c hc).site⟩

/-- The four readers at `c` return only terms over `p`. -/
def oneB (km : Soulgem.SpecK.KMode) (p : Name → Bool) (E : List KDecl) (env : VEnv) (rec : List RBlock) (c : Name) : Bool :=
  (match defValOf E c with | some q => goodF p q.2 | none => true) &&
  (match (recView km E rec).iota c with
    | some I => I.rules.all (fun r => p r.1 && goodF p r.2.2) | none => true) &&
  (match typeOfEnvV (recView km E rec).small env c with | some q => goodF p q.2 | none => true) &&
  (match siteInfo km.prof (fun _ => true) rec c with | some r => p r.1 | none => true)

theorem oneB_sound {p : Name → Bool} {P : Name → Prop} (hp : ∀ c, p c = true → P c) {E : List KDecl} {env : VEnv}
    {rec : List RBlock} {c : Name} (h : oneB km p E env rec c = true) :
    ClosedOne P (defValOf E) (recView km E rec) (typeOfEnvV (recView km E rec).small env) (siteInfo km.prof (fun _ => true) rec) c := by
  unfold oneB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun q hq => ?_, fun I hI r hr => ?_, fun q hq => ?_, fun r hr => ?_⟩
  · rw [hq] at h1; exact goodF_sound hp h1
  · rw [hI] at h2
    have := List.all_eq_true.mp h2 r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨hp _ this.1, goodF_sound hp this.2⟩
  · rw [hq] at h3; exact goodF_sound hp h3
  · rw [hr] at h4; exact hp _ h4

/-- Closedness at the names `cs`, where they are in `PAt`. -/
def checkAt (km : Soulgem.SpecK.KMode) (zNs : List Name) (E : List KDecl) (env : VEnv) (rec : List RBlock) (cs : List Name) : Bool :=
  cs.all fun c => !PAtB zNs E env c || oneB km (PAtB zNs E env) E env rec c

theorem checkAt_sound {zNs : List Name} {E : List KDecl} {env : VEnv} {rec : List RBlock} {cs : List Name}
    (h : checkAt km zNs E env rec cs = true) {c : Name} (hc : c ∈ cs) (hP : PAt (fun c => c ∈ zNs) E env c) :
    ClosedOne (PAt (fun c => c ∈ zNs) E env) (defValOf E) (recView km E rec) (typeOfEnvV (recView km E rec).small env)
      (siteInfo km.prof (fun _ => true) rec) c := by
  have := List.all_eq_true.mp h c hc
  rw [PAtB_of hP] at this
  exact oneB_sound (fun _ h => PAtB_sound h) this

/-- The names a stage's closedness check reads besides the step's own: those that can enter `PAt` while present. -/
def checkNames : List Name := coreNames ++ gatedNames

theorem newPAt {zN : Name → Prop} {E E' : List KDecl} {env env' : VEnv} {c : Name} (hc : PAt zN E' env' c)
    (hold : ¬ PAt zN E env c) : c ∈ checkNames ∨ env.constants c = none := by
  by_cases hp : env.constants c = none
  · exact .inr hp
  · left
    cases hd : coreDep c with
    | some m => exact List.mem_append_left _ (coreDep_mem hd)
    | none =>
      cases ht : typeDeps c with
      | nil => exact absurd ⟨hc.1, hp, (fun m hm => by rw [hd] at hm; cases hm),
          (fun m hm => by rw [ht] at hm; cases hm)⟩ hold
      | cons m ms => exact List.mem_append_right _ (typeDeps_mem (m := m) (by rw [ht]; exact List.mem_cons_self))

theorem CG.step {base : VEnv} {zN : Name → Prop} {E env rec E' env' rec'} (hS : Steps km.prof base E env rec)
    (h : Step km.prof base E env rec E' env' rec') (hcg : CG km zN E env rec)
    (hnew : ∀ c, PAt zN E' env' c → ¬ PAt zN E env c →
      ClosedOne (PAt zN E' env') (defValOf E') (recView km E' rec') (typeOfEnvV (recView km E' rec').small env')
        (siteInfo km.prof (fun _ => true) rec') c) :
    CG km zN E' env' rec' := by
  have hI := hS.inv
  have hJ := hS.inv2
  have hle := h.le
  have hmono : ∀ c, PAt zN E env c → PAt zN E' env' c := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
    exact ⟨hc.1, by rw [hle.1 hci]; exact Option.some_ne_none _, fun m hm => h.hasCoreDecl_mono (hc.2.2.1 m hm),
      fun m hm => h.hasCoreDecl_mono (hc.2.2.2 m hm)⟩
  have hsame : Same km (PAt zN E env) E rec E' rec' :=
    h.same hI hJ (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
      (fun c hc I hI' r hr => (hcg.iotaGood c hc I hI' r hr).2)
  refine ClosedAt.of_one fun c hc => ?_
  by_cases hold : PAt zN E env c
  · refine ⟨fun q hq => ?_, fun I hI' r hr => ?_, fun q hq => ?_, fun r hr => ?_⟩
    · rw [hsame.look c hold] at hq
      exact good_mono hmono (hcg.lookGood c hold q hq)
    · rw [hsame.iota c hold] at hI'
      obtain ⟨h1, h2⟩ := hcg.iotaGood c hold I hI' r hr
      exact ⟨hmono _ h1, good_mono hmono h2⟩
    · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hold.2.1
      have hg := hcg.typeOfGood c hold _ (by simp only [typeOfEnvV, hci, Option.map_some]; rfl)
      simp only [typeOfEnvV, hle.1 hci, Option.map_some, Option.some.injEq] at hq
      subst hq
      show Good _ (toExprK (smallRec km E' rec') ci.type)
      rw [toExprK_congr (fun y hy => hsame.small y hy) hg]
      exact good_mono hmono hg
    · have hs : siteInfo km.prof (fun _ => true) rec' c = siteInfo km.prof (fun _ => true) rec c := by
        unfold siteInfo
        rw [hsame.siteAll c hold, hsame.piSite c hold]
      rw [hs] at hr
      exact hmono _ (hcg.siteGood c hold r hr)
  · exact hnew c hc hold


/-! ### The run: each closure entry as Spec_K's step at the stage's own data -/

/-- The fuel the link runs Spec_K's functions at; `ZSteps` binds any fuel. -/
def linkFuel : Nat := 4096

structure LS where
  E : List KDecl
  env : VEnv
  rs : List RBlock
  ds : List VDefEq

/-- What a stage of the run satisfies. -/
def LInv (km : Soulgem.SpecK.KMode) (base : VEnv) (zNs : List Name) (s : LS) : Prop :=
  ZSteps km base (fun c => c ∈ zNs) s.E s.env s.rs ∧ ∀ d ∈ s.ds, s.env.defeqs d

/-- `CoreLike` as a Bool. -/
def coreLikeB (base : VEnv) : Declaration → Bool
  | .quotDecl => true
  | .axiomDecl _ => true
  | .inductDecl _ nps [t] false =>
    decide ((t.name, nps, t.ctors.map (·.name)) ∈ coreShape) && (base.constants t.name).isSome
  | _ => false

theorem coreLikeB_sound {base : VEnv} : ∀ {d : Declaration}, coreLikeB base d = true → CoreLike base d
  | .quotDecl, _ => .inl rfl
  | .axiomDecl v, _ => .inr (.inl ⟨v, rfl⟩)
  | .inductDecl lps nps [t] false, h => by
    simp only [coreLikeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr (.inr ⟨lps, nps, t, rfl, h.1, Option.isSome_iff_ne_none.mp h.2⟩)
  | .inductDecl _ _ [] _, h => nomatch h
  | .inductDecl _ _ (_ :: _ :: _) _, h => nomatch h
  | .inductDecl _ _ [_] true, h => nomatch h
  | .defnDecl _, h => nomatch h
  | .thmDecl _, h => nomatch h
  | .opaqueDecl _, h => nomatch h
  | .mutualDefnDecl _, h => nomatch h

def stepCore (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (k : KDecl) : Option LS :=
  if neOk s.E s.env k.decl && checkAt km zNs (s.E ++ [k]) s.env (coreRecK k.decl s.rs) checkNames then
    some ⟨s.E ++ [k], s.env, coreRecK k.decl s.rs, s.ds⟩
  else none

/-- A definition's image from its translated type and value. -/
def mkDV (dv : DefinitionVal) (ty val : VExpr) : VDefVal :=
  { uvars := dv.levelParams.length, type := ty, name := dv.name, value := val }

def stepDefn (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (dv : DefinitionVal) : Option LS :=
  match trClosed km.prof linkFuel s.E (recView km s.E s.rs) s.env s.rs dv.levelParams dv.type,
      trClosed km.prof linkFuel s.E (recView km s.E s.rs) s.env s.rs dv.levelParams dv.value with
  | some ty, some val =>
    if goodF (PAtB zNs s.E s.env) dv.type && goodF (PAtB zNs s.E s.env) dv.value then
      match s.env.addConst dv.name (mkDV dv ty val).toVConstant with
      | some env₁ =>
        if checkAt km zNs (s.E ++ [⟨.defnDecl dv, []⟩]) (env₁.addDefEq (mkDV dv ty val).toDefEq) s.rs
            (dv.name :: checkNames) then
          some ⟨s.E ++ [⟨.defnDecl dv, []⟩], env₁.addDefEq (mkDV dv ty val).toDefEq, s.rs,
            s.ds ++ [(mkDV dv ty val).toDefEq]⟩
        else none
      | none => none
    else none
  | _, _ => none

def stepThm (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (tv : TheoremVal) : Option LS :=
  match trClosed km.prof linkFuel s.E (recView km s.E s.rs) s.env s.rs tv.levelParams tv.type with
  | some ty =>
    if goodF (PAtB zNs s.E s.env) tv.type then
      match s.env.addConst tv.name ⟨tv.levelParams.length, ty⟩ with
      | some env₁ =>
        if checkAt km zNs (s.E ++ [⟨.thmDecl tv, []⟩]) env₁ s.rs (tv.name :: checkNames) then
          some ⟨s.E ++ [⟨.thmDecl tv, []⟩], env₁, s.rs, s.ds⟩
        else none
      | none => none
    else none
  | none => none

def stepOpaq (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (ov : OpaqueVal) : Option LS :=
  match trClosed km.prof linkFuel s.E (recView km s.E s.rs) s.env s.rs ov.levelParams ov.type with
  | some ty =>
    if goodF (PAtB zNs s.E s.env) ov.type then
      match s.env.addConst ov.name ⟨ov.levelParams.length, ty⟩ with
      | some env₁ =>
        if checkAt km zNs (s.E ++ [⟨.opaqueDecl ov, []⟩]) env₁ s.rs (ov.name :: checkNames) then
          some ⟨s.E ++ [⟨.opaqueDecl ov, []⟩], env₁, s.rs, s.ds⟩
        else none
      | none => none
    else none
  | none => none

/-- The equations `SBlock.add` adds (`iotaFold_eq`). -/
def iotaList (kp : Soulgem.Spec.KProfile) (b : SBlock) : List VDefEq :=
  (List.range b.ntypes).flatMap fun d => (List.range (b.types[d]!).ctors.length).map (b.iota kp d)

/-- The eta rules `plainEnvK` adds: none for a recursive stated declaration (G4). -/
def plainEtas (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (b : SBlock) : List VDefEq :=
  if isRecTys tys then [] else b.etaRules kp

def stepPlain (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option LS :=
  match buildE km (fun _ => true) linkFuel s.E s.env s.rs lps nps tys with
  | some b =>
    if notNested s.E nps tys && tys.all (fun t =>
        goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) t.type &&
        t.ctors.all fun c => goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) c.type) then
      match b.add km.prof s.env with
      | some env₁ =>
        if checkAt km zNs (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (plainEnvK km.prof tys b env₁)
            (s.rs ++ [RBlock.plain b]) (rbNames km.prof (RBlock.plain b) ++ checkNames) then
          some ⟨s.E ++ [⟨.inductDecl lps nps tys false, recs⟩], plainEnvK km.prof tys b env₁, s.rs ++ [RBlock.plain b],
            s.ds ++ (iotaList km.prof b ++ plainEtas km.prof tys b)⟩
        else none
      | none => none
    else none
  | none => none

/-- The equations `addNested` adds (Spec/WF.lean 277). -/
def nestedIotas (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : List VDefEq :=
  (nestedRecs kp tr b nuser).flatMap (·.iota)

/-- `IndKClosed` over every inductive entry of the log (a superset of what `indKOf`'s last match reads). -/
def indKClosedB (p : Name → Bool) (E : List KDecl) : Bool :=
  E.all fun k => match k.decl with
    | .inductDecl _ _ tys _ => tys.all fun t => !p t.name ||
        ((tys.all fun u => p u.name) && goodF p t.type && t.ctors.all fun c => goodF p c.type)
    | _ => true

def auxRecsB (p : Name → Bool) (tr : Translated) : Bool :=
  tr.aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => p C
    | _ => false

/-! The caller's closedness. -/

theorem indKOf_some {ds : List Declaration} {c : Name} {info : IndK} (h : indKOf ds c = some info) :
    ∃ lps nps tys u, .inductDecl lps nps tys u ∈ ds ∧ ∃ t ∈ tys, t.name = c ∧
      info = { lps, nparams := nps, all := tys.map (·.name), type := t.type,
               ctors := t.ctors.map fun c => (c.name, c.type) } := by
  induction ds using list_snoc_induction generalizing info with
  | nil => cases h
  | snoc ds d ih =>
    rw [indKOf_append] at h
    have hsub : ∀ x, x ∈ ds → x ∈ ds ++ [d] := fun x hx => List.mem_append_left _ hx
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only at h
      cases hf : tys.find? (·.name == c) with
      | none =>
        rw [hf] at h
        obtain ⟨a, b, e, f, hm, rest⟩ := ih h
        exact ⟨a, b, e, f, hsub _ hm, rest⟩
      | some t =>
        rw [hf] at h
        cases h
        exact ⟨lps, nps, tys, u, List.mem_append_right _ (.head _), t, List.mem_of_find?_eq_some hf,
          beq_iff_eq.mp (List.find?_some (p := fun x : InductiveType => x.name == c) hf), rfl⟩
    | _ =>
      obtain ⟨a, b, e, f, hm, rest⟩ := ih h
      exact ⟨a, b, e, f, hsub _ hm, rest⟩

theorem indKClosedB_sound {p : Name → Bool} {E : List KDecl} (h : indKClosedB p E = true) :
    IndKClosed (fun c => p c = true) E := by
  intro c hc info hinfo
  obtain ⟨lps, nps, tys, u, hd, t, ht, rfl, rfl⟩ := indKOf_some hinfo
  obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hd
  have h1 := List.all_eq_true.mp h k hk
  rw [hkd] at h1
  have h2 := List.all_eq_true.mp h1 t ht
  rw [hc] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h2
  refine ⟨fun J hJ => ?_, goodF_sound (fun _ h => h) h2.1.2, fun ct hct => ?_⟩
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hJ
    exact h2.1.1 u' hu'
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    exact goodF_sound (fun _ h => h) (h2.2 c' hc')

theorem auxRecsB_sound {p : Name → Bool} {tr : Translated} (h : auxRecsB p tr = true) :
    ∀ a ∈ tr.aux, ∃ C us, (headArgs a.key).1 = .const C us ∧ p C = true := by
  intro a ha
  have h1 := List.all_eq_true.mp h a ha
  revert h1
  cases (headArgs a.key).1 with
  | const C us => exact fun h1 => ⟨C, us, rfl, h1⟩
  | _ => intro h1; cases h1

def stepNested (km : Soulgem.SpecK.KMode) (zNs : List Name) (s : LS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option LS :=
  match nestedE km (fun _ => true) linkFuel s.E s.env s.rs lps nps tys recs with
  | some (ud, tr, b, _) =>
    if !tr.aux.isEmpty && !notNested s.E nps tys &&
        (b.types.take ud.types.length).map (·.name) == tys.map (·.name) && decide (ud.types.length ≤ b.ntypes) &&
        tys.all (fun t =>
        goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) t.type &&
        t.ctors.all fun c => goodF (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) c.type) &&
        indKClosedB (fun c => PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) s.E &&
        auxRecsB (PAtB zNs s.E s.env) tr then
      match addNested km.prof tr b ud.types.length s.env with
      | some env₁ =>
        let r : RBlock := { b := b, nuser := ud.types.length, tr := tr }
        let env' := addCertified km.prof tr b ud.types.length s.rs [] env₁
        if checkAt km zNs (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) env' (s.rs ++ [r])
            (rbNames km.prof r ++ checkNames) then
          some ⟨s.E ++ [⟨.inductDecl lps nps tys false, recs⟩], env', s.rs ++ [r],
            s.ds ++ nestedIotas km.prof tr b ud.types.length⟩
        else none
      | none => none
    else none
  | none => none

/-- One closure entry: a core entry first (as `AdmitsK.core` reads it), else the entry's own step. -/
def stepB (km : Soulgem.SpecK.KMode) (base : VEnv) (zNs : List Name) (s : LS) (k : KDecl) : Option LS :=
  if coreLikeB base k.decl then stepCore km zNs s k
  else match k with
    | ⟨.defnDecl dv, []⟩ => stepDefn km zNs s dv
    | ⟨.thmDecl tv, []⟩ => stepThm km zNs s tv
    | ⟨.opaqueDecl ov, []⟩ => stepOpaq km zNs s ov
    | ⟨.inductDecl lps nps tys false, recs⟩ => match stepPlain km zNs s lps nps tys recs with
      | some s₁ => some s₁
      | none => stepNested km zNs s lps nps tys recs
    | _ => none

def runB (km : Soulgem.SpecK.KMode) (base : VEnv) (zNs : List Name) : LS → List KDecl → Option LS
  | s, [] => some s
  | s, k :: ks => match stepB km base zNs s k with
    | some s' => runB km base zNs s' ks
    | none => none

/-! ### The run's soundness: each stage is a `ZSteps` state and its equations are in its environment -/

theorem foldl_addDefEq_old : ∀ (dfs : List VDefEq) {e : VEnv} {d : VDefEq}, e.defeqs d →
    (dfs.foldl VEnv.addDefEq e).defeqs d
  | [], _, _, h => h
  | _ :: dfs, _, _, h => foldl_addDefEq_old dfs (Or.inr h)

theorem foldl_addDefEq_new : ∀ (dfs : List VDefEq) {e : VEnv} {d : VDefEq}, d ∈ dfs →
    (dfs.foldl VEnv.addDefEq e).defeqs d
  | [], _, _, h => nomatch h
  | d' :: dfs, _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_addDefEq_old dfs (Or.inl rfl)
    · exact foldl_addDefEq_new dfs h

theorem plain_defeqs {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} (hadd : b.add kp env = some env₁) {d : VDefEq}
    (hd : d ∈ iotaList kp b ++ b.etaRules kp) : (b.addEta kp env₁).defeqs d := by
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.iotaFold_eq]
    exact foldl_addDefEq_old _ (foldl_addDefEq_new _ hd)
  · exact foldl_addDefEq_new _ hd

theorem plainK_defeqs {kp : Soulgem.Spec.KProfile} {env env₁ : VEnv} {b : SBlock} {tys : List InductiveType} (hadd : b.add kp env = some env₁)
    {d : VDefEq} (hd : d ∈ iotaList kp b ++ plainEtas kp tys b) : (plainEnvK kp tys b env₁).defeqs d := by
  unfold plainEnvK plainEtas at *
  split
  · next hr =>
    rw [ite_eq_left hr, List.append_nil] at hd
    obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := BlockModel.add_spec hadd
    rw [BlockModel.iotaFold_eq]
    exact foldl_addDefEq_new _ hd
  · next hr =>
    rw [ite_eq_right hr] at hd
    exact plain_defeqs hadd hd

theorem LInv.cg_step {base : VEnv} {zNs : List Name} {s : LS} (hL : LInv km base zNs s) {E' : List KDecl}
    {env' : VEnv} {rs' : List RBlock} (h : Step km.prof base s.E s.env s.rs E' env' rs') {cs : List Name}
    (hck : checkAt km zNs E' env' rs' cs = true)
    (hcs : ∀ c, s.env.constants c = none → env'.constants c ≠ none → c ∈ cs) (hcore : ∀ c ∈ checkNames, c ∈ cs) :
    CG km (fun c => c ∈ zNs) E' env' rs' :=
  CG.step hL.1.steps h hL.1.cg fun c hc hold => by
    refine checkAt_sound hck ?_ hc
    rcases newPAt hc hold with h' | h'
    · exact hcore c h'
    · exact hcs c h' hc.2.1

theorem stepCore_sound {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl} (hL : LInv km base zNs s)
    (hc : CoreLike base k.decl) (h : stepCore km zNs s k = some s') : LInv km base zNs s' ∧ s'.E = s.E ++ [k] := by
  unfold stepCore at h
  split at h
  · next hck =>
    cases h
    simp only [Bool.and_eq_true] at hck
    have hst : Step km.prof base s.E s.env s.rs (s.E ++ [k]) s.env (coreRecK k.decl s.rs) := .core hc hck.1
    exact ⟨⟨.core hL.1 hc hck.1 (hL.cg_step hst hck.2 (fun c h1 h2 => absurd h1 h2) fun c h => h), hL.2⟩, rfl⟩
  · cases h

theorem stepDefn_sound {base : VEnv} {zNs : List Name} {s s' : LS} {dv : DefinitionVal} (hL : LInv km base zNs s)
    (h : stepDefn km zNs s dv = some s') : LInv km base zNs s' ∧ s'.E = s.E ++ [⟨.defnDecl dv, []⟩] := by
  unfold stepDefn at h
  split at h
  · next ty val hty hval =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.defn (kp := km.prof) (base := base) (E := s.E) (rec := s.rs) (dv := dv) (ci := mkDV dv ty val) rfl hadd
          refine ⟨⟨.defn hL.1 (ci := mkDV dv ty val) rfl rfl hty hval (goodF_sound (fun _ h => PAtB_sound h) hg.1)
            (goodF_sound (fun _ h => PAtB_sound h) hg.2) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h), ?_⟩, rfl⟩
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact Or.inr ((VEnv.addConst_le hadd).2 (hL.2 d hd))
          · rw [List.mem_singleton.mp hd]; exact Or.inl rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepThm_sound {base : VEnv} {zNs : List Name} {s s' : LS} {tv : TheoremVal} (hL : LInv km base zNs s)
    (h : stepThm km zNs s tv = some s') : LInv km base zNs s' ∧ s'.E = s.E ++ [⟨.thmDecl tv, []⟩] := by
  unfold stepThm at h
  split at h
  · next ty hty =>
    split at h
    · next hg =>
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.thm (kp := km.prof) (base := base) (E := s.E) (rec := s.rs) (tv := tv) (dfs := []) rfl hadd rfl
          exact ⟨⟨.thm hL.1 (ci := ⟨tv.levelParams.length, ty⟩) rfl hty
            (goodF_sound (fun _ h => PAtB_sound h) hg) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h),
            fun d hd => (VEnv.addConst_le hadd).2 (hL.2 d hd)⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepOpaq_sound {base : VEnv} {zNs : List Name} {s s' : LS} {ov : OpaqueVal} (hL : LInv km base zNs s)
    (h : stepOpaq km zNs s ov = some s') : LInv km base zNs s' ∧ s'.E = s.E ++ [⟨.opaqueDecl ov, []⟩] := by
  unfold stepOpaq at h
  split at h
  · next ty hty =>
    split at h
    · next hg =>
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.opaq (kp := km.prof) (base := base) (E := s.E) (rec := s.rs) (ov := ov) rfl hadd
          exact ⟨⟨.opaq hL.1 (ci := ⟨ov.levelParams.length, ty⟩) rfl hty
            (goodF_sound (fun _ h => PAtB_sound h) hg) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_cons.mpr (.inl (addConst_new hadd h1 h2)))
              fun c h => .tail _ h),
            fun d hd => (VEnv.addConst_le hadd).2 (hL.2 d hd)⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepPlain_sound {base : VEnv} {zNs : List Name} {s s' : LS} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hL : LInv km base zNs s)
    (h : stepPlain km zNs s lps nps tys recs = some s') :
    LInv km base zNs s' ∧ s'.E = s.E ++ [⟨.inductDecl lps nps tys false, recs⟩] := by
  unfold stepPlain at h
  split at h
  · next b hb =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      split at h
      · next env₁ hadd =>
        split at h
        · next hck =>
          cases h
          have hst := Step.plain (base := base) (E := s.E) (rec := s.rs) (recs := recs) (lps := lps) (nps := nps)
            (buildK_names hb) hadd
          have hp : ∀ c, (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true →
              PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name) := fun c hc => by
            rcases Bool.or_eq_true_iff.mp hc with hc | hc
            · exact .inl (PAtB_sound hc)
            · exact .inr (List.contains_iff_mem.mp hc)
          refine ⟨⟨.plain hL.1 hb hg.1 (fun t ht => ?_) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_append.mpr (.inl (plain_new hadd h1
              (by rw [addEta_constants]; rwa [plainEnvK_constants] at h2))))
              fun c h => List.mem_append.mpr (.inr h)), fun d hd => ?_⟩, rfl⟩
          · have := List.all_eq_true.mp hg.2 t ht
            simp only [Bool.and_eq_true] at this
            exact ⟨goodF_sound hp this.1, fun c hc => goodF_sound hp (List.all_eq_true.mp this.2 c hc)⟩
          · rcases List.mem_append.mp hd with hd | hd
            · exact hst.le.2 (hL.2 d hd)
            · exact plainK_defeqs hadd hd
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepNested_sound {base : VEnv} {zNs : List Name} {s s' : LS} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hL : LInv km base zNs s)
    (h : stepNested km zNs s lps nps tys recs = some s') :
    LInv km base zNs s' ∧ s'.E = s.E ++ [⟨.inductDecl lps nps tys false, recs⟩] := by
  have hpEq : (fun c => (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true) =
      (fun c => PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name)) := by
    funext c
    apply propext
    constructor
    · intro hc
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact .inl (PAtB_sound hc)
      · exact .inr (List.contains_iff_mem.mp hc)
    · rintro (hc | hc)
      · rw [PAtB_of hc, Bool.true_or]
      · rw [List.contains_iff_mem.mpr hc, Bool.or_true]
  unfold stepNested at h
  split at h
  · next ud tr b fams hne =>
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hH⟩ := hg
      have haux : tr.aux ≠ [] := fun he => by simp [he] at hA
      have hnn : notNested s.E nps tys = false := by simpa using hB
      have hnm := beq_iff_eq.mp hC
      have hnu := of_decide_eq_true hD
      split at h
      · next env₁ hadd =>
        dsimp only at h
        split at h
        · next hck =>
          cases h
          have hst := Step.nested (base := base) (E := s.E) (rec := s.rs) (recs := recs) (lps := lps) (nps := nps)
            (fams := []) haux (nestedE_auxHeads hne) hnm hnu hadd
          have hp : ∀ c, (PAtB zNs s.E s.env c || (tys.map (·.name)).contains c) = true →
              PAt (fun c => c ∈ zNs) s.E s.env c ∨ c ∈ tys.map (·.name) := fun c hc => by
            exact cast (congrFun hpEq c) hc
          refine ⟨⟨.nested hL.1 hne haux hnn hnm hnu (fun t ht => ?_) (hpEq ▸ indKClosedB_sound hF)
            (fun a ha => ?_) hadd
            (hL.cg_step hst hck (fun c h1 h2 => List.mem_append.mpr (.inl (nested_new haux hadd h1 h2)))
              fun c h => List.mem_append.mpr (.inr h)), fun d hd => ?_⟩, rfl⟩
          · have := List.all_eq_true.mp hE t ht
            simp only [Bool.and_eq_true] at this
            exact ⟨goodF_sound hp this.1, fun c hc => goodF_sound hp (List.all_eq_true.mp this.2 c hc)⟩
          · obtain ⟨C, us, hh, hC'⟩ := auxRecsB_sound hH a ha
            exact ⟨C, us, hh, PAtB_sound hC'⟩
          · rcases List.mem_append.mp (show d ∈ s.ds ++ nestedIotas km.prof tr b ud.types.length from hd) with hd1 | hd1
            · exact hst.le.2 (hL.2 d hd1)
            · obtain ⟨e₁, e₂, e₃, -, -, -, rfl⟩ := Nested.addNested_spec hadd
              show (Nested.nIotaFold km.prof tr b ud.types.length e₃).defeqs d
              exact foldl_addDefEq_new _ hd1
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepB_sound {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl} (hL : LInv km base zNs s)
    (h : stepB km base zNs s k = some s') : LInv km base zNs s' ∧ s'.E = s.E ++ [k] := by
  unfold stepB at h
  split at h
  · next hc => exact stepCore_sound hL (coreLikeB_sound hc) h
  · split at h
    · exact stepDefn_sound hL h
    · exact stepThm_sound hL h
    · exact stepOpaq_sound hL h
    · split at h
      · next hp => cases h; exact stepPlain_sound hL hp
      · exact stepNested_sound hL h
    · cases h

theorem runB_sound {base : VEnv} {zNs : List Name} :
    ∀ {ks : List KDecl} {s s' : LS}, LInv km base zNs s → runB km base zNs s ks = some s' →
      LInv km base zNs s' ∧ s'.E = s.E ++ ks
  | [], s, s', hL, h => by
    cases h; exact ⟨hL, (List.append_nil _).symm⟩
  | k :: ks, s, s', hL, h => by
    unfold runB at h
    split at h
    · next s₁ h₁ =>
      obtain ⟨hL₁, hE₁⟩ := stepB_sound hL h₁
      obtain ⟨hL', hE'⟩ := runB_sound hL₁ h
      exact ⟨hL', by rw [hE', hE₁, List.append_assoc, List.singleton_append]⟩
    · cases h

/-! ## Part 11: the link over the printed data, `chain_agree`, `closureGoodB_sound`, and the consumer -/

/-- A pinned constant is the environment's. -/
def constB (env : VEnv) (n : Name) (ci : VConstant) : Bool :=
  match env.constants n with
  | some ci' => ci'.uvars == ci.uvars && decide (ci'.type = ci.type)
  | none => false

theorem constB_sound {env : VEnv} {n : Name} {ci : VConstant} (h : constB env n ci = true) :
    env.constants n = some ci := by
  unfold constB at h
  split at h
  · next ci' hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [hc, vconstant_ext h.1 h.2]
  · cases h

def defEqB (d d' : VDefEq) : Bool :=
  d.uvars == d'.uvars && decide (d.lhs = d'.lhs) && decide (d.rhs = d'.rhs) && decide (d.type = d'.type)

theorem defEqB_sound {d d' : VDefEq} (h : defEqB d d' = true) : d = d' := by
  cases d; cases d'
  simp only [defEqB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

def linkB (km : Soulgem.SpecK.KMode) (base : VEnv) (zE : List KDecl) (zConsts : List (Name × VConstant)) (zDefs : List (Name × VDefEq))
    (zRcs : List RBlock) : Bool :=
  checkAt km (zConsts.map Prod.fst) [] base [] (zConsts.map Prod.fst) &&
  match runB km base (zConsts.map Prod.fst) ⟨[], base, [], []⟩ zE with
  | some s => decide (s.rs = zRcs) && zConsts.all (fun p => constB s.env p.1 p.2 && coreClosedB zE p.1 && (typeDeps p.1).all (hasCoreDecl zE)) &&
      zDefs.all (fun p => s.ds.any (fun d => defEqB d p.2))
  | none => false

theorem lookup_mem' {α : Type} {n : Name} {c : α} :
    ∀ {l : List (Name × α)}, l.lookup n = some c → (n, c) ∈ l
  | [], h => nomatch h
  | (m, d) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      have := beq_iff_eq.mp hb
      cases h; cases this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem lookup_some_of_mem {α : Type} {n : Name} :
    ∀ {l : List (Name × α)}, n ∈ l.map Prod.fst → ∃ a, l.lookup n = some a
  | [], h => nomatch h
  | (m, d) :: l, h => by
    simp only [List.lookup]
    split
    · exact ⟨d, rfl⟩
    · rename_i hb
      rcases List.mem_cons.mp h with h | h
      · subst h; simp at hb
      · exact lookup_some_of_mem h

theorem lookup_eq_of_mem' {α : Type} {n : Name} {c : α} :
    ∀ {l : List (Name × α)}, (l.map Prod.fst).Nodup → (n, c) ∈ l → l.lookup n = some c
  | [], _, h => nomatch h
  | (m, d) :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    split
    · rename_i hb
      have hnm : n = m := beq_iff_eq.mp hb
      subst hnm
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
    · rename_i hb
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hb
      · exact lookup_eq_of_mem' hnd.2 h

theorem lookup_append {α : Type} {n : Name} {l₂ : List (Name × α)} :
    ∀ {l₁ : List (Name × α)}, (l₁ ++ l₂).lookup n = (l₁.lookup n).or (l₂.lookup n)
  | [] => rfl
  | (m, d) :: l => by
    cases h : n == m <;> simp only [List.cons_append, List.lookup, h]
    · exact lookup_append
    · rfl

theorem linkB_sound {base : VEnv} {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} (h : linkB km base zE zConsts zDefs zRcs = true) :
    ∃ zenv, ZSteps km base (zNames zConsts) zE zenv zRcs ∧ zEnvOf zConsts zDefs ≤ zenv ∧
      ∀ c, zNames zConsts c → PAt (zNames zConsts) zE zenv c := by
  unfold linkB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  split at h1
  · next s hrun =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hrs, hcs⟩, hds⟩ := h1
    have hL0 : LInv km base (zConsts.map Prod.fst) ⟨[], base, [], []⟩ :=
      ⟨.base (ClosedAt.of_one fun c hc => checkAt_sound h0 hc.1 hc), fun d hd => nomatch hd⟩
    obtain ⟨hL, hE⟩ := runB_sound hL0 hrun
    have hE' : s.E = zE := hE
    have hcs' := fun p (hp : p ∈ zConsts) => by
      have := List.all_eq_true.mp hcs p hp
      simp only [Bool.and_eq_true] at this
      exact this
    refine ⟨s.env, ?_, ⟨fun {n ci} hn => ?_, fun {d} hd => ?_⟩, fun c hc => ?_⟩
    · have := hL.1
      rw [hE', hrs] at this
      exact this
    · have hm := lookup_mem' (show zConsts.lookup n = some ci from hn)
      exact constB_sound (hcs' _ hm).1.1
    · obtain ⟨p, hp, rfl⟩ := hd
      obtain ⟨d', hd', heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hds p hp)
      rw [← defEqB_sound heq]
      exact hL.2 d' hd'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      refine ⟨hc, ?_, coreClosedB_sound (hcs' p hp).1.2, List.all_eq_true.mp (hcs' p hp).2⟩
      rw [constB_sound (hcs' p hp).1.1]
      exact Option.some_ne_none _
  · cases h1

theorem Agree.congr_typeOf {P : Name → Prop} {look look' : Name → Option (List Name × Expr)} {kv kv' : RecView}
    {typeOf typeOf₂ typeOf' : Name → Option (List Name × Expr)} {site site' : Name → Option (Name × Nat × Nat)}
    (h : Agree P look look' kv kv' typeOf typeOf' site site') (he : ∀ c, P c → typeOf₂ c = typeOf c)
    (hr : ∀ s, litRoot (fun c => (typeOf₂ c).isSome) s = litRoot (fun c => (typeOf c).isSome) s) :
    Agree P look look' kv kv' typeOf₂ typeOf' site site' :=
  ⟨h.lookEq, h.lookGood, h.iotaEq, h.iotaGood, h.ctorEq, h.smallEq, h.coreEq, h.quotEq,
    fun c hc => (h.typeOfEq c hc).trans (he c hc).symm,
    fun c hc p hp => h.typeOfGood c hc p ((he c hc).symm.trans hp), h.siteEq, h.siteGood,
    fun s => (h.rootEq s).trans (hr s).symm⟩

theorem chain_agree {base : VEnv} (hbase : HBase base) {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} (hlink : linkB km base zE zConsts zDefs zRcs = true)
    {E : List KDecl} {envP env : VEnv} {rec : List RBlock} (hA : AdmitsK km base E envP rec) (hle' : envP ≤ env)
    (hsub : zE.Sublist E) (hcov : NestedIn km zRcs → AuxCover zE E) (hN : NoNewRoots env) :
    Agree (zNames zConsts) (defValOf zE) (defValOf E) (recView km zE zRcs) (recView km E rec)
        (typeOfEnvV (recView km zE zRcs).small (zEnvOf zConsts zDefs)) (typeOfEnvV (recView km E rec).small env)
        (siteInfo km.prof (fun _ => true) zRcs) (siteInfo km.prof (fun _ => true) rec) ∧
      zEnvOf zConsts zDefs ≤ env ∧ (NatRec zRcs → NatRec rec) ∧
      (∀ S, zNames zConsts S → siteOf km.prof (fun _ => true) rec S = siteOf km.prof (fun _ => true) zRcs S) ∧
      (∀ S, zNames zConsts S → siteOfAll km.prof (fun _ => true) rec S = siteOfAll km.prof (fun _ => true) zRcs S) ∧
      (∀ S, zNames zConsts S → piSiteOf km.prof (fun _ => true) rec S = piSiteOf km.prof (fun _ => true) zRcs S) := by
  obtain ⟨zenv, hZ, hle, hP⟩ := linkB_sound hlink
  have hR := (chain_rel hbase hA (NoNewRoots.of_le hN hle') hZ hsub hcov).grow hle'
  have hPeq : PAt (zNames zConsts) zE zenv = zNames zConsts := funext fun c => propext ⟨fun h => h.1, hP c⟩
  have hAg := hR.agree hZ.cg hN
  rw [hPeq] at hAg
  have hty : ∀ c, zNames zConsts c → typeOfEnvV (recView km zE zRcs).small (zEnvOf zConsts zDefs) c =
      typeOfEnvV (recView km zE zRcs).small zenv c := by
    intro c hc
    obtain ⟨ci, hci⟩ := lookup_some_of_mem hc
    have h1 : (zEnvOf zConsts zDefs).constants c = some ci := hci
    simp only [typeOfEnvV, h1, hle.1 h1]
  have hNz := NoNewRoots.of_le hN hR.le
  exact ⟨hAg.congr_typeOf hty (rootEq_of_nnr hNz (NoNewRoots.of_le hNz hle)), hle.trans hR.le, hR.nat, fun S hS => hR.same.site S (hP S hS),
    fun S hS => hR.same.siteAll S (hP S hS), fun S hS => hR.same.piSite S (hP S hS)⟩

/-! ### `closureGoodB`: the final closure's closedness and the item's `Good` facts -/

theorem inPB_sound {P : List Name} {c : Name} (h : CheckerReach.GoodB.inPB P c = true) : c ∈ P :=
  List.contains_iff_mem.mp h

theorem goodB_sound {P : List Name} : ∀ {e : Expr}, CheckerReach.GoodB.goodB P e = true → Good (· ∈ P) e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, h => inPB_sound h
  | .app f a, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .lam _ t b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .forallE _ t b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1, goodB_sound h.2⟩
  | .letE _ t v b _, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨goodB_sound h.1.1, goodB_sound h.1.2, goodB_sound h.2⟩
  | .mdata _ e, h => goodB_sound (e := e) h
  | .proj _ _ e, h => by
    simp only [CheckerReach.GoodB.goodB, Bool.and_eq_true] at h
    exact ⟨inPB_sound h.1, goodB_sound h.2⟩
  | .lit (.natVal _), h => by
    simp only [CheckerReach.GoodB.goodB, CheckerReach.GoodB.goodLB, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨inPB_sound h1, inPB_sound h2, inPB_sound h3⟩
  | .lit (.strVal _), h => by
    simp only [CheckerReach.GoodB.goodB, CheckerReach.GoodB.goodLB, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨inPB_sound h1, inPB_sound h2, inPB_sound h3, inPB_sound h4, inPB_sound h5, inPB_sound h6,
      inPB_sound h7, inPB_sound h8, inPB_sound h9⟩
  | .lit (.byteArrayVal _), h => by
    simp only [CheckerReach.GoodB.goodB, CheckerReach.GoodB.goodLB, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨inPB_sound h1, inPB_sound h2, inPB_sound h3, inPB_sound h4, inPB_sound h5, inPB_sound h6,
      inPB_sound h7, inPB_sound h8, inPB_sound h9⟩

theorem goodVB_constArity {P : List Name} {f : VExpr} {c : Name} {n : Nat} {I : Name} {k i : Nat}
    (h : CheckerReach.GoodB.goodVB P f = true) (hc : constArity? f = some (c, n))
    (hd : piDecode? c = some (I, k, i)) : I ∈ P := by
  induction f generalizing n with
  | const c' us =>
    cases hc
    unfold CheckerReach.GoodB.goodVB at h
    cases hl : litC? c us with
    | some s => rcases (litC?_some hl).1 with rfl | rfl | rfl <;> cases hd
    | none =>
      rw [hl, hd] at h
      simp only [Bool.and_eq_true] at h
      exact inPB_sound h.2
  | app f a ihf _ =>
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    cases hf : constArity? f with
    | none => rw [constArity?, hf] at hc; cases hc
    | some p =>
      obtain ⟨c'', n''⟩ := p
      rw [constArity?, hf] at hc
      cases hc
      exact ihf h.1 hf
  | _ => cases hc

theorem goodVB_sound {P : List Name} {s : Name → Bool} :
    ∀ {v : VExpr}, CheckerReach.GoodB.goodVB P v = true → Good (· ∈ P) (toExprK s v)
  | .bvar _, _ => trivial
  | .sort _, _ => trivial
  | .const c us, h => by
    rw [toExprK_const]
    unfold CheckerReach.GoodB.goodVB at h
    cases hl : litC? c us with
    | some _ =>
      rw [hl] at h
      exact goodB_sound (e := .lit (.strVal _)) h
    | none =>
      rw [hl] at h
      simp only [Bool.and_eq_true] at h
      exact inPB_sound h.1
  | .app f a, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    cases hp : piHead? f with
    | none => simp only [toExprK, hp]; exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩
    | some p =>
      obtain ⟨I, i⟩ := p
      simp only [toExprK, hp]
      obtain ⟨c, n, k, hc, hd⟩ := piHead?_some hp
      exact ⟨goodVB_constArity h.1 hc hd, goodVB_sound h.2⟩
  | .lam t b, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩
  | .forallE t b, h => by
    simp only [CheckerReach.GoodB.goodVB, Bool.and_eq_true] at h
    exact ⟨goodVB_sound h.1, goodVB_sound h.2⟩

theorem defValOf_good {P : Name → Prop} {c : Name} (E : List KDecl)
    (hE : ∀ k ∈ E, (match k.decl with
      | .defnDecl v => Good P v.value
      | .thmDecl v => Good P v.value
      | _ => True)) :
    ∀ p, defValOf E c = some p → Good P p.2 := by
  induction E using list_snoc_induction with
  | nil => intro p hp; nomatch hp
  | snoc E k ih =>
    intro p hp
    have ih' := ih fun k' hk' => hE k' (List.mem_append_left _ hk')
    have hk := hE k (List.mem_append_right _ (List.mem_singleton_self k))
    rw [defValOf_append] at hp
    generalize k.decl = d at hp hk
    cases d with
    | defnDecl v =>
      dsimp only at hp hk
      by_cases hn : v.name = c
      · rw [ite_eq_left hn] at hp; cases hp; exact hk
      · rw [ite_eq_right hn] at hp; exact ih' p hp
    | thmDecl v =>
      dsimp only at hp hk
      by_cases hn : v.name = c
      · rw [ite_eq_left hn] at hp; cases hp; exact hk
      · rw [ite_eq_right hn] at hp; exact ih' p hp
    | _ => exact ih' p hp

theorem closureGoodB_sound {zE : List KDecl} {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)}
    {zRcs : List RBlock} {ty val : Expr}
    (h : CheckerReach.GoodB.closureGoodB km.prof (zConsts.map Prod.fst) zE zRcs (recView km zE zRcs) zConsts ty val = true) :
    ClosedAt (zNames zConsts) (defValOf zE) (recView km zE zRcs)
        (typeOfEnvV (recView km zE zRcs).small (zEnvOf zConsts zDefs)) (siteInfo km.prof (fun _ => true) zRcs) ∧
      Good (zNames zConsts) ty ∧ Good (zNames zConsts) val := by
  unfold CheckerReach.GoodB.closureGoodB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hE, hC⟩, hty⟩, hval⟩ := h
  have hC' := fun p (hp : p ∈ zConsts) => by
    have := List.all_eq_true.mp hC p hp
    simp only [Bool.and_eq_true] at this
    exact this
  refine ⟨⟨fun c _ p hp => ?_, fun c hc I hI r hr => ?_, fun c _ p hp => ?_, fun c hc r hr => ?_⟩,
    goodB_sound hty, goodB_sound hval⟩
  · refine defValOf_good zE (fun k hk => ?_) p hp
    have := List.all_eq_true.mp hE k hk
    revert this
    cases k.decl with
    | defnDecl v => exact goodB_sound
    | thmDecl v => exact goodB_sound
    | _ => intro _; trivial
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have := (hC' q hq).1.2
    rw [hI] at this
    have := List.all_eq_true.mp this r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨inPB_sound this.1, goodB_sound this.2⟩
  · obtain ⟨ci, hci⟩ : ∃ ci, zConsts.lookup c = some ci := by
      cases hl : zConsts.lookup c with
      | none => simp only [typeOfEnvV, zEnvOf, hl, Option.map_none] at hp; cases hp
      | some ci => exact ⟨ci, rfl⟩
    have hci' : (zEnvOf zConsts zDefs).constants c = some ci := hci
    simp only [typeOfEnvV, hci', Option.map_some, Option.some.injEq] at hp
    subst hp
    exact goodVB_sound (hC' _ (lookup_mem' hci)).1.1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have := (hC' q hq).2
    rw [recView_core, hr] at this
    exact inPB_sound this

def litConsts (zLits : List String) : List (Name × VConstant) := zLits.map fun s => (litName s, ⟨0, strTy⟩)

theorem zEnvOf_lits_le {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zLits : List String}
    {env : VEnv} (hle : zEnvOf zConsts zDefs ≤ env)
    (hL : ∀ s ∈ zLits, env.constants (litName s) = some ⟨0, strTy⟩) :
    zEnvOf (zConsts ++ litConsts zLits) zDefs ≤ env := by
  refine ⟨fun {n c} h => ?_, hle.2⟩
  change (zConsts ++ litConsts zLits).lookup n = some c at h
  rw [lookup_append] at h
  cases hz : zConsts.lookup n with
  | some a =>
    rw [hz] at h; cases h
    exact hle.1 hz
  | none =>
    rw [hz] at h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp (lookup_mem' h)
    cases he
    exact hL s hs

theorem item_image_at_prefix {base : VEnv} (hbase : HBase base) {zE : List KDecl}
    {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zRcs : List RBlock}
    (hlink : linkB km base zE zConsts zDefs zRcs = true) {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal}
    (hgood : CheckerReach.GoodB.closureGoodB km.prof (zConsts.map Prod.fst) zE zRcs (recView km zE zRcs) zConsts ty val = true)
    {zLits : List String}
    (hz : DefImage km.prof (defValOf zE) (recView km zE zRcs) (zEnvOf (zConsts ++ litConsts zLits) zDefs) zRcs n lps ty val ci)
    {E : List KDecl} {d : Declaration} {envP env : VEnv} {rec : List RBlock} (hA : AdmitsK km base E envP rec)
    (hP : LitsPre E d envP env) (hsub : zE.Sublist E) (hcov : NestedIn km zRcs → AuxCover zE E)
    (hN : NoNewRoots env) (hL : ∀ s ∈ zLits, env.constants (litName s) = some ⟨0, strTy⟩) :
    DefImage km.prof (defValOf E) (recView km E rec) env rec n lps ty val ci ∧
      zEnvOf (zConsts ++ litConsts zLits) zDefs ≤ env := by
  obtain ⟨-, hty, hval⟩ := closureGoodB_sound (zDefs := zDefs) hgood
  obtain ⟨hAg, hle, hnat, hs, hsa, hpa⟩ := chain_agree hbase hlink hA (litsPre_grow hP).1 hsub hcov hN
  have hleL := zEnvOf_lits_le hle hL
  have hAgL := hAg.congr_typeOf
    (typeOf₂ := typeOfEnvV (recView km zE zRcs).small (zEnvOf (zConsts ++ litConsts zLits) zDefs))
    (fun c hc => by
      obtain ⟨a, ha⟩ := lookup_some_of_mem hc
      have h1 : (zEnvOf (zConsts ++ litConsts zLits) zDefs).constants c = some a := by
        change (zConsts ++ litConsts zLits).lookup c = some a
        rw [lookup_append, ha]; rfl
      have h2 : (zEnvOf zConsts zDefs).constants c = some a := ha
      simp only [typeOfEnvV, h1, h2])
    (rootEq_of_nnr (NoNewRoots.of_le hN hle) (NoNewRoots.of_le hN hleL))
  exact ⟨defImage_transfer hAgL hleL hnat hs hsa hpa hty hval hz, hleL⟩

theorem zcore_of_le {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {env : VEnv}
    (hnd : (zConsts.map Prod.fst).Nodup) (h : zEnvOf zConsts zDefs ≤ env) :
    (∀ p ∈ zConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ zDefs, env.defeqs p.2 :=
  ⟨fun p hp => h.1 (show zConsts.lookup p.1 = some p.2 from lookup_eq_of_mem' hnd hp),
    fun p hp => h.2 ⟨p, hp, rfl⟩⟩

theorem coreConsts_noUnderscore :
    (Core.coreConsts.map (·.1)).all (fun n => !(lastStr n).toList.contains '_') = true := by decide

theorem base_auxFree : ∀ x, AuxName x → Core.coreEnv.constants x = none := by
  rintro x ⟨J, i, rfl⟩
  show Core.lookupC Core.coreConsts _ = none
  cases h : Core.lookupC Core.coreConsts (appendIdx (`_nested ++ J) i) with
  | none => rfl
  | some c =>
    have := List.all_eq_true.mp coreConsts_noUnderscore _ (List.mem_map.mpr ⟨_, Core.lookupC_mem h, rfl⟩)
    have h2 := appendIdx_last (`_nested ++ J) i
    have h3 : (lastStr (appendIdx (`_nested ++ J) i)).toList.contains '_' = true := List.elem_eq_true_of_mem h2
    rw [h3] at this; cases this

theorem hbase_coreEnv : HBase Core.coreEnv := by
  refine ⟨fun c hc => ?_, base_auxFree⟩
  simp only [coreNames, gatedNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Option.isSome_iff_ne_none.mp rfl

end Soulgem.SpecK.Transfer
