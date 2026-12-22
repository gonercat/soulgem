module

public import Lean4Lean.Theory.Typing.Strong
public import Sgcheck.U.Check
public import Sgcheck.U.OpsSpec
public import Sgcheck.U.Lv
public import Sgcheck.U.Det
public meta import Sgcheck.U.GenAdm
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
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index

@[expose] public section

/-! # The untyped checker's hypothesis and invariants -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK Soulgem.SpecK.Transfer Lean4Lean.VEnv Soulgem.BlockModel


def TypingEnvKR (km : Soulgem.SpecK.KMode) (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ ax E envP d, AdmitsKT km ax (baseU km.prof) E envP rec ∧ LitsPre E d envP env

def PlainStage (km : Soulgem.SpecK.KMode) (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ (ax : List Name) (E : List KDecl) (envP env₀ env' envπ env₁ env₂ : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) (n : Nat) (b : Spec.SBlock) (gs : List Gen),
    AdmitsKT km ax (baseU km.prof) E envP rec ∧ PlainPrem km (baseU km.prof) E envP env₀ env' envπ rec lps nps tys recs n b ∧
    plainRefusedB km.prof tys b = true ∧
    b.withTypes env₀ = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
    gs <+: plainGen km.prof tys b ∧ Typed env₂ gs env

def NestedStage (km : Soulgem.SpecK.KMode) (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  ∃ (ax : List Name) (E : List KDecl) (envP env₀ env' envπ : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) (n : Nat) (ud : Spec.UDecl) (b : Spec.SBlock) (tr : Spec.Translated) (fams : List Spec.Fam)
    (gs : List Gen),
    AdmitsKT km ax (baseU km.prof) E envP rec ∧ NestedPrem km (baseU km.prof) E envP env₀ env' envπ rec lps nps tys recs n ud b tr fams ∧
    gs <+: nestedGen km.prof tys tr b ud.types.length rec fams ∧ Typed env₀ gs env ∧
      nestedDataB km.prof tr b ud.types.length = true ∧ Glued.NestedRefused km.prof tys tr b ud.types.length rec fams ∧
      Glued.NestedExtra km.prof tr b ud.types.length rec env₀

def CheckEnvKR (km : Soulgem.SpecK.KMode) (env : VEnv) (rec : List Spec.RBlock) : Prop :=
  TypingEnvKR km env rec ∨ (∃ (env₀ : VEnv) (b : Spec.SBlock), TypingEnvKR km env₀ rec ∧
    (∀ t ∈ b.types, env₀.IsType b.uvars [] t.type) ∧ b.withTypes env₀ = some env) ∨
  PlainStage km env rec ∨ NestedStage km env rec

/-- `CheckEnvKR` with the records forgotten. -/
def TypingEnvK (km : Soulgem.SpecK.KMode) (env : VEnv) : Prop := ∃ rec, TypingEnvKR km env rec
def CheckEnvK (km : Soulgem.SpecK.KMode) (env : VEnv) : Prop := ∃ rec, CheckEnvKR km env rec

structure MetaK (env : VEnv) : Prop where
  ordered : env.Ordered
  uniq {U : Nat} {Γ : List VExpr} {e₁ e₂ e₃ A B : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEq U Γ e₁ e₂ A → env.IsDefEq U Γ e₂ e₃ B → ∃ u, env.IsDefEq U Γ A B (.sort u)
  forallE_inv {U : Nat} {Γ : List VExpr} {A A' B B' : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEqU U Γ (.forallE A B) (.forallE A' B') →
    (∃ u, env.IsDefEq U Γ A A' (.sort u)) ∧ ∃ u, env.IsDefEq U (A :: Γ) B B' (.sort u)

/-! ### Injectivity of inductive type formers -/

/-- `S` is a member of a block that a `plain` step of the walk added. -/
def FormerOf (rec : List Spec.RBlock) (S : Name) : Prop :=
  ∃ b : Spec.SBlock, Spec.RBlock.plain b ∈ rec ∧ (∃ t ∈ b.types, t.name = S) ∧ S ≠ `Nonempty

/-- `S`'s applications, convertible at a sort, have pairwise convertible arguments (levels not compared). -/
def InjAt (env : VEnv) (S : Name) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} {ls ls' : List VLevel} {as as' : List VExpr} {u : VLevel}, OnCtx Γ (env.IsType U) →
    env.IsDefEq U Γ (as.foldl .app (.const S ls)) (as'.foldl .app (.const S ls')) (.sort u) →
    List.Forall₂ (env.IsDefEqU U Γ) as as'

def FormerInjK (km : Soulgem.SpecK.KMode) : Prop := ∀ env rec, CheckEnvKR km env rec → ∀ S, FormerOf rec S → InjAt env S

def PiInjK (km : Soulgem.SpecK.KMode) : Prop := (∀ env, CheckEnvK km env → MetaK env) ∧ FormerInjK km

/-! ## The state's meaning -/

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

theorem levelsWF_liftN {U : Nat} : ∀ (e : VExpr) (n k : Nat), LevelsWF U (e.liftN n k) ↔ LevelsWF U e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => Iff.rfl
  | .app f a, n, k => by simp only [VExpr.liftN, LevelsWF, levelsWF_liftN f, levelsWF_liftN a]
  | .lam A b, n, k => by simp only [VExpr.liftN, LevelsWF, levelsWF_liftN A, levelsWF_liftN b]
  | .forallE A b, n, k => by simp only [VExpr.liftN, LevelsWF, levelsWF_liftN A, levelsWF_liftN b]

section
variable (env : VEnv) (U : Nat)

/-! A question about bvar-closed ids is read at depth `d0`, the level of its ids (`lvl e`, the larger for a pair). -/

def RedQ (e r : Nat) (st : St) : Prop :=
  r < st.s.size ∧ (st.s.rng e = 0 → st.s.rng r = 0 ∧ st.s.FvFrom r [e] ∧
    ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl e → st.s.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' →
      OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((st.s.tm e Γ0.length 0).lift' l) →
        env.IsDefEqU U Γ' ((st.s.tm e Γ0.length 0).lift' l) ((st.s.tm r Γ0.length 0).lift' l))

def InferQ (e t : Nat) (st : St) : Prop :=
  t < st.s.size ∧ (st.s.rng e = 0 → st.s.rng t = 0 ∧ st.s.FvFrom t [e] ∧
    ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl e → st.s.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' →
      OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((st.s.tm e Γ0.length 0).lift' l) →
        env.HasType U Γ' ((st.s.tm e Γ0.length 0).lift' l) ((st.s.tm t Γ0.length 0).lift' l))

def CheckQ (e t : Nat) (st : St) : Prop :=
  t < st.s.size ∧ (st.s.rng e = 0 → st.s.rng t = 0 ∧ st.s.FvFrom t [e] ∧
    ∀ (Γ0 : List VExpr) l Γ', Γ0.length = st.s.lvl e → st.s.Fits Γ0 e → Ctx.Lift' l Γ0 Γ' →
      OnCtx Γ' (env.IsType U) → LevelsWF U (st.s.tm e Γ0.length 0) →
        env.HasType U Γ' ((st.s.tm e Γ0.length 0).lift' l) ((st.s.tm t Γ0.length 0).lift' l))

def EqQ (t s : Nat) (b : Bool) (st : St) : Prop :=
  b = true → st.s.rng t = 0 → st.s.rng s = 0 →
    ∀ (Γ0 : List VExpr) l Γ', Γ0.length = max (st.s.lvl t) (st.s.lvl s) → st.s.Fits Γ0 t → st.s.Fits Γ0 s →
      Ctx.Lift' l Γ0 Γ' → OnCtx Γ' (env.IsType U) → VExpr.WF env U Γ' ((st.s.tm t Γ0.length 0).lift' l) →
        VExpr.WF env U Γ' ((st.s.tm s Γ0.length 0).lift' l) →
          env.IsDefEqU U Γ' ((st.s.tm t Γ0.length 0).lift' l) ((st.s.tm s Γ0.length 0).lift' l)

end

theorem cut_embed {s : Store} (hs : s.Inv) {d : Nat} {Γ1 : List VExpr} (hd : d ≤ Γ1.length) :
    Ctx.Lift' (.consN (.skipN .refl (Γ1.length - d)) 0) (Γ1.drop (Γ1.length - d)) Γ1 ∧
    ∀ x, s.lvl x ≤ d → s.rng x = 0 → ∀ l : Lift,
      (s.tm x d 0).lift' (.comp (.consN (.skipN .refl (Γ1.length - d)) 0) l) = (s.tm x Γ1.length 0).lift' l := by
  have hsplit : Γ1 = Γ1.take (Γ1.length - d) ++ Γ1.drop (Γ1.length - d) := (List.take_append_drop _ _).symm
  have hW : Ctx.LiftN (Γ1.length - d) 0 (Γ1.drop (Γ1.length - d)) Γ1 := by
    have := Ctx.LiftN.zero (n := Γ1.length - d) (Γ := Γ1.drop (Γ1.length - d)) (Γ1.take (Γ1.length - d))
      (by simp <;> omega)
    rwa [← hsplit] at this
  refine ⟨Ctx.liftN_iff_lift'.1 hW, fun x hx hx0 l => ?_⟩
  rw [VExpr.lift'_comp, VExpr.lift'_consN_skipN, ← Store.tm_weak hs _ x d 0 hx (by omega)]
  congr 2; omega

theorem RedQ.hit {env : VEnv} {U : Nat} {st : St} (hs : st.s.Inv) {e r : Nat} (hq : RedQ env U e r st)
    (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 e)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hw : VExpr.WF env U Γ' ((st.s.tm e Γ1.length 0).lift' l)) :
    env.IsDefEqU U Γ' ((st.s.tm e Γ1.length 0).lift' l) ((st.s.tm r Γ1.length 0).lift' l) := by
  obtain ⟨-, hq⟩ := hq
  obtain ⟨hrr, hfr, hq⟩ := hq hre
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlr : st.s.lvl r ≤ st.s.lvl e := Store.lvl_le_of_from hs hfr
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl e)).length = st.s.lvl e := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm e (Nat.le_refl _) hre, htm r hlr hrr] at h
  exact h hw

theorem InferQ.hit {env : VEnv} {U : Nat} {st : St} (hs : st.s.Inv) {e t : Nat} (hq : InferQ env U e t st)
    (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 e)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hw : VExpr.WF env U Γ' ((st.s.tm e Γ1.length 0).lift' l)) :
    env.HasType U Γ' ((st.s.tm e Γ1.length 0).lift' l) ((st.s.tm t Γ1.length 0).lift' l) := by
  obtain ⟨-, hq⟩ := hq
  obtain ⟨hrr, hfr, hq⟩ := hq hre
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlr : st.s.lvl t ≤ st.s.lvl e := Store.lvl_le_of_from hs hfr
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl e)).length = st.s.lvl e := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm e (Nat.le_refl _) hre, htm t hlr hrr] at h
  exact h hw

theorem CheckQ.hit {env : VEnv} {U : Nat} {st : St} (hs : st.s.Inv) {e t : Nat} (hq : CheckQ env U e t st)
    (hre : st.s.rng e = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr} (hf : st.s.Fits Γ1 e)
    (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U)) (hw : LevelsWF U (st.s.tm e Γ1.length 0)) :
    env.HasType U Γ' ((st.s.tm e Γ1.length 0).lift' l) ((st.s.tm t Γ1.length 0).lift' l) := by
  obtain ⟨-, hq⟩ := hq
  obtain ⟨hrr, hfr, hq⟩ := hq hre
  obtain ⟨hcut, htm⟩ := cut_embed hs hf.1
  have hlr : st.s.lvl t ≤ st.s.lvl e := Store.lvl_le_of_from hs hfr
  have hlen : (Γ1.drop (Γ1.length - st.s.lvl e)).length = st.s.lvl e := by
    simp only [List.length_drop]; have := hf.1; omega
  have h := hq _ _ _ hlen (Store.Fits.drop hs hf (Nat.le_refl _) hf.1) (hcut.comp hl) hΓ
  rw [hlen, htm e (Nat.le_refl _) hre, htm t hlr hrr] at h
  apply h
  have hw' := Store.tm_weak hs (Γ1.length - st.s.lvl e) e (st.s.lvl e) 0 (Nat.le_refl _) (by omega)
  rw [show st.s.lvl e + (Γ1.length - st.s.lvl e) = Γ1.length by have := hf.1; omega] at hw'
  rw [hw'] at hw
  exact (levelsWF_liftN _ _ _).1 hw

theorem EqQ.hit {env : VEnv} {U : Nat} {st : St} (hs : st.s.Inv) {t u : Nat} (hq : EqQ env U t u true st)
    (hrt : st.s.rng t = 0) (hru : st.s.rng u = 0) {Γ1 : List VExpr} {l : Lift} {Γ' : List VExpr}
    (hft : st.s.Fits Γ1 t) (hfu : st.s.Fits Γ1 u) (hl : Ctx.Lift' l Γ1 Γ') (hΓ : OnCtx Γ' (env.IsType U))
    (hwt : VExpr.WF env U Γ' ((st.s.tm t Γ1.length 0).lift' l))
    (hwu : VExpr.WF env U Γ' ((st.s.tm u Γ1.length 0).lift' l)) :
    env.IsDefEqU U Γ' ((st.s.tm t Γ1.length 0).lift' l) ((st.s.tm u Γ1.length 0).lift' l) := by
  have hd : max (st.s.lvl t) (st.s.lvl u) ≤ Γ1.length := by have := hft.1; have := hfu.1; omega
  obtain ⟨hcut, htm⟩ := cut_embed hs hd
  have hlen : (Γ1.drop (Γ1.length - max (st.s.lvl t) (st.s.lvl u))).length = max (st.s.lvl t) (st.s.lvl u) := by
    simp only [List.length_drop]; omega
  have h := hq rfl hrt hru _ _ _ hlen (Store.Fits.drop hs hft (Nat.le_max_left _ _) hd)
    (Store.Fits.drop hs hfu (Nat.le_max_right _ _) hd) (hcut.comp hl) hΓ
  rw [hlen, htm t (Nat.le_max_left _ _) hrt, htm u (Nat.le_max_right _ _) hru] at h
  exact h hwt hwu

structure CxOK (env : VEnv) (cx : Cx) (st : St) : Prop where
  cty {n u t} : cx.cty n = some (u, t) → t < st.s.size ∧
    ∃ ci, env.constants n = some ci ∧ ci.uvars = u ∧ st.s.tm t = (fun _ _ => normLvE ci.type)
  ds {n u l r} : cx.ds n = some (u, l, r) → l < st.s.size ∧ r < st.s.size ∧
    ∃ df, env.defeqs df ∧ df.uvars = u ∧ st.s.tm l = (fun _ _ => normLvE df.lhs) ∧ st.s.tm r = (fun _ _ => normLvE df.rhs)
  iota {r q u l rr} : cx.ds (Search.iotaName r q) = some (u, l, rr) →
    ∃ df, env.defeqs df ∧ df.uvars = u ∧ st.s.tm l = (fun _ _ => normLvE df.lhs) ∧ st.s.tm rr = (fun _ _ => normLvE df.rhs) ∧
      Det env u (lamSplit df.lhs).1 (lamSplit df.lhs).2
  projs {r u fns} : cx.projs r = some (u, fns) → ∀ f, some f ∈ fns.toList → f < st.s.size ∧
    ∃ fe Cs, st.s.tm f = (fun _ _ => normLvE fe) ∧ (∃ T, env.HasType u [] (st.s.tm f 0 0) T) ∧
      (lamSplit fe).1 = Cs ++ [(varsL Cs.length).foldl .app (.const r.getPrefix ((List.range u).map .param))] ∧
      Det env u (lamSplit fe).1 (lamSplit fe).2
  fams : ∀ f ∈ cx.fams, f.Facts env
  zero : st.zero < st.s.size ∧ st.s.tm st.zero = (fun _ _ => .const ``Nat.zero [])
  succ : st.succ < st.s.size ∧ st.s.tm st.succ = (fun _ _ => .const ``Nat.succ [])
  btrue : st.btrue < st.s.size ∧ st.s.tm st.btrue = (fun _ _ => .const ``Bool.true [])
  dbl : st.dbl < st.s.size ∧ st.s.tm st.dbl = (fun _ _ => normLvE Soulgem.Spec.dblV)

def ProjInj (env : VEnv) (cx : Cx) : Prop := ∀ {r u fns}, cx.projs r = some (u, fns) → InjAt env r.getPrefix

structure StOK (env : VEnv) (U : Nat) (st : St) : Prop where
  store : st.s.Inv
  wc {e r} : st.wc[e]? = some r → e < st.s.size ∧ RedQ env U e r st
  wh {e r} : st.wh[e]? = some r → e < st.s.size ∧ RedQ env U e r st
  inf {e t} : st.inf[e]? = some t → e < st.s.size ∧ InferQ env U e t st
  chk {e t} : st.chk[e]? = some t → e < st.s.size ∧ CheckQ env U e t st
  eqv {a b} : (a, b) ∈ st.eqv → a < st.s.size ∧ b < st.s.size ∧ EqQ env U a b true st
  il {i ls j} : st.il[(i, ls)]? = some j → i < st.s.size ∧ j < st.s.size ∧
    (ls.isEmpty ∧ j = i ∨ ¬ls.isEmpty ∧ LLR ls st.s i j)
  nat {n i} : st.nat[n]? = some i → i < st.s.size ∧ (∀ L k, st.s.tm i L k = Soulgem.Spec.natB n) ∧
    st.s.lvl i = 0 ∧ st.s.rng i = 0
  lit {i n} : st.lit[i]? = some n → i < st.s.size ∧ (∀ L k, st.s.tm i L k = Soulgem.Spec.natB n) ∧
    st.s.lvl i = 0 ∧ st.s.rng i = 0

end Sgcheck.U
