module

public import Sgcheck.U.SpecStep
import all Init.Control.State
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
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
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # From the sweep's Bool checks to a chain step -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.SpecK.NatOps Soulgem.BlockModel

theorem plain_of_checks {ax : List Name} {base : VEnv} {kL : Nat} {ix : Ix} {s : LS} {sp : SpS} {envP env' envπ : VEnv}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    (hI : IxInv base ix s) (hS : sp.Inv s.E) (hc : coreAt base = fun _ => true)
    (hA : AdmitsKT km ax base s.E envP s.rs) (hF : Frame kL s.E envP)
    (hL : LitPhase s.E (.inductDecl lps nps tys false) envP s.env)
    (hb : buildK km.prof linkFuel ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small s.env) s.rs lps nps tys = some b)
    (hspec : plainSpecB km linkFuel ix sp s.env s.rs lps nps tys recs b = true)
    (hwf : b.WF s.env) (hadd : b.add km.prof s.env = some env')
    (hlet : LetTyped km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs lps b tys)
    (hπ : piEnvK km.prof tys (RBlock.plain b) (plainEnvK km.prof tys b env') = some envπ)
    (hRef : plainRefusedB km.prof tys b = true)
    (hTy : ∃ env₁ env₂, b.withTypes s.env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      Typed env₂ (plainGen km.prof tys b) envπ)
    (hv : ((typeConsts b ++ ctorConsts b ++ recConsts km.prof b).map (·.1)).all (!isLitVB ·) = true)
    (hlit : s.E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ s.E.length ∧ blockFreeB km.prof b = true)
    (hTk : s.E.length + 1 = kL → TemplAny envπ) :
    AdmitsKT km ax base (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ (s.rs ++ [RBlock.plain b]) ∧
      Frame kL (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ := by
  obtain ⟨hnn, hpin, hu, hst, hnames⟩ := plainSpecB_sound hI hS hc hspec
  have hbE : buildE km (coreAt base) linkFuel s.E s.env s.rs lps nps tys = some b := by
    rw [hc, ← hI.buildK]; exact hb
  exact plain_step hA hF hL ⟨hbE, hnn, hwf, hadd, hpin, hlet, hu, hst, hL.1, hnames, hπ⟩ hRef hTy hv hlit hTk

theorem nested_of_checks {ax : List Name} {base : VEnv} {kL : Nat} {ix : Ix} {s : LS} {sp : SpS} {envP env' envπ : VEnv}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {b : SBlock}
    {tr : Translated} {fams : List Fam}
    (hI : IxInv base ix s) (hS : sp.Inv s.E) (hc : coreAt base = fun _ => true)
    (hA : AdmitsKT km ax base s.E envP s.rs) (hF : Frame kL s.E envP)
    (hL : LitPhase s.E (.inductDecl lps nps tys false) envP s.env)
    (hn : nestedT km ix s.env s.rs lps nps tys recs = some (ud, tr, b, fams)) (haux : tr.aux ≠ [])
    (hnn : notNested s.E nps tys = false)
    (hspec : nestedSpecB km linkFuel ix sp s.env s.rs lps nps tys recs tr b ud.types.length = true)
    (hwf : NestedWF km.prof tr b ud.types.length s.rs s.env ud fams)
    (hadd : addNested km.prof tr b ud.types.length s.env = some env')
    (himg : UDeclImage km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs)
      (addCertified km.prof tr b ud.types.length s.rs fams env') s.rs lps nps tys ud)
    (hlet : ∀ et ∈ elimE s.E s.env lps nps tys recs,
      LetTyped km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs lps b et.types)
    (hπ : piEnvK km.prof tys { b, nuser := ud.types.length, tr } (addCertified km.prof tr b ud.types.length s.rs fams env') =
      some envπ)
    (hTy : Typed s.env (nestedGen km.prof tys tr b ud.types.length s.rs fams) envπ)
    (hData : nestedDataB km.prof tr b ud.types.length = true)
    (hRef : Lean4Lean.VEnv.Glued.NestedRefused km.prof tys tr b ud.types.length s.rs fams)
    (hExt : Lean4Lean.VEnv.Glued.NestedExtra km.prof tr b ud.types.length s.rs s.env)
    (hv : ((Nested.nTypeConsts b ud.types.length ++ Nested.nCtorConsts tr b ud.types.length ++
      Nested.nRecConsts km.prof tr b ud.types.length).map (·.1)).all (!isLitVB ·) = true)
    (hlit : s.E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ s.E.length ∧ nestFreeB km.prof tr b ud.types.length = true)
    (hTk : s.E.length + 1 = kL → TemplAny envπ) :
    AdmitsKT km ax base (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ
        (s.rs ++ [{ b, nuser := ud.types.length, tr }]) ∧
      Frame kL (s.E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ := by
  obtain ⟨hlev, hpin, hu, hst, hnames⟩ := nestedSpecB_sound hI hS hc hspec
  have hnE : nestedE km (coreAt base) linkFuel s.E s.env s.rs lps nps tys recs = some (ud, tr, b, fams) := by
    rw [hc, ← hI.nestedR]; exact hn
  exact nested_step hA hF hL ⟨hnE, haux, hnn, hwf, hadd, himg, hlev, hlet, hpin, hu, hst, hL.1, hnames, hπ⟩ hTy
    hData hRef hExt hv hlit hTk


theorem core_of_checks {ax : List Name} {base : VEnv} {kL : Nat} {ix : Ix} {s : LS} {sp : SpS} {k : KDecl}
    (hI : IxInv base ix s) (hS : sp.Inv s.E) (hc : coreAt base = fun _ => true) (hN : Core.NonemptyIn km.prof base)
    (hA : AdmitsKT km ax base s.E s.env s.rs) (hF : Frame kL s.E s.env)
    (hT : ∀ c ∈ declConsts k.decl, ∃ img, TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs c.2.1
      c.2.1.length [] [] c.2.2 img)
    (hspec : coreSpecB km linkFuel ix sp s.env s.rs base k = true)
    (hl0 : s.E.length < kL → declLits k.decl = []) (hTk : s.E.length + 1 = kL → TemplAny s.env) :
    AdmitsKT km ax base (s.E ++ [k]) s.env (coreRecK k.decl s.rs) ∧ Frame kL (s.E ++ [k]) s.env := by
  obtain ⟨h1, h2, h3, h4⟩ := coreSpecB_sound hI hS hc hN hT hspec
  exact core_step hA hF h1 h2 h3 h4 hl0 hTk

theorem val_checks {st : SStore} {sp : SpS} {E : List KDecl} {d : Declaration} {n : Name} {tyId valId : Nat}
    (hs : SStore.Inv st) (hS : sp.Inv E) (hty : ∀ tv, valTV d = some tv → st.tm tyId = tv.1 ∧ st.tm valId = tv.2)
    (hb : valSpecS st sp d n tyId valId = true) :
    stagesK E d = true ∧ IsLitNameG n = false ∧ isLitVB n = false :=
  valSpecS_sound hs hS hty hb

theorem admitsKT_of_sweep {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} (R : Nat → VEnv → List RBlock → Prop)
    (hkL : 0 < kL) (hbase : LitInvK base) (h0 : R 0 base [])
    (step : ∀ k, k < E.length → ∀ env rec, AdmitsKT km ax base (E.take k) env rec → Frame kL (E.take k) env →
      R k env rec → ∃ env' rec', AdmitsKT km ax base (E.take (k + 1)) env' rec' ∧ Frame kL (E.take (k + 1)) env' ∧
        R (k + 1) env' rec') :
    ∃ env rec, AdmitsKT km ax base E env rec := by
  have key : ∀ k, k ≤ E.length → ∃ env rec, AdmitsKT km ax base (E.take k) env rec ∧ Frame kL (E.take k) env ∧ R k env rec := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨base, [], AdmitsKT.base, ⟨hbase, fun _ => by simp, fun h => absurd h (by simp; omega)⟩, h0⟩
    | succ k ih =>
      intro hk
      obtain ⟨env, rec, hA, hF, hR⟩ := ih (by omega)
      exact step k (by omega) env rec hA hF hR
  obtain ⟨env, rec, hA, -, -⟩ := key E.length (Nat.le_refl _)
  exact ⟨env, rec, by simpa using hA⟩


/-! ## `kLOf`: the first entry with a literal -/

def kLOf (E : List KDecl) : Nat := E.findIdx fun k => !(declLits k.decl).isEmpty

theorem kLOf_spec (E : List KDecl) {k : Nat} (hk : k < E.length) (h : k < kLOf E) : declLits (E[k]).decl = [] := by
  have := List.not_of_lt_findIdx h
  simpa using this

end Sgcheck.U
