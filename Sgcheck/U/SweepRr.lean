module

public import Sgcheck.U.SweepTempl
public import Sgcheck.U.SpecCompose
public import Sgcheck.U.DecEids
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The sweep-to-chain relation of the fold, and the value entry -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

def IxInvR (km : Soulgem.SpecK.KMode) (base : VEnv) (ix : Ix) (E : List KDecl) (rec : List RBlock) : Prop :=
  IxInv base { ix with dq := .nil } ⟨E, reix base ix.con base, rec, []⟩

theorem IxInvR.setCon {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR km base ix E rec)
    (c : NT VConstant) : IxInvR km base { ix with con := c } E rec :=
  ⟨h.dv, h.ind, h.rc, h.dq, fun _ => rfl, h.ik⟩

theorem IxInvR.addE {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR km base ix E rec)
    (k : KDecl) : IxInvR km base (ix.addE k) (E ++ [k]) rec := by
  have h1 := IxInv.addE h k
  obtain ⟨d, recs⟩ := k
  cases d <;> exact h1

structure Rr (cfg : Cfg) (d : Dec) (E : List KDecl) (st : SwSt) (env : VEnv) (rec : List RBlock) : Prop where
  inv : SwInv cfg st env
  lit : SwLit cfg st env
  ix : IxInvR cfg.km cfg.base st.ix E rec
  sp : st.sp.Inv E
  rs : st.rs = rec
  nat : st.natIn = true → NatRec rec
  erev : st.Erev.reverse = E.filter isInductK
  src : SStore.Ext (srcOf d) st.ts.src ∧ st.ts.src.size = cfg.srcBase ∧ cfg.srcBase = (srcOf d).size
  projF : ∀ r u fns, (st.cx cfg).projs r = some (u, fns) → FormerOf rec r.getPrefix
  base : cfg.base ≤ env


/-! ## Fields the invariants do not read: the pre-step, the stage flag, the log -/

theorem SwInv.bookkeep {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (a : MetaEnv)
    (b : Std.HashMap Name Search.RecShape) (c : SpS) (d : Bool) (f : List KDecl) :
    SwInv cfg ({ st with kenv := a, shapes := b, sp := c, litOn := d, Erev := f } : SwSt) env :=
  ⟨⟨h.cx.cty, h.cx.ds, h.cx.iota, h.cx.projs, h.cx.fams, h.cx.zero, h.cx.succ, h.cx.btrue, h.cx.dbl⟩,
    h.su, h.src, h.envEq, h.le, h.dom, h.dfs, h.rul, h.eta, h.dfsKeys, h.famsOK, h.etaKeys⟩

theorem SwLit.bookkeep {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwLit cfg st env) (a : MetaEnv)
    (b : Std.HashMap Name Search.RecShape) (c : SpS) (d : Bool) (f : List KDecl) :
    SwLit cfg ({ st with kenv := a, shapes := b, sp := c, litOn := d, Erev := f } : SwSt) env :=
  ⟨h.mirror, h.ty, h.eq, h.pend, h.strTP, h.lzNone, h.dfsLit, h.chr⟩

theorem SwInv.setNat {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (hL : NatOps.LitFacts env) :
    SwInv cfg ({ st with natIn := true } : SwSt) env :=
  { h with
    cx :=
      { h.cx with
        fams := fun f hf => by
          have hf' : f ∈ NatOps.NumFam.lit :: st.fams := hf
          rcases List.mem_cons.mp hf' with rfl | hm
          · exact fun {U Γ} n => hL n
          · exact h.cx.fams f (by show f ∈ st.famL; unfold SwSt.famL; split <;> simp [hm]) } }


/-! ## What the literal row changes: the index's constants, the checker's state and the equation tables -/

structure SameIx (st st' : SwSt) : Prop where
  ix : ∃ con, st'.ix = { st.ix with con := con }
  rs : st'.rs = st.rs
  natIn : st'.natIn = st.natIn
  sp : st'.sp = st.sp
  projs : st'.projs = st.projs
  Erev : st'.Erev = st.Erev
  litOn : st'.litOn = st.litOn
  src : st'.ts.src = st.ts.src

theorem SameIx.refl (st : SwSt) : SameIx st st := ⟨⟨st.ix.con, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameIx.trans {a b c : SwSt} (h1 : SameIx a b) (h2 : SameIx b c) : SameIx a c := by
  obtain ⟨⟨c1, e1⟩, r1, n1, s1, p1, v1, o1, t1⟩ := h1
  obtain ⟨⟨c2, e2⟩, r2, n2, s2, p2, v2, o2, t2⟩ := h2
  exact ⟨⟨c2, by rw [e2, e1]⟩, r2.trans r1, n2.trans n1, s2.trans s1, p2.trans p1, v2.trans v1, o2.trans o1,
    t2.trans t1⟩

theorem litEquate_same (st : SwSt) (sl : String) : SameIx st (litEquate st sl).2 := by
  unfold litEquate
  split
  · rename_i l ts1 h1
    split
    · rename_i rr m ts2 h2
      obtain ⟨-, hs1⟩ := runTM_u h1
      obtain ⟨-, hs2⟩ := runTM_u h2
      exact ⟨⟨st.ix.con, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by show ts2.src = st.ts.src; rw [hs2, hs1]; rfl⟩
    · exact SameIx.refl st
  · exact SameIx.refl st

theorem litFold_same : ∀ (xs : List String) (b0 : Bool) (st : SwSt),
    SameIx st (xs.foldl (fun (p : Bool × SwSt) sl => let (b, s) := litEquate p.2 sl; (p.1 && b, s)) (b0, st)).2 := by
  intro xs
  induction xs with
  | nil => intro b0 st; exact SameIx.refl st
  | cons x xs ih => intro b0 st; exact (litEquate_same st x).trans (ih _ _)

theorem litRow_same (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : SameIx st (litRow cfg st e eid).2.1 := by
  unfold litRow
  simp only []
  refine SameIx.trans ?_ (litFold_same _ _ _)
  exact ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Sgcheck.U.Sweep
