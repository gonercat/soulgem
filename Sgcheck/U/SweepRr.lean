import Sgcheck.U.SweepTempl
import Sgcheck.U.SpecCompose
import Sgcheck.U.DecEids

/-! # The sweep-to-chain relation of the fold, and the value entry

`Rr` is what the fold carries between entries: the sweep's state against the chain's environment, the index and Spec
state against the log prefix, the source store against the decoder's. The entry lemmas take one passing entry from
`Rr` at the prefix to `AdmitsKT`, `Frame` and `Rr` at the prefix plus the entry. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

/-- The index against the log prefix (the environment is the index's own, `reix`). -/
def IxInvR (base : VEnv) (ix : Ix) (E : List KDecl) (rec : List RBlock) : Prop :=
  IxInv base { ix with dq := .nil } ⟨E, reix base ix.con base, rec, []⟩

theorem IxInvR.setCon {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR base ix E rec)
    (c : NT VConstant) : IxInvR base { ix with con := c } E rec :=
  ⟨h.dv, h.ind, h.rc, h.dq, fun _ => rfl, h.ik⟩

theorem IxInvR.addE {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR base ix E rec)
    (k : KDecl) : IxInvR base (ix.addE k) (E ++ [k]) rec := by
  have h1 := IxInv.addE h k
  obtain ⟨d, recs⟩ := k
  cases d <;> exact h1

/-- The fold's relation after a prefix `E` of the log, in the chain environment `env` with records `rec`. -/
structure Rr (cfg : Cfg) (d : Dec) (E : List KDecl) (st : SwSt) (env : VEnv) (rec : List RBlock) : Prop where
  inv : SwInv cfg st env
  lit : SwLit cfg st env
  ix : IxInvR cfg.base st.ix E rec
  sp : st.sp.Inv E
  rs : st.rs = rec
  nat : st.natIn = true → NatRec rec
  erev : st.Erev.reverse = E
  src : SStore.Ext (srcOf d) st.ts.src ∧ st.ts.src.size = cfg.srcBase ∧ cfg.srcBase = (srcOf d).size
  /-- every projection template's former is a plain former of the walk (`ProjInj` is derived from `FormerInjK`) -/
  projF : ∀ r u fns, (st.cx cfg).projs r = some (u, fns) → FormerOf rec r.getPrefix
  /-- the chain environment holds the base (every row's typing reads it) -/
  base : cfg.base ≤ env


/-! ## Fields the invariants do not read: the pre-step, the stage flag, the log -/

theorem SwInv.bookkeep {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (a : Search.KEnv)
    (b : Std.HashMap Name Search.RecShape) (c : SpS) (d : Bool) (f : List KDecl) :
    SwInv cfg ({ st with kenv := a, shapes := b, sp := c, litOn := d, Erev := f } : SwSt) env :=
  ⟨⟨h.cx.cty, h.cx.ds, h.cx.iota, h.cx.projs, h.cx.fams, h.cx.zero, h.cx.succ, h.cx.btrue, h.cx.dbl⟩,
    h.su, h.src, h.envEq, h.le, h.dom, h.dfs, h.rul, h.eta, h.dfsKeys, h.famsOK, h.etaKeys⟩

theorem SwLit.bookkeep {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwLit cfg st env) (a : Search.KEnv)
    (b : Std.HashMap Name Search.RecShape) (c : SpS) (d : Bool) (f : List KDecl) :
    SwLit cfg ({ st with kenv := a, shapes := b, sp := c, litOn := d, Erev := f } : SwSt) env :=
  ⟨h.mirror, h.ty, h.eq, h.pend, h.strTP, h.lzNone, h.dfsLit⟩

/-- `natIn` joins the family list with `lit`, whose facts are the literal facts of the chain environment
(`NatIn env`, from `NatRec` of the records: the caller supplies them). -/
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

/-- The fields a literal row leaves alone. -/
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
    · rename_i rr ts2 h2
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
