module

public import Sgcheck.U.ArenaLit
public import Sgcheck.U.ArenaAxSound
public import Sgcheck.U.ArenaParSound

@[expose] public section

/-! # `realizeByteLits` keeps the decoder invariants -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK

theorem belowB_below {n : Nat} {x : SNode} (h : belowB n x = true) : x.Below n := by
  cases x <;> simp_all [belowB, SNode.Below]

theorem pushAll_grows {d0 : Dec} : ∀ (ns : List SNode) {a a' : Dec}, Grows d0 a → pushAll a ns = some a' →
    Grows d0 a'
  | [], a, a', g, h => by simp only [pushAll, Option.some.injEq] at h; exact h ▸ g
  | x :: xs, a, a', g, h => by
    unfold pushAll at h
    split at h
    · rename_i hb; exact pushAll_grows xs (g.push (belowB_below hb)) h
    · cases h

theorem EidLink.mono {ex ex' : Array Expr} {k : KDecl} {c : Array Nat} (h : EidLink ex k c)
    (le : ex.size ≤ ex'.size) (pre : ∀ {m}, m < ex.size → tmOfE ex' m = tmOfE ex m) : EidLink ex' k c := by
  obtain ⟨d, recs⟩ := k
  cases d <;> simp only [EidLink] at h ⊢
  · obtain ⟨i, h1, h2, h3⟩ := h
    exact ⟨i, h1, by omega, by rw [pre h2]; exact h3⟩
  all_goals first
    | trivial
    | (obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := h
       exact ⟨i, j, h1, by omega, by omega, by rw [pre h2]; exact h4, by rw [pre h3]; exact h5⟩)

theorem EidInv.pushOut {a : Dec} (h : EidInv a) {k : KDecl} {c : Array Nat} (hl : EidLink a.exprs k c)
    (hr : DeclRecs k) : EidInv { a with out := a.out.push k, eids := a.eids.push c } where
  sz := by simp only [Array.size_push, h.sz]
  link := by
    intro n k' c' h1 h2
    simp only [Array.getElem?_push] at h1 h2
    split at h1
    · rename_i hn
      rw [h.sz] at h2
      simp only [hn, ↓reduceIte, Option.some.injEq] at h1 h2
      exact h1 ▸ h2 ▸ hl
    · rename_i hn
      rw [h.sz] at h2
      simp only [hn, ↓reduceIte] at h2
      exact h.link h1 h2
  recs0 := by
    intro n k' h1
    simp only [Array.getElem?_push] at h1
    split at h1
    · simp only [Option.some.injEq] at h1; exact h1 ▸ hr
    · exact h.recs0 h1

/-- `a` keeps `d`'s expression table as a prefix and the decoder invariants. -/
structure LitInv (d a : Dec) : Prop where
  dec : DecInv a
  eid : EidInv a
  hdr : a.header = d.header
  le : d.exprs.size ≤ a.exprs.size
  pre : ∀ {m}, m < d.exprs.size → tmOfE a.exprs m = tmOfE d.exprs m

theorem LitInv.grows {d a a' : Dec} (h : LitInv d a) (g : Grows a a') : LitInv d a' where
  dec := g.dec
  eid := g.eid
  hdr := g.hdr.trans h.hdr
  le := Nat.le_trans h.le g.le
  pre := fun hm => (g.pre (Nat.lt_of_lt_of_le hm h.le)).trans (h.pre hm)

theorem LitInv.pushOut {d a : Dec} (h : LitInv d a) {k : KDecl} {c : Array Nat} (hl : EidLink a.exprs k c)
    (hr : DeclRecs k) : LitInv d { a with out := a.out.push k, eids := a.eids.push c } where
  dec := ⟨h.dec.sz, h.dec.node⟩
  eid := EidInv.pushOut h.eid hl hr
  hdr := h.hdr
  le := h.le
  pre := h.pre

theorem addLit_inv {d a a' : Dec} {nm : Name} (h : LitInv d a) (e : addLit a nm = some a') : LitInv d a' := by
  unfold addLit at e
  split at e
  · cases e
  · dsimp only at e
    split at e
    · cases e
    · rename_i d' hp
      split at e
      · rename_i ht
        simp only [Option.some.injEq] at e
        subst e
        have h' := h.grows (pushAll_grows _ (Grows.refl h.dec h.eid) hp)
        refine h'.pushOut ?_ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
        exact ⟨_, _, rfl, ht.1, ht.2, rfl, rfl⟩
      · cases e

theorem foldlM_option_inv {α β : Type} {P : α → Prop} {f : α → β → Option α}
    (hf : ∀ {a a'} {b}, P a → f a b = some a' → P a') :
    ∀ (l : List β) {a a' : α}, P a → l.foldlM f a = some a' → P a'
  | [], a, a', h, e => by simp only [List.foldlM, pure, Option.some.injEq] at e; exact e ▸ h
  | b :: l, a, a', h, e => by
    simp only [List.foldlM] at e
    cases hb : f a b with
    | none => rw [hb] at e; cases e
    | some s => rw [hb] at e; exact foldlM_option_inv hf l (hf h hb) e

theorem litStep_inv {d : Dec} (hE : EidInv d) {acc acc' : Dec × NameSet} {n : Nat} (h : LitInv d acc.1)
    (e : litStep d acc n = some acc') : LitInv d acc'.1 := by
  unfold litStep at e
  split at e
  · rename_i k c hk hc
    dsimp only at e
    cases hf : (litsOf d.exprs c acc.2).foldlM addLit acc.1 with
    | none => rw [hf] at e; cases e
    | some a =>
      rw [hf] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      have ha := foldlM_option_inv (P := LitInv d) (fun h e => addLit_inv h e) _ h hf
      exact ha.pushOut (EidLink.mono (hE.link hk hc) ha.le ha.pre) (hE.recs0 hk)
  · cases e

theorem realizeByteLits_inv {d d' : Dec} (hI : DecInv d) (hE : EidInv d) (h : realizeByteLits d = .ok d') :
    DecInv d' ∧ EidInv d' ∧ d'.header = d.header := by
  unfold realizeByteLits at h
  split at h
  · have h0 : LitInv d ({ d with out := #[], eids := #[] }, ({} : NameSet)).1 :=
      ⟨⟨hI.sz, hI.node⟩, ⟨rfl, fun h => by simp at h, fun h => by simp at h⟩, rfl, Nat.le_refl _, fun _ => rfl⟩
    cases hf : (List.range d.out.size).foldlM (litStep d) ({ d with out := #[], eids := #[] }, {}) with
    | none => simp only [hf] at h; cases h
    | some r =>
      simp only [hf, Except.ok.injEq] at h
      subst h
      have hr := foldlM_option_inv (P := fun acc => LitInv d acc.1) (fun h e => litStep_inv hE h e) _ h0 hf
      exact ⟨hr.dec, hr.eid, hr.hdr⟩
  · cases h; exact ⟨hI, hE, rfl⟩

section
open Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested
  Soulgem.SpecK.NatOps Soulgem.BlockSem ConLeche Sgcheck
universe u

theorem arena_outcome_consistentL (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {ls : List ByteArray}
    {d0 d : Dec}
    {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d0) (hdl : realizeByteLits d0 = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog (realizeAxioms d)) (st0.freeSrc mask))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount true decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT cfg.km axs (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK cfg.km (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv cfg.km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) := by
  have h := realizeByteLits_inv (decodeLines_inv DecInv.empty hd) (decodeLines_eid EidInv.empty hd) hdl
  exact arena_outcome_consistentI capOf h.1 h.2.1 hinit haxs mask hall hcode

#print axioms arena_outcome_consistentL

end

end Sgcheck.U.Sweep
