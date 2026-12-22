module

public import Sgcheck.U.ArenaAx
public import Sgcheck.U.SweepC3
import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

/-! # `sgarena`'s accept over the realized log (`realizeAxioms`) -/

namespace Sgcheck.U.Sweep

universe u
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockSem
  Soulgem.BlockModel Soulgem.Nested ConLeche Sgcheck

/-- Entry `k'` of the realized log against entry `k` of the decoded one. -/
def RealizedOf (k k' : KDecl) : Prop :=
  k' = k ∨ ∃ v w, k.decl = .axiomDecl v ∧ v.isUnsafe = false ∧ k' = axOpaque v w

/-- `d'` extends `d`'s expression tables and keeps its declarations. -/
structure Grows (d d' : Dec) : Prop where
  out : d'.out = d.out
  eids : d'.eids = d.eids
  hdr : d'.header = d.header
  dec : DecInv d'
  eid : EidInv d'
  le : d.exprs.size ≤ d'.exprs.size
  pre : ∀ {m}, m < d.exprs.size → tmOfE d'.exprs m = tmOfE d.exprs m

theorem Grows.refl {d : Dec} (hI : DecInv d) (hE : EidInv d) : Grows d d :=
  ⟨rfl, rfl, rfl, hI, hE, Nat.le_refl _, fun _ => rfl⟩

theorem Grows.push {d d' : Dec} {x : SNode} (g : Grows d d') (hb : x.Below d'.exprs.size) :
    Grows d (pushNode d' x).1 where
  out := g.out
  eids := g.eids
  hdr := g.hdr
  dec := DecInv.push g.dec hb rfl
  eid := EidInv.pushE g.eid _ _
  le := by simp only [pushNode, Array.size_push]; have := g.le; omega
  pre := fun hm => by
    simp only [pushNode]; rw [tmOfE_push (Nat.lt_of_lt_of_le hm g.le)]; exact g.pre hm

theorem pushNode_size (d : Dec) (x : SNode) : (pushNode d x).1.exprs.size = d.exprs.size + 1 := by
  simp only [pushNode, Array.size_push]

theorem witnessAt_grows {d : Dec} (hI : DecInv d) (hE : EidInv d) :
    ∀ {n i : Nat} {d' : Dec} {j : Nat}, witnessAt d n i = some (d', j) → Grows d d' ∧ j < d'.exprs.size
  | 0, _, _, _, h => by simp [witnessAt] at h
  | n + 1, i, d', j, h => by
    unfold witnessAt at h
    split at h
    · rename_i x t b bi hx
      cases hw : witnessAt d n b with
      | none => rw [hw] at h; cases h
      | some p =>
        obtain ⟨d1, w⟩ := p
        rw [hw] at h
        simp only [Option.map_some] at h
        cases h
        obtain ⟨g, hwl⟩ := witnessAt_grows hI hE hw
        have hi : i < d.exprs.size := by
          rw [← hI.sz]; exact KTab.lt_size_of_getElem? hx
        obtain ⟨hb, -⟩ := hI.node hx
        have hbt : t < d1.exprs.size := Nat.lt_of_lt_of_le (Nat.lt_trans hb.1 hi) g.le
        refine ⟨g.push ⟨hbt, hwl⟩, ?_⟩
        simp only [Array.size_push]; omega
    · cases h
      exact ⟨(Grows.refl hI hE).push trivial, by simp only [Array.size_push]; omega⟩
    · cases h
      have g1 := (Grows.refl hI hE).push (x := .sort .zero) trivial
      have g2 := g1.push (x := .bvar 0) trivial
      refine ⟨g2.push ⟨?_, ?_⟩, ?_⟩ <;> simp only [pushNode, Array.size_push] <;> omega
    · cases h

/-- What `realizeAt` keeps from the decoded log `d0`. -/
structure AxInv (d0 d : Dec) : Prop where
  dec : DecInv d
  eid : EidInv d
  size : d.out.size = d0.out.size
  hdr : d.header = d0.header
  rel : ∀ {n : Nat} {k k' : KDecl}, d0.out[n]? = some k → d.out[n]? = some k' → RealizedOf k k'

theorem AxInv.refl {d : Dec} (hI : DecInv d) (hE : EidInv d) : AxInv d d :=
  ⟨hI, hE, rfl, rfl, fun h1 h2 => .inl (Option.some.inj (h2.symm.trans h1))⟩

theorem realizeAt_inv {d0 d : Dec} (h : AxInv d0 d) (n : Nat) : AxInv d0 (realizeAt d n) := by
  unfold realizeAt
  split
  · rename_i k c hk hc
    split
    · rename_i v i hkd hci
      split
      · exact h
      · rename_i hcond
        split
        · rename_i d' j hw
          obtain ⟨g, hj⟩ := witnessAt_grows h.dec h.eid hw
          have hlink := h.eid.link hk hc
          rw [EidLink, hkd] at hlink
          obtain ⟨i', hc', hi', hty⟩ := hlink
          have hii : i' = i := by rw [hc'] at hci; simpa using hci
          subst hii
          have hn : n < d'.out.size := by
            rw [g.out]; exact (Array.getElem?_eq_some_iff.1 hk).1
          have hune : v.isUnsafe = false := by
            simp only [Bool.or_eq_true, not_or] at hcond; simpa using hcond.1.2
          refine ⟨⟨g.dec.1, g.dec.2⟩, ⟨?_, fun {m k1 c1} h1 h2 => ?_, fun {m k1} h1 => ?_⟩, ?_, g.hdr.trans h.hdr,
            fun {m k1 k1'} h1 h2 => ?_⟩
          · simp only [Array.size_set!, g.out, g.eids, h.eid.sz]
          · have hne : n < d'.eids.size := by rw [g.eids, h.eid.sz, ← g.out]; exact hn
            simp only [Array.set!_eq_setIfInBounds] at h1 h2
            by_cases hm : n = m
            · subst hm
              rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h1
              rw [Array.getElem?_setIfInBounds_self_of_lt hne] at h2
              cases h1; cases h2
              exact ⟨i', j, rfl, Nat.lt_of_lt_of_le hi' g.le, hj, by rw [g.pre hi']; exact hty, rfl⟩
            · rw [Array.getElem?_setIfInBounds_ne hm] at h1 h2
              exact g.eid.link h1 h2
          · simp only [Array.set!_eq_setIfInBounds] at h1
            by_cases hm : n = m
            · subst hm; rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h1; cases h1
              exact ⟨fun _ h => (by simp [axOpaque] at h), fun _ h => (by simp [axOpaque] at h), fun _ _ => rfl⟩
            · rw [Array.getElem?_setIfInBounds_ne hm] at h1; exact g.eid.recs0 h1
          · simp only [Array.size_set!, g.out, h.size]
          · simp only [Array.set!_eq_setIfInBounds] at h2
            by_cases hm : n = m
            · subst hm
              rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h2
              cases h2
              rcases h.rel h1 hk with rfl | ⟨v', w', hd', -, rfl⟩
              · exact .inr ⟨v, _, hkd, hune, rfl⟩
              · simp [axOpaque] at hkd
            · rw [Array.getElem?_setIfInBounds_ne hm, g.out] at h2
              exact h.rel h1 h2
        · split
          · exact h
          · have hlink := h.eid.link hk hc
            rw [EidLink, hkd] at hlink
            obtain ⟨i', hc', hi', hty⟩ := hlink
            have hii : i' = i := by rw [hc'] at hci; simpa using hci
            subst hii
            have hn : n < d.out.size := (Array.getElem?_eq_some_iff.1 hk).1
            have hune : v.isUnsafe = false := by
              simp only [Bool.or_eq_true, not_or] at hcond; simpa using hcond.1.2
            refine ⟨⟨h.dec.1, h.dec.2⟩, ⟨?_, fun {m k1 c1} h1 h2 => ?_, fun {m k1} h1 => ?_⟩, ?_, h.hdr,
              fun {m k1 k1'} h1 h2 => ?_⟩
            · simp only [Array.size_set!, h.eid.sz]
            · have hne : n < d.eids.size := by rw [h.eid.sz]; exact hn
              simp only [Array.set!_eq_setIfInBounds] at h1 h2
              by_cases hm : n = m
              · subst hm
                rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h1
                rw [Array.getElem?_setIfInBounds_self_of_lt hne] at h2
                cases h1; cases h2
                exact ⟨i', i', rfl, hi', hi', hty, rfl⟩
              · rw [Array.getElem?_setIfInBounds_ne hm] at h1 h2
                exact h.eid.link h1 h2
            · simp only [Array.set!_eq_setIfInBounds] at h1
              by_cases hm : n = m
              · subst hm; rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h1; cases h1
                exact ⟨fun _ h => (by simp [axOpaque] at h), fun _ h => (by simp [axOpaque] at h), fun _ _ => rfl⟩
              · rw [Array.getElem?_setIfInBounds_ne hm] at h1; exact h.eid.recs0 h1
            · simp only [Array.size_set!, h.size]
            · simp only [Array.set!_eq_setIfInBounds] at h2
              by_cases hm : n = m
              · subst hm
                rw [Array.getElem?_setIfInBounds_self_of_lt hn] at h2
                cases h2
                rcases h.rel h1 hk with rfl | ⟨v', w', hd', -, rfl⟩
                · exact .inr ⟨v, _, hkd, hune, rfl⟩
                · simp [axOpaque] at hkd
              · rw [Array.getElem?_setIfInBounds_ne hm] at h2
                exact h.rel h1 h2
    · exact h
  · exact h

theorem realizeAxioms_inv {d : Dec} (hI : DecInv d) (hE : EidInv d) : AxInv d (realizeAxioms d) := by
  unfold realizeAxioms
  suffices ∀ (l : List Nat) (acc : Dec), AxInv d acc → AxInv d (l.foldl realizeAt acc) from
    this _ d (AxInv.refl hI hE)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons n l ih => intro acc h; exact ih _ (realizeAt_inv h n)

theorem isCandidate_spec {d : Dec} {n : Nat} (h : isCandidate d n = true) :
    ∃ k v, d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.isUnsafe = false := by
  unfold isCandidate at h
  cases hk : d.out[n]? with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    obtain ⟨kd, kr⟩ := k
    cases kd <;> simp only at h <;> try cases h
    rename_i v
    refine ⟨_, v, rfl, rfl, ?_⟩
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    exact h.2

theorem assumed_of_log {d0 d : Dec} (h : AxInv d0 d) {x : Name} (hx : x ∈ assumedNames d (axCandidates d0)) :
    ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d0.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false := by
  obtain ⟨n, hn, hf⟩ := List.mem_filterMap.1 hx
  obtain ⟨k, v, hk, hkd, hu⟩ := isCandidate_spec (List.mem_filter.1 hn).2
  refine ⟨n, k, v, hk, hkd, ?_, hu⟩
  have hsz : n < d.out.size := by rw [h.size]; exact (Array.getElem?_eq_some_iff.1 hk).1
  rcases h.rel hk (Array.getElem?_eq_getElem hsz) with he | ⟨v2, w, hd2, -, he⟩
  · rw [Array.getElem?_eq_getElem hsz, he] at hf
    obtain ⟨kd, kr⟩ := k
    simp only at hkd
    subst hkd
    cases d.eids[n]? <;> simp at hf
  · rw [hkd] at hd2
    cases hd2
    rw [Array.getElem?_eq_getElem hsz, he] at hf
    cases hc : d.eids[n]? <;> simp [hc, axOpaque] at hf
    exact hf.2

theorem arena_outcome_consistent {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount
      (foldRows cfg (claimLog (realizeAxioms d)) st0).1 decline? reject?).code = 0) :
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
  obtain ⟨hh, hlim, hcnt, hacc, -⟩ := mkSweepOutcome_code_zero hcode
  rw [runLog_eq_claimLog] at hcnt
  have hR := realizeAxioms_inv (decodeLines_inv DecInv.empty hd) (decodeLines_eid EidInv.empty hd)
  obtain ⟨env, rec, hA⟩ :=
    usweep_sound_pi (Walk.piInjK_of_walk Walk.owed) hinit hR.eid hR.dec hacc
  rw [claimLog_fst hR.eid.sz, initSt_base hinit, initSt_axs hinit] at hA
  refine ⟨hR.hdr ▸ hh, hlim, hcnt, hR.size, hR.rel, fun x hx => assumed_of_log hR (haxs ▸ hx), env, rec,
    hA,
    fun h0 => ?_⟩
  subst h0
  have hK := hA.toAdmitsK
  exact ⟨hK, fun V _ => ⟨specK_modelK V _ hK, fun U => specK_consistentK V _ hK U⟩⟩

#print axioms arena_outcome_consistent

end Sgcheck.U.Sweep
