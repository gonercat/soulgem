module

public import Sgcheck.U.SweepFinal
import all Init.Control.State
import all Init.Data.Array.Basic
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
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The claim: a log the sweep accepts is admitted -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

theorem entryRow_stop {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat} (hcore : coreLikeB cfg.base e.decl = false)
    (hvp : valParts e eid = none) (hne : ∀ lps nps tys, e.decl ≠ .inductDecl lps nps tys false) :
    (entryRow cfg st e eid).1 = false := by
  unfold entryRow
  simp only [hcore, hvp]
  rcases hd : e.decl with a | a | a | a | a | a | ⟨lps, nps, tys, u⟩
  all_goals first
    | (cases u; exact absurd hd (hne _ _ _); simp)
    | simp

/-- The kinds of entry the row function dispatches on (`entryRow`). -/
def CoreP (cfg : Cfg) : SwSt → KDecl → Array Nat → Prop := fun _ e _ => coreLikeB cfg.base e.decl = true
def PlainP (cfg : Cfg) : SwSt → KDecl → Array Nat → Prop := fun st e eid =>
  coreLikeB cfg.base e.decl = false ∧ valParts e eid = none ∧
    ∃ lps nps tys, e.decl = .inductDecl lps nps tys false ∧ notNestedP st.ix.np nps tys = true
def NestedP (cfg : Cfg) : SwSt → KDecl → Array Nat → Prop := fun st e eid =>
  coreLikeB cfg.base e.decl = false ∧ valParts e eid = none ∧
    ∃ lps nps tys, e.decl = .inductDecl lps nps tys false ∧ notNestedP st.ix.np nps tys = false

theorem entryLemma_of_kinds {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK cfg.km) (hbase : cfg.base = Core.coreEnvK cfg.km.prof)
    (hc : EntryLemmaP cfg d kL (CoreP cfg)) (hp : EntryLemmaP cfg d kL (PlainP cfg))
    (hn : EntryLemmaP cfg d kL (NestedP cfg)) : EntryLemma cfg d kL := by
  intro E rec st env e eid _ hrecs hR hA hF hon hk0 hk1 hEid hrow
  by_cases hcore : coreLikeB cfg.base e.decl = true
  · exact hc E rec st env e eid hcore hrecs hR hA hF hon hk0 hk1 hEid hrow
  · have hcore' : coreLikeB cfg.base e.decl = false := by simpa using hcore
    cases hvp : valParts e eid with
    | some p =>
      obtain ⟨nm, lps, tyS, valS⟩ := p
      obtain ⟨ty, val, hv, -, -⟩ := valParts_tv hvp
      exact entryLemma_value hP hbase hcore' hvp (hrecs (by simp [hv])) hR hA hF hon hk0 hk1 hEid hrow
    | none =>
      by_cases hind : ∃ lps nps tys, e.decl = .inductDecl lps nps tys false
      · obtain ⟨lps, nps, tys, hd⟩ := hind
        cases hnn : notNestedP st.ix.np nps tys
        · exact hn E rec st env e eid ⟨hcore', hvp, lps, nps, tys, hd, hnn⟩ hrecs hR hA hF hon hk0 hk1 hEid hrow
        · exact hp E rec st env e eid ⟨hcore', hvp, lps, nps, tys, hd, hnn⟩ hrecs hR hA hF hon hk0 hk1 hEid hrow
      · exfalso
        have := entryRow_stop (st := st) (eid := eid) hcore' hvp (fun lps nps tys h => hind ⟨lps, nps, tys, h⟩)
        rw [this] at hrow; cases hrow

/-! ## The log and its first literal-bearing entry -/

def claimLog (d : Dec) : List (KDecl × Array Nat) :=
  (d.out.toList.zip d.eids.toList).filter fun p => keptEntry p.1

theorem claimLog_idx {d : Dec} {k : Nat} {x : KDecl × Array Nat} (h : (claimLog d)[k]? = some x) :
    ∃ n : Nat, d.out[n]? = some x.1 ∧ d.eids[n]? = some x.2 := by
  have hm : x ∈ claimLog d := List.mem_iff_getElem?.2 ⟨k, h⟩
  unfold claimLog at hm
  have hz : x ∈ d.out.toList.zip d.eids.toList := (List.mem_filter.1 hm).1
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hz
  rw [List.getElem?_zip_eq_some] at hn
  exact ⟨n, by simpa using hn.1, by simpa using hn.2⟩

/-- The index of the first entry with a string literal, or one past the log's end. -/
def kLg (E : List KDecl) : Nat :=
  if E.any (fun k => !(declLits k.decl).isEmpty) then E.findIdx (fun k => !(declLits k.decl).isEmpty) else E.length + 1

theorem kLg_spec (log : List (KDecl × Array Nat)) :
    (∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k < kLg (log.map Prod.fst) → declLits x.1.decl = []) ∧
    (∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k = kLg (log.map Prod.fst) → declLits x.1.decl ≠ []) ∧
    log.length ≠ kLg (log.map Prod.fst) := by
  have hget : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x →
      ∃ h : k < (log.map Prod.fst).length, (log.map Prod.fst)[k] = x.1 := by
    intro k x hx
    have hk : k < log.length := (List.getElem?_eq_some_iff.1 hx).1
    refine ⟨by simpa using hk, ?_⟩
    have := List.getElem?_eq_getElem (l := log.map Prod.fst) (by simpa using hk)
    have h2 : (log.map Prod.fst)[k]? = some x.1 := by simp [hx]
    rw [this] at h2; exact Option.some.inj h2
  unfold kLg
  by_cases hany : (log.map Prod.fst).any (fun k => !(declLits k.decl).isEmpty) = true
  · rw [ite_eq_left hany]
    obtain ⟨y, hy, hpy⟩ := List.any_eq_true.1 hany
    have hlt := List.findIdx_lt_length_of_exists (p := fun k : KDecl => !(declLits k.decl).isEmpty) ⟨y, hy, hpy⟩
    refine ⟨fun k x hx hk => ?_, fun k x hx hk => ?_, Nat.ne_of_gt (by rw [List.length_map] at hlt; exact hlt)⟩
    · obtain ⟨hl, he⟩ := hget k x hx
      have := List.not_of_lt_findIdx (p := fun k : KDecl => !(declLits k.decl).isEmpty) (xs := log.map Prod.fst) hk
      rw [he] at this
      simpa using this
    · obtain ⟨hl, he⟩ := hget k x hx
      have := List.findIdx_getElem (p := fun k : KDecl => !(declLits k.decl).isEmpty) (xs := log.map Prod.fst) (w := hlt)
      subst hk
      simp only [he] at this
      simpa using this
  · rw [ite_eq_right hany]
    refine ⟨fun k x hx _ => ?_, fun k x hx hk => ?_, by simp⟩
    · obtain ⟨hl, he⟩ := hget k x hx
      have : ¬ (log.map Prod.fst).any (fun k => !(declLits k.decl).isEmpty) = true := hany
      simp only [List.any_eq_true, not_exists, not_and] at this
      have h2 := this x.1 (by rw [← he]; exact List.getElem_mem hl)
      simpa using h2
    · obtain ⟨hl, he⟩ := hget k x hx
      simp at hl; omega

theorem initSt_base {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    {axs : List Name} (h : initSt d cap memoR zI axs = .ok (cfg, st0)) : cfg.base = Core.coreEnvK cfg.km.prof := by
  unfold initSt at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

theorem initSt_axs {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    {axs : List Name} (h : initSt d cap memoR zI axs = .ok (cfg, st0)) : cfg.axs = axs := by
  unfold initSt at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

theorem foldRows_pass (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt)
    (h : (foldRows cfg log st0).1 = true) : AllPassE cfg log st0 := by
  have := (foldRows_take cfg log st0 log.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  intro k x hx
  exact this h k x (List.getElem?_eq_some_iff.1 hx).1 hx

theorem usweep_sound {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK cfg.km) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (hRr0 : Rr cfg d [] st0 cfg.base []) (hon0 : st0.litOn = false)
    (hrecs : ∀ (k : Nat) (x : KDecl × Array Nat), (claimLog d)[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [])
    (hcoreE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (CoreP cfg))
    (hplainE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (PlainP cfg))
    (hnestedE : EntryLemmaP cfg d (kLg ((claimLog d).map Prod.fst)) (NestedP cfg))
    (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec := by
  have hbase := initSt_base hinit
  obtain ⟨hk0, hk1, hkn⟩ := kLg_spec (claimLog d)
  refine fold_admits (d := d) (kL := kLg ((claimLog d).map Prod.fst)) hbase ?_ hRr0 (by simp [hon0]) hk0 hk1
    (fun k x hx S hS => eidFacts hE hI (claimLog_idx hx) S hS) hrecs hkn
    (entryLemma_of_kinds hP hbase hcoreE hplainE hnestedE) (foldRows_pass cfg _ st0 hacc)
  rw [hbase, ← Core.coreEnvOfK_all]; exact litInvK_coreEnvOfK _ _

end Sgcheck.U.Sweep
