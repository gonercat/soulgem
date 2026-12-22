module

public import Sgcheck.U.ArenaPar
import all Init.Control.State
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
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
import all Init.Data.String.Iterate
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Parser
import all Lean.Data.Json.Printer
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
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String

@[expose] public section

/-! # The chunked sweep's operational lemmas: row states, chunk and refold specs, value caps -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps Soulgem.BlockSem ConLeche Sgcheck

namespace Sgcheck.U.Sweep

theorem thmRowV_fst (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : (thmRowV cfg capV st e spP nm lps tyS valS).1 =
      ((valueRowOkV cfg capV st e spP nm lps tyS valS).1 && (thmRowS cfg st e spP nm lps tyS valS).1) := by
  unfold thmRowV okThen
  rfl

theorem thmRowV_snd (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : (thmRowV cfg capV st e spP nm lps tyS valS).2.1 = (thmRowS cfg st e spP nm lps tyS valS).2.1 := by
  unfold thmRowV okThen
  rfl

theorem valueRowV_snd (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) :
    (valueRowV capV cfg st e spP nm lps tyS valS).2.1 = (valueRowS cfg st e spP nm lps tyS valS).2.1 := by
  unfold valueRowV valueRowS
  dsimp only
  split
  · unfold okThen; rfl
  · split
    · exact thmRowV_snd ..
    · rfl
  · rfl

theorem entryRowWith_valueRow (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    entryRowWith valueRow cfg st e eid = entryRow cfg st e eid := rfl

theorem entryRowWith_congr {vr vr' : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : ∀ st spP nm lps tyS valS, vr cfg st e spP nm lps tyS valS = vr' cfg st e spP nm lps tyS valS) :
    entryRowWith vr cfg st e eid = entryRowWith vr' cfg st e eid := by
  unfold entryRowWith
  simp only [h]

theorem entryRowWith_snd {vr vr' : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : ∀ st spP nm lps tyS valS, (vr cfg st e spP nm lps tyS valS).2.1 = (vr' cfg st e spP nm lps tyS valS).2.1) :
    (entryRowWith vr cfg st e eid).2.1 = (entryRowWith vr' cfg st e eid).2.1 := by
  unfold entryRowWith
  simp only []
  generalize templRow (preRow st e) e eid = t
  obtain ⟨okT, st2, trT⟩ := t
  simp only []
  split
  · rfl
  · generalize natRow st2 = n
    obtain ⟨st3, trN⟩ := n
    simp only []
    generalize litRow cfg st3 e eid = l
    obtain ⟨okL, st4, trL⟩ := l
    simp only []
    split
    · rename_i nm lps tyS valS _
      have := h st4 st.sp nm lps tyS valS
      generalize vr cfg st4 e st.sp nm lps tyS valS = a at this ⊢
      generalize vr' cfg st4 e st.sp nm lps tyS valS = b at this ⊢
      obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      exact this
    · rfl

theorem entryRowS_snd (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    (entryRowS cfg st e eid).2.1 = (entryRowT cfg st e eid).2.1 :=
  entryRowWith_snd fun st spP nm lps tyS valS => (valueRowV_snd cfg cfg.cap st e spP nm lps tyS valS).symm

theorem tcxV_withCap (st : SwSt) (cfg : Cfg) (lps : List Name) : (st.tcxV cfg lps).withCap cfg.cap = st.tcxV cfg lps :=
  rfl

theorem entryRowT_eq_V : entryRowT = entryRowV (fun c _ _ _ => c.cap) := by
  funext cfg st e eid
  unfold entryRowT entryRowV
  exact entryRowWith_congr fun st spP nm lps tyS valS => by rw [valueRowT]

theorem entryRowV_snd (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (st : SwSt) (e : KDecl)
    (eid : Array Nat) : (entryRowV capOf cfg st e eid).2.1 = (entryRowS cfg st e eid).2.1 :=
  entryRowWith_snd fun st spP nm lps tyS valS => valueRowV_snd cfg (capOf cfg _ e eid) st e spP nm lps tyS valS

abbrev RowFn := Cfg → SwSt → KDecl → Array Nat → Bool × SwSt × Tr

def stAtR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Nat → SwSt
  | 0 => st0
  | k + 1 => match log[k]? with
    | some x => (R cfg (stAtR R cfg log st0 k) x.1 x.2).2.1
    | none => stAtR R cfg log st0 k

def AllPassR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Prop :=
  ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (R cfg (stAtR R cfg log st0 k) x.1 x.2).1 = true

def foldRowsR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st : SwSt) : Bool × SwSt :=
  log.foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st)

theorem foldRowsR_take (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : ∀ k, k ≤ log.length →
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).2 =
      stAtR R cfg log st0 k) ∧
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).1 = true →
      ∀ j (x : KDecl × Array Nat), j < k → log[j]? = some x → (R cfg (stAtR R cfg log st0 j) x.1 x.2).1 = true) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ j x hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
    have ht : log.take (k + 1) = log.take k ++ [x] := by
      rw [List.take_add_one, hx]; rfl
    rw [ht, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun hall j y hj hy => ?_⟩
    · simp only [stAtR, hx, ih1]
    · simp only [Bool.and_eq_true] at hall
      by_cases hjk : j < k
      · exact ih2 hall.1 j y hjk hy
      · have : j = k := by omega
        subst this
        rw [hx] at hy; cases hy
        rw [← ih1]; exact hall.2

theorem foldRowsR_pass (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt)
    (h : (foldRowsR R cfg log st0).1 = true) : AllPassR R cfg log st0 := by
  have := (foldRowsR_take R cfg log st0 log.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  intro k x hx
  exact this h k x (List.getElem?_eq_some_iff.1 hx).1 hx

theorem stAtR_V (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (log : List (KDecl × Array Nat))
    (st0 : SwSt) (k : Nat) : stAtR (entryRowV capOf) cfg log st0 k = stAtR entryRowT cfg log st0 k := by
  induction k with
  | zero => simp only [stAtR]
  | succ k ih =>
    cases hx : log[k]? with
    | none => simp only [stAtR, hx, ih]
    | some x => simp only [stAtR, hx, ih, entryRowV_snd, entryRowS_snd]

/-! ## The chunked run computes `entryRowT`'s fold -/

theorem spine_stAtR (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : ∀ k, k ≤ log.length →
    (log.take k).foldl (fun st x => (entryRowS cfg st x.1 x.2).2.1) st0 = stAtR entryRowT cfg log st0 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_add_one, hx, List.foldl_append, ih (by omega)]
    simp only [Option.toList, List.foldl_cons, List.foldl_nil, stAtR, hx, entryRowS_snd]

theorem chunkRows_spec (cfg : Cfg) (xs : Array (KDecl × Array Nat)) (st0 : SwSt) : ∀ n k (out : Array RowOut),
    k + n ≤ xs.size →
    (chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out).size = out.size + n ∧
    (∀ i, i < out.size → (chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out)[i]? = out[i]?) ∧
    ∀ i x, i < n → xs.toList[k + i]? = some x →
      ((chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out)[out.size + i]?).map (·.ok) =
        some (entryRowT cfg (stAtR entryRowT cfg xs.toList st0 (k + i)) x.1 x.2).1 := by
  intro n
  induction n with
  | zero => intro k out _; exact ⟨rfl, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro k out hk
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨xs[k], Array.getElem?_eq_getElem (by omega)⟩
    have hxl : xs.toList[k]? = some x := by simpa using hx
    obtain ⟨e, eid⟩ := x
    have hst : (entryRowT cfg (stAtR entryRowT cfg xs.toList st0 k) e eid).2.1 = stAtR entryRowT cfg xs.toList st0 (k + 1) := by
      simp only [stAtR, hxl]
    unfold chunkRows
    rw [hx]
    simp only []
    rcases hr : entryRowT cfg (stAtR entryRowT cfg xs.toList st0 k) e eid with ⟨ok, st', tr⟩
    rw [hr] at hst
    dsimp only at hst ⊢
    subst hst
    obtain ⟨h1, h2, h3⟩ := ih (k + 1) (out.push { ok, tr, src? := if ok then none else some (stAtR entryRowT cfg xs.toList st0 (k + 1)).ts.src })
      (by omega)
    refine ⟨by rw [h1, Array.size_push]; omega, fun i hi => ?_, fun i y hi hy => ?_⟩
    · rw [h2 i (by rw [Array.size_push]; omega), Array.getElem?_push]
      simp [Nat.ne_of_lt hi]
    · cases i with
      | zero =>
        rw [Nat.add_zero] at hy; rw [hxl] at hy; cases hy
        simp only [Nat.add_zero]
        rw [h2 out.size (by rw [Array.size_push]; omega), Array.getElem?_push_size, hr]
        rfl
      | succ i =>
        have := h3 i y (by omega) (by rw [show k + 1 + i = k + (i + 1) by omega]; exact hy)
        rw [Array.size_push, show out.size + 1 + i = out.size + (i + 1) by omega,
          show k + 1 + i = k + (i + 1) by omega] at this
        exact this

/-! ## Suspend and recheck: stopped chunks, refolded states, rows at a second value cap -/

theorem refold_spec (cfg : Cfg) (xs : Array (KDecl × Array Nat)) (st0 : SwSt) : ∀ n k, k + n ≤ xs.size →
    refold cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) = stAtR entryRowT cfg xs.toList st0 (k + n) := by
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨xs[k], Array.getElem?_eq_getElem (by omega)⟩
    have hxl : xs.toList[k]? = some x := by simpa using hx
    obtain ⟨e, eid⟩ := x
    have hst : (entryRowS cfg (stAtR entryRowT cfg xs.toList st0 k) e eid).2.1 =
        stAtR entryRowT cfg xs.toList st0 (k + 1) := by
      rw [entryRowS_snd]; simp only [stAtR, hxl]
    unfold refold
    rw [hx]
    simp only []
    rw [hst, ih (k + 1) (by omega), show k + 1 + n = k + (n + 1) by omega]

theorem chunkRowsSus_eq (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt) (out : Array RowOut),
    ((chunkRowsSus cfg xs k n st out).2 = none → (chunkRowsSus cfg xs k n st out).1 = chunkRows cfg xs k n st out) ∧
    ∀ ks, (chunkRowsSus cfg xs k n st out).2 = some ks →
      ∃ m, m < n ∧ ks = k + m ∧ (chunkRowsSus cfg xs k n st out).1 = chunkRows cfg xs k m st out := by
  intro n
  induction n with
  | zero => intro k st out; exact ⟨fun _ => rfl, fun _ h => by simp [chunkRowsSus] at h⟩
  | succ n ih =>
    intro k st out
    cases hx : xs[k]? with
    | none =>
      have h1 : chunkRowsSus cfg xs k (n + 1) st out = (out, none) := by unfold chunkRowsSus; rw [hx]
      have h2 : chunkRows cfg xs k (n + 1) st out = out := by unfold chunkRows; rw [hx]
      rw [h1, h2]; exact ⟨fun _ => rfl, fun _ h => by simp at h⟩
    | some x =>
      obtain ⟨e, eid⟩ := x
      rcases hr : entryRowT cfg st e eid with ⟨ok, st', tr⟩
      have h2 : chunkRows cfg xs k (n + 1) st out =
          chunkRows cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src }) := by
        conv => lhs; unfold chunkRows
        rw [hx]; simp only [hr]
      by_cases hc : (!ok && valueCapOut cfg.cap e tr) = true
      · have h1 : chunkRowsSus cfg xs k (n + 1) st out = (out, some k) := by
          unfold chunkRowsSus; rw [hx]; simp only [hr, hc, ite_true]
        rw [h1]
        exact ⟨fun h => by simp at h, fun ks h => ⟨0, by omega, by simp at h; omega,
          by unfold chunkRows; rfl⟩⟩
      · have h1 : chunkRowsSus cfg xs k (n + 1) st out =
            chunkRowsSus cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src }) := by
          have hc' : (!ok && valueCapOut cfg.cap e tr) = false := by simpa using hc
          conv => lhs; unfold chunkRowsSus
          rw [hx]; simp only [hr, hc', Bool.false_eq_true, ite_false]
        obtain ⟨ihA, ihB⟩ := ih (k + 1) st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })
        rw [h1, h2]
        refine ⟨ihA, fun ks h => ?_⟩
        obtain ⟨m, hm, hks, he⟩ := ihB ks h
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [he]
        conv => rhs; unfold chunkRows
        rw [hx]; simp only [hr]

theorem chunkRowsSus_congr (cfg : Cfg) (xs ys : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt) (out : Array RowOut),
    (∀ i, k ≤ i → i < k + n → xs[i]? = ys[i]?) → chunkRowsSus cfg xs k n st out = chunkRowsSus cfg ys k n st out := by
  intro n
  induction n with
  | zero => intro k st out _; rfl
  | succ n ih =>
    intro k st out h
    have hk : xs[k]? = ys[k]? := h k (Nat.le_refl _) (by omega)
    have ih' : ∀ st out, chunkRowsSus cfg xs (k + 1) n st out = chunkRowsSus cfg ys (k + 1) n st out :=
      fun st out => ih (k + 1) st out fun i h1 h2 => h i (by omega) (by omega)
    unfold chunkRowsSus
    rw [hk]
    simp only [ih']

theorem refold_congr (cfg : Cfg) (xs ys : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt),
    (∀ i, k ≤ i → i < k + n → xs[i]? = ys[i]?) → refold cfg xs k n st = refold cfg ys k n st := by
  intro n
  induction n with
  | zero => intro k st _; rfl
  | succ n ih =>
    intro k st h
    have hk : xs[k]? = ys[k]? := h k (Nat.le_refl _) (by omega)
    have ih' : ∀ st, refold cfg xs (k + 1) n st = refold cfg ys (k + 1) n st :=
      fun st => ih (k + 1) st fun i h1 h2 => h i (by omega) (by omega)
    unfold refold
    rw [hk]
    simp only [ih']

/-- A theorem's value cap: `c.cap` where `entryRowT` passes, else `capY`. -/
def capMix (capY : Nat) (c : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Nat :=
  if (entryRowT c st e eid).1 then c.cap else capY

theorem entryRowV_capMix (capY : Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat)
    (h : (entryRowT cfg st e eid).1 = true ∨ (entryRowV (fun _ _ _ _ => capY) cfg st e eid).1 = true) :
    (entryRowV (capMix capY) cfg st e eid).1 = true := by
  unfold entryRowV
  by_cases ht : (entryRowT cfg st e eid).1 = true
  · have hc : capMix capY cfg st e eid = cfg.cap := ite_eq_left ht
    rw [hc]
    rw [entryRowT_eq_V] at ht
    exact ht
  · have hc : capMix capY cfg st e eid = capY := ite_eq_right ht
    rw [hc]
    exact h.resolve_left ht

theorem allPass_capMix (capY : Nat) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt)
    (h : ∀ k x, log[k]? = some x → (entryRowT cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true ∨
      (entryRowV (fun _ _ _ _ => capY) cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true) :
    AllPassR (entryRowV (capMix capY)) cfg log st0 := by
  intro k x hx
  rw [stAtR_V]
  exact entryRowV_capMix capY _ _ _ _ (h k x hx)

end Sgcheck.U.Sweep
