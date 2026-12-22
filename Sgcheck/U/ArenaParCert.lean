module

public import Sgcheck.U.ArenaParSpec

@[expose] public section

/-! # The chunked sweep's rows, certified: an `ok` row passes `entryRowT` at `cfg.cap` or `entryRowV` at `cap`. -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

abbrev Log := List (KDecl × Array Nat)

def RowPass (cfg : Cfg) (cap : Nat) (log : Log) (st0 : SwSt) (k : Nat) : Prop :=
  ∀ x, log[k]? = some x →
    (entryRowT cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true ∨
    (entryRowV (fun _ _ _ _ => cap) cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true

structure RowC (P : Nat → Prop) where
  k : Nat
  r : RowOut
  h : r.ok = true → P k

/-- The run's entry array: equal to `log` from `lo` on; theorem values below `lo` may be stripped. -/
structure KeptC (log : Log) where
  lo : Nat
  a : Array (KDecl × Array Nat)
  h : ∀ i, lo ≤ i → a[i]? = log[i]?

def KeptC.init (log : Log) : KeptC log := ⟨0, log.toArray, fun _ _ => List.getElem?_toArray⟩

def stripGo (okB : ByteArray) : Array (KDecl × Array Nat) → Nat → Nat → Array (KDecl × Array Nat)
  | a, _, 0 => a
  | a, j, n + 1 => stripGo okB (if bitGet okB j then a.modify j (fun (e, eid) => (stripThm e, eid)) else a) (j + 1) n

theorem stripGo_get (okB : ByteArray) :
    ∀ n (a : Array (KDecl × Array Nat)) j i, j + n ≤ i → (stripGo okB a j n)[i]? = a[i]?
  | 0, _, _, _, _ => rfl
  | n + 1, a, j, i, h => by
    rw [stripGo, stripGo_get okB n _ (j + 1) i (by omega)]
    split
    · rw [Array.getElem?_modify, ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    · rfl

/-- Strips the theorem values of the `ok` rows in `[lo, r)`; `lo` becomes `max lo r`. -/
def KeptC.strip {log : Log} (kc : KeptC log) (okB : ByteArray) (r : Nat) : KeptC log :=
  if hr : r ≤ kc.lo then kc else
    ⟨r, stripGo okB kc.a kc.lo (r - kc.lo), fun i hi => by
      rw [stripGo_get okB _ _ _ _ (by omega)]; exact kc.h i (by omega)⟩

structure SpineC (cfg : Cfg) (log : Log) (st0 : SwSt) where
  k : Nat
  st : SwSt
  h : st = stAtR entryRowT cfg log st0 k

def SpineC.init (cfg : Cfg) (log : Log) (st0 : SwSt) : SpineC cfg log st0 := ⟨0, st0, rfl⟩

def SpineC.step {cfg : Cfg} {log : Log} {st0 : SwSt} (s : SpineC cfg log st0) (x : KDecl × Array Nat)
    (hx : log[s.k]? = some x) : SpineC cfg log st0 :=
  ⟨s.k + 1, (entryRowS cfg s.st x.1 x.2).2.1, by rw [entryRowS_snd, s.h]; simp only [stAtR, hx]⟩

structure StopC (cfg : Cfg) (log : Log) (st0 : SwSt) where
  k0 : Nat
  len : Nat
  ks : Nat
  s : SwSt
  hs : s = stAtR entryRowT cfg log st0 k0
  hks : k0 ≤ ks ∧ ks < k0 + len
  hlen : k0 + len ≤ log.length

abbrev ChunkC (cfg : Cfg) (cap : Nat) (log : Log) (st0 : SwSt) :=
  Array (RowC (RowPass cfg cap log st0)) × Option (StopC cfg log st0)

theorem chunk_rows_eq {cfg : Cfg} {log : Log} {kc : KeptC log} {k n : Nat} {s : SwSt}
    {rows : Array RowOut} {sus : Option Nat} (hk : kc.lo ≤ k)
    (ho : chunkRowsSus cfg kc.a k n s #[] = (rows, sus)) :
    ∃ m, m ≤ n ∧ rows = chunkRows cfg log.toArray k m s #[] := by
  have hc : chunkRowsSus cfg kc.a k n s #[] = chunkRowsSus cfg log.toArray k n s #[] :=
    chunkRowsSus_congr cfg _ _ n k s #[] fun i h1 _ => by rw [kc.h i (by omega), List.getElem?_toArray]
  rw [hc] at ho
  obtain ⟨hA, hB⟩ := chunkRowsSus_eq cfg log.toArray n k s #[]
  rw [ho] at hA hB
  cases sus with
  | none => exact ⟨n, Nat.le_refl _, hA rfl⟩
  | some ks =>
    obtain ⟨m, hm, -, he⟩ := hB ks rfl
    exact ⟨m, Nat.le_of_lt hm, he⟩

theorem chunk_row_pass {cfg : Cfg} {cap : Nat} {log : Log} {st0 : SwSt} {kc : KeptC log} {k n : Nat} {s : SwSt}
    {rows : Array RowOut} {sus : Option Nat} (hs : s = stAtR entryRowT cfg log st0 k) (hk : kc.lo ≤ k)
    (hn : k + n ≤ log.length) (ho : chunkRowsSus cfg kc.a k n s #[] = (rows, sus)) {i : Nat} (hi : i < rows.size)
    (hok : rows[i].ok = true) : RowPass cfg cap log st0 (k + i) := by
  obtain ⟨m, hm, hr⟩ := chunk_rows_eq hk ho
  have hL : log.toArray.toList = log := List.toList_toArray
  have hs' : s = stAtR entryRowT cfg log.toArray.toList st0 k := by rw [hL]; exact hs
  obtain ⟨hsz, -, h3⟩ := chunkRows_spec cfg log.toArray st0 m k #[] (by rw [List.size_toArray]; omega)
  rw [← hs', ← hr] at hsz h3
  intro x hx
  left
  have hi' : i < m := by simp at hsz; omega
  have := h3 i x hi' (by rw [hL]; exact hx)
  rw [hL] at this
  simp only [Array.size_empty, Nat.zero_add, Array.getElem?_eq_getElem hi, Option.map_some] at this
  rw [← Option.some.inj this]
  exact hok

theorem chunk_stop_bounds {cfg : Cfg} {xs : Array (KDecl × Array Nat)} {k n : Nat} {s : SwSt}
    {rows : Array RowOut} {sus : Option Nat} {ks : Nat} (ho : chunkRowsSus cfg xs k n s #[] = (rows, sus))
    (hsus : sus = some ks) : k ≤ ks ∧ ks < k + n := by
  obtain ⟨-, hB⟩ := chunkRowsSus_eq cfg xs n k s #[]
  rw [ho] at hB
  obtain ⟨m, hm, he, -⟩ := hB ks hsus
  omega

def chunkC (cfg : Cfg) (cap : Nat) (log : Log) (st0 : SwSt) (kc : KeptC log) (k n : Nat) (s : SwSt)
    (hs : s = stAtR entryRowT cfg log st0 k) (hk : kc.lo ≤ k) (hn : k + n ≤ log.length) : ChunkC cfg cap log st0 :=
  match ho : chunkRowsSus cfg kc.a k n s #[] with
  | (rows, sus) =>
    (rows.mapFinIdx fun i _ hi => ⟨k + i, rows[i], chunk_row_pass hs hk hn ho hi⟩,
      match sus with
      | none => none
      | some ks => some ⟨k, n, ks, s, hs, chunk_stop_bounds ho rfl, hn⟩)

theorem recheck_state {cfg : Cfg} {log : Log} {st0 : SwSt} {kc : KeptC log} (sc : StopC cfg log st0)
    (hk : kc.lo ≤ sc.k0) :
    refold cfg kc.a sc.k0 (sc.ks - sc.k0) sc.s = stAtR entryRowT cfg log st0 sc.ks := by
  have hc : refold cfg kc.a sc.k0 (sc.ks - sc.k0) sc.s = refold cfg log.toArray sc.k0 (sc.ks - sc.k0) sc.s :=
    refold_congr cfg _ _ _ _ _ fun i h1 _ => by rw [kc.h i (by omega), List.getElem?_toArray]
  have hL : log.toArray.toList = log := List.toList_toArray
  have hb := sc.hks
  have hl := sc.hlen
  have := refold_spec cfg log.toArray st0 (sc.ks - sc.k0) sc.k0 (by rw [List.size_toArray]; omega)
  rw [hL, ← sc.hs, show sc.k0 + (sc.ks - sc.k0) = sc.ks by omega] at this
  rw [hc, this]

/-- The rerun of a stopped row at `cap`: the row and the state after it. -/
def recheckC (cfg : Cfg) (cap : Nat) (log : Log) (st0 : SwSt) (kc : KeptC log) (sc : StopC cfg log st0)
    (hk : kc.lo ≤ sc.k0) : Option (RowC (RowPass cfg cap log st0) × SpineC cfg log st0) :=
  match hx : kc.a[sc.ks]? with
  | none => none
  | some (e, eid) =>
    match hr : entryRowV (fun _ _ _ _ => cap) cfg (refold cfg kc.a sc.k0 (sc.ks - sc.k0) sc.s) e eid with
    | (ok, st', tr) =>
      have hlog : log[sc.ks]? = some (e, eid) := by rw [← kc.h sc.ks (by have := sc.hks; omega), hx]
      have hst := recheck_state sc hk
      some (⟨sc.ks, { ok, tr, src? := if ok then none else some st'.ts.src }, fun hok x hx' => by
          rw [hlog] at hx'; cases hx'
          right; rw [← hst, hr]; exact hok⟩,
        ⟨sc.ks + 1, st', by
          have h1 := entryRowV_snd (fun _ _ _ _ => cap) cfg (refold cfg kc.a sc.k0 (sc.ks - sc.k0) sc.s) e eid
          rw [hr, entryRowS_snd, hst] at h1
          simp only at h1
          rw [h1]; simp only [stAtR, hlog]⟩)

structure TrAcc where
  cnt : Std.HashMap String Nat
  lines : Array String
  rows : Array String := #[]
  stop : Bool

def trLine (k : Nat) (a : TrAcc) (l0 : String) : TrAcc :=
  let l := (l0.replace "@K@" (toString k)).replace "@US@" "0"
  if l.startsWith "#cnt " then { a with cnt := bump a.cnt (l.drop 5).toString }
  else if l.startsWith "#row " then { a with rows := a.rows.push s!"{k}\t{l.drop 5}" }
  else { a with lines := a.lines.push l, stop := a.stop || l.startsWith "STOP" }

/-- `drain`'s fold of row `f.cur`; returns the new fold and the row's `#row` lines. -/
def foldRow (f : Fold) (e : KDecl) (eid : Array Nat) (r : RowOut) : Fold × Array String :=
  let k := f.cur
  let a := r.tr.foldl (trLine k) { cnt := f.cnt, lines := f.lines, stop := f.stop }
  let f1 := { f with cnt := a.cnt, lines := a.lines, stop := a.stop, checked := f.checked + 1, cur := k + 1 }
  if r.ok then (f1, a.rows) else
    let (cls, dropped') := classifyRowFailure (r.src?.getD {}) f1.dropped k e eid r.tr
    let f2 := { f1 with fold := false, lines := f1.lines.push s!"ENTRYFAIL {k} {declNamesK e}", dropped := dropped' }
    let (d?, r?) := noteFailure f2.firstDecline f2.firstReject cls
    ({ f2 with firstDecline := d?, firstReject := r? }, a.rows)

def takeFaults (faults : Array (Nat × DeclineReason)) (f : Fold) (k : Nat) : Fold :=
  if h : f.fi < faults.size then
    if faults[f.fi].1 > k then f else
      takeFaults faults { f with firstDecline := f.firstDecline <|> some faults[f.fi].2, fi := f.fi + 1 } k
  else f
termination_by faults.size - f.fi

structure FoldC (P : Nat → Prop) where
  f : Fold
  hc : f.checked = f.cur
  hp : f.fold = true → ∀ j, j < f.cur → P j

theorem foldRow_cur (f : Fold) (e : KDecl) (eid : Array Nat) (r : RowOut) :
    (foldRow f e eid r).1.cur = f.cur + 1 ∧ (foldRow f e eid r).1.checked = f.checked + 1 ∧
    ((foldRow f e eid r).1.fold = true → f.fold = true ∧ r.ok = true) := by
  unfold foldRow
  dsimp only
  split
  · rename_i hok; exact ⟨rfl, rfl, fun h => ⟨h, hok⟩⟩
  · repeat' split
    all_goals exact ⟨rfl, rfl, fun h => absurd h (by simp)⟩

theorem takeFaults_eq (faults : Array (Nat × DeclineReason)) (f : Fold) (k : Nat) :
    (takeFaults faults f k).cur = f.cur ∧ (takeFaults faults f k).checked = f.checked ∧
    (takeFaults faults f k).fold = f.fold := by
  unfold takeFaults
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact takeFaults_eq faults _ k
  · exact ⟨rfl, rfl, rfl⟩
termination_by faults.size - f.fi

def FoldC.init (P : Nat → Prop) (dropped : Std.HashSet Name) : FoldC P :=
  ⟨{ dropped }, rfl, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩

def FoldC.faults {P : Nat → Prop} (fc : FoldC P) (faults : Array (Nat × DeclineReason)) (k : Nat) : FoldC P :=
  have h := takeFaults_eq faults fc.f k
  ⟨takeFaults faults fc.f k, by rw [h.1, h.2.1]; exact fc.hc, fun hf j hj => fc.hp (h.2.2 ▸ hf) j (h.1 ▸ hj)⟩

/-- Folds a certified row at index `f.cur`; `none` when the row's index is another. -/
def FoldC.row {P : Nat → Prop} (fc : FoldC P) (e : KDecl) (eid : Array Nat) (rc : RowC P) :
    Option (FoldC P × Array String) :=
  if hk : rc.k = fc.f.cur then
    have h := foldRow_cur fc.f e eid rc.r
    some (⟨(foldRow fc.f e eid rc.r).1, by rw [h.1, h.2.1, fc.hc], fun hf j hj => by
      obtain ⟨hf0, hok⟩ := h.2.2 hf
      rw [h.1] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact fc.hp hf0 j hj
      · rw [hj, ← hk]; exact rc.h hok⟩, (foldRow fc.f e eid rc.r).2)
  else none

theorem FoldC.allPass {cfg : Cfg} {cap : Nat} {log : Log} {st0 : SwSt} (fc : FoldC (RowPass cfg cap log st0))
    (hf : fc.f.fold = true) (hn : fc.f.checked = log.length) :
    AllPassR (entryRowV (capMix cap)) cfg log st0 :=
  allPass_capMix cap cfg log st0 fun k x hx =>
    fc.hp hf k (by rw [← fc.hc, hn]; exact (List.getElem?_eq_some_iff.1 hx).1) x hx

theorem FoldC.code_zero {cfg : Cfg} {cap : Nat} {log : Log} {st0 : SwSt} (fc : FoldC (RowPass cfg cap log st0))
    {mode : RunMode} {headerOk : Bool} {totalDecls : Nat} {limit : Option Nat} {policyRc linkRc : UInt32}
    {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (h : (mkSweepOutcome mode headerOk totalDecls log.length limit policyRc linkRc fc.f.checked fc.f.fold
      decline? reject?).code = 0) :
    AllPassR (entryRowV (capMix cap)) cfg log st0 :=
  have h0 := mkSweepOutcome_code_zero h
  fc.allPass h0.2.2.2.1 h0.2.2.1

/-! ## The serial sweep: its pass flag is `foldRows`' over the rows checked -/

abbrev rowStep (cfg : Cfg) (p : Bool × SwSt) (x : KDecl × Array Nat) : Bool × SwSt :=
  let r := entryRow cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)

structure SerialC (cfg : Cfg) (log : Log) (st0 : SwSt) where
  k : Nat
  ok : Bool
  st : SwSt
  h : (ok, st) = (log.take k).foldl (rowStep cfg) (true, st0)

def SerialC.init (cfg : Cfg) (log : Log) (st0 : SwSt) : SerialC cfg log st0 := ⟨0, true, st0, rfl⟩

def SerialC.step {cfg : Cfg} {log : Log} {st0 : SwSt} (s : SerialC cfg log st0) (x : KDecl × Array Nat)
    (hx : log[s.k]? = some x) : SerialC cfg log st0 × Bool × SwSt × Tr :=
  match hr : entryRow cfg s.st x.1 x.2 with
  | (ok, st', tr) =>
    (⟨s.k + 1, s.ok && ok, st', by
      have ht : log.take (s.k + 1) = log.take s.k ++ [x] := by rw [List.take_add_one, hx]; rfl
      rw [ht, List.foldl_append, ← s.h]
      simp only [List.foldl_cons, List.foldl_nil, rowStep, hr]⟩, ok, st', tr)

theorem SerialC.code_zero {cfg : Cfg} {log : Log} {st0 : SwSt} (s : SerialC cfg log st0)
    {mode : RunMode} {headerOk : Bool} {totalDecls : Nat} {limit : Option Nat} {policyRc linkRc : UInt32}
    {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (h : (mkSweepOutcome mode headerOk totalDecls log.length limit policyRc linkRc s.k s.ok decline? reject?).code = 0) :
    (mkSweepOutcome mode headerOk totalDecls log.length limit policyRc linkRc s.k (foldRows cfg log st0).1
      decline? reject?).code = 0 := by
  have hk := (mkSweepOutcome_code_zero h).2.2.1
  have hs := s.h
  rw [hk, List.take_length] at hs
  have : s.ok = (foldRows cfg log st0).1 := by rw [foldRows]; exact congrArg Prod.fst hs
  rw [← this]; exact h

end Sgcheck.U.Sweep
