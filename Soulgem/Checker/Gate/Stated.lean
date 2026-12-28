module

public import Soulgem.Checker.Gate.Tables
public import Soulgem.Checker.Records.Rec

@[expose] public section

namespace Soulgem.GateR

open R
open File (standardAxioms)

variable {M : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table} {ci : Nat → Nat}

/-- A row of kind 8 only points to a record. -/
def ownRecord (M : Mem) (r : Nat) : Option Name :=
  if r ≠ 0 ∧ r ≤ constCount M ∧ rd M .ck r ≠ 0 ∧ rd M .ck r ≠ 8 then some (constName M (r - 1)) else none

structure Reads (M : Mem) (nm : Nat → Name) (G : Ghost) : Prop where
  name : ∀ a, G.name a = if a ≤ lastName M then some (nameOf M a) else none
  term : ∀ t < 2 ^ 30, Wf M t → G.term t = some (treeOf M t)
  list : ∀ i ≤ lastName M, nm i = nameOf M i

structure Points (M : Mem) (ci : Nat → Nat) : Prop where
  lead : ∀ a ≤ lastName M, ci a ≠ 0 → ∃ j < constCount M, ci a = j + 1 ∧ flag M j 0 = false ∧ a = gcAt M j 0
  kept : ∀ j < constCount M, flag M j 0 = false → gcAt M j 6 < 2 ^ 31 → ci (gcAt M j 0) = j + 1

structure Brought (M : Mem) (w : Nat → Tree) (ci : Nat → Nat) (G : Ghost) : Prop where
  type : ∀ j < constCount M, 2 ^ 31 ≤ gcAt M j 6 → ci (gcAt M j 0) = j + 1 →
    G.term (rd M .ct (j + 1)) = some (w (gcAt M j 6 - 2 ^ 31))
  value : ∀ i < declCount M, 4 < gdAt M i 0 → 2 ^ 31 ≤ gcAt M (gdAt M i 1) 6 → ci (gcAt M (gdAt M i 1) 0) = gdAt M i 1 + 1 →
    rd M .cp (gdAt M i 1 + 1) ≠ 0 → 2 ^ 31 ≤ gdAt M i 5 ∧ G.term (rd M .cp (gdAt M i 1 + 1) - 1) = some (w (gdAt M i 5 - 2 ^ 31)) ∧
      (w (gdAt M i 5 - 2 ^ 31)).Closed

section
variable (h : Stores M w ds)
include h

omit h in
theorem ConstWf.known {j k : Nat} (h : ConstWf M j k) : constOf M j = plainOf M w j ∧ (∃ k, HeadWf M j k) ∧ TermWf M (gcAt M j 6) :=
  ⟨(plainOf_low (Nat.lt_trans h.type.1 (by decide))).symm, ⟨k, h.toHeadWf⟩, fun _ => h.type⟩

theorem const_info {i : Nat} (hi : i < declCount M) {r : Nat} (hr : r < size M i) :
    (infoAt M w (gdAt M i 1 + r)).2.const = plainOf M w (gdAt M i 1 + r) ∧ (∃ k, HeadWf M (gdAt M i 1 + r) k) ∧
      TermWf M (gcAt M (gdAt M i 1 + r) 6) := by
  have hr' : r < (declOf M w i).infos.length := by rwa [infos_length]
  rw [infoAt_get h hi hr']
  have hx := List.getElem?_eq_getElem hr'
  generalize (declOf M w i).infos[r] = x at hx
  have wf := h.wf i hi
  by_cases k2 : gdAt M i 0 = 2
  · simp only [declOf, k2, Nat.reduceEqDiff, ite_true, ite_false, Decl.infos, List.map_map,
      List.getElem?_append, List.getElem?_map, List.length_append, List.length_map, List.length_range] at hx
    split at hx
    · split at hx
      · next h1 =>
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        exact ConstWf.known (wf.types k2 r h1).toConstWf
      · have h1 : r - gdAt M i 2 < gdAt M i 3 := by omega
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := wf.ctors k2 _ h1
        have e : gdAt M i 1 + gdAt M i 2 + (r - gdAt M i 2) = gdAt M i 1 + r := by omega
        rw [e] at w
        simp only [Function.comp_apply, e]
        exact ConstWf.known w.toConstWf
    · have h1 : r - (gdAt M i 2 + gdAt M i 3) < gdAt M i 4 := by simp only [size, k2, ite_true] at hr; omega
      simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
      subst hx
      have w := wf.recs k2 _ h1
      have e : gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + (r - (gdAt M i 2 + gdAt M i 3)) = gdAt M i 1 + r := by omega
      rw [e] at w
      simp only [Function.comp_apply, e]
      exact ConstWf.known w.toConstWf
  · have r0 : r = 0 := by simp only [size, k2, ite_false] at hr; omega
    subst r0
    rw [Nat.add_zero]
    by_cases k3 : gdAt M i 0 < 2
    · have e := ConstWf.known (w := w) (wf.const k3)
      refine ⟨.trans ?_ e.1, e.2⟩
      simp only [declOf, k2, ite_false] at hx
      split at hx
      · cases hx; rfl
      · rw [if_pos (by omega)] at hx; cases hx; rfl
    · refine ⟨?_, ⟨_, wf.plain k2⟩, wf.type (by omega)⟩
      simp only [declOf, k2, ite_false, show ¬ gdAt M i 0 = 0 by omega, show ¬ gdAt M i 0 = 1 by omega] at hx
      repeat' split at hx
      all_goals
        simp only [Decl.infos, List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        rfl

variable (hf : f.decls = ds) (hP : Passed f Φ)
  (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)

include hf F in
theorem safe_at {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) :
    (infoAt M w j).2 ∈ f.safe ∧ (infoAt M w j).2.const = plainOf M w j ∧ (∃ k, HeadWf M j k) ∧ TermWf M (gcAt M j 6) := by
  obtain ⟨i, hi, -, hd, ⟨r, hr, e⟩, hm⟩ := decl_at h hf F hj
  have hmark := info_flag h hj
  rw [hc] at hmark
  have := const_info h hi hr
  rw [← e] at this
  exact ⟨Passed.mem_infos hd (by rw [← show (infoAt M w j).1 = true from hmark]; exact hm), this⟩

include hf F K in
theorem head_at {nm : Nat → Name} {G : Ghost} (R : Reads M nm G) (B : Brought M w ci G) {j : Nat} (hj : j < constCount M)
    (hc : flag M j 0 = false) (hi : ci (gcAt M j 0) = j + 1) :
    HeadIs nm M G (j + 1) (plainOf M w j).params (plainOf M w j).type := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  have A := K.on (.ofNat 32 j) ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)
  obtain ⟨-, -, ⟨k, wf⟩, tw⟩ := safe_at h hf F hj hc
  have ps := congrArg BitVec.toNat A.params
  rw [vs, BitVec.toNat_add, col (c := .cl) rfl rfl, v1, V_start _ rfl (by decide), v] at ps
  have l1 : rd M .cl (j + 1) < 2 ^ 32 := rd_lt M .cl _
  have l2 := gc_lt (M := M) j 5
  have ps : rd M .cl (j + 1) = gcAt M j 5 := by
    change (rd M .cl (j + 1) + 1) % 2 ^ 32 = _ at ps
    omega
  refine ⟨?_, ?_⟩
  rotate_left
  · by_cases low : gcAt M j 6 < 2 ^ 31
    · have ty := congrArg BitVec.toNat (type_held A (by rwa [v]))
      rw [vs, col (c := .ct) rfl rfl, v1, V_gc _ rfl (by decide), v] at ty
      rw [ty, plainOf, termAt_low low]; exact R.term _ (tw low).1 (tw low).2
    · rw [plainOf, termAt_high (Nat.not_lt.mp low)]; exact B.type j hj (Nat.not_lt.mp low) hi
  rw [ps]
  simp only [namesAt, Levels.names, plainOf, namesOf, items, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have e : gcAt M j 5 + (q + 1) = gcAt M j 5 + 1 + q := by omega
  rw [e]
  exact R.list _ (wf.params _ (List.mem_map_of_mem hq))

include hf hP F K in
theorem own_home {j : Nat} (hj : j < constCount M) (h0 : rd M .ck (j + 1) ≠ 0) (h8 : rd M .ck (j + 1) ≠ 8) :
    flag M j 0 = false ∧ Φ.home (constName M j) = constName M j ∧
      GateW.KindAt (V M) (V M 119 0) (V M 119 1) (nameOf M) (.ofNat 32 j) (V M 98 (.ofNat 32 j)) (.ofNat 32 (j + 1)) := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  have ec : (V M 120 (.ofNat 32 (j + 1))).toNat = rd M .ck (j + 1) := by rw [col (c := .ck) rfl rfl, v1]
  have hn := (lt_count h).mpr (by rwa [v])
  have hc : flag M j 0 = false := by
    cases hc : flag M j 0 with
    | false => rfl
    | true =>
      have := (K.off _ hn ((checked h hj).mpr hc)).1
      rw [vs] at this
      rw [this] at ec
      exact absurd ec.symm h0
  have kind := (K.on _ hn (by rw [ne_eq, checked h hj, hc]; decide)).kind
  rw [vs] at kind
  refine ⟨hc, ?_, kind⟩
  obtain ⟨k, hk, e1, -, -, e3, e4⟩ := home_row h hf hP F K hj hc
  obtain ⟨i, hi, ei, -, ⟨r, hr, e⟩, -⟩ := decl_at h hf F hj
  have e93 := V_gd (M := M) (a := 93) (V M 98 (.ofNat 32 j)) rfl (by decide)
  have e94 := V_gd (M := M) (a := 94) (V M 98 (.ofNat 32 j)) rfl (by decide)
  rw [ei] at e93 e94 e3 e4
  have one : gdAt M i 0 ≠ 1 → gdAt M i 0 ≠ 2 → k = j := fun h1 h2 => by
    simp only [size, h2, ite_false] at hr
    rw [e3 h1]; omega
  have fin (n : Nat) (hn : n < 2 ^ 32) (e : V M 93 (V M 98 (.ofNat 32 j)) = .ofNat 32 n) : gdAt M i 0 = n := by
    rw [← e93, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  suffices k = j by rw [e1, this]
  rcases kind with k' | k' | k' | k' | k' | k' | k' | k'
  · exact absurd (ec.symm.trans (congrArg BitVec.toNat k'.1)) h8
  · have := fin 0 (by decide) k'.1; exact one (by omega) (by omega)
  · have := fin 0 (by decide) k'.1; exact one (by omega) (by omega)
  · rw [(e4 (fin 1 (by decide) k'.1)).1, ← k'.2.2.1, v]
  · have := fin 2 (by decide) k'.1
    rw [e3 (by omega), ← e94, k'.2.2, v]
  · have := fin 3 (by decide) k'.1; exact one (by omega) (by omega)
  · have := fin 4 (by decide) k'.1; exact one (by omega) (by omega)
  · have := fin 5 (by decide) k'.1; exact one (by omega) (by omega)

include hf hP F K in
theorem own_row {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (hh : Φ.home (constName M j) = constName M j) :
    ownRecord M (j + 1) = some (constName M j) := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  have ec : (V M 120 (.ofNat 32 (j + 1))).toNat = rd M .ck (j + 1) := by rw [col (c := .ck) rfl rfl, v1]
  obtain ⟨k, hk, e1, -, -, e3, e4⟩ := home_row h hf hP F K hj hc
  obtain rfl := name_inj h F hj hk (hh.symm.trans e1)
  have kind := (K.on _ ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)).kind
  rw [vs, GateW.KindAt] at kind
  have e93 := V_gd (M := M) (a := 93) (V M 98 (.ofNat 32 j)) rfl (by decide)
  have e94 := V_gd (M := M) (a := 94) (V M 98 (.ofNat 32 j)) rfl (by decide)
  have : rd M .ck (j + 1) ≠ 0 ∧ rd M .ck (j + 1) ≠ 8 := by
    rw [← ec]
    rcases kind with ⟨-, ⟨g, n⟩ | ⟨g, n⟩⟩ | k | k | k | k | k | k | k
    · exact absurd (BitVec.eq_of_toNat_eq (v.trans (e4 (e93.symm.trans (congrArg BitVec.toNat g))).1)) n
    · refine absurd (BitVec.eq_of_toNat_eq (e94.trans ((e3 fun g' => g ?_).symm.trans v.symm))) n
      exact BitVec.eq_of_toNat_eq (e93.trans g')
    all_goals first | rw [k.2.1]; decide
  rw [ownRecord, if_pos ⟨by omega, by omega, this⟩]; rfl

include hf in
theorem index {i : Info} (hi : i ∈ f.safe) : ∃ j < constCount M, flag M j 0 = false ∧ constName M j = i.name ∧ (infoAt M w j).2 = i := by
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp (File.mem_safe.mp hi)
  rw [hf, h.decls] at hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  have hq := List.mem_range.mp hq
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp hx
  have e1 := infoAt_get h hq hr
  rw [infos_length] at hr
  have l := first_le h (i := q + 1) hq
  rw [(h.wf q hq).next] at l
  have hj : gdAt M q 1 + r < constCount M := by omega
  have m := info_flag h hj
  rw [e1, e] at m
  exact ⟨_, hj, by simpa using m.symm, by rw [← (info_name h hj).1, e1, e], by rw [e1, e]⟩

include hf F in
theorem present_safe {k : Nat} {c : Name} (hp : GateW.Present (V M) (V M 119 1) (nameOf M) k c) : ∃ i ∈ f.safe, i.name = c := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hj := (lt_count h).mp h1
  generalize V M 119 (.ofNat 32 k) = J at *
  have e : BitVec.ofNat 32 J.toNat = J := by simp
  have hc : flag M J.toNat 0 = false := by
    cases hc : flag M J.toNat 0 with
    | false => rfl
    | true => exact absurd (e ▸ (checked h hj).mpr hc) h3
  obtain ⟨h4, h5, -⟩ := safe_at h hf F hj hc
  refine ⟨_, h4, ?_⟩
  rw [Info.name, h5, ← h2, V_gc _ rfl (by decide)]
  rfl

include hf hP F K in
/-- The test `asLean` is exact, but for the last two constants of a quotient. -/
theorem lean_iff {j : RO.Word} (hj : j.toNat < constCount M) (hn : constName M j.toNat ∉ [`Quot.lift, `Quot.ind]) :
    GateW.AsLean (V M) j ↔ f.Usual (constName M j.toNat) := by
  obtain ⟨i, hi, ei, hd, -, hm⟩ := decl_at h hf F hj
  rw [show BitVec.ofNat 32 j.toNat = j by simp] at ei
  have hx : f.decls[(V M 98 j).toNat]? = some (declOf M w i) := by rw [hf, h.decls, ei]; simp [hi]
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.mp hx
  have told := K.told.usual _ hl
  rw [hx] at told
  have hc : constName M j.toNat ∈ (declOf M w i).names := by
    rw [Decl.names, ← Decl.infos_consts, ← (info_name h hj).1]
    exact List.mem_map_of_mem (f := (·.2.name)) hm
  have all (u : (declOf M w i).usual) : f.Usual (constName M j.toNat) := fun d hd' hc' => by
    cases hP.single.once _ hd' _ hd _ hc' hc
    exact (Decl.usual_iff _).mp u
  by_cases k : V M 93 (V M 98 j) = 1
  · refine ⟨fun _ => all ?_, fun _ => .inr k⟩
    have e93 := V_gd (M := M) (a := 93) (V M 98 j) rfl (by decide)
    rw [k, ei] at e93
    have e : declOf M w i = .quot (constOf M (gdAt M i 1)) (quotKindOf (gdAt M i 5)) := by simp [declOf, ← e93]
    rw [e] at hd hc ⊢
    have hc : constName M j.toNat = (constOf M (gdAt M i 1)).name := by simpa [Decl.names, Decl.consts] using hc
    have hq := hP.quot (_, _) (List.mem_filterMap.mpr ⟨_, File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, .head _⟩), rfl⟩)
    refine hP.usual_quot hq ?_
    have := hq.1
    rw [← hc] at this ⊢
    unfold quotType at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    repeat' split at this
    all_goals simp_all
  · refine ⟨fun a => all (told.1 (a.resolve_right k)), fun u => .inl fun e => told.2 e k ?_⟩
    exact Passed.usual_of u hd hc

include hf hP F K in
theorem row_at {nm : Nat → Name} {G : Ghost} (R : Reads M nm G) (B : Brought M w ci G) {C : Fixed Φ} (hp : C.pf = f.proof) {j : Nat} (hj : j < constCount M)
    (h0 : rd M .ck (j + 1) ≠ 0) (h8 : rd M .ck (j + 1) ≠ 8) (hci : ci (gcAt M j 0) = j + 1) : RowIs nm C M G (j + 1) (constName M j) := by
  obtain ⟨hc, hh, kind⟩ := own_home h hf hP F K hj h0 h8
  have s := h.small.2.1
  have s0 := h.small.1
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have head := head_at h hf F K R B hj hc hci
  obtain ⟨hs, hcon, -⟩ := safe_at h hf F hj hc
  obtain ⟨i, hi, ei, hd, ⟨r, hr, e⟩, hm⟩ := decl_at h hf F hj
  have e93 := V_gd (M := M) (a := 93) (V M 98 (.ofNat 32 j)) rfl (by decide)
  rw [ei] at e93
  have fin (n : Nat) (hn : n < 2 ^ 32) (e : V M 93 (V M 98 (.ofNat 32 j)) = .ofNat 32 n) : gdAt M i 0 = n := by
    rw [← e93, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have ck (n : Nat) (hn : n < 2 ^ 32) (e : V M 120 (.ofNat 32 (j + 1)) = .ofNat 32 n) : rd M .ck (j + 1) = n := by
    have := col (M := M) (a := 120) (c := .ck) rfl rfl (.ofNat 32 (j + 1))
    rw [e, v1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    exact this.symm
  have ecp : (V M 123 (.ofNat 32 (j + 1))).toNat = rd M .cp (j + 1) := by rw [col (c := .cp) rfl rfl, v1]
  have first : gdAt M i 0 ≠ 2 → j = gdAt M i 1 := fun h2 => by simp only [size, h2, ite_false] at hr; omega
  have keep {d : RawDecl} {p : Option Tree} (e : (infoAt M w j).2 = .plain (plainOf M w j) d p) :
      Φ.decl (constName M j) = some d ∧ C.pf (constName M j) = p := by
    rw [hp]; exact hP.plain (c := plainOf M w j) (e ▸ hs)
  have ax (g : gdAt M i 0 = 0) : .axiom (plainOf M w j) false ∈ f.decls ∧
      Φ.decl (constName M j) = some (.axiom (plainOf M w j).params (plainOf M w j).type) ∧ C.pf (constName M j) = none := by
    have low := ((h.wf i hi).low (by omega)).1
    rw [← first (by omega)] at low
    have ed : declOf M w i = .axiom (plainOf M w j) false := by simp [declOf, g, ← first (by omega), hc, plainOf_low (w := w) (Nat.lt_trans low (by decide))]
    rw [ed] at hd hm
    exact ⟨hd, keep (by rw [List.mem_singleton.mp hm])⟩
  have needs {c a : Name} (ha : a ∈ standardNeeds c) (hc : c ∈ standardAxioms) : a ∉ [`Quot.lift, `Quot.ind] := by
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [standardNeeds] at ha <;> grind
  have parts {c : Name} (hc : c ∈ standardAxioms) : ∃ x ∈ GateW.standardParts, c = x.1 ∧ ∀ y ∈ x.2, y.2 ∈ standardNeeds c := by
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [GateW.standardParts, standardNeeds] <;> grind
  have self (hs : constName M j ∈ standardAxioms) : GateW.AsLean (V M) (.ofNat 32 j) ↔ f.Usual (constName M j) := by
    have := lean_iff h hf hP F K (j := .ofNat 32 j) (by rwa [v]) (by rw [v]; exact needs (Passed.needs_self hs) hs)
    rwa [v] at this
  have part {k : Nat} {c a : Name} (hc : c ∈ standardAxioms) (hp : GateW.Present (V M) (V M 119 1) (nameOf M) k a)
      (ha : a ∈ standardNeeds c) : GateW.AsLean (V M) (V M 119 (.ofNat 32 k)) ↔ f.Usual a := by
    obtain ⟨h1, h2, -⟩ := hp
    have e : constName M (V M 119 (.ofNat 32 k)).toNat = a := by rw [← h2, V_gc (a := 66) (k := 0) _ rfl (by decide)]
    have := lean_iff h hf hP F K ((lt_count h).mp h1) (by rw [e]; exact needs ha hc)
    rwa [e] at this
  rcases kind with k | k | k | k | k | k | k | k
  · exact absurd (ck 8 (by decide) k.1) h8
  · obtain ⟨-, a1, a2⟩ := ax (fin 0 (by decide) k.1)
    simp only [RowIs, a1]
    refine ⟨.inr ⟨ck 7 (by decide) k.2.1, fun hs => ?_⟩, head, a2⟩
    have hu := (hP.standard_file hs ⟨_, _, a1⟩).2
    have hs : constName M j ∈ standardAxioms := by simpa [StandardAxioms, standardAxioms] using hs.1
    obtain ⟨x, hx, e, hy⟩ := parts hs
    rcases k.2.2 x hx (by rw [V_gc _ rfl (by decide), v]; exact e) with a | ⟨y, h1, h2, a⟩
    · exact a ((self hs).mpr (hu _ (Passed.needs_self hs)))
    · exact a ((part hs h2 (hy y h1)).mpr (hu _ (hy y h1)))
  · obtain ⟨a0, a1, a2⟩ := ax (fin 0 (by decide) k.1)
    simp only [RowIs, a1]
    refine ⟨.inl ⟨ck 3 (by decide) k.2.1, ?_⟩, head, a2⟩
    obtain ⟨a, x, hx, e1, hy⟩ := k.2.2
    rw [V_gc _ rfl (by decide), v] at e1
    have t : ∀ x ∈ GateW.standardParts, x.1 ∈ standardAxioms ∧ (∀ y ∈ x.2, y.2 ∈ standardNeeds x.1) ∧
        ∀ a ∈ standardNeeds x.1, a ≠ x.1 → ∃ y ∈ x.2, y.2 = a := by
      simp [GateW.standardParts, standardAxioms, standardNeeds]
      grind
    have e1 : constName M j = x.1 := e1
    obtain ⟨t1, t2, t3⟩ := t x hx
    rw [← e1] at t1 t2 t3
    refine hP.standard_of_present a0 t1 (fun a' ha => ?_) fun a' ha hne => ?_
    · by_cases hne : a' = constName M j
      · exact hne ▸ (self t1).mp a
      · obtain ⟨y, h1, rfl⟩ := t3 a' ha hne
        exact (part t1 (hy y h1).1 ha).mp (hy y h1).2
    · obtain ⟨y, h1, rfl⟩ := t3 a' ha hne
      exact present_safe h hf F (hy y h1).1
  · obtain ⟨k0, k1, k2, k3, k4⟩ := k
    obtain ⟨k', hk, e1, -, -, -, e4⟩ := home_row h hf hP F K hj hc
    rw [ei] at e4
    have q : constName M j = `Quot := by
      obtain ⟨-, e5⟩ := e4 (fin 1 (by decide) k0)
      rw [← hh, e1, e5]
    have hq : Φ.decl `Quot = some .quot := by
      have : (infoAt M w j).2 = .quot (constOf M j) (quotKindOf (gdAt M i 5)) := by
        have g := fin 1 (by decide) k0
        have ed : declOf M w i = .quot (constOf M j) (quotKindOf (gdAt M i 5)) := by simp [declOf, g, ← first (by omega)]
        rw [ed] at hm
        rw [List.mem_singleton.mp hm]
      exact hP.decl_iff.mpr (hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨_, this ▸ hs, rfl⟩), rfl⟩))
    rw [q]
    simp only [RowIs, hq]
    refine ⟨ck 6 (by decide) k1, by rw [hp]; exact hP.quot_proof hq, ?_⟩
    rw [ecp, (sizes h).1] at k3
    rw [ecp] at k4
    rw [R.name, if_pos k3, k4]
  · have g := fin 2 (by decide) k.1
    have hb : (infoAt M w j).2.inBlock := by
      simp only [declOf, g, Nat.reduceEqDiff, ite_true, ite_false, Decl.infos, List.mem_append, List.mem_map] at hm
      rcases hm with (⟨_, _, e⟩ | ⟨_, _, e⟩) | ⟨_, _, e⟩ <;> rw [← e] <;> rfl
    obtain ⟨q, b, h1, -⟩ := hP.member hs hb
    obtain ⟨⟨q', d'⟩, h2, h3⟩ := List.mem_flatMap.mp (hP.stray _ (List.mem_filter.mpr ⟨hs, hb⟩))
    cases d' <;> simp only [List.not_mem_nil] at h3
    rename_i b'
    have hq : Φ.home (constName M j) = q' := by
      refine Φ.home_of_mem h2 ?_
      obtain ⟨m, hm, hn⟩ := List.mem_map.mp h3
      have h4 := (hP.block h2).2.2.2
      have hn : m.name = constName M j := by rw [hn, Info.name, hcon]; rfl
      simp only [RawBlock.members, List.mem_append, List.mem_map] at hm
      rw [← hn]
      simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
      rcases hm with (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) | ⟨t, h, rfl⟩
      · exact .inl (.inl ⟨t, h, rfl⟩)
      · exact .inl (.inr ⟨t, h, rfl⟩)
      · simpa only [RawBlock.names, List.mem_append, List.mem_map] using (h4 t h).2
    have hb := hP.decl_iff.mpr h2
    rw [← hq, hh] at hb
    simp only [RowIs, hb]
    exact ck 2 (by decide) k.2.1
  · have g := fin 3 (by decide) k.1
    have ed : declOf M w i = .opaque (plainOf M w j) (w (gdAt M i 5)) false (namesOf M (gcAt M j 3)) := by simp [declOf, g, ← first (by omega), hc]
    rw [ed] at hm
    obtain ⟨a1, -⟩ := keep (by rw [List.mem_singleton.mp hm])
    simp only [RowIs, a1]
    refine ⟨ck 5 (by decide) k.2.1, head, fun hn => absurd ?_ hn⟩
    rw [← ecp, k.2.2]; rfl
  · have g := fin 4 (by decide) k.1
    have ed : declOf M w i = .thm (plainOf M w j) (w (gdAt M i 5)) (namesOf M (gcAt M j 3)) := by simp [declOf, g, ← first (by omega)]
    rw [ed] at hm
    obtain ⟨a1, -⟩ := keep (by rw [List.mem_singleton.mp hm])
    simp only [RowIs, a1]
    refine ⟨ck 1 (by decide) k.2.1, head, fun hn => absurd ?_ hn⟩
    rw [← ecp, k.2.2]; rfl
  · have g := fin 5 (by decide) k.1
    have ed : declOf M w i = .def (plainOf M w j) (Soulgem.R.termAt M w (gdAt M i 5)) (hintsOf (gcAt M j 2)) (safetyOf M j) (namesOf M (gcAt M j 3)) := by
      simp [declOf, g, ← first (by omega)]
    rw [ed] at hm
    obtain ⟨a1, a2⟩ := keep (by rw [List.mem_singleton.mp hm])
    simp only [RowIs, a1]
    refine ⟨ck 4 (by decide) k.2.1, head, a2, fun c0 => ?_⟩
    rcases k.2.2 with k3 | ⟨k3, k4, k5⟩
    · have q := first (by omega)
      rw [BitVec.lt_def, V_gc _ rfl (by decide), v] at k3
      have := B.value i hi (by omega) (by rw [← q]; exact Nat.not_lt.mp k3) (by rw [← q]; exact hci)
      rw [← q] at this; obtain ⟨c1, c2, -⟩ := this c0; rw [c2, Soulgem.R.termAt_high c1]
    have e := congrArg BitVec.toNat k4
    have l : (V M 123 (.ofNat 32 (j + 1))).toNat ≠ 0 := fun e => k3 (BitVec.eq_of_toNat_eq e)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.one_le_iff_ne_zero.mpr l), ecp, V_gd _ rfl (by decide), ei] at e
    rw [show rd M .cp (j + 1) - 1 = gdAt M i 5 from e]
    rw [BitVec.lt_def, V_gd _ rfl (by decide), ei] at k5
    have v := (h.wf i hi).value (by omega) k5
    rw [termAt_low k5]; exact R.term _ v.1 v.2

include hf hP F K in
theorem lent_zero {j : Nat} (hj : j < constCount M) (hk : rd M .ck (j + 1) = 1 ∨ rd M .ck (j + 1) = 5) : rd M .cp (j + 1) = 0 := by
  have s := h.small.2.1
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨-, -, kind⟩ := own_home h hf hP F K hj (by omega) (by omega)
  have ck (n : Nat) (hn : n < 2 ^ 32) (e : V M 120 (.ofNat 32 (j + 1)) = .ofNat 32 n) : rd M .ck (j + 1) = n := by
    have := col (M := M) (a := 120) (c := .ck) rfl rfl (.ofNat 32 (j + 1))
    rw [e, v1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    exact this.symm
  have ecp : (V M 123 (.ofNat 32 (j + 1))).toNat = rd M .cp (j + 1) := by rw [col (c := .cp) rfl rfl, v1]
  rcases kind with k | k | k | k | k | k | k | k
  · have := ck 8 (by decide) k.1; omega
  · have := ck 7 (by decide) k.2.1; omega
  · have := ck 3 (by decide) k.2.1; omega
  · have := ck 6 (by decide) k.2.1; omega
  · have := ck 2 (by decide) k.2.1; omega
  · rw [← ecp, k.2.2]; rfl
  · rw [← ecp, k.2.2]; rfl
  · have := ck 4 (by decide) k.2.1; omega

include hf hP F K in
theorem type_shared {j : Nat} (hj : j < constCount M) (h0 : rd M .ck (j + 1) ≠ 0) (h8 : rd M .ck (j + 1) ≠ 8)
    (low : gcAt M j 6 < 2 ^ 31) : SharedTerm M (rd M .ct (j + 1)) := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨hc, -, -⟩ := own_home h hf hP F K hj h0 h8
  obtain ⟨-, -, -, wf⟩ := safe_at h hf F hj hc
  have ty := congrArg BitVec.toNat (type_held (K.on (.ofNat 32 j) ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)) (by rwa [v]))
  rw [vs, col (c := .ct) rfl rfl, v1, V_gc _ rfl (by decide), v] at ty
  rw [ty]; exact wf low

include hf hP F K in
theorem proof_at {i : Nat} (hi : i < declCount M) (hg : gdAt M i 0 = 3 ∨ gdAt M i 0 = 4) (hj : gdAt M i 1 < constCount M)
    (hk : rd M .ck (gdAt M i 1 + 1) = 1 ∨ rd M .ck (gdAt M i 1 + 1) = 5) : f.proof (constName M (gdAt M i 1)) = some (w (gdAt M i 5)) := by
  obtain ⟨hc, -, -⟩ := own_home h hf hP F K hj (by omega) (by omega)
  obtain ⟨hs, -, -⟩ := safe_at h hf F hj hc
  have hr : 0 < (declOf M w i).infos.length := by rw [infos_length, size]; split <;> omega
  have e := infoAt_get h hi hr
  rw [Nat.add_zero] at e
  have q : (infoAt M w (gdAt M i 1)).2 = .plain (plainOf M w (gdAt M i 1)) (if gdAt M i 0 = 3 then
      .opaque (plainOf M w (gdAt M i 1)).params (plainOf M w (gdAt M i 1)).type else .thm (plainOf M w (gdAt M i 1)).params (plainOf M w (gdAt M i 1)).type)
      (some (w (gdAt M i 5))) := by
    rw [e]; rcases hg with g | g <;> simp [declOf, g, hc, Decl.infos]
  exact (hP.plain (q ▸ hs)).2

include hf hP F K in
theorem covered {c : Name} (hc : c ∈ Φ.safe) : ∃ r ≤ rowsEnd M, ownRecord M r = some c := by
  obtain ⟨rr, hr⟩ := Table.mem_safe.mp hc
  have hh := Φ.home_of_mem hr (hP.own_name hr)
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ f.safe, i.name = c := by
    rcases hP.mem_lines.mp hr with ⟨i, hi, ls, e1, e2⟩ | ⟨hq, e⟩
    · cases i with
      | plain c d p =>
        cases e1
        simp only [List.mem_singleton, Prod.mk.injEq] at e2
        exact ⟨_, hi, e2.1.symm⟩
      | type t =>
        simp only [Info.lines] at e1
        split at e1
        · obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp e1
          simp only [List.mem_singleton, Prod.mk.injEq] at e2
          exact ⟨_, hi, e2.1.symm⟩
        · cases e1; cases e2
      | _ => cases e1; cases e2
    · cases e
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hq
      obtain ⟨i, hi, hk⟩ := List.mem_filterMap.mp hx
      obtain ⟨j, hj, hc, -, ei⟩ := index h hf hi
      obtain ⟨q, hq, eq, -, -, hm⟩ := decl_at h hf F hj
      have s := h.small.2.1
      have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      have g : gdAt M q 0 = 1 := by
        refine quot_kind.mpr ⟨_, hm, ?_⟩
        rw [ei]
        cases i with
        | quot c k => exact ⟨c, k, rfl⟩
        | _ => cases hk
      have out := (K.on _ ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)).out
      have e93 := V_gd (M := M) (a := 93) (V M 98 (.ofNat 32 j)) rfl (by decide)
      rw [if_pos (show V M 93 (V M 98 (.ofNat 32 j)) = 1 from word_eq (k := 1) (by decide) (by rw [e93, eq, g]))] at out
      exact present_safe h hf F out.1
  obtain ⟨j, hj, hf', hn, -⟩ := index h hf hi
  exact ⟨j + 1, hj, by rw [own_row h hf hP F K hj hf' (by rw [hn]; exact hh), hn]⟩

include hf hP F K in
theorem stated {nm : Nat → Name} {G : Ghost} (R : Reads M nm G) (P : Points M ci) (B : Brought M w ci G) {C : Fixed Φ} (hr : C.record = ownRecord M) (hk : C.rank = rowOf M)
    (ho : C.out = outAt M) (hp : C.pf = f.proof) :
    (∀ a c, G.name a = some c → ci a ≠ 0 → Φ.home c ∈ Φ.safe ∧ C.rank (Φ.home c) ≤ ci a ∧
      (C.out (Φ.home c) = true ↔ rd M .co (ci a) ≠ 0)) ∧
    (∀ a c, G.name a = some c → ci a ≠ 0 → ∃ A, Φ.typeOf c = some (namesAt nm M (rd M .cl (ci a)), A) ∧
      G.term (rd M .ct (ci a)) = some A) ∧
    (∀ r ≤ rowsEnd M, rd M .ck r ≠ 0 → rd M .ck r ≠ 8 → (C.record (r % 2 ^ 32)).isSome) ∧
    ∀ r c, C.record r = some c → r < 2 ^ 32 ∧ C.rank c = r ∧ (C.out c = true ↔ rd M .co r ≠ 0) ∧
      (ci (gcAt M (r - 1) 0) = r → RowIs nm C M G r c) := by
  have s := h.small.2.1
  have s0 := h.small.1
  have v1 (j : Nat) (hj : j < constCount M) : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have co (j : Nat) (hj : j < constCount M) : (V M 124 (.ofNat 32 (j + 1))).toNat = rd M .co (j + 1) := by
    rw [col (c := .co) rfl rfl, v1 j hj]
  have point (a : Nat) (c : Name) (hn : G.name a = some c) (h0 : ci a ≠ 0) :
      ∃ j < constCount M, ci a = j + 1 ∧ flag M j 0 = false ∧ c = constName M j ∧ gcAt M j 0 = a := by
    rw [R.name] at hn
    split at hn
    · next ha =>
      cases hn
      obtain ⟨j, hj, e, hc, ea⟩ := P.lead a ha h0
      exact ⟨j, hj, e, hc, by rw [constName, ← ea], ea.symm⟩
    · cases hn
  refine ⟨fun a c hn h0 => ?_, fun a c hn h0 => ?_, fun r hr' h0 h8 => ?_, fun r c hc => ?_⟩
  · obtain ⟨j, hj, e, hc, rfl, -⟩ := point a c hn h0
    obtain ⟨k, hk1, e1, le, e2, -⟩ := home_row h hf hP F K hj hc
    obtain ⟨hs, hcon, -⟩ := safe_at h hf F hj hc
    obtain ⟨x, hx, hx'⟩ := hP.home_line hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Φ.home_of_mem hx (by have := hx'; rwa [Info.name, hcon] at this)]
      exact Table.mem_safe.mpr ⟨_, hx⟩
    · rw [e1, hk, rowOf_const h F hk1, e]; omega
    · rw [e1, ho, outAt, rowOf_const h F hk1, e, ← co k hk1, ← co j hj, e2]; simp
  · obtain ⟨j, hj, e, hc, rfl, ea⟩ := point a c hn h0
    obtain ⟨hs, hcon, -⟩ := safe_at h hf F hj hc
    obtain ⟨h1, h2⟩ := head_at h hf F K R B hj hc (ea ▸ e)
    have := hP.typeOf hs
    rw [Info.name, hcon] at this
    rw [e]
    exact ⟨_, by rw [h1]; exact this, h2⟩
  · have hr' : r ≤ constCount M := hr'
    have r0 : r ≠ 0 := by
      rintro rfl
      have := col (M := M) (a := 120) (c := .ck) rfl rfl 0
      rw [K.row0] at this
      exact h0 this.symm
    rw [Nat.mod_eq_of_lt (by omega), hr, ownRecord, if_pos ⟨r0, hr', h0, h8⟩]; rfl
  · rw [hr, ownRecord] at hc
    split at hc
    · next hs =>
      obtain ⟨h1, h2, h3, h4⟩ := hs
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      cases hc
      have hj : j < constCount M := by omega
      refine ⟨by omega, by rw [hk, rowOf_const h F hj], ?_, fun hc => row_at h hf hP F K R B hp hj h3 h4 (by simpa using hc)⟩
      rw [ho, outAt, rowOf_const h F hj]; simp
    · cases hc

end

end Soulgem.GateR
