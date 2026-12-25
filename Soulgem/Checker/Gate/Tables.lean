module

public import Soulgem.Checker.Gate.Cells
public import Soulgem.Theory.Gate.GateHome
public import Soulgem.Checker.Report.ReportOk

@[expose] public section

namespace Soulgem.GateR

open R

variable {M : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table}

abbrev constName (M : Mem) (j : Nat) : Name := nameOf M (gcAt M j 0)

def rowOf (M : Mem) (c : Name) : Nat := (List.range (constCount M)).findIdx (fun j => constName M j == c) + 1

def recordAt (Φ : Table) (M : Mem) (r : Nat) : Option Name :=
  if r ≠ 0 ∧ r ≤ constCount M ∧ flag M (r - 1) 0 = false then some (Φ.home (constName M (r - 1))) else none

def outAt (M : Mem) (c : Name) : Bool := rd M .co (rowOf M c) != 0

def base (M : Mem) : Layout.Base where
  name i := if i ≤ lastName M then some (nameOf M i) else none
  level i := if i < levelCount M ∧ i < 2 ^ 31 then some (levelOf M i) else none
  list o := if o < 2 ^ 27 ∧ ∀ i ∈ items M o, i < levelCount M then some ((items M o).map (levelOf M)) else none

theorem tree_T {t : Nat} (h : Wf M t) : Layout.T (base M) M t (treeOf M t) := by
  have big (t : Nat) := nd_lt (M := M) t
  induction h with
  | @pair t _ h1 h2 h3 _ _ ih1 ih2 =>
    rw [treeOf]
    simp only [h2, h3, ite_true]
    have e : left (rd M .nd t) = rd M .nd t / 2 ^ 31 % 2 ^ 31 := rfl
    rw [e] at ih1 ⊢
    obtain h | h | h : rd M .nd t / 2 ^ 62 = 0 ∨ rd M .nd t / 2 ^ 62 = 1 ∨ rd M .nd t / 2 ^ 62 = 2 := by omega
    · rw [if_pos h]; exact .app (by omega) ih1 ih2
    · rw [if_neg (by omega), if_pos h]; exact .lam h ih1 ih2
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]; exact .pi h ih1 ih2
  | @letE t _ h => exact .other (by omega)
  | @proj t _ h => exact .other (by omega)
  | @leaf t _ h h1 h2 hl =>
    by_cases k : 51 ≤ rd M .nd t / 2 ^ 58
    · exact .other k
    rw [treeOf]
    simp only [show ¬ rd M .nd t / 2 ^ 62 = 0 by omega, show ¬ rd M .nd t / 2 ^ 62 = 1 by omega,
      show ¬ rd M .nd t / 2 ^ 62 = 2 by omega, h1, h2, ite_false]
    have hr : row (rd M .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have e : row (rd M .nd t) = rd M .nd t / 2 ^ 27 % 2 ^ 31 := rfl
    obtain ⟨-, l1, l2, _⟩ := hl
    unfold leafOf
    obtain h | h | h : rd M .nd t / 2 ^ 58 = 48 ∨ rd M .nd t / 2 ^ 58 = 49 ∨ rd M .nd t / 2 ^ 58 = 50 := by omega
    · rw [if_pos h]; exact .bvar h
    · rw [if_neg (by omega), if_pos h]
      exact .sort h (by rw [← e]; simp only [base]; rw [if_pos ⟨l1 h, hr⟩])
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]
      obtain ⟨l2, l3⟩ := l2 h
      refine .const h (by rw [← e]; simp only [base]; rw [if_pos l2]) ?_
      simp only [base]
      rw [if_pos ⟨Nat.mod_lt _ (by decide), l3⟩]

section
variable (h : Stores M w ds)
include h

theorem spelled (h0 : rd M .nm 0 = 0) : ∀ i ≤ lastName M, Layout.Spelled M i (nameOf M i) := by
  intro i
  have s := h.small.1
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have v (a k : Nat) (hp : Layout.place a = (.nm, 2, k)) (hk : k < 4) : Layout.view M a i = rd M .nm (4 * i + k) := by
      simp only [Layout.view, hp]
      congr 1
      omega
    have v0 := v 80 0 rfl (by decide)
    have v1 := v 81 1 rfl (by decide)
    have v2 := v 82 2 rfl (by decide)
    have v3 := v 83 3 rfl (by decide)
    by_cases z : i = 0
    · subst z
      rw [h.anonymous]
      exact .anonymous (v0.trans h0)
    obtain ⟨h1, h2⟩ := h.names i (by omega) hi
    have hp := ih _ h1 (by omega)
    rw [← v1] at hp
    rw [nameOf]
    simp only [h1, ite_true]
    rw [← v1]
    rcases h2 with h2 | ⟨h2, h3⟩
    · rw [ite_eq_right (by omega), ite_eq_left h2, ← v2]
      exact .num (v0.trans h2) hp
    · rw [ite_eq_left h2]
      refine .str (v0.trans h2) hp ?_
      rw [v2, v3]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h3
      have e : t.toByteArray = ⟨(bytesOf M (rd M .nm (4 * i + 2)) (rd M .nm (4 * i + 3))).toArray⟩ := by
        unfold String.fromUTF8? at ht
        split at ht
        · cases ht; rfl
        · cases ht
      rw [textOf, ht, Option.getD_some, e]
      simp [bytesOf, Layout.bytesAt, Layout.view, Layout.place, rd]

end

section
variable (h : Stores M w ds) (hf : f.decls = ds) (hP : Passed f Φ)
  (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)

theorem gl119 (k : Nat) (hk : k < 2 ^ 31) (hs : rd M .gl (k + 144) < 2 ^ 32) :
    (V M 119 (.ofNat 32 k)).toNat = rd M .gl (k + 144) := by
  rw [V119, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt hs]

include h

theorem sizes : (V M 119 0).toNat = lastName M ∧ (V M 119 1).toNat = constCount M ∧ (V M 119 2).toNat = declCount M := by
  have ⟨s0, s1, s2⟩ := h.small
  exact ⟨gl119 0 (by decide) (Nat.lt_trans s0 (by decide)), gl119 1 (by decide) (Nat.lt_trans s1 (by decide)),
    gl119 2 (by decide) (Nat.lt_trans s2 (by decide))⟩

theorem lt_count {j : RO.Word} : j < V M 119 1 ↔ j.toNat < constCount M := by
  rw [BitVec.lt_def, (sizes h).2.1]

include F in
theorem home_at {j : RO.Word} (hj : j.toNat < constCount M) : (V M 98 j).toNat < declCount M ∧
    ∃ r < size M (V M 98 j).toNat, j.toNat = gdAt M (V M 98 j).toNat 1 + r := by
  obtain ⟨h1, h2, h3⟩ := (F.owner j ((lt_count h).mpr hj)).decl
  have hi : (V M 98 j).toNat < declCount M := by rw [BitVec.lt_def, (sizes h).2.2] at h1; exact h1
  have e1 := V_gd (M := M) (a := 94) (V M 98 j) rfl (by decide)
  have w := (h.wf _ hi).next
  have e2 := V106 (M := M) (V M 98 j) (by omega)
  rw [BitVec.lt_def, e1] at h2
  rw [BitVec.lt_def, e2, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1]; omega), e1] at h3
  exact ⟨hi, j.toNat - gdAt M (V M 98 j).toNat 1, by omega, by omega⟩

include F in
theorem name_inj {j k : Nat} (hj : j < constCount M) (hk : k < constCount M) (e : constName M j = constName M k) : j = k := by
  have s := h.small.2.1
  have v (j : Nat) (hj : j < constCount M) : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have b (j : Nat) (hj : j < constCount M) := F.back (.ofNat 32 j) ((lt_count h).mpr (by rwa [v j hj]))
  have g (j : Nat) (hj : j < constCount M) : (V M 66 (.ofNat 32 j)).toNat = gcAt M j 0 := by
    rw [V_gc _ rfl (by decide), v j hj]
  have := F.injective _ _ (BitVec.le_def.mp (b j hj).1) (BitVec.le_def.mp (b k hk).1) (by rw [g j hj, g k hk]; exact e)
  have := (b j hj).2.symm.trans ((congrArg _ this).trans (b k hk).2)
  rw [← v j hj, ← v k hk, this]

include F in
theorem rowOf_const {j : Nat} (hj : j < constCount M) : rowOf M (constName M j) = j + 1 := by
  have : (List.range (constCount M)).findIdx (fun k => constName M k == constName M j) = j := by
    refine (List.findIdx_eq (by simpa using hj)).mpr ⟨by simp, fun k hk => ?_⟩
    simp only [List.getElem_range, beq_eq_false_iff_ne, ne_eq]
    exact fun e => absurd (name_inj h F (by omega) hj e) (by omega)
  rw [rowOf, this]

theorem info_name {j : Nat} (hj : j < constCount M) : (infoAt M w j).2.name = constName M j ∧ gcAt M j 0 ≤ lastName M :=
  (entry_at h hj).name

theorem mem_decls {i : Nat} (hi : i < declCount M) : declOf M w i ∈ ds := by
  rw [h.decls]; exact List.mem_map_of_mem (List.mem_range.mpr hi)

theorem info_mem {i r : Nat} (hi : i < declCount M) (hr : r < size M i) :
    infoAt M w (gdAt M i 1 + r) ∈ (declOf M w i).infos := by
  rw [infoAt_get h hi (by rwa [infos_length])]; exact List.getElem_mem _

theorem info_head {i : Nat} (hi : i < declCount M) (hs : 0 < size M i) :
    (declOf M w i).infos.head? = some (infoAt M w (gdAt M i 1)) := by
  have := infoAt_get h hi (r := 0) (by rwa [infos_length])
  rw [Nat.add_zero] at this
  rw [this, List.head?_eq_getElem?, List.getElem?_eq_getElem]

omit h in
theorem quot_kind {i : Nat} : gdAt M i 0 = 1 ↔ ∃ x ∈ (declOf M w i).infos, ∃ c k, x.2 = .quot c k := by
  constructor
  · intro e
    simp [declOf, e, Decl.infos]
  · rintro ⟨x, hx, c, k, e⟩
    unfold declOf at hx
    simp only at hx
    split at hx
    · simp [Decl.infos] at hx; subst hx; cases e
    split at hx
    · assumption
    split at hx
    · simp only [Decl.infos, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases e
    split at hx
    · simp [Decl.infos] at hx; subst hx; cases e
    split at hx
    · simp [Decl.infos] at hx; subst hx; cases e
    · simp [Decl.infos] at hx; subst hx; cases e

theorem size_pos {i r : Nat} (hr : r < size M i) : 0 < size M i := by omega

theorem checked {j : Nat} (hj : j < constCount M) : V M 70 (.ofNat 32 j) = 0 ↔ flag M j 0 = true := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have e := V70 (M := M) (.ofNat 32 j)
  rw [v, ← (entry_at h hj).kind] at e
  constructor
  · intro z
    rw [z] at e
    split at e
    · assumption
    · generalize (infoAt M w j).2 = i at e
      cases i <;> cases e
  · intro z
    rw [if_pos z] at e
    exact BitVec.eq_of_toNat_eq e

include hf hP F K in
theorem home_row {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) :
    ∃ k < constCount M, Φ.home (constName M j) = constName M k ∧
      (k ≤ j ∧ (V M 124 (.ofNat 32 (j + 1)) = V M 124 (.ofNat 32 (k + 1))) ∧
      (gdAt M (V M 98 (.ofNat 32 j)).toNat 0 ≠ 1 → k = gdAt M (V M 98 (.ofNat 32 j)).toNat 1) ∧
      (gdAt M (V M 98 (.ofNat 32 j)).toNat 0 = 1 → k = (V M 119 12).toNat ∧ constName M k = `Quot)) := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have succ (k : RO.Word) : k + 1 = .ofNat 32 (k.toNat + 1) := BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨hi, r, hr, e⟩ := home_at h F (j := .ofNat 32 j) (by rwa [v])
  have R := K.on (.ofNat 32 j) ((lt_count h).mpr (by rwa [v])) (by
    rw [ne_eq, checked h hj, hc]; decide)
  rw [v] at e
  generalize V M 98 (.ofNat 32 j) = I at *
  have hm := info_mem h hi hr
  rw [← e] at hm
  have hmark : (infoAt M w j).1 = true := by rw [(entry_at h hj).mark, hc]; rfl
  obtain ⟨q, rr, h1, h2, h3⟩ := hP.first_line (hf ▸ mem_decls h hi) (i := (infoAt M w j).2) (by rw [← hmark]; exact hm)
  rw [(info_name h hj).1] at h2
  have hq := Φ.home_of_mem h1 h2
  have e93 := V_gd (M := M) (a := 93) I rfl (by decide)
  have e94 := V_gd (M := M) (a := 94) I rfl (by decide)
  have out := R.out
  rcases h3 with ⟨⟨c, k, hk⟩, rfl, rfl⟩ | ⟨hk, hne, y, hy, hyq⟩
  · have g : gdAt M I.toNat 0 = 1 := quot_kind.mpr ⟨_, hm, c, k, hk⟩
    rw [if_pos (show V M 93 I = 1 from word_eq (k := 1) (by decide) (e93.trans g))] at out
    obtain ⟨⟨o1, o2, o3⟩, o0, o4⟩ := out
    have o1 : (V M 119 12).toNat < constCount M := (lt_count h).mp o1
    have o2 : constName M (V M 119 12).toNat = `Quot := by
      have : (V M 66 (V M 119 12)).toNat = gcAt M (V M 119 12).toNat 0 := V_gc _ rfl (by decide)
      rw [constName, ← this]; exact o2
    refine ⟨_, o1, hq.trans o2.symm, by rw [BitVec.le_def, v] at o0; exact o0, ?_, fun h => absurd g h, fun _ => ⟨rfl, o2⟩⟩
    rw [← succ, ← o4, succ, v]
  · have g : gdAt M I.toNat 0 ≠ 1 := fun g => by
      obtain ⟨x, hx, c, k, hk'⟩ := quot_kind (w := w).mp g
      have : size M I.toNat = 1 := by simp [size, g]
      rw [info_head h hi (size_pos h hr)] at hy
      cases hy
      have r0 : r = 0 := by omega
      subst r0
      have l := infos_length (M := M) (w := w) I.toNat
      rw [this] at l
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp l
      rw [ha] at hx hm
      rw [List.mem_singleton] at hx hm
      exact hk c k (by rw [hm, ← hx, hk'])
    rw [if_neg (fun e => g (e93.symm.trans (congrArg BitVec.toNat e)))] at out
    have fl : gdAt M I.toNat 1 < constCount M := by omega
    rw [info_head h hi (size_pos h hr)] at hy
    cases hy
    refine ⟨_, fl, ?_, by omega, ?_, fun _ => rfl, fun h => absurd h g⟩
    · rw [hq, ← (info_name h fl).1]; exact hyq.symm
    · rw [← e94, ← succ, ← out, succ, v]

omit h in
theorem col {a : Nat} {c : Col} (e : arrays a = .load c GateR.i) (hc : c.size = 2 ^ 32) (j : RO.Word) :
    (V M a j).toNat = rd M c j.toNat := by
  rw [V_toNat, e]
  exact Nat.mod_eq_of_lt (hc ▸ rd_lt M c _)

omit h in
theorem gl127 {k : Nat} (hk : k < 2 ^ 31) : (V M 127 (.ofNat 32 k)).toNat = rd M .gl (k + 128) % 2 ^ 32 := by
  rw [V_toNat, show arrays 127 = .load .gl (.add i (n 128)) from rfl]
  simp only [i, n, Exp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k + 128) (by omega)]

omit h in
theorem view_own {k : Nat} (hk : k < 2 ^ 31) : Layout.view M 85 k = rd M .gl (k + 128) := by
  simp only [Layout.view, Layout.place]
  congr 1
  omega

omit h in
theorem items_of {o k : Nat} (e : rd M .dw o = k) : items M o = (List.range k).map fun j => rd M .dw (o + 1 + j) := by
  rw [items, e]

include K in
theorem owns : Layout.Owns (base M) M f.Usual where
  none := by
    have e : rd M .dw 0 = 0 := by have := V84 (M := M) 0; rw [K.none] at this; exact this.symm
    simp [base, items_of e]
  one us hu := by
    simp only [base, view_own (M := M) (k := 6) (by decide)] at hu
    split at hu
    · next hs =>
      cases hu
      have g := gl127 (M := M) (k := 6) (by decide)
      rw [Nat.mod_eq_of_lt (by omega)] at g
      obtain ⟨h1, h2⟩ := K.one (by rw [show (6 : RO.Word) = .ofNat 32 6 from rfl, g]; exact hs.1)
      rw [show (6 : RO.Word) = .ofNat 32 6 from rfl] at h1 h2
      have e : rd M .dw (rd M .gl (6 + 128)) = 1 := by
        have := V84 (M := M) (V M 127 (.ofNat 32 6))
        rw [h1, g] at this; exact this.symm
      refine h2 _ ?_
      rw [items_of e, List.map_map, (sizes h).1]
      refine levelsAt h (s := rd M .gl (6 + 128) + 1) ?_ fun i hi => hs.2 _ ?_
      · rw [BitVec.toNat_add, g]; rfl
      · rw [items_of e]; exact List.mem_map_of_mem (List.mem_range.mpr hi)
    · cases hu
  zero l hl := by
    simp only [base, view_own (M := M) (k := 7) (by decide)] at hl
    split at hl
    · next hs =>
      cases hl
      have g := gl127 (M := M) (k := 7) (by decide)
      rw [Nat.mod_eq_of_lt (by omega)] at g
      have z := K.zero
      rw [show (7 : RO.Word) = .ofNat 32 7 from rfl] at z
      have := V80 (M := M) (V M 127 (.ofNat 32 7))
      rw [z, g] at this
      split at this
      · next e => rw [e, levelOf]; simp
      · exact absurd this (by simp)
    · cases hl
  name k c hc c' hc' := by
    have hk : k < 6 := (List.getElem?_eq_some_iff.mp hc).1
    simp only [base, view_own (M := M) (k := k) (by omega)] at hc'
    split at hc'
    · next hs =>
      cases hc'
      have s := h.small.1
      have g := gl127 (M := M) (k := k) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at g
      have hx : (k, c) ∈ GateW.ownIds := by
        have : ∀ k < 6, ∀ c, Layout.ownNames[k]? = some c → (k, c) ∈ GateW.ownIds := by
          intro k hk c hc
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc <;> simp [GateW.ownIds]
        exact this k hk c hc
      have := K.own _ hx (by rw [g, (sizes h).1]; exact hs)
      rwa [g] at this
    · cases hc'

include hf F in
theorem decl_at {j : Nat} (hj : j < constCount M) : ∃ i < declCount M, (V M 98 (.ofNat 32 j)).toNat = i ∧
    declOf M w i ∈ f.decls ∧ (∃ r < size M i, j = gdAt M i 1 + r) ∧ infoAt M w j ∈ (declOf M w i).infos := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  obtain ⟨hi, r, hr, e⟩ := home_at h F (j := .ofNat 32 j) (by rwa [v])
  rw [v] at e
  exact ⟨_, hi, rfl, hf ▸ mem_decls h hi, ⟨r, hr, e⟩, by have := info_mem h hi hr; rwa [← e] at this⟩

omit h in
theorem type_held {j i r : RO.Word} {n nc : RO.Word} {N : Nat → Name} (R : GateW.RowAt (V M) n nc N j i r)
    (low : gcAt M j.toNat 6 < 2 ^ 31) : V M 122 r = V M 88 j := by
  refine R.place.elim (fun p => p.2.1) fun p => absurd ?_ p.1
  rw [BitVec.lt_def, V_gc _ rfl (by decide)]; exact low

theorem info_flag {j : Nat} (hj : j < constCount M) : (infoAt M w j).1 = !flag M j 0 := (entry_at h hj).mark

include hf hP F K in
theorem tables {b : Bytes} (hb : rd M .gl 137 = b.length) :
    Arrays (Φ := Φ) (recordAt Φ M) (outAt M) M f b (base M) (fun i => constName M i) (fun r => treeOf M (gcAt M (r - 1) 6)) := by
  have s := h.small.2.1
  have v (j : Nat) (hj : j < constCount M) : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 (j : Nat) (hj : j < constCount M) : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs (j : Nat) : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  have co (j : Nat) (hj : j < constCount M) : (V M 124 (.ofNat 32 (j + 1))).toNat = rd M .co (j + 1) := by
    rw [col (c := .co) rfl rfl, v1 j hj]
  have count : Layout.view M 88 8 = constCount M := rfl
  have ent (i : Nat) (hi : i < constCount M) : Layout.view M 86 i = gcAt M i 0 := by
    simp only [Layout.view, Layout.place, gcAt]
    congr 1
    omega
  have rec_ (j : Nat) (hj : j < constCount M) (hc : flag M j 0 = false) :
      recordAt Φ M (j + 1) = some (Φ.home (constName M j)) := by
    simp only [recordAt, Nat.add_sub_cancel]
    rw [if_pos ⟨by omega, by omega, hc⟩]
  have off (j : Nat) (hj : j < constCount M) (hc : flag M j 0 = true) := K.off (.ofNat 32 j)
    ((lt_count h).mpr (by rwa [v j hj])) ((checked h hj).mpr hc)
  refine { own := owns h K, outside := ?_, stated := ?_, entry := ?_, cover := ?_, decl := ?_, length := hb }
  · intro r c hr
    simp only [recordAt] at hr
    split at hr
    · next hs =>
      obtain ⟨h1, h2, h3⟩ := hs
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr h3
      cases hr
      obtain ⟨k, hk, e1, -, e2, -⟩ := home_row h hf hP F K (j := j) (by omega) h3
      rw [e1, outAt, rowOf_const h F hk, ← co k hk, ← co j (by omega), e2]
      simp
    · cases hr
  · intro r hr hk ht
    rw [count] at hr
    have r0 : r ≠ 0 := by
      rintro rfl
      have := col (M := M) (a := 120) (c := .ck) rfl rfl 0
      rw [K.row0] at this
      exact absurd (this.trans hk) (by decide)
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have hj : j < constCount M := by omega
    have hk' : V M 120 (.ofNat 32 (j + 1)) = 1 :=
      word_eq (k := 1) (by decide) (by rw [col (c := .ck) rfl rfl, v1 j hj]; exact hk)
    have hc : flag M j 0 = false := by
      cases hc : flag M j 0 with
      | false => rfl
      | true => have := (off j hj hc).1; rw [vs, hk'] at this; exact absurd this (by decide)
    obtain ⟨i, hi, ei, hd, ⟨q, hq, e⟩, hm⟩ := decl_at h hf F hj
    have R := K.on (.ofNat 32 j) ((lt_count h).mpr (by rwa [v j hj])) (by rw [ne_eq, checked h hj, hc]; decide)
    have kind := R.kind
    rw [GateW.KindAt, vs, hk'] at kind
    have g : gdAt M i 0 = 4 := by
      have : V M 93 (V M 98 (.ofNat 32 j)) = 4 := by
        rcases kind with k | k | k | k | k | k | k | k
        · exact absurd k.1 (by decide)
        · exact absurd k.2.1 (by decide)
        · exact absurd k.2.1 (by decide)
        · exact absurd k.2.1 (by decide)
        · exact absurd k.2.1 (by decide)
        · exact absurd k.2.1 (by decide)
        · exact k.1
        · exact absurd k.2.1 (by decide)
      have e93 := V_gd (M := M) (a := 93) (V M 98 (.ofNat 32 j)) rfl (by decide)
      rw [this, ei] at e93
      exact e93.symm
    have q0 : j = gdAt M i 1 := by have : size M i = 1 := by simp [size, g]
                                   omega
    have ed : declOf M w i = .thm (plainOf M w j) (w (gdAt M i 5)) (namesOf M (gcAt M j 3)) := by simp [declOf, g, ← q0]
    have low : gcAt M j 6 < 2 ^ 31 := by
      rw [Layout.Kept, show (j + 1 + 2 ^ 64 - 1) % 2 ^ 64 = j by omega] at ht
      have : Layout.view M 87 j = gcAt M j 6 := by simp only [Layout.view, Layout.place, gcAt]; congr 1; omega
      omega
    rw [plainOf_low low] at ed
    have wf := (h.wf i hi).type (by omega)
    rw [← q0] at wf
    have wf := (wf low).2
    obtain ⟨k, hk1, e1, -, -, e3, -⟩ := home_row h hf hP F K hj hc
    rw [ei] at e3
    have ek : k = j := (e3 (by omega)).trans q0.symm
    refine ⟨constOf M j, w (gdAt M i 5), _, ed ▸ hd, ?_, rfl, ?_⟩
    · rw [rec_ j hj hc, e1, ek]; rfl
    · have ty := congrArg BitVec.toNat (type_held R (by rwa [v j hj]))
      rw [vs, col (c := .ct) rfl rfl, v1 j hj, V_gc _ rfl (by decide), v j hj] at ty
      rw [ty]
      exact tree_T wf
  · intro i hi
    intros
    rw [count] at hi
    rw [ent i hi]
    have n0 : rd M .nm 0 = 0 := by
      have e := congrArg BitVec.toNat K.name0
      have l := nm_lt (M := M) 0
      rw [BitVec.toNat_add, V_toNat, show arrays 61 = .sub (cell .nm 2 0) (n 1) from rfl, Exp.eval,
        cell_eval _ (by decide) (by decide)] at e
      change ((rd M .nm 0 + 2 ^ 64 - 1) % 2 ^ 64 % 2 ^ 32 + 1) % 2 ^ 32 = 0 at e
      omega
    exact spelled h n0 _ (info_name h hi).2
  · intro d hd a ha
    rw [Decl.names, ← Decl.infos_consts] at ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    rw [hf, h.decls] at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hi := List.mem_range.mp hi
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have e := infoAt_get h hi hr
    rw [infos_length] at hr
    have l := first_le h (i := i + 1) hi
    rw [(h.wf i hi).next] at l
    exact ⟨gdAt M i 1 + r, by rw [count]; omega, by rw [← e]; exact (info_name h (by omega)).1.symm⟩
  · intro j hj
    rw [count] at hj
    obtain ⟨i, hi, ei, hd, -, hm⟩ := decl_at h hf F hj
    have hx : (infoAt M w j).2.const ∈ (declOf M w i).consts := by
      rw [Decl.infos_const]; exact List.mem_map_of_mem hm
    have hn : (infoAt M w j).2.const.name = constName M j := (info_name h hj).1
    refine ⟨_, hd, hn ▸ Decl.const_name hx, ?_⟩
    split
    · next hs =>
      have := Decl.infos_safe hs _ hm
      rw [info_flag h hj] at this
      exact ⟨_, hx, by rw [hn]; exact rec_ j hj (by simpa using this)⟩
    · next hs =>
      have := hP.single.pure _ hd (by simpa using hs) _ hm
      rw [info_flag h hj] at this
      have := (off j hj (by simpa using this)).2
      rw [vs] at this
      intro e
      exact this (BitVec.eq_of_toNat_eq ((co j hj).trans e))

end

end Soulgem.GateR
