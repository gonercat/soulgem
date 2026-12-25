module

public import Soulgem.Checker.Recursors.RowFile

set_option autoImplicit true

/-! Rows of reduction with the right cells hold what reduction and inference ask of them. -/

@[expose] public section

namespace Soulgem.GateR.Red

open R Metalean

variable {M m : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table}

/-- Cell `k` of the row of constant `j`, and of rule `x`. -/
abbrev cellR (m : Mem) (j k : Nat) : Nat := rd m .rr (4 * (j + 1) + k)
abbrev cellU (m : Mem) (x k : Nat) : Nat := rd m .ru (4 * x + k)

/-- The row of `Quot.lift` or `Quot.ind`, and its rule for the constructor `q`. -/
structure QuotRow (M m : Mem) (j : Nat) : Prop where
  row : ∃ i < declCount M, gdAt M i 1 = j ∧ gdAt M i 0 = 1 ∧ (gdAt M i 5 = 2 ∧ cellR m j 0 = 6 ∧ cellR m j 1 = 5 ∨
    gdAt M i 5 = 3 ∧ cellR m j 0 = 5 ∧ cellR m j 1 = 4)
  tag : cellR m j 3 = 0
  rule : ∃ i < declCount M, gdAt M i 0 = 1 ∧ gdAt M i 5 = 1 ∧ gdAt M i 1 < j ∧ cellU m (cellR m j 2) 1 = gcAt M (gdAt M i 1) 0 ∧
    cellR m (gdAt M i 1) 3 / 2 = 3
  fields : cellU m (cellR m j 2) 2 = 1
  side : cellU m (cellR m j 2) 3 = 0

/-- What the row of constant `j` has to be, its rules lying below `x`. -/
structure RowOf (M m : Mem) (x j : Nat) : Prop where
  type : cellR m j 0 = 0 → cellR m j 1 ≠ 0 → TypeRow M j (cellR m j 1) (cellR m j 2) (cellR m j 3)
  rule : cellR m j 0 ≠ 0 → cellR m j 2 + gcAt M j 7 < x ∧
    RecursorRow M j (cellR m j 0) (cellR m j 1) (cellR m j 2) (cellR m j 3) (cellU m) ∨
      gcAt M j 1 = 5 ∧ cellR m j 2 < x ∧ QuotRow M m j

/-- The rows of reduction are filled from the file. -/
structure Filled (M m : Mem) : Prop where
  same : ∀ c, c ≠ .rr → c ≠ .ru → c ≠ .ci → ∀ i, rd m c i = rd M c i
  first : ∀ i < 4, rd m .rr i = 0
  rows : ∀ j < constCount M, RowOf M m (2 ^ 30) j
  owned : ∀ y < 2 ^ 30, cellU m y 0 ≠ 0 → ∃ j < constCount M, cellU m y 0 = gcAt M j 0 ∧ (cellR m j 0 ≠ 0 →
    gcAt M j 1 = 4 ∧ (∃ z < gcAt M j 7, y = cellR m j 2 + z) ∨ gcAt M j 1 = 5 ∧ y = cellR m j 2)
  values : ∀ j < constCount M, rd M .ck (j + 1) = 4 → rd M .cp (j + 1) ≠ 0 → Shut M (rd M .cp (j + 1) - 1)

theorem level_pos {a b : RawLevel} (H : ∀ (ℓ : Nat) (lv : Name → Level ℓ) (ν : Param ℓ → Nat), (b.eval lv).eval ν = 0 → (a.eval lv).eval ν = 0)
    (ha : ¬ LevelEq a .zero) : ¬ LevelEq b .zero := fun hb => ha fun {ℓ} lv => Level.ext fun ν => by
  rw [H ℓ lv ν (by rw [hb lv]; rfl)]; rfl

theorem not_zero {a : RawLevel} (h : (a.eval fun _ => Level.succ (.zero : Level 0)).eval (fun _ => 0) ≠ 0) : ¬ LevelEq a .zero := fun e =>
  h (by rw [e]; rfl)

theorem strip_add : ∀ {a b : Nat} {t u : Tree}, t.strip (a + b) = some u → ∃ r, t.strip a = some r ∧ r.strip b = some u
  | 0, b, _, _, e => ⟨_, rfl, by rwa [Nat.zero_add] at e⟩
  | a + 1, b, t, _, e => by
    rw [show a + 1 + b = a + b + 1 by omega] at e
    cases t with
    | pi A c => exact strip_add (t := c) e
    | _ => cases e

theorem cut_strip : ∀ {n : Nat} {t u : Tree}, t.strip n = some u → ∃ g, t.cut n = some (g, u)
  | 0, _, _, e => by cases e; exact ⟨_, rfl⟩
  | n + 1, .pi A b, _, e => by
    obtain ⟨g, hg⟩ := cut_strip (n := n) (t := b) e
    exact ⟨.pi A g, by rw [Tree.cut, hg]; rfl⟩

theorem shut_closed {t : Nat} (W : Wf M t) (s : Shut M t) : (treeOf M t).Closed := W.closed s

section
variable (h : Stores M w ds) (hf : f.decls = ds) (hP : Passed f Φ)
  (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)
include h hf hP F K

omit hf hP in
theorem back {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (low : gcAt M j 6 < 2 ^ 31) : rd M .ci (gcAt M j 0) = j + 1 := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have A := K.on (.ofNat 32 j) ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)
  have e := congrArg BitVec.toNat (A.place.elim (fun p => p.2.2) fun p => absurd (by rw [BitVec.lt_def, V_gc _ rfl (by decide), v]; exact low) p.1)
  rw [col (c := .ci) rfl rfl, V_gc _ rfl (by decide), v] at e
  rw [e]; simp; omega

omit hf hP in
theorem point {a : Nat} (ha : a ≤ lastName M) (h0 : rd M .ci a ≠ 0) :
    ∃ j < constCount M, rd M .ci a = j + 1 ∧ flag M j 0 = false ∧ a = gcAt M j 0 := by
  have s := h.small.2.1
  have s0 := h.small.1
  have va : (BitVec.ofNat 32 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have e := col (M := M) (a := 125) (c := .ci) rfl rfl (.ofNat 32 a)
  rw [va] at e
  obtain ⟨h1, h2, h3⟩ := K.name (.ofNat 32 a) (by rw [va, (sizes h).1]; exact ha) fun z => h0 (e.symm.trans (congrArg _ z))
  have h1 := (lt_count h).mp h1
  generalize hJ : V M 125 (.ofNat 32 a) - 1 = J at *
  have eJ : (BitVec.ofNat 32 J.toNat) = J := by simp
  have fl : flag M J.toNat 0 = false := by
    cases hc : flag M J.toNat 0 with
    | false => rfl
    | true => exact absurd (eJ ▸ (checked h h1).mpr hc) h3
  have ea : a = gcAt M J.toNat 0 := by
    have := congrArg BitVec.toNat h2
    rwa [V_gc _ rfl (by decide), va, eq_comm] at this
  refine ⟨_, h1, ?_, fl, ea⟩
  have l : rd M .ci a < 2 ^ 32 := rd_lt M .ci a
  have := congrArg BitVec.toNat hJ
  rw [BitVec.toNat_sub, e] at this
  change (2 ^ 32 - 1 + rd M .ci a) % 2 ^ 32 = _ at this
  omega

omit hf hP in
theorem points : Points M (rd M .ci) := ⟨fun _ => point h F K, fun _ => back h F K⟩

theorem rec_at {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (hk : gcAt M j 1 = 4) :
    ∃ b, Φ.decl (Φ.home (constName M j)) = some (.block b) ∧
      (b.recs.find? fun x => decide (x.name = constName M j)) = some (recOf M j) := by
  obtain ⟨i, hi, r, hr, e⟩ := owner h (Nat.le_refl _) (by rw [h.last]; exact hj)
  have wi : Within M i j := ⟨by omega, by omega⟩
  have g : gdAt M i 0 = 2 := by
    refine Classical.byContradiction fun g => ?_
    have := ((h.wf i hi).plain g).kind
    have r0 : r = 0 := by simp only [size, g, ite_false] at hr; omega
    rw [show gdAt M i 1 = j by omega] at this
    split at this <;> omega
  obtain ⟨b, h1, -, -, h4, -⟩ := block_at h hf hP F K hi g wi hc
  refine ⟨b, h1, ?_⟩
  obtain ⟨x, hx, ej⟩ := (block_range h hi g wi).2.2.mp hk
  have hm : recOf M j ∈ b.recs := h4.mem_iff.mpr (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, by rw [ej]⟩)
  cases hx : b.recs.find? fun x => decide (x.name = constName M j) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hx _ hm)
  | some y =>
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (h4.mem_iff.mp (List.mem_of_find?_eq_some hx))
    have hy' := List.mem_range.mp hy'
    have e : (recOf M (gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + y')).name = constName M j := by
      have := List.find?_some hx; exact of_decide_eq_true this
    have wy : Within M i (gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + y') := ⟨by omega, by simp only [size, g, ite_true]; omega⟩
    exact congrArg (some ∘ recOf M) (name_inj h F (wy.count h hi) hj e)

/-- The rule of recursor `j` for its constructor number `z`. -/
theorem rule_at {j : Nat} {c0 c1 c2 c3 ru} (H : RecursorRow M j c0 c1 c2 c3 ru) (hj : j < constCount M) (hc : flag M j 0 = false)
    {z : Nat} (hz : z < gcAt M j 7) : Φ.rule (constName M j) (nameOf M (grAt M (gcAt M j 4 + z) 0)) =
      some (recOf M j, ruleOf M (gcAt M j 4 + z)) := by
  obtain ⟨b, h1, h2⟩ := rec_at h hf hP F K hj hc H.kind
  simp only [Table.rule, h1, h2, Option.bind_some]
  have hm : ruleOf M (gcAt M j 4 + z) ∈ (recOf M j).rules := List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩
  cases hx : (recOf M j).rules.find? fun u => decide (u.ctor = nameOf M (grAt M (gcAt M j 4 + z) 0)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hx _ hm)
  | some y =>
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx)
    have e : (ruleOf M (gcAt M j 4 + y')).ctor = nameOf M (grAt M (gcAt M j 4 + z) 0) := by
      have := List.find?_some hx; exact of_decide_eq_true this
    obtain ⟨-, -, -, -, k, hk, k1, k2⟩ := H.rule z hz
    obtain ⟨-, -, -, -, k', hk', k1', k2'⟩ := H.rule y' (List.mem_range.mp hy')
    have := name_inj h F hk' hk (by rw [constName, constName, k1, k1']; exact e)
    subst this
    rw [show y' = z by omega]; rfl

theorem safe_type {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (low : gcAt M j 6 < 2 ^ 31) :
    Φ.typeOf (constName M j) = some ((constOf M j).params, (constOf M j).type) := by
  obtain ⟨h1, h2, -⟩ := safe_at h hf F hj hc
  have := hP.typeOf h1
  rwa [Info.name, h2, plainOf_low low] at this

omit hf hP in
/-- The value of a definition that a row names is that of its declaration. -/
theorem value_at {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (h0 : rd M .ck (j + 1) = 4) :
    ∃ i < declCount M, 4 < gdAt M i 0 ∧ gdAt M i 1 = j ∧ (gcAt M j 6 < 2 ^ 31 → gdAt M i 5 = rd M .cp (j + 1) - 1 ∧ gdAt M i 5 < 2 ^ 31) := by
  have s := h.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  have kind := (K.on _ ((lt_count h).mpr (by rwa [v])) (by rw [ne_eq, checked h hj, hc]; decide)).kind
  obtain ⟨hi, r, hr, er⟩ := home_at h F (j := .ofNat 32 j) (by rwa [v])
  rw [v] at er
  rw [vs, GateW.KindAt] at kind
  have ec : (V M 120 (.ofNat 32 (j + 1))).toNat = 4 := by rw [col (c := .ck) rfl rfl, v1, h0]
  have ecp : (V M 123 (.ofNat 32 (j + 1))).toNat = rd M .cp (j + 1) := by rw [col (c := .cp) rfl rfl, v1]
  have no {v : RO.Word} (h4 : v.toNat ≠ 4) (e : V M 120 (.ofNat 32 (j + 1)) = v) : False := h4 (e ▸ ec)
  rcases kind with k | k | k | k | k | k | k | k
  rotate_left 7
  · obtain ⟨k0, -, k1⟩ := k
    have g : gdAt M (V M 98 (.ofNat 32 j)).toNat 0 = 5 := by rw [← V_gd (M := M) (a := 93) _ rfl (by decide), k0]; rfl
    refine ⟨_, hi, by omega, by simp only [size, g, Nat.reduceEqDiff, ite_false] at hr; omega, fun low => ?_⟩
    obtain ⟨k2, k3, k4⟩ := k1.resolve_left fun k => k (by rw [BitVec.lt_def, V_gc _ rfl (by decide), v]; exact low)
    refine ⟨?_, by rwa [BitVec.lt_def, V_gd _ rfl (by decide)] at k4⟩
    · have e := congrArg BitVec.toNat k3
      have l : (V M 123 (.ofNat 32 (j + 1))).toNat ≠ 0 := fun e => k2 (BitVec.eq_of_toNat_eq e)
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.one_le_iff_ne_zero.mpr l), ecp, V_gd _ rfl (by decide)] at e
      exact e.symm
  all_goals first | exact (no (by decide) k.1).elim | exact (no (by decide) k.2.1).elim

variable {nm : Nat → Name} {G : Ghost} (Rd : Reads M nm G) (Fl : Filled M m) (Pt : Points M (rd m .ci)) (hp : Φ.Proper)

omit h hf hP F K in
theorem ru_eq (x : Nat) {i : Nat} (hi : i < 4) : ru m x i = cellU m (x % 2 ^ 30) i := rd_congr _ (by omega)

include Rd Fl Pt in
/-- A name with a nonzero row is that of a checked constant. -/
theorem row_of {a : Nat} {c : Name} (hn : G.name a = some c) : (∀ i < 4, rr m a i = 0) ∨ ∃ j < constCount M,
    flag M j 0 = false ∧ a = gcAt M j 0 ∧ c = constName M j ∧ (∀ i, rr m a i = cellR m j i) := by
  by_cases h0 : rd m .ci a = 0
  · left; intro i hi; rw [rr, h0, Nat.zero_mul, Nat.zero_add]; exact Fl.first i hi
  right
  rw [Rd.name] at hn
  split at hn
  · next ha =>
    cases hn
    obtain ⟨j, hj, e, hc, ea⟩ := Pt.lead a ha h0
    exact ⟨j, hj, hc, ea, by rw [ea], fun i => by rw [rr, e, Nat.mul_comm]⟩
  · cases hn

include Rd in
theorem name_of {a : Nat} (ha : a ≤ lastName M) : G.name a = some (nameOf M a) := by rw [Rd.name, ite_eq_left ha]

include Rd in
/-- The constructor that the row of a type names. -/
theorem type_ctor {j : Nat} {c1 c2 c3} (H : TypeRow M j c1 c2 c3) : ∃ b k, OneCtor Φ (constName M j) b (typeOf M j) (ctorOf M k) ∧
    b.nparams = c2 ∧ G.name (c1 - 1) = some (ctorOf M k).name ∧ (c3 / 2 ≠ 0 → c3 / 2 = (ctorOf M k).nfields + 1) := by
  obtain ⟨k, H1, e1, e2⟩ := H.one
  obtain ⟨b, h1, h2, -, h3, -⟩ := H1.ctor_ok h hf hP F K
  exact ⟨b, k, h1, h2, by rw [← e1]; exact name_of h hf hP F K Rd (info_name h h3).2, e2⟩

include h hf hP F K in
/-- The statement of a type with one constructor ends in the sort that the binders lead to. -/
theorem type_ends {j k np q t : Nat} (O : Of M j k np) (e : q = np + gcAt M j 9) (d : down M (gcAt M j 6) q = some t)
    (t1 : rd M .nd t / 2 ^ 58 = 49) {b : RawBlock} (hb : b.nparams = np) :
    (typeOf M j).Ends b (levelOf M (row (rd M .nd t))) := by
  obtain ⟨-, -, -, hj, -⟩ := O.ctor_ok h hf hP F K
  obtain ⟨-, w2⟩ := down_ok d ((info_kind h hj).1 O.type).2.type.2
  rw [tree_leaf (t := t) (by omega) (by omega) (by omega), leafOf, ite_eq_right (by omega), ite_eq_left t1, e] at w2
  obtain ⟨r, e1, e2⟩ := strip_add w2
  obtain ⟨g₁, c1⟩ := cut_strip e1
  obtain ⟨g₂, c2⟩ := cut_strip e2
  refine ⟨g₂, ?_⟩
  rw [hb]
  show ((treeOf M (gcAt M j 6)).cut np).bind (fun x => x.2.cut (gcAt M j 9)) = _
  rw [c1]; exact c2

include h hf hP F K in
theorem LargeSort.small {j k np : Nat} (H : LargeSort M j np) (O : One M j k np) (h9 : gcAt M j 9 = 0) {b : RawBlock}
    (hC : OneCtor Φ (constName M j) b (typeOf M j) (ctorOf M k)) (hb : b.nparams = np) : (typeOf M j).Small b := by
  obtain ⟨t, d, t1, t2⟩ := H
  exact .inr ⟨hC.one, h9, .inl ⟨_, type_ends h hf hP F K O.toOf (by omega) d t1 hb, t2⟩⟩

include h hf hP F K in
theorem IntoData.small {j k np : Nat} (H : IntoData M j) (O : One M j k np) (h9 : gcAt M j 9 = 0) {b : RawBlock}
    (hC : OneCtor Φ (constName M j) b (typeOf M j) (ctorOf M k)) : (typeOf M j).Small b := by
  obtain ⟨i, hi, hj, r, hr, k4, e⟩ := H
  have g := type_block h hi hj O.type
  obtain ⟨b', h1, -, -, h4, -⟩ := block_at h hf hP F K hi g hj O.checked
  cases hC.decl.symm.trans h1
  obtain ⟨x, hx, er⟩ := (block_range h hi g hr).2.2.mp k4
  refine .inr ⟨hC.one, h9, .inr ⟨recOf M r, h4.mem_iff.mpr (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, by rw [er]⟩), ?_⟩⟩
  simpa [recOf, typeOf, constOf, namesOf, items] using e

include h hf hP F K in
theorem EtaRow.has {j k np : Nat} (H : EtaRow M j np) (O : One M j k np) {b : RawBlock}
    (hC : OneCtor Φ (constName M j) b (typeOf M j) (ctorOf M k)) (hb : b.nparams = np) : (typeOf M j).HasEta b := by
  rcases H with ⟨h2, h5, h6⟩ | ⟨h2, h1, h9, H⟩
  · left; simp [IndType.flag, typeOf, h2, h5, h6]
  · exact .inr ⟨⟨flag M j 3, by simp [typeOf, h2]⟩, h1, H.elim (·.small h hf hP F K O h9 hC hb) (·.small h hf hP F K O h9 hC)⟩

include h hf hP F K in
theorem KRow.like {j k np : Nat} (H : KRow M j np) (O : Of M j k np) {b : RawBlock} (hb : b.nparams = np) :
    (typeOf M j).KLike b := by
  rcases H with ⟨h2, h4⟩ | ⟨t, d, t1, t2⟩
  · left; simp [IndType.flag, typeOf, h2, h4]
  · have := type_ends h hf hP F K O rfl d t1 hb
    rw [t2, show levelOf M 0 = .zero by rw [levelOf]; simp] at this
    exact .inr ⟨_, this, fun _ => rfl⟩

theorem rec_row {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) {c0 c1 c2 c3 ru} (H : RecursorRow M j c0 c1 c2 c3 ru) {a : Nat}
    (ha : ∀ i, rr m a i = cellR m j i) (e0 : cellR m j 0 = c0) (e1 : cellR m j 1 = c1) :
    ∃ t X, RecRow m Φ (constName M j) (recOf M j) (treeOf M (gcAt M j 6)) (treeOf M (left (rd M .nd t))) X (c1 + gcAt M j 9) a ∧
      SharedTerm M (left (rd M .nd t)) ∧ rd M .nd t / 2 ^ 62 = 2 ∧ down M (gcAt M j 6) (c1 + gcAt M j 9) = some t := by
  obtain ⟨t, d1, d2, d3, -⟩ := H.major
  obtain ⟨b, h1, -⟩ := rec_at h hf hP F K hj hc H.kind
  have wf := ((info_kind h hj).2.2.1 H.kind).2.type
  obtain ⟨w1, w2⟩ := down_ok d1 wf.2
  have le := down_le d1 wf.2
  have lt := wf.1
  have : left (rd M .nd t) < t ∧ right (rd M .nd t) < t ∧ Wf M (left (rd M .nd t)) := by
    cases w1 with
    | pair _ _ h2 h3 hl _ => exact ⟨h2, h3, hl⟩
    | letE _ k' => omega
    | proj _ k' => omega
    | leaf _ k' => omega
  obtain ⟨l1, l2, wl⟩ := this
  rw [tree_pi d3 l1 l2] at w2
  refine ⟨t, _, ⟨⟨⟨b, h1⟩, safe_type h hf hP F K hj hc (Nat.lt_trans wf.1 (by decide)), shut_closed wf.2 H.shut, w2⟩, ?_, ?_, ?_⟩, ⟨by omega, wl⟩, d3, d1⟩
  · rw [ha, e1, H.count]; rfl
  · rw [ha, e1]; rfl
  · rw [ha, e0, d2]

include Rd in
theorem rule_row {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (B : cellR m j 2 + gcAt M j 7 < 2 ^ 30)
    (H : RecursorRow M j (cellR m j 0) (cellR m j 1) (cellR m j 2) (cellR m j 3) (cellU m)) {x z : Nat} (hz : z < gcAt M j 7)
    (hx : x % 2 ^ 30 = cellR m j 2 + z) : RuleRow m G Φ (constName M j) (recOf M j) (nameOf M (grAt M (gcAt M j 4 + z) 0))
      (ruleOf M (gcAt M j 4 + z)) x := by
  obtain ⟨r1, r2, r3, r4, k, hk, r5, -⟩ := H.rule z hz
  obtain ⟨w1, w2⟩ := ((info_kind h hj).2.2.1 H.kind).2.rules z hz
  have e3 : ru m x 3 = grAt M (gcAt M j 4 + z) 2 + 1 := by rw [ru_eq x (by decide), hx]; exact r3
  exact { rule := rule_at h hf hP F K H hj hc hz
          name := by rw [ru_eq x (by decide), hx, show cellU m _ 1 = _ from r1]; exact name_of h hf hP F K Rd w1
          fields := by rw [ru_eq x (by decide), hx]; exact r2
          side := by omega
          term := by rw [e3]; exact Rd.term _ w2.1 w2.2
          closed := shut_closed w2.2 r4 }

omit h hf hP F K in
/-- The kind of a constant of the quotient gives its name. -/
theorem quot_name {v : Version} {c : Const} {k : QuotKind} (q : fixedQuot v (c, k)) :
    (k = .ctor → c.name = `Quot.mk) ∧ (k = .lift → c.name = `Quot.lift) ∧ (k = .ind → c.name = `Quot.ind) := by
  obtain ⟨h1, h2⟩ := q
  unfold quotType at h1; unfold quotKind at h2
  simp only at h1 h2
  repeat' split at h1
  all_goals first | (cases h1; done) | (rename_i e; rw [e] at h2 ⊢; subst h2; simp)

theorem quot_at {i : Nat} (hi : i < declCount M) (g : gdAt M i 0 = 1) : Φ.decl `Quot = some .quot ∧
    fixedQuot Φ.version (constOf M (gdAt M i 1), quotKindOf (gdAt M i 5)) ∧ flag M (gdAt M i 1) 0 = false ∧ gdAt M i 1 < constCount M := by
  have wi : Within M i (gdAt M i 1) := ⟨Nat.le_refl _, by simp [size, g]⟩
  have hj := wi.count h hi
  have hc := (h.wf i hi).checked (.inl g)
  have k5 : gcAt M (gdAt M i 1) 1 = 5 := by have := ((h.wf i hi).plain (by omega)).kind; rwa [ite_eq_left g] at this
  obtain ⟨i', hi', e, g', e'⟩ := (info_kind h hj).2.2.2 k5
  have : i' = i := Within.unique h hi' hi (j := gdAt M i 1) ⟨by omega, by simp [size, g', e]⟩ wi
  subst this
  obtain ⟨h1, -⟩ := safe_at h hf F hj hc
  rw [e'] at h1
  have hq : (constOf M (gdAt M i' 1), quotKindOf (gdAt M i' 5)) ∈ f.quots := List.mem_filterMap.mpr ⟨_, h1, rfl⟩
  exact ⟨hP.decl_iff.mpr (hP.mem_lines.mpr (.inr ⟨List.ne_nil_of_mem hq, rfl⟩)), hP.quot _ hq, hc, hj⟩

include h hf hP F K in
/-- A recursor and a constant of the quotient have a name. -/
theorem name_ne {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (hk : gcAt M j 1 = 4 ∨ gcAt M j 1 = 5) : gcAt M j 0 ≠ 0 := by
  intro e
  have e : constName M j = .anonymous := by rw [constName, e]; exact h.anonymous
  rcases hk with hk | hk
  · obtain ⟨b, h1, h2⟩ := rec_at h hf hP F K hj hc hk
    obtain ⟨t, -, -, -, hb⟩ := hP.block_line (Φ.mem_of_decl h1)
    obtain ⟨c, hc, hl⟩ := (blockOf_spec hb).2.2.2 _ (List.mem_of_find?_eq_some h2)
    have : constName M j = c := (hP.of_look hl).2
    rw [← this, e] at hc
    simp [recNames] at hc
  · obtain ⟨i, hi, e1, g, -⟩ := (info_kind h hj).2.2.2 hk
    have q := (quot_at h hf hP F K hi g).2.1
    rw [e1] at q
    obtain ⟨q1, q2⟩ := q
    simp only [constName] at e
    simp [constOf, e, quotType] at q1

include Rd Fl Pt hp in
/-- What the filled rows say of the file. -/
theorem red_rows {nm' : Nat → Name} {C : Fixed Φ} (Rd' : Reads M nm' G) (B : Brought M w (rd m .ci) G) (hpf : C.pf = f.proof)
    (forms : ∀ v, 1 < v → Is m v → FormOk m G (theBlocks Φ) v) : RedRows m G (theBlocks Φ) := by
  have hB : (theBlocks Φ).Elim := theBlocks_elim hp.noAtoms
  have row := fun {a c} => row_of h hf hP F K Rd Fl Pt (a := a) (c := c)
  refine ⟨fun x c hn h0 => ?_, fun a c hn h0 h1 h2 => ?_, fun a c hn h0 h1 h2 => ?_, fun a S hn h0 h1 h2 => ?_, fun a S hn h0 h1 => ?_,
    fun a c hn h0 h1 => ?_, forms⟩
  · -- rules
    rcases row hn with z | ⟨j, hj, hc, ea, rfl, er⟩
    · exact absurd (z 0 (by decide)) h0
    have hx : x % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
    have e0 := ru_eq (m := m) x (i := 0) (by decide)
    have c0 : cellR m j 0 ≠ 0 := by rwa [er] at h0
    have n0 : ru m x 0 ≠ 0 := fun e => name_ne h hf hP F K hj hc
      ((Fl.rows j hj).rule c0 |>.elim (fun r => .inl r.2.kind) fun r => .inr r.1) (ea ▸ e)
    obtain ⟨j', hj', e1, own⟩ := Fl.owned _ hx (e0 ▸ n0)
    have : j' = j := name_inj h F hj' hj (congrArg (nameOf M) (e1.symm.trans (e0.symm.trans ea)))
    subst this
    rcases own c0 with ⟨k4, z, hz, ez⟩ | ⟨k5, ez⟩
    · rcases (Fl.rows j' hj).rule c0 with ⟨B, H⟩ | ⟨k5, -, -⟩
      · obtain ⟨t, X, H1, -⟩ := rec_row h hf hP F K hj hc H er rfl rfl
        exact ruleOk_block hB H1 (rule_row h hf hP F K Rd hj hc B H hz ez)
      · omega
    · rcases (Fl.rows j' hj).rule c0 with ⟨B, H⟩ | ⟨-, -, Q⟩
      · have := H.kind; omega
      obtain ⟨i, hi, e2, g, cs⟩ := Q.row
      obtain ⟨i', hi', g', q1, -, q2, q3⟩ := Q.rule
      obtain ⟨hq, fq, -⟩ := quot_at h hf hP F K hi g
      obtain ⟨-, fq', fc, fj⟩ := quot_at h hf hP F K hi' g'
      have mk : constName M (gdAt M i' 1) = `Quot.mk := (quot_name fq').1 (by rw [q1]; rfl)
      have r1 : G.name (ru m x 1) = some `Quot.mk := by
        rw [ru_eq x (by decide), ez, q2, name_of h hf hP F K Rd (info_name h fj).2]; exact congrArg some mk
      have r2 : ru m x 2 = 1 := by rw [ru_eq x (by decide), ez]; exact Q.fields
      have r3 : ru m x 3 = 0 := by rw [ru_eq x (by decide), ez]; exact Q.side
      have r4 : rr m (ru m x 1) 3 / 2 = 3 := by
        rw [ru_eq x (by decide), ez, q2, rr, Pt.kept _ fj fc (Nat.lt_trans ((h.wf i' hi').low (by omega)).1 (by decide)), Nat.mul_comm]; exact q3
      rcases cs with ⟨k, a0, a1⟩ | ⟨k, a0, a1⟩
      · rw [show constName M j' = `Quot.lift by rw [← e2]; exact (quot_name fq).2.1 (by rw [k]; rfl)]
        exact ruleOk_lift hq (by rw [er]; exact a0) (by rw [er]; exact a1) r1 r2 r3 r4
      · rw [show constName M j' = `Quot.ind by rw [← e2]; exact (quot_name fq).2.2 (by rw [k]; rfl)]
        exact ruleOk_ind hq (by rw [er]; exact a0) (by rw [er]; exact a1) r1 r2 r3 r4
  · -- eta
    rcases row hn with z | ⟨j, hj, hc, ea, rfl, er⟩
    · exact absurd (z 0 (by decide)) h0
    rw [er] at h0 h1
    rcases (Fl.rows j hj).rule h0 with ⟨B, H⟩ | ⟨-, -, Q⟩
    · obtain ⟨hz, s, k, np, O, s2, s0, k0, k12⟩ := H.eta h1
      obtain ⟨t, X, H1, wl, t2, dt⟩ := rec_row h hf hP F K hj hc H er rfl rfl
      obtain ⟨t', dt', -, -, hd, -⟩ := H.major
      cases dt.symm.trans dt'
      obtain ⟨us, as, eD⟩ := (hd h1).tree wl.2
      obtain ⟨b, hC, enp, hs, hk, -⟩ := O.ctor_ok h hf hP F K
      have e2 : rr m a 2 = cellR m j 2 := er 2
      have lt := rd_lt m .rr (4 * (j + 1) + 2)
      have U := rule_row h hf hP F K Rd hj hc B H (x := rr m a 2) hz (by rw [e2]; omega)
      rw [Nat.add_zero, ← k0] at U
      exact etaOk_block (k := ctorOf M k) hB hC.toIsCtor (s2.has h hf hP F K O hC enp) H1 U k12
        (by rw [er, ← s0]; exact name_of h hf hP F K Rd (info_name h hs).2) (by rw [eD, ← s0])
    · rw [Q.tag] at h1; cases h1
  · -- K
    rcases row hn with z | ⟨j, hj, hc, ea, rfl, er⟩
    · exact absurd (z 0 (by decide)) h0
    rw [er] at h0 h1
    rcases (Fl.rows j hj).rule h0 with ⟨B, H⟩ | ⟨-, -, Q⟩
    · obtain ⟨hz, n0, s, k, np, O, s2, s6, s7, k0, k6, kd⟩ := H.k h1
      obtain ⟨t, X, H1, wl, t2, dt⟩ := rec_row h hf hP F K hj hc H er rfl rfl
      obtain ⟨t', dt', -, -, -, hd⟩ := H.major
      cases dt.symm.trans dt'
      obtain ⟨b, hC, enp, hs, hk, hkc⟩ := O.ctor_ok h hf hP F K
      have e2 : rr m a 2 = cellR m j 2 := er 2
      have U := rule_row h hf hP F K Rd hj hc B H (x := rr m a 2) hz (by rw [e2]; omega)
      have r1 := (H.rule 0 hz).1
      simp only [Nat.add_zero] at U r1
      rw [← k0] at U r1
      have wk := ((info_kind h hk).2.1 O.ctor).2.type
      obtain ⟨wV, eV⟩ := down_ok kd wk.2
      have rc : ∀ q, ru m (rr m a 2) q = cellU m (cellR m j 2) q := fun q => by rw [e2, ru, Nat.mul_comm]
      exact kOk_block (k := ctorOf M k) hB hC (s2.like h hf hP F K O enp) H1 U n0 (by rw [er, hd h1]; exact Rd.term _ wl.1 wl.2)
        (safe_type h hf hP F K hk hkc (Nat.lt_trans wk.1 (by decide))) (shut_closed wk.2 k6) (enp ▸ eV)
        (by rw [rc, ← s6]; exact name_of h hf hP F K Rd (info_name h hs).2) (by rw [rc, ← s7, enp]) (by rw [rc]; exact Rd.term _ (Nat.lt_of_le_of_lt (down_le kd wk.2) wk.1) wV)
    · rw [Q.tag] at h1; cases h1
  · -- sizes
    rcases row hn with z | ⟨j, hj, hc, ea, rfl, er⟩
    · exact absurd (z 1 (by decide)) h1
    rw [er] at h0 h1 h2
    have T := (Fl.rows j hj).type h0 h1
    obtain ⟨k, O, -, e⟩ := T.one
    obtain ⟨b, hC, enp, -⟩ := O.ctor_ok h hf hP F K
    exact sizes_block hB hC.toIsCtor ((T.eta h2).has h hf hP F K O hC enp) (by rw [er]; exact e h2)
  · -- structs
    rcases row hn with z | ⟨j, hj, hc, ea, rfl, er⟩
    · exact absurd (z 1 (by decide)) h1
    rw [er] at h0 h1
    obtain ⟨b, k, hC, e1, e2, -⟩ := type_ctor h hf hP F K Rd ((Fl.rows j hj).type h0 h1)
    exact structOk_block hB hC.toIsCtor (by rw [er]; exact e2) (by rw [er]; exact e1.symm)
  · -- definitions
    have q : ∀ c, c ≠ .rr → c ≠ .ru → c ≠ .ci → ∀ i, rd m c i = rd M c i := Fl.same
    rw [q .ck (by decide) (by decide) (by decide)] at h0
    rw [q .cp (by decide) (by decide) (by decide)] at h1
    have ha : a ≤ lastName M := by rw [Rd.name] at hn; split at hn <;> [assumption; cases hn]
    have hc0 : rd m .ci a ≠ 0 := fun e => by
      have r0 := congrArg BitVec.toNat K.row0
      rw [col (c := .ck) rfl rfl] at r0
      rw [e] at h0; exact absurd (h0.symm.trans r0) (by decide)
    obtain ⟨j, hj, e, hc, ea⟩ := Pt.lead a ha hc0
    have hn' := hn
    rw [name_of h hf hP F K Rd ha, ea] at hn'
    cases hn'
    rw [e] at h0 h1
    have r := row_at h hf hP F K Rd' B (C := C) hpf hj (by omega) (by omega) (ea ▸ e)
    unfold RowIs at r
    split at r
    · omega
    · next ps A v hd =>
      obtain ⟨-, -, -, r⟩ := r
      have ht := r h1
      -- the value is the term that the row names
      have closed : v.Closed := by
        obtain ⟨i, hi, g, ej, l⟩ := value_at h F K hj hc h0
        by_cases low : gcAt M j 6 < 2 ^ 31
        · obtain ⟨ev, l5⟩ := l low
          have W := (h.wf i hi).value g l5
          rw [ev] at W
          cases (Rd.term _ W.1 W.2).symm.trans ht
          exact shut_closed W.2 (Fl.values j hj h0 h1)
        · subst ej
          obtain ⟨c1, b1, b2⟩ := B.value i hi g (Nat.not_lt.mp low) (by rw [← ea]; exact e) h1
          rw [← R.termAt_high (m := M) (w := w) c1] at b1 b2
          rw [b1] at ht; cases ht; exact b2
      refine defOk_def hB.laws.lawful hd (hp.atoms _ (Φ.mem_of_decl hd) _ (by simp [RawDecl.trees])) closed ?_
      rw [q .cp (by decide) (by decide) (by decide), e]; exact ht
    · omega
    · omega
    · omega
    · omega
    · exact r.elim

include Rd Fl Pt in
/-- The first line of `TypeTab` for the row of a structure. -/
theorem struct_row {a : Nat} {S : Name} (hn : G.name a = some S) (h0 : rr m a 0 = 0) (h1 : rr m a 1 ≠ 0) :
    ∃ k, G.name (rr m a 1 - 1) = some k ∧ rr m a 1 - 1 ≤ lastName M ∧ StructRow Φ S k (rr m a 2) (rr m a 3 % 2 = 1) := by
  rcases row_of h hf hP F K Rd Fl Pt hn with z | ⟨j, hj, hc, ea, rfl, er⟩
  · exact absurd (z 1 (by decide)) h1
  rw [er] at h0 h1
  have T := (Fl.rows j hj).type h0 h1
  obtain ⟨k, O, e1, -⟩ := T.one
  obtain ⟨b, hC, e2, -, hk, -⟩ := O.ctor_ok h hf hP F K
  have w := ((info_kind h hj).1 O.type).2
  rw [er, er, er]
  refine ⟨_, by rw [← e1]; exact name_of h hf hP F K Rd (info_name h hk).2, by rw [← e1]; exact (info_name h hk).2,
    b, _, _, hC, ?_, rfl, e2, fun hl => ?_⟩
  · cases h2 : flag M j 2 with
    | false => simp [typeOf, h2, Flags.projects]
    | true => simp [typeOf, h2, Flags.projects, T.projects h2]
  · rcases T.large hl with h2 | ⟨t, d, t1, t2⟩
    · left; simp [IndType.flag, typeOf, h2, T.projects h2]
    · right
      obtain ⟨w1, w2⟩ := down_ok d w.type.2
      rw [tree_leaf (t := t) (by omega) (by omega) (by omega), leafOf, ite_eq_right (by omega), ite_eq_left t1] at w2
      obtain ⟨g, hg⟩ := cut_strip w2
      exact ⟨g, _, e2.symm ▸ hg, t2⟩

end

end Soulgem.GateR.Red
