module

public import Soulgem.Checker.File.CellNode
public import Soulgem.Checker.File.Grown
public import Soulgem.Checker.Records.Tabs
public import Soulgem.Checker.Equality.State
public import Soulgem.Checker.Recursors.RedState
public import Soulgem.Checker.Numbers.NumNative
public import Soulgem.Checker.Evaluate.Again
public import Soulgem.Checker.File.Keeps

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {C : Fixed Φ} {B : Judge Φ} [B.Lawful] {m : Mem} {nm pn : Nat → Name}

def isEmpty (c : Col) : Bool := c.isInst || c ∈ [Col.sp, .fk, .xk, .pr, .gt, .m4, .cm, .na]

structure Counters (m : Mem) : Prop where
  eval : rd m .gl 0 = 2 ∧ rd m .gl 1 = 0 ∧ rd m .gl 2 = 1 ∧ rd m .gl 3 = 0 ∧ rd m .gl 4 = 1
  slots : 2 ≤ rd m .gl 5 * 7 / 8 ∧ rd m .gl 5 < 2 ^ 31
  levels : rd m .gl 32 = 1 ∧ rd m .gl 33 = 1 ∧ rd m .gl 34 = 2
  rows : rd m .gl 64 = 0 ∧ rd m .gl 99 = 0
  list : rd m .dw 0 = 0

structure Empty (m : Mem) : Prop where
  col : ∀ c, isEmpty c → ∀ i, rd m c i = 0
  blank : rd m .vh 0 = 0 ∧ rd m .vh 1 = 12 * 2 ^ 28

def ZeroSucc (m : Mem) (nm : Nat → Name) : Prop :=
  (rd m .gl 6 ≤ lastName m → nm (rd m .gl 6) = `Nat.zero) ∧ (rd m .gl 7 ≤ lastName m → nm (rd m .gl 7) = `Nat.succ)

theorem Counters.rest (K : Counters m) (E : Empty m) (hw : LevelsWf m) : Rest C m := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := K.eval
  obtain ⟨h1, h2, h3⟩ := K.levels
  have e : epoch m = 1 := g4
  exact {
    two := ⟨g0, by rw [show nav m = 0 from g1]; exact Nat.zero_le _, g3⟩
    ser := by rw [e, show ser m = 1 from g2]; decide
    slots := K.slots
    blank := by rw [kind, kind, cnt, E.blank.1, E.blank.2]; exact ⟨rfl, rfl, rfl, E.col .m4 (by decide) 1⟩
    old := ⟨fun c hc i => by rw [E.col c ((by decide : ∀ c ∈ stampCols, isEmpty c) c hc), e]; decide, by rw [K.rows.1, e]; decide, by rw [K.rows.2, e]; decide⟩
    lists := Levels.start_lists h1 h2 h3 K.list (fun c hc => E.col c (by revert c; decide)) (fileOk hw)
    key := fun I _ => by rw [E.col .ik (by decide)]; exact Nat.zero_le _
    proofs := fun a _ h => absurd (E.col .pr (by decide) _) h
    marks := fun r c _ h => absurd (E.col .cm (by decide) r) h }

theorem Counters.sure (K : Counters m) (E : ∀ c, isEmpty c → ∀ i, rd m c i = 0) : Sure m := by
  obtain ⟨-, -, g2, -, g4⟩ := K.eval
  have s : ser m = 1 := g2
  have e : epoch m = 1 := g4
  exact ⟨by rw [s]; decide, by rw [e, s], fun c hc i => by rw [E c ((by decide : ∀ c ∈ numCols, isEmpty c) c hc)]; exact Nat.zero_le _,
    ⟨by rw [K.rows.1]; exact Nat.zero_le _, by rw [K.rows.2]; exact Nat.zero_le _⟩, K.slots, fun p hp i h => absurd (E p.1 ((by decide : ∀ p ∈ levTables, isEmpty p.1) p hp) i) h⟩

def runCols : List Col := [.nd, .mk, .wt, .jw, .rn, .dg, .tx, .cp, .ci, .pr, .wm, .z4, .z8]

theorem sameName {m' : Mem} (h1 : ∀ i, rd m' .nm i = rd m .nm i) (h2 : ∀ i, rd m' .nb i = rd m .nb i) (i : Nat) :
    nameOf m' i = nameOf m i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have e : ∀ j, (if j < i then nameOf m' j else Lean.Name.anonymous) = if j < i then nameOf m j else .anonymous :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [nameOf, nameOf]
    simp only [h1, textOf, bytesOf, h2, e]

theorem Rest.keep {m' : Mem} (L : Rest C m) (h : ∀ c, c ∉ runCols → c ≠ .cu → c ≠ .gl → c ≠ .na → c ≠ .st → ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 2 ^ 32, i ∉ [37, 160, 161] ++ claimGls → rd m' .gl i = rd m .gl i)
    (p : ∀ a, rd m' .pr (rd m' .ci a) = rd m .pr (rd m .ci a) ∨ rd m' .pr (rd m' .ci a) = 0) : Rest C m' := by
  have q : ∀ c ∈ stampCols ++ [.vh, .m4, .ik, .cm, .nm, .nb], ∀ i, rd m' c i = rd m c i := fun c hc =>
    h c (by revert c; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)
  have e : epoch m' = epoch m := g 4 (by decide) (by decide)
  have s : R.ser m' = R.ser m := g 2 (by decide) (by decide)
  exact {
    two := by rw [nv, nav, vsp, g 0 (by decide) (by decide), g 1 (by decide) (by decide), g 3 (by decide) (by decide)]; exact L.two
    ser := by rw [e, s]; exact L.ser
    slots := by rw [g 5 (by decide) (by decide)]; exact L.slots
    blank := by simp only [kind, cnt, q .vh (by decide), q .m4 (by decide)]; exact L.blank
    old := by
      rw [e, g 64 (by decide) (by decide), g 99 (by decide) (by decide)]
      exact ⟨fun c hc i => by rw [q c (List.mem_append_left _ hc)]; exact L.old.1 c hc i, L.old.2⟩
    lists := (L.lists.of_eq (fun c i hc => h c (by revert hc; cases c <;> decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) i)
      fun i h1 h2 => g i (by omega) (by simp [claimGls]; omega)).1
    key := by simp only [e, q .ik (by decide)]; exact L.key
    proofs := by
      intro a ha h0 j hj
      have e := (p a).resolve_right h0
      rw [lastName, g 144 (by decide) (by decide)] at ha
      rw [sameName (q .nm (by decide)) (q .nb (by decide))]
      unfold marked at hj
      rw [e] at h0 hj
      exact L.proofs a ha h0 j hj
    marks := by simp only [q .cm (by decide)]; exact L.marks }

theorem Rest.other {m' : Mem} (L : Rest C m) (h : ∀ c, c ∉ runCols → c ≠ .gl → c ≠ .na → c ≠ .st → ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 2 ^ 32, i ∉ [37, 160, 161] ++ claimGls → rd m' .gl i = rd m .gl i)
    (p : ∀ a, rd m' .pr (rd m' .ci a) = rd m .pr (rd m .ci a) ∨ rd m' .pr (rd m' .ci a) = 0) : Rest C m' :=
  L.keep (fun c a _ => h c a) g p

theorem Rest.read {m' : Mem} (L : Rest C m) (h : ∀ c, c ∉ runCols → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (g : ∀ i < 2 ^ 32, i ∉ [37, 160, 161] → rd m' .gl i = rd m .gl i)
    (p : ∀ a, rd m' .pr (rd m' .ci a) = rd m .pr (rd m .ci a) ∨ rd m' .pr (rd m' .ci a) = 0) : Rest C m' :=
  L.other (fun c a b _ _ => h c a b) (fun i a b => g i a fun h => b (List.mem_append_left _ h)) p

theorem Rest.of_reset [Stat C.B] {m' : Mem} {G G' : Ghost} (c : Core m G C.B) (D : Drop m G m' G') (c' : Core m' G' C.B)
    (H : Levels.Holds nm pn m' G') (hr : Rows m G C.B) (he : EqOk m G C.B) (ho : rd m .gl 99 ≤ R.ser m)
    (hn : ∀ a ≤ lastName m', G'.name a = some (nameOf m' a)) (hm : (Soulgem.R.marks C).holds m' G') : Rest C m' := by
  have d1 : R.ser m < R.ser m' := D.next
  have d2 : epoch m' = R.ser m' := D.start
  have q : ∀ c, c ≠ .sl → c ≠ .gl → ∀ i, rd m' c i = rd m c i := D.same
  have g : ∀ i, 6 ≤ i → i < 2 ^ 32 → i ≠ 8 → rd m' .gl i = rd m .gl i := D.gl
  have two : nv m' = 2 := D.two
  exact {
    two := ⟨two, c'.nav, D.empty⟩
    ser := ⟨by omega, d2.symm, c'.ser⟩
    slots := by have := c'.nv; rw [two] at this; exact this
    blank := ⟨c'.zero, c'.blank.2.1, c'.blank.2.2, (q .m4 (by decide) (by decide) 1).trans hr.blank⟩
    old := by
      refine ⟨fun x hx i => ?_, ?_, ?_⟩
      · rw [q x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)]
        simp only [stampCols, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have := (c.scopes i).1; omega
        · have := (c.kept i).1; omega
        · have := c.sets.1 i; omega
        · have := (hr.kept i).1; omega
      · rw [g 64 (by decide) (by decide) (by decide)]; have := he.old; omega
      · rw [g 99 (by decide) (by decide) (by decide)]; omega
    lists := H.lists
    key := fun I hI => Nat.le_of_not_lt fun h => by
      obtain ⟨E, h1⟩ := H.key I hI h
      have := (c'.hist _ _ h1).2.1; omega
    proofs := fun a ha h j hj => c'.proofs a _ (hn a ha) h j hj
    marks := hm }

section
variable (R : Rest C m) (hn : Numbered m nm) (hw : LevelsWf m)

include R in
theorem start_holds : Levels.Holds nm pn m (startGhost nm pn m) := by
  refine ⟨R.lists, fun l us h => ?_, rfl, rfl, by simp [Ghost.now], fun I hI h => absurd h (Nat.not_lt.mpr (R.key I hI))⟩
  replace h : (if _ then _ else _) = _ := h
  split at h
  · next h1 =>
    cases h
    refine ⟨h1.1, ?_⟩
    simp only [items, List.map_map]
    exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1]
  · cases h

theorem start_hist {k x} (h : (startGhost nm pn m).hist k = some x) : k = epoch m ∧ x = (fun _ => 0, 1) := by
  replace h : (if _ then _ else _) = _ := h
  split at h
  · next e => cases h; exact ⟨e, rfl⟩
  · cases h

include R hn hw in
theorem start_core (hz : ZeroSucc m nm) : Core m (startGhost nm pn m) C.B := by
  obtain ⟨g0, g1, g3⟩ := R.two
  obtain ⟨p1, p2, p3⟩ := R.ser
  have old := R.old.1
  have H : Levels.Holds nm pn m (startGhost nm pn m) := start_holds R
  have one : ∀ {v}, Is m v → v = 1 := fun hv => by have := hv.1; have := hv.2; omega
  have k1 : kind m 1 = 12 ∧ cnt m 1 = 0 := ⟨R.blank.2.1, R.blank.2.2.1⟩
  have made : ∀ {a r c us}, (startGhost nm pn m).con a r = some (c, us) →
      Levels.Made m r ∧ (startGhost nm pn m).name a = some c ∧ Levels.entry pn m r = us := Levels.cons_some.mp
  exact {
    lits := by
      refine ⟨fun c h => ?_, fun c h => ?_, fun a c us h => ?_⟩
      · obtain ⟨h1, rfl⟩ := name_some.mp h; exact hz.1 h1
      · obtain ⟨h1, rfl⟩ := name_some.mp h; exact hz.2 h1
      · rw [← (made h).2.2, Levels.entry, R.lists.nil]; rfl
    nums := fun a n t h => by
      replace h : (if _ then _ else _) = _ := h
      split at h
      · next e => cases h; exact .own (by rw [e.2]; decide) (by rw [num, ite_eq_left e.2]) fun h => absurd e.2 h
      · simp at h
    digs := fun v hv h => by obtain rfl := one hv; rw [k1.1] at h; cases h
    vals := fun v hv => by
      obtain rfl := one hv
      refine ⟨fun j hj => ?_, fun h => ?_, .blank rfl k1.1⟩
      · rw [k1.2] at hj; omega
      · rw [k1.2] at h; omega
    zero := R.blank.1
    blank := ⟨by omega, k1⟩
    terms := fun t tt h => term_ok hn hw h
    hist := fun k x h => by
      obtain ⟨rfl, rfl⟩ := start_hist h
      exact ⟨p1, by omega, H.isSome R.lists.few.1⟩
    ser := p3
    epoch := ⟨_, ite_eq_left rfl⟩
    scopes := fun i => by
      have := old .sp (by decide) i
      exact ⟨by omega, fun E I h => absurd (start_hist h).1 (by omega)⟩
    cores := fun v hv h => by obtain rfl := one hv; omega
    kept := fun i => by
      have := old .fk (by decide) i
      exact ⟨by omega, fun tt E I _ h => absurd (start_hist h).1 (by omega)⟩
    sets := by
      have a := fun i => old .xk (by decide) i
      exact ⟨fun i => by have := a i; omega, fun i _ h => absurd h (Nat.ne_of_lt (a i))⟩
    con := fun a l c us h => (made h).2.1
    cons := fun a l c us b d h h' => Levels.cons_some.mpr ⟨(made h).1, h', (made h).2.2⟩
    proofs := fun a c h => by obtain ⟨h1, rfl⟩ := name_some.mp h; rw [hn.name a h1]; exact R.proofs a h1
    nav := by omega
    nv := by rw [g0]; exact R.slots
    vsp := by omega }

include R in
theorem start_rows [Stat B] : Rows m (startGhost nm pn m) B := by
  have old := R.old.1
  have s := R.ser.2.1
  have none : ∀ {t k r}, k < epoch m → RowOk m (startGhost nm pn m) B t k r := fun {t k r} hk =>
    .of_none <| Option.eq_none_iff_forall_ne_some.mpr fun x h => absurd (start_hist h).1 (by omega)
  exact {
    term := fun t tt h => ⟨term_atoms h, by obtain ⟨h1, h2, rfl⟩ := term_some.mp h; exact node_x h2 h1⟩
    sorts := fun a b t h => by
      replace h : Levels.sorts pn m a b = some t := h
      unfold Levels.sorts at h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
    kept := fun i => by have := old .gt (by decide) i; exact ⟨by omega, none this⟩
    blank := R.blank.2.2.2
    types := fun v hv h => by
      obtain rfl : v = 1 := by have := hv.1; have := hv.2; have := R.two.1; omega
      exact absurd R.blank.2.2.2 h }

include R in
theorem start_eq {G : Ghost} : EqOk m G B where
  old := by have := R.old.2.1; have := R.ser.2.1; omega
  live h := absurd h (Nat.ne_of_lt R.old.2.1)

include R in
theorem start_forms {G : Ghost} (v : Nat) (h1 : 1 < v) (hv : Is m v) : FormOk B m G v :=
  absurd hv.2 (by have := R.two.1; omega)

end

end Soulgem.R
