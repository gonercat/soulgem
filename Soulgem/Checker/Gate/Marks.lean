module

public import Soulgem.Checker.Gate.Pass
/-! The columns of records, which the search fills, against the constants of the file. Constant `j` has row
`j + 1`. The kind 8 says of a checked constant only its name, statement and place; a record has another kind. -/

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### The program: 112 is the constant or name under test, 114 its declaration, 115 the row -/

def yes (e : Exp) : Cnd := .not (is e 0)

def present (k : Nat) (c : Name) : Cnd :=
  let e := .peek 119 (.lit (.ofNat 32 k))
  .and (.lt e (v 107)) (.and (isName c (.peek 66 e)) (yes (.peek 70 e)))

def quotAt : Exp := .peek 119 (.lit 12)

def standardParts : List (Name × List (Nat × Name)) :=
  [(`propext, [(9, `Iff), (10, `Eq)]), (`Classical.choice, [(11, `Nonempty)]), (`Quot.sound, [(10, `Eq), (12, `Quot)])]

/-- The declaration of constant `e` is stated as Lean does; that of a quotient always is. -/
def asLean (e : Exp) : Cnd := .or (.not (is (.peek 129 (.peek 98 e)) 0)) (is (.peek 93 (.peek 98 e)) 1)

def part (k : Nat) : Exp := .peek 119 (.lit (.ofNat 32 k))

def ck : Exp := .peek 120 (v 115)
def cp : Exp := .peek 123 (v 115)
def co (r : Exp) : Exp := .peek 124 r

def stored : Cnd := .lt (.peek 88 (v 112)) (.lit (2 ^ 31))

def nameIs (c : Name) : Cnd := isName c (.peek 66 (v 112))

/-- The row has a kind of its own just if it is the record of its declaration, and kind 8 otherwise. -/
def kindOk : List Cnd :=
  let d := .peek 93 (v 114)
  [.and (is ck 8) (.or (.and (is d 1) (.not (.eq (v 112) quotAt)))
      (.and (.not (is d 1)) (.not (.eq (.peek 94 (v 114)) (v 112))))),
    .and (is d 0) (.and (is ck 7) (allOf (fun x => .or (.not (nameIs x.1)) (.or (.not (asLean (v 112)))
      (anyOf (fun y => .and (present y.1 y.2) (.not (asLean (part y.1)))) x.2))) standardParts)),
    .and (is d 0) (.and (is ck 3) (.and (asLean (v 112)) (anyOf (fun x => .and (nameIs x.1)
      (allOf (fun y => .and (present y.1 y.2) (asLean (part y.1))) x.2)) standardParts))),
    .and (is d 1) (.and (is ck 6) (.and (.eq (v 112) quotAt) (.and (.not (.lt (v 100) cp)) (isName `Eq cp)))),
    .and (is d 2) (.and (is ck 2) (.eq (.peek 94 (v 114)) (v 112))),
    .and (is d 3) (.and (is ck 5) (is cp 0)),
    .and (is d 4) (.and (is ck 1) (is cp 0)),
    .and (is d 5) (.and (is ck 4) (.or (.not stored) (.and (yes cp) (.and (.eq (.sub cp (.lit 1)) (.peek 107 (v 114)))
      (.lt (.peek 107 (v 114)) (.lit (2 ^ 31)))))))]

/-- A name has the row of its constant, or none if the type is not in the store: the run of the constant enters it. -/
def placeOk : Cnd :=
  let r := .peek 125 (.peek 66 (v 112))
  .or (.and stored (.and (.eq (.peek 122 (v 115)) (.peek 88 (v 112))) (.eq r (v 115))))
    (.and (.not stored) (is r 0))

def rowOk : Cnd :=
  .or (.and (is (.peek 70 (v 112)) 0) (.and (is ck 0) (yes (co (v 115)))))
    (.and (.and (yes (.peek 70 (v 112))) (.and (.eq (.add (.peek 121 (v 115)) (.lit 1)) (.peek 87 (v 112)))
        placeOk))
      (.and (.or (.and (.not (is (.peek 93 (v 114)) 1)) (.eq (co (v 115)) (co (.add (.peek 94 (v 114)) (.lit 1)))))
          (.and (is (.peek 93 (v 114)) 1) (.and (present 12 `Quot) (.and (.not (.lt (v 112) quotAt))
            (.eq (co (v 115)) (co (.add quotAt (.lit 1))))))))
        (anyOf id kindOk)))

def nameRowOk : Cnd :=
  let j := .sub (.peek 125 (v 112)) (.lit 1)
  .or (is (.peek 125 (v 112)) 0) (.and (.lt j (v 107)) (.and (.eq (.peek 66 j) (v 112)) (yes (.peek 70 j))))

def ownIds : List (Nat × Name) :=
  [(0, `Nat), (1, `Nat.zero), (2, `Nat.succ), (3, `Nat.rec), (4, `False), (5, `Eq)]

def ownId (i : Nat) : Exp := .peek 127 (.lit (.ofNat 32 i))

def ownOk : Cnd :=
  .and (allOf (fun x => .or (.lt (v 100) (ownId x.1)) (isName x.2 (ownId x.1))) ownIds)
    (.and (.or (.not (.lt (ownId 6) (.lit (2 ^ 27))))
        (.and (is (.peek 84 (ownId 6)) 1) (.and (is (.peek 80 (.peek 85 (.add (ownId 6) (.lit 1)))) 1)
          (is (.peek 80 (.peek 81 (.peek 85 (.add (ownId 6) (.lit 1))))) 0))))
      (.and (is (.peek 80 (ownId 7)) 0) (.and (is (.peek 84 (.lit 0)) 0) (.and (is (.peek 120 (.lit 0)) 0)
        (is (.add (.peek 61 (.lit 0)) (.lit 1)) 0)))))

def marks : Stmt :=
  forAll 112 (v 107) (.set 114 (.peek 98 (v 112)) ;; .set 115 (.add (v 112) (.lit 1)) ;; RO.need rowOk) ;;
  forAll 112 (.add (v 100) (.lit 1)) (RO.need nameRowOk) ;;
  forAll 112 (.lit 6) (RO.need (.or (.lt (v 100) (.peek 127 (v 112))) (yes (.peek 129 (.peek 98 (.peek 67 (.peek 127 (v 112)))))))) ;;
  RO.need ownOk

section
variable (z : Scr) (n nc : Word) (N : Nat → Name)

def Present (k : Nat) (c : Name) : Prop :=
  z 119 (.ofNat 32 k) < nc ∧ N (z 66 (z 119 (.ofNat 32 k))).toNat = c ∧ z 70 (z 119 (.ofNat 32 k)) ≠ 0

/-- What `asLean` tests, for constant `j`. -/
def AsLean (j : Word) : Prop := z 129 (z 98 j) ≠ 0 ∨ z 93 (z 98 j) = 1

/-- The row `r` of constant `j`, whose declaration is `i`. -/
def KindAt (j i r : Word) : Prop :=
  z 120 r = 8 ∧ (z 93 i = 1 ∧ j ≠ z 119 12 ∨ z 93 i ≠ 1 ∧ z 94 i ≠ j) ∨
  z 93 i = 0 ∧ z 120 r = 7 ∧ (∀ x ∈ standardParts, N (z 66 j).toNat = x.1 → ¬ AsLean z j ∨
    ∃ y ∈ x.2, Present z nc N y.1 y.2 ∧ ¬ AsLean z (z 119 (.ofNat 32 y.1))) ∨
  z 93 i = 0 ∧ z 120 r = 3 ∧ AsLean z j ∧ (∃ x ∈ standardParts, N (z 66 j).toNat = x.1 ∧
    ∀ y ∈ x.2, Present z nc N y.1 y.2 ∧ AsLean z (z 119 (.ofNat 32 y.1))) ∨
  z 93 i = 1 ∧ z 120 r = 6 ∧ j = z 119 12 ∧ (z 123 r).toNat ≤ n.toNat ∧ N (z 123 r).toNat = `Eq ∨
  z 93 i = 2 ∧ z 120 r = 2 ∧ z 94 i = j ∨
  z 93 i = 3 ∧ z 120 r = 5 ∧ z 123 r = 0 ∨
  z 93 i = 4 ∧ z 120 r = 1 ∧ z 123 r = 0 ∨
  z 93 i = 5 ∧ z 120 r = 4 ∧ (¬ z 88 j < 2 ^ 31 ∨ z 123 r ≠ 0 ∧ z 123 r - 1 = z 107 i ∧ z 107 i < 2 ^ 31)

structure RowAt (j i r : Word) : Prop where
  params : z 121 r + 1 = z 87 j
  place : z 88 j < 2 ^ 31 ∧ z 122 r = z 88 j ∧ z 125 (z 66 j) = r ∨
    ¬ z 88 j < 2 ^ 31 ∧ z 125 (z 66 j) = 0
  out : if z 93 i = 1 then Present z nc N 12 `Quot ∧ z 119 12 ≤ j ∧ z 124 r = z 124 (z 119 12 + 1)
    else z 124 r = z 124 (z 94 i + 1)
  kind : KindAt z n nc N j i r

structure Marked (f : File) : Prop where
  off : ∀ j < nc, z 70 j = 0 → z 120 (j + 1) = 0 ∧ z 124 (j + 1) ≠ 0
  on : ∀ j < nc, z 70 j ≠ 0 → RowAt z n nc N j (z 98 j) (j + 1)
  name : ∀ a : Word, a.toNat ≤ n.toNat → z 125 a ≠ 0 → z 125 a - 1 < nc ∧ z 66 (z 125 a - 1) = a ∧ z 70 (z 125 a - 1) ≠ 0
  own : ∀ x ∈ ownIds, (z 127 (.ofNat 32 x.1)).toNat ≤ n.toNat → N (z 127 (.ofNat 32 x.1)).toNat = x.2 ∧ f.Usual x.2
  one : (z 127 6).toNat < 2 ^ 27 → z 84 (z 127 6) = 1 ∧
    ∀ us, LevelsAt z n.toNat N (z 127 6 + 1) 1 us → us = [.succ .zero]
  zero : z 80 (z 127 7) = 0
  none : z 84 0 = 0
  told : Told z n N f
  row0 : z 120 0 = 0
  name0 : z 61 0 + 1 = 0

end

variable {m : Mem} {z : Scr} {l : Loc} {N : Nat → Name} {spell : String → List Nat} {f : File} {I : Nat → Bool × Info}

theorem present_holds (hC : Coded z (l 100).toNat N) (hb : ∀ j < l 107, (z 66 j).toNat ≤ (l 100).toNat) {k : Nat}
    {c : Name} (hc : own c) : (present k c).holds m z l ↔ Present z (l 107) N k c := by
  simp only [present, Present, Cnd.holds, yes, v, Exp.eval]
  refine and_congr_right fun h => and_congr ?_ (not_congr ?_)
  · exact isName_holds hC hc (hb _ h)
  · rw [is_holds (by decide)]; simp only [Exp.eval]; bv_omega

theorem kindOk_holds (hC : Coded z (l 100).toNat N) (hb : ∀ j < l 107, (z 66 j).toNat ≤ (l 100).toNat)
    (hj : l 112 < l 107) (h : (anyOf id kindOk).holds m z l) :
    KindAt z (l 100) (l 107) N (l 112) (l 114) (l 115) := by
  have name {c : Name} (hc : own c) : (nameIs c).holds m z l ↔ N (z 66 (l 112)).toNat = c :=
    isName_holds hC hc (hb _ hj)
  have p1 : ∀ x ∈ standardParts, own x.1 ∧ ∀ y ∈ x.2, own y.2 := by decide +kernel
  have k (e : Exp) (k : Nat) : (is e k).holds m z l ↔ e.eval m z l = .ofNat 32 k := by
    simp only [is, Cnd.holds, Exp.eval]
  have lean (e : Exp) : (asLean e).holds m z l ↔ AsLean z (e.eval m z l) := by
    simp only [asLean, AsLean, Cnd.holds, k, Exp.eval]; rfl
  simp only [anyOf_holds, kindOk, List.mem_cons, List.not_mem_nil, or_false, id] at h
  obtain ⟨c, h1, h⟩ := h
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Cnd.holds, anyOf_holds, allOf_holds, lean, yes, ck, cp, quotAt, stored, part, v, k, Exp.eval] at h
  · exact .inl h
  · refine .inr (.inl ⟨h.1, h.2.1, fun x hx e => ?_⟩)
    refine ((h.2.2 x hx).resolve_left fun h => h ((name (p1 x hx).1).mpr e)).imp id fun ⟨y, hy, h3, h4⟩ => ?_
    exact ⟨y, hy, (present_holds hC hb ((p1 x hx).2 y hy)).mp h3, h4⟩
  · obtain ⟨h1, h2, h0, x, hx, h3, h4⟩ := h
    exact .inr (.inr (.inl ⟨h1, h2, h0, x, hx, (name (p1 x hx).1).mp h3, fun y hy =>
      ⟨(present_holds hC hb ((p1 x hx).2 y hy)).mp (h4 y hy).1, (h4 y hy).2⟩⟩))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h4 := BitVec.le_def.mp (BitVec.not_lt.mp h4)
    exact .inr (.inr (.inr (.inl ⟨h1, h2, h3, h4, (isName_holds (e := .peek 123 (.var 115)) hC (by decide) h4).mp h5⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

theorem rowOk_holds (hC : Coded z (l 100).toNat N) (hb : ∀ j < l 107, (z 66 j).toNat ≤ (l 100).toNat)
    (hj : l 112 < l 107) (h : rowOk.holds m z l) :
    (z 70 (l 112) = 0 → z 120 (l 115) = 0 ∧ z 124 (l 115) ≠ 0) ∧
      (z 70 (l 112) ≠ 0 → RowAt z (l 100) (l 107) N (l 112) (l 114) (l 115)) := by
  have k (e : Exp) (k : Nat) : (is e k).holds m z l ↔ e.eval m z l = .ofNat 32 k := by
    simp only [is, Cnd.holds, Exp.eval]
  simp only [rowOk, placeOk, stored, Cnd.holds, yes, k, ck, co, v, Exp.eval, quotAt] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨⟨h0, h1, h2⟩, h4, h5⟩
  · exact ⟨fun _ => ⟨h2, h3⟩, fun h => absurd h1 h⟩
  · refine ⟨fun h => absurd h h0, fun _ => ⟨h1, h2, ?_, kindOk_holds hC hb hj h5⟩⟩
    rcases h4 with ⟨h4, h6⟩ | ⟨h4, h6, h7, h8⟩
    · rw [if_neg (show ¬ z 93 (l 114) = 1 from h4)]; exact h6
    · rw [if_pos (show z 93 (l 114) = 1 from h4)]; exact ⟨(present_holds hC hb (by decide)).mp h6, BitVec.not_lt.mp h7, h8⟩

theorem ownOk_holds (hC : Coded z (l 100).toNat N) (h : ownOk.holds m z l) :
    (∀ x ∈ ownIds, (z 127 (.ofNat 32 x.1)).toNat ≤ (l 100).toNat → N (z 127 (.ofNat 32 x.1)).toNat = x.2) ∧
    ((z 127 6).toNat < 2 ^ 27 → z 84 (z 127 6) = 1 ∧
      ∀ us, LevelsAt z (l 100).toNat N (z 127 6 + 1) 1 us → us = [.succ .zero]) ∧
    z 80 (z 127 7) = 0 ∧ z 84 0 = 0 ∧ z 120 0 = 0 ∧ z 61 0 + 1 = 0 := by
  have p : ∀ x ∈ ownIds, own x.2 := by decide
  simp only [ownOk, Cnd.holds, allOf_holds, v, ownId, Exp.eval] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hn => ?_, fun hs => ?_, h3, h4⟩
  · rcases h1 x hx with h | h
    · exact absurd (BitVec.lt_def.mp h) (Nat.not_lt.mpr hn)
    · exact (isName_holds (e := .peek 127 (.lit (.ofNat 32 x.1))) hC (p x hx) hn).mp h
  · rcases h2 with h | ⟨h, h'⟩
    · exact absurd (BitVec.lt_def.mpr hs) h
    · refine ⟨h, fun us hu => ?_⟩
      simp only [is, Cnd.holds, Exp.eval] at h'
      cases hu with
      | cons h1 h2 =>
        cases h2
        have no {a b : Word} {x : Word} (h : x = a) (h' : x = b) (hn : a ≠ b) : False := hn (h.symm.trans h')
        cases h1 with
        | succ h3 h4 =>
          cases h4 with
          | zero => rfl
          | succ h | max h | imax h | param h => exact (no h'.2 h (by decide)).elim
        | zero h | max h | imax h | param h => exact (no h'.1 h (by decide)).elim

/-- If the program does not refuse, the columns of records say of every constant what the file says. -/
theorem marks_ok {nd : Word} (ht : (f.infos.map (·.2.name)).Nodup)
    (F : Found z (l 100) (l 107) nd N) (G : Told z (l 100) N f) (hr : Read m z (l 100).toNat (l 107).toNat nd.toNat N I f)
    (hs : (l 100).toNat < 2 ^ 32 - 1) :
    marks.wp T (fun m' z' _ => m' = m ∧ z' = z ∧ Marked z (l 100) (l 107) N f) m z l := by
  have hb : ∀ j < l 107, (z 66 j).toNat ≤ (l 100).toNat := fun j hj => BitVec.le_def.mp (F.back j hj).1
  have loop (l' : Loc) (h : Same [112, 114, 115] l l') : l' 100 = l 100 ∧ l' 107 = l 107 :=
    ⟨h 100 (by simp), h 107 (by simp)⟩
  simp only [marks, wp_seq]
  refine wp_mono (fun m1 z1 l1 ⟨e1, e2, s1, h1⟩ => ?_) (wp_forAll [112, 114, 115]
    (fun j => (z 70 j = 0 → z 120 (j + 1) = 0 ∧ z 124 (j + 1) ≠ 0) ∧
      (z 70 j ≠ 0 → RowAt z (l 100) (l 107) N j (z 98 j) (j + 1))) (by simp)
    (fun l' h => (loop l' h).2) fun l' h hj => ?body)
  case body =>
    obtain ⟨c0, c7⟩ := loop l' h
    have hj : l' 112 < l 107 := hj
    simp only [wp_seq, wp_set, wp_test]
    intro hc
    have := rowOk_holds (m := m) (z := z) (N := N) (l := updL (updL l' 114 ((Exp.peek 98 (v 112)).eval m z l')) 115
      ((Exp.add (v 112) (.lit 1)).eval m z (updL l' 114 ((Exp.peek 98 (v 112)).eval m z l'))))
      (by simpa [updL, c0] using G.coded) (by simpa [updL, c0, c7] using hb) (by simpa [updL, c7] using hj) hc
    simp only [updL, v, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, c0, c7] at this
    exact ⟨⟨rfl, rfl, (h.set (by simp) _).set (by simp) _, this⟩, by simp [updL]⟩
  subst e1 e2
  obtain ⟨c0, c7⟩ := loop l1 s1
  have en : ((v 100).add (.lit 1)).eval m1 z1 l1 = l 100 + 1 := by simp only [v, Exp.eval, c0]
  refine wp_mono (fun m2 z2 l2 ⟨e1, e2, s2, h2⟩ => ?_) (wp_forAll [112]
    (fun a => z1 125 a ≠ 0 → z1 125 a - 1 < l 107 ∧ z1 66 (z1 125 a - 1) = a ∧ z1 70 (z1 125 a - 1) ≠ 0) (by simp)
    (fun l' h => by simp only [v, Exp.eval, h 100 (by simp)]) fun l' h hj => ?body)
  case body =>
    rw [wp_test]
    intro hc
    refine ⟨⟨rfl, rfl, h, fun h0 => ?_⟩, rfl⟩
    simp only [nameRowOk, yes, is, Cnd.holds, v, Exp.eval, h 107 (by simp), c7] at hc
    exact hc.resolve_left h0
  subst e1 e2
  rw [en] at h2
  have d0 : l2 100 = l 100 := (s2 100 (by simp)).trans c0
  refine wp_mono (fun m3 z3 l3 ⟨e1, e2, s3, h3⟩ => ?_) (wp_forAll [112]
    (fun i => (z2 127 i).toNat ≤ (l 100).toNat → ∀ c, N (z2 127 i).toNat = c → f.Usual c) (by simp)
    (fun l' h => rfl) fun l' h hj => ?body)
  case body =>
    rw [wp_test]
    intro hc
    refine ⟨⟨rfl, rfl, h, fun hn c e d hd hcd => ?_⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcd
    obtain ⟨i, hi, rfl, hh⟩ := numbered ht hr.decls F.owner hd
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ f.decls[i.toNat].infos, y.2.name = x.name := by
      have := List.mem_map_of_mem (f := (·.name)) hx
      rw [← Decl.infos_consts] at this
      exact List.mem_map.mp this
    obtain ⟨j, hj', rfl, e9⟩ := hh y hy
    have e1 : N (z2 66 j).toNat = N (z2 127 (l' 112)).toNat :=
      ((hr.consts.const j (BitVec.lt_def.mp hj')).2.1.symm.trans hyx).trans e.symm
    have e2 := F.injective _ _ (hb j hj') hn e1
    have e3 : z2 98 (z2 67 (z2 127 (l' 112))) = i := by rw [← e2, (F.back j hj').2, e9]
    simp only [Cnd.holds, yes, is, v, Exp.eval, h 100 (by simp), d0] at hc
    refine Decl.usual_iff _ |>.mp ((G.usual i hi).1 ?_)
    have hc := hc.resolve_left fun h => absurd (BitVec.lt_def.mp h) (Nat.not_lt.mpr hn)
    rwa [e3] at hc
  subst e1 e2
  have f0 : l3 100 = l 100 := (s3 100 (by simp)).trans d0
  rw [wp_test]
  intro hc
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ownOk_holds (N := N) (by rw [f0]; exact G.coded) hc
  rw [f0] at o1 o2
  refine ⟨rfl, rfl, fun j hj => (h1 j hj).1, fun j hj => (h1 j hj).2, fun a ha => h2 a ?_, fun x hx hn => ?_, o2, o3, o4, G, o5, o6⟩
  · rw [BitVec.lt_def, BitVec.toNat_add]
    show _ < ((l 100).toNat + 1) % 2 ^ 32
    omega
  · have e := o1 x hx hn
    refine ⟨e, h3 (.ofNat 32 x.1) ?_ hn _ e⟩
    exact (by decide : ∀ x ∈ ownIds, BitVec.ofNat 32 x.1 < (6 : Word)) x hx

def table : Stmt := gate ;; marks

theorem table_ok {v : Version} {N : Nat → Name} (hN : Named spell z (z 119 0).toNat N)
    (hv : f.version = some v) (hc : (z 119 3).toNat = code v)
    (hr : Read m z (z 119 0).toNat (z 119 1).toNat (z 119 2).toNat N I f) (hs : (z 119 0).toNat < 2 ^ 32 - 1) :
    table.wp T (fun _ _ _ => (∃ Φ, Φ.version = v ∧ Passed f Φ) ∧ Found z (z 119 0) (z 119 1) (z 119 2) N ∧
      Marked z (z 119 0) (z 119 1) N f) m z l := by
  simp only [table, wp_seq]
  refine wp_mono (fun m1 z1 l1 ⟨⟨e1, e2, e3, e4, _⟩, F, G, hP⟩ => ?_) (gate_ok hN hv hc hs hr)
  subst e1 e2
  obtain ⟨Φ, _, P⟩ := id hP
  rw [← e3] at G
  rw [← e3, ← e4] at F ⊢
  exact wp_mono (fun _ _ _ ⟨_, _, h⟩ => ⟨hP, F, h⟩)
    (marks_ok (nd := z1 119 2) P.twice F G (by rwa [e3, e4]) (by rwa [e3]))

end Soulgem.GateW
