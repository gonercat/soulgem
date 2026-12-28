module

public import Soulgem.Checker.Gate.Usual

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### What the arrays say of whole records

For the constant with number `j`: 89 its number of parameters, 90 of indices (its place, for a
constructor), 91 its Booleans, 92 of motives, 99 of minor premises (of fields, for a constructor); 79 is
the type of a constructor; the rules of a recursor are the 108 from 100 on in the arrays 101 to 103, which
hold constructor, number of fields and right side. -/

def bits : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bits bs

theorem bits_injective {bs bs' : List Bool} (hl : bs.length = bs'.length) (h : bits bs = bits bs') :
    bs = bs' := by
  induction bs generalizing bs' with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons b bs ih =>
    obtain _ | ⟨b', bs'⟩ := bs'
    · cases hl
    simp only [bits] at h
    have : b = b' := by cases b <;> cases b' <;> simp_all <;> omega
    subst this
    rw [ih (Nat.succ.inj hl) (by omega)]

def _root_.Soulgem.IndType.bools (t : IndType) : List Bool := t.isUnsafe :: t.isRec :: match t.flags with
  | .v310 r => [false, r, false, false, false, false]
  | .v320 i k p e l => [true, i, k, p, e, l]

section
variable (m : Mem) (z : Scr) (n : Nat) (N : Nat → Name)

structure TypeAt (j : Word) (t : IndType) : Prop where
  const : ConstAt m z n N j t.toConst
  nparams : (z 89 j).toNat = t.nparams
  nindices : (z 90 j).toNat = t.nindices
  bools : (z 91 j).toNat = bits t.bools
  nnested : (z 76 j).toNat = t.nnested
  all : t.all = namesAt z N (z 71 j) (z 72 j)
  ctors : t.ctors = namesAt z N (z 74 j) (z 75 j)

structure CtorAt (j : Word) (t : Ctor) : Prop where
  const : ConstAt m z n N j t.toConst
  induct : (z 79 j).toNat ≤ n ∧ t.induct = N (z 79 j).toNat
  cidx : (z 90 j).toNat = t.cidx
  nparams : (z 89 j).toNat = t.nparams
  nfields : (z 99 j).toNat = t.nfields
  bools : (z 91 j).toNat = bits [t.isUnsafe]

structure RuleAt (j : Word) (r : Rule) : Prop where
  ctor : (z 101 j).toNat ≤ n ∧ r.ctor = N (z 101 j).toNat
  nfields : (z 102 j).toNat = r.nfields
  rhs : TermAt m z n N (z 103 j) r.rhs

structure RecAt (j : Word) (t : Recursor) : Prop where
  const : ConstAt m z n N j t.toConst
  nparams : (z 89 j).toNat = t.nparams
  nindices : (z 90 j).toNat = t.nindices
  nmotives : (z 92 j).toNat = t.nmotives
  nminors : (z 99 j).toNat = t.nminors
  bools : (z 91 j).toNat = bits [t.isUnsafe, t.k]
  all : t.all = namesAt z N (z 71 j) (z 72 j)
  rules : t.rules.length = (z 108 j).toNat ∧
    ∀ i (h : i < t.rules.length), RuleAt m z n N (z 100 j + .ofNat 32 i) t.rules[i]

def Each {α : Type} (R : Word → α → Prop) (j : Word) (ts : List α) : Prop :=
  ∀ i (h : i < ts.length), R (j + .ofNat 32 i) ts[i]

def quotCode : QuotKind → Nat
  | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3

def DeclAt (i : Word) : Decl → Prop
  | .axiom c u => z 93 i = 0 ∧ ConstAt m z n N (z 94 i) c ∧ (u = true ↔ z 70 (z 94 i) = 0)
  | .inductive ts cs rs => z 93 i = 2 ∧ (z 95 i).toNat = ts.length ∧ (z 96 i).toNat = cs.length ∧
      (z 97 i).toNat = rs.length ∧ Each (TypeAt m z n N) (z 94 i) ts ∧
      Each (CtorAt m z n N) (z 94 i + z 95 i) cs ∧
      Each (RecAt m z n N) (z 94 i + z 95 i + z 96 i) rs
  | .quot c k => z 93 i = 1 ∧ ConstAt m z n N (z 94 i) c ∧ (z 107 i).toNat = quotCode k
  | _ => 2 < z 93 i

end

def isNames (us : List Name) : Tst := isParams isName us

def isNat (a k : Nat) : Cnd := is (.peek a here) k

/-- The names of levels in the records below. They are written for the parameter `v`, which stands for the first one of the file's
declaration, in local 120; `u` stands for the level of a motive. -/
def levels : List Name := [`u, `v]
def isLevelName (u : Name) : Bool := levels.any (same u)

def levelNamed (u : Name) (e : Exp) : Cnd :=
  if same u `v then .eq e (.var 120)
  else .or (.and (isName `u (.var 120)) (isName `u_1 e)) (.and (.not (isName `u (.var 120))) (isName `u e))

def renV (p : Name) : Name → Name
  | .str .anonymous "v" => p
  | _ => motiveLevel p

def levelT (s : File.Stated) : Name → Exp → Cnd := if (headParam s).isSome then levelNamed else isName
def renOf (s : File.Stated) (p : Name) : Name → Name := if (headParam s).isSome then renV p else id

def isEach {α : Type} (p : α → Tst) : List α → Tst
  | [] => .yes
  | t :: ts => .and (p t) (.at (.add here (.lit 1)) (isEach p ts))

def isType (t : IndType) : Tst :=
  .on (.and (isNat 89 t.nparams) (.and (isNat 90 t.nindices) (.and (isNat 91 (bits t.bools))
    (.and (isNat 76 t.nnested) (.and (isNat 72 t.all.length) (isNat 75 t.ctors.length))))))
    (.and (.at (.peek 71 here) (isNames t.all)) (.at (.peek 74 here) (isNames t.ctors)))

def isCtor (t : Ctor) : Tst :=
  .chk (.and (isName t.induct (.peek 79 here)) (.and (isNat 90 t.cidx) (.and (isNat 89 t.nparams)
    (.and (isNat 99 t.nfields) (isNat 91 (bits [t.isUnsafe]))))))

def isRule (P : Name → Exp → Cnd) (r : Rule) : Tst :=
  .on (.and (isName r.ctor (.peek 101 here)) (isNat 102 r.nfields)) (.at (.peek 103 here) (isTerm P r.rhs))

def isRecursor (P : Name → Exp → Cnd) (t : Recursor) : Tst :=
  .on (.and (isNat 89 t.nparams) (.and (isNat 90 t.nindices) (.and (isNat 92 t.nmotives) (.and (isNat 99 t.nminors)
    (.and (isNat 91 (bits [t.isUnsafe, t.k])) (.and (isNat 72 t.all.length) (isNat 108 t.rules.length)))))))
    (.and (isConst P t.toConst) (.and (.at (.peek 71 here) (isNames t.all)) (.at (.peek 100 here) (isEach (isRule P) t.rules))))

def byFormat {α : Type} [DecidableEq α] (f : Version → α) (t : α → Tst) : Tst :=
  if f .v310 = f .v320 then t (f .v310) else .ite (is (.peek 119 (.lit 3)) 310) (t (f .v310)) (t (f .v320))

def ownDecls (v : Version) (p : Name) : List Decl :=
  [.axiom ⟨`propext, [], propextRaw⟩ false, .axiom ⟨`Classical.choice, [p], choiceRaw p⟩ false,
    .axiom ⟨`Quot.sound, [p], quotSoundRaw v p⟩ false] ++
  [eqRaw v p, iffRaw v, nonemptyRaw v p, natRaw v, falseRaw v].map fun b => .inductive b.types b.ctors b.recs

def kindOf : Option Decl → Nat
  | some (.axiom _ false) => 1
  | some (.inductive ..) => 2
  | _ => 0

def typesOf : Option Decl → Option (List IndType) | some (.inductive ts _ _) => some ts | _ => none
def ctorsOf : Option Decl → Option (List Ctor) | some (.inductive _ cs _) => some cs | _ => none
def recsOf : Option Decl → Option (List Recursor) | some (.inductive _ _ rs) => some rs | _ => none

def kindT : Nat → Tst
  | 1 => .chk (.not (is (.peek 70 (.peek 94 here)) 0))
  | 2 => .yes
  | _ => .no

def partT {α : Type} (k : Nat) (a : Exp) (p : α → Tst) : Option (List α) → Tst
  | some ts => .on (isNat k ts.length) (.at a (isEach p ts))
  | none => .yes

def restOf (P : Name → Exp → Cnd) (r : Version → Option Decl) : Tst :=
  .and (byFormat (fun v => kindOf (r v)) kindT) (.and (byFormat (fun v => typesOf (r v)) (partT 95 (.peek 94 here) isType))
    (.and (byFormat (fun v => ctorsOf (r v)) (partT 96 (.add (.peek 94 here) (.peek 95 here)) isCtor))
      (byFormat (fun v => recsOf (r v)) (partT 97 (.add (.add (.peek 94 here) (.peek 95 here)) (.peek 96 here)) (isRecursor P)))))

def quotT (c : Name) : Tst := byFormat (fun v => quotType v c) fun
  | some x => .on (isNat 107 (quotCode (quotKind c))) (.at (.peek 94 here) (isConst isName ⟨c, x.1, x.2⟩))
  | none => .no

theorem renT_id (t : Tree) : renT id t = t := by
  have l (a : RawLevel) : renL id a = a := by induction a <;> simp_all [renL]
  have ls (us : List RawLevel) : us.map (renL id) = us := by simp [funext l]
  induction t <;> simp_all [renT]

theorem renC_id (c : Const) : renC id c = c := by simp [renC, renT_id]

def renType (ρ : Name → Name) (t : IndType) : IndType := { t with toConst := renC ρ t.toConst }
def renCtor (ρ : Name → Name) (t : Ctor) : Ctor := { t with toConst := renC ρ t.toConst }
def renRule (ρ : Name → Name) (r : Rule) : Rule := { r with rhs := renT ρ r.rhs }
def renRec (ρ : Name → Name) (t : Recursor) : Recursor := { t with toConst := renC ρ t.toConst, rules := t.rules.map (renRule ρ) }

def renD (ρ : Name → Name) : Decl → Decl
  | .axiom c u => .axiom (renC ρ c) u
  | .inductive ts cs rs => .inductive (ts.map (renType ρ)) (cs.map (renCtor ρ)) (rs.map (renRec ρ))
  | d => d

def plainN (c : Const) : Bool := plainC c && (paramsC c).all isLevelName

def smallN (ks : List Nat) : Bool := ks.all fun k => decide (k < 2 ^ 32)

def plainType (t : IndType) : Bool := plainN t.toConst && t.all.all own && t.ctors.all own &&
  smallN [t.nparams, t.nindices, bits t.bools, t.nnested, t.all.length, t.ctors.length]

def plainCtor (t : Ctor) : Bool := plainN t.toConst && own t.induct &&
  smallN [t.cidx, t.nparams, t.nfields, bits [t.isUnsafe]]

def plainRule (r : Rule) : Bool := own r.ctor && smallN [r.nfields] && plainT r.rhs &&
  (paramsT r.rhs).all isLevelName

def plainRec (t : Recursor) : Bool := plainN t.toConst && t.all.all own && t.rules.all plainRule &&
  smallN [t.nparams, t.nindices, t.nmotives, t.nminors, bits [t.isUnsafe, t.k], t.all.length, t.rules.length]

def plainD : Decl → Bool
  | .axiom c _ => plainN c
  | .inductive ts cs rs => ts.all plainType && cs.all plainCtor && rs.all plainRec &&
      smallN [ts.length, cs.length, rs.length]
  | _ => true

section
variable {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name} {P : Name → Exp → Cnd} {ρ : Name → Name}

def code : Version → Nat | .v310 => 310 | .v320 => 320

theorem byFormat_holds {α : Type} [DecidableEq α] {f : Version → α} {t : α → Tst} {v : Version}
    (hv : (z 119 3).toNat = code v) : (byFormat f t).holds m z l ↔ (t (f v)).holds m z l := by
  unfold byFormat
  split
  · next h => cases v <;> simp [h]
  · have e : (is (.peek 119 (.lit 3)) 310).holds m z l ↔ v = .v310 := by
      rw [is_holds (by decide)]
      simp only [Exp.eval, hv]
      cases v <;> simp [code]
    simp only [Tst.holds, e]
    cases v <;> simp

theorem isNat_holds {a k : Nat} (hk : k < 2 ^ 32) {w : Word} :
    (isNat a k).holds m z (updL l 0 w) ↔ (z a w).toNat = k := by
  simp only [isNat, is_holds hk, Exp.eval, here_eval]

variable (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
include hC h73

omit h73 in
theorem nameParams {us : List Name} (hu : us.all own) : Params m z l n N isName id us :=
  fun u h _ _ he => isName_holds hC (List.all_eq_true.mp hu u h) he

theorem isNames_eq {us us' : List Name} {a k : Word} (hu : us.all own) (hk : k.toNat = us.length)
    (h' : us' = namesAt z N a k) (h : (isNames us).holds m z (updL l 0 a)) : us' = us := by
  have := (isParams_holds h73 (nameParams hC hu)).mp h
  rw [h', namesAt, hk, this, List.map_id]

omit h73 in
theorem level_params (hi : ∀ a b : Word, a.toNat ≤ n → b.toNat ≤ n → N a.toNat = N b.toNat → a = b) (h0 : (l 120).toNat ≤ n) :
    Params m z l n N levelNamed (renV (N (l 120).toNat)) levels := fun u hu w e he => by
  have e0 : (Exp.var 120).eval m z (updL l 0 w) = l 120 := by simp [Exp.eval, updL]
  have h1 := isName_holds (m := m) (l := updL l 0 w) hC (c := `u) (by decide) (e := .var 120) (by rw [e0]; exact h0)
  have h2 := isName_holds (m := m) (l := updL l 0 w) hC (c := `u) (by decide) he
  have h3 := isName_holds (m := m) (l := updL l 0 w) hC (c := `u_1) (by decide) he
  rw [e0] at h1
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · rw [show levelNamed `u e = .or (.and (isName `u (.var 120)) (isName `u_1 e)) (.and (.not (isName `u (.var 120))) (isName `u e)) from rfl,
      show ∀ p, renV p `u = motiveLevel p from fun _ => rfl]
    simp only [Cnd.holds, h1, h2, h3]
    generalize N (l 120).toNat = p
    unfold motiveLevel
    split
    · simp
    · next h => simp [show p ≠ `u from h]
  · rw [show levelNamed `v e = .eq e (.var 120) from rfl, show ∀ p, renV p `v = p from fun _ => rfl]
    simp only [Cnd.holds, e0]
    exact ⟨fun h => congrArg (fun w => N w.toNat) h, fun h => hi _ _ he h0 h⟩

omit hC h73 in
theorem mem_levels {us : List Name} (h : us.all isLevelName) : ∀ u ∈ us, u ∈ levels := fun u hu => by
  obtain ⟨a, h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu)
  exact eq_of_same h2 ▸ h1

theorem isC_eq (hL : Params m z l n N P ρ levels) {c c' : Const} (hc : plainN c) {w : Word} (h' : ConstAt m z n N w c')
    (h : (isConst P c).holds m z (updL l 0 w)) : c' = renC ρ c := by
  simp only [plainN, Bool.and_eq_true] at hc
  exact (isConst_holds hC h73 hc.1 h' (hL.mono (mem_levels hc.2))).mp h

omit hC h73 in
theorem isEach_eq {α β : Type} {R : Word → α → Prop} {p : α → Tst} {q : α → Bool} {g : α → β} {r : α → α}
    (hp : ∀ t t' (w : Word), q t → R w t' → g t' = g (r t) → (p t).holds m z (updL l 0 w) → t' = r t)
    {ts ts' : List α} (hq : ts.all q) (hg : ts'.map g = (ts.map r).map g) {w : Word}
    (h' : Each R w ts') (h : (isEach p ts).holds m z (updL l 0 w)) : ts' = ts.map r := by
  induction ts generalizing ts' w with
  | nil => simpa using hg
  | cons t ts ih =>
    obtain _ | ⟨t', ts'⟩ := ts'
    · cases hg
    simp only [List.all_cons, Bool.and_eq_true] at hq
    simp only [List.map_cons, List.cons.injEq] at hg
    simp only [isEach, and_holds, at_holds, Exp.eval, here_eval] at h
    have h0 := h' 0 (Nat.succ_pos _)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [List.map_cons, hp t t' w hq.1 h0 hg.1 h.1, ih hq.2 hg.2 (fun i hi => ?_) h.2]
    have := h' (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.getElem_cons_succ, BitVec.ofNat_add] at this
    rwa [BitVec.add_assoc, BitVec.add_comm (1 : Word)]

theorem isType_eq (t t' : IndType) (w : Word) (hq : plainType t) (h' : TypeAt m z n N w t')
    (e1 : t'.toConst = (renType ρ t).toConst) (h : (isType t).holds m z (updL l 0 w)) : t' = renType ρ t := by
  simp only [plainType, smallN, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4, q5, q6, q7, q8, q9, -⟩ := hq
  simp only [isType, on_holds, and_holds, at_holds, Cnd.holds, isNat_holds, q4, q5, q6, q7, q8, q9, Exp.eval, here_eval,
    h'.nparams, h'.nindices, h'.bools, h'.nnested] at h
  obtain ⟨⟨h2, h3, h4, h5, h6, h8⟩, h7, h9⟩ := h
  have e2 := isNames_eq hC h73 q2 h6 h'.all h7
  have e3 := isNames_eq hC h73 q3 h8 h'.ctors h9
  obtain ⟨c, _, _, _, _, _, r, s, fl⟩ := t
  obtain ⟨c', _, _, _, _, _, r', s', fl'⟩ := t'
  simp only at h2 h3 h5 e1 e2 e3
  subst h2 h3 h5 e1 e2 e3
  have : r' = r ∧ s' = s ∧ fl' = fl := by
    have h4 := bits_injective (by cases fl <;> cases fl' <;> rfl) h4
    cases fl <;> cases fl' <;> simp_all [IndType.bools]
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

omit h73 in
theorem isCtor_eq (t t' : Ctor) (w : Word) (hq : plainCtor t) (h' : CtorAt m z n N w t')
    (e1 : t'.toConst = (renCtor ρ t).toConst) (h : (isCtor t).holds m z (updL l 0 w)) : t' = renCtor ρ t := by
  simp only [plainCtor, smallN, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hq
  obtain ⟨⟨q1, q2⟩, q3, q4, q5, q6, -⟩ := hq
  simp only [isCtor, Tst.holds, Cnd.holds, isNat_holds, q3, q4, q5, q6, h'.nparams, h'.cidx,
    h'.bools, h'.nfields] at h
  obtain ⟨h2, h3, h4, h5, h6⟩ := h
  have hi := isName_holds (m := m) (l := updL l 0 w) hC q2 (e := .peek 79 here)
    (by simpa only [Exp.eval, here_eval] using h'.induct.1)
  have e2 := hi.mp h2
  simp only [Exp.eval, here_eval] at e2
  have e5 := h'.induct.2.trans e2
  clear e2 hi h2 h' q1 q2 q3 q4 q5 q6
  obtain ⟨c, _, _, _, _, s⟩ := t
  obtain ⟨c', _, _, _, _, s'⟩ := t'
  simp only at h3 h4 h5 h6 e1 e5
  subst h3 h4 h5 e1 e5
  cases s <;> cases s' <;> first | rfl | cases h6

omit h73 in
theorem isRule_eq (hL : Params m z l n N P ρ levels) (t t' : Rule) (w : Word) (hq : plainRule t) (h' : RuleAt m z n N w t') (_ : () = ())
    (h : (isRule P t).holds m z (updL l 0 w)) : t' = renRule ρ t := by
  simp only [plainRule, smallN, Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨q1, q2, -⟩, q3⟩, q4⟩ := hq
  simp only [isRule, on_holds, at_holds, Cnd.holds, isNat_holds, q2, Exp.eval, here_eval, h'.nfields] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hi := isName_holds (m := m) (l := updL l 0 w) hC q1 (e := .peek 101 here)
    (by simpa only [Exp.eval, here_eval] using h'.ctor.1)
  have e1 := hi.mp h1
  simp only [Exp.eval, here_eval] at e1
  have e5 := h'.ctor.2.trans e1
  have e2 := (isTerm_holds hC q3 (hL.mono (mem_levels q4)) h'.rhs).mp h3
  clear e1 hi h1 h3 h' q1 q2 q3 q4
  obtain ⟨_, _, _⟩ := t
  obtain ⟨_, _, _⟩ := t'
  simp only at h2 e5 e2
  subst h2 e5 e2
  rfl

theorem isRecursor_eq (hL : Params m z l n N P ρ levels) (t t' : Recursor) (w : Word) (hq : plainRec t) (h' : RecAt m z n N w t') (_ : () = ())
    (h : (isRecursor P t).holds m z (updL l 0 w)) : t' = renRec ρ t := by
  simp only [plainRec, smallN, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4, q5, q6, q7, q8, q9, q10, -⟩ := hq
  simp only [isRecursor, on_holds, and_holds, at_holds, Cnd.holds, isNat_holds, q4, q5, q6, q7, q8, q9, q10, Exp.eval,
    here_eval, h'.nparams, h'.nindices, h'.bools, h'.nmotives, h'.nminors] at h
  obtain ⟨⟨h2, h3, h4, h5, h6, h7, h9⟩, h1, h8, h10⟩ := h
  have e1 := isC_eq hC h73 hL q1 h'.const h1
  have e2 := isNames_eq hC h73 q2 h7 h'.all h8
  have e3 := isEach_eq (g := fun _ => ()) (isRule_eq hC hL) q3 (by simp [List.map_const', Function.comp_def, h'.rules.1, h9]) h'.rules.2 h10
  obtain ⟨c, _, _, _, _, _, _, k, s⟩ := t
  obtain ⟨c', _, _, _, _, _, _, k', s'⟩ := t'
  simp only at h2 h3 h4 h5 h6 e1 e2 e3
  subst h2 h3 h4 h5 e1 e2 e3
  cases k <;> cases k' <;> cases s <;> cases s' <;> first | rfl | cases h6

theorem rest_eq (hL : Params m z l n N P ρ levels) {v : Version} (hv : (z 119 3).toNat = code v) {r : Version → Option Decl} {d d' : Decl}
    (hd : r v = some d) (hq : plainD d) {i : Word} (h' : DeclAt m z n N i d') (hs : File.stated d' = File.stated (renD ρ d))
    (h : (restOf P r).holds m z (updL l 0 i)) : d' = renD ρ d := by
  simp only [restOf, and_holds, byFormat_holds hv, hd] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases d with
  | «axiom» c u =>
    cases u with
    | true => simp [kindOf, kindT, Tst.holds] at h1
    | false =>
      cases d' <;> simp only [renD, File.stated, reduceCtorEq, Option.some.injEq, File.Stated.axiom.injEq] at hs
      next c' u' =>
        subst hs
        simp only [kindOf, kindT, Tst.holds, is, Cnd.holds, Exp.eval, here_eval] at h1
        cases u' with
        | true => exact absurd (h'.2.2.mp rfl) h1
        | false => rfl
  | «inductive» ts cs rs =>
    cases d' <;> simp only [renD, File.stated, reduceCtorEq, Option.some.injEq, File.Stated.type.injEq] at hs
    next ts' cs' rs' =>
      obtain ⟨-, a1, a2, a3, a4, a5, a6⟩ := h'
      simp only [plainD, smallN, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hq
      obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4, q5, q6, -⟩ := hq
      simp only [typesOf, ctorsOf, recsOf, partT, on_holds, at_holds, isNat_holds q4, isNat_holds q5, isNat_holds q6,
        Exp.eval, here_eval, a1, a2, a3] at h2 h3 h4
      obtain ⟨e1, e2⟩ := List.append_inj hs (by simp [h2.1])
      rw [renD, isEach_eq (isType_eq hC h73) q1 e1 a4 h2.2, isEach_eq (isCtor_eq hC) q2 e2 a5 h3.2,
        isEach_eq (g := fun _ => ()) (isRecursor_eq hC h73 hL) q3 (by simp [List.map_const', Function.comp_def, h4.1]) a6 h4.2]
  | _ => simp [kindOf, kindT, Tst.holds] at h1

theorem quot_eq {v : Version} (hv : (z 119 3).toNat = code v) {c : Name} (hc : c ∈ quotNames) {i : Word} {c' : Const}
    {k : QuotKind} (h' : DeclAt m z n N i (.quot c' k)) (h : (quotT c).holds m z (updL l 0 i)) :
    fixedQuot v (c', k) ∧ c'.name = c := by
  have plain : ∀ v x, quotType v c = some x → plainN ⟨c, x.1, x.2⟩ ∧ quotCode (quotKind c) < 2 ^ 32 := by
    intro v x hx
    simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [quotType, reduceCtorEq, ite_true, ite_false, Lean.Name.str.injEq, String.reduceEq, and_false, and_true,
        Option.some.injEq] at hx <;> subst hx <;> cases v <;> simp [quotKind] <;> decide +kernel
  simp only [quotT, byFormat_holds hv] at h
  cases hx : quotType v c with
  | none => rw [hx] at h; exact h.elim
  | some x =>
    rw [hx] at h
    obtain ⟨p1, p2⟩ := plain v x hx
    simp only [on_holds, at_holds, isNat_holds p2, Exp.eval, here_eval] at h
    have e := (isC_eq hC h73 (nameParams hC (by decide)) p1 h'.2.1 h.2).trans (renC_id _)
    have e2 : quotCode k = quotCode (quotKind c) := h'.2.2.symm.trans h.1
    have e2 : k = quotKind c := by revert e2; cases k <;> cases quotKind c <;> simp [quotCode]
    subst e e2
    exact ⟨⟨hx, rfl⟩, rfl⟩

end

end Soulgem.GateW
