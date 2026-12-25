module

public import Soulgem.Checker.Gate.Shapes
public import Soulgem.Theory.Gate.GateFacts

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### What the arrays say of declarations

For the constant with number `j`: 86 the number of its level parameters, 87 where they start in array
73, and 88 its type. For the declaration with number `i`: 93 its kind (0 an axiom, 1 a quotient
constant, 2 inductive, more for the others), 94 its first constant, 95 to 97 how many types,
constructors and recursors it has; their constants follow in this order. -/

section
variable (m : Mem) (z : Scr) (n : Nat) (N : Nat → Name)

structure ConstAt (j : Word) (c : Const) : Prop where
  name : (z 66 j).toNat ≤ n ∧ c.name = N (z 66 j).toNat
  params : c.params = namesAt z N (z 87 j) (z 86 j)
  type : TermAt m z n N (z 88 j) c.type

inductive ConstsAt : Word → List Const → Prop
  | nil {j} : ConstsAt j []
  | cons {j c cs} : ConstAt m z n N j c → ConstsAt (j + 1) cs → ConstsAt j (c :: cs)

def StatedAt (i : Word) : Decl → Prop
  | .axiom c _ => z 93 i = 0 ∧ ConstAt m z n N (z 94 i) c
  | .quot c _ => z 93 i = 1 ∧ ConstAt m z n N (z 94 i) c
  | .inductive ts cs _ => z 93 i = 2 ∧ (z 95 i).toNat = ts.length ∧ (z 96 i).toNat = cs.length ∧
      ts.length + cs.length < 2 ^ 32 ∧
      ConstsAt m z n N (z 94 i) (ts.map (·.toConst) ++ cs.map (·.toConst))
  | _ => 2 < z 93 i

end

def isParams (P : Name → Exp → Cnd) : List Name → Tst
  | [] => .yes
  | u :: us => .and (.chk (P u (.peek 73 here))) (.at (.add here (.lit 1)) (isParams P us))

def isConst (P : Name → Exp → Cnd) (c : Const) : Tst :=
  .on (.and (isName c.name (.peek 66 here)) (is (.peek 86 here) c.params.length))
    (.and (.at (.peek 87 here) (isParams P c.params)) (.at (.peek 88 here) (isTerm P c.type)))

def isConsts (P : Name → Exp → Cnd) : List Const → Tst
  | [] => .yes
  | c :: cs => .and (isConst P c) (.at (.add here (.lit 1)) (isConsts P cs))

def isStated (P : Name → Exp → Cnd) : File.Stated → Tst
  | .axiom c => .on (is (.peek 93 here) 0) (.at (.peek 94 here) (isConst P c))
  | .quot c => .on (is (.peek 93 here) 1) (.at (.peek 94 here) (isConst P c))
  | .type cs => .on (.and (is (.peek 93 here) 2) (is (.add (.peek 95 here) (.peek 96 here)) cs.length))
      (.at (.peek 94 here) (isConsts P cs))

def ownStated : List File.Stated :=
  let new := File.usual `v (.max (.succ .zero) (.param `v))
  File.usual `v (.param `v) ++ (new.drop 5).take 1 ++ new.drop 9

def isFirst (_ : Name) (e : Exp) : Cnd := .eq e (.var 120)

def renC (ρ : Name → Name) (c : Const) : Const := ⟨c.name, c.params.map ρ, renT ρ c.type⟩

def renS (ρ : Name → Name) : File.Stated → File.Stated
  | .axiom c => .axiom (renC ρ c)
  | .quot c => .quot (renC ρ c)
  | .type cs => .type (cs.map (renC ρ))

def plainC (c : Const) : Bool := own c.name && plainT c.type && decide (c.params.length < 2 ^ 32)

def paramsC (c : Const) : List Name := c.params ++ paramsT c.type

def constsS : File.Stated → List Const
  | .axiom c | .quot c => [c]
  | .type cs => cs

def plainS (s : File.Stated) : Bool :=
  (constsS s).all plainC && decide ((constsS s).length < 2 ^ 32)

section
variable {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name}
  {spell : String → List Nat} {P : Name → Exp → Cnd} {ρ : Name → Name}

theorem Params.mono {us vs : List Name} (h : Params m z l n N P ρ us) (hs : ∀ u ∈ vs, u ∈ us) :
    Params m z l n N P ρ vs := fun u hu => h u (hs u hu)

theorem namesAt_length {a k : Word} : (namesAt z N a k).length = k.toNat := by simp [namesAt]

theorem and_holds {t u : Tst} : (Tst.and t u).holds m z l ↔ t.holds m z l ∧ u.holds m z l := Iff.rfl

theorem isParams_holds (h73 : ∀ a, (z 73 a).toNat ≤ n) {us : List Name} (hP : Params m z l n N P ρ us)
    {w : Word} : (isParams P us).holds m z (updL l 0 w) ↔
      (List.range us.length).map (fun i => N (z 73 (w + .ofNat 32 i)).toNat) = us.map ρ := by
  induction us generalizing w with
  | nil => simp [isParams, yes_holds]
  | cons u us ih =>
    have h1 := hP u (.head _) w (.peek 73 here) (h73 _)
    simp only [Exp.eval, here_eval] at h1
    simp only [isParams, and_holds, at_holds, Tst.holds, h1, ih (hP.mono fun _ => .tail _), Exp.eval, here_eval,
      List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    simp only [BitVec.add_zero]
    refine and_congr_right fun _ => ?_
    rw [updL_updL]
    refine (ih (hP.mono fun _ => .tail _)).trans ?_
    rw [show (fun i => N (z 73 (w + 1 + .ofNat 32 i)).toNat) =
      (fun i => N (z 73 (w + .ofNat 32 i)).toNat) ∘ Nat.succ from
      funext fun i => by simp only [Function.comp, Nat.succ_eq_add_one, BitVec.ofNat_add,
        BitVec.add_assoc, BitVec.add_comm (.ofNat 32 i)]; rfl]

theorem isConst_holds (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
    {c c' : Const} (hc : plainC c) {w : Word} (h : ConstAt m z n N w c') (hP : Params m z l n N P ρ (paramsC c)) :
    (isConst P c).holds m z (updL l 0 w) ↔ c' = renC ρ c := by
  simp only [plainC, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨n', ps', t'⟩ := c'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only at h2 h3 h4
  have hn := isName_holds (m := m) (l := updL l 0 w) hC hc.1.1 (e := .peek 66 here) (by simpa only [Exp.eval, here_eval] using h1)
  simp only [Exp.eval, here_eval] at hn
  simp only [isConst, on_holds, Cnd.holds, and_holds, at_holds, is_holds hc.2, hn, renC,
    Const.mk.injEq, h2, Exp.eval, here_eval, and_assoc]
  refine and_congr_right fun _ => ?_
  by_cases he : (z 86 w).toNat = c.params.length
  · simp only [he, true_and]
    refine and_congr ((isParams_holds h73 (hP.mono fun u hu => List.mem_append.mpr (.inl hu))).trans ?_)
      (isTerm_holds hC hc.1.2 (hP.mono fun u hu => List.mem_append.mpr (.inr hu)) h4)
    rw [h3, namesAt, he]
  · simp only [he, false_and, false_iff, not_and]
    intro h5
    exact absurd (by rw [← namesAt_length (z := z) (N := N) (a := z 87 w), ← h3, h5, List.length_map]) he

theorem isConsts_holds (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
    {cs cs' : List Const} (hl : cs.length = cs'.length) (hc : cs.all plainC) {w : Word}
    (h : ConstsAt m z n N w cs') (hP : ∀ c ∈ cs, Params m z l n N P ρ (paramsC c)) :
    (isConsts P cs).holds m z (updL l 0 w) ↔ cs' = cs.map (renC ρ) := by
  induction cs generalizing w cs' with
  | nil => cases h <;> simp_all [isConsts, yes_holds]
  | cons c cs ih =>
    cases h with
    | nil => simp at hl
    | cons h1 h2 =>
      simp only [List.all_cons, Bool.and_eq_true] at hc
      simp only [isConsts, and_holds, at_holds, Exp.eval, here_eval, List.map_cons, List.cons.injEq]
      exact and_congr (isConst_holds hC h73 hc.1 h1 (hP _ (.head _)))
        (ih (by simpa using hl) hc.2 h2 fun c hc => hP c (.tail _ hc))

theorem isStated_holds (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
    {s : File.Stated} (hc : plainS s) {i : Word} {d : Decl} (h : StatedAt m z n N i d)
    (hP : ∀ c ∈ constsS s, Params m z l n N P ρ (paramsC c)) :
    (isStated P s).holds m z (updL l 0 i) ↔ File.stated d = some (renS ρ s) := by
  simp only [plainS, Bool.and_eq_true, decide_eq_true_eq] at hc
  have two {w : Word} {k : Nat} (hw : 2 < w) (hk : k ≤ 2) : w ≠ .ofNat 32 k := by bv_omega
  cases s with
  | «axiom» c | quot c =>
    simp only [constsS, List.all_cons, List.all_nil, Bool.and_true, List.mem_singleton, forall_eq] at hc hP
    simp only [isStated, on_holds, at_holds, Cnd.holds, is, Exp.eval, here_eval, renS]
    cases d <;> simp only [StatedAt] at h <;>
      first
      | simp only [File.stated, two h (Nat.zero_le 2), two h (Nat.le_succ 1), false_and, reduceCtorEq]
      | (simp only [File.stated, Option.some.injEq, File.Stated.axiom.injEq, File.Stated.quot.injEq]
         exact (and_iff_right h.1).trans (isConst_holds hC h73 hc.1 h.2 hP))
      | exact iff_of_false (fun h' => absurd (h.1.symm.trans h'.1) (by decide)) nofun
  | type cs =>
    simp only [constsS] at hc hP
    simp only [isStated, on_holds, at_holds, Cnd.holds, is_holds hc.2, renS]
    cases d <;> simp only [StatedAt] at h <;> simp only [is, Cnd.holds, Exp.eval, here_eval]
    case «inductive» ts cs' rs =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [File.stated, Option.some.injEq, File.Stated.type.injEq, BitVec.toNat_add,
        h2, h3, Nat.mod_eq_of_lt h4, and_assoc]
      refine (and_iff_right h1).trans ?_
      by_cases hl : ts.length + cs'.length = cs.length
      · simp only [hl, true_and]
        exact isConsts_holds hC h73 (by simp [hl]) hc.1 h5 hP
      · refine ⟨fun h => absurd h.1 hl, fun h => absurd ?_ hl⟩
        simpa using congrArg List.length h
    all_goals
      refine iff_of_false (fun h' => ?_) nofun
      first
      | exact two h (Nat.le_refl 2) h'.1.1
      | exact absurd (h.1.symm.trans h'.1.1) (by decide)

theorem mem_ownStated {v : Name} {s : File.Stated} :
    s ∈ File.usual v (.param v) ++ File.usual v (.max (.succ .zero) (.param v)) ↔
      ∃ s₀ ∈ ownStated, s = renS (fun _ => v) s₀ := by
  have : File.usual v (.param v) ++ File.usual v (.max (.succ .zero) (.param v)) =
    (File.usual `v (.param `v) ++ File.usual `v (.max (.succ .zero) (.param `v))).map
      (renS fun _ => v) := rfl
  rw [this]
  simp only [List.mem_map, eq_comm]
  refine exists_congr fun s₀ => and_congr_left fun _ => ?_
  simp only [ownStated, File.usual, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem _root_.Soulgem.Decl.usual_iff' (d : Decl) : d.usual ↔
    ∃ v, ∃ s ∈ ownStated, File.stated d = some (renS (fun _ => v) s) := by
  rw [d.usual_iff]
  constructor
  · rintro ⟨s, v, q, hq, h1, h2⟩
    obtain ⟨s₀, h3, rfl⟩ := mem_ownStated.mp (List.mem_append.mpr
      (hq.imp (fun e => e ▸ h2) (fun e => e ▸ h2)))
    exact ⟨v, s₀, h3, h1⟩
  · rintro ⟨v, s₀, h3, h1⟩
    rcases List.mem_append.mp (mem_ownStated.mpr ⟨s₀, h3, rfl⟩) with h | h
    · exact ⟨_, v, _, .inl rfl, h1, h⟩
    · exact ⟨_, v, _, .inr rfl, h1, h⟩

def headParam : File.Stated → Option Name
  | s => (constsS s).head?.bind (·.params.head?)

theorem headParam_ren {v : Name} {s : File.Stated} : headParam (renS (fun _ => v) s) =
    (headParam s).map fun _ => v := by
  rcases s with cs | c | c
  · rcases cs with _ | ⟨⟨n', _ | ⟨u, us⟩, t⟩, cs⟩ <;> rfl
  all_goals obtain ⟨n', _ | ⟨u, us⟩, t⟩ := c <;> rfl

theorem ConstAt.head {j : Word} {c : Const} (h : ConstAt m z n N j c) {u : Name}
    (hu : c.params.head? = some u) : u = N (z 73 (z 87 j)).toNat := by
  rw [h.params, namesAt, List.head?_map, Option.map_eq_some_iff] at hu
  obtain ⟨k, hk, rfl⟩ := hu
  rw [List.head?_range] at hk
  split at hk <;> cases hk
  simp

theorem headParam_at {i : Word} {d : Decl} (h : StatedAt m z n N i d) {s : File.Stated}
    (hd : File.stated d = some s) {u : Name} (hu : headParam s = some u) :
    u = N (z 73 (z 87 (z 94 i))).toNat := by
  cases d <;> simp only [StatedAt] at h <;> simp only [File.stated, reduceCtorEq, Option.some.injEq] at hd <;>
    subst hd
  case «inductive» ts cs rs =>
    obtain ⟨-, -, -, -, h⟩ := h
    revert h hu
    simp only [headParam, constsS]
    generalize ts.map (·.toConst) ++ cs.map (·.toConst) = cs
    intro hu h
    cases h with
    | nil => cases hu
    | cons h _ => exact h.head hu
  all_goals exact h.2.head hu

theorem plain_own : ∀ s ∈ ownStated, plainS s := by decide +kernel

theorem isFirst_holds (hC : Coded z n N) (h73 : ∀ a, (z 73 a).toNat ≤ n)
    (hi : ∀ a b : Word, a.toNat ≤ n → b.toNat ≤ n → N a.toNat = N b.toNat → a = b) (h0 : (l 120).toNat ≤ n)
    {s : File.Stated} (hs : s ∈ ownStated) {i : Word} {d : Decl} (h : StatedAt m z n N i d) :
    (isStated isFirst s).holds m z (updL l 0 i) ↔ File.stated d = some (renS (fun _ => N (l 120).toNat) s) :=
  isStated_holds hC h73 (plain_own s hs) h fun _ _ _ _ w e he => by
    have e0 : (Exp.var 120).eval m z (updL l 0 w) = l 120 := by simp [Exp.eval, updL]
    simp only [isFirst, Cnd.holds, e0]
    exact ⟨fun h => congrArg (fun w => N w.toNat) h, fun h => hi _ _ he h0 h⟩

theorem usual_of_stated {d : Decl} {v : Name} {s : File.Stated} (hs : s ∈ ownStated)
    (h : File.stated d = some (renS (fun _ => v) s)) : d.usual := (d.usual_iff').mpr ⟨v, s, hs, h⟩

theorem stated_of_usual {i : Word} {d : Decl} (h : StatedAt m z n N i d) (hu : d.usual) :
    ∃ s ∈ ownStated, File.stated d = some (renS (fun _ => N (z 73 (z 87 (z 94 i))).toNat) s) := by
  have free : ∀ s ∈ ownStated, headParam s = none →
      ∀ v v', renS (fun _ => v) s = renS (fun _ => v') s := by
    simp only [ownStated, File.usual, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;>
      first | exact fun _ _ _ => rfl | exact fun h => absurd h (by simp [headParam, constsS])
  obtain ⟨v, s, hs', h'⟩ := (d.usual_iff').mp hu
  refine ⟨s, hs', ?_⟩
  cases h0 : headParam s with
  | none => rw [h', free s hs' h0 v]
  | some u =>
    have := headParam_at h h' (by rw [headParam_ren, h0]; rfl)
    rw [h', show v = _ from this]

end

end Soulgem.GateW
