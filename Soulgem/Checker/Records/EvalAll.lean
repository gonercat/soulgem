module

public import Soulgem.Checker.Records.Other
public import Soulgem.Checker.Evaluate.AllOk
public import Soulgem.Checker.Numbers.Conlit
public import Soulgem.Whole.RStore
public import Soulgem.Checker.Records.All
public import Soulgem.Checker.Marks.Tabs

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {nm pn : Nat → Name} {P X : Fn → Stmt} {S : List Fn} {n : Nat}

theorem prog_prog (X : Fn → Stmt) : prog (prog X) = prog X := by funext f; cases f <;> rfl

structure EvalFns (P : Fn → Stmt) : Prop where
  own : prog P = P
  other : P .other = otherP
  litnum : P .litnum = numP .ld
  conlit : P .conlit = conlitP
  instkey : P .instkey = Levels.instkeyP
  marks : P .marks = marksP
  nat : NatFns P

section
variable {B : Blocks Φ} [Tabs B]

theorem litnum_ok (hX : X .litnum = numP .ld) (hp : X .place = placeP) (hi : ∀ j < n, InternSpec B (prog X) j) : LitnumSpec B (prog X) n := by
  intro m G p k hI
  show wp (prog X) _ n (X .litnum) _ _ _
  rw [hX]
  exact num_ok (by decide) rfl hp hi hI

theorem outside_all (hB : B.Lawful) (h : EvalFns P) (hl : ∀ n, LinstSpec B P n) (hR : Structs B)
    (hv : ∀ n, LevelsSpec B P n) (hk : ∀ n, InstSpec B P n) (hm : ∀ n, MarksSpec B P n)
    (ih : ∀ j < n, Inside B P j) : Outside B P n := by
  have hi : ∀ n, InternSpec B (prog P) n := fun n => intern_ok fun _ _ => resize_ok
  rw [← h.own] at ih ⊢
  exact {
    other := other_ok h.other (fun j _ => by rw [h.own]; exact hl j) (fun j _ => litnum_ok h.litnum h.nat.place fun k _ => hi k)
      (fun j _ => hi j) (fun j hj => (ih j hj).eval) hR
    conlit := conlit_ok hB h.conlit (fun j _ => hi j) fun j _ => natop_ok h.nat fun k _ => hi k
    levels := by rw [h.own]; exact hv n
    instkey := by rw [h.own]; exact hk n
    marks := by rw [h.own]; exact hm n }

theorem inside_all (h : EvalFns P) (ho : ∀ n, (∀ j < n, Inside B P j) → Outside B P n) : Inside B P n := by
  have key := inside_of (B := B) (X := P) (fun n ih => by rw [h.own] at ih ⊢; exact ho n ih) n
  rwa [h.own] at key

end

variable {C : Fixed Φ}

theorem linst_ok [Tabs C.B] (H : RecHost nm C) (hT : Levels.Fits nm pn C.B) (hP : ∀ f ∈ Levels.ops, P f = Levels.prog f)
    (inj : Function.Injective nm) : LinstSpec C.B P n := fun m G t l I ps ls h h1 h2 => by
  have h49 : rd m .nd t / 2 ^ 58 = 49 := by cases (h.terms t _ h1).node with | sort h => exact h
  obtain ⟨h4, h5⟩ := (H.get h.tabs).sort t _ h1 h49
  cases h5
  exact wp_mono (Levels.linst_spec hP hT inj m G _ I ps ls h h2 h4) fun _ _ ⟨G', S, a, _, v, b, c⟩ => ⟨G', S, a, v, b 0, c⟩

theorem eval_store {T : Tabs C.B} (hP : Linked P S) (h : EvalFns P) (hF : T.Free) (inj : Function.Injective nm)
    (hB : Bears C T) (hR : @Structs Φ C.B ((marks C).and (allRecs C T nm pn))) :
    ∀ n, @Inside Φ C.B ((marks C).and (allRecs C T nm pn)) P n ∧ @Outside Φ C.B ((marks C).and (allRecs C T nm pn)) P n := by
  let _ := (marks C).and (allRecs C T nm pn)
  have H := host_levels (nm := nm) (pn := pn) hB
  have hT := fits_all (nm := nm) (pn := pn) hF
  have ho : ∀ n, (∀ j < n, Inside C.B P j) → Outside C.B P n := fun _ =>
    outside_all C.lawful h (fun _ => linst_ok H hT hP.levels inj) hR (fun _ => Levels.levels_spec hP.levels hT inj)
      (fun _ => Levels.instkey_spec h.instkey hT) fun _ => marks_spec H hT h.marks
  have hi : ∀ n, Inside C.B P n := fun _ => inside_all h ho
  exact fun n => ⟨hi n, ho n fun j _ => hi j⟩

end Soulgem.R
