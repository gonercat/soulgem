import Soulgem.Checker.File.ReadReal
import Soulgem.Rules.OwnFile

/-! What an accepted file is by the rules, when the kernel behind the marks is that of the rules. -/

namespace Soulgem.Rules

open LeanRules (Term Level)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

/-- The kernel of the rules, with heights that leave room below `B`. -/
def OwnKern (B : Nat) {Φ : Table} (C : R.Fixed Φ) : Prop :=
  ∃ (hP : Φ.Proper) (D : Bounds), C.toKernel = ownKernel hP D ∧ (∀ c, D.line c + 5 ≤ B) ∧ ∀ a ∈ Φ.safe, ∀ b ∈ Φ.safe, D.rank a = D.rank b → a = b

/-- Each closed set of declarations of the file has an environment of the rules, with heights below `B`, and one of these sets has no axiom but the
three and holds all that the file does not call unproved. -/
def Kepts (B : Nat) (f : File) : Prop := ∃ Φ, Passed f Φ ∧ Φ.Proper ∧ ∃ H : Lean.Name → Nat, (∀ a, H a + 5 ≤ B) ∧
  (∀ c ∈ Φ.safe, ∀ a, Φ.home a ∈ ext Φ c (f.proof c) → H a ≤ H c) ∧ (∀ c ∈ Φ.safe, ∀ a ∈ ext Φ c (f.proof c), a ∈ Φ.safe) ∧
  (∀ P : Name → Prop, (∀ c, P c → c ∈ Φ.safe) → (∀ c, P c → ∀ a ∈ ext Φ c (f.proof c), P a) → ∃ V cs, EnvOf Φ H f.proof P V cs) ∧
  ∃ P : Name → Prop, (∀ c, P c → c ∈ Φ.safe ∧ ¬ ExtraAxiom Φ c) ∧ (∀ c, P c → ∀ a ∈ ext Φ c (f.proof c), P a) ∧
    ∀ d ∈ f.decls, d.isSafe = true → ∀ x ∈ d.consts, ¬ f.Unproved x.name → P (Φ.home x.name)

theorem own_shows (B : Nat) : C.Shows (OwnKern B) (Kepts B) := by
  intro f Φ C hp ⟨hP, D, e, hB, hi⟩ hpf hm
  have hr : C.rank = D.rank := congrArg Kernel.rank e
  have ho : C.Ok = (ownKernel hP D).Ok := congrArg Kernel.Ok e
  rw [hpf] at hm
  refine ⟨Φ, hp, hP, D.height Φ, fun _ => hB _, fun c hc a ha => ?_, fun c hc a ha => ((hm c hc).down a ha).1, fun P h1 h2 =>
    marks_env hP hr hi (fun c hc => ho ▸ hm c hc) h1 h2,
    fun c => c ∈ Φ.safe ∧ C.out c = false, fun c ⟨hc, h⟩ => ⟨hc, fun e => ?_⟩, fun c ⟨hc, h⟩ a ha => ⟨((hm c hc).down a ha).1, ?_⟩, fun d hd hs x hx hu => ⟨(hp.use hm hd hs hx).1, ?_⟩⟩
  · obtain ⟨raw, hd⟩ := safe_decl hc
    show D.line (Φ.home a) ≤ D.line (Φ.home c)
    rw [Table.Proper.home_self hP hd]
    exact Nat.add_le_add_left (total_mono (Nat.le_of_lt (hr ▸ ((hm c hc).down _ ha).2))) _
  · have := (hm c hc).outside.mpr (.inl e); rw [h] at this; cases this
  · cases e : C.out a with
    | false => rfl
    | true => have := (hm c hc).outside.mpr (.inr ⟨a, ha, e⟩); rw [h] at this; cases this
  · cases ho : C.out (Φ.home x.name) with
    | false => rfl
    | true => exact (hu ((hp.unproved_iff hm hd hs hx (Decl.const_name hx)).mpr ho)).elim

/-- The environment of all that the file does not call unproved. -/
theorem Kepts.proved {B : Nat} {f : File} (h : Kepts B f) : ∃ Φ, Passed f Φ ∧ Φ.Proper ∧ ∃ H V, Kept Φ H V ∧ StdAxioms V ∧ (∀ a, H a + 5 ≤ B) ∧
    (∀ c, Holds Φ V c → ∀ a, Φ.home a ∈ ext Φ c (f.proof c) → H a ≤ H c) ∧
    (∀ c, Holds Φ V c → ∀ a ∈ ext Φ c (f.proof c), Holds Φ V a) ∧ (∀ c, Holds Φ V c → ∃ E d, d :: E <:+ V ∧ Is Φ E c (f.proof c) d) ∧
    ∀ d ∈ f.decls, d.isSafe = true → ∀ x ∈ d.consts, ¬ f.Unproved x.name → Holds Φ V (Φ.home x.name) := by
  obtain ⟨Φ, hp, hP, H, hB, hH, -, h1, P, h2, h3, h4⟩ := h
  obtain ⟨V, cs, U⟩ := h1 P (fun c h => (h2 c h).1) h3
  refine ⟨Φ, hp, hP, H, V, U.kept, U.std fun c h => (h2 c h).2, hB, fun c hc => hH c (h2 c ((U.mem c).1 (U.lists.holds.1 hc))).1,
    fun c hc a ha => U.lists.holds.2 ((U.mem a).2 (h3 c ((U.mem c).1 (U.lists.holds.1 hc)) a ha)),
    fun c hc => U.lists.of (U.lists.holds.1 hc),
    fun d hd hs x hx hu => U.lists.holds.2 ((U.mem _).2 (h4 d hd hs x hx hu))⟩

end Soulgem.Rules

#print axioms Soulgem.Rules.own_shows
