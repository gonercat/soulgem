import Soulgem.Rules.OwnShows
import Soulgem.Statement.Claim
import Soulgem.Rules.Truth.MeaningFun

/-! What an accepted file proves is true in the words of the claim, `File.Sound`, from the truth of what the rules prove. -/

namespace Soulgem.Rules

open LeanRules (Term Level)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var
open Port (tm)

theorem home_lib {v : Version} {p h c : Name} {d : RawDecl} (hd : fixedRecord v p h = some d) (hc : c ∈ d.declares h) :
    (c ∈ natNames → h = `Nat ∧ d = .block (natRaw v)) ∧ (c = `Eq → h = `Eq) ∧ (c = `False → h = `False ∧ d = .block (falseRaw v)) := by
  refine ⟨fun hs => ?_, ?_, ?_⟩
  · simp only [natNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases fixedRecord_cases hd with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> rcases hs with rfl | rfl | rfl | rfl <;>
      simp_all [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw, nonemptyRaw, natRaw, falseRaw, quotNames]
  all_goals
    rintro rfl
    rcases fixedRecord_cases hd with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp_all [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw, iffRaw, nonemptyRaw, natRaw, falseRaw, quotNames]

theorem is_const {Φ : Table} {V : LeanRules.Env} {c : Name} {p : Option Tree} {d : LeanRules.Decl} (h : Is Φ V c p d) {raw : RawDecl} (hd : Φ.decl c = some raw)
    {ps : List Name} {A : Tree} (hs : raw.statement = some (ps, A)) : (⟨c, ps.length, tm ps A⟩ : LeanRules.Const) ∈ d.consts := by
  simp only [Is, hd] at h
  cases raw <;> cases hs
  · obtain ⟨-, rfl⟩ := h; exact .head _
  · obtain ⟨-, rfl⟩ := h; exact .head _
  · obtain ⟨-, _, -, rfl⟩ := h; exact .head _
  · obtain ⟨-, _, -, rfl⟩ := h; exact .head _

/-- **What the file proves is true.** -/
theorem Kepts.sound {B : Nat} (hB : TrueJ B) {f : File} (h : Kepts B f) : f.Sound := by
  obtain ⟨Φ, hp, hP, H, V, K, S, hH, hle, hC, hI, hh⟩ := h.proved
  intro d hd t φ ht hu hn
  have key : ∃ c : Const, c ∈ d.consts ∧ c.name = t ∧ d.isSafe = true ∧ ∃ r, Φ.decl t = some r ∧ r.statement = some (c.params, φ.tree) := by
    have T : ∀ {c r p}, (true, Info.plain c r p) ∈ d.infos → c.name = t → c.type = φ.tree → ∃ r, Φ.decl t = some r ∧ r.statement = some (c.params, φ.tree) := by
      rintro c r p hi rfl e
      have hi : .plain c r p ∈ f.safe := File.mem_safe.mpr (List.mem_flatMap.mpr ⟨d, hd, hi⟩)
      exact ⟨r, (hp.plain hi).1, e ▸ (hp.statement hi).2.2⟩
    unfold Decl.Proves at ht
    split at ht
    · exact ⟨_, .head _, ht.1, rfl, T (.head _) ht.1 ht.2⟩
    · exact ⟨_, .head _, ht.1, rfl, T (.head _) ht.1 ht.2⟩
    · exact ⟨_, .head _, ht.1, rfl, T (.head _) ht.1 ht.2⟩
    · exact ht.elim
  obtain ⟨c, hc, rfl, hs, r, hr, hrs⟩ := key
  have hv := hh d hd hs c hc hn
  rw [Table.Proper.home_self hP hr] at hv
  obtain ⟨E, e, h1, h2⟩ := hI _ hv
  have hk : (⟨c.name, c.params.length, tm c.params φ.tree⟩ : LeanRules.Const) ∈ V.consts :=
    List.mem_flatMap.2 ⟨e, h1.subset (.head _), is_const h2 hr hrs⟩
  have ht : ∃ e, J (TE.sg H (H c.name + 2) V) c.params.length ([]) e e (tm c.params φ.tree) := by
    have R := Inj.ready (M := H c.name + 2) K.steps K.typed
    have hc : J (TE.sg H (H c.name + 2) V) c.params.length ([]) (.const c.name (Level.params c.params.length)) _ _ :=
      J.cst R.typed.sig hk (R.typed.const _ hk) (by simp [Level.params]) Level.params_scoped (params_fit (Nat.le_refl _))
    rw [instL_params] at hc
    exact ⟨_, hc⟩
  refine hB H (H c.name + 2) V K.steps K.lows S (by have := hH c.name; omega) c.params.length c.params φ (fun a ha => ?_) ht
  have h4 : Φ.home a ∈ ext Φ c.name (f.proof c.name) := by
    have h5 := Tree.uses_consts (Φ := Φ) ha
    simp only [ext, hr]
    cases r <;> cases hrs <;> first | exact .inl h5 | exact .inl (.inl h5)
  have h5 := hC _ hv _ h4
  obtain ⟨E, e, h6, h7⟩ := hI _ h5
  obtain ⟨b, hb⟩ : ∃ b, Φ.decl (Φ.home a) = some b := by
    cases h8 : Φ.decl (Φ.home a) with
    | some b => exact ⟨b, rfl⟩
    | none => simp [Is, h8] at h7
  have h8 := home_declares hP hb
  have h9 : Φ.fixed (Φ.home a) = some b := (hp.own_of_usual (hu a ha) (Φ.mem_of_decl hb) h8).symm.trans hb
  have h10 := home_lib h9 h8
  have hin : e ∈ V := h6.subset (.head _)
  have ht (n : Name) (hn : n ∈ b.declares (Φ.home a)) : H n ≤ H c.name := hle _ hv n (by rw [Φ.home_of_declares hb hn]; exact h4)
  refine ⟨fun h3 => ?_, ?_, ?_⟩
  · obtain ⟨e1, rfl⟩ := h10.1 h3
    unfold Is at h7; rw [hb] at h7
    obtain ⟨B, rfl, -, h7, -⟩ := h7
    obtain ⟨l, rfl⟩ := h7 rfl
    exact ⟨⟨l, hin⟩, Nat.add_le_add_right (ht _ (by simp [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, natRaw])) 2⟩
  · rintro rfl
    have e1 := h10.2.1 rfl
    rw [e1] at hb h9 ht
    obtain ⟨k, hk, e2⟩ := e1 ▸ h5
    refine ⟨(K.file.standard hk (.head _) e2 (hb.trans h9.symm)).one, Nat.add_le_add_right (ht _ ?_) 2⟩
    simp only [Table.fixed, fixedRecord, if_pos, Option.some.injEq] at h9
    simp [← h9, RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, eqRaw]
  · rintro rfl
    obtain ⟨e1, rfl⟩ := h10.2.2 rfl
    unfold Is at h7; rw [hb] at h7
    obtain ⟨B, rfl, -, -, h7⟩ := h7
    obtain rfl := h7 rfl
    exact ⟨hin, Nat.add_le_add_right (ht _ (by simp [RawDecl.declares, RawBlock.names, recNames, RawBlock.nnested, falseRaw])) 2⟩

end Soulgem.Rules

#print axioms Soulgem.Rules.Kepts.sound
