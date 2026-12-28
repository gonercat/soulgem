module

public import Soulgem.Rules.OwnKernel

/-! The declarations of a file, taken in the order of their ranks, give an environment of the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

section
variable {Φ : Table}

theorem safe_decl {c : Name} (h : c ∈ Φ.safe) : ∃ raw, Φ.decl c = some raw := by
  obtain ⟨d, hd⟩ := Table.mem_safe.mp h
  unfold Table.decl
  cases e : Φ.lines.find? fun x => decide (x.1 = c) with
  | some x => exact ⟨_, rfl⟩
  | none => exact (List.find?_eq_none.mp e _ hd (by simp)).elim

theorem home_declares (hP : Φ.Proper) {a : Name} {d : RawDecl} (hd : Φ.decl (Φ.home a) = some d) : a ∈ d.declares (Φ.home a) := by
  have h1 := Φ.mem_of_decl hd
  unfold Table.home at h1 ⊢
  cases h2 : Φ.lines.find? fun x => decide (a ∈ x.2.declares x.1) with
  | none => simp only [h2, Option.map_none, Option.getD_none] at h1 ⊢; exact hP.own _ h1
  | some y =>
    simp only [h2, Option.map_some, Option.getD_some] at h1 ⊢
    have h3 := List.mem_of_find?_eq_some h2
    have h4 : a ∈ y.2.declares y.1 := by simpa using List.find?_some h2
    have e := Table.eq_of_shared Φ.nodup h1 h3 (hP.own _ h1) (hP.own y h3)
    have e : d = y.2 := congrArg Prod.snd e
    rw [e]; exact h4

/-- A standard axiom has the statement of the rules, over the blocks that the rules have for it. -/
theorem std_axiom {H : Lean.Name → Nat} {V : LeanRules.Env} (K : FileOf Φ H V) (hP : Φ.Proper) {c : Name} {ps : List Name} {A : Tree}
    (hd : Φ.decl c = some (.axiom ps A)) (hs : IsStandard Φ c) (hu : ∀ a ∈ A.consts Φ, Holds Φ V a) : StdAxiom V ps.length (named ps A) := by
  have hc := (hs.2 c .refl).symm.trans hd
  have fix {a : Name} (ha : Φ.home a ∈ A.consts Φ) (hm : a ∈ [`Eq, `Iff, `Nonempty, `Quot]) : Φ.home a = a ∧ Φ.decl a = Φ.fixed a ∧ ∃ k ∈ V.consts, Φ.home k.name = a := by
    obtain ⟨k, hk, e⟩ := hu _ ha
    have h1 := hs.2 (Φ.home a) (.head ⟨_, hd, ha⟩ .refl)
    obtain ⟨_, _, h2, -⟩ := K.const k hk
    obtain ⟨d, h3⟩ := typeOf_decl (Φ := Φ) (c := k.name) (by rw [h2]; rfl)
    rw [e] at h3
    have h4 := home_of_fixed (h1.symm.trans h3) (home_declares hP h3) hm
    exact ⟨h4, h4 ▸ h1, k, hk, e.trans h4⟩
  have hs := hs.1
  simp only [StandardAxioms, Set.mem] at hs
  rcases hs with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ : ([]) = ps ∧ propextRaw = A := by simpa [Table.fixed, fixedRecord] using hc
    obtain ⟨-, h1, k, hk, e⟩ := fix (a := `Eq) (by simp [propextRaw, Tree.consts]) (by simp)
    obtain ⟨-, h1', k', hk', e'⟩ := fix (a := `Iff) (by simp [propextRaw, Tree.consts]) (by simp)
    exact .inl ⟨rfl, by simp [propextRaw, propextType, named, tr, lev, pis, apps, LeanRules.Quot.eq], (K.standard hk (.head _) e h1).one, K.standard hk' (.tail _ (.head _)) e' h1'⟩
  · obtain ⟨rfl, rfl⟩ : [Φ.levelOf `Classical.choice] = ps ∧ choiceRaw _ = A := by simpa [Table.fixed, fixedRecord] using hc
    obtain ⟨-, h1, k, hk, e⟩ := fix (a := `Nonempty) (by simp [choiceRaw, Tree.consts]) (by simp)
    exact .inr (.inl ⟨rfl, by simp [choiceRaw, choiceType, named, tr, lev, pis, List.idxOf_cons], K.standard hk (.tail _ (.tail _ (.head _))) e h1⟩)
  · obtain ⟨rfl, rfl⟩ : [Φ.levelOf `Quot.sound] = ps ∧ quotSoundRaw Φ.version _ = A := by simpa [Table.fixed, fixedRecord] using hc
    obtain ⟨-, h1, k, hk, e⟩ := fix (a := `Eq) (by simp [quotSoundRaw, Tree.consts]) (by simp)
    obtain ⟨-, h1', k', hk', e'⟩ := fix (a := `Quot) (by simp [quotSoundRaw, Tree.consts]) (by simp)
    obtain ⟨_, hq, _, N⟩ := K.of hk' (raw := .quot) (by rw [e', h1']; simp [Table.fixed, fixedRecord])
    exact .inr (.inr ⟨rfl, Φ.version.legacy, by cases hv : Φ.version.legacy <;> simp [quotSoundRaw, soundType, Version.quotSort, hv, named, tr, lev, pis, apps, List.idxOf_cons, LeanRules.Quot.rel, LeanRules.Quot.eq, Term.shift],
      (K.standard hk (.head _) e h1).one, N.quot rfl ▸ hq⟩)

end

/-- The environment `V` says what the file says of `cs`, with the proofs `pf`. -/
inductive Lists (Φ : Table) (pf : Name → Option Tree) : LeanRules.Env → List Name → Prop
  | nil : Lists Φ pf ([]) ([])
  | cons {V cs c d} : Lists Φ pf V cs → c ∉ cs → (∃ k, k ∈ d.consts) → (∀ k ∈ d.consts, Φ.home k.name = c) → Is Φ V c (pf c) d → Lists Φ pf (grow Φ.version.legacy d V) (c :: cs)

theorem Lists.of {Φ : Table} {pf : Name → Option Tree} {V : LeanRules.Env} {cs : List Name} (h : Lists Φ pf V cs) {c : Name} (hc : c ∈ cs) :
    ∃ E d, d :: E <:+ V ∧ Is Φ E c (pf c) d := by
  induction h with
  | nil => cases hc
  | @cons V cs b d _ _ _ _ hi ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨V, d, grow_suffix, hi⟩
    · obtain ⟨E, e, h2, h3⟩ := ih hc
      exact ⟨E, e, h2.trans ((List.suffix_cons _ _).trans grow_suffix), h3⟩

theorem Lists.holds {Φ : Table} {pf : Name → Option Tree} {V : LeanRules.Env} {cs : List Name} (h : Lists Φ pf V cs) {c : Name} : Holds Φ V c ↔ c ∈ cs := by
  induction h with
  | nil => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), nofun⟩
  | @cons V cs b d _ _ hk hh _ ih =>
    rw [List.mem_cons, ← ih, Holds, grow_consts]
    constructor
    · rintro ⟨k, h, rfl⟩
      rcases List.mem_append.1 h with h | h
      · exact .inl (hh k h)
      · exact .inr ⟨k, h, rfl⟩
    · rintro (rfl | ⟨k, h, e⟩)
      · obtain ⟨k, h⟩ := hk; exact ⟨k, List.mem_append_left _ h, hh k h⟩
      · exact ⟨k, List.mem_append_right _ h, e⟩

/-- The declarations `S` of the file are an environment within the heights `H`. -/
structure EnvOf (Φ : Table) (H : Lean.Name → Nat) (pf : Name → Option Tree) (S : Name → Prop) (V : LeanRules.Env) (cs : List Name) : Prop where
  kept : Kept Φ H V
  std : (∀ c, S c → ¬ ExtraAxiom Φ c) → StdAxioms V
  lists : Lists Φ pf V cs
  mem : ∀ c, c ∈ cs ↔ S c

section
variable {Φ : Table} (hP : Φ.Proper) {D : Bounds} {pf : Name → Option Tree} {P : Name → Prop}

theorem kept_nil : Kept Φ (D.height Φ) ([]) where
  wf := .nil
  steps := .nil
  typed := TE.TypedEnv.nil
  lows := trivial
  file := ⟨fun h => congrArg D.line h, nofun, nofun⟩
  blocks := nofun

include hP

theorem EnvOf.add {n : Nat} {V : LeanRules.Env} {cs : List Name} (U : EnvOf Φ (D.height Φ) pf (fun c => P c ∧ D.rank c < n) V cs) {c : Name} (hn : D.rank c = n)
    (hi : ∀ b, P b → D.rank b = n → b = c) (hc : P c) (ho : OwnOk Φ (D.heights Φ) c (pf c)) (hx : ∀ a ∈ ext Φ c (pf c), P a ∧ D.rank a < D.rank c) {raw : RawDecl} (hd : Φ.decl c = some raw) :
    ∃ d, EnvOf Φ (D.height Φ) pf (fun c => P c ∧ D.rank c < n + 1) (grow Φ.version.legacy d V) (c :: cs) := by
  have hl : D.height Φ c = D.line c := congrArg D.line (Table.Proper.home_self hP hd)
  have low {k : LeanRules.Const} (hk : k ∈ V.consts) : D.rank (Φ.home k.name) < n := ((U.mem _).1 (U.lists.holds.1 ⟨k, hk, rfl⟩)).2
  have room : ∀ k ∈ V.consts, (D.heights Φ).top k.name ≤ D.height Φ c + 2 := fun k hk => by
    have h := total_step (Y := D.Y) (hn ▸ low hk)
    rw [hl]
    show D.s + total D.Y (D.rank (Φ.home k.name)) + D.Y (D.rank (Φ.home k.name)) + 2 ≤ D.s + total D.Y (D.rank c) + 2
    omega
  have hx' : ∀ a ∈ ext Φ c (pf c), Holds Φ V a := fun a ha => U.lists.holds.2 ((U.mem a).2 ⟨(hx a ha).1, hn ▸ (hx a ha).2⟩)
  have hc' : c ∉ cs := fun h => Nat.lt_irrefl _ (hn ▸ ((U.mem c).1 h).2)
  obtain ⟨d, ⟨K, hk, hh⟩, hI⟩ := ho V U.kept room (fun a ha => by
    obtain ⟨k, hk, e⟩ := hx' a ha
    exact ⟨k, hk, e, by show D.line (Φ.home k.name) ≤ D.height Φ c; rw [hl, e]; exact Nat.add_le_add_left (total_mono (Nat.le_of_lt (hx a ha).2)) _⟩)
    fun h => hc' (U.lists.holds.1 h)
  refine ⟨d, K, fun ha => ?_, .cons U.lists hc' hk hh hI, fun b => ?_⟩
  · have S := U.std fun b hb => ha b ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
    cases d with
    | «axiom» a m B =>
      refine ⟨?_, S⟩
      obtain ⟨_, _, N⟩ := K.file.each _ (.head _) ⟨a, m, B⟩ (.head _)
      obtain ⟨ps, A, h1, rfl, rfl⟩ := N.axioms a m B rfl
      obtain rfl : a = c := (Table.Proper.home_self hP h1).symm.trans (hh ⟨a, _, _⟩ (.head _))
      refine std_axiom U.kept.file hP h1 (Classical.not_not.1 fun h => ha a ⟨hc, by omega⟩ ⟨⟨ps, A, h1⟩, h⟩) fun b hb => hx' b ?_
      simp only [ext, h1]; exact .inl hb
    | induct B =>
      rcases grow_is Φ.version.legacy (.induct B) V with e | ⟨_, -, -, -, e⟩ <;> rw [e] <;> exact S
    | _ => exact S
  · rw [List.mem_cons, U.mem]
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hc, by omega⟩
      · exact ⟨h1, by omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact .inr ⟨h1, h⟩
      · exact .inl (hi b h1 h)

/-- The names in `P` have an environment, when they have different ranks and each is accepted over names in `P` of lower rank. -/
theorem file_env (hi : ∀ a b, P a → P b → D.rank a = D.rank b → a = b)
    (h : ∀ c, P c → (∃ raw, Φ.decl c = some raw) ∧ OwnOk Φ (D.heights Φ) c (pf c) ∧ ∀ a ∈ ext Φ c (pf c), P a ∧ D.rank a < D.rank c) :
    ∀ n, ∃ V cs, EnvOf Φ (D.height Φ) pf (fun c => P c ∧ D.rank c < n) V cs := by
  intro n
  induction n with
  | zero => exact ⟨[], [], kept_nil, fun _ => trivial, .nil, fun _ => ⟨nofun, fun h => absurd h.2 (Nat.not_lt_zero _)⟩⟩
  | succ n ih =>
    obtain ⟨V, cs, U⟩ := ih
    by_cases hc : ∃ c, P c ∧ D.rank c = n
    · obtain ⟨c, hc, hn⟩ := hc
      obtain ⟨⟨raw, hd⟩, ho, hx⟩ := h c hc
      obtain ⟨d, U'⟩ := U.add hP hn (fun b hb e => hi b c hb hc (e.trans hn.symm)) hc ho hx hd
      exact ⟨_, _, U'⟩
    · have e : (fun c => P c ∧ D.rank c < n + 1) = fun c => P c ∧ D.rank c < n := funext fun c => propext
        ⟨fun h => ⟨h.1, (Nat.lt_succ_iff_lt_or_eq.1 h.2).resolve_right fun e => hc ⟨c, h.1, e⟩⟩, fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩
      exact ⟨V, cs, e ▸ U⟩

/-- Each closed set of declarations of an accepted file has an environment of the rules. -/
theorem marks_env {rank : Name → Nat} {out : Name → Bool} (hr : rank = D.rank) (hi : ∀ a ∈ Φ.safe, ∀ b ∈ Φ.safe, D.rank a = D.rank b → a = b)
    (h : ∀ c ∈ Φ.safe, Mark Φ (ownKernel hP D).Ok rank out c (pf c)) (hS : ∀ c, P c → c ∈ Φ.safe) (hC : ∀ c, P c → ∀ a ∈ ext Φ c (pf c), P a) :
    ∃ V cs, EnvOf Φ (D.height Φ) pf P V cs := by
  subst hr
  have bound : ∀ L : List Name, ∃ n, ∀ c ∈ L, D.rank c < n := fun L => by
    induction L with
    | nil => exact ⟨0, nofun⟩
    | cons a L ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨Nat.max (D.rank a + 1) n, fun c hc => ?_⟩
      cases hc with
      | head => exact Nat.le_max_left _ _
      | tail _ hc => exact Nat.lt_of_lt_of_le (h c hc) (Nat.le_max_right _ _)
  obtain ⟨n, hn⟩ := bound Φ.safe
  obtain ⟨V, cs, U⟩ := file_env hP (D := D) (pf := pf) (P := P) (fun a b ha hb => hi a (hS a ha) b (hS b hb)) (fun c hc =>
    have m := h c (hS c hc)
    ⟨safe_decl (hS c hc), m.checked, fun a ha => ⟨hC c hc a ha, (m.down a ha).2⟩⟩) n
  have e : (fun c => P c ∧ D.rank c < n) = P := funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, hn c (hS c h)⟩⟩
  exact ⟨V, cs, e ▸ U⟩
end

end Soulgem.Rules

#print axioms Soulgem.Rules.marks_env
