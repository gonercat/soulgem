module

public import Soulgem.Rules.OwnHeights
public import Soulgem.Rules.TAdds
public import Soulgem.Rules.Connect.Leads
public import Soulgem.Rules.Named
public import Soulgem.Rules.OwnFull
public import Soulgem.Rules.Sentences

/-! What a run shows of a declaration gives the declaration of the rules that extends an environment. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Rules

open LeanRules (Term Level)
open Inj OwnTheory
open LeanRules.Term hiding expand_subst instL_shift instL_subst inst_eq inst_subst shift0_subst shift_eq_subst shift_subst shift_zero subst_congr subst_shift subst_subst subst_var

/-- A closed term without open variables, its levels in `ps`, at levels that stand for `ps`: equal up to levels to the term itself. -/
theorem eqUp_named {ps : List Name} {us : List RawLevel} {lv lv' : Lean.Name → Level} {n : Nat} {v v' : Nat × Tree → Term}
    (h : ∀ l : RawLevel, l.levelsIn ps = true → LeanRules.LevelsEquiv ([lev lv (l.subst ps us)]) ([lev lv' l])) :
    ∀ {t : Tree} {d : Nat}, t.atoms = ∅ → t.levelsIn ps = true → (tr n lv v d (t.instL ps us)).EqUpToLevels (tr n lv' v' d t) := by
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i => intro d _ _; exact LeanRules.Term.eqUp_refl
  | lit l => intro d _ _; exact LeanRules.Term.eqUp_refl
  | sort l => exact fun _ hl => h l hl
  | const c ls =>
    intro d _ hl
    refine ⟨rfl, fun v => ?_⟩
    simp only [List.map_map]
    exact List.map_congr_left fun l hm => eval_of (h l (List.all_eq_true.mp hl l hm)) v
  | app a b i1 i2 | lam a b i1 i2 | pi a b i1 i2 =>
    intro d ha hl
    have ha := Set.union_empty_iff.1 ha
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    exact ⟨i1 ha.1 hl.1, i2 ha.2 hl.2⟩
  | letE a b c i1 i2 i3 =>
    intro d ha hl
    have ha := Set.union_empty_iff.1 ha; have h1 := Set.union_empty_iff.1 ha.1
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    exact ⟨i1 h1.1 hl.1.1, i2 h1.2 hl.1.2, i3 ha.2 hl.2⟩
  | proj S i e i1 => intro d ha hl; exact ⟨rfl, rfl, i1 ha hl⟩

theorem scoped_named {ps : List Name} {l : RawLevel} (h : l.levelsIn ps = true) : (lev (fun u => .param (ps.idxOf u)) l).Scoped ps.length := by
  induction l with
  | zero => trivial
  | param u => exact List.idxOf_lt_length_iff.2 (by simpa [RawLevel.levelsIn] using h)
  | succ a ih => exact ih h
  | max a b i1 i2 | imax a b i1 i2 =>
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h; exact ⟨i1 h.1, i2 h.2⟩

theorem levels_named {ps : List Name} {v : Nat × Tree → Term} : ∀ {t : Tree} {d : Nat}, t.atoms = ∅ → t.levelsIn ps = true → t.ClosedAt d →
    LScoped ps.length (tr ps.length (fun u => .param (ps.idxOf u)) v d t) := by
  intro t
  induction t with
  | atom k A => intro d h; exact absurd (show (k, A) ∈ (Tree.atom k A).atoms from .inl rfl) (by rw [h]; exact id)
  | bvar i => intro d _ _ h; simp only [tr, ite_eq_left (show i < d from h)]; trivial
  | lit => intro d _ _ _; trivial
  | sort l => exact fun _ hl _ => scoped_named hl
  | const c ls =>
    intro d _ hl _ l hm
    obtain ⟨l₀, h₀, rfl⟩ := List.mem_map.1 hm
    exact scoped_named (List.all_eq_true.mp hl l₀ h₀)
  | app a b i1 i2 | lam a b i1 i2 | pi a b i1 i2 =>
    intro d ha hl hc
    have ha := Set.union_empty_iff.1 ha
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    exact ⟨i1 ha.1 hl.1 hc.1, i2 ha.2 hl.2 hc.2⟩
  | letE a b c i1 i2 i3 =>
    intro d ha hl hc
    have ha := Set.union_empty_iff.1 ha; have h1 := Set.union_empty_iff.1 ha.1
    simp only [Tree.levelsIn, Bool.and_eq_true] at hl
    exact ⟨i1 h1.1 hl.1.1 hc.1, i2 h1.2 hl.1.2 hc.2.1, i3 ha.2 hl.2 hc.2.2⟩
  | proj S i e i1 => intro d ha hl hc; exact ⟨trivial, i1 ha hl hc⟩

/-- Levels for the parameters: the names of `ps` in their order. -/
theorem names_level {ps : List Name} {us : List RawLevel} (h : Params ps us) : ∃ lv : Lean.Name → Level, (∀ u, (lv u).Scoped ps.length) ∧ (∀ u, Within (lv u) 1) ∧
    ∀ l : RawLevel, l.levelsIn ps = true → LeanRules.LevelsEquiv ([lev lv (l.subst ps us)]) ([lev (fun u => .param (ps.idxOf u)) l]) := by
  classical
  obtain ⟨pn, inj, e⟩ := h.each
  let lv : Lean.Name → Level := fun u => if h : ∃ j, j < ps.length ∧ pn j = u then .param h.choose else .zero
  have hp (j : Nat) (hj : j < ps.length) : lv (pn j) = .param j := by
    have h : ∃ i, i < ps.length ∧ pn i = pn j := ⟨j, hj, rfl⟩
    simp only [lv, dite_eq_left h, inj h.choose_spec.2]
  refine ⟨lv, fun u => ?_, fun u b v hv => ?_, fun l hl => equiv_of fun v => ?_⟩
  · dsimp only [lv]; split
    · next h => exact h.choose_spec.1
    · trivial
  · dsimp only [lv]; split
    · exact hv _
    · exact Nat.zero_le _
  · rw [lev_eval, lev_eval, at_subst]
    induction l with
    | zero => rfl
    | succ a ih => exact congrArg (· + 1) (ih hl)
    | max a b h1 h2 | imax a b h1 h2 =>
      simp only [RawLevel.levelsIn, Bool.and_eq_true] at hl
      simp only [RawLevel.at] at h1 h2 ⊢; rw [h1 hl.1, h2 hl.2]
    | param u =>
      have h1 : ps.idxOf u < ps.length := List.idxOf_lt_length_iff.2 (by simpa [RawLevel.levelsIn] using hl)
      have h2 : ps.idxOf u < us.length := h.length ▸ h1
      simp only [RawLevel.at, RawLevel.subst, List.getD, List.getElem?_eq_getElem h2, Option.getD_some]
      rw [e _ h2 _]; simp only [RawLevel.at, hp _ h1, Level.eval]

/-- The heights with room for the type of a type. -/
def up2 (H : Lean.Name → Nat) (c : Lean.Name) : Nat := H c + 2

/-- The blocks of the axioms are not above what no constant is above. -/
theorem below_of {H : Heights} {V : LeanRules.Env} {h : Nat} (hl : ∀ k ∈ V.consts, H.top k.name ≤ h + 2) : Below (up2 H) V (h + 2) := by
  have hl : ∀ k ∈ V.consts, H k.name ≤ h := fun k hk => by have := hl k hk; have := H.le k.name; omega
  have low {B : LeanRules.Block} {a : Lean.Name} (hB : .induct B ∈ V) (h1 : ∃ k ∈ B.recConsts, k.name = a) : up2 H a ≤ h + 2 := by
    obtain ⟨k, hk, rfl⟩ := h1
    exact Nat.add_le_add_right (hl k (List.mem_flatMap.2 ⟨_, hB, List.mem_append_right _ hk⟩)) 2
  exact ⟨fun hB => low hB ⟨_, .head _, rfl⟩, fun ⟨_, hB⟩ => low hB ⟨_, .head _, rfl⟩, fun ⟨_, hB⟩ => low hB ⟨_, .head _, rfl⟩⟩

section
variable {o : Bool} {d : LeanRules.Decl} {V : LeanRules.Env}

theorem grow_new {H : Lean.Name → Nat} {k : Nat} : (TE.sg H k (d :: V)).Le (TE.sg H k (grow o d V)) := by
  rcases grow_is o d V with e | ⟨B, -, -, -, e⟩ <;> rw [e]
  · exact .refl
  · exact TE.le_cons

theorem grow_le {H : Lean.Name → Nat} {k : Nat} : (TE.sg H k V).Le (TE.sg H k (grow o d V)) := TE.le_cons.trans grow_new
end

section
variable (Φ : Table) (H : Lean.Name → Nat)

/-- An environment of the rules that is typed within the heights and has declarations of the file. -/
structure Kept (V : LeanRules.Env) : Prop where
  wf : LeanRules.Env.WF Φ.version.legacy V
  steps : TE.Steps H V
  typed : TE.TypedEnv H V
  file : FileOf Φ H V
  blocks : Conn.BlocksOf Φ V
  costs : Costs (up2 H) V

theorem Kept.back {Φ : Table} {H : Lean.Name → Nat} {V : LeanRules.Env} (K : Kept Φ H V) {m n : Nat} {Γ : LeanRules.Ctx} {e T : Term} (h : J (TE.sg H m V) n Γ e e T) :
    HTb (up2 H) m V n Γ e T :=
  have c := (K.typed.at m).closed; (h.backTo (H := up2 H) ⟨c.1, c.2, c.3, c.4⟩ (fun _ => Nat.le_refl _) K.steps.keys).1

/-- The environment has the declaration of `c`. -/
def Holds (V : LeanRules.Env) (c : Name) : Prop := ∃ k ∈ V.consts, Φ.home k.name = c

/-- The environment has the declaration of `a`, not above the height of `c`. -/
def Under (V : LeanRules.Env) (c a : Name) : Prop := ∃ k ∈ V.consts, Φ.home k.name = a ∧ H k.name ≤ H c

open Classical in
/-- The record of a type that the environment has. -/
noncomputable def heldRecord (V : LeanRules.Env) (a : Name) : Option RawBlock := if Holds Φ V (Φ.home a) then Φ.typeRecord a else none

/-- The declaration `d` over `V` says what the file says of `c`, with the proof `p`. -/
def Is (V : LeanRules.Env) (c : Name) (p : Option Tree) (d : LeanRules.Decl) : Prop :=
  match Φ.decl c with
  | none => False
  | some (.axiom ps A) => ps.Nodup ∧ d = .axiom c ps.length (Port.tm ps A)
  | some (.def ps A v) => ps.Nodup ∧ d = .def c ps.length (Port.tm ps A) (Port.tm ps v)
  | some (.opaque ps A) => ps.Nodup ∧ ∃ v, p = some v ∧ d = .opaque c ps.length (Port.tm ps A) (Port.tm ps v)
  | some (.thm ps A) => ps.Nodup ∧ ∃ v, p = some v ∧ d = .theorem c ps.length (Port.tm ps A) (Port.tm ps v)
  | some .quot => d = .quot Φ.version.legacy
  | some (.block b) => ∃ B, d = .induct B ∧ Own.ReadsBlock (heldRecord Φ V) V b B ∧
      (b = natRaw Φ.version → ∃ l, B = OwnTheory.natBlock l) ∧ (b = falseRaw Φ.version → B = OwnTheory.falseBlock)

/-- Every environment that has what `c` refers to, but not `c`, and has room at the height of `c`, goes on with a declaration that has `c`. -/
def OwnOk (H : Heights) (c : Name) (p : Option Tree) : Prop := ∀ V, Kept Φ H V → (∀ k ∈ V.consts, H.top k.name ≤ H c + 2) → (∀ a ∈ ext Φ c p, Under Φ H V c a) → ¬ Holds Φ V c →
  ∃ d, (Kept Φ H (grow Φ.version.legacy d V) ∧ (∃ k, k ∈ d.consts) ∧ ∀ k ∈ d.consts, Φ.home k.name = c) ∧ Is Φ V c p d
end

section
variable {Φ : Table} {D : Bounds} {V : LeanRules.Env} (K : Kept Φ (D.height Φ) V) {c : Name} (hc : Φ.home c = c) (low : ∀ k ∈ V.consts, (D.heights Φ).top k.name ≤ D.height Φ c + 2) {ps : List Name} {us : List RawLevel} {Z : RawLevel → Prop} {A p : Tree}
include K hc low

/-- A type that a run shows is a type of the rules within the height of its declaration. -/
theorem shown_type (h : TypeShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us Z A) (hA : ∀ a ∈ A.consts Φ, Under Φ (D.height Φ) V c a) :
    ∃ l, J (TE.sg (D.height Φ) (D.height Φ c + 2) V) ps.length ([]) (named ps A) (named ps A) (.sort l) ∧ ((∀ l, Z l → LevelEq l .zero) → LeanRules.LevelsEquiv ([l]) ([.zero])) ∧
    ∀ {p : Tree}, ValueShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us A p → (∀ a ∈ p.consts Φ, Under Φ (D.height Φ) V c a) →
      J (TE.sg (D.height Φ) (D.height Φ c + 2) V) ps.length ([]) (named ps p) (named ps p) (named ps A) := by
  obtain ⟨lv, h1, h2, h3⟩ := names_level h.params
  let w : World (own Φ (D.heights Φ)) := ⟨⟨V, K.steps, K.typed, K.file, D.height Φ c + 2, Nat.add_le_add_right (Nat.le_add_right _ _) 2, low, ps.length, ([]), trivial, lv, h1, fun _ => .var 0⟩⟩
  have R := w.at_.ready
  have hw : D.At Φ c w := by
    have e : D.height Φ c = D.line c := congrArg D.line hc
    refine ⟨Nat.le_of_eq (by rw [← e]), fun u => (h2 u).mono ?_⟩
    show 1 ≤ D.height Φ c + 2 + 1 - _
    omega
  have sat {t : Tree} (h : RecPlain ps t) (ht : ∀ a ∈ t.consts Φ, Under Φ (D.height Φ) V c a) : w.Sat (t.instL ps us) := by
    refine ⟨fun a ha => ?_, fun x hx => ?_⟩
    · rw [Tree.consts_instL_eq] at ha
      obtain ⟨k, hk, e, hh⟩ := ht a ha
      exact ⟨k, hk, e, Nat.add_le_add_right hh 2⟩
    · rw [Tree.atoms_instL_eq, h.atoms] at hx; exact hx.elim
  have same {t : Tree} {T : Term} (h : RecPlain ps t) (ht : J w.at_.E w.at_.n ([]) (w.at_.tm (t.instL ps us)) (w.at_.tm (t.instL ps us)) T) :
      J w.at_.E w.at_.n ([]) (w.at_.tm (t.instL ps us)) (named ps t) T := by
    have hr : t.ClosedAt 0 := Tree.closedAt_of_reads _ 0 fun i hi =>
      absurd ((Tree.reads_instL ps us t i).mpr hi) fun h => Nat.not_lt_zero _ ((site_closed ht).reads h)
    exact (ht.gen R (Γ := []) trivial).levels R trivial (eqUp_named h3 h.atoms h.levels) (levels_named h.atoms h.levels hr)
  have sA := sat h.plain hA
  obtain ⟨l, hz, tA⟩ := h.typed w (h.fits w hw sA) sA
  have tA' := same h.plain tA.1
  refine ⟨lev lv l, self_right R trivial tA', fun h0 => level_zero fun v => by rw [lev_eval, h0 l (hz)]; rfl, fun {p} h hp => ?_⟩
  have sp := sat h.plain hp
  have tp := h.typed w (h.fits w hw sp) sp sA ⟨_, tA.1⟩
  exact self_right R trivial ((same h.plain tp.1).conv tA')
end

/-! ### One more declaration -/

section
variable {Φ : Table} {H : Lean.Name → Nat} {V : LeanRules.Env} {d : LeanRules.Decl}

theorem Reads.mono {W : LeanRules.Env} (hW : ∀ k, (TE.sg H k V).Le (TE.sg H k W)) {k : Nat} {ps : List Name} {s : Tree} {t : Term} (h : Reads H V k ps s t) : Reads H W k ps s t :=
  h.imp fun _ h => h.mono (hW _)

theorem BlockReads.mono {W : LeanRules.Env} (hW : ∀ k, (TE.sg H k V).Le (TE.sg H k W)) {o : Bool} {b : RawBlock} {B : LeanRules.Block} (h : BlockReads o H V b B) : BlockReads o H W b B :=
  { h with rule := fun R hR u hu =>
      have ⟨q, j, f, c, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.rule R hR u hu
      ⟨q, j, f, c, e, h1, h2, h3, h4, h5, h6, h7, h8, h9.mono hW⟩ }

theorem fixed_block (Φ : Table) : ∀ a ∈ [`Eq, `Iff, `Nonempty], ∃ b, Φ.fixed a = some (.block b) := by
  simp [Table.fixed, fixedRecord]

variable (Φ H V d) in
/-- What the declaration `d` of the rules has to have to stand for the declaration `raw` of the file. -/
structure Stands (q : Name) (raw : RawDecl) : Prop where
  ne : ∃ k, k ∈ d.consts
  home : ∀ k ∈ d.consts, Φ.home k.name = q
  const : ∀ k ∈ d.consts, ∃ ps A, Φ.typeOf k.name = some (ps, A) ∧ k.univs = ps.length ∧ Reads H (d :: V) (H k.name) ps A k.type
  whole : ∀ a, Φ.home a = q → (Φ.typeOf a).isSome → ∃ k ∈ d.consts, k.name = a
  uses : ∀ a ∈ raw.consts Φ, a ≠ q → Under Φ H V q a
  defs : ∀ ps A v, raw = .def ps A v → ∃ T, d = .def q ps.length T (named ps v)
  block : ∀ b, raw = .block b → ∃ B, d = .induct B ∧ BlockReads Φ.version.legacy H (d :: V) b B
  records : ∀ b, raw = .block b → b.LevelsOK ∧ RecordOK b
  quot : raw = .quot → d = .quot Φ.version.legacy
  axioms : ∀ a n B, d = .axiom a n B → ∃ ps A, Φ.decl a = some (.axiom ps A) ∧ n = ps.length ∧ B = named ps A
  eq : q = `Eq → Φ.decl `Eq = Φ.fixed `Eq → d = .induct LeanRules.eqBlock
  iff : q = `Iff → Φ.decl `Iff = Φ.fixed `Iff → ∃ l, d = .induct (iffBlock l)
  nonempty : q = `Nonempty → Φ.decl `Nonempty = Φ.fixed `Nonempty → ∃ l, d = .induct (nonemptyBlock l)

theorem Table.Proper.home_self (hP : Φ.Proper) {q : Name} {raw : RawDecl} (hd : Φ.decl q = some raw) : Φ.home q = q :=
  Φ.home_of_declares hd (hP.own _ (Φ.mem_of_decl hd))

/-- The reading of the file goes on with a declaration. -/
theorem FileOf.cons (K : FileOf Φ H V) (hP : Φ.Proper) {q : Name} {raw : RawDecl} (hd : Φ.decl q = some raw) (N : Stands Φ H V d q raw) : FileOf Φ H (grow Φ.version.legacy d V) := by
  have hq := Table.Proper.home_self hP hd
  let W := grow Φ.version.legacy d V
  have eW : W.consts = d.consts ++ V.consts := grow_consts
  have mem {k : LeanRules.Const} (h : k ∈ W.consts) : k ∈ d.consts ∨ k ∈ V.consts := List.mem_append.1 (eW ▸ h)
  have old {k : LeanRules.Const} (h : k ∈ V.consts) : k ∈ W.consts := eW ▸ List.mem_append_right _ h
  have new {k : LeanRules.Const} (h : k ∈ d.consts) : k ∈ W.consts := eW ▸ List.mem_append_left _ h
  have up {x : LeanRules.Decl} (h : x ∈ V) : x ∈ W := grow_up (.tail _ h)
  have hd' : d ∈ W := grow_up (.head _)
  have le (k : Nat) : (TE.sg H k (d :: V)).Le (TE.sg H k W) := grow_new
  have own {k : LeanRules.Const} (h : k ∈ d.consts) {e : RawDecl} (h1 : Φ.decl (Φ.home k.name) = some e) : raw = e := by
    rw [N.home k h, hd] at h1; exact Option.some.inj h1
  refine { height := K.height, const := ?_, whole := ?_, uses := ?_, defs := ?_, blocks := ?_, records := ?_, quot := ?_, axioms := ?_, eq := ?_, iff := ?_, nonempty := ?_ }
  · intro k h
    rcases mem h with h | h
    · obtain ⟨qs, B, h1, h2, h3⟩ := N.const k h; exact ⟨qs, B, h1, h2, h3.mono le⟩
    · obtain ⟨qs, B, h1, h2, h3⟩ := K.const k h; exact ⟨qs, B, h1, h2, h3.mono fun _ => grow_le⟩
  · intro k h a h1 h2
    rcases mem h with h | h
    · obtain ⟨k', h3, h4⟩ := N.whole a (h1.trans (N.home k h)) h2; exact ⟨k', new h3, h4⟩
    · obtain ⟨k', h3, h4⟩ := K.whole k h a h1 h2; exact ⟨k', old h3, h4⟩
  · intro k h e h1 a ha
    rcases mem h with h | h
    · obtain rfl := own h h1
      by_cases e : a = q
      · exact ⟨k, new h, (N.home k h).trans e.symm, Nat.le_refl _⟩
      · obtain ⟨k', h3, h4, h5⟩ := N.uses a ha e
        exact ⟨k', old h3, h4, by rw [K.height ((N.home k h).trans hq.symm)]; exact h5⟩
    · obtain ⟨k', h3, h4⟩ := K.uses k h e h1 a ha; exact ⟨k', old h3, h4⟩
  · intro k h qs B v h1
    rcases mem h with h | h
    · have e : k.name = q := (Table.Proper.home_self hP h1).symm.trans (N.home k h)
      rw [e] at h1 ⊢
      obtain ⟨T, rfl⟩ := N.defs qs B v (Option.some.inj (hd.symm.trans h1)); exact ⟨T, hd'⟩
    · exact (K.defs k h qs B v h1).imp fun _ h => up h
  · intro k h b h1
    rcases mem h with h | h
    · obtain ⟨B, e, h2⟩ := N.block b (own h h1); subst e; exact ⟨B, hd', h2.mono le, grow_has⟩
    · exact (K.blocks k h b h1).imp fun _ h => ⟨up h.1, h.2.1.mono fun _ => grow_le, fun h1 h2 => up (h.2.2 h1 h2)⟩
  · intro k h b h1
    rcases mem h with h | h
    · exact N.records b (own h h1)
    · exact K.records k h b h1
  · intro k h h1
    rcases mem h with h | h
    · exact N.quot (own h h1) ▸ hd'
    · exact up (K.quot k h h1)
  · intro a n B h
    rcases grow_back h with h | ⟨_, h⟩
    · cases h with
      | head => exact N.axioms _ _ _ rfl
      | tail _ h => exact K.axioms a n B h
    · cases h
  · intro k h h1 h2
    rcases mem h with h | h
    · exact N.eq ((N.home k h).symm.trans h1) h2 ▸ hd'
    · exact up (K.eq k h h1 h2)
  · intro k h h1 h2
    rcases mem h with h | h
    · obtain ⟨l, e⟩ := N.iff ((N.home k h).symm.trans h1) h2; exact ⟨l, e ▸ hd'⟩
    · obtain ⟨l, h⟩ := K.iff k h h1 h2; exact ⟨l, up h⟩
  · intro k h h1 h2
    rcases mem h with h | h
    · obtain ⟨l, e⟩ := N.nonempty ((N.home k h).symm.trans h1) h2; exact ⟨l, e ▸ hd'⟩
    · obtain ⟨l, h⟩ := K.nonempty k h h1 h2; exact ⟨l, up h⟩

theorem _root_.Soulgem.Conn.BlocksOf.proofs {V : LeanRules.Env} (h : Conn.BlocksOf Φ V) {B : LeanRules.Block} : Conn.BlocksOf Φ (.proofProjs B :: V) where
  body a b hk hb := (h.body a b hk hb).imp fun _ h => ⟨.tail _ h.1, h.2⟩
  back B hB := h.back B ((List.mem_cons.1 hB).resolve_left nofun)
  leads B hB := h.leads B ((List.mem_cons.1 hB).resolve_left nofun)
  one B hB := h.one B ((List.mem_cons.1 hB).resolve_left nofun)

/-- An environment goes on with a declaration that stands for one of the file. -/
theorem Kept.cons (K : Kept Φ H V) (hP : Φ.Proper) {q : Name} {raw : RawDecl} (hd : Φ.decl q = some raw) (N : Stands Φ H V d q raw) (hn : ¬ Holds Φ V q)
    (hN : (d.consts.map (·.name)).Nodup) (hJ : TE.DeclJ H V d) (hO : d.OK Φ.version.legacy V) (hC : DeclCosts (up2 H) V d) (hB : Conn.BlocksOf Φ (d :: V)) : Kept Φ H (grow Φ.version.legacy d V) ∧ (∃ k, k ∈ d.consts) ∧ ∀ k ∈ d.consts, Φ.home k.name = q := by
  have hN : ((LeanRules.Env.consts (d :: V)).map (·.name)).Nodup := by
    show ((d.consts ++ V.consts).map _).Nodup
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hN, K.steps.names, fun a ha b hb e => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', hk', e'⟩ := List.mem_map.1 hb
    exact hn ⟨k', hk', by rw [e', ← e]; exact N.home k hk⟩
  refine ⟨?_, N.ne, N.home⟩
  have hF := K.file.cons hP hd N
  have s := TE.Steps.cons K.steps K.typed hJ hN
  have w := LeanRules.Env.WF.cons K.wf hO hN
  have y := K.typed.cons hJ hN
  rcases grow_is Φ.version.legacy d V with e | ⟨B, rfl, ho, h0, e⟩ <;> rw [e] at hF ⊢
  · exact ⟨w, s, y, hF, hB, hC, K.costs⟩
  · obtain ⟨-, -, _, hj, -⟩ := id hJ
    have h1 : TE.DeclJ H (.induct B :: V) (.proofProjs B) := ⟨h0, .head _, hj.own⟩
    exact ⟨.cons w ⟨ho, h0, .head _⟩ hN, .cons s y h1 hN, y.cons h1 hN, hF, hB.proofs, trivial, hC, K.costs⟩

variable {c : Name} {raw : RawDecl} {ps : List Name} {A : Tree}

/-- An environment goes on with a declaration of one constant. -/
theorem Kept.one (K : Kept Φ H V) (hP : Φ.Proper) (hd : Φ.decl c = some raw) (hs : raw.statement = some (ps, A))
    (hu : ∀ a ∈ raw.consts Φ, Under Φ H V c a) (hk : d.consts = [⟨c, ps.length, named ps A⟩]) (hn : ¬ Holds Φ V c) (hJ : TE.DeclJ H V d) (hO : d.OK Φ.version.legacy V) (hC : DeclCosts (up2 H) V d)
    (ht : ∃ T, J (TE.sg H (H c + 2) V) ps.length ([]) (named ps A) (named ps A) T)
    (hdef : ∀ qs B v, raw = .def qs B v → ∃ T, d = LeanRules.Decl.def c qs.length T (named qs v))
    (hax : ∀ a n B, d = LeanRules.Decl.axiom a n B → ∃ qs B', Φ.decl a = some (.axiom qs B') ∧ n = qs.length ∧ B = named qs B') (hi : ∀ B, d ≠ .induct B := by nofun) :
    Kept Φ H (grow Φ.version.legacy d V) ∧ (∃ k, k ∈ d.consts) ∧ ∀ k ∈ d.consts, Φ.home k.name = c := by
  have hc : Φ.home c = c := Φ.home_eq hd hs
  have std {a : Name} (hm : a ∈ [`Eq, `Iff, `Nonempty]) (h : c = a) (h1 : Φ.decl a = Φ.fixed a) : False := by
    obtain ⟨b, h2⟩ := fixed_block Φ a hm
    subst h; cases (hd.symm.trans (h1.trans h2)); cases hs
  refine K.cons hP hd ?_ hn (by rw [hk]; exact List.nodup_cons.2 ⟨nofun, .nil⟩) hJ hO hC (K.blocks.skip (q := c) (fun k h => by rw [hk] at h; cases List.mem_singleton.1 h; exact hc)
    (fun b h => by rw [hd] at h; cases h; cases hs) hi)
  refine { ne := ⟨_, by rw [hk]; exact .head _⟩, home := ?_, const := ?_, whole := ?_, uses := fun a ha _ => hu a ha, defs := hdef, block := ?_, records := ?_, quot := ?_,
           axioms := hax, eq := fun h h1 => (std (by simp) h h1).elim, iff := fun h h1 => (std (by simp) h h1).elim, nonempty := fun h h1 => (std (by simp) h h1).elim }
  · intro k h; rw [hk] at h; cases List.mem_singleton.1 h; exact hc
  · intro k h; rw [hk] at h; cases List.mem_singleton.1 h
    refine ⟨ps, A, ?_, rfl, ht.imp fun _ h => h.mono TE.le_cons⟩
    show Φ.typeOf c = _
    rw [← hs]; unfold Table.typeOf; rw [hc, hd]
    cases raw <;> first | rfl | cases hs
  · intro a h _
    exact ⟨_, by rw [hk]; exact .head _, ((hP.home_plain (c := a) (by rw [h]; exact hd) hs).symm.trans h).symm⟩
  · rintro b rfl; cases hs
  · rintro b rfl; cases hs
  · rintro rfl; cases hs
end

section
variable {Φ : Table} (hP : Φ.Proper) {D : Bounds} {c : Name} {ps : List Name} {us : List RawLevel} {Z : RawLevel → Prop} {A p : Tree}
include hP

theorem own_axiom (hd : Φ.decl c = some (.axiom ps A)) (h : TypeShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us Z A) : OwnOk Φ (D.heights Φ) c none := by
  intro V K low hu hn
  have hc : Φ.home c = c := Φ.home_eq hd rfl
  have hu : ∀ a ∈ (RawDecl.axiom ps A).consts Φ, Under Φ (D.height Φ) V c a := fun a ha => hu a (by simp only [ext, hd]; exact .inl ha)
  obtain ⟨l, t, -, -⟩ := shown_type K hc low h hu
  exact ⟨.axiom c ps.length (named ps A), K.one hP hd rfl hu rfl hn ⟨l, t⟩ ⟨l, (K.back t).toHasType⟩ ⟨⟨l, K.back t, t.bounds.2.2.2⟩, below_of low⟩ ⟨_, t⟩ (fun _ _ _ => nofun)
    (fun _ _ _ e => by cases e; exact ⟨ps, A, hd, rfl, rfl⟩), by simp only [Is, hd]; exact ⟨h.params.nodup, by rw [Conn.named_eq h.plain.atoms t.levels.1]⟩⟩

theorem own_def (hd : Φ.decl c = some (.def ps A p)) (h : TypeShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us Z A)
    (h' : ValueShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us A p) : OwnOk Φ (D.heights Φ) c none := by
  intro V K low hu hn
  have hc : Φ.home c = c := Φ.home_eq hd rfl
  have hu : ∀ a ∈ (RawDecl.def ps A p).consts Φ, Under Φ (D.height Φ) V c a := fun a ha => hu a (by simp only [ext, hd]; exact .inl ha)
  obtain ⟨l, t, -, hv⟩ := shown_type K hc low h fun a ha => hu a (.inl ha)
  have v := hv h' fun a ha => hu a (.inr ha)
  exact ⟨.def c ps.length (named ps A) (named ps p), K.one hP hd rfl hu rfl hn ⟨⟨l, t⟩, v⟩ ⟨⟨l, (K.back t).toHasType⟩, (K.back v).toHasType⟩ (K.back v) ⟨_, t⟩ (fun _ _ _ e => by cases e; exact ⟨_, rfl⟩) nofun,
    by simp only [Is, hd]; exact ⟨h.params.nodup, by rw [Conn.named_eq h.plain.atoms t.levels.1, Conn.named_eq h'.plain.atoms v.levels.1]⟩⟩

theorem own_opaque (hd : Φ.decl c = some (.opaque ps A)) (h : TypeShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us Z A)
    (h' : ValueShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us A p) : OwnOk Φ (D.heights Φ) c (some p) := by
  intro V K low hu hn
  have hc : Φ.home c = c := Φ.home_eq hd rfl
  have hu : ∀ a ∈ A.consts Φ ∪ p.consts Φ, Under Φ (D.height Φ) V c a := fun a ha => hu a (by simp only [ext, hd]; exact ha)
  obtain ⟨l, t, -, hv⟩ := shown_type K hc low h fun a ha => hu a (.inl ha)
  have v := hv h' fun a ha => hu a (.inr ha)
  exact ⟨.opaque c ps.length (named ps A) (named ps p), K.one hP hd rfl (fun a ha => hu a (.inl ha)) rfl hn ⟨l, t⟩ ⟨⟨l, (K.back t).toHasType⟩, (K.back v).toHasType⟩ (K.back v) ⟨_, t⟩ nofun nofun,
    by simp only [Is, hd]; exact ⟨h.params.nodup, p, rfl, by rw [Conn.named_eq h.plain.atoms t.levels.1, Conn.named_eq h'.plain.atoms v.levels.1]⟩⟩

theorem own_thm (hd : Φ.decl c = some (.thm ps A)) (hZ : ∀ l, Z l → LevelEq l .zero) (h : TypeShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us Z A)
    (h' : ValueShown (B := own Φ (D.heights Φ)) (D.At Φ c) ps us A p) : OwnOk Φ (D.heights Φ) c (some p) := by
  intro V K low hu hn
  have hc : Φ.home c = c := Φ.home_eq hd rfl
  have hu : ∀ a ∈ A.consts Φ ∪ p.consts Φ, Under Φ (D.height Φ) V c a := fun a ha => hu a (by simp only [ext, hd]; exact ha)
  obtain ⟨l, t, z, hv⟩ := shown_type K hc low h fun a ha => hu a (.inl ha)
  have t := J.sortc (l' := .zero) t trivial (z hZ)
  have v := hv h' fun a ha => hu a (.inr ha)
  exact ⟨.theorem c ps.length (named ps A) (named ps p), K.one hP hd rfl (fun a ha => hu a (.inl ha)) rfl hn ⟨_, t⟩ ⟨(K.back t).toHasType, (K.back v).toHasType⟩ (K.back v) ⟨_, t⟩ nofun nofun,
    by simp only [Is, hd]; exact ⟨h.params.nodup, p, rfl, by rw [Conn.named_eq h.plain.atoms t.levels.1, Conn.named_eq h'.plain.atoms v.levels.1]⟩⟩
end

/-! ### Quotients -/

/-- The types of `Quot` in a file are those of the rules. -/
theorem quot_named (v : Version) : ∀ k ∈ LeanRules.Quot.consts v.legacy, ∃ ps A, quotType v k.name = some (ps, A) ∧ k.univs = ps.length ∧ named ps A = k.type := by
  intro k hk
  cases hv : v.legacy <;> rw [hv] at hk <;>
  simp only [LeanRules.Quot.consts, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
  rcases hk with rfl | rfl | rfl | rfl <;> refine ⟨_, _, by simp only [quotType, reduceCtorEq, String.reduceEq, and_false, ite_true, ite_false, Lean.Name.str.injEq]; exact rfl, ?_, ?_⟩ <;>
    simp [named, tr, lev, Version.quotSort, hv, pis, apps, LeanRules.Quot.rel, LeanRules.Quot.respects, LeanRules.Quot.liftArgs, LeanRules.Quot.eq, List.idxOf_cons, Term.shift]

theorem quot_names (o : Bool) : (LeanRules.Quot.consts o).map (·.name) = quotNames := rfl

theorem own_quot {Φ : Table} (hP : Φ.Proper) {H : Heights} (hH : ∀ {a b}, Φ.home a = Φ.home b → H a = H b) {q : Name}
    (hd : Φ.decl q = some .quot) (he : Φ.decl `Eq = Φ.fixed `Eq) : OwnOk Φ H q none := by
  intro V K low hu hn
  have hq := Table.Proper.home_self hP hd
  have hh {a : Name} (ha : a ∈ quotNames) : Φ.home a = q := Φ.home_of_declares hd ha
  have hk {k : LeanRules.Const} (h : k ∈ LeanRules.Quot.consts Φ.version.legacy) : k.name ∈ quotNames := by rw [← quot_names Φ.version.legacy]; exact List.mem_map_of_mem h
  have hE : Φ.home `Eq = `Eq := by
    obtain ⟨b, h⟩ := fixed_block Φ `Eq (by simp)
    exact Table.Proper.home_self hP (he.trans h)
  obtain ⟨e, h1, h2, h3⟩ := hu `Eq (by simp [ext, hd, RawDecl.consts, hE])
  have std := K.file.eq e h1 h2 he
  have hQ : ∀ c ∈ LeanRules.Quot.consts Φ.version.legacy, H c.name = H `Quot := fun c hc => hH ((hh (hk hc)).trans (hh (by simp [quotNames])).symm)
  have hJ : TE.DeclJ H V (.quot Φ.version.legacy) := ⟨std, hQ, by
    rw [← hH (h2.trans hE.symm), hH ((hh (a := `Quot) (by simp [quotNames])).trans hq.symm)]; exact h3⟩
  have hN : ((LeanRules.Quot.consts Φ.version.legacy).map (·.name)).Nodup := by rw [quot_names]; simp [quotNames]
  have hN' : ((LeanRules.Env.consts (.quot Φ.version.legacy :: V)).map (·.name)).Nodup := by
    show ((LeanRules.Quot.consts Φ.version.legacy ++ V.consts).map _).Nodup
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hN, K.steps.names, fun a ha b hb e => ?_⟩
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', h, e'⟩ := List.mem_map.1 hb
    exact hn ⟨k', h, by rw [e', ← e]; exact hh (hk hk')⟩
  have no {a : Name} (hm : a ∈ [`Eq, `Iff, `Nonempty]) (h : q = a) (h1 : Φ.decl a = Φ.fixed a) : False := by
    obtain ⟨b, h2⟩ := fixed_block Φ a hm
    subst h; cases hd.symm.trans (h1.trans h2)
  refine ⟨.quot Φ.version.legacy, K.cons hP hd ?_ hn hN hJ ⟨rfl, std⟩ ⟨?_, fun c hc => Nat.add_le_add_right (Nat.le_of_eq (hQ c hc).symm) 2⟩ (K.blocks.skip (q := q) (fun k h => hh (hk h)) (fun b h => by rw [hd] at h; cases h) nofun), by simp only [Is, hd]⟩
  rotate_left
  · have := below_of low
    rwa [hH ((hh (a := `Quot) (by simp [quotNames])).trans hq.symm).symm] at this
  refine { ne := ⟨_, .head _⟩, home := fun k h => hh (hk h), const := ?_, whole := ?_, uses := fun a ha _ => hu a (by simpa only [ext, hd, Set.union_empty] using ha), defs := nofun,
           block := nofun, records := nofun, quot := fun _ => rfl, axioms := nofun, eq := fun h h1 => (no (by simp) h h1).elim, iff := fun h h1 => (no (by simp) h h1).elim,
           nonempty := fun h h1 => (no (by simp) h h1).elim }
  · intro k h
    obtain ⟨ps, A, h4, h5, h6⟩ := quot_named Φ.version k h
    refine ⟨ps, A, ?_, h5, ?_⟩
    · rw [← h4]; unfold Table.typeOf; rw [hh (hk h), hd]
    · obtain ⟨l, t⟩ := (K.typed.cons hJ hN').const k (List.mem_append_left _ h)
      rw [Reads, h6, ← h5]; exact ⟨_, t⟩
  · intro a h h'
    obtain ⟨⟨ps, A⟩, h'⟩ := Option.isSome_iff_exists.1 h'
    have h4 : quotType Φ.version a = some (ps, A) := by rw [← h']; unfold Table.typeOf; rw [h, hd]
    have : a ∈ quotNames := by
      unfold quotType at h4; dsimp only at h4
      simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
      split at h4; · exact .inl ‹_›
      split at h4; · exact .inr (.inl ‹_›)
      split at h4; · exact .inr (.inr (.inl ‹_›))
      split at h4; · exact .inr (.inr (.inr ‹_›))
      cases h4
    rw [← quot_names Φ.version.legacy] at this
    exact List.mem_map.1 this

/-- The rules within the bounds `D`, as what the proof of the program takes from a theory. -/
noncomputable def ownKernel {Φ : Table} (hP : Φ.Proper) (D : Bounds) : Kernel Φ where
  B := own Φ (D.heights Φ)
  law := own_lawful
  facts := own_facts hP
  rank := D.rank
  use := D.use Φ
  sort := D.sort
  At := D.At Φ
  typed _ _ _ _ ht hl h := own_zero hP ht hl h
  fits _ _ _ _ h hu hl hr := own_fits D h hu hl hr
  fitsClosed _ h hu hl w hs := own_closed D h hu hl w hs
  Ok := OwnOk Φ (D.heights Φ)
  okAxiom := own_axiom hP
  okDef := own_def hP
  okOpaque := own_opaque hP
  okThm := own_thm hP
  okQuot := own_quot hP fun h => congrArg D.line h

end Soulgem.Rules

#print axioms Soulgem.Rules.own_def
#print axioms Soulgem.Rules.own_thm
#print axioms Soulgem.Rules.own_quot
#print axioms Soulgem.Rules.ownKernel
