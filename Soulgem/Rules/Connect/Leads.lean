module

public import Soulgem.Rules.Connect.Sim
public import Soulgem.Rules.Connect.Walks

/-! Every field of a spelled block goes to its form by steps at the head. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {ps : List Name}

theorem levelsIn_of_lscoped : ∀ {t : Tree}, (tm ps t).LScoped ps.length → t.levelsIn ps = true := by
  intro t
  induction t with
  | atom | bvar | lit => intro _; rfl
  | sort => exact fun h => levelsIn_of_scoped h
  | const c ls =>
    intro h
    simp only [Tree.levelsIn, List.all_eq_true]
    exact fun l hl => levelsIn_of_scoped (h _ (List.mem_map_of_mem hl))
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro h; simp only [Tree.levelsIn, Bool.and_eq_true]; exact ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 => intro h; simp only [Tree.levelsIn, Bool.and_eq_true]; exact ⟨⟨h1 h.1, h2 h.2.1⟩, h3 h.2.2⟩
  | proj _ _ _ h1 => exact fun h => h1 h.2

theorem decl_home {a : Name} {ps : List Name} {T v : Tree} (h : Φ.decl a = some (.def ps T v)) : Φ.home a = a := Φ.home_eq h rfl

theorem noDef_type {n : Name} {b : RawBlock} (hd : Φ.decl c = some (.block b)) (hn : n ∈ b.typeNames) : NoDef Φ n := fun ps T v h => by
  have h1 := home_type hd hn
  rw [decl_home h] at h1
  subst h1
  cases hd.symm.trans h

/-- Every constant of the term is one of `E`, with as many levels as it takes. -/
abbrev Kn (E : LeanRules.Env) (t : Term) : Prop := t.All { const := fun c ls => ∃ d ∈ E.consts, d.name = c ∧ ls.length = d.univs }

theorem kn_of_cnt {n : Nat} {t : Term} (h : Cnt E n t) : Kn E t := h.mono (hc := fun _ _ h => h.1)

theorem Kn.instL {t : Term} {ls : List Level} (h : Kn E t) : Kn E (t.instL ls) :=
  all_instL.2 (All.mono h (hc := fun _ _ ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, (List.length_map _).trans h3⟩))

theorem Kn.eqL {t u : Term} (h : Kn E t) (e : t.EqUpToLevels u) : Kn E u :=
  All.eqL h (fun _ _ _ _ => trivial) (fun _ _ _ e ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, (by simpa using (congrArg List.length (e fun _ => 0)).symm : _ = _).trans h3⟩) e

section
variable (T : Built Φ E D)
include T

/-- What `E` knows of a definition of the file at levels that fit. -/
theorem def_value {a : Name} {ls : List Level} (h : Kn E (.const a ls)) {qs : List Name} {A v : Tree} (hd : Φ.decl a = some (.def qs A v)) :
    ls.length = qs.length ∧ (tm qs v).Below 0 ∧ Cnt E qs.length (tm qs v) := by
  obtain ⟨d, h1, h2, h3⟩ := h
  have hD : a ∈ D := decl_home hd ▸ h2 ▸ T.only d h1
  obtain ⟨X, h4⟩ := T.defs a hD qs A v hd
  have h5 : (⟨a, qs.length, X⟩ : LeanRules.Const) ∈ E.consts := List.mem_flatMap.2 ⟨_, h4, .head _⟩
  have h6 : d = ⟨a, qs.length, X⟩ := by
    have nd : (E.consts.map (·.name)).Nodup := match T.books.wf.choose_spec with | .nil => .nil | .cons _ _ h => h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h1
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h5
    have := (List.Nodup.getElem?_inj (i := i) (j := j) (by simpa using (List.getElem?_eq_some_iff.1 hi).1) nd).1 (by simp [hi, hj, h2])
    subst this
    exact Option.some.inj (hi.symm.trans hj)
  have h7 : (⟨qs.length, .const a (Level.params qs.length), tm qs v⟩ : LeanRules.Eqn) ∈ E.eqns := List.mem_flatMap.2 ⟨_, h4, .head _⟩
  exact ⟨h3.trans (by rw [h6]), (T.books.closed.eqn _ h7).2, (T.books.levels.eqn _ h7).2⟩

theorem step_tm {t u : Tree} (h : t.HeadStep Φ u) : Kn E (tm ps t) → HStep Φ (tm ps t) (tm ps u) ∧ Kn E (tm ps u) := by
  have put {b a : Tree} : tm ps (b.put (argsAt [a]) 0) = (tm ps b).inst (tm ps a) := by rw [tm_put0, tm_args]; rfl
  induction h with
  | app _ ih => exact fun h => ⟨.app (ih h.1).1, (ih h.1).2, h.2⟩
  | beta => intro h; rw [put]; exact ⟨.beta, h.1.2.inst h.2⟩
  | zeta => intro h; rw [put]; exact ⟨.zeta, h.2.2.inst h.2.1⟩
  | @delta a us qs A v u hd hu =>
    intro h
    obtain ⟨h1, h2, h3⟩ := def_value T h hd
    have hl : us.length = qs.length := by simpa using h1
    have h4 := spelt_eqL (ps := ps) (hu hl)
    have h5 := Port.tm_instL (ps := ps) (us := us) (rest := ([])) hl (levelsIn_of_lscoped h3.scoped)
    rw [h5, List.append_nil] at h4
    exact ⟨.delta hd h1 h2 h3.scoped (eqL_symm h4), Kn.eqL (Kn.instL (kn_of_cnt h3)) h4⟩

variable (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)
include hd hc

theorem noConst_of {t : Term} (h : Kn E t) : NoConst r.typeNames t :=
  h.mono (hc := fun _ _ ⟨d, h1, h2, _⟩ ha => hc (home_type hd ha ▸ h2 ▸ T.only d h1))

theorem goes_leads {m k : Nat} {t : Tree} {φ : DForm} (h : t.Goes Φ m k φ) : Kn E (tm ps t) → Leads Φ r.typeNames m k (tm ps t) (formOf ps m k φ) := by
  have low {k : Nat} {A : Tree} (h : A.Free (nUp k (· < m))) : (lower m k (tm ps A)).shift m k = tm ps A := lower_shift fun i hi => by
    have := h i hi
    simp only [nUp, not_and] at this
    omega
  induction h with
  | free h =>
    intro hc'
    have := low h
    rw [← this] at hc' ⊢
    rw [shift_eq_subst] at hc'
    exact .free (noConst_of T hd hc hc'.of_subst)
  | @type k s as hs ha =>
    intro _
    have e : (as.map (tm ps)) = (as.map fun t => lower m k (tm ps t)).map (·.shift m k) := by
      rw [List.map_map]; exact List.map_congr_left fun a h => (low (ha a h)).symm
    rw [tm_apps, e]
    exact .type hs
  | @pi k A b φ h _ ih =>
    intro hc'
    have := Leads.pi (A := lower m k (tm ps A)) (ih hc'.2)
    rw [low h] at this
    exact this
  | @const k A b h _ ih =>
    intro hc'
    have := Leads.pi (A := lower m k (tm ps A)) (ih hc'.2)
    rw [low h] at this
    exact this
  | step h _ ih => exact fun hc' => have ⟨h1, h2⟩ := step_tm T h hc'; .step h1 (ih h2)

end

/-- The number of parameters of a type of the file. -/
def arity (Φ : Table) (n : Name) : Nat := match Φ.typeRecord n with | some b => b.nparams | none => 0

/-- The fields of the block go to their forms. -/
structure BlockLeads (Φ : Table) (B : Block) : Prop where
  closes : Shuts Φ (arity Φ) B.fams.length (TE.clo B)
  field : ∀ f ∈ B.fams, ∀ C ∈ f.ctors, ∀ (j : Nat) a, C.fields[j]? = some a → Leads Φ B.names B.fams.length j a.type a.recur

variable (Φ) in
/-- The blocks of `V` are those that the file has for its constants, spelled as there. -/
structure BlocksOf (V : LeanRules.Env) : Prop where
  body : ∀ a b, (∃ k ∈ V.consts, Φ.home k.name = a) → Φ.decl a = some (.block b) → ∃ B : Block, .induct B ∈ V ∧ Body b B
  back : ∀ B : Block, .induct B ∈ V → ∃ a b, (∃ k ∈ V.consts, Φ.home k.name = a) ∧ Φ.decl a = some (.block b) ∧ Body b B
  leads : ∀ B : Block, .induct B ∈ V → BlockLeads Φ B
  one : ∀ B : Block, .induct B ∈ V → ∀ k ∈ (Decl.induct B).consts, ∀ k' ∈ (Decl.induct B).consts, Φ.home k.name = Φ.home k'.name

theorem BlocksOf.nil : BlocksOf Φ ([]) := ⟨fun _ _ h => (nomatch h.choose_spec.1), nofun, nofun, nofun⟩

section
variable {V : LeanRules.Env} (K : BlocksOf Φ V) {d : LeanRules.Decl} {q : Name}
include K

/-- A declaration that is no block. -/
theorem BlocksOf.skip (hq : ∀ k ∈ d.consts, Φ.home k.name = q) (hn : ∀ b, Φ.decl q ≠ some (.block b)) (hd : ∀ B, d ≠ .induct B) : BlocksOf Φ (d :: V) where
  body a b h hb := by
    obtain ⟨k, hk, rfl⟩ := h
    rcases List.mem_append.1 hk with h | h
    · exact absurd (hq k h ▸ hb) (hn b)
    · exact (K.body _ b ⟨k, h, rfl⟩ hb).imp fun _ h => ⟨.tail _ h.1, h.2⟩
  back B h := by
    rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm (hd B)
    · exact (K.back B h).imp fun _ => .imp fun _ h => ⟨h.1.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩, h.2⟩
  leads B h := (List.mem_cons.1 h).elim (fun h => absurd h.symm (hd B)) (K.leads B)
  one B h := (List.mem_cons.1 h).elim (fun h => absurd h.symm (hd B)) (K.one B)

theorem BlocksOf.block {B : Block} {b : RawBlock} (hq : ∀ k ∈ (Decl.induct B).consts, Φ.home k.name = q) (ne : ∃ k, k ∈ (Decl.induct B).consts) (hd : Φ.decl q = some (.block b))
    (h : Body b B) (l : BlockLeads Φ B) : BlocksOf Φ (.induct B :: V) where
  body a b' h' hb := by
    obtain ⟨k, hk, rfl⟩ := h'
    rcases List.mem_append.1 hk with h1 | h1
    · rw [hq k h1, hd] at hb; cases hb; exact ⟨B, .head _, h⟩
    · exact (K.body _ b' ⟨k, h1, rfl⟩ hb).imp fun _ h => ⟨.tail _ h.1, h.2⟩
  back B' h' := by
    rcases List.mem_cons.1 h' with e | h'
    · cases e; exact ⟨q, b, ne.imp fun k h => ⟨List.mem_append_left _ h, hq k h⟩, hd, h⟩
    · exact (K.back B' h').imp fun _ => .imp fun _ h => ⟨h.1.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩, h.2⟩
  leads B' h' := (List.mem_cons.1 h').elim (fun e => by cases e; exact l) (K.leads B')
  one B' h' := (List.mem_cons.1 h').elim (fun e => by cases e; exact fun k hk k' hk' => (hq k hk).trans (hq k' hk').symm) (K.one B')
end

theorem arity_type {n : Name} {b : RawBlock} (hd : Φ.decl c = some (.block b)) (hn : n ∈ b.typeNames) : arity Φ n = b.nparams := by
  simp [arity, Table.typeRecord, home_type hd hn, hd, hn]

theorem blockLeads_ok (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (rules Φ E) D c r S F Ms Gs) :
    BlockLeads Φ (blockOf Φ r S F) where
  closes := by
    constructor
    · intro i hi
      have h1 := List.getElem?_eq_getElem (l := (blockOf Φ r S F).fams) (i := (blockOf Φ r S F).fams.length - 1 - i) (by omega)
      generalize (blockOf Φ r S F).fams[(blockOf Φ r S F).fams.length - 1 - i]'_ = f at h1
      simp only [TE.clo, h1, hi, ite_true]
      rcases fams_from H h1 with ⟨_, _, h2, h3, h4, -⟩ | ⟨g, s, J, h2, h3, hJ, -, h6, hs, h8, -⟩
      · have ht := List.getElem?_eq_getElem h3
        have hn : f.name ∈ r.typeNames := by
          rw [h4]; simp only [famOf, DSkel.typeAt, DSkel.record, List.getD_eq_getElem?_getD, ht, Option.getD_some]
          exact List.mem_map_of_mem (List.getElem_mem _)
        have ho : f.outer = none := by rw [h4]; rfl
        refine ⟨f.name, _, _, by rw [Family.at, ho], ?_, noDef_type hd hn⟩
        rw [arity_type hd hn, H.facts.record.nparams]
        simp [vars, blockOf]
      · obtain ⟨b', B₀, gF, t, A, P⟩ := place T H hJ hs
        have hn : f.name ∈ b'.typeNames := by
          rw [h8]; simp only [famOf, DSkel.typeAt, h6, P.record, List.getD_eq_getElem?_getD, P.type, Option.getD_some]
          exact List.mem_map_of_mem (List.mem_of_getElem? P.type)
        have ho : f.outer = some (J.levels.map (lv r.params), J.params.map fun t => (tm r.params t).instMany (selves r S)) := by rw [h8]; rfl
        refine ⟨f.name, _, _, by rw [Family.at, ho], ?_, noDef_type P.decl hn⟩
        rw [arity_type P.decl hn, List.length_map, P.nparams, P.body.nparams]
    · intro i
      simp only [TE.clo, show ¬ (blockOf Φ r S F).fams.length + i < (blockOf Φ r S F).fams.length by omega, ite_false, Nat.add_sub_cancel_left]
      split <;> rfl
  field f hf C hC j a hj := by
    obtain ⟨p, hf⟩ := List.getElem?_of_mem hf
    have K := T.books
    obtain ⟨k, o, a', e, h1, rfl⟩ := fams_get H hf
    obtain ⟨i, q, G, h2, h3, rfl⟩ := ctor_get H h1 hC
    have h4 := H.flatGroups.own
    obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G h3
    have h5 : formsAt F.forms p i = some φ := h5
    simp only [ctorOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hφ := List.getElem?_eq_getElem (h6 ▸ (List.getElem?_eq_some_iff.1 ht).1)
    obtain ⟨l, -, -, l3⟩ := H.flatTyping.fields p i G j t h3 ht
    have h8 := ctxCnt_append K.levels (As := G.fields.take j) (base_cnt K H) fun i' A hA => by
      have h5 := List.getElem?_take ▸ hA
      split at h5
      · next h6 =>
        obtain ⟨l, -, -, h7⟩ := H.flatTyping.fields p i G i' A h3 h5
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt h6)]
        exact ⟨_, h7⟩
      · cases h5
    rw [own_names H, fams_length H]
    have := goes_leads (ps := r.params) T hd hc (H.goes p i G φ j t _ h3 h5 ht hφ) (kn_of_cnt (hasType_cnt K.levels h8 l3).1)
    simp only [h5, Option.getD_some, hφ, Option.bind_some]
    exact this

end Soulgem.Conn
