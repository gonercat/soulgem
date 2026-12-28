module

public import Soulgem.Rules.Within.BlockJ
public import Soulgem.Rules.Within.Fixed
public import Soulgem.Rules.Named

/-! A block that a run shows, over an environment that has what it refers to, gives the environment with the block. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block
open Soulgem.Rules
open Inj (J CtxOK)
open OwnTheory (Within)
open Port (tm lv)

variable {Φ : Table} {H : Name → Nat} {V : LeanRules.Env}

/-! ### The two readings of a stored term -/

/-- Within the height of its declaration, a stored term that equals `t` reads as `t`. -/
theorem SameIn.reads {k M : Nat} {ps : List Name} {s : Tree} {t : Term} {Con : Inj.TyD → Prop} (R : TE.Ready (TE.sg H M V) Con) (hM : k + 2 = M) (ha : s.atoms = ∅)
    (h : SameIn (TE.sg H M V) ps s t) : Rules.Reads H V k ps s t := by
  subst hM
  obtain ⟨A, h1⟩ := Eqv.symm R (Γ := []) trivial h
  refine ⟨A, ?_⟩
  rw [named, named_tm ha (d := 0) (h1.free R.cl).1]
  exact h1

/-! ### The environment with the block -/

theorem _root_.TE.RecF.mono {E E' : Inj.Sig} (h : E.Le E') {B : Block} {n p : Nat} {C : LeanRules.Ctor} {γ : Tele} {f : Family} {is : List Term} (R : TE.RecF E B n C p γ f is) : TE.RecF E' B n C p γ f is :=
  ⟨R.lt, R.tele.mono h, R.args.mono h, fun A hA => (R.conv A hA).imp fun _ => (·.mono h)⟩

theorem _root_.TE.CtorF.mono {E E' : Inj.Sig} (h : E.Le E') {B : Block} {n : Nat} {f : Family} {C : LeanRules.Ctor} (Q : TE.CtorF E B n f C) : TE.CtorF E' B n f C :=
  ⟨Q.tele.mono h, Q.args.mono h, fun p a ha => (Q.lev p a ha).imp fun _ h1 => ⟨h1.1, h1.2.mono h⟩, fun p a γ j is ha hr => (Q.recur p a γ j is ha hr).imp fun _ h1 => ⟨h1.1, h1.2.mono h⟩⟩

theorem le_types {M : Nat} {B : Block} : (TE.E₁ (TE.sg H M V) B).Le (TE.sg H M (.induct B :: V)) :=
  ⟨fun _ h => (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))) fun h => List.mem_append_right _ h,
    fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, rfl, Nat.le_refl _⟩

variable {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree}

namespace Met
variable (Q : Met Φ H V c r S F Ms Gs)
include Q

theorem steps : TE.Steps H (.induct (blockOf Φ r S F) :: V) := .cons Q.kept.steps Q.kept.typed Q.declJ Q.names

theorem typed : TE.TypedEnv H (.induct (blockOf Φ r S F) :: V) := Q.kept.typed.cons Q.declJ Q.names

theorem ready' : TE.Ready (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (Inj.TyIn H (.induct (blockOf Φ r S F) :: V)) := Inj.ready Q.steps Q.typed

theorem sits : Sits V (TE.sg H (H c + 2) V) (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (Inj.TyIn H (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) := by
  obtain ⟨_, h3⟩ := Q.types_ready
  exact {
    le := TE.le_cons
    ready := Q.ready'
    params := (params_tel Q.run).mono TE.le_cons
    fam := fun f hf => (TE.fam_ty Q.blockJ h3.good hf).mono le_types
    ctor := fun j f hf C hC => (TE.ctorF Q.blockJ h3.good hf hC).mono le_types
    con := fun B₁ hB g hg => ⟨_, .inl ⟨B₁, hB, g, hg, rfl⟩, rfl⟩ }

theorem stood : Stood (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) where
  const d hd := by
    obtain ⟨l, h⟩ := Q.typed.const d (List.mem_append_left _ hd)
    refine ⟨l, ?_⟩
    have h : J (TE.sg H (H d.name + 2) (.induct (blockOf Φ r S F) :: V)) _ _ _ _ _ := h
    rwa [Q.height hd] at h
  rhs q hq := by
    have hq := List.mem_append_left (blockOf Φ r S F).etaEqns (List.mem_append_left (blockOf Φ r S F).projEqns hq)
    have h := Q.typed.eqn q (List.mem_append_left _ hq)
    rw [Q.level.eqn hq, Q.key] at h
    obtain ⟨A, _, -, -, h1⟩ := h.typed (Q.typed.at _).closed
    exact ⟨A, h1⟩

theorem cnt {n : Nat} {e T : Term} (h : J (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) n ([]) e e T) : Cnt (.induct (blockOf Φ r S F) :: V) n e :=
  (_root_.Main.refs h).1

theorem member {m : Soulgem.Const} (hm : m ∈ r.members) : ConstOf (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) m :=
  members_read Q.built Q.decl Q.new Q.run Q.rules Q.sits Q.stood (unfolds Q.steps Q.typed) Q.cnt hm

theorem recursor {R : Soulgem.Recursor} (hR : R ∈ r.recs) : ∃ j f, RecOf Φ (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) R j f :=
  rec_reads Q.built Q.decl Q.new Q.run Q.rules Q.sits (unfolds Q.steps Q.typed) Q.cnt Q.stood hR

theorem rule {R : Soulgem.Recursor} (hR : R ∈ r.recs) {u : Soulgem.Rule} (hu : u ∈ R.rules) :
    ∃ q j f C e, RuleOf (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) R u q j f C e :=
  have ⟨_, _, h⟩ := Q.recursor hR; h.rule hu

end Met

namespace Met
variable (Q : Met Φ H V c r S F Ms Gs)
include Q

/-! ### The record and the block -/

theorem type_atoms {m : Soulgem.Const} (hm : m ∈ r.members) : m.type.atoms = ∅ := Q.run.facts.closed m hm

theorem rhs_atoms {R : Soulgem.Recursor} (hR : R ∈ r.recs) {u : Soulgem.Rule} (hu : u ∈ R.rules) : u.rhs.atoms = ∅ :=
  Q.proper.atoms _ (Φ.mem_of_decl Q.decl) _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨R, hR, List.mem_map_of_mem hu⟩))

/-- The constant of the block with the name of a member is the one that reads it. -/
theorem const_of {m : Soulgem.Const} (hm : m ∈ r.members) {k : LeanRules.Const} (hk : k ∈ (Decl.induct (blockOf Φ r S F)).consts) (e : k.name = m.name) :
    k.univs = m.params.length ∧ SameIn (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) m.params m.type k.type := by
  obtain ⟨d, hd, e1, e2, h⟩ := Q.member hm
  obtain rfl := TE.name_inj' Q.names (List.mem_append_left _ hd) (List.mem_append_left _ hk) (e1.trans e.symm)
  exact ⟨e2, h⟩

theorem member_of {k : LeanRules.Const} (hk : k ∈ (Decl.induct (blockOf Φ r S F)).consts) : ∃ m ∈ r.members, m.name = k.name ∧ Φ.typeOf k.name = some (m.params, m.type) := by
  have h1 : k.name ∈ r.names := block_names Q.rules ▸ List.mem_map_of_mem hk
  have h2 : r.members.map (·.name) = r.names := by
    simp only [RawBlock.members, RawBlock.names, List.map_append, List.map_map]
    rw [← Q.run.recNames]; rfl
  rw [← h2] at h1
  obtain ⟨m, hm, e⟩ := List.mem_map.1 h1
  cases h3 : r.members.find? fun x => decide (x.name = k.name) with
  | none => exact absurd (List.find?_eq_none.1 h3 m hm) (by simpa using e)
  | some m' =>
    refine ⟨m', List.mem_of_find?_eq_some h3, by simpa using List.find?_some h3, ?_⟩
    simp only [Table.typeOf, Q.const_home hk, Q.decl, h3, Option.map_some]

theorem blockReads : BlockReads Φ.version.legacy H (.induct (blockOf Φ r S F) :: V) r (blockOf Φ r S F) where
  nparams := Q.body.nparams
  type t ht := by
    obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
    refine ⟨famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s), List.mem_of_getElem? (i := s) (by simp [blockOf, ownFams, hs]), by simp [famOf, DSkel.typeAt, DSkel.record, hs], ?_⟩
    have h := flags_read Q.seen hs (Q.beside.version t ht)
    exact ⟨h.1, h.2, kLike_zero Q.rules hs⟩
  ctor q hq := by
    have hq' := hq
    rw [Q.run.grouped] at hq'
    obtain ⟨t, ht, hq'⟩ := List.mem_flatMap.1 hq'
    obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq'
    have h2 : S.ctorsAt Φ r (0, s) = r.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, hs]
    refine ⟨famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s), List.mem_of_getElem? (i := s) (by simp [blockOf, ownFams, hs]), ?_, ?_⟩
    · have := (List.mem_filter.1 hq').2
      grind [famOf, DSkel.typeAt, DSkel.record]
    · have hk := classes_own (Φ := Φ) (S := S) (List.getElem?_eq_some_iff.1 hs).1
      obtain ⟨Cs, h3, h4⟩ := Q.run.flat.nctors s (0, s) hk
      have h5 : i < Cs.length := by rw [h4, h2]; exact (List.getElem?_eq_some_iff.1 hi).1
      obtain ⟨G, hG⟩ : ∃ G, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G := ⟨_, by simp only [DGroup.ctor, h3, Option.bind_some]; exact List.getElem?_eq_getElem h5⟩
      refine ⟨ctorOf r F s i q G, List.mem_of_getElem? (i := i) (by simp [famOf, h2, hi, hG]), rfl, ?_⟩
      simp only [ctorOf, List.length_mapIdx]
      exact (Q.run.flat.ctors s (0, s) i q G hk (h2 ▸ hi) hG).1
  rule R hR u hu := by
    obtain ⟨q, j, f, C, e, h⟩ := Q.rule hR hu
    exact ⟨q, j, f, C, e, h.ctor, h.eqn, h.name, h.cname, h.univs, h.arity, h.nindices, h.nfields, h.rhs.reads Q.ready' (by rw [Q.key]) (Q.rhs_atoms hR hu)⟩

omit Q in
theorem fixed (Q : Met Φ H V c r S F Ms Gs) {n : Name} {x : RawBlock} (e : c = n) (h : Φ.decl n = Φ.fixed n) (h' : Φ.fixed n = some (.block x)) : r = x := by
  subst e; have := (Q.decl.symm.trans h).trans h'; cases this; rfl

/-- **The block of the rules stands for the block of the file.** -/
theorem stands (hu : ∀ a ∈ (RawDecl.block r).consts Φ, a ≠ c → Rules.Under Φ H V c a) : Stands Φ H (.induct (blockOf Φ r S F) :: V) (.induct (blockOf Φ r S F)) c (.block r) where
  ne := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (nonempty_ok Q.rules)
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf))⟩
  home _ := Q.const_home
  const k hk := by
    obtain ⟨m, hm, e, h⟩ := Q.member_of hk
    obtain ⟨h1, h2⟩ := Q.const_of hm hk e.symm
    exact ⟨m.params, m.type, h, h1, h2.reads Q.ready' (by rw [Q.height hk]) (Q.type_atoms hm)⟩
  whole a ha h := by
    obtain ⟨⟨ps, A⟩, h⟩ := Option.isSome_iff_exists.1 h
    simp only [Table.typeOf, ha, Q.decl, Option.map_eq_some_iff] at h
    obtain ⟨m, h, -⟩ := h
    obtain ⟨d, hd, e, -⟩ := Q.member (List.mem_of_find?_eq_some h)
    exact ⟨d, hd, e.trans (by simpa using List.find?_some h)⟩
  uses := stands_uses Q.kept.file.height Q.home (fun _ => Q.const_home) hu
  defs := nofun
  block := fun b e => by cases e; exact ⟨_, rfl, Q.blockReads⟩
  records := fun b e => by cases e; exact ⟨Q.run.levels, Q.run.records.record 0⟩
  quot := by rintro ⟨⟩
  axioms := nofun
  standard := fun a B hB e h => by
    rcases mem_standard.1 hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨default, congrArg _ (fixed_eq (p := Φ.levelOf `Eq) Q.rules Q.body (Q.fixed e h (by simp [Table.fixed, fixedRecord])))⟩
    · exact (fixed_iff Q.rules Q.body Q.seen (Q.fixed e h (by simp [Table.fixed, fixedRecord]))).imp fun _ => congrArg _
    · exact (fixed_nonempty (q := Φ.levelOf `Nonempty) Q.rules Q.body Q.built Q.ok (Q.fixed e h (by simp [Table.fixed, fixedRecord]))).imp fun _ => congrArg _

end Met

end Soulgem.Conn
