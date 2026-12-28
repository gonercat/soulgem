module

public import Soulgem.Rules.Connect.ReadsOk

/-! **The stored recursors are those of the block of the rules.** -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0 Respell RecLevels)
open Inj (J)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

/-- The names of the levels of a recursor. All recursors of a block have equally many. -/
theorem rec_levels {B : Block} (hB : B.univs = r.params.length) (hl : B.largeElim = largeOf r) (hp : ∀ R ∈ r.recs, ∀ R' ∈ r.recs, R.params.length = R'.params.length) {Q : Soulgem.Recursor} (hQ : Q ∈ r.recs)
    (hn : Q.params.Nodup) {ls : List RawLevel} {u : RawLevel} (h : recRaw r.params.length Q.params = some (ls, u)) : RecLevels B r.params.length Q.params ls u := by
  refine ⟨hB, hn, h, ?_⟩
  rw [hl, largeOf, List.any_eq_true]
  exact ⟨fun ⟨R, hR, h1⟩ => (hp Q hQ R hR).trans (by simpa using h1), fun h1 => ⟨Q, hQ, by simpa using h1⟩⟩

/-- The term `t` equals the stored tree `s` in the signature `X`. -/
def SameIn (X : Inj.Sig) (ps : List Name) (s : Tree) (t : Term) : Prop := Eqv X ps.length ([]) t (tm ps s)

/-- The rule `u` of the recursor `Q` is the equation of a constructor of `B`. -/
structure RuleOf (X : Inj.Sig) (B : Block) (Q : Soulgem.Recursor) (u : Soulgem.Rule) (q j : Nat) (f : Family) (C : LeanRules.Ctor) (e : Eqn) : Prop where
  ctor : B.allCtors[q]? = some (j, f, C)
  eqn : B.iotaEqns[q]? = some e
  name : B.recName j = Q.name
  cname : C.name = u.ctor
  univs : Q.params.length = B.recUnivs
  arity : Q.nparams + Q.nmotives + Q.nminors = B.recPrefix.length
  nindices : Q.nindices = f.indices.length
  nfields : u.nfields = C.fields.length
  rhs : SameIn X Q.params u.rhs e.rhs

/-- The stored constant `m` is one of `B`. -/
def ConstOf (X : Inj.Sig) (B : Block) (m : Soulgem.Const) : Prop :=
  ∃ d ∈ (Decl.induct B).consts, d.name = m.name ∧ d.univs = m.params.length ∧ SameIn X m.params m.type d.type

/-- The type of the major premise of `Q` is spelled as a constant at parameters and indices, and these parameters are those of the family `f`, up to
annotations. -/
def MajorOf (Φ : Table) (B : Block) (Q : Soulgem.Recursor) (f : Family) : Prop :=
  ∃ g us as js C ws ts ls ps, Q.type.cut (Q.nparams + Q.nmotives + Q.nminors + Q.nindices) = some (g, .pi (Tree.apps (.const f.name us) (as ++ js)) C) ∧ js.length = Q.nindices ∧
    B.motiveFirst ((f.at B f.name).shift (B.fams.length + B.minors.length) 0) = apps (.const f.name ls) ps ∧
    ws.map (lv Q.params) = ls ∧ ts.map (tm Q.params) = ps.map (·.shift f.indices.length 0) ∧
    Soulgem.Sim (Annot Φ) (.const f.name ws) (.const f.name us) ∧ Pts (Soulgem.Sim (Annot Φ)) ts as ∧ (Tree.apps (.const f.name us) as).levelsIn Q.params

/-- `Q` is the recursor of the family `f`, which has the place `j`. -/
structure RecOf (Φ : Table) (X : Inj.Sig) (B : Block) (Q : Soulgem.Recursor) (j : Nat) (f : Family) : Prop where
  fam : B.fams[j]? = some f
  name : B.recName j = Q.name
  univs : Q.params.length = B.recUnivs
  nums : Q.nparams = B.params.length ∧ Q.nmotives = B.fams.length ∧ Q.nminors = B.allCtors.length ∧ Q.nindices = f.indices.length
  isK : Q.k = true → B.fams.length = 1 ∧ B.KLike f
  count : Q.rules.length = f.ctors.length ∨ Q.rules = ([]) ∧ Q.params.length = B.univs
  type : ∃ d, B.recConsts[j]? = some d ∧ d.name = Q.name ∧ d.univs = Q.params.length ∧ SameIn X Q.params Q.type d.type
  major : MajorOf Φ B Q f
  rules : ∀ (i : Nat) u, Q.rules[i]? = some u → ∃ q C e, f.ctors[i]? = some C ∧ RuleOf X B Q u q j f C e

theorem RecOf.const {X : Inj.Sig} {B : Block} {Q : Soulgem.Recursor} {j : Nat} {f : Family} (h : RecOf Φ X B Q j f) : ConstOf X B Q.toConst := by
  obtain ⟨d, h1, h2⟩ := h.type
  exact ⟨d, List.mem_append_right _ (List.mem_of_getElem? h1), h2⟩

theorem RecOf.rule {X : Inj.Sig} {B : Block} {Q : Soulgem.Recursor} {j : Nat} {f : Family} (h : RecOf Φ X B Q j f) {u : Soulgem.Rule} (hu : u ∈ Q.rules) :
    ∃ q j f C e, RuleOf X B Q u q j f C e := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
  obtain ⟨q, C, e, -, h⟩ := h.rules i u hi
  exact ⟨q, j, f, C, e, h⟩

/-! ### The major premise -/

theorem atEnd_cut {m : Nat} {r : Tree → Tree} {t' : Tree} : ∀ {k : Nat} {t g : Tree}, (t.atEnd .pi k r).cut (k + m) = some (g, t') → ∃ x g', (r x).cut m = some (g', t')
  | 0, t, g, h => ⟨t, g, by rwa [Nat.zero_add] at h⟩
  | k + 1, t, g, h => by
    rw [Nat.add_right_comm] at h
    cases t with
    | pi A b =>
      simp only [Tree.atEnd, Tree.cut, Option.map_eq_some_iff] at h
      obtain ⟨⟨g₀, t₀⟩, h1, h2⟩ := h
      cases h2
      exact atEnd_cut h1
    | _ => cases h

theorem foldr_cut' {m : Nat} {r t' : Tree} : ∀ {ds : List Tree} {g : Tree} {n : Nat}, (ds.foldr .pi r).cut n = some (g, t') → n = ds.length + m → ∃ g', r.cut m = some (g', t')
  | [], g, _, h, e => ⟨g, by rwa [e, List.length_nil, Nat.zero_add] at h⟩
  | d :: ds, g, _, h, e => by
    rw [e, List.length_cons, Nat.add_right_comm] at h
    simp only [List.foldr_cons, Tree.cut, Option.map_eq_some_iff] at h
    obtain ⟨⟨g₀, t₀⟩, h1, h2⟩ := h
    cases h2
    exact foldr_cut' h1 rfl

/-- What stands after the indices in the type of a generated recursor. -/
theorem recType_cut {S : DSkel} {b : RawBlock} {ls : List RawLevel} {u : RawLevel} {k : Nat × Nat} {g t' : Tree} {n : Nat} (hn : n = S.np + (S.classes Φ b).length + (S.minors Φ b).length + (S.typeAt Φ b k).nindices)
    (h : (S.recType Φ b ls u k).cut n = some (g, t')) :
    ∃ us as js C, t' = .pi (Tree.apps (.const (S.typeAt Φ b k).name us) (as ++ js)) C ∧ js.length = (S.typeAt Φ b k).nindices := by
  subst hn
  rw [DSkel.recType, DSkel.before, Nat.add_assoc, Nat.add_assoc] at h
  obtain ⟨_, _, h⟩ := atEnd_cut h
  obtain ⟨_, h⟩ := foldr_cut' h (by rw [List.length_map, List.length_zipIdx])
  obtain ⟨_, h⟩ := foldr_cut' h (by rw [List.length_map, List.length_zipIdx])
  obtain ⟨_, _, h⟩ := atEnd_cut (m := 0) h
  cases h
  exact ⟨_, _, _, _, rfl, by simp [varsAt]⟩

theorem sim_cut {A : Name → Nat → Prop} : ∀ {n : Nat} {t u g t' : Tree}, Soulgem.Sim A t u → t.cut n = some (g, t') → ∃ g' u', u.cut n = some (g', u') ∧ Soulgem.Sim A t' u'
  | 0, t, u, _, _, h, e => by cases e; exact ⟨_, u, rfl, h⟩
  | n + 1, .pi a b, u, g, t', h, e => by
    obtain ⟨a', b', rfl, h1⟩ : ∃ a' b', u = .pi a' b' ∧ Soulgem.Sim A b b' := by
      cases h with
      | refl => exact ⟨_, _, rfl, .refl _⟩
      | pi _ h => exact ⟨_, _, rfl, h⟩
    simp only [Tree.cut, Option.map_eq_some_iff] at e
    obtain ⟨⟨g₀, t₀⟩, e1, e2⟩ := e
    cases e2
    obtain ⟨g', u', h2, h3⟩ := sim_cut h1 e1
    exact ⟨_, u', by simp only [Tree.cut, h2, Option.map_some]; rfl, h3⟩

theorem cut_levels {ps : List Name} : ∀ {n : Nat} {t g t' : Tree}, t.cut n = some (g, t') → t.levelsIn ps → t'.levelsIn ps
  | 0, t, _, _, e, h => by cases e; exact h
  | n + 1, .pi a b, g, t', e, h => by
    simp only [Tree.cut, Option.map_eq_some_iff] at e
    obtain ⟨⟨g₀, t₀⟩, e1, e2⟩ := e
    cases e2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h
    exact cut_levels e1 h.2

theorem tree_apps_append {bs : List Tree} : ∀ {as : List Tree} {f : Tree}, f.apps (as ++ bs) = (f.apps as).apps bs
  | [], _ => rfl
  | a :: as, f => tree_apps_append (as := as) (f := .app f a)

theorem sim_app {A : Name → Nat → Prop} {n : Name} (hA : ∀ m, ¬ A n m) {f a u : Tree} (hf : f.headName = some n) (h : Soulgem.Sim A (.app f a) u) :
    ∃ g b, u = .app g b ∧ Soulgem.Sim A f g ∧ Soulgem.Sim A a b := by
  cases h with
  | refl => exact ⟨_, _, rfl, .refl _, .refl _⟩
  | app h h' => exact ⟨_, _, rfl, h, h'⟩
  | ann1 h => cases hf; exact (hA _ h).elim
  | ann2 h => cases hf; exact (hA _ h).elim

theorem head_apps {n : Name} : ∀ {as : List Tree} {f : Tree}, f.headName = some n → (f.apps as).headName = some n
  | [], _, h => h
  | a :: as, f, h => head_apps (as := as) (f := .app f a) h

/-- Terms up to annotations have the same arguments of a constant that is none. -/
theorem sim_args {A : Name → Nat → Prop} {n : Name} (hA : ∀ m, ¬ A n m) {us : List RawLevel} {as : List Tree} : ∀ {u : Tree}, Soulgem.Sim A (Tree.apps (.const n us) as) u →
    ∃ us' as', u = Tree.apps (.const n us') as' ∧ Soulgem.Sim A (.const n us) (.const n us') ∧ Pts (Soulgem.Sim A) as as' := by
  induction as using List.reverseRecOn with
  | nil =>
    intro u h
    obtain ⟨us', rfl⟩ : ∃ us', u = .const n us' := by
      cases h with
      | refl => exact ⟨us, rfl⟩
      | const => exact ⟨_, rfl⟩
    exact ⟨us', [], rfl, h, rfl, nofun⟩
  | append_singleton as a ih =>
    intro u h
    rw [tree_apps_append] at h
    obtain ⟨g, b, rfl, h', h2⟩ := sim_app hA (head_apps rfl) h
    obtain ⟨us', as', rfl, h3, h4, h5⟩ := ih h'
    refine ⟨us', as' ++ [b], by rw [tree_apps_append]; rfl, h3, by simp [h4], fun i x y hx hy => ?_⟩
    rcases Nat.lt_trichotomy i as.length with hi | rfl | hi
    · rw [List.getElem?_append_left hi] at hx; rw [List.getElem?_append_left (h4 ▸ hi)] at hy; exact h5 i x y hx hy
    · rw [List.getElem?_concat_length] at hx; rw [h4, List.getElem?_concat_length] at hy; cases hx; cases hy; exact h2
    · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx

theorem at_form (B : Block) (f : Family) (n : Name) (m k : Nat) : ∃ ls Ds, B.motiveFirst ((f.at B n).shift m k) = apps (.const n ls) Ds := by
  rw [TE.mL_first]
  unfold Family.at
  split <;> (rw [shift_apps, Inj.instL_apps]; exact ⟨_, _, rfl⟩)

/-- A type that keeps the one of the rules has the major premise of the rules. -/
theorem major_of {B B' : Block} {f f' : Family} {j : Nat} (hf : B'.fams[j]? = some f') (hn : f'.name = f.name) (ha : ∀ c, f'.at B' c = f.at B c) (hL : ∀ t, B'.motiveFirst t = B.motiveFirst t)
    (h1 : B'.fams.length = B.fams.length) (h2 : B'.minors.length = B.minors.length) (h3 : f'.indices.length = f.indices.length) {Q : Soulgem.Recursor}
    (nums : Q.nparams = B'.params.length ∧ Q.nmotives = B'.fams.length ∧ Q.nminors = B'.minors.length ∧ Q.nindices = f'.indices.length) (hA : ∀ m, ¬ Annot Φ f.name m)
    {t : Tree} (shape : ∀ {g t' : Tree}, t.cut (Q.nparams + Q.nmotives + Q.nminors + Q.nindices) = some (g, t') →
      ∃ us as js C, t' = .pi (Tree.apps (.const f.name us) (as ++ js)) C ∧ js.length = f'.indices.length)
    {d : LeanRules.Const} (hd : B'.recConsts[j]? = some d) (ht : tm Q.params t = d.type) (hs : Soulgem.Sim (Annot Φ) t Q.type) (hl : Q.type.levelsIn Q.params) : MajorOf Φ B Q f := by
  rw [TE.recConst_get hf, Option.some.injEq] at hd
  have e0 : d.type = B'.motiveFirst (pis (B'.recPrefix ++ Tele.shift f'.indices (B'.fams.length + B'.minors.length) 0) (.pi (apps ((f'.at B' f'.name).shift (B'.fams.length + B'.minors.length + f'.indices.length) 0) (vars f'.indices.length 0))
      (apps (var (1 + f'.indices.length + B'.minors.length + (B'.fams.length - 1 - j))) (vars (f'.indices.length + 1) 0)))) := by
    have h4 : B'.recConsts[j]? = some d := by rw [TE.recConst_get hf, hd]
    simp only [Block.recConsts, List.getElem?_mapIdx, hf, Option.map_some, Option.some.injEq] at h4
    rw [← h4]; dsimp only; rw [pis_append]; rfl
  have hp {Δ : Tele} {X : Term} : (pis Δ X).instL (TE.mL B') = pis (Δ.map (·.instL (TE.mL B'))) (X.instL (TE.mL B')) := by
    induction Δ with
    | nil => rfl
    | cons A Δ ih => exact congrArg _ ih
  obtain ⟨ls, Ds, e1⟩ := at_form B f f.name (B.fams.length + B.minors.length) 0
  have e3 : B.motiveFirst ((f.at B f.name).shift (B.fams.length + B.minors.length + f.indices.length) 0) = apps (.const f.name ls) (Ds.map (·.shift f.indices.length 0)) := by
    rw [← Inj.shift_shift (k := 0) (c := 0) (Nat.le_refl _) (Nat.zero_le _), TE.mL_first, instL_shift, ← TE.mL_first, e1, shift_apps]; rfl
  have e2 : B'.motiveFirst ((f'.at B' f'.name).shift (B'.fams.length + B'.minors.length + f'.indices.length) 0) = apps (.const f.name ls) (Ds.map (·.shift f.indices.length 0)) := by rw [hL, ha, hn, h1, h2, h3, e3]
  rw [TE.mL_first] at e2
  rw [e0, TE.mL_first, hp, Term.instL, Inj.instL_apps, e2, ← apps_append] at ht
  obtain ⟨t', h5, ⟨g₀, h7⟩, -⟩ := Port.tm_atEnd ht
  have hlen : ((B'.recPrefix ++ Tele.shift f'.indices (B'.fams.length + B'.minors.length) 0).map (·.instL (TE.mL B'))).length = Q.nparams + Q.nmotives + Q.nminors + Q.nindices := by
    rw [nums.1, nums.2.1, nums.2.2.1, nums.2.2.2]; simp [Block.recPrefix, Block.motives, Tele.shift, Nat.add_assoc]
  rw [hlen] at h7
  obtain ⟨us, ts, js, b, rfl, hj⟩ := shape h7
  injection h5 with h9 _
  rw [tm_apps] at h9
  obtain ⟨-, h10, h11⟩ := term_apps h9
  rw [List.map_append] at h11
  obtain ⟨h11, -⟩ := List.append_inj' h11 (by simp [vars, hj])
  obtain ⟨g', u', h7, h8⟩ := sim_cut hs h7
  obtain ⟨M', b', rfl, h12⟩ : ∃ M' b', u' = .pi M' b' ∧ Soulgem.Sim (Annot Φ) (Tree.apps (.const f.name us) (ts ++ js)) M' := by
    cases h8 with
    | refl => exact ⟨_, _, rfl, .refl _⟩
    | pi h _ => exact ⟨_, _, rfl, h⟩
  obtain ⟨us', zs, rfl, h13, h14, h15⟩ := sim_args hA h12
  have h17 := cut_levels h7 hl
  simp only [Tree.levelsIn, Bool.and_eq_true] at h17
  rw [← List.take_append_drop ts.length zs] at h7 h17
  rw [tree_apps_append] at h17
  have h18 : ts.length ≤ zs.length := by rw [← h14, List.length_append]; omega
  refine ⟨g', us', _, _, b', us, ts, ls, Ds, h7, by rw [List.length_drop, ← h14, List.length_append, hj, nums.2.2.2]; omega, e1, h10, h11, h13,
    ⟨by rw [List.length_take]; omega, fun i x y hx hy => ?_⟩, (Tree.levelsIn_args h17.1).1⟩
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  rw [List.getElem?_take_of_lt hi] at hy
  exact h15 i x y (by rw [List.getElem?_append_left hi]; exact hx) hy

/-- The constants and the rules of `B` are typed in `X`. -/
structure Stood (X : Inj.Sig) (B : Block) : Prop where
  const : ∀ d ∈ (Decl.induct B).consts, ∃ l, J X d.univs ([]) d.type d.type (.sort l)
  rhs : ∀ q ∈ B.iotaEqns, ∃ A, J X q.univs ([]) q.rhs q.rhs A

section
variable {X X' : Inj.Sig} {Con : Inj.TyD → Prop} (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (within Φ X) D c r S F Ms Gs) (H' : Delivered (rules Φ E) D c r S F Ms Gs)
  (Z : Sits E X X' Con (blockOf Φ r S F)) (U : Unfolds (.induct (blockOf Φ r S F) :: E) X')
  (cnt : ∀ {n : Nat} {e T : Term}, J X' n ([]) e e T → Cnt (.induct (blockOf Φ r S F) :: E) n e) (W : Stood X' (blockOf Φ r S F))
include T hd hc H H' Z U cnt W

theorem ctorsAt_names {k : Nat × Nat} (hk : k ∈ S.classes Φ r) : ((S.ctorsAt Φ r k).map (·.name)).Nodup := by
  have key {b : RawBlock} {a : Name} (h : Φ.decl a = some (.block b)) {n : Name} : ((b.ctorsOf n).map (·.name)).Nodup :=
    ((List.nodup_append.1 (List.nodup_append.1 (Φ.names_nodup h)).1).2.1).sublist (List.filter_sublist.map _)
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hk
  obtain ⟨g, s⟩ := k
  have h1 := (DSkel.class_pos hp).1
  cases g with
  | zero => exact key hd
  | succ g =>
    have hJ := List.getElem?_eq_getElem (l := S.insts) (i := g) h1
    obtain ⟨b', h2, -⟩ := (H'.facts.groups.insts g _ hJ).2.1.block
    have : S.record Φ r (g + 1) = b' := by simp [DSkel.record, hJ, recordOf, h2]
    simp only [DSkel.ctorsAt, this]
    exact key h2

theorem rec_reads {Q : Soulgem.Recursor} (hQ : Q ∈ r.recs) : ∃ j f, RecOf Φ X' (blockOf Φ r S F) Q j f := by
  have R := Z.ready
  have N := block_near H H' T Z
  have Fi := fits H' T
  obtain ⟨k, ls, u, h1, h2, h3, -, h4, hA, h5, h6, h7, h8⟩ := H.recs.conds Q hQ
  have hm : Q.toConst ∈ r.members := List.mem_append_right _ (List.mem_map_of_mem hQ)
  obtain ⟨hn, hlt⟩ := H.levels _ hm
  have L : RecLevels (recB Φ r S F) r.params.length Q.params ls u := rec_levels rfl rfl H.recs.params hQ hn h3
  have hu : Q.params.length = (blockOf Φ r S F).recUnivs := by
    obtain ⟨_, -, -, -, -, h⟩ := L.spec
    exact h
  have Hd : Port.Heads r (recB Φ r S F) := by
    refine ⟨?_, ?_⟩
    · rw [N.names, own_names H']; rfl
    · have := nested_length H'
      rw [show (recB Φ r S F).nested.length = (blockOf Φ r S F).nested.length by simp [recB]]
      exact this.symm
  have hrn : ∀ (j : Nat) k, (S.classes Φ r)[j]? = some k → S.recNameAt Φ r k = (recB Φ r S F).recName j := fun j k h => Port.recName_same Fi Hd h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
  have hjl : j < (blockOf Φ r S F).fams.length := by rw [fams_length H', H.flat.count]; exact (List.getElem?_eq_some_iff.1 hj).1
  have hf := List.getElem?_eq_getElem hjl
  have hf' : (recB Φ r S F).fams[j]? = some (famB Φ r S (blockOf Φ r S F).fams[j] k) := by
    rw [recB_fams, hf, Option.map_some, List.getD_eq_getElem?_getD, hj, Option.getD_some]
  have Fc := Fi.classes j k _ hj hf'
  have Fn := N.fams.2 j _ _ hf hf'
  have nm := (h2.trans (hrn j k hj)).trans (recName_near N j)
  have eF : ∀ X, (recB Φ r S F).motiveFirst X = (blockOf Φ r S F).motiveFirst X := fun _ => rfl
  have hnm : Q.nminors = (recB Φ r S F).allCtors.length := by
    obtain ⟨l, e1, e2, -⟩ := Port.minors_eq Fi
    rw [h4.2.2.1, e1, e2]; simp
  have hlt' : j < (blockOf Φ r S F).recConsts.length := by simpa [Block.recConsts] using hjl
  have hc₁ := List.getElem?_eq_getElem hlt'
  have hlt₂ : j < (recB Φ r S F).recConsts.length := by simpa [Block.recConsts, recB_length] using hjl
  have hc₂ := List.getElem?_eq_getElem hlt₂
  have hnf := (ctors_near N).1
  have hng := Fc.nindices.trans Fn.indices.1.symm
  have hct : (S.ctorsAt Φ r k).length = (blockOf Φ r S F).fams[j].ctors.length := Fc.nctors.trans Fn.ctors.1.symm
  refine ⟨j, _, hf, nm.symm, hu, ⟨h4.1.trans Fi.np, h4.2.1.trans (Fi.nclasses.trans recB_length), hnm.trans hnf.symm, h4.2.2.2.trans hng⟩, fun hk => ?_, hct ▸ h7, ⟨_, hc₁, ?_⟩, ?_, ?_⟩
  · obtain ⟨k1, k2, q, k3, k4⟩ := h6 hk
    refine ⟨recB_length.symm.trans (Fi.nclasses.symm.trans k2), ?_, ?_⟩
    · rw [show (S.open_ (b := r)).level = S.level from RawLevel.subst_self _ _] at k1
      exact (lv_zero (level_in T.books H')).1 k1
    · rw [k3] at hct
      obtain ⟨C, k5⟩ := List.length_eq_one_iff.1 hct.symm
      refine ⟨C, k5, ?_⟩
      have k6 : (famB Φ r S (blockOf Φ r S F).fams[j] k).ctors.length = 1 := by rw [← Fc.nctors, k3]; rfl
      have k7 := List.getElem?_eq_getElem (l := (famB Φ r S (blockOf Φ r S F).fams[j] k).ctors) (i := 0) (by omega)
      have k8 := (Fc.ctors 0 q _ (by rw [k3]; rfl) k7).nfields
      have k9 := (Fn.ctors.2 0 C _ (by rw [k5]; rfl) k7).types.1
      simp only [Block.types, List.length_mapIdx] at k9
      exact List.eq_nil_of_length_eq_zero (by omega)
  rotate_left
  · have hT := Port.recType_same Fi L hj hc₂
    rw [Fc.name.trans Fn.name] at hA
    refine major_of hf' Fn.name Fn.at_ eF recB_length ?_ Fn.indices.1.symm ⟨h4.1.trans Fi.np, h4.2.1.trans Fi.nclasses, ?_, h4.2.2.2.trans Fc.nindices⟩ hA (fun h => ?_) hc₂ hT h5 hlt
    · simp [Block.minors, hnf]
    · simp [Block.minors, hnm]
    · obtain ⟨us, ts, js, C, h, hjs⟩ := recType_cut (by rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]) h
      rw [Fc.name.trans Fn.name] at h
      exact ⟨us, ts, js, C, h, hjs.trans Fc.nindices⟩
  · intro i q' hi
    obtain ⟨q, g1, g2, g3, g4, g5⟩ := h8 i q' hi
    have hlt : i < (famB Φ r S (blockOf Φ r S F).fams[j] k).ctors.length := Fc.nctors ▸ (List.getElem?_eq_some_iff.1 g1).1
    have g6 := List.getElem?_eq_getElem hlt
    have g7 := Fc.ctors i q _ g1 g6
    obtain ⟨a, x, g8, g9⟩ := Port.rule_at Fi hj hf' g6
    obtain ⟨k', c', g10, -, -, -, g11, g12⟩ := Port.ruleTerm_same Fi L hrn g8
    cases g9.symm.trans g10
    obtain ⟨g13, g14⟩ := List.getElem?_zip_eq_some.1 g8
    have g15 : a < (blockOf Φ r S F).allCtors.length := by rw [(ctors_near N).1]; exact (List.getElem?_eq_some_iff.1 g13).1
    have g16 := List.getElem?_eq_getElem g15
    obtain ⟨m1, m2, m3, m4, m5⟩ := (ctors_near N).2 a _ _ g16 g13
    obtain ⟨i₀, m3, m6⟩ := m3
    generalize (blockOf Φ r S F).allCtors[a] = y at *
    obtain ⟨j', f₁, C₁⟩ := y
    cases (show j = j' from m1)
    simp only at m2 m3 m4 m5
    obtain rfl : (blockOf Φ r S F).fams[j] = f₁ := Option.some.inj (hf.symm.trans m2)
    obtain ⟨x₁, g17⟩ : ∃ x₁, (blockOf Φ r S F).iotaEqns[a]? = some x₁ := by rw [Block.iotaEqns, List.getElem?_mapIdx, g16]; exact ⟨_, rfl⟩
    have g19 : x₁.univs = (blockOf Φ r S F).recUnivs ∧ x₁.rhs = (blockOf Φ r S F).motiveFirst (ruleRhs (blockOf Φ r S F) a C₁) := by
      rw [Block.iotaEqns, List.getElem?_mapIdx, g16] at g17
      cases g17; exact ⟨rfl, rfl⟩
    have g20 : x.rhs = (blockOf Φ r S F).motiveFirst (ruleRhs (recB Φ r S F) a (famB Φ r S (blockOf Φ r S F).fams[j] k).ctors[i]) := by
      rw [Block.iotaEqns, List.getElem?_mapIdx, g13] at g14
      cases g14; rfl
    obtain ⟨_, ht⟩ := W.rhs x₁ (List.mem_of_getElem? g17)
    rw [g19.1, g19.2] at ht
    have e := first_eq R (rule_near N R.cl (q := a) m5) ht
    rw [← g20, ← g12, ← hu] at e
    rw [← hu, ← g19.2] at ht
    rw [← g19.2] at e
    obtain rfl : i₀ = i := by
      have hm := (List.getElem?_eq_some_iff.1 m6).1
      have hm' : i₀ < (S.ctorsAt Φ r k).length := Fc.nctors ▸ hm
      have hn₀ := (Fc.ctors i₀ _ _ (List.getElem?_eq_getElem hm') m6).name
      have hi' := (List.getElem?_eq_some_iff.1 g1).1
      refine (List.getElem_inj (xs := (S.ctorsAt Φ r k).map (·.name)) (h₀ := by simpa using hm') (h₁ := by simpa using hi') (ctorsAt_names T hd hc H H' Z U cnt W h1)).1 ?_
      simp only [List.getElem_map]
      rw [hn₀, ← g7.name, ← (List.getElem?_eq_some_iff.1 g1).2]
    refine ⟨a, _, x₁, m3, ⟨g16, g17, nm.symm, (g2.trans (g7.name.trans m5.name)).symm, hu, ?_, h4.2.2.2.trans (Fc.nindices.trans Fn.indices.1.symm), g3.trans (g7.nfields.trans ?_),
      agree_gen T hd hc H' R U cnt ht e g5 g4⟩⟩
    · rw [h4.1.trans Fi.np, h4.2.1.trans (Fi.nclasses.trans recB_length), hnm, ← (ctors_near N).1]
      simp [Block.recPrefix, Block.motives, Block.minors, recB, Nat.add_assoc]
    · have := m5.types.1
      simpa [Block.types] using this.symm
  · have hu₁ : (blockOf Φ r S F).recConsts[j].univs = Q.params.length := by rw [hu]; simp [Block.recConsts]
    obtain ⟨_, ht⟩ := W.const _ (List.mem_append_right _ (List.getElem_mem hlt'))
    rw [hu₁] at ht
    refine ⟨by rw [nm]; simp [Block.recConsts], hu₁, ?_⟩
    refine agree_gen T hd hc H' R U cnt ht ?_ h5 hlt
    rw [Port.recType_same Fi L hj hc₂, hu]
    rw [hu] at ht
    have near := recType_near N R.cl hf hf'
    simp only [Block.recConsts, List.getElem_mapIdx] at ht ⊢
    have := first_eq R near ht
    refine (congrArg (Eqv _ _ _ _) ?_).mp this
    rw [eF]
    have : (recB Φ r S F).fams[j]'(by rw [recB_length]; exact hjl) = famB Φ r S (blockOf Φ r S F).fams[j] k := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hf')
    rw [this]

end

end Soulgem.Conn
