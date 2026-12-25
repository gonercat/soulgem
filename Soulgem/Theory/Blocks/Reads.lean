module

public import Soulgem.Theory.Blocks.Mutual

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig}

inductive Part (ι : IndSig)
  | type (s : Fin ι.nsorts)
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr (k : ι.Cls)

def Part.name (b : RawBlock) : Part ι → Option Name
  | .type s => b.types[s.val]?.map (·.name)
  | .ctor s c => b.types[s.val]?.bind fun t => (b.ctorsOf t.name)[c.val]?.map (·.name)
  | .recr k => (recNames (b.types.map (·.name)) b.nnested)[(ι.classPos k).val]?

def recLevels (ι : IndSig) (nl : Nat) : Option ((Fin ι.nlevels → Level nl) × Level nl) :=
  if h : nl = ι.nlevels + 1 then some (fun i => .param ⟨i.val + 1, by omega⟩, .param ⟨0, by omega⟩)
  else if h : nl = ι.nlevels then some (fun i => .param (i.cast h.symm), .zero)
  else none

def Part.term (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Part ι → Option (Σ nl, Expr ζ nl 0)
  | .type s => some ⟨_, η.formerTerm E s⟩
  | .ctor s c => some ⟨_, η.ctorTerm E s c⟩
  | .recr k => (b.recs.find? fun R => (Part.recr k).name b = some R.name).bind fun R =>
      (recLevels ι R.params.length).map fun x => ⟨_, η.recTerm E x.1 x.2 k⟩

open Classical in
noncomputable def blockTerm (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) (c : Name) :
    Option (Σ nl, Expr ζ nl 0) :=
  if h : ∃ p : Part ι, p.name b = some c then (Classical.choose h).term E η b else none

variable (Φ : Table)

noncomputable def blockTerms : Blocks Φ := ⟨fun _ _ _ _ => none, fun E _ η b c => blockTerm E η b c⟩

def constTerm {Φ : Table} (B : Blocks Φ) (E : Env ζ) (pl : Place) (c : Name) : Option (Σ nl, Expr ζ nl 0) :=
  (pl (Φ.home c)).bind fun i => (ζ.lookup i).bind (headTerm B E c)

theorem Tree.cut_levelsIn {ps : List Name} : ∀ {k : Nat} {t g u : Tree}, t.cut k = some (g, u) → t.levelsIn ps → u.levelsIn ps
  | 0, t, g, u, h, hl => by cases h; exact hl
  | k + 1, t, g, u, h, hl => by
    cases t with
    | pi A b =>
      obtain ⟨⟨g', u'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      simp only [Tree.levelsIn, Bool.and_eq_true] at hl
      exact Tree.cut_levelsIn h1 hl.2
    | _ => cases h

def RawBlock.recursive (b : RawBlock) : Prop :=
  ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧ ∃ t ∈ b.types, t.name ∈ x.1.names

instance Option.decExistsSome {α : Type} {P : α → Prop} [DecidablePred P] : ∀ o : Option α, Decidable (∃ x, o = some x ∧ P x)
  | none => .isFalse nofun
  | some a => decidable_of_iff (P a) ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => Option.some.inj e ▸ h⟩

instance (b : RawBlock) : Decidable b.recursive := inferInstanceAs (Decidable (∃ k ∈ b.ctors, _))

structure Shape (b : RawBlock) (ι : IndSig) : Prop where
  levels : b.params.length = ι.nlevels
  nparams : b.nparams = ι.nparams
  types : b.types.length = ι.nsorts
  nested : b.types.length + b.nnested = ι.nmotives
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  ctors : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → t.nindices = ι.nindices s ∧
    (b.ctorsOf t.name).length = ι.nctors s ∧
    ∀ (c : Fin (ι.nctors s)) k, (b.ctorsOf t.name)[c.val]? = some k → k.nfields = ι.nfields s c ∧
      ∃ g as, k.type.cut (ι.nparams + ι.nfields s c) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)

def SmallFields {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts) : Prop :=
  ι.nctors s = 1 ∧ ι.nindices s = 0 ∧ ∀ c f, I.types.fieldLevel s c f ≤ I.level

/-- Lean 4.38 lets the recursors go into every sort: never a proposition, or the only type, without containers and with
no constructor, or with one if a flag allows it (`e`). -/
def DataElim {ι : IndSig} (I : Inductive ζ ι) (e : Bool) : Prop :=
  .one ≤ I.level ∨ ι.nsorts = 1 ∧ ι.ninsts = 0 ∧ ∀ s, ι.nctors s = 0 ∨ ι.nctors s = 1 ∧ e = true

def ProofFields {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) : Prop := ∀ g s c f, (I.group E g).fieldLevel s c f = .zero

theorem ProofFields.plain {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι} (h0 : ι.ninsts = 0) (h : ∀ s c f, I.types.fieldLevel s c f = .zero) :
    ProofFields E I
  | none => h
  | some g => absurd g.isLt (by omega)

/-- The flags of type `s` of the record `b` are the rights of the block. A file of format 3.1.0 has no flags, and every block has all rights. -/
def FlagsOK {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) (b : RawBlock) (t : IndType) (s : Fin ι.nsorts) : Prop :=
  match t.flags with
  | .v310 _ => (ι.eta s = true ↔ t.isRec = false ∧ SmallFields I s) ∧ (ι.proj s = true ↔ ι.nctors s = 1 ∧ ι.nindices s = 0) ∧ ι.elim = true
  | .v320 i k p e l => ι.eta s = e ∧ ι.proj s = p ∧ ι.elim = l ∧ (e = true → p = true ∧ b.types.length = 1 ∧ t.isRec = false) ∧
      (p = true → SmallFields I s) ∧
      (k = true → I.level = .zero ∧ ι.nctors s = 1 ∧ ∀ c, ι.nfields s c = 0) ∧
      (l = true → DataElim I (e || k)) ∧
      (if i then I.level = .zero ∧ p = false ∧ l = false else I.level = .zero → ProofFields E I)

def _root_.Metalean.IndSig.RightsOK (ι : IndSig) (b : RawBlock) : Prop :=
  ι.elim = b.isLarge.getD true ∧ ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → match t.flags with
    | .v310 _ => ι.proj s = true ↔ ι.nctors s = 1 ∧ ι.nindices s = 0
    | .v320 _ _ p _ _ => ι.proj s = p

def RuleOK (E : Env ζ) (pl : Place) (η : Head ζ (.inductive ι)) (k : ι.Cls)
    (c : Fin ((ι.sigOf k.1).nctors k.2)) (ps : List Name) (r : Rule) : Prop :=
  ∃ (x : (Fin ι.nlevels → Level ps.length) × Level ps.length)
    (rhs T : Expr ζ ps.length 0), recLevels ι ps.length = some x ∧ r.nfields = (ι.sigOf k.1).nfields k.2 c ∧
    constTerm (blockTerms Φ) E pl r.ctor = some ⟨_, (η.grp E k.1).ctorTerm E k.2 c⟩ ∧
    trClosed (blockTerms Φ) E pl ps r.rhs = some rhs ∧
    E[.nil] ⊢ rhs ≡ η.ruleTerm E x.1 x.2 k.1 k.2 c : T

def beforeVars {ℓ : Nat} (ι : IndSig) : List (Expr ζ ℓ ι.nbefore) :=
  List.ofFn fun i : Fin ι.nbefore => .var ⟨ι.nbefore - 1 - i.val, by omega⟩

def MajorOK (E : Env ζ) (pl : Place) (η : Head ζ (.inductive ι)) (k : ι.Cls) (R : Recursor) : Prop :=
  ∃ x, recLevels ι R.params.length = some x ∧ ∃ f T us as js C,
    R.type.cut (ι.nbefore + ι.ar k) = some (f, .pi (Tree.apps (.const T us) (as ++ js)) C) ∧ js.length = ι.ar k ∧
    ∃ a : IndArgs ζ R.params.length ι.nbefore (ι.sigOf k.1),
      us.map (·.eval (ownLevel R.params)) = List.ofFn a.levels ∧
      List.Forall₂ (fun t p => t.levelsIn R.params ∧ go (interp (blockTerms Φ) E pl (ownLevel R.params)) noVal
        (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι) t = some p) as (List.ofFn a.params) ∧
      IndArgsEq E (η.elimCtx E x.1 x.2) a ((η.elim x.1 x.2).args.grp E k.1)

structure RecOK (E : Env ζ) (pl : Place) (η : Head ζ (.inductive ι)) (k : ι.Cls) (R : Recursor) : Prop where
  nparams : R.nparams = ι.nparams
  nmotives : R.nmotives = ι.nmotives
  nminors : R.nminors = ι.nminors
  nindices : R.nindices = ι.ar k
  major : MajorOK Φ E pl η k R
  isK : R.k = true → (E.get η).block.level = .zero ∧ ι.nmotives = 1 ∧ (ι.sigOf k.1).nctors k.2 = 1 ∧ ∀ c, (ι.sigOf k.1).nfields k.2 c = 0
  count : R.rules.length = (ι.sigOf k.1).nctors k.2 ∨ R.rules = [] ∧ R.params.length = ι.nlevels
  ruleAt : ∀ (i : Nat) r, R.rules[i]? = some r → ∃ h, RuleOK Φ E pl η k ⟨i, h⟩ R.params r

theorem RecOK.rules {Φ : Table} {E : Env ζ} {pl : Place} {η : Head ζ (.inductive ι)} {k : ι.Cls} {R : Recursor} (h : RecOK Φ E pl η k R) :
    ∀ r ∈ R.rules, ∃ c, RuleOK Φ E pl η k c R.params r := fun r hr =>
  have ⟨i, hi⟩ := List.getElem?_of_mem hr
  have ⟨_, h1⟩ := h.ruleAt i r hi
  ⟨_, h1⟩

theorem Rules.nil {P : Nat → Rule → Prop} : ∀ i r, ([] : List Rule)[i]? = some r → P i r := fun i r h => by simp at h

theorem Rules.cons {P : Nat → Rule → Prop} {a : Rule} {l : List Rule} (h0 : P 0 a) (h : ∀ i r, l[i]? = some r → P (i + 1) r) :
    ∀ i r, (a :: l)[i]? = some r → P i r
  | 0, _, e => Option.some.inj e ▸ h0
  | i + 1, r, e => h i r e

structure ReadsAt (E : Env ζ) (pl : Place) (b : RawBlock) (η : Head ζ (.inductive ι)) : Prop where
  shape : Shape b ι
  flags : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → FlagsOK E (E.get η).block b t s
  typed : ∀ m ∈ b.members, ∃ t A', blockTerm E η b m.name = some ⟨m.params.length, t⟩ ∧
    trClosed (blockTerms Φ) E pl m.params m.type = some A' ∧ E[.nil] ⊢ t : A'
  recs : ∀ R ∈ b.recs, ∃ k, (Part.recr k).name b = some R.name ∧ RecOK Φ E pl η k R

def stdBlocks (v : Version) (ζ : Sigs) : List (RawBlock × Σ ι, Inductive ζ ι) :=
  [(eqRaw v, ⟨_, Eq.block⟩), (iffRaw v, ⟨_, Iff.block⟩), (nonemptyRaw v, ⟨_, Nonempty.block v.legacy⟩),
    (natRaw v, ⟨_, natBlock⟩), (falseRaw v, ⟨_, falseBlock⟩)]

def Tree.own (Ss ps : List Name) (np d : Nat) (t : Tree) : Tree :=
  match (List.range Ss.length).find? fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d) with
  | some i => .atom i (.sort .zero)
  | none => match t with
    | app f a => .app (f.own Ss ps np d) (a.own Ss ps np d)
    | lam A b => .lam (A.own Ss ps np d) (b.own Ss ps np (d + 1))
    | pi A b => .pi (A.own Ss ps np d) (b.own Ss ps np (d + 1))
    | letE A v b => .letE (A.own Ss ps np d) (v.own Ss ps np d) (b.own Ss ps np (d + 1))
    | proj S i e => .proj S i (e.own Ss ps np d)
    | t => t

section

variable {ℓ : Nat} (np ns : Nat)

def ownVal : Val ζ ℓ (np + ns) := fun x => if h : x.1 < ns then some (.var ⟨np + x.1, by omega⟩) else none

def levelAt (ps : List Name) (u : Name) : Level ℓ :=
  if h : ps.idxOf u < ℓ then .param ⟨ps.idxOf u, h⟩ else .zero

noncomputable def readAt {n : Nat} (E : Env ζ) (pl : Place) (ps : List Name) (val : Val ζ ℓ n)
    (bv : List (Expr ζ ℓ n)) (t : Tree) : Option (Expr ζ ℓ n) :=
  if t.levelsIn ps ∧ ps.Nodup ∧ ps.length = ℓ then go (interp (blockTerms Φ) E pl (levelAt ps)) val bv t else none

end

/-- The parameters and constructors are the terms of the record. Indices and level agree up to conversion. -/
structure Exact (E : Env ζ) (pl : Place) (b : RawBlock) (I : Inductive ζ ι) : Prop where
  params : ∀ t, b.types[0]? = some t → ∃ f r, t.type.cut ι.nparams = some (f, r) ∧
    readAt Φ E pl t.params noVal [] f = some (I.params.pi .prop)
  types : ∀ (s : Fin ι.nsorts) t, b.types[s.val]? = some t → ∃ f r A, t.type.cut ι.nparams = some (f, r) ∧
    readAt Φ E pl t.params noVal (paramVars ι.nparams 0) r = some A ∧
    E[I.params] ⊢ A ≡ (I.indices s).pi (.sort I.level) typ
  spelled : ∀ (s : Fin ι.nsorts) t g l, b.types[s.val]? = some t →
    ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l) →
    readAt Φ E pl t.params noVal (paramVars ι.nparams 0) g = some ((I.indices s).pi .prop) ∧
      l.eval (levelAt t.params) = I.level
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) t k, b.types[s.val]? = some t →
    (b.ctorsOf t.name)[c.val]? = some k → ∃ f r, ∃ Θ : Ctx ζ ι.nlevels 0 ι.nparams,
    k.type.cut ι.nparams = some (f, r) ∧
    readAt Φ E pl k.params noVal [] f = some (Θ.pi .prop) ∧
    readAt Φ E pl k.params (ownVal ι.nparams ι.nsorts) (paramVars ι.nparams ι.nsorts)
      (r.own (b.types.map (·.name)) k.params ι.nparams ι.nparams) =
      some ((I.types.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (I.types.target s c)))

def ContainersFixed (E : Env ζ) (I : Inductive ζ ι) : Prop :=
  ∀ (g : Fin ι.ninsts) s i, (((I.group E (some g)).indices s).proj i).Only fun v => v.val < ι.nparams ∨ ι.nparams + ι.nsorts ≤ v.val

def Table.recordAt (pl : Place) (a : Name) : Option RawBlock :=
  if (pl (Φ.home a)).isSome then
    match Φ.decl (Φ.home a) with
    | some (.block b) => if a ∈ b.typeNames then some b else none
    | _ => none
  else none

structure Reads (E : Env ζ) (pl : Place) (c : Name) (b : RawBlock) (x : Σ ι, Inductive ζ ι) : Prop where
  head : (b.types[0]?).map (·.name) = some c
  eqName : x.1 = Eq.sig → Φ.home `Eq = c → c = `Eq
  exact : Exact Φ E pl b x.2
  containers : ContainersFixed E x.2
  unnested : Unnested (typing E) E (readAt Φ E pl b.params noVal) b (Φ.recordAt pl) x.2
  at_ : ReadsAt Φ (E.snoc (.inductive x.2)) (Function.update pl c (some E.size)) b .here
  std : ∀ y ∈ stdBlocks Φ.version ζ, b = y.1 → x = y.2

open Classical in
noncomputable def theBlocks : Blocks Φ where
  entry E pl c b := if h : ∃ x, Reads Φ E pl c b x ∧ InductiveWF E x.2 then some (Classical.choose h) else none
  term E _ η b c := blockTerm E η b c

variable {Φ}

theorem theBlocks_entry {E : Env ζ} {pl c b x} (h : (theBlocks Φ).entry E pl c b = some x) :
    Reads Φ E pl c b x ∧ InductiveWF E x.2 := by
  simp only [theBlocks] at h
  split at h
  · next h' => cases h; exact Classical.choose_spec h'
  · cases h

theorem Part.name_mem {b : RawBlock} {p : Part ι} {c : Name} (h : p.name b = some c) : c ∈ b.names := by
  simp only [RawBlock.names, List.mem_append, List.mem_map]
  cases p with
  | type s =>
    obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact .inl (.inl ⟨t, List.mem_of_getElem? h1, h2⟩)
  | ctor s k =>
    obtain ⟨t, _, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', h2, h3⟩ := Option.map_eq_some_iff.mp h1
    exact .inl (.inr ⟨k', (List.mem_filter.mp (List.mem_of_getElem? h2)).1, h3⟩)
  | recr k => exact .inr (List.mem_of_getElem? h)

theorem nodup_get {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} {a : α} (hi : l[i]? = some a)
    (hj : l[j]? = some a) : i = j := by
  obtain ⟨hi, e1⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.mp hj
  exact h.getElem_inj.mp (e1.trans e2.symm)

theorem Part.name_inj {b : RawBlock} (hb : b.names.Nodup) {p q : Part ι} {c : Name} (hp : p.name b = some c)
    (hq : q.name b = some c) : p = q := by
  unfold RawBlock.names at hb
  obtain ⟨h12, h3, hd3⟩ := List.nodup_append.mp hb
  obtain ⟨h1, h2, hd2⟩ := List.nodup_append.mp h12
  have ctor {s k} (h : (Part.ctor (ι := ι) s k).name b = some c) : ∃ t k', b.types[s.val]? = some t ∧
      (b.ctorsOf t.name)[k.val]? = some k' ∧ k'.name = c ∧ k' ∈ b.ctors ∧ k'.induct = t.name := by
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', e3, e4⟩ := Option.map_eq_some_iff.mp e2
    have := List.mem_filter.mp (List.mem_of_getElem? e3)
    exact ⟨t, k', e1, e3, e4, this.1, by simpa using this.2⟩
  have type {s} (h : (Part.type (ι := ι) s).name b = some c) : (b.types.map (·.name))[s.val]? = some c := by
    rw [List.getElem?_map]; exact h
  cases p with
  | type s =>
    have e1 := type hp
    cases q with
    | type s' => rw [Fin.ext (nodup_get h1 e1 (type hq))]
    | ctor s' k =>
      obtain ⟨_, k', _, _, rfl, e2, _⟩ := ctor hq
      exact absurd rfl (hd2 _ (List.mem_of_getElem? e1) _ (List.mem_map.mpr ⟨k', e2, rfl⟩))
    | recr k =>
      exact absurd rfl (hd3 _ (List.mem_append_left _ (List.mem_of_getElem? e1)) _ (List.mem_of_getElem? hq))
  | ctor s k =>
    obtain ⟨t, k₁, a1, a2, rfl, a3, a4⟩ := ctor hp
    cases q with
    | type s' => exact absurd rfl (hd2 _ (List.mem_of_getElem? (type hq)) _ (List.mem_map.mpr ⟨k₁, a3, rfl⟩))
    | ctor s' k' =>
      obtain ⟨t', k₂, b1, b2, b3, b4, b5⟩ := ctor hq
      obtain rfl := List.inj_on_of_nodup_map h2 b4 a3 b3
      have ht : t.name = t'.name := a4.symm.trans b5
      obtain rfl : s = s' := Fin.ext (nodup_get h1 (a := t.name)
        (by rw [List.getElem?_map, a1]; rfl) (by rw [List.getElem?_map, b1, ht]; rfl))
      rw [a1] at b1; cases b1
      rw [Fin.ext (nodup_get ((List.Nodup.of_map _ h2).filter _) a2 b2)]
    | recr k' =>
      exact absurd rfl (hd3 _ (List.mem_append_right _ (List.mem_map.mpr ⟨k₁, a3, rfl⟩)) _ (List.mem_of_getElem? hq))
  | recr k =>
    cases q with
    | type s' =>
      exact absurd rfl (hd3 _ (List.mem_append_left _ (List.mem_of_getElem? (type hq))) _ (List.mem_of_getElem? hp))
    | ctor s' k' =>
      obtain ⟨_, k₂, _, _, rfl, e2, _⟩ := ctor hq
      exact absurd rfl (hd3 _ (List.mem_append_right _ (List.mem_map.mpr ⟨k₂, e2, rfl⟩)) _ (List.mem_of_getElem? hp))
    | recr k' =>
      have h := nodup_get h3 hp hq
      have h' := congrArg (fun i => ι.classes[i]?) h
      have e (k : ι.Cls) : ι.classes[(ι.classPos k).val]? = some k := by
        rw [List.getElem?_eq_getElem (ι.classPos k).isLt, ι.classes_classPos]
      simp only [e, Option.some.injEq] at h'
      rw [h']

theorem blockTerm_of {b : RawBlock} (hb : b.names.Nodup) {p : Part ι} {c : Name} (h : p.name b = some c)
    (E : Env ζ) (η : Head ζ (.inductive ι)) : blockTerm E η b c = p.term E η b := by
  have h' : ∃ p : Part ι, p.name b = some c := ⟨p, h⟩
  rw [blockTerm, dite_eq_left h', Part.name_inj hb (Classical.choose_spec h') h]

theorem blockTerm_part {E : Env ζ} {η : Head ζ (.inductive ι)} {b : RawBlock} {c : Name} {x}
    (h : blockTerm E η b c = some x) : ∃ p : Part ι, p.name b = some c ∧ p.term E η b = some x := by
  unfold blockTerm at h
  split at h
  · next h' => exact ⟨_, Classical.choose_spec h', h⟩
  · cases h

theorem Table.names_nodup {c : Name} {b : RawBlock} (h : Φ.decl c = some (.block b)) : b.names.Nodup :=
  (List.nodup_flatMap.mp Φ.nodup).1 _ (Φ.mem_of_decl h)

theorem Part.term_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    (η : Head ζ₁ (.inductive ι)) (b : RawBlock) (p : Part ι) :
    p.term E₂ (η.map pre.sigs) b = (p.term E₁ η b).map fun x => ⟨x.1, x.2.map pre.sigs⟩ := by
  cases p with
  | type s => simp [term, Head.formerTerm_map pre]
  | ctor s c => simp [term, Head.ctorTerm_map pre]
  | recr k => simp [term, Head.recTerm_map pre, Option.map_bind, Function.comp_def]

theorem blockTerm_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂)
    (η : Head ζ₁ (.inductive ι)) (b : RawBlock) (c : Name) :
    blockTerm E₂ (η.map pre.sigs) b c = (blockTerm E₁ η b c).map fun x => ⟨x.1, x.2.map pre.sigs⟩ := by
  unfold blockTerm
  split
  · exact Part.term_map pre η b _
  · rfl

end Soulgem
