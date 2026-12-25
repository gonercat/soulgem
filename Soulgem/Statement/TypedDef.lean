module

public import Soulgem.Theory.Gate.Gate
public import Soulgem.Theory.Blocks.Closed
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Statement.Claim
public import Soulgem.Theory.Blocks.Unnest

@[expose] public section

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

/-- `term c`: the closed term of the constant `c`, and its number of level parameters. `projects c`: `c` is a type that allows projections. -/
structure Scope (ζ : Sigs) where
  term : Name → Option (Σ k, Expr ζ k 0)
  projects : Name → Bool
  block : Name → Option RawBlock

def level (ps : List Name) : RawLevel → Option (Level ℓ)
  | .zero => some .zero
  | .succ a => (level ps a).map .succ
  | .max a b => (level ps a).bind fun x => (level ps b).map (.max x)
  | .imax a b => (level ps a).bind fun x => (level ps b).map (.imax x)
  | .param u => if h : ps.idxOf u < ℓ then some (.param ⟨ps.idxOf u, h⟩) else none

def readWith (C : Scope ζ) (ps : List Name) (lit : Literal → Option (Expr ζ ℓ 0)) :
    {n : Nat} → List (Expr ζ ℓ n) → Tree → Option (Expr ζ ℓ n)
  | _, _, .atom .. => none
  | _, bv, .bvar i => bv[i]?
  | _, _, .sort l => (level ps l).map .sort
  | _, _, .const c ls => (C.term c).bind fun x => (ls.mapM (level ps)).bind fun us =>
      (atLevels us x).map (·.wkClosed)
  | _, _, .lit l => (lit l).map (·.wkClosed)
  | _, bv, .app f a => (readWith C ps lit bv f).bind fun f' => (readWith C ps lit bv a).map (.app f')
  | _, bv, .lam A b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit (upBv bv) b).map (.lam A')
  | _, bv, .pi A b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit (upBv bv) b).map (.forallE A')
  | _, bv, .letE A v b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit bv v).bind fun v' =>
      (readWith C ps lit (upBv bv) b).map (.letE A' v')
  | _, bv, .proj S i e => if C.projects S then (readWith C ps lit bv e).map (.proj i) else none

def read (C : Scope ζ) (ps : List Name) (bv : List (Expr ζ ℓ n)) (t : Tree) : Option (Expr ζ ℓ n) :=
  if ps.Nodup ∧ ps.length = ℓ then
    readWith C ps (fun l => readWith C ps (fun _ => none) [] (expand l)) bv t
  else none
where
  expand : Literal → Tree
    | .nat n => natTree n
    | .bytes b => Tree.bytesTree b
    | .str s => Tree.strTree s.toList

def recName (b : RawBlock) (k : ι.Cls) : Option Name :=
  (recNames (b.types.map (·.name)) b.nnested)[(ι.classPos k).val]?

inductive Stands (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Name → (Σ k, Expr ζ k 0) → Prop
  | type {s : Fin ι.nsorts} {t} : b.types[s.val]? = some t → Stands E η b t.name ⟨_, η.formerTerm E s⟩
  | ctor {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {t k} : b.types[s.val]? = some t →
      (b.ctorsOf t.name)[c.val]? = some k → Stands E η b k.name ⟨_, η.ctorTerm E s c⟩
  | recr {k : ι.Cls} {R x} : R ∈ b.recs → recName b k = some R.name → recLevels ι R.params.length = some x →
      Stands E η b R.name ⟨_, η.recTerm E x.1 x.2 k⟩

open Classical in
noncomputable def blockScope (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Scope ζ where
  term c := if h : ∃ x, Stands E η b c x then some (Classical.choose h) else none
  projects S := b.types.any fun t => t.name == S && t.flags.projects
  block S := if S ∈ b.typeNames then some b else none

def Scope.snoc {sig : Sig} (C : Scope ζ) (D : Scope (ζ.snoc sig)) : Scope (ζ.snoc sig) where
  term c := D.term c <|> (C.term c).map fun x => ⟨x.1, x.2.map (.step .refl)⟩
  projects c := D.projects c || C.projects c
  block c := D.block c <|> C.block c

section
variable (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ)

section
variable (E : Env ζ) (C : Scope ζ) (b : RawBlock) (I : Inductive ζ ι)

structure ReadsType (s : Fin ι.nsorts) (t : IndType) : Prop where
  nindices : t.nindices = ι.nindices s
  nctors : (b.ctorsOf t.name).length = ι.nctors s
  flags : FlagsOK E I b t s
  type : ∃ f r A, t.type.cut ι.nparams = some (f, r) ∧ read C t.params (paramVars ι.nparams 0) r = some A ∧
    SameType (Defeq E) I.params A ((I.indices s).pi (.sort I.level))
  spelled : ∀ g l, ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l) →
    read C t.params (paramVars ι.nparams 0) g = some ((I.indices s).pi .prop) ∧ level t.params l = some I.level

/-- Constructor `c` of type `s` is the constructor `k` of the type `t`: the same terms, own types as the variables of the block. -/
structure ReadsCtor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (t : IndType) (k : Ctor) : Prop where
  nfields : k.nfields = ι.nfields s c
  result : ∃ g as, k.type.cut (ι.nparams + ι.nfields s c) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)
  type : ∃ f r, ∃ Θ : Ctx ζ ι.nlevels 0 ι.nparams, k.type.cut ι.nparams = some (f, r) ∧
    read C k.params [] f = some (Θ.pi .prop) ∧
    read C k.params (paramVars ι.nparams ι.nsorts ++ List.ofFn fun i : Fin ι.nsorts => .var (i.natAdd ι.nparams))
      (ownVars (b.types.map (·.name)) k.params ι.nparams ι.nparams r) =
      some ((I.types.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (I.types.target s c)))

end

section
variable (E : Env ζ) (C : Scope ζ) (η : Head ζ (.inductive ι)) (k : ι.Cls) (R : Recursor)
  (ls : Fin ι.nlevels → Level R.params.length) (u : Level R.params.length)

def ReadsRule (c : Fin ((ι.sigOf k.1).nctors k.2)) (r : Rule) : Prop :=
  ∃ rhs T : Expr ζ R.params.length 0,
    r.nfields = (ι.sigOf k.1).nfields k.2 c ∧ C.term r.ctor = some ⟨_, (η.grp E k.1).ctorTerm E k.2 c⟩ ∧
    read C R.params [] r.rhs = some rhs ∧ E[.nil] ⊢ rhs ≡ η.ruleTerm E ls u k.1 k.2 c : T

/-- The type of the major premise is spelled as a constant at parameters and indices, and these parameters are those
of class `k` before the indices are bound. An index variable in them counts as `False`. -/
def ReadsMajor : Prop :=
  ∃ f T us as js B, R.type.cut (ι.nbefore + ι.ar k) = some (f, .pi (Tree.apps (.const T us) (as ++ js)) B) ∧
    js.length = ι.ar k ∧ ∃ a : IndArgs ζ R.params.length ι.nbefore (ι.sigOf k.1),
      us.mapM (level R.params) = some (List.ofFn a.levels) ∧
      as.mapM (read C R.params (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι)) =
        some (List.ofFn a.params) ∧
      ArgsEq (Defeq E) E (η.elimCtx E ls u) a ((η.elim ls u).args.grp E k.1)

structure ReadsRec : Prop where
  nparams : R.nparams = ι.nparams
  nmotives : R.nmotives = ι.nmotives
  nminors : R.nminors = ι.nminors
  nindices : R.nindices = ι.ar k
  levels : recLevels ι R.params.length = some (ls, u)
  major : ReadsMajor Defeq E C η k R ls u
  isK : R.k = true → (E.get η).block.level = .zero ∧ ι.nmotives = 1 ∧ (ι.sigOf k.1).nctors k.2 = 1 ∧ ∀ c, (ι.sigOf k.1).nfields k.2 c = 0
  count : R.rules.length = (ι.sigOf k.1).nctors k.2 ∨ R.rules = [] ∧ R.params.length = ι.nlevels
  rules : ∀ (i : Nat) r, R.rules[i]? = some r → ∃ h, ReadsRule Defeq E C η k R ls u ⟨i, h⟩ r

end

end

def leanIff (v : Version) : RawBlock :=
  let prop : Tree := .sort .zero
  let b := Tree.bvar
  let arrow (i j : Nat) : Tree := .pi (b i) (b j)
  let iff (i j : Nat) : Tree := .app (.app (.const `Iff []) (b i)) (b j)
  let motive : Tree := .pi (iff 1 0) (.sort (.param `u))
  let minor : Tree := .pi (arrow 2 2) (.pi (arrow 2 4)
    (.app (b 2) (.app (.app (.app (.app (.const `Iff.intro []) (b 4)) (b 3)) (b 1)) (b 0))))
  ⟨[⟨⟨`Iff, [], .pi prop (.pi prop prop)⟩, 2, 0, [`Iff], [`Iff.intro], 0, false, false,
      match v with | .v310 => .v310 false | .v320 => .v320 false false true true true⟩],
   [⟨⟨`Iff.intro, [], .pi prop (.pi prop (.pi (arrow 1 1) (.pi (arrow 1 3) (iff 3 2))))⟩, `Iff, 0, 2, 2, false⟩],
   [⟨⟨`Iff.rec, [`u], .pi prop (.pi prop (.pi motive (.pi minor (.pi (iff 3 2) (.app (b 2) (b 0))))))⟩, [`Iff],
      2, 0, 1, 1, [⟨`Iff.intro, 2, .lam prop (.lam prop (.lam motive (.lam minor (.lam (arrow 3 3) (.lam (arrow 3 5)
        (.app (.app (b 2) (b 1)) (b 0)))))))⟩], false, false⟩]⟩

/-- The record `b` states the block `I` over `E`. `E'` and `C'` are the environment and the scope with the block. -/
structure ReadsBlock (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ) (v : Version) (E : Env ζ) (C : Scope ζ) (b : RawBlock) (x : Σ ι, Inductive ζ ι) : Prop where
  wf : BlockWF (Defeq E) E x.2
  levels : b.params.length = x.1.nlevels
  nparams : b.nparams = x.1.nparams
  ntypes : b.types.length = x.1.nsorts
  nested : b.types.length + b.nnested = x.1.nmotives
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  params : ∀ t, b.types[0]? = some t → ∃ f r, t.type.cut x.1.nparams = some (f, r) ∧
    read C t.params [] f = some (x.2.params.pi .prop)
  types : ∀ (s : Fin x.1.nsorts) t, b.types[s.val]? = some t → ReadsType Defeq E C b x.2 s t ∧
    ∀ (c : Fin (x.1.nctors s)) k, (b.ctorsOf t.name)[c.val]? = some k → ReadsCtor C b x.2 s c t k
  containers : ContainersFixed E x.2
  unnested : Unnested (Defeq E) E (read C b.params) b C.block x.2
  typed : let E' := E.snoc (.inductive x.2)
    let C' := C.snoc (blockScope E' .here b)
    (∀ m ∈ b.members, ∃ t A, C'.term m.name = some ⟨m.params.length, t⟩ ∧ read C' m.params [] m.type = some A ∧
      E'[.nil] ⊢ t : A) ∧
    ∀ R ∈ b.recs, ∃ k ls u, recName b k = some R.name ∧ ReadsRec Defeq E' C' .here k R ls u
  eqName : x.1 = Eq.sig → `Eq ∈ b.names → b.types.head?.map (·.name) = some `Eq
  /-- The fields of Lean's `Iff` are stated as not recursive. -/
  iff : b = leanIff v → ∀ g s c f, x.2.forms g s c f = .const

def quotUnit : Decl := .quot ⟨`Quot, [], .const `Eq []⟩ .type

def declares : Decl → List Name
  | .inductive ts cs rs => RawBlock.names ⟨ts, cs, rs⟩
  | .quot .. => quotNames
  | d => d.names

/-- `u` is what the theory is given of the declaration `d`. `RawBlock.filled` and `ReadsBlock` fix the fields of a block, but for those that
`ReadsBlock.determined` leaves out, such as `isReflexive`. The flags `hasProjections`, `hasEta`, `isK` and `hasLargeElim` are given: each may
be false where Lean allows true. One of the four quotient records may stand for all. Of a plain constant, `all` and the hints are not read. -/
inductive Given (v : Version) : Decl → Decl → Prop
  | axiom {c u} : Given v (.axiom c u) (.axiom c u)
  | def {c x h s l} : Given v (.def c x h s l) (.def c x h s l)
  | opaque {c x u l} : Given v (.opaque c x u l) (.opaque c x u l)
  | thm {c x l} : Given v (.thm c x l) (.thm c x l)
  | quot {c k} : fixedQuot v (c, k) → Given v (.quot c k) quotUnit
  | block {ts cs rs ts' cs' rs'} : ts' ≠ [] → (∀ t ∈ ts, t.flags.version = v) →
      RawBlock.Agrees ⟨ts', cs', rs'⟩ → ts'.Perm ts → cs'.Perm cs → rs'.Perm rs →
      Given v (.inductive ts cs rs) (.inductive ts' cs' rs')

/-- `us` is what the theory is given of the safe declarations of the file. No name is declared twice. -/
structure Units (f : File) (v : Version) (us : List Decl) : Prop where
  version : f.version = some v
  once : (f.decls.flatMap Decl.names).Nodup ∧ (us.flatMap declares).Nodup
  all : ∀ d ∈ f.decls, d.isSafe → d.names ≠ [] → ∃ u ∈ us, Given v d u
  only : ∀ u ∈ us, ∃ d ∈ f.decls, d.isSafe ∧ Given v d u

section
variable (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ)

inductive EntryOK (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop
  | axiom {k u} {A : Expr ζ k 0} : E[.nil] ⊢ A : .sort u → EntryOK E (.axiom A)
  | opaque {k X} {A : Expr ζ k 0} : E[.nil] ⊢ X : A → EntryOK E (.opaque A)
  | def {k X} {A : Expr ζ k 0} : E[.nil] ⊢ X : A → EntryOK E (.def A X)
  | quot {η : Head ζ (.inductive Eq.sig)} {old} : (E.get η).block = Eq.block → EntryOK E (.quot η old)
  | inductive {κ : IndSig} {I : Inductive ζ κ} : BlockWF (Defeq E) E I → EntryOK E (.inductive I)

def oneScope (c : Const) (kind : ConstKind) : Scope (ζ.snoc (.const kind c.params.length)) where
  term a := if a = c.name then some ⟨_, .const .here .param⟩ else none
  projects _ := false
  block _ := none

/-- If several blocks state one record, `Classical.choose` picks the same one each time. -/
inductive Adds (v : Version) (E : Env ζ) (C : Scope ζ) : Decl → {sig : Sig} → Entry ζ sig → Scope (ζ.snoc sig) → Prop
  | axiom {c u A} : read C c.params [] c.type = some A → Adds v E C (.axiom c u) (.axiom A) (oneScope c _)
  | def {c x h s l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X →
      Adds v E C (.def c x h s l) (.def A X) (oneScope c _)
  | opaque {c x u l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X → E[.nil] ⊢ X : A →
      Adds v E C (.opaque c x u l) (.opaque A) (oneScope c _)
  | thm {c x l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X → E[.nil] ⊢ X : A →
      E[.nil] ⊢ A : .prop → Adds v E C (.thm c x l) (.opaque A) (oneScope c _)
  | quot {c k} {η : Head ζ (.inductive Eq.sig)} : C.term `Eq = some ⟨_, η.formerTerm E 0⟩ →
      Adds v E C (.quot c k) (.quot η v.legacy) ⟨quotTerm (E.snoc (.quot η v.legacy)) .here, fun _ => false, fun _ => none⟩
  | block {ts cs rs} (h : ∃ x, ReadsBlock Defeq v E C ⟨ts, cs, rs⟩ x) :
      Adds v E C (.inductive ts cs rs) (.inductive (Classical.choose h).2)
        (blockScope (E.snoc (.inductive (Classical.choose h).2)) .here ⟨ts, cs, rs⟩)

inductive Built (v : Version) : {ζ : Sigs} → Env ζ → Scope ζ → List Decl → Prop
  | nil : Built v .nil ⟨fun _ => none, fun _ => false, fun _ => none⟩ []
  | snoc {ζ : Sigs} {E : Env ζ} {C : Scope ζ} {us d sig} {e : Entry ζ sig} {D} :
      Built v E C us → d ∉ us → Adds Defeq v E C d e D → EntryOK Defeq E e → Built v (E.snoc e) (C.snoc D) (d :: us)

end

def Closed (S : List Decl) : Prop := ∀ u ∈ S, ∀ a ∈ u.uses, ∃ w ∈ S, a ∈ declares w

/-- The safe declarations use only safe declarations, and those of each closed set make up an environment of the type
theory in some order, each theorem and opaque constant with its proof. -/
def TypedOver (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ) (f : File) : Prop :=
  ∃ v us, Units f v us ∧ Closed us ∧ ∀ S ⊆ us, Closed S →
    ∃ (ζ : Sigs) (E : Env ζ) (C : Scope ζ) (ds : List Decl), Built Defeq v E C ds ∧ ∀ u, u ∈ ds ↔ u ∈ S

end Soulgem.Short
