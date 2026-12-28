module

public import Soulgem.Judge.Laws

/-! Terms without their first binders. -/

@[expose] public section

/-! What the declarations of a file give the program: the types of constants, and the reductions of definitions, recursors,
projections and quotients. -/

namespace Soulgem

variable {Φ : Table}

def Tree.strip : Nat → Tree → Option Tree
  | 0, t => some t
  | n + 1, .pi _ b => b.strip n
  | _ + 1, _ => none

def Tree.cut : Nat → Tree → Option (Tree × Tree)
  | 0, t => some (.sort .zero, t)
  | k + 1, .pi A b => (b.cut k).map fun x => (.pi A x.1, x.2)
  | _ + 1, _ => none

/-- `t` without the parameters of the block `b`. -/
def RawBlock.rest (b : RawBlock) (t : Tree) : Tree := ((t.cut b.nparams).map Prod.snd).getD (.sort .zero)

/-- The `k` variables from the `a`th on, of `D`. -/
def varsAt (D a k : Nat) : List Tree := (List.range k).map fun i => .bvar (D - 1 - (a + i))

/-- After the parameters, the types of a record have no other open variables, and each constructor ends in its type. -/
structure RecordOK (r : RawBlock) : Prop where
  type : ∀ t ∈ r.types, (r.rest t.type).atoms = ∅ ∧ ∀ i, (r.rest t.type).reads i → i < r.nparams
  ctor : ∀ t ∈ r.types, ∀ q ∈ r.ctorsOf t.name, (r.rest q.type).atoms = ∅ ∧ (∀ i, (r.rest q.type).reads i → i < r.nparams) ∧
    q.params.length = r.params.length ∧ q.params.Nodup ∧ ∃ f as, as.length = t.nindices ∧ (r.rest q.type).cut q.nfields =
      some (f, (Tree.const t.name (q.params.map .param)).apps (varsAt (r.nparams + q.nfields) 0 r.nparams ++ as))

def IndType.flag (f : Bool → Bool → Bool → Bool) (t : IndType) : Prop :=
  match t.flags with
  | .v310 _ => False
  | .v320 _ k p e _ => f k p e

def IndType.Ends (b : RawBlock) (t : IndType) (l : RawLevel) : Prop :=
  ∃ g, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l)

def IndType.Small (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p _ => p) ∨ (b.ctorsOf t.name).length = 1 ∧ t.nindices = 0 ∧
    ((∃ l, t.Ends b l ∧ ¬ LevelEq l .zero) ∨ ∃ R ∈ b.recs, R.params.length = t.params.length + 1)

def IndType.HasEta (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p e => p && e) ∨ (∃ r, t.flags = .v310 r) ∧ t.isRec = false ∧ t.Small b

def IndType.KLike (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun k _ _ => k) ∨ ∃ l, t.Ends b l ∧ LevelEq l .zero

structure IsCtor (Φ : Table) (S : Name) (b : RawBlock) (t : IndType) (k : Ctor) : Prop where
  decl : Φ.decl (Φ.home S) = some (.block b)
  type : t ∈ b.types
  name : t.name = S
  ctor : k ∈ b.ctors
  induct : k.induct = S

theorem ctor_home {S : Name} {b : RawBlock} {t : IndType} {k : Ctor} (h : IsCtor Φ S b t k) : Φ.home k.name = Φ.home S :=
  Φ.home_of_declares h.decl (c := k.name) (by
    change _ ∈ b.names
    simp only [RawBlock.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨k, h.ctor, rfl⟩))

namespace R

def projs (S : Name) (e : Tree) (i : Nat) : List Tree := (List.range i).map fun j => .proj S j e

structure ProjLaw (B : Judge Φ) (S k : Name) (np : Nat) (big : Prop) : Prop where
  ctor : ∀ (w : World B) us ps e, ps.length = np → w.Sat e → w.HasType e ((Tree.const S us).apps ps) →
    w.IsElem ((Tree.const k us).apps ps)
  field : ∀ (w : World B) us ps e i D C, ps.length = np → w.Sat e → w.HasType e ((Tree.const S us).apps ps) →
    w.HasType ((Tree.const k us).apps (ps ++ projs S e i)) (.pi D C) →
    big ∨ w.IsElem (.proj S i e) ∨ w.HasType D (.sort .zero) → w.HasType (.proj S i e) D
  supp : ∀ us, Supp B (.const S us) (.const k us)

end R

def IndType.Big (b : RawBlock) (t : IndType) : Prop :=
  (t.flag fun _ p _ => p) ∨ ∃ f l, t.type.cut b.nparams = some (f, .sort l) ∧ ¬ LevelEq l .zero

structure OneCtor (Φ : Table) (S : Name) (b : RawBlock) (t : IndType) (k : Ctor) : Prop extends IsCtor Φ S b t k where
  one : (b.ctorsOf S).length = 1

def litCtor : Literal → Name × Nat
  | .nat 0 => (`Nat.zero, 0)
  | .nat (_ + 1) => (`Nat.succ, 1)
  | .bytes _ => (`ByteArray.mk, 1)
  | .str _ => (`String.ofList, 1)

theorem expand_ctor (Φ : Table) (l : Literal) :
    ∃ ts, Φ.expand l = (Tree.const (litCtor l).1 ([])).apps ts ∧ ts.length = (litCtor l).2 := by
  rcases l with (_ | n) | s | bs
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨[_], rfl, rfl⟩
  · exact ⟨[_], rfl, rfl⟩
  · exact ⟨[_], rfl, rfl⟩

def StructRow (Φ : Table) (S k : Name) (np : Nat) (big : Prop) : Prop :=
  ∃ b t c, OneCtor Φ S b t c ∧ t.flags.projects ∧ c.name = k ∧ b.nparams = np ∧ (big → t.Big b)

def LitRow (Φ : Table) (p : Literal → Prop) (T : Name) : Prop :=
  ∀ l, p l → ∃ A, Φ.typeOf (litCtor l).1 = some (([]), A) ∧ A.strip (litCtor l).2 = some (.const T ([]))

structure Judge.Facts (B : Judge Φ) : Prop where
  const : ConstLaw B
  lit : LitExpand B
  decl : ∀ (w : World B) c, B.Declared w.at_ c → (Φ.decl c).isSome
  uses : ∀ (w : World B) c d, B.Declared w.at_ c → Φ.decl c = some d → w.Declares (d.consts Φ)
  declared : ∀ (w : World B) (t : Tree), t.atoms = ∅ → w.IsTyped t → w.Declares (t.consts Φ)
  levels : ∀ (w : World B) c ps A ls, Φ.typeOf c = some (ps, A) → w.Good (.const c ls) → ls.length = ps.length
  delta : ∀ c ps A v ls, Φ.decl c = some (.def ps A v) → ls.length = ps.length → Red B (.const c ls) (v.instL ps ls)
  proj : ∀ S b k i us ps fs (h : i < fs.length), Φ.decl (Φ.home S) = some (.block b) →
    (∃ c ∈ b.ctors, c.name = k ∧ c.induct = S) → ps.length = b.nparams →
    Red B (.proj S i (.apps (.const k us) (ps ++ fs))) fs[i]
  iota : ∀ r k R u ls us before is ps fs, Φ.rule r k = some (R, u) → ls.length = R.params.length →
    before.length = R.nparams + R.nmotives + R.nminors → is.length = R.nindices → fs.length = u.nfields →
    Red B (.apps (.const r ls) (before ++ is ++ [.apps (.const k us) (ps ++ fs)])) ((u.rhs.instL R.params ls).apps (before ++ fs))
  kLike : ∀ {S b t k}, IsCtor Φ S b t k → t.KLike b → ∀ (w : World B) {ls : List RawLevel} {as : List Tree},
    w.Sat (.apps (.const S ls) as) → w.IsType (.apps (.const S ls) as) →
    w.HasType (.apps (.const S ls) as) (.sort .zero) ∧ w.IsElem (.apps (.const k.name ls) (as.take b.nparams))
  eta : ∀ {S b t k}, IsCtor Φ S b t k → t.HasEta b → ∀ (w : World B) {ls : List RawLevel} {ps : List Tree} {e : Tree},
    w.Sat (.apps (.const S ls) ps) → w.HasType e (.apps (.const S ls) ps) →
    w.DefEq e (.apps (.const k.name ls) (ps ++ (List.range k.nfields).map fun i => .proj S i e))
  struct : ∀ {S b t k}, IsCtor Φ S b t k → t.HasEta b → ∀ (w : World B) {ls : List RawLevel} {as : List Tree},
    w.Sat (.apps (.const S ls) as) → w.IsType (.apps (.const S ls) as) → w.Struct S k.nfields (w.tm (.apps (.const S ls) as))
  projTy : ∀ {S b t k}, OneCtor Φ S b t k → t.flags.projects → R.ProjLaw B S k.name b.nparams (t.Big b)
  quotLift : ∀ {q}, Φ.decl q = some .quot → ∀ ls ls' α r β f h α' r' a,
    Red B (.apps (.const `Quot.lift ls) [α, r, β, f, h, .apps (.const `Quot.mk ls') [α', r', a]]) (.app f a)
  quotInd : ∀ {q}, Φ.decl q = some .quot → ∀ ls ls' α r β f α' r' a,
    Red B (.apps (.const `Quot.ind ls) [α, r, β, f, .apps (.const `Quot.mk ls') [α', r', a]]) (.app f a)

end Soulgem
