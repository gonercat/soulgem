module

public import Soulgem.Statement.Format

@[expose] public section

namespace Soulgem

deriving instance DecidableEq for Literal, RawLevel, Tree, Const, Flags, IndType, Ctor, Rule, Recursor

def RawLevel.subst (ps : List Name) (ls : List RawLevel) : RawLevel → RawLevel
  | zero => zero
  | succ a => succ (a.subst ps ls)
  | max a b => max (a.subst ps ls) (b.subst ps ls)
  | imax a b => imax (a.subst ps ls) (b.subst ps ls)
  | param u => ls.getD (ps.idxOf u) (param u)

inductive Version
  | v310
  | v320
deriving DecidableEq

def Version.legacy (v : Version) : Bool := v == .v310

def Version.quotSort (v : Version) (u : RawLevel) : RawLevel :=
  if v.legacy then u else .max (.succ .zero) u

def Flags.version : Flags → Version | v310 _ => .v310 | v320 .. => .v320

def Flags.projects : Flags → Bool | v310 _ => true | v320 _ _ p _ _ => p

structure RawBlock where
  types : List IndType
  ctors : List Ctor
  recs : List Recursor
deriving DecidableEq

inductive RawDecl
  | axiom (params : List Name) (type : Tree)
  | def (params : List Name) (type value : Tree)
  | opaque (params : List Name) (type : Tree)
  | thm (params : List Name) (type : Tree)
  | block (b : RawBlock)
  | quot
deriving DecidableEq

def recNames (types : List Name) (nnested : Nat) : List Name :=
  types.map (·.str "rec") ++
    (List.range nnested).map fun i => (types.headD .anonymous).str s!"rec_{i + 1}"

namespace RawBlock

def params (b : RawBlock) : List Name := (b.types.head?.map (·.params)).getD []

def nparams (b : RawBlock) : Nat := (b.types.head?.map (·.nparams)).getD 0

def nnested (b : RawBlock) : Nat := (b.types.head?.map (·.nnested)).getD 0

def members (b : RawBlock) : List Const :=
  b.types.map (·.toConst) ++ b.ctors.map (·.toConst) ++ b.recs.map (·.toConst)

def trees (b : RawBlock) : List Tree :=
  b.members.map (·.type) ++ b.recs.flatMap fun r => r.rules.map (·.rhs)

def names (b : RawBlock) : List Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ recNames (b.types.map (·.name)) b.nnested

def ctorsOf (b : RawBlock) (t : Name) : List Ctor := b.ctors.filter fun k => k.induct = t

def flags (b : RawBlock) : Option Flags := b.types.head?.map (·.flags)

/-- Whether its recursor computes on every proof, in format 3.2.0: the flag of its type, if it has only one -/
def isK (b : RawBlock) : Option Bool :=
  b.flags.bind fun | .v320 _ k .. => some (k && b.types.length == 1) | .v310 _ => none

/-- Whether its recursors go into every sort, in format 3.2.0 -/
def isLarge (b : RawBlock) : Option Bool := b.flags.bind fun | .v320 _ _ _ _ l => some l | .v310 _ => none

/-- The level parameters of its recursor `r`: one more than the block has, if it goes into every sort. -/
def recParams (b : RawBlock) (r : Recursor) : List Name :=
  match b.isLarge with
  | some true => r.params.headD .anonymous :: b.params
  | some false => b.params
  | none => r.params

def flagsOf (b : RawBlock) (t : IndType) : Flags :=
  match b.flags, t.flags with
  | some (.v320 i _ _ _ l), .v320 _ _ p e _ => .v320 i (b.isK.getD false) p e l
  | some (.v310 _), .v310 r => .v310 r
  | first, f => first.getD f

/-- The block as it has to be if its records agree: what one repeats of another is computed. -/
def filled (b : RawBlock) : RawBlock where
  types := b.types.map fun t => {
    name := t.name, type := t.type, nindices := t.nindices, isRec := t.isRec
    params := b.params, nparams := b.nparams, nnested := b.nnested, isUnsafe := false, flags := b.flagsOf t
    all := b.types.map (·.name), ctors := (b.ctorsOf t.name).map (·.name) }
  ctors := b.types.flatMap fun t => (b.ctorsOf t.name).mapIdx fun i k => {
    name := k.name, type := k.type, nfields := k.nfields
    params := b.params, nparams := b.nparams, isUnsafe := false, induct := t.name, cidx := i }
  recs := b.recs.map fun r => {
    name := r.name, type := r.type, nindices := r.nindices, nmotives := r.nmotives, nminors := r.nminors
    rules := if b.isLarge = some false then [] else r.rules.map fun x => { ctor := x.ctor, nfields := x.nfields, rhs := x.rhs }
    params := b.recParams r, nparams := b.nparams, isUnsafe := false, k := b.isK.getD r.k, all := b.types.map (·.name) }

structure Agrees (b : RawBlock) : Prop where
  filled : b.filled = b
  recs : b.recs.map (·.name) = recNames (b.types.map (·.name)) b.nnested

end RawBlock

def RawDecl.statement : RawDecl → Option (List Name × Tree)
  | .axiom ps A | .def ps A _ | .opaque ps A | .thm ps A => some (ps, A)
  | .block _ | .quot => none

def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def RawDecl.declares (c : Name) : RawDecl → List Name
  | .block b => b.names
  | .quot => quotNames
  | _ => [c]

structure Table where
  version : Version
  lines : List (Name × RawDecl)
  nodup : (lines.flatMap fun x => x.2.declares x.1).Nodup

namespace Table

def decl (Φ : Table) (c : Name) : Option RawDecl :=
  (Φ.lines.find? fun x => decide (x.1 = c)).map (·.2)

def home (Φ : Table) (c : Name) : Name :=
  ((Φ.lines.find? fun x => decide (c ∈ x.2.declares x.1)).map (·.1)).getD c

def projects (Φ : Table) (S : Name) : Bool :=
  match Φ.decl (Φ.home S) with
  | some (.block b) => b.types.any fun t => t.name == S && t.flags.projects
  | _ => false

end Table

def quotType (v : Version) (c : Name) : Option (List Name × Tree) :=
  let u : RawLevel := .param `u
  let v' : RawLevel := .param `v
  let rel (a b : Nat) : Tree := .pi (.bvar a) (.pi (.bvar b) (.sort .zero))
  let quot (a r : Nat) : Tree := .app (.app (.const `Quot [u]) (.bvar a)) (.bvar r)
  if c = `Quot then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.sort (v.quotSort u))))
  else if c = `Quot.mk then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.pi (.bvar 1) (quot 2 1))))
  else if c = `Quot.lift then
    some ([`u, `v], .pi (.sort u) (.pi (rel 0 1) (.pi (.sort v') (.pi (.pi (.bvar 2) (.bvar 1))
      (.pi (.pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const `Eq [v']) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
          (.app (.bvar 3) (.bvar 1))))))
        (.pi (quot 4 3) (.bvar 3)))))))
  else if c = `Quot.ind then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.pi (.pi (quot 1 0) (.sort .zero))
      (.pi (.pi (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const `Quot.mk [u]) (.bvar 3))
        (.bvar 2)) (.bvar 0)))) (.pi (quot 3 2) (.app (.bvar 2) (.bvar 0)))))))
  else none

theorem RawDecl.own_of_statement {d : RawDecl} {x} (h : d.statement = some x) (c : Name) :
    c ∈ d.declares c := by cases d <;> simp_all [RawDecl.statement, RawDecl.declares]

namespace Table

variable (Φ : Table)

def typeOf (c : Name) : Option (List Name × Tree) :=
  match Φ.decl (Φ.home c) with
  | some (.block b) => (b.members.find? fun x => decide (x.name = c)).map fun x => (x.params, x.type)
  | some .quot => quotType Φ.version c
  | some d => d.statement
  | none => none

theorem eq_of_shared {l : List (Name × RawDecl)} (h : (l.flatMap fun x => x.2.declares x.1).Nodup)
    {x y : Name × RawDecl} {c : Name} (hx : x ∈ l) (hy : y ∈ l) (hcx : c ∈ x.2.declares x.1)
    (hcy : c ∈ y.2.declares y.1) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (h.2.2 c hcx c (List.mem_flatMap.mpr ⟨y, hy', hcy⟩))
    · exact absurd rfl (h.2.2 c hcy c (List.mem_flatMap.mpr ⟨x, hx', hcx⟩))
    · exact ih h.2.1 hx' hy'

theorem mem_of_decl {c : Name} {d : RawDecl} (h : Φ.decl c = some d) : (c, d) ∈ Φ.lines := by
  obtain ⟨⟨c', d'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  have hc : c' = c := by simpa using List.find?_some h1
  exact hc ▸ List.mem_of_find?_eq_some h1

theorem home_of_mem {x : Name × RawDecl} (hx : x ∈ Φ.lines) {c : Name}
    (hc : c ∈ x.2.declares x.1) : Φ.home c = x.1 := by
  unfold home
  cases h : Φ.lines.find? fun x => decide (c ∈ x.2.declares x.1) with
  | none => exact absurd hc (by simpa using List.find?_eq_none.mp h x hx)
  | some y =>
    have h2 : c ∈ y.2.declares y.1 := by simpa using List.find?_some h
    rw [eq_of_shared Φ.nodup (List.mem_of_find?_eq_some h) hx h2 hc]; rfl

theorem home_of_declares {q c : Name} {d : RawDecl} (hd : Φ.decl q = some d)
    (hc : c ∈ d.declares q) : Φ.home c = q := Φ.home_of_mem (Φ.mem_of_decl hd) hc

theorem home_eq {c : Name} {d : RawDecl} {x} (hd : Φ.decl c = some d) (hs : d.statement = some x) :
    Φ.home c = c := Φ.home_of_declares hd (RawDecl.own_of_statement hs c)

end Table

end Soulgem
