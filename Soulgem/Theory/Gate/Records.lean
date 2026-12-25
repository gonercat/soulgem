module

public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Gate.Distinct

@[expose] public section

namespace Soulgem

inductive Info
  | plain (c : Const) (decl : RawDecl) (proof : Option Tree)
  | type (t : IndType)
  | ctor (t : Ctor)
  | recursor (t : Recursor)
  | quot (c : Const) (kind : QuotKind)

namespace Info

def const : Info → Const
  | plain c _ _ | quot c _ => c
  | type t => t.toConst
  | ctor t => t.toConst
  | recursor t => t.toConst

abbrev name (i : Info) : Name := i.const.name

def trees : Info → List Tree
  | plain c (.def _ _ v) p => c.type :: v :: p.toList
  | plain c _ p => c.type :: p.toList
  | recursor t => t.type :: t.rules.map (·.rhs)
  | i => [i.const.type]

def inBlock : Info → Bool | type _ | ctor _ | recursor _ => true | _ => false

def type? : Info → Option IndType | type t => some t | _ => none
def ctor? : Info → Option Ctor | ctor t => some t | _ => none
def recursor? : Info → Option Recursor | recursor t => some t | _ => none
def quot? : Info → Option (Const × QuotKind) | quot c k => some (c, k) | _ => none

end Info

def Decl.infos : Decl → List (Bool × Info)
  | .axiom c isUnsafe => [(!isUnsafe, .plain c (.axiom c.params c.type) none)]
  | .def c v _ safety _ =>
    [(match safety with | .safe => true | _ => false, .plain c (.def c.params c.type v) none)]
  | .opaque c v isUnsafe _ => [(!isUnsafe, .plain c (.opaque c.params c.type) (some v))]
  | .thm c v _ => [(true, .plain c (.thm c.params c.type) (some v))]
  | .quot c k => [(true, .quot c k)]
  | .inductive ts cs rs => ts.map (fun t => (!t.isUnsafe, .type t)) ++
      cs.map (fun t => (!t.isUnsafe, .ctor t)) ++ rs.map (fun t => (!t.isUnsafe, .recursor t))

namespace File

variable (f : File)

def infos : List (Bool × Info) := f.decls.flatMap Decl.infos

def safe : List Info := f.infos.filterMap fun x => if x.1 then some x.2 else none

def unchecked : List Name := f.infos.filterMap fun x => if x.1 then none else some x.2.name

def quots : List (Const × QuotKind) := f.safe.filterMap Info.quot?

def index : Std.HashMap Name Info := .ofList (f.safe.map fun i => (i.name, i))

def look (c : Name) : Option Info := f.index[c]?

/-- The value of a theorem or opaque constant. -/
def proof (c : Name) : Option Tree :=
  match f.look c with
  | some (.plain _ _ p) => p
  | _ => none

def version : Option Version :=
  match f.header.filter (·.1 = "format") with
  | [(_, .obj l)] => match l.filter (·.1 = "version") with
    | [(_, .str s)] => if s = "3.1.0" then some .v310 else if s = "3.2.0" then some .v320 else none
    | _ => none
  | _ => none

end File

def blockOf (look : Name → Option Info) (t : IndType) : Option RawBlock := do
  let types ← t.all.mapM fun c => (look c).bind Info.type?
  let ctors ← (if t.all.Nodup ∧ ∀ u ∈ types, u.all = t.all then
    (types.flatMap (·.ctors)).mapM fun c => (look c).bind Info.ctor? else none : Option (List Ctor))
  return ⟨types, ctors, (recNames t.all t.nnested).filterMap fun c => (look c).bind Info.recursor?⟩

/-- A block has one line, made at the first type of its field `all`. -/
def Info.lines (look : Name → Option Info) : Info → Option (List (Name × RawDecl))
  | .plain c d _ => some [(c.name, d)]
  | .type t => if t.all.head? = some t.name then
      (blockOf look t).map fun b => [(t.name, .block b)] else some []
  | _ => some []

def File.lines (f : File) : Option (List (Name × RawDecl)) := do
  let index := f.index
  let ls ← f.safe.mapM (Info.lines (index[·]?))
  return ls.flatten ++ if f.quots.isEmpty then [] else [(`Quot, .quot)]

def blockNames (lines : List (Name × RawDecl)) : List Name :=
  lines.flatMap fun x => match x.2 with | .block b => b.members.map (·.name) | _ => []

structure File.IsTable (f : File) (Φ : Table) : Prop where
  version : f.version = some Φ.version
  twice : (f.infos.map (·.2.name)).Nodup
  lines : f.lines = some Φ.lines
  stray : ∀ i ∈ f.safe.filter Info.inBlock, i.name ∈ blockNames Φ.lines

end Soulgem
