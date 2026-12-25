module

public import Soulgem.Checker.Blocks.Place
public import Soulgem.Theory.Blocks.Classes

/-! Recursor types and rules. Below `D` binders, binder `a` from outside is `bvar (D - 1 - a)`. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

deriving instance Inhabited for Tree, Const, Flags, IndType, Ctor

def Tree.atEnd (c : Tree → Tree → Tree) : Nat → (Tree → Tree) → Tree → Tree
  | 0, r, t => r t
  | k + 1, r, .pi A b => c A (b.atEnd c k r)
  | _ + 1, _, _ => .sort .zero

def varsAt (D a k : Nat) : List Tree := (List.range k).map fun i => .bvar (D - 1 - (a + i))

def Tree.lastArgs (k : Nat) (t : Tree) : List Tree := (List.range k).map fun i => t.argR (k - 1 - i)

namespace DSkel

variable (S : DSkel) (Φ) (b : RawBlock) (ls : List RawLevel) (u : RawLevel)

def record : Nat → RawBlock
  | 0 => b
  | g + 1 => match S.insts[g]? with
    | some J => recordOf Φ b J.head
    | none => b

def classes : List (Nat × Nat) :=
  (List.range (S.insts.length + 1)).flatMap fun g => (List.range (S.record Φ b g).types.length).map (g, ·)

def typeAt (k : Nat × Nat) : IndType := (S.record Φ b k.1).types.getD k.2 default

def ctorsAt (k : Nat × Nat) : List Ctor := (S.record Φ b k.1).ctorsOf (S.typeAt Φ b k).name

def minors : List ((Nat × Nat) × Nat) :=
  (S.classes Φ b).flatMap fun k => (List.range (S.ctorsAt Φ b k).length).map (k, ·)

abbrev np : Nat := S.params.length
def nbefore : Nat := S.np + (S.classes Φ b).length + (S.minors Φ b).length

def baseAt (D i : Nat) : Tree :=
  if i < b.types.length then (Tree.const (b.types.getD (b.types.length - 1 - i) default).name ls).apps (varsAt D 0 S.np)
  else argsAt (varsAt D 0 S.np) (i - b.types.length)

def groupAt (D : Nat) : Nat → GroupAt
  | 0 => ⟨b, ls, varsAt D 0 S.np⟩
  | g + 1 => match S.insts[g]? with
    | some J => ⟨recordOf Φ b J.head, J.levels.map (·.subst b.params ls), J.params.map fun t => (t.instL b.params ls).put (S.baseAt b ls D) 0⟩
    | none => ⟨b, ls, varsAt D 0 S.np⟩

def restIn (G : GroupAt) (qs : List Name) (t : Tree) : Tree := ((G.block.rest t).instL qs G.levels).put (argsAt G.params) 0

def typeIn (D : Nat) (k : Nat × Nat) (t : IndType) : Tree :=
  if k.1 = 0 then ((S.own.getD k.2 (.sort .zero)).instL b.params ls).put (argsAt (varsAt D 0 S.np)) 0
  else restIn (S.groupAt Φ b ls D k.1) t.params t.type

def classAt (D : Nat) (k : Nat × Nat) (is : List Tree) : Tree :=
  let G := S.groupAt Φ b ls D k.1
  (Tree.const (S.typeAt Φ b k).name G.levels).apps (G.params ++ is)

def motiveVar (D : Nat) (k : Nat × Nat) : Tree := .bvar (D - 1 - (S.np + (S.classes Φ b).idxOf k))
def minorVar (D : Nat) (m : (Nat × Nat) × Nat) : Tree := .bvar (D - 1 - (S.np + (S.classes Φ b).length + (S.minors Φ b).idxOf m))

def motiveAt (j : Nat) (k : Nat × Nat) : Tree :=
  let D := S.np + j
  let t := S.typeAt Φ b k
  (S.typeIn Φ b ls D k t).atEnd .pi t.nindices fun _ =>
    .pi (S.classAt Φ b ls (D + t.nindices) k (varsAt (D + t.nindices) D t.nindices)) (.sort u)

def formVar (D a g f i : Nat) : Tree :=
  if i < f then .bvar (D - 1 - (a + (f - 1 - i)))
  else argsAt (varsAt D 0 S.np) (i - f - (S.record Φ b g).types.length - if g = 0 then 0 else b.types.length)

def hypAt (c : Tree → Tree → Tree) (H : Nat → Nat × Nat → List Tree → Tree → Tree) (D a g f : Nat) : Nat → DForm → Tree
  | _, .const => .sort .zero
  | e, .pi A φ => c ((A.instL b.params ls).put (S.formVar Φ b D a g f) e) (hypAt c H D a g f (e + 1) φ)
  | e, .recur k is => H (D + e) k (is.map fun i => (i.instL b.params ls).put (S.formVar Φ b D a g f) e)
      ((Tree.bvar (D + e - 1 - (a + f))).apps (varsAt (D + e) D e))

def formsAt (k : Nat × Nat) (c : Nat) : List DForm :=
  let φs := match k.1 with
    | 0 => S.forms
    | g + 1 => ((S.insts[g]?).map DInst.forms).getD ([])
  ((φs[k.2]?).bind (·[c]?)).getD ([])

def recFields (k : Nat × Nat) (c : Nat) : List (DForm × Nat) :=
  (S.formsAt k c).zipIdx.filter fun x => match x.1 with | .const => false | _ => true

def minorAt (m : Nat) (k : Nat × Nat) (c : Nat) : Tree :=
  let D := S.np + (S.classes Φ b).length + m
  let q := (S.ctorsAt Φ b k).getD c default
  let G := S.groupAt Φ b ls D k.1
  let fs := S.recFields k c
  let E := D + q.nfields + fs.length
  (restIn G q.params q.type).atEnd .pi q.nfields fun r =>
    (fs.zipIdx.map fun x => S.hypAt Φ b ls .pi (fun D k is x => .app ((S.motiveVar Φ b D k).apps is) x) (D + q.nfields + x.2) D k.1 x.1.2 0 x.1.1).foldr .pi
      (.app ((S.motiveVar Φ b E k).apps ((r.lastArgs (S.typeAt Φ b k).nindices).map (·.lift fs.length 0)))
        ((Tree.const q.name G.levels).apps ((S.groupAt Φ b ls E k.1).params ++ varsAt E D q.nfields)))

def before (c : Tree → Tree → Tree) (r : Tree) : Tree :=
  let t := b.types.getD 0 default
  (t.type.instL t.params ls).atEnd c S.np fun _ =>
    ((S.classes Φ b).zipIdx.map fun x => S.motiveAt Φ b ls u x.2 x.1).foldr c
      (((S.minors Φ b).zipIdx.map fun x => S.minorAt Φ b ls x.2 x.1.1 x.1.2).foldr c r)

def recType (k : Nat × Nat) : Tree :=
  let D := S.nbefore Φ b
  let t := S.typeAt Φ b k
  let E := D + t.nindices
  S.before Φ b ls u .pi <| (S.typeIn Φ b ls D k t).atEnd .pi t.nindices fun _ =>
    .pi (S.classAt Φ b ls E k (varsAt E D t.nindices))
      (.app ((S.motiveVar Φ b (E + 1) k).apps (varsAt (E + 1) D t.nindices)) (.bvar 0))

def ruleTerm (rn : Nat × Nat → Name) (lr : List RawLevel) (k : Nat × Nat) (c : Nat) : Tree :=
  let D := S.nbefore Φ b
  let q := (S.ctorsAt Φ b k).getD c default
  let E := D + q.nfields
  S.before Φ b ls u .lam <| (restIn (S.groupAt Φ b ls D k.1) q.params q.type).atEnd .lam q.nfields fun _ =>
    (S.minorVar Φ b E (k, c)).apps (varsAt E D q.nfields ++ (S.recFields k c).map fun x =>
      S.hypAt Φ b ls .lam (fun D' k is x => .app ((Tree.const (rn k) lr).apps (varsAt D' 0 D ++ is)) x) E D k.1 x.2 0 x.1)

end DSkel

end Soulgem
