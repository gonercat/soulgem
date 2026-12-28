module

public import Soulgem.Theory.Gate.Fixed

@[expose] public section

namespace Soulgem

/-- The value of a level. -/
def RawLevel.at (v : Name → Nat) : RawLevel → Nat
  | zero => 0
  | succ a => a.at v + 1
  | max a b => Nat.max (a.at v) (b.at v)
  | imax a b => if b.at v = 0 then 0 else Nat.max (a.at v) (b.at v)
  | param u => v u

/-- Equal at all values of the level parameters. -/
def LevelEq (l₁ l₂ : RawLevel) : Prop := ∀ v, l₁.at v = l₂.at v

def LevelLe (l₁ l₂ : RawLevel) : Prop := ∀ v, l₁.at v ≤ l₂.at v

def RawLevel.levelsIn (ps : List Name) : RawLevel → Bool
  | zero => true
  | succ a => a.levelsIn ps
  | max a b | imax a b => a.levelsIn ps && b.levelsIn ps
  | param u => decide (u ∈ ps)

/-- The value `ν i` for the `i`-th of the names `ps`. -/
def ownValue (ps : List Name) (ν : Nat → Nat) (u : Name) : Nat := if u ∈ ps then ν (ps.idxOf u) else 0

/-- `a` is zero at all values of the names `ps`. -/
def ZeroIn (ps : List Name) (a : RawLevel) : Prop := ∀ ν, a.at (ownValue ps ν) = 0

def LeIn (ps : List Name) (a b : RawLevel) : Prop := ∀ ν, a.at (ownValue ps ν) ≤ b.at (ownValue ps ν)

namespace Table

def safe (Φ : Table) : List Name := Φ.lines.map (·.1)

theorem mem_safe {Φ : Table} {c : Name} : c ∈ Φ.safe ↔ ∃ d, (c, d) ∈ Φ.lines := by simp [safe]

def rule (Φ : Table) (r k : Name) : Option (Recursor × Rule) :=
  match Φ.decl (Φ.home r) with
  | some (.block b) => (b.recs.find? fun x => decide (x.name = r)).bind fun x =>
      (x.rules.find? fun u => decide (u.ctor = k)).map fun u => (x, u)
  | _ => none

end Table

def natTree : Nat → Tree
  | 0 => .const `Nat.zero []
  | n + 1 => .app (.const `Nat.succ []) (natTree n)

namespace Tree

abbrev u8 : Tree := .const `UInt8 []

abbrev listOf (A : Tree) : Tree := .app (.const `List [.zero]) A

abbrev nil (A : Tree) : Tree := .app (.const `List.nil [.zero]) A

abbrev cons (A a l : Tree) : Tree := .app (.app (.app (.const `List.cons [.zero]) A) a) l

abbrev bytes : Tree := .const `ByteArray []

abbrev mkBytes (l : Tree) : Tree :=
  .app (.const `ByteArray.mk []) (.app (.app (.const `Array.mk [.zero]) u8) l)

abbrev char : Tree := .const `Char []

abbrev byte (b : UInt8) : Tree := .app (.const `UInt8.ofNat []) (natTree b.toNat)

abbrev charTree (c : Char) : Tree := .app (.const `Char.ofNat []) (natTree c.toNat)

def list (A : Tree) : List Tree → Tree
  | [] => nil A
  | a :: l => cons A a (list A l)

def bytesTree (bs : List UInt8) : Tree := mkBytes (list u8 (bs.map byte))

abbrev utf8Of (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

def strTree (cs : List Char) : Tree := .app (.const `String.ofList []) (list char (cs.map charTree))

end Tree

def Table.expand (_ : Table) : Literal → Tree
  | .nat n => natTree n
  | .bytes b => Tree.bytesTree b
  | .str s => Tree.strTree s.toList

namespace Tree

def names : Tree → Set Name
  | atom _ A => A.names
  | bvar _ | sort _ | lit _ => ∅
  | const c _ => {c}
  | app f a => f.names ∪ a.names
  | lam A b | pi A b => A.names ∪ b.names
  | letE A v b => A.names ∪ v.names ∪ b.names
  | proj S _ e => {S} ∪ e.names

def levelsIn (ps : List Name) : Tree → Bool
  | atom _ _ | bvar _ | lit _ => true
  | sort l => l.levelsIn ps
  | const _ ls => ls.all (·.levelsIn ps)
  | app f a => f.levelsIn ps && a.levelsIn ps
  | lam A b | pi A b => A.levelsIn ps && b.levelsIn ps
  | letE A v b => A.levelsIn ps && v.levelsIn ps && b.levelsIn ps
  | proj _ _ e => e.levelsIn ps

def consts (Φ : Table) : Tree → Set Name
  | atom _ A => A.consts Φ
  | bvar _ | sort _ => ∅
  | const c _ => {Φ.home c}
  | app f a => f.consts Φ ∪ a.consts Φ
  | lam A b | pi A b => A.consts Φ ∪ b.consts Φ
  | letE A v b => A.consts Φ ∪ v.consts Φ ∪ b.consts Φ
  | proj S _ e => {Φ.home S} ∪ e.consts Φ
  | lit l => {c | ∃ a ∈ (Φ.expand l).names, Φ.home a = c}

def atoms : Tree → Set (Nat × Tree)
  | atom k A => {(k, A)} ∪ A.atoms
  | bvar _ | sort _ | const _ _ | lit _ => ∅
  | app f a => f.atoms ∪ a.atoms
  | lam A b | pi A b => A.atoms ∪ b.atoms
  | letE A v b => A.atoms ∪ v.atoms ∪ b.atoms
  | proj _ _ e => e.atoms

def lits : Tree → Set Literal
  | atom _ A => A.lits
  | bvar _ | sort _ | const _ _ => ∅
  | lit l => {l}
  | app f a => f.lits ∪ a.lits
  | lam A b | pi A b => A.lits ∪ b.lits
  | letE A v b => A.lits ∪ v.lits ∪ b.lits
  | proj _ _ e => e.lits

def instAt (a : Tree) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | k, bvar i => if i = k then a else if k < i then bvar (i - 1) else bvar i
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f x => app (instAt a k f) (instAt a k x)
  | k, lam A b => lam (instAt a k A) (instAt a (k + 1) b)
  | k, pi A b => pi (instAt a k A) (instAt a (k + 1) b)
  | k, letE A v b => letE (instAt a k A) (instAt a k v) (instAt a (k + 1) b)
  | k, proj S i e => proj S i (instAt a k e)
  | _, lit l => lit l

def inst (B a : Tree) : Tree := instAt a 0 B

def instL (ps : List Name) (ls : List RawLevel) : Tree → Tree
  | atom k A => atom k A
  | bvar i => bvar i
  | sort l => sort (l.subst ps ls)
  | const c us => const c (us.map (·.subst ps ls))
  | app f a => app (f.instL ps ls) (a.instL ps ls)
  | lam A b => lam (A.instL ps ls) (b.instL ps ls)
  | pi A b => pi (A.instL ps ls) (b.instL ps ls)
  | letE A v b => letE (A.instL ps ls) (v.instL ps ls) (b.instL ps ls)
  | proj S i e => proj S i (e.instL ps ls)
  | lit l => lit l

def apps (f : Tree) (as : List Tree) : Tree := as.foldl app f

end Tree

def RawBlock.LevelsOK (b : RawBlock) : Prop :=
  ∀ x ∈ b.members, x.params.Nodup ∧ x.type.levelsIn x.params

namespace RawDecl

def consts (Φ : Table) : RawDecl → Set Name
  | .axiom _ A | .opaque _ A | .thm _ A => A.consts Φ
  | .def _ A v => A.consts Φ ∪ v.consts Φ
  | .block b => {c | ∃ A ∈ b.trees, c ∈ A.consts Φ}
  | .quot => {Φ.home `Eq}

end RawDecl

theorem RawLevel.subst_nil (l : RawLevel) : l.subst [] [] = l := by
  induction l <;> simp_all [RawLevel.subst]

theorem Tree.instL_nil (t : Tree) : t.instL [] [] = t := by
  induction t <;> simp_all [Tree.instL, RawLevel.subst_nil]

def RawDecl.trees : RawDecl → List Tree
  | .axiom _ A | .opaque _ A | .thm _ A => [A]
  | .def _ A v => [A, v]
  | .block b => b.trees
  | .quot => []

structure Table.Proper (Φ : Table) : Prop where
  own : ∀ x ∈ Φ.lines, x.1 ∈ x.2.declares x.1
  atoms : ∀ x ∈ Φ.lines, ∀ t ∈ x.2.trees, t.atoms = ∅

theorem Table.Proper.home_plain {Φ : Table} (h : Φ.Proper) {c : Name} {d : RawDecl} {x} (hd : Φ.decl (Φ.home c) = some d) (hs : d.statement = some x) :
    Φ.home c = c := by
  have h1 := Φ.mem_of_decl hd
  unfold Table.home at h1 ⊢
  cases h2 : Φ.lines.find? fun x => decide (c ∈ x.2.declares x.1) with
  | none => rfl
  | some y =>
    simp only [h2, Option.map_some, Option.getD_some] at h1 ⊢
    have h3 := List.mem_of_find?_eq_some h2
    have h4 : c ∈ y.2.declares y.1 := by simpa using List.find?_some h2
    rw [← Table.eq_of_shared Φ.nodup h1 h3 (RawDecl.own_of_statement hs _) (h.own y h3)] at h4
    cases d <;> simp_all [RawDecl.statement, RawDecl.declares]

end Soulgem
