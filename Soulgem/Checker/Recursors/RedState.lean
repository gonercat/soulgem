module

public import Soulgem.Checker.Evaluate.ApplyOk
public import Soulgem.Checker.Equality.Ext
public import Soulgem.Checker.Recursors.Reducer

set_option autoImplicit true

/-! What the tables of recursors mean, and what each procedure of reduction does. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table}

/-- Every typed `s` equals `r`, and stays so in larger worlds. -/
def Steps (B : Blocks Φ) (s r : Tree) : Prop := ∀ w : World B, w.Good s → w.Red s r

section
variable (m : Mem) (G : Ghost)

def rr (a i : Nat) : Nat := rd m .rr (rd m .ci a * 4 + i)
def ru (x i : Nat) : Nat := rd m .ru (x * 4 + i)

inductive Inst (Φ : Table) (c : Name) (t : Nat) (us : List RawLevel) : Tree → Prop
  | intro {ps A tt} : Φ.typeOf c = some (ps, A) → G.term t = some tt → Inst Φ c t us (tt.instL ps us)

def Closes (Φ : Table) (c : Name) (t : Nat) : Prop :=
  ∃ x tt, Φ.typeOf c = some x ∧ G.term t = some tt ∧ ∀ i, ¬ tt.reads i

inductive Right (Φ : Table) (c : Name) (x : Nat) (us : List RawLevel) (before fs : List Tree) : Tree → Prop
  | term {f} : ru m x 3 ≠ 0 → Inst G Φ c (ru m x 3 - 1) us f → Right Φ c x us before fs (f.apps (before ++ fs))
  | arg (h : 3 < before.length) : ru m x 3 = 0 → Right Φ c x us before fs (before[3].apps fs)

def Places (a : Nat) (before mid : List Tree) : Prop :=
  before.length = rr m a 1 ∧ (before ++ mid).length + 1 = rr m a 0 ∧ ∀ t ∈ before ++ mid, t.Closed

structure RuleOk (B : Blocks Φ) (x : Nat) (c : Name) : Prop where
  low : rr m (ru m x 0) 1 < rr m (ru m x 0) 0
  side : if ru m x 3 = 0 then 3 < rr m (ru m x 0) 1 else Closes G Φ c (ru m x 3 - 1)
  rule : ∀ k, G.name (ru m x 1) = some k → ∀ ls lk before mid pf fs r, Places m (ru m x 0) before mid →
    (∀ t ∈ pf ++ fs, t.Closed) → fs.length = ru m x 2 → (pf ++ fs).length = rr m (ru m x 1) 3 / 2 → Right m G Φ c x ls before fs r →
    Steps B ((Tree.const c ls).apps (before ++ mid ++ [(Tree.const k lk).apps (pf ++ fs)])) r

def EtaOk (B : Blocks Φ) (a x : Nat) (c : Name) : Prop :=
  ∃ S, G.name (rr m a 3 / 4) = some S ∧ ∀ ls before mid e r, Places m a before mid → e.Closed →
    Right m G Φ c x ls before ((List.range (ru m x 2)).map fun i => .proj S i e) r →
    Steps B ((Tree.const c ls).apps (before ++ mid ++ [e])) r

def under (D : Tree) (ps : List Name) (us : List RawLevel) (ts : List Tree) : Tree :=
  (D.instL ps us).close (pushT ts fun _ => .sort .zero) 0

def KEv {B : Blocks Φ} (D U : Tree) (ps kps : List Name) (S : Name) (np : Nat) (ls : List RawLevel) (ts : List Tree) (w : World B) : Prop :=
  ∃ ls' as M, w.Red (under D ps ls ts) ((Tree.const S ls').apps as) ∧ (∀ a ∈ as, a.Closed) ∧ np ≤ as.length ∧
    w.Red (under U kps ls' (as.take np)) M ∧ w.Same ((Tree.const S ls').apps as) M

def KOk (B : Blocks Φ) (a x : Nat) (c : Name) : Prop :=
  ∃ ps A D k kps kA S U, Φ.typeOf c = some (ps, A) ∧ G.term (rr m a 3 / 4) = some D ∧ (∀ i, D.reads i → i < rr m a 0 - 1) ∧
    G.name (ru m x 1) = some k ∧ Φ.typeOf k = some (kps, kA) ∧ G.name (ru m x 6) = some S ∧ G.term (ru m x 5) = some U ∧
    (∀ i, U.reads i → i < ru m x 7) ∧ ∀ (w : World B) ls before mid e f, Places m a before mid → e.Closed → w.Good ((Tree.const c ls).apps (before ++ mid ++ [e])) →
      Right m G Φ c x ls before [] f → w.Good (under D ps ls (before ++ mid)) ∧
      (∀ ls' as, (∀ t ∈ as, t.Closed) → ru m x 7 ≤ as.length → w.Red (under D ps ls (before ++ mid)) ((Tree.const S ls').apps as) →
        w.Good (under U kps ls' (as.take (ru m x 7)))) ∧
      ((∀ w', World.Above ((Tree.const c ls).apps (before ++ mid ++ [e])) w w' →
        w'.Good ((Tree.const c ls).apps (before ++ mid ++ [e])) → KEv D U ps kps S (ru m x 7) ls (before ++ mid) w') →
        w.Red ((Tree.const c ls).apps (before ++ mid ++ [e])) f)

/-- `a` is a type with one constructor. -/
def StructOk (B : Blocks Φ) (a : Nat) (S : Name) : Prop := ∀ k, G.name (rr m a 1 - 1) = some k → ∀ ls as i,
  (∀ t ∈ as, t.Closed) → ∀ h : rr m a 2 + i < as.length, Steps B (.proj S i ((Tree.const k ls).apps as)) as[rr m a 2 + i]

def DefOk (B : Blocks Φ) (a : Nat) (c : Name) : Prop :=
  Closes G Φ c (rd m .cp (rd m .ci a) - 1) ∧
    ∀ us r, Inst G Φ c (rd m .cp (rd m .ci a) - 1) us r → Steps B (.const c us) r

def FormOk (B : Blocks Φ) (v : Nat) : Prop := ∀ c, c = .m2 ∨ c = .m3 → rd m c v ≠ 0 → Ok (B := B) m G (Of m G v) (rd m c v)

structure RedRows (B : Blocks Φ) : Prop where
  rules : ∀ x c, G.name (ru m x 0) = some c → rr m (ru m x 0) 0 ≠ 0 → RuleOk m G B x c
  etas : ∀ a c, G.name a = some c → rr m a 0 ≠ 0 → rr m a 3 % 4 = 1 → ru m (rr m a 2) 0 = a → EtaOk m G B a (rr m a 2) c
  ks : ∀ a c, G.name a = some c → rr m a 0 ≠ 0 → rr m a 3 % 4 = 2 → ru m (rr m a 2) 0 = a → KOk m G B a (rr m a 2) c
  sizes : ∀ a S, G.name a = some S → rr m a 0 = 0 → rr m a 1 ≠ 0 → rr m a 3 / 2 ≠ 0 → ∀ (w : World B) ls as,
    w.Good ((Tree.const S ls).apps as) → w.StructAt S (rr m a 3 / 2 - 1) ((Tree.const S ls).apps as)
  structs : ∀ a S, G.name a = some S → rr m a 0 = 0 → rr m a 1 ≠ 0 → StructOk m G B a S
  defs : ∀ a c, G.name a = some c → rd m .ck (rd m .ci a) = 4 → rd m .cp (rd m .ci a) ≠ 0 → DefOk m G B a c
  forms : ∀ v, 1 < v → Is m v → FormOk m G B v

end

/-- The tables hold the rows of reduction; no other table speaks of the forms. -/
class Forms (B : Blocks Φ) [Tabs B] : Prop where
  get : ∀ {m G}, Tabs.holds B m G → RedRows m G B
  put : ∀ {m G c v r}, c = .m2 ∨ c = .m3 → Core m G B → (r ≠ 0 → 1 < v ∧ Is m v ∧ Ok (B := B) m G (Of m G v) r) →
    Tabs.holds B m G → Tabs.holds B (wr m c v r) G

section
variable (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def StVals (m : Mem) (p c : Nat) : Prop := ∀ j < c, Is m (rd m .st (p + j))

def Con (nm : Name) (us : List RawLevel) (_ : Named B) (f : Tree) : Prop := f = .const nm us

def RedContySpec : Prop := ∀ m G a l c us, Inv m G B → G.con a l = some (c, us) → a < 2 ^ 31 → l < 2 ^ 32 →
  Runs P n .conty [a, l] m fun m' r => ∃ G' ps A, (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    G'.inst r = some (ps, us) ∧ us.length = ps.length ∧ Φ.typeOf c = some (ps, A) ∧
    G'.term (rd m' .ct (rd m' .ci a)) = some A ∧ (∀ i, ¬ A.reads i)

def FireSpec : Prop := ∀ m G a l t p c sp nm us, Inv m G B → G.con a l = some (nm, us) → l < 2 ^ 32 →
  Closes G Φ nm t → p + c ≤ vsp m → StVals m p c →
  Runs P n .fire [a, l, t, p, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    Ok (B := B) m' G' (Ap m' G' (fun _ => Inst G Φ nm t us) (vec m p c)) r

def StepSpec (f : Fn) : Prop := ∀ m G a l p c sp nm us, Inv m G B → G.con a l = some (nm, us) → l < 2 ^ 32 →
  p + c ≤ vsp m → StVals m p c → sp ≤ 2 ^ 31 →
  Runs P n f [a, l, p, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    (r ≠ 0 → Ok (B := B) m' G' (Ap m' G' (Con B nm us) (vec m p c)) r)

def FormSpec (f : Fn) (as : Nat → Nat → List Nat) (all : Prop) (pre : Mem → Nat → Prop := fun _ _ => True) : Prop :=
  ∀ m G v sp, Inv m G B → Is m v → pre m v → sp ≤ 2 ^ 31 → Runs P n f (as v sp) m fun m' r => ∃ G', Step m G B m' G' sp ∧
    ((all ∨ r ≠ 0) → Ok (B := B) m' G' (Of m' G' v) r ∧ (kind m v = 11 → r = v))

def NumofSpec : Prop := ∀ m G v sp, Inv m G B → Is m v → sp ≤ 2 ^ 31 → Runs P n .numof [v, sp] m fun m' r =>
  ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r)

def PlugSpec : Prop := ∀ m G t tt I p c sp, Inv m G B → G.term t = some tt → (G.inst I).isSome → I < 2 ^ 32 →
  (∀ i, tt.reads i → i < c) → p + c ≤ vsp m → StVals m p c → sp ≤ 2 ^ 31 →
  Runs P n .plug [t, I, p, c, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    Ok (B := B) m' G' (Cl m' G' tt (pushes (vec m p c) fun _ => 0) I) r

def RedSameSpec : Prop := ∀ m G x y, Inv m G B → Runs P n .eqsame [x, y] m fun m' r => m' = m ∧
  (r ≠ 0 → Is m x ∧ Is m y ∧ EqV m G B x y)

def NearSpec : Prop := ∀ m G x y d sp, Inv m G B → Is m x → Is m y → sp ≤ 2 ^ 31 → Runs P n .near [x, y, d, sp] m fun m' r =>
  ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → EqV m' G' B x y)

def StructofSpec : Prop := ∀ m G T, Inv m G B → Is m T → Runs P n .structof [T] m fun m' r => m' = m ∧
  (r ≠ 0 → r < 2 ^ 32 ∧ kind m T = 8 ∧ ∃ S, G.name (rd m .va T) = some S ∧ StructV m G B T S (r - 1))

def KOut (m : Mem) (G : Ghost) (a p q x : Nat) (nm : Name) (us : List RawLevel) (m' : Mem) (G' : Ghost) : Prop :=
  ∀ (w : Named B) before mid e f, List.Forall₂ (Fill m' G' w) (vec m p q) (before ++ mid ++ [e]) →
    Places m a before mid → w.Good ((Tree.const nm us).apps (before ++ mid ++ [e])) →
    Right m G Φ nm x us before [] f → w.Red ((Tree.const nm us).apps (before ++ mid ++ [e])) f

def KruleSpec : Prop := ∀ m G a l p x sp nm us, Inv m G B → G.con a l = some (nm, us) → l < 2 ^ 32 →
  rr m a 0 ≠ 0 → p + rr m a 0 ≤ vsp m → StVals m p (rr m a 0) → rr m a 3 % 4 = 2 → x = rr m a 2 → sp ≤ 2 ^ 31 →
  Runs P n .krule [a, l, p, rr m a 0, rr m a 3 / 4, x, sp] m fun m' r => ∃ G', Step m G B m' G' sp ∧
    (r ≠ 0 → ru m x 0 = a ∧ KOut B m G a p (rr m a 0) x nm us m' G')

def RedTwo (c : Name) (m : Mem) (G : Ghost) (x y : Nat) (w : Named B) (s : Tree) : Prop :=
  ∃ t u, Fill m G w x t ∧ Fill m G w y u ∧ s = .app (.app (.const c []) t) u

def NatcallSpec : Prop := ∀ m G a c us x y, Inv m G B → G.con a 0 = some (c, us) → Is m x → Is m y →
  Runs P n .natcall [a, x, y] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧
    (r ≠ 0 → Ok (B := B) m' G' (RedTwo B c m' G' x y) r)

def NatconSpec : Prop := ∀ m G v, Inv m G B → Is m v → Runs P n .natcon [v] m fun m' r => ∃ G',
  (∀ F, Step m G B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r)

def Proj (a i s : Nat) (m : Mem) (G : Ghost) (w : Named B) (t : Tree) : Prop :=
  ∃ S e, G.name a = some S ∧ Fill m G w s e ∧ t = .proj S i e

def RedLitfieldSpec : Prop := ∀ m G a i s S, Inv m G B → G.name a = some S → i < 2 ^ 32 → Is m s → kind m s = 3 ∨ kind m s = 4 →
  Runs P n .litfield [a, i, s] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (Proj B a i s m' G') r)

def FieldSpec : Prop := ∀ how m G a i v sp S, Inv m G B → G.name a = some S → i < 2 ^ 32 → Is m v → sp ≤ 2 ^ 31 →
  Runs P n .field [a, i, v, sp, how] m fun m' r => ∃ G', Step m G B m' G' sp ∧ (r ≠ 0 → Ok (B := B) m' G' (Proj B a i v m' G') r)

/-- What reduction asks of the procedures outside it. -/
structure RedBeside : Prop where
  conty : RedContySpec B P n
  instkey : InstSpec B P n
  eqsame : RedSameSpec B P n
  natcall : NatcallSpec B P n
  natcon : NatconSpec B P n
  litfield : RedLitfieldSpec B P n
  litcall : StepSpec B P n .litcall

structure Reduces : Prop where
  near : NearSpec B P n
  plug : PlugSpec B P n
  krule : KruleSpec B P n
  fire : FireSpec B P n
  unfold : StepSpec B P n .unfold
  walk : StepSpec B P n .walk
  iota : StepSpec B P n .iota
  field : FieldSpec B P n
  core : ∀ how, FormSpec B P n .core (fun v sp => [v, how, sp]) False
  whnf : FormSpec B P n .whnf (fun v sp => [v, sp]) True
  cheap : ∀ how, FormSpec B P n .cheap (fun v sp => [v, how, sp]) True
  numof : NumofSpec B P n

end

end Soulgem.R
