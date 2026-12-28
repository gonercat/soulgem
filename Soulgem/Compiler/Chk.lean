import Soulgem.Compiler.State
import Soulgem.Compiler.Measure

/-! Checks a statement against its code, led by hints that need not be trusted. -/

namespace Soulgem.C

open R (Exp Cnd Stmt Fn Col)

abbrev Facts := List Fact

def has (fs : Facts) (p : Pl) (x : Val) : Bool :=
  fs.anyK (eqF (.at p x)) || match p, x with | .n n, .e _ (.lit k) => n = k | _, _ => false

def bd (fs : Facts) (v : Nat) : Exp → Nat → Bool
  | .lit n, k => n < 2 ^ k
  | .load c _, k => wd c ≤ k
  | .low j a, k => j ≤ k || bd fs v a k
  | .shr j a, k => bd fs v a (k + j)
  | .and a b, k => bd fs v a k || bd fs v b k
  | .ctz _, k | .pop _, k => 7 ≤ k
  | .text j _, k => 8 * j ≤ k
  | e, k => fs.anyK fun | .lt j v' e' => j ≤ k && v' = v && e' = e | _ => false

def Opd.pl (dep : Nat) : Opd → Option Pl
  | .r a => some (.r a)
  | .i n => if n < 2 ^ 31 then some (.n n) else none
  | .sl d => if d < dep ∧ (dep - d) % 8 = 0 then some (.s ((dep - d) / 8)) else none
  | .m _ => none

def baseH (fs : Facts) (b : Gpr) (n : Nat) (d : Nat) : Bool :=
  fs.anyK fun | .at p (.e _ (.lit B)) => p = .r b && B + d = n | _ => false

def cellH (L : Lay) (fs : Facts) (a : Ad) (c : Col) (v : Nat) (i : Exp) : Bool :=
  match a.x with
  | some (x, w) => baseH fs a.b (L.base c) a.d &&
    ((w / 8 = L.step c && ((has fs (.r x) (.e v i) && bd fs v i 32) || has fs (.r x) (.e v (.low 32 i)))) ||
      fs.anyK fun | .at p (.sc j v' i') => p = .r x && v' = v && i' = i && 2 ^ j * (w / 8) = L.step c | _ => false)
  | none => match i with
    | .lit n => n < 2 ^ 32 && baseH fs a.b (L.pl c n) a.d
    | _ => false

def opH (L : Lay) (dep : Nat) (fs : Facts) (w : Nat) (o : Opd) (v : Nat) (e : Exp) : Bool :=
  match o with
  | .m a => match e with
    | .load c i => wd c = w && cellH L fs a c v i
    | .low 32 (.load c i) => w = 32 && wd c = 64 && cellH L fs a c v i
    | .shr 32 (.load c i) => w = 32 && wd c = 64 && 4 ≤ a.d && cellH L fs { a with d := a.d - 4 } c v i
    | .text k i => 8 * k = w && L.step .tx = 1 && cellH L fs a .tx v i
    | _ => false
  | .sl d => w = 64 && match Opd.pl dep (.sl d) with | some p => has fs p (.e v e) | none => false
  | .r a => has fs (.r a) (.e v e) && (w = 64 || bd fs v e 32) || match e with
    | .low 32 x => w = 32 && has fs (.r a) (.e v x)
    | _ => false
  | .i n => match e with
    | .lit k => n < 2 ^ 64 && n % 2 ^ w = k
    | e => n < 2 ^ 31 && has fs (.n n) (.e v e)

def sumH (fs : Facts) (v : Nat) (a : Ad) (e : Exp) : Bool :=
  let h (r : Gpr) (x : Exp) := has fs (.r r) (.e v x)
  match a, e with
  | ⟨b, none, n⟩, .add x (.lit k) => n = k && h b x
  | ⟨b, none, n⟩, .sub x (.lit k) => k ≤ 2 ^ 64 && n = 2 ^ 64 - k && h b x
  | ⟨b, some (i, 8), n⟩, .add x y => (n = 0 && ((h b x && h i y) || (h b y && h i x))) ||
    match x, y with
    | .add x y, .lit k => n = k && ((h b x && h i y) || (h b y && h i x))
    | _, _ => false
  | _, _ => false

def just (L : Lay) (dep : Nat) (fs : Facts) (c : I) : Val → Bool
  | .e v e =>
    let h (r : Gpr) (x : Exp) := has fs (.r r) (.e v x)
    let o (q : Opd) (x : Exp) := opH L dep fs 64 q v x
    match c with
    | .mov w _ q => (w = 32 || w = 64) && (opH L dep fs w q v e || (w = 32 && match e, q with | .low 32 x, .r a => h a x | _, _ => false) ||
        (w = 64 && match e, q with | .shl 0 x, .r a | .shr 0 x, .r a => h a x | _, _ => false))
    | .big _ n => match e with | .lit k => n = k && n < 2 ^ 64 | _ => false
    | .bin f d q => match f, e with
      | .add, .add x y => (h d x && o q y) || (h d y && o q x)
      | .sub, .sub x y => h d x && o q y
      | .and, .and x y => (h d x && o q y) || (h d y && o q x)
      | .and, .low k x => k ≤ 64 && ((h d x && o q (.lit (2 ^ k - 1))) || (h d (.lit (2 ^ k - 1)) && o q x))
      | .and, .text k x => k ≤ 8 && h d (.text 8 x) && o q (.lit (2 ^ (8 * k) - 1))
      | .and, .drop x => fs.anyK (eqF (.nz v x)) && ((h d x && o q (.sub x (.lit 1))) || (h d (.sub x (.lit 1)) && o q x))
      | .xor, .xor x y => (h d x && o q y) || (h d y && o q x)
      | .or, .or x y => (h d x && o q y) || (h d y && o q x)
      | .mul, .mul x y => (h d x && o q y) || (h d y && o q x)
      | _, _ => false
    | .shi true d k => match e with | .shl j x => j = k && 0 < k && k < 64 && h d x | _ => false
    | .shi false d k => match e with | .shr j x => j = k && 0 < k && k < 64 && h d x | _ => false
    | .shx true _ a t => match e with | .shlv x y => h a x && h t y | _ => false
    | .shx false _ a t => match e with | .shrv x y => h a x && h t y | _ => false
    | .lea _ a => sumH fs v a e
    | .lea4 _ a => match e with | .low 32 e => sumH fs v a e | _ => false
    | .tz _ a => match e with | .ctz x => h a x && fs.anyK (eqF (.nz v x)) | _ => false
    | .cnt _ a => match e with | .pop x => h a x | _ => false
    | .zx _ a => match e with | .load c i => wd c = 8 && cellH L fs a c v i | _ => false
    | _ => false
  | .sc j v e =>
    let h (r : Gpr) := (has fs (.r r) (.e v e) && bd fs v e 32) || has fs (.r r) (.e v (.low 32 e))
    match c with
    | .shi true d k => j = k && 0 < k && k < 32 && h d
    | .lea _ ⟨b, some (i, 8), 0⟩ => j = 1 && b = i && h b
    | _ => false
  | .old _ => false

def I.dst (dep : Nat) : I → Option (Gpr × Option Pl)
  | .mov w d o => some (d, if w = 64 then o.pl dep else none)
  | .big d n => some (d, if n < 2 ^ 64 then some (.n n) else none)
  | .bin _ d _ | .shi _ d _ | .shx _ d _ _ | .lea d _ | .lea4 d _ | .tz d _ | .cnt d _ | .zx d _ => some (d, none)
  | _ => none

def maxDep : Nat := 61440

def cp (fs : Facts) (q : Pl) : Option Pl → Facts
  | some p => copy p q fs
  | none => []

def step (L : Lay) (code : Nat → Option I) (hs : List Val) (st : St) : Option St :=
  match code st.i with
  | some (.jmp t) => some { st with i := t }
  | some (.push a) =>
    if a ≠ .rsp ∧ st.dep % 8 = 0 ∧ st.dep + 8 ≤ maxDep then
      let k := st.dep / 8 + 1
      some ⟨st.i + 1, st.dep + 8, kill (.r .rsp) ((copy (.r a) (.s k) st.fs).appK (kill (.s k) st.fs))⟩
    else none
  | some (.pop a) =>
    let new := copy (.s (st.dep / 8)) (.r a) st.fs
    if a ≠ .rsp ∧ st.dep % 8 = 0 ∧ new ≠ [] then
      some ⟨st.i + 1, st.dep - 8, new.appK (kill (.r a) (kill (.r .rsp) st.fs))⟩
    else none
  | some (.st 64 (.sl d) (.r a)) =>
    if d < st.dep ∧ (st.dep - d) % 8 = 0 ∧ st.dep ≤ maxDep then
      let k := (st.dep - d) / 8
      some ⟨st.i + 1, st.dep, (copy (.r a) (.s k) st.fs).appK (kill (.s k) st.fs)⟩
    else none
  | some (.bin .sub .rsp (.i n)) =>
    if st.dep + n ≤ maxDep then some ⟨st.i + 1, st.dep + n, kill (.r .rsp) st.fs⟩ else none
  | some (.bin .add .rsp (.i n)) =>
    if n ≤ st.dep ∧ n ≤ maxDep then some ⟨st.i + 1, st.dep - n, kill (.r .rsp) st.fs⟩ else none
  | some c =>
    match c.dst st.dep with
    | some (d, p) =>
      let new := (hs.mapK (Fact.at (.r d))).appK (cp st.fs (.r d) p)
      if d ≠ .rsp ∧ new ≠ [] ∧ hs.allK (just L st.dep st.fs c) = true then
        some ⟨st.i + 1, st.dep, new.appK (kill (.r d) st.fs)⟩
      else none
    | none => none
  | none => none

def St.land (code : Nat → Option I) (st : St) : St :=
  match code st.i with
  | some (.jmp t) => { st with i := t }
  | _ => st

def stp (L : Lay) (code : Nat → Option I) (hs : List Val) (st : St) : Option St := (step L code hs st).map (St.land code)

def stps (L : Lay) (code : Nat → Option I) : List (List Val) → St → Option St
  | [], st => some st
  | hs :: h, st => (stp L code hs st).bind (stps L code h)

def _root_.Soulgem.R.Exp.noVar (x : Nat) : Exp → Bool := R.Exp.over (fun y => !Nat.beq x y) fun _ => true
def _root_.Soulgem.R.Exp.noCol (c : Col) : Exp → Bool := R.Exp.over (fun _ => true) fun d => !Nat.beq c.ctorIdx d.ctorIdx
def _root_.Soulgem.R.Exp.noLoad : Exp → Bool := R.Exp.over (fun _ => true) fun _ => false

def Fact.test (f : Nat → Exp → Bool) (x : Fact) : Bool :=
  Fact.casesOn x (fun _ y => Val.casesOn y f (fun _ => f) (fun _ => true)) (fun _ => f) f

def Fact.sub (v : Nat) (e : Exp) (k x : Nat) (f : Fact) : Option Fact :=
  let r (v' : Nat) (e' : Exp) (g : Nat → Exp → Fact) : Option Fact := onlyIf (same v' v e' e) (g k (.var x))
  Fact.casesOn (motive := fun _ => Option Fact) f (fun p y => Val.casesOn (motive := fun _ => Option Fact) y (fun v' e' => r v' e' fun k x => .at p (.e k x)) (fun j v' e' => r v' e' fun k x => .at p (.sc j k x)) (fun _ => none))
    (fun j v' e' => r v' e' (.lt j)) (fun v' e' => r v' e' .nz)

def setF (k x v : Nat) (e : Exp) (fs : Facts) : Facts :=
  (match e with | .lit n => [Fact.at (.n n) (.e k (.var x))] | _ => []).appK <|
  (if bd fs v e 32 then [Fact.lt 32 k (.var x)] else []).appK <|
  (fs.filterMapK (Fact.sub v e k x)).appK <| fs.filterK (Fact.test fun v e => !Nat.beq v k || e.noVar x)

def storeF (c : Col) (v : Nat) (i e : Exp) (fs : Facts) : Facts :=
  (if i.noCol c && bd fs v e (wd c) then
    fs.filterMapK fun f => Fact.casesOn (motive := fun _ => Option Fact) f
      (fun p y => Val.casesOn (motive := fun _ => Option Fact) y (fun v' e' => onlyIf (same v' v e' e) (.at p (.e v (.load c i)))) (fun _ _ _ => none) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ => none)
   else []).appK <| fs.filterK (Fact.test fun _ e => e.noCol c)

inductive HC
  | i (hs : List Val) (h : HC)
  | br
  | known
  | two (a : HC) (g : List HC) (j : List (St × HC))

mutual
inductive H
  | i (hs : List Val) (h : H)
  | leaf
  | seq (a : H) (g : G)
  | ite (c : HC) (a b : G)
  /-- The states at the head, each with its test and whether a tick follows; the body for all of them. -/
  | loop (inv : List (St × HC × Bool)) (g : G)
  | call
  | tail
  | inl (fs : Facts) (h : H)
  | post (h : H) (l : List (List Val))
inductive G
  | each (l : List H)
  | join (l : List (St × H))
end

def St.le (a b : St) : Bool :=
  a.i = b.i && a.dep = b.dep && b.fs.allK fun | .at p x => has a.fs p x | f => a.fs.anyK (eqF f)

def cover {α : Type} (l : List (St × α)) (a : St) : Bool := l.anyK fun b => a.le b.1

def zipM {α β γ : Type} (f : α → β → Option (List γ)) : List α → List β → Option (List γ)
  | [], [] => some []
  | a :: as, b :: bs => (f a b).bind fun x => (zipM f as bs).map (x ++ ·)
  | _, _ => none

def joinM {α γ : Type} (f : α → St → Option (List γ)) : List (St × α) → Option (List γ)
  | [] => some []
  | b :: bs => (f b.2 b.1).bind fun x => (joinM f bs).map (x ++ ·)

def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => (f a).bind fun x => (mapO f as).map (x :: ·)

def cst (fs : Facts) (v : Nat) : Exp → Option Nat
  | .lit n => some n
  | e => fs.findK fun | .at (.n n) (.e v' e') => if v' = v ∧ e' = e then some n else none | _ => none

def gain (v : Nat) : Cnd → Bool → Facts
  | .eq a (.lit n), true => [.at (.n n) (.e v a)]
  | .eq a (.lit 0), false => [.nz v a]
  | .lt a (.lit n), true => [.lt (if n = 2 ^ n.log2 then n.log2 else n.log2 + 1) v a]
  | _, _ => []

/-- The jump leaves with this outcome of the test; `d`: operands in the order of the test. -/
def leaves (c : Cnd) (d : Bool) : CC → Option Bool
  | .e => match c with | .eq _ _ => some true | _ => none
  | .ne => match c with | .eq _ _ => some false | _ => none
  | .b => match c with | .lt _ _ => if d then some true else none | _ => none
  | .ae => match c with | .lt _ _ => if d then some false else none | _ => none
  | .a => match c with | .lt _ _ => if d then none else some true | _ => none
  | .be => match c with | .lt _ _ => if d then none else some false | _ => none

abbrev Two := List St × List St

def Two.of (b : Bool) (a c : St) : Two := if b then ([a], [c]) else ([c], [a])

def Opd.imm : Opd → Bool
  | .i _ => true
  | _ => false

def testH (L : Lay) (dep : Nat) (fs : Facts) (v : Nat) (p : Gpr) (q : Opd) (a : Exp) : Bool :=
  (q = .r p && has fs (.r p) (.e v a)) ||
    match a with
    | .low k x => k ≤ 64 && has fs (.r p) (.e v x) && opH L dep fs 64 q v (.lit (2 ^ k - 1))
    | _ => false

def branch (L : Lay) (code : Nat → Option I) (v : Nat) (c : Cnd) (st : St) : Option Two :=
  match code (st.i + 1) with
  | some (.jcc cc t) =>
    let go (d : Bool) : Option Two := (leaves c d cc).map fun b =>
      Two.of b ⟨t, st.dep, (gain v c b).appK st.fs⟩ ⟨st.i + 2, st.dep, (gain v c (!b)).appK st.fs⟩
    let ab : Option (Exp × Exp) := match c with | .eq a b | .lt a b => some (a, b) | _ => none
    match code st.i, ab with
    | some (.cmp w p q), some (a, b) =>
      if p.imm = true ∨ ¬ (w = 32 ∨ w = 64) then none
      else if opH L st.dep st.fs w p v a && opH L st.dep st.fs w q v b then go true
      else if opH L st.dep st.fs w p v b && opH L st.dep st.fs w q v a then go false
      else none
    | some (.test p q), some (a, b) =>
      if b = .lit 0 && testH L st.dep st.fs v p q a then (match c with | .eq _ _ => go true | _ => none) else none
    | _, _ => none
  | _ => none

def many (f : HC → St → Option Two) (g : List HC) (j : List (St × HC)) (l : List St) : Option Two :=
  let f h st := (f h st).map fun r => [r]
  let r := if j.isEmpty then zipM f g l else if l.allK (cover j) then joinM f j else none
  r.map fun r => (r.flatMap (·.1), r.flatMap (·.2))

def chkC (L : Lay) (code : Nat → Option I) (v : Nat) : Nat → Cnd → HC → St → Option Two
  | 0, _, _, _ => none
  | n + 1, c, .i hs h, st => (stp L code hs st).bind (chkC L code v n c h)
  | n + 1, .not c, h, st => (chkC L code v n c h st).map fun r => (r.2, r.1)
  | n + 1, .and a b, .two h g j, st => (chkC L code v n a h st).bind fun r =>
    (many (chkC L code v n b) g j r.1).map fun q => (q.1, r.2 ++ q.2)
  | n + 1, .or a b, .two h g j, st => (chkC L code v n a h st).bind fun r =>
    (many (chkC L code v n b) g j r.2).map fun q => (r.1 ++ q.1, q.2)
  | _ + 1, c, .br, st => (branch L code v c st).map fun r => (r.1.map (St.land code), r.2.map (St.land code))
  | _ + 1, .eq a b, .known, st => match cst st.fs v a, cst st.fs v b with
    | some x, some y => some (if x = y then ([st], []) else ([], [st]))
    | _, _ => none
  | _ + 1, .lt a b, .known, st => match cst st.fs v a, cst st.fs v b with
    | some x, some y => some (if x < y then ([st], []) else ([], [st]))
    | _, _ => none
  | _, _, _, _ => none

def valH (fs : Facts) (w : Nat) (o : Opd) (v : Nat) (e : Exp) : Bool :=
  match o with
  | .r a => has fs (.r a) (.e v e)
  | .i n => n < 2 ^ 31 && n < 2 ^ (w - 1) && has fs (.n n) (.e v e)
  | _ => false

/-- A compiled function: entry, arity, saved registers, result, locals, stack check. -/
structure FnI where
  entry : Nat
  n : Nat
  par : List (Gpr × Nat)
  keep : List Gpr
  res : Gpr
  zero : List Nat
  deep : Bool
  rank : Nat

structure Prg where
  L : Lay
  code : Nat → Option I
  fn : Fn → Option FnI
  stop : Nat
  back : Nat
  quit : Nat
  P : Fn → Stmt

def keepF (keep : List Gpr) (dep : Nat) (fs : Facts) : Facts :=
  fs.filterK fun f => f.test (fun _ e => e.noLoad) && match f with
    | .at (.r a) _ => keep.anyK (· = a)
    | .at (.s k) _ => 8 * k ≤ dep
    | _ => true

def after (F : FnI) (k x dep : Nat) (fs : Facts) : Facts :=
  .at (.r F.res) (.e k (.var x)) :: (kill (.r F.res) (keepF F.keep dep fs)).filterK (Fact.test fun v e => !Nat.beq v k || e.noVar x)

def argsAt (F : FnI) (k : Nat) (as : List Exp) (fs : Facts) : Bool :=
  as.length = F.n && F.par.allK fun p => p.1 ≠ .rsp && has fs (.r p.1) (.e k (as.getD p.2 (.lit 0)))

def parF (k : Nat) (as : List Exp) (fs : Facts) : Fact → Bool
  | .at p (.e v (.var j)) => v = k + 1 && match as[j]? with | some a => has fs p (.e k a) | none => p = .n 0
  | .lt b v (.var j) => v = k + 1 && match as[j]? with | some a => bd fs k a b | none => true
  | _ => false

def all (f : H → St → Option (List St)) (g : G) (l : List St) : Option (List St) :=
  match g with
  | .each hs => zipM f hs l
  | .join j => if l.allK (cover j) then joinM f j else none

/-- Behind a tick, which ends the run when no round is left. -/
def tick (D : Prg) (st : St) : Option St :=
  if D.code st.i = some (.tick D.L.tick) then
    match D.code (st.i + 1) with
    | some (.jcc .b t) => if t = D.quit then some (St.land D.code { st with i := st.i + 2 }) else none
    | some (.jcc .ae t) => if D.code (st.i + 2) = some (.jmp D.quit) then some (St.land D.code { st with i := t }) else none
    | _ => none
  else none

/-- The states where a round starts and where the loop is left. -/
def tests (D : Prg) (k n : Nat) (c : Cnd) : List (St × HC × Bool) → Option Two
  | [] => some ([], [])
  | (st, h, b) :: l => (chkC D.L D.code k n c h st).bind fun r => (bif b then mapO (tick D) r.1 else some r.1).bind fun t =>
    (tests D k n c l).map fun q => (t ++ q.1, r.2 ++ q.2)

/-- The states that a round may end in: with a tick, if the text does not show that the loop ends. -/
def back (c : Cnd) (s : Stmt) (inv : List (St × HC × Bool)) : List (St × HC × Bool) :=
  bif R.ends c s then inv else inv.filterK fun b => b.2.2

def chk (D : Prg) (q : Nat) : Nat → Nat → Stmt → H → St → Option (List St)
  | 0, _, _, _, _ => none
  | n + 1, k, s, .i hs h, st => (stp D.L D.code hs st).bind (chk D q n k s h)
  | n + 1, k, s, .post h l, st => (chk D q n k s h st).bind (mapO (stps D.L D.code l))
  | _ + 1, _, .skip, .leaf, st => some [st]
  | _ + 1, _, .refuse, .leaf, st => if st.i = D.stop then some [] else none
  | _ + 1, k, .set x e, .leaf, st => if e.lits then some [{ st with fs := setF k x k e st.fs }] else none
  | _ + 1, k, .store c i e, .leaf, st => match D.code st.i with
    | some (.st w (.m a) o) =>
      if w = wd c && cellH D.L st.fs a c k i && valH st.fs w o k e then
        some [St.land D.code ⟨st.i + 1, st.dep, storeF c k i e st.fs⟩]
      else none
    | _ => none
  | n + 1, k, .seq a b, .seq h g, st => (chk D q n k a h st).bind (all (chk D q n k b) g)
  | n + 1, k, .ite c a b, .ite hc g g', st => (chkC D.L D.code k n c hc st).bind fun r =>
    (all (chk D q n k a) g r.1).bind fun x => (all (chk D q n k b) g' r.2).map (x ++ ·)
  | n + 1, k, .loop c s, .loop inv g, st =>
    if cover inv st then
      (tests D k n c inv).bind fun r => (all (chk D q n k s) g r.1).bind fun x =>
        if x.allK (cover (back c s inv)) then some r.2 else none
    else none
  | n + 1, k, .call x f as, .inl fs h, st =>
    if as.allK Exp.lits && fs.allK (parF k as st.fs) then
      (chk D q n (k + 1) (D.P f) h { st with fs := fs.appK <| st.fs.filterK (Fact.test fun v _ => v ≤ k) }).map
        (·.map fun a => { a with fs := setF k x (k + 1) (.var 0) a.fs })
    else none
  | _ + 1, k, .call x f as, .call, st => match D.fn f, D.code st.i with
    | some F, some (.call t) =>
      if t = F.entry ∧ st.dep % 8 = 0 ∧ st.dep + 8 ≤ maxDep ∧ argsAt F k as st.fs = true then
        some [St.land D.code ⟨st.i + 1, st.dep, after F k x st.dep st.fs⟩]
      else none
    | _, _ => none
  | _ + 1, k, .call x f as, .tail, st => match D.fn f with
    | some F =>
      if (st.land D.code).i = F.entry ∧ F.rank < q ∧ st.dep = 0 ∧ F.res ≠ .rsp ∧ D.code D.back = some .ret ∧
          argsAt F k as st.fs = true then
        some [⟨D.back, 0, after F k x 0 st.fs⟩]
      else none
    | none => none
  | _, _, _, _, _ => none

def fin (D : Prg) (F : FnI) (st : St) : Bool :=
  D.code st.i = some .ret && st.dep = 0 && has st.fs (.r F.res) (.e 0 (.var 0)) && F.keep.allK fun a => has st.fs (.r a) (.old a)

/-- Bytes left when a function gives up at entry. The stack starts at a multiple of 2^32. -/
def SPARE : Nat := 2 ^ 20
def lookAt (quit : Nat) : List I := [.cmp 32 (.r .rsp) (.i SPARE), .jcc .b quit]
def FnI.body (F : FnI) : Nat := bif F.deep then F.entry + 2 else F.entry
def looks (D : Prg) (F : FnI) : Bool :=
  !F.deep || D.code F.entry = some (.cmp 32 (.r .rsp) (.i SPARE)) && D.code (F.entry + 1) = some (.jcc .b D.quit)

def start (F : FnI) : St :=
  ⟨F.body, 0, F.par.mapK (fun p => .at (.r p.1) (.e 0 (.var p.2))) ++ F.keep.mapK (fun a => .at (.r a) (.old a)) ++
    F.zero.mapK fun j => .at (.n 0) (.e 0 (.var j))⟩

def fnOk (D : Prg) (f : Fn) (F : FnI) (n : Nat) (h : H) : Bool :=
  looks D F && F.zero.allK (fun j => F.n ≤ j) && !F.keep.anyK (· = .rsp) && F.res ≠ .rsp && F.par.mapK (·.2) = List.range F.n && match chk D F.rank n 0 (D.P f) h (start F) with
  | some l => l.allK (fin D F)
  | none => false

end Soulgem.C
