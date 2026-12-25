import Soulgem.Compiler.Lit

/-! Checks one large procedure as many small theorems, each on a piece of its text. -/

namespace Soulgem.C

open Lean Meta
open R (Stmt Cnd Exp Fn)

section
variable {D : Prg} {n k : Nat} {s a b : Stmt} {c : Cnd} {h : H} {g g' : G} {st st' : St} {l r x y : List St} {hs : List Val}

theorem chk_i (h1 : stp D.L D.code hs st = some st') (h2 : chk D n k s h st' = some r) : chk D (n + 1) k s (.i hs h) st = some r := by
  rw [chk, h1]; exact h2

theorem chk_post {p : List (List Val)} (h1 : chk D n k s h st = some l) (h2 : mapO (stps D.L D.code p) l = some r) :
    chk D (n + 1) k s (.post h p) st = some r := by
  rw [chk, h1]; exact h2

theorem chk_seq (h1 : chk D n k a h st = some l) (h2 : all (chk D n k b) g l = some r) :
    chk D (n + 1) k (.seq a b) (.seq h g) st = some r := by
  rw [chk, h1]; exact h2

theorem chk_ite {hc : HC} (h1 : chkC D.L D.code k n c hc st = some (l, r)) (h2 : all (chk D n k a) g l = some x)
    (h3 : all (chk D n k b) g' r = some y) : chk D (n + 1) k (.ite c a b) (.ite hc g g') st = some (x ++ y) := by
  rw [chk, h1]; show (all (chk D n k a) g l).bind _ = _
  rw [h2]; show (all (chk D n k b) g' r).map _ = _
  rw [h3]; rfl

def round (D : Prg) (n k : Nat) (c : Cnd) (s : Stmt) (inv : List (St × HC × G)) (hg : HC × G) (st : St) : Option (List St) :=
  (chkC D.L D.code k n c hg.1 st).bind fun r => (all (chk D n k s) hg.2 r.1).bind fun x =>
    if x.allK (fun a => a.mv && cover inv { a with mv := false }) then some r.2 else none

theorem round_ok {inv : List (St × HC × G)} {hc : HC} (h1 : chkC D.L D.code k n c hc st = some (l, r)) (h2 : all (chk D n k s) g l = some x)
    (h3 : (x.allK fun a => a.mv && cover inv { a with mv := false }) = true) : round D n k c s inv (hc, g) st = some r := by
  unfold round
  rw [h1]; show (all (chk D n k s) g l).bind _ = _
  rw [h2]; show (if _ then _ else _) = _
  rw [h3]; rfl

theorem chk_loop {inv : List (St × HC × G)} (h1 : (cover inv st && inv.allK (fun b => !b.1.mv)) = true) (h2 : joinM (round D n k c s inv) inv = some r) :
    chk D (n + 1) k (.loop c s) (.loop inv) st = some r := by
  rw [chk, h1]; exact h2

theorem each_nil {f : H → St → Option (List St)} : all f (.each []) [] = some [] := rfl
theorem each_cons {f : H → St → Option (List St)} {q : List H} (h1 : f h st = some x) (h2 : all f (.each q) l = some y) :
    all f (.each (h :: q)) (st :: l) = some (x ++ y) := by
  show (f h st).bind _ = _
  rw [h1]; show (zipM f q l).map _ = _
  rw [show zipM f q l = some y from h2]; rfl

theorem all_join {f : H → St → Option (List St)} {j : List (St × H)} (h1 : l.allK (cover j) = true) (h2 : joinM f j = some r) :
    all f (.join j) l = some r := by
  show (if _ then _ else _) = _
  rw [h1]; exact h2

theorem join_nil {α : Type} {f : α → St → Option (List St)} : joinM f [] = some [] := rfl
theorem join_cons {α : Type} {f : α → St → Option (List St)} {p : α} {q : List (St × α)} (h1 : f p st = some x) (h2 : joinM f q = some y) :
    joinM f ((st, p) :: q) = some (x ++ y) := by
  show (f p st).bind _ = _
  rw [h1]; show (joinM f q).map _ = _
  rw [h2]; rfl

section
variable {L : Lay} {code : Nat → Option I} {f : HC → St → Option Two} {p q : HC} {gs : List HC} {j : List (St × HC)} {a b : Cnd} {t : Two} {ts : List Two}

theorem chkC_i (h1 : stp L code hs st = some st') (h2 : chkC L code k n c p st' = some t) : chkC L code k (n + 1) c (.i hs p) st = some t := by
  simp only [chkC, h1]; exact h2

theorem chkC_not (h1 : chkC L code k n a (.two p gs j) st = some (l, r)) : chkC L code k (n + 1) (.not a) (.two p gs j) st = some (r, l) := by
  simp only [chkC, h1]; rfl

theorem chkC_and (h1 : chkC L code k n a p st = some (l, r)) (h2 : many (chkC L code k n b) gs j l = some (x, y)) :
    chkC L code k (n + 1) (.and a b) (.two p gs j) st = some (x, r ++ y) := by
  simp only [chkC, h1]; show (many _ gs j l).map _ = _; rw [h2]; rfl

theorem chkC_or (h1 : chkC L code k n a p st = some (l, r)) (h2 : many (chkC L code k n b) gs j r = some (x, y)) :
    chkC L code k (n + 1) (.or a b) (.two p gs j) st = some (l ++ x, y) := by
  simp only [chkC, h1]; show (many _ gs j r).map _ = _; rw [h2]; rfl

def one (f : HC → St → Option Two) (h : HC) (st : St) : Option (List Two) := (f h st).map fun r => [r]

theorem many_each (h : zipM (one f) gs l = some ts) : many f gs [] l = some (ts.flatMap (·.1), ts.flatMap (·.2)) := by
  show (zipM (one f) gs l).map _ = _; rw [h]; rfl

theorem many_join (gs : List HC) {b : St × HC} (h1 : l.allK (cover (b :: j)) = true) (h2 : joinM (one f) (b :: j) = some ts) :
    many f gs (b :: j) l = some (ts.flatMap (·.1), ts.flatMap (·.2)) := by
  show (if l.allK (cover (b :: j)) = true then joinM (one f) (b :: j) else none).map _ = _; rw [if_pos h1, h2]; rfl

theorem zipC_nil : zipM (one f) [] [] = some [] := rfl
theorem zipC_cons (h1 : f p st = some t) (h2 : zipM (one f) gs l = some ts) : zipM (one f) (p :: gs) (st :: l) = some (t :: ts) := by
  show (one f p st).bind _ = _; unfold one; rw [h1]; show (zipM (one f) gs l).map _ = _; rw [h2]; rfl

theorem joinC_nil : joinM (one f) [] = some [] := rfl
theorem joinC_cons (h1 : f p st = some t) (h2 : joinM (one f) j = some ts) : joinM (one f) ((st, p) :: j) = some (t :: ts) := by
  show (one f p st).bind _ = _; unfold one; rw [h1]; show (joinM (one f) j).map _ = _; rw [h2]; rfl
end

theorem fnOk_of {f : Fn} {F : FnI} (h1 : D.P f = s) (h2 : start F = st) (h3 : chk D n 0 s h st = some r)
    (h4 : (looks D F && F.zero.allK (fun j => F.n ≤ j) && !F.keep.anyK (· = .rsp) && F.res ≠ .rsp && r.allK (fin D F)) = true) : fnOk D f F n h = true := by
  subst h1 h2
  unfold fnOk
  rw [h3]; exact h4
end

mutual
partial def H.left (n : Nat) (h : H) : Nat := if n = 0 then 0 else match h with
  | .i _ h => h.left (n - 1)
  | .leaf | .call | .tail => n - 1
  | .seq h g => g.left (h.left n)
  | .ite c g g' => g'.left (g.left (c.left n))
  | .loop inv => inv.foldl (fun n (_, c, g) => g.left (c.left n)) n
  | .inl _ h => h.left n
  | .post h l => h.left (n - l.length)
partial def G.left (n : Nat) (g : G) : Nat := if n = 0 then 0 else match g with
  | .each l => l.foldl (fun n h => h.left n) n
  | .join l => l.foldl (fun n (_, h) => h.left n) n
partial def HC.left (n : Nat) (c : HC) : Nat := if n = 0 then 0 else match c with
  | .i _ h => h.left (n - 1)
  | .br | .known => n - 1
  | .two a g j => j.foldl (fun n (_, h) => h.left n) (g.foldl (fun n h => h.left n) (a.left n))
end

deriving instance ToExpr for Cnd, Stmt

namespace Split

structure Cx where
  D : Prg
  DE : Expr
  base : Name
  limit : Nat

structure Sv where
  next : Nat := 0
  text : Std.HashMap (List Nat) Expr := {}
  kernel : Nat := 0

abbrev M := ReaderT Cx (StateRefT Sv MetaM)

def fresh (p : String) : M Name := do
  modify fun s => { s with next := s.next + 1 }
  return (← read).base ++ .mkSimple s!"{p}{(← get).next}"

def add (d : Declaration) : M Unit := do
  let t0 ← IO.monoNanosNow
  addDecl d
  let t := (← IO.monoNanosNow) - t0
  modify fun s => { s with kernel := s.kernel + t }

def defn (p : String) (t v : Expr) : M Expr := do
  let nm ← fresh p
  add (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  return mkConst nm

def thm (t v : Expr) : M Expr := do
  let nm ← fresh "t"
  add (.thmDecl { name := nm, levelParams := [], type := t, value := v })
  return mkConst nm

def stE (s : St) : M Expr := defn "s" (mkConst ``St) (toExpr s)
def Hc : Expr := mkConst ``H
def Gc : Expr := mkConst ``G
def lst (t : Expr) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) t a b) (mkApp (mkConst ``List.nil [0]) t)
def sts (l : List Expr) : Expr := lst (mkConst ``St) l
def someL (e : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) (mkConst ``St)) e

def quoteL (l : List St) : M (List (St × Expr)) := l.mapM fun s => return (s, ← stE s)

def truth (e : Expr) : M Expr := do thm (← mkEq e (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true))
def same (e v : Expr) : M Expr := do thm (← mkEq e v) (← mkEqRefl v)

partial def text (p : List Nat) (s : Stmt) : M Expr := do
  if let some e := (← get).text[p]? then return e
  let v ← match s with
    | .seq a b => pure <| mkApp2 (mkConst ``Stmt.seq) (← text (0 :: p) a) (← text (1 :: p) b)
    | .ite c a b => pure <| mkApp3 (mkConst ``Stmt.ite) (toExpr c) (← text (0 :: p) a) (← text (1 :: p) b)
    | .loop c a => pure <| mkApp2 (mkConst ``Stmt.loop) (toExpr c) (← text (0 :: p) a)
    | s => pure (toExpr s)
  let e ← defn "p" (mkConst ``Stmt) v
  modify fun s => { s with text := s.text.insert p e }
  return e

abbrev R := List (St × Expr)
def R.e (r : R) : Expr := sts (r.map (·.2))

def chkE (n k : Nat) (s h st : Expr) : M Expr := return mkAppN (mkConst ``chk) #[(← read).DE, toExpr n, toExpr k, s, h, st]

inductive Parts
  | leaf (e : Expr)
  | not (e : Expr) (a : Parts)
  | two (e : Expr) (a b : Parts)

def Parts.e : Parts → Expr
  | .leaf e | .not e _ | .two e _ _ => e

/-- Conditions of fewer nodes are not cut. -/
def SMALL : Nat := 200

partial def parts (c : Cnd) : M (Parts × Nat) := do
  let cut (n : Nat) (p : Expr → Parts) (v : Expr) : M (Parts × Nat) := do
    if n < SMALL then return (.leaf (toExpr c), n)
    return (p (← defn "c" (mkConst ``Cnd) v), n)
  match c with
  | .not a => let (p, n) ← parts a; cut (n + 1) (.not · p) (mkApp (mkConst ``Cnd.not) p.e)
  | .and a b => let (p, n) ← parts a; let (q, m) ← parts b; cut (n + m + 1) (.two · p q) (mkApp2 (mkConst ``Cnd.and) p.e q.e)
  | .or a b => let (p, n) ← parts a; let (q, m) ← parts b; cut (n + m + 1) (.two · p q) (mkApp2 (mkConst ``Cnd.or) p.e q.e)
  | c => return (.leaf (toExpr c), 1)

partial def cond (n k : Nat) (c : Cnd) (ps : Parts) (hc : HC) (st : St × Expr) : M (R × R × Expr × Expr) := do
  let cx ← read
  let L ← mkAppM ``Prg.L #[cx.DE]
  let C ← mkAppM ``Prg.code #[cx.DE]
  let two (t f : R) : MetaM Expr := do mkAppM ``Option.some #[← mkAppM ``Prod.mk #[R.e t, R.e f]]
  let lhs (hcE : Expr) := mkAppN (mkConst ``chkC) #[L, C, toExpr k, toExpr n, ps.e, hcE, st.2]
  let whole : M (R × R × Expr × Expr) := do
    let some (t, f) := chkC cx.D.L cx.D.code k n c hc st.1 | throwError "refused condition"
    let t ← quoteL t; let f ← quoteL f
    let hcE ← defn "h" (mkConst ``HC) (toExpr hc)
    return (t, f, hcE, ← same (lhs hcE) (← two t f))
  if hc.left cx.limit > 0 then return ← whole
  let out (t f : R) (hcE pf : Expr) : M (R × R × Expr × Expr) := do
    let hcE ← defn "h" (mkConst ``HC) hcE
    return (t, f, hcE, ← thm (← mkEq (lhs hcE) (← two t f)) pf)
  let several (b : Cnd) (q : Parts) (gs : List HC) (j : List (St × HC)) (l : R) : M (R × R × Expr × Expr × Expr) := do
    let fE := mkAppN (mkConst ``chkC) #[L, C, toExpr k, toExpr (n - 1), q.e]
    let ty ← mkAppM ``Prod #[mkConst ``St, mkConst ``HC]
    let mut x : R := []; let mut y : R := []
    if j.isEmpty then
      unless gs.length = l.length do throwError "states of a condition"
      let mut pf ← mkAppOptM ``zipC_nil #[some fE]
      let mut gE : List Expr := []
      for (h, st) in (gs.zip l).reverse do
        let (t, f, e, r) ← cond (n - 1) k b q h st
        pf ← mkAppM ``zipC_cons #[r, pf]; x := t ++ x; y := f ++ y; gE := e :: gE
      return (x, y, lst (mkConst ``HC) gE, lst ty [], ← mkAppM ``many_each #[pf])
    unless l.all (fun a => cover j a.1) do throwError "join of a condition"
    let mut pf ← mkAppOptM ``joinC_nil #[some fE]
    let mut jE : List Expr := []
    for (s, h) in j.reverse do
      let st := (s, ← stE s)
      let (t, f, e, r) ← cond (n - 1) k b q h st
      pf ← mkAppM ``joinC_cons #[r, pf]; x := t ++ x; y := f ++ y; jE := (← mkAppM ``Prod.mk #[st.2, e]) :: jE
    let jl := lst ty jE
    let p1 ← truth (← mkAppM ``List.allK #[R.e l, ← mkAppM ``cover #[jl]])
    let gE : Expr := toExpr gs
    return (x, y, gE, jl, ← mkAppM ``many_join #[gE, p1, pf])
  match c, ps, hc with
  | c, ps, .i hs h =>
    let some a := stp cx.D.L cx.D.code hs st.1 | throwError "refused condition"
    let a := (a, ← stE a)
    let hsE := toExpr hs
    let p1 ← same (← mkAppM ``stp #[L, C, hsE, st.2]) (← mkAppM ``Option.some #[a.2])
    let (t, f, e, p2) ← cond (n - 1) k c ps h a
    out t f (mkApp2 (mkConst ``HC.i) hsE e) (← mkAppM ``chkC_i #[p1, p2])
  | .not a, .not _ p, .two .. =>
    let (t, f, e, p1) ← cond (n - 1) k a p hc st
    let some v := ((← getEnv).find? e.constName!).bind (·.value?) | throwError "hint"
    let p1 ← mkExpectedTypeHint p1 (← mkEq (mkAppN (mkConst ``chkC) #[L, C, toExpr k, toExpr (n - 1), p.e, v, st.2]) (← two t f))
    out f t v (← mkAppM ``chkC_not #[p1])
  | .and a b, .two _ p q, .two h gs j =>
    let (t, f, e, p1) ← cond (n - 1) k a p h st
    let (x, y, gE, jE, p2) ← several b q gs j t
    out x (f ++ y) (mkApp3 (mkConst ``HC.two) e gE jE) (← mkAppM ``chkC_and #[p1, ← hint p2 q gE jE t x y])
  | .or a b, .two _ p q, .two h gs j =>
    let (t, f, e, p1) ← cond (n - 1) k a p h st
    let (x, y, gE, jE, p2) ← several b q gs j f
    out (t ++ x) y (mkApp3 (mkConst ``HC.two) e gE jE) (← mkAppM ``chkC_or #[p1, ← hint p2 q gE jE f x y])
  | _, _, _ => whole
where
  hint (pf : Expr) (q : Parts) (gE jE : Expr) (l x y : R) : M Expr := do
    let L ← mkAppM ``Prg.L #[(← read).DE]
    let C ← mkAppM ``Prg.code #[(← read).DE]
    let ty ← mkEq (mkAppN (mkConst ``many) #[mkAppN (mkConst ``chkC) #[L, C, toExpr k, toExpr (n - 1), q.e], gE, jE, R.e l])
      (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[R.e x, R.e y]])
    thm ty pf

mutual
partial def go (n k : Nat) (p : List Nat) (s : Stmt) (h : H) (st : St × Expr) : M (R × Expr × Expr) := do
  let cx ← read
  let D := cx.D
  let bad {α : Type} : M α := throwError "refused at {repr p}"
  let n' := n - 1
  let whole : M (R × Expr × Expr) := do
    let some r := chk D n k s h st.1 | bad
    let r ← quoteL r
    let hE ← defn "h" Hc (toExpr h)
    return (r, hE, ← same (← chkE n k (← text p s) hE st.2) (someL (R.e r)))
  if h.left cx.limit > 0 then return ← whole
  let sE ← text p s
  let out (r : R) (hE pf : Expr) : M (R × Expr × Expr) := do
    let hE ← defn "h" Hc hE
    let pf ← thm (← mkEq (← chkE n k sE hE st.2) (someL (R.e r))) pf
    return (r, hE, pf)
  let DL ← mkAppM ``Prg.L #[cx.DE]
  let DC ← mkAppM ``Prg.code #[cx.DE]
  match s, h with
  | s, .i hs h =>
    let some a := stp D.L D.code hs st.1 | bad
    let a := (a, ← stE a)
    let hsE := toExpr hs
    let p1 ← same (← mkAppM ``stp #[DL, DC, hsE, st.2]) (← mkAppM ``Option.some #[a.2])
    let (r, hE, p2) ← go n' k p s h a
    out r (mkApp2 (mkConst ``H.i) hsE hE) (← mkAppM ``chk_i #[p1, p2])
  | s, .post h l =>
    let (x, hE, p1) ← go n' k p s h st
    let some r := mapO (stps D.L D.code l) (x.map (·.1)) | bad
    let r ← quoteL r
    let lE := toExpr l
    let p2 ← same (← mkAppM ``mapO #[← mkAppM ``stps #[DL, DC, lE], R.e x]) (someL (R.e r))
    out r (mkApp2 (mkConst ``H.post) hE lE) (← mkAppM ``chk_post #[p1, p2])
  | .seq a b, .seq h g =>
    let (x, hE, p1) ← go n' k (0 :: p) a h st
    let (r, gE, p2) ← goG n' k (1 :: p) b g x
    out r (mkApp2 (mkConst ``H.seq) hE gE) (← mkAppM ``chk_seq #[p1, p2])
  | .ite c a b, .ite hc g g' =>
    let (t, f, hcE, p1) ← cond n' k c (← parts c).1 hc st
    let (x, gE, p2) ← goG n' k (0 :: p) a g t
    let (y, gE', p3) ← goG n' k (1 :: p) b g' f
    out (x ++ y) (mkApp3 (mkConst ``H.ite) hcE gE gE') (← mkAppM ``chk_ite #[p1, p2, p3])
  | .loop c b, .loop inv =>
    unless cover inv st.1 && inv.all (fun b => !b.1.mv) do bad
    let its ← inv.mapM fun (s, hc, g) => return ((s, ← stE s), hc, g)
    let cs := (← parts c).1
    let mut walks := #[]
    for (s, hc, g) in its do
      let (t, f, hcE, p1) ← cond n' k c cs hc s
      let (x, gE, p2) ← goG n' k (0 :: p) b g t
      unless x.all (fun a => a.1.mv && cover inv { a.1 with mv := false }) do bad
      walks := walks.push (s, f, hcE, gE, p1, x, p2)
    let ty ← mkAppM ``Prod #[mkConst ``St, ← mkAppM ``Prod #[mkConst ``HC, Gc]]
    let invE ← defn "i" (mkApp (mkConst ``List [0]) ty) (lst ty (← walks.toList.mapM fun (s, _, hcE, gE, _) => do mkAppM ``Prod.mk #[s.2, ← mkAppM ``Prod.mk #[hcE, gE]]))
    let p0 ← truth (← withLocalDeclD `b ty fun x => do
      let neg ← mkAppM ``Bool.not #[← mkAppM ``St.mv #[← mkAppM ``Prod.fst #[x]]]
      mkAppM ``Bool.and #[← mkAppM ``cover #[invE, st.2], ← mkAppM ``List.allK #[invE, ← mkLambdaFVars #[x] neg]])
    let fE ← mkAppM ``round #[cx.DE, toExpr n', toExpr k, cs.e, ← text (0 :: p) b, invE]
    let ht ← mkAppM ``Prod #[mkConst ``HC, Gc]
    let mut pf ← mkAppOptM ``join_nil #[ht, fE]
    let mut r : R := []
    for (_, f, _, _, p1, x, p2) in walks.toList.reverse do
      let p3 ← truth (← withLocalDeclD `a (mkConst ``St) fun a => do
        let a' ← mkAppM ``St.mk #[← mkAppM ``St.i #[a], mkConst ``Bool.false, ← mkAppM ``St.dep #[a], ← mkAppM ``St.fs #[a]]
        mkAppM ``List.allK #[R.e x, ← mkLambdaFVars #[a] (← mkAppM ``Bool.and #[← mkAppM ``St.mv #[a], ← mkAppM ``cover #[invE, a']])])
      let q ← mkAppOptM ``round_ok #[none, none, none, none, none, none, none, none, none, none, some invE, none, some p1, some p2, some p3]
      pf ← mkAppM ``join_cons #[q, pf]
      r := f ++ r
    out r (mkApp (mkConst ``H.loop) invE) (← mkAppM ``chk_loop #[p0, pf])
  | _, _ => whole
partial def goG (n k : Nat) (p : List Nat) (s : Stmt) (g : G) (l : R) : M (R × Expr × Expr) := do
  let cx ← read
  let sE ← text p s
  let fE := mkAppN (mkConst ``chk) #[cx.DE, toExpr n, toExpr k, sE]
  match g with
  | .each hs =>
    unless hs.length = l.length do throwError "states"
    let mut pf ← mkAppOptM ``each_nil #[some fE]
    let mut r : R := []; let mut hE : List Expr := []
    for (h, st) in (hs.zip l).reverse do
      let (x, e, q) ← go n k p s h st
      pf ← mkAppM ``each_cons #[q, pf]; r := x ++ r; hE := e :: hE
    return (r, mkApp (mkConst ``G.each) (lst Hc hE), pf)
  | .join j =>
    unless l.all (fun a => cover j a.1) do throwError "join"
    let ty ← mkAppM ``Prod #[mkConst ``St, Hc]
    let mut pf ← mkAppOptM ``join_nil #[Hc, fE]
    let mut r : R := []; let mut jE : List Expr := []
    for (s', h') in j.reverse do
      let st := (s', ← stE s')
      let (x, e, q) ← go n k p s h' st
      pf ← mkAppM ``join_cons #[q, pf]; r := x ++ r; jE := (← mkAppM ``Prod.mk #[st.2, e]) :: jE
    let jl := lst ty jE
    let p1 ← truth (← mkAppM ``List.allK #[R.e l, ← mkAppM ``cover #[jl]])
    return (r, mkApp (mkConst ``G.join) jl, ← mkAppM ``all_join #[p1, pf])
end

/-- Proves `fnOk D f F n h = true` as `base.ok`; `limit` bounds the instructions of one piece. -/
def run (D : Prg) (DE : Expr) (f : Fn) (F : FnI) (n : Nat) (h : H) (base : Name) (limit : Nat := 500) : MetaM (Nat × Nat) := do
  let act : M Unit := do
    let st := start F
    let FE ← defn "F" (mkConst ``FnI) (toExpr F)
    let st := (st, ← stE st)
    let (r, hE, p3) ← go n 0 [] (D.P f) h st
    let sE ← text [] (D.P f)
    let p1 ← same (← mkAppM ``Prg.P #[DE, toExpr f]) sE
    let p2 ← same (← mkAppM ``start #[FE]) st.2
    let v ← mkAppM ``fnOk_of #[p1, p2, p3]
    let .forallE _ t _ _ ← instantiateMVars (← whnfR (← inferType v)) | throwError "no last condition"
    let p4 ← thm t (← mkAppM ``Eq.refl #[mkConst ``Bool.true])
    add (.defnDecl { name := base ++ `hint, levelParams := [], type := Hc, value := hE, hints := .abbrev, safety := .safe })
    let ty ← mkEq (mkAppN (mkConst ``fnOk) #[DE, toExpr f, FE, toExpr n, mkConst (base ++ `hint)]) (mkConst ``Bool.true)
    add (.thmDecl { name := base ++ `ok, levelParams := [], type := ty, value := mkApp v p4 })
  let ((), s) ← (act.run { D, DE, base, limit }).run {}
  return (s.next, s.kernel / 1000000)

end Split
end Soulgem.C
