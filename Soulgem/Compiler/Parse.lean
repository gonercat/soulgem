/-! Reads the subset of C that the loader and the search are written in. Nothing here is trusted: the proofs are about the
statements of R that `Lower` makes of it. -/

namespace Soulgem.Front

inductive Tok
  | id (s : String)
  | num (n : Nat) (bits : Nat) (signed : Bool)
  | str (s : String)
  | op (s : String)
  deriving BEq, Repr, Inhabited

abbrev Toks := List (Tok × Nat)

def ops : List String := ["<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=",
  "|=", "^=", "##"]

def isWord (c : Char) : Bool := c.isAlphanum || c = '_'

def escape : List Char → Char × List Char
  | '\\' :: 'n' :: r => ('\n', r)
  | '\\' :: 't' :: r => ('\t', r)
  | '\\' :: 'r' :: r => ('\r', r)
  | '\\' :: 'b' :: r => (Char.ofNat 8, r)
  | '\\' :: 'f' :: r => (Char.ofNat 12, r)
  | '\\' :: '0' :: r => (Char.ofNat 0, r)
  | '\\' :: c :: r => (c, r)
  | c :: r => (c, r)
  | [] => (' ', [])

partial def quoted (q : Char) (cs : List Char) (out : List Char := []) : List Char × List Char :=
  match cs with
  | [] => (out.reverse, [])
  | c :: r => if c = q then (out.reverse, r) else let (c, r) := escape cs; quoted q r (c :: out)

def digitOf (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87

def number (w : String) : Tok :=
  let l := w.toLower
  let hex := l.startsWith "0x"
  let digits := (if hex then l.drop 2 else l).toString.toList.takeWhile fun c => c.isDigit || (hex && 'a' ≤ c && c ≤ 'f')
  let n := digits.foldl (fun n c => n * (if hex then 16 else 10) + digitOf c) 0
  let suffix := l.drop ((if hex then 2 else 0) + digits.length)
  let u := suffix.contains 'u'
  if suffix.contains 'l' || n ≥ 2 ^ 32 then .num n 64 (!u && n < 2 ^ 63) else .num n 32 (!u && n < 2 ^ 31)

partial def lexLine (line : Nat) (cs : List Char) (out : Toks := []) : Toks :=
  match cs with
  | [] => out.reverse
  | c :: r =>
    if c.isWhitespace then lexLine line r out
    else if c = '/' && r.head? = some '/' then out.reverse
    else if c.isDigit then
      let w := cs.takeWhile isWord; lexLine line (cs.drop w.length) ((number (String.ofList w), line) :: out)
    else if isWord c then
      let w := cs.takeWhile isWord; lexLine line (cs.drop w.length) ((.id (String.ofList w), line) :: out)
    else if c = '"' then let (s, r) := quoted '"' r; lexLine line r ((.str (String.ofList s), line) :: out)
    else if c = '\'' then let (s, r) := quoted '\'' r; lexLine line r ((.num (s.headD ' ').toNat 32 true, line) :: out)
    else match ops.find? fun o => o.toList.isPrefixOf cs with
      | some o => lexLine line (cs.drop o.length) ((.op o, line) :: out)
      | none => lexLine line r ((.op (String.singleton c), line) :: out)

structure Macro where
  params : Option (List String)
  body : Toks

abbrev Macros := List (String × Macro)

/-- The arguments of a call whose bracket is open, and what stands behind it. -/
partial def arguments (ts : Toks) (depth : Nat := 0) (cur : Toks := []) (out : List Toks := []) : List Toks × Toks :=
  match ts with
  | [] => (out, [])
  | t :: r =>
    let more d := arguments r d (t :: cur) out
    match t.1 with
    | .op ")" => if depth = 0 then ((cur.reverse :: out).reverse, r) else more (depth - 1)
    | .op "(" | .op "[" | .op "{" => more (depth + 1)
    | .op "]" | .op "}" => more (depth - 1)
    | .op "," => if depth = 0 then arguments r 0 [] (cur.reverse :: out) else more depth
    | _ => more depth

partial def paste : Toks → Toks
  | (.id a, l) :: (.op "##", _) :: (.id b, _) :: r => paste ((.id (a ++ b), l) :: r)
  | t :: r => t :: paste r
  | [] => []

partial def expand (ms : Macros) (hide : List String) (ts : Toks) (out : Toks := []) : Toks :=
  match ts with
  | [] => out.reverse
  | (.id s, l) :: r =>
    match if hide.contains s then none else ms.lookup s with
    | none => expand ms hide r ((.id s, l) :: out)
    | some ⟨none, body⟩ => expand ms hide r ((expand ms (s :: hide) (body.map (·.1, l))).reverse ++ out)
    | some ⟨some ps, body⟩ => match r with
      | (.op "(", _) :: r' =>
        let (as, r') := arguments r'
        let plain := ps.zip as
        let full := plain.map fun (p, a) => (p, expand ms hide a)
        let rec put : Bool → Toks → Toks
          | _, [] => []
          | after, (.id x, _) :: t =>
            let next := match t with | (.op "##", _) :: _ => true | _ => false
            ((if after || next then plain else full).lookup x).getD [(.id x, l)] ++ put false t
          | _, (.op "##", _) :: t => (.op "##", l) :: put true t
          | _, t :: r => (t.1, l) :: put false r
        expand ms hide r' ((expand ms (s :: hide) (paste (put false body))).reverse ++ out)
      | _ => expand ms hide r ((.id s, l) :: out)
  | (.str a, l) :: (.str b, _) :: r => expand ms hide ((.str (a ++ b), l) :: r) out
  | t :: r => expand ms hide r (t :: out)

structure Pre where
  ms : Macros := []
  out : Array (Tok × Nat) := #[]
  pend : List Toks := []

def Pre.flush (p : Pre) : Pre := { p with out := p.out ++ (expand p.ms [] p.pend.reverse.flatten).toArray, pend := [] }

partial def joinLines : List (String × Nat) → List (String × Nat)
  | (a, n) :: (b, m) :: r =>
    if a.endsWith "\\" then joinLines (((a.dropEnd 1).toString ++ b, n) :: r) else (a, n) :: joinLines ((b, m) :: r)
  | l => l

def Pre.line (p : Pre) (l : String) (n : Nat) : Pre :=
  match lexLine n l.toList with
  | (.op "#", _) :: (.id "define", _) :: (.id m, _) :: r =>
    -- a macro has parameters if its bracket follows without a space
    let fn := ((((l.splitOn "define").drop 1).headD "").trimAsciiStart.toString.toList.drop m.length).head? = some '('
    let m' : Macro := if fn then match arguments (r.drop 1) with
        | (ps, b) => ⟨some (ps.filterMap fun | [(.id x, _)] => some x | _ => none), b⟩
      else ⟨none, r⟩
    let p := p.flush
    { p with ms := (m, m') :: p.ms }
  | (.op "#", _) :: (.id "undef", _) :: (.id m, _) :: _ => let p := p.flush; { p with ms := p.ms.filter (·.1 ≠ m) }
  | [] => p
  | ts => { p with pend := ts :: p.pend }

/-- The texts one behind the other; the lines of text `k` have the numbers from `10000 k` on. -/
def preprocess (texts : List String) : Array (Tok × Nat) :=
  let ls := texts.zipIdx.flatMap fun (t, k) => joinLines ((t.splitOn "\n").zipIdx (k * 10000))
  (ls.foldl (fun (p : Pre) (l, n) => p.line l n) {}).flush.out

inductive Ty
  | int (bits : Nat) (signed : Bool)
  | ptr (t : Ty)
  | arr (n : Nat) (t : Ty)
  | obj (s : String)
  | void
  deriving BEq, Repr, Inhabited

mutual
inductive E
  | num (n : Nat) (t : Ty)
  | str (s : String)
  | id (s : String)
  | un (o : String) (a : E)
  | bin (o : String) (a b : E)
  | asg (o : String) (a b : E)
  | inc (before : Bool) (up : Bool) (a : E)
  | cond (c a b : E)
  | call (f : E) (as : List E)
  | field (a : E) (f : String)
  | cast (t : Ty) (a : E)
  | size (t : Ty)
  | sizeE (a : E)
  | lit (t : Ty) (i : Init)
inductive Init
  | e (a : E)
  | l (as : List (Option String × Init))
end

instance : Inhabited E := ⟨.str ""⟩
instance : Inhabited Init := ⟨.l []⟩

structure Var where
  name : String
  ty : Ty
  init : Option Init
  still : Bool
deriving Inhabited

inductive S
  | expr (a : E)
  | decl (vs : List Var)
  | ite (c : E) (a : S) (b : Option S)
  | loop (init : List S) (c : Option E) (post : Option E) (body : S)
  | until (body : S) (c : E)
  | switch (a : E) (body : List S)
  | case (a : Option E)
  | brk
  | cont
  | ret (a : Option E)
  | block (l : List S)
  | at (line : Nat) (s : S)
deriving Inhabited

structure Fun where
  name : String
  params : List (String × Ty)
  ret : Ty
  inl : Bool
  body : List S
deriving Inhabited

structure Prog where
  recs : List (String × List (String × Ty)) := []
  enums : List (String × E) := []
  vars : List Var := []
  funs : List Fun := []

structure PS where
  ts : Array (Tok × Nat)
  i : Nat := 0
  types : List (String × Ty) := [("u8", .int 8 false), ("u16", .int 16 false), ("u32", .int 32 false), ("u64", .int 64 false), ("int", .int 32 true), ("char", .int 8 false), ("void", .void)]
  prog : Prog := {}
  anon : Nat := 0

abbrev P := StateT PS (Except String)

def peek (k : Nat := 0) : P Tok := do let s ← get; return (s.ts[s.i + k]?).elim (.op "end") (·.1)
def next : P Tok := modifyGet fun s => ((s.ts[s.i]?).elim (.op "end") (·.1), { s with i := s.i + 1 })
def lineNo : P Nat := do let s ← get; return (s.ts[s.i]?).elim 0 (·.2)
def bad {α : Type} (m : String) : P α := do throw s!"line {← lineNo}: {m}, at {repr (← peek)} {repr (← peek 1)}"
def isOp (o : String) : P Bool := return (← peek) == .op o
def tryOp (o : String) : P Bool := do if ← isOp o then discard next; return true else return false
def need (o : String) : P Unit := do unless ← tryOp o do bad s!"expected {o}"
def tryId (o : String) : P Bool := do if (← peek) == .id o then discard next; return true else return false
def name : P String := do match ← next with | .id s => return s | _ => bad "expected a name"

def isType (k : Nat := 0) : P Bool := do
  match ← peek k with
  | .id s => return ["const", "static", "inline", "struct", "union", "enum", "typedef"].contains s || ((← get).types.lookup s).isSome
  | _ => return false

def levels : List (List String) := [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]
def assigns : List String := ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="]

structure Spec where
  ty : Ty
  still : Bool := false
  tdef : Bool := false
  inl : Bool := false
deriving Inhabited

partial def skipParens : P Unit := do
  need "("
  let mut d := 1
  while d > 0 do
    match ← next with
    | .op "(" => d := d + 1
    | .op ")" => d := d - 1
    | .op "end" => bad "end of file"
    | _ => pure ()

/-- The value of a constant that the size of an array rests on. -/
partial def constant (p : Prog) : E → Except String Nat
  | .num n _ => return n
  | .id s => match p.enums.lookup s with | some e => constant p e | none => throw s!"no constant {s}"
  | .bin o a b => do
    let x ← constant p a; let y ← constant p b
    match o with
    | "+" => return x + y | "-" => return x - y | "*" => return x * y | "/" => return x / y
    | "<<" => return x <<< y | ">>" => return x >>> y | "|" => return x ||| y
    | _ => throw s!"constant {o}"
  | .un "-" a => return 2 ^ 32 - (← constant p a)
  | .cast _ a => constant p a
  | .sizeE (.id a) => match p.vars.find? (·.name = a) with
    | some { ty := .arr n _, .. } => return n
    | _ => throw s!"size of {a}"
  | .sizeE (.un "*" (.bin "+" (.id _) (.num 0 _))) => return 1
  | _ => throw "no constant"

def sized (t : Ty) (i : Option Init) : Ty :=
  match t, i with
  | .arr 0 t, some (.l l) => .arr l.length t
  | .arr 0 t, some (.e (.str s)) => .arr (s.length + 1) t
  | t, _ => t

mutual
partial def spec : P Spec := do
  let mut s : Spec := { ty := .void }
  let mut got := false
  repeat
    match ← peek with
    | .id "const" => discard next
    | .id "inline" => discard next; s := { s with inl := true }
    | .id "static" => discard next; s := { s with still := true }
    | .id "typedef" => discard next; s := { s with tdef := true }
    | .id "enum" =>
      discard next
      if !(← isOp "{") then discard name
      need "{"
      let mut last : Option E := none
      while !(← tryOp "}") do
        let n ← name
        let v ← if ← tryOp "=" then ternary else match last with
          | none => pure (.num 0 (.int 32 true))
          | some e => pure (.bin "+" e (.num 1 (.int 32 true)))
        let v ← match constant (← get).prog v with
          | .ok n => pure (E.num n (.int (if n < 2 ^ 32 then 32 else 64) (n < 2 ^ 31)))
          | .error m => bad m
        last := some v
        modify fun s => { s with prog := { s.prog with enums := (n, v) :: s.prog.enums } }
        discard (tryOp ",")
      got := true; s := { s with ty := .int 32 true }
    | .id "struct" | .id "union" =>
      discard next
      let n ← if ← isOp "{" then modifyGet fun s => (s!"#{s.anon}", { s with anon := s.anon + 1 }) else name
      if ← tryOp "{" then
        let mut fs := []
        while !(← tryOp "}") do
          let t ← spec
          if ← tryOp ";" then
            if let .obj r := t.ty then fs := fs ++ ((← get).prog.recs.lookup r).getD []
          else
            repeat
              let (x, ty, _) ← declarator t.ty
              fs := fs ++ [(x, ty)]
              if !(← tryOp ",") then break
            need ";"
        modify fun s => { s with prog := { s.prog with recs := (n, fs) :: s.prog.recs } }
      got := true; s := { s with ty := .obj n }
    | .id x =>
      if got then break
      match (← get).types.lookup x with
      | some t => discard next; got := true; s := { s with ty := t }
      | none => bad "expected a type"
    | _ => break
  return s

/-- Name, type and, for a function, its parameters. An array without a size has size 0 here. -/
partial def declarator (t : Ty) : P (String × Ty × Option (List (String × Ty))) := do
  let mut t := t
  repeat
    if ← tryOp "*" then t := .ptr t
    else if ← tryId "const" then pure ()
    else break
  if (← isOp "(") && (← peek 1) == .op "*" then
    discard next; discard next
    let n ← name; need ")"; skipParens
    return (n, .ptr .void, none)
  let n ← match ← peek with | .id s => discard next; pure s | _ => pure ""
  if ← tryOp "(" then
    let mut ps := []
    if (← peek) == .id "void" && (← peek 1) == .op ")" then discard next
    while !(← tryOp ")") do
      let s ← spec
      let (x, ty, _) ← declarator s.ty
      ps := ps ++ [(x, match ty with | .arr _ t => .ptr t | t => t)]
      discard (tryOp ",")
    return (n, t, some ps)
  let mut ds := []
  while ← tryOp "[" do
    if ← tryOp "]" then ds := 0 :: ds
    else
      let e ← ternary; need "]"
      match constant (← get).prog e with
      | .ok n => ds := n :: ds
      | .error m => bad m
  return (n, ds.foldl (fun t n => .arr n t) t, none)

partial def init : P Init := do
  if ← tryOp "{" then
    let mut l := []
    while !(← tryOp "}") do
      let f ← if ← tryOp "." then let f ← name; need "="; pure (some f) else pure none
      l := (f, ← init) :: l
      discard (tryOp ",")
    return .l l.reverse
  else return .e (← assign)

partial def expr : P E := do
  let mut a ← assign
  while ← tryOp "," do a := .bin "," a (← assign)
  return a

partial def assign : P E := do
  let a ← ternary
  if let .op o ← peek then if assigns.contains o then
    discard next
    return .asg (o.dropEnd 1).toString a (← assign)
  return a

partial def ternary : P E := do
  let c ← binary levels
  if ← tryOp "?" then
    let a ← expr; need ":"
    return .cond c a (← ternary)
  return c

partial def binary : List (List String) → P E
  | [] => unary
  | l :: ls => do
    let mut a ← binary ls
    repeat
      match ← peek with
      | .op o => if l.contains o then discard next; a := .bin o a (← binary ls) else break
      | _ => break
    return a

partial def unary : P E := do
  match ← peek with
  | .op "++" => discard next; return .inc true true (← unary)
  | .op "--" => discard next; return .inc true false (← unary)
  | .op o =>
    if ["*", "&", "-", "+", "!", "~"].contains o then discard next; return .un o (← unary)
    if o = "(" && (← isType 1) then
      discard next
      let s ← spec
      let (_, t, _) ← declarator s.ty
      need ")"
      if ← isOp "{" then return ← postfixes (.lit t (← init))
      return .cast t (← unary)
    postfixes (← primary)
  | .id "sizeof" =>
    discard next
    if (← isOp "(") && (← isType 1) then
      discard next
      let s ← spec
      let (_, t, _) ← declarator s.ty
      need ")"; return .size t
    return .sizeE (← unary)
  | _ => postfixes (← primary)

partial def primary : P E := do
  match ← peek with
  | .num n b s => discard next; return .num n (.int b s)
  | .str s => discard next; return .str s
  | .id s => discard next; return .id s
  | .op "(" => discard next; let e ← expr; need ")"; return e
  | _ => bad "expected an expression"

partial def postfixes (a : E) : P E := do
  match ← peek with
  | .op "[" => discard next; let i ← expr; need "]"; postfixes (.un "*" (.bin "+" a i))
  | .op "." => discard next; postfixes (.field a (← name))
  | .op "->" => discard next; postfixes (.field (.un "*" a) (← name))
  | .op "++" => discard next; postfixes (.inc false true a)
  | .op "--" => discard next; postfixes (.inc false false a)
  | .op "(" =>
    discard next
    let mut as := []
    while !(← tryOp ")") do as := (← assign) :: as; discard (tryOp ",")
    postfixes (.call a as.reverse)
  | _ => return a
end

partial def declares : P (List Var) := do
  let s ← spec
  let mut vs := []
  while !(← tryOp ";") do
    let (n, t, _) ← declarator s.ty
    let i ← if ← tryOp "=" then some <$> init else pure none
    vs := vs ++ [{ name := n, ty := sized t i, init := i, still := s.still }]
    discard (tryOp ",")
  return vs

partial def stmt : P S := do
  let l ← lineNo
  let body : P S := do
    match ← peek with
    | .op "{" => discard next; return .block (← stmts)
    | .op ";" => discard next; return .block []
    | .id "if" =>
      discard next; need "("; let c ← expr; need ")"
      let a ← stmt
      return .ite c a (← if ← tryId "else" then some <$> stmt else pure none)
    | .id "while" => discard next; need "("; let c ← expr; need ")"; return .loop [] (some c) none (← stmt)
    | .id "do" =>
      discard next
      let b ← stmt
      unless ← tryId "while" do bad "expected while"
      need "("; let c ← expr; need ")"; need ";"
      return .until b c
    | .id "for" =>
      discard next; need "("
      let i ← if ← isType then (fun v => [S.decl v]) <$> declares else if ← tryOp ";" then pure [] else do let e ← expr; need ";"; pure [.expr e]
      let c ← if ← isOp ";" then pure none else some <$> expr
      need ";"
      let p ← if ← isOp ")" then pure none else some <$> expr
      need ")"
      return .loop i c p (← stmt)
    | .id "switch" => discard next; need "("; let e ← expr; need ")"; need "{"; return .switch e (← stmts)
    | .id "case" => discard next; let e ← ternary; need ":"; return .case (some e)
    | .id "default" => discard next; need ":"; return .case none
    | .id "break" => discard next; need ";"; return .brk
    | .id "continue" => discard next; need ";"; return .cont
    | .id "return" => discard next; let e ← (do if ← isOp ";" then pure none else some <$> expr); need ";"; return .ret e
    | _ => if ← isType then return .decl (← declares) else let e ← expr; need ";"; return .expr e
  return .at l (← body)
where
  stmts : P (List S) := do
    let mut l := []
    while !(← tryOp "}") do l := (← stmt) :: l
    return l.reverse

partial def program : P Unit := do
  repeat
    if ← isOp "end" then break
    let s ← spec
    if ← tryOp ";" then continue
    repeat
      let (n, t, ps) ← declarator s.ty
      if s.tdef then modify fun st => { st with types := (n, t) :: st.types }
      else if let some ps := ps then
        need "{"
        let l ← stmt.stmts
        modify fun st => { st with prog := { st.prog with funs := ⟨n, ps, t, s.inl, l⟩ :: st.prog.funs } }
        break
      else
        let i ← if ← tryOp "=" then some <$> init else pure none
        modify fun st => { st with prog := { st.prog with vars := { name := n, ty := sized t i, init := i, still := true } :: st.prog.vars } }
      if ← tryOp ";" then break
      need ","

def parse (texts : List String) : Except String Prog := do
  let (_, s) ← program.run { ts := preprocess texts }
  let names := (s.prog.enums.map (·.1) ++ s.prog.vars.map (·.name) ++ s.prog.funs.map (·.name) ++ s.prog.recs.map (·.1)).mergeSort (· ≤ ·)
  if let some (x, _) := (names.zip (names.drop 1)).find? fun (x, y) => x = y then throw s!"{x} is defined twice"
  return { s.prog with vars := s.prog.vars.reverse, funs := s.prog.funs.reverse }

end Soulgem.Front
