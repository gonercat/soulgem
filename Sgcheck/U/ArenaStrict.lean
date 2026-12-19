module

public import Sgcheck.U.Outcome
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! Kernel checks outside Spec_K's admission (environment.cpp, type_checker.cpp); a hit turns exit 0 into 2. -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK

abbrev LSubst := List (Name × Level)

def substL (σ : LSubst) : Level → Level
  | .param p => (σ.lookup p).getD (.param p)
  | .succ a => .succ (substL σ a)
  | .max a b => .max (substL σ a) (substL σ b)
  | .imax a b => .imax (substL σ a) (substL σ b)
  | l => l

/-- Zero for every value of its parameters. -/
def semZero : Level → Bool
  | .zero => true
  | .max a b => semZero a && semZero b
  | .imax _ b => semZero b
  | _ => false

def maybeZero : Level → Bool
  | .zero | .param _ | .mvar _ => true
  | .succ _ => false
  | .max a b => maybeZero a && maybeZero b
  | .imax _ b => maybeZero b

def lpsOf : Declaration → List (List Name)
  | .axiomDecl v => [v.levelParams]
  | .defnDecl v => [v.levelParams]
  | .thmDecl v => [v.levelParams]
  | .opaqueDecl v => [v.levelParams]
  | .inductDecl lps _ _ _ => [lps]
  | .mutualDefnDecl vs => vs.map (·.levelParams)
  | .quotDecl => []

def typesOf : Declaration → List (Name × List Name × Expr)
  | .axiomDecl v => [(v.name, v.levelParams, v.type)]
  | .defnDecl v => [(v.name, v.levelParams, v.type)]
  | .thmDecl v => [(v.name, v.levelParams, v.type)]
  | .opaqueDecl v => [(v.name, v.levelParams, v.type)]
  | .inductDecl lps _ ts _ => ts.flatMap fun t => (t.name, lps, t.type) :: t.ctors.map fun c => (c.name, lps, c.type)
  | .mutualDefnDecl vs => vs.map fun v => (v.name, v.levelParams, v.type)
  | .quotDecl => []

def looseBVar : Expr → Nat → Bool
  | .bvar i, k => i == k
  | .app f a, k => looseBVar f k || looseBVar a k
  | .lam _ t b _, k | .forallE _ t b _, k => looseBVar t k || looseBVar b (k + 1)
  | .letE _ t v b _, k => looseBVar t k || looseBVar v k || looseBVar b (k + 1)
  | .mdata _ e, k | .proj _ _ e, k => looseBVar e k
  | _, _ => false

def sortAfter : Expr → Nat → Option Level
  | .forallE _ _ b _, n + 1 => sortAfter b n
  | .mdata _ e, n => sortAfter e n
  | .sort l, 0 => some l
  | _, _ => none

def sortRes : Expr → Option Level
  | .forallE _ _ b _ => sortRes b
  | .sort l => some l
  | _ => none

abbrev Tys := Std.HashMap Name (List Name × Expr)

/-- A de Bruijn context entry: a binder of type `t`, or a variable standing for `v`; each read in its own context. -/
inductive Ent where
  | ty (t : Expr) (σ : LSubst) (env : List Ent)
  | val (v : Expr) (σ : LSubst) (env : List Ent)

def propHead (tys : Tys) : Nat → Expr → Nat → LSubst → List Ent → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, h, n, σ, env =>
    match h with
    | .const c ls => (tys.get? c).any fun (ps, ty) => ps.length == ls.length &&
        (sortAfter ty n).any fun l => semZero (substL (ps.zip (ls.map (substL σ))) l)
    | .bvar k => match env[k]? with
      | some (.ty t σ' _) => (sortAfter t n).any fun l => semZero (substL σ' l)
      | some (.val v σ' env') => propHead tys fuel v.getAppFn (n + v.getAppNumArgs) σ' env'
      | none => false
    | .mdata _ e => propHead tys fuel e.getAppFn (n + e.getAppNumArgs) σ env
    | .forallE _ t b _ => n == 0 && propHead tys fuel b.getAppFn b.getAppNumArgs σ (.ty t σ env :: env)
    | _ => false

def certainlyProp (tys : Tys) (e : Expr) (σ : LSubst) (env : List Ent) : Bool :=
  propHead tys 1000 e.getAppFn e.getAppNumArgs σ env

structure StructInfo where
  ctor : Name
  lps : List Name
  np : Nat
  sty : Expr
  cty : Expr

def depBefore (np i : Nat) : Nat → Expr → Bool
  | j, .forallE _ _ b _ => j < np + i && ((np ≤ j && looseBVar b 0) || depBefore np i (j + 1) b)
  | _, _ => true

/-- `infer_proj` on a proposition: no non-proposition field before field `i` that later fields depend on. -/
def projFault (tys : Tys) (s : StructInfo) (i : Nat) (ls : List Level) (args : Array Ent) (σT : LSubst) :
    Bool :=
  let σS := s.lps.zip (ls.map (substL σT))
  if !(sortRes s.sty).any (fun l => semZero (substL σS l)) then false
  else if args.size < s.np then true
  else go σS 0 [] s.cty
where
  go (σS : LSubst) : Nat → List Ent → Expr → Bool
    | j, env, .forallE _ t b _ =>
      if j < s.np then match args[j]? with
        | some a => go σS (j + 1) (a :: env) b
        | none => true
      else if j == s.np + i then false
      else (looseBVar b 0 && !certainlyProp tys t σS env) || go σS (j + 1) (.ty t σS env :: env) b
    | _, _, _ => true

abbrev Vals := Std.HashMap Name (List Name × Expr)

abbrev Prj := Std.HashMap Name (Name × Nat)

structure Spine where
  e : Expr
  σ : LSubst
  env : List Ent
  args : List Ent

def whnfFuel : Nat := 100000

/-- Head normal form by beta, zeta, delta on definitions and let values, and `reduce_proj`. -/
def whnfS (vals : Vals) (prj : Prj) : Nat → Spine → Spine
  | 0, s => s
  | fuel + 1, s@⟨e, σ, env, args⟩ =>
    match e, args with
    | .app f a, _ => whnfS vals prj fuel ⟨f, σ, env, .val a σ env :: args⟩
    | .mdata _ e', _ => whnfS vals prj fuel ⟨e', σ, env, args⟩
    | .lam _ _ b _, a :: as => whnfS vals prj fuel ⟨b, σ, a :: env, as⟩
    | .letE _ _ v b _, _ => whnfS vals prj fuel ⟨b, σ, .val v σ env :: env, args⟩
    | .bvar k, _ => match env[k]? with
      | some (.val v σ' env') => whnfS vals prj fuel ⟨v, σ', env', args⟩
      | _ => s
    | .const c ls, _ => match vals.get? c with
      | some (ps, v) =>
        if ps.length == ls.length then whnfS vals prj fuel ⟨v, ps.zip (ls.map (substL σ)), [], args⟩ else s
      | none => s
    | .proj S j x, _ => match prj.get? S with
      | some (c, np) => match whnfS vals prj fuel ⟨x, σ, env, []⟩ with
        | ⟨.const c' _, _, _, xs⟩ => match c' == c, xs[np + j]? with
          | true, some (.val v σ' env') => whnfS vals prj fuel ⟨v, σ', env', args⟩
          | _, _ => s
        | _ => s
      | none => s
    | _, _ => s

def instPi (vals : Vals) (prj : Prj) (t : Spine) : List Ent → Option Spine
  | [] => some t
  | a :: as => match whnfS vals prj whnfFuel t with
    | ⟨.forallE _ _ b _, σ, env, []⟩ => instPi vals prj ⟨b, σ, a :: env, []⟩ as
    | _ => none

/-- The type of `s`, read off its head binder, constant or projection (`infer_proj`) after beta and zeta. -/
def typeOf? (tys : Tys) (vals : Vals) (prj : Prj) (ind : Std.HashMap Name StructInfo) : Nat → Spine → Option Spine
  | 0, _ => none
  | fuel + 1, s =>
    let ⟨h, σ, env, args⟩ := whnfS {} {} whnfFuel s
    let ty? : Option Spine := match h with
      | .bvar k => match env[k]? with
        | some (.ty t σ' env') => some ⟨t, σ', env', []⟩
        | _ => none
      | .const c ls => (tys.get? c).bind fun (ps, t) =>
        if ps.length == ls.length then some ⟨t, ps.zip (ls.map (substL σ)), [], []⟩ else none
      | .proj S i e => do
        let si ← ind.get? S
        let tE ← typeOf? tys vals prj ind fuel ⟨e, σ, env, []⟩
        let ⟨.const S' ls, σT, _, targs⟩ := whnfS vals prj whnfFuel tE | none
        guard (S' == S && si.lps.length == ls.length && si.np ≤ targs.length)
        let earlier := (List.range i).map fun j => Ent.val (.proj S j e) σ env
        let rest ← instPi vals prj ⟨si.cty, si.lps.zip (ls.map (substL σT)), [], []⟩
          (targs.take si.np ++ earlier)
        let ⟨.forallE _ t _ _, σ', env', []⟩ := whnfS vals prj whnfFuel rest | none
        some ⟨t, σ', env', []⟩
      | _ => none
    ty?.bind (instPi vals prj · args)

/-- Nesting depth `typeOf?` follows through projections of projections. -/
def typeOfDepth : Nat := 256

def projScanBudget : Nat := 50000000

/-- A clause site: the clause (the grouping key) and where it fires. -/
abbrev Site := String × String

def projSites (d : Dec) (tys : Tys) (vals : Vals) (ind : Std.HashMap Name StructInfo) : Array Site := Id.run do
  let unsafeAt (S : Name) (i : Nat) : Bool := match ind.get? S with
    | some s => (sortRes s.sty).any maybeZero && depBefore s.np i 0 s.cty
    | none => true
  let mut sus : Array Bool := Array.mkEmpty d.snodes.size
  for i in [0:d.snodes.size] do
    let nd := d.snodes[i]!
    let got (j : Nat) := sus[j]?.getD false
    sus := sus.push <| match nd with
      | .proj S i e => unsafeAt S i || got e
      | .app f a | .lam _ f a _ | .pi _ f a _ => got f || got a
      | .letE _ t v b _ => got t || got v || got b
      | _ => false
  let prj : Prj := ind.fold (init := {}) fun m S s => m.insert S (s.ctor, s.np)
  let mut work : Array (Nat × Nat × List Ent) :=
    (List.range d.eids.size).foldl (init := #[]) fun w n => (d.eids[n]?.getD #[]).foldl (fun w i => w.push (n, i, [])) w
  let mut sites : Array Site := #[]
  for _ in [0:projScanBudget] do
    let some (n, id, env) := work.back? | return sites
    work := work.pop
    unless sus[id]?.getD false do continue
    let at_ := s!"at {n} {(d.out[n]?.map declNamesK).getD []}"
    match d.snodes[id]? with
    | some (.app f a) => work := (work.push (n, f, env)).push (n, a, env)
    | some (.lam _ t b _) | some (.pi _ t b _) =>
      work := (work.push (n, t, env)).push (n, b, .ty d.exprs[t]! [] env :: env)
    | some (.letE _ t v b _) =>
      work := ((work.push (n, t, env)).push (n, v, env)).push (n, b, .val d.exprs[v]! [] env :: env)
    | some (.proj S i e) =>
      work := work.push (n, e, env)
      unless unsafeAt S i do continue
      let why? : Option String := match ind.get? S with
        | none => some s!"no one-constructor {S}"
        | some s => match typeOf? tys vals prj ind typeOfDepth ⟨d.exprs[e]!, [], env, []⟩ with
          | none => some "struct type not read"
          | some tT =>
            let ⟨T, σT, _, targs⟩ := whnfS vals prj whnfFuel tT
            match T with
            | .const S' ls =>
              if S' != S then some s!"struct type headed by {S'}"
              else if projFault tys s i ls targs.toArray σT then some "a dependent non-proposition field before it"
              else none
            | _ => some s!"struct type headed by {T.ctorName}"
      if let some why := why? then sites := sites.push (s!"projection {i} of {S}: {why}", at_)
    | _ => pure ()
  return sites.push (s!"projection scan over {projScanBudget} steps", "")

/-- First entry with a repeated universe parameter (environment.cpp `check_duplicated_univ_params`). -/
def dupLevels? (d : Dec) : Option (Nat × List Name) :=
  (List.range d.out.size).findSome? fun n => d.out[n]?.bind fun k =>
    if (lpsOf k.decl).any (fun lps => !decide lps.Nodup) then some (n, declNamesK k) else none

theorem dupLevels?_witness {d : Dec} {n : Nat} {ns : List Name} (h : dupLevels? d = some (n, ns)) :
    ∃ k, d.out[n]? = some k ∧ ∃ lps ∈ lpsOf k.decl, ¬ lps.Nodup := by
  unfold dupLevels? at h
  obtain ⟨n', -, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k, hk, hif⟩ := Option.bind_eq_some_iff.1 hf
  split at hif
  · rename_i hany
    cases hif
    obtain ⟨lps, hl, hnd⟩ := List.any_eq_true.1 hany
    exact ⟨k, hk, lps, hl, by simpa using hnd⟩
  · cases hif

def valsOf (d : Dec) : Vals := d.out.foldl (init := {}) fun m k => match k.decl with
  | .defnDecl v => m.insert v.name (v.levelParams, v.value)
  | .mutualDefnDecl vs => vs.foldl (init := m) fun m v => m.insert v.name (v.levelParams, v.value)
  | _ => m

def tysOf (d : Dec) : Tys := d.out.foldl (init := {}) fun m k =>
  (typesOf k.decl).foldl (init := m) fun m (n, ps, t) => m.insert n (ps, t)

def structsOf (d : Dec) : Std.HashMap Name StructInfo := d.out.foldl (init := {}) fun m k =>
  match k.decl with
  | .inductDecl lps np ts _ => ts.foldl (init := m) fun m t =>
    match t.ctors with
    | [c] => m.insert t.name { ctor := c.name, lps, np, sty := t.type, cty := c.type }
    | _ => m
  | _ => m

def kernelSites (d : Dec) : Array Site := Id.run do
  let mut names : Std.HashSet Name := {}
  let mut sites : Array Site := #[]
  for k in d.out do
    for n in if k.decl matches .quotDecl then [] else declNamesK k do
      if names.contains n then sites := sites.push ("declared twice", toString n)
      names := names.insert n
  sites ++ projSites d (tysOf d) (valsOf d) (structsOf d)

def inductivePrefix : ByteArray := "{\"inductive\"".toUTF8

def sortTail (vals : Vals) : Nat → Expr → Option Level
  | 0, _ => none
  | n + 1, e => match e.headBeta with
    | .forallE _ _ b _ => sortTail vals n b
    | .sort l => some l
    | .mdata _ e => sortTail vals n e
    | e => match e.getAppFn with
      | .const c ls => (vals.get? c).bind fun (ps, v) =>
        if ps.length == ls.length then sortTail vals n ((v.instantiateLevelParams ps ls).beta e.getAppArgs)
        else none
      | _ => none

/-- `Rd.inductiveMeta` with the K flag derived from the type's sort after delta (`init_K_target`). -/
def inductiveMetaA (vals : Vals) (d : JV) : DM (Option Site) := do
  let tjs ← Rd.arr d "types"
  let some t0 := tjs[0]? | return some ("inductive record with no type", "")
  let (lps, np, all0) := ((← Rd.names t0 "levelParams"), (← Rd.nat t0 "numParams"), (← Rd.names t0 "all"))
  let site (what : String) : Option Site :=
    some (s!"inductive: exported {what} header differs from the kernel's", toString all0)
  let mut tys : Array (Name × Expr × List Name) := #[]
  for t in tjs do
    unless (← Rd.names t "levelParams") == lps && (← Rd.nat t "numParams") == np
      && (← Rd.names t "all") == all0 do
      return site "type"
    tys := tys.push ((← Rd.name t "name"), (← Rd.expr t "type"), (← Rd.names t "ctors"))
  let mut arity : Array Nat := #[]
  for c in ← Rd.arr d "ctors" do
    let (n, ty) := ((← Rd.name c "name"), (← Rd.expr c "type"))
    let some (T, _, cs) := tys.find? (·.2.2.contains n) | return site "constructor"
    unless (← Rd.name c "induct") == T && (← Rd.nat c "cidx") == cs.findIdx (· == n)
      && (← Rd.names c "levelParams") == lps && (← Rd.nat c "numParams") == np
      && (← Rd.nat c "numFields") + np == Rd.piArity ty do return site "constructor"
    arity := arity.push (Rd.piArity ty)
  let rs ← Rd.arr d "recs"
  let nMin ← rs.foldlM (fun s r => return s + (← Rd.arr r "rules").size) 0
  let k? : Option Bool := match tys.toList, arity.toList with
    | [(_, ty, _)], [a] => if rs.size == 1 && a == np then (sortTail vals 10000 ty).map semZero else some false
    | _, _ => some false
  for r in rs do
    unless (← Rd.nat r "numParams") == np && (← Rd.nat r "numMotives") == rs.size
      && (← Rd.nat r "numMinors") == nMin
      && (← Rd.names r "all") == all0 && some (← Rd.bool r "k") == k?
      && np + rs.size + nMin + (← Rd.nat r "numIndices") + 1 == Rd.piArity (← Rd.expr r "type") do
      return site "recursor"
  return none

/-- `inductiveMetaA` over every `inductive` line; every inductive record of `dec.out` must be read. -/
def inductiveMetaSites (path : System.FilePath) (dec : Dec) : IO (Array Site) := do
  let vals := valsOf dec
  let h ← IO.FS.Handle.mk path .read
  let mut rest : ByteArray := .empty
  let mut seen := 0
  let mut eof := false
  let mut sites : Array Site := #[]
  while !eof do
    let chunk ← h.read chunkBytes
    eof := chunk.isEmpty
    let buf := rest ++ chunk
    let mut st := 0
    while st < buf.size do
      let j := (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat
      if j ≥ buf.size && !eof then break
      let st0 := st
      st := j + 1
      unless (buf.extract st0 (st0 + inductivePrefix.size)).data == inductivePrefix.data do continue
      seen := seen + 1
      let site? : Option Site := match JV.parse (buf.extract st0 j) with
        | .error _ => some ("inductive line not parsed", "")
        | .ok v => match v.getObjVal? "inductive" with
          | .error _ => some ("inductive line without its record", "")
          | .ok d => match (inductiveMetaA vals d).run dec with
            | .ok (r, _) => r
            | .error e => some (s!"inductive: {e}", "")
      if let some x := site? then sites := sites.push x
    rest := if st < buf.size then buf.extract st buf.size else .empty
  let want := dec.out.foldl (fun n k => if k.decl matches .inductDecl .. then n + 1 else n) 0
  if seen != want then sites := sites.push (s!"{seen} inductive lines read of {want} inductive records", "")
  return sites

end Sgcheck.U.Sweep
