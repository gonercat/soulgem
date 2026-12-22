module

public import Sgcheck.U.Outcome
public import Reach.Top
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! Kernel checks outside Spec_K's admission (environment.cpp, type_checker.cpp); a hit turns exit 0 into 2. -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK Soulgem.Spec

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

def prjOf (ind : Std.HashMap Name StructInfo) : Prj := ind.fold (init := {}) fun m S s => m.insert S (s.ctor, s.np)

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
  let prj := prjOf ind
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
  (typesOf k.decl ++ k.recs.map fun r => (r.name, r.lps, r.type)).foldl (init := m) fun m (n, ps, t) => m.insert n (ps, t)

def structsOf (d : Dec) : Std.HashMap Name StructInfo := d.out.foldl (init := {}) fun m k =>
  match k.decl with
  | .inductDecl lps np ts _ => ts.foldl (init := m) fun m t =>
    match t.ctors with
    | [c] => m.insert t.name { ctor := c.name, lps, np, sty := t.type, cty := c.type }
    | _ => m
  | _ => m

def kernelSites (d : Dec) : Array Site := Id.run do
  let mut names : Std.HashSet Name := if d.out.any (·.decl matches .quotDecl) then .ofList quotNamesK else {}
  let mut sites : Array Site := #[]
  for k in d.out do
    for n in if k.decl matches .quotDecl then [] else declNamesK k do
      if names.contains n then sites := sites.push ("declared twice", toString n)
      names := names.insert n
  sites ++ projSites d (tysOf d) (valsOf d) (structsOf d)

def unsafeAxioms (d : Dec) : List Name := d.out.toList.filterMap fun k => match k.decl with
  | .axiomDecl v => if v.isUnsafe && !Transfer.keptEntry k then some v.name else none
  | _ => none

def inductivePrefix : ByteArray := "{\"inductive\"".toUTF8

def quotPrefix : ByteArray := "{\"quot\"".toUTF8

def startsAt (b p : ByteArray) (i : Nat) : Bool :=
  i + p.size ≤ b.size && Nat.all p.size fun k _ => b.get! (i + k) == p.get! k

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

/-- inductive.cpp `init_elim_level`: the recursor's own universe parameter, the first of `u, u_1, ..` not in `lps`. -/
def elimName (lps : List Name) : Name :=
  ((`u :: (List.range lps.length).map (Name.appendIndexAfter `u <| · + 1)).find? (!lps.contains ·)).getD `u

def recLevels (lps : List Name) (large? : Option Bool) (ls : List Name) : Bool :=
  (large? != some true && ls == lps) || (large? != some false && ls == elimName lps :: lps)

/-- The kernel's header checks of an inductive record, with the K flag from the type's sort after delta (`init_K_target`). -/
def inductiveMetaA (vals : Vals) (d : JV) : DM (Option Site) := do
  let tjs ← Rd.arr d "types"
  let some t0 := tjs[0]? | return some ("inductive record with no type", "")
  let (lps, np, all0) := ((← Rd.names t0 "levelParams"), (← Rd.nat t0 "numParams"), (← Rd.names t0 "all"))
  let site (what : String) : Option Site :=
    some (s!"inductive: exported {what} header differs from the kernel's", toString all0)
  let uns ← Rd.bool t0 "isUnsafe"
  let mut tys : Array (Name × Expr × List Name) := #[]
  for t in tjs do
    unless (← Rd.names t "levelParams") == lps && (← Rd.nat t "numParams") == np
      && (← Rd.names t "all") == all0 && (← Rd.bool t "isUnsafe") == uns do
      return site "type"
    tys := tys.push ((← Rd.name t "name"), (← Rd.expr t "type"), (← Rd.names t "ctors"))
  let mut arity : Array Nat := #[]
  for c in ← Rd.arr d "ctors" do
    let (n, ty) := ((← Rd.name c "name"), (← Rd.expr c "type"))
    let some (T, _, cs) := tys.find? (·.2.2.contains n) | return site "constructor"
    unless (← Rd.name c "induct") == T && (← Rd.nat c "cidx") == cs.findIdx (· == n)
      && (← Rd.names c "levelParams") == lps && (← Rd.nat c "numParams") == np
      && (← Rd.nat c "numFields") + np == Rd.piArity ty && (← Rd.bool c "isUnsafe") == uns do
      return site "constructor"
    arity := arity.push (Rd.piArity ty)
  let rs ← Rd.arr d "recs"
  let large? ← if (t0.getObjVal? "hasLargeElim").toOption.isSome then some <$> Rd.bool t0 "hasLargeElim" else pure none
  let small := large? == some false
  let nMin ← rs.foldlM (fun s r => return s + (← Rd.arr r "rules").size) 0
  let k? : Option Bool ← if (t0.getObjVal? "isK").toOption.isSome then pure (some (← Rd.bool t0 "isK")) else
    pure <| match tys.toList, arity.toList with
    | [(_, ty, _)], [a] => if rs.size == 1 && a == np then (sortTail vals 10000 ty).map semZero else some false
    | _, _ => some false
  for r in rs do
    let nMin ← if small then Rd.nat r "numMinors" else pure nMin
    unless (← Rd.nat r "numParams") == np && (← Rd.nat r "numMotives") == rs.size
      && (← Rd.nat r "numMinors") == nMin
      && (← Rd.names r "all") == all0 && some (← Rd.bool r "k") == k? && (!uns || (← Rd.bool r "isUnsafe"))
      && recLevels lps large? (← Rd.names r "levelParams")
      && np + rs.size + nMin + (← Rd.nat r "numIndices") + 1 == Rd.piArity (← Rd.expr r "type") do
      return site "recursor"
  return none

def lvlNotZero : Level → Bool
  | .succ _ => true
  | .max a b => lvlNotZero a || lvlNotZero b
  | .imax _ b => lvlNotZero b
  | _ => false

def lvlToZero : Level → Bool
  | .zero => true
  | .max a b => lvlToZero a && lvlToZero b
  | .imax _ b => lvlToZero b
  | _ => false

/-- The Π count and sort of a type, read as `check_inductive_types` reads it (whnf by delta and beta). -/
def piSort (vals : Vals) : Nat → Nat → Expr → Option (Nat × Level)
  | 0, _, _ => none
  | f + 1, n, e => match e.headBeta with
    | .forallE _ _ b _ => piSort vals f (n + 1) b
    | .sort l => some (n, l)
    | .mdata _ e => piSort vals f n e
    | .letE _ _ v b _ => piSort vals f n (b.instantiate1 v)
    | e => match e.getAppFn with
      | .const c ls => (vals.get? c).bind fun (ps, v) =>
        if ps.length == ls.length then piSort vals f n ((v.instantiateLevelParams ps ls).beta e.getAppArgs) else none
      | _ => none

/-- inductive.cpp `is_rec`: a block type in a binder domain of a constructor type. -/
def blockIsRec (ns : List Name) (ctys : List Expr) : Bool :=
  ctys.any fun t => go t
where go : Expr → Bool
  | .forallE _ d b _ => (d.find? fun e => e.isConst && ns.contains e.constName!).isSome || go b
  | _ => false

/-- Whether the sort of a type is 0 for every parameter value (`ensure_type`); `none` when it is not read. -/
def typeProp? (tys : Tys) (vals : Vals) (prj : Prj) (ind : Std.HashMap Name StructInfo) : Nat → Spine → Option Bool
  | 0, _ => none
  | f + 1, s => match whnfS {} {} whnfFuel s with
    | ⟨.sort _, _, _, []⟩ => some false
    | ⟨.forallE _ a b _, σ, env, []⟩ => typeProp? tys vals prj ind f ⟨b, σ, .ty a σ env :: env, []⟩
    | s => (typeOf? tys vals prj ind typeOfDepth s).bind fun T => match whnfS vals prj whnfFuel T with
      | ⟨.sort l, σ, _, []⟩ => some (lvlToZero (substL σ l))
      | _ => none

/-- `prop?` of every field after `np` parameters: `some false` if one is `some false`, else `none` if one is. -/
def fieldsProp? (prop? : Spine → Option Bool) (np : Nat) : Expr → List Ent → Option Bool
  | .forallE _ t b _, env =>
    let rest := fieldsProp? prop? (np - 1) b (.ty t [] env :: env)
    if np != 0 then rest else match prop? ⟨t, [], env, []⟩, rest with
      | some false, _ | _, some false => some false
      | none, _ | _, none => none
      | _, _ => some true
  | .mdata _ e, env => fieldsProp? prop? np e env
  | _, _ => some true

def paramEnts : Nat → Expr → List Ent → Option (List Ent)
  | 0, _, env => some env
  | n + 1, .forallE _ t b _, env => paramEnts n b (.ty t [] env :: env)
  | _, _, _ => none

/-- An inductive type of the environment as `elim_nested_inductive` reads it. -/
structure JInfo where
  lps : List Name
  np : Nat
  members : List Name
  ctors : List Expr
  isK : Bool
  proj : Bool

abbrev JEnv := Std.HashMap Name JInfo

def jInfos (d : JV) : DM (List (Name × JInfo)) := do
  let mut ctys : Std.HashMap Name Expr := {}
  for c in ← Rd.arr d "ctors" do ctys := ctys.insert (← Rd.name c "name") (← Rd.expr c "type")
  let flag (t : JV) (k : String) : DM Bool :=
    if (t.getObjVal? k).toOption.isSome then Rd.bool t k else pure false
  (← Rd.arr d "types").toList.mapM fun t => do
    let j : JInfo := ⟨← Rd.names t "levelParams", ← Rd.nat t "numParams", ← Rd.names t "all",
      (← Rd.names t "ctors").filterMap ctys.get?, ← flag t "isK", ← flag t "hasProjections"⟩
    return (← Rd.name t "name", j)

/-- `instantiate_pi_params`: strip `n` Π binders and instantiate them with `ps`. -/
def instPis : Nat → Expr → Array Expr → Option Expr
  | 0, e, ps => some (e.instantiateRev ps)
  | n + 1, .forallE _ _ b _, ps => instPis n b ps
  | _, _, _ => none

structure AuxSt where
  keys : Array Expr := #[]
  aux : Array JInfo := #[]
  queue : Array Expr := #[]

def nestedScan (env : JEnv) (ns : List Name) (maxAux : Nat) (e : Expr) : StateT AuxSt (Except Bool) Unit := do
  let nested? : Option (List Level × JInfo × Array Expr) := match e.getAppFn with
    | .const J lvls => (env.get? J).bind fun info =>
      let Ds := e.getAppArgs.extract 0 info.np
      if e.isApp && info.np ≤ e.getAppNumArgs
          && Ds.any (fun D => (D.find? fun x => x.isConst && ns.contains x.constName!).isSome) then
        some (lvls, info, Ds)
      else none
    | _ => none
  if let some (lvls, info, Ds) := nested? then
    if Ds.any (·.hasLooseBVars) then throw false
    if (← get).keys.any (·.equal (mkAppN e.getAppFn Ds)) then return
    for J in info.members do
      let some i := env.get? J | throw false
      if (← get).aux.size ≥ maxAux then throw true
      modify fun s => { s with keys := s.keys.push (mkAppN (.const J lvls) Ds), aux := s.aux.push i }
      for c in i.ctors do
        let some b := instPis Ds.size (c.instantiateLevelParams i.lps lvls) Ds | throw false
        modify fun s => { s with queue := s.queue.push b }
    return
  match e with
  | .app f a => do nestedScan env ns maxAux f; nestedScan env ns maxAux a
  | .lam _ t b _ | .forallE _ t b _ => do nestedScan env ns maxAux t; nestedScan env ns maxAux b
  | .letE _ t v b _ => do nestedScan env ns maxAux t; nestedScan env ns maxAux v; nestedScan env ns maxAux b
  | .mdata _ b | .proj _ _ b => nestedScan env ns maxAux b
  | _ => pure ()

/-- The auxiliary types, and their constructor types past the auxiliary parameters, over the block's `np` parameters. -/
def auxTypes (env : JEnv) (ns : List Name) (np maxAux : Nat) (ctys : List Expr) :
    Except Bool (Array JInfo × Array Expr) := do
  let ps : Array Expr := (Array.range np).map fun i => .fvar ⟨.num `_nestedParam i⟩
  let some bodies := ctys.mapM (instPis np · ps) | throw false
  let rec go : Nat → Nat → StateT AuxSt (Except Bool) Unit
    | 0, _ => throw false
    | f + 1, i => do
      let some b := (← get).queue[i]? | return
      nestedScan env ns maxAux b
      go f (i + 1)
  let fuel := ctys.length + (maxAux + 1) * (env.fold (fun n _ j => max n j.ctors.length) 0)
  let s := (← (go (fuel + 1) 0).run { queue := bodies.toArray }).2
  return (s.aux, (s.queue.extract ctys.length).map (·.abstract ps))

/-- The kernel's checks on stated flags; an error when a flag's check is not decided. -/
def flagClause? (env : JEnv) (vals : Vals) (tys : Tys) (ind : Std.HashMap Name StructInfo) (d : JV) :
    DM (Option KernelClause) := do
  let tjs ← Rd.arr d "types"
  unless tjs.all fun t => (t.getObjVal? "hasLargeElim").toOption.isSome do return none
  let some t0 := tjs[0]? | return none
  if ← Rd.bool t0 "isUnsafe" then return none
  let np ← Rd.nat t0 "numParams"
  let mut ctys : Std.HashMap Name Expr := {}
  for c in ← Rd.arr d "ctors" do ctys := ctys.insert (← Rd.name c "name") (← Rd.expr c "type")
  let mut ts : Array (Name × Expr × List Name × Bool × Bool × Bool × Bool × Bool) := #[]
  for t in tjs do
    ts := ts.push ((← Rd.name t "name"), (← Rd.expr t "type"), (← Rd.names t "ctors"), (← Rd.bool t "isImpredicative"),
      (← Rd.bool t "isK"), (← Rd.bool t "hasProjections"), (← Rd.bool t "hasEta"), (← Rd.bool t "hasLargeElim"))
  let userCtys := ts.toList.flatMap fun t => t.2.2.1.filterMap ctys.get?
  let isRec := blockIsRec (ts.toList.map (·.1)) userCtys
  let maxAux ← tjs.foldlM (fun n t => return max n (← Rd.nat t "numNested")) 0
  let auxE := auxTypes env (ts.toList.map (·.1)) np maxAux userCtys
  let aux? := auxE.toOption.map (·.1)
  let aux := aux?.getD #[]
  let nblock := (← Rd.arr d "recs").size
  let some (_, ty0, cs0, imp, k0, _, eta0, le) := ts[0]? | return none
  let some (_, l) := piSort vals 10000 0 ty0 | throw "a type whose sort is not read"
  if imp && !lvlToZero l then return some .impredNotProp
  if ts.any (·.2.2.2.1 != imp) then return some .mutualImpred
  if ts.any (·.2.2.2.2.2.2.2 != le) then return some .mutualLargeElim
  for (_, ty, cs, _, _, proj, eta, _) in ts do
    if !proj then
      if eta then return some .etaNoProj
      continue
    if cs.length != 1 then return some .projCtorCount
    if (piSort vals 10000 0 ty).any (·.1 != np) then return some .projIndices
    if imp then return some .projImpred
    if eta && isRec then return some .etaRec
  if imp && aux.any (·.proj) then return some .projImpred
  if !k0 then
    if ts.any (·.2.2.2.2.1) || aux.any (·.isK) then return some .kMutualFlag
  else
    if nblock != 1 then return some .kMutual
    if !lvlToZero l then return some .kNotProp
    let [c] := cs0 | return some .kCtorCount
    if (ctys.get? c).any (Rd.piArity · != np) then return some .kCtorArgs
  if le then
    if imp then return some .largeElimImpred
    if !lvlNotZero l then
      if nblock != 1 then return some .largeElimMutual
      match cs0.length with
      | 0 => pure ()
      | 1 => unless eta0 || k0 do return some .largeElimOneCtor
      | _ => return some .largeElimManyCtors
  let fields? : Option Bool := if imp || !lvlToZero l then some true else
    let prop? := typeProp? tys vals (prjOf ind) ind 10000
    let user := userCtys.map (fieldsProp? prop? np · [])
    let nested : List (Option Bool) := match auxE, userCtys.head?.bind (paramEnts np · []) with
      | .ok (_, bodies), some ps => bodies.toList.map (fieldsProp? prop? 0 · ps)
      | .ok (_, bodies), none => if bodies.isEmpty then [] else [none]
      | .error _, _ => [none]
    let all := user ++ nested
    if all.contains (some false) then some false else if all.contains none then none else some true
  if fields? == some false then return some .fieldUniv
  for t in tjs do
    let some (n, _) := piSort vals 10000 0 (← Rd.expr t "type") | continue
    let nNested ← Rd.nat t "numNested"
    if (← Rd.nat t "numIndices") + np != n || (← Rd.bool t "isRec") != isRec || nNested + tjs.size != nblock
        || aux?.any (·.size != nNested) || auxE matches .error true then
      return some .invalidInductive
  for r in ← Rd.arr d "recs" do
    if !le && !(← Rd.arr r "rules").isEmpty || (← Rd.bool r "k") != k0 then return some .invalidRecursor
    if let some a := aux? then
      if (← Rd.nat r "numMinors") != userCtys.length + a.foldl (· + ·.ctors.length) 0 then return some .invalidRecursor
  if fields?.isNone then throw "a field whose sort is not read"
  return none

/-- quot.cpp `add_quot`: the four quotient constants with their kinds; `Quot` lives in `Sort (max 1 u)` at k438. -/
def quotConsts (kp : KProfile) : List (Name × String × List Name × Expr) :=
  (quotTypes.zip ["type", "ctor", "lift", "ind"]).map fun ((n, lps, ty), kind) =>
    (n, kind, lps, if kp.quotMax1 && n == ``Quot then max1 ty else ty)
where max1 : Expr → Expr
  | .forallE x t b bi => .forallE x t (max1 b) bi
  | .sort l => .sort (.max (.succ .zero) l)
  | e => e

structure QuotScan where
  sites : Array Site := #[]
  names : List Name := []
  nameAhead : Option Nat := none
  exprAhead : Option Nat := none

/-- LeanExport/Parse.lean and Replay.lean on a `quot` record: a new name, earlier indices, and the kernel's constant.
`nameAhead` and `exprAhead` hold the greatest index read until the next line that binds one. -/
def quotScan (dec : Dec) (s : QuotScan) (j : JV) : QuotScan := Id.run do
  let site (what : String) (s : QuotScan) := { s with sites := s.sites.push (s!"quot record: {what}", "") }
  let bound (k : String) (ahead : Option Nat) := (·, ahead) <$> (j.getObjValAs? Nat k).toOption
  if let some (i, some m) := bound "in" s.nameAhead then
    return (if i ≤ m then site "a name bound on a later line" else id) { s with nameAhead := none }
  if let some (i, some m) := bound "ie" s.exprAhead then
    return (if i ≤ m then site "a type bound on a later line" else id) { s with exprAhead := none }
  let some d := (j.getObjVal? "quot").toOption | return s
  let rd : DM (Name × Bool × List Nat × Nat) := do
    let (n, lps, ty) := ((← Rd.name d "name"), (← Rd.names d "levelParams"), (← Rd.expr d "type"))
    let same := match d.getObjValAs? String "kind" with
      | .ok kind => (quotConsts dec.profile).contains (n, kind, lps, ty)
      | .error _ => false
    return (n, same, (← Rd.nat d "name") :: (← Rd.idxs d "levelParams"), (← Rd.nat d "type"))
  let .ok (n, same, is, t) := rd.run' dec | return site "not read" s
  let s' := { s with
    names := n :: s.names
    nameAhead := some (is.foldl max (s.nameAhead.getD 0)), exprAhead := some (max t (s.exprAhead.getD 0)) }
  return if s.names.contains n then site s!"{n} declared twice" s'
    else if !same then site s!"{n} is not the kernel's quotient constant" s' else s'

def recordSites (path : System.FilePath) (dec : Dec) : IO (Array Site × Option (Nat × List Name × KernelClause)) := do
  let vals := valsOf dec
  let tys := tysOf dec
  let ind := structsOf dec
  let indAt := (List.range dec.out.size).filter fun i =>
    dec.out[i]?.any fun k => k.decl matches Declaration.inductDecl ..
  let mut flag : Option (Nat × List Name × KernelClause) := none
  let mut env : JEnv := {}
  let h ← IO.FS.Handle.mk path .read
  let mut rest : ByteArray := .empty
  let mut seen := 0
  let mut eof := false
  let mut sites : Array Site := #[]
  let mut quot : QuotScan := {}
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
      if startsAt buf quotPrefix st0 || quot.nameAhead.isSome || quot.exprAhead.isSome then
        if let .ok v := JV.parse (buf.extract st0 j) then quot := quotScan dec quot v
      unless startsAt buf inductivePrefix st0 do continue
      seen := seen + 1
      let rec? := (JV.parse (buf.extract st0 j)).toOption.bind fun v => (v.getObjVal? "inductive").toOption
      let site? : Option Site := match rec? with
        | none => some ("inductive line without a parsed record", "")
        | some d => match (inductiveMetaA vals d).run dec with
          | .ok (r, _) => r
          | .error e => some (s!"inductive: {e}", "")
      if let some x := site? then sites := sites.push x
      if flag.isNone then
        if let some d := rec? then
          let i := indAt[seen - 1]?.getD 0
          let names := (dec.out[i]?.map declNamesK).getD []
          match (flagClause? env vals tys ind d).run dec with
          | .ok (some c, _) => flag := some (i, names, c)
          | .ok (none, _) => pure ()
          | .error e => sites := sites.push (s!"inductive flags: {e}", toString names)
      if let some d := rec? then
        if let .ok (js, _) := (jInfos d).run dec then env := js.foldl (fun m (n, j) => m.insert n j) env
    rest := if st < buf.size then buf.extract st buf.size else .empty
  let count (p : Declaration → Bool) := dec.out.foldl (fun n k => if p k.decl then n + 1 else n) 0
  for (what, got, want) in [("inductive", seen, count (· matches .inductDecl ..)),
      ("quot", quot.names.length, count (· matches .quotDecl))] do
    if got != want then sites := sites.push (s!"{got} {what} lines read of {want} {what} records", "")
  return (sites ++ quot.sites, flag)

end Sgcheck.U.Sweep
