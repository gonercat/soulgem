/- GENERATED from Reach/LinkTN.lean (body, imports dropped), then the axiom prints; do not edit. -/
import Soulgem.SpecK.NatOps.Bridge.TrCN
/-! # `linkB`'s run with an indexed state

`linkB` decides the closure chain by running Spec_K's step over every entry with readers that walk the state: the
definitions of `E` (`defValOf`, a fold over every entry), the inductive declarations of `E` (`hasCoreDecl`,
`indParamsOf`, `smallRec`), the records (`iotaOf`, `ctorParamsOf`, `siteInfo`, scans over every record), and the
environment's constants (a chain of closures, one per `addConst`). Under `decide +kernel` each step therefore costs
work proportional to the stage it runs at.

`runT` runs the same steps over a state `LT` that carries, beside the chain's `LS`, an index `Ix`: search trees
keyed by a hash of the name, one per reader, each bucket in the order the chain's reader meets its entries. After
every step the environment's `constants` field is read through the index (`reix`). `linkT_sound` (LinkT.lean) shows
that a true `linkT` is a true `linkB`: each `runT` stage's `LS` is `runB`'s stage, exactly, and every index reader
equals the chain's reader at that stage. No definition of the chain or of Spec_K changes. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## Search trees keyed by a name hash -/

/-- 2^61 - 1, out of line (Fast.lean `khMod`: an inlined literal above 2^32 is parsed at every call). -/
@[noinline] def mersenne61T : Nat := 2305843009213693951

/-- `mixK` and `nameK` of NatOps/Table.lean, copied (that module is outside the chain's imports). -/
def mixKT (h x : Nat) : Nat := (h * 1000003 + x + 1) % mersenne61T

def nameKT : Name → Nat
  | .anonymous => 7
  | .str p s => mixKT (mixKT (nameKT p) 11) (s.toList.foldl (fun h c => mixKT h c.toNat) 13)
  | .num p n => mixKT (mixKT (nameKT p) 17) n

/-- The tree key: `nameKT` through a multiply-xorshift avalanche, so that names differing in one late character
(whose `nameKT` differ by a small amount, `mixKT` being affine) land far apart and the tree stays shallow. Any
function works for soundness: a lookup and an insertion at one name follow the same path. -/
def keyT (c : Name) : Nat :=
  let y := (nameKT c * 11400714819323198485) % 18446744073709551616
  (y ^^^ (y >>> 29)) * 13787848793156543929 % 18446744073709551616

/-- A binary tree over keys with a bucket of (name, value) pairs per key, newest first. No ordering invariant is
needed: `find?` and `insert` at one key follow the same path. -/
inductive NT (α : Type) where
  | nil : NT α
  | node : NT α → Nat → List (Name × α) → NT α → NT α

def NT.findK {α : Type} (k : Nat) : NT α → List (Name × α)
  | .nil => []
  | .node l k' b r => if k < k' then NT.findK k l else if k' < k then NT.findK k r else b

def NT.find? {α : Type} (t : NT α) (c : Name) : Option α := (NT.findK (keyT c) t).lookup c

def NT.ins {α : Type} (k : Nat) (c : Name) (v : α) : NT α → NT α
  | .nil => .node .nil k [(c, v)] .nil
  | .node l k' b r =>
    if k < k' then .node (NT.ins k c v l) k' b r
    else if k' < k then .node l k' b (NT.ins k c v r)
    else .node l k' ((c, v) :: b) r

def NT.insert {α : Type} (t : NT α) (c : Name) (v : α) : NT α := NT.ins (keyT c) c v t

/-- A list-valued tree's bucket at `c`. -/
def NT.get {α : Type} (t : NT (List α)) (c : Name) : List α := (t.find? c).getD []

/-- Append `x` to the list at `c`. -/
def NT.push {α : Type} (t : NT (List α)) (c : Name) (x : α) : NT (List α) := t.insert c (t.get c ++ [x])

/-- The names `ns` as a set. -/
def mkZ (ns : List Name) : NT Unit := ns.foldl (fun t n => t.insert n ()) .nil

/-! ## The index -/

/-- `con`: the constants added since `base`; `dv`: each name's last definition or theorem of `E` (`defValOf`);
`ind`: per type name, the inductive declarations of `E` that declare it (`hasCoreDecl`, `indParamsOf`,
`smallRec`); `rc`: per name, the records that answer for it (`blkKeys`); `dq`: the run's equations by the head
constant of their left-hand side; `ik`: per type name, its last inductive entry as `elimK` reads it (`indKOf`). -/
structure Ix where
  con : NT VConstant
  dv : NT (List Name × Expr)
  ind : NT (List (Nat × List InductiveType))
  rc : NT (List RBlock)
  dq : NT (List VDefEq)
  ik : NT IndK

def Ix.empty : Ix := ⟨.nil, .nil, .nil, .nil, .nil, .nil⟩

/-- Every name at which a record reader can answer from this record: `siteOfBlock` and `smallRec` (its types),
`RBlock.find` and `msiteOfBlock` (its user types, read as `types[d]!`), `iotaOfPlain` (its recursors),
`iotaOfNested` (its user recursors and auxiliary recursors), `ctorParamsOf` (its user constructors). Each reader's
own test names the key, so a record outside a name's bucket answers `none` there (LinkT.lean, part 3). -/
def blkKeys (r : RBlock) : List Name :=
  r.b.types.map (·.name) ++ (List.range r.nuser).map (fun d => (r.b.types[d]!).name) ++
    (List.range r.b.ntypes).map r.b.recName ++ (List.range r.nuser).map r.b.recName ++
    ((r.b.types.take r.nuser).flatMap (·.ctors)).map (·.name) ++ (auxRecTable r.b r.nuser).map (·.2)

def Ix.rl (ix : Ix) (c : Name) : List RBlock := ix.rc.get c

def Ix.addR (ix : Ix) (r : RBlock) : Ix :=
  { ix with rc := (blkKeys r).foldl (fun t n => t.push n r) ix.rc }

/-- The head constant of an equation side. -/
def vhead : VExpr → Name
  | .app f _ => vhead f
  | .const c _ => c
  | _ => .anonymous

def Ix.addQ (ix : Ix) (ds : List VDefEq) : Ix :=
  { ix with dq := ds.foldl (fun t d => t.push (vhead d.lhs) d) ix.dq }

def Ix.inds (ix : Ix) (n : Name) : List (Nat × List InductiveType) := ix.ind.get n

/-- `indKOf`'s record of `t` in the declaration `lps nps tys`. -/
def ikOf (lps : List Name) (nps : Nat) (tys : List InductiveType) (t : InductiveType) : IndK :=
  { lps, nparams := nps, all := tys.map (·.name), type := t.type, ctors := t.ctors.map fun c => (c.name, c.type) }

/-- The declaration's types into `ik`, the first of a repeated name last (`indKOf` reads `tys.find?`). -/
def ikAdd (lps : List Name) (nps : Nat) (tys : List InductiveType) (ik : NT IndK) : NT IndK :=
  tys.foldr (fun t m => m.insert t.name (ikOf lps nps tys t)) ik

def Ix.addE (ix : Ix) (k : KDecl) : Ix :=
  match k.decl with
  | .defnDecl v => { ix with dv := ix.dv.insert v.name (v.levelParams, v.value) }
  | .thmDecl v => { ix with dv := ix.dv.insert v.name (v.levelParams, v.value) }
  | .inductDecl lps nps tys _ => { ix with ind := (tys.map (·.name)).foldl (fun t n => t.push n (nps, tys)) ix.ind,
                                            ik := ikAdd lps nps tys ix.ik }
  | _ => ix

/-! ## The index's readers (each equals the chain's at the stage, LinkT.lean part 4) -/

def Ix.look (ix : Ix) (c : Name) : Option (List Name × Expr) := ix.dv.find? c

def Ix.hasCore (ix : Ix) (n : Name) : Bool := (ix.inds n).any fun p => p.2.length == 1

def Ix.np (ix : Ix) (c : Name) : Option Nat := (ix.inds c).getLast?.map (·.1)

def smallOf (rec : List RBlock) (nps : Nat) (tys : List InductiveType) : Bool :=
  rec.any fun r => r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
    rawSmall r.b tys nps

def Ix.small (ix : Ix) (c : Name) : Bool :=
  match c with
  | .str n "rec" => (ix.inds n).any fun p => smallOf (ix.rl n) p.1 p.2
  | _ => false

/-- `isRecK` over the index: the first inductive declaration of `E` that declares `J` (the bucket's head). -/
def Ix.isRec (ix : Ix) (J : Name) : Bool := ((ix.inds J).head?.map fun p => isRecTys p.2).getD true

/-- `iotaOfNested` over the records naming `c`, its container's facts read over the records naming the container
(`indFactsOf`, C-(i)). -/
def iotaOfNestedT (ix : Ix) (small : Name → Bool) (isRec : Name → Bool) (c : Name) : Option IotaK :=
  (ix.rl c).findSome? fun r =>
    if r.tr.aux.isEmpty then none else
    let b := r.b
    let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
    if !names.contains c then none else
    let outs := nestedRecs r.tr b r.nuser
    (List.range outs.length).findSome? fun d => do
      let o ← outs[d]?
      guard (o.name == c)
      let t ← b.types[d]?
      let lps := (List.range b.recUvars).map (.num `_u ·)
      let rules := (List.range t.ctors.length).filterMap fun q => do
        let (cn, rhs) ← o.rules[q]?
        let sc ← t.ctors[q]?
        some (cn, sc.fields.length, toExprK small rhs)
      if d < r.nuser then
        some { lps, nparams := b.nparams, npre := b.pre, nidx := t.indices.length, rules, indName := t.name,
               isK := false, structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else
        let a ← r.tr.aux[d - r.nuser]?
        let .const C _ := (headArgs a.key).1 | none
        let (np, sl) ← indFactsOf isRec (ix.rl C) C
        some { lps, nparams := np, npre := b.pre, nidx := t.indices.length, rules, indName := C,
               isK := false, structLike := sl }

def coreIotaT (h : Name → Bool) (c : Name) : Option IotaK :=
  match c with
  | .str n "rec" => if h n then coreIotaOf c else none
  | _ => none

def coreCtorParamsT (h : Name → Bool) (c : Name) : Option Nat :=
  coreIotaRows.findSome? fun (n, _, np, _, _, _, _) =>
    match coreRecRule n with
    | some (cn, _, _) => if c == cn && h n then some np else none
    | none => none

def Ix.kv (ix : Ix) : RecView :=
  { small := ix.small,
    iota := fun c => ((iotaOfPlain ix.small ix.isRec (ix.rl c) c).orElse fun _ =>
      iotaOfNestedT ix ix.small ix.isRec c).orElse
      fun _ => coreIotaT ix.hasCore c,
    ctor := fun c => (ctorParamsOf (ix.rl c) c).orElse fun _ => coreCtorParamsT ix.hasCore c,
    core := fun _ => true,
    quotOn := true }

/-- `env` with its constants read through the index: those added since `base` from `con`, the rest from `base`. -/
def reix (base : VEnv) (con : NT VConstant) (env : VEnv) : VEnv :=
  { env with constants := fun c => match con.find? c with | some v => some v | none => base.constants c }

/-- The constants `names` read from `env` into the index (a name `env` lacks is skipped). -/
def conAdd (con : NT VConstant) (env : VEnv) (names : List Name) : NT VConstant :=
  names.foldl (fun t n => match env.constants n with | some v => t.insert n v | none => t) con

/-- The names `SBlock.add` declares: its types (`withTypes`), constructors (`ctorConsts`), recursors
(`recConsts`). -/
def plainNames (b : SBlock) : List Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ (List.range b.ntypes).map b.recName

/-! ## The run -/

structure LT where
  s : LS
  ix : Ix

def PAtBT (zI : NT Unit) (ix : Ix) (env : VEnv) (c : Name) : Bool :=
  (zI.find? c).isSome && (env.constants c).isSome &&
    (match coreDep c with | some m => ix.hasCore m | none => true) && (typeDeps c).all ix.hasCore

def oneBT (p : Name → Bool) (ix : Ix) (env : VEnv) (c : Name) : Bool :=
  (match ix.look c with | some q => goodF p q.2 | none => true) &&
  (match ix.kv.iota c with
    | some I => I.rules.all (fun r => p r.1 && goodF p r.2.2) | none => true) &&
  (match typeOfEnvV ix.kv.small env c with | some q => goodF p q.2 | none => true) &&
  (match siteInfo (fun _ => true) (ix.rl c) c with | some r => p r.1 | none => true)

def checkAtT (zI : NT Unit) (ix : Ix) (env : VEnv) (cs : List Name) : Bool :=
  cs.all fun c => !PAtBT zI ix env c || oneBT (PAtBT zI ix env) ix env c

def trT (ix : Ix) (env : VEnv) (rec : List RBlock) (Us : List Name) (e : Expr) : Option VExpr :=
  trF ix.look ix.kv (typeOfEnvV ix.kv.small env) rec Us linkFuel [] e

/-- `neOk` over the index. -/
def neOkT (ix : Ix) (env : VEnv) (d : Declaration) : Bool :=
  coreFirstP ix.hasCore d &&
    (!isNonemptyDecl d || (!ix.hasCore `Nonempty && neNames.all fun y => (env.constants y).isSome))

/-- A core entry's index: the entry, and `Nonempty`'s record when it is `Nonempty`'s (`coreRecK`). -/
def Ix.addCore (ix : Ix) (k : KDecl) : Ix :=
  if isNonemptyDecl k.decl then (ix.addE k).addR neR else ix.addE k

def stepCoreT (zI : NT Unit) (t : LT) (k : KDecl) : Option LT :=
  let ix' := t.ix.addCore k
  if neOkT t.ix t.s.env k.decl && checkAtT zI ix' t.s.env checkNames then
    some ⟨⟨t.s.E ++ [k], t.s.env, coreRecK k.decl t.s.rs, t.s.ds⟩, ix'⟩
  else none

def stepDefnT (base : VEnv) (zI : NT Unit) (t : LT) (dv : DefinitionVal) : Option LT :=
  match trT t.ix t.s.env t.s.rs dv.levelParams dv.type, trT t.ix t.s.env t.s.rs dv.levelParams dv.value with
  | some ty, some val =>
    if goodF (PAtBT zI t.ix t.s.env) dv.type && goodF (PAtBT zI t.ix t.s.env) dv.value then
      match t.s.env.addConst dv.name (mkDV dv ty val).toVConstant with
      | some env₁ =>
        let k : KDecl := ⟨.defnDecl dv, []⟩
        let ix' := { (t.ix.addE k).addQ [(mkDV dv ty val).toDefEq] with
          con := t.ix.con.insert dv.name (mkDV dv ty val).toVConstant }
        let env₂ := reix base ix'.con (env₁.addDefEq (mkDV dv ty val).toDefEq)
        if checkAtT zI ix' env₂ (dv.name :: checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs, t.s.ds ++ [(mkDV dv ty val).toDefEq]⟩, ix'⟩
        else none
      | none => none
    else none
  | _, _ => none

def stepThmT (base : VEnv) (zI : NT Unit) (t : LT) (tv : TheoremVal) : Option LT :=
  match trT t.ix t.s.env t.s.rs tv.levelParams tv.type with
  | some ty =>
    if goodF (PAtBT zI t.ix t.s.env) tv.type then
      match t.s.env.addConst tv.name ⟨tv.levelParams.length, ty⟩ with
      | some env₁ =>
        let k : KDecl := ⟨.thmDecl tv, []⟩
        let ix' := { t.ix.addE k with con := t.ix.con.insert tv.name ⟨tv.levelParams.length, ty⟩ }
        let env₂ := reix base ix'.con env₁
        if checkAtT zI ix' env₂ (tv.name :: checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs, t.s.ds⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

def stepOpaqT (base : VEnv) (zI : NT Unit) (t : LT) (ov : OpaqueVal) : Option LT :=
  match trT t.ix t.s.env t.s.rs ov.levelParams ov.type with
  | some ty =>
    if goodF (PAtBT zI t.ix t.s.env) ov.type then
      match t.s.env.addConst ov.name ⟨ov.levelParams.length, ty⟩ with
      | some env₁ =>
        let k : KDecl := ⟨.opaqueDecl ov, []⟩
        let ix' := { t.ix.addE k with con := t.ix.con.insert ov.name ⟨ov.levelParams.length, ty⟩ }
        let env₂ := reix base ix'.con env₁
        if checkAtT zI ix' env₂ (ov.name :: checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs, t.s.ds⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

def stepPlainT (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option LT :=
  match buildK linkFuel t.ix.look t.ix.kv (typeOfEnvV t.ix.kv.small t.s.env) t.s.rs lps nps tys with
  | some b =>
    if notNestedP t.ix.np nps tys && tys.all (fun ty =>
        goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) ty.type &&
        ty.ctors.all fun c => goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) c.type) then
      match b.add t.s.env with
      | some env₁ =>
        let k : KDecl := ⟨.inductDecl lps nps tys false, recs⟩
        let r := RBlock.plain b
        let ix₀ := ((t.ix.addE k).addR r).addQ (iotaList b ++ plainEtas tys b)
        let ix' := { ix₀ with con := conAdd ix₀.con (plainEnvK tys b env₁) (plainNames b) }
        let env₂ := reix base ix'.con (plainEnvK tys b env₁)
        if checkAtT zI ix' env₂ (rbNames r ++ checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs ++ [r], t.s.ds ++ (iotaList b ++ plainEtas tys b)⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

end Soulgem.SpecK.Transfer

/-! # Nested-chain tail: the nested block step, the run and the link

The nested chain's `stepB` tries the plain block step and, when that fails, the nested one. `stepBT` here runs the
plain step only when `notNestedP` holds: when it fails, `stepPlain` fails at its own `notNested` test, but only
after a `buildK` that can exhaust memory. The nested step reads the container views elimination needs through
printed seeds when every printed view equals the index's (the views read from the records are costly). -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- The names `addNested` declares: `nTypeConsts`, `nCtorConsts`, `nRecConsts`. -/
def nestedNames (tr : Translated) (b : SBlock) (nuser : Nat) : List Name :=
  (b.types.take nuser).map (·.name) ++ ((b.types.take nuser).flatMap (·.ctors)).map (·.name) ++
    (nestedRecs tr b nuser).map (·.name)

/-- `nestedE` with the index's readers. -/
def nestedT (ix : Ix) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option (UDecl × Translated × SBlock × List Fam) := do
  let kv := ix.kv
  let typeOf := typeOfEnvV kv.small env
  let ud ← udOfK linkFuel ix.look kv typeOf rec lps nps tys
  let et ← (elimK ix.ik.find? (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps)).toOption
  let b ← buildK linkFuel ix.look kv typeOf rec lps nps et.types
  guard (ud.types.length ≤ b.types.length)
  let (Ps, _) ← tys.head?.bind fun t => paramsK nps t.type
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match et.types.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let aux ← et.aux.mapM fun (k, a) => do
    return ({ key := ← trF ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse k, name := a } : Aux)
  guard (aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => (RBlock.find (ix.rl C) C).isSome
    | _ => false)
  let tr := trOfK ud b aux
  let certs ← et.aux.mapM fun (k, _) =>
    certK ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse tys tr b ud.types.length k
  return (ud, tr, b, familiesForK rec tr b ud.types.length fun g => (certs[g]?).bind id)

def stepNestedT (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option LT :=
  match nestedT t.ix t.s.env t.s.rs lps nps tys recs with
  | some (ud, tr, b, _) =>
    if !tr.aux.isEmpty && !notNestedP t.ix.np nps tys &&
        (b.types.take ud.types.length).map (·.name) == tys.map (·.name) && decide (ud.types.length ≤ b.ntypes) &&
        tys.all (fun ty =>
        goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) ty.type &&
        ty.ctors.all fun c => goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) c.type) &&
        indKClosedB (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) t.s.E &&
        auxRecsB (PAtBT zI t.ix t.s.env) tr then
      match addNested tr b ud.types.length t.s.env with
      | some env₁ =>
        let k : KDecl := ⟨.inductDecl lps nps tys false, recs⟩
        let r : RBlock := { b := b, nuser := ud.types.length, tr := tr }
        let env' := addCertified tr b ud.types.length t.s.rs [] env₁
        let ix₀ := ((t.ix.addE k).addR r).addQ (nestedIotas tr b ud.types.length)
        let ix' := { ix₀ with con := conAdd ix₀.con env' (nestedNames tr b ud.types.length) }
        let env₂ := reix base ix'.con env'
        if checkAtT zI ix' env₂ (rbNames r ++ checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs ++ [r], t.s.ds ++ nestedIotas tr b ud.types.length⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

/-- `stepB` with the index: `zI` the printed names. -/
def stepBT (base : VEnv) (zI : NT Unit) (t : LT) (k : KDecl) : Option LT :=
  if coreLikeB base k.decl then stepCoreT zI t k
  else match k with
    | ⟨.defnDecl dv, []⟩ => stepDefnT base zI t dv
    | ⟨.thmDecl tv, []⟩ => stepThmT base zI t tv
    | ⟨.opaqueDecl ov, []⟩ => stepOpaqT base zI t ov
    | ⟨.inductDecl lps nps tys false, recs⟩ =>
      match (if notNestedP t.ix.np nps tys then stepPlainT base zI t lps nps tys recs else none) with
      | some t₁ => some t₁
      | none => stepNestedT base zI t lps nps tys recs
    | _ => none

def runT (base : VEnv) (zI : NT Unit) : LT → List KDecl → Option LT
  | t, [] => some t
  | t, k :: ks => match stepBT base zI t k with
    | some t' => runT base zI t' ks
    | none => none

/-- `linkB` with the index: the same start check, run and final checks. -/
def linkT (base : VEnv) (zE : List KDecl) (zConsts : List (Name × VConstant))
    (zDefs : List (Name × VDefEq)) (zRcs : List RBlock) : Bool :=
  checkAtT (mkZ (zConsts.map Prod.fst)) Ix.empty base (zConsts.map Prod.fst) &&
  match runT base (mkZ (zConsts.map Prod.fst)) ⟨⟨[], base, [], []⟩, Ix.empty⟩ zE with
  | some t => decide (t.s.rs = zRcs) &&
      zConsts.all (fun p => constB t.s.env p.1 p.2 &&
        (match coreDep p.1 with | some m => t.ix.hasCore m | none => true) && (typeDeps p.1).all t.ix.hasCore) &&
      zDefs.all (fun p => (t.ix.dq.get (vhead p.2.lhs)).any (fun d => defEqB d p.2))
  | none => false

end Soulgem.SpecK.Transfer

/-! # `linkT_sound`: a true `linkT` is a true `linkB`

`runT` and `runB` take the same steps; `runT` reads the state through the index. The invariant `IxInv base ix s`
says that each index tree holds exactly what the chain's readers read of the stage `s`: the last definition of every
name, the inductive declarations and records per name in the chain's order (with multiplicity), equations of the
stage only, and the constants added since `base`. Under it every index reader equals the chain's (part 4), `reix`
returns the stage's own environment, and each T step returns the chain step's state with the invariant again
(part 6). The trees need no ordering invariant: `find?` and `insert` at one key follow one path (part 1). -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## Part 1: the trees -/

theorem NT.findK_ins {α : Type} (k k' : Nat) (c : Name) (v : α) :
    ∀ t : NT α, NT.findK k (NT.ins k' c v t) = if k = k' then (c, v) :: NT.findK k t else NT.findK k t
  | .nil => by
    simp only [NT.ins, NT.findK]
    rcases Nat.lt_trichotomy k k' with h | h | h
    · rw [ite_eq_left h, ite_eq_right (Nat.ne_of_lt h)]
    · subst h; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    · rw [ite_eq_right (Nat.not_lt_of_gt h), ite_eq_left h, ite_eq_right (Nat.ne_of_gt h)]
  | .node l k'' b r => by
    have ihl := NT.findK_ins k k' c v l
    have ihr := NT.findK_ins k k' c v r
    simp only [NT.ins]
    repeat' split
    all_goals simp only [NT.findK]
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (rw [ihl]; split <;> (first | rfl | (exfalso; omega)))
      | (rw [ihr]; split <;> (first | rfl | (exfalso; omega)))

theorem NT.find?_insert {α : Type} (t : NT α) (n c : Name) (v : α) :
    (t.insert n v).find? c = if n = c then some v else t.find? c := by
  unfold NT.find? NT.insert
  rw [NT.findK_ins]
  by_cases h : n = c
  · subst h; simp
  · rw [ite_eq_right h]
    split
    · have hb : (c == n) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h' => h h'.symm
      simp only [List.lookup, hb]
    · rfl

theorem NT.get_push {α : Type} (t : NT (List α)) (n c : Name) (x : α) :
    (t.push n x).get c = if n = c then t.get c ++ [x] else t.get c := by
  unfold NT.push
  conv => lhs; unfold NT.get
  rw [NT.find?_insert]
  by_cases h : n = c
  · subst h; simp; rfl
  · simp only [h, ite_false]; rfl

theorem NT.get_foldl_push {α : Type} (x : α) : ∀ (ns : List Name) (t : NT (List α)) (c : Name),
    (ns.foldl (fun t n => t.push n x) t).get c = t.get c ++ List.replicate (ns.count c) x
  | [], t, c => by simp
  | n :: ns, t, c => by
    rw [List.foldl_cons, NT.get_foldl_push x ns, NT.get_push, List.count_cons]
    by_cases h : n = c
    · subst h; simp [List.replicate_succ]
    · have hb : (n == c) = false := by rw [beq_eq_false_iff_ne]; exact h
      simp [h, hb]

theorem NT.mem_get_foldl_pushK {α : Type} (key : α → Name) : ∀ (xs : List α) (t : NT (List α)) (h : Name) (y : α),
    y ∈ (xs.foldl (fun t x => t.push (key x) x) t).get h → y ∈ t.get h ∨ y ∈ xs
  | [], t, h, y, hy => .inl hy
  | x :: xs, t, h, y, hy => by
    rw [List.foldl_cons] at hy
    rcases NT.mem_get_foldl_pushK key xs _ h y hy with hy | hy
    · rw [NT.get_push] at hy
      split at hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact .inl hy
        · exact .inr (by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self ..)
      · exact .inl hy
    · exact .inr (List.mem_cons_of_mem _ hy)

theorem foldl_insert_find? : ∀ (ns : List Name) (t : NT Unit) (c : Name),
    ((ns.foldl (fun t n => t.insert n ()) t).find? c).isSome = ((t.find? c).isSome || ns.contains c)
  | [], t, c => by simp
  | n :: ns, t, c => by
    rw [List.foldl_cons, foldl_insert_find? ns, NT.find?_insert]
    by_cases h : n = c
    · subst h; simp
    · have h' : ¬ c = n := fun h' => h h'.symm
      simp [h, h']

theorem mkZ_find? (ns : List Name) (c : Name) : ((mkZ ns).find? c).isSome = ns.contains c := by
  unfold mkZ
  rw [foldl_insert_find?]
  simp [NT.find?, NT.findK]

theorem conAdd_find? (env : VEnv) : ∀ (ns : List Name) (con : NT VConstant) (c : Name),
    (conAdd con env ns).find? c = if c ∈ ns then (env.constants c).or (con.find? c) else con.find? c
  | [], con, c => by simp [conAdd]
  | n :: ns, con, c => by
    have ih := conAdd_find? env ns
    unfold conAdd at ih ⊢
    rw [List.foldl_cons, ih]
    have hstep : (match env.constants n with | some v => con.insert n v | none => con).find? c =
        if n = c then (env.constants c).or (con.find? c) else con.find? c := by
      split
      · next v hv => rw [NT.find?_insert]; by_cases h : n = c
                     · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hv]; rfl
                     · rw [ite_eq_right h, ite_eq_right h]
      · next hv => by_cases h : n = c
                   · subst h; rw [ite_eq_left rfl, hv]; rfl
                   · rw [ite_eq_right h]
    rw [hstep]
    by_cases hc : c ∈ ns
    · rw [ite_eq_left hc, ite_eq_left (List.mem_cons_of_mem _ hc)]
      cases env.constants c <;> split <;> rfl
    · rw [ite_eq_right hc]
      by_cases h : n = c
      · subst h; rw [ite_eq_left rfl, ite_eq_left (List.mem_cons_self ..)]
      · have hn : c ∉ n :: ns := fun hm => (List.mem_cons.mp hm).elim (fun h' => h h'.symm) hc
        rw [ite_eq_right h, ite_eq_right hn]

/-- Boundary examples (METHOD P-H). A key path that a search-tree order would forbid (key 5 left of 3): `ins` and
`findK` at 5 both go right and ignore it. -/
example : NT.findK 5 (NT.ins 5 `a 1 (.node (.node .nil 5 [(`b, 2)] .nil) 3 [] .nil)) = [(`a, 1)] := by decide
/-- A second insertion at one name shadows the first; another name in the same bucket is untouched. -/
example : ((NT.nil.insert `a 1).insert `a 2).find? `a = some 2 := by decide
example : NT.findK 4 (NT.ins 4 `b 2 (NT.ins 4 `a 1 .nil)) = [(`b, 2), (`a, 1)] := by decide
/-- A repeated key in one fold appends twice (the multiplicity the record buckets carry). -/
example : (([`a, `b, `a] : List Name).foldl (fun t n => t.push n 0) (NT.nil : NT (List Nat))).get `a = [0, 0] := by
  decide
/-- `conAdd` skips a name the environment lacks. -/
example : (conAdd .nil ({ constants := fun n => if n = `a then some ⟨0, .sort .zero⟩ else none, defeqs := fun _ => False }
    : VEnv) [`a, `b]).find? `b = none := by decide

/-! ## Part 2: buckets -/

/-- The elements of `xs` that answer for `c`, each as often as `keys` names `c`, in order. -/
def bk {α : Type} (keys : α → List Name) (xs : List α) (c : Name) : List α :=
  xs.flatMap fun x => List.replicate ((keys x).count c) x

/-- An entry's contribution to the inductive bucket at `n`. -/
def indEntry (n : Name) (k : KDecl) : List (Nat × List InductiveType) :=
  match k.decl with
  | .inductDecl _ nps tys _ => List.replicate ((tys.map (·.name)).count n) (nps, tys)
  | _ => []

def bkE (n : Name) (E : List KDecl) : List (Nat × List InductiveType) := E.flatMap (indEntry n)

theorem bk_snoc {α : Type} (keys : α → List Name) (xs : List α) (x : α) (c : Name) :
    bk keys (xs ++ [x]) c = bk keys xs c ++ List.replicate ((keys x).count c) x := by
  simp [bk, List.flatMap_append]

theorem bkE_snoc (n : Name) (E : List KDecl) (k : KDecl) : bkE n (E ++ [k]) = bkE n E ++ indEntry n k := by
  simp [bkE, List.flatMap_append]

theorem findSome?_bk {α β : Type} {keys : α → List Name} {f : α → Option β} {c : Name}
    (h : ∀ x, c ∉ keys x → f x = none) : ∀ xs : List α, (bk keys xs c).findSome? f = xs.findSome? f
  | [] => rfl
  | x :: xs => by
    have ih := findSome?_bk h xs
    unfold bk at ih ⊢
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_replicate, List.findSome?_cons]
    by_cases hc : c ∈ keys x
    · have hp : (keys x).count c ≠ 0 := by
        rw [Ne, List.count_eq_zero]; exact fun h' => h' hc
      rw [ite_eq_right hp]
      cases f x <;> rfl
    · have h0 : (keys x).count c = 0 := List.count_eq_zero.mpr hc
      rw [ite_eq_left h0, h x hc]; rfl

theorem any_bk {α : Type} {keys : α → List Name} {f : α → Bool} {c : Name}
    (h : ∀ x, c ∉ keys x → f x = false) : ∀ xs : List α, (bk keys xs c).any f = xs.any f
  | [] => rfl
  | x :: xs => by
    have ih := any_bk h xs
    unfold bk at ih ⊢
    rw [List.flatMap_cons, List.any_append, ih, List.any_replicate, List.any_cons]
    by_cases hc : c ∈ keys x
    · have hp : (keys x).count c ≠ 0 := by
        rw [Ne, List.count_eq_zero]; exact fun h' => h' hc
      simp [hp]
    · have h0 : (keys x).count c = 0 := List.count_eq_zero.mpr hc
      simp [h0, h x hc]

/-! ## Part 3: the invariant -/

structure IxInv (base : VEnv) (ix : Ix) (s : LS) : Prop where
  dv : ∀ c, ix.dv.find? c = defValOf s.E c
  ind : ∀ n, ix.ind.get n = bkE n s.E
  rc : ∀ c, ix.rc.get c = bk blkKeys s.rs c
  dq : ∀ h d, d ∈ ix.dq.get h → d ∈ s.ds
  con : ∀ c, s.env.constants c = match ix.con.find? c with | some v => some v | none => base.constants c
  ik : ∀ c, ix.ik.find? c = indKOf (s.E.map KDecl.decl) c

/-! ## Part 4: the index's readers are the chain's -/

/-- Induction from the right (the run appends one entry per step). -/
theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  have : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact h0
    | cons x l ih => rw [List.reverse_cons]; exact h1 _ x ih
  intro l
  have := this l.reverse
  rwa [List.reverse_reverse] at this

theorem count_names_eq_zero (tys : List InductiveType) (c : Name) :
    (tys.map (·.name)).count c = 0 ↔ tys.any (·.name == c) = false := by
  rw [List.count_eq_zero, List.any_eq_false]
  simp only [List.mem_map, beq_iff_eq]
  constructor
  · intro h t ht he; exact h ⟨t, ht, he⟩
  · intro h ⟨t, ht, he⟩; exact h t ht he

theorem hasCoreDecl_cons (k : KDecl) (E : List KDecl) (n : Name) :
    hasCoreDecl (k :: E) n = (hasCoreDecl [k] n || hasCoreDecl E n) := by
  simp only [hasCoreDecl, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]

theorem indEntry_any_core (n : Name) (k : KDecl) :
    (indEntry n k).any (fun p => p.2.length == 1) = hasCoreDecl [k] n := by
  obtain ⟨d, recs⟩ := k
  cases d <;> simp only [indEntry, hasCoreDecl, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false] <;> try rfl
  rename_i lps nps tys u
  rcases tys with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · simp
  · by_cases h : t.name = n <;> simp [h]
  · simp [List.any_replicate]

theorem bkE_any_core (n : Name) : ∀ E : List KDecl, (bkE n E).any (fun p => p.2.length == 1) = hasCoreDecl E n
  | [] => rfl
  | k :: E => by
    rw [hasCoreDecl_cons, ← bkE_any_core n E, ← indEntry_any_core]
    simp only [bkE, List.flatMap_cons, List.any_append]

/-- The inductive bucket's head is the first declaration of `n`, whose `isRecTys` `isRecK` reads. -/
theorem bkE_isRec (n : Name) : ∀ E : List KDecl,
    ((bkE n E).head?.map fun p => isRecTys p.2).getD true = isRecK E n
  | [] => rfl
  | k :: E => by
    have ih := bkE_isRec n E
    unfold isRecK at ih ⊢
    rw [show bkE n (k :: E) = indEntry n k ++ bkE n E by simp [bkE]]
    obtain ⟨d, recs⟩ := k
    cases d
    case inductDecl lps nps tys u =>
      simp only [indEntry, List.map_cons, List.findSome?_cons]
      by_cases h : tys.any (·.name == n) = true
      · have hc : (tys.map (·.name)).count n ≠ 0 := fun h0 => by
          rw [(count_names_eq_zero tys n).mp h0] at h; cases h
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc
        simp [hm, h, List.replicate_succ]
      · rw [Bool.not_eq_true] at h
        simpa [(count_names_eq_zero tys n).mpr h, h] using ih
    all_goals simpa [indEntry] using ih

theorem indParamsOf_snoc (ds : List Declaration) (d : Declaration) (c : Name) :
    indParamsOf (ds ++ [d]) c = (indParamsOf [d] c).or (indParamsOf ds c) := by
  unfold indParamsOf
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ none ds = acc
  cases d <;> try rfl
  rename_i lps nps tys u
  simp only []
  split <;> rfl

theorem indEntry_np (c : Name) (k : KDecl) :
    (indEntry c k).getLast?.map (·.1) = indParamsOf [k.decl] c := by
  obtain ⟨d, recs⟩ := k
  cases d <;> try rfl
  rename_i lps nps tys u
  simp only [indEntry, indParamsOf, List.foldl_cons, List.foldl_nil, List.getLast?_replicate]
  by_cases h : tys.any (·.name == c) = false
  · rw [ite_eq_left ((count_names_eq_zero tys c).mpr h), h]; rfl
  · have h0 : ¬ (tys.map (·.name)).count c = 0 := fun h0 => h ((count_names_eq_zero tys c).mp h0)
    have h' : tys.any (·.name == c) = true := by revert h; cases tys.any (·.name == c) <;> simp
    rw [ite_eq_right h0, h']; rfl

theorem bkE_np (c : Name) : ∀ E : List KDecl,
    (bkE c E).getLast?.map (·.1) = indParamsOf (E.map KDecl.decl) c := by
  refine snoc_ind rfl ?_
  intro E k ih
  rw [bkE_snoc, List.getLast?_append, Option.map_or, ih, List.map_append, List.map_cons, List.map_nil,
    indParamsOf_snoc, indEntry_np]

/-- The record test `smallRec` makes, as `smallOf` makes it. -/
theorem smallOf_eq (rs : List RBlock) (nps : Nat) (tys : List InductiveType) :
    smallOf rs nps tys = rs.any fun r => r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large &&
      r.b.types.map (·.name) == tys.map (·.name) && rawSmall r.b tys nps := rfl

theorem mem_blkKeys_type {r : RBlock} {c : Name} (h : c ∈ r.b.types.map (·.name)) : c ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl h))))

theorem mem_blkKeys_utype {r : RBlock} {d : Nat} (h : d < r.nuser) : (r.b.types[d]!).name ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr h, rfl⟩)))))

theorem mem_blkKeys_rec {r : RBlock} {d : Nat} (h : d < r.b.ntypes) : r.b.recName d ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr h, rfl⟩))))

theorem mem_blkKeys_urec {r : RBlock} {d : Nat} (h : d < r.nuser) : r.b.recName d ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr h, rfl⟩)))

theorem mem_blkKeys_ctor {r : RBlock} {c : Name}
    (h : c ∈ ((r.b.types.take r.nuser).flatMap (·.ctors)).map (·.name)) : c ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]; exact .inl (.inr h)

theorem mem_blkKeys_aux {r : RBlock} {c : Name} (h : c ∈ (auxRecTable r.b r.nuser).map (·.2)) :
    c ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]; exact .inr h

theorem smallRec_cons (k : KDecl) (E : List KDecl) (rs : List RBlock) (c : Name) :
    smallRec (k :: E) rs c = (smallRec [k] rs c || smallRec E rs c) := by
  simp only [smallRec, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]

theorem any_and_const {α : Type} (l : List α) (p : α → Bool) (b : Bool) :
    (l.any fun x => p x && b) = (l.any p && b) := by
  cases b <;> simp

theorem indEntry_small {rl : List RBlock} {rs : List RBlock} (n : Name)
    (hrl : ∀ nps tys, n ∈ tys.map (·.name) → smallOf rl nps tys = smallOf rs nps tys) (k : KDecl) :
    (indEntry n k).any (fun p => smallOf rl p.1 p.2) = smallRec [k] rs (.str n "rec") := by
  obtain ⟨d, recs⟩ := k
  cases d <;> simp only [indEntry, smallRec, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false] <;> try rfl
  rename_i lps nps tys u
  rw [any_and_const, List.any_replicate, ← smallOf_eq]
  have hb : (tys.any fun t => Name.str n "rec" == Name.str t.name "rec") = tys.any (·.name == n) := by
    congr 1; funext t
    cases h : (t.name == n)
    · rw [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (Name.str.inj he).1.symm
    · rw [beq_iff_eq] at h ⊢; rw [h]
  rw [hb]
  by_cases h : tys.any (·.name == n) = false
  · rw [ite_eq_left ((count_names_eq_zero tys n).mpr h), h]; rfl
  · have h0 : ¬ (tys.map (·.name)).count n = 0 := fun h0 => h ((count_names_eq_zero tys n).mp h0)
    have h' : tys.any (·.name == n) = true := by revert h; cases tys.any (·.name == n) <;> simp
    rw [ite_eq_right h0, h', Bool.true_and]
    exact hrl nps tys (List.count_pos_iff.mp (Nat.pos_of_ne_zero h0))

section
variable {base : VEnv} {ix : Ix} {s : LS}

theorem IxInv.indK (hI : IxInv base ix s) : ix.ik.find? = indKOf (s.E.map KDecl.decl) := funext hI.ik

theorem IxInv.look (hI : IxInv base ix s) : ix.look = defValOf s.E := by
  funext c; exact hI.dv c

theorem IxInv.hasCore (hI : IxInv base ix s) : ix.hasCore = hasCoreDecl s.E := by
  funext n
  unfold Ix.hasCore Ix.inds
  rw [hI.ind n, bkE_any_core]

theorem IxInv.np (hI : IxInv base ix s) : ix.np = indParamsOf (s.E.map KDecl.decl) := by
  funext c
  unfold Ix.np Ix.inds
  rw [hI.ind c, bkE_np]

theorem IxInv.smallOf (hI : IxInv base ix s) (n : Name) (nps : Nat) (tys : List InductiveType)
    (hn : n ∈ tys.map (·.name)) : smallOf (ix.rl n) nps tys = smallOf s.rs nps tys := by
  unfold Ix.rl
  rw [hI.rc n, smallOf_eq, smallOf_eq]
  apply any_bk
  intro r hr
  cases h : r.b.types.map (·.name) == tys.map (·.name)
  · simp only [Bool.and_false, Bool.false_and]
  · exfalso; rw [beq_iff_eq] at h; rw [← h] at hn; exact hr (mem_blkKeys_type hn)

theorem IxInv.small (hI : IxInv base ix s) : ix.small = smallRec s.E s.rs := by
  funext c
  unfold Ix.small
  split
  · next n =>
    unfold Ix.inds
    rw [hI.ind n]
    generalize s.E = E
    induction E with
    | nil => rfl
    | cons k E ih =>
      rw [smallRec_cons, ← ih, ← indEntry_small n (fun nps tys hn => hI.smallOf n nps tys hn) k]
      simp only [bkE, List.flatMap_cons, List.any_append]
  · next hne =>
    symm; unfold smallRec
    rw [List.any_eq_false]; intro d _
    split
    · rw [Bool.not_eq_true, List.any_eq_false]; intro t _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hne _ h.1
    · simp

theorem IxInv.isRec (hI : IxInv base ix s) : ix.isRec = isRecK s.E := by
  funext J
  unfold Ix.isRec Ix.inds
  rw [hI.ind J, bkE_isRec]

theorem IxInv.neOk (hI : IxInv base ix s) (d : Declaration) : neOkT ix s.env d = neOk s.E s.env d := by
  unfold neOkT Transfer.neOk
  rw [hI.hasCore]

/-- The container's facts (C-(i)) read over the records naming the container: `RBlock.find` looks only at user
types, which `blkKeys` names. -/
theorem IxInv.indFacts (hI : IxInv base ix s) (isRec : Name → Bool) (C : Name) :
    indFactsOf isRec (ix.rl C) C = indFactsOf isRec s.rs C := by
  unfold indFactsOf RBlock.find Ix.rl
  rw [hI.rc C]
  congr 1
  apply findSome?_bk
  intro r hr
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro d hd he
  apply hr
  rw [← beq_iff_eq.mp he]
  exact mem_blkKeys_utype (List.mem_range.mp hd)

theorem IxInv.iotaPlain (hI : IxInv base ix s) (small : Name → Bool) (isRec : Name → Bool) (c : Name) :
    iotaOfPlain small isRec (ix.rl c) c = iotaOfPlain small isRec s.rs c := by
  unfold Ix.rl iotaOfPlain
  rw [hI.rc c]
  apply findSome?_bk
  intro r hr
  simp only []
  split
  · rfl
  · rw [List.findSome?_eq_none_iff]
    intro d hd
    have : (r.b.recName d == c) = false := by
      rw [beq_eq_false_iff_ne]; intro he; rw [← he] at hr; exact hr (mem_blkKeys_rec (List.mem_range.mp hd))
    simp only [this]; rfl

theorem IxInv.iotaNested (hI : IxInv base ix s) (small : Name → Bool) (isRec : Name → Bool) (c : Name) :
    iotaOfNestedT ix small isRec c = iotaOfNested small isRec s.rs c := by
  unfold iotaOfNestedT iotaOfNested
  simp only [hI.indFacts]
  unfold Ix.rl
  rw [hI.rc c]
  apply findSome?_bk
  intro r hr
  split
  · rfl
  · have : ((List.range r.nuser).map r.b.recName ++ (auxRecTable r.b r.nuser).map (·.2)).contains c = false := by
      rw [Bool.eq_false_iff]; intro h
      rcases List.mem_append.mp (List.contains_iff_mem.mp h) with h | h
      · obtain ⟨d, hd, he⟩ := List.mem_map.mp h
        rw [← he] at hr; exact hr (mem_blkKeys_urec (List.mem_range.mp hd))
      · exact hr (mem_blkKeys_aux h)
    simp only [this]; rfl

theorem IxInv.ctor (hI : IxInv base ix s) (c : Name) : ctorParamsOf (ix.rl c) c = ctorParamsOf s.rs c := by
  unfold Ix.rl ctorParamsOf
  rw [hI.rc c]
  apply findSome?_bk
  intro r hr
  rw [ite_eq_right]
  intro h
  apply hr; apply mem_blkKeys_ctor
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at he
  exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨t, ht, hc'⟩, he⟩

theorem siteOfBlock_none {r : RBlock} {c : Name} (hr : c ∉ blkKeys r) : siteOfBlock c r = none := by
  unfold siteOfBlock
  split
  · split
    · next t ht =>
      have : (t.name == c) = false := by
        rw [beq_eq_false_iff_ne]; intro he; apply hr; apply mem_blkKeys_type
        rw [ht, ← he]; exact List.mem_singleton_self _
      simp only [this, Bool.false_and]; rfl
    · rfl
  · rfl

/-- No user member of `r` is named `c` when `c` is not one of `r`'s keys. -/
theorem find_member_none {r : RBlock} {c : Name} (hr : c ∉ blkKeys r) :
    (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some c) = none := by
  rw [List.find?_eq_none]; intro j _ h
  rw [beq_iff_eq] at h
  cases ht : r.b.types[j]? with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
    apply hr; apply mem_blkKeys_type; rw [← h]
    exact List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, rfl⟩

theorem msiteOfBlock_none {r : RBlock} {c : Name} (hr : c ∉ blkKeys r) : msiteOfBlock c r = none := by
  unfold msiteOfBlock
  rw [siteOfBlock_none hr]
  simp only [find_member_none hr]; rfl

theorem piSiteOfBlock_none {r : RBlock} {c : Name} (hr : c ∉ blkKeys r) : piSiteOfBlock c r = none := by
  unfold piSiteOfBlock
  simp only [find_member_none hr]

theorem IxInv.site (hI : IxInv base ix s) (c : Name) : siteInfo (fun _ => true) (ix.rl c) c = siteInfo (fun _ => true) s.rs c := by
  unfold Ix.rl siteInfo piSiteOf siteOfAll siteOf
  rw [hI.rc c, findSome?_bk (fun r hr => siteOfBlock_none hr), findSome?_bk (fun r hr => msiteOfBlock_none hr),
    findSome?_bk (fun r hr => piSiteOfBlock_none hr)]

theorem IxInv.kv (hI : IxInv base ix s) : ix.kv = recView s.E s.rs := by
  unfold Ix.kv recView recViewG iotaOf
  rw [hI.small, hI.hasCore, hI.isRec]
  simp only [hI.iotaPlain, hI.iotaNested, hI.ctor]
  rfl

theorem IxInv.reix (hI : IxInv base ix s) : reix base ix.con s.env = s.env := by
  unfold Transfer.reix
  apply VEnv.ext
  · funext c; exact (hI.con c).symm
  · rfl

theorem IxInv.PAtBT {zI : NT Unit} {zNs : List Name} (hI : IxInv base ix s)
    (hz : ∀ c, (zI.find? c).isSome = zNs.contains c) : PAtBT zI ix s.env = PAtB zNs s.E s.env := by
  funext c
  unfold Transfer.PAtBT PAtB coreClosedB
  rw [hz c, hI.hasCore]
  rfl

theorem IxInv.checkAtT {zI : NT Unit} {zNs : List Name} (hI : IxInv base ix s)
    (hz : ∀ c, (zI.find? c).isSome = zNs.contains c) (cs : List Name) :
    checkAtT zI ix s.env cs = checkAt zNs s.E s.env s.rs cs := by
  unfold Transfer.checkAtT checkAt oneBT oneB
  rw [hI.PAtBT hz, hI.look, hI.kv]
  simp only [hI.site]
  rfl

theorem IxInv.trT (hI : IxInv base ix s) (Us : List Name) (e : Expr) :
    trT ix s.env s.rs Us e = trClosed linkFuel s.E (recView s.E s.rs) s.env s.rs Us e := by
  unfold Transfer.trT trClosed
  rw [hI.look, hI.kv]

theorem IxInv.buildK (hI : IxInv base ix s) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    buildK linkFuel ix.look ix.kv (typeOfEnvV ix.kv.small s.env) s.rs lps nps tys =
      buildE (fun _ => true) linkFuel s.E s.env s.rs lps nps tys := by
  unfold buildE
  simp only [recViewG_open]
  rw [hI.look, hI.kv]

end

/-! ## Part 5: the invariant through the index updates -/

theorem IxInv.empty (base : VEnv) : IxInv base Ix.empty ⟨[], base, [], []⟩ := by
  refine ⟨fun c => rfl, fun n => rfl, fun c => rfl, fun h d hd => ?_, fun c => rfl, fun c => rfl⟩
  simp [Ix.empty, NT.get, NT.find?, NT.findK] at hd

theorem defValOf_snoc (E : List KDecl) (k : KDecl) (c : Name) :
    defValOf (E ++ [k]) c = (defValOf [k] c).or (defValOf E c) := by
  unfold defValOf
  rw [List.map_append, List.foldl_append]
  generalize List.foldl _ none (List.map KDecl.decl E) = acc
  obtain ⟨d, recs⟩ := k
  cases d <;> try rfl
  all_goals (simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]; split <;> rfl)

theorem find?_foldr_insert {α : Type} (f : InductiveType → α) (m : NT α) (c : Name) : ∀ l : List InductiveType,
    (l.foldr (fun t m => m.insert t.name (f t)) m).find? c = match l.find? (·.name == c) with
      | some t => some (f t)
      | none => m.find? c
  | [] => rfl
  | t :: l => by
    rw [List.foldr_cons, NT.find?_insert, List.find?_cons, find?_foldr_insert f m c l]
    by_cases h : t.name = c
    · rw [if_pos h, h, beq_self_eq_true]
    · rw [if_neg h, beq_false_of_ne h]

theorem ikAdd_find (lps : List Name) (nps : Nat) (tys : List InductiveType) (m : NT IndK) (c : Name) :
    (ikAdd lps nps tys m).find? c = match tys.find? (·.name == c) with
      | some t => some { lps, nparams := nps, all := tys.map (·.name), type := t.type,
                         ctors := t.ctors.map fun c => (c.name, c.type) }
      | none => m.find? c := by
  unfold ikAdd
  rw [find?_foldr_insert]
  rfl

theorem IxInv.addE {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (k : KDecl) :
    IxInv base (ix.addE k) ⟨s.E ++ [k], s.env, s.rs, s.ds⟩ := by
  obtain ⟨d, recs⟩ := k
  refine ⟨fun c => ?_, fun n => ?_, ?_, ?_, ?_, fun c => ?_⟩
  · show _ = defValOf (s.E ++ [⟨d, recs⟩]) c
    rw [defValOf_snoc, ← hI.dv c]
    cases d <;> try rfl
    all_goals
      show (NT.insert _ _ _).find? c = _
      rw [NT.find?_insert]
      simp only [defValOf, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      split <;> rfl
  · show _ = bkE n (s.E ++ [⟨d, recs⟩])
    rw [bkE_snoc, ← hI.ind n]
    cases d
    case inductDecl lps nps tys u =>
      show ((tys.map (·.name)).foldl (fun t n => t.push n (nps, tys)) ix.ind).get n = _
      rw [NT.get_foldl_push]; rfl
    all_goals (show ix.ind.get n = _; simp [indEntry])
  · cases d <;> exact hI.rc
  · cases d <;> exact hI.dq
  · cases d <;> exact hI.con
  · show _ = indKOf ((s.E ++ [(⟨d, recs⟩ : KDecl)]).map KDecl.decl) c
    rw [List.map_append, List.map_singleton, indKOf_append, ← hI.ik c]
    cases d
    case inductDecl lps nps tys u => exact ikAdd_find lps nps tys ix.ik c
    all_goals rfl

theorem IxInv.addQ {base : VEnv} {ix : Ix} {E : List KDecl} {env : VEnv} {rs : List RBlock} {ds : List VDefEq}
    (hI : IxInv base ix ⟨E, env, rs, ds⟩) (qs : List VDefEq) : IxInv base (ix.addQ qs) ⟨E, env, rs, ds ++ qs⟩ := by
  refine ⟨hI.dv, hI.ind, hI.rc, fun h d hd => ?_, hI.con, hI.ik⟩
  rcases NT.mem_get_foldl_pushK (fun d : VDefEq => vhead d.lhs) qs ix.dq h d hd with h1 | h1
  · exact List.mem_append_left _ (hI.dq h d h1)
  · exact List.mem_append_right _ h1

theorem IxInv.addR {base : VEnv} {ix : Ix} {E : List KDecl} {env : VEnv} {rs : List RBlock} {ds : List VDefEq}
    (hI : IxInv base ix ⟨E, env, rs, ds⟩) (r : RBlock) : IxInv base (ix.addR r) ⟨E, env, rs ++ [r], ds⟩ := by
  refine ⟨hI.dv, hI.ind, fun c => ?_, hI.dq, hI.con, hI.ik⟩
  show ((blkKeys r).foldl (fun t n => t.push n r) ix.rc).get c = bk blkKeys (rs ++ [r]) c
  rw [NT.get_foldl_push, hI.rc c, bk_snoc]

theorem IxInv.addCore {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (k : KDecl) :
    IxInv base (ix.addCore k) ⟨s.E ++ [k], s.env, coreRecK k.decl s.rs, s.ds⟩ := by
  unfold Ix.addCore
  rw [coreRecK_eq]
  by_cases hd : isNonemptyDecl k.decl = true
  · rw [if_pos hd, if_pos hd]; exact (hI.addE k).addR neR
  · rw [if_neg hd, if_neg hd]; exact hI.addE k

theorem IxInv.addConst {base : VEnv} {ix : Ix} {E : List KDecl} {env env₁ : VEnv} {rs : List RBlock}
    {ds : List VDefEq} {n : Name} {ci : VConstant} (hI : IxInv base ix ⟨E, env, rs, ds⟩)
    (h : env.addConst n ci = some env₁) : IxInv base { ix with con := ix.con.insert n ci } ⟨E, env₁, rs, ds⟩ := by
  refine ⟨hI.dv, hI.ind, hI.rc, hI.dq, fun c => ?_, hI.ik⟩
  show env₁.constants c = match (ix.con.insert n ci).find? c with | some v => some v | none => base.constants c
  rw [addConst_constants h, NT.find?_insert]
  by_cases hn : n = c
  · simp only [hn, ite_true]
  · simp only [hn, ite_false]; exact hI.con c

theorem IxInv.addDefEq {base : VEnv} {ix : Ix} {E : List KDecl} {env : VEnv} {rs : List RBlock}
    {ds : List VDefEq} (hI : IxInv base ix ⟨E, env, rs, ds⟩) (d : VDefEq) :
    IxInv base ix ⟨E, env.addDefEq d, rs, ds⟩ :=
  ⟨hI.dv, hI.ind, hI.rc, hI.dq, hI.con, hI.ik⟩

/-! ### The constants a plain block adds (`BlockModel.add_spec`, `addFold_spec`) -/

theorem foldl_constants {α : Type} (f : VEnv → α → VEnv) (hf : ∀ e x, (f e x).constants = e.constants) :
    ∀ (l : List α) (e : VEnv), (l.foldl f e).constants = e.constants
  | [], _ => rfl
  | x :: l, e => by rw [List.foldl_cons, foldl_constants f hf l, hf]

theorem addEta_iotaFold_constants (b : SBlock) (e : VEnv) :
    (b.addEta (BlockModel.iotaFold b e)).constants = e.constants := by
  unfold SBlock.addEta BlockModel.iotaFold
  rw [foldl_constants VEnv.addDefEq (fun _ _ => rfl)]
  exact foldl_constants _ (fun e d => foldl_constants (fun e q => e.addDefEq (b.iota d q)) (fun _ _ => rfl) _ e) _ e

theorem withTypes_eq (b : SBlock) (env : VEnv) :
    b.withTypes env = addFold env (b.types.map fun t => (t.name, ({ uvars := b.uvars, type := t.type } : VConstant))) := by
  simp only [SBlock.withTypes, addFold, List.foldlM_map]

theorem addFold_frame {env env' : VEnv} {cs : List (Name × VConstant)} (h : addFold env cs = some env')
    {c : Name} (hc : c ∉ cs.map (·.1)) : env'.constants c = env.constants c := by
  obtain ⟨_, _, hle, hfrom, _, _⟩ := addFold_spec h
  cases h' : env'.constants c with
  | none =>
    cases h'' : env.constants c with
    | none => rfl
    | some ci => rw [VEnv.LE.constants hle h''] at h'; cases h'
  | some ci =>
    rcases hfrom c ci h' with ⟨x, hx, h1, _⟩ | h2
    · exact absurd (List.mem_map.mpr ⟨x, hx, h1⟩) hc
    · exact h2.symm

theorem addFold_added {env env' : VEnv} {cs : List (Name × VConstant)} (h : addFold env cs = some env')
    {c : Name} (hc : c ∈ cs.map (·.1)) : ∃ v, env'.constants c = some v := by
  obtain ⟨_, _, _, _, _, hin⟩ := addFold_spec h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact hin x hx

theorem addFold_le {env env' : VEnv} {cs : List (Name × VConstant)} (h : addFold env cs = some env')
    {c : Name} {v : VConstant} (hv : env.constants c = some v) : env'.constants c = some v :=
  VEnv.LE.constants (addFold_spec h).2.2.1 hv

theorem plain_frame {b : SBlock} {env env₁ : VEnv} (h : b.add env = some env₁) {c : Name}
    (hc : c ∉ plainNames b) : (b.addEta env₁).constants c = env.constants c := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := BlockModel.add_spec h
  rw [withTypes_eq] at h1
  unfold plainNames at hc
  simp only [List.mem_append, not_or] at hc
  rw [addEta_iotaFold_constants, addFold_frame h3, addFold_frame h2, addFold_frame h1]
  · simpa [List.map_map] using hc.1.1
  · simpa [BlockModel.ctorConsts, List.map_map] using hc.1.2
  · simpa [BlockModel.recConsts, List.map_map] using hc.2

theorem plain_added {b : SBlock} {env env₁ : VEnv} (h : b.add env = some env₁) {c : Name}
    (hc : c ∈ plainNames b) : ∃ v, (b.addEta env₁).constants c = some v := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := BlockModel.add_spec h
  rw [withTypes_eq] at h1
  rw [addEta_iotaFold_constants]
  unfold plainNames at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨v, hv⟩ := addFold_added h1 (by simpa [List.map_map] using hc)
      exact ⟨v, addFold_le h3 (addFold_le h2 hv)⟩
    · obtain ⟨v, hv⟩ := addFold_added h2 (by simpa [BlockModel.ctorConsts, List.map_map] using hc)
      exact ⟨v, addFold_le h3 hv⟩
  · exact addFold_added h3 (by simpa [BlockModel.recConsts, List.map_map] using hc)

theorem IxInv.plain {base : VEnv} {ix : Ix} {E : List KDecl} {env env₁ : VEnv} {rs : List RBlock}
    {ds : List VDefEq} {b : SBlock} (hI : IxInv base ix ⟨E, env, rs, ds⟩) (h : b.add env = some env₁)
    (tys : List InductiveType) :
    IxInv base { ix with con := conAdd ix.con (plainEnvK tys b env₁) (plainNames b) }
      ⟨E, plainEnvK tys b env₁, rs, ds⟩ := by
  refine ⟨hI.dv, hI.ind, hI.rc, hI.dq, fun c => ?_, hI.ik⟩
  show (plainEnvK tys b env₁).constants c =
    match (conAdd ix.con (plainEnvK tys b env₁) (plainNames b)).find? c with
    | some v => some v | none => base.constants c
  have hk : (plainEnvK tys b env₁).constants = (b.addEta env₁).constants := by
    rw [plainEnvK_constants, addEta_constants]
  rw [conAdd_find?, hk]
  by_cases hc : c ∈ plainNames b
  · obtain ⟨v, hv⟩ := plain_added h hc
    rw [ite_eq_left hc, hv]; rfl
  · rw [ite_eq_right hc, plain_frame h hc]
    exact hI.con c

/-! ## Part 6: the step simulation -/

section
variable {base : VEnv} {zI : NT Unit} {zNs : List Name}
  (hz : ∀ c, (zI.find? c).isSome = zNs.contains c)
include hz

/-- The common end of a T step: the closedness check at the new stage, read through the new index, is the chain's,
and the environment read through it is the stage's own. -/
theorem stepT_end {ix' : Ix} {s' : LS} {cs : List Name} (hI' : IxInv base ix' s')
    (hc : checkAtT zI ix' (reix base ix'.con s'.env) cs = true) :
    (if checkAt zNs s'.E s'.env s'.rs cs then some s' else none) = some ⟨s'.E, reix base ix'.con s'.env, s'.rs, s'.ds⟩ ∧
      IxInv base ix' ⟨s'.E, reix base ix'.con s'.env, s'.rs, s'.ds⟩ := by
  rw [hI'.reix] at hc ⊢
  rw [hI'.checkAtT hz] at hc
  rw [ite_eq_left hc]
  exact ⟨rfl, hI'⟩

theorem stepCoreT_sim {t t' : LT} {k : KDecl} (hI : IxInv base t.ix t.s) (h : stepCoreT zI t k = some t') :
    stepCore zNs t.s k = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  have hI' := IxInv.addCore hI k
  unfold stepCoreT at h
  unfold stepCore
  dsimp only at h hI ⊢
  rw [hI.neOk, hI'.checkAtT hz checkNames] at h
  split at h
  · next hc =>
    cases h
    rw [ite_eq_left hc]
    exact ⟨rfl, hI'⟩
  · cases h

theorem stepDefnT_sim {t t' : LT} {dv : DefinitionVal} (hI : IxInv base t.ix t.s)
    (h : stepDefnT base zI t dv = some t') : stepDefn zNs t.s dv = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  unfold stepDefnT at h
  unfold stepDefn
  dsimp only at h hI ⊢
  rw [hI.trT, hI.trT, hI.PAtBT hz] at h
  split at h
  · next ty val hty hval =>
    rw [hty, hval]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · next hc =>
          cases h
          have hfin := stepT_end hz ((((hI.addE ⟨.defnDecl dv, []⟩).addQ [(mkDV dv ty val).toDefEq]).addConst hadd).addDefEq
            (mkDV dv ty val).toDefEq) hc
          exact hfin
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepThmT_sim {t t' : LT} {tv : TheoremVal} (hI : IxInv base t.ix t.s)
    (h : stepThmT base zI t tv = some t') : stepThm zNs t.s tv = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  unfold stepThmT at h
  unfold stepThm
  dsimp only at h hI ⊢
  rw [hI.trT, hI.PAtBT hz] at h
  split at h
  · next ty hty =>
    rw [hty]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · next hc =>
          cases h
          have hfin := stepT_end hz ((hI.addE ⟨.thmDecl tv, []⟩).addConst hadd) hc
          exact hfin
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepOpaqT_sim {t t' : LT} {ov : OpaqueVal} (hI : IxInv base t.ix t.s)
    (h : stepOpaqT base zI t ov = some t') : stepOpaq zNs t.s ov = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  unfold stepOpaqT at h
  unfold stepOpaq
  dsimp only at h hI ⊢
  rw [hI.trT, hI.PAtBT hz] at h
  split at h
  · next ty hty =>
    rw [hty]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · next hc =>
          cases h
          have hfin := stepT_end hz ((hI.addE ⟨.opaqueDecl ov, []⟩).addConst hadd) hc
          exact hfin
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepPlainT_sim {t t' : LT} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (hI : IxInv base t.ix t.s) (h : stepPlainT base zI t lps nps tys recs = some t') :
    stepPlain zNs t.s lps nps tys recs = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  unfold stepPlainT at h
  unfold stepPlain notNested
  dsimp only at h hI ⊢
  rw [hI.buildK, hI.np, hI.PAtBT hz] at h
  split at h
  · next b hb =>
    rw [hb]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · next hc =>
          cases h
          have hfin := stepT_end hz (((((hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR (RBlock.plain b)).addQ
            (iotaList b ++ plainEtas tys b))).plain hadd tys) hc
          exact hfin
        · cases h
      · cases h
    · cases h
  · cases h

end

/-! ## Edge examples for the trees (METHOD P-H): `.anonymous`, a repeated name (newest wins, as `defValOf`'s fold
and `indParamsOf`'s), an absent name, two names in one bucket, an absent list bucket. -/

example : (((NT.nil : NT Nat).insert .anonymous 1).insert .anonymous 2).find? .anonymous = some 2 := by decide
example : (((NT.nil : NT Nat).insert `a 1).insert `a 2).find? `a = some 2 := by decide
example : (((NT.nil : NT Nat).insert `a 1).insert .anonymous 2).find? `a = some 1 := by decide
example : ((NT.nil : NT Nat).insert `a 1).find? `b = none := by decide
example : ((NT.nil : NT Nat).insert `a 1).find? .anonymous = none := by decide
example : ((NT.ins 5 `a 1 (NT.ins 5 `b 2 (NT.nil : NT Nat))).findK 5).lookup `b = some 2 := by decide
example : ((NT.nil : NT (List Nat)).push `a 1).get `b = [] := by decide

end Soulgem.SpecK.Transfer

/-! # `linkT_sound`, nested-chain tail: the nested step, the run and the link

This file reads the final stage's entries from its own `runB_E` and uses no lemma of the chain about its steps. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## The nested step's readers -/

theorem mem_blkKeys_find {r : RBlock} {d : Nat} (h : d < r.nuser) : (r.b.types[d]!).name ∈ blkKeys r := by
  unfold blkKeys; simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr h, rfl⟩)))))

section
variable {base : VEnv} {ix : Ix} {s : LS}

theorem IxInv.findR (hI : IxInv base ix s) (J : Name) : RBlock.find (ix.rl J) J = RBlock.find s.rs J := by
  unfold Ix.rl RBlock.find
  rw [hI.rc J]
  apply findSome?_bk
  intro r hr
  cases hf : (List.range r.nuser).find? (fun d => (r.b.types[d]!).name == J) with
  | none => rfl
  | some d =>
    exfalso; apply hr
    have hp := List.find?_some hf
    rw [beq_iff_eq] at hp
    rw [← hp]
    exact mem_blkKeys_find (List.mem_range.mp (List.mem_of_find?_eq_some hf))

theorem IxInv.nestedR (hI : IxInv base ix s) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    nestedT ix s.env s.rs lps nps tys recs = nestedE (fun _ => true) linkFuel s.E s.env s.rs lps nps tys recs := by
  unfold nestedT nestedE elimE
  simp only [recViewG_open]
  rw [hI.look, hI.kv, hI.indK]
  simp only [hI.findR]
  rfl

end

/-! ## The constants a nested block adds (`addNested_spec`; `addCertified` adds equations only) -/

theorem nested_frame {tr : Translated} {b : SBlock} {nuser : Nat} {env env₁ : VEnv} (rs : List RBlock)
    (h : addNested tr b nuser env = some env₁) {c : Name} (hc : c ∉ nestedNames tr b nuser) :
    (addCertified tr b nuser rs [] env₁).constants c = env.constants c := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := Nested.addNested_spec h
  unfold nestedNames at hc
  simp only [List.mem_append, not_or] at hc
  rw [addCertified_constants, nIotaFold_constants, addFold_frame h3, addFold_frame h2, addFold_frame h1]
  · simpa [Nested.nTypeConsts, List.map_map, Function.comp_def] using hc.1.1
  · simpa [Nested.nCtorConsts, List.map_map, Function.comp_def] using hc.1.2
  · simpa [Nested.nRecConsts, List.map_map, Function.comp_def] using hc.2

theorem nested_added {tr : Translated} {b : SBlock} {nuser : Nat} {env env₁ : VEnv} (rs : List RBlock)
    (h : addNested tr b nuser env = some env₁) {c : Name} (hc : c ∈ nestedNames tr b nuser) :
    ∃ v, (addCertified tr b nuser rs [] env₁).constants c = some v := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := Nested.addNested_spec h
  rw [addCertified_constants, nIotaFold_constants]
  unfold nestedNames at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨v, hv⟩ := addFold_added h1 (by simpa [Nested.nTypeConsts, List.map_map, Function.comp_def] using hc)
      exact ⟨v, addFold_le h3 (addFold_le h2 hv)⟩
    · obtain ⟨v, hv⟩ := addFold_added h2 (by simpa [Nested.nCtorConsts, List.map_map, Function.comp_def] using hc)
      exact ⟨v, addFold_le h3 hv⟩
  · exact addFold_added h3 (by simpa [Nested.nRecConsts, List.map_map, Function.comp_def] using hc)

theorem IxInv.nested {base : VEnv} {ix : Ix} {E : List KDecl} {env env₁ : VEnv} {rs rs' : List RBlock}
    {ds : List VDefEq} {tr : Translated} {b : SBlock} {nuser : Nat} (hI : IxInv base ix ⟨E, env, rs', ds⟩)
    (h : addNested tr b nuser env = some env₁) :
    IxInv base { ix with con := conAdd ix.con (addCertified tr b nuser rs [] env₁) (nestedNames tr b nuser) }
      ⟨E, addCertified tr b nuser rs [] env₁, rs', ds⟩ := by
  refine ⟨hI.dv, hI.ind, hI.rc, hI.dq, fun c => ?_, hI.ik⟩
  show (addCertified tr b nuser rs [] env₁).constants c =
    match (conAdd ix.con (addCertified tr b nuser rs [] env₁) (nestedNames tr b nuser)).find? c with
    | some v => some v | none => base.constants c
  rw [conAdd_find?]
  by_cases hc : c ∈ nestedNames tr b nuser
  · obtain ⟨v, hv⟩ := nested_added rs h hc
    rw [ite_eq_left hc, hv]; rfl
  · rw [ite_eq_right hc, nested_frame rs h hc]
    exact hI.con c

/-! ## The step simulation -/

/-- A nested declaration fails the plain step at its `notNested` test. -/
theorem stepPlain_nested {zNs : List Name} {s : LS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} (h : notNested s.E nps tys = false) : stepPlain zNs s lps nps tys recs = none := by
  unfold stepPlain
  split
  · rw [h, Bool.false_and]; rfl
  · rfl

section
variable {base : VEnv} {zI : NT Unit} {zNs : List Name} (hz : ∀ c, (zI.find? c).isSome = zNs.contains c)
include hz

/-- A T step whose check through the new index fails: the chain's check at the stage fails too. -/
theorem stepT_none {ix' : Ix} {s' : LS} {cs : List Name} (hI' : IxInv base ix' s')
    (hc : ¬ checkAtT zI ix' (reix base ix'.con s'.env) cs = true) :
    (if checkAt zNs s'.E s'.env s'.rs cs then some s' else none) = none := by
  rw [hI'.reix, hI'.checkAtT hz] at hc
  rw [ite_eq_right hc]

/-- The plain T step fails exactly when the chain's does (`stepBT` then tries the nested step, as `stepB` does). -/
theorem stepPlainT_none {t : LT} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (hI : IxInv base t.ix t.s) (h : stepPlainT base zI t lps nps tys recs = none) :
    stepPlain zNs t.s lps nps tys recs = none := by
  obtain ⟨s, ix⟩ := t
  unfold stepPlainT at h
  unfold stepPlain notNested
  dsimp only at h hI ⊢
  rw [hI.buildK, hI.np, hI.PAtBT hz] at h
  split at h
  · next b hb =>
    rw [hb]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · cases h
        · next hc =>
          have hfin := stepT_none hz (((((hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR (RBlock.plain b)).addQ
            (iotaList b ++ plainEtas tys b))).plain hadd tys) hc
          exact hfin
      · next hadd => rw [hadd]
    · next hg => rw [ite_eq_right hg]
  · next hb => rw [hb]

theorem stepNestedT_sim {t t' : LT} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (hI : IxInv base t.ix t.s)
    (h : stepNestedT base zI t lps nps tys recs = some t') :
    stepNested zNs t.s lps nps tys recs = some t'.s ∧ IxInv base t'.ix t'.s := by
  obtain ⟨s, ix⟩ := t
  unfold stepNestedT at h
  unfold stepNested notNested
  dsimp only at h hI ⊢
  rw [hI.nestedR, hI.np, hI.PAtBT hz] at h
  split at h
  · next ud tr b fams hn =>
    rw [hn]; dsimp only
    split at h
    · next hg =>
      rw [ite_eq_left hg]
      split at h
      · next env₁ hadd =>
        rw [hadd]; dsimp only
        split at h
        · next hc =>
          cases h
          have hfin := stepT_end hz (((((hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR
            { b := b, nuser := ud.types.length, tr := tr }).addQ (nestedIotas tr b ud.types.length))).nested
            (rs := s.rs) hadd) hc
          exact hfin
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepBT_sim {t t' : LT} {k : KDecl} (hI : IxInv base t.ix t.s)
    (h : stepBT base zI t k = some t') : stepB base zNs t.s k = some t'.s ∧ IxInv base t'.ix t'.s := by
  unfold stepBT at h
  unfold stepB
  by_cases hcl : coreLikeB base k.decl = true
  · rw [ite_eq_left hcl] at h ⊢
    exact stepCoreT_sim hz hI h
  · rw [ite_eq_right hcl] at h ⊢
    split at h
    · exact stepDefnT_sim hz hI h
    · exact stepThmT_sim hz hI h
    · exact stepOpaqT_sim hz hI h
    · rename_i lps nps tys recs
      dsimp only
      by_cases hn : notNestedP t.ix.np nps tys = true
      · rw [ite_eq_left hn] at h
        split at h
        · next t₁ h₁ =>
          cases h
          obtain ⟨e, hI'⟩ := stepPlainT_sim hz hI h₁
          rw [e]
          exact ⟨rfl, hI'⟩
        · next h₁ =>
          rw [stepPlainT_none hz hI h₁]
          exact stepNestedT_sim hz hI h
      · rw [ite_eq_right hn] at h
        dsimp only at h
        have hnn : notNested t.s.E nps tys = false := by
          unfold notNested; rw [← hI.np]; exact Bool.eq_false_iff.mpr hn
        rw [stepPlain_nested hnn]
        exact stepNestedT_sim hz hI h
    · cases h

theorem runT_sim : ∀ {ks : List KDecl} {t t' : LT}, IxInv base t.ix t.s →
    runT base zI t ks = some t' → runB base zNs t.s ks = some t'.s ∧ IxInv base t'.ix t'.s
  | [], t, t', hI, h => by
    unfold runT at h
    cases h
    exact ⟨rfl, hI⟩
  | k :: ks, t, t', hI, h => by
    unfold runT at h
    split at h
    · next t₁ h₁ =>
      obtain ⟨e1, hI1⟩ := stepBT_sim hz hI h₁
      obtain ⟨e2, hI2⟩ := runT_sim hI1 h
      refine ⟨?_, hI2⟩
      unfold runB
      rw [e1]
      exact e2
    · cases h

end

/-! ## The link -/

theorem stepB_E {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl} (h : stepB base zNs s k = some s') :
    s'.E = s.E ++ [k] := by
  unfold stepB at h
  split at h
  · unfold stepCore at h
    split at h
    · cases h; rfl
    · cases h
  · split at h
    · unfold stepDefn at h
      try dsimp only at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · unfold stepThm at h
      try dsimp only at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · unfold stepOpaq at h
      try dsimp only at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · split at h
      · next h₁ =>
        cases h
        unfold stepPlain at h₁
        try dsimp only at h₁
        repeat' split at h₁
        all_goals first | (cases h₁; rfl) | cases h₁
      · unfold stepNested at h
        try dsimp only at h
        repeat' split at h
        all_goals first | (cases h; rfl) | cases h
    · cases h

theorem runB_E {base : VEnv} {zNs : List Name} : ∀ {ks : List KDecl} {s s' : LS},
    runB base zNs s ks = some s' → s'.E = s.E ++ ks
  | [], s, s', h => by
    cases h; exact (List.append_nil _).symm
  | k :: ks, s, s', h => by
    unfold runB at h
    split at h
    · next s₁ h₁ =>
      rw [runB_E h, stepB_E h₁, List.append_assoc, List.singleton_append]
    · cases h

example {base : VEnv} {zNs : List Name} {s : LS} : runB base zNs s [] = some s := rfl

theorem linkT_sound {base : VEnv} {zE : List KDecl}
    {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zRcs : List RBlock}
    (h : linkT base zE zConsts zDefs zRcs = true) : linkB base zE zConsts zDefs zRcs = true := by
  have hz := mkZ_find? (zConsts.map Prod.fst)
  have hI0 := IxInv.empty base
  unfold linkT at h
  unfold linkB
  rw [Bool.and_eq_true] at h ⊢
  obtain ⟨h0, h1⟩ := h
  have h0' : checkAt (zConsts.map Prod.fst) [] base [] (zConsts.map Prod.fst) = true :=
    (hI0.checkAtT hz (zConsts.map Prod.fst)).symm.trans h0
  refine ⟨h0', ?_⟩
  split at h1
  · next t ht =>
    obtain ⟨e, hIt⟩ := runT_sim hz hI0 ht
    have e' : runB base (zConsts.map Prod.fst) ⟨[], base, [], []⟩ zE = some t.s := e
    have hE : t.s.E = zE := (runB_E e').trans (List.nil_append zE)
    rw [e']
    dsimp only
    simp only [Bool.and_eq_true, List.all_eq_true] at h1 ⊢
    obtain ⟨⟨hrs, hcs⟩, hds⟩ := h1
    refine ⟨⟨hrs, fun p hp => ?_⟩, fun p hp => ?_⟩
    · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcs p hp
      rw [hIt.hasCore, hE] at hc2 hc3
      refine ⟨⟨hc1, ?_⟩, hc3⟩
      unfold coreClosedB
      split <;> rename_i hm
      · rw [hm] at hc2; exact hc2
      · rfl
    · obtain ⟨d, hd, hdd⟩ := List.any_eq_true.mp (hds p hp)
      exact List.any_eq_true.mpr ⟨d, hIt.dq _ d hd, hdd⟩
  · cases h1

end Soulgem.SpecK.Transfer

#print axioms Soulgem.SpecK.Transfer.trF_trK_eq
#print axioms Soulgem.SpecK.Transfer.Step.le
#print axioms Soulgem.SpecK.Transfer.Step.shape
#print axioms Soulgem.SpecK.Transfer.Steps.inv
#print axioms Soulgem.SpecK.Transfer.Step.same
#print axioms Soulgem.SpecK.Transfer.Rel.stepB
#print axioms Soulgem.SpecK.Transfer.nestedE_agree
#print axioms Soulgem.SpecK.Transfer.chain_rel
#print axioms Soulgem.SpecK.Transfer.CG.step
#print axioms Soulgem.SpecK.Transfer.runB_sound
#print axioms Soulgem.SpecK.Transfer.linkB_sound
#print axioms Soulgem.SpecK.Transfer.chain_agree
#print axioms Soulgem.SpecK.Transfer.closureGoodB_sound
#print axioms Soulgem.SpecK.Transfer.hbase_coreEnv
#print axioms Soulgem.SpecK.Transfer.item_image_at_prefix
#print axioms Soulgem.SpecK.Transfer.linkT_sound
