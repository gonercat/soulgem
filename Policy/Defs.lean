import LeanExport.Parse
import Policy.ReplayVendored
import Policy.Pin436

/-!
# The input policy P at v4.36.0

P is a decidable predicate on the official checker's own parse of an export: the `ExportedEnv` that
`LeanExport.parseStream` (lib/lean/LeanExport/Parse.lean of the v4.36.0 toolchain, 611c117b) builds and
`checkExport` replays (src/LeanChecker.lean:64-68). No second parser carries weight.

`B` is the baseline: the parse of the 4.36 Init export (sha256 93b61a43...). `B_K` is the dependency closure in
`B` of the roots below, computed here and never listed by hand. The clauses, at 4.36:
0. the pinned baseline: every entry of `Pin.pinned` (Policy/Pin436.lean, generated from the same export by
   Policy/PinGen.lean) is a member of `B_K`, `B`'s entry there equals it by `ciEq`, and every name it refers to
   (`refs`) is pinned too. On the claim's `B` this holds (`B_K` is closed under `refs`) and P is unchanged; it lets
   a statement read `B_K`'s entries, and their closure, off a Lean term, so the exclusions take `B` free
   (`Policy/Pinned.lean`);
1. presence and equality: every member of `B_K` is in `E` and equal to `B`'s, every field compared up to binder
   names and binder info (`ciEq`, Replay's own equality);
2. no shadowing: every keyed name is in `B_K` (with clause 1 and the parse's refusal of a duplicate name,
   Parse.lean:100-103, no declaration of `E` outside `B_K` has a keyed name);
3. inductive headers, as Replay groups a block (src/Lean/Replay.lean:102-120 at 4.36);
4. native reduction: empty at 4.36 (src/kernel/type_checker.cpp has no `reduce_native`);
5. every `quotInfo` is named `Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind` (LeanChecker.lean:70, 80).
`InPolicyB B E` is that P, and `policyB` decides it by definition. The claim's P is `InPolicy E` (below):
clauses 0 and 1 compare `E` with the literal directly, and every `E` in `InPolicyB B E` is in it.

Equality is structural and defined here: `Level.beq` and `Expr.equal` are opaque externs (src/Lean/Level.lean:255,
src/Lean/Expr.lean:818 at 4.36), so they cannot be P's definition.
-/

namespace Soulgem.Policy

open Lean

/-! ## The keyed names and the roots of `B_K` -/

/-- The names the 4.36 kernel and checker key on (regenerated at 611c117b; `Policy/keyedcheck.py`
compares this list with the source's name literals in both directions):
- src/kernel/type_checker.cpp:1244-1264: `Bool.true`, `eagerReduce`, `Nat.zero` ... `Nat.shiftRight`,
  `String.ofList`;
- `Bool.false`: the result of native `beq`/`ble` (`mk_bool_false`, type_checker.cpp:601, 665);
- src/kernel/inductive.cpp (literal-to-constructor expansion): `Char`, `Char.ofNat`, `List.cons`, `List.nil`;
- src/kernel/quot.cpp: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Eq`;
- src/Lean/Expr.lean (`lean_lit_type`): `Nat`, `String`. -/
def keyedNames : List Name :=
  [`Bool.true, `Bool.false, `eagerReduce,
   `Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.mod, `Nat.div, `Nat.beq,
   `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
   `String.ofList, `Char, `Char.ofNat, `List.cons, `List.nil,
   `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq, `Nat, `String]

/-- `Core.coreEnv`'s 16 names (Soulgem/CoreModel.lean `coreConsts`; `Checks/PolicyCore.lean` checks the two
lists are equal, so this is no second copy). -/
def coreNames : List Name :=
  [`Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec, `propext,
   `Classical.choice, `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound]

/-- The keyed names, M's base, the `Nat` and `Decidable`, and `False`. -/
def roots : List Name := keyedNames ++ coreNames ++ [`Nat, `Decidable, `False]

/-! ## `B_K`: the dependency closure in `B` -/

def exprConsts : Expr → Array Name → Array Name
  | .const n _, acc => acc.push n
  | .app f a, acc => exprConsts a (exprConsts f acc)
  | .lam _ t b _, acc => exprConsts b (exprConsts t acc)
  | .forallE _ t b _, acc => exprConsts b (exprConsts t acc)
  | .letE _ t v b _, acc => exprConsts b (exprConsts v (exprConsts t acc))
  | .mdata _ e, acc => exprConsts e acc
  | .proj s _ e, acc => exprConsts e (acc.push s)
  | _, acc => acc

/-- The names a declaration depends on: its type, its value, its block (`all`), its constructors, its inductive,
its recursor rules. `.proj s ..` names the structure `s`, which the kernel looks up (type_checker.cpp `infer_proj`). -/
def refs : ConstantInfo → Array Name
  | .axiomInfo a => exprConsts a.type #[]
  | .defnInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .thmInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .opaqueInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .quotInfo a => exprConsts a.type #[]
  | .inductInfo a => exprConsts a.type (a.all.toArray ++ a.ctors.toArray)
  | .ctorInfo a => exprConsts a.type #[a.induct]
  | .recInfo a =>
      a.rules.foldl (fun acc r => exprConsts r.rhs (acc.push r.ctor)) (exprConsts a.type a.all.toArray)

abbrev Env := Std.HashMap Name ConstantInfo

/-- One round: the names referenced by `frontier` and not yet in `seen`. A name absent from `B` is kept in `seen`
(and reported by `missingInB`). -/
def closeStep (B : Env) (seen : Std.HashSet Name) (frontier : Array Name) : Std.HashSet Name × Array Name :=
  frontier.foldl (init := (seen, #[])) fun (seen, next) n =>
    match B[n]? with
    | none => (seen, next)
    | some c => (refs c).foldl (init := (seen, next)) fun (seen, next) m =>
        if seen.contains m then (seen, next) else (seen.insert m, next.push m)

/-- Each round adds at least one name or ends, and every added name is a root or occurs in `B`, so `B.size +
roots.length + 1` rounds suffice for a closed `B`; `none` if they do not (never seen). -/
def closureFuel (B : Env) : Nat → Std.HashSet Name → Array Name → Option (Std.HashSet Name)
  | 0, _, _ => none
  | fuel + 1, seen, frontier =>
      if frontier.isEmpty then some seen
      else
        let (seen', next) := closeStep B seen frontier
        closureFuel B fuel seen' next

def bk (B : Env) : Option (Std.HashSet Name) :=
  let seen := roots.foldl (fun s n => s.insert n) ({} : Std.HashSet Name)
  closureFuel B (B.size + roots.length + 1) seen roots.toArray

/-- Members of `B_K` that `B` does not declare: a root or a reference `B` lacks. Must be empty for a baseline. -/
def missingInB (B : Env) (k : Std.HashSet Name) : Array Name :=
  k.fold (init := #[]) fun acc n => if B.contains n then acc else acc.push n

/-! ## The clauses (each returns its violations; P holds when all are empty) -/

/-- Clause 1: every member of `B_K` is in `E` and equal to `B`'s. -/
def clause1 (B E : Env) (k : Std.HashSet Name) : Array Name :=
  k.fold (init := #[]) fun acc n =>
    match B[n]?, E[n]? with
    | some b, some e => if ciEq b e then acc else acc.push n
    | _, _ => acc.push n

/-- Clause 2: every keyed name is in `B_K`. -/
def clause2 (k : Std.HashSet Name) : Array Name :=
  keyedNames.foldl (init := #[]) fun acc n => if k.contains n then acc else acc.push n

/-! ### The replay trace

P runs Replay's own code, `Policy/ReplayVendored.lean`, generated from the toolchain's src/lean/Lean/Replay.lean by
`Policy/vendor_replay.py` (pure monad, fuel, kernel replaced by `Policy/ReplayModel.lean`'s model), on the map
`checkExport` replays. Every reading below that rests on a Replay action takes the action from the run's trace, so no
precondition is restated here (a name is sent only when it is in its own `all`; a recursor is compared only when it is
neither unsafe nor partial).

Why the trace is R's: Replay's control flow reads only `newConstants` (E's map, the same object), its own state, and
the kernel environment, through `addDecl`'s result and `find?` (the theorem test and the two postponed checks). The
model adds the names the kernel adds for each declaration (`addedNames`, `modelAddDecl`) and refuses only a name
declared twice, a quotient name E lacks, or a kind Replay never sends. So when R's replay and the model's both return,
they made the same sends in the same order and compared the same constructors and recursors. When the model refuses,
P is false: the model may refuse more than the kernel, never accept a run the kernel refuses that changes the trace. -/

/-- checkExport's quotient targets (src/LeanChecker.lean:71 at 4.36): erased from the map before replay. -/
def quotTargets : List Name := [`Quot.mk, `Quot.lift, `Quot.ind]

/-- The names checkExport compares with the kernel's after replay whenever E holds them (LeanChecker.lean:75-83). -/
def quotPostChecked : List Name := `Quot :: quotTargets

/-- The trace with a memo of used-constant sets: `used[n]` serves a name not in `dirty` (`ModelEnv.usedOf`). With
`used[n] = usedConsts E[n]` for every `n` it serves, this is `replayTrace E` (a memo of a pure function); the mutants
instrument builds `used` from the honest export and lists every changed name in `dirty`, and checks the equality on a
sample of mutants against `policyL`. -/
def replayTraceCached (E : Env) (used : Std.HashMap Name NameSet) (dirty : Std.HashSet Name) :
    Except String ModelEnv :=
  match Vendored.replay (quotTargets.foldl (init := E) (·.erase ·)) { eMap := E, hMap := E, used, dirty } with
  | .ok T => .ok T
  | .error e => .error (toString e)

/-- R's replay of E as `checkExport` runs it (LeanChecker.lean:70-74), with Replay's own code over the model. -/
def replayTrace (E : Env) : Except String ModelEnv := replayTraceCached E {} {}

/-- E's recursor `x`, only when Replay compared it with the kernel's (`checkPostponedRecursors`): it is in the trace.
This replaces a `comparedRec?` that restated Replay's skip rule (Replay.lean:182); the
trace also leaves out a recursor Replay skips for any other reason (a name in a sent block's `all` is erased from
`remaining`, Replay.lean:106-108). -/
def comparedRec? (E : Env) (T : ModelEnv) (x : Name) : Option RecursorVal :=
  if T.comparedRecs.contains x then
    match E[x]? with
    | some (.recInfo R) => some R
    | _ => none
  else none

/-- Each inductive type name of a sent block, with the declaration Replay sent for it (one block per name: the model
refuses a name declared twice). -/
def sentBlocks (T : ModelEnv) : Std.HashMap Name DeclKey :=
  T.sent.foldl (init := {}) fun m (key, _) => key.types.foldl (init := m) fun m (t, _, _) => m.insert t key

/-! ### The computed-field bullet

The kernel computes four fields of an `inductInfo` itself, and P needs E's values to be the kernel's. Each
is read here off a recursor of E that the trace shows Replay compared with the kernel's (`comparedRec?`), and
off the declaration the trace shows Replay sent (`sentBlocks`), so the values are the kernel's whenever R accepts. Source (src/kernel/inductive.cpp at 611c117b):
- `numIndices`: the inductive gets `m_nindices[idx]` (:360) and its recursor the same `m_nindices[d_idx]` (:804).
- `numNested`: `nnested = res.m_aux2nested.size()` (`environment::add_inductive`), one auxiliary type each; the
  recursor's `nmotives = Cs.size()` (:787), one motive per type of the auxiliary block; restore keeps both (:1273,
  :1287). So `numMotives = all.length + numNested`.
- `isRec`, `isReflexive`: `is_rec` (:296) and `is_reflexive` (:325), run once per block over the constructors of the
  auxiliary declaration (:349-361) and copied at restore (:1290). Those constructors are E's own (every binder,
  parameters included: a parameter's domain is only checked definitionally equal to the type's) and the auxiliary
  ones. The fields of an auxiliary constructor survive restored in its minor premise of the block's recursor: the
  first `nfields` binders (`mk_rec_infos` binds `b_u` from the constructor's own binders; `nfields` is in the rule of
  the auxiliary recursor `main.rec_i`, :1196). Restore replaces an auxiliary application by a nested occurrence whose
  arguments name a member, so "names a member" and `is_pi` read the same before and after. -/

/-- `e` names a member of the block (`is_ind_occ` over `m_ind_cnsts`, inductive.cpp:300-306; an auxiliary type is
restored to a nested occurrence that names a member). -/
def namesMember (all : List Name) : Expr → Bool
  | .const c _ => all.contains c
  | .app f a => namesMember all f || namesMember all a
  | .lam _ t b _ | .forallE _ t b _ => namesMember all t || namesMember all b
  | .letE _ t v b _ => namesMember all t || namesMember all v || namesMember all b
  | .mdata _ e | .proj _ _ e => namesMember all e
  | _ => false

/-- The binder domains of the first `k` binders of `t` (all of them when `k` is `none`); syntactic, as `is_rec`. -/
def domains : Expr → Option Nat → List Expr
  | .forallE _ d b _, none => d :: domains b none
  | .forallE _ d b _, some (k + 1) => d :: domains b (some k)
  | _, _ => []

/-- The minor premises of a recursor type: binders `numParams + numMotives` to `+ numMinors`. -/
def minors (R : RecursorVal) : List Expr :=
  ((domains R.type none).drop (R.numParams + R.numMotives)).take R.numMinors

/-- The binder domains `is_rec` and `is_reflexive` read for a sent block `key`: every binder of every constructor
type Replay sent, then the field binders of each auxiliary constructor's minor premise in `R` (the compared recursor
of a member), with `nfields` from the rules of the compared `main.rec_1 ... main.rec_numNested`, where `main` is the
first type of the sent declaration. `none` when an auxiliary recursor was not compared, or the counts disagree (then
clause 3 fails). -/
def blockDomains (E : Env) (T : ModelEnv) (key : DeclKey) (numNested : Nat) (R : RecursorVal) :
    Option (List Expr) := do
  let (main, _, _) ← key.types.head?
  let orig := key.types.map fun (_, _, cs) => cs.map fun (_, ty) => domains ty none
  let origCount := orig.foldl (fun s cs => s + cs.length) 0
  let auxNf ← (List.range numNested).mapM fun i => do
    let A ← comparedRec? E T (Name.str main s!"rec_{i + 1}")
    pure (A.rules.map (·.nfields))
  let auxNf := auxNf.flatten
  let ms := minors R
  if ms.length != R.numMinors || ms.length != origCount + auxNf.length then none
  let aux := (ms.drop origCount).zip auxNf |>.map fun (m, k) => domains m (some k)
  pure ((orig.flatten ++ aux).flatten)

/-- The computed-field bullet for a safe `inductInfo` `I` named `n`: Replay sent `n` in a block and compared `n.rec`,
and the four fields equal what the kernel's construction gives, read as above. Recursor names are the kernel's:
`I + name("rec")` and `append_after(i)` (inductive.cpp:23-24, :1198), a plain component append, so `Name.str`; Lean's
`++` would move a hygienic name's macro scopes (Init/Prelude.lean:5901-5911) and miss the recursor. -/
def computedOk (E : Env) (T : ModelEnv) (sent : Std.HashMap Name DeclKey) (n : Name) (I : InductiveVal) : Bool :=
  match sent[n]?, comparedRec? E T (Name.str n "rec") with
  | some key, some R =>
    let names := key.types.map (·.1)
    R.numIndices == I.numIndices && R.numMotives == names.length + I.numNested &&
      match blockDomains E T key I.numNested R with
      | some ds =>
        I.isRec == ds.any (namesMember names) &&
          I.isReflexive == ds.any (fun d => d.isForall && namesMember names d)
      | none => false
  | _, _ => false

/-- Clause 3: the computed fields of every safe `inductInfo`. The rest of an inductive's
record and its headers are clause 6's. -/
def clause3 (E : Env) (T : ModelEnv) : Array Name :=
  let sent := sentBlocks T
  E.fold (init := #[]) fun acc n c =>
    match c with
    | .inductInfo I => if c.isUnsafe || c.isPartial || computedOk E T sent n I then acc else acc.push n
    | _ => acc

/-- Clause 4: native reduction. 4.36's type checker has none, so the clause asks nothing. -/
def clause4 (_E : Env) : Array Name := #[]

def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Clause 5: every `quotInfo` has a quotient name. -/
def clause5 (E : Env) : Array Name :=
  E.fold (init := #[]) fun acc n c =>
    match c with
    | .quotInfo _ => if quotNames.contains n then acc else acc.push n
    | _ => acc

/-- A safe, non-partial name of E is accounted for when R's environment ends with E's record under it, as the trace
shows: a quotient name is compared by checkExport's post-check; otherwise the model's environment holds E's record
and Replay compared it (a constructor or recursor), sent it as given (a definition, theorem, opaque or axiom), or
built it from a sent block (an inductive: the model builds the kernel's record from the sent declaration, inductive.cpp
:349-361, with the computed fields taken from E, which clause 3 checks). -/
def accounted (T : ModelEnv) (n : Name) (c : ConstantInfo) : Bool :=
  quotPostChecked.contains n ||
    (match T.find? n with | some c' => ciEq c' c | none => false) &&
      match c with
      | .ctorInfo _ => T.comparedCtors.contains n
      | .recInfo _ => T.comparedRecs.contains n
      | .inductInfo _ => T.built.contains n
      | .quotInfo _ => false
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => T.given.contains n

/-- Clause 6: every safe, non-partial name of E is accounted for. -/
def clause6 (E : Env) (T : ModelEnv) : Array Name :=
  E.fold (init := #[]) fun acc n c => if c.isUnsafe || c.isPartial || accounted T n c then acc else acc.push n

/-! ### Clause 0: the pinned baseline -/

/-- The pinned entry named `n` (Policy/Pin436.lean). -/
def pinOf (n : Name) : Option ConstantInfo := Pin.pinned.find? (·.name == n)

/-- The pinned entry `c` names a member of `B_K`, every name it refers to is pinned, and `B`'s entry there equals it
(`ciEq c b`). The middle conjunct makes the literal closed under `refs`, a fact about the literal
alone that the kernel could not afford to decide (about 1.3M name comparisons for `String.ofList`'s closure), so P's
evaluation checks it once per run. -/
def pinOk (B : Env) (k : Std.HashSet Name) (c : ConstantInfo) : Bool :=
  k.contains c.name && (refs c).all (fun m => (pinOf m).isSome) && match B[c.name]? with
    | some b => ciEq c b
    | none => false

/-- Clause 0: the pinned entries that fail `pinOk`. -/
def clause0 (B : Env) (k : Std.HashSet Name) : Array Name :=
  Pin.pinned.foldl (init := #[]) fun acc c => if pinOk B k c then acc else acc.push c.name

/-- P's clauses over the parsed maps, given `B_K` and the replay trace of `E`. -/
def policyOnTrace (B E : Env) (k : Std.HashSet Name) (T : ModelEnv) : Bool :=
  (clause0 B k).isEmpty && (missingInB B k).isEmpty && (clause1 B E k).isEmpty && (clause2 k).isEmpty &&
    (clause3 E T).isEmpty && (clause4 E).isEmpty && (clause5 E).isEmpty && (clause6 E T).isEmpty

/-- P over the parsed maps, given `B_K`. -/
def policyWith (B E : Env) (k : Std.HashSet Name) : Bool :=
  match replayTrace E with
  | .ok T => policyOnTrace B E k T
  | .error _ => false

/-- P relative to a baseline parse `B`, decided: the reference the claim's P is compared with
(`inPolicy_of_inPolicyB`, Policy/Pinned.lean). Every P evaluation (`evalOn`, Policy/Run.lean) evaluates it with `B` =
the export it reads; on the pinned Init export that value inhabits the containment's hypothesis at `B` = Init. -/
def policyB (B E : LeanExport.ExportedEnv) : Bool :=
  match bk B.constMap with
  | some k => policyWith B.constMap E.constMap k
  | none => false

/-- P with its baseline: `E` in P relative to `B`, whose intended value is the parse of the 4.36 Init
export (sha256 93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba). -/
def InPolicyB (B E : LeanExport.ExportedEnv) : Prop := policyB B E = true

/-! ### The claim's P over the pinned literal

Clause 0 fixes `B`'s entries at the pinned names to the literal, so once it holds, clause 1 compares `E` with the
literal, and `B` is read for nothing else (`refs` and `ciEq` agree on `ciEq`-equal entries, so `B_K` is the literal's
names). The claim's P therefore reads `E` and the literal only: no baseline parse, no digest, no file but `E`. Every
`E` in `InPolicyB B` is in this one for every `B` (`inPolicy_of_inPolicyB`, kernel-checked). That theorem has content
only where its hypothesis is inhabited, and `InPolicyB B` is empty for every `B` whose clause 0 fails, so the literal's
provenance is a run fact: `evalOn` computes `B_K` of the export it reads, requires it to be exactly the literal's names
and evaluates `policyB` with `B` = that export, and the run on the pinned Init export is the witness at `B` = Init.
The converse at Init is argued, not proved here, and not needed by any statement. -/

/-- The literal is closed under `refs`: every name a pinned entry refers to is pinned. A fact about
the literal alone that the kernel could not afford to decide (about 1.3M name comparisons for `String.ofList`'s
closure), so P's evaluation checks it. -/
def litClosed : Bool := Pin.pinned.all fun c => (refs c).all fun m => (pinOf m).isSome

/-- Clause L (clauses 0 and 1 over the literal): the pinned entries that `E` lacks or holds unequal (`ciEq c e`, the
literal first, as clause 0 compares). -/
def clauseLit (E : Env) : Array Name :=
  Pin.pinned.foldl (init := #[]) fun acc c => match E[c.name]? with
    | some e => if ciEq c e then acc else acc.push c.name
    | none => acc.push c.name

/-- The claim's P on `E`'s map, given `E`'s replay trace. Clause 2 (the keyed names are in `B_K`) is the kernel's
`keyedNames_pinned` (Policy/Pinned.lean), a fact of the literal. -/
def policyLOnTrace (E : Env) (T : ModelEnv) : Bool :=
  litClosed && (clauseLit E).isEmpty && (clause3 E T).isEmpty && (clause4 E).isEmpty && (clause5 E).isEmpty &&
    (clause6 E T).isEmpty

/-- The claim's P on `E`'s map (the mutants instrument calls this, so it scores P itself). -/
def policyL (E : Env) : Bool :=
  match replayTrace E with
  | .ok T => policyLOnTrace E T
  | .error _ => false

/-- The claim's hypothesis on an export: `E` is in P. -/
def InPolicy (E : LeanExport.ExportedEnv) : Prop := policyL E.constMap = true

instance (E : LeanExport.ExportedEnv) : Decidable (InPolicy E) :=
  inferInstanceAs (Decidable (policyL E.constMap = true))

end Soulgem.Policy
