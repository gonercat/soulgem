module

public import Soulgem.Statement.FormatFacts

/-! `Denotes` for a concrete text, computed by the kernel: the JSON reader with a bound on its depth, and
`State` with lists for its hash maps, whose hashes the kernel does not compute. -/

@[expose] public section

namespace Soulgem

namespace Json

mutual

def valueF : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, s => match s with
    | 'n' :: 'u' :: 'l' :: 'l' :: s => some (.null, s)
    | 't' :: 'r' :: 'u' :: 'e' :: s => some (.bool true, s)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: s => some (.bool false, s)
    | '"' :: s => do
      let (cs, s) ← string s
      return (.str (.ofList cs), s)
    | '[' :: s => match ws s with
      | ']' :: s => some (.arr [], s)
      | s => do
        let (xs, s) ← elementsF n s
        return (.arr xs, s)
    | '{' :: s => match ws s with
      | '}' :: s => some (.obj [], s)
      | s => do
        let (kvs, s) ← membersF n s
        return (.obj kvs, s)
    | s => do
      let (n, s) ← number s
      return (.num n, s)

def elementsF : Nat → List Char → Option (List Json × List Char)
  | 0, _ => none
  | n + 1, s => do
    let (x, s) ← valueF n s
    match ws s with
    | ']' :: s => return ([x], s)
    | ',' :: s =>
      let (xs, s) ← elementsF n (ws s)
      return (x :: xs, s)
    | _ => none

def membersF : Nat → List Char → Option (List (String × Json) × List Char)
  | 0, _ => none
  | n + 1, s => do
    let '"' :: s := s | none
    let (k, s) ← string s
    let ':' :: s := ws s | none
    let (v, s) ← valueF n (ws s)
    match ws s with
    | '}' :: s => return ([(.ofList k, v)], s)
    | ',' :: s =>
      let (kvs, s) ← membersF n (ws s)
      return ((.ofList k, v) :: kvs, s)
    | _ => none

end

theorem valueF_ok (n : Nat) : (∀ s r, valueF n s = some r → value s = some r) ∧
    (∀ s r, elementsF n s = some r → elements s = some r) ∧ ∀ s r, membersF n s = some r → members s = some r := by
  induction n with
  | zero => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun s r h => ?_, fun s r h => ?_, fun s r h => ?_⟩
    · unfold valueF at h
      split at h
      all_goals rw [value]
      all_goals first | exact h | skip
      · split at h
        · next e => rw [e]; exact h
        · next hn =>
          obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
          split
          · next e => exact (hn _ e).elim
          · rw [h2 _ _ hx]; exact h
      · split at h
        · next e => rw [e]; exact h
        · next hn =>
          obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
          split
          · next e => exact (hn _ e).elim
          · rw [h3 _ _ hx]; exact h
      all_goals assumption
    · unfold elementsF at h
      obtain ⟨⟨x, t⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [elements, h1 _ _ hx]
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      split at h
      · next e => simp only [e]; exact h
      · next e =>
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [e]; rw [h2 _ _ hy]; exact h
      · cases h
    · unfold membersF at h
      split at h
      · obtain ⟨⟨x, t⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
        rw [members]
        simp only [Option.bind_eq_bind, hx, Option.bind_some] at h ⊢
        split at h
        · next e =>
          obtain ⟨⟨y, t⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [e]
          rw [h1 _ _ hy, Option.bind_some]
          simp only at h ⊢
          split at h
          · next e => simp only [e]; exact h
          · next e =>
            obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
            simp only [e]; rw [h3 _ _ hz]; exact h
          · cases h
        · cases h
      · cases h

def parseF (n : Nat) (s : List Char) : Option Json :=
  (valueF n (ws s)).bind fun x => match ws x.2 with
    | [] => some x.1
    | _ => none

theorem parseF_ok {n : Nat} {s : List Char} {j : Json} (h : parseF n s = some j) : parse s = some j := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  rw [parse, (valueF_ok n).1 _ _ hx]
  split at h
  · next e => simp only [Option.bind_eq_bind, Option.bind_some]; rw [e]; exact h
  · cases h

end Json

structure ListTables where
  names : List (Nat × Name) := [(0, .anonymous)]
  levels : List (Nat × RawLevel) := [(0, .zero)]
  terms : List (Nat × Tree) := []
  decls : List Decl := []

namespace ListTables

variable (σ : ListTables)

def name (j : Json) : Option Name := j.nat?.bind (σ.names.lookup ·)

def level (j : Json) : Option RawLevel := j.nat?.bind (σ.levels.lookup ·)

def term (j : Json) : Option Tree := j.nat?.bind (σ.terms.lookup ·)

def readName : String → Json → Option Name
  | "str", v => do
    let [pre, s] ← v.fields ["pre", "str"] | none
    return .str (← σ.name pre) (← s.str?)
  | "num", v => do
    let [pre, i] ← v.fields ["pre", "i"] | none
    return .num (← σ.name pre) (← i.nat?)
  | _, _ => none

def readLevel : String → Json → Option RawLevel
  | "succ", a => return .succ (← σ.level a)
  | "max", .arr [a, b] => return .max (← σ.level a) (← σ.level b)
  | "imax", .arr [a, b] => return .imax (← σ.level a) (← σ.level b)
  | "param", n => return .param (← σ.name n)
  | _, _ => none

def binderOK (name : Json) : Json → Bool
  | .str info => (σ.name name).isSome ∧
      info ∈ ["default", "implicit", "strictImplicit", "instImplicit"]
  | _ => false

def readTerm : String → Json → Option Tree
  | "bvar", i => return .bvar (← i.nat?)
  | "sort", l => return .sort (← σ.level l)
  | "const", v => do
    let [name, us] ← v.fields ["name", "us"] | none
    return .const (← σ.name name) (← us.list? σ.level)
  | "app", v => do
    let [fn, arg] ← v.fields ["fn", "arg"] | none
    return .app (← σ.term fn) (← σ.term arg)
  | "lam", v => do
    let [name, type, body, info] ← v.fields ["name", "type", "body", "binderInfo"] | none
    if σ.binderOK name info then return .lam (← σ.term type) (← σ.term body) else none
  | "forallE", v => do
    let [name, type, body, info] ← v.fields ["name", "type", "body", "binderInfo"] | none
    if σ.binderOK name info then return .pi (← σ.term type) (← σ.term body) else none
  | "letE", v => do
    let [name, type, value, body, nondep] ←
      v.fields ["name", "type", "value", "body", "nondep"] | none
    let _ ← σ.name name
    let _ ← nondep.bool?
    return .letE (← σ.term type) (← σ.term value) (← σ.term body)
  | "proj", v => do
    let [typeName, idx, struct] ← v.fields ["typeName", "idx", "struct"] | none
    return .proj (← σ.name typeName) (← idx.nat?) (← σ.term struct)
  | "natVal", .str s =>
    if s.toList ≠ [] ∧ s.toList.all Char.isDigit then
      some (.lit (.nat (Json.decimal s.toList)))
    else none
  | "strVal", .str s => some (.lit (.str s))
  | "byteArrayVal", .str s => return .lit (.bytes (← State.readHex s.toList))
  | "mdata", v => do
    let [expr, .obj _] ← v.fields ["expr", "data"] | none
    σ.term expr
  | _, _ => none

def const (name levelParams type : Json) : Option Const :=
  return ⟨← σ.name name, ← levelParams.list? σ.name, ← σ.term type⟩

def readIndType (v : Json) : Option IndType := do
  let name :: us :: type :: np :: ni :: all :: ctors :: nn :: isRec :: isUnsafe :: flags ←
    v.fields (State.indKeys ++ State.flags310) <|> v.fields (State.indKeys ++ State.flags320) | none
  return { toConst := ← σ.const name us type, nparams := ← np.nat?, nindices := ← ni.nat?,
           all := ← all.list? σ.name, ctors := ← ctors.list? σ.name, nnested := ← nn.nat?,
           isRec := ← isRec.bool?, isUnsafe := ← isUnsafe.bool?, flags := ← State.readFlags flags }

def readCtor (v : Json) : Option Ctor := do
  let [name, us, type, induct, cidx, np, nf, isUnsafe] ← v.fields ["name", "levelParams", "type",
    "induct", "cidx", "numParams", "numFields", "isUnsafe"] | none
  return { toConst := ← σ.const name us type, induct := ← σ.name induct, cidx := ← cidx.nat?,
           nparams := ← np.nat?, nfields := ← nf.nat?, isUnsafe := ← isUnsafe.bool? }

def readRule (v : Json) : Option Rule := do
  let [ctor, nfields, rhs] ← v.fields ["ctor", "nfields", "rhs"] | none
  return ⟨← σ.name ctor, ← nfields.nat?, ← σ.term rhs⟩

def readRecursor (v : Json) : Option Recursor := do
  let [name, us, type, all, np, ni, nmot, nmin, rules, k, isUnsafe] ← v.fields ["name",
    "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules",
    "k", "isUnsafe"] | none
  return { toConst := ← σ.const name us type, all := ← all.list? σ.name, nparams := ← np.nat?,
           nindices := ← ni.nat?, nmotives := ← nmot.nat?, nminors := ← nmin.nat?,
           rules := ← rules.list? σ.readRule, k := ← k.bool?, isUnsafe := ← isUnsafe.bool? }

def readDecl : String → Json → Option Decl
  | "axiom", v => do
    let [name, us, type, isUnsafe] ← v.fields ["name", "levelParams", "type", "isUnsafe"] | none
    return .axiom (← σ.const name us type) (← isUnsafe.bool?)
  | "def", v => do
    let [name, us, type, value, hints, safety, all] ← v.fields ["name", "levelParams", "type",
      "value", "hints", "safety", "all"] | none
    return .def (← σ.const name us type) (← σ.term value) (← State.readHints hints) (← State.readSafety safety)
      (← all.list? σ.name)
  | "opaque", v => do
    let [name, us, type, value, isUnsafe, all] ← v.fields ["name", "levelParams", "type", "value",
      "isUnsafe", "all"] | none
    return .opaque (← σ.const name us type) (← σ.term value) (← isUnsafe.bool?)
      (← all.list? σ.name)
  | "thm", v => do
    let [name, us, type, value, all] ← v.fields ["name", "levelParams", "type", "value", "all"]
      | none
    return .thm (← σ.const name us type) (← σ.term value) (← all.list? σ.name)
  | "quot", v => do
    let [name, us, type, kind] ← v.fields ["name", "levelParams", "type", "kind"] | none
    return .quot (← σ.const name us type) (← State.readKind kind)
  | "inductive", v => do
    let [types, ctors, recs] ← v.fields ["types", "ctors", "recs"] | none
    return .inductive (← types.list? σ.readIndType) (← ctors.list? σ.readCtor)
      (← recs.list? σ.readRecursor)
  | _, _ => none

def entry (key : String) (i : Nat) (kind : String) (v : Json) : Option ListTables :=
  match key with
  | "in" => do
    let n ← σ.readName kind v
    if (σ.names.lookup i).isSome then none else some { σ with names := (i, n) :: σ.names }
  | "il" => do
    let l ← σ.readLevel kind v
    if (σ.levels.lookup i).isSome then none else some { σ with levels := (i, l) :: σ.levels }
  | "ie" => do
    let t ← σ.readTerm kind v
    if (σ.terms.lookup i).isSome then none else some { σ with terms := (i, t) :: σ.terms }
  | _ => none

def line : Json → Option ListTables
  | .obj [(kind, v)] => do
    let d ← σ.readDecl kind v
    some { σ with decls := σ.decls ++ [d] }
  | .obj [(k, v), (k', v')] =>
    if k ∈ ["in", "il", "ie"] then v.nat?.bind fun i => σ.entry k i k' v'
    else v'.nat?.bind fun i => σ.entry k' i k v
  | _ => none

end ListTables

structure State.As (σ : State) (l : ListTables) : Prop where
  names : ∀ i, σ.names[i]? = l.names.lookup i
  levels : ∀ i, σ.levels[i]? = l.levels.lookup i
  terms : ∀ i, σ.terms[i]? = l.terms.lookup i
  decls : σ.decls.toList = l.decls

namespace State.As

variable {σ : State} {l : ListTables}

theorem insert {α : Type} {m : Std.HashMap Nat α} {k : List (Nat × α)} (h : ∀ i, m[i]? = k.lookup i) (j : Nat) (a : α) (i : Nat) :
    (m.insert j a)[i]? = ((j, a) :: k).lookup i := by
  rw [Std.HashMap.getElem?_insert, List.lookup_cons, h]
  by_cases e : j = i
  · simp [e]
  · simp [e, beq_false_of_ne (Ne.symm e)]

theorem mem {α : Type} {m : Std.HashMap Nat α} {k : List (Nat × α)} (h : ∀ i, m[i]? = k.lookup i) (i : Nat) :
    i ∈ m ↔ (k.lookup i).isSome := by rw [← h, Std.HashMap.isSome_getElem?_iff_mem]

variable (h : σ.As l)
include h

theorem name : σ.name = l.name := by funext j; simp only [State.name, ListTables.name, h.names]
theorem level : σ.level = l.level := by funext j; simp only [State.level, ListTables.level, h.levels]
theorem term : σ.term = l.term := by funext j; simp only [State.term, ListTables.term, h.terms]
theorem const : σ.const = l.const := by funext a b c; simp only [State.const, ListTables.const, h.name, h.term]
theorem binderOK : σ.binderOK = l.binderOK := by funext n j; cases j <;> simp only [State.binderOK, ListTables.binderOK, h.name]
theorem readName : σ.readName = l.readName := by funext k v; unfold State.readName ListTables.readName; simp only [h.name] <;> rfl
theorem readLevel : σ.readLevel = l.readLevel := by funext k v; unfold State.readLevel ListTables.readLevel; simp only [h.name, h.level] <;> rfl
theorem readTerm : σ.readTerm = l.readTerm := by
  funext k v; unfold State.readTerm ListTables.readTerm; simp only [h.name, h.level, h.term, h.binderOK] <;> rfl
theorem readIndType : σ.readIndType = l.readIndType := by
  funext v; unfold State.readIndType ListTables.readIndType; simp only [h.name, h.const] <;> rfl
theorem readCtor : σ.readCtor = l.readCtor := by funext v; unfold State.readCtor ListTables.readCtor; simp only [h.name, h.const] <;> rfl
theorem readRule : σ.readRule = l.readRule := by funext v; unfold State.readRule ListTables.readRule; simp only [h.name, h.term] <;> rfl
theorem readRecursor : σ.readRecursor = l.readRecursor := by
  funext v; unfold State.readRecursor ListTables.readRecursor; simp only [h.name, h.const, h.readRule] <;> rfl
theorem readDecl : σ.readDecl = l.readDecl := by
  funext k v; unfold State.readDecl ListTables.readDecl; simp only [h.name, h.const, h.term, h.readIndType, h.readCtor, h.readRecursor] <;> rfl

theorem entry {k i d v l'} (e : l.entry k i d v = some l') : ∃ σ', σ.entry k i d v = some σ' ∧ σ'.As l' := by
  unfold ListTables.entry at e
  unfold State.entry
  split at e
  all_goals first
    | cases e; done
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.some.injEq] at e
       obtain ⟨x, e1, e2, rfl⟩ := e
       simp only [h.readName, h.readLevel, h.readTerm, e1, Option.bind_eq_bind, Option.bind_some]
       refine ⟨_, ite_eq_right fun hm => e2 ((mem (by first | exact h.names | exact h.levels | exact h.terms) i).mp hm), ?_⟩
       constructor
       all_goals first | exact insert h.names _ _ | exact insert h.levels _ _ | exact insert h.terms _ _ | exact h.names | exact h.levels | exact h.terms | exact h.decls)

theorem line {j l'} (e : l.line j = some l') : ∃ σ', σ.line j = some σ' ∧ σ'.As l' := by
  unfold ListTables.line at e
  unfold State.line
  split at e
  · obtain ⟨d, e1, e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    simp only [h.readDecl, e1, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, h.names, h.levels, h.terms, by simp [h.decls]⟩
  · dsimp only
    split at e
    all_goals
      next hk =>
      obtain ⟨i, e1, e⟩ := Option.bind_eq_some_iff.mp e
      simp only [hk, ite_true, ite_false, e1, Option.bind_some]
      exact h.entry e
  · cases e

end State.As

def ListTables.start : ListTables := {}

theorem start_as : State.As {} ListTables.start where
  names := State.As.insert (k := []) (by simp) 0 _
  levels := State.As.insert (k := []) (by simp) 0 _
  terms := by simp [ListTables.start]
  decls := rfl

def readF (n : Nat) (s : List Char) : Option File :=
  match lines s with
  | [] => none
  | l :: ls => match Json.parseF n l with
    | some (.obj [("meta", .obj k)]) => (ls.foldlM (fun σ l => (Json.parseF n l).bind σ.line) ListTables.start).map fun σ => ⟨k, σ.decls⟩
    | _ => none

theorem fold_as {n : Nat} {ls : List (List Char)} {σ : State} {l l' : ListTables} (h : σ.As l)
    (e : ls.foldlM (fun σ l => (Json.parseF n l).bind σ.line) l = some l') : ∃ σ', ls.foldlM State.lineText σ = some σ' ∧ σ'.As l' := by
  induction ls generalizing σ l with
  | nil => cases e; exact ⟨_, rfl, h⟩
  | cons t ls ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨m, e1, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨j, e2, e1⟩ := Option.bind_eq_some_iff.mp e1
    obtain ⟨σ₁, e3, h1⟩ := h.line e1
    obtain ⟨σ', e4, h2⟩ := ih h1 e
    refine ⟨σ', ?_, h2⟩
    rw [List.foldlM_cons, State.lineText, Json.parseF_ok e2, Option.bind_some, e3]
    exact e4

def textBytes (t : String) : Bytes := t.toUTF8.data.toList

theorem denotes_text {t : String} (n : Nat) {f : File} (h : readF n t.toList = some f) : Denotes (textBytes t) f := by
  have hu : String.fromUTF8? ⟨t.toUTF8.data.toList.toArray⟩ = some t := by
    rw [Array.toArray_toList]; simp [String.fromUTF8?, t.isValidUTF8]
  unfold Denotes readSpec textBytes
  rw [hu, Option.bind_some, File.read]
  unfold readF at h
  split at h
  · cases h
  · next l ls e =>
    split at h
    · next k hk =>
      obtain ⟨m, e1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨σ, e2, h2⟩ := fold_as start_as e1
      simp only [e, readHeader, Json.parseF_ok hk, e2, h2.decls, Option.bind_eq_bind, Option.bind_some]
      rfl
    · cases h

end Soulgem
