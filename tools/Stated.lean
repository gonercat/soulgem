import Lean

/-! `lean --run tools/Stated.lean OLEAN` compiles STATEMENT.lean to OLEAN. Each command is compared with `kinds` before Lean gets it. The file
has to be a `module`: there Lean evaluates only what is marked `meta`, and `kinds` lacks that mark. Prints `written N` for each theorem in the text, and
`assumed N` for each axiom and each use of `sorry` among the compiled constants. This finds mistakes, not a text made to deceive. -/

open Lean Elab

/-- The syntax that STATEMENT.lean may use, without the prefixes `Lean.Parser.Command` and `Lean.Parser.Term`; all else is an error. -/
def kinds : List String := "
abbrev commentBody ctor declId declModifiers declSig declValEqns declValSimple declaration definition deriving derivingClass docComment end
eoi extends inductive instance moduleDoc mutual namespace open openHiding openOnly openScoped openSimple optDeclSig optDeriving section
sectionHeader structExplicitBinder structFields structParent structSimpleBinder structure structureTk theorem universe variable whereStructInst
anonymousCtor app arrow attrInstance attrKind attributes basicFun binderDefault cdot depArrow do doExpr doIdDecl doIf doIfProp doLet
doLetArrow doMatch doNested doPatDecl doReturn doSeqIndent doSeqItem doUnless dotIdent ellipsis explicit explicitBinder forall fun hole
hygienicLParen implicitBinder inferInstanceAs let letConfig letDecl letId letIdDecl letPatDecl letRecDecl match matchAlt matchAlts
matchAltsWhereDecls matchDiscr namedArgument nestedAction nofun nomatch optEllipsis paren pipeProj proj prop quotedName structInst
structInstField structInstFieldDef structInstFields structInstLVal termReturn tuple type typeAscription typeSpec whereDecls
Lean.Parser.Attr.simple Lean.Parser.Termination.suffix Lean.binderIdent Lean.bracketedExplicitBinders Lean.explicitBinders
Lean.unbracketedExplicitBinders Lean.«binderPred<_» Lean.«binderPred∈_» Lean.«binderPred⊆_» Lean.«term_Matches_|» Lean.«term∀__,_»
Lean.«term∃__,_» List.«term_<+:_» boolIfThenElse char choice fieldIdx group hygieneInfo interpolatedStrKind interpolatedStrLitKind name null
num rawNatLit str term!_ termIfThenElse termProof_omitted termS!_ «term#[_,]» «term[_]» «term_!=_» «term_%_» «term_&&&_» «term_&&_»
«term_*_» «term_++_» «term_+_» «term_-_» «term_/_» «term_::_» «term_<<<_» «term_<_» «term_<|>_» «term_<|_» «term_==_» «term_=_» «term_>>>_»
«term_>_» «term_^^^_» «term_^_» «term__[_]_?» «term_||_» «term_|||_» «term_×_» «term_↔_» «term_∈_» «term_∉_» «term_∣_» «term_∧_» «term_∨_»
«term_∪_» «term_≠_» «term_≤_» «term_⊆_» «term_⊕_» «term{_}» «term{}» «term~~~_» «term¬_» «term∃_,_» «term∅»".split Char.isWhitespace |>.toStringList

/-- Allowed as they stand. -/
def texts : List String := ["macro \"proof_omitted\" : term => `(sorry)", "set_option autoImplicit false"]

def attributes : List String := ["reducible", "expose"]

def text (s : Syntax) : String := (s.getSubstring? (withLeading := false) (withTrailing := false)).elim "" (·.toString)

partial def refused (s : Syntax) : Option String :=
  match s with
  | .node _ kind args =>
    let short := [`Lean.Parser.Command, `Lean.Parser.Term].foldl (fun k p => k.replacePrefix p .anonymous) kind
    if !kinds.contains short.toString || kind == ``Parser.Term.attrInstance && !attributes.contains (text s) then some s!"{kind}: {text s}"
    else args.findSome? refused
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  let [olean] := args | throw (.userError "usage: lean --run tools/Stated.lean OLEAN")
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input := Parser.mkInputContext (← IO.FS.readFile "STATEMENT.lean") "STATEMENT.lean"
  let options := Elab.async.set (autoImplicit.set {} false) true
  let (header, parser, messages) ← Parser.parseHeader input
  for i in headerToImports header do
    unless [`Init, `Lean, `Std].contains i.module do throw (.userError s!"STATEMENT.lean imports {i.module}")
  let (env, messages) ← processHeader header options messages input (mainModule := `STATEMENT)
  unless env.header.isModule do throw (.userError "STATEMENT.lean does not begin with `module`")
  let mut state := Command.mkState env messages options
  let mut parser := parser
  let mut done := false
  while !done do
    let scope := state.scopes.head!
    let context := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (command, next, messages) := Parser.parseCommand input context parser state.messages
    if messages.hasErrors then
      state := { state with messages }
      break
    unless texts.contains (text command) do
      if let some what := refused command then throw (.userError s!"STATEMENT.lean may not use {what}")
    if command.isOfKind ``Parser.Command.declaration && command[1].isOfKind ``Parser.Command.theorem then
      IO.println s!"written {scope.currNamespace ++ command[1][1][0].getId}"
    let run := Command.elabCommandTopLevel command { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
    let (_, after) ← (run.run { state with messages }).toIO fun _ => .userError s!"STATEMENT.lean: {text command}"
    let late := after.snapshotTasks.foldl (fun log t => t.get.getAll.foldl (fun log s => log ++ s.diagnostics.msgLog) log) after.messages
    state := { after with messages := late, snapshotTasks := #[] }
    parser := next
    done := Parser.isTerminalCommand command
  for m in state.messages.toList do
    if m.severity matches .error then IO.println (← m.toString)
  if state.messages.hasErrors || !input.atEnd parser.pos then return 1
  let (count, assumed) := state.env.toKernelEnv.constants.foldStage2 (s := (0, #[])) fun (count, assumed) name i =>
    let value := (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    (count + 1, if i.isAxiom || (i.type.getUsedConstants ++ value).contains ``sorryAx then assumed.push name else assumed)
  for name in assumed do IO.println s!"assumed {name}"
  writeModule state.env olean
  IO.println s!"{count} constants"
  return 0
