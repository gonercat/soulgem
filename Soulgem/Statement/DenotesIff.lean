module

public import Soulgem.Statement.SpellsIff
public import Soulgem.Statement.FormatFacts

/-! `Short.Denotes` is `Denotes`. -/

@[expose] public section

namespace Soulgem.Short

syntax "lookups " ident " [" str,* "]" : tactic

macro_rules
  | `(tactic| lookups $_ []) => `(tactic| first | rfl | simp [names, State.readFlags])
  | `(tactic| lookups $l [$k:str]) => `(tactic|
      (generalize List.lookup $k $l = x; cases x with | none => simp | some x => first | rfl | simp [names, State.readFlags]))
  | `(tactic| lookups $l [$k:str, $ks,*]) => `(tactic|
      (generalize List.lookup $k $l = x; cases x with | none => simp | some x => lookups $l [$ks,*]))

syntax "both " ident num " [" Lean.Parser.Tactic.simpLemma,* "]" " [" str,* "]" : tactic

macro_rules
  | `(tactic| both $v $n [$ls,*] [$ks,*]) => `(tactic| (
      cases $v:ident with
      | obj kvs =>
        by_cases hn : kvs.length = $n
        · simp only [$ls,*, record, get, Json.fields, hn, List.length_cons, List.length_nil, List.mapM_cons,
            List.mapM_nil, ite_true, readConst, State.const, names]
          lookups kvs [$ks,*]
        · simp [$ls,*, record, Json.fields, hn]
      | _ => first | rfl | simp [$ls,*, record, Json.fields]))

variable (σ : State)

theorem readName_eq (kind : String) (v : Json) : readName σ kind v = σ.readName kind v := by
  unfold readName
  split
  · both v 2 [State.readName] ["pre", "str"]
  · both v 2 [State.readName] ["pre", "i"]
  · unfold State.readName; split <;> simp_all

theorem readBinder_eq (mk : Tree → Tree → Tree) (v : Json) :
    ((readBinder σ v).map fun (type, body) => mk type body) = (do
      let [name, type, body, info] ← v.fields ["name", "type", "body", "binderInfo"] | none
      if σ.binderOK name info then return mk (← σ.term type) (← σ.term body) else none) := by
  cases v with
  | obj kvs =>
    by_cases hn : kvs.length = 4
    · simp only [readBinder, record, get, Json.fields, hn, List.length_cons, List.length_nil,
        List.mapM_cons, List.mapM_nil, ite_true]
      generalize List.lookup "name" kvs = a
      generalize List.lookup "type" kvs = b
      generalize List.lookup "body" kvs = c
      generalize List.lookup "binderInfo" kvs = d
      rcases a with _ | a
      · simp
      rcases b with _ | b
      · simp
      rcases c with _ | c
      · simp
      rcases d with _ | d
      · simp
      cases hs : σ.name a with
      | none => cases d <;> simp [hs, State.binderOK]
      | some m =>
        cases d with
        | str info =>
          by_cases hi : info ∈ ["default", "implicit", "strictImplicit", "instImplicit"]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            cases hb : σ.term b <;> cases hc : σ.term c <;>
              simp [State.binderOK, hs, Json.str?, hi, hb, hc, guard]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            simp [State.binderOK, hs, Json.str?, hi, guard]
        | _ => simp [hs, State.binderOK, Json.str?]
    · simp [readBinder, record, Json.fields, hn]
  | _ => simp [readBinder, record, Json.fields]

theorem readTerm_eq (kind : String) (v : Json) : readTerm σ kind v = σ.readTerm kind v := by
  unfold readTerm
  split
  · rfl
  · rfl
  · both v 2 [State.readTerm] ["name", "us"]
  · both v 2 [State.readTerm] ["fn", "arg"]
  · rw [readBinder_eq]; rfl
  · rw [readBinder_eq]; rfl
  · both v 5 [State.readTerm] ["name", "type", "value", "body", "nondep"]
  · both v 3 [State.readTerm] ["typeName", "idx", "struct"]
  · cases v with
    | str s =>
      simp only [State.readTerm, Json.str?, Option.bind_eq_bind, Option.bind_some, decimal_eq, guard]
      split <;> simp_all
    | _ => rfl
  · cases v <;> rfl
  · cases v <;> rfl
  · cases v with
    | obj kvs =>
      by_cases hn : kvs.length = 2
      · simp only [State.readTerm, record, get, Json.fields, hn, List.length_cons, List.length_nil,
          List.mapM_cons, List.mapM_nil, ite_true]
        generalize List.lookup "expr" kvs = a
        generalize List.lookup "data" kvs = b
        rcases a with _ | a <;> rcases b with _ | b
        · simp
        · cases b <;> simp
        · simp
        · cases b <;> simp
      · simp [State.readTerm, record, Json.fields, hn]
    | _ => simp [State.readTerm, record, Json.fields]
  · unfold State.readTerm; split <;> simp_all

theorem readIndType_eq (v : Json) : readIndType σ v = σ.readIndType v := by
  cases v with
  | obj kvs =>
    by_cases h1 : kvs.length = 11
    · simp only [readIndType, readFlags, State.readIndType, State.indKeys, State.flags310, State.flags320,
        record, get, Json.fields, h1, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        List.mapM_cons, List.mapM_nil, ite_true, readConst, State.const]
      lookups kvs ["name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested",
        "isRec", "isUnsafe", "isReflexive"]
    · by_cases h2 : kvs.length = 15
      · simp only [readIndType, readFlags, State.readIndType, State.indKeys, State.flags310, State.flags320,
          record, get, Json.fields, h2, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          List.mapM_cons, List.mapM_nil, ite_true, readConst, State.const]
        lookups kvs ["name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested",
          "isRec", "isUnsafe", "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]
      · simp [readIndType, readFlags, State.readIndType, State.indKeys, State.flags310, State.flags320,
          record, Json.fields, h1, h2]
  | _ => simp [readIndType, readConst, get, State.readIndType, Json.fields]

theorem readCtor_eq (v : Json) : readCtor σ v = σ.readCtor v := by
  both v 8 [readCtor, State.readCtor] ["name", "levelParams", "type", "induct", "cidx", "numParams",
    "numFields", "isUnsafe"]

theorem readRule_eq (v : Json) : readRule σ v = σ.readRule v := by
  both v 3 [readRule, State.readRule] ["ctor", "nfields", "rhs"]

theorem readRecursor_eq (v : Json) : readRecursor σ v = σ.readRecursor v := by
  have h : readRule σ = σ.readRule := funext (readRule_eq σ)
  both v 11 [readRecursor, State.readRecursor, h] ["name", "levelParams", "type", "all", "numParams",
    "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"]

theorem readDecl_eq (kind : String) (v : Json) : readDecl σ kind v = σ.readDecl kind v := by
  have h1 : readIndType σ = σ.readIndType := funext (readIndType_eq σ)
  have h2 : readCtor σ = σ.readCtor := funext (readCtor_eq σ)
  have h3 : readRecursor σ = σ.readRecursor := funext (readRecursor_eq σ)
  unfold readDecl
  dsimp only
  split
  · both v 4 [State.readDecl] ["name", "levelParams", "type", "isUnsafe"]
  · both v 7 [State.readDecl] ["name", "levelParams", "type", "value", "hints", "safety", "all"]
  · both v 6 [State.readDecl] ["name", "levelParams", "type", "value", "isUnsafe", "all"]
  · both v 5 [State.readDecl] ["name", "levelParams", "type", "value", "all"]
  · both v 4 [State.readDecl] ["name", "levelParams", "type", "kind"]
  · both v 3 [State.readDecl, h1, h2, h3] ["types", "ctors", "recs"]
  · unfold State.readDecl; split <;> simp_all

theorem entry_eq (key : String) (i : Nat) (kind : String) (v : Json) :
    σ.entry key i kind v = (match key with
      | "in" => (define σ.names i (readName σ kind v)).map fun t => { σ with names := t }
      | "il" => (define σ.levels i (σ.readLevel kind v)).map fun t => { σ with levels := t }
      | "ie" => (define σ.terms i (readTerm σ kind v)).map fun t => { σ with terms := t }
      | _ => none) := by
  unfold State.entry define
  split
  · rw [readName_eq]; cases σ.readName kind v <;> split <;> simp_all
  · cases σ.readLevel kind v <;> split <;> simp_all
  · rw [readTerm_eq]; cases σ.readTerm kind v <;> split <;> simp_all
  · split <;> simp_all

theorem line_eq (j : Json) : readLine σ j = σ.line j := by
  have key : ∀ (k : String) (n : Json) (kind : String) (v : Json),
      (match k with
        | "in" => (do return { σ with names := ← define σ.names (← n.nat?) (readName σ kind v) })
        | "il" => (do return { σ with levels := ← define σ.levels (← n.nat?) (σ.readLevel kind v) })
        | "ie" => (do return { σ with terms := ← define σ.terms (← n.nat?) (readTerm σ kind v) })
        | _ => (none : Option State)) = n.nat?.bind fun i => σ.entry k i kind v := by
    intro k n kind v
    simp only [entry_eq]
    cases n.nat? with
    | none => split <;> rfl
    | some i => split <;> simp [Option.map_eq_bind, Function.comp_def]
  unfold readLine State.line
  split
  · rw [readDecl_eq]; rfl
  · next a b =>
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := b
    dsimp only
    by_cases h : k ∈ ["in", "il", "ie"]
    · rw [ite_eq_left h, ite_eq_left h]; exact key _ _ _ _
    · rw [ite_eq_right h, ite_eq_right h]; exact key _ _ _ _
  · split <;> simp_all

theorem fold_eq (ls : List (Json × List Char)) (h : ∀ l ∈ ls, Spells l.1 l.2) :
    ∀ σ, (ls.map (·.1)).foldlM readLine σ = (ls.map (·.2)).foldlM State.lineText σ := by
  induction ls with
  | nil => intro σ; rfl
  | cons l ls ih =>
    intro σ
    have h1 := (spells_iff _ _).mp (h l (by simp))
    simp only [List.map_cons, List.foldlM_cons, State.lineText, h1, Option.bind_some, line_eq]
    congr 1; funext τ
    exact ih (fun x hx => h x (by simp [hx])) τ

theorem fold_spelled (ts : List (List Char)) : ∀ σ τ, ts.foldlM State.lineText σ = some τ →
    ∃ ls : List (Json × List Char), ts = ls.map (·.2) ∧ ∀ l ∈ ls, Spells l.1 l.2 := by
  induction ts with
  | nil => intro _ _ _; exact ⟨[], rfl, by simp⟩
  | cons t ts ih =>
    intro σ τ h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, State.lineText] at h
    obtain ⟨σ', ⟨j, h1, _⟩, h2⟩ := h
    obtain ⟨ls, rfl, h3⟩ := ih _ _ h2
    exact ⟨(j, t) :: ls, rfl, by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact (spells_iff _ _).mpr h1
      · exact h3 l hl⟩

theorem header_eq {j : Json} {t : List Char} (h : Spells j t) (ls : List Json) :
    readFile (j :: ls) =
      (readHeader t).bind fun hd => (ls.foldlM readLine {}).map fun σ => ⟨hd, σ.decls.toList⟩ := by
  rw [readHeader, (spells_iff _ _).mp h]
  unfold readFile
  split
  · next e => cases e; simp only [Option.bind_some]; cases List.foldlM readLine {} ls <;> rfl
  · next e =>
    split
    · next hj => cases hj; exact absurd rfl (e _ _)
    · rfl

theorem denotes_iff (b : Bytes) (f : File) : Denotes b f ↔ Soulgem.Denotes b f := by
  rw [Soulgem.denotes_iff]
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨ls, h1, h2, h3, h4⟩
    refine ⟨h1, ?_⟩
    rw [File.read, h2]
    cases ls with
    | nil => cases h4
    | cons l ls =>
      rw [List.map_cons, header_eq (h3 l (by simp)), fold_eq ls fun x hx => h3 x (by simp [hx])] at h4
      rw [List.map_cons]
      rw [← h4]
      dsimp only
      cases readHeader l.2 with
      | none => rfl
      | some hd => cases List.foldlM State.lineText {} (ls.map (·.2)) <;> rfl
  · rintro ⟨h1, h2⟩
    rw [File.read] at h2
    split at h2
    · cases h2
    · next t ts ht =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨hd, h3, σ, h4, h5⟩ := h2
      obtain ⟨ls, rfl, h6⟩ := fold_spelled _ _ _ h4
      have h3' := h3
      rw [readHeader] at h3'
      split at h3'
      · next hj =>
        have h7 := (spells_iff _ _).mpr hj
        cases h3'
        refine ⟨(.obj [("meta", .obj hd)], t) :: ls, h1, ht, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact h7
          · exact h6 l hl
        · rw [List.map_cons, header_eq h7, fold_eq ls h6, h3, h4]; exact h5
      · cases h3'

end Soulgem.Short
