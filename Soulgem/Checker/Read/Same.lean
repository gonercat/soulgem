module

public import Soulgem.Checker.Read.GenAll
public import Soulgem.Statement.Spells

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {f : Src} {g : Nat → Nat} {ws : List Nat} {j j' : Json} {σ τ : State} {α β : Type} {k : Kind}

/-! `σ` holds the names, levels and terms under the numbers of the file, `τ` under their places in order. -/

theorem Kind.Same.iff {v w v' w' : Nat} (h : k.Same g v w) (h' : k.Same g v' w') : v = v' ↔ w = w' := by
  unfold Kind.Same at h h'
  split at h <;> simp_all only [if_true, if_false]
  exact ⟨fun e => by rw [← h.2.2.1, ← h'.2.2.1, e], fun e => by rw [← h.2.2.2.1, ← h'.2.2.2.1, e]⟩

/-- What a member with this key says by a number. -/
def kindOf (key : List Char) : Kind :=
  if key ∈ ["in", "name", "typeName", "pre", "param", "levelParams", "all", "ctors", "ctor", "induct"].map String.toList then .name
  else if key ∈ ["il", "us", "sort", "succ", "max", "imax"].map String.toList then .level
  else if key ∈ ["ie", "fn", "arg", "body", "type", "value", "struct", "rhs", "expr"].map String.toList then .term else .plain

def Both (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False

structure Ren (g : Nat → Nat) (σ τ : State) : Prop where
  name : ∀ {v w}, Kind.name.Same g v w → σ.names[v]? = τ.names[w]?
  level : ∀ {v w}, Kind.level.Same g v w → σ.levels[v]? = τ.levels[w]?
  term : ∀ {v w}, Kind.term.Same g v w → σ.terms[v]? = τ.terms[w]?
  all : ∀ w, τ.terms[w]?.isSome → ∃ v, Kind.term.Same g v w
  decls : σ.decls = τ.decls

mutual

inductive Alike (g : Nat → Nat) : Kind → Json → Json → Prop
  | refl {κ : Kind}  (x : Json) : g 0 ≠ 2 → Alike g κ x x
  | num (n : Int) : Alike g .plain (.num n) (.num n)
  | ref {κ : Kind}  {v w : Nat} : κ ≠ .plain → κ.Same g v w → Alike g κ (.num v) (.num w)
  | str {κ : Kind}  (s : String) : Alike g κ (.str s) (.str s)
  | bool {κ : Kind}  (b : Bool) : Alike g κ (.bool b) (.bool b)
  | arr {κ : Kind} {xs ys} : Alikes g κ xs ys → Alike g κ (.arr xs) (.arr ys)
  | obj {κ : Kind} {kvs' kvs₁ kvs} : kvs'.Perm kvs₁ → AlikeM g kvs₁ kvs → (kvs.map (·.1)).Nodup → Alike g κ (.obj kvs') (.obj kvs)

inductive Alikes (g : Nat → Nat) : Kind → List Json → List Json → Prop
  | nil {κ : Kind}  : Alikes g κ [] []
  | cons {κ : Kind} {x y xs ys} : Alike g κ x y → Alikes g κ xs ys → Alikes g κ (x :: xs) (y :: ys)

inductive AlikeM (g : Nat → Nat) : List (String × Json) → List (String × Json) → Prop
  | nil : AlikeM g [] []
  | cons {key x y xs ys} : Alike g (kindOf key.toList) x y → AlikeM g xs ys → AlikeM g ((key, x) :: xs) ((key, y) :: ys)

end

theorem Alikes.append : ∀ {a b c d : List Json}, Alikes g k a b → Alikes g k c d → Alikes g k (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h h', h2 => .cons h (h'.append h2)

theorem AlikeM.keys : ∀ {a b : List (String × Json)}, AlikeM g a b → a.map (·.1) = b.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.keys]

theorem lookup_perm {a b : List (String × Json)} (p : a.Perm b) (nd : (a.map (·.1)).Nodup) (k : String) :
    a.lookup k = b.lookup k := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨x, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.lookup_cons, ih nd.2]
  | swap x y l =>
    obtain ⟨x, v⟩ := x; obtain ⟨y, w⟩ := y
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    simp only [List.lookup_cons]
    by_cases h1 : k = x <;> by_cases h2 : k = y <;> simp_all <;>
      first | rw [beq_false_of_ne h2] | rw [beq_false_of_ne nd.1.1] | rw [beq_false_of_ne (Ne.symm nd.1.1)]
  | trans p1 _ ih1 ih2 => rw [ih1 nd, ih2 ((p1.map _).nodup_iff.mp nd)]

theorem AlikeM.lookup (key : String) : ∀ {a b : List (String × Json)}, AlikeM g a b → Both (Alike g (kindOf key.toList)) (a.lookup key) (b.lookup key)
  | _, _, .nil => trivial
  | _, _, .cons (key := key') h h' => by
    simp only [List.lookup_cons]
    cases e : key == key' <;> simp only [Both]
    · exact h'.lookup key
    · rw [eq_of_beq e]; exact h

theorem Alike.get {j' j : Json} {item item' : Json → Option α} {key : String} (hi : ∀ {a b}, Alike g (kindOf key.toList) a b → item a = item' b) (h : Alike g k j' j) :
    Short.get j' key item = Short.get j key item' := by
  cases h with
  | refl _ hg => cases j' <;> try rfl
                 rw [Short.get_obj, Short.get_obj]; cases List.lookup key _ <;> first | rfl | exact hi (.refl _ hg)
  | num | ref | str | bool | arr => rfl
  | @obj _ a b c p s nd =>
    have := s.lookup key
    rw [← lookup_perm p ((p.map _).nodup_iff.mpr (s.keys ▸ nd))] at this
    simp only [Short.get_obj]
    revert this; cases a.lookup key <;> cases c.lookup key <;> simp [Both]; exact hi

theorem Alike.record {n : Nat} {r r' : Option α} (h : Alike g k j' j) (e : r' = r) : Short.record n r' j' = Short.record n r j := by
  subst e
  cases h with
  | refl | num | ref | str | bool | arr => rfl
  | obj p s => simp only [Short.record_obj, p.length_eq, show _ = _ by simpa using congrArg List.length s.keys]

theorem Alike.nat? (h : Alike g .plain j' j) : j'.nat? = j.nat? := by cases h <;> first | rfl | contradiction
theorem Alike.bool? (h : Alike g k j' j) : j'.bool? = j.bool? := by cases h <;> rfl
theorem Alike.str? (h : Alike g k j' j) : j'.str? = j.str? := by cases h <;> rfl

theorem same_self (h : g 0 ≠ 2) (v : Nat) : k.Same g v v := by simp only [Kind.Same, h, if_false]

theorem Alike.name (R : Ren g σ τ) (h : Alike g .name j' j) : σ.name j' = τ.name j := by
  cases h <;> first | rfl | exact R.name ‹_› | skip
  next hg => unfold State.name; cases j.nat? <;> first | rfl | exact R.name (same_self hg _)
theorem Alike.level (R : Ren g σ τ) (h : Alike g .level j' j) : σ.level j' = τ.level j := by
  cases h <;> first | rfl | exact R.level ‹_› | skip
  next hg => unfold State.level; cases j.nat? <;> first | rfl | exact R.level (same_self hg _)
theorem Alike.term (R : Ren g σ τ) (h : Alike g .term j' j) : σ.term j' = τ.term j := by
  cases h <;> first | rfl | exact R.term ‹_› | skip
  next hg => unfold State.term; cases j.nat? <;> first | rfl | exact R.term (same_self hg _)

theorem Alike.list? {item item' : Json → Option α} (hi : ∀ {a b}, Alike g k a b → item a = item' b) (h : Alike g k j' j) :
    j'.list? item = j.list? item' := by
  have : ∀ {xs ys}, Alikes g k xs ys → xs.mapM item = ys.mapM item' := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; rfl
    | cons x xs ih => intro ys h; cases h with | cons h h' => simp only [List.mapM_cons, hi h, ih h']
  cases h with
  | refl x hg => rw [show item = item' from funext fun x => hi (.refl x hg)]
  | num | ref | str | bool | obj => rfl
  | arr h => exact this h

theorem Alike.names (R : Ren g σ τ) (h : Alike g .name j' j) : Short.names σ j' = Short.names τ j := h.list? (Alike.name R)
theorem Alike.levels (R : Ren g σ τ) (h : Alike g .level j' j) : j'.list? σ.level = j.list? τ.level := h.list? (Alike.level R)

theorem single_perm {a : String × Json} {l : List (String × Json)} (h : l.Perm [a]) : l = [a] := List.perm_singleton.mp h

theorem Alike.hints (h : Alike g k j' j) : State.readHints j' = State.readHints j := by
  cases h with
  | refl | num | ref | str | bool | arr => rfl
  | @obj _ a b c p s nd =>
    cases s with
    | nil => rw [p.eq_nil]
    | cons h s =>
      cases s with
      | nil =>
        rw [single_perm p]
        rename_i key _ _
        by_cases hk : key = "regular"
        · subst hk; simp only [State.readHints, Alike.nat? h]
        · simp [State.readHints, hk]
      | cons h' s =>
        have := p.length_eq
        match a, this with
        | _ :: _ :: _, _ => simp [State.readHints]

theorem Alike.safety (h : Alike g k j' j) : State.readSafety j' = State.readSafety j := by cases h <;> rfl
theorem Alike.kind (h : Alike g k j' j) : State.readKind j' = State.readKind j := by cases h <;> rfl

/-- Equal readers of equal members read alike objects alike. -/
local macro "alike " R:ident h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Short.readConst, Short.readFlags, Short.readBinder, ($h).get (key := "numParams") Alike.nat?, ($h).get (key := "numIndices") Alike.nat?, ($h).get (key := "numNested") Alike.nat?,
    ($h).get (key := "numMotives") Alike.nat?, ($h).get (key := "numMinors") Alike.nat?, ($h).get (key := "numFields") Alike.nat?, ($h).get (key := "nfields") Alike.nat?, ($h).get (key := "cidx") Alike.nat?,
    ($h).get (key := "i") Alike.nat?, ($h).get (key := "idx") Alike.nat?, ($h).get Alike.bool?, ($h).get Alike.str?,
    ($h).get (key := "name") (Alike.name $R), ($h).get (key := "pre") (Alike.name $R), ($h).get (key := "typeName") (Alike.name $R), ($h).get (key := "induct") (Alike.name $R), ($h).get (key := "ctor") (Alike.name $R),
    ($h).get (key := "type") (Alike.term $R), ($h).get (key := "value") (Alike.term $R), ($h).get (key := "body") (Alike.term $R), ($h).get (key := "fn") (Alike.term $R), ($h).get (key := "arg") (Alike.term $R),
    ($h).get (key := "struct") (Alike.term $R), ($h).get (key := "rhs") (Alike.term $R), ($h).get (key := "levelParams") (Alike.names $R), ($h).get (key := "all") (Alike.names $R), ($h).get (key := "ctors") (Alike.names $R),
    ($h).get (key := "us") (Alike.levels $R), ($h).get Alike.hints, ($h).get Alike.safety, ($h).get Alike.kind, $ts,*]
  first | done | exact ($h).record rfl | simp only [($h).record rfl]))

theorem Alike.rule (R : Ren g σ τ) (h : Alike g k j' j) : Short.readRule σ j' = Short.readRule τ j := by unfold Short.readRule; alike R h []
theorem Alike.ctor (R : Ren g σ τ) (h : Alike g k j' j) : Short.readCtor σ j' = Short.readCtor τ j := by unfold Short.readCtor; alike R h []
theorem Alike.recursor (R : Ren g σ τ) (h : Alike g k j' j) : Short.readRecursor σ j' = Short.readRecursor τ j := by
  unfold Short.readRecursor; alike R h [h.get fun h => h.list? (Alike.rule R)]
theorem Alike.indType (R : Ren g σ τ) (h : Alike g k j' j) : Short.readIndType σ j' = Short.readIndType τ j := by unfold Short.readIndType; alike R h []

theorem Alike.readName (R : Ren g σ τ) (h : Alike g k j' j) (key : String) : Short.readName σ key j' = Short.readName τ key j := by
  unfold Short.readName; split <;> alike R h []

theorem Alike.readLevel (R : Ren g σ τ) {key : String} (h : Alike g (kindOf key.toList) j' j) : σ.readLevel key j' = τ.readLevel key j := by
  by_cases h1 : key = "succ"
  · subst h1; simp only [State.readLevel, Alike.level R h]
  by_cases h2 : key = "param"
  · subst h2; simp only [State.readLevel, Alike.name R h]
  have two : ∀ {xs ys}, kindOf key.toList = .level → Alikes g .level xs ys → σ.readLevel key (.arr xs) = τ.readLevel key (.arr ys) := fun e h => by
    rcases h with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> unfold State.readLevel <;> split <;> simp_all
    all_goals simp only [Alike.level R a, Alike.level R b]
  by_cases h3 : key = "max" ∨ key = "imax"
  · have e : kindOf key.toList = .level := by rcases h3 with rfl | rfl <;> rfl
    rw [e] at h
    cases h with
    | refl _ hg =>
      have l : ∀ a, σ.level a = τ.level a := fun a => Alike.level R (.refl a hg)
      unfold State.readLevel; split <;> simp_all
    | arr h => exact two e h
    | ref | str | bool | obj => rcases h3 with rfl | rfl <;> rfl
  · unfold State.readLevel; split <;> simp_all

theorem Alike.readTerm (R : Ren g σ τ) {key : String} (h : Alike g (kindOf key.toList) j' j) : Short.readTerm σ key j' = Short.readTerm τ key j := by
  have data : ∀ {β : Type} (v : Json) (k : String) (F : Json → Option β), (Short.get v k some).bind F = Short.get v k F := fun v k F => by
    cases v <;> try rfl
    rw [Short.get_obj, Short.get_obj]; cases List.lookup k _ <;> rfl
  unfold Short.readTerm
  split
  · rw [Alike.nat? h]
  · rw [Alike.level R h]
  all_goals try (alike R h [h.str?])
  simp only [Option.bind_eq_bind, data, h.get (key := "expr") (Alike.term R)]
  exact (h.record rfl).trans (congrArg (Short.record 2 · j) (h.get (key := "data") (fun {a b} (h : Alike g .plain a b) => by cases h <;> rfl)))

theorem Alike.readDecl (R : Ren g σ τ) (h : Alike g k j' j) (key : String) : Short.readDecl σ key j' = Short.readDecl τ key j := by
  unfold Short.readDecl
  split <;> alike R h [h.get fun h => h.list? (Alike.indType R), h.get fun h => h.list? (Alike.ctor R), h.get fun h => h.list? (Alike.recursor R)]

theorem perm_pair {a b : String × Json} {l : List (String × Json)} (h : l.Perm [a, b]) : l = [a, b] ∨ l = [b, a] := by
  match l, h.length_eq with
  | [x, y], _ =>
    have hx := h.mem_iff.mp (List.mem_cons_self ..)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have := single_perm h.cons_inv
      simp at this; simp [this]
    · have := single_perm (h.trans (.swap ..)).cons_inv
      simp at this; simp [this]

theorem line_swap (a b : String × Json) : Short.readLine τ (.obj [a, b]) = Short.readLine τ (.obj [b, a]) := by
  obtain ⟨k, v⟩ := a; obtain ⟨k', v'⟩ := b
  have none : ∀ {k : String} {v : Json}, k ∈ ["in", "il", "ie"] → Short.readName τ k v = none ∧ τ.readLevel k v = none ∧ Short.readTerm τ k v = none := by
    intro k v h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Short.readName, State.readLevel, Short.readTerm]
  simp only [Short.readLine]
  by_cases h : k ∈ ["in", "il", "ie"] <;> by_cases h' : k' ∈ ["in", "il", "ie"] <;> simp only [h, h', ite_true, ite_false]
  · split <;> split <;> simp [none h, none h', Short.define]
  · split <;> split <;> simp_all


theorem define_both {a b : Std.HashMap Nat α} (hab : ∀ {v w}, k.Same g v w → a[v]? = b[w]?) {v w : Nat} (h : k.Same g v w) (x : Option α) :
    (Short.define a v x = none ∧ Short.define b w x = none) ∨ ∃ y, Short.define a v x = some (a.insert v y) ∧ Short.define b w x = some (b.insert w y) ∧
      ∀ {v' w'}, k.Same g v' w' → (a.insert v y)[v']? = (b.insert w y)[w']? := by
  have m : v ∈ a ↔ w ∈ b := by rw [Std.HashMap.mem_iff_isSome_getElem?, Std.HashMap.mem_iff_isSome_getElem?, hab h]
  by_cases hv : v ∈ a
  · exact .inl ⟨by simp [Short.define, hv], by simp [Short.define, m.mp hv]⟩
  · cases x with
    | none => exact .inl ⟨by simp [Short.define], by simp [Short.define]⟩
    | some y =>
      refine .inr ⟨y, by simp [Short.define, hv], by simp [Short.define, mt m.mpr hv], fun {v' w'} h' => ?_⟩
      have := h.iff h'
      rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
      by_cases e : v = v'
      · simp [e, this.mp e]
      · simp [e, mt this.mpr e, hab h']

theorem number_both {i' i : Json} (hk : k ≠ .plain) (h : Alike g k i' i) : (i'.nat? = none ∧ i.nat? = none) ∨ ∃ v w, i'.nat? = some v ∧ i.nat? = some w ∧ k.Same g v w := by
  cases h with
  | refl _ hg => cases e : i'.nat? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some v => exact .inr ⟨v, v, rfl, rfl, same_self hg v⟩
  | num => exact absurd rfl hk
  | ref _ h => exact .inr ⟨_, _, rfl, rfl, h⟩
  | str | bool | arr | obj => exact .inl ⟨rfl, rfl⟩

theorem numbered_line (R : Ren g σ τ) {t key : String} {i' i v' v : Json} (ht : t ∈ ["in", "il", "ie"]) (hi : Alike g (kindOf t.toList) i' i) (hv : Alike g (kindOf key.toList) v' v) :
    Both (Ren g) (Short.readLine σ (.obj [(t, i'), (key, v')])) (Short.readLine τ (.obj [(t, i), (key, v)])) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rcases number_both (by decide) hi with ⟨e, e'⟩ | ⟨a, b, e, e', S⟩ <;> simp only [Short.readLine, List.mem_cons, true_or, if_true, e, e', hv.readName R]
    · trivial
    · rcases define_both R.name S (Short.readName τ key v) with ⟨d, d'⟩ | ⟨y, d, d', H⟩ <;> simp only [Option.bind_eq_bind, Option.bind_some, d, d']
      · trivial
      · exact ⟨H, R.level, R.term, R.all, R.decls⟩
  · rcases number_both (by decide) hi with ⟨e, e'⟩ | ⟨a, b, e, e', S⟩ <;> simp only [Short.readLine, List.mem_cons, String.reduceEq, true_or, false_or, if_true, e, e', Alike.readLevel R hv]
    · trivial
    · rcases define_both R.level S (τ.readLevel key v) with ⟨d, d'⟩ | ⟨y, d, d', H⟩ <;> simp only [Option.bind_eq_bind, Option.bind_some, d, d']
      · trivial
      · exact ⟨R.name, H, R.term, R.all, R.decls⟩
  · rcases number_both (by decide) hi with ⟨e, e'⟩ | ⟨a, b, e, e', S⟩ <;> simp only [Short.readLine, List.mem_cons, String.reduceEq, true_or, false_or, if_true, e, e', Alike.readTerm R hv]
    · trivial
    · rcases define_both R.term S (Short.readTerm τ key v) with ⟨d, d'⟩ | ⟨y, d, d', H⟩ <;> simp only [Option.bind_eq_bind, Option.bind_some, d, d']
      · trivial
      · refine ⟨R.name, R.level, H, fun w hw => ?_, R.decls⟩
        by_cases e : b = w
        · exact ⟨a, e ▸ S⟩
        · refine R.all w ?_
          simpa [Std.HashMap.getElem?_insert, e] using hw

theorem member_line (R : Ren g σ τ) {key : String} {v' v : Json} (h : Alike g k v' v) : Both (Ren g) (Short.readLine σ (.obj [(key, v')])) (Short.readLine τ (.obj [(key, v)])) := by
  simp only [Short.readLine, h.readDecl R]
  cases Short.readDecl τ key v with
  | none => trivial
  | some d => exact { R with decls := congrArg (·.push d) R.decls }

theorem two_line (R : Ren g σ τ) {a b : String} {x' x y' y : Json} (h : Alike g (kindOf a.toList) x' x) (h' : Alike g (kindOf b.toList) y' y) :
    Both (Ren g) (Short.readLine σ (.obj [(a, x'), (b, y')])) (Short.readLine τ (.obj [(a, x), (b, y)])) := by
  by_cases ha : a ∈ ["in", "il", "ie"]
  · exact numbered_line R ha h h'
  by_cases hb : b ∈ ["in", "il", "ie"]
  · rw [line_swap, line_swap (τ := τ)]; exact numbered_line R hb h' h
  · have none : ∀ (σ : State) (x y : Json), Short.readLine σ (.obj [(a, x), (b, y)]) = none := fun σ x y => by
      simp only [Short.readLine, ha, if_false]; split <;> simp_all
    rw [none, none]; trivial

theorem Alike.line (R : Ren g σ τ) (h : Alike g k j' j) : Both (Ren g) (Short.readLine σ j') (Short.readLine τ j) := by
  cases h with
  | refl _ hg =>
    match j with
    | .obj [(_, _)] => exact member_line (k := .plain) R (.refl _ hg)
    | .obj [(_, _), (_, _)] => exact two_line R (.refl _ hg) (.refl _ hg)
    | .obj [] | .obj (_ :: _ :: _ :: _) | .arr _ | .num _ | .str _ | .bool _ | .null => simp [Short.readLine, Both]
  | num | ref | str | bool | arr => trivial
  | @obj _ a b c p s nd =>
    cases s with
    | nil => rw [p.eq_nil]; trivial
    | cons h s =>
      cases s with
      | nil => rw [single_perm p]; exact member_line R h
      | cons h' s =>
        cases s with
        | nil =>
          rcases perm_pair p with rfl | rfl
          · exact two_line R h h'
          · rw [line_swap]; exact two_line R h h'
        | cons _ s =>
          match a, p.length_eq with
          | _ :: _ :: _ :: _, _ => simp [Short.readLine, Both]

mutual

/-- The same members in any order, with white space, and with the file's own numbers. -/
def Tm.free (t : Tm) (k : Kind := .plain) : Tm := match t with
  | .num => if k = .plain then .num else .ref k
  | .list t => .many (t.free k)
  | .obj ms => .any ms.free
  | .either c a b => .either c (a.free k) (b.free k)
  | t => t

def Ms.free : Ms → Ms
  | .last key t => .last key (t.free (kindOf key))
  | .more key t ms => .more key (t.free (kindOf key)) ms.free

end

mutual

def Tm.distinct : Tm → Bool
  | .list t => t.distinct
  | .obj ms => (ms.keys.map String.ofList).Nodup && ms.distinct
  | .either _ a b => a.distinct && b.distinct
  | .any _ | .many _ | .ref _ => false
  | _ => true

def Ms.distinct : Ms → Bool
  | .last _ t => t.distinct
  | .more _ t ms => t.distinct && ms.distinct

end

theorem EncM.keys : ∀ {ms : Ms} {ws kvs}, EncM f ms ws kvs → kvs.map (·.1) = ms.keys.map String.ofList
  | _, _, _, .last _ => rfl
  | _, _, _, .more _ h => by simp [Ms.keys, h.keys]

theorem Encs.lift {t t' : Tm} (h : ∀ {ws j'}, Enc f t' ws j' → ∃ j, Enc f t ws j ∧ Alike f.cell k j' j) : ∀ {n ws js}, js.length = n →
    Encs f t' ws js → ∃ js', Encs f t ws js' ∧ Alikes f.cell k js js' ∧ js.length = js'.length := by
  intro n
  induction n with
  | zero => intro ws js hn E; cases E with
    | nil => exact ⟨_, .nil, .nil, rfl⟩
    | snoc => simp at hn
  | succ n ih => intro ws js hn E; cases E with
    | nil => simp at hn
    | snoc E1 E2 =>
      obtain ⟨a, a1, a2, a3⟩ := ih (by simpa using hn) E1
      obtain ⟨b, b1, b2⟩ := h E2
      exact ⟨a ++ [b], .snoc a1 b1, a2.append (.cons b2 .nil), by simp [a3]⟩

mutual

theorem Tm.free_enc (t : Tm) (hd : t.distinct) (k : Kind) {ws j'} (E : Enc f (t.free k) ws j') : ∃ j, Enc f t ws j ∧ Alike f.cell k j' j := by
  match t with
  | .num =>
    simp only [Tm.free] at E
    split at E
    · next h => subst h; cases E with | num h => exact ⟨_, .num h, .num _⟩
    · next hk => cases E with | ref h h' => exact ⟨_, .num h, .ref hk h'⟩
  | .one _ =>
    refine ⟨_, E, ?_⟩
    cases E with | @one _ _ c => cases c with | str | bool => first | exact .str _ | exact .bool _
  | .str => refine ⟨_, E, ?_⟩; cases E; exact .str _
  | .text => refine ⟨_, E, ?_⟩; cases E; exact .str _
  | .list t =>
    simp only [Tm.free] at E
    cases E with
    | many E =>
      obtain ⟨js, h1, h2, h3⟩ := Encs.lift (fun E => Tm.free_enc t hd k E) rfl E
      exact ⟨_, h3 ▸ .list h1, .arr h2⟩
  | .obj ms =>
    simp only [Tm.free] at E
    simp only [Tm.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd
    cases E with
    | any E p =>
      obtain ⟨kvs, h1, h2⟩ := Ms.free_enc ms hd.2 E
      exact ⟨_, .obj h1, .obj p h2 (h1.keys ▸ hd.1)⟩
  | .any _ | .many _ | .ref _ => cases hd
  | .either c a b =>
    simp only [Tm.free] at E
    simp only [Tm.distinct, Bool.and_eq_true] at hd
    cases E with
    | left E => obtain ⟨j, h1, h2⟩ := Tm.free_enc a hd.1 k E; exact ⟨j, .left h1, h2⟩
    | right E => obtain ⟨j, h1, h2⟩ := Tm.free_enc b hd.2 k E; exact ⟨j, .right h1, h2⟩

theorem Ms.free_enc (ms : Ms) (hd : ms.distinct) {ws kvs'} (E : EncM f ms.free ws kvs') : ∃ kvs, EncM f ms ws kvs ∧ AlikeM f.cell kvs' kvs := by
  match ms with
  | .last key t =>
    simp only [Ms.free] at E
    cases E with
    | last E => obtain ⟨j, h1, h2⟩ := Tm.free_enc t hd _ E; exact ⟨_, .last h1, .cons (by rwa [String.toList_ofList]) .nil⟩
  | .more key t ms =>
    simp only [Ms.free] at E
    simp only [Ms.distinct, Bool.and_eq_true] at hd
    cases E with
    | more E E' =>
      obtain ⟨j, h1, h2⟩ := Tm.free_enc t hd.1 _ E
      obtain ⟨kvs, h3, h4⟩ := Ms.free_enc ms hd.2 E'
      exact ⟨_, .more h1 h3, .cons (by rwa [String.toList_ofList]) h4⟩

end

/-- The lines `ls` lead from `σ` to `τ`, both with the numbers in order. -/
def ReadsBy (g : Nat → Nat) (σ : State) (ls : List (List Char)) (τ : State) : Prop := ∀ σ₀, Ren g σ₀ σ → ∃ τ₀, Short.Reads σ₀ ls τ₀ ∧ Ren g τ₀ τ

def Follows (g : Nat → Nat) (σ : State) (j : Json) (τ : State) : Prop := ∀ σ₀, Ren g σ₀ σ → ∃ τ₀, Short.readLine σ₀ j = some τ₀ ∧ Ren g τ₀ τ

theorem Alike.follows (h : Alike g k j' j) (e : Short.readLine σ j = some τ) : Follows g σ j' τ := fun σ₀ R => by
  have := h.line R
  rw [e] at this
  cases e' : Short.readLine σ₀ j' with
  | none => rw [e'] at this; exact this.elim
  | some τ₀ => rw [e'] at this; exact ⟨τ₀, rfl, this⟩

theorem ReadsBy.append {υ : State} {a b : List (List Char)} (h' : ReadsBy g υ b τ) (h : ReadsBy g σ a υ) : ReadsBy g σ (a ++ b) τ := fun σ₀ R =>
  let ⟨_, h1, R1⟩ := h σ₀ R
  let ⟨τ₀, h2, R2⟩ := h' _ R1
  ⟨τ₀, h2.append h1, R2⟩

theorem ReadsBy.nil : ReadsBy g σ [] σ := fun σ₀ R => ⟨σ₀, rfl, R⟩

theorem Ren.start : Ren g {} {} := by
  have zero : ∀ {k : Kind} {v w}, k ≠ .term → k.Same g v w → (v = 0 ↔ w = 0) := fun hk h => by
    unfold Kind.Same at h; split at h
    · exact h.2.2.2.2.resolve_left hk
    · rw [h]
  have single : ∀ {α : Type} {x : α} {v w : Nat}, (v = 0 ↔ w = 0) → ({(0, x)} : Std.HashMap Nat α)[v]? = ({(0, x)} : Std.HashMap Nat α)[w]? := fun {α x v w} h => by
    rw [Std.HashMap.singleton_eq_insert, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
    by_cases e : v = 0
    · simp [e, h.mp e]
    · simp [show ¬ 0 = v from fun a => e a.symm, show ¬ 0 = w from fun a => e (h.mpr a.symm)]
  exact ⟨fun h => single (zero (by decide) h), fun h => single (zero (by decide) h), fun _ => by simp, fun w h => by simp at h, rfl⟩

end Soulgem.Reader
