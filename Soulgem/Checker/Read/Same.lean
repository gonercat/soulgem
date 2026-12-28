module

public import Soulgem.Checker.Read.GenAll
public import Soulgem.Statement.Spells

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {f : Nat → Nat} {ws : List Nat} {j j' : Json} {τ : State} {α β : Type}

mutual

inductive Alike : Json → Json → Prop
  | refl (x : Json) : Alike x x
  | arr {xs ys} : Alikes xs ys → Alike (.arr xs) (.arr ys)
  | obj {kvs' kvs₁ kvs} : kvs'.Perm kvs₁ → AlikeM kvs₁ kvs → (kvs.map (·.1)).Nodup → Alike (.obj kvs') (.obj kvs)

inductive Alikes : List Json → List Json → Prop
  | nil : Alikes [] []
  | cons {x y xs ys} : Alike x y → Alikes xs ys → Alikes (x :: xs) (y :: ys)

inductive AlikeM : List (String × Json) → List (String × Json) → Prop
  | nil : AlikeM [] []
  | cons {k x y xs ys} : Alike x y → AlikeM xs ys → AlikeM ((k, x) :: xs) ((k, y) :: ys)

end

theorem Alikes.append : ∀ {a b c d : List Json}, Alikes a b → Alikes c d → Alikes (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h h', h2 => .cons h (h'.append h2)

theorem AlikeM.keys : ∀ {a b : List (String × Json)}, AlikeM a b → a.map (·.1) = b.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.keys]

def Both (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False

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

theorem AlikeM.lookup (k : String) : ∀ {a b : List (String × Json)}, AlikeM a b → Both Alike (a.lookup k) (b.lookup k)
  | _, _, .nil => trivial
  | _, _, .cons (k := k') h h' => by
    simp only [List.lookup_cons]
    cases k == k' <;> simp only [Both]
    · exact h'.lookup k
    · exact h

theorem Alike.get {item : Json → Option α} (hi : ∀ {a b}, Alike a b → item a = item b) (h : Alike j' j) (key : String) :
    Short.get j' key item = Short.get j key item := by
  cases h with
  | refl | arr => rfl
  | @obj a b c p s nd =>
    have := s.lookup key
    rw [← lookup_perm p ((p.map _).nodup_iff.mpr (s.keys ▸ nd))] at this
    simp only [Short.get_obj]
    revert this; cases a.lookup key <;> cases c.lookup key <;> simp [Both]; exact hi

theorem Alike.record {n : Nat} {r r' : Option α} (h : Alike j' j) (e : r' = r) : Short.record n r' j' = Short.record n r j := by
  subst e
  cases h with
  | refl | arr => rfl
  | obj p s => simp only [Short.record_obj, p.length_eq, show _ = _ by simpa using congrArg List.length s.keys]

theorem Alike.nat? (h : Alike j' j) : j'.nat? = j.nat? := by cases h <;> rfl
theorem Alike.bool? (h : Alike j' j) : j'.bool? = j.bool? := by cases h <;> rfl
theorem Alike.str? (h : Alike j' j) : j'.str? = j.str? := by cases h <;> rfl
theorem Alike.name (h : Alike j' j) : τ.name j' = τ.name j := by rw [State.name, h.nat?]; rfl
theorem Alike.level (h : Alike j' j) : τ.level j' = τ.level j := by rw [State.level, h.nat?]; rfl
theorem Alike.term (h : Alike j' j) : τ.term j' = τ.term j := by rw [State.term, h.nat?]; rfl

theorem Alike.list? {item : Json → Option α} (hi : ∀ {a b}, Alike a b → item a = item b) (h : Alike j' j) :
    j'.list? item = j.list? item := by
  have : ∀ {xs ys}, Alikes xs ys → xs.mapM item = ys.mapM item := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; rfl
    | cons x xs ih => intro ys h; cases h with | cons h h' => simp only [List.mapM_cons, hi h, ih h']
  cases h with
  | refl | obj => rfl
  | arr h => exact this h

theorem Alike.names (h : Alike j' j) : Short.names τ j' = Short.names τ j := h.list? Alike.name
theorem Alike.levels (h : Alike j' j) : j'.list? τ.level = j.list? τ.level := h.list? Alike.level

theorem single_perm {a : String × Json} {l : List (String × Json)} (h : l.Perm [a]) : l = [a] := List.perm_singleton.mp h

theorem Alike.hints (h : Alike j' j) : State.readHints j' = State.readHints j := by
  cases h with
  | refl | arr => rfl
  | @obj a b c p s nd =>
    cases s with
    | nil => rw [p.eq_nil]
    | cons h s =>
      cases s with
      | nil =>
        rw [single_perm p]
        rename_i k _ _
        by_cases hk : k = "regular"
        · subst hk; simp only [State.readHints, h.nat?]
        · simp [State.readHints, hk]
      | cons h' s =>
        have := p.length_eq
        match a, this with
        | _ :: _ :: _, _ => simp [State.readHints]

theorem Alike.safety (h : Alike j' j) : State.readSafety j' = State.readSafety j := by cases h <;> rfl
theorem Alike.kind (h : Alike j' j) : State.readKind j' = State.readKind j := by cases h <;> rfl

/-- Equal readers of equal members read alike objects alike. -/
local macro "alike " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Short.readConst, Short.readFlags, Short.readBinder, ($h).get Alike.nat?, ($h).get Alike.bool?, ($h).get Alike.str?, ($h).get Alike.name,
    ($h).get Alike.term, ($h).get Alike.names, ($h).get Alike.levels, ($h).get Alike.hints, ($h).get Alike.safety, ($h).get Alike.kind, $ts,*]
  first | done | exact ($h).record rfl | simp only [($h).record rfl]))

theorem Alike.rule (h : Alike j' j) : Short.readRule τ j' = Short.readRule τ j := by unfold Short.readRule; alike h []
theorem Alike.ctor (h : Alike j' j) : Short.readCtor τ j' = Short.readCtor τ j := by unfold Short.readCtor; alike h []
theorem Alike.recursor (h : Alike j' j) : Short.readRecursor τ j' = Short.readRecursor τ j := by
  unfold Short.readRecursor; alike h [h.get fun h => h.list? Alike.rule]
theorem Alike.indType (h : Alike j' j) : Short.readIndType τ j' = Short.readIndType τ j := by unfold Short.readIndType; alike h []

theorem Alike.readName (h : Alike j' j) (key : String) : Short.readName τ key j' = Short.readName τ key j := by
  unfold Short.readName; split <;> alike h []

theorem Alike.readLevel (h : Alike j' j) (key : String) : τ.readLevel key j' = τ.readLevel key j := by
  cases h with
  | refl => rfl
  | arr h =>
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> unfold State.readLevel <;> split <;>
      first | (simp_all [State.level, State.name, Json.nat?]; done) | (simp_all; simp only [h1.level, h2.level])
  | obj => unfold State.readLevel; split <;> simp_all [State.level, State.name, Json.nat?]

theorem Alike.readTerm (h : Alike j' j) (key : String) : Short.readTerm τ key j' = Short.readTerm τ key j := by
  have data : ∀ {β : Type} (v : Json) (k : String) (F : Json → Option β), (Short.get v k some).bind F = Short.get v k F := fun v k F => by
    cases v <;> try rfl
    rw [Short.get_obj, Short.get_obj]; cases List.lookup k _ <;> rfl
  unfold Short.readTerm
  split <;> try alike h [h.nat?, h.level, h.str?]
  simp only [Option.bind_eq_bind, data, h.get Alike.term]
  exact congrArg (Short.record 2 · j) (h.get (fun {_ _} h => by cases h <;> rfl) _)

theorem Alike.readDecl (h : Alike j' j) (key : String) : Short.readDecl τ key j' = Short.readDecl τ key j := by
  unfold Short.readDecl
  split <;> alike h [h.get fun h => h.list? Alike.indType, h.get fun h => h.list? Alike.ctor, h.get fun h => h.list? Alike.recursor]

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

theorem Alike.line (h : Alike j' j) : Short.readLine τ j' = Short.readLine τ j := by
  cases h with
  | refl | arr => rfl
  | @obj a b c p s nd =>
    cases s with
    | nil => rw [p.eq_nil]
    | cons h s =>
      cases s with
      | nil => rw [single_perm p]; simp only [Short.readLine, h.readDecl]
      | cons h' s =>
        cases s with
        | nil =>
          have e : ∀ {k k' : String} {x y x' y' : Json}, Alike x y → Alike x' y' →
              Short.readLine τ (.obj [(k, x), (k', x')]) = Short.readLine τ (.obj [(k, y), (k', y')]) := fun {k k'} _ _ _ _ h h' => by
            simp only [Short.readLine]
            by_cases c : k ∈ ["in", "il", "ie"] <;>
              simp only [c, ite_true, ite_false, h.nat?, h'.nat?, h.readName, h'.readName, h.readLevel, h'.readLevel, h.readTerm, h'.readTerm]
          rcases perm_pair p with rfl | rfl
          · exact e h h'
          · rw [line_swap]; exact e h h'
        | cons _ s =>
          match a, p.length_eq with
          | _ :: _ :: _ :: _, _ => simp [Short.readLine]

mutual

def Tm.free : Tm → Tm
  | .list t => .many t.free
  | .obj ms => .any ms.free
  | .either c a b => .either c a.free b.free
  | t => t

def Ms.free : Ms → Ms
  | .last k t => .last k t.free
  | .more k t ms => .more k t.free ms.free

end

mutual

def Tm.distinct : Tm → Bool
  | .list t => t.distinct
  | .obj ms => (ms.keys.map String.ofList).Nodup && ms.distinct
  | .either _ a b => a.distinct && b.distinct
  | .any _ | .many _ => false
  | _ => true

def Ms.distinct : Ms → Bool
  | .last _ t => t.distinct
  | .more _ t ms => t.distinct && ms.distinct

end

theorem EncM.keys : ∀ {ms : Ms} {ws kvs}, EncM f ms ws kvs → kvs.map (·.1) = ms.keys.map String.ofList
  | _, _, _, .last _ => rfl
  | _, _, _, .more _ h => by simp [Ms.keys, h.keys]

theorem Encs.lift {t t' : Tm} (h : ∀ {ws j'}, Enc f t' ws j' → ∃ j, Enc f t ws j ∧ Alike j' j) : ∀ {n ws js}, js.length = n →
    Encs f t' ws js → ∃ js', Encs f t ws js' ∧ Alikes js js' ∧ js.length = js'.length := by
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

theorem Tm.free_enc (t : Tm) (hd : t.distinct) {ws j'} (E : Enc f t.free ws j') : ∃ j, Enc f t ws j ∧ Alike j' j := by
  match t with
  | .num | .one _ | .str | .text => exact ⟨_, E, .refl _⟩
  | .list t =>
    simp only [Tm.free] at E
    cases E with
    | many E =>
      obtain ⟨js, h1, h2, h3⟩ := Encs.lift (fun E => Tm.free_enc t hd E) rfl E
      exact ⟨_, h3 ▸ .list h1, .arr h2⟩
  | .obj ms =>
    simp only [Tm.free] at E
    simp only [Tm.distinct, Bool.and_eq_true, decide_eq_true_eq] at hd
    cases E with
    | any E p =>
      obtain ⟨kvs, h1, h2⟩ := Ms.free_enc ms hd.2 E
      exact ⟨_, .obj h1, .obj p h2 (h1.keys ▸ hd.1)⟩
  | .any _ | .many _ => cases hd
  | .either c a b =>
    simp only [Tm.free] at E
    simp only [Tm.distinct, Bool.and_eq_true] at hd
    cases E with
    | left E => obtain ⟨j, h1, h2⟩ := Tm.free_enc a hd.1 E; exact ⟨j, .left h1, h2⟩
    | right E => obtain ⟨j, h1, h2⟩ := Tm.free_enc b hd.2 E; exact ⟨j, .right h1, h2⟩

theorem Ms.free_enc (ms : Ms) (hd : ms.distinct) {ws kvs'} (E : EncM f ms.free ws kvs') : ∃ kvs, EncM f ms ws kvs ∧ AlikeM kvs' kvs := by
  match ms with
  | .last k t =>
    simp only [Ms.free] at E
    cases E with
    | last E => obtain ⟨j, h1, h2⟩ := Tm.free_enc t hd E; exact ⟨_, .last h1, .cons h2 .nil⟩
  | .more k t ms =>
    simp only [Ms.free] at E
    simp only [Ms.distinct, Bool.and_eq_true] at hd
    cases E with
    | more E E' =>
      obtain ⟨j, h1, h2⟩ := Tm.free_enc t hd.1 E
      obtain ⟨kvs, h3, h4⟩ := Ms.free_enc ms hd.2 E'
      exact ⟨_, .more h1 h3, .cons h2 h4⟩

end

end Soulgem.Reader
