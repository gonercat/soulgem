module

public import Soulgem.Checker.Read.GenAll
public import Soulgem.Statement.FormatFacts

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

theorem Alikes.refl : ∀ xs, Alikes xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (Alikes.refl xs)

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

theorem mapM_both {g h : α → Option Json} (H : ∀ a, Both Alike (g a) (h a)) : ∀ l : List α, Both Alikes (l.mapM g) (l.mapM h)
  | [] => .nil
  | a :: l => by
    have h1 := H a
    have h2 := mapM_both H l
    simp only [List.mapM_cons]
    revert h1 h2
    cases g a <;> cases h a <;> cases l.mapM g <;> cases l.mapM h <;> simp [Both]
    exact .cons

theorem Alike.fields (h : Alike j' j) (keys : List String) : Both Alikes (j'.fields keys) (j.fields keys) := by
  cases h with
  | refl => cases j.fields keys <;> simp only [Both]; exact Alikes.refl _
  | arr => trivial
  | @obj a b c p s nd =>
    have hl : a.length = c.length := by have := congrArg List.length s.keys; simp at this; rw [p.length_eq, this]
    simp only [Json.fields, hl]
    split
    · refine mapM_both (fun k => ?_) keys
      rw [lookup_perm p ((p.map _).nodup_iff.mpr (s.keys ▸ nd))]
      exact s.lookup k
    · trivial

theorem Both.bind {x y : Option (List Json)} {F : List Json → Option β} (h : Both Alikes x y)
    (hF : ∀ {a b}, Alikes a b → F a = F b) : x.bind F = y.bind F := by
  revert h; cases x <;> cases y <;> simp [Both]; exact hF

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

theorem Alike.names (h : Alike j' j) : j'.list? τ.name = j.list? τ.name := h.list? Alike.name
theorem Alike.levels (h : Alike j' j) : j'.list? τ.level = j.list? τ.level := h.list? Alike.level

theorem Alike.binder {n n' : Json} (h : Alike n' n) (h' : Alike j' j) : τ.binderOK n' j' = τ.binderOK n j := by
  cases h' <;> simp only [State.binderOK, h.name]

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

theorem const_same {n n' u u' t t' : Json} (h1 : Alike n' n) (h2 : Alike u' u) (h3 : Alike t' t) :
    τ.const n' u' t' = τ.const n u t := by simp only [State.const, h1.name, h2.names, h3.term]

theorem Alike.rule (h : Alike j' j) : τ.readRule j' = τ.readRule j := by
  refine Both.bind (h.fields _) fun {a b} h => ?_
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ <;> first | rfl | simp only [h1.name, h2.nat?, h3.term]

theorem Alike.ctor (h : Alike j' j) : τ.readCtor j' = τ.readCtor j := by
  refine Both.bind (h.fields _) fun {a b} h => ?_
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | simp only [const_same h1 h2 h3, h4.name, h5.nat?, h6.nat?, h7.nat?, h8.bool?]

theorem Alike.recursor (h : Alike j' j) : τ.readRecursor j' = τ.readRecursor j := by
  refine Both.bind (h.fields _) fun {a b} h => ?_
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, _ | ⟨h9, _ | ⟨h10, _ | ⟨h11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | simp only [const_same h1 h2 h3, h4.names, h5.nat?, h6.nat?, h7.nat?, h8.nat?, h9.list? Alike.rule, h10.bool?, h11.bool?]

theorem Alikes.flags {a b : List Json} (h : Alikes a b) : State.readFlags a = State.readFlags b := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | _⟩⟩⟩⟩⟩ <;>
    first | rfl | simp only [State.readFlags, h1.bool?, h2.bool?, h3.bool?, h4.bool?, h5.bool?] | simp only [State.readFlags, h1.bool?]

theorem Both.orElse {x y x' y' : Option (List Json)} (h : Both Alikes x y) (h' : Both Alikes x' y') :
    Both Alikes (x <|> x') (y <|> y') := by
  revert h h'; cases x <;> cases y <;> cases x' <;> cases y' <;> simp [Both] <;> exact fun h _ => h

theorem Alike.indType (h : Alike j' j) : τ.readIndType j' = τ.readIndType j := by
  refine Both.bind ((h.fields _).orElse (h.fields _)) fun {a b} h => ?_
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, _ | ⟨h9, _ | ⟨h10, h11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | simp only [const_same h1 h2 h3, h4.nat?, h5.nat?, h6.names, h7.names, h8.nat?, h9.bool?, h10.bool?, h11.flags]

theorem Alike.readName (h : Alike j' j) (key : String) : τ.readName key j' = τ.readName key j := by
  unfold State.readName
  split
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> first | rfl | simp only [h1.name, h2.str?]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> first | rfl | simp only [h1.name, h2.nat?]
  · rfl

theorem Alike.readLevel (h : Alike j' j) (key : String) : τ.readLevel key j' = τ.readLevel key j := by
  cases h with
  | refl => rfl
  | arr h =>
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> unfold State.readLevel <;> split <;>
      first | (simp_all [State.level, State.name, Json.nat?]; done) | (simp_all; simp only [h1.level, h2.level])
  | obj => unfold State.readLevel; split <;> simp_all [State.level, State.name, Json.nat?]

theorem Alike.readTerm (h : Alike j' j) (key : String) : τ.readTerm key j' = τ.readTerm key j := by
  unfold State.readTerm
  split
  · simp only [h.nat?]
  · simp only [h.level]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> first | rfl | simp only [h1.name, h2.levels]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> first | rfl | simp only [h1.term, h2.term]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩ <;> first | rfl | simp only [h1.binder h4, h2.term, h3.term]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩ <;> first | rfl | simp only [h1.binder h4, h2.term, h3.term]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | _⟩⟩⟩⟩⟩ <;>
      first | rfl | simp only [h1.name, h2.term, h3.term, h4.term, h5.bool?]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ <;> first | rfl | simp only [h1.name, h2.nat?, h3.term]
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ <;> first | rfl | (cases h2 <;> first | rfl | simp only [h1.term] |
      (rename_i x; cases x <;> first | rfl | simp only [h1.term]))
  · cases h with
    | refl => split <;> simp_all
    | _ => split <;> simp_all

theorem Alike.readDecl (h : Alike j' j) (key : String) : τ.readDecl key j' = τ.readDecl key j := by
  unfold State.readDecl
  split
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩ <;> first | rfl | simp only [const_same h1 h2 h3, h4.bool?]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | simp only [const_same h1 h2 h3, h4.term, h5.hints, h6.safety, h7.names]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | _⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | simp only [const_same h1 h2 h3, h4.term, h5.bool?, h6.names]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | _⟩⟩⟩⟩⟩ <;>
      first | rfl | simp only [const_same h1 h2 h3, h4.term, h5.names]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩ <;> first | rfl | simp only [const_same h1 h2 h3, h4.kind]
  · refine Both.bind (h.fields _) fun {a b} h => ?_
    rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ <;>
      first | rfl | simp only [h1.list? Alike.indType, h2.list? Alike.ctor, h3.list? Alike.recursor]
  · rfl

theorem Alike.entry (h : Alike j' j) (key kind : String) (i : Nat) : τ.entry key i kind j' = τ.entry key i kind j := by
  simp only [State.entry, h.readName, h.readLevel, h.readTerm]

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

theorem entry_none {key kind : String} {i : Nat} {v : Json} (h : key ∈ ["in", "il", "ie"] → kind ∈ ["in", "il", "ie"]) :
    τ.entry key i kind v = none := by
  by_cases hk : key ∈ ["in", "il", "ie"]
  · have := h hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk this
    rcases hk with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;>
      simp [State.entry, State.readName, State.readLevel, State.readTerm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    unfold State.entry; split <;> simp_all

theorem line_swap (a b : String × Json) : τ.line (.obj [a, b]) = τ.line (.obj [b, a]) := by
  obtain ⟨k, v⟩ := a; obtain ⟨k', v'⟩ := b
  simp only [State.line]
  by_cases h : k ∈ ["in", "il", "ie"] <;> by_cases h' : k' ∈ ["in", "il", "ie"] <;> simp only [h, h', ite_true, ite_false]
  · simp only [entry_none fun _ => h', entry_none fun _ => h]; cases v.nat? <;> cases v'.nat? <;> rfl
  · simp only [entry_none (key := k) fun e => absurd e h, entry_none (key := k') fun e => absurd e h']; cases v.nat? <;> cases v'.nat? <;> rfl

theorem Alike.line (h : Alike j' j) : τ.line j' = τ.line j := by
  cases h with
  | refl | arr => rfl
  | @obj a b c p s nd =>
    cases s with
    | nil => rw [p.eq_nil]
    | cons h s =>
      cases s with
      | nil => rw [single_perm p]; simp only [State.line, h.readDecl]
      | cons h' s =>
        cases s with
        | nil =>
          have e : ∀ {k k' : String} {x y x' y' : Json}, Alike x y → Alike x' y' →
              τ.line (.obj [(k, x), (k', x')]) = τ.line (.obj [(k, y), (k', y')]) := fun h h' => by
            simp only [State.line, h.nat?, h'.nat?, h.entry, h'.entry]
          rcases perm_pair p with rfl | rfl
          · exact e h h'
          · rw [line_swap]; exact e h h'
        | cons _ s =>
          match a, p.length_eq with
          | _ :: _ :: _ :: _, _ => simp [State.line]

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
  | .num | .wide | .one _ | .str | .text => exact ⟨_, E, .refl _⟩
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
