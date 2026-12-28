module

public import Soulgem.Theory.Blocks.Nests
public import Soulgem.Theory.Blocks.Reads

/-! The part of an inductive declaration that Lean is given, and what of its record follows from it. -/

@[expose] public section

namespace Soulgem

/-- The flags that a user of Lean may turn off. -/
def Flags.chosen : Flags → Flags
  | .v310 _ => .v310 false
  | .v320 _ k p e l => .v320 false k p e l

/-- What Lean is given of an inductive declaration. It computes the rest of the record. -/
def RawBlock.given (b : RawBlock) : List Name × Nat × List (Name × Tree × Flags × List (Name × Tree)) :=
  (b.params, b.nparams, b.types.map fun t => (t.name, t.type, t.flags.chosen, (b.ctorsOf t.name).map fun k => (k.name, k.type)))

namespace OneRecord

theorem cut_unique {c c' : Name} {ls ls'} : ∀ {a a' : Nat} {t g g' : Tree} {as as'},
    t.cut a = some (g, Tree.apps (.const c ls) as) → t.cut a' = some (g', Tree.apps (.const c' ls') as') → a = a' := by
  have no {A b : Tree} {c ls as} (h : Tree.pi A b = Tree.apps (.const c ls) as) : False := by
    rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
    · cases h
    · rw [List.concat_eq_append, Tree.apps, List.foldl_append] at h; cases h
  intro a
  induction a with
  | zero =>
    intro a' t g g' as as' h h'
    cases a' with
    | zero => rfl
    | succ a' =>
      cases h
      cases ht : Tree.apps (.const c ls) as with
      | pi A b => exact (no ht.symm).elim
      | _ => rw [ht] at h'; cases h'
  | succ a ih =>
    intro a' t g g' as as' h h'
    cases t with
    | pi A b =>
      obtain ⟨⟨_, _⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      cases a' with
      | zero => exact (no (congrArg Prod.snd (Option.some.inj h'))).elim
      | succ a' =>
        obtain ⟨⟨_, _⟩, h1', h2'⟩ := Option.map_eq_some_iff.mp h'
        cases h2'
        rw [ih h1 h1']
    | _ => cases h

section
variable {b b₁ b₂ : RawBlock}

theorem type_own (h : b.filled = b) {t : IndType} (ht : t ∈ b.types) : t = { t with
    params := b.params, nparams := b.nparams, nnested := b.nnested, isUnsafe := false
    all := b.types.map (·.name), ctors := (b.ctorsOf t.name).map (·.name) } := by
  have h1 := List.map_inj_left.mp ((congrArg RawBlock.types h).trans (List.map_id _).symm) t ht
  have h2 := congrArg IndType.flags h1
  simp only [id] at h1 h2
  rw [h2] at h1
  exact h1.symm

theorem ctor_own (h : b.filled = b) {k : Ctor} (hk : k ∈ b.ctors) : k.params = b.params := by
  rw [← h] at hk
  obtain ⟨t, _, hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hk
  rfl

theorem rec_own (h : b.filled = b) {R : Recursor} (hR : R ∈ b.recs) : R = { R with
    params := b.recParams R, nparams := b.nparams, isUnsafe := false, k := b.isK.getD R.k, all := b.types.map (·.name) } := by
  have h1 := List.map_inj_left.mp ((congrArg RawBlock.recs h).trans (List.map_id _).symm) R hR
  have h2 := congrArg Recursor.rules h1
  simp only [id] at h1 h2
  rw [h2] at h1
  exact h1.symm

theorem rec_rules (h : b.filled = b) {R : Recursor} (hR : R ∈ b.recs) (hl : b.isLarge = some false) : R.rules = [] := by
  have h1 := congrArg Recursor.rules (List.map_inj_left.mp ((congrArg RawBlock.recs h).trans (List.map_id _).symm) R hR)
  simp only [hl, id] at h1
  exact h1.symm

variable (hg : b₁.given = b₂.given)
include hg

theorem given_params : b₁.params = b₂.params := congrArg (·.1) hg

theorem given_nparams : b₁.nparams = b₂.nparams := congrArg (·.2.1) hg

theorem given_at {s : Nat} {t₁} (h : b₁.types[s]? = some t₁) : ∃ t₂, b₂.types[s]? = some t₂ ∧ t₁.name = t₂.name ∧ t₁.type = t₂.type ∧
    t₁.flags.chosen = t₂.flags.chosen ∧
    (b₁.ctorsOf t₁.name).map (fun k => (k.name, k.type)) = (b₂.ctorsOf t₂.name).map fun k => (k.name, k.type) := by
  have h1 := congrArg (·[s]?) (congrArg (·.2.2) hg)
  simp only [RawBlock.given, List.getElem?_map, h, Option.map_some] at h1
  obtain ⟨t₂, h2, h3⟩ := Option.map_eq_some_iff.mp h1.symm
  simp only [Prod.mk.injEq] at h3
  exact ⟨t₂, h2, h3.1.symm, h3.2.1.symm, h3.2.2.1.symm, h3.2.2.2.symm⟩

theorem given_names : b₁.types.map (·.name) = b₂.types.map (·.name) := by
  have h1 := congrArg (List.map (·.1)) (congrArg (·.2.2) hg)
  simpa [RawBlock.given, Function.comp_def] using h1

theorem given_length : b₁.types.length = b₂.types.length := by simpa using congrArg List.length (given_names hg)

theorem given_flags : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen := by
  have h1 := congrArg (fun l => (l.head?).map (·.2.2.1)) (congrArg (·.2.2) hg)
  simpa [RawBlock.given, RawBlock.flags, List.head?_map, Function.comp_def] using h1

end

theorem pair_at {l₁ l₂ : List Ctor} (h : l₁.map (fun k => (k.name, k.type)) = l₂.map fun k => (k.name, k.type)) {c : Nat} {k₁ k₂}
    (h1 : l₁[c]? = some k₁) (h2 : l₂[c]? = some k₂) : k₁.name = k₂.name ∧ k₁.type = k₂.type := by
  have h3 := congrArg (·[c]?) h
  simpa [h1, h2] using h3

theorem ctors_eq {b₁ b₂ : RawBlock} (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (hg : b₁.given = b₂.given)
    (hn : ∀ (s : Nat) t₁ t₂, b₁.types[s]? = some t₁ → b₂.types[s]? = some t₂ → ∀ (c : Nat) k₁ k₂, (b₁.ctorsOf t₁.name)[c]? = some k₁ →
      (b₂.ctorsOf t₂.name)[c]? = some k₂ → k₁.nfields = k₂.nfields) : b₁.ctors = b₂.ctors := by
  have hp := given_params hg
  have hnp := given_nparams hg
  rw [← f₁, ← f₂]
  simp only [RawBlock.filled, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem? fun s => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  cases h1 : b₁.types[s]? with
  | none =>
    have h2 : b₂.types[s]? = none := by
      rw [List.getElem?_eq_none_iff] at h1 ⊢
      rw [← given_length hg]; exact h1
    rw [h2]; rfl
  | some t₁ =>
    obtain ⟨t₂, h2, h3, _, _, h4⟩ := given_at hg h1
    rw [h2]
    refine congrArg some (List.ext_getElem? fun c => ?_)
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
    cases h5 : (b₁.ctorsOf t₁.name)[c]? with
    | none =>
      have h6 : (b₂.ctorsOf t₂.name)[c]? = none := by
        rw [List.getElem?_eq_none_iff] at h5 ⊢
        have h6 := congrArg List.length h4
        rw [List.length_map, List.length_map] at h6
        rw [← h6]; exact h5
      rw [h6]; rfl
    | some k₁ =>
      have h6 := congrArg (·[c]?) h4
      simp only [List.getElem?_map, h5, Option.map_some] at h6
      obtain ⟨k₂, h7, h8⟩ := Option.map_eq_some_iff.mp h6.symm
      simp only [Prod.mk.injEq] at h8
      rw [h7]
      simp only [Option.map_some, h8.1, h8.2, hp, hnp, h3, hn s t₁ t₂ h1 h2 c k₁ k₂ h5 h7]

theorem recursive_iff {b₁ b₂ : RawBlock} (hg : b₁.given = b₂.given) (hc : b₁.ctors = b₂.ctors) : b₁.recursive ↔ b₂.recursive := by
  have key (b : RawBlock) : b.recursive ↔ ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧
      ∃ n ∈ b.types.map (·.name), n ∈ x.1.names := by
    unfold RawBlock.recursive
    simp only [List.some_map]
  rw [key, key, hc, given_nparams hg, given_names hg]

theorem isLarge_given {b₁ b₂ : RawBlock} (h : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen) : b₁.isLarge = b₂.isLarge := by
  unfold RawBlock.isLarge
  rcases h1 : b₁.flags with _ | (_ | _) <;> rcases h2 : b₂.flags with _ | (_ | _) <;> simp_all [Flags.chosen]

theorem isK_given {b₁ b₂ : RawBlock} (h : b₁.flags.map Flags.chosen = b₂.flags.map Flags.chosen)
    (hl : b₁.types.length = b₂.types.length) : b₁.isK = b₂.isK := by
  unfold RawBlock.isK
  rcases h1 : b₁.flags with _ | (_ | _) <;> rcases h2 : b₂.flags with _ | (_ | _) <;> simp_all [Flags.chosen]

theorem recParams_length {b : RawBlock} {R : Recursor} {l : Bool} (h : b.isLarge = some l) :
    (b.recParams R).length = b.params.length + l.toNat := by
  unfold RawBlock.recParams
  rw [h]
  cases l <;> rfl

theorem const_ext {a b : Const} (h1 : a.name = b.name) (h2 : a.params = b.params) (h3 : a.type = b.type) : a = b := by
  cases a; cases b; simp_all

theorem same_source {b₁ b₂ : RawBlock} (f₁ : b₁.filled = b₁) (f₂ : b₂.filled = b₂) (hg : b₁.given = b₂.given) : RawBlock.SameSource b₁ b₂ := by
  have hp := given_params hg
  have hl := given_length hg
  refine ⟨hp, given_nparams hg, given_names hg, ?_, ?_⟩ <;> refine List.ext_getElem? fun s => ?_ <;>
    rw [List.getElem?_map, List.getElem?_map] <;> cases h1 : b₁.types[s]? with
    | none =>
      have h2 : b₂.types[s]? = none := by rw [List.getElem?_eq_none_iff] at h1 ⊢; rw [← hl]; exact h1
      simp only [h2, Option.map_none]
    | some t₁ =>
      obtain ⟨t₂, h2, _, h4, _, h6⟩ := given_at hg h1
      rw [h2]
      refine congrArg some ?_
      dsimp only
      first
      | have key {b : RawBlock} (f : b.filled = b) (n : Name) : (b.ctorsOf n).map (fun k => (k.params, k.type)) =
            ((b.ctorsOf n).map fun k => (k.name, k.type)).map fun x => (b.params, x.2) := by
          rw [List.map_map]
          exact List.map_congr_left fun k hk => by simp only [Function.comp, ctor_own f (List.mem_filter.mp hk).1]
        rw [key f₁, key f₂, h6, hp]
      | rw [(congrArg (·.toConst.params) (type_own f₁ (List.mem_of_getElem? h1)) : t₁.params = b₁.params),
          (congrArg (·.toConst.params) (type_own f₂ (List.mem_of_getElem? h2)) : t₂.params = b₂.params), h4, hp]

theorem mark_fresh {b : RawBlock} (hn : b.names.Nodup) (hne : b.types ≠ []) : b.mark ∉ b.typeNames := by
  have h1 : b.mark ∈ recNames (b.types.map (·.name)) b.nnested := by
    obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil hne
    rw [RawBlock.mark, RawBlock.typeNames, ht]
    exact List.mem_append_left _ (.head _)
  intro h2
  exact (List.nodup_append.mp hn).2.2 _ (List.mem_append_left _ h2) _ h1 rfl

end OneRecord

/-! ### The replacement of the containers reads the given part of their records -/

/-- What the replacement of containers reads of a record. -/
def RawBlock.source (b : RawBlock) : List Name × Nat × List Name × List (List (List Name × Tree)) × List (List Name × Tree) :=
  (b.params, b.nparams, b.typeNames, b.types.map fun t => (b.ctorsOf t.name).map fun k => (k.params, k.type), b.types.map fun t => (t.params, t.type))

theorem RawBlock.source_iff {b b' : RawBlock} : b.source = b'.source ↔ RawBlock.SameSource b b' := by
  simp only [source, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun h => ⟨h.params, h.nparams, h.names, h.ctors, h.types⟩⟩

namespace Nest

def source (K : Nest) := (K.block.source, K.levels, K.args)

variable {K K' : Nest} (h : K.source = K'.source)
include h

theorem block_source : RawBlock.SameSource K.block K'.block := RawBlock.source_iff.1 (congrArg (·.1) h)

theorem levels_source : K.levels = K'.levels := congrArg (·.2.1) h

theorem args_source : K.args = K'.args := congrArg (·.2.2) h

theorem type_source (s : Nat) : K.type s = K'.type s := by
  unfold type; rw [(block_source h).names, levels_source h, args_source h]

theorem length_source : K.block.types.length = K'.block.types.length := by simpa [RawBlock.typeNames] using congrArg List.length (block_source h).names

theorem rest_source (ps : List Name) (t : Tree) : K.rest ps t = K'.rest ps t := by
  have e := block_source h
  unfold rest RawBlock.rest
  rw [levels_source h, args_source h, e.nparams]
  try rw [e.params]

theorem ctors_source : (K.block.types.map fun t => (K.block.ctorsOf t.name).map fun k => K.rest k.params k.type) =
    K'.block.types.map fun t => (K'.block.ctorsOf t.name).map fun k => K'.rest k.params k.type := by
  have := congrArg (List.map (List.map fun x : List Name × Tree => K'.rest x.1 x.2)) (block_source h).ctors
  simp only [List.map_map, Function.comp_def] at this
  simp only [rest_source h]; exact this

theorem types_source : (K.block.types.map fun t => K.rest t.params t.type) = K'.block.types.map fun t => K'.rest t.params t.type := by
  have := congrArg (List.map fun x : List Name × Tree => K'.rest x.1 x.2) (block_source h).types
  simp only [List.map_map, Function.comp_def] at this
  simp only [rest_source h]; exact this

end Nest

namespace RawBlock

/-- Results that differ in the computed part of the records of containers. -/
def Same {α : Type} (o o' : Option (α × List Nest)) : Prop := o.map (fun x => (x.1, x.2.map Nest.source)) = o'.map fun x => (x.1, x.2.map Nest.source)

theorem Same.bind {α β : Type} {o o' : Option (α × List Nest)} {f f' : α × List Nest → Option (β × List Nest)} (h : Same o o')
    (hf : ∀ a M M', M.map Nest.source = M'.map Nest.source → Same (f (a, M)) (f' (a, M'))) : Same (o.bind f) (o'.bind f') := by
  unfold Same at h
  cases o with
  | none => cases o' with
    | none => rfl
    | some => cases h
  | some x => cases o' with
    | none => cases h
    | some y =>
      obtain ⟨a, M⟩ := x
      obtain ⟨a', M'⟩ := y
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact hf a M M' h

theorem Same.map {α β : Type} {o o' : Option (α × List Nest)} (g : α → β) (h : Same o o') : Same (o.map fun x => (g x.1, x.2)) (o'.map fun x => (g x.1, x.2)) := by
  have := congrArg (Option.map fun x : α × List _ => (g x.1, x.2)) h
  simpa only [Same, Option.map_map, Function.comp_def] using this

theorem same_pair {α : Type} (a : α) {L L' : List Nest} (h : L.map Nest.source = L'.map Nest.source) : Same (some (a, L)) (some (a, L')) := by
  simp only [Same, Option.map_some, h]

theorem findIdx_source {f : Nest → Tree} (hf : ∀ K K' : Nest, K.source = K'.source → f K = f K') (X : Tree) : ∀ {L L' : List Nest}, L.map Nest.source = L'.map Nest.source →
    (L.findIdx fun K => f K = X) = L'.findIdx fun K => f K = X
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | K :: L, K' :: L', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.findIdx_cons, hf K K' h.1, findIdx_source hf X h.2]

theorem sums_source : ∀ {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → ∀ i, ((L.take i).map (·.block.types.length)).sum = ((L'.take i).map (·.block.types.length)).sum
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | K :: L, K' :: L', h, i => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases i with
    | zero => rfl
    | succ i => simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nest.length_source h.1, sums_source h.2 i]

section
variable {find find' : Name → Option RawBlock} (hf : ∀ c, (find c).map source = (find' c).map source) (b : RawBlock)
include hf

theorem nestAt_source (d : Nat) (t : Tree) : (b.nestAt find d t).map (fun y => (y.1.source, y.2)) = (b.nestAt find' d t).map fun y => (y.1.source, y.2) := by
  unfold nestAt
  split
  · next c us as _ =>
    have h := hf c
    cases h1 : find c with
    | none => cases h2 : find' c with
      | none => rfl
      | some => rw [h1, h2] at h; cases h
    | some k => cases h2 : find' c with
      | none => rw [h1, h2] at h; cases h
      | some k' =>
        rw [h1, h2] at h
        have h := Option.some.inj h
        have e := source_iff.1 h
        simp only [Option.bind_some, e.nparams, e.names]
        split <;> simp [Nest.source, h]
  · rfl

theorem unnest_find (t : Tree) : ∀ d {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → Same (b.unnest find d t L) (b.unnest find' d t L') := by
  have nest {d : Nat} {t : Tree} {L L' : List Nest} (h : L.map Nest.source = L'.map Nest.source) {y y' : Nest × Nat × List Tree} (e : (y.1.source, y.2) = (y'.1.source, y'.2)) :
      Same (if ((y.1.type y.2.1).lift d 0).apps y.2.2 = t then
          let i := L.findIdx fun K' => K'.type 0 = y.1.type 0
          let L := if i = L.length then L ++ [y.1] else L
          some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + y.2.1)) b.params b.nparams (b.nparams + d)).apps y.2.2, L)
        else none)
        (if ((y'.1.type y'.2.1).lift d 0).apps y'.2.2 = t then
          let i := L'.findIdx fun K' => K'.type 0 = y'.1.type 0
          let L := if i = L'.length then L' ++ [y'.1] else L'
          some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + y'.2.1)) b.params b.nparams (b.nparams + d)).apps y'.2.2, L)
        else none) := by
    obtain ⟨K, s, is⟩ := y
    obtain ⟨K', s', is'⟩ := y'
    simp only [Prod.mk.injEq] at e
    obtain ⟨e, rfl, rfl⟩ := e
    have hl : L.length = L'.length := by simpa using congrArg List.length h
    simp only [Nest.type_source e, findIdx_source (f := fun K => K.type 0) (fun K K' e => Nest.type_source e 0) (K'.type 0) h, hl]
    split
    · split
      · have h' : (L ++ [K]).map Nest.source = (L' ++ [K']).map Nest.source := by simp [h, e]
        rw [sums_source h']; exact same_pair _ h'
      · rw [sums_source h]; exact same_pair _ h
    · rfl
  have split_ {d : Nat} {t : Tree} {L L' : List Nest} (h : L.map Nest.source = L'.map Nest.source) {o o' : Option (Tree × List Nest)} (ho : Same o o') :
      Same (match b.nestAt find d t with
        | some (K, s, is) => if ((K.type s).lift d 0).apps is = t then
            let i := L.findIdx fun K' => K'.type 0 = K.type 0
            let L := if i = L.length then L ++ [K] else L
            some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + s)) b.params b.nparams (b.nparams + d)).apps is, L)
          else none
        | none => o)
        (match b.nestAt find' d t with
        | some (K, s, is) => if ((K.type s).lift d 0).apps is = t then
            let i := L'.findIdx fun K' => K'.type 0 = K.type 0
            let L := if i = L'.length then L' ++ [K] else L'
            some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + s)) b.params b.nparams (b.nparams + d)).apps is, L)
          else none
        | none => o') := by
    have e := nestAt_source hf b d t
    cases h1 : b.nestAt find d t with
    | none => cases h2 : b.nestAt find' d t with
      | none => exact ho
      | some => rw [h1, h2] at e; cases e
    | some y => cases h2 : b.nestAt find' d t with
      | none => rw [h1, h2] at e; cases e
      | some y' => rw [h1, h2] at e; exact nest h (Option.some.inj e)
  induction t with
  | app f a h1 h2 =>
    intro d L L' h
    rw [unnest, unnest]
    refine split_ (d := d) (t := .app f a) h ?_
    by_cases hm : f.isMark b.mark = true
    · simp only [hm, ite_true]; rfl
    · simp only [hm]; exact (h1 d h).bind fun f' M M' e => (h2 d e).map (Tree.app f')
  | lam A t h1 h2 =>
    intro d L L' h
    rw [unnest, unnest]
    refine split_ (d := d) (t := .lam A t) h ?_
    exact (h1 d h).bind fun f' M M' e => (h2 (d + 1) e).map (Tree.lam f')
  | pi A t h1 h2 =>
    intro d L L' h
    rw [unnest, unnest]
    refine split_ (d := d) (t := .pi A t) h ?_
    exact (h1 d h).bind fun f' M M' e => (h2 (d + 1) e).map (Tree.pi f')
  | letE A v t h1 h2 h3 =>
    intro d L L' h
    rw [unnest, unnest]
    refine split_ (d := d) (t := .letE A v t) h ?_
    exact (h1 d h).bind fun f' M M' e => (h2 d e).bind fun v' N N' e => (h3 (d + 1) e).map (Tree.letE f' v')
  | proj S i e h1 =>
    intro d L L' h
    rw [unnest, unnest]
    refine split_ (d := d) (t := .proj S i e) h ?_
    exact (h1 d h).map (Tree.proj S i)
  | atom k a => intro d L L' h; rw [unnest, unnest]; exact split_ (d := d) (t := .atom k a) h (same_pair _ h); all_goals exact nofun
  | bvar i => intro d L L' h; rw [unnest, unnest]; exact split_ (d := d) (t := .bvar i) h (same_pair _ h); all_goals exact nofun
  | sort l => intro d L L' h; rw [unnest, unnest]; exact split_ (d := d) (t := .sort l) h (same_pair _ h); all_goals exact nofun
  | const c us => intro d L L' h; rw [unnest, unnest]; exact split_ (d := d) (t := .const c us) h (same_pair _ h); all_goals exact nofun
  | lit l => intro d L L' h; rw [unnest, unnest]; exact split_ (d := d) (t := .lit l) h (same_pair _ h); all_goals exact nofun

omit hf in
theorem thread_source {α β : Type} {f f' : α → List Nest → Option (β × List Nest)} (h : ∀ a {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → Same (f a L) (f' a L')) :
    ∀ (as : List α) {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → Same (thread f as L) (thread f' as L')
  | [], _, _, e => same_pair _ e
  | a :: as, _, _, e => (h a e).bind fun x _ _ e => (thread_source h as e).map (x :: ·)

theorem unnestFrom_find : ∀ (n i : Nat) {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → Same (b.unnestFrom find n i L) (b.unnestFrom find' n i L')
  | 0, _, _, _, _ => rfl
  | n + 1, i, L, L', e => by
    unfold unnestFrom
    have h : ((b.self :: L)[i]?).map Nest.source = ((b.self :: L')[i]?).map Nest.source := by rw [← List.getElem?_map, ← List.getElem?_map, List.map_cons, List.map_cons, e]
    cases h1 : (b.self :: L)[i]? with
    | none => cases h2 : (b.self :: L')[i]? with
      | none => exact same_pair _ e
      | some => rw [h1, h2] at h; cases h
    | some K => cases h2 : (b.self :: L')[i]? with
      | none => rw [h1, h2] at h; cases h
      | some K' =>
        rw [h1, h2] at h
        have h := Option.some.inj h
        simp only [Nest.ctors_source h]
        exact (thread_source (fun as {_ _} e => thread_source (fun t {_ _} e => unnest_find hf b t 0 e) as e) _ e).bind fun x _ _ e => (unnestFrom_find n (i + 1) e).map (x ++ ·)

/-- The containers of a block are the same in their given part, and its constructors are the same. -/
theorem Unnests.same {L L' : List Nest} {cs cs' : List (List Tree)} (h : b.Unnests find L cs) (h' : b.Unnests find' L' cs') : L.map Nest.source = L'.map Nest.source ∧ cs = cs' := by
  obtain ⟨n, h⟩ := h
  have e := unnestFrom_find hf b n 0 (L := []) (L' := []) rfl
  rw [h] at e
  cases h1 : b.unnestFrom find' n 0 ([]) with
  | none => rw [h1] at e; cases e
  | some x =>
    rw [h1] at e
    simp only [Same, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := Unnests.unique find' b ⟨n, h1⟩ h'
    exact ⟨e.2, e.1⟩

omit hf in
theorem unnestedTypes_find {L L' : List Nest} (h : L.map Nest.source = L'.map Nest.source) : b.unnestedTypes L = b.unnestedTypes L' := by
  have : ∀ {L L' : List Nest}, L.map Nest.source = L'.map Nest.source → (L.flatMap fun K => K.block.types.map fun t => K.rest t.params t.type) = L'.flatMap fun K => K.block.types.map fun t => K.rest t.params t.type := by
    intro L
    induction L with
    | nil => intro L' h; cases L' with
      | nil => rfl
      | cons => cases h
    | cons K L ih => intro L' h; cases L' with
      | nil => cases h
      | cons K' L' =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [List.flatMap_cons, List.flatMap_cons, ih h.2, Nest.types_source h.1]
  unfold unnestedTypes
  rw [List.flatMap_cons, List.flatMap_cons, this h]

omit hf in
theorem nestTypes_find : ∀ {L L' : List Nest}, L.map Nest.source = L'.map Nest.source →
    (L.flatMap fun K => (List.range K.block.types.length).map K.type) = L'.flatMap fun K => (List.range K.block.types.length).map K.type
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | K :: L, K' :: L', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.flatMap_cons, List.flatMap_cons, nestTypes_find h.2, Nest.length_source h.1, show K.type = K'.type from funext (Nest.type_source h.1)]

end

/-! ### The records of the containers are found -/

section
variable {find : Name → Option RawBlock} {b : RawBlock}

def Found (find : Name → Option RawBlock) (L : List Nest) : Prop := ∀ K ∈ L, ∃ c, find c = some K.block

theorem unnest_found (t : Tree) : ∀ {d : Nat} {L : List Nest} {x : Tree × List Nest}, b.unnest find d t L = some x → Found find L → Found find x.2 := by
  have step {d : Nat} {t : Tree} {L : List Nest} {x : Tree × List Nest} {o : Option (Tree × List Nest)} (ho : o = some x → Found find L → Found find x.2)
      (h : (match b.nestAt find d t with
        | some (K, s, is) => if ((K.type s).lift d 0).apps is = t then
            let i := L.findIdx fun K' => K'.type 0 = K.type 0
            let L := if i = L.length then L ++ [K] else L
            some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + s)) b.params b.nparams (b.nparams + d)).apps is, L)
          else none
        | none => o) = some x) (hL : Found find L) : Found find x.2 := by
    cases h1 : b.nestAt find d t with
    | none => rw [h1] at h; exact ho h hL
    | some y =>
      obtain ⟨K, s, is⟩ := y
      rw [h1] at h
      have hK : ∃ c, find c = some K.block := by
        unfold nestAt at h1
        split at h1
        · next c us as _ =>
          obtain ⟨k, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
          split at h3
          · cases h3; exact ⟨c, h2⟩
          · cases h3
        · cases h1
      dsimp only at h
      split at h
      · cases h
        dsimp only
        split
        · exact fun K' hK' => (List.mem_append.1 hK').elim (hL K') fun h => by rw [List.mem_singleton.1 h]; exact hK
        · exact hL
      · cases h
  induction t with
  | app f a h1 h2 =>
    intro d L x h hL
    rw [unnest] at h
    refine step (d := d) (t := .app f a) (fun h hL => ?_) h hL
    split at h
    · cases h
    · obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
      exact h2 (x := z) h5 (h1 h3 hL)
  | lam A t h1 h2 =>
    intro d L x h hL
    rw [unnest] at h
    refine step (d := d) (t := .lam A t) (fun h hL => ?_) h hL
    obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    exact h2 (x := z) h5 (h1 h3 hL)
  | pi A t h1 h2 =>
    intro d L x h hL
    rw [unnest] at h
    refine step (d := d) (t := .pi A t) (fun h hL => ?_) h hL
    obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    exact h2 (x := z) h5 (h1 h3 hL)
  | letE A v t h1 h2 h3 =>
    intro d L x h hL
    rw [unnest] at h
    refine step (d := d) (t := .letE A v t) (fun h hL => ?_) h hL
    obtain ⟨y, h4, h5⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    obtain ⟨w, h8, rfl⟩ := Option.map_eq_some_iff.1 h7
    exact h3 (x := w) h8 (h2 h6 (h1 h4 hL))
  | proj S i e h1 =>
    intro d L x h hL
    rw [unnest] at h
    refine step (d := d) (t := .proj S i e) (fun h hL => ?_) h hL
    obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.1 h
    exact h1 (x := y) h4 hL
  | atom k a => intro d L x h hL; rw [unnest] at h; exact step (d := d) (t := .atom k a) (fun h hL => by cases h; exact hL) h hL; all_goals exact nofun
  | bvar i => intro d L x h hL; rw [unnest] at h; exact step (d := d) (t := .bvar i) (fun h hL => by cases h; exact hL) h hL; all_goals exact nofun
  | sort l => intro d L x h hL; rw [unnest] at h; exact step (d := d) (t := .sort l) (fun h hL => by cases h; exact hL) h hL; all_goals exact nofun
  | const c us => intro d L x h hL; rw [unnest] at h; exact step (d := d) (t := .const c us) (fun h hL => by cases h; exact hL) h hL; all_goals exact nofun
  | lit l => intro d L x h hL; rw [unnest] at h; exact step (d := d) (t := .lit l) (fun h hL => by cases h; exact hL) h hL; all_goals exact nofun

theorem thread_found {α β : Type} {f : α → List Nest → Option (β × List Nest)} (hf : ∀ a {L x}, f a L = some x → Found find L → Found find x.2) :
    ∀ (as : List α) {L : List Nest} {x}, thread f as L = some x → Found find L → Found find x.2
  | [], _, _, h, hL => by cases h; exact hL
  | a :: as, _, _, h, hL => by
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact thread_found hf as (x := z) h3 (hf a h1 hL)

theorem unnestFrom_found : ∀ (n i : Nat) {L : List Nest} {x}, b.unnestFrom find n i L = some x → Found find L → Found find x.2
  | 0, _, _, _, h, _ => by cases h
  | n + 1, i, L, x, h, hL => by
    unfold unnestFrom at h
    split at h
    · cases h; exact hL
    · obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact unnestFrom_found n (i + 1) (x := z) h3 (thread_found (fun as {_ _} => thread_found (fun t {_ _} => unnest_found t) as) _ h1 hL)

theorem Unnests.found {L : List Nest} {cs : List (List Tree)} (h : b.Unnests find L cs) : Found find L := by
  obtain ⟨n, h⟩ := h
  exact unnestFrom_found n 0 h nofun

end

end RawBlock

end Soulgem
