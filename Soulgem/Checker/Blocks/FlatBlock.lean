module

public import Soulgem.Checker.Blocks.Flat
public import Soulgem.Theory.Blocks.RecordFacts
public import Soulgem.Theory.Gate.Own

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

theorem flatMap_get {α β : Type} (f : α → List β) : ∀ {l : List α} {g s : Nat} {a : α}, l[g]? = some a → s < (f a).length →
    (l.flatMap f)[((l.take g).map fun a => (f a).length).sum + s]? = (f a)[s]?
  | _ :: _, 0, _, _, h, h' => by
    cases h
    rw [List.flatMap_cons, List.getElem?_append_left (by simpa using h')]
    simp
  | x :: l, g + 1, s, a, h, h' => by
    rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left]
    exact flatMap_get f (l := l) h h'

def DForm.cls : DForm → Option (Nat × Nat)
  | .const => none
  | .pi _ φ => φ.cls
  | .recur k _ => some k

def Table.typeRecord (Φ : Table) (a : Name) : Option RawBlock :=
  match Φ.decl (Φ.home a) with
  | some (.block b) => if a ∈ b.typeNames then some b else none
  | _ => none

namespace RawLevel

variable {ℓ : Nat} (lv : Name → Level ℓ) (ν : Param ℓ → Nat)

def num (l : RawLevel) : Nat := (l.eval lv).eval ν

@[simp] theorem num_zero : num lv ν zero = 0 := rfl
@[simp] theorem num_succ (a) : num lv ν (succ a) = num lv ν a + 1 := by simp [num, eval]
@[simp] theorem num_max (a b) : num lv ν (max a b) = Max.max (num lv ν a) (num lv ν b) := by simp [num, eval]; try rfl
@[simp] theorem num_imax (a b) : num lv ν (imax a b) = Nat.imax (num lv ν a) (num lv ν b) := by simp [num, eval]

theorem num_base (l : RawLevel) : num lv ν l = num lv ν l.base.1 + l.base.2 := by
  induction l with
  | succ a ih => simp only [num_succ, base, ih]; omega
  | _ => rfl

theorem num_positive {l : RawLevel} (h : l.positive) : num lv ν l ≠ 0 := by
  induction l with
  | succ => simp
  | max a b ha hb =>
    simp only [num_max]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have := ha h; omega
    · have := hb h; omega
  | imax a b _ hb => simpa using hb h
  | _ => cases h

theorem num_hasPart {a b : RawLevel} (h : a.hasPart b) : num lv ν b ≤ num lv ν a := by
  cases a <;> simp_all [hasPart]
  rcases h with rfl | rfl <;> omega

theorem num_mkMax (a b : RawLevel) : num lv ν (a.mkMax b) = Max.max (num lv ν a) (num lv ν b) := by
  have ha := num_base lv ν a
  have hb := num_base lv ν b
  unfold mkMax
  split
  · next h => subst h; exact (Nat.max_zero _).symm
  split
  · next h =>
    rcases h with rfl | h
    · exact (Nat.zero_max _).symm
    · exact (Nat.max_eq_right (num_hasPart lv ν h)).symm
  split
  · next h => exact (Nat.max_eq_left (num_hasPart lv ν h)).symm
  split
  · next h =>
    rw [h] at ha
    split
    · exact (Nat.max_eq_left (by omega)).symm
    · exact (Nat.max_eq_right (by omega)).symm
  · simp

theorem num_mkIMax (a b : RawLevel) : num lv ν (a.mkIMax b) = Nat.imax (num lv ν a) (num lv ν b) := by
  have key (x : Nat) (h : x ≤ 1) (y : Nat) : y = Nat.imax x y := by
    unfold Nat.imax; split <;> [assumption; exact (Nat.max_eq_right (by omega)).symm]
  unfold mkIMax
  split
  · next h => rw [num_mkMax, Nat.imax, ite_eq_right (num_positive lv ν h)]; try rfl
  split
  · next h =>
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    · exact key _ (Nat.zero_le _) _
    · exact key _ (Nat.le_refl _) _
    · unfold Nat.imax; split <;> [assumption; exact (Nat.max_self _).symm]
  · simp

theorem stay {ps : List Name} {ls : List RawLevel} {l : RawLevel} (h : ¬ (l.hasParam ∧ ls ≠ [])) : l.subst ps ls = l := by
  induction l with
  | zero => rfl
  | succ a ih => rw [subst, ih h]
  | max a b ha hb | imax a b ha hb =>
    rw [subst, ha fun h' => h ⟨Bool.or_eq_true_iff.mpr (.inl h'.1), h'.2⟩, hb fun h' => h ⟨Bool.or_eq_true_iff.mpr (.inr h'.1), h'.2⟩]
  | param u => rw [subst, Classical.not_not.mp fun h' => h ⟨rfl, h'⟩]; rfl

theorem eval_put (ps : List Name) (ls : List RawLevel) (l : RawLevel) : (l.put ps ls).eval lv = (l.subst ps ls).eval lv := by
  refine Level.ext fun ν => ?_
  show num lv ν _ = num lv ν _
  induction l with
  | zero => rfl
  | succ a ih =>
    unfold put
    split
    · simp [ih, subst]
    · next h => rw [stay h]
  | max a b ha hb =>
    unfold put
    split
    · rw [num_mkMax, ha, hb, subst, num_max]
    · next h => rw [stay h]
  | imax a b ha hb =>
    unfold put
    split
    · rw [num_mkIMax, ha, hb, subst, num_imax]
    · next h => rw [stay h]
  | param u =>
    unfold put
    split
    · rfl
    · next h => rw [stay h]

theorem mkMax_levels {ps : List Name} {a b : RawLevel} (ha : a.levelsIn ps) (hb : b.levelsIn ps) : (a.mkMax b).levelsIn ps := by
  unfold mkMax
  repeat' split
  all_goals first | assumption | simp only [levelsIn, ha, hb, Bool.and_self]

theorem mkIMax_levels {ps : List Name} {a b : RawLevel} (ha : a.levelsIn ps) (hb : b.levelsIn ps) : (a.mkIMax b).levelsIn ps := by
  unfold mkIMax
  repeat' split
  all_goals first | assumption | exact mkMax_levels ha hb | simp only [levelsIn, ha, hb, Bool.and_self]

theorem put_levels {ps qs : List Name} {ls : List RawLevel} (hs : ∀ l : RawLevel, l.levelsIn qs → (l.subst qs ls).levelsIn ps) {l : RawLevel} (h : l.levelsIn qs) :
    (l.put qs ls).levelsIn ps := by
  induction l with
  | zero => have := hs _ h; unfold put; split <;> exact this
  | succ a ih =>
    unfold put
    split
    · exact ih h
    · next h' => exact stay h' ▸ hs _ h
  | max a b ha hb =>
    have h' := Bool.and_eq_true_iff.mp h
    unfold put
    split
    · exact mkMax_levels (ha h'.1) (hb h'.2)
    · next h' => exact stay h' ▸ hs _ h
  | imax a b ha hb =>
    have h' := Bool.and_eq_true_iff.mp h
    unfold put
    split
    · exact mkIMax_levels (ha h'.1) (hb h'.2)
    · next h' => exact stay h' ▸ hs _ h
  | param u =>
    unfold put
    split
    · exact hs _ h
    · next h' => exact stay h' ▸ hs _ h

end RawLevel

theorem Tree.putL_levels {ps qs : List Name} {ls : List RawLevel} (hs : ∀ l : RawLevel, l.levelsIn qs → (l.subst qs ls).levelsIn ps) {t : Tree} (h : t.levelsIn qs) :
    (t.putL qs ls).levelsIn ps := by
  induction t with
  | sort l => exact RawLevel.put_levels hs h
  | const c us =>
    refine List.all_eq_true.mpr fun l hl => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact RawLevel.put_levels hs (List.all_eq_true.mp h u hu)
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    have h := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 =>
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1 h'.1, h2 h'.2⟩, h3 h.2⟩
  | proj _ _ _ ih => exact ih h
  | _ => rfl

theorem Tree.putL_spelt (ps : List Name) (ls : List RawLevel) (t : Tree) : Spelt (t.putL ps ls) (t.instL ps ls) := by
  induction t with
  | sort l => exact .sort fun lv => l.eval_put lv ps ls
  | const c us => exact .const fun lv => by simp [RawLevel.eval_put]
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | letE _ _ _ h1 h2 h3 => exact .letE h1 h2 h3
  | proj _ _ _ h => exact .proj h
  | _ => exact .refl _

theorem Tree.lift_low_up (s d : Nat) (t : Tree) : ∀ c, t.lift (d + s) c = (t.lift d c).lift s (c + d) := by
  induction t with
  | bvar i =>
    intro c
    by_cases h : i < c
    · simp [lift, h, show i < c + d by omega]
    · simp only [lift, h, ite_false, show ¬ i + d < c + d by omega, Nat.add_assoc]
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
      intro c
      have := h2 (c + 1)
      rw [Nat.add_right_comm] at this
      simp only [lift, h1, this]
  | letE _ _ _ h1 h2 h3 =>
      intro c
      have := h3 (c + 1)
      rw [Nat.add_right_comm] at this
      simp only [lift, h1, h2, this]
  | _ => simp_all only [lift, implies_true]

theorem Tree.put_lift_under (Z : Nat → Tree) (s : Nat) (t : Tree) : ∀ c, (t.lift s c).put Z (c + s) = (t.put Z c).lift s c := by
  induction t with
  | atom | sort | const | lit => exact fun _ => rfl
  | bvar i =>
    intro c
    by_cases h : i < c
    · simp [Tree.lift, Tree.put, h, show i < c + s by omega]
    · simp only [Tree.lift, Tree.put, h, ite_false, show ¬ i + s < c + s by omega]
      rw [show i + s - (c + s) = i - c by omega, Tree.lift_low_up, Nat.zero_add]
  | app _ _ h1 h2 => exact fun c => by simp only [Tree.lift, Tree.put, h1, h2]
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
      intro c
      have := h2 (c + 1)
      rw [Nat.add_right_comm] at this
      simp only [Tree.lift, Tree.put, h1, this]
  | letE _ _ _ h1 h2 h3 =>
      intro c
      have := h3 (c + 1)
      rw [Nat.add_right_comm] at this
      simp only [Tree.lift, Tree.put, h1, h2, this]
  | proj _ _ _ h => exact fun c => by simp only [Tree.lift, Tree.put, h]

theorem Tree.put_put (X Z : Nat → Tree) (t : Tree) : ∀ d, (t.put X d).put Z d = t.put (fun i => (X i).put Z 0) d := by
  induction t with
  | atom | sort | const | lit => exact fun _ => rfl
  | bvar i =>
    intro d
    by_cases h : i < d
    · simp [Tree.put, h]
    · simp only [Tree.put, h, ite_false]
      have := Tree.put_lift_under Z d (X (i - d)) 0
      rwa [Nat.zero_add] at this
  | app _ _ h1 h2 => exact fun c => by simp only [Tree.put, h1, h2]
  | lam _ _ h1 h2 | pi _ _ h1 h2 => exact fun c => by simp only [Tree.put, h1, h2]
  | letE _ _ _ h1 h2 h3 => exact fun c => by simp only [Tree.put, h1, h2, h3]
  | proj _ _ _ h => exact fun c => by simp only [Tree.put, h]

namespace DSkel

variable (S F : DSkel) (Φ : Table) (b : RawBlock) (Ms : List Nest)

def nests : List Nest := S.insts.map fun J => ⟨recordOf Φ b J.head, J.levels, J.params.map (·.put (ownPut b.typeNames b.params S.np) 0)⟩

def groups : List Nest := b.self :: S.nests Φ b

def first (g : Nat) : Nat := (((S.groups Φ b).take g).map (·.block.types.length)).sum

def standsFor (p : Nat) : Tree :=
  match (S.classes Φ b)[p]? with
  | some (0, s) => .ownApp (b.typeNames.getD s .anonymous) b.params b.nparams b.nparams
  | some (g + 1, s) => ((Ms[g]?).map (·.type s)).getD (.sort .zero)
  | none => .sort .zero

def flatPut (i : Nat) : Tree := if i < F.own.length then S.standsFor Φ b Ms (F.own.length - 1 - i) else .bvar (i - F.own.length)

def flatClass (i : Nat) : Option (Nat × Nat) := if i < F.own.length then (S.classes Φ b)[F.own.length - 1 - i]? else none

def ctorTrees (p : Nat) : List Tree := (F.ctors.getD p ([])).map (F.ctorTree p)

def flatCtors (Gs : Nat → List Tree) (g : Nat) : List (List Tree) := (List.range (S.record Φ b g).types.length).map fun s => Gs (S.first Φ b g + s)

structure Flat (Gs : Nat → List Tree) : Prop where
  params : F.params = S.params
  level : F.level = S.level
  insts : F.insts = []
  eta : ∀ s, F.eta.getD s false = false
  count : F.own.length = (S.classes Φ b).length
  own : ∀ s < b.types.length, F.own[s]? = S.own[s]?
  indices : ∀ (p : Nat) k, (S.classes Φ b)[p]? = some k → ∃ ix, F.indices[p]? = some ix ∧ ix.length = (S.typeAt Φ b k).nindices
  nctors : ∀ (p : Nat) k, (S.classes Φ b)[p]? = some k → ∃ Cs, F.ctors[p]? = some Cs ∧ Cs.length = (S.ctorsAt Φ b k).length
  types : ∀ (p g s : Nat) J A, (S.classes Φ b)[p]? = some (g + 1, s) → S.insts[g]? = some J → J.group.own[s]? = some A →
    F.own[p]? = some (A.put (ownPut b.typeNames b.params S.np) 0)
  ctors : ∀ (p : Nat) k (c : Nat) q C, (S.classes Φ b)[p]? = some k → (S.ctorsAt Φ b k)[c]? = some q → DGroup.ctor ⟨F.own, F.ctors⟩ p c = some C →
    C.fields.length = q.nfields ∧ (S.formsAt k c).map DForm.cls = (F.formsAt (0, p) c).map fun φ => φ.cls.bind fun x => (S.classes Φ b)[x.2]?
  marked : ∀ (p : Nat) k, (S.classes Φ b)[p]? = some k → (Gs p).length = (F.ctorTrees p).length ∧ ∀ (c : Nat) G G₀, (Gs p)[c]? = some G → (F.ctorTrees p)[c]? = some G₀ →
    G = G₀ ∨ G.unmark b.mark = G₀ ∧ G.FreeFns b.mark
  ownTexts : ∀ (s c : Nat) q G, s < b.types.length → (S.ctorsAt Φ b (0, s))[c]? = some q → (Gs s)[c]? = some G →
    (G.put (S.flatPut F Φ b Ms) 0).unmark b.mark = b.rest q.type
  texts : ∀ (p g s c : Nat) K q G, (S.classes Φ b)[p]? = some (g + 1, s) → Ms[g]? = some K → (S.ctorsAt Φ b (g + 1, s))[c]? = some q →
    (Gs p)[c]? = some G → K.rest q.params q.type = G.put (S.flatPut F Φ b Ms) 0
  scans : ∃ N : Nat → Nat, N 0 = 0 ∧ N (S.insts.length + 1) = S.insts.length ∧ ∀ g ≤ S.insts.length, g ≤ N g ∧
    RawBlock.Run (RawBlock.Run (RawBlock.Scans Φ.typeRecord (S.flatClass F Φ b) 0)) (S.flatCtors Φ b Gs g) (N g) (N (g + 1))
  marks : List.Forall₂ (fun K' K => K'.block = K.block ∧ K'.levels = K.levels ∧ K'.args.map (·.unmark b.mark) = K.args) Ms (S.nests Φ b)
  apart : Ms.Pairwise fun K K' => K.type 0 ≠ K'.type 0
  named : ∀ K ∈ S.nests Φ b, ∃ a ∈ K.args, ∃ n ∈ b.typeNames, n ∈ a.names

variable {S F Φ b}

theorem groups_get {g : Nat} {K : Nest} (h : (S.groups Φ b)[g]? = some K) : K.block = S.record Φ b g ∧ g ≤ S.insts.length := by
  cases g with
  | zero => cases h; exact ⟨rfl, Nat.zero_le _⟩
  | succ g =>
    simp only [groups, List.getElem?_cons_succ, nests, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨J, h1, rfl⟩ := h
    exact ⟨by simp [record, h1], (List.getElem?_eq_some_iff.mp h1).1⟩

theorem groups_some {g : Nat} (h : g ≤ S.insts.length) : ∃ K, (S.groups Φ b)[g]? = some K :=
  ⟨_, List.getElem?_eq_getElem (by simp [groups, nests]; omega)⟩

theorem first_eq (g : Nat) (hg : g ≤ S.insts.length + 1) :
    S.first Φ b g = (((List.range (S.insts.length + 1)).take g).map fun g => ((List.range (S.record Φ b g).types.length).map (g, ·)).length).sum := by
  refine congrArg List.sum (List.ext_getElem? fun i => ?_)
  simp only [List.getElem?_map, List.getElem?_take]
  by_cases hi : i < g
  · obtain ⟨K, hK⟩ := S.groups_some (Φ := Φ) (b := b) (g := i) (by omega)
    rw [ite_eq_left hi, ite_eq_left hi, hK, List.getElem?_range (by omega)]
    simp [(groups_get hK).1]
  · rw [ite_eq_right hi, ite_eq_right hi]; rfl

theorem class_get' {g s : Nat} (hg : g ≤ S.insts.length) (hs : s < (S.record Φ b g).types.length) :
    (S.classes Φ b)[S.first Φ b g + s]? = some (g, s) := by
  rw [first_eq g (by omega), classes, flatMap_get _ (List.getElem?_range (by omega)) (by simpa using hs)]
  simp [hs]

theorem class_pos {p g s : Nat} (h : (S.classes Φ b)[p]? = some (g, s)) : g ≤ S.insts.length ∧ s < (S.record Φ b g).types.length ∧ p = S.first Φ b g + s := by
  obtain ⟨h1, h2⟩ := mem_classes.mp (List.mem_of_getElem? h)
  exact ⟨h1, h2, (nodup_idx classes_nodup h).symm.trans (nodup_idx classes_nodup (class_get' h1 h2))⟩

theorem groups_flat {β : Type} (f : Nest → List β) (hf : ∀ K, (f K).length = K.block.types.length) {p g s : Nat} {K : Nest}
    (h : (S.classes Φ b)[p]? = some (g, s)) (hK : (S.groups Φ b)[g]? = some K) : ((S.groups Φ b).flatMap f)[p]? = (f K)[s]? := by
  obtain ⟨h1, h2, rfl⟩ := class_pos h
  rw [← (groups_get hK).1, ← hf] at h2
  have := flatMap_get f hK h2
  simp only [hf] at this
  exact this

theorem flatCtors_get {Gs : Nat → List Tree} {p g s : Nat} (h : (S.classes Φ b)[p]? = some (g, s)) :
    ((List.range' 0 ((S.nests Φ b).length + 1)).flatMap (S.flatCtors Φ b Gs))[p]? = some (Gs p) := by
  obtain ⟨h1, h2, rfl⟩ := class_pos h
  have e : (List.range' 0 ((S.nests Φ b).length + 1)) = List.range (S.insts.length + 1) := by rw [← List.range_eq_range']; simp [nests]
  have := flatMap_get (S.flatCtors Φ b Gs) (l := List.range (S.insts.length + 1)) (g := g) (s := s) (List.getElem?_range (by omega)) (by simpa [flatCtors] using h2)
  rw [e, first_eq g (by omega)]
  simp only [flatCtors, List.length_map] at this ⊢
  rw [this, first_eq g (by omega)]
  simp [h2]

theorem first_last : S.first Φ b (S.insts.length + 1) = (S.classes Φ b).length := by
  rw [first_eq _ le_rfl, List.take_of_length_le (by simp), classes, List.length_flatMap]

theorem unnested_length : (b.unnestedTypes (S.nests Φ b)).length = (S.classes Φ b).length := by
  rw [← first_last, first, List.take_of_length_le (by simp [groups, nests]), RawBlock.unnestedTypes, List.length_mapIdx, List.length_flatMap]
  simp only [List.length_map]
  rfl

theorem unnested_get {p g s : Nat} {K : Nest} {t : IndType} (h0 : 0 < b.types.length) (h : (S.classes Φ b)[p]? = some (g, s)) (hK : (S.groups Φ b)[g]? = some K)
    (ht : K.block.types[s]? = some t) : (b.unnestedTypes (S.nests Φ b))[p]? =
      some (if p < b.types.length then b.typeNames.getD p .anonymous else b.auxName (p - b.types.length), K.rest t.params t.type) := by
  have h1 := groups_flat (fun K => K.block.types.map fun t => K.rest t.params t.type) (fun K => List.length_map ..) h hK
  simp only [List.getElem?_map, ht, Option.map_some] at h1
  unfold RawBlock.unnestedTypes
  rw [List.getElem?_mapIdx, show ((b.self :: S.nests Φ b).flatMap fun K => K.block.types.map fun t => K.rest t.params t.type)[p]? = _ from h1]
  simp only [Option.map_some, List.getD_eq_getElem?_getD]
  congr 2
  split
  · next hp => rw [List.getElem?_append_left (by simpa [RawBlock.typeNames] using hp)]
  · next hp =>
    rw [List.getElem?_append_right (by simpa [RawBlock.typeNames] using hp), show b.typeNames.length = b.types.length by simp [RawBlock.typeNames],
      List.getElem?_map, List.getElem?_range (by omega)]
    rfl

end DSkel

namespace RawBlock

variable {b : RawBlock}

theorem Free.mono {find find' : Name → Option RawBlock} {κ d t} (hf : ∀ c k, find' c = some k → find c = some k) (h : Free find κ d t) : Free find' κ d t :=
  ⟨h.1, fun c us as k h1 h2 => h.2 c us as k h1 (hf c k h2)⟩

theorem Scans.mono {find find' : Name → Option RawBlock} {κ d t n n'} (hf : ∀ c k, find' c = some k → find c = some k) (h : Scans find κ d t n n') :
    Scans find' κ d t n n' := by
  induction h with
  | bound h => exact .bound h
  | plain h => exact .plain h
  | own h => exact .own h
  | nest h => exact .nest h
  | sort => exact .sort
  | const => exact .const
  | lit => exact .lit
  | app h _ _ h1 h2 => exact .app (h.mono hf) h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | letE _ _ _ h1 h2 h3 => exact .letE h1 h2 h3
  | proj _ h => exact .proj h

theorem Run.mono {α : Type} {R R' : α → Nat → Nat → Prop} (h : ∀ a n n', R a n n' → R' a n n') {as n n'} (h' : Run R as n n') : Run R' as n n' := by
  induction h' with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h _ _ _ h1) ih

end RawBlock

theorem recordAt_typeRecord {pl : Place} {a : Name} {k : RawBlock} (h : Φ.recordAt pl a = some k) : Φ.typeRecord a = some k := by
  unfold Table.recordAt at h
  split at h
  · exact h
  · cases h

theorem recordAt_iff {pl : Place} {a : Name} {k : RawBlock} : Φ.recordAt pl a = some k ↔ (pl (Φ.home a)).isSome ∧ Φ.decl (Φ.home a) = some (.block k) ∧ a ∈ k.typeNames := by
  unfold Table.recordAt
  split
  · next h =>
    split
    · next b hb => rw [hb]; simp only [h, true_and]; split <;> simp_all <;> (rintro rfl; assumption)
    · next hn => exact ⟨nofun, fun h => absurd h.2.1 (hn _)⟩
  · next h => simp [h]

theorem home_type {c a : Name} {b : RawBlock} (hd : Φ.decl c = some (.block b)) (ha : a ∈ b.typeNames) : Φ.home a = c := by
  refine Φ.home_of_declares hd ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht))

theorem homes_recordAt (pl : Place) : RawBlock.Homes (Φ.recordAt pl) := fun {a k} h => by
  obtain ⟨h1, h2, h3⟩ := recordAt_iff.mp h
  exact ⟨h3, fun a' h' => recordAt_iff.mpr (by rw [home_type h2 h']; exact ⟨h1, h2, h'⟩)⟩

theorem typeNames_nodup {c : Name} {b : RawBlock} (hd : Φ.decl c = some (.block b)) : b.typeNames.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp (Φ.names_nodup hd)).1).1

def Table.In (Φ : Table) (c n : Name) : Prop := Φ.home n = c

theorem Tree.putL_nil (ps : List Name) (t : Tree) : t.putL ps ([]) = t := by
  have h (l : RawLevel) : l.put ps ([]) = l := by unfold RawLevel.put; rw [ite_eq_right fun h => h.2 rfl]
  induction t with
  | const c us => rw [putL, (List.map_congr_left fun l _ => h l).trans (List.map_id _)]
  | sort l => rw [putL, h]
  | _ => simp_all only [putL]

theorem self_rest {b : RawBlock} {ps : List Name} {t : Tree} (h : ∀ i, (b.rest t).reads i → i < b.nparams) : b.self.rest ps t = b.rest t := by
  have e : b.self.rest ps t = (b.rest t).put (fun i => b.self.args.reverse.getD i (.sort .zero)) 0 := by
    rw [Nest.rest, show b.self.levels = [] from rfl, Tree.putL_nil]; rfl
  rw [e]
  refine (Tree.put_congr (W' := .bvar) fun i hi => ?_).trans Tree.put_bvar
  have := h _ hi
  simp only [RawBlock.self, ← List.map_reverse, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_reverse (by simp; omega), List.length_range, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1; omega

section
variable {ζ : Sigs} {E : Env ζ} {pl : Place}

theorem Builds.texts (hE : Builds (theBlocks Φ) E pl) {a : Name} {b : RawBlock} (hd : Φ.decl a = some (.block b)) (ha : (pl a).isSome) {m : Const}
    (hm : m ∈ b.members) : m.type.levelsIn m.params ∧ ∀ x ∈ m.type.consts Φ, (pl x).isSome := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨κ, η, -, h, -⟩ := hE.reads hi hd
  obtain ⟨_, _, -, h1, -⟩ := h.typed m hm
  refine ⟨?_, trClosed_declared h1⟩
  unfold trClosed at h1
  split at h1
  · next h => exact h.1
  · cases h1

theorem Builds.params_length (hE : Builds (theBlocks Φ) E pl) {a : Name} {b : RawBlock} (hd : Φ.decl a = some (.block b)) (ha : (pl a).isSome)
    {t : IndType} (ht : t ∈ b.types) : t.params.length = b.params.length ∧ ∀ q ∈ b.ctorsOf t.name, q.params.length = b.params.length := by
  have hr := (hE.recordOK hd ha).ctor t ht
  refine ⟨?_, fun q hq => (hr q hq).2.2.1⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨ζ₀, E₀, pl₀, pre, κ, I, η, h1, -, h3, -⟩ := hE.exact hd hi
  obtain ⟨κ', η', h5, h6, -⟩ := hE.reads hi hd
  cases h5.symm.trans h1
  have key : ∀ (s : Nat) t, b.types[s]? = some t → t.params.length = κ.nlevels := fun s t hs => by
    have := h6.shape.types
    have hs' := (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨_, _, _, -, h7, -⟩ := h3.types ⟨s, by omega⟩ t hs
    unfold readAt at h7
    split at h7
    · next h => exact h.2.2
    · cases h7
  obtain ⟨s, hs⟩ := List.getElem?_of_mem ht
  obtain ⟨t0, h0⟩ : ∃ t0, b.types[0]? = some t0 := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hs).1)⟩
  rw [key s t hs, RawBlock.params, List.head?_eq_getElem?, h0]
  exact (key 0 t0 h0).symm

end

end Soulgem
