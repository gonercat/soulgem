module

public import Soulgem.Rules.Truth.Tele

/-! Inductive families as least fixed points at one value of the parameters. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

theorem path_top {xs : List M.V} {y : M.V} (hx : ∀ x ∈ xs, Top x) (hy : Top y) : Top (path xs y) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => exact (hx x (.head _)).pair (ih fun x h => hx x (.tail _ h))

theorem closed_path {S : M.V} (h : Raw.Closed S) {xs : List M.V} {y z : M.V} (hx : ∀ x ∈ xs, Top x) (hy : Top y)
    (hp : path xs y ∈ᵣ S) (hz : z ∈ᵣ S) : path xs z ∈ᵣ S := by
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    have hx' := fun x h => hx x (.tail _ h)
    obtain ⟨h1, h2⟩ := h.of_pair (hx x (.head _)) (path_top hx' hy) hp
    exact h.pair _ h1 _ (ih hx' h2)

/-! ### A block at one value of its parameters -/

/-- The values of the fields with the recursive ones replaced by the empty set. -/
noncomputable def void (c : Ctor) (fs : List M.V) : List M.V :=
  fs.mapIdx fun p x => if ((c.fields[p]?).bind (·.recur)).isSome then empty else x

theorem void_take {c : Ctor} {fs : List M.V} {p : Nat} : void c (fs.take p) = (void c fs).take p := by
  refine List.ext_getElem? fun i => ?_
  simp only [void, List.getElem?_mapIdx, List.getElem?_take]
  by_cases h : i < p
  · simp only [h, ite_true]
  · simp only [h, ite_false, Option.map_none]

section
variable (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V)

/-- Values `Fs` for the family variables: functions into the universe of the block. -/
def FamOK (Fs : List M.V) : Prop := Fs.length = B.fams.length ∧ ∀ (j : Nat) (f : Family) (F : M.V),
  B.fams[j]? = some f → Fs[j]? = some F → F ∈ piT I v ρ f.indices fun _ => U (B.level.eval v)

abbrev FieldsSat (Fs : List M.V) (c : Ctor) (p : Nat) (fs : List M.V) : Prop :=
  TelSat I v (ext ρ Fs) ((c.fields.take p).map (·.type)) fs

/-- What the rules for inductive types say about the model, at the parameters `ρ`. -/
structure BlockSem : Prop where
  height : B.level.eval v + 2 ≤ M.N
  idx : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → TelTy I v ρ f.indices
  field : ∀ {j k p : Nat} {f : Family} {c : Ctor} {a : Field}, B.fams[j]? = some f → f.ctors[k]? = some c →
    c.fields[p]? = some a → ∀ {Fs fs : List M.V}, FamOK I v B ρ Fs → FieldsSat I v ρ Fs c p fs →
    val I v a.type (ext (ext ρ Fs) fs) ∈ U (a.level.eval v)
  level : ∀ {j k p : Nat} {f : Family} {c : Ctor} {a : Field}, B.fams[j]? = some f → f.ctors[k]? = some c →
    c.fields[p]? = some a → a.level.eval v ≤ M.N ∧ (B.level.eval v = 0 ∨ a.level.eval v ≤ B.level.eval v)
  fieldNone : ∀ {j k p : Nat} {f : Family} {c : Ctor} {a : Field}, B.fams[j]? = some f → f.ctors[k]? = some c →
    c.fields[p]? = some a → a.recur = none → ∃ A : Term,
    ∀ {Fs fs : List M.V}, FamOK I v B ρ Fs → FieldsSat I v ρ Fs c p fs →
      val I v a.type (ext (ext ρ Fs) fs) = val I v A (ext ρ (void c fs))
  fieldSome : ∀ {j k p : Nat} {f : Family} {c : Ctor} {a : Field} {γ : Tele} {j' : Nat} {is : List Term},
    B.fams[j]? = some f → f.ctors[k]? = some c → c.fields[p]? = some a → a.recur = some (γ, j', is) →
    j' < B.fams.length ∧
    ∀ {Fs fs : List M.V} {F : M.V} {fs' : List M.V}, FamOK I v B ρ Fs → FieldsSat I v ρ Fs c p fs → Fs[j']? = some F →
      fs' = fs ∨ fs' = void c fs → val I v a.type (ext (ext ρ Fs) fs) =
        piT I v (ext ρ fs') γ fun ys => aps F (is.map (val I v · (ext (ext ρ fs') ys)))
  target : ∀ {j k : Nat} {f : Family} {c : Ctor}, B.fams[j]? = some f → f.ctors[k]? = some c →
    ∀ {Fs fs : List M.V}, FamOK I v B ρ Fs → FieldsSat I v ρ Fs c c.fields.length fs →
      TelSat I v ρ f.indices (c.indices.map (val I v · (ext ρ fs)))

/-- `P j xs y`: the `j`-th family has the element `y` at the indices `xs`. -/
abbrev Fam (M : Model.{u}) := Nat → List M.V → M.V → Prop

noncomputable def famVals (P : Fam M) : List M.V :=
  B.fams.mapIdx fun j f => lamT I v ρ f.indices fun xs => coll (P j xs)

def Good (P : Fam M) : Prop := ∀ j f, B.fams[j]? = some f → ∀ xs, TelSat I v ρ f.indices xs →
  coll (P j xs) ∈ U (B.level.eval v) ∧ ∀ y, y ∈ coll (P j xs) ↔ P j xs y

/-- The value of a constructor: a proof if the block is a proposition. -/
noncomputable def ctorVal (k : Nat) (fs : List M.V) : M.V := if B.level.eval v = 0 then empty else data k fs

structure Rule (P : Fam M) (j k : Nat) (f : Family) (c : Ctor) (fs xs : List M.V) (t : M.V) : Prop where
  fam : B.fams[j]? = some f
  ctor : f.ctors[k]? = some c
  fields : FieldsSat I v ρ (famVals I v B ρ P) c c.fields.length fs
  idx : xs = c.indices.map (val I v · (ext ρ fs))
  val : t = ctorVal v B k fs

def Pre (P : Fam M) : Prop := ∀ j k f c fs xs t, Rule I v B ρ P j k f c fs xs t → P j xs t

/-- The least family closed under the constructors. -/
def Ind : Fam M := fun j xs t => ∀ P, Good I v B ρ P → Pre I v B ρ P → P j xs t
end

section
variable {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ)
include h

theorem BlockSem.lvl_le : B.level.eval v ≤ M.N := Nat.le_trans (Nat.le_add_right _ 2) h.height

omit h in
theorem famVals_get {P : Fam M} {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    (famVals I v B ρ P)[j]? = some (lamT I v ρ f.indices fun xs => coll (P j xs)) := by
  simp only [famVals, List.getElem?_mapIdx, hf, Option.map_some]

theorem famOK_famVals {P : Fam M} (hP : Good I v B ρ P) : FamOK I v B ρ (famVals I v B ρ P) := by
  refine ⟨by simp only [famVals, List.length_mapIdx], fun j f F hf hF => ?_⟩
  rw [famVals_get hf] at hF
  cases hF
  exact lamT_mem (h.idx j f hf) (fun _ _ => U_Ty h.height (U_mono h.height (by omega)
    (U_mem_U (k := B.level.eval v) (by have := h.height; omega)))) fun xs hx => (hP j f hf xs hx).1

theorem mem_fam {P : Fam M} (hP : Good I v B ρ P) {j : Nat} {f : Family} (hf : B.fams[j]? = some f)
    {ys : List M.V} {y : M.V} (hy : y ∈ aps (lamT I v ρ f.indices fun xs => coll (P j xs)) ys) :
    TelSat I v ρ f.indices ys ∧ P j ys y := by
  obtain ⟨h1, h2⟩ := mem_aps_lamT (h.idx j f hf) (fun xs hx => U_Ty h.lvl_le (hP j f hf xs hx).1) hy
  exact ⟨h1, ((hP j f hf ys h1).2 y).1 h2⟩

theorem aps_fam {P : Fam M} (hP : Good I v B ρ P) {j : Nat} {f : Family} (hf : B.fams[j]? = some f)
    {ys : List M.V} (hy : TelSat I v ρ f.indices ys) :
    aps (lamT I v ρ f.indices fun xs => coll (P j xs)) ys = coll (P j ys) :=
  aps_lamT (h.idx j f hf) (fun xs hx => (U_Ty h.lvl_le (hP j f hf xs hx).1).1) hy

section
variable {j k p : Nat} {f : Family} {c : Ctor} {a : Field} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
  (ha : c.fields[p]? = some a)
include hf hc ha

theorem field_Ty {Fs fs : List M.V} (hF : FamOK I v B ρ Fs) (hs : FieldsSat I v ρ Fs c p fs) :
    Ty (val I v a.type (ext (ext ρ Fs) fs)) := U_Ty (h.level hf hc ha).1 (h.field hf hc ha hF hs)

/-- The elements of a recursive field are functions into the family. -/
theorem rec_field {γ : Tele} {j' : Nat} {is : List Term} (hr : a.recur = some (γ, j', is)) :
    ∃ f', B.fams[j']? = some f' ∧ ∀ {P : Fam M}, Good I v B ρ P → ∀ {fs : List M.V},
      FieldsSat I v ρ (famVals I v B ρ P) c p fs → ∀ {fs' : List M.V}, fs' = fs ∨ fs' = void c fs → ∀ {x : M.V},
      x ∈ val I v a.type (ext (ext ρ (famVals I v B ρ P)) fs) →
      TelTy I v (ext ρ fs') γ ∧ lamT I v (ext ρ fs') γ (aps x) = x ∧ ∀ ys, TelSat I v (ext ρ fs') γ ys →
        TelSat I v ρ f'.indices (is.map (val I v · (ext (ext ρ fs') ys))) ∧
        P j' (is.map (val I v · (ext (ext ρ fs') ys))) (aps x ys) := by
  obtain ⟨hj, h2⟩ := h.fieldSome hf hc ha hr
  have hf' := List.getElem?_eq_getElem hj
  refine ⟨_, hf', fun {P} hP {fs} hs {fs'} e {x} hx => ?_⟩
  have hF := famOK_famVals h hP
  have ht := field_Ty h hf hc ha hF hs
  rw [h2 hF hs (famVals_get hf') e] at hx ht
  obtain ⟨h3, h4⟩ := piT_inv hx ht
  exact ⟨h3, lamT_eta hx, fun ys hy => mem_fam h hP hf' (aps_mem hx hy)⟩

theorem rec_field_mem {γ : Tele} {j' : Nat} {is : List Term} (hr : a.recur = some (γ, j', is)) {f' : Family}
    (hf' : B.fams[j']? = some f') {P : Fam M} (hP : Good I v B ρ P) {fs : List M.V}
    (hs : FieldsSat I v ρ (famVals I v B ρ P) c p fs) {fs' : List M.V} (he : fs' = fs ∨ fs' = void c fs) (hγ : TelTy I v (ext ρ fs') γ) {g : List M.V → M.V}
    (hg : ∀ ys, TelSat I v (ext ρ fs') γ ys → TelSat I v ρ f'.indices (is.map (val I v · (ext (ext ρ fs') ys))) ∧
        P j' (is.map (val I v · (ext (ext ρ fs') ys))) (g ys)) :
    lamT I v (ext ρ fs') γ g ∈ val I v a.type (ext (ext ρ (famVals I v B ρ P)) fs) := by
  obtain ⟨hj, h2⟩ := h.fieldSome hf hc ha hr
  rw [h2 (famOK_famVals h hP) hs (famVals_get hf') he]
  refine lamT_mem hγ (fun ys hy => ?_) fun ys hy => ?_ <;> rw [aps_fam h hP hf' (hg ys hy).1]
  · exact U_Ty h.lvl_le (hP _ _ hf' _ (hg ys hy).1).1
  · exact ((hP _ _ hf' _ (hg ys hy).1).2 _).2 (hg ys hy).2
end

omit h in
theorem fieldsSat_iff {Fs : List M.V} {c : Ctor} {p : Nat} {fs : List M.V} (hp : p ≤ c.fields.length) :
    FieldsSat I v ρ Fs c p fs ↔ fs.length = p ∧ ∀ i a x, i < p → c.fields[i]? = some a → fs[i]? = some x →
      x ∈ val I v a.type (ext (ext ρ Fs) (fs.take i)) := by
  refine telSat_iff.trans (and_congr (by simp [Nat.min_eq_left hp]) ⟨fun h i a x hi ha hx => ?_, fun h i A x hA hx => ?_⟩)
  · exact h i a.type x (by simp [hi, ha]) hx
  · simp only [List.getElem?_map, List.getElem?_take, Option.map_eq_some_iff] at hA
    obtain ⟨a, ha, rfl⟩ := hA
    split at ha
    · exact h i a x ‹_› ha hx
    · cases ha

omit h in
theorem FieldsSat.take {Fs : List M.V} {c : Ctor} {p q : Nat} {fs : List M.V} (hs : FieldsSat I v ρ Fs c p fs)
    (hq : q ≤ p) : FieldsSat I v ρ Fs c q (fs.take q) := by
  have := TelSat.take hs q
  rwa [← List.map_take, List.take_take, Nat.min_eq_left hq] at this

/-- Fields that satisfy `P` satisfy `Q` when their recursive parts do. -/
theorem fieldsSat_transfer {j k : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f)
    (hc : f.ctors[k]? = some c) {P Q : Fam M} (hP : Good I v B ρ P) (hQ : Good I v B ρ Q) {fs : List M.V}
    (hs : FieldsSat I v ρ (famVals I v B ρ P) c c.fields.length fs)
    (hr : ∀ p a γ j' is x, c.fields[p]? = some a → a.recur = some (γ, j', is) → fs[p]? = some x →
      ∀ ys, TelSat I v (ext ρ (fs.take p)) γ ys → P j' (is.map (val I v · (ext (ext ρ (fs.take p)) ys))) (aps x ys) →
        Q j' (is.map (val I v · (ext (ext ρ (fs.take p)) ys))) (aps x ys)) :
    FieldsSat I v ρ (famVals I v B ρ Q) c c.fields.length fs := by
  suffices ∀ p, p ≤ c.fields.length → FieldsSat I v ρ (famVals I v B ρ Q) c p (fs.take p) by
    have h1 := this _ (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_of_eq ((fieldsSat_iff (Nat.le_refl _)).1 hs).1)] at h1
  obtain ⟨hl, hs'⟩ := (fieldsSat_iff (Nat.le_refl _)).1 hs
  intro p hp
  induction p with
  | zero => exact rfl
  | succ p ih =>
    have ih := ih (by omega)
    refine (fieldsSat_iff hp).2 ⟨by simp only [List.length_take]; omega, fun i a x hi ha hx => ?_⟩
    rw [List.getElem?_take, ite_eq_left hi] at hx
    rw [List.take_take, Nat.min_eq_left (by omega)]
    by_cases hip : i < p
    · have := ((fieldsSat_iff (by omega)).1 ih).2 i a x hip ha (by rw [List.getElem?_take, ite_eq_left hip]; exact hx)
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this
    · obtain rfl : i = p := by omega
      have h1 := hs' i a x hp ha hx
      have hsp := FieldsSat.take hs (Nat.le_of_lt hp)
      match hrec : a.recur with
      | none =>
        obtain ⟨A, h2⟩ := h.fieldNone hf hc ha hrec
        rw [h2 (famOK_famVals h hP) hsp] at h1
        rwa [h2 (famOK_famVals h hQ) ih]
      | some (γ, j', is) =>
        obtain ⟨f', hf', h2⟩ := rec_field h hf hc ha hrec
        obtain ⟨h3, h4, h5⟩ := h2 hP hsp (.inl rfl) h1
        rw [← h4]
        exact rec_field_mem h hf hc ha hrec hf' hQ ih (.inl rfl) h3 fun ys hy =>
          ⟨(h5 ys hy).1, hr i a γ j' is x ha hrec hx ys hy (h5 ys hy).2⟩

theorem Good.sub {P Q : Fam M} (hP : Good I v B ρ P) (hQ : ∀ j xs t, Q j xs t → P j xs t) : Good I v B ρ Q := by
  intro j f hf xs hx
  obtain ⟨h1, h2⟩ := hP j f hf xs hx
  have hs {n : Nat} (hn : n ≤ M.N) (h3 : coll (P j xs) ∈ᵣ M.W n) : Small n (Q j xs) :=
    (Raw.small_El hn h3).sub hn fun y hy => (Raw.mem_El (Raw.W_mono (Nat.le_refl _) hn h3)).1 ((h2 y).2 (hQ _ _ _ hy))
  refine ⟨small_mem_U h.lvl_le ?_ fun y y' hy hy' => (U_Ty h.lvl_le h1).2.2 _ ((h2 y).2 (hQ _ _ _ hy)) _ ((h2 y').2 (hQ _ _ _ hy')),
    fun y => mem_coll (Nat.le_refl _) (hs (Nat.le_refl _) (U_Ty h.lvl_le h1).1)⟩
  have := h.lvl_le
  generalize B.level.eval v = k at h1 this ⊢
  cases k with
  | zero => exact fun y hy => U_zero_sub h1 ((h2 y).2 (hQ _ _ _ hy))
  | succ m =>
    exact hs (by omega) (U_sub_W (n := m) (by omega) (Nat.le_refl _) h1)

/-! ### A set that is closed under the constructors -/

/-- One element everywhere. -/
def Unit (M : Model.{u}) : Fam M := fun _ _ y => y = data 0 []

theorem good_unit {m : Nat} (hm : B.level.eval v = m + 1) : Good I v B ρ (Unit M) := by
  have := h.lvl_le
  have hn : m ≤ M.N := by omega
  have hs : Small m fun y : M.V => y = data 0 [] := Raw.small_one hn (code_mem hn (Raw.data_mem hn fun _ h => by cases h))
  exact fun j f hf xs hx => ⟨hm ▸ small_mem_U (k := m + 1) (by omega) hs fun y y' hy hy' xs => by rw [hy, hy'], fun y => mem_coll hn hs⟩

variable (I v ρ) in
omit h in
/-- The fields with the element of `Unit` at the end of each recursive one. -/
noncomputable def blank (c : Ctor) (fs : List M.V) : List M.V :=
  fs.mapIdx fun p x => match (c.fields[p]?).bind (·.recur) with
    | some (γ, _, _) => lamT I v (ext ρ (void c (fs.take p))) γ fun _ => data 0 []
    | none => x

omit h in
theorem blank_take {c : Ctor} {fs : List M.V} {p : Nat} : blank I v ρ c (fs.take p) = (blank I v ρ c fs).take p := by
  refine List.ext_getElem? fun i => ?_
  simp only [blank, List.getElem?_mapIdx, List.getElem?_take]
  by_cases h : i < p
  · simp only [h, ite_true, List.take_take, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, ite_false, Option.map_none]

omit h in
theorem void_blank {c : Ctor} {fs : List M.V} : void c (blank I v ρ c fs) = void c fs := by
  refine List.ext_getElem? fun i => ?_
  simp only [void, blank, List.getElem?_mapIdx, Option.map_map]
  refine congrFun (congrArg _ (funext fun x => ?_)) _
  simp only [Function.comp]
  match (c.fields[i]?).bind (·.recur) with
  | none => rfl
  | some _ => rfl

theorem blank_sat {m : Nat} (hm : B.level.eval v = m + 1) {j k : Nat} {f : Family} {c : Ctor}
    (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c) {P : Fam M} (hP : Good I v B ρ P) {p : Nat}
    (hp : p ≤ c.fields.length) {fs : List M.V} (hs : FieldsSat I v ρ (famVals I v B ρ P) c p fs) :
    FieldsSat I v ρ (famVals I v B ρ (Unit M)) c p (blank I v ρ c fs) := by
  have h2 := good_unit h hm
  induction p generalizing fs with
  | zero => cases hs; exact rfl
  | succ p ih =>
    obtain ⟨hl, hs'⟩ := (fieldsSat_iff hp).1 hs
    have hsp := FieldsSat.take hs (Nat.le_succ p)
    have ih := ih (by omega) hsp
    refine (fieldsSat_iff hp).2 ⟨by rw [blank, List.length_mapIdx, hl], fun i a x hi ha hx => ?_⟩
    rw [← blank_take]
    by_cases hip : i < p
    · have := ((fieldsSat_iff (by omega)).1 ih).2 i a x hip ha
        (by rw [blank_take, List.getElem?_take, ite_eq_left hip]; exact hx)
      rwa [← blank_take, List.take_take, Nat.min_eq_left (by omega)] at this
    · obtain rfl : i = p := by omega
      simp only [blank, List.getElem?_mapIdx, Option.map_eq_some_iff, ha, Option.bind_some] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have h1 := hs' i a y hi ha hy
      match hrec : a.recur with
      | none =>
        obtain ⟨A, h3⟩ := h.fieldNone hf hc ha hrec
        rw [h3 (famOK_famVals h hP) hsp] at h1
        rw [h3 (famOK_famVals h h2) ih, void_blank]
        exact h1
      | some (γ, j', is) =>
        obtain ⟨f', hf', h3⟩ := rec_field h hf hc ha hrec
        obtain ⟨h4, h5, h6⟩ := h3 hP hsp (.inr rfl) h1
        exact rec_field_mem h hf hc ha hrec hf' h2 ih (.inr void_blank.symm) h4 (g := fun _ => data 0 [])
          fun ys hy => ⟨(h6 ys hy).1, rfl⟩

/-- Elements of elements of field types, with every family replaced by `Unit`. -/
def Data (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (z : M.V) : Prop :=
  ∃ (j k p : Nat) (f : Family) (c : Ctor) (a : Field) (fs : List M.V), B.fams[j]? = some f ∧ f.ctors[k]? = some c ∧ c.fields[p]? = some a ∧
    FieldsSat I v ρ (famVals I v B ρ (Unit M)) c p fs ∧
    ∃ X ∈ val I v a.type (ext (ext ρ (famVals I v B ρ (Unit M))) fs), z ∈ᵣ X

omit h in
theorem small_lookup {n : Nat} (hn : n ≤ M.N) {α : Type} {o : Option α} {C : α → M.V → Prop}
    (hC : ∀ a, o = some a → Small n (C a)) : Small n fun z => ∃ a, o = some a ∧ C a z := by
  match o with
  | none => exact (Raw.small_empty hn).sub hn fun _ ⟨_, h, _⟩ => by cases h
  | some a => exact (hC a rfl).sub hn fun _ ⟨_, h, h'⟩ => by cases h; exact h'

theorem small_data {m : Nat} (hm : B.level.eval v = m + 1) : Small m (Data I v B ρ) := by
  have hN := h.lvl_le
  have hn : m ≤ M.N := by omega
  have hF := famOK_famVals h (good_unit h hm)
  have h1 : Small m fun z => ∃ (j : Nat) (f : Family), B.fams[j]? = some f ∧ ∃ (k : Nat) (c : Ctor), f.ctors[k]? = some c ∧
      ∃ (p : Nat) (a : Field), c.fields[p]? = some a ∧ ∃ fs, FieldsSat I v ρ (famVals I v B ρ (Unit M)) c p fs ∧
        ∃ X ∈ val I v a.type (ext (ext ρ (famVals I v B ρ (Unit M))) fs), z ∈ᵣ X := by
    refine Raw.small_iUnion hn fun j => small_lookup hn fun f hf => Raw.small_iUnion hn fun k => small_lookup hn fun c hc =>
      Raw.small_iUnion hn fun p => small_lookup hn fun a ha => ?_
    have hW {q : Nat} {b : Field} (hb : c.fields[q]? = some b) {fs : List M.V}
        (hs : FieldsSat I v ρ (famVals I v B ρ (Unit M)) c q fs) :
        val I v b.type (ext (ext ρ (famVals I v B ρ (Unit M))) fs) ∈ᵣ M.W m := by
      obtain ⟨h1, h2⟩ := h.level hf hc hb
      exact U_sub_W (by omega) (by omega) (h.field hf hc hb hF hs)
    refine small_tel hn (fun Δ₁ A Δ₂ xs hΔ hx => ?_) fun fs hs => Raw.small_bUnion hn (Raw.small_El hn (hW ha hs)).coll_mem (F := fun X z => z ∈ᵣ X)
      (fun X hX => Raw.mem_W_iff.1 (Raw.mem_trans hn hX (Raw.small_El hn (hW ha hs)).coll_mem)) fun _ h => h
    have h2 : ((c.fields.take p).map (·.type))[Δ₁.length]? = some A := by simp [hΔ]
    simp only [List.getElem?_map, List.getElem?_take, Option.map_eq_some_iff] at h2
    obtain ⟨b, hb, rfl⟩ := h2
    split at hb
    · rename_i hq
      refine hW hb ?_
      have h3 : ((c.fields.take p).map (·.type)).take Δ₁.length = Δ₁ := by simp [hΔ]
      rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hq)] at h3
      show TelSat I v _ _ xs
      rwa [h3]
    · cases hb
  refine h1.sub hn ?_
  rintro z ⟨j, k, p, f, c, a, fs, hf, hc, ha, hs, X, hX, hz⟩
  exact ⟨j, f, hf, k, c, hc, p, a, ha, fs, hs, X, hX, hz⟩

theorem fields_top {j k p : Nat} {f : Family} {c : Ctor} (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    {P : Fam M} (hP : Good I v B ρ P) (hp : p ≤ c.fields.length) {fs : List M.V}
    (hs : FieldsSat I v ρ (famVals I v B ρ P) c p fs) : ∀ x ∈ fs, Top x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨hl, hs'⟩ := (fieldsSat_iff hp).1 hs
  have hi' : i < c.fields.length := by omega
  have h1 := hs' i _ _ (by omega) (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)
  exact .of_mem h1 (field_Ty h hf hc (List.getElem?_eq_getElem hi') (famOK_famVals h hP) (FieldsSat.take hs (by omega))).1

theorem good_top {P : Fam M} (hP : Good I v B ρ P) {j : Nat} {f : Family} (hf : B.fams[j]? = some f)
    {xs : List M.V} (hx : TelSat I v ρ f.indices xs) {y : M.V} (hy : P j xs y) : Top y :=
  have h1 := hP j f hf xs hx
  .of_mem ((h1.2 y).2 hy) (U_Ty h.lvl_le h1.1).1

theorem exists_pre_succ {m : Nat} (hm : B.level.eval v = m + 1) : ∃ P, Good I v B ρ P ∧ Pre I v B ρ P := by
  have hN := h.lvl_le
  have hn : m ≤ M.N := by omega
  obtain ⟨S, hS, hC, hD⟩ := Raw.exists_closed hn (small_data h hm)
  have hp := Raw.small_power hn hS
  have hW {A : M.V} (hA : ∀ z, z ∈ᵣ A → z ∈ᵣ S) : A ∈ᵣ M.W m := Raw.mem_trans hn (hp.mem.2 hA) hp.coll_mem
  have hsmall : Small m fun t : M.V => ∃ A, (∀ z, z ∈ᵣ A → z ∈ᵣ S) ∧ t = code A :=
    Raw.small_bUnion hn hp.coll_mem (F := fun A t => t = code A)
      (fun A hA => Raw.small_one hn (code_mem hn (hW (hp.mem.1 hA)))) fun _ ⟨A, hA, h⟩ => ⟨A, hp.mem.2 hA, h⟩
  have hT {A : M.V} (hA : ∀ z, z ∈ᵣ A → z ∈ᵣ S) : Raw.Top A := Raw.W_mono (Nat.le_refl _) hn (hW hA)
  have hG : Good I v B ρ fun _ _ t => ∃ A, (∀ z, z ∈ᵣ A → z ∈ᵣ S) ∧ t = code A := fun j f hf xs hx =>
    ⟨hm ▸ small_mem_U (k := m + 1) (by omega) hsmall fun y y' ⟨A, hA, e⟩ ⟨A', hA', e'⟩ => e ▸ e' ▸ rel_code (hT hA) (hT hA'),
      fun _ => mem_coll hn hsmall⟩
  refine ⟨_, hG, ?_⟩
  rintro j k f c fs xs t ⟨hf, hc, hs, _, rfl⟩
  have ht := fields_top h hf hc hG (Nat.le_refl _) hs
  rw [ctorVal, ite_eq_right (by omega)]
  refine ⟨_, fun z hz => ?_, rfl⟩
  rcases (Raw.mem_data ht).1 hz with ⟨y, hy, rfl⟩ | ⟨p, x, hx, y, hy, rfl⟩
  · exact hC.pair _ (hC.num 0) _ (hC.trans _ (hC.num k) _ hy)
  · refine hC.pair _ (hC.num _) _ ?_
    obtain ⟨hl, hs'⟩ := (fieldsSat_iff (Nat.le_refl _)).1 hs
    have hp : p < c.fields.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1; omega
    have ha := List.getElem?_eq_getElem hp
    have hsp := FieldsSat.take hs (Nat.le_of_lt hp)
    have h1 := hs' p _ x hp ha hx
    have h2 := good_unit h hm
    have hb := blank_sat h hm hf hc hG (Nat.le_of_lt hp) hsp
    match hrec : c.fields[p].recur with
    | none =>
      obtain ⟨A, h3⟩ := h.fieldNone hf hc ha hrec
      rw [h3 (famOK_famVals h hG) hsp, ← void_blank (I := I) (v := v) (ρ := ρ), ← h3 (famOK_famVals h h2) hb] at h1
      exact hD _ ⟨j, k, p, f, c, _, _, hf, hc, ha, hb, x, h1, hy⟩
    | some (γ, j', is) =>
      obtain ⟨f', hf', h3⟩ := rec_field h hf hc ha hrec
      obtain ⟨h4, h5, h6⟩ := h3 hG hsp (.inr rfl) h1
      have h7 := rec_field_mem h hf hc ha hrec hf' h2 hb (.inr void_blank.symm) h4 (g := fun _ => data 0 [])
        fun ys hy => ⟨(h6 ys hy).1, rfl⟩
      have hu : ∀ x ∈ ([] : List M.V), Top x := fun _ h => by cases h
      have tu : Top (data 0 [] : M.V) := data_top hu
      rw [← h5] at hy
      obtain ⟨ys, hys, w, hw, rfl⟩ := (mem_lamT h4 fun ys hy => good_top h hG hf' (h6 ys hy).1 (h6 ys hy).2).1 hy
      have h9 : path ys (num 0) ∈ᵣ S := hD _ ⟨j, k, p, f, c, _, _, hf, hc, ha, hb, _, h7,
        (mem_lamT h4 fun _ _ => tu).2 ⟨ys, hys, _, (mem_code_raw (Raw.data_top hu)).2 (.inl rfl), rfl⟩⟩
      refine closed_path hC (hys.top h4) (num_top 0) h9 ?_
      obtain ⟨A, hA, e⟩ := (h6 ys hys).2
      rcases (mem_code_raw (hT hA)).1 (e ▸ hw) with rfl | ⟨z, hzA, rfl⟩
      · exact hC.num 0
      · exact hC.single (.of_mem hzA (hT hA)) (hA z hzA)

theorem exists_pre : ∃ P, Good I v B ρ P ∧ Pre I v B ρ P := by
  match hm : B.level.eval v with
  | m + 1 => exact exists_pre_succ h hm
  | 0 =>
    refine ⟨fun _ _ t => t = empty, fun j f hf xs hx => ⟨hm ▸ small_mem_U (k := 0) (Nat.zero_le _) (fun _ h => h)
      fun y y' hy hy' xs => by rw [hy, hy'], fun y => ?_⟩, ?_⟩
    · exact mem_coll (Nat.zero_le _) (Raw.small_one (Nat.zero_le _) (Raw.empty_mem (Nat.zero_le _)))
    · rintro j k f c fs xs t ⟨_, _, _, _, rfl⟩
      rw [ctorVal, ite_eq_left hm]

/-! ### The least fixed point -/

theorem good_ind : Good I v B ρ (Ind I v B ρ) :=
  let ⟨_, h1, h2⟩ := exists_pre h
  Good.sub h h1 fun _ _ _ ht => ht _ h1 h2

/-- Induction, with the elements of the family available in the hypothesis. -/
theorem ind_induction {Q : Fam M}
    (hQ : ∀ {j k f c fs xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t →
      (∀ p a γ j' is x, c.fields[p]? = some a → a.recur = some (γ, j', is) → fs[p]? = some x →
        ∀ ys, TelSat I v (ext ρ (fs.take p)) γ ys → Q j' (is.map (val I v · (ext (ext ρ (fs.take p)) ys))) (aps x ys)) →
      Q j xs t) {j xs t} (ht : Ind I v B ρ j xs t) : Q j xs t := by
  let P : Fam M := fun j xs t => Ind I v B ρ j xs t ∧ Q j xs t
  have hG := good_ind h
  have hP : Good I v B ρ P := Good.sub h hG fun _ _ _ h => h.1
  have up {j k f c fs xs t} (hr : Rule I v B ρ P j k f c fs xs t) : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t :=
    ⟨hr.1, hr.2, fieldsSat_transfer h hr.1 hr.2 hP hG hr.3 fun _ _ _ _ _ _ _ _ _ _ _ h => h.1, hr.4, hr.5⟩
  refine (ht P hP fun j k f c fs xs t hr => ⟨fun P' h1 h2 => ?_, hQ (up hr) ?_⟩).2
  · have hr := up hr
    exact h2 _ _ _ _ _ _ _ ⟨hr.1, hr.2, fieldsSat_transfer h hr.1 hr.2 hG h1 hr.3
      fun _ _ _ _ _ _ _ _ _ _ _ h => h _ h1 h2, hr.4, hr.5⟩
  · intro p a γ j' is x ha hrec hx ys hy
    have hl := ((fieldsSat_iff (Nat.le_refl _)).1 hr.3)
    have hp := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨_, _, h3⟩ := rec_field h hr.1 hr.2 ha hrec
    exact ((h3 hP (FieldsSat.take hr.3 (Nat.le_of_lt hp)) (.inl rfl) (hl.2 p a x hp ha hx)).2.2 ys hy).2.2

theorem ind_intro {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) : Ind I v B ρ j xs t :=
  fun _ h1 h2 => h2 _ _ _ _ _ _ _ ⟨hr.1, hr.2, fieldsSat_transfer h hr.1 hr.2 (good_ind h) h1 hr.3
    fun _ _ _ _ _ _ _ _ _ _ _ h => h _ h1 h2, hr.4, hr.5⟩

theorem ind_elim {j xs t} (ht : Ind I v B ρ j xs t) :
    ∃ k f c fs, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t :=
  ind_induction h (Q := fun j xs t => ∃ k f c fs, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t)
    (fun hr _ => ⟨_, _, _, _, hr⟩) ht

end
end OwnTheory
