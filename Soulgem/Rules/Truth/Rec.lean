module

public import Soulgem.Rules.Truth.Lfp

/-! Recursion over the least fixed point. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat}

/-- The position of constructor `k` of family `j` among all constructors of the block. -/
def pos : List Family → Nat → Nat → Nat
  | f :: fs, j + 1, k => f.ctors.length + pos fs j k
  | _, _, k => k

theorem flat_get {fs : List Family} {j₀ q j : Nat} {f : Family} {c : Ctor} :
    ((fs.zipIdx j₀).flatMap fun (f, j) => f.ctors.map fun c => (j, f, c))[q]? = some (j₀ + j, f, c) ↔
      fs[j]? = some f ∧ ∃ k, f.ctors[k]? = some c ∧ q = pos fs j k := by
  induction fs generalizing j₀ q j with
  | nil => simp
  | cons g fs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.getElem?_append]
    simp only [List.length_map]
    split
    · rename_i hq
      rw [List.getElem?_map, List.getElem?_eq_getElem hq]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, rfl⟩
        obtain rfl : j = 0 := by omega
        exact ⟨rfl, q, List.getElem?_eq_getElem hq, rfl⟩
      · cases j <;> simp_all [pos] <;> grind [pos]
    · rename_i hq
      cases j with
      | zero =>
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨⟨f', j'⟩, h1, h2⟩ := List.mem_flatMap.1 (List.mem_of_getElem? h)
          grind
        · rintro ⟨h1, k, h2, h3⟩
          cases h1
          have h3 : q = k := h3
          exact absurd (List.getElem?_eq_some_iff.1 h2).1 (by omega)
      | succ j =>
        rw [show j₀ + (j + 1) = j₀ + 1 + j by omega, ih]
        grind [pos]

theorem allCtors_get {B : Block} {q j : Nat} {f : Family} {c : Ctor} :
    B.allCtors[q]? = some (j, f, c) ↔ B.fams[j]? = some f ∧ ∃ k, f.ctors[k]? = some c ∧ q = pos B.fams j k := by
  have := flat_get (fs := B.fams) (j₀ := 0) (q := q) (j := j) (f := f) (c := c)
  rwa [Nat.zero_add] at this

section
variable (I : Itp M) (v : Nat → Nat) (B : Block) (ρ : Nat → M.V) (Cs ms : List M.V)

/-- The induction hypotheses for the fields `fs`, from the value `h p ys` at field `p`, arguments `ys`. -/
noncomputable def ihVals (c : Ctor) (fs : List M.V) (h : Nat → List M.V → M.V) : List M.V :=
  c.recs.map fun (p, γ, _, _) => lamT I v (pushes ρ (fs.take p)) γ (h p)

/-- The graph of the recursor. -/
inductive RecG : Nat → List M.V → M.V → M.V → Prop
  | mk {j k : Nat} {f : Family} {c : Ctor} {fs xs : List M.V} {t m : M.V} (h : Nat → List M.V → M.V) :
      Rule I v B ρ (Ind I v B ρ) j k f c fs xs t → ms[pos B.fams j k]? = some m →
      (∀ p a γ j' is x, c.fields[p]? = some a → a.recur = some (γ, j', is) → fs[p]? = some x →
        ∀ ys, TelSat I v (pushes ρ (fs.take p)) γ ys →
          RecG j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps x ys) (h p ys)) →
      RecG j xs t (aps m (fs ++ ihVals I v ρ c fs h))

/-- Motives and minor premises with the types that the recursor asks for, into the universe `l`. -/
structure Elim (l : Nat) : Prop where
  height : l ≤ M.N
  motive : ∀ j xs t, Ind I v B ρ j xs t → ∃ C, Cs[j]? = some C ∧ aps C (xs ++ [t]) ∈ U l
  minors : ms.length = B.allCtors.length
  minor : ∀ {j k f c fs xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t → ∀ {m C : M.V}, ms[pos B.fams j k]? = some m →
    Cs[j]? = some C → ∀ h : Nat → List M.V → M.V,
    (∀ p a γ j' is x, c.fields[p]? = some a → a.recur = some (γ, j', is) → fs[p]? = some x →
      TelTy I v (pushes ρ (fs.take p)) γ ∧ ∀ ys, TelSat I v (pushes ρ (fs.take p)) γ ys → ∃ C', Cs[j']? = some C' ∧
        Ty (aps C' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys)) ++ [aps x ys])) ∧
        h p ys ∈ aps C' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys)) ++ [aps x ys])) →
    aps m (fs ++ ihVals I v ρ c fs h) ∈ aps C (xs ++ [t])
  det : l = 0 ∨ ∀ {j k k' f f' c c' fs fs' xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t →
    Rule I v B ρ (Ind I v B ρ) j k' f' c' fs' xs t → k = k' ∧ fs = fs'

noncomputable def recFn (j : Nat) (xs : List M.V) (t : M.V) : M.V := Classical.epsilon (RecG I v B ρ ms j xs t)
end

section
variable {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ) {Cs ms : List M.V} {l : Nat}
include h

/-- What a rule instance says about a recursive field. -/
theorem rule_rec {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {p : Nat} {a : Field} {γ : Tele}
    {j' : Nat} {is : List Term} {x : M.V} (ha : c.fields[p]? = some a) (hrec : a.recur = some (γ, j', is))
    (hx : fs[p]? = some x) : TelTy I v (pushes ρ (fs.take p)) γ ∧ lamT I v (pushes ρ (fs.take p)) γ (aps x) = x ∧
      ∀ ys, TelSat I v (pushes ρ (fs.take p)) γ ys → Ind I v B ρ j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps x ys) := by
  have hp := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨_, _, h3⟩ := rec_field h hr.1 hr.2 ha hrec
  obtain ⟨h4, h5, h6⟩ := h3 (good_ind h) (FieldsSat.take hr.3 (Nat.le_of_lt hp)) (.inl rfl)
    (((fieldsSat_iff (Nat.le_refl _)).1 hr.3).2 p a x hp ha hx)
  exact ⟨h4, h5, fun ys hy => (h6 ys hy).2⟩

omit h in
theorem rule_length {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) :
    fs.length = c.fields.length := ((fieldsSat_iff (Nat.le_refl _)).1 hr.3).1

variable (e : Elim I v B ρ Cs ms l)
include e

theorem recG_typed {j xs t r} (hr : RecG I v B ρ ms j xs t r) :
    ∃ C, Cs[j]? = some C ∧ aps C (xs ++ [t]) ∈ U l ∧ r ∈ aps C (xs ++ [t]) := by
  induction hr with
  | mk g hr hm _ ih =>
    obtain ⟨C, hC, h1⟩ := e.motive _ _ _ (ind_intro h hr)
    refine ⟨C, hC, h1, e.minor hr hm hC g fun p a γ j' is x ha hrec hx => ⟨(rule_rec h hr ha hrec hx).1, fun ys hy => ?_⟩⟩
    obtain ⟨C', h2, h3, h4⟩ := ih p a γ j' is x ha hrec hx ys hy
    exact ⟨C', h2, U_Ty e.height h3, h4⟩

theorem recG_exists {j xs t} (ht : Ind I v B ρ j xs t) : ∃ r, RecG I v B ρ ms j xs t r := by
  refine ind_induction h (Q := fun j xs t => ∃ r, RecG I v B ρ ms j xs t r) (fun {j k f c fs xs t} hr ih => ?_) ht
  have hq : pos B.fams j k < ms.length := by
    rw [e.minors]
    exact (List.getElem?_eq_some_iff.1 (allCtors_get.2 ⟨hr.1, k, hr.2, rfl⟩)).1
  let g (p : Nat) (ys : List M.V) : M.V := Classical.epsilon fun r => ∀ a γ j' is x, c.fields[p]? = some a →
    a.recur = some (γ, j', is) → fs[p]? = some x → TelSat I v (pushes ρ (fs.take p)) γ ys →
      RecG I v B ρ ms j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps x ys) r
  refine ⟨_, .mk g hr (List.getElem?_eq_getElem hq) fun p a γ j' is x ha hrec hx ys hy => ?_⟩
  have : ∃ r, ∀ a γ j' is x, c.fields[p]? = some a → a.recur = some (γ, j', is) → fs[p]? = some x →
      TelSat I v (pushes ρ (fs.take p)) γ ys →
      RecG I v B ρ ms j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps x ys) r := by
    obtain ⟨r, hr⟩ := ih p a γ j' is x ha hrec hx ys hy
    refine ⟨r, fun a' γ' j₂ is' x' ha' hrec' hx' _ => ?_⟩
    grind
  exact Classical.epsilon_spec this a γ j' is x ha hrec hx hy

omit h e in
theorem mem_recs {c : Ctor} {p : Nat} {γ : Tele} {j' : Nat} {is : List Term} : (p, γ, j', is) ∈ c.recs ↔
    ∃ a, c.fields[p]? = some a ∧ a.recur = some (γ, j', is) := by
  simp only [Ctor.recs, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff, Prod.mk.injEq]
  grind

omit h e in
theorem ihVals_congr {c : Ctor} {fs : List M.V} {g g' : Nat → List M.V → M.V}
    (hg : ∀ p a γ j' is, c.fields[p]? = some a → a.recur = some (γ, j', is) →
      ∀ ys, TelSat I v (pushes ρ (fs.take p)) γ ys → g p ys = g' p ys) :
    ihVals I v ρ c fs g = ihVals I v ρ c fs g' := by
  refine List.map_congr_left fun ⟨p, γ, j', is⟩ hm => ?_
  obtain ⟨a, ha, hr⟩ := mem_recs.1 hm
  exact lamT_congr fun ys hy => hg p a γ j' is ha hr ys hy

theorem recG_unique {j xs t r r'} (hr : RecG I v B ρ ms j xs t r) (hr' : RecG I v B ρ ms j xs t r') : r = r' := by
  rcases e.det with h0 | hdet
  · obtain ⟨C, h1, h2, h3⟩ := recG_typed h e hr
    obtain ⟨C', h1', _, h3'⟩ := recG_typed h e hr'
    cases h1.symm.trans h1'
    rw [U_zero_sub (h0 ▸ h2) h3, U_zero_sub (h0 ▸ h2) h3']
  · induction hr generalizing r' with
    | mk g hr hm _ ih =>
      cases hr' with
      | mk g' hr' hm' hg' =>
        obtain ⟨rfl, rfl⟩ := hdet hr hr'
        cases hr.1.symm.trans hr'.1
        cases hr.2.symm.trans hr'.2
        grind [ihVals_congr, rule_length]

theorem recFn_spec {j xs t} (ht : Ind I v B ρ j xs t) : RecG I v B ρ ms j xs t (recFn I v B ρ ms j xs t) :=
  Classical.epsilon_spec (recG_exists h e ht)

theorem recFn_mem {j xs t} (ht : Ind I v B ρ j xs t) {C : M.V} (hC : Cs[j]? = some C) :
    recFn I v B ρ ms j xs t ∈ aps C (xs ++ [t]) := by
  grind [recG_typed, recFn_spec]

/-- The computation rule. -/
theorem recFn_eq {j k f c fs xs t} (hr : Rule I v B ρ (Ind I v B ρ) j k f c fs xs t) {m : M.V}
    (hm : ms[pos B.fams j k]? = some m) : recFn I v B ρ ms j xs t = aps m (fs ++ c.recs.map fun (p, γ, j', is) =>
      lamT I v (pushes ρ (fs.take p)) γ fun ys =>
        recFn I v B ρ ms j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps (fs[p]?.getD empty) ys)) := by
  let g (p : Nat) (ys : List M.V) : M.V := match c.fields[p]?.bind (·.recur) with
    | some (_, j', is) => recFn I v B ρ ms j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps (fs[p]?.getD empty) ys)
    | none => empty
  have h1 : RecG I v B ρ ms j xs t (aps m (fs ++ ihVals I v ρ c fs g)) := by
    refine .mk g hr hm fun p a γ j' is x ha hrec hx ys hy => ?_
    have : g p ys = recFn I v B ρ ms j' (is.map (val I v · (pushes (pushes ρ (fs.take p)) ys))) (aps x ys) := by
      simp only [g, ha, Option.bind_some, hrec, hx, Option.getD_some]
    rw [this]
    exact recFn_spec h e ((rule_rec h hr ha hrec hx).2.2 ys hy)
  rw [recG_unique h e (recFn_spec h e (ind_intro h hr)) h1]
  refine congrArg (fun l => aps m (fs ++ l)) (List.map_congr_left fun ⟨p, γ, j', is⟩ hmem => ?_)
  grind [mem_recs]
end
end OwnTheory
