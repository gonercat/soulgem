module

public import Soulgem.Checker.Blocks.BlkSays
public import Soulgem.Checker.Blocks.BlkSpine
public import Soulgem.Checker.Blocks.PutOwn

@[expose] public section

namespace Soulgem

open Metalean

namespace Tree

theorem reads_lift {s : Nat} {t : Tree} : ∀ {c i}, t.reads i → (t.lift s c).reads (if i < c then i else i + s) := by
  have under {b : Tree} {c i} (h : (b.lift s (c + 1)).reads (if i + 1 < c + 1 then i + 1 else i + 1 + s)) :
      (b.lift s (c + 1)).reads ((if i < c then i else i + s) + 1) := by
    convert h using 1
    split <;> split <;> omega
  induction t with
  | bvar j =>
    intro c i h
    cases (show j = i from h)
    simp only [lift]; split <;> exact rfl
  | atom | sort | const | lit => exact fun h => h
  | app f a hf ha => exact fun h => h.imp hf ha
  | lam A b hA hb | pi A b hA hb => exact fun h => h.imp hA fun h => under (hb h)
  | letE A v b hA hv hb => exact fun h => h.imp hA (·.imp hv fun h => under (hb h))
  | proj S i e he => exact fun h => he h

theorem apps_append' (f : Tree) (as bs : List Tree) : f.apps (as ++ bs) = (f.apps as).apps bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

end Tree

theorem Cxt.Has.unlift {Φ : Table} {D : Set Name} {Δ Δ' : Cxt} {t : Tree} {s : Nat} (h : Δ'.Has Φ D (t.lift s 0)) (hs : Δ'.length = Δ.length + s) :
    Δ.Has Φ D t :=
  ⟨fun i hi => by have := h.reads _ (Tree.reads_lift (s := s) (c := 0) hi); simp at this; omega,
    by rw [← Tree.lift_atoms s t 0]; exact h.atoms, by rw [← Tree.lift_consts (Φ := Φ) s t 0]; exact h.consts⟩

namespace R.Blk

open Metalean

variable {Φ : Table} {D : Set Name} [Stat (theBlocks Φ)] [Need (theBlocks Φ)] [Tabs (theBlocks Φ)] {ps : List Name} {us : List RawLevel} {I : Nat}
  {T : Nat → Option Tree} {b : Nat → Nat} {q : Nat} {m : Mem} {G : Ghost} {Γ : List Tree} {Δ : Cxt} {r : Nat}

theorem has_of (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hΔ : Δ.trees = Γ) {A v} (h : SortedAt (theBlocks Φ) ps us I Γ A v m G) :
    Δ.Has Φ D A := ⟨fun i hi => by have := h.1.2 i hi; rw [← hΔ] at this; simpa using this, h.1.1, hD _ h.2.2⟩

theorem meets_of (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hΔ : Δ.trees = Γ) {t u v}
    (h : Meets (theBlocks Φ) ps us I Γ t u v m G) : MeetsIn Φ D (theBlocks Φ) ps us Δ t u := by
  refine ⟨?_, ⟨v, ?_⟩, has_of hD hΔ h.1⟩
  · change EqIn _ _ _ Δ.trees _ _; rw [hΔ]; exact h.2 hO
  · change SortIn _ _ _ Δ.trees _ _; rw [hΔ]; exact (h.1.2.1 hO).2

def plains (E : List Tree) : Cxt := E.map (·, .plain)

structure Fit (b : Nat → Nat) (q : Nat) (Γ : List Tree) (r : Nat) (Δ : Cxt) : Prop where
  trees : Δ.trees = Γ
  role : ∀ (i : Nat) x, Δ[i]? = some x → x.2 = roleAt (b (q + 1)) i (b (r + i))
  params : b (q + 1) ≤ Δ.length
  cls : ∀ i < Δ.length, 2 ≤ b (r + i) → ∀ g s, classOf (b (r + i)) = (g + 1, s) → g < b (q + 6) ∧ s < b (b (q + 7) + 16 * g + 3)

theorem Fit.length (h : Fit b q Γ r Δ) : Γ.length = Δ.length := by rw [← h.trees]; simp

theorem Fit.congr (h : Fit b q Γ r Δ) {r' : Nat} (hr : ∀ i < Γ.length, b (r' + i) = b (r + i)) : Fit b q Γ r' Δ where
  trees := h.trees
  role i x hx := by rw [hr i (h.length ▸ (List.getElem?_eq_some_iff.mp hx).1)]; exact h.role i x hx
  params := h.params
  cls i hi := by rw [hr i (h.length ▸ hi)]; exact h.cls i hi

theorem Fit.role_at (h : Fit b q Γ r Δ) {j : Nat} (hj : j < Δ.length) :
    Δ.role j = some (roleAt (b (q + 1)) (Δ.length - 1 - j) (b (r + (Δ.length - 1 - j)))) := by
  have h1 : Δ.length - 1 - j < Δ.length := by omega
  rw [Cxt.role, List.getElem?_reverse hj, List.getElem?_eq_getElem h1]
  exact congrArg some (h.role _ _ (List.getElem?_eq_getElem h1))

theorem Fit.only (h : Fit b q Γ r Δ) {P : RRole → Prop} (hp : P .plain) {c : Nat} (hc : ∀ i x, x < c → P (roleAt (b (q + 1)) i x)) {E : List Tree}
    {t : Tree} (hr : ∀ i, t.reads i → i < Γ.length + E.length) (ho : OnlyAt b Γ.length r c (Γ.length + E.length) t) : (Δ ++ plains E).Only P t := by
  intro i hi
  have hl := hr i hi
  have eL := h.length
  by_cases h1 : i < E.length
  · have h2 : i < (plains E).length := by simpa [plains] using h1
    rw [Cxt.role_append_left h2]
    obtain ⟨ρ, hρ⟩ := Cxt.role_some h2
    obtain ⟨x, hx, rfl⟩ := Cxt.role_mem hρ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, hρ, hp⟩
  · have h2 : (plains E).length = E.length := by simp [plains]
    rw [Cxt.role_append_right (by omega), h2]
    refine ⟨_, h.role_at (by omega), hc _ _ (Nat.lt_of_not_le fun h3 => ho (Δ.length - 1 - (i - E.length)) (by omega) h3 ?_)⟩
    rwa [show Γ.length + E.length - 1 - (Δ.length - 1 - (i - E.length)) = i by omega]

theorem role_plain (np i x : Nat) (h : x < 1) : (roleAt np i x).Plain := by
  cases Nat.lt_one_iff.mp h
  unfold roleAt
  rw [ite_eq_left rfl]
  split <;> trivial

theorem role_fixed (np i x : Nat) (h : x < 2) : (roleAt np i x).Fixed := by
  unfold roleAt
  split
  · split <;> trivial
  · rw [ite_eq_left (by omega)]; trivial

theorem role_type (np i : Nat) {x : Nat} (h : 2 ≤ x) : roleAt np i x = .type (classOf x) := by
  unfold roleAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

def endAt (T : Nat → Option Tree) (b : Nat → Nat) (r f : Nat) : DForm := match b (f + 4) with
  | 0 => .const
  | 1 => .recur (classOf (b (r + b (f + 5)))) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))
  | _ => .recur (b (f + 5) + 1, b (f + 6)) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))

theorem formAt_eq (f : Nat) : formAt T b r f = (List.range (b f)).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) (endAt T b r f) := rfl

theorem form_role (f : Nat) : (formAt T b r f).role = if b f = 0 ∧ b (f + 4) = 0 then .plain else .recursive := by
  rw [formAt_eq]
  cases h : b f with
  | succ n => rw [List.range_succ_eq_map]; simp [DForm.role]
  | zero =>
    simp only [List.range_zero, List.foldr_nil, true_and, endAt]
    split <;> simp_all [DForm.role]

section forms

variable {F : Nat → Nat → Option Tree} {opens : Nat → List Tree → Prop} {place : Nat → Nat → Prop} {w f : Nat} {t : Tree}

theorem form_arity {ar : Nat × Nat → Option Nat} (har : ∀ k, ClassOk b q k → ar k = some (b (typeCell b q k + 1)))
    (h : FormSays (theBlocks Φ) ps us I T b q place w r f Γ t m G) : (formAt T b r f).Arity ar := by
  have h1 : (endAt T b r f).Arity ar := by
    have hk := h.kind
    unfold EndSays at hk
    unfold endAt
    generalize b (f + 4) = kd at hk
    match kd, hk with
    | 0, _ => trivial
    | 1, ⟨_, _, _, h1, _, h2, h3⟩ => exact (har _ h2).trans (by rw [← h3, h1])
    | _ + 2, ⟨⟨_, h1, _, h2, h3⟩, _⟩ => exact (har _ h2).trans (by rw [← h3, h1])
  rw [formAt_eq]
  induction List.range (b f) with
  | nil => exact h1
  | cons j js ih => exact ih

theorem form_holds (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hΔ : Fit b q Γ r Δ)
    (hp : ∀ K g s, place K g → ClassOk b q (g + 1, s) → ∃ C Ds, F g s = some C ∧ (∃ n ls, C = .const n ls) ∧ opens g Ds ∧
      tmAt T (b (b (K + 6) + s)) = C.apps Ds)
    (h : FormSays (theBlocks Φ) ps us I T b q place w r f Γ t m G) :
    (formAt T b r f).Holds Φ D (theBlocks Φ) ps us F opens (Γ.length - w) Δ t := by
  have eL := h.kind
  have hT (j : Nat) : (Δ ++ plains (domsAt T b f j) : Cxt).trees = Γ ++ domsAt T b f j := by
    simp [Cxt.trees, plains, Function.comp_def, ← hΔ.trees]
  suffices ∀ n j, j + n = b f → ((List.range' j n).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) (endAt T b r f)).Holds Φ D (theBlocks Φ) ps us F opens
      (Γ.length - w + j) (Δ ++ plains (domsAt T b f j)) (restAt T b f t j) by
    have := this (b f) 0 (Nat.zero_add _)
    simpa [formAt_eq, List.range_eq_range', domsAt, plains, restAt] using this
  intro n
  induction n with
  | succ n ih =>
    intro j hj
    rw [List.range'_succ, List.foldr_cons]
    obtain ⟨⟨e1, ho⟩, hm, hs⟩ := h.pis j (by omega)
    have hm := meets_of (D := D) hO hD (hT j) hm
    rw [e1] at hm
    have h1 := ih (j + 1) (by omega)
    have e2 : (Δ ++ plains (domsAt T b f (j + 1)) : Cxt) = Δ ++ plains (domsAt T b f j) ++ [(piDom (piAt T b f j), .plain)] := by
      simp [domsAt_succ, plains]
    rw [e2] at h1
    refine ⟨_, hm, hΔ.only trivial (role_plain _) (fun i hi => ?_) (by rw [domsAt_length]; exact ho), h1⟩
    simpa using hs.1.2 i hi
  | zero =>
    intro j hj
    cases (show j = b f from hj)
    rw [List.range'_zero, List.foldr_nil]
    have hm := meets_of (D := D) hO hD (hT (b f)) h.last
    have hl := h.last.1.1.2
    rw [List.length_append] at hl
    have hargs {x : Tree} {is : List Tree} (hu : tmAt T (b (f + 2)) = x.apps is) (ho : ∀ a ∈ is, OnlyAt b Γ.length r 2 (Γ.length + b f) a) :
        ∀ i ∈ is, (Δ ++ plains (domsAt T b f (b f))).Only RRole.Fixed i := fun a ha => by
      have h1 := (hu ▸ hm.has).args a ha
      refine hΔ.only trivial (role_fixed _) (fun i hi => ?_) (by rw [domsAt_length]; exact ho a ha)
      have := h1.reads i hi
      simpa [plains, ← hΔ.length] using this
    have hk := h.kind
    unfold EndSays at hk
    unfold endAt
    generalize b (f + 4) = kd at hk
    match kd, hk with
    | 0, ho => exact ⟨_, hm, hΔ.only trivial (role_plain _) hl (by rw [domsAt_length]; exact ho)⟩
    | 1, ⟨h1, h2, hu, _, ho, _⟩ =>
      refine ⟨hargs hu ho, .inl ⟨Γ.length + b f - 1 - b (f + 5), ?_, hu ▸ hm⟩⟩
      have e3 : (plains (domsAt T b f (b f))).length = b f := by simp [plains, domsAt_length]
      have e4 := hΔ.length
      rw [Cxt.role_append_right (by omega), e3, hΔ.role_at (by omega), show Δ.length - 1 - (Γ.length + b f - 1 - b (f + 5) - b f) = b (f + 5) by omega,
        role_type _ _ h2]
    | _ + 2, ⟨⟨hu, _, ho, hc, _⟩, h1⟩ =>
      obtain ⟨C, Ds, h2, ⟨n, ls, rfl⟩, h3, h4⟩ := hp _ _ _ h1 hc
      refine ⟨hargs hu ho, .inr ⟨_, _, _, Ds, rfl, h2, h3, ?_⟩⟩
      rw [h4, Tree.lift_apps'] at hu
      rw [Tree.apps_append']
      exact hu ▸ hm

end forms

theorem eachCtor_get {α : Type} {F : Nat → Nat → α} {n p s c : Nat} {x : α} (h : ((eachCtor b F n p)[s]?).bind (·[c]?) = some x) :
    s < n ∧ c < b (p + 16 * s + 3) ∧ x = F (b (p + 16 * s + 1)) (b (p + 16 * s + 4) + 16 * c) := by
  obtain ⟨xs, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  simp only [eachCtor, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at h1
  obtain ⟨_, ⟨hs, rfl⟩, rfl⟩ := h1
  simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at h2
  obtain ⟨_, ⟨hc, rfl⟩, rfl⟩ := h2
  exact ⟨hs, hc, rfl⟩

theorem eachCtor_at {α : Type} (F : Nat → Nat → α) {n p s c : Nat} (hs : s < n) (hc : c < b (p + 16 * s + 3)) :
    ((eachCtor b F n p)[s]?).bind (·[c]?) = some (F (b (p + 16 * s + 1)) (b (p + 16 * s + 4) + 16 * c)) := by
  simp [eachCtor, hs, hc]

theorem tele_len (a k : Nat) : (teleAt T b a k).length = k := by simp [teleAt]

section ctor

variable {place : Nat → Nat → Prop} {n s nx u c : Nat}

theorem ctorForms_length (c : Nat) : (ctorForms T b c).length = b c := by simp [ctorForms]

theorem ctorAt_length (nx c : Nat) : (ctorAt T b nx c).fields.length = b c := by simp [ctorAt, tele_len]

theorem ctorForms_get {c i : Nat} (h : i < b c) : (ctorForms T b c)[i]? = some (formAt T b (b (c + 4)) (b (b (c + 2) + i))) := by
  simp [ctorForms, h]

theorem ctor_field {i : Nat} (h : i < b c) : (ctorAt T b nx c).fields[i]? = some (tmAt T (b (b (c + 1) + 2 * i))) := by
  simp [ctorAt, teleAt_get h]

theorem ctor_fit (hΔ : Fit b q Γ r Δ) (h : CtorSays (theBlocks Φ) ps us I T b q place n s nx r u c Γ m G) {i : Nat} (hi : i ≤ b c) :
    Fit b q (Γ ++ (ctorAt T b nx c).fields.take i) (b (c + 4)) (Δ ++ Cxt.fields (ctorAt T b nx c) (ctorForms T b c) i) := by
  have el : (ctorForms T b c).length = (ctorAt T b nx c).fields.length := by rw [ctorForms_length, ctorAt_length]
  have eL := hΔ.length
  have lf : (Cxt.fields (ctorAt T b nx c) (ctorForms T b c) i).length = i := by rw [DCtor.fields_length el, ctorAt_length]; omega
  refine ⟨?_, fun j x hx => ?_, ?_, fun j hj h2 g s' hc => ?_⟩
  · rw [Cxt.trees, List.map_append]
    exact congrArg₂ _ hΔ.trees (DCtor.fields_trees el i)
  · by_cases hj : j < Δ.length
    · rw [List.getElem?_append_left hj] at hx
      rw [h.outer j (by omega)]
      exact hΔ.role j x hx
    · have hj' := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.length_append, lf] at hj'
      have h1 := h.inner (j - Δ.length) (by omega)
      rw [show b (c + 4) + Γ.length + (j - Δ.length) = b (c + 4) + j by omega] at h1
      rw [List.getElem?_append_right (by omega), DCtor.fields_get (by omega) (ctor_field (by omega)) (ctorForms_get (by omega))] at hx
      cases hx
      have h2 := hΔ.params
      rw [h1]
      refine (form_role _).trans ?_
      unfold roleAt
      split
      · rw [ite_eq_left rfl, ite_eq_right (by omega)]
      · rfl
  · rw [List.length_append]; exact Nat.le_add_right_of_le hΔ.params
  · by_cases hj' : j < Δ.length
    · rw [h.outer j (by omega)] at h2 hc
      exact hΔ.cls j hj' h2 g s' hc
    · rw [List.length_append, lf] at hj
      have h1 := h.inner (j - Δ.length) (by omega)
      rw [show b (c + 4) + Γ.length + (j - Δ.length) = b (c + 4) + j by omega] at h1
      rw [h1] at h2
      split at h2 <;> omega

end ctor

abbrev listed (b : Nat → Nat) (q g : Nat) : Nat := b (q + 7) + 16 * g

theorem insts_at {g : Nat} (h : g < b (q + 6)) : (skelAt T b q).insts[g]? = some (instAt T b (listed b q g)) := by simp [skelAt, h]

theorem insts_get' {g : Nat} {J} (h : (skelAt T b q).insts[g]? = some J) : g < b (q + 6) ∧ J = instAt T b (listed b q g) := by
  simp only [skelAt, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at h
  obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := h
  exact ⟨h, rfl⟩

theorem base_length : (skelAt T b q).base.length = b (q + 1) + b (q + 3) := by simp [DSkel.base, DSkel.paramCxt, skelAt, tele_len, ownAt]

theorem ownAt_get {n p s : Nat} (h : s < n) : (ownAt T b n p)[s]? = some (tmAt T (b (p + 16 * s))) := by simp [ownAt, h]

theorem types_trees {g n p : Nat} (h : ∀ s < n, tmAt T (b (p + 16 * s + 6)) = (tmAt T (b (p + 16 * s))).lift s 0) :
    (Cxt.types g (ownAt T b n p)).trees = boundAt T b n p := by
  refine List.ext_getElem? fun s => ?_
  rw [Cxt.trees, List.getElem?_map, Cxt.types_get]
  by_cases hs : s < n
  · simp [ownAt_get hs, boundAt, hs, h s hs]
  · simp [ownAt, boundAt, hs]

theorem types_fit (hΔ : Fit b q Γ r Δ) {g n p r' : Nat} (h : ∀ s < n, tmAt T (b (p + 16 * s + 6)) = (tmAt T (b (p + 16 * s))).lift s 0)
    (ho : ∀ i < Γ.length, b (r' + i) = b (r + i)) (hi : ∀ s < n, b (r' + Γ.length + s) = codeOf g s) (hn : n ≤ 2 ^ 16)
    (hg : ∀ g', g = g' + 1 → g' < b (q + 6) ∧ n ≤ b (listed b q g' + 3)) :
    Fit b q (Γ ++ boundAt T b n p) r' (Δ ++ Cxt.types g (ownAt T b n p)) := by
  have eL := hΔ.length
  have lo : (ownAt T b n p).length = n := by simp [ownAt]
  have two (s : Nat) : 2 ≤ codeOf g s := by unfold codeOf; omega
  refine ⟨?_, fun j x hx => ?_, ?_, fun j hj h2 g' s' hc => ?_⟩
  · rw [Cxt.trees, List.map_append]
    exact congrArg₂ _ hΔ.trees (types_trees h)
  · by_cases hj : j < Δ.length
    · rw [List.getElem?_append_left hj] at hx
      rw [ho j (by omega)]
      exact hΔ.role j x hx
    · have hj' := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.length_append, Cxt.types_length, lo] at hj'
      have h1 := hi (j - Δ.length) (by omega)
      rw [show r' + Γ.length + (j - Δ.length) = r' + j by omega] at h1
      rw [List.getElem?_append_right (by omega), Cxt.types_get, ownAt_get (by omega)] at hx
      cases hx
      rw [h1, role_type _ _ (two _), classOf_code (by omega)]
  · rw [List.length_append]; exact Nat.le_add_right_of_le hΔ.params
  · by_cases hj' : j < Δ.length
    · rw [ho j (by omega)] at h2 hc
      exact hΔ.cls j hj' h2 g' s' hc
    · rw [List.length_append, Cxt.types_length, lo] at hj
      have h1 := hi (j - Δ.length) (by omega)
      rw [show r' + Γ.length + (j - Δ.length) = r' + j by omega] at h1
      rw [h1, classOf_code (by omega)] at hc
      cases hc
      have := hg g' rfl
      exact ⟨this.1, Nat.lt_of_lt_of_le (by omega) this.2⟩

structure Insts (Φ : Table) (D : Set Name) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop where
  former : ∀ g < b (q + 6), ∀ s < b (listed b q g + 3), ∃ C, (skelAt T b q).former Φ g s = some C ∧
    tmAt T (b (b (listed b q g + 6) + s)) = C.apps (instAt T b (listed b q g)).params
  has : ∀ g < b (q + 6), ∀ P ∈ (instAt T b (listed b q g)).params, (skelAt T b q).base.Has Φ D P

section place

variable {group : (n p r u : Nat) → List Tree → Mem → Ghost → Prop} {K g : Nat}

theorem place_former (h : PlaceSays (theBlocks Φ) ps us I T b q group r Γ m G K g) {s : Nat} (hs : s < b (K + 3)) :
    ∃ B t, Φ.decl (instAt T b (listed b q g)).head = some (.block B) ∧ B.types[s]? = some t ∧
      (skelAt T b q).former Φ g s = some (.const t.name (instAt T b (listed b q g)).levels) ∧
      tmAt T (b (b (K + 6) + s)) = (Tree.const t.name (instAt T b (listed b q g)).levels).apps (instAt T b K).params ∧
      b (b (K + 4) + 16 * s + 1) = t.nindices := by
  obtain ⟨B, h1, _, h2, _⟩ := h.record
  obtain ⟨B', h3, _, h4, _⟩ := h.heads
  cases h1.symm.trans h3
  have e1 : (instAt T b K).head = (instAt T b (listed b q g)).head := by simp only [instAt, h.inst.2.1]
  have e2 : (instAt T b K).levels = (instAt T b (listed b q g)).levels := by simp only [instAt, h.inst.2.1]
  have hs' : s < B.types.length := by rw [h2]; simpa [instAt, ownAt] using hs
  have h5 := h4 s _ (List.getElem?_eq_getElem hs')
  rw [e1] at h1
  rw [e2] at h5
  refine ⟨B, _, h1, List.getElem?_eq_getElem hs', ?_, h5⟩
  simp [DSkel.former, insts_at h.inst.1, h1, List.getElem?_eq_getElem hs']

theorem place_has (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hΔ : Δ.trees = Γ)
    (h : PlaceSays (theBlocks Φ) ps us I T b q group r Γ m G K g) : ∀ t ∈ (instAt T b K).params, Δ.Has Φ D t := by
  obtain ⟨_, t, _, _, _, h1, _⟩ := place_former h h.typed.1
  rw [Nat.add_zero] at h1
  refine Cxt.Has.args (f := .const t.name (instAt T b (listed b q g)).levels) ?_
  rw [← h1]
  exact ⟨fun i hi => by have := h.typed.2.1.2 i hi; rw [← hΔ] at this; simpa using this, h.typed.2.1.1, hD _ h.typed.2.2.2⟩

omit [Stat (theBlocks Φ)] [Need (theBlocks Φ)] [Tabs (theBlocks Φ)] in
theorem closer_eq (hL : Insts Φ D T b q) (hΔ : Fit b q Γ r Δ) {i : Nat} (hi : i < Δ.length) :
    (skelAt T b q).closer Φ Δ i = closerAt T b q r Γ.length i := by
  have h0 := hΔ.role_at hi
  have h1 := hΔ.cls (Δ.length - 1 - i) (by omega)
  unfold DSkel.closer closerAt
  rw [h0, hΔ.length, base_length]
  generalize b (r + (Δ.length - 1 - i)) = c at h1 ⊢
  match c, h1 with
  | 0, _ => by_cases h2 : Δ.length - 1 - i < b (q + 1) <;> simp [roleAt, h2]
  | 1, _ => simp [roleAt]
  | c + 2, h1 =>
    rw [role_type _ _ (by omega)]
    match h2 : classOf (c + 2) with
    | (0, s) => simp [h2]
    | (g + 1, s) =>
      obtain ⟨h3, h4⟩ := h1 (by omega) g s h2
      obtain ⟨C, h5, h6⟩ := hL.former g h3 s h4
      simp only [h2, h5, insts_at h3]
      exact h6.symm

theorem place_at (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hL : Insts Φ D T b q)
    (hΔ : Fit b q Γ r Δ) (h : PlaceSays (theBlocks Φ) ps us I T b q group r Γ m G K g) :
    (skelAt T b q).PlaceAt Φ D ps us Δ g (instAt T b (listed b q g)) (instAt T b K).params (instAt T b K).group := by
  have e1 : (instAt T b K).head = (instAt T b (listed b q g)).head := by simp only [instAt, h.inst.2.1]
  have e2 : (instAt T b K).levels = (instAt T b (listed b q g)).levels := by simp only [instAt, h.inst.2.1]
  have hh := place_has hD hΔ.trees h
  have eT : Δ.map Prod.fst = Γ := hΔ.trees
  refine ⟨?_, ?_, hh, ?_, fun A hA => ?_⟩
  · have := h.record
    unfold RecordOk at this
    rwa [e1, e2] at this
  · obtain ⟨_, t, _, _, h1, h2, _⟩ := place_former h h.typed.1
    rw [Nat.add_zero] at h2
    exact ⟨0, _, h1, by rw [← h2, eT]; exact h.typed.2.2.1 hO⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp [instAt, h.inst.2.2.1], fun i h1 h2 => ?_⟩
    have hi : i < b (K + 1) := by simpa [instAt] using h1
    refine ⟨_, ?_, hL.has g h.inst.1 _ (List.get_mem _ _), .inl rfl⟩
    have h3 := h.params i hi
    have h4 := hh (tmAt T (b (b (K + 2) + i))) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [Tree.put_congr (W' := closerAt T b q r Γ.length) fun j hj => closer_eq hL hΔ (h4.reads j (by simpa [instAt] using hj))]
    simpa [instAt] using h3
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    have hs := List.mem_range.mp hs
    obtain ⟨h1, h2, h3⟩ := h.own s hs
    have h4 : Cxt.Has Φ D (Δ ++ plains ((boundAt T b (b (K + 3)) (b (K + 4))).take s)) (tmAt T (b (b (K + 4) + 16 * s + 6))) :=
      has_of hD (by simp [Cxt.trees, plains, Function.comp_def, ← eT]) h3
    have h5 := (h1 ▸ h4).unlift (Δ := Δ) (by simp [plains, boundAt]; omega)
    refine ⟨h5, ?_⟩
    have := hΔ.only (P := RRole.Fixed) (E := []) trivial (role_fixed _) (t := tmAt T (b (b (K + 4) + 16 * s)))
      (fun i hi => by have := h5.reads i hi; rw [hΔ.length]; simpa using this) (by simpa using h2)
    simpa [plains] using this

theorem place_fit (hΔ : Fit b q Γ r Δ) (h : PlaceSays (theBlocks Φ) ps us I T b q group r Γ m G K g) :
    Fit b q (Γ ++ boundAt T b (b (K + 3)) (b (K + 4))) (b (K + 5)) (Δ ++ Cxt.types (g + 1) (instAt T b K).group.own) :=
  types_fit hΔ (fun s hs => (h.own s hs).1) h.outer h.inner h.small.le fun g' e => by cases e; exact ⟨h.inst.1, h.inst.2.2.2.le⟩

end place

theorem group_holds (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (hL : Insts Φ D T b q) :
    ∀ depth {Δ : Cxt} {g n p r u : Nat} {Γ : List Tree} {o : List Tree}, Fit b q Γ r (Δ ++ Cxt.types g o) →
      GroupSays (theBlocks Φ) ps us I T b q depth n p r u Γ m G →
      (skelAt T b q).Holds Φ D ps us depth Δ g ⟨o, eachCtor b (ctorAt T b) n p⟩ (eachCtor b (fun _ => ctorForms T b) n p)
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | depth + 1, Δ, g, n, p, r, u, Γ, o, hΔ, h => by
    intro s c C hC
    obtain ⟨hs, hc, rfl⟩ := eachCtor_get hC
    have h1 := h s hs c hc
    set c' := b (p + 16 * s + 4) + 16 * c with ec
    set nx := b (p + 16 * s + 1) with en
    have hr := hΔ.congr (r' := b (c' + 4)) h1.outer
    have lF : (ctorAt T b nx c').fields.length = b c' := ctorAt_length ..
    refine ⟨ctorForms T b c', eachCtor_at _ hs hc, by rw [ctorForms_length, lF], fun f t ψ ht hψ => ?_, fun t ht => ?_⟩
    · have hf : f < b c' := lF ▸ (List.getElem?_eq_some_iff.mp ht).1
      cases (ctor_field hf).symm.trans ht
      cases (ctorForms_get hf).symm.trans hψ
      have h2 := ctor_fit hΔ h1 hf.le
      refine ⟨?_, ?_⟩
      · have := (h1.tele f _ (teleAt_get hf)).1
        rw [List.map_take] at this
        exact has_of hD h2.trees this
      · have h3 := h1.forms f hf
        have h4 := form_holds (F := (skelAt T b q).former Φ) (opens := fun g' Ds => ∃ J o', (skelAt T b q).insts[g']? = some J ∧
          (skelAt T b q).PlaceAt Φ D ps us (Δ ++ Cxt.types g o) g' J Ds o' ∧
          (skelAt T b q).Holds Φ D ps us depth (Δ ++ Cxt.types g o) (g' + 1) o' (J.forms.map fun Φs => Φs.map fun φ =>
            φ.zipIdx.map fun x => x.1.lift (Δ.length + o.length - (skelAt T b q).base.length) x.2)) hO hD h2 (fun K g' s' hK hs' => ?_) h3
        · convert h4 using 1
          rw [List.length_append, List.length_take, lF]; omega
        · obtain ⟨_, t, _, _, h5, h6, _⟩ := place_former hK (hK.inst.2.2.2 ▸ hs'.2)
          refine ⟨_, _, h5, ⟨_, _, rfl⟩, ⟨_, _, insts_at hK.inst.1, place_at hO hD hL hr hK, ?_⟩, h6⟩
          have h7 := group_holds hO hD hL depth (place_fit hr hK) hK.group
          have h8 := hK.forms
          rw [hΔ.length, List.length_append, Cxt.types_length, ← base_length (T := T)] at h8
          change DSkel.Holds _ _ _ _ _ _ _ _ _ (liftForms _ (instAt T b (b (q + 7) + 16 * g')).forms)
          rw [← h8]
          exact h7
    · have h2 := ctor_fit hΔ h1 (Nat.le_refl _)
      have e1 : (ctorAt T b nx c').fields.take (b c') = (teleAt T b (b (c' + 1)) (b c')).map Prod.fst := List.take_of_length_le lF.le
      rw [lF]
      have h3 : Cxt.Has Φ D (Δ ++ Cxt.types g o ++ Cxt.fields (ctorAt T b nx c') (ctorForms T b c') (b c')) (tmAt T (b (c' + 3))) :=
        has_of hD (by rw [h2.trees, e1]) h1.result
      obtain ⟨h4, _, h5⟩ := h1.target
      have h6 := (h4 ▸ h3).args t ht
      refine ⟨h6, ?_⟩
      have l1 : (Γ ++ (ctorAt T b nx c').fields.take (b c')).length = Γ.length + b c' := by rw [List.length_append, List.length_take, lF, Nat.min_self]
      have := h2.only (P := RRole.Fixed) (E := []) trivial (role_fixed _) (t := t)
        (fun i hi => by have := h6.reads i hi; rw [h2.length]; simpa using this) (by rw [l1]; simpa using h5 t ht)
      simpa [plains] using this

theorem group_arity {ar : Nat × Nat → Option Nat} (har : ∀ k, ClassOk b q k → ar k = some (b (typeCell b q k + 1))) {depth n p r u : Nat}
    (h : GroupSays (theBlocks Φ) ps us I T b q depth n p r u Γ m G) :
    ∀ Φs ∈ eachCtor b (fun _ => ctorForms T b) n p, ∀ φ ∈ Φs, ∀ ψ ∈ φ, ψ.Arity ar := by
  intro Φs h1 φ h2 ψ h3
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h3
  cases depth with
  | zero => exact h.elim
  | succ depth => exact form_arity har ((h s (List.mem_range.mp hs) c (List.mem_range.mp hc)).forms i (List.mem_range.mp hi))

section block

variable (h : BlockSays (theBlocks Φ) ps us I T b q m G)

theorem paramCxt_trees : (skelAt T b q).paramCxt.trees = paramsAt T b q := by simp [DSkel.paramCxt, skelAt, paramsAt, Cxt.trees, Function.comp_def]

include h

theorem param_fit : Fit b q (paramsAt T b q) (b (q + 8)) (skelAt T b q).paramCxt := by
  have l : (skelAt T b q).paramCxt.length = b (q + 1) := by simp [DSkel.paramCxt, skelAt, tele_len]
  refine ⟨paramCxt_trees, fun i x hx => ?_, l.ge, fun i hi h2 => ?_⟩
  · have hi := l ▸ (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    rw [h.outer i hi, roleAt, ite_eq_left rfl, ite_eq_left hi]
  · rw [h.outer i (l ▸ hi)] at h2
    omega

theorem base_fit : Fit b q (baseAt T b q) (b (q + 8)) (skelAt T b q).base := by
  have l : (paramsAt T b q).length = b (q + 1) := by simp [paramsAt, tele_len]
  exact types_fit (param_fit h) (fun s hs => (h.types s hs).2.2.1) (fun _ _ => rfl) (by rw [l]; exact h.inner) h.small.le nofun

theorem block_insts (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) : Insts Φ D T b q where
  former g hg s hs := by
    obtain ⟨_, h1⟩ := h.insts g hg
    obtain ⟨_, t, _, _, h2, h3, _⟩ := place_former h1 hs
    exact ⟨_, h2, h3⟩
  has g hg := by
    obtain ⟨_, h1⟩ := h.insts g hg
    exact place_has hD (base_fit h).trees h1

theorem block_arity (k : Nat × Nat) (hk : ClassOk b q k) : (skelAt T b q).arity Φ k = some (b (typeCell b q k + 1)) := by
  obtain ⟨_ | g, s⟩ := k
  · have hk : s < b (q + 3) := hk
    simp [DSkel.arity, skelAt, hk, tele_len, typeCell]
  · obtain ⟨hg, hs⟩ : g < b (q + 6) ∧ s < b (listed b q g + 3) := hk
    obtain ⟨_, h1⟩ := h.insts g hg
    obtain ⟨B, t, h2, h3, _, _, h4⟩ := place_former h1 hs
    simp only [DSkel.arity, insts_at hg, Option.bind_some, h2, h3, Option.map_some, typeCell, h4]

theorem BlockSays.groups (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) :
    (skelAt T b q).Groups Φ D ps us := by
  have hL := block_insts h hD
  have hB := base_fit h
  refine ⟨fun p A hA => ?_, fun A hA => ?_, fun φs hφ => ?_, ?_, fun g J hJ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hA)
    exact has_of hD (by simp [Cxt.trees, DSkel.paramCxt, skelAt, List.map_take, Function.comp_def]) (h.params p x hx).1
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    have hs := List.mem_range.mp hs
    obtain ⟨_, _, h1, h2⟩ := h.types s hs
    have h4 : Cxt.Has Φ D ((skelAt T b q).paramCxt ++ plains ((boundAt T b (b (q + 3)) (b (q + 4))).take s)) (tmAt T (b (b (q + 4) + 16 * s + 6))) :=
      has_of hD (by rw [← paramCxt_trees]; simp [Cxt.trees, plains, Function.comp_def]) h2
    exact (h1 ▸ h4).unlift (by simp [plains, boundAt]; omega)
  · rcases List.mem_cons.mp hφ with rfl | hφ
    · obtain ⟨_, h1⟩ := h.own
      exact group_arity (block_arity h) h1
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hJ
      obtain ⟨hg', rfl⟩ := insts_get' hg
      obtain ⟨_, h1⟩ := h.insts g hg'
      exact group_arity (block_arity h) h1.group
  · obtain ⟨depth, h1⟩ := h.own
    exact ⟨depth, group_holds hO hD hL depth hB h1⟩
  · obtain ⟨hg, rfl⟩ := insts_get' hJ
    obtain ⟨depth, h1⟩ := h.insts g hg
    obtain ⟨B, t, h2, h3, _, h4, _⟩ := place_former h1 h1.typed.1
    refine ⟨?_, place_at hO hD hL hB h1, ⟨depth, group_holds hO hD hL depth (place_fit hB h1) h1.group⟩, fun B' hB' => ?_⟩
    · have h5 : t.name ∈ (RawDecl.block B).declares (instAt T b (listed b q g)).head := by
        simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨t, List.mem_of_getElem? h3, rfl⟩)
      rw [← Φ.home_of_declares h2 h5]
      refine hD _ h1.typed.2.2.2 ?_
      rw [Nat.add_zero] at h4
      rw [h4, Tree.consts_apps]
      exact .inl rfl
    · obtain ⟨B₁, h6, h7, _, h8⟩ := h1.heads
      cases h6.symm.trans hB'
      exact ⟨h7, h8⟩

theorem block_ctor {s c : Nat} {C} (hC : DGroup.ctor ⟨(skelAt T b q).own, (skelAt T b q).ctors⟩ s c = some C) :
    s < b (q + 3) ∧ c < b (b (q + 4) + 16 * s + 3) ∧
      C = ctorAt T b (b (b (q + 4) + 16 * s + 1)) (b (b (q + 4) + 16 * s + 4) + 16 * c) ∧
      ∃ place, CtorSays (theBlocks Φ) ps us I T b q place (b (q + 3)) s (b (b (q + 4) + 16 * s + 1)) (b (q + 8)) (b (q + 5))
        (b (b (q + 4) + 16 * s + 4) + 16 * c) (baseAt T b q) m G := by
  obtain ⟨hs, hc, rfl⟩ := eachCtor_get hC
  obtain ⟨_ | depth, h1⟩ := h.own
  · exact h1.elim
  · exact ⟨hs, hc, rfl, _, h1 s hs c hc⟩

theorem BlockSays.typing (hO : Owed m G (theBlocks Φ)) (hD : ∀ t, Sees (theBlocks Φ) m G I t → t.consts Φ ⊆ D) (h0 : T noBound = none) :
    (skelAt T b q).Typing Φ D ps us := by
  have hu : b (q + 5) ≠ noBound := fun e => by
    obtain ⟨l, h1, _⟩ := h.level
    rw [e, h0] at h1
    cases h1
  have hI {s : Nat} {ix} (hx : (skelAt T b q).indices[s]? = some ix) : s < b (q + 3) ∧
      ix = teleAt T b (b (b (q + 4) + 16 * s + 2)) (b (b (q + 4) + 16 * s + 1)) := by
    simp only [skelAt, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at hx
    obtain ⟨_, ⟨h1, rfl⟩, rfl⟩ := hx
    exact ⟨h1, rfl⟩
  refine ⟨fun p A l hp => ?_, by simp [skelAt, ownAt, eachCtor], fun s A ix hA hx => ?_, fun s ix i A l hx hi => ?_, fun s c C f t hC hf => ?_,
    fun s c C ix hC hx => ?_, fun s Cs ix he hC hx => ?_⟩
  · have := ((h.params p _ hp).1.2.1 hO).2
    rwa [List.nil_append, List.map_take] at this
  · obtain ⟨hs, rfl⟩ := hI hx
    cases (ownAt_get hs).symm.trans hA
    exact (h.types s hs).2.1
  · obtain ⟨hs, rfl⟩ := hI hx
    have h1 := ((h.types s hs).1 i _ hi).1
    refine ⟨?_, has_of hD ?_ h1⟩
    · have := (h1.2.1 hO).2
      rwa [List.map_take] at this
    · rw [Cxt.trees, List.map_append]
      exact congrArg₂ _ paramCxt_trees (by simp [List.map_take, Function.comp_def])
  · obtain ⟨hs, hc, rfl, _, h1⟩ := block_ctor h hC
    have hf' := ctorAt_length (T := T) (b := b) .. ▸ (List.getElem?_eq_some_iff.mp hf).1
    cases (ctor_field hf').symm.trans hf
    have h2 := h1.tele f _ (teleAt_get hf')
    refine ⟨lvAt T (b (b (b (b (q + 4) + 16 * s + 4) + 16 * c + 1) + 2 * f + 1)), ?_, ?_, ?_⟩
    · have h7 : ((skelAt T b q).levels[s]?).bind (·[c]?) = some (levelsAt T b (b (b (q + 4) + 16 * s + 4) + 16 * c)) :=
        eachCtor_at (fun _ => levelsAt T b) hs hc
      rw [h7]
      simp [levelsAt, teleAt_get hf']
    · exact (h2.2 hO hu).imp id fun h3 ℓ lv ν => h3 lv ν
    · have := (h2.1.2.1 hO).2
      rw [List.map_take] at this
      rw [(base_fit h).trees]
      exact this
  · obtain ⟨hs, hc, rfl, _, h1⟩ := block_ctor h hC
    obtain ⟨_, rfl⟩ := hI hx
    obtain ⟨h2, h3, _⟩ := h1.target
    refine ⟨h3.trans (tele_len ..).symm, ?_⟩
    have h4 := (h1.result.2.1 hO).2
    rw [h1.level hu, h2] at h4
    rw [(base_fit h).trees, ctorAt_length, show (skelAt T b q).own.length = b (q + 3) by simp [skelAt, ownAt]]
    exact h4
  · obtain ⟨hs, rfl⟩ := hI hx
    have h1 : b (b (q + 4) + 16 * s + 5) ≠ 0 := by simpa [skelAt, List.getD_eq_getElem?_getD, hs] using he
    obtain ⟨h2, h3, _, h4, h5⟩ := h.eta s hs h1
    have h6 : Cs = (List.range (b (b (q + 4) + 16 * s + 3))).map fun c =>
        ctorAt T b (b (b (q + 4) + 16 * s + 1)) (b (b (q + 4) + 16 * s + 4) + 16 * c) := by
      have : (eachCtor b (ctorAt T b) (b (q + 3)) (b (q + 4)))[s]? = some Cs := hC
      simp only [eachCtor, List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.some.injEq] at this
      exact this.symm
    subst h6
    refine ⟨by simp [h2], by simp [h3, teleAt], fun c C hc => ?_⟩
    have hc := (List.getElem?_eq_some_iff.mp hc).1
    rw [List.length_map, List.length_range, h2] at hc
    cases Nat.lt_one_iff.mp hc
    constructor
    · intro φ hφ ψ hψ
      obtain ⟨_, _, rfl⟩ := eachCtor_get (F := fun _ => ctorForms T b) hφ
      exact h4 ψ hψ
    · intro l hl ℓ lv ν
      have h7 : ((skelAt T b q).levels[s]?).bind (·[0]?) = some (levelsAt T b (b (b (q + 4) + 16 * s + 4) + 16 * 0)) :=
        eachCtor_at (fun _ => levelsAt T b) hs (by omega)
      rw [h7] at hl
      exact h5 l hl lv ν

end block

end R.Blk

end Soulgem
