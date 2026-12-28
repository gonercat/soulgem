module

public import Soulgem.Checker.Blocks.Delivered

/-! What a run shows over the worlds of a judge, read as judgements on terms below binders. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)

variable {Φ : Table}

/-- The term `t` below the binders `Γ`, each of them a variable numbered by its depth. -/
abbrev val (ps : List Name) (Γ : List Tree) (t : Tree) : Tree := t.within ps (selfLevels ps) (binders ps (selfLevels ps) ([]) Γ)

def Below (ps : List Name) (Γ : List Tree) (t : Tree) : Prop := t.atoms = ∅ ∧ (∀ i, t.reads i → i < Γ.length) ∧ t.levelsIn ps = true

/-- Each judgement of `Y` is one of `Y'`. -/
structure _root_.Soulgem.Judgements.Le (Y Y' : Judgements Φ) : Prop where
  sort : ∀ {ps ls Γ t l}, Y.sort ps ls Γ t l → Y'.sort ps ls Γ t l
  eq : ∀ {ps ls Γ t u}, Y.eq ps ls Γ t u → Y'.eq ps ls Γ t u
  typed : ∀ {ps ls Γ t}, Y.typed ps ls Γ t → Y'.typed ps ls Γ t

/-- Each list of typed binders has its world, and what holds there is a judgement of `Q`. The names `D` of the run are among `D'`. -/
structure Reads (Y : Worlds Φ) (D D' : Set Name) (ps : List Name) (Q : Judgements Φ) where
  Is : World Y.judge → List Tree → Prop
  sub : D ⊆ D'
  start : ∃ w, Is w ([])
  at_ {w Γ} : Is w Γ → Y.At w
  declares {w Γ} : Is w Γ → w.Declares D
  vars {w Γ} : Is w Γ → ∀ x ∈ binders ps (selfLevels ps) ([]) Γ, w.HasType (.atom x.1 x.2) x.2
  push {w Γ A} : Is w Γ → Below ps Γ A → (h : w.IsType (val ps Γ A)) → Is (w.push Γ.length (val ps Γ A) h) (Γ ++ [A])
  sort {w Γ t l} : Is w Γ → Below ps Γ t → l.levelsIn ps = true → w.HasType (val ps Γ t) (.sort (l.subst ps (selfLevels ps))) → Q.sort ps (selfLevels ps) Γ t l
  eq {w Γ t u} : Is w Γ → Below ps Γ t → Below ps Γ u → w.DefEq (val ps Γ t) (val ps Γ u) → Q.eq ps (selfLevels ps) Γ t u
  typed {w Γ t} : Is w Γ → Below ps Γ t → w.IsTyped (val ps Γ t) → Q.typed ps (selfLevels ps) Γ t

def Reads.le {Y : Worlds Φ} {D D' : Set Name} {ps : List Name} {Q Q' : Judgements Φ} (R : Reads Y D D' ps Q) (h : Q.Le Q') : Reads Y D D' ps Q' :=
  { R with sort := fun a b c d => h.sort (R.sort a b c d), eq := fun a b c d => h.eq (R.eq a b c d), typed := fun a b c => h.typed (R.typed a b c) }

section
variable {Y : Worlds Φ} [Y.judge.Lawful] {D D' : Set Name} {ps : List Name} {Q : Judgements Φ} (R : Reads Y D D' ps Q)

theorem has_mono {Δ : Cxt} {t : Tree} (sub : D ⊆ D') (h : Δ.Has Φ D t) : Δ.Has Φ D' t := ⟨h.reads, h.atoms, fun _ hx => sub (h.consts hx)⟩

/-- The binders `Δ` are typed. -/
def Ok (Δ : Cxt) : Prop := Δ.Good Φ D ∧ ∃ w, R.Is w Δ.trees

variable {R} {Δ : Cxt} {t u : Tree} {l : RawLevel}

theorem below_has (ht : Δ.Has Φ D t) (hl : t.levelsIn ps = true) : Below ps Δ.trees t := ⟨ht.atoms, fun i hi => by simpa [Cxt.trees] using ht.reads i hi, hl⟩

theorem sat_val (h : Δ.Good Φ D) {w} (hw : R.Is w Δ.trees) (ht : Δ.Has Φ D t) : w.Sat (val ps Δ.trees t) := by
  have e : val ps Δ.trees t = t.inVars ps (selfLevels ps) id Δ.trees := by rw [val, binders_vars]; rfl
  rw [e]
  refine ⟨fun c hc => R.declares hw c (h.consts ht hc), fun x hx => R.vars hw x ?_⟩
  obtain ⟨ρ, h1, -⟩ := h.has ht x hx
  rw [binders_vars, ← Cxt.locs_fst]
  exact List.mem_map_of_mem h1

theorem Ok.sort_at (h : Ok R Δ) (ht : Δ.Has Φ D t) {w} (hw : R.Is w Δ.trees) (hs : SortIn Y ps (selfLevels ps) Δ.trees t l) :
    w.HasType (val ps Δ.trees t) (.sort (l.subst ps (selfLevels ps))) := hs.2 w (R.at_ hw) (sat_val h.1 hw ht)

theorem Ok.sort (h : Ok R Δ) (ht : Δ.Has Φ D t) (hs : SortIn Y ps (selfLevels ps) Δ.trees t l) : Q.sort ps (selfLevels ps) Δ.trees t l :=
  have ⟨_, hw⟩ := h.2; R.sort hw (below_has ht hs.1.1) hs.1.2 (h.sort_at ht hw hs)

theorem Ok.eq (h : Ok R Δ) (ht : Δ.Has Φ D t) (hu : Δ.Has Φ D u) {l l' : RawLevel} (hs : SortIn Y ps (selfLevels ps) Δ.trees t l)
    (hs' : SortIn Y ps (selfLevels ps) Δ.trees u l') (he : EqIn Y ps (selfLevels ps) Δ.trees t u) : Q.eq ps (selfLevels ps) Δ.trees t u :=
  have ⟨w, hw⟩ := h.2
  R.eq hw (below_has ht hs.1.1) (below_has hu hs'.1.1) (he w (R.at_ hw) ⟨sat_val h.1 hw ht, .inl ⟨_, h.sort_at ht hw hs⟩⟩ ⟨sat_val h.1 hw hu, .inl ⟨_, h.sort_at hu hw hs'⟩⟩)

theorem Ok.typed (h : Ok R Δ) (ht : Δ.Has Φ D t) (hs : TypedIn Y ps (selfLevels ps) Δ.trees t) : Q.typed ps (selfLevels ps) Δ.trees t :=
  have ⟨w, hw⟩ := h.2; R.typed hw (below_has ht hs.1) (hs.2 w (R.at_ hw) (sat_val h.1 hw ht))

theorem Ok.nil : Ok R ([]) := ⟨fun d x hx => by simp at hx, R.start⟩

theorem trees_snoc {x : Tree × RRole} : Cxt.trees (Δ ++ [x]) = Δ.trees ++ [x.1] := by simp [Cxt.trees]

theorem Ok.push (h : Ok R Δ) (ht : Δ.Has Φ D t) (hl : t.levelsIn ps = true) {ρ : RRole} {w} (hw : R.Is w Δ.trees) (hT : w.IsType (val ps Δ.trees t)) : Ok R (Δ ++ [(t, ρ)]) :=
  ⟨h.1.snoc ht, _, by rw [trees_snoc]; exact R.push hw (below_has ht hl) hT⟩

theorem Ok.snoc (h : Ok R Δ) (ht : Δ.Has Φ D t) {ρ : RRole} (hs : SortIn Y ps (selfLevels ps) Δ.trees t l) : Ok R (Δ ++ [(t, ρ)]) :=
  have ⟨_, hw⟩ := h.2; h.push ht hs.1.1 hw (Judge.Lawful.ty_sort (h.sort_at ht hw hs))

theorem Ok.append (h : Ok R Δ) : ∀ {Ε : Cxt}, (∀ (f : Nat) x, Ε[f]? = some x → Cxt.Has Φ D (Δ ++ Ε.take f) x.1 ∧
    ∃ l, SortIn Y ps (selfLevels ps) (Cxt.trees (Δ ++ Ε.take f)) x.1 l) → Ok R (Δ ++ Ε) := fun {Ε} => by
  induction Ε using List.reverseRecOn with
  | nil => intro _; rwa [List.append_nil]
  | append_singleton Ε x ih =>
    intro H
    rw [← List.append_assoc]
    obtain ⟨h1, _, h2⟩ := H Ε.length x (by simp)
    rw [List.take_left' rfl] at h1 h2
    refine (ih fun f y hy => ?_).snoc h1 h2
    have hf := (List.getElem?_eq_some_iff.1 hy).1
    have := H f y (by rw [List.getElem?_append_left hf]; exact hy)
    rwa [List.take_append_of_le_length (Nat.le_of_lt hf)] at this

section
variable {g : Nat} {own : List Tree} (h : Ok R Δ) (h1 : ∀ A ∈ own, Δ.Has Φ D A)
  (h2 : ∀ (s : Nat) A, own[s]? = some A → ∃ l, SortIn Y ps (selfLevels ps) ((Δ ++ (Cxt.types g own).take s).map Prod.fst) (A.lift s 0) l)
include h h1

theorem type_has {s : Nat} {A : Tree} (hA : own[s]? = some A) : Cxt.Has Φ D (Δ ++ (Cxt.types g own).take s) (A.lift s 0) := by
  have := h.1.types (g := g) h1 (Δ.length + s) (A.lift s 0, .type (g, s)) (by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Cxt.types_get, hA]; rfl)
  rwa [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this

include h2

theorem ok_types (n : Nat) : Ok R (Δ ++ (Cxt.types g own).take n) := h.append fun f x hx => by
  rw [List.getElem?_take] at hx
  split at hx
  · next hf =>
    rw [Cxt.types_get] at hx
    obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hf)]
    exact ⟨type_has h h1 hA, h2 f A hA⟩
  · cases hx

theorem Ok.types : Ok R (Δ ++ Cxt.types g own) := by
  have := ok_types h h1 h2 (Cxt.types g own).length
  rwa [List.take_length] at this

theorem types_reads (s : Nat) (A : Tree) (hA : own[s]? = some A) : ∃ l, Q.sort ps (selfLevels ps) ((Δ ++ (Cxt.types g own).take s).map Prod.fst) (A.lift s 0) l :=
  (h2 s A hA).imp fun _ => (ok_types h h1 h2 s).sort (type_has h h1 hA)
end

/-! ### Forms and groups -/

theorem meets_of (h : Ok R Δ) (ht : Δ.Has Φ D t) (H : MeetsIn Y.says D ps (selfLevels ps) Δ t u) : MeetsIn Q D' ps (selfLevels ps) Δ t u :=
  have ⟨_, h1, h2⟩ := H.sort
  ⟨h.eq ht H.has h1 h2 H.eq, ⟨_, h.sort ht h1, h.sort H.has h2⟩, has_mono R.sub H.has⟩

theorem form_sort {F : Nat → Nat → Option Tree} {o : Nat → List Tree → Prop} : ∀ {φ : DForm} {e : Nat}, φ.Holds Y.says D ps (selfLevels ps) F o e Δ t →
    ∃ l, SortIn Y ps (selfLevels ps) Δ.trees t l
  | .const, _, ⟨_, h, _⟩ => have ⟨l, h, _⟩ := h.sort; ⟨l, h⟩
  | .pi _ _, _, ⟨_, h, _⟩ => have ⟨l, h, _⟩ := h.sort; ⟨l, h⟩
  | .recur .., _, ⟨_, h⟩ => h.elim (fun ⟨_, _, h⟩ => have ⟨l, h, _⟩ := h.sort; ⟨l, h⟩) fun ⟨_, _, _, _, _, _, _, h⟩ => have ⟨l, h, _⟩ := h.sort; ⟨l, h⟩

theorem has_pi {A b : Tree} (h : Δ.Has Φ D (.pi A b)) {ρ : RRole} : Δ.Has Φ D A ∧ Cxt.Has Φ D (Δ ++ [(A, ρ)]) b :=
  ⟨⟨fun i hi => h.reads i (.inl hi), (Set.union_empty_iff.1 h.atoms).1, fun c hc => h.consts (.inl hc)⟩,
    ⟨fun i hi => by
      cases i with
      | zero => simp
      | succ i => have := h.reads i (.inr hi); simp; omega, (Set.union_empty_iff.1 h.atoms).2, fun c hc => h.consts (.inr hc)⟩⟩

theorem form_reads {F : Nat → Nat → Option Tree} {o o' : Nat → List Tree → Prop} (ho : ∀ g Ds, o g Ds → o' g Ds) :
    ∀ {φ : DForm} {e : Nat} {Δ : Cxt} {t : Tree}, Ok R Δ → Δ.Has Φ D t → φ.Holds Y.says D ps (selfLevels ps) F o e Δ t → φ.Holds Q D' ps (selfLevels ps) F o' e Δ t
  | .const, _, _, _, h, ht, ⟨u, h1, h2⟩ => ⟨u, meets_of h ht h1, h2⟩
  | .pi A φ, _, Δ, t, h, ht, ⟨b, h1, h2, h3⟩ => by
    have h4 := has_pi h1.has (ρ := .plain)
    refine ⟨b, meets_of h ht h1, h2, form_reads ho ?_ h4.2 h3⟩
    obtain ⟨w, hw⟩ := h.2
    obtain ⟨_, _, h5⟩ := h1.sort
    exact h.push h4.1 (Bool.and_eq_true_iff.1 h5.1.1).1 hw (Judge.Lawful.pi_dom (b := (b.instL ps (selfLevels ps)).close (atomAt (binders ps (selfLevels ps) ([]) Δ.trees)) 1)
      (.inl ⟨_, h.sort_at h1.has hw h5⟩))
  | .recur .., _, _, _, h, ht, ⟨h1, h2⟩ => ⟨h1, h2.imp (fun ⟨j, a, b⟩ => ⟨j, a, meets_of h ht b⟩)
      fun ⟨g, s, C, Ds, a, b, c, d⟩ => ⟨g, s, C, Ds, a, b, ho _ _ c, meets_of h ht d⟩⟩

variable {S : DSkel}

theorem has_apps {f : Tree} {as : List Tree} (hf : Δ.Has Φ D f) (h : ∀ a ∈ as, Δ.Has Φ D a) : Δ.Has Φ D (f.apps as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    refine ih ⟨fun i hi => hi.elim (hf.reads i) (ha.reads i), ?_, fun c hc => hc.elim (@hf.consts c) (@ha.consts c)⟩ fun x hx => h x (List.mem_cons_of_mem _ hx)
    show f.atoms ∪ a.atoms = ∅
    rw [hf.atoms, ha.atoms, Set.empty_union]

theorem placed_types {g : Nat} {J : DInst} {Ds : List Tree} {o : DGroup} (h : Ok R Δ) (H : S.PlaceAt Y.says D ps (selfLevels ps) Δ g J Ds o) :
    Ok R (Δ ++ Cxt.types (g + 1) o.own) := h.types (fun A hA => (H.fixed A hA).1) H.sorts

theorem occurs_reads {g : Nat} {J : DInst} {Ds : List Tree} (h : Ok R Δ)
    (hF : ∀ s C, S.former Φ g s = some C → Δ.Has Φ D C)
    (H : S.OccAt Y.says D ps (selfLevels ps) Δ g J Ds) : S.OccAt Q D' ps (selfLevels ps) Δ g J Ds where
  typed := by
    obtain ⟨s, C, h1, h2⟩ := H.typed
    exact ⟨s, C, h1, h.typed (has_apps (hF s C h1) H.has) h2⟩
  has t ht := has_mono R.sub (H.has t ht)
  params := H.params

theorem former_has (hD : ∀ J ∈ S.insts, J.head ∈ D) {g s : Nat} {C : Tree} (h : S.former Φ g s = some C) : Δ.Has Φ D C := by
  obtain ⟨J, hJ, h1⟩ := Option.bind_eq_some_iff.1 h
  split at h1
  · next b hb =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨fun _ h => h.elim, rfl, fun c hc => ?_⟩
    have h5 : t.name ∈ (RawDecl.block b).declares J.head := by
      simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨t, List.mem_of_getElem? ht, rfl⟩)
    have e : c = Φ.home t.name := hc
    rw [e, Φ.home_of_declares hb h5]
    exact hD J (List.mem_of_getElem? hJ)
  · cases h1

theorem ctor_fields {C : DCtor} {φ : List DForm} {F : Nat → Nat → Option Tree} {o : Nat → List Tree → Prop} (h : Ok R Δ) (hl : φ.length = C.fields.length)
    (H : ∀ (f : Nat) t ψ, C.fields[f]? = some t → φ[f]? = some ψ → Cxt.Has Φ D (Δ ++ Cxt.fields C φ f) t ∧
      ψ.Holds Y.says D ps (selfLevels ps) F o f (Δ ++ Cxt.fields C φ f) t) : Ok R (Δ ++ Cxt.fields C φ C.fields.length) := by
  refine h.append fun f x hx => ?_
  have hf := (List.getElem?_eq_some_iff.1 hx).1
  rw [DCtor.fields_length hl, Nat.min_self] at hf
  have a1 := List.getElem?_eq_getElem hf
  have a2 := List.getElem?_eq_getElem (hl.symm ▸ hf : f < φ.length)
  rw [DCtor.fields_get hf a1 a2] at hx
  cases hx
  rw [DCtor.fields_take (Nat.le_of_lt hf)]
  exact ⟨(H f _ _ a1 a2).1, form_sort (H f _ _ a1 a2).2⟩

theorem ok_take {C : DCtor} {φ : List DForm} (hl : φ.length = C.fields.length) (h : Ok R (Δ ++ Cxt.fields C φ C.fields.length))
    {F : Nat → Nat → Option Tree} {o : Nat → List Tree → Prop} (h0 : Ok R Δ)
    (H : ∀ (f : Nat) t ψ, C.fields[f]? = some t → φ[f]? = some ψ → Cxt.Has Φ D (Δ ++ Cxt.fields C φ f) t ∧
      ψ.Holds Y.says D ps (selfLevels ps) F o f (Δ ++ Cxt.fields C φ f) t) {f : Nat} (hf : f ≤ C.fields.length) : Ok R (Δ ++ Cxt.fields C φ f) := by
  refine h0.append fun k x hx => ?_
  have hk := (List.getElem?_eq_some_iff.1 hx).1
  rw [DCtor.fields_length hl, Nat.min_eq_left hf] at hk
  have hk' := Nat.lt_of_lt_of_le hk hf
  have a1 := List.getElem?_eq_getElem hk'
  have a2 := List.getElem?_eq_getElem (hl.symm ▸ hk' : k < φ.length)
  rw [DCtor.fields_get hk a1 a2] at hx
  cases hx
  rw [DCtor.fields_take (Nat.le_of_lt hk)]
  exact ⟨(H k _ _ a1 a2).1, form_sort (H k _ _ a1 a2).2⟩

theorem holds_reads (hD : ∀ J ∈ S.insts, J.head ∈ D) {Δ : Cxt} {g : Nat} {o : DGroup} {φs} (hΔ : Ok R (Δ ++ Cxt.types g o.own))
    (h : S.Holds Y.says D ps (selfLevels ps) Δ g o φs) : S.Holds Q D' ps (selfLevels ps) Δ g o φs := fun s c C hC => by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h s c C hC
  refine ⟨φ, h1, h2, fun f t ψ ht hψ => ⟨has_mono R.sub (h3 f t ψ ht hψ).1, ?_⟩, fun t ht => (h4 t ht).imp_left (has_mono R.sub)⟩
  exact form_reads (fun g Ds ⟨J, e, p⟩ => ⟨J, e, occurs_reads hΔ (fun _ _ => former_has hD) p⟩)
    (ok_take h2 (ctor_fields hΔ h2 h3) hΔ h3 (Nat.le_of_lt (List.getElem?_eq_some_iff.1 ht).1)) (h3 f t ψ ht hψ).1 (h3 f t ψ ht hψ).2

theorem param_at (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) {i f : Nat} {x : Tree × RRole}
    (hx : (S.paramCxt.take i)[f]? = some x) : Cxt.Has Φ D (([] : Cxt) ++ (S.paramCxt.take i).take f) x.1 ∧
      ∃ l, SortIn Y ps (selfLevels ps) (Cxt.trees (([] : Cxt) ++ (S.paramCxt.take i).take f)) x.1 l := by
  rw [List.getElem?_take] at hx
  split at hx
  · next hf =>
    obtain ⟨⟨A, l⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hx)
    rw [List.nil_append, List.take_take, Nat.min_eq_left (Nat.le_of_lt hf)]
    refine ⟨G.params f A (by rw [List.getElem?_map, hy]; rfl), l, ?_⟩
    rw [Cxt.trees, List.map_take, show List.map Prod.fst S.paramCxt = _ from S.paramCxt_trees]
    exact T.params f A l hy
  · cases hx

theorem ok_take_params (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) (i : Nat) : Ok R (S.paramCxt.take i) := by
  have := (Ok.nil (R := R)).append (Ε := S.paramCxt.take i) fun _ _ => param_at G T
  rwa [List.nil_append] at this

theorem ok_params (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) : Ok R S.paramCxt := by
  have := ok_take_params (R := R) G T S.paramCxt.length
  rwa [List.take_length] at this

theorem ok_base (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) : Ok R S.base := (ok_params G T).types G.types G.sorts

include R in
theorem groups_reads (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) : S.Groups Q D' ps (selfLevels ps) := by
  have hD : ∀ J ∈ S.insts, J.head ∈ D := fun J hJ => have ⟨g, h⟩ := List.mem_iff_getElem?.1 hJ; (G.insts g J h).1
  have h0 : Ok R S.base := ok_base G T
  exact ⟨fun p A hp => has_mono R.sub (G.params p A hp), fun A hA => has_mono R.sub (G.types A hA), types_reads (ok_params (R := R) G T) G.types G.sorts, G.arity,
    holds_reads hD h0 G.own, fun g J hJ =>
    have ⟨h1, h2, h3, h4⟩ := G.insts g J hJ
    ⟨R.sub h1, { occurs_reads h0 (fun _ _ => former_has hD) h2.toOccAt with
      block := h2.block, fixed := fun A hA => (h2.fixed A hA).imp_left (has_mono R.sub), sorts := types_reads h0 (fun A hA => (h2.fixed A hA).1) h2.sorts },
      holds_reads hD (placed_types h0 h2) h3, h4⟩⟩

include R in
theorem typing_reads (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps)) : S.Typing Q D' ps (selfLevels ps) := by
  have hP : Ok R S.paramCxt := ok_params G T
  have h0 : Ok R S.base := ok_base G T
  have eP : S.paramCxt.trees = S.params.map Prod.fst := S.paramCxt_trees
  have ix {s : Nat} {ix : List (Tree × RawLevel)} (hx : S.indices[s]? = some ix) (i : Nat) : Ok R (S.paramCxt ++ (ix.map fun x => (x.1, RRole.plain)).take i) := by
    refine hP.append fun f x hf => ?_
    rw [List.getElem?_take] at hf
    split at hf
    · next hfi =>
      obtain ⟨⟨A, l⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hf)
      have h1 := T.indices s ix f A l hx hy
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hfi)]
      refine ⟨h1.2, l, ?_⟩
      rw [Cxt.trees, List.map_append, List.map_take, List.map_map, show List.map Prod.fst S.paramCxt = _ from eP]
      exact h1.1
    · cases hf
  have fl {s c : Nat} {C : DCtor} (hC : DGroup.ctor ⟨S.own, S.ctors⟩ s c = some C) : ∃ φ : List DForm, φ.length = C.fields.length ∧ (∀ f ≤ C.fields.length, Ok R (S.base ++ Cxt.fields C φ f)) ∧
      (∀ (f : Nat) t, C.fields[f]? = some t → Cxt.Has Φ D (S.base ++ Cxt.fields C φ f) t) ∧
      ∀ t ∈ C.targets, Cxt.Has Φ D (S.base ++ Cxt.fields C φ C.fields.length) t := by
    have h := G.own
    · obtain ⟨φ, -, h2, h3, h4⟩ := h s c C hC
      exact ⟨φ, h2, fun f hf => ok_take h2 (ctor_fields h0 h2 h3) h0 h3 hf, fun f t ht =>
        (h3 f t _ ht (List.getElem?_eq_getElem (h2.symm ▸ (List.getElem?_eq_some_iff.1 ht).1))).1, fun t ht => (h4 t ht).1⟩
  have et {C : DCtor} {φ : List DForm} (hl : φ.length = C.fields.length) (f : Nat) : Cxt.trees (S.base ++ Cxt.fields C φ f) = S.base.trees ++ C.fields.take f := by
    rw [Cxt.trees, List.map_append]
    refine congrArg (S.base.trees ++ ·) ?_
    rw [Cxt.fields, List.map_take, List.map_map]
    refine congrArg (List.take f) (List.ext_getElem? fun i => ?_)
    rw [List.getElem?_map]
    by_cases hi : i < C.fields.length
    · simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem, hi, hl]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
  refine ⟨fun p A l hp => ?_, T.lengths, T.own, fun s ix' i A l hx hi => ?_, fun s c C f t hC hf => ?_, fun s c C ix' hC hx => ?_, T.eta⟩
  · have h1 : Ok R (S.paramCxt.take p) := ok_take_params G T p
    have e : Cxt.trees (S.paramCxt.take p) = (S.params.map Prod.fst).take p := by rw [Cxt.trees, List.map_take]; exact congrArg _ eP
    have h2 := T.params p A l hp
    rw [← e] at h2 ⊢
    exact h1.sort (G.params p A (by rw [List.getElem?_map, hp]; rfl)) h2
  · obtain ⟨h1, h2⟩ := T.indices s ix' i A l hx hi
    have e : Cxt.trees (S.paramCxt ++ (ix'.map fun x => (x.1, RRole.plain)).take i) = S.params.map Prod.fst ++ (ix'.map Prod.fst).take i := by
      rw [Cxt.trees, List.map_append, List.map_take, List.map_map]; exact congrArg (· ++ _) eP
    refine ⟨?_, has_mono R.sub h2⟩
    rw [← e] at h1 ⊢
    exact (ix hx i).sort h2 h1
  · obtain ⟨l, h1, h2, h3⟩ := T.fields s c C f t hC hf
    obtain ⟨φ, a1, a2, a3, -⟩ := fl hC
    rw [← et a1 f] at h3 ⊢
    exact ⟨l, h1, h2, (a2 f (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hf).1)).sort (a3 f t hf) h3⟩
  · obtain ⟨h1, h2⟩ := T.targets s c C ix' hC hx
    obtain ⟨φ, a1, a2, -, a4⟩ := fl hC
    refine ⟨h1, ?_⟩
    have e := et a1 C.fields.length
    rw [List.take_length] at e
    rw [← e] at h2 ⊢
    refine (a2 _ (Nat.le_refl _)).sort (has_apps (Cxt.has_bvar ?_) a4) h2
    have hs : s < S.ctors.length := by
      obtain ⟨Cs, h, _⟩ := Option.bind_eq_some_iff.1 hC
      exact (List.getElem?_eq_some_iff.1 h).1
    have := T.lengths.1
    rw [List.length_append, DCtor.fields_length a1, DSkel.base, List.length_append, Cxt.types_length, Nat.min_self]
    omega

include R in
theorem record_reads {c : Name} {b : RawBlock} (hc : c ∉ D') (G : S.Groups Y.says D ps (selfLevels ps)) (T : S.Typing Y.says D ps (selfLevels ps))
    (H : S.Record Y.says D c ps (selfLevels ps) b) : S.Record Q D' c ps (selfLevels ps) b := by
  have hP : Ok R S.paramCxt := ok_params G T
  have eP : S.paramCxt.trees = S.params.map Prod.fst := S.paramCxt_trees
  have hp (i : Nat) : Ok R (S.paramCxt.take i) := ok_take_params G T i
  have e (i : Nat) : Cxt.trees (S.paramCxt.take i) = (S.params.map Prod.fst).take i := by rw [Cxt.trees, List.map_take]; exact congrArg _ eP
  have pars {t rest : Tree} (h : ParsAt Y.says D ps (selfLevels ps) (S.params.map Prod.fst) t rest) : ParsAt Q D' ps (selfLevels ps) (S.params.map Prod.fst) t rest := by
    obtain ⟨Ds, h1, h2, h3⟩ := h
    refine ⟨Ds, h1, h2, fun i E A hE hA => ⟨fun _ hx => R.sub ((h3 i E A hE hA).1 hx), (h3 i E A hE hA).2.imp_right fun ⟨a, b', l, s1, s2⟩ => ?_⟩⟩
    have hi : i < S.params.length := by have := (List.getElem?_eq_some_iff.1 hA).1; simpa using this
    have hE' : Cxt.Has Φ D (S.paramCxt.take i) E := ⟨fun j hj => by have := b' j hj; simp [DSkel.paramCxt]; omega, a, (h3 i E A hE hA).1⟩
    obtain ⟨⟨A', l'⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hA)
    have h4 := T.params i A' l' hy
    rw [← e] at s1 s2 h4 ⊢
    exact ⟨a, b', l, (hp i).sort hE' s1, (hp i).eq hE' (G.params i A' hA) s1 h4 s2⟩
  refine ⟨hc, H.nparams, H.ntypes, H.first, fun s t ht => ?_, H.nctors, H.owner, fun s t i k ht hk => ?_⟩
  · obtain ⟨h1, B, h2, h3, h4⟩ := H.type s t ht
    refine ⟨h1, B, pars h2, fun _ hx => R.sub (h3 hx), h4.imp_right fun ⟨A, ix, l, a1, a2, a3, a4, a5, a6, a7, l', a8⟩ => ⟨A, ix, l, a1, a2, a3, a4, ?_, ?_, a7, l', ?_⟩⟩
    all_goals
      have hB : S.paramCxt.Has Φ D B := ⟨fun j hj => by have := a4 j hj; simpa [DSkel.paramCxt] using this, a3, h3⟩
      rw [← eP] at a5 a6 a8 ⊢
    · exact hP.sort hB a5
    · exact hP.eq hB (G.types A (List.mem_of_getElem? a1)) a5 a8 a6
    · exact hP.sort (G.types A (List.mem_of_getElem? a1)) a8
  · obtain ⟨h1, h2, h3⟩ := H.ctor s t i k ht hk
    exact ⟨h1, pars h2, h3⟩

theorem delivered_reads {c : Name} {r : RawBlock} {F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} (R : Reads Y D D' r.params Q)
    (hc : c ∉ D') (H : Soulgem.Delivered Y.says D c r S F Ms Gs) : Soulgem.Delivered Q D' c r S F Ms Gs where
  toFlattened := H.toFlattened
  facts := { H.facts with
    groups := groups_reads (R := R) H.facts.groups H.facts.typing
    typing := typing_reads (R := R) H.facts.groups H.facts.typing
    record := record_reads (R := R) hc H.facts.groups H.facts.typing H.facts.record }
  flatGroups := groups_reads (R := R) H.flatGroups H.flatTyping
  flatTyping := typing_reads (R := R) H.flatGroups H.flatTyping

end
end Soulgem.Conn
