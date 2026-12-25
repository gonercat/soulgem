module

public import Soulgem.Checker.Blocks.InVars

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {D : Set Name} {B : Blocks Φ} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat}

namespace Tree

theorem close_part {α : Type} {f : Tree → Set α} {ρ : Nat → Tree} {x : α}
    (happ : ∀ a b, f (.app a b) = f a ∪ f b) (hlam : ∀ a b, f (.lam a b) = f a ∪ f b) (hpi : ∀ a b, f (.pi a b) = f a ∪ f b)
    (hlet : ∀ a b c, f (.letE a b c) = f a ∪ f b ∪ f c) (hproj : ∀ S i, ∃ X, ∀ e, f (.proj S i e) = X ∪ f e)
    (hb : ∀ i, f (.bvar i) = ∅) (t : Tree) (d : Nat) (h : x ∈ f (t.close ρ d)) :
    x ∈ f t ∨ ∃ i, t.reads (d + i) ∧ x ∈ f (ρ i) := by
  induction t generalizing d with
  | bvar i =>
    simp only [close] at h
    split at h
    · rw [hb] at h; exact h.elim
    · exact .inr ⟨i - d, by simp only [reads]; omega, h⟩
  | atom | sort | const | lit => exact .inl h
  | app a b h1 h2 =>
    rw [close, happ] at h
    rw [happ]
    rcases h with h | h
    · exact (h1 d h).imp .inl fun ⟨i, a, b⟩ => ⟨i, .inl a, b⟩
    · exact (h2 d h).imp .inr fun ⟨i, a, b⟩ => ⟨i, .inr a, b⟩
  | lam a b h1 h2 =>
    rw [close, hlam] at h
    rw [hlam]
    rcases h with h | h
    · exact (h1 d h).imp .inl fun ⟨i, a, b⟩ => ⟨i, .inl a, b⟩
    · exact (h2 _ h).imp .inr fun ⟨i, a, b⟩ => ⟨i, .inr (by rwa [Nat.add_right_comm] at a), b⟩
  | pi a b h1 h2 =>
    rw [close, hpi] at h
    rw [hpi]
    rcases h with h | h
    · exact (h1 d h).imp .inl fun ⟨i, a, b⟩ => ⟨i, .inl a, b⟩
    · exact (h2 _ h).imp .inr fun ⟨i, a, b⟩ => ⟨i, .inr (by rwa [Nat.add_right_comm] at a), b⟩
  | letE a v b h1 h2 h3 =>
    rw [close, hlet] at h
    rw [hlet]
    rcases h with (h | h) | h
    · exact (h1 d h).imp (fun h => .inl (.inl h)) fun ⟨i, a, b⟩ => ⟨i, .inl a, b⟩
    · exact (h2 d h).imp (fun h => .inl (.inr h)) fun ⟨i, a, b⟩ => ⟨i, .inr (.inl a), b⟩
    · exact (h3 _ h).imp .inr fun ⟨i, a, b⟩ => ⟨i, .inr (.inr (by rwa [Nat.add_right_comm] at a)), b⟩
  | proj S i e ih =>
    obtain ⟨X, hX⟩ := hproj S i
    rw [close, hX] at h
    rw [hX]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (ih d h).imp .inr id

variable {ρ : Nat → Tree} (t : Tree) (d : Nat)

theorem close_consts {c} (h : c ∈ (t.close ρ d).consts Φ) : c ∈ t.consts Φ ∨ ∃ i, t.reads (d + i) ∧ c ∈ (ρ i).consts Φ :=
  close_part (f := consts Φ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => ⟨_, fun _ => rfl⟩)
    (fun _ => rfl) t d h

theorem close_atoms {x} (h : x ∈ (t.close ρ d).atoms) : x ∈ t.atoms ∨ ∃ i, t.reads (d + i) ∧ x ∈ (ρ i).atoms :=
  close_part (f := atoms) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨∅, fun _ => (Set.empty_union _).symm⟩) (fun _ => rfl) t d h

theorem close_tops {x} (h : x ∈ (t.close ρ d).tops) : x ∈ t.tops ∨ ∃ i, t.reads (d + i) ∧ x ∈ (ρ i).tops :=
  close_part (f := tops) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨∅, fun _ => (Set.empty_union _).symm⟩) (fun _ => rfl) t d h

theorem close_lift (s : Nat) : (t.lift s d).close ρ d = t.close (fun i => ρ (i + s)) d := by
  induction t generalizing d with
  | bvar i =>
    by_cases h : i < d
    · simp [lift, close, h]
    · simp only [lift, close, ite_eq_right h, show ¬ i + s < d by omega, ite_false]
      congr 1; omega
  | _ => simp_all [lift, close]

theorem lift_instL (s : Nat) : (t.lift s d).instL ps ls = (t.instL ps ls).lift s d := by
  induction t generalizing d <;> simp_all [lift, instL]

theorem mem_reads_apps {j : Nat} (as : List Tree) (f : Tree) (h : f.reads j ∨ ∃ a ∈ as, a.reads j) : (f.apps as).reads j := by
  induction as generalizing f with
  | nil => exact h.elim id fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | cons a as ih =>
    refine ih (.app f a) ?_
    rcases h with h | ⟨b, hb, h⟩
    · exact .inl (.inl h)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl (.inr h)
      · exact .inr ⟨b, hb, h⟩

theorem inVars_apps (Γ : List Tree) (as : List Tree) (f : Tree) :
    (f.apps as).inVars ps ls r Γ = (f.inVars ps ls r Γ).apps (as.map (·.inVars ps ls r Γ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem inVars_lift (Γ Δ : List Tree) (t : Tree) : (t.lift Δ.length 0).inVars ps ls r (Γ ++ Δ) = t.inVars ps ls r Γ := by
  rw [inVars, within, lift_instL, close_lift, inVars, within]
  congr 1
  funext i
  rw [vars_append]
  simp [atomAt, List.getElem?_append_right]

theorem inVars_body (Γ : List Tree) (A b : Tree) :
    ((b.instL ps ls).close (atomAt (cxtVars ps ls r Γ)) 1).inst (.atom (r Γ.length) (A.inVars ps ls r Γ)) = b.inVars ps ls r (Γ ++ [A]) := by
  rw [inst_close (fun j => by
    unfold atomAt; split
    · exact fun _ h => h
    · exact fun _ h => h)]
  show _ = (b.instL ps ls).close (atomAt (cxtVars ps ls r (Γ ++ [A]))) 0
  rw [vars_snoc, vars_length]
  congr 1
  funext i
  cases i <;> rfl

theorem inVars_closed {t : Tree} (h : ∀ i, ¬ t.reads i) (Γ : List Tree) : t.inVars ps ls r Γ = t.instL ps ls := by
  rw [inVars, within]
  exact close_closed _ _ _ fun j hj => (h j ((reads_instL ps ls t j).mp hj)).elim

end Tree

namespace Cxt

abbrev trees (Δ : Cxt) : List Tree := Δ.map Prod.fst

def locs (ps : List Name) (ls : List RawLevel) (r : Nat → Nat) (Δ : Cxt) : Locals :=
  (cxtVars ps ls r Δ.trees).zip (Δ.map Prod.snd).reverse

def Good (Φ : Table) (D : Set Name) (Δ : Cxt) : Prop := ∀ (d : Nat) x, Δ[d]? = some x → Cxt.Has Φ D (Δ.take d) x.1

variable {Δ : Cxt}

theorem Good.scoped (h : Δ.Good Φ D) : Scoped Δ.trees := fun d A hA => by
  rw [trees, List.getElem?_map] at hA
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hA
  have h1 := h d x hx
  exact ⟨h1.atoms, fun i hi => Nat.lt_of_lt_of_le (h1.reads i hi) (List.length_take_le ..)⟩

theorem Good.take (h : Δ.Good Φ D) (k : Nat) : Cxt.Good Φ D (Δ.take k) := fun d x hx => by
  rw [List.getElem?_take] at hx
  split at hx
  · next hd => rw [List.take_take, Nat.min_eq_left hd.le]; exact h d x hx
  · cases hx

theorem Good.init {Ε : Cxt} (h : Cxt.Good Φ D (Δ ++ Ε)) : Δ.Good Φ D := by simpa using h.take Δ.length

theorem Good.snoc (h : Δ.Good Φ D) {x} (hx : Δ.Has Φ D x.1) : Cxt.Good Φ D (Δ ++ [x]) := fun d y hy => by
  by_cases e : d < Δ.length
  · rw [List.getElem?_append_left e] at hy
    rw [List.take_append_of_le_length e.le]; exact h d y hy
  · have := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.length_append, List.length_singleton] at this
    obtain rfl : d = Δ.length := by omega
    simp at hy
    subst hy
    simpa using hx

theorem Good.last {x} (h : Cxt.Good Φ D (Δ ++ [x])) : Δ.Has Φ D x.1 := by simpa using h Δ.length x (by simp)

theorem locs_snoc (Δ : Cxt) (x : Tree × RRole) :
    locs ps ls r (Δ ++ [x]) = ((r Δ.length, x.1.inVars ps ls r Δ.trees), x.2) :: locs ps ls r Δ := by
  simp only [locs, trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map, List.reverse_append]
  rfl

theorem locs_fst (Δ : Cxt) : (locs ps ls r Δ).map Prod.fst = cxtVars ps ls r Δ.trees :=
  List.map_fst_zip (by simp [trees])

theorem locs_mem {y ρ} : (y, ρ) ∈ locs ps ls r Δ ↔ ∃ d A, Δ[d]? = some (A, ρ) ∧ y = (r d, A.inVars ps ls r (trees (Δ.take d))) := by
  induction Δ using List.reverseRecOn with
  | nil => simp [locs, cxtVars, cxtVars.go]
  | append_singleton Δ x ih =>
    rw [locs_snoc, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨d, A, h1, h2⟩)
      · cases h; exact ⟨Δ.length, x.1, by simp, by simp⟩
      · have := (List.getElem?_eq_some_iff.mp h1).1
        exact ⟨d, A, by rw [List.getElem?_append_left this]; exact h1, by rw [List.take_append_of_le_length this.le]; exact h2⟩
    · rintro ⟨d, A, h1, h2⟩
      by_cases e : d < Δ.length
      · rw [List.getElem?_append_left e] at h1
        rw [List.take_append_of_le_length e.le] at h2
        exact .inr ⟨d, A, h1, h2⟩
      · have := (List.getElem?_eq_some_iff.mp h1).1
        rw [List.length_append, List.length_singleton] at this
        obtain rfl : d = Δ.length := by omega
        simp at h1 h2
        subst h1; subst h2
        exact .inl rfl

theorem locs_congr {r' : Nat → Nat} (h : ∀ d < Δ.length, r d = r' d) : locs ps ls r Δ = locs ps ls r' Δ := by
  rw [locs, vars_congr _ (by simpa [trees] using h), locs]

theorem atomAt_role {i : Nat} {ρ} (h : Δ.role i = some ρ) : ∃ x, (x, ρ) ∈ locs ps ls r Δ ∧ atomAt (cxtVars ps ls r Δ.trees) i = .atom x.1 x.2 := by
  obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have hi := (List.getElem?_eq_some_iff.mp h1).1
  rw [List.length_reverse] at hi
  rw [List.getElem?_reverse hi] at h1
  refine ⟨_, locs_mem.mpr ⟨_, _, h1, rfl⟩, ?_⟩
  have h2 := vars_get (ps := ps) (ls := ls) (r := r) Δ.trees (d := Δ.length - 1 - i) (A := y.1) (by simp [trees, h1])
  rw [show Δ.trees.length - 1 - (Δ.length - 1 - i) = i by simp [trees]; omega] at h2
  simp only [atomAt, h2, trees, List.map_take]

theorem role_some {i : Nat} (h : i < Δ.length) : ∃ ρ, Δ.role i = some ρ :=
  ⟨_, by rw [role, List.getElem?_eq_getElem (by simpa using h)]; rfl⟩

theorem has_bvar {i : Nat} (h : i < Δ.length) : Δ.Has Φ D (.bvar i) :=
  ⟨fun j hj => by cases hj; exact h, rfl, fun _ h => h.elim⟩

theorem Good.has (h : Δ.Good Φ D) {t : Tree} (ht : Δ.Has Φ D t) : (locs ps ls r Δ).Has (t.inVars ps ls r Δ.trees) := by
  induction Δ using List.reverseRecOn generalizing t with
  | nil =>
    intro x hx
    rcases Tree.close_atoms _ _ hx with h1 | ⟨i, h1, _⟩
    · rw [Tree.atoms_instL _ _ _ ht.atoms] at h1; exact h1.elim
    · rw [Tree.reads_instL, Nat.zero_add] at h1; exact absurd (ht.reads _ h1) (Nat.not_lt_zero _)
  | append_singleton Δ y ih =>
    have ih {t} := @ih h.init t
    intro x hx
    rcases Tree.close_atoms _ _ hx with h1 | ⟨i, h1, h2⟩
    · rw [Tree.atoms_instL _ _ _ ht.atoms] at h1; exact h1.elim
    · rw [Tree.reads_instL, Nat.zero_add] at h1
      have h3 := ht.reads _ h1
      rw [locs_snoc]
      simp only [trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map] at h2
      cases i with
      | zero =>
        rcases h2 with h2 | h2
        · cases h2; exact ⟨_, List.mem_cons_self, trivial⟩
        · exact (ih h.last).cons _ x h2
      | succ i =>
        rw [List.length_append, List.length_singleton] at h3
        exact (ih (has_bvar (Nat.lt_of_succ_lt_succ h3))).cons _ x h2

theorem Good.over (h : Δ.Good Φ D) {P : RRole → Prop} {t : Tree} (ht : Δ.Has Φ D t) (hP : Δ.Only P t) :
    (locs ps ls r Δ).Over P (t.inVars ps ls r Δ.trees) := by
  refine ⟨h.has ht, fun x hx => ?_⟩
  rcases Tree.close_tops _ _ hx with h1 | ⟨i, h1, h2⟩
  · have := Tree.tops_sub _ h1; rw [Tree.atoms_instL _ _ _ ht.atoms] at this; exact this.elim
  · rw [Tree.reads_instL, Nat.zero_add] at h1
    obtain ⟨ρ, h3, h4⟩ := hP i h1
    obtain ⟨y, h5, h6⟩ := atomAt_role (ps := ps) (ls := ls) (r := r) h3
    rw [h6] at h2
    cases h2
    exact ⟨ρ, h5, h4⟩

theorem Good.consts (h : Δ.Good Φ D) {t : Tree} (ht : Δ.Has Φ D t) : (t.inVars ps ls r Δ.trees).consts Φ ⊆ D := by
  induction Δ using List.reverseRecOn generalizing t with
  | nil =>
    intro x hx
    rcases Tree.close_consts _ _ hx with h1 | ⟨i, h1, _⟩
    · rw [Tree.consts_instL _ _ _ _ ht.atoms] at h1; exact ht.consts h1
    · rw [Tree.reads_instL, Nat.zero_add] at h1; exact absurd (ht.reads _ h1) (Nat.not_lt_zero _)
  | append_singleton Δ y ih =>
    have ih {t} := @ih h.init t
    intro x hx
    rcases Tree.close_consts _ _ hx with h1 | ⟨i, h1, h2⟩
    · rw [Tree.consts_instL _ _ _ _ ht.atoms] at h1; exact ht.consts h1
    · rw [Tree.reads_instL, Nat.zero_add] at h1
      have h3 := ht.reads _ h1
      simp only [trees, List.map_append, List.map_cons, List.map_nil, vars_snoc, vars_length, List.length_map] at h2
      cases i with
      | zero => exact ih h.last h2
      | succ i =>
        rw [List.length_append, List.length_singleton] at h3
        exact ih (has_bvar (Nat.lt_of_succ_lt_succ h3)) h2

theorem fresh (hr : Function.Injective r) {k : Nat} (hk : Δ.length ≤ k) (A : Tree) : (locs ps ls r Δ).Fresh (r k, A) := fun ρ h => by
  obtain ⟨d, _, h1, h2⟩ := locs_mem.mp h
  have := (List.getElem?_eq_some_iff.mp h1).1
  have := hr (congrArg Prod.fst h2)
  omega

end Cxt

theorem MeetsIn.inVars {Δ : Cxt} (h : Δ.Good Φ D) {t u : Tree} (ht : t.atoms = ∅) (hm : MeetsIn Φ D B ps ls Δ t u) :
    Meets B D (Δ.locs ps ls r) (t.inVars ps ls r Δ.trees) (u.inVars ps ls r Δ.trees) :=
  ⟨hm.eq.inVars h.scoped ht hm.has.atoms, have ⟨_, h1⟩ := hm.sort; ⟨_, SortIn.inVars h.scoped hm.has.atoms h1⟩,
    h.consts hm.has, h.has hm.has⟩

theorem Cxt.Has.args {Δ : Cxt} {f : Tree} {as : List Tree} (h : Δ.Has Φ D (f.apps as)) : ∀ a ∈ as, Δ.Has Φ D a := fun a ha =>
  ⟨fun i hi => h.reads i (Tree.mem_reads_apps as f (.inr ⟨a, ha, hi⟩)), Set.eq_empty_of_forall_notMem fun x hx => by
    have : x ∈ (f.apps as).atoms := by rw [Tree.atoms_apps]; exact .inr ⟨a, ha, hx⟩
    rw [h.atoms] at this; exact this, fun c hc => h.consts (by rw [Tree.consts_apps]; exact .inr ⟨a, ha, hc⟩)⟩

theorem DForm.Holds.inVars {F F' : Nat → Nat → Option Tree} {opens opens' : Nat → List Tree → Prop} (hr : Function.Injective r)
    (hF : ∀ g s C, F g s = some C → F' g s = some (C.instL ps ls) ∧ ∀ i, ¬ C.reads i) {Δ₀ : Cxt}
    (ho : ∀ g Ds, opens g Ds → opens' g (Ds.map (·.inVars ps ls r Δ₀.trees))) :
    ∀ {ψ : DForm} {Ε : Cxt} {t : Tree}, Cxt.Good Φ D (Δ₀ ++ Ε) → Cxt.Has Φ D (Δ₀ ++ Ε) t →
      ψ.Holds Φ D B ps ls F opens Ε.length (Δ₀ ++ Ε) t →
      (ψ.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε))).Holds B D F' opens' (Cxt.locs ps ls r (Δ₀ ++ Ε)) (t.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε)))
  | .const, _, _, h, ht, hh => by
    obtain ⟨u, h1, h2⟩ := hh
    exact ⟨_, h1.inVars h ht.atoms, h.over h1.has h2⟩
  | .pi A φ, Ε, t, h, ht, hh => by
    obtain ⟨b, h1, h2, h3⟩ := hh
    have hA : Cxt.Has Φ D (Δ₀ ++ Ε) A := ⟨fun i hi => h1.has.reads i (.inl hi), (Set.union_empty_iff.mp h1.has.atoms).1,
      fun c hc => h1.has.consts (.inl hc)⟩
    have hb : Cxt.Has Φ D (Δ₀ ++ Ε ++ [(A, .plain)]) b := ⟨fun i hi => by
        rw [List.length_append, List.length_singleton]
        cases i with
        | zero => omega
        | succ i => exact Nat.succ_lt_succ (h1.has.reads i (.inr hi)), (Set.union_empty_iff.mp h1.has.atoms).2,
      fun c hc => h1.has.consts (.inr hc)⟩
    have hm := h1.inVars (r := r) h ht.atoms
    have hf := Cxt.fresh (ps := ps) (ls := ls) (Δ := Δ₀ ++ Ε) hr le_rfl (A.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε)))
    refine ⟨((b.instL ps ls).close (atomAt (cxtVars ps ls r (Cxt.trees (Δ₀ ++ Ε)))) 1), hm, h.over hA h2, ?_, fun hx => ?_, ?_⟩
    · simpa [Cxt.trees] using hf
    · obtain ⟨ρ, h4, _⟩ := hm.has _ (.inr hx)
      exact hf ρ (by simpa [Cxt.trees] using h4)
    · have h4 := DForm.Holds.inVars hr hF ho (ψ := φ) (Ε := Ε ++ [(A, .plain)]) (t := b)
        (by rw [← List.append_assoc]; exact h.snoc hA) (by rw [← List.append_assoc]; exact hb)
        (by rw [← List.append_assoc, List.length_append]; exact h3)
      rw [← List.append_assoc, Cxt.locs_snoc] at h4
      rw [Tree.inVars_body]
      simpa [Cxt.trees] using h4
  | .recur k is, Ε, t, h, ht, hh => by
    obtain ⟨h1, h2⟩ := hh
    rcases h2 with ⟨j, h3, h4⟩ | ⟨g, s, C, Ds, rfl, h3, h4, h5⟩
    · refine ⟨fun i hi => ?_, .inl ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact h.over (h4.has.args a ha) (h1 a ha)
      · obtain ⟨x, h5, h6⟩ := Cxt.atomAt_role (ps := ps) (ls := ls) (r := r) h3
        have h7 := h4.inVars (r := r) h ht.atoms
        rw [Tree.inVars_apps, show (Tree.bvar j).inVars ps ls r (Cxt.trees (Δ₀ ++ Ε)) = .atom x.1 x.2 from h6] at h7
        exact ⟨x, h5, h7⟩
    · refine ⟨fun i hi => ?_, .inr ⟨g, s, _, _, rfl, (hF g s C h3).1, ho g Ds h4, ?_⟩⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact h.over (h5.has.args a (List.mem_append_right _ ha)) (h1 a ha)
      · have h7 := h5.inVars (r := r) h ht.atoms
        have e : (Ds.map (·.lift Ε.length 0)).map (·.inVars ps ls r (Cxt.trees (Δ₀ ++ Ε))) = Ds.map (·.inVars ps ls r Δ₀.trees) := by
          rw [List.map_map]
          refine List.map_congr_left fun D _ => ?_
          have := Tree.inVars_lift (ps := ps) (ls := ls) (r := r) Δ₀.trees Ε.trees D
          simpa [Cxt.trees] using this
        rw [Tree.inVars_apps, List.map_append, e, Tree.inVars_closed (hF g s C h3).2] at h7
        exact h7

end Soulgem
