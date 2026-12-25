module

public import Soulgem.Theory.Blocks.Opening
public import Soulgem.Checker.Blocks.InGroup

/-! The generated hypothesis of a field, opened, is the hypothesis of its form. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

abbrev selfLevels (ps : List Name) : List RawLevel := ps.map .param

theorem RawLevel.subst_self (ps : List Name) (l : RawLevel) : l.subst ps (selfLevels ps) = l := by
  induction l with
  | zero => rfl
  | succ a ih => simp [subst, ih]
  | max a b h1 h2 | imax a b h1 h2 => simp [subst, h1, h2]
  | param u =>
    simp only [subst, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : ps[ps.idxOf u]? with
    | none => rfl
    | some v =>
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
      simp

namespace Tree

variable {ρ : Nat → Tree} {ps : List Name} {ls : List RawLevel}

theorem instL_self (ps : List Name) (t : Tree) : t.instL ps (selfLevels ps) = t := by
  induction t <;> simp_all [instL, RawLevel.subst_self]

theorem close_put_at (hρ : ∀ i, (ρ i).Closed) (W : Nat → Tree) (t : Tree) (e d : Nat) :
    (t.put W (d + e)).close ρ d = t.close (fun i => if i < e then ρ i else ((W (i - e)).lift e 0).close ρ 0) d := by
  induction t generalizing d with
  | bvar i =>
    by_cases h : i < d
    · simp [put, close, h, show i < d + e by omega]
    · by_cases h2 : i < d + e
      · simp [put, close, h, h2, show i - d < e by omega]
      · simp only [put, close, ite_eq_right h, ite_eq_right h2, show ¬ i - d < e by omega, ite_false]
        rw [Nat.add_comm d e, ← lift_lift]
        have h3 := lift_close hρ d ((W (i - (e + d))).lift e 0) 0
        rw [Nat.zero_add] at h3
        rw [h3, show i - (e + d) = i - d - e by omega]
        exact lift_low fun j hj => absurd hj (closed_close hρ _ j)
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [put, close, h1, h2]
  | lam a b h1 h2 | pi a b h1 h2 => simp only [put, close, h1, ← h2, Nat.add_right_comm]
  | letE a v b h1 h2 h3 => simp only [put, close, h1, h2, ← h3, Nat.add_right_comm]
  | proj S i e ih => simp only [put, close, ih]

theorem opn_put_at {σ ys : List (Nat × Tree)} (W : Nat → Tree) (t : Tree) :
    (t.put W ys.length).opn (ys ++ σ) = t.close (fun i => if i < ys.length then atomAt ys i else (W (i - ys.length)).opn σ) 0 := by
  have h := close_put_at (closed_atomAt (ys ++ σ)) W t ys.length 0
  rw [Nat.zero_add] at h
  rw [opn, h]
  congr 1
  funext i
  split
  · next h => simp [atomAt, List.getElem?_append_left h]
  · rw [close_lift, opn]
    congr 1
    funext j
    simp [atomAt, List.getElem?_append_right]

theorem put_atoms {W : Nat → Tree} (hW : ∀ i, (W i).atoms = ∅) (t : Tree) (ht : t.atoms = ∅) (d : Nat) : (t.put W d).atoms = ∅ := by
  induction t generalizing d with
  | bvar i => simp only [put]; split <;> simp [lift_atoms, hW, atoms]
  | _ => simp_all [put, atoms]

theorem instL_atoms (t : Tree) : (t.instL ps ls).atoms = t.atoms := by
  induction t <;> simp_all [instL, atoms]

theorem fill_close_atoms {f : Nat × Tree → Option Tree} {ρ' : Nat → Tree} {t : Tree} (ht : t.atoms = ∅) {d : Nat}
    (h : ∀ i, t.reads (d + i) → ∃ w : Nat × Tree, ρ i = .atom w.1 w.2 ∧ f w = some (ρ' i)) :
    (t.close ρ d).fill ps ls f ([]) d = (t.instL ps ls).close ρ' d := by
  induction t generalizing d with
  | atom k A => exact absurd (show (k, A) ∈ (atom k A).atoms from .inl rfl) (by rw [ht]; exact id)
  | bvar i =>
    by_cases hi : i < d
    · simp [close, instL, fill, hi]
    · obtain ⟨w, h1, h2⟩ := h (i - d) (by simp only [reads]; omega)
      simp only [close, instL, ite_eq_right hi, h1, fill]
      rw [show f (w.1, w.2) = some (ρ' (i - d)) from h2]; rfl
  | sort | const | lit => rfl
  | app a b h1 h2 =>
    simp only [atoms, Set.union_empty_iff] at ht
    simp only [close, instL, fill, h1 ht.1 fun i hi => h i (.inl hi), h2 ht.2 fun i hi => h i (.inr hi)]
  | lam a b h1 h2 | pi a b h1 h2 =>
    simp only [atoms, Set.union_empty_iff] at ht
    simp only [close, instL, fill, h1 ht.1 fun i hi => h i (.inl hi),
      h2 ht.2 (d := d + 1) fun i hi => h i (.inr (by rwa [Nat.add_right_comm] at hi))]
  | letE a v b h1 h2 h3 =>
    simp only [atoms, Set.union_empty_iff] at ht
    simp only [close, instL, fill, h1 ht.1.1 fun i hi => h i (.inl hi), h2 ht.1.2 fun i hi => h i (.inr (.inl hi)),
      h3 ht.2 (d := d + 1) fun i hi => h i (.inr (.inr (by rwa [Nat.add_right_comm] at hi)))]
  | proj S i e ih => simp only [close, instL, fill, ih ht h]

end Tree

def DForm.ReadsIn (P : Nat → Prop) : Nat → DForm → Prop
  | _, .const => True
  | e, .pi A φ => A.atoms = ∅ ∧ (∀ i, A.reads i → i < e ∨ P (i - e)) ∧ φ.ReadsIn P (e + 1)
  | e, .recur _ is => ∀ t ∈ is, t.atoms = ∅ ∧ ∀ i, t.reads i → i < e ∨ P (i - e)

def DForm.ClassIn (U : Nat × Nat → Prop) : DForm → Prop
  | .const => True
  | .pi _ φ => φ.ClassIn U
  | .recur k _ => U k

theorem varsAt_atoms {D a k : Nat} : ∀ t ∈ varsAt D a k, t.atoms = ∅ := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  rfl

theorem Tree.atoms_apps_nil {as : List Tree} : ∀ {f : Tree}, f.atoms = ∅ → (∀ a ∈ as, a.atoms = ∅) → (f.apps as).atoms = ∅ := by
  induction as with
  | nil => exact fun h _ => h
  | cons a as ih =>
    exact fun {f} hf ha => ih (f := .app f a) (by simp [atoms, hf, ha a (by simp)]) fun x hx => ha x (by simp [hx])

theorem Tree.Low.mem {σ : List (Nat × Tree)} (h : Low σ) {t : Tree} (ht : t ∈ atomsOf σ) {y} (hy : y ∈ t.atoms) : y.1 < σ.length := by
  rw [atomsOf, List.mem_reverse, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i _ (List.getElem?_eq_getElem hi) y hy
  omega

theorem Tree.Low.getD {σ : List (Nat × Tree)} (h : Low σ) {i : Nat} {y} (hy : y ∈ ((atomsOf σ).getD i (.sort .zero)).atoms) : y.1 < σ.length := by
  rw [List.getD_eq_getElem?_getD] at hy
  cases e : (atomsOf σ)[i]? with
  | none => rw [e] at hy; exact hy.elim
  | some t => rw [e] at hy; exact h.mem (List.mem_of_getElem? e) hy

theorem Tree.Low.tail {τ σ : List (Nat × Tree)} (h : Low (τ ++ σ)) : Low σ := fun i x hx y hy => by
  have := h (τ.length + i) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx) y hy
  simp only [List.length_append] at this; omega

section

variable (S : DSkel) {b : RawBlock} {ls : List RawLevel} {c : Tree → Tree → Tree} (hc : IsBinder c)
  {H : Nat → Nat × Nat → List Tree → Tree → Tree} {D a g f : Nat}

theorem DSkel.formVar_atoms (i : Nat) : (S.formVar Φ b D a g f i).atoms = ∅ := by
  unfold formVar argsAt
  split
  · rfl
  · cases h : (varsAt D 0 S.np).reverse[i - f - (S.record Φ b g).types.length - if g = 0 then 0 else b.types.length]? with
    | none => rfl
    | some t => exact varsAt_atoms t (List.mem_reverse.mp (List.mem_of_getElem? h))

include hc in
theorem DSkel.hypAt_atoms (hH : ∀ e k is x, (∀ t ∈ is, t.atoms = ∅) → x.atoms = ∅ → (H e k is x).atoms = ∅) {P : Nat → Prop} (φ : DForm) :
    ∀ {e : Nat}, φ.ReadsIn P e → (S.hypAt Φ b ls c H D a g f e φ).atoms = ∅ := by
  induction φ with
  | const => intros; rfl
  | pi A φ ih =>
    intro e h
    rw [hypAt, hc.atoms, ih h.2.2, Tree.put_atoms (S.formVar_atoms) _ ((Tree.instL_atoms A).trans h.1), Set.union_empty]
  | recur k is =>
    intro e h
    refine hH _ _ _ _ (fun t ht => ?_) (Tree.atoms_apps_nil rfl varsAt_atoms)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact Tree.put_atoms (S.formVar_atoms) _ ((Tree.instL_atoms i).trans (h i hi).1) _

include hc in
theorem DSkel.hyp_opn {G : Nat × Nat → List Tree → Tree → Tree} {S' : Set (Nat × Tree)} {r : Nat → Nat} (hr : Function.Injective r)
    {Γ : List Tree} {P : Nat → Prop} {U : Nat × Nat → Prop} {σ : List (Nat × Tree)} (hD : σ.length = D) (hf : a + f < D) (hS : ∀ y ∈ S', y.1 < D)
    (hHa : ∀ e k is x, (∀ t ∈ is, t.atoms = ∅) → x.atoms = ∅ → (H e k is x).atoms = ∅)
    (hH : ∀ (ys : List (Nat × Tree)) k is x, U k → (H (D + ys.length) k is x).opn (ys ++ σ) = G k (is.map (·.opn (ys ++ σ))) (x.opn (ys ++ σ)))
    (φ : DForm) : ∀ {ys : List (Nat × Tree)} {Bs : List Tree} {z : Nat × Tree → Option Tree}, Bs.length = ys.length →
      Tree.Low (ys ++ σ) → φ.ReadsIn P ys.length →
      (∀ i, i < ys.length ∨ P (i - ys.length) → ∃ w, (cxtVars b.params (selfLevels b.params) r (Γ ++ Bs))[i]? = some w ∧
        z w = some (if i < ys.length then atomAt ys i else (S.formVar Φ b D a g f (i - ys.length)).opn σ)) →
      (∀ w t, z w = some t → ∀ y ∈ t.atoms, y.1 < D + ys.length) → φ.Rec → φ.ClassIn U →
      RHyp b.params ls c G S' z (φ.inVars b.params (selfLevels b.params) r (Γ ++ Bs))
        (((atomsOf σ).getD (a + f) (.sort .zero)).apps (atomsOf ys)) ((S.hypAt Φ b ls c H D a g f ys.length φ).opn (ys ++ σ)) := by
  have put_eq {ys : List (Nat × Tree)} {Bs : List Tree} {z : Nat × Tree → Option Tree} {t : Tree} (ht : t.atoms = ∅)
      (h1 : ∀ i, t.reads i → i < ys.length ∨ P (i - ys.length))
      (hz : ∀ i, i < ys.length ∨ P (i - ys.length) → ∃ w, (cxtVars b.params (selfLevels b.params) r (Γ ++ Bs))[i]? = some w ∧
        z w = some (if i < ys.length then atomAt ys i else (S.formVar Φ b D a g f (i - ys.length)).opn σ)) :
      (t.inVars b.params (selfLevels b.params) r (Γ ++ Bs)).fill b.params ls z ([]) 0 =
        ((t.instL b.params ls).put (S.formVar Φ b D a g f) ys.length).opn (ys ++ σ) := by
    rw [Tree.opn_put_at, Tree.inVars, Tree.within, Tree.instL_self]
    refine Tree.fill_close_atoms ht fun i hi => ?_
    rw [Nat.zero_add] at hi
    obtain ⟨w, h2, h3⟩ := hz i (h1 i hi)
    exact ⟨w, by rw [atomAt, h2], h3⟩
  induction φ with
  | const => intro _ _ _ _ _ _ _ _ h _; exact h.elim
  | recur k is =>
    intro ys Bs z hB hl hφ hz hzl hφr hU
    have h1 := RHyp.recur (ps := b.params) (ls := ls) (c := c) (G := G) (S := S') (z := z) (k := k)
      (is := is.map (·.inVars b.params (selfLevels b.params) r (Γ ++ Bs)))
      (x := ((atomsOf σ).getD (a + f) (.sort .zero)).apps (atomsOf ys))
    have h2 : (S.hypAt Φ b ls c H D a g f ys.length (.recur k is)).opn (ys ++ σ) =
        G k ((is.map (·.inVars b.params (selfLevels b.params) r (Γ ++ Bs))).map (·.fill b.params ls z ([]) 0))
          (((atomsOf σ).getD (a + f) (.sort .zero)).apps (atomsOf ys)) := by
      rw [hypAt, hH _ _ _ _ hU, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun t ht => ?_
        exact (put_eq (hφ t ht).1 (hφ t ht).2 hz).symm
      · have e1 : D + ys.length = (ys ++ σ).length := by simp [hD]; omega
        rw [Tree.opn_apps, e1, opn_bvar (by simp; omega), ← hD, opn_new, atomsOf_append]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
    rw [h2]
    exact h1
  | pi A φ ih =>
    intro ys Bs z hB hl hφ hz hzl hφr hU
    have e1 : (ys ++ σ).length = D + ys.length := by simp [hD]; omega
    let y : Nat × Tree := (r (Γ ++ Bs).length, A.inVars b.params (selfLevels b.params) r (Γ ++ Bs))
    let a' : Nat × Tree := (D + ys.length, ((A.instL b.params ls).put (S.formVar Φ b D a g f) ys.length).opn (ys ++ σ))
    have hAa : ((A.instL b.params ls).put (S.formVar Φ b D a g f) ys.length).atoms = ∅ :=
      Tree.put_atoms (S.formVar_atoms) _ ((Tree.instL_atoms A).trans hφ.1) _
    have hbt := S.hypAt_atoms (Φ := Φ) (b := b) (ls := ls) hc (D := D) (a := a) (g := g) (f := f) hHa φ hφ.2.2
    have hl' : Tree.Low (a' :: (ys ++ σ)) := by
      have := hl.cons (A := a'.2) fun x hx => hl.close hAa hx
      rwa [e1] at this
    have hv : cxtVars b.params (selfLevels b.params) r (Γ ++ (Bs ++ [A])) = y :: cxtVars b.params (selfLevels b.params) r (Γ ++ Bs) := by
      rw [← List.append_assoc, vars_snoc, vars_length]
    have hy : ∀ w ∈ cxtVars b.params (selfLevels b.params) r (Γ ++ Bs), w ≠ y := by
      rintro w hw rfl
      obtain ⟨d, B, h1, h2⟩ := vars_mem.mp hw
      have h3 := hr (congrArg Prod.fst h2)
      have h4 := (List.getElem?_eq_some_iff.mp h1).1
      omega
    have h1 := ih (ys := a' :: ys) (Bs := Bs ++ [A]) (z := fun w => if w = y then some (.atom a'.1 a'.2) else z w)
      (by simp [hB]) hl' hφ.2.2 (fun i hi => by
        rw [hv]
        cases i with
        | zero => exact ⟨y, rfl, by simp [atomAt]⟩
        | succ i =>
          obtain ⟨w, h1, h2⟩ := hz i (by simpa using hi)
          refine ⟨w, h1, ?_⟩
          rw [ite_eq_right (hy w (List.mem_of_getElem? h1)), h2]
          simp [atomAt]) (fun w t hw x hx => by
        split at hw
        · cases hw
          have := hl' 0 a' rfl x hx
          simp only [List.length_cons, List.length_append] at this ⊢
          omega
        · have := hzl w t hw x hx
          simp only [List.length_cons]; omega) hφr hU
    rw [hypAt, Tree.opn, hc.close, DForm.inVars]
    refine .pi (y := y) (a := a') (put_eq hφ.1 hφ.2.1 hz).symm (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun w t hw h => ?_) ?_
    · have := hl.close hbt h
      rw [e1] at this; exact Nat.lt_irrefl _ this
    · have h2 : a'.1 < D + ys.length := by
        rcases Tree.mem_atoms_apps _ _ h with h | ⟨t, ht, h⟩
        · have := hl.tail.getD h; omega
        · have := hl.mem (by rw [atomsOf_append]; exact List.mem_append_right _ ht) h
          omega
      exact Nat.lt_irrefl _ h2
    · exact absurd (hS _ h) (by simp [a'])
    · exact absurd (hzl w t hw _ h) (by simp [a'])
    · rw [Tree.inst_opn, List.append_assoc]
      have e2 : atomsOf (a' :: ys) = atomsOf ys ++ [.atom a'.1 a'.2] := by simp [atomsOf]
      rw [e2, Tree.apps, List.foldl_append] at h1
      exact h1

end

end Soulgem
