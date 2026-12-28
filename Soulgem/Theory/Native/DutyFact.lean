module

public import Soulgem.Theory.Native.RowFact

/-! What a program has to find for each duty, over terms without variables. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {w : World B} {S : Set Name} {Ts : List Tree}

namespace Tree

def neat (Ts : List Tree) : Nat → Tree → Bool
  | _, atom k A => decide (Ts[k]? = some A) && neat Ts 0 A
  | d, bvar i => decide (i < d)
  | _, sort _ | _, const _ _ | _, lit _ => true
  | d, app f a => neat Ts d f && neat Ts d a
  | d, lam A b | d, pi A b => neat Ts d A && neat Ts (d + 1) b
  | d, letE A v b => neat Ts d A && neat Ts d v && neat Ts (d + 1) b
  | d, proj _ _ e => neat Ts d e

theorem neat_reads {t : Tree} {d : Nat} (h : t.neat Ts d = true) (j : Nat) (hj : t.reads j) : j < d := by
  induction t generalizing d j with
  | atom | sort | const | lit => exact hj.elim
  | bvar i => obtain rfl := hj; simpa [neat] using h
  | app f a hf ha =>
    simp only [neat, Bool.and_eq_true] at h
    exact hj.elim (hf h.1 j) (ha h.2 j)
  | lam A b hA hb | pi A b hA hb =>
    simp only [neat, Bool.and_eq_true] at h
    exact hj.elim (hA h.1 j) fun hj => Nat.lt_of_succ_lt_succ (hb h.2 _ hj)
  | letE A v b hA hv hb =>
    simp only [neat, Bool.and_eq_true] at h
    exact hj.elim (hA h.1.1 j) fun hj => hj.elim (hv h.1.2 j) fun hj => Nat.lt_of_succ_lt_succ (hb h.2 _ hj)
  | proj _ _ e he => exact he h j hj

theorem neat_covers {t : Tree} {d : Nat} (h : t.neat Ts d = true) : Covers Ts t := by
  induction t generalizing d with
  | atom k A ih =>
    simp only [neat, Bool.and_eq_true, decide_eq_true_eq] at h
    rintro x (rfl | hx)
    · exact h.1
    · exact ih h.2 x hx
  | bvar | sort | const | lit => exact fun x hx => hx.elim
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    simp only [neat, Bool.and_eq_true] at h
    exact fun x hx => hx.elim (hf h.1 x) (ha h.2 x)
  | letE A v b hA hv hb =>
    simp only [neat, Bool.and_eq_true] at h
    exact fun x hx => hx.elim (fun hx => hx.elim (hA h.1.1 x) (hv h.1.2 x)) (hb h.2 x)
  | proj _ _ e he => exact he h

theorem neat.ok {t : Tree} (h : t.neat Ts 0 = true) : t.Closed ∧ t.Upto Ts.length :=
  ⟨fun j hj => absurd (neat_reads h j hj) (Nat.not_lt_zero j), fun x hx =>
    (List.getElem?_eq_some_iff.mp (neat_covers h x hx)).1⟩

theorem consts_abs (n d : Nat) (t : Tree) {c : Name} (h : c ∈ t.consts Φ) :
    c ∈ (t.abs n d).consts Φ ∨ ∃ x ∈ t.atoms, c ∈ x.2.consts Φ := by
  induction t generalizing d with
  | atom k A => exact .inr ⟨(k, A), .inl rfl, h⟩
  | bvar | sort | const | lit => exact .inl h
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    exact h.elim (fun h => (hf _ h).imp .inl fun ⟨x, hx, h⟩ => ⟨x, .inl hx, h⟩)
      fun h => (ha _ h).imp .inr fun ⟨x, hx, h⟩ => ⟨x, .inr hx, h⟩
  | letE A v b hA hv hb =>
    rcases h with (h | h) | h
    · exact (hA _ h).imp (.inl ∘ .inl) fun ⟨x, hx, h⟩ => ⟨x, .inl (.inl hx), h⟩
    · exact (hv _ h).imp (.inl ∘ .inr) fun ⟨x, hx, h⟩ => ⟨x, .inl (.inr hx), h⟩
    · exact (hb _ h).imp .inr fun ⟨x, hx, h⟩ => ⟨x, .inr hx, h⟩
  | proj _ _ e he =>
    exact h.elim (fun h => .inl (.inl h)) fun h => (he _ h).imp .inr id

theorem consts_pis (Ts : List Tree) (C : Tree) (n i : Nat) (hi : i < Ts.length) {c : Name}
    (h : c ∈ (Ts[i].abs (n + i) 0).consts Φ) : c ∈ (pis n Ts C).consts Φ := by
  induction Ts generalizing n i with
  | nil => simp at hi
  | cons T Ts ih =>
    cases i with
    | zero => exact .inl h
    | succ i => exact .inr (ih (n + 1) i (by simpa using hi) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h))

end Tree

def neatTele (Ts : List Tree) : Bool :=
  (List.range Ts.length).all fun i => (Ts.getD i (.sort .zero)).neat (Ts.take i) 0

theorem neatTele_at (h : neatTele Ts = true) (i : Nat) (hi : i < Ts.length) : Ts[i].neat (Ts.take i) 0 = true := by
  simpa [List.getElem?_eq_getElem hi] using List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem neatTele_tele (h : neatTele Ts = true) : Tele Ts := fun i hi => by
  have := Tree.neat.ok (neatTele_at h i hi)
  simpa [Nat.min_eq_left (Nat.le_of_lt hi)] using this

def vars (Ts : List Tree) : List Tree := Ts.mapIdx fun i T => .atom i T

theorem sub_vars {t : Tree} (h : Covers Ts t) : t.sub (at_ (vars Ts)) = t := by
  have : t.sub (at_ (vars Ts)) = t.sub fun x => .atom x.1 x.2 := sub_congr t fun x hx => by
    simp [at_, vars, List.getD_eq_getElem?_getD, h x hx]
  rw [this]
  clear this h
  induction t <;> simp_all [Tree.sub]

theorem Covers.take {i : Nat} {t : Tree} (h : Covers (Ts.take i) t) : Covers Ts t := fun x hx => by
  have := h x hx
  rw [List.getElem?_take] at this
  split at this
  · exact this
  · cases this

theorem vars_args (hT : neatTele Ts = true) (hw : w.Ok S Ts) : Args w Ts (vars Ts) where
  length := by simp [vars]
  closed a ha := by
    obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp ha
    exact closed_atom _ _
  typed i h := by
    have hi : i < Ts.length := by simpa [vars] using h
    rw [sub_vars (Covers.take (Tree.neat_covers (neatTele_at hT i hi)))]
    simpa [vars] using hw.2 i Ts[i] (List.getElem?_eq_getElem hi)

theorem vars_sat {C : Tree} (hT : neatTele Ts = true) (hw : w.Ok S Ts)
    (hc : w.Declares ((pis 0 Ts C).consts Φ)) : ∀ a ∈ vars Ts, w.Sat a := by
  have key : ∀ i (hi : i < Ts.length), w.Declares (Ts[i].consts Φ) := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi c h
      rcases Tree.consts_abs i 0 Ts[i] h with h | ⟨x, hx, h⟩
      · exact hc c (Tree.consts_pis Ts C 0 i hi (by simpa using h))
      · have := Tree.neat_covers (neatTele_at hT i hi) x hx
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp this
        rw [List.length_take] at h1
        rw [List.getElem_take] at h2
        exact ih x.1 (by omega) (by omega) c (h2 ▸ h)
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ha
  refine ⟨key i hi, ?_⟩
  rintro x (rfl | hx)
  · exact hw.2 _ _ (List.getElem?_eq_getElem hi)
  · exact hw.2 _ _ (Covers.take (Tree.neat_covers (neatTele_at hT i hi)) x hx)

theorem atoms_of_typed {a A : Tree} (h : w.base.HasType a A) : a.atoms = ∅ := Judge.Lawful.base_typed (.inl ⟨_, h⟩)

theorem World.HasType.declares (hB : B.Facts) {a A : Tree} (h : w.HasType a A) (ha : a.atoms = ∅) : w.Declares (a.consts Φ) :=
  hB.declared w a ha (.inl ⟨_, h⟩)

theorem World.HasType.declares_type (hB : B.Facts) {a A : Tree} (h : w.HasType a A) (ha : A.atoms = ∅) : w.Declares (A.consts Φ) :=
  hB.declared w A ha (.inr (Judge.Lawful.regular h))

theorem sat_apps {as : List Tree} {f : Tree} (hf : w.Sat f) (h : ∀ a ∈ as, w.Sat a) : w.Sat (f.apps as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    simp only [List.forall_mem_cons] at h
    exact ih (World.sat_app.mpr ⟨hf, h.1⟩) h.2

def Shut (B : Judge Φ) (S : Set Name) (a A : Tree) : Prop := ∀ w : World B, w.Declares S → w.HasType a A

theorem Shut.atoms {a A : Tree} (h : Shut B S a A) (hw : w.Declares S) : a.atoms = ∅ ∧ A.atoms = ∅ :=
  have h := h w.base fun c hc => Judge.Lawful.base_declared.mpr (hw c hc)
  ⟨atoms_of_typed h, Judge.Lawful.base_typed (.inr (Judge.Lawful.regular h))⟩

theorem Shut.sat (hB : B.Facts) {a A : Tree} (h : Shut B S a A) (hw : w.Declares S) : w.Sat a := by
  have ha := (h.atoms hw).1
  exact ⟨World.HasType.declares hB (h w hw) ha, by simp [ha]⟩

def Duty.Found (B : Judge Φ) (d : Duty) : Prop :=
  let S := Φ.homes d.of
  let L := lams 0 d.vars
  match d.claim with
  | .eq a b => ∃ C, C.neat d.vars 0 = true ∧ Shut B S (L a) (pis 0 d.vars C) ∧ Shut B S (L b) (pis 0 d.vars C) ∧
      ∀ w : World B, w.Declares S → w.Same (L a) (L b)
  | .row es a b => ∃ C, (C.Closed ∧ C.Upto d.vars.length) ∧ Shut B S (L a) (pis 0 d.vars C) ∧
      Shut B S (L b) (pis 0 d.vars C) ∧ ∀ (ρ : Nat → Nat) (f : Nat → Tree) (w : World B), w.Declares S →
        let as := terms ρ (d.vars.length - 3) f
        (∀ a ∈ as, a.Closed ∧ w.Sat a) → Args w d.vars as →
        (∀ e ∈ es, Cv B ((e.1.sub (at_ as)).consts Φ) [] (e.1.sub (at_ as)) e.2) →
        w.Same ((L a).apps as) ((L b).apps as)
  | .ty a A => Shut B S (L a) (pis 0 d.vars A)
  | .uses _ => d.Holds B

def Duty.Neat (d : Duty) : Prop :=
  match d.claim with
  | .eq a b | .ty a b | .row _ a b => neatTele d.vars = true ∧ a.neat d.vars 0 = true ∧ b.neat d.vars 0 = true
  | .uses _ => True

theorem to_apps {f g : Tree} (as : List Tree) (h : w.To f g) : w.To (f.apps as) (g.apps as) := by
  induction as generalizing f g with
  | nil => exact h
  | cons a as ih => exact ih (h.app fun _ => Judge.Lawful.refl)

theorem same_apps {f g T : Tree} (as : List Tree) (h : w.Same f g) (h1 : w.HasType f T) (h2 : w.HasType g T)
    (s : w.Sat (f.apps as)) : w.Same (f.apps as) (g.apps as) := by
  exact .inr fun t1 _ => to_apps as (fun _ _ => h.at h1 h2) s t1

theorem Duty.Found.holds (hB : B.Facts) {d : Duty} (h : d.Found B) (hn : (∃ w : World B, w.Declares (Φ.homes d.of)) → d.Neat) : d.Holds B := by
  obtain ⟨cs, Ts, claim⟩ := d
  cases claim with
  | uses => exact h
  | eq a b =>
    obtain ⟨C, hC, h1, h2, h3⟩ := h
    intro w hw
    obtain ⟨hT, ha, hb⟩ := hn ⟨w, hw.1⟩
    have sv := vars_sat hT hw (World.HasType.declares_type hB (h1 w hw.1) (h1.atoms hw.1).2)
    obtain ⟨e, -⟩ := row_at (neatTele_tele hT) (Tree.neat.ok hC) (Tree.neat.ok ha) (Tree.neat.ok hb)
      (vars_args hT hw) (h1 w hw.1) (h2 w hw.1) (sat_apps (h1.sat hB hw.1) sv) (sat_apps (h2.sat hB hw.1) sv)
      (same_apps _ (h3 w hw.1) (h1 w hw.1) (h2 w hw.1) (sat_apps (h1.sat hB hw.1) sv))
    rwa [sub_vars (Tree.neat_covers ha), sub_vars (Tree.neat_covers hb)] at e
  | ty a A =>
    intro w hw
    obtain ⟨hT, ha, hA⟩ := hn ⟨w, hw.1⟩
    have sv := vars_sat hT hw (World.HasType.declares_type hB (h w hw.1) (h.atoms hw.1).2)
    have s := sat_apps (h.sat hB hw.1) sv
    obtain ⟨-, e⟩ := row_at (neatTele_tele hT) (Tree.neat.ok hA) (Tree.neat.ok ha) (Tree.neat.ok ha)
      (vars_args hT hw) (h w hw.1) (h w hw.1) s s (.inr fun h _ => Judge.Lawful.refl h)
    rwa [sub_vars (Tree.neat_covers ha), sub_vars (Tree.neat_covers hA)] at e
  | row es a b =>
    obtain ⟨C, hC, h1, h2, h3⟩ := h
    intro S' hS ρ f s has hes w hw
    obtain ⟨hT, ha, hb⟩ := hn ⟨w, hS w hw.1⟩
    have hl := List.forall₂_iff_get.mp has
    have each (a) (h : a ∈ terms ρ (Ts.length - 3) f) : a.Closed ∧ w.Sat a := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have h0 := hl.2 i hi (hl.1 ▸ hi)
      have hb := atoms_of_typed (h0 w.base ⟨fun c hc => Judge.Lawful.base_declared.mpr (hw.1 c hc), by simp⟩)
      have e : w.IsTyped _ := .inl ⟨_, h0 w hw⟩
      exact ⟨Judge.Lawful.closed e, hB.declared w _ hb e, by simp only [List.get_eq_getElem] at hb; simp [hb]⟩
    have ar : Args w Ts (terms ρ (Ts.length - 3) f) :=
      ⟨hl.1, fun a h => (each a h).1, fun i hi => hl.2 i hi (hl.1 ▸ hi) w hw⟩
    have hs := hS w hw.1
    exact (row_at (neatTele_tele hT) hC (Tree.neat.ok ha) (Tree.neat.ok hb) ar (h1 w hs) (h2 w hs)
      (sat_apps (h1.sat hB hs) fun a h => (each a h).2) (sat_apps (h2.sat hB hs) fun a h => (each a h).2)
      (h3 ρ f w hs each ar hes)).1

end Soulgem
