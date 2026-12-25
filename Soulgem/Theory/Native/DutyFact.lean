module

public import Soulgem.Theory.Native.RowFact
public import Soulgem.Checker.Records.Law

/-! What a program has to find for each duty, over terms without variables. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {w : World B} {S : Set Name} {Ts : List Tree}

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
    induction i using Nat.strong_induction_on with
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

def World.bare (w : World B) : World B := .own w.builds w.lv

theorem atoms_of_typed {a A : Tree} (h : w.bare.HasType a A) : a.atoms = ∅ :=
  let ⟨_, _, e, _⟩ := h
  atoms_of_go _ _ _ _ e

theorem World.HasType.declares {a A : Tree} (h : w.HasType a A) (ha : a.atoms = ∅) : w.Declares (a.consts Φ) :=
  let ⟨_, _, e, _⟩ := h
  w.declares_of_tr ha e

theorem World.HasType.declares_type {a A : Tree} (h : w.HasType a A) (ha : A.atoms = ∅) : w.Declares (A.consts Φ) :=
  let ⟨_, _, _, e, _⟩ := h
  w.declares_of_tr ha e

theorem sat_apps {as : List Tree} {f : Tree} (hf : w.Sat f) (h : ∀ a ∈ as, w.Sat a) : w.Sat (f.apps as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    simp only [List.forall_mem_cons] at h
    exact ih (w.sat_app.mpr ⟨hf, h.1⟩) h.2

def Shut (B : Blocks Φ) (S : Set Name) (a A : Tree) : Prop := ∀ w : World B, w.Declares S → w.HasType a A

theorem Shut.atoms {a A : Tree} (h : Shut B S a A) (hw : w.Declares S) : a.atoms = ∅ ∧ A.atoms = ∅ :=
  let ⟨_, _, e1, e2, _⟩ := h w.bare hw
  ⟨atoms_of_go _ _ _ _ e1, atoms_of_go _ _ _ _ e2⟩

theorem Shut.sat {a A : Tree} (h : Shut B S a A) (hw : w.Declares S) : w.Sat a := by
  have ha := (h.atoms hw).1
  exact ⟨(h w hw).declares ha, by simp [ha]⟩

def Duty.Found (B : Blocks Φ) (d : Duty) : Prop :=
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
  | .eq a b | .ty a b => neatTele d.vars = true ∧ a.neat d.vars 0 = true ∧ b.neat d.vars 0 = true
  | .row _ a b => Tele d.vars ∧ (a.Closed ∧ a.Upto d.vars.length) ∧ b.Closed ∧ b.Upto d.vars.length
  | _ => True

theorem to_apps {f g : Tree} (as : List Tree) (h : w.To f g) : w.To (f.apps as) (g.apps as) := by
  induction as generalizing f g with
  | nil => exact h
  | cons a as ih => exact ih (h.app (World.Red.refl a).here)

theorem same_apps {f g T : Tree} (as : List Tree) (h : w.Same f g) (h1 : w.HasType f T) (h2 : w.HasType g T)
    (s : w.Sat (f.apps as)) : w.Same (f.apps as) (g.apps as) := by
  refine .inr fun a' b' A C e1 e2 t1 _ => ?_
  have hto : w.To f g := fun _ x X ex hx => by
    obtain ⟨x', T', e3, e4, h3⟩ := h1
    obtain ⟨y', T'', e5, e6, h4⟩ := h2
    rw [ex] at e3; cases e3
    rw [e4] at e6; cases e6
    exact ⟨y', e5, (h.at ex e5 h3 h4).retype w.builds.envWF w.ctxWF hx⟩
  obtain ⟨r, e3, h3⟩ := to_apps as hto s a' A e1 t1
  rw [e2] at e3; cases e3
  exact h3

theorem Duty.Found.holds {d : Duty} (h : d.Found B) (hn : (∃ w : World B, w.Declares (Φ.homes d.of)) → d.Neat) : d.Holds B := by
  obtain ⟨cs, Ts, claim⟩ := d
  cases claim with
  | uses => exact h
  | eq a b =>
    obtain ⟨C, hC, h1, h2, h3⟩ := h
    intro w hw
    obtain ⟨hT, ha, hb⟩ := hn ⟨w, hw.1⟩
    have sv := vars_sat hT hw ((h1 w hw.1).declares_type (h1.atoms hw.1).2)
    obtain ⟨A, a', b', e1, e2, -, e3⟩ := row_at (neatTele_tele hT) (Tree.neat.ok hC) (Tree.neat.ok ha) (Tree.neat.ok hb)
      (vars_args hT hw) (h1 w hw.1) (h2 w hw.1) (sat_apps (h1.sat hw.1) sv) (sat_apps (h2.sat hw.1) sv)
      (same_apps _ (h3 w hw.1) (h1 w hw.1) (h2 w hw.1) (sat_apps (h1.sat hw.1) sv))
    rw [sub_vars (Tree.neat_covers ha)] at e1
    rw [sub_vars (Tree.neat_covers hb)] at e2
    exact ⟨A, a', b', e1, e2, e3⟩
  | ty a A =>
    intro w hw
    obtain ⟨hT, ha, hA⟩ := hn ⟨w, hw.1⟩
    have sv := vars_sat hT hw ((h w hw.1).declares_type (h.atoms hw.1).2)
    have s := sat_apps (h.sat hw.1) sv
    obtain ⟨T, a', b', e1, -, e2, e3⟩ := row_at (neatTele_tele hT) (Tree.neat.ok hA) (Tree.neat.ok ha) (Tree.neat.ok ha)
      (vars_args hT hw) (h w hw.1) (h w hw.1) s s (.inr fun a' b' A C e1 e2 h1 h2 => by
        rw [e1] at e2; cases e2; exact h1)
    rw [sub_vars (Tree.neat_covers ha)] at e1
    rw [sub_vars (Tree.neat_covers hA)] at e2
    exact ⟨a', T, e1, e2, e3.left⟩
  | row es a b =>
    obtain ⟨C, hC, h1, h2, h3⟩ := h
    intro S' hS ρ f s has hes w hw
    obtain ⟨hT, ha, hb⟩ := hn ⟨w, hS w hw.1⟩
    have hl := List.forall₂_iff_get.mp has
    have each (a) (h : a ∈ terms ρ (Ts.length - 3) f) : a.Closed ∧ w.Sat a := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have h0 := hl.2 i hi (hl.1 ▸ hi)
      have hb := atoms_of_typed (h0 w.bare ⟨hw.1, by simp⟩)
      obtain ⟨_, _, e, -⟩ := h0 w hw
      exact ⟨w.closed_of_tr e, w.declares_of_tr hb e, by simp only [List.get_eq_getElem] at hb; simp [hb]⟩
    have ar : Args w Ts (terms ρ (Ts.length - 3) f) :=
      ⟨hl.1, fun a h => (each a h).1, fun i hi => hl.2 i hi (hl.1 ▸ hi) w hw⟩
    have hs := hS w hw.1
    obtain ⟨A, a', b', e1, e2, -, e3⟩ := row_at hT hC ha hb ar (h1 w hs) (h2 w hs)
      (sat_apps (h1.sat hs) fun a h => (each a h).2) (sat_apps (h2.sat hs) fun a h => (each a h).2)
      (h3 ρ f w hs each ar hes)
    exact ⟨A, a', b', e1, e2, e3⟩

end Soulgem
