module

public import Soulgem.Rules.Truth.QuotSem

/-! The quotient constants have their types and satisfy their equation. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

noncomputable section
variable {M : Model.{u}}

def quotTele : Tele := [sort (.param 0), Quot.rel (var 0)]
def mkTele : Tele := [sort (.param 0), Quot.rel (var 0), var 1]

def quotVal (I : Itp M) (ρ : Nat → M.V) (v : Nat → Nat) : M.V :=
  lamT I v ρ quotTele fun xs => quotSet (xs[0]?.getD empty) (xs[1]?.getD empty)
def mkVal (I : Itp M) (ρ : Nat → M.V) (v : Nat → Nat) : M.V :=
  lamT I v ρ mkTele fun xs => cls (xs[0]?.getD empty) (xs[1]?.getD empty) (xs[2]?.getD empty)
def liftVal (I : Itp M) (ρ : Nat → M.V) (v : Nat → Nat) : M.V :=
  lamT I v ρ Quot.liftArgs fun xs => Lam (quotSet (xs[0]?.getD empty) (xs[1]?.getD empty)) fun q =>
    liftFn (xs[0]?.getD empty) (xs[1]?.getD empty) (xs[3]?.getD empty) q

def quotEntries (I : Itp M) : List (Entry M) :=
  [⟨`Quot, 1, quotVal I base⟩, ⟨`Quot.mk, 1, mkVal I base⟩, ⟨`Quot.lift, 2, liftVal I base⟩, ⟨`Quot.ind, 1, fun _ => empty⟩]
end

theorem quotEntries_names {o : Bool} {M : Model.{u}} {I : Itp M} : (quotEntries I).map (·.name) = (Quot.consts o).map (·.name) := rfl

section
variable {E : Env} (hE : LocEnv.{u} E) (he : .induct eqBlock ∈ E)
include he

theorem eq_name : Names E `Eq 1 :=
  ⟨_, List.mem_flatMap.2 ⟨_, he, .head _⟩, rfl, rfl⟩

omit he in
theorem quotTele_loc {C : Name → Nat → Prop} : LocTele.{u} C 1 0 quotTele ∧ LocTele.{u} C 1 0 mkTele := by
  simp [LocTele, quotTele, mkTele, Loc, Quot.rel, Term.shift, Level.Scoped]

theorem liftArgs_loc : LocTele.{u} (Names E) 2 0 Quot.liftArgs := by
  have := eq_name he
  simp [LocTele, Quot.liftArgs, Quot.respects, Quot.eq, Loc, Quot.rel, Term.shift, Level.Scoped, apps, pis, this]

variable {o : Bool} (hn : ((Env.consts (.quot o :: E)).map (·.name)).Nodup) {M : Model.{u}} (I : Itp M) {I' : Itp M}
  (ha : AgreeOn (Names (.quot o :: E)) (extend I (quotEntries I)) I')
include hn ha

theorem quot_values : AgreeOn (Names E) I I' ∧ QuotSem I' ∧
    (∀ (v : Nat → Nat) ρ, I' `Quot.lift [v 0, v 1] = liftVal I' ρ v) ∧
    ∀ k, I' `Quot.ind [k] = empty := by
  have e : Env.consts (.quot o :: E) = Quot.consts o ++ E.consts := rfl
  rw [e, List.map_append, List.nodup_append] at hn
  have h0 : AgreeOn (Names E) I I' := fun c m ⟨k, hk, e⟩ => (extend_other fun e' he' h => by
    have := quotEntries_names (o := o) (I := I) ▸ List.mem_map_of_mem (f := Entry.name) he'
    exact hn.2.2 _ this _ (List.mem_map_of_mem hk) (h.trans e.1.symm)).symm.trans (ha c m ⟨k, List.mem_append_right _ hk, e⟩)
  have hnd : ((quotEntries I).map (·.name)).Nodup := (quotEntries_names (o := o) (I := I)).symm ▸ hn.1
  have get {c : Name} {n : Nat} {g : (Nat → Nat) → M.V} (he : ⟨c, n, g⟩ ∈ quotEntries I) (hc : Names (.quot o :: E) c n)
      (us : List Nat) (hu : us.length = n) : I' c us = g fun i => us[i]?.getD 0 := by
    rw [← ha _ _ hc, extend_get (e := ⟨c, n, g⟩) hnd he, ite_eq_left hu]
  have nm {c : Const} (hc : c ∈ Quot.consts o) : Names (.quot o :: E) c.name c.univs := ⟨c, List.mem_append_left _ hc, rfl, rfl⟩
  refine ⟨h0, ⟨fun v ρ => ?_, fun v ρ => ?_⟩, fun v ρ => ?_, fun k => ?_⟩
  · refine (get (g := quotVal I base) (by simp [quotEntries]) (nm (.head _)) [v 0] rfl).trans ?_
    refine Agr.lamT (C := Names E) (n := 1) (k := 0) ⟨h0, fun i hi => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩ quotTele_loc.1 fun _ _ => rfl
    cases Nat.lt_one_iff.1 hi; rfl
  · refine (get (g := mkVal I base) (by simp [quotEntries]) (nm (.tail _ (.head _))) [v 0] rfl).trans ?_
    refine Agr.lamT (C := Names E) (n := 1) (k := 0) ⟨h0, fun i hi => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩ quotTele_loc.2 fun _ _ => rfl
    cases Nat.lt_one_iff.1 hi; rfl
  · refine (get (g := liftVal I base) (by simp [quotEntries]) (nm (.tail _ (.tail _ (.head _)))) [v 0, v 1] rfl).trans ?_
    rw [liftVal, liftVal]
    refine Agr.lamT (C := Names E) (n := 2) (k := 0) ⟨h0, fun i hi => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (liftArgs_loc he) fun _ _ => rfl
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · exact get (g := fun _ => empty) (by simp [quotEntries]) (nm (.tail _ (.tail _ (.tail _ (.head _))))) [k] rfl
end

section
variable {M : Model.{u}} {I : Itp M} {k l : Nat} (hE : EqSem M I l) (hk : k < M.N)
include hE hk

noncomputable def resp (I : Itp M) (l : Nat) (α r β f : M.V) : M.V :=
  Pi α fun a => Pi α fun b => Pi (ap (ap r a) b) fun _ => aps (I `Eq [l]) [β, ap f a, ap f b]

theorem resp_Ty {α r β f : M.V} (hα : α ∈ U k) (hr : r ∈ relSet α) (hβ : β ∈ U l) (hf : f ∈ Pi α fun _ => β) :
    Ty (resp I l α r β f) :=
  have hT := U_Ty (Nat.le_of_lt hk) hα
  Pi_Ty hT fun _ ha => Pi_Ty hT fun _ hb => Pi_Ty (U_Ty (Nat.zero_le _) (relSet_ap hr ha hb)) fun _ _ =>
    (hE β _ _ hβ (ap_mem_Pi hf ha) (ap_mem_Pi hf hb)).1

omit hk in
theorem resp_conn {α r β f h : M.V} (hβ : β ∈ U l) (hf : f ∈ Pi α fun _ => β) (hh : h ∈ resp I l α r β f) {a b : M.V}
    (hc : Conn (RelOf α r) a b) : ap f a = ap f b := by
  induction hc with
  | @rel a b hab =>
    obtain ⟨ha, hb, h0⟩ := hab
    have h2 : ap h a ∈ Pi α fun b => Pi (ap (ap r a) b) fun _ => aps (I `Eq [l]) [β, ap f a, ap f b] := ap_mem_Pi hh ha
    have h3 : ap (ap (ap h a) b) empty ∈ aps (I `Eq [l]) [β, ap f a, ap f b] :=
      ap_mem_Pi (B := fun _ => aps (I `Eq [l]) [β, ap f a, ap f b]) (ap_mem_Pi h2 hb) h0
    exact (((hE β _ _ hβ (ap_mem_Pi hf ha) (ap_mem_Pi hf hb)).2 _).1 h3).2
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem lift_mem {α r β f h : M.V} (hα : α ∈ U k) (hβ : β ∈ U l) (hf : f ∈ Pi α fun _ => β)
    (hh : h ∈ resp I l α r β f) : (∀ q ∈ quotSet α r, liftFn α r f q ∈ β) ∧ ∀ a ∈ α, liftFn α r f (cls α r a) = ap f a := by
  have hq := (quotSet_mem (r := r) (Nat.le_of_lt hk) hα).2
  have key {q : M.V} (h : q ∈ quotSet α r) := Classical.epsilon_spec (p := fun y => ∃ a ∈ α, q = cls α r a ∧ y = ap f a)
    (let ⟨a, ha, e⟩ := (hq q).1 h; ⟨_, a, ha, e, rfl⟩)
  refine ⟨fun q h => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, _, e⟩ := key h
    show liftFn α r f q ∈ β
    rw [show liftFn α r f q = ap f a from e]; exact ap_mem_Pi hf ha
  · obtain ⟨b, hb, e, e'⟩ := key ((hq _).2 ⟨a, ha, rfl⟩)
    rw [show liftFn α r f (cls α r a) = ap f b from e']
    exact (resp_conn hE hβ hf hh ((cls_eq ha hb).1 e)).symm
end

theorem liftArgs_sat {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} {xs : List M.V} :
    TelSat I v ρ Quot.liftArgs xs ↔ ∃ α r β f h, xs = [α, r, β, f, h] ∧ α ∈ U (v 0) ∧ r ∈ relSet α ∧ β ∈ U (v 1) ∧
      f ∈ Pi α (fun _ => β) ∧ h ∈ resp I (v 1) α r β f :=
  ⟨fun ⟨α, _, e, h1, r, _, e2, h2, β, _, e3, h3, f, _, e4, h4, h, _, e5, h5, e6⟩ => by
    subst e6 e5 e4 e3 e2 e; exact ⟨α, r, β, f, h, rfl, h1, h2, h3, h4, h5⟩,
   fun ⟨α, r, β, f, h, e, h1, h2, h3, h4, h5⟩ => ⟨α, _, e, h1, r, _, rfl, h2, β, _, rfl, h3, f, _, rfl, h4, h, _, rfl, h5, rfl⟩⟩

theorem liftArgs_ty {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (hE : EqSem M I (v 1)) (h1 : 1 ≤ M.N)
    (hk : v 0 < M.N) (hl : v 1 < M.N) : TelTy I v ρ Quot.liftArgs :=
  ⟨univ_Ty hk, fun _ hα => ⟨rel_Ty h1 (U_Ty (Nat.le_of_lt hk) hα), fun _ hr => ⟨univ_Ty hl, fun _ hβ =>
    ⟨Pi_Ty (U_Ty (Nat.le_of_lt hk) hα) fun _ _ => U_Ty (Nat.le_of_lt hl) hβ, fun _ hf =>
      ⟨resp_Ty hE hk hα hr hβ hf, fun _ _ => trivial⟩⟩⟩⟩⟩

theorem tele_const {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} {Δ : Tele} {B : Term} {g : List M.V → M.V}
    (ht : TelTy I v ρ Δ) (hg : ∀ xs, TelSat I v ρ Δ xs → Ty (val I v B (ext ρ xs)) ∧ g xs ∈ val I v B (ext ρ xs)) :
    Ty (val I v (B.pis Δ) ρ) ∧ lamT I v ρ Δ g ∈ val I v (B.pis Δ) ρ := by
  rw [val_pis]
  exact ⟨piT_Ty ht fun xs hx => (hg xs hx).1, lamT_mem ht (fun xs hx => (hg xs hx).1) fun xs hx => (hg xs hx).2⟩

theorem holds_quot [Bd] {o : Bool} {E : Env} {𝓘 : Itps.{u}} (h : Holds (fun M I => QuotSem (M := M) I) E 𝓘) (hb : Below Bd.H E (Bd.H `Quot)) (hr : ∀ c ∈ Quot.consts o, Bd.H `Quot ≤ Bd.H c.name)
    (he : .induct eqBlock ∈ E) (hn : ((Env.consts (.quot o :: E)).map (·.name)).Nodup) :
    Holds (fun M I => QuotSem (M := M) I) (.quot o :: E) fun M => extend (𝓘 M) (quotEntries (𝓘 M)) := by
  have nm {c : Const} (hc : c ∈ Quot.consts o) : Names (.quot o :: E) c.name c.univs := ⟨c, List.mem_append_left _ hc, rfl, rfl⟩
  have n0 := names_up (d := .quot o) _ _ (eq_name he)
  have n1 : Names (.quot o :: E) `Quot 1 := nm (.head _)
  have n2 : Names (.quot o :: E) `Quot.mk 1 := nm (.tail _ (.head _))
  have n3 : Names (.quot o :: E) `Quot.lift 2 := nm (.tail _ (.tail _ (.head _)))
  refine ⟨locEnv_cons h.1 hn (fun c hc => ?_) (fun q hq => ?_) nofun nofun nofun, fun 𝓘' ha => ?_⟩
  · simp only [Decl.consts, Quot.consts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cases o <;>
      simp [Quot.liftArgs, Quot.respects, Quot.eq, Loc, Quot.rel, Term.shift, Level.Scoped, apps, pis, n0, n1, n2]
  · cases List.mem_singleton.1 hq
    simp [Quot.eqn, vars, lams, List.range, List.range.loop, Quot.liftArgs, Quot.respects, Quot.eq, Loc, Quot.rel, Term.shift,
      Level.Scoped, apps, pis, n0, n2, n3]
  have hV := fun M => quot_values he hn (𝓘 M) (ha M)
  have hE := h.2 𝓘' fun M => (hV M).1
  have hev (v : Nat → Nat) (hf : Room (Bd.H `Quot) v) :=
    (eq_sem (hE.blocks _ he) (v 1) ((hf.mono (hb.eq he)).const 1 (Nat.le_max_right ..))).and
      (Ev.height (n := Nat.max (v 0) (v 1) + 2) (by
        have : Nat.max (v 0) (v 1) ≤ Bd.N - 2 := Nat.max_le.2 ⟨by have := hf.var 0; omega, by have := hf.var 1; omega⟩
        have := hf.var 0; omega))
  have htop : ∀ c ∈ Quot.consts o, ∀ (M : Model.{u}) (us : List Nat), us.length = c.univs → Top (𝓘' M c.name us) := fun c hc M us hu => by
    obtain ⟨_, hQ, hL, hI⟩ := hV M
    simp only [Quot.consts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rw [eq_params hu]
    · exact (congrArg Top (hQ.quot (fun i => us[i]?.getD 0) fun _ => empty)).mpr (top_Lam _ _)
    · exact (congrArg Top (hQ.make (fun i => us[i]?.getD 0) fun _ => empty)).mpr (top_Lam _ _)
    · exact (congrArg Top (hL (fun i => us[i]?.getD 0) fun _ => empty)).mpr (top_Lam _ _)
    · exact (congrArg Top (hI (us[0]?.getD 0))).mpr .empty
  refine ⟨hE.models.cons (fun c hc v hf => ?_) (fun q hq v hf => ?_) rfl htop nofun, fun B hB => ?_,
    fun B hB => (hE.nests B ((List.mem_cons.1 hB).resolve_left nofun)).cons _,
    fun B hB => hE.proofs B ((List.mem_cons.1 hB).resolve_left nofun), fun _ M => (hV M).2.1⟩
  · refine (hev v (hf.mono (hr c hc))).mono fun M hM ρ => ?_
    obtain ⟨hEq, hN⟩ := hM
    obtain ⟨_, hQ, hL, hI⟩ := hV M
    have h1 : 1 ≤ M.N := by omega
    have : v 0 ≤ Nat.max (v 0) (v 1) := Nat.le_max_left _ _
    have : v 1 ≤ Nat.max (v 0) (v 1) := Nat.le_max_right _ _
    have hk : v 0 < M.N := by omega
    have hl : v 1 < M.N := by omega
    obtain ⟨hu, hu'⟩ := quot_level (o := o) (v := v)
    have hm := Nat.lt_of_le_of_lt (Nat.le_trans hu' (Nat.max_le.2 ⟨Nat.le_add_left 1 (v 0), Nat.le_succ _⟩)) (show v 0 + 1 < M.N by omega)
    have hαT {α : M.V} (h : α ∈ U (v 0)) := U_Ty (Nat.le_of_lt hk) h
    have hqs {α : M.V} (r : M.V) (h : α ∈ U (v 0)) := quotSet_mem (r := r) (Nat.le_of_lt hk) h
    have hqT {α : M.V} (r : M.V) (h : α ∈ U (v 0)) := U_Ty (Nat.le_of_lt hk) (hqs r h).1
    have h2 : TelTy (𝓘' M) v ρ quotTele := ⟨univ_Ty hk, fun α hα => ⟨rel_Ty h1 (hαT hα), fun _ _ => trivial⟩⟩
    have h3 : TelTy (𝓘' M) v ρ mkTele :=
      ⟨univ_Ty hk, fun α hα => ⟨rel_Ty h1 (hαT hα), fun _ _ => ⟨hαT hα, fun _ _ => trivial⟩⟩⟩
    simp only [Decl.consts, Quot.consts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine (hQ.quot v ρ).symm ▸ tele_const h2 ?_
      rintro _ ⟨α, _, rfl, hα, r, _, rfl, hr, rfl⟩
      exact ⟨univ_Ty hm, U_mono (Nat.le_of_lt hm) hu (hqs r hα).1⟩
    · refine (hQ.make v ρ).symm ▸ tele_const h3 ?_
      rintro _ ⟨α, _, rfl, hα, r, _, rfl, hr, a, _, rfl, ha, rfl⟩
      show Ty (aps (𝓘' M `Quot [v 0]) [α, r]) ∧ cls α r a ∈ aps (𝓘' M `Quot [v 0]) [α, r]
      rw [quot_app hQ h1 hk hα hr]
      exact ⟨hqT r hα, ((hqs r hα).2 _).2 ⟨a, ha, rfl⟩⟩
    · dsimp only
      rw [show pis (Quot.liftArgs ++ [apps (const `Quot [.param 0]) [var 4, var 3]]) (var 3) =
        pis Quot.liftArgs (pi (apps (const `Quot [.param 0]) [var 4, var 3]) (var 3)) from rfl]
      refine (hL v ρ).symm ▸ tele_const (liftArgs_ty hEq h1 hk hl) fun xs hx => ?_
      obtain ⟨α, r, β, f, h, rfl, hα, hr, hβ, hf, hh⟩ := liftArgs_sat.1 hx
      have hβT := U_Ty (Nat.le_of_lt hl) hβ
      show Ty (Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun _ => β) ∧ Lam (quotSet α r) (liftFn α r f) ∈ Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun _ => β
      rw [quot_app hQ h1 hk hα hr]
      exact ⟨Pi_Ty (hqT r hα) fun _ _ => hβT, Lam_mem_Pi (hqT r hα) (fun _ _ => hβT) (lift_mem hEq hk hα hβ hf hh).1⟩
    · refine (hI (v 0)).symm ▸ empty_Pi (univ_Ty hk) fun α hα => empty_Pi (rel_Ty h1 (hαT hα)) fun r hr => ?_
      show Ty (Pi (Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun _ => U 0) fun β => Pi (Pi α fun a => ap β (aps (𝓘' M `Quot.mk [v 0]) [α, r, a]))
        fun h => Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun q => ap β q) ∧ _ ∈ Pi (Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun _ => U 0) fun β =>
        Pi (Pi α fun a => ap β (aps (𝓘' M `Quot.mk [v 0]) [α, r, a])) fun h => Pi (aps (𝓘' M `Quot [v 0]) [α, r]) fun q => ap β q
      rw [quot_app hQ h1 hk hα hr]
      have h0 := univ_Ty (M := M) (k := 0) h1
      refine empty_Pi (Pi_Ty (hqT r hα) fun _ _ => h0) fun β hβ => ?_
      have hmk {a : M.V} (ha : a ∈ α) : ap β (aps (𝓘' M `Quot.mk [v 0]) [α, r, a]) ∈ U 0 := by
        rw [mk_app hQ h1 hk hα hr ha]
        exact ap_mem_Pi hβ (((hqs r hα).2 _).2 ⟨a, ha, rfl⟩)
      refine empty_Pi (Pi_Ty (hαT hα) fun a ha => U_Ty (Nat.zero_le _) (hmk ha)) fun h hh => empty_Pi (hqT r hα) fun q hq => ?_
      have h5 := ap_mem_Pi hβ hq
      refine ⟨U_Ty (Nat.zero_le _) h5, ?_⟩
      obtain ⟨a, ha, rfl⟩ := ((hqs r hα).2 q).1 hq
      have h6 := ap_mem_Pi hh ha
      rw [mk_app hQ h1 hk hα hr ha] at h6
      exact U_zero_sub h5 h6 ▸ h6
  · cases List.mem_singleton.1 hq
    refine (hev v hf).mono fun M hM ρ => ?_
    obtain ⟨hEq, hN⟩ := hM
    obtain ⟨_, hQ, hL, _⟩ := hV M
    have h1 : 1 ≤ M.N := by omega
    have : v 0 ≤ Nat.max (v 0) (v 1) := Nat.le_max_left _ _
    have : v 1 ≤ Nat.max (v 0) (v 1) := Nat.le_max_right _ _
    have hk : v 0 < M.N := by omega
    have hl : v 1 < M.N := by omega
    simp only [Quot.eqn]
    rw [val_lams, val_lams]
    refine lamT_congr fun xs hx => ?_
    obtain ⟨_, _, rfl, hx', a, _, rfl, ha, rfl⟩ := telSat_append.1 hx
    obtain ⟨α, r, β, f, h, rfl, hα, hr, hβ, hf, hh⟩ := liftArgs_sat.1 hx'
    have ha : a ∈ α := ha
    have hqT := U_Ty (Nat.le_of_lt hk) (quotSet_mem (r := r) (Nat.le_of_lt hk) hα).1
    show ap (aps (𝓘' M `Quot.lift [v 0, v 1]) [α, r, β, f, h]) (aps (𝓘' M `Quot.mk [v 0]) [α, r, a]) = ap f a
    rw [mk_app hQ h1 hk hα hr ha, hL v ρ, liftVal, aps_lamT (liftArgs_ty hEq h1 hk hl) ?_ hx']
    · have h7 := lift_mem hEq hk hα hβ hf hh
      show ap (Lam (quotSet α r) (liftFn α r f)) (cls α r a) = ap f a
      rw [ap_Lam hqT.1 (fun q hq => .of_mem (h7.1 q hq) (U_Ty (Nat.le_of_lt hl) hβ).1)
        (((quotSet_mem (Nat.le_of_lt hk) hα).2 _).2 ⟨a, ha, rfl⟩)]
      exact h7.2 a ha
    · intro xs hx
      obtain ⟨α, r, β, f, h, rfl, hα, hr, hβ, hf, hh⟩ := liftArgs_sat.1 hx
      have h7 := lift_mem hEq hk hα hβ hf hh
      exact Lam_top (U_Ty (Nat.le_of_lt hk) (quotSet_mem (Nat.le_of_lt hk) hα).1).1
        fun q hq => .of_mem (h7.1 q hq) (U_Ty (Nat.le_of_lt hl) hβ).1
  · cases hB with
    | tail _ hB => exact hE.blocks B hB

end OwnTheory
