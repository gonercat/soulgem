module

public import Soulgem.Rules.Truth.Real
public import Soulgem.Rules.Truth.Lits

/-! The types that the families of a block stand for, and their elements from the rules. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

theorem own_nodup {E : Env} {B : Block} (hn : (envNames (.induct B :: E)).Nodup) : B.names.Nodup := by
  rw [envNames_cons, List.nodup_append] at hn
  have h := hn.1
  simp only [declNames, Decl.consts, Block.typeConsts, List.map_append, List.map_map, List.nodup_append] at h
  exact h.1.1

theorem own_unique {E : Env} (hn : (envNames E).Nodup) {B₀ : Block} (h : .induct B₀ ∈ E) {g g' : Family} (hg : g ∈ B₀.own) (hg' : g' ∈ B₀.own)
    (e : g.name = g'.name) : g = g' := by
  obtain ⟨E₁, E₀, rfl⟩ := List.append_of_mem h
  rw [envNames, Env.consts, List.flatMap_append, List.map_append, List.nodup_append] at hn
  have h1 := List.pairwise_iff_getElem.1 (own_nodup hn.2.1)
  simp only [Block.names, List.length_map, List.getElem_map] at h1
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hg'
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (h1 a b ha hb h e).elim
  · subst h; rfl
  · exact (h1 b a hb ha h e.symm).elim

theorem groupArgs_nf {B₀ : Block} {ls : List Level} {Ds : List Term} : (groupArgs B₀ ls Ds).map Term.nf = groupNf B₀ ls Ds := by
  rw [groupNf, groupArgs, groupArgs, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun g _ => ?_)
  exact nf_apps

section
variable {At : Nat → Term → Prop}

theorem lits_const_apps {P : Nat → Prop} {g : Name} {ls : List Level} {as : List Term}
    (h : ∀ pre, (∃ suf, as = pre ++ suf) → ∀ i, At i (apps (const g ls) pre) → P i) (ha : ∀ a ∈ as, Lits At P 0 a) :
    Lits At P 0 (apps (const g ls) as) := by
  induction as using List.reverseRecOn' with
  | nil => exact fun i a hi e => h [] ⟨[], rfl⟩ i (by rw [shift_zero] at e; exact e ▸ hi)
  | snoc as a ih =>
    have h1 := h (as ++ [a]) ⟨[], (List.append_nil _).symm⟩
    rw [apps_concat] at h1 ⊢
    exact ⟨fun i b hi e => h1 i (by rw [shift_zero] at e; exact e ▸ hi),
      ih (fun pre ⟨suf, e⟩ => h pre ⟨suf ++ [a], by rw [e, List.append_assoc]⟩) fun b hb => ha b (List.mem_append_left _ hb),
      ha a (List.mem_append_right _ (.head _))⟩

end

section
variable {M : Model.{u}}

/-! ### Telescopes with equal entries -/

theorem tele_congr {I I' : Itp M} {v v' : Nat → Nat} {Δ Δ' : Tele} (hl : Δ.length = Δ'.length) {ρ ρ' : Nat → M.V}
    (h : ∀ (i : Nat) (A A' : Term) (ys : List M.V), Δ[i]? = some A → Δ'[i]? = some A' → ys.length = i →
      val I v A (ext ρ ys) = val I' v' A' (ext ρ' ys)) :
    (∀ C, piT I v ρ Δ C = piT I' v' ρ' Δ' C) ∧ (∀ g, lamT I v ρ Δ g = lamT I' v' ρ' Δ' g) ∧ ∀ xs, TelSat I v ρ Δ xs ↔ TelSat I' v' ρ' Δ' xs := by
  induction Δ generalizing Δ' ρ ρ' with
  | nil => cases Δ' with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => .rfl⟩
    | cons => cases hl
  | cons A Δ ih => cases Δ' with
    | nil => cases hl
    | cons A' Δ' =>
      have h0 := h 0 A A' [] rfl rfl rfl
      have ih' x := ih (Nat.succ.inj hl) (ρ := cons x ρ) (ρ' := cons x ρ') fun i B B' ys h1 h2 h3 =>
        h (i + 1) B B' (x :: ys) h1 h2 (congrArg _ h3)
      refine ⟨fun C => Pi_congr h0 fun x _ => (ih' x).1 _, fun g => Lam_congr h0 fun x _ => (ih' x).2.1 _, fun xs => ?_⟩
      refine exists_congr fun x => exists_congr fun ys => and_congr_right fun _ => and_congr ?_ ((ih' x).2.2 ys)
      show x ∈ val I v A ρ ↔ x ∈ val I' v' A' ρ'
      rw [show val I v A ρ = val I' v' A' ρ' from h0]

/-! ### Families given by values -/

/-- The elements of the values `Fs`. -/
def Mems (Fs : List M.V) : Fam M := fun j xs t => ∃ F, Fs[j]? = some F ∧ t ∈ aps F xs

section
variable {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V} (h : BlockSem I v B ρ) {Fs : List M.V} (hF : FamOK I v B ρ Fs)
include h hF

omit h in
theorem mems_get {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : ∃ F, Fs[j]? = some F ∧ F ∈ piT I v ρ f.indices fun _ => U (B.level.eval v) :=
  have h1 := List.getElem?_eq_getElem (hF.1.symm ▸ (List.getElem?_eq_some_iff.1 hf).1)
  ⟨_, h1, hF.2 j f _ hf h1⟩

theorem mems_coll {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {F : M.V} (h1 : Fs[j]? = some F) {xs : List M.V}
    (hx : TelSat I v ρ f.indices xs) : coll (Mems Fs j xs) = aps F xs := by
  have h2 : Mems Fs j xs = (· ∈ aps F xs) := funext fun t => propext ⟨fun ⟨_, h3, h4⟩ => by cases h1.symm.trans h3; exact h4, fun h => ⟨F, h1, h⟩⟩
  rw [h2]
  exact coll_eq (U_Ty h.lvl_le (aps_mem (hF.2 j f F hf h1) hx))

theorem good_mems : Good I v B ρ (Mems Fs) := by
  intro j f hf xs hx
  obtain ⟨F, h1, h2⟩ := mems_get hF hf
  rw [mems_coll h hF hf h1 hx]
  exact ⟨aps_mem h2 hx, fun y => ⟨fun hy => ⟨F, h1, hy⟩, fun ⟨_, h3, h4⟩ => by cases h1.symm.trans h3; exact h4⟩⟩

theorem famVals_mems : famVals I v B ρ (Mems Fs) = Fs := by
  refine List.ext_getElem? fun j => ?_
  cases hf : B.fams[j]? with
  | none => rw [famVals, List.getElem?_mapIdx, hf, List.getElem?_eq_none (hF.1 ▸ List.getElem?_eq_none_iff.1 hf)]; rfl
  | some f =>
    obtain ⟨F, h1, h2⟩ := mems_get hF hf
    rw [famVals_get hf, h1]
    exact congrArg some ((lamT_congr fun xs hx => mems_coll h hF hf h1 hx).trans (lamT_eta h2))
end
end

section
variable {M : Model.{u}} (E : Env) (B : Block) (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V)

/-- Family `i` has values of its indices. -/
def HasIdx (i : Nat) : Prop := ∃ f, B.fams[i]? = some f ∧ ∃ xs, TelSat I v ρ f.indices xs

/-- What is known about the container `B₀` of the nested family `f = g.{ls} Ds`. -/
structure Cont (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) : Prop where
  frame : ∃ E₁ E₀ O, E = E₁ ++ .induct B₀ :: E₀ ∧ Frame E₀ B₀ O
  real : NestedSem I v B ρ B₀ ls Ds f
  follows : FollowsBy (fun Γ t t' => ∀ ρ' : Nat → M.V, Sat I v Γ ρ' → val I v t ρ' = val I v t' ρ') B B₀ ls Ds

/-- `i` is created by `j`. -/
abbrev Under' (i j : Nat) : Prop := Created E B (HasIdx B I v ρ) j i

structure Setup : Prop where
  ok : B.OK true E
  nodup : (envNames (.induct B :: E)).Nodup
  own : ∀ B₀, .induct B₀ ∈ E → ∀ g ∈ B₀.own, g.outer = none
  sem : BlockSem I v B ρ
  sat : Sat I v B.params.reverse ρ
  ownv : ∀ (j : Nat) (f : Family), B.own[j]? = some f → val I v (f.at B f.name) ρ = famVal I v B ρ j f
  cont : ∀ {j f ls Ds B₀ g}, NestedAt E B j f ls Ds B₀ g → Cont E B I v ρ f ls Ds B₀
  acyc : ∀ j a, Atom B j a → HasIdx B I v ρ j → Acc (Under' E B I v ρ) j
end

section
variable {M : Model.{u}} {E : Env} {B : Block} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (hs : Setup E B I v ρ)
include hs

theorem Setup.atoms : Atoms (Atom B) := OwnTheory.atoms hs.ok hs.nodup hs.own

omit hs in

theorem Setup.famAt {j : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family} (hN : NestedAt E B j f ls Ds B₀ g) :
    FamAt B B₀ ls Ds f g := OwnTheory.famAt hN.ok.inst

/-- The values of the types that the families stand for. -/
noncomputable def reals (B : Block) (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V) : List M.V := B.fams.map fun f => val I v (f.at B f.name) ρ

omit hs in
theorem reals_vals : RealVals I v B ρ (reals B I v ρ) := ⟨List.length_map _, fun j f hf => by rw [reals, List.getElem?_map, hf]; rfl⟩

theorem reals_ok : FamOK I v B ρ (reals B I v ρ) := by
  refine ⟨reals_vals.1, fun j f F hf hF => ?_⟩
  cases (reals_vals.2 j f hf).symm.trans hF
  rcases Nat.lt_or_ge j B.own.length with hj | hj
  · rw [hs.ownv j f (by rwa [Block.fams, List.getElem?_append_left hj] at hf)]; exact (famOK_famVals hs.sem (good_ind hs.sem)).2 j f _ hf (famVals_get hf)
  · obtain ⟨ls, Ds, B₀, g, hN⟩ := nestedAt hs.ok hs.nodup hs.own hj hf
    exact (hs.cont hN).real.type

theorem reals_ctor {j k : Nat} {f : Family} {c : Ctor} {fs : List M.V} (hj : B.own.length ≤ j) (hf : B.fams[j]? = some f) (hc : f.ctors[k]? = some c)
    (hfs : FieldsSat I v ρ (reals B I v ρ) c c.fields.length fs) :
    ctorVal v B k fs ∈ aps (val I v (f.at B f.name) ρ) (c.indices.map (val I v · (ext ρ fs))) ∧
      aps (val I v (f.at B c.name) ρ) fs = ctorVal v B k fs := by
  obtain ⟨ls, Ds, B₀, g, hN⟩ := nestedAt hs.ok hs.nodup hs.own hj hf
  obtain ⟨h1, h2, h3⟩ := (hs.cont hN).real.live ⟨_, hs.sem.target hf hc (reals_ok hs) hfs⟩
  obtain ⟨c₁, hc₁⟩ := famAt_ctor (Setup.famAt hN) hc
  obtain ⟨k₁, hk₁⟩ := List.getElem?_of_mem hN.ok.outer.2
  exact real_ctor reals_vals (Setup.famAt hN) (own_get hk₁) h2 h3 hc hc₁ h1 hfs

theorem ind_reals {j : Nat} {xs : List M.V} {t : M.V} (ht : Ind I v B ρ j xs t) : Mems (reals B I v ρ) j xs t := by
  refine ind_induction hs.sem (Q := Mems (reals B I v ρ)) (fun {j k f c fs xs t} hr hrec => ?_) ht
  refine ⟨_, reals_vals.2 j f hr.1, ?_⟩
  rcases Nat.lt_or_ge j B.own.length with hj | hj
  · have hx : TelSat I v ρ f.indices xs := hr.4 ▸ (mk_rule hs.sem hr.1 hr.2 hr.3).2
    have hf := hr.1
    rw [hs.ownv j f (by rwa [Block.fams, List.getElem?_append_left hj] at hf), famVal, aps_fam hs.sem (good_ind hs.sem) hr.1 hx,
      mem_coll_ind hs.sem hr.1 hx]
    exact ind_intro hs.sem hr
  · have h1 := fieldsSat_transfer hs.sem hr.1 hr.2 (good_ind hs.sem) (good_mems hs.sem (reals_ok hs)) hr.3
      fun p a γ j' is x ha hra hx ys hy _ => hrec p a γ j' is x ha hra hx ys hy
    rw [famVals_mems hs.sem (reals_ok hs)] at h1
    rw [hr.4, hr.5]; exact (reals_ctor hs hj hr.1 hr.2 h1).1

/-- Family `j` is the type that it stands for. -/
def Real (B : Block) (I : Itp M) (v : Nat → Nat) (ρ : Nat → M.V) (j : Nat) : Prop :=
  ∀ f, B.fams[j]? = some f → val I v (f.at B f.name) ρ = famVal I v B ρ j f

theorem real_of_sub {j : Nat} {f : Family} (hf : B.fams[j]? = some f)
    (h : ∀ xs t, TelSat I v ρ f.indices xs → t ∈ aps (val I v (f.at B f.name) ρ) xs → Ind I v B ρ j xs t) : Real B I v ρ j := by
  intro f' hf'
  cases hf.symm.trans hf'
  have h1 := (reals_ok hs).2 j f _ hf (reals_vals.2 j f hf)
  rw [← lamT_eta h1]
  refine lamT_congr fun xs hx => ext' (U_Ty hs.sem.lvl_le (aps_mem h1 hx)) (coll_ind_Ty hs.sem hf hx) fun t =>
    ⟨fun ht => (mem_coll_ind hs.sem hf hx).2 (h xs t hx ht), fun ht => ?_⟩
  obtain ⟨F, h2, h3⟩ := ind_reals hs ((mem_coll_ind hs.sem hf hx).1 ht)
  cases (reals_vals.2 j f hf).symm.trans h2
  exact h3

theorem real_empty {j : Nat} (h : ¬ HasIdx B I v ρ j) : Real B I v ρ j := fun f hf =>
  real_of_sub hs hf (fun xs _ hx _ => (h ⟨f, hf, xs, hx⟩).elim) f hf
end
end OwnTheory
