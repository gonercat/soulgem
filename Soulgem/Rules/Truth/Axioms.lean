module

public import Soulgem.Rules.Truth.EnvStep
public import Soulgem.Rules.ThreeAxioms

/-! The three axioms. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model
open Inj TE

universe u

section
variable [Bd] {𝓘 : Itps.{u}} {B : Block} (hb : BlockAt 𝓘 B) {j : Nat} {f : Family} (hf : B.own[j]? = some f)
  (ho : f.outer = none)
include hb hf ho

/-- A declared type applied to all its arguments. -/
theorem type_sem (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) : Ev fun M => ∀ (ρ : Nat → M.V) ps xs, TelSat (𝓘 M) v ρ B.params ps →
    TelSat (𝓘 M) v (pushes ρ ps) f.indices xs → BlockSem (𝓘 M) v B (pushes ρ ps) ∧
    Ty (aps (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) (ps ++ xs)) ∧
    ∀ t, t ∈ aps (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) (ps ++ xs) ↔ Ind (𝓘 M) v B (pushes ρ ps) j xs t := by
  refine (hb v hv).mono fun M hM ρ ps xs hp hx => ?_
  obtain ⟨hB, hA⟩ := (hM ρ).2 ps hp
  have h1 := fam_app hB hA (own_get hf) hx
  have e : val (𝓘 M) v (f.at B f.name) (pushes ρ ps) = aps (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) ps := by
    rw [Family.at, ho]
    show val _ _ (Term.apps _ _) _ = _
    rw [val_apps, val_vars0 hp.length.symm]; rfl
  rw [aps_append, ← e, h1]
  exact ⟨hB, coll_ind_Ty hB (own_get hf) hx, fun t => mem_coll_ind hB (own_get hf) hx⟩
end

/-- `Eq` holds between equal elements only. -/
def EqSem (M : Model.{u}) (I : Itp M) (k : Nat) : Prop := ∀ α a b : M.V, α ∈ U k → a ∈ α → b ∈ α →
  Ty (aps (I `Eq [k]) [α, a, b]) ∧ ∀ t, t ∈ aps (I `Eq [k]) [α, a, b] ↔ t = empty ∧ a = b

theorem ctorVal_prop {M : Model.{u}} {v : Nat → Nat} {B : Block} {k : Nat} {fs : List M.V} (h : B.level = .zero) :
    ctorVal v B k fs = empty := by
  rw [ctorVal, h]; exact ite_eq_left rfl

theorem eq_sem [Bd] {𝓘 : Itps.{u}} (hb : BlockAt 𝓘 eqBlock) (k : Nat) (hv : Room (Bd.H (blockKey eqBlock)) fun _ => k) : Ev fun M => EqSem M (𝓘 M) k := by
  refine (type_sem hb (j := 0) rfl rfl (fun _ => k) hv).mono fun M hM α a b hα ha hb => ?_
  obtain ⟨hB, h1, h2⟩ := hM base [α, a] [b] ⟨α, [a], rfl, hα, a, [], rfl, ha, rfl⟩ ⟨b, [], rfl, hb, rfl⟩
  refine ⟨h1, fun t => (h2 t).trans ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨i, f, c, fs, hr⟩ := ind_elim hB ht
    have hf := hr.1; have hc := hr.2; have hi := hr.4
    cases hf
    match i, hc with
    | 0, hc =>
      cases hc
      have hl := rule_length hr
      cases List.length_eq_zero_iff.1 hl
      exact ⟨hr.5.trans (ctorVal_prop rfl), (List.cons.inj hi).1.symm⟩
  · rintro ⟨rfl, rfl⟩
    have := ind_intro hB (mk_rule hB (j := 0) (k := 0) (f := eqBlock.own[0]) (c := ⟨`Eq.refl, [], [var 0]⟩) rfl rfl (fs := []) rfl).1
    rwa [ctorVal_prop rfl] at this

theorem iff_sem [Bd] {𝓘 : Itps.{u}} {l : Nat → Level} (hb : BlockAt 𝓘 (iffBlock l)) (hv : Room (Bd.H `Iff.rec) fun _ => 0) : Ev fun M => ∀ a b : M.V, a ∈ U 0 → b ∈ U 0 →
    Ty (aps (𝓘 M `Iff []) [a, b]) ∧ ∀ t, t ∈ aps (𝓘 M `Iff []) [a, b] → a = b := by
  refine (type_sem hb (j := 0) rfl rfl (fun _ => 0) hv).mono fun M hM a b ha hb => ?_
  obtain ⟨hB, h1, h2⟩ := hM base [a, b] [] ⟨a, [b], rfl, ha, b, [], rfl, hb, rfl⟩ rfl
  refine ⟨h1, fun t ht => ?_⟩
  obtain ⟨i, f, c, fs, hr⟩ := ind_elim hB ((h2 t).1 ht)
  have hf := hr.1; have hc := hr.2; have hs := hr.3
  cases hf
  match i, hc with
  | 0, hc =>
    cases hc
    obtain ⟨g, _, rfl, hg, g', _, rfl, hg', _⟩ := hs
    have hg : g ∈ Pi a fun _ => b := hg
    have hg' : g' ∈ Pi b fun _ => a := hg'
    refine ext' (U_Ty (Nat.zero_le _) ha) (U_Ty (Nat.zero_le _) hb) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have := ap_mem_Pi hg hx
      rwa [U_zero_sub hb this, ← U_zero_sub ha hx] at this
    · have := ap_mem_Pi hg' hx
      rwa [U_zero_sub ha this, ← U_zero_sub hb hx] at this

theorem nonempty_sem [Bd] {𝓘 : Itps.{u}} {l : Nat → Level} (hb : BlockAt 𝓘 (nonemptyBlock l)) (k : Nat) (hv : Room (Bd.H `Nonempty.rec) fun _ => k) : Ev fun M => ∀ α t : M.V, α ∈ U k →
    Ty (ap (𝓘 M `Nonempty [k]) α) ∧ (t ∈ ap (𝓘 M `Nonempty [k]) α ↔ t = empty ∧ ∃ a, a ∈ α) := by
  refine (type_sem hb (j := 0) rfl rfl (fun _ => k) hv).mono fun M hM α t hα => ?_
  obtain ⟨hB, h1, h2⟩ := hM base [α] [] ⟨α, [], rfl, hα, rfl⟩ rfl
  refine ⟨h1, fun ht => ?_, ?_⟩
  · obtain ⟨i, f, c, fs, hr⟩ := ind_elim hB ((h2 t).1 ht)
    have hf := hr.1; have hc := hr.2; have hs := hr.3; have ht := hr.5
    cases hf
    match i, hc with
    | 0, hc => cases hc; obtain ⟨a, _, rfl, ha, _⟩ := hs; exact ⟨ht.trans (ctorVal_prop rfl), a, ha⟩
  · rintro ⟨rfl, a, ha⟩
    have := ind_intro hB (mk_rule hB (j := 0) (k := 0) (f := (nonemptyBlock l).own.headD default)
      (c := ⟨`Nonempty.intro, [⟨var 1, l 0, none⟩], []⟩) rfl rfl (fs := [a]) ⟨a, [], rfl, ha, rfl⟩).1
    rw [ctorVal_prop rfl] at this
    exact (h2 empty).2 this

/-- Proofs of a universal statement. -/
theorem empty_mem_Pi {M : Model.{u}} {A : M.V} {B : M.V → M.V} (hA : Ty A) (h : ∀ x ∈ A, Ty (B x) ∧ empty ∈ B x) :
    empty ∈ Pi A B :=
  Lam_empty (f := fun _ => empty) hA.1 (fun _ _ => rfl) ▸ Lam_mem_Pi hA (fun x hx => (h x hx).1) fun x hx => (h x hx).2

theorem empty_Pi {M : Model.{u}} {A : M.V} {B : M.V → M.V} (hA : Ty A) (h : ∀ x ∈ A, Ty (B x) ∧ empty ∈ B x) :
    Ty (Pi A B) ∧ empty ∈ Pi A B := ⟨Pi_Ty hA fun x hx => (h x hx).1, empty_mem_Pi hA h⟩

theorem univ_Ty {M : Model.{u}} {k : Nat} (h : k < M.N) : Ty (U k : M.V) := U_Ty (k := k + 1) h (U_mem_U h)

noncomputable def pick {M : Model.{u}} (α : M.V) : M.V := Classical.epsilon (· ∈ α)

/-- The truth value of `P`. -/
noncomputable def tv {M : Model.{u}} (P : Prop) : M.V := coll fun z => z = empty ∧ P

theorem mem_tv {M : Model.{u}} {P : Prop} {z : M.V} : z ∈ tv P ↔ z = empty ∧ P :=
  mem_coll (Nat.le_refl _) <|
    (Raw.small_one (Nat.le_refl M.N) (Top.empty (M := M))).sub (Nat.le_refl _) fun _ (h : _ = empty ∧ P) => h.1

theorem tv_mem {M : Model.{u}} {P : Prop} : (tv P : M.V) ∈ U 0 :=
  small_mem_U (k := 0) (Nat.zero_le _) (fun _ h => h.1) fun _ _ h h' _ => by rw [h.1, h'.1]

section
variable [Bd] {Q : (M : Model.{u}) → Itp M → Prop} {E : Env} {𝓘 : Itps.{u}} (h : Holds Q E 𝓘)
  (hT : TypedEnv Bd.base E) (hK : Keys Bd.base E) {c : Name} (hb : Below Bd.base E (Bd.base c))
include h hT hK hb

theorem holds_propext (hA : ConstTyped (bdS 0 E) ⟨c, 0, propextType⟩) (he : .induct eqBlock ∈ E) (hi : Declares E iffBlock)
    (hn : ((Env.consts (.axiom c 0 propextType :: E)).map (·.name)).Nodup) :
    ∃ 𝓘', Holds Q (.axiom c 0 propextType :: E) 𝓘' := by
  have hb' := Nat.add_le_add_right (hb.iff hi) 2
  obtain ⟨_, hi⟩ := hi
  refine ⟨_, holds_axiom h hT hK hA (fun _ _ => empty) (fun 𝓘' hE v hf => ?_) (fun _ _ => .empty) hn⟩
  refine (((eq_sem (hE.blocks _ he) 1 ((hf.mono (Nat.add_le_add_right (hb.eq he) 2)).const 0 (Nat.le_max_left ..))).and
    (iff_sem (hE.blocks _ hi) ((hf.mono hb').const 0 (Nat.zero_le _)))).and (Ev.height (n := 1) (by have := hf.var 0; omega))).mono fun M hM ρ v' _ => ?_
  have h0 := univ_Ty (M := M) (k := 0) hM.2
  refine (empty_Pi h0 fun a ha => empty_Pi h0 fun b hb => ?_).2
  obtain ⟨h1, h2⟩ := hM.1.2 a b ha hb
  refine empty_Pi h1 fun t ht => ?_
  obtain ⟨h3, h4⟩ := hM.1.1 (U 0) a b (U_mem_U hM.2) ha hb
  exact ⟨h3, (h4 empty).2 ⟨rfl, h2 t ht⟩⟩

theorem holds_choice (hA : ConstTyped (bdS 0 E) ⟨c, 1, choiceType⟩) (hi : Declares E nonemptyBlock)
    (hn : ((Env.consts (.axiom c 1 choiceType :: E)).map (·.name)).Nodup) :
    ∃ 𝓘', Holds Q (.axiom c 1 choiceType :: E) 𝓘' := by
  have hb' := Nat.add_le_add_right (hb.nonempty hi) 2
  obtain ⟨_, hi⟩ := hi
  refine ⟨_, holds_axiom h hT hK hA (fun M v => Lam (U (v 0)) fun α => Lam (tv (∃ a, a ∈ α)) fun _ => pick α) (fun 𝓘' hE v hf => ?_) (fun _ _ => top_Lam _ _) hn⟩
  refine ((nonempty_sem (hE.blocks _ hi) (v 0) ((hf.mono hb').const 0 (Nat.le_max_right ..))).and
    (Ev.height (n := v 0 + 1) (by have := hf.var 0; omega))).mono fun M hM ρ v' hv => ?_
  rw [hv 0 Nat.zero_lt_one]
  have hα {α : M.V} (h : α ∈ U (v 0)) : Ty α := U_Ty (Nat.le_of_succ_le hM.2) h
  have e {α : M.V} (h : α ∈ U (v 0)) : tv (∃ a, a ∈ α) = ap (𝓘' M `Nonempty [v 0]) α :=
    ext' (U_Ty (Nat.zero_le _) tv_mem) (hM.1 α empty h).1 fun t => mem_tv.trans (hM.1 α t h).2.symm
  refine Lam_mem_Pi (univ_Ty hM.2) (fun α h => Pi_Ty (hM.1 α empty h).1 fun _ _ => hα h) fun α h => ?_
  rw [e h]
  exact Lam_mem_Pi (hM.1 α empty h).1 (fun _ _ => hα h) fun t ht => Classical.epsilon_spec (((hM.1 α t h).2.1 ht).2)

end

end OwnTheory
