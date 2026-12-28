module

public import Soulgem.Rules.Truth.Axioms

/-! Quotients as sets of equivalence classes. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model
open Inj TE

universe u

section
variable {M : Model.{u}}

def RelOf (α r a b : M.V) : Prop := a ∈ α ∧ b ∈ α ∧ empty ∈ ap (ap r a) b

inductive Conn (R : M.V → M.V → Prop) : M.V → M.V → Prop
  | rel {a b} : R a b → Conn R a b
  | refl {a} : Conn R a a
  | symm {a b} : Conn R a b → Conn R b a
  | trans {a b c} : Conn R a b → Conn R b c → Conn R a c

/-- A chosen member of the class of `a`. -/
noncomputable def cls (α r a : M.V) : M.V := Classical.epsilon fun b => b ∈ α ∧ Conn (RelOf α r) a b
noncomputable def quotSet (α r : M.V) : M.V := coll fun q => ∃ a ∈ α, q = cls α r a
noncomputable def liftFn (α r f q : M.V) : M.V := Classical.epsilon fun y => ∃ a ∈ α, q = cls α r a ∧ y = ap f a
noncomputable def relSet (α : M.V) : M.V := Pi α fun _ => Pi α fun _ => U 0

theorem relSet_ap {α r a b : M.V} (hr : r ∈ relSet α) (ha : a ∈ α) (hb : b ∈ α) : ap (ap r a) b ∈ (U 0 : M.V) := by
  have h : ap r a ∈ Pi α fun _ => (U 0 : M.V) := ap_mem_Pi (B := fun _ => Pi α fun _ => (U 0 : M.V)) hr ha
  exact ap_mem_Pi h hb

theorem cls_mem {α r a : M.V} (ha : a ∈ α) : cls α r a ∈ α ∧ Conn (RelOf α r) a (cls α r a) :=
  Classical.epsilon_spec (p := fun b => b ∈ α ∧ Conn (RelOf α r) a b) ⟨a, ha, .refl⟩

theorem cls_eq {α r a b : M.V} (ha : a ∈ α) (hb : b ∈ α) : cls α r a = cls α r b ↔ Conn (RelOf α r) a b := by
  constructor
  · grind [Conn.trans, cls_mem, Conn.symm]
  · intro h
    exact congrArg Classical.epsilon (funext fun c => propext (and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩))

/-- The quotient of a type lies in every universe that holds the type, `Prop` included. -/
theorem quotSet_mem {α r : M.V} {k : Nat} (hk : k ≤ M.N) (hα : α ∈ U k) :
    quotSet α r ∈ U k ∧ ∀ q, q ∈ quotSet α r ↔ ∃ a ∈ α, q = cls α r a := by
  have hT := U_Ty hk hα
  have hm {q : M.V} : (∃ a ∈ α, q = cls α r a) → q ∈ α := fun ⟨_, ha, e⟩ => e ▸ (cls_mem ha).1
  have hs : SmallU k fun q => ∃ a ∈ α, q = cls α r a := by
    cases k with
    | zero => exact fun q hq => U_zero_sub hα (hm hq)
    | succ m =>
      have hle := Nat.le_of_lt hk
      exact (Raw.small_El hle (U_sub_W hk (Nat.le_refl _) hα)).sub hle fun q hq => (Raw.mem_El hT.1).1 (hm hq)
  exact ⟨small_mem_U hk hs fun y y' hy hy' => hT.2.2 y (hm hy) y' (hm hy'), fun q => mem_coll (Nat.le_refl _) (hs.small hk)⟩

/-- What the quotient constants mean. -/
structure QuotSem (I : Itp M) : Prop where
  quot : ∀ (v : Nat → Nat) ρ, I `Quot [v 0] = lamT I v ρ [sort (.param 0), Quot.rel (var 0)]
    fun xs => quotSet (xs[0]?.getD empty) (xs[1]?.getD empty)
  make : ∀ (v : Nat → Nat) ρ, I `Quot.mk [v 0] = lamT I v ρ [sort (.param 0), Quot.rel (var 0), var 1]
    fun xs => cls (xs[0]?.getD empty) (xs[1]?.getD empty) (xs[2]?.getD empty)

theorem rel_Ty {α : M.V} (h1 : 1 ≤ M.N) (hα : Ty α) : Ty (relSet α) := Pi_Ty hα fun _ _ => Pi_Ty hα fun _ _ => univ_Ty h1

section
variable {I : Itp M} (h : QuotSem I) (h1 : 1 ≤ M.N) {k : Nat} (hk : k < M.N) {α r : M.V} (hα : α ∈ U k) (hr : r ∈ relSet α)
include h h1 hk hα hr

theorem quot_app : aps (I `Quot [k]) [α, r] = quotSet α r := by
  have h2 : TelTy I (fun _ => k) base [sort (.param 0), Quot.rel (var 0)] :=
    ⟨univ_Ty hk, fun α hα => ⟨rel_Ty h1 (U_Ty (Nat.le_of_lt hk) hα), fun _ _ => trivial⟩⟩
  rw [h.quot (fun _ => k) base, aps_lamT h2 ?_ ⟨α, [r], rfl, hα, r, [], rfl, hr, rfl⟩]; rfl
  rintro _ ⟨α, _, rfl, hα, r, _, rfl, hr, rfl⟩
  exact (U_Ty (Nat.le_of_lt hk) (quotSet_mem (Nat.le_of_lt hk) hα).1).1

theorem mk_app {a : M.V} (ha : a ∈ α) : aps (I `Quot.mk [k]) [α, r, a] = cls α r a := by
  have h2 : TelTy I (fun _ => k) base [sort (.param 0), Quot.rel (var 0), var 1] :=
    ⟨univ_Ty hk, fun α hα => ⟨rel_Ty h1 (U_Ty (Nat.le_of_lt hk) hα), fun _ _ => ⟨U_Ty (Nat.le_of_lt hk) hα, fun _ _ => trivial⟩⟩⟩
  rw [h.make (fun _ => k) base, aps_lamT h2 ?_ ⟨α, [r, a], rfl, hα, r, [a], rfl, hr, a, [], rfl, ha, rfl⟩]; rfl
  rintro _ ⟨α, _, rfl, hα, r, _, rfl, hr, a, _, rfl, ha, rfl⟩
  exact .of_mem (cls_mem ha).1 (U_Ty (Nat.le_of_lt hk) hα).1
end
end

theorem quot_level {o : Bool} {v : Nat → Nat} : v 0 ≤ (if o then Level.param 0 else .max (.succ .zero) (.param 0)).eval v ∧
    (if o then Level.param 0 else .max (.succ .zero) (.param 0)).eval v ≤ Nat.max 1 (v 0) := by
  cases o
  · exact ⟨Nat.le_max_right .., Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_max_right ..⟩

theorem holds_sound [Bd] {o : Bool} {E : Env} {𝓘 : Itps.{u}} (h : Holds (fun M I => QuotSem (M := M) I) E 𝓘) (hT : TypedEnv Bd.base E) (hK : Keys Bd.base E) {c : Name} (hb : Below Bd.base E (Bd.base c))
    (hA : ConstTyped (bdS 0 E) ⟨c, 1, soundType o⟩)
    (he : .induct eqBlock ∈ E) (hq : .quot o ∈ E)
    (hn : ((Env.consts (.axiom c 1 (soundType o) :: E)).map (·.name)).Nodup) :
    ∃ 𝓘' : Itps.{u}, Holds (fun M I => QuotSem (M := M) I) (.axiom c 1 (soundType o) :: E) 𝓘' := by
  refine ⟨_, holds_axiom h hT hK hA (fun _ _ => empty) (fun 𝓘' hE v hf => ?_) (fun _ _ => .empty) hn⟩
  obtain ⟨hl, hl'⟩ := quot_level (o := o) (v := v)
  refine ((eq_sem (hE.blocks _ he) _ ((hf.mono (Nat.add_le_add_right (hb.eq he) 2)).const 0 hl')).and
    (Ev.height (n := v 0 + 1) (by have := hf.var 0; omega))).mono fun M hM ρ v' _ => ?_
  have hQ := hE.quot hq M
  have h1 : 1 ≤ M.N := by have := hM.2; omega
  have hk := Nat.le_of_lt hM.2
  refine (empty_Pi (univ_Ty hM.2) fun α hα => ?_).2
  have hT := U_Ty hk hα
  refine empty_Pi (rel_Ty h1 hT) fun r hr => empty_Pi hT fun a ha => empty_Pi hT fun b hb => ?_
  have hr0 := relSet_ap hr ha hb
  refine empty_Pi (U_Ty (Nat.zero_le _) hr0) fun t ht => ?_
  show Ty (aps (𝓘' M `Eq [(if o then Level.param 0 else .max (.succ .zero) (.param 0)).eval v]) [aps (𝓘' M `Quot [v 0]) [α, r], aps (𝓘' M `Quot.mk [v 0]) [α, r, a],
    aps (𝓘' M `Quot.mk [v 0]) [α, r, b]]) ∧ _ ∈ aps (𝓘' M `Eq [(if o then Level.param 0 else .max (.succ .zero) (.param 0)).eval v]) [aps (𝓘' M `Quot [v 0]) [α, r],
    aps (𝓘' M `Quot.mk [v 0]) [α, r, a], aps (𝓘' M `Quot.mk [v 0]) [α, r, b]]
  rw [quot_app hQ h1 hM.2 hα hr, mk_app hQ h1 hM.2 hα hr ha, mk_app hQ h1 hM.2 hα hr hb]
  obtain ⟨h2, h3⟩ := quotSet_mem (r := r) hk hα
  obtain ⟨h4, h5⟩ := hM.1 _ _ _ (U_mono (Nat.le_trans hl' (Nat.max_le.2 ⟨h1, hk⟩)) hl h2) ((h3 _).2 ⟨a, ha, rfl⟩) ((h3 _).2 ⟨b, hb, rfl⟩)
  exact ⟨h4, (h5 _).2 ⟨rfl, (cls_eq ha hb).2 (.rel ⟨ha, hb, U_zero_sub hr0 ht ▸ ht⟩)⟩⟩

end OwnTheory
