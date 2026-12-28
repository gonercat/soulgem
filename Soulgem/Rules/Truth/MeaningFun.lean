module

public import Soulgem.Rules.Truth.Meaning
public import Soulgem.Rules.Truth.Height
public import Soulgem.Rules.Connect.Trans
public import Soulgem.Statement.Usual

/-! Proved sentences of the claim are true. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Model
open Port (tm)
open Soulgem (Var Tm NoWord Vals Plain underBinder)
open Lean (Name)

universe u

/-! ### The sets of the simple types hold all functions -/

instance _root_.Soulgem.Ty.nonempty : (a : Soulgem.Ty) → Nonempty a.El
  | .prop => ⟨True⟩
  | .nat => ⟨0⟩
  | .fn _ b => b.nonempty.elim fun y => ⟨fun _ => y⟩

theorem tv_congr_iff {M : Model.{u}} {P Q : Prop} : (tv P : M.V) = tv Q ↔ P = Q :=
  ⟨fun h => propext ⟨fun hp => (mem_tv.1 (h ▸ mem_tv.2 ⟨rfl, hp⟩)).2, fun hq => (mem_tv.1 (h ▸ mem_tv.2 ⟨rfl, hq⟩)).2⟩, congrArg _⟩

theorem eq_tv {M : Model.{u}} {x : M.V} {P : Prop} (hx : x ∈ U 0) (h : empty ∈ x ↔ P) : x = tv P :=
  ext' (U_Ty (Nat.zero_le _) hx) (U_Ty (Nat.zero_le _) tv_mem) fun y => ⟨fun hy => mem_tv.2 (have e := U_zero_sub hx hy; ⟨e, h.1 (e ▸ hy)⟩), fun hy => by
    obtain ⟨rfl, hp⟩ := mem_tv.1 hy; exact h.2 hp⟩

theorem Pi_tv {M : Model.{u}} {k : Nat} (hk : k ≤ M.N) {A : M.V} {P : M.V → Prop} (hA : A ∈ U k) :
    Pi A (fun x => tv (P x)) = tv (∀ x ∈ A, P x) :=
  eq_tv (Pi_mem_U (a := k) (b := 0) hk (Nat.zero_le _) hA fun _ _ => tv_mem)
    ⟨fun h _ hx => (mem_tv.1 (ap_mem_Pi (B := fun x => tv (P x)) h hx)).2,
      fun h => empty_mem_Pi (U_Ty hk hA) fun x hx => ⟨U_Ty (Nat.zero_le _) tv_mem, mem_tv.2 ⟨rfl, h x hx⟩⟩⟩

theorem prop_iff {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {B : Block} {ρ : Nat → M.V} (hB : BlockSem I v B ρ) (hl : B.level = .zero)
    {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {xs : List M.V} {t : M.V} : Ind I v B ρ j xs t ↔ t = empty ∧
      ∃ (k : Nat) (c : Ctor) (fs : List M.V), f.ctors[k]? = some c ∧ FieldsSat I v ρ (famVals I v B ρ (Ind I v B ρ)) c c.fields.length fs ∧
        xs = c.indices.map (val I v · (pushes ρ fs)) := by
  constructor
  · intro ht
    obtain ⟨k, f', c, fs, hr⟩ := ind_elim hB ht
    cases hf.symm.trans hr.1
    exact ⟨hr.5.trans (ctorVal_prop hl), k, c, fs, hr.2, hr.3, hr.4⟩
  · rintro ⟨rfl, k, c, fs, hc, hs, rfl⟩
    have := ind_intro hB (mk_rule hB hf hc hs).1
    rwa [ctorVal_prop hl] at this

/-- The value of an inductive proposition. -/
theorem prop_value [Bd] {𝓘 : Itps.{u}} {B : Block} (hb : BlockAt 𝓘 B) (hl : B.level = .zero) {f : Family}
    (hf : B.own[0]? = some f) (ho : f.outer = none) (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) :
    Ev fun M => ∀ ps xs, TelSat (𝓘 M) v base B.params ps → TelSat (𝓘 M) v (pushes base ps) f.indices xs →
      BlockSem (𝓘 M) v B (pushes base ps) ∧
      aps (𝓘 M f.name ((Level.params B.univs).map (·.eval v))) (ps ++ xs) = tv (Ind (𝓘 M) v B (pushes base ps) 0 xs empty) := by
  refine (type_sem hb hf ho v hv).mono fun M hM ps xs hp hx => ?_
  obtain ⟨hB, h1, h2⟩ := hM base ps xs hp hx
  refine ⟨hB, ext' h1 (U_Ty (Nat.zero_le _) tv_mem) fun t => (h2 t).trans ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨rfl, _⟩ := (prop_iff hB hl (own_get hf)).1 ht
    exact mem_tv.2 ⟨rfl, ht⟩
  · obtain ⟨rfl, h⟩ := mem_tv.1 ht; exact h

theorem mem_tv' {M : Model.{u}} {P : Prop} {x : M.V} (h : x ∈ (tv P : M.V)) : P := (mem_tv.1 h).2

theorem false_sem [Bd] {𝓘 : Itps.{u}} (hb : BlockAt 𝓘 falseBlock) (h0 : Room (Bd.H `False.rec) fun _ => 0) : Ev fun M => 𝓘 M `False [] = tv False := by
  refine (prop_value hb rfl (f := falseBlock.own[0]) rfl rfl _ h0).mono fun M hM => ?_
  obtain ⟨hB, e⟩ := hM [] [] rfl rfl
  refine e.trans (tv_congr_iff.2 (propext ⟨fun h => ?_, False.elim⟩))
  obtain ⟨_, k, c, fs, hc, _⟩ := (prop_iff hB rfl rfl).1 h
  cases hc

/-! ### The constants of a sentence -/

def natNames : List Name := [`Nat, `Nat.zero, `Nat.succ, `Nat.rec]

/-- If a sentence can use the constant `c`, then `E` declares it as the library does, and the budget `m` reaches its meaning. -/
def Known (H : Name → Nat) (m : Nat) (E : Env) (c : Name) : Prop :=
  (c ∈ natNames → Declares E natBlock ∧ H `Nat.rec ≤ m) ∧ (c = `Eq → .induct eqBlock ∈ E ∧ H `Eq.rec ≤ m) ∧ (c = `False → .induct falseBlock ∈ E ∧ H `False.rec ≤ m)

def Sem (M : Model.{u}) (I : Itp M) (c : Name) : Prop :=
  (c ∈ natNames → NatSem M I) ∧ (c = `Eq → EqSem M I 1) ∧ (c = `False → I `False [] = tv False)

theorem known_sem [Bd] {m : Nat} {E : Env} {𝓘 : Itps.{u}} (hb : ∀ B, .induct B ∈ E → BlockAt 𝓘 B) (h0 : Room m fun _ => 0) (hm : Models E 𝓘) {c : Name} (h : Known Bd.H m E c) :
    Ev fun M => Sem M (𝓘 M) c := by
  by_cases h1 : c ∈ natNames
  · obtain ⟨⟨_, hE⟩, hk⟩ := h.1 h1
    refine (nat_sem hm (hb _ hE) (h0.mono hk) hE).mono fun M hM => ⟨fun _ => hM, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h1 (by simp [natNames])
  by_cases h2 : c = `Eq
  · obtain ⟨hE, hk⟩ := h.2.1 h2
    exact (eq_sem (hb _ hE) 1 ((h0.mono hk).const 0 (Nat.le_max_left ..))).mono fun M hM => ⟨fun h => absurd h h1, fun _ => hM, fun h => absurd (h2.symm.trans h) (by simp)⟩
  by_cases h3 : c = `False
  · obtain ⟨hE, hk⟩ := h.2.2 h3
    exact (false_sem (hb _ hE) (h0.mono hk)).mono fun M hM => ⟨fun h => absurd h h1, fun h => absurd h h2, fun _ => hM⟩
  exact .of_all fun M => ⟨fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3⟩

end OwnTheory

namespace Soulgem.Ty

open OwnTheory OwnTheory.Model
open LeanRules LeanRules.Term
open Port (tm)

universe u

section
variable {M : Model.{u}} (I : Itp M)

noncomputable def set : Soulgem.Ty → M.V
  | .prop => U 0
  | .nat => I `Nat []
  | .fn a b => Pi a.set fun _ => b.set

/-- The set for a value; at a function type, the graph of the function. -/
noncomputable def code : (a : Soulgem.Ty) → a.El → M.V
  | .prop, p => tv p
  | .nat, k => natVal I k
  | .fn a b, f => Lam (a.set I) fun x => b.code (f (@Classical.epsilon _ a.nonempty fun d => a.code d = x))
end

/-- The numbers are as they should be if `a` contains them. -/
def OK (M : Model.{u}) (I : Itp M) : Soulgem.Ty → Prop
  | .prop => True
  | .nat => NatSem M I
  | .fn a b => a.OK M I ∧ b.OK M I

variable {M : Model.{u}} {I : Itp M}

theorem ok : {a : Soulgem.Ty} → (∀ c ∈ a.enc.uses, Sem M I c) → a.OK M I
  | .prop, _ => trivial
  | .nat, h => (h _ (.head _)).1 (.head _)
  | .fn _ _, h => ⟨ok fun l hl => h l (List.mem_append_left _ hl), ok fun l hl => h l (List.mem_append_right _ hl)⟩

theorem val_enc (v : Nat → Nat) (a : Soulgem.Ty) {ps : List Name} {ρ : Nat → M.V} : val I v (tm ps a.enc) ρ = a.set I := by
  induction a generalizing ρ with
  | prop => rfl
  | nat => rfl
  | fn a b iha ihb => exact Pi_congr iha fun _ _ => ihb

variable (hN : 2 ≤ M.N)
include hN

theorem set_mem {a : Soulgem.Ty} (h : a.OK M I) : a.set I ∈ U 1 := by
  induction a with
  | prop => exact U_mem_U (by omega)
  | nat => exact h.ty
  | fn a b iha ihb => exact Pi_mem_U (a := 1) (b := 1) (by omega) (by omega) (iha h.1) fun _ _ => ihb h.2

theorem set_Ty {a : Soulgem.Ty} (h : a.OK M I) : Model.Ty (a.set I) := U_Ty (Nat.le_of_succ_le hN) (set_mem hN h)

/-- The values of a type are, one to one, the elements of its set. -/
theorem code_bij {a : Soulgem.Ty} (h : a.OK M I) : (∀ d, a.code I d ∈ a.set I) ∧ (∀ d d', a.code I d = a.code I d' → d = d') ∧
    ∀ x ∈ a.set I, ∃ d, a.code I d = x := by
  induction a with
  | prop =>
    refine ⟨fun _ => tv_mem, fun _ _ => tv_congr_iff.1, fun x hx => ⟨empty ∈ x, (eq_tv hx .rfl).symm⟩⟩
  | nat => exact ⟨num_mem_nat h, h.inj, fun x hx => ((h.mem x).1 hx).imp fun _ => .symm⟩
  | fn a b iha ihb =>
    obtain ⟨a1, a2, a3⟩ := iha h.1
    obtain ⟨b1, b2, b3⟩ := ihb h.2
    have ta := set_Ty hN h.1
    have tb := set_Ty hN h.2
    have dec (d : a.El) : @Classical.epsilon _ a.nonempty (fun d' => a.code I d' = a.code I d) = d :=
      a2 _ _ (Classical.epsilon_spec (p := fun d' => a.code I d' = a.code I d) ⟨d, rfl⟩)
    have app (f : a.El → b.El) (d : a.El) : ap (code I (.fn a b) f) (a.code I d) = b.code I (f d) :=
      (ap_Lam ta.1 (fun _ _ => .of_mem (b1 _) tb.1) (a1 d)).trans (by rw [dec])
    refine ⟨fun f => Lam_mem_Pi ta (fun _ _ => tb) fun _ _ => b1 _, fun f g e => funext fun d => b2 _ _ ?_, fun g hg => ?_⟩
    · rw [← app, ← app, e]
    · have hg' (d : a.El) : ∃ y, b.code I y = ap g (a.code I d) := b3 _ (ap_mem_Pi hg (a1 d))
      refine ⟨fun d => (hg' d).choose, (Lam_congr rfl fun x hx => ?_).trans (Pi_eta hg)⟩
      obtain ⟨d, rfl⟩ := a3 x hx
      rw [(hg' _).choose_spec, dec]

theorem ap_code {a b : Soulgem.Ty} (ha : a.OK M I) (hb : b.OK M I) (f : a.El → b.El) (d : a.El) : ap (code I (.fn a b) f) (a.code I d) = b.code I (f d) := by
  obtain ⟨a1, a2, _⟩ := code_bij hN ha
  refine (ap_Lam (set_Ty hN ha).1 (fun _ _ => .of_mem ((code_bij hN hb).1 _) (set_Ty hN hb).1) (a1 d)).trans ?_
  rw [a2 _ _ (Classical.epsilon_spec (p := fun d' => a.code I d' = a.code I d) ⟨d, rfl⟩)]

end Soulgem.Ty

namespace OwnTheory

open LeanRules LeanRules.Term
open Model
open Port (tm)
open Soulgem (Var Tm NoWord Vals Plain underBinder)
open Lean (Name)

universe u

section
variable {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {ps : List Name}

/-- `ρ` gives the variables, sent by `σ`, the sets of the values `e`. -/
def SRep (I : Itp M) {Γ : List Soulgem.Ty} (σ : Nat → Nat) (e : Vals Γ) (ρ : Nat → M.V) : Prop := ∀ a (i : Var Γ a), ρ (σ i.index) = a.code I (e a i)

theorem SRep.push {Γ : List Soulgem.Ty} {σ : Nat → Nat} {e : Vals Γ} {ρ : Nat → M.V} (h : SRep I σ e ρ) {a : Soulgem.Ty} (d : a.El) :
    SRep I (underBinder σ) (e.cons d) (push (a.code I d) ρ) := fun _ i => match i with
  | .here => rfl
  | .there i => h _ i

theorem push_ok {Γ : List Soulgem.Ty} {a : Soulgem.Ty} (ha : a.OK M I) (hΓ : ∀ b, Var Γ b → b.OK M I) : ∀ b, Var (a :: Γ) b → b.OK M I
  | _, .here => ha
  | _, .there i => hΓ _ i

/-- A term has no types but those of its variables and those that it uses. -/
theorem ty_ok {Γ : List Soulgem.Ty} {a : Soulgem.Ty} (t : Tm NoWord Γ a) (hΓ : ∀ b, Var Γ b → b.OK M I) : ∀ σ, (∀ c ∈ (t.enc σ).uses, Sem M I c) → a.OK M I := by
  induction t with
  | un w | bin w => cases w
  | var i => exact fun _ _ => hΓ _ i
  | app f t ihf _ => exact fun σ hL => (ihf hΓ σ fun l hl => hL l (List.mem_append_left _ hl)).2
  | lam t ih =>
    intro σ hL
    have ha := Soulgem.Ty.ok fun l hl => hL l (List.mem_append_left _ hl)
    exact ⟨ha, ih (push_ok ha hΓ) _ fun l hl => hL l (List.mem_append_right _ hl)⟩
  | zero => exact fun σ hL => (hL `Nat.zero (.head _)).1 (by simp [natNames])
  | succ => exact fun σ hL => (hL `Nat.succ (.head _)).1 (by simp [natNames])
  | natRec => exact fun σ hL => Soulgem.Ty.ok fun l hl => hL l (by simp [Tm.enc, Soulgem.Tree.uses, hl])
  | _ => exact fun _ _ => trivial

theorem imp_val {A B : Term} {ρ : Nat → M.V} {P Q : Prop} (hA : val I v A ρ = tv P) (hB : ∀ x, val I v B (push x ρ) = tv Q) : val I v (pi A B) ρ = tv (P → Q) :=
  (Pi_congr hA fun x _ => hB x).trans ((Pi_tv (Nat.zero_le _) tv_mem).trans (tv_congr_iff.2
    (propext ⟨fun h hp => h empty (mem_tv.2 ⟨rfl, hp⟩), fun h _ hx => h (mem_tv' hx)⟩)))

variable (hN : 2 ≤ M.N)
include hN

theorem all_val {a : Soulgem.Ty} (ho : a.OK M I) {B : Term} {ρ : Nat → M.V} {P : a.El → Prop} (h : ∀ d, val I v B (push (a.code I d) ρ) = tv (P d)) :
    val I v (pi (tm ps a.enc) B) ρ = tv (∀ d, P d) := by
  have ha := Soulgem.Ty.code_bij hN ho
  refine (Pi_congr (B' := fun x => tv (empty ∈ val I v B (push x ρ))) (a.val_enc v) fun x hx => ?_).trans
    ((Pi_tv (Nat.le_of_succ_le hN) (Soulgem.Ty.set_mem hN ho)).trans (tv_congr_iff.2 (propext ⟨fun h' d => ?_, fun h' x hx => ?_⟩)))
  · rw [a.val_enc v] at hx
    obtain ⟨d, rfl⟩ := ha.2.2 x hx
    exact eq_tv (by rw [h d]; exact tv_mem) .rfl
  · grind [mem_tv']
  · obtain ⟨d, rfl⟩ := ha.2.2 x hx
    rw [h d]; exact mem_tv.2 ⟨rfl, h' d⟩

/-- The set of a term is the set of its meaning. -/
theorem tm_val {Γ : List Soulgem.Ty} {a : Soulgem.Ty} (t : Tm NoWord Γ a) (hΓ : ∀ b, Var Γ b → b.OK M I) : ∀ σ, (∀ c ∈ (t.enc σ).uses, Sem M I c) →
    ∀ {e : Vals Γ} {ρ : Nat → M.V}, SRep I σ e ρ → val I v (tm ps (t.enc σ)) ρ = a.code I (t.eval NoWord.eval e) := by
  induction t with
  | un w | bin w => cases w
  | var i => exact fun _ _ _ _ hr => hr _ i
  | app f t ihf iht =>
    intro σ hL e ρ hr
    have h := ty_ok f hΓ σ fun l hl => hL l (List.mem_append_left _ hl)
    exact (congr (congrArg ap (ihf hΓ σ (fun l hl => hL l (List.mem_append_left _ hl)) hr))
      (iht hΓ σ (fun l hl => hL l (List.mem_append_right _ hl)) hr)).trans (Soulgem.Ty.ap_code hN h.1 h.2 _ _)
  | @lam Γ a b t ih =>
    intro σ hL e ρ hr
    have ha := Soulgem.Ty.ok fun l hl => hL l (List.mem_append_left _ hl)
    refine Lam_congr (a.val_enc v) fun x hx => ?_
    rw [a.val_enc v] at hx
    obtain ⟨d, rfl⟩ := (Soulgem.Ty.code_bij hN ha).2.2 x hx
    rw [ih (push_ok ha hΓ) _ (fun l hl => hL l (List.mem_append_right _ hl)) (hr.push d),
      Classical.epsilon_spec (p := fun d' => a.code I d' = a.code I d) ⟨d, rfl⟩ |> (Soulgem.Ty.code_bij hN ha).2.1 _ _]
    rfl
  | zero => exact fun _ _ _ _ _ => rfl
  | succ t ih => exact fun σ hL _ _ hr => congrArg (ap _) (ih hΓ σ (fun l hl => hL l (.tail _ hl)) hr)
  | @natRec Γ a z s t ihz ihs iht =>
    intro σ hL e ρ hr
    have hL (c : Name) (hc : c = `Nat.rec ∨ c ∈ a.enc.uses ∨ c ∈ (z.enc σ).uses ∨ c ∈ (s.enc σ).uses ∨ c ∈ (t.enc σ).uses) : Sem M I c := hL c (by
      rcases hc with h | h | h | h | h <;> simp [Tm.enc, Soulgem.Tree.uses, h])
    have h : NatSem M I := (hL _ (.inl rfl)).1 (by simp [natNames])
    have hω := U_Ty (Nat.le_of_succ_le hN) h.ty
    have ho : a.OK M I := Soulgem.Ty.ok fun l hl => hL l (.inr (.inl hl))
    have ihz := ihz hΓ σ (fun l hl => hL l (.inr (.inr (.inl hl)))) hr
    have ihs := ihs hΓ σ (fun l hl => hL l (.inr (.inr (.inr (.inl hl))))) hr
    have iht := iht hΓ σ (fun l hl => hL l (.inr (.inr (.inr (.inr hl))))) hr
    have hS := Soulgem.Ty.set_mem hN ho
    have ha := Soulgem.Ty.set_Ty hN ho
    let C : M.V := Lam (I `Nat []) fun x => val I v (tm ps a.enc) (push x ρ)
    have hC {x : M.V} (hx : x ∈ I `Nat []) : ap C x = a.set I :=
      (ap_Lam hω.1 (fun _ _ => by rw [a.val_enc]; exact ha.1) hx).trans (a.val_enc v)
    have hsucc {x : M.V} (hx : x ∈ I `Nat []) : ap (I `Nat.succ []) x ∈ I `Nat [] := by
      obtain ⟨n, rfl⟩ := (h.mem _).1 hx; exact num_mem_nat h (n + 1)
    obtain ⟨r0, rs⟩ := h.recr C (val I v (tm ps (z.enc σ)) ρ) (val I v (tm ps (s.enc σ)) ρ)
      (Lam_mem_Pi hω (fun _ _ => univ_Ty hN) fun _ _ => by rw [a.val_enc]; exact hS)
      (by rw [hC (num_mem_nat h 0), ihz]; exact (Soulgem.Ty.code_bij hN ho).1 _) (by
        rw [ihs]
        have := (Soulgem.Ty.code_bij (a := .fn .nat (.fn a a)) hN ⟨h, ho, ho⟩).1 (s.eval NoWord.eval e)
        rwa [Pi_congr rfl fun n hn => (Pi_congr (hC hn) fun _ _ => hC (hsucc hn))])
    show aps (I `Nat.rec [1]) [C, val I v (tm ps (z.enc σ)) ρ, val I v (tm ps (s.enc σ)) ρ, val I v (tm ps (t.enc σ)) ρ] =
      a.code I ((t.eval NoWord.eval e).rec (z.eval NoWord.eval e) (s.eval NoWord.eval e))
    rw [iht]
    show aps (I `Nat.rec [1]) [C, val I v (tm ps (z.enc σ)) ρ, val I v (tm ps (s.enc σ)) ρ, natVal I (t.eval NoWord.eval e)] = _
    induction t.eval NoWord.eval e with
    | zero => exact r0.trans (ihz)
    | succ k ih =>
      rw [rs k, ih, ihs]
      exact (congrArg (ap · _) (Soulgem.Ty.ap_code hN (a := .nat) (b := .fn a a) h ⟨ho, ho⟩ (s.eval NoWord.eval e) k)).trans (Soulgem.Ty.ap_code hN ho ho _ _)
  | false => exact fun _ hL _ _ _ => (hL _ (.head _)).2.2 rfl
  | not p ih =>
    exact fun σ hL e ρ hr => imp_val (ih hΓ σ (fun l hl => hL l (List.mem_append_left _ hl)) hr) fun _ => (hL _ (List.mem_append_right _ (.head _))).2.2 rfl
  | imp p q ihp ihq =>
    exact fun σ hL e ρ hr => imp_val (ihp hΓ σ (fun l hl => hL l (List.mem_append_left _ hl)) hr) fun _ => ihq hΓ _ (fun l hl => hL l (List.mem_append_right _ hl)) hr
  | all a p ih =>
    intro σ hL e ρ hr
    have ho := Soulgem.Ty.ok fun l hl => hL l (List.mem_append_left _ hl)
    exact all_val hN ho fun d => ih (push_ok ho hΓ) _ (fun l hl => hL l (List.mem_append_right _ hl)) (hr.push d)
  | ex a p ih =>
    intro σ hL e ρ hr
    have hf (ρ : Nat → M.V) : val I v (const `False []) ρ = tv False := (hL _ (List.mem_append_right _ (.head _))).2.2 rfl
    have hL l hl := hL l (List.mem_append_left _ hl)
    have ho := Soulgem.Ty.ok fun l hl => hL l (List.mem_append_left _ hl)
    show val I v (pi (pi (tm ps a.enc) (pi (tm ps (p.enc (underBinder σ))) (const `False []))) (const `False [])) ρ = _
    refine (imp_val (all_val hN ho fun d => imp_val (ih (push_ok ho hΓ) _
      (fun l hl => hL l (List.mem_append_right _ (List.mem_append_left _ hl))) (hr.push d)) fun _ => hf _) fun _ => hf _).trans (tv_congr_iff.2 (propext ?_))
    exact ⟨fun h => Classical.byContradiction fun k => h fun x hx => k ⟨x, hx⟩, fun ⟨x, h⟩ k => k x h⟩
  | @eq Γ a s t ihs iht =>
    intro σ hL e ρ hr
    have hL (c : Name) (hc : c = `Eq ∨ c ∈ a.enc.uses ∨ c ∈ (s.enc σ).uses ∨ c ∈ (t.enc σ).uses) : Sem M I c := hL c (by
      rcases hc with h | h | h | h <;> simp [Tm.enc, Soulgem.Tree.uses, h])
    have ho : a.OK M I := Soulgem.Ty.ok fun l hl => hL l (.inr (.inl hl))
    have ha := Soulgem.Ty.code_bij hN ho
    have h1 := (hL _ (.inl rfl)).2.1 rfl _ _ _ (Soulgem.Ty.set_mem hN ho) (ha.1 (s.eval NoWord.eval e)) (ha.1 (t.eval NoWord.eval e))
    show aps (I `Eq [1]) [val I v (tm ps a.enc) ρ, val I v (tm ps (s.enc σ)) ρ, val I v (tm ps (t.enc σ)) ρ] = _
    rw [a.val_enc, ihs hΓ σ (fun l hl => hL l (.inr (.inr (.inl hl)))) hr, iht hΓ σ (fun l hl => hL l (.inr (.inr (.inr hl)))) hr]
    refine (ext' h1.1 (U_Ty (Nat.zero_le _) tv_mem) fun y => (h1.2 y).trans mem_tv.symm).trans (tv_congr_iff.2 (propext ⟨ha.2.1 _ _, congrArg _⟩))
end

/-- The sentences of the claim that are proved within a budget of `B - 3` are true. -/
def TrueUpTo (B : Nat) : Prop := ∀ (H : Name → Nat) (m : Nat) (E : Env) (o : Bool), E.WF o → StdAxioms E → Costs H E → m + 3 ≤ B →
  ∀ (n : Nat) (ps : List Name) (φ : Plain), (∀ c ∈ φ.tree.uses, Known H m E c) → (∃ e, HTb H m E n [] e (tm ps φ.tree)) → φ.Holds

/-- `TrueUpTo` for typed equality. -/
def TrueJ (B : Nat) : Prop := ∀ (H : Name → Nat) (m : Nat) (E : Env), TE.Steps H E → Lows H E → StdAxioms E → m + 3 ≤ B →
  ∀ (n : Nat) (ps : List Name) (φ : Plain), (∀ c ∈ φ.tree.uses, Known (H · + 2) m E c) → (∃ e, Inj.J (TE.sg H m E) n [] e e (tm ps φ.tree)) → φ.Holds

theorem HasHeight.true {B : Nat} : HasHeight.{u} B → TrueJ B := by
  rintro ⟨M, hB⟩ H m E hE hl ha hM n ps φ hk ⟨t, h⟩
  let _ : Bd := ⟨m + 3, H⟩
  obtain ⟨𝓘, hI⟩ := exists_model.{u} hE hl ha
  have hm := hI 𝓘 fun _ _ _ _ => rfl
  have hv : Room m fun _ => 0 := room_zero (Nat.le_refl _)
  obtain ⟨h1, h2⟩ := ((sound hm.models (fun _ => 0) hv hE.keys h).and (Ev.height (n := 2) (by have := hv.var 0; omega))) M (Nat.le_trans hM hB)
  have h5 := tm_val h2 φ nofun id (fun c hc => known_sem hm.blocks hv hm.models (hk c hc) M (Nat.le_trans hM hB)) (v := fun _ => 0) (ps := ps) (e := .nil) (ρ := base) nofun
  exact mem_tv' (h5 ▸ (h1 base sat_nil).2.1)

end OwnTheory
