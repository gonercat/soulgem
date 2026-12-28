module

public import Soulgem.Rules.LeanRules
public import Soulgem.Rules.Heights
public import Soulgem.Rules.Truth.Codes

/-! The meaning of raw terms in a model of sets, and soundness of the two judgements. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}}

def cons (x : M.V) (ρ : Nat → M.V) : Nat → M.V
  | 0 => x
  | i + 1 => ρ i

/-- Values of the constants at values of their level parameters. -/
abbrev Itp (M : Model.{u}) := Name → List Nat → M.V

section
variable (I : Itp M)

noncomputable def natVal (n : Nat) : M.V := n.rec (I `Nat.zero []) fun _ x => ap (I `Nat.succ []) x

noncomputable def listVal (α : M.V) (xs : List M.V) : M.V :=
  xs.foldr (fun x t => ap (ap (ap (I `List.cons [0]) α) x) t) (ap (I `List.nil [0]) α)

noncomputable def litVal : Literal → M.V
  | .nat n => natVal I n
  | .str s => ap (I `String.ofList []) <|
      listVal I (I `Char []) (s.toList.map fun c => ap (I `Char.ofNat []) (natVal I c.toNat))
  | .bytes bs => ap (I `ByteArray.mk []) <| ap (ap (I `Array.mk [0]) (I `UInt8 [])) <|
      listVal I (I `UInt8 []) (bs.map fun b => ap (I `UInt8.ofNat []) (natVal I b.toNat))

noncomputable def val (v : Nat → Nat) : Term → (Nat → M.V) → M.V
  | .var i, ρ => ρ i
  | .sort l, _ => U (l.eval v)
  | .const c ls, _ => I c (ls.map (·.eval v))
  | .app f a, ρ => ap (val v f ρ) (val v a ρ)
  | .lam A b, ρ => Lam (val v A ρ) fun x => val v b (cons x ρ)
  | .pi A B, ρ => Pi (val v A ρ) fun x => val v B (cons x ρ)
  | .letE _ e b, ρ => val v b (cons (val v e ρ) ρ)
  | .proj _ i s, ρ => field i (val v s ρ)
  | .lit l, _ => litVal I l
end

variable {I : Itp M} {v : Nat → Nat}


theorem val_apps {f : Term} {as : List Term} {ρ : Nat → M.V} :
    val I v (f.apps as) ρ = aps (val I v f ρ) (as.map (val I v · ρ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem val_list {α : Term} {xs : List Term} {ρ : Nat → M.V} :
    val I v (Literal.list α xs) ρ = listVal I (val I v α ρ) (xs.map (val I v · ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Literal.list, listVal, List.foldr_cons, List.map_cons] at ih ⊢; rw [← ih]; rfl

theorem val_lit {l : Literal} {ρ : Nat → M.V} : litVal I l = val I v l.expand ρ := by
  match l with
  | .nat 0 => rfl
  | .nat (n + 1) => rfl
  | .str s => simp only [Literal.expand, val, val_list, litVal, List.map_map]; rfl
  | .bytes bs => simp only [Literal.expand, val, Term.apps, List.foldl, val_list, litVal, List.map_map]; rfl

theorem val_shift {t : Term} {m k : Nat} {ρ : Nat → M.V} :
    val I v (t.shift m k) ρ = val I v t fun i => if i < k then ρ i else ρ (i + m) := by
  have up {k ρ} {x : M.V} : (fun i => if i < k + 1 then cons x ρ i else cons x ρ (i + m)) =
      cons x fun i => if i < k then ρ i else ρ (i + m) := by
    funext i; cases i with
    | zero => rfl
    | succ i =>
      simp only [cons, Nat.add_lt_add_iff_right]
      rw [show i + 1 + m = (i + m) + 1 by omega]
  induction t generalizing k ρ with
  | var i => simp only [Term.shift]; split <;> simp only [val, *, ite_true, ite_false]
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [Term.shift, val, ihf, iha]
  | lam A b ihA ihb | pi A b ihA ihb => simp only [Term.shift, val, ihA, ihb, up]
  | letE A e b _ ihe ihb => simp only [Term.shift, val, ihe, ihb, up]
  | proj _ _ s ih => simp only [Term.shift, val, ih]

theorem val_shift0 {t : Term} {m : Nat} {ρ : Nat → M.V} :
    val I v (t.shift m 0) ρ = val I v t fun i => ρ (i + m) := by
  rw [val_shift]; simp only [Nat.not_lt_zero, ite_false]

theorem val_subst {t : Term} {σ : Nat → Term} {ρ : Nat → M.V} :
    val I v (t.subst σ) ρ = val I v t fun i => val I v (σ i) ρ := by
  have up {σ ρ} {x : M.V} : (fun i => val I v (Term.up σ i) (cons x ρ)) =
      cons x fun i => val I v (σ i) ρ := by
    funext i; cases i with
    | zero => rfl
    | succ i => simp only [Term.up, val_shift0]; rfl
  induction t generalizing σ ρ with
  | var i => rfl
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [Term.subst, val, ihf, iha]
  | lam A b ihA ihb | pi A b ihA ihb => simp only [Term.subst, val, ihA, ihb, up]
  | letE A e b _ ihe ihb => simp only [Term.subst, val, ihe, ihb, up]
  | proj _ _ s ih => simp only [Term.subst, val, ih]

theorem val_inst {t a : Term} {ρ : Nat → M.V} :
    val I v (t.inst a) ρ = val I v t (cons (val I v a ρ) ρ) := by
  rw [Term.inst, Term.instMany, val_subst]
  congr 1; funext i; cases i <;> rfl

theorem Level.eval_inst {ls : List Level} {l : Level} :
    (l.inst ls).eval v = l.eval fun i => (ls[i]?.getD (.param i)).eval v := by
  induction l with
  | zero | param => rfl
  | succ _ ih => simp only [Level.inst, Level.eval, ih]
  | max _ _ ih ih' | imax _ _ ih ih' => simp only [Level.inst, Level.eval, ih, ih']

theorem val_instL {t : Term} {ls : List Level} {ρ : Nat → M.V} :
    val I v (t.instL ls) ρ = val I (fun i => (ls[i]?.getD (.param i)).eval v) t ρ := by
  induction t generalizing ρ with
  | var | lit => rfl
  | sort l => simp only [Term.instL, val, Level.eval_inst]
  | const c us =>
    simp only [Term.instL, val, List.map_map]
    exact congrArg _ (List.map_congr_left fun _ _ => Level.eval_inst)
  | app f a ihf iha => simp only [Term.instL, val, ihf, iha]
  | lam A b ihA ihb | pi A b ihA ihb => simp only [Term.instL, val, ihA, ihb]
  | letE A e b _ ihe ihb => simp only [Term.instL, val, ihe, ihb]
  | proj _ _ s ih => simp only [Term.instL, val, ih]

/-! ### Statements that hold in every model with enough universes -/

def Ev [Bd] (P : Model.{u} → Prop) : Prop := ∀ M : Model.{u}, Bd.N ≤ M.N → P M

namespace Ev
variable [Bd] {P Q : Model.{u} → Prop}

theorem of_all (h : ∀ M, P M) : Ev P := fun M _ => h M

theorem mono (h : Ev P) (f : ∀ M, P M → Q M) : Ev Q := fun M hM => f M (h M hM)

theorem and (h : Ev P) (h' : Ev Q) : Ev fun M => P M ∧ Q M :=
  fun M hM => ⟨h M hM, h' M hM⟩

theorem height {n : Nat} (h : n ≤ Bd.N) : Ev fun M : Model.{u} => n ≤ M.N := fun _ => Nat.le_trans h

theorem all_mem {α : Type} {P : α → Model.{u} → Prop} : {l : List α} → (∀ a ∈ l, Ev (P a)) →
    Ev fun M => ∀ a ∈ l, P a M
  | [], _ => of_all fun _ _ h => by cases h
  | a :: l, h => ((h a (.head _)).and (all_mem fun b hb => h b (.tail _ hb))).mono fun _ h b hb => by
    cases hb with
    | head => exact h.1
    | tail _ hb => exact h.2 b hb

theorem all_getElem? {α : Type} {P : Nat → α → Model.{u} → Prop} {l : List α}
    (h : ∀ i a, l[i]? = some a → Ev (P i a)) : Ev fun M => ∀ i a, l[i]? = some a → P i a M := by
  have := all_mem (l := l.zipIdx) (P := fun x => P x.2 x.1) fun x hx =>
    h _ _ (List.mk_mem_zipIdx_iff_getElem?.1 hx)
  exact this.mono fun M hM i a ha => hM (a, i) (List.mk_mem_zipIdx_iff_getElem?.2 ha)
end Ev

/-! ### Soundness -/

/-- The values `ρ` satisfy the context `Γ`. -/
def Sat (I : Itp M) (v : Nat → Nat) (Γ : Ctx) (ρ : Nat → M.V) : Prop :=
  ∀ i A, Γ[i]? = some A → Ty (val I v A fun j => ρ (j + (i + 1))) ∧ ρ i ∈ val I v A fun j => ρ (j + (i + 1))

theorem Sat.cons {Γ : Ctx} {ρ : Nat → M.V} {A : Term} {x : M.V} (h : Sat I v Γ ρ)
    (hA : Ty (val I v A ρ)) (hx : x ∈ val I v A ρ) : Sat I v (A :: Γ) (cons x ρ) := by
  intro i B hB
  cases i with
  | zero => cases hB; exact ⟨hA, hx⟩
  | succ i => exact h i B hB

abbrev Itps := (M : Model.{u}) → Itp M

variable [Bd]

/-- The projection `i` of the type `T`, with the type `A`, at the levels `ls`. -/
def ProjAt (𝓘 : Itps.{u}) (v : Nat → Nat) (ls : List Level) (T : Name) (i : Nat) (A : Term) : Prop := Ev fun M => ∀ (ρ : Nat → M.V) Ps s,
  Ty (aps (𝓘 M T (ls.map (·.eval v))) Ps) → s ∈ aps (𝓘 M T (ls.map (·.eval v))) Ps →
  Ty (aps (val (𝓘 M) v (A.instL ls) ρ) (Ps ++ [s])) ∧ field i s ∈ aps (val (𝓘 M) v (A.instL ls) ρ) (Ps ++ [s]) ∧ Flat s

/-- The projections of `B` to proofs, where their fields are proofs. -/
def ProofsAt (𝓘 : Itps.{u}) (B : Block) : Prop := ∀ p ∈ B.proofProjections, ∀ (ls : List Level) (v : Nat → Nat) (m : Nat),
  (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) → Room m v → Fits (Bd.H (blockKey B)) m ls → ProjAt 𝓘 v ls p.typeName p.index p.type

/-- `𝓘` satisfies what the environment `E` declares, at all valuations with room for the height of the declaration. -/
structure Models (E : Env) (𝓘 : Itps.{u}) : Prop where
  const : ∀ c ∈ E.consts, ∀ v : Nat → Nat, Room (Bd.H c.name) v → Ev fun M => ∀ ρ : Nat → M.V,
    Ty (val (𝓘 M) v c.type ρ) ∧ 𝓘 M c.name ((Level.params c.univs).map (·.eval v)) ∈ val (𝓘 M) v c.type ρ
  eqn : ∀ d ∈ E, ∀ q ∈ d.eqns, ∀ v : Nat → Nat, Room (Bd.H (key d)) v → Ev fun M => ∀ ρ : Nat → M.V,
    val (𝓘 M) v q.lhs ρ = val (𝓘 M) v q.rhs ρ
  proj : ∀ d ∈ E, ∀ p ∈ d.projections, ∀ (ls : List Level) (v : Nat → Nat) (m : Nat), Room m v → Fits (Bd.H (key d)) m ls →
    ProjAt 𝓘 v ls p.typeName p.index p.type
  proofs : ∀ B, .proofProjs B ∈ E → ProofsAt 𝓘 B
  top : ∀ c ∈ E.consts, ∀ (M : Model.{u}) (us : List Nat), us.length = c.univs → Top (𝓘 M c.name us)

omit [Bd] in
theorem eq_params {n : Nat} {us : List Nat} (h : us.length = n) : us = (Level.params n).map (·.eval fun i => us[i]?.getD 0) := by
  subst h
  refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
  simp [Level.params, Level.eval, h1]

omit [Bd] in
theorem params_eval {n : Nat} {ls : List Level} (h : ls.length = n) :
    (Level.params n).map (·.eval fun i => (ls[i]?.getD (.param i)).eval v) = ls.map (·.eval v) := by
  subst h
  refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
  have hi : i < ls.length := by simpa using h2
  simp [Level.params, Level.eval, hi]

section
variable {E : Env} {n : Nat} {𝓘 : Itps.{u}} {m : Nat} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v)
include h hv

theorem Models.proof {d : Decl} (hd : d ∈ E) {p : ProofProjection} (hp : p ∈ d.proofProjections) {ls : List Level}
    (h0 : ∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) (hl : Fits (Bd.H (key d)) m ls) : ProjAt 𝓘 v ls p.typeName p.index p.type := by
  cases d with
  | proofProjs B => exact h.proofs B hd p hp ls v m h0 hv hl
  | _ => cases hp

mutual

theorem hasType_sound {Γ : Ctx} {e A : Term} : HTb Bd.H m E n Γ e A →
    Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ →
      Ty (val (𝓘 M) v A ρ) ∧ val (𝓘 M) v e ρ ∈ val (𝓘 M) v A ρ
  | .var hA => .of_all fun M ρ hρ => by rw [val_shift0]; exact hρ _ _ hA
  | .sort (l := l) _ hl => (Ev.height (hv.lvl0 hl)).mono fun M hM ρ _ =>
      ⟨U_Ty (k := l.eval v + 2) hM (U_mem_U (by omega)), U_mem_U (by omega)⟩
  | .const hc hl _ hd => (h.const _ hc _ (hv.inst hd)).mono fun M hM ρ _ => by
      rw [val_instL, val, ← params_eval hl]; exact hM ρ
  | .app hf ha => ((hasType_sound hf).and (hasType_sound ha)).mono fun M hM ρ hρ => by
      have h1 := (hM.1 ρ hρ).2
      have h2 := (hM.2 ρ hρ).2
      rw [val_inst]
      exact ⟨(mem_Pi.1 h1).2.1 _ h2, ap_mem_Pi h1 h2⟩
  | .lam (l := l) hA hl hb => (((hasType_sound hA).and (hasType_sound hb)).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega))).mono
      fun M hM ρ hρ => by
        have h1 := U_Ty hM.2 (hM.1.1 ρ hρ).2
        have h2 := fun x hx => hM.1.2 _ (hρ.cons h1 (x := x) hx)
        exact ⟨Pi_Ty h1 fun x hx => (h2 x hx).1,
          Lam_mem_Pi h1 (fun x hx => (h2 x hx).1) fun x hx => (h2 x hx).2⟩
  | .pi (l := l) (l' := l') hA hl hB hl' => (((hasType_sound hA).and (hasType_sound hB)).and
      ((Ev.height (hv.lvl0 hl)).and (Ev.height (hv.lvl0 hl')))).mono fun M hM ρ hρ => by
        have h1 := (hM.1.1 ρ hρ).2
        have h2 := fun x hx => (hM.1.2 _ (hρ.cons (U_Ty (by omega) h1) (x := x) hx)).2
        refine ⟨U_Ty (k := (Level.imax l l').eval v + 1) ?_ (U_mem_U ?_), Pi_mem_U (by omega) (by omega) h1 h2⟩ <;>
        · have := hM.2
          simp only [Level.eval]; split
          · omega
          · have : Nat.max (l.eval v) (l'.eval v) ≤ M.N - 2 := Nat.max_le.2 ⟨by omega, by omega⟩
            omega
  | .letE _ _ hb => (hasType_sound hb).mono fun M hM ρ hρ => by
      have := hM ρ hρ; rw [val_inst] at this; exact this
  | .proj (ls := ls) hd' hp hd hs => ((h.proj _ hd' _ hp ls v m hv hd).and (hasType_sound hs)).mono fun M hM ρ hρ => by
      have h1 := hM.2 ρ hρ
      rw [val_apps] at h1
      have h2 := hM.1 ρ _ _ h1.1 h1.2
      rw [val_apps, List.map_append]
      exact ⟨h2.1, h2.2.1⟩
  | .proofProj hd' hp h0 hd _ hs => ((h.proof v hv hd' hp h0 hd).and (hasType_sound hs)).mono fun M hM ρ hρ => by
      have h1 := hM.2 ρ hρ
      rw [val_apps] at h1
      have h2 := hM.1 ρ _ _ h1.1 h1.2
      rw [val_apps, List.map_append]
      exact ⟨h2.1, h2.2.1⟩
  | .lit hl => (hasType_sound hl).mono fun M hM ρ hρ => by
      have := hM ρ hρ; rw [← val_lit] at this; exact this
  | .conv he hAB => ((hasType_sound he).and (defEq_sound hAB)).mono fun M hM ρ hρ => by
      rw [← hM.2 ρ hρ]; exact hM.1 ρ hρ

theorem defEq_sound {Γ : Ctx} {e e' : Term} : DEb Bd.H m E n Γ e e' →
    Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ → val (𝓘 M) v e ρ = val (𝓘 M) v e' ρ
  | .refl _ => .of_all fun M ρ _ => rfl
  | .symm h1 => (defEq_sound h1).mono fun M hM ρ hρ => (hM ρ hρ).symm
  | .trans h1 h2 => ((defEq_sound h1).and (defEq_sound h2)).mono fun M hM ρ hρ =>
      (hM.1 ρ hρ).trans (hM.2 ρ hρ)
  | .sort _ _ hl => .of_all fun M ρ _ => congrArg U (List.cons.inj (hl v)).1
  | .const _ _ hl => .of_all fun M ρ _ => congrArg (𝓘 M _) (hl v)
  | .app _ _ hf _ _ ha => ((defEq_sound hf).and (defEq_sound ha)).mono fun M hM ρ hρ => by
      simp only [val, hM.1 ρ hρ, hM.2 ρ hρ]
  | .lam (l := l) hA hl hAA hb => (((hasType_sound hA).and (defEq_sound hAA)).and
      ((defEq_sound hb).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM ρ hρ =>
        Lam_congr (hM.1.2 ρ hρ) fun x hx =>
          hM.2.1 _ (hρ.cons (U_Ty hM.2.2 (hM.1.1 ρ hρ).2) hx)
  | .pi (l := l) hA hl hAA _ hb => (((hasType_sound hA).and (defEq_sound hAA)).and
      ((defEq_sound hb).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM ρ hρ =>
        Pi_congr (hM.1.2 ρ hρ) fun x hx =>
          hM.2.1 _ (hρ.cons (U_Ty hM.2.2 (hM.1.1 ρ hρ).2) hx)
  | .proj _ _ hs => (defEq_sound hs).mono fun M hM ρ hρ => by simp only [val, hM ρ hρ]
  | .beta hb ha => ((hasType_sound hb).and (hasType_sound ha)).mono fun M hM ρ hρ => by
      have h1 := hM.2 ρ hρ
      rw [val_inst]
      exact ap_Lam h1.1.1 (fun x hx => have h2 := hM.1 _ (hρ.cons h1.1 hx); .of_mem h2.2 h2.1.1) h1.2
  | .eta he => (hasType_sound he).mono fun M hM ρ hρ => by
      simp only [val, val_shift0]
      exact Pi_eta (hM ρ hρ).2
  | .proofIrrel hp h1 h2 => ((hasType_sound hp).and ((hasType_sound h1).and (hasType_sound h2))).mono
      fun M hM ρ hρ => by
        have h0 := (hM.1 ρ hρ).2
        rw [U_zero_sub h0 (hM.2.1 ρ hρ).2, U_zero_sub h0 (hM.2.2 ρ hρ).2]
  | .zeta _ _ _ => .of_all fun M ρ _ => by rw [val_inst]; rfl
  | .lit _ => .of_all fun M ρ _ => val_lit
  | .eqn hd' hq _ _ hd => (h.eqn _ hd' _ hq _ (hv.inst hd)).mono fun M hM ρ _ => by
      rw [val_instL, val_instL]; exact hM ρ

end
end

end OwnTheory
