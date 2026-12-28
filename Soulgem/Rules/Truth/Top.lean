module

public import Soulgem.Rules.Truth.Junk
public import Soulgem.Rules.Truth.Loc

/-! Values of scoped terms are elements of the largest universe, and both sides of a conversion respect `Junk`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}}

/-- A function restricted to any set, with results replaced by the empty set. -/
theorem Model.Junk.restrict {A A' g g' : M.V} {B : M.V → M.V} (hg : g ∈ Pi A B) (h : Junk g' g) (hA' : Top A') : Junk (Lam A' (Model.ap g')) g := by
  classical
  have hA := (mem_Pi.1 hg).1.1
  have hgt := (Pi_trace hg).2
  have hgt' := h.top hgt
  have h1 : Lam A' (Model.ap g') = Lam A fun x => if x ∈ A' then Model.ap g' x else Model.empty := by
    refine Raw.ext' fun z => (mem_Lam hA' fun _ _ => hgt'.ap).trans (.trans ?_ (mem_Lam hA fun x _ => ?_).symm)
    · constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        refine ⟨x, ap_dom hg ((h.ap x).ne fun e => Raw.not_mem_empty (e ▸ hy)), y, ?_, rfl⟩
        rw [ite_eq_left hx]; exact hy
      · rintro ⟨x, _, y, hy, rfl⟩
        split at hy
        · exact ⟨x, ‹_›, y, hy, rfl⟩
        · exact (Raw.not_mem_empty hy).elim
    · split
      · exact hgt'.ap
      · exact .empty
  rw [h1, ← Pi_eta hg]
  refine .lam hA (fun x _ => ?_) (fun _ _ => hgt.ap) fun x _ => ?_
  · split
    · exact hgt'.ap
    · exact .empty
  · split
    · exact h.ap x
    · exact .empty _
end

theorem Names.top [Bd] {E : Env} {𝓘 : Itps.{u}} (h : Models E 𝓘) (M : Model.{u}) (c : Name) (us : List Nat)
    (hc : Names E c us.length) : Top (𝓘 M c us) := by
  obtain ⟨k, hk, rfl, hu⟩ := hc
  exact h.top k hk M us hu.symm

theorem val_top {M : Model.{u}} {I : Itp M} {C : Name → Nat → Prop} (hI : ∀ c us, C c us.length → Top (I c us)) {n k : Nat} {v : Nat → Nat}
    {t : Term} (ht : Loc.{u} C n k t) {ρ : Nat → M.V} (hρ : ∀ i, i < k → Top (ρ i)) : Top (val I v t ρ) := by
  have up {k} {ρ : Nat → M.V} (hρ : ∀ i, i < k → Top (ρ i)) {x : M.V} (hx : Top x) : ∀ i, i < k + 1 → Top (cons x ρ i) := fun i hi => by
    cases i with
    | zero => exact hx
    | succ i => exact hρ i (Nat.lt_of_succ_lt_succ hi)
  induction t generalizing k ρ with
  | var i => exact hρ i ht
  | sort l => exact top_code _
  | const c ls => exact hI c _ (by rw [List.length_map]; exact ht.1)
  | app f a ihf _ => exact (ihf ht.1 hρ).ap
  | lam A b _ _ => exact top_Lam _ _
  | pi A b _ _ => exact top_Pi _ _
  | letE A e b _ ihe ihb => exact ihb ht.2.2 (up hρ (ihe ht.2.1 hρ))
  | proj _ _ s ih => exact Raw.Top.ap (El_top (ih ht.2 hρ))
  | lit l => exact ht.2 M I fun c hc => hI c [] hc

section
variable [Bd] {m : Nat} {E : Env} {n : Nat} {𝓘 : Itps.{u}} (h : Models E 𝓘) (v : Nat → Nat) (hv : Room m v)
include h hv

/-- Both sides of a conversion change only by empty results when the variables do. -/
def JunkMono (M : Model.{u}) (I : Itp M) (Γ : Ctx) (e : Term) : Prop :=
  ∀ ρ ρ' : Nat → M.V, Sat I v Γ ρ → (∀ i, Junk (ρ' i) (ρ i)) → Junk (val I v e ρ') (val I v e ρ)

omit h hv [Bd] in
theorem Sat.top {M : Model.{u}} {I : Itp M} {Γ : Ctx} {ρ : Nat → M.V} (hρ : Sat I v Γ ρ) : ∀ i, i < Γ.length → Top (ρ i) := fun i hi =>
  have h1 := hρ i _ (List.getElem?_eq_getElem hi); .of_mem h1.2 h1.1.1

variable (hE : LocEnv.{u} E)
include hE

theorem defEq_junk {Γ : Ctx} {e e' : Term} : DEb Bd.H m E n Γ e e' → LocCtx.{u} (Names E) n Γ →
    Ev fun M => JunkMono v M (𝓘 M) Γ e ∧ JunkMono v M (𝓘 M) Γ e'
  | .refl he, _ => (hasType_junk h v hv he).mono fun _ h => ⟨h, h⟩
  | .symm h1, hΓ => (defEq_junk h1 hΓ).mono fun _ h => h.symm
  | .trans h1 h2, hΓ => ((defEq_junk h1 hΓ).and (defEq_junk h2 hΓ)).mono fun _ h => ⟨h.1.1, h.2.2⟩
  | .sort _ _ _, _ | .const _ _ _, _ => .of_all fun _ => ⟨fun _ _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩
  | .app hf hf' _ ha ha' _, _ => (hasType_junk h v hv (.app hf ha)).and (hasType_junk h v hv (.app hf' ha'))
  | .proj h1 h2 _, _ => (hasType_junk h v hv h1).and (hasType_junk h v hv h2)
  | .proofIrrel _ h1 h2, _ => (hasType_junk h v hv h1).and (hasType_junk h v hv h2)
  | .lit hl, _ => (hasType_junk h v hv hl).mono fun _ hM => ⟨fun _ _ _ _ => .refl _, hM⟩
  | .zeta _ _ hb, _ => (hasType_junk h v hv hb).mono fun _ hM => ⟨fun ρ ρ' hρ hj => by
      have := hM ρ ρ' hρ hj; rw [val_inst, val_inst] at this; exact this, hM⟩
  | .eqn hd hq hl hs _, _ => .of_all fun M => by
      have h1 := hE.eqn _ (List.mem_flatMap.2 ⟨_, hd, hq⟩)
      exact ⟨fun ρ ρ' _ _ => val_loc (fun _ _ _ => rfl) (fun _ _ => rfl) (loc_instL h1.1 hl hs) (ρ := ρ') (ρ' := ρ) (fun _ h => absurd h (Nat.not_lt_zero _)) ▸ .refl _,
        fun ρ ρ' _ _ => val_loc (fun _ _ _ => rfl) (fun _ _ => rfl) (loc_instL h1.2 hl hs) (ρ := ρ') (ρ' := ρ) (fun _ h => absurd h (Nat.not_lt_zero _)) ▸ .refl _⟩
  | .lam (A := A) (A' := A') (b := b) (b' := b') (l := l) hA hl hAA hb, hΓ => by
      have l1 := (defEq_loc hE hAA.toDefEq hΓ)
      have hΓ' : LocCtx.{u} (Names E) n (A :: Γ) := ⟨l1.1, hΓ⟩
      have l2 := defEq_loc hE hb.toDefEq hΓ'
      refine (((defEq_junk hAA hΓ).and (defEq_junk hb hΓ')).and
        (((hasType_sound h v hv hA).and (defEq_sound h v hv hAA)).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM => ?_
      obtain ⟨⟨hA1, hb1⟩, ⟨h1, h2⟩, hN⟩ := hM
      have h3 := fun ρ => val_top (v := v) (ρ := ρ) (Names.top h M) l2.1
      have h4 := fun ρ => val_top (v := v) (ρ := ρ) (Names.top h M) l2.2
      have key {A₁ b₁ : Term} (hA1 : JunkMono v M (𝓘 M) Γ A₁) (hb1 : JunkMono v M (𝓘 M) (A :: Γ) b₁)
          (he : ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ → val (𝓘 M) v A ρ = val (𝓘 M) v A₁ ρ)
          (h3 : ∀ ρ : Nat → M.V, (∀ i, i < (A :: Γ).length → Top (ρ i)) → Top (val (𝓘 M) v b₁ ρ)) :
          JunkMono v M (𝓘 M) Γ (.lam A₁ b₁) := fun ρ ρ' hρ hj => by
        have hT := U_Ty hN (h1 ρ hρ).2
        have he := he ρ hρ
        have h5 := hA1 ρ ρ' hρ hj
        simp only [val]
        by_cases e : val (𝓘 M) v A₁ ρ' = empty
        · rw [e, Lam_empty .empty fun x hx => (not_mem_empty hx).elim]; exact .empty _
        rw [h5.eq_of_ty (he ▸ hT) e, ← he]
        have hs := fun x hx => hρ.cons hT (x := x) hx
        have hj' : ∀ x ∈ val (𝓘 M) v A ρ, Junk (val (𝓘 M) v b₁ (cons x ρ')) (val (𝓘 M) v b₁ (cons x ρ)) :=
          fun x hx => hb1 _ _ (hs x hx) fun i => by
            cases i with
            | zero => exact .refl _
            | succ i => exact hj i
        have h6 := fun x hx => h3 _ (Sat.top v (hs x hx))
        exact .lam hT.1 (fun x hx => (hj' x hx).top (h6 x hx)) h6 hj'
      exact ⟨key hA1.1 hb1.1 (fun _ _ => rfl) h3, key hA1.2 hb1.2 h2 h4⟩
  | .pi (A := A) (A' := A') (B := B) (B' := B') (l := l) hA hl hAA hB hBB, hΓ => by
      refine (((defEq_junk hAA hΓ).and (defEq_junk hBB ⟨(defEq_loc hE hAA.toDefEq hΓ).1, hΓ⟩)).and
        (((hasType_sound h v hv hA).and (defEq_sound h v hv hAA)).and (Ev.height (n := l.eval v) (by have := hv.lvl0 hl; omega)))).mono fun M hM => ?_
      obtain ⟨⟨hA1, hB1⟩, ⟨h1, h2⟩, hN⟩ := hM
      have key {A₁ B₁ : Term} (hA1 : JunkMono v M (𝓘 M) Γ A₁) (hB1 : JunkMono v M (𝓘 M) (A :: Γ) B₁)
          (he : ∀ ρ : Nat → M.V, Sat (𝓘 M) v Γ ρ → val (𝓘 M) v A ρ = val (𝓘 M) v A₁ ρ) :
          JunkMono v M (𝓘 M) Γ (.pi A₁ B₁) := fun ρ ρ' hρ hj => by
        have hT := U_Ty hN (h1 ρ hρ).2
        have he := he ρ hρ
        have h5 := hA1 ρ ρ' hρ hj
        simp only [val]
        by_cases e : Ty (val (𝓘 M) v A₁ ρ') ∧ ∀ x ∈ val (𝓘 M) v A₁ ρ', Ty (val (𝓘 M) v B₁ (cons x ρ'))
        · have h3 := h5.eq_of_ty' e.1
          rw [h3, ← he] at e ⊢
          rw [Pi_congr rfl fun x hx => (hB1 _ _ (hρ.cons hT hx) fun i => by
            cases i with
            | zero => exact .refl _
            | succ i => exact hj i).eq_of_ty' (e.2 x hx)]
          exact .refl _
        · rw [Pi, ite_eq_right e]; exact .empty _
      exact ⟨key hA1.1 hB1.1 (fun _ _ => rfl), key hA1.2 hB1.2 h2⟩
  | .beta (A := A) (b := b) (a := a) hb ha, hΓ => by
      have l1 := hasType_loc hE ha.toHasType hΓ
      have l2 := (hasType_loc hE hb.toHasType ⟨l1.2, hΓ⟩).1
      refine (((hasType_junk h v hv hb).and (hasType_junk h v hv ha)).and ((hasType_sound h v hv ha).and (defEq_sound h v hv (.beta hb ha)))).mono fun M hM => ?_
      obtain ⟨⟨hb1, ha1⟩, h1, h2⟩ := hM
      have h3 := fun ρ => val_top (v := v) (ρ := ρ) (Names.top h M) l1.2
      have h4 := fun ρ => val_top (v := v) (ρ := ρ) (Names.top h M) l2
      have key : JunkMono v M (𝓘 M) Γ (b.inst a) := fun ρ ρ' hρ hj => by
        rw [val_inst, val_inst]
        exact hb1 _ _ (hρ.cons (h1 ρ hρ).1 (h1 ρ hρ).2) fun i => by
          cases i with
          | zero => exact ha1 ρ ρ' hρ hj
          | succ i => exact hj i
      refine ⟨fun ρ ρ' hρ hj => ?_, key⟩
      rw [h2 ρ hρ]
      have ht : ∀ i, i < Γ.length → Top (ρ' i) := fun i hi => (hj i).top (Sat.top v hρ i hi)
      have hA := h3 ρ' ht
      have hb' : ∀ x ∈ val (𝓘 M) v A ρ', Top (val (𝓘 M) v b (cons x ρ')) := fun x hx => h4 _ fun i hi => by
        cases i with
        | zero => exact .of_mem hx hA
        | succ i => exact ht i (Nat.lt_of_succ_lt_succ hi)
      simp only [val]
      by_cases hx : val (𝓘 M) v a ρ' ∈ val (𝓘 M) v A ρ'
      · rw [ap_Lam hA hb' hx, ← val_inst]; exact key ρ ρ' hρ hj
      · rw [ap_Lam_out hA hb' hx]; exact .empty _
  | .eta (A := A) (e := e) he, hΓ => by
      refine ((hasType_junk h v hv he).and (hasType_sound h v hv he)).mono fun M hM => ?_
      obtain ⟨h1, h2⟩ := hM
      have h3 := fun ρ => val_top (v := v) (ρ := ρ) (Names.top h M) (hasType_loc hE he.toHasType hΓ).2.1
      refine ⟨fun ρ ρ' hρ hj => ?_, h1⟩
      have h4 := (h2 ρ hρ).2
      have h5 := (h1 ρ ρ' hρ hj).restrict h4 (h3 ρ' fun i hi => (hj i).top (Sat.top v hρ i hi))
      simp only [val, val_shift0]
      exact (Pi_eta h4).symm ▸ h5
end

end OwnTheory

