module

public import Sgcheck.U.GluedBlock
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Iota soundness for plain blocks -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (H : ∀ a b, R a b → S a b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → List.Forall₂ S l1 l2
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (H _ _ h) (forall₂_imp H t)

/-! ## Telescopes -/

theorem spec_lamTel_eq : ∀ (tel : List VExpr) (b : VExpr), Spec.lamTel tel b = lamTelE tel b
  | [], _ => rfl
  | A :: tel, b => by simp only [Spec.lamTel, lamTelE, spec_lamTel_eq tel b]

theorem spec_forallTel_eq : ∀ (tel : List VExpr) (b : VExpr), Spec.forallTel tel b = forallTel tel b
  | [], _ => rfl
  | A :: tel, b => by simp only [Spec.forallTel, forallTel, spec_forallTel_eq tel b]

theorem telTyped_of_hasType {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} :
    ∀ {Γ tel : List VExpr} {b res : VExpr}, OnCtx Γ (env.IsType U) →
      env.HasType U Γ (lamTelE tel b) (forallTel tel res) → TelTyped env U Γ tel b res
  | _, [], _, _, _, h => h
  | Γ, A :: tel, b, res, hΓ, h => by
    obtain ⟨⟨u, hA⟩, ⟨B, hb⟩⟩ := HasType.lam_inv henv hΓ h
    have hl : env.HasType U Γ (.lam A (lamTelE tel b)) (.forallE A B) := .lamDF hA hb
    obtain ⟨w, e⟩ := hI.uniq henv hΓ hl h
    obtain ⟨-, ⟨v, eB⟩⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have hΓ' : OnCtx (A :: Γ) (env.IsType U) := ⟨hΓ, u, hA⟩
    exact ⟨⟨u, hA⟩, telTyped_of_hasType hI henv hΓ' (.defeqDF eB hb)⟩

theorem TelTyped.mono {env env' : VEnv} (hle : env ≤ env') {U : Nat} :
    ∀ {Γ tel : List VExpr} {b res : VExpr}, TelTyped env U Γ tel b res → TelTyped env' U Γ tel b res
  | _, [], _, _, h => (show env.HasType U _ _ _ from h).mono hle
  | _, _ :: _, _, _, ⟨⟨u, hA⟩, h⟩ => ⟨⟨u, hA.mono hle⟩, TelTyped.mono hle h⟩

theorem TelTyped.ctx {env : VEnv} {U : Nat} : ∀ {Γ tel : List VExpr} {b res : VExpr},
    TelTyped env U Γ tel b res → OnCtx Γ (env.IsType U) → OnCtx (tel.reverse ++ Γ) (env.IsType U)
  | _, [], _, _, _, hΓ => hΓ
  | _, A :: _, _, _, ⟨⟨u, hA⟩, h⟩, hΓ => by
    rw [List.reverse_cons, List.append_assoc]
    exact TelTyped.ctx h (show OnCtx (A :: _) _ from ⟨hΓ, u, hA⟩)

theorem TelTyped.body {env : VEnv} {U : Nat} : ∀ {Γ tel : List VExpr} {b res : VExpr},
    TelTyped env U Γ tel b res → env.HasType U (tel.reverse ++ Γ) b res
  | _, [], _, _, h => h
  | _, _ :: _, _, _, ⟨_, h⟩ => by
    rw [List.reverse_cons, List.append_assoc]; exact TelTyped.body h

theorem TelTyped.isType {env : VEnv} (henv : env.Ordered) {U : Nat} : ∀ {Γ tel : List VExpr} {b res : VExpr},
    TelTyped env U Γ tel b res → OnCtx Γ (env.IsType U) → env.IsType U Γ (forallTel tel res)
  | _, [], _, _, h, hΓ => IsDefEq.isType henv hΓ h
  | _, A :: _, _, _, ⟨⟨u, hA⟩, h⟩, hΓ => by
    obtain ⟨v, hB⟩ := TelTyped.isType henv h (show OnCtx (A :: _) _ from ⟨hΓ, u, hA⟩)
    exact ⟨_, .forallE hA hB⟩

/-! ## Spines and lists -/

theorem spec_appN_eq (f : VExpr) (as : List VExpr) : Spec.appN f as = appN f as := rfl

theorem instL_appN (ls : List VLevel) : ∀ (as : List VExpr) (f : VExpr),
    (appN f as).instL ls = appN (f.instL ls) (as.map (VExpr.instL ls))
  | [], _ => rfl
  | a :: as, f => instL_appN ls as (.app f a)

theorem vars_instL (ls : List VLevel) (d L n : Nat) :
    (Spec.vars d L n).map (VExpr.instL ls) = Spec.vars d L n := by
  simp only [Spec.vars, Spec.var, List.map_map]; rfl

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {l1' l2' : List β}, List.Forall₂ R (l1 ++ l2) (l1' ++ l2') →
    l1.length = l1'.length → List.Forall₂ R l1 l1' ∧ List.Forall₂ R l2 l2'
  | [], _, [], _, h, _ => ⟨.nil, h⟩
  | [], _, _ :: _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, hl => by simp at hl
  | _ :: _, _, _ :: _, _, .cons h hF, hl => by
    obtain ⟨h1, h2⟩ := forall₂_append_split hF (by simpa using hl)
    exact ⟨.cons h h1, h2⟩

theorem forall₂_vars {α : Type} {R : α → VExpr → Prop} {S : α → (VExpr × VExpr × List Tok) → Prop}
    (es : List (VExpr × VExpr × List Tok)) :
    ∀ (n L : Nat) (xs : List α), L + n ≤ es.length →
    (∀ x i (h : L + i < es.length), i < n → R x (Spec.var es.length (L + i)) → S x (es[L + i]'h)) →
    List.Forall₂ R xs (Spec.vars es.length L n) → List.Forall₂ S xs ((es.drop L).take n)
  | 0, _, _, _, _, h => by cases h; simp
  | n + 1, L, xs, hn, H, h => by
    have e1 : Spec.vars es.length L (n + 1) = Spec.var es.length L :: Spec.vars es.length (L + 1) n := by
      simp only [Spec.vars, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 2; funext i; simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]
    have e2 : (es.drop L).take (n + 1) = es[L]'(by omega) :: (es.drop (L + 1)).take n := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    rw [e1] at h; rw [e2]
    cases h with
    | cons hx hF =>
      refine .cons (H _ 0 (by omega) (by omega) hx) (forall₂_vars es n (L + 1) _ (by omega) (fun x i h hi hr => ?_) hF)
      have := H x (i + 1) (by omega) (by omega) (by rwa [show L + (i + 1) = L + 1 + i by omega])
      simpa only [show L + (i + 1) = L + 1 + i by omega] using this

/-! ## Entries as substitutions -/

theorem entσ_apply : ∀ (σ : Subst) (es : List (VExpr × VExpr × List Tok)) (i : Nat),
    entσ σ es i = if h : i < es.length then (es.reverse[i]'(by simpa using h)).2.1 else σ (i - es.length)
  | σ, [], i => by simp [entσ]
  | σ, e :: es, i => by
    show entσ (σ.cons e.2.1) es i = _
    rw [entσ_apply]
    simp only [List.length_cons, List.reverse_cons]
    by_cases h : i < es.length
    · rw [dite_eq_left h, dite_eq_left (by omega), List.getElem_append_left (by simpa using h)]
    · rw [dite_eq_right h]
      by_cases h' : i = es.length
      · subst h'
        rw [dite_eq_left (by omega), List.getElem_append_right (by simp)]
        simp [Subst.cons]
      · rw [dite_eq_right (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = es.length + 1 + k := ⟨i - es.length - 1, by omega⟩
        rw [show es.length + 1 + k - es.length = k + 1 by omega,
          show es.length + 1 + k - (es.length + 1) = k by omega]
        rfl

theorem entρ_apply : ∀ (ρ : SEnv) (es : List (VExpr × VExpr × List Tok)) (i : Nat),
    entρ ρ es i = if h : i < es.length then (· ∈ (es.reverse[i]'(by simpa using h)).2.2)
      else ρ (i - es.length)
  | ρ, [], i => by simp [entρ]
  | ρ, e :: es, i => by
    show entρ (ρ.cons (· ∈ e.2.2)) es i = _
    rw [entρ_apply]
    simp only [List.length_cons, List.reverse_cons]
    by_cases h : i < es.length
    · rw [dite_eq_left h, dite_eq_left (by omega), List.getElem_append_left (by simpa using h)]
    · rw [dite_eq_right h]
      by_cases h' : i = es.length
      · subst h'
        rw [dite_eq_left (by omega), List.getElem_append_right (by simp)]
        simp [SEnv.cons]
      · rw [dite_eq_right (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = es.length + 1 + k := ⟨i - es.length - 1, by omega⟩
        rw [show es.length + 1 + k - es.length = k + 1 by omega,
          show es.length + 1 + k - (es.length + 1) = k by omega]
        rfl

theorem var_entσ {es : List (VExpr × VExpr × List Tok)} {L : Nat} (h : L < es.length) (σ : Subst) :
    (Spec.var es.length L).subst (entσ σ es) = (es[L]'h).2.1 := by
  simp only [Spec.var, subst_bvar, entσ_apply, dite_eq_left (show es.length - 1 - L < es.length by omega),
    List.getElem_reverse, show es.length - 1 - (es.length - 1 - L) = L by omega]

theorem var_entρ {es : List (VExpr × VExpr × List Tok)} {L : Nat} (h : L < es.length) (ρ : SEnv) :
    entρ ρ es (es.length - 1 - L) = (· ∈ (es[L]'h).2.2) := by
  simp only [entρ_apply, dite_eq_left (show es.length - 1 - L < es.length by omega), List.getElem_reverse,
    show es.length - 1 - (es.length - 1 - L) = L by omega]

/-! ## Renaming -/

theorem remap_subst (g : Nat → Nat) : ∀ (e : VExpr) (k : Nat) (σ : Subst),
    (Spec.remap g e k).subst σ = e.subst (fun i => if i < k then σ i else σ (g (i - k) + k))
  | .bvar i, k, σ => by
    simp only [Spec.remap]
    split <;> rename_i h
    · exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, k, σ => by
    simp only [Spec.remap, subst_app, remap_subst g f k σ, remap_subst g a k σ]; rfl
  | .lam A b, k, σ => by
    simp only [Spec.remap, subst, remap_subst g A k σ, remap_subst g b (k + 1) σ.lift]
    congr 2
    funext i
    cases i with
    | zero => simp [Subst.lift]
    | succ i =>
      by_cases h : i < k
      · simp [h, Subst.lift]
      · simp only [show ¬i + 1 < k + 1 by omega, h, ite_false, Subst.lift,
          show i + 1 - (k + 1) = i - k by omega]
        rfl
  | .forallE A b, k, σ => by
    simp only [Spec.remap, subst, remap_subst g A k σ, remap_subst g b (k + 1) σ.lift]
    congr 2
    funext i
    cases i with
    | zero => simp [Subst.lift]
    | succ i =>
      by_cases h : i < k
      · simp [h, Subst.lift]
      · simp only [show ¬i + 1 < k + 1 by omega, h, ite_false, Subst.lift,
          show i + 1 - (k + 1) = i - k by omega]
        rfl

theorem subst_congr_closed : ∀ {e : VExpr} {k : Nat} {σ τ : Subst}, e.ClosedN k → (∀ i < k, σ i = τ i) →
    e.subst σ = e.subst τ
  | .bvar i, _, _, _, h, H => H i h
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, _, _, _, h, H => by
    simp only [subst_app, subst_congr_closed h.1 H, subst_congr_closed h.2 H]
  | .lam A b, _, _, _, h, H => by
    simp only [subst, subst_congr_closed h.1 H]
    rw [subst_congr_closed h.2 fun i hi => ?_]
    cases i with
    | zero => rfl
    | succ i => simp only [Subst.lift]; rw [H i (by omega)]
  | .forallE A b, _, _, _, h, H => by
    simp only [subst, subst_congr_closed h.1 H]
    rw [subst_congr_closed h.2 fun i hi => ?_]
    cases i with
    | zero => rfl
    | succ i => simp only [Subst.lift]; rw [H i (by omega)]

theorem subst_liftN_skip (e : VExpr) : ∀ (n : Nat) (σ : Subst), (liftN n e).subst σ = e.subst (fun i => σ (i + n))
  | 0, σ => by simp
  | n + 1, σ => by
    rw [liftN_succ, lift_subst, subst_liftN_skip e n]
    rfl

theorem lookup_shift_eq : ∀ (l Γ : List VExpr) {i : Nat} {T : VExpr}, Lookup Γ i T →
    Lookup (l ++ Γ) (l.length + i) (liftN l.length T)
  | [], _, i, T, h => by simpa using h
  | x :: l, Γ, i, T, h => by
    have := Lookup.succ (A := x) (lookup_shift_eq l Γ h)
    have e : (x :: l).length + i = (l.length + i) + 1 := by simp; omega
    have e2 : liftN (x :: l).length T = (liftN l.length T).lift := by rw [List.length_cons, liftN_succ]
    rw [e, e2]; exact this

theorem lookup_rev_eq : ∀ (tel Γ0 : List VExpr) (j : Nat) (hj : j < tel.length),
    Lookup (tel.reverse ++ Γ0) (tel.length - 1 - j) (liftN (tel.length - j) tel[j])
  | [], _, _, hj => absurd hj (by simp)
  | A :: tel, Γ0, 0, _ => by
    have := lookup_shift_eq tel.reverse (A :: Γ0) (Lookup.zero (ty := A))
    rw [List.reverse_cons, List.append_assoc]
    simp only [List.length_reverse, Nat.add_zero] at this
    simp only [List.length_cons, List.getElem_cons_zero, List.singleton_append, Nat.sub_zero, Nat.add_sub_cancel]
    rw [show tel.length + 1 = 1 + tel.length by omega, ← liftN_liftN]
    exact this
  | A :: tel, Γ0, j + 1, hj => by
    have := lookup_rev_eq tel (A :: Γ0) j (by simpa using hj)
    rw [List.reverse_cons, List.append_assoc]
    simp only [List.length_cons, List.getElem_cons_succ, List.singleton_append, Nat.add_sub_add_right,
      Nat.add_sub_cancel]
    rw [show tel.length - (j + 1) = tel.length - 1 - j by omega]
    exact this

theorem entσ_skip : ∀ (l : List (VExpr × VExpr × List Tok)) (σ : Subst) (i : Nat), entσ σ l (i + l.length) = σ i
  | [], σ, i => rfl
  | e :: l, σ, i => by
    show entσ (σ.cons e.2.1) l (i + (l.length + 1)) = σ i
    rw [show i + (l.length + 1) = (i + 1) + l.length by omega, entσ_skip l]
    rfl

theorem entσ_append : ∀ (l1 l2 : List (VExpr × VExpr × List Tok)) (σ : Subst),
    entσ σ (l1 ++ l2) = entσ (entσ σ l1) l2
  | [], _, _ => rfl
  | _e :: l1, l2, _σ => entσ_append l1 l2 _

theorem entσ_take (es : List (VExpr × VExpr × List Tok)) (σ : Subst) (j i : Nat) :
    entσ σ (es.take j) i = entσ σ es (i + (es.length - j)) := by
  have h := entσ_append (es.take j) (es.drop j) σ
  rw [List.take_append_drop] at h
  have := entσ_skip (es.drop j) (entσ σ (es.take j)) i
  rw [List.length_drop] at this
  rw [h]; exact this.symm

theorem place_entσ {d0 : Nat} {m : Nat → Nat} {e : VExpr} (he : e.ClosedN d0)
    {es : List (VExpr × VExpr × List Tok)} (hm : ∀ L < d0, m L < es.length) (σ : Subst) :
    (Spec.place d0 m es.length e).subst (entσ σ es) =
      e.subst (entσ σ ((List.range d0).map fun L => es[m L]!)) := by
  rw [Spec.place, remap_subst]
  refine subst_congr_closed he fun i hi => ?_
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, Nat.add_zero]
  have h1 := hm (d0 - 1 - i) (by omega)
  rw [entσ_apply, dite_eq_left (by omega), entσ_apply, dite_eq_left (by simpa using hi)]
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range]
  rw [getElem!_pos es _ h1]
  congr 3; omega


/-! ## Constructor chains entailed by values of one constructor -/

section ChainInv
variable {K : Base} {α : Type} {R : (VExpr × VExpr × List Tok) → α → Prop} {S : α → Tok → Prop}
  {Z : Tok → Prop}

/-- `b` is a chain ending in a `Z` token whose fields are `R`-related to `as`. -/
def ChainOf (R : (VExpr × VExpr × List Tok) → α → Prop) (Z : Tok → Prop) (as : List α) (b : Tok) : Prop :=
  ∃ esF z, b = mkChain esF z ∧ Z z ∧ List.Forall₂ R esF as

def FieldEnt (K : Base) (R : (VExpr × VExpr × List Tok) → α → Prop) (S : α → Tok → Prop)
    (e : VExpr × VExpr × List Tok) (a : α) : Prop :=
  (∃ e', R e' a ∧ TyEq K K.Γ e.1 e'.1 ∧ TmEq K e.1 e.2.1 e'.2.1) ∧ ∀ b ∈ e.2.2, Down K (S a) b

theorem cj_chainOf (hR : ∀ e a, R e a → ∀ b ∈ e.2.2, Down K (S a) b)
    (hZ : ∀ z, Z z → ∀ D t x r, z ≠ .carg D t x r) {a : α} {as : List α} :
    ∀ {X : List Tok} {D t : VExpr} {Xf rs : List Tok}, CJ K X D t Xf rs → (∀ b ∈ X, ChainOf R Z (a :: as) b) →
    (∀ r ∈ rs, ChainOf R Z as r) ∧ (∀ b ∈ Xf, Down K (S a) b) := by
  intro X D t Xf rs hj hX
  induction hj with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | cons hm _ _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨esF, z, he, hz, hF⟩ := hX _ hm
    cases esF with
    | nil => exact absurd he.symm (hZ z hz _ _ _ _)
    | cons e0 esF =>
      cases hF with
      | cons hr hF =>
        simp only [mkChain, List.foldr_cons, Tok.carg.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨fun r' hr' => ?_, fun b hb => ?_⟩
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact ⟨esF, z, rfl, hz, hF⟩
          · exact ih1 r' hr'
        · rcases List.mem_append.1 hb with hb | hb
          · exact hR _ _ hr b hb
          · exact ih2 b hb

theorem ent_chain_inv (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hR : ∀ e a, R e a → ∀ b ∈ e.2.2, Down K (S a) b)
    (hZ : ∀ z, Z z → ∀ D t x r, z ≠ .carg D t x r) {I c : Name} {L : List VLevel} :
    ∀ (fE : List (VExpr × VExpr × List Tok)) (as : List α) (X : List Tok),
    (∀ b ∈ X, ChainOf R Z as b) → Ent K X (mkChain fE (.cnil I c L)) →
    (∃ L', List.Forall₂ (· ≈ ·) L L' ∧ Z (.cnil I c L')) ∧ List.Forall₂ (FieldEnt K R S) fE as
  | [], as, X, hX, h => by
    cases h with
    | cnil hm hl =>
      obtain ⟨esF, z, he, hz, hF⟩ := hX _ hm
      cases esF with
      | nil => cases hF; exact ⟨⟨_, hl, he ▸ hz⟩, .nil⟩
      | cons => cases he
  | (D, t, xin) :: fE, as, X, hX, h => by
    cases h with
    | carg hj hxin hrs =>
      rename_i Xf rs
      cases hj with
      | nil => exact absurd hrs (Ent.nil_false _)
      | cons hm f1 f2 hj0 =>
        obtain ⟨esF, z, he, hz, hF⟩ := hX _ hm
        cases esF with
        | nil => exact absurd he.symm (hZ z hz _ _ _ _)
        | cons e0 esF =>
          cases hF with
          | @cons _ a _ as' hr hF =>
            have hX' : ∀ b ∈ X, ChainOf R Z (a :: as') b := hX
            obtain ⟨h1, h2⟩ := cj_chainOf hR hZ (.cons hm f1 f2 hj0) hX'
            obtain ⟨hz', hrest⟩ := ent_chain_inv henv hΓ₀ hR hZ fE as' _ h1 hrs
            simp only [mkChain, List.foldr_cons, Tok.carg.injEq] at he
            obtain ⟨rfl, rfl, rfl, -⟩ := he
            exact ⟨hz', .cons ⟨⟨e0, hr, f1, f2⟩, fun b hb => Down.ent henv hΓ₀ (fun b' hb' => h2 b' hb') (hxin b hb)⟩
              hrest⟩

end ChainInv


/-! ## The fit of two entry lists over one telescope -/

section Fit2
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

def RelP (K : Base) (e2 e : VExpr × VExpr × List Tok) : Prop :=
  (TmEq K e2.1 e2.2.1 e.2.1 ∨ (K.env.HasType K.U K.Γ e2.1 (.sort .zero) ∧ e2.2.2 = [])) ∧
    ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b

theorem TelRaw.fits2P {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr} {tel : List VExpr} :
    ∀ {Γ0 : List VExpr} {σa σb σ' σ2 : Subst} {ρa ρb ρ' ρ2 : SEnv} {es es2 : List (VExpr × VExpr × List Tok)},
    TelRaw K O tel σa ρa es σ' ρ' → TelRaw K O tel σb ρb es2 σ2 ρ2 →
    List.Forall₂ (RelP K) es2 es →
    OnCtx Γ0 (E.IsType K.U) → E.IsType K.U Γ0 (forallTel tel res) → Fits K O Γ0 σa σb ρa →
    (∀ i b, ρb i b → Down K (ρa i) b) →
    Fits K O (tel.reverse ++ Γ0) σ' σ2 ρ' ∧ ∀ i b, ρ2 i b → Down K (ρ' i) b := by
  induction tel with
  | nil =>
    intro Γ0 σa σb σ' σ2 ρa ρb ρ' ρ2 es es2 h1 h2 _ hΓ hT hf H
    cases h1; cases h2
    exact ⟨hf, H⟩
  | cons A tel ih =>
    intro Γ0 σa σb σ' σ2 ρa ρb ρ' ρ2 es es2 h1 h2 hrel hΓ hT hf H
    cases h1 with
    | @cons _ _ _ _ _ _ t _ _ ht hx h1 =>
      cases h2 with
      | @cons _ _ _ _ _ _ t2 _ _ ht2 _ h2 =>
        cases hrel with
        | cons hr hrel =>
          obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
          have hAK : K.env.HasType K.U Γ0 A (.sort u) := hA.mono hv.le
          have sA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
          have eA := subst_defeq henv hΓ₀ hf hAK
          have h21 : K.env.IsDefEq K.U K.Γ t2 t (A.subst σa) := by
            rcases hr.1 with h | ⟨hP, -⟩
            · exact tm_defeq h ht (.inr (.one eA.symm))
            · exact .defeqDF eA.symm (.proofIrrel hP ht2 (.defeqDF eA ht))
          have hΓ' : OnCtx (A :: Γ0) (E.IsType K.U) := ⟨hΓ, u, hA⟩
          rw [List.reverse_cons, List.append_assoc]
          refine ih h1 h2 hrel hΓ' ⟨v, hB⟩
            (Fits.cons' henv hΓ₀ hf hAK sA h21.symm ((realAtL_iff _).1 hx)) fun i b hb => ?_
          cases i with
          | zero => exact hr.2 b hb
          | succ i => exact H i b hb

theorem TelRaw.fits2 {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr} {tel : List VExpr}
    {Γ0 : List VExpr} {σa σb σ' σ2 : Subst} {ρa ρb ρ' ρ2 : SEnv} {es es2 : List (VExpr × VExpr × List Tok)}
    (h1 : TelRaw K O tel σa ρa es σ' ρ') (h2 : TelRaw K O tel σb ρb es2 σ2 ρ2)
    (hrel : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b) es2 es)
    (hΓ : OnCtx Γ0 (E.IsType K.U)) (hT : E.IsType K.U Γ0 (forallTel tel res)) (hf : Fits K O Γ0 σa σb ρa)
    (H : ∀ i b, ρb i b → Down K (ρa i) b) :
    Fits K O (tel.reverse ++ Γ0) σ' σ2 ρ' ∧ ∀ i b, ρ2 i b → Down K (ρ' i) b :=
  TelRaw.fits2P henv hΓ₀ hE hv h1 h2 (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hrel) hΓ hT hf H

theorem TelRaw.lvl {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr} {U' : Nat}
    {ls ls0 : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls0) {tel : List VExpr} :
    ∀ {Γ0 : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)},
    TelRaw K O (tel.map (VExpr.instL ls)) σ ρ es σ' ρ' → OnCtx Γ0 (E.IsType U') →
    E.IsType U' Γ0 (forallTel tel res) → Fits K O (Γ0.map (VExpr.instL ls)) σ σ ρ →
    ∃ es0, TelRaw K O (tel.map (VExpr.instL ls0)) σ ρ es0 σ' ρ' ∧
      List.Forall₂ (fun e0 e => e0.2 = e.2) es0 es := by
  induction tel with
  | nil =>
    intro Γ0 σ σ' ρ ρ' es h _ _ _
    cases h; exact ⟨[], .nil, .nil⟩
  | cons A tel ih =>
    intro Γ0 σ σ' ρ ρ' es h hΓ hT hf
    cases h with
    | @cons _ _ _ _ _ _ t x es ht hx h =>
      obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
      have hΓl : OnCtx (Γ0.map (VExpr.instL ls)) (E.IsType K.U) := hΓ.instL hls
      have eL := IsDefEq.instL_r hE hΓ hls hls0 heq hA
      have hAl : E.HasType K.U (Γ0.map (VExpr.instL ls)) (A.instL ls) (.sort (u.inst ls)) := hA.instL hls
      have sA : Sound K O (Γ0.map (VExpr.instL ls)) (A.instL ls) (A.instL ls0) (.sort (u.inst ls)) :=
        sound henv hΓ₀ hv (IsDefEq.strong hE hΓl eL)
      have sA0 : Sound K O (Γ0.map (VExpr.instL ls)) (A.instL ls0) (A.instL ls0) (.sort (u.inst ls)) :=
        sound henv hΓ₀ hv (IsDefEq.strong hE hΓl eL.hasType.2)
      have eAs := subst_defeq henv hΓ₀ hf (eL.mono hv.le)
      have ht0 := IsDefEq.defeqDF eAs ht
      have hx0 : RealAtL K (Obs K O (A.instL ls0) σ ρ) t ((A.instL ls0).subst σ) x :=
        (realAtL_iff x).2 fun b hb => RealAt.move (fun τ h => ((sA σ σ ρ hf).1 τ).1 h) (sA0.tyReal hf)
          (.inr (.one eAs)) ht0 b ((realAtL_iff x).1 hx b hb)
      have hf' : Fits K O ((A :: Γ0).map (VExpr.instL ls)) (σ.cons t) (σ.cons t) (ρ.cons (· ∈ x)) :=
        Fits.cons' henv hΓ₀ hf (hAl.mono hv.le) sA ht ((realAtL_iff x).1 hx)
      have hΓ' : OnCtx (A :: Γ0) (E.IsType U') := ⟨hΓ, u, hA⟩
      obtain ⟨es0, h0, hF⟩ := ih h hΓ' ⟨v, hB⟩ hf'
      exact ⟨_, .cons ht0 hx0 h0, .cons rfl hF⟩

end Fit2


/-! ## The ι rule's pieces -/

theorem forall₂_len {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (forall₂_len h)

theorem map_range_getD {α β : Type} [Inhabited α] (l : List α) (f : α → β) :
    (List.range l.length).map (fun a => f (l[a]?.getD default)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by simpa using h1)]; rfl

theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ {l : List α} {i j : Nat}, (l.map f).Nodup →
    (hi : i < l.length) → (hj : j < l.length) → f l[i] = f l[j] → i = j
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: l, 0, j + 1, hn, _, hj, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    exact absurd (h ▸ List.mem_map_of_mem (f := f) (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))) hn.1
  | _ :: l, i + 1, 0, hn, hi, _, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    exact absurd (h ▸ List.mem_map_of_mem (f := f) (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))) hn.1
  | _ :: l, i + 1, j + 1, hn, hi, hj, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    exact congrArg (· + 1) (nodup_map_inj f hn.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h)

open Soulgem.Spec in
/-- The index arguments of the ι rule's left side. -/
def iIdx (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) : List VExpr := (b.rulePieces kp d q).2.2.1

open Soulgem.Spec in
/-- The constructor application of the ι rule's left side. -/
def iIntro (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) : VExpr := (b.rulePieces kp d q).2.2.2.1

open Soulgem.Spec in
/-- The left side of the ι rule under its telescope. -/
def iotaLb (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) : VExpr :=
  .app (appN (.const (b.recName d) (b.recLevels kp))
    (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.pre ++ iIdx kp b d q)) (iIntro kp b d q)

open Soulgem.Spec in
/-- The result type of the ι rule under its telescope. -/
def iotaRes (kp : Soulgem.Spec.KProfile) (b : SBlock) (d q : Nat) : VExpr :=
  .app (appN (Spec.var (b.pre + (iCtor b d q).fields.length) (b.nparams + d)) (iIdx kp b d q)) (iIntro kp b d q)

open Soulgem.Spec in
theorem iFs_length {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) : (b.rulePieces kp d q).1.length = (iCtor b d q).fields.length := by
  simp [SBlock.rulePieces, iCtor]

open Soulgem.Spec in
theorem iotaTel_length {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) :
    (iotaTel kp b d q).length = b.pre + (iCtor b d q).fields.length := by
  rw [iotaTel, List.length_append, iFs_length]
  simp [SBlock.preTel, SBlock.pre, SBlock.nctors, SBlock.ctors, SBlock.ctorBase, SBlock.ntypes,
    List.length_flatMap]
  rw [map_range_getD b.types (fun t => t.ctors.length), Nat.add_assoc]

open Soulgem.Spec in
theorem iota_eq {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) : b.iota kp d q =
    { uvars := b.recUvars kp, lhs := lamTelE (iotaTel kp b d q) (iotaLb kp b d q),
      rhs := lamTelE (iotaTel kp b d q) (iotaRhs kp b d q), type := Soulgem.forallTel (iotaTel kp b d q) (iotaRes kp b d q) } := by
  have h := iFs_length (kp := kp) b d q
  simp only [SBlock.iota, iotaTel, iotaLb, iotaRhs, iotaRes, iIdx, iIntro, spec_lamTel_eq, spec_forallTel_eq,
    spec_appN_eq, h]

open Soulgem.Spec in
theorem iIntro_eq {kp : Soulgem.Spec.KProfile} (b : SBlock) (d q : Nat) : iIntro kp b d q =
    appN (.const (iCtor b d q).name (b.blockLevels kp))
      (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.nparams ++
        Spec.vars (b.pre + (iCtor b d q).fields.length) b.pre (iCtor b d q).fields.length) := rfl


theorem TelRaw.length_eq {K : Base} {O : Oracle} {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') : es.length = tel.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem TelRaw.entry_type {K : Base} {O : Oracle} {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') :
    ∀ i (hi : i < es.length) (ht : i < tel.length), (es[i]'hi).1 = (tel[i]'ht).subst (entσ σ (es.take i)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons _ _ _ ih =>
    intro i hi ht
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.getElem_cons_succ, List.take_succ_cons]
      exact ih i (by simpa using hi) (by simpa using ht)

theorem appN_snoc (f a : VExpr) (as : List VExpr) : appN f (as ++ [a]) = .app (appN f as) a := by
  unfold appN; rw [List.foldl_append]; rfl

theorem forall₂_append_intro {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {l1' l2' : List β}, List.Forall₂ R l1 l1' → List.Forall₂ R l2 l2' →
    List.Forall₂ R (l1 ++ l2) (l1' ++ l2')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hF, h2 => .cons h (forall₂_append_intro hF h2)

theorem forall₂_transfer {α : Type} {S : α → (VExpr × VExpr × List Tok) → Prop}
    (hS : ∀ x e e', e.2 = e'.2 → S x e' → S x e) :
    ∀ {xs : List α} {es es0 : List (VExpr × VExpr × List Tok)}, List.Forall₂ S xs es →
    List.Forall₂ (fun e0 e => e0.2 = e.2) es0 es → List.Forall₂ S xs es0
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hF, .cons h' hF' => .cons (hS _ _ _ h' h) (forall₂_transfer hS hF hF')



end Glued
end VEnv
end Lean4Lean
