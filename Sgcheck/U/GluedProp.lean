import Sgcheck.U.GluedM3Bwd

/-! # The ι rules of a block that eliminates only into `Prop`

A block with `¬ b.large` has a motive of type `... → Sort 0`, so the ι rule's result type `motive idx (ctor ...)`
is a proposition under the rule's telescope, and the rule is sound by `propRule_sound` for every level of the block
(a level that is never zero is the other kind). This file types the result: the result type of a spine over a head
typed at a Π-telescope (`hasType_appN_res`), a variable looked up in a reversed telescope, and the motive's type
ending in `Sort 0`. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

/-! ## The type of a whole spine -/

/-- A spine over a head typed at a Π-telescope has the telescope's result as its type. -/
theorem hasType_appN_res {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as tel : List VExpr) (f res : VExpr) (σ : Subst) {R : VExpr},
    as.length = tel.length → env.HasType U Γ (appN f as) R →
    env.HasType U Γ f ((forallTel tel res).subst σ) →
    env.IsDefEqU U Γ R (res.subst (tσ σ as))
  | [], [], f, res, σ, _, _, h, hf => by
    obtain ⟨u, e⟩ := hI.uniq henv hΓ h hf
    exact ⟨_, e⟩
  | [], _ :: _, _, _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | a :: as, A :: tel, f, res, σ, _, hl, h, hf => by
    obtain ⟨T, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨A', B', hf', ha⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨u, e⟩ := hI.uniq henv hΓ hf hf'
    obtain ⟨⟨v, eA⟩, -⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have ha' : env.HasType U Γ a (A.subst σ) := .defeqDF eA.symm ha
    have hfa : env.HasType U Γ (.app f a) ((forallTel tel res).subst (σ.cons a)) := by
      have := IsDefEq.appDF hf ha'; rwa [inst_subst_lift] at this
    exact hasType_appN_res hI henv hΓ as tel (.app f a) res (σ.cons a) (by simpa using hl) h hfa

/-! ## Types that end in `Sort 0` -/

/-- `T` is a Π-telescope of `m` binders ending in `Sort 0`. -/
def EndsProp (m : Nat) (T : VExpr) : Prop := ∃ tel, tel.length = m ∧ T = forallTel tel (.sort .zero)

theorem liftN_forallTel_sort (n : Nat) : ∀ (tel : List VExpr) (k : Nat),
    ∃ tel', tel'.length = tel.length ∧ (forallTel tel (.sort .zero)).liftN n k = forallTel tel' (.sort .zero)
  | [], _ => ⟨[], rfl, rfl⟩
  | A :: tel, k => by
    obtain ⟨tel', hl, he⟩ := liftN_forallTel_sort n tel (k + 1)
    exact ⟨A.liftN n k :: tel', by simp [hl], by simp only [forallTel, VExpr.liftN, he]⟩

theorem EndsProp.lift {m : Nat} {T : VExpr} (h : EndsProp m T) : EndsProp m T.lift := by
  obtain ⟨tel, rfl, rfl⟩ := h
  obtain ⟨tel', hl, he⟩ := liftN_forallTel_sort 1 tel 0
  exact ⟨tel', hl, he⟩

/-! ## A variable of a reversed telescope -/

theorem lookup_shift {P : VExpr → Prop} (hP : ∀ A, P A → P A.lift) : ∀ (l Γ : List VExpr) {i : Nat} {T : VExpr},
    Lookup Γ i T → P T → ∃ T', Lookup (l ++ Γ) (l.length + i) T' ∧ P T'
  | [], _, i, T, h, hT => ⟨T, by simpa using h, hT⟩
  | x :: l, Γ, i, T, h, hT => by
    obtain ⟨T', h', hT'⟩ := lookup_shift hP l Γ h hT
    refine ⟨T'.lift, ?_, hP _ hT'⟩
    have : (x :: l).length + i = (l.length + i) + 1 := by simp; omega
    rw [this]; exact .succ h'

/-- Entry `j` of a telescope is looked up, in the reversed telescope over `Γ0`, at index `len - 1 - j`. -/
theorem lookup_rev {P : VExpr → Prop} (hP : ∀ A, P A → P A.lift) : ∀ (tel Γ0 : List VExpr) (j : Nat)
    (hj : j < tel.length), P tel[j] → ∃ T, Lookup (tel.reverse ++ Γ0) (tel.length - 1 - j) T ∧ P T
  | [], _, _, hj, _ => absurd hj (by simp)
  | A :: tel, Γ0, 0, _, hA => by
    obtain ⟨T, h, hT⟩ := lookup_shift hP tel.reverse (A :: Γ0) (Lookup.zero (ty := A)) (i := 0) (hP A hA)
    refine ⟨T, ?_, hT⟩
    rw [List.reverse_cons, List.append_assoc]
    simpa using h
  | A :: tel, Γ0, j + 1, hj, hA => by
    obtain ⟨T, h, hT⟩ := lookup_rev hP tel (A :: Γ0) j (by simpa using hj) hA
    refine ⟨T, ?_, hT⟩
    rw [List.reverse_cons, List.append_assoc]
    simp only [List.length_cons, Nat.add_sub_cancel, List.singleton_append]
    rwa [show tel.length - (j + 1) = tel.length - 1 - j by omega]

/-! ## The motive of a block that eliminates only into `Prop` -/

theorem forallTel_snoc (r a : VExpr) : ∀ l : List VExpr, forallTel (l ++ [a]) r = forallTel l (.forallE a r)
  | [] => rfl
  | A :: l => by simp only [List.cons_append, forallTel, forallTel_snoc r a l]

open Soulgem.Spec in
theorem motiveTy_ends {b : SBlock} (hl : b.large = false) (j : Nat) :
    EndsProp ((b.types[j]!).indices.length + 1) (b.motiveTy j) := by
  have e : b.elimSort = .sort .zero := by simp [SBlock.elimSort, hl]
  unfold SBlock.motiveTy
  simp only [e, spec_forallTel_eq]
  refine ⟨_, ?_, (forallTel_snoc _ _ _).symm⟩
  simp

open Soulgem.Spec in
theorem iotaTel_motive (b : SBlock) {d : Nat} (q : Nat) (hd : d < b.ntypes) :
    ∃ h : b.nparams + d < (iotaTel b d q).length, (iotaTel b d q)[b.nparams + d] = b.motiveTy d := by
  have hl := preTel_length b d q
  have hlt : b.nparams + d < b.preTel.length := by rw [hl]; simp only [SBlock.pre, SBlock.ntypes] at hd ⊢; omega
  refine ⟨by rw [iotaTel_length]; simp only [SBlock.pre, SBlock.ntypes] at hd ⊢; omega, ?_⟩
  simp only [iotaTel]
  rw [List.getElem_append_left hlt]
  simp only [SBlock.preTel]
  simp only [SBlock.ntypes] at hd
  have h1 : b.nparams + d < (List.map (fun i => b.binder b.params[i]!) (List.range b.nparams) ++
      List.map b.motiveTy (List.range b.ntypes)).length := by
    simp only [List.length_append, List.length_map, List.length_range, SBlock.ntypes]; omega
  have h2 : (List.map (fun i => b.binder b.params[i]!) (List.range b.nparams)).length ≤ b.nparams + d := by
    simp only [List.length_map, List.length_range]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right h2]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, Nat.add_sub_cancel_left]

open Soulgem.Spec in
/-- The ι rule's result type is a proposition under the rule's telescope, for a block with `¬ large`. -/
theorem iotaRes_prop {b : SBlock} {d q : Nat} (hl : b.large = false) (hd : d < b.ntypes)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length) {E : VEnv} (hE : E.Ordered)
    (hI : E.InjChain) (hwf : (b.iota d q).WF E) :
    E.HasType b.recUvars (iotaTel b d q).reverse (iotaRes b d q) (.sort .zero) := by
  have heq := iota_eq b d q
  rw [heq] at hwf
  have hL : TelTyped E b.recUvars [] (iotaTel b d q) (iotaLb b d q) (iotaRes b d q) :=
    telTyped_of_hasType hI hE trivial hwf.1
  have hctx := Glued.TelTyped.ctx hL trivial
  have hbody := Glued.TelTyped.body hL
  rw [List.append_nil] at hctx hbody
  obtain ⟨u, hres⟩ := IsDefEq.isType hE hctx hbody
  obtain ⟨hlt, hent⟩ := iotaTel_motive b q hd
  obtain ⟨T, hlk, tel', hlen, rfl⟩ := lookup_rev (P := EndsProp ((b.types[d]!).indices.length + 1))
    (fun _ h => h.lift) (iotaTel b d q) [] (b.nparams + d) hlt (hent ▸ motiveTy_ends hl d)
  rw [List.append_nil] at hlk
  have hvar := (IsDefEq.bvar hlk : E.HasType b.recUvars _ _ _)
  have hres' : iotaRes b d q = appN (.bvar ((iotaTel b d q).length - 1 - (b.nparams + d)))
      (iIdx b d q ++ [iIntro b d q]) := by
    rw [appN_snoc, iotaTel_length]; rfl
  rw [hres'] at hres ⊢
  have hlen' : (iIdx b d q ++ [iIntro b d q]).length = tel'.length := by
    simp [iIdx_length, hidx, hlen]
  have := hasType_appN_res hI hE hctx (iIdx b d q ++ [iIntro b d q]) tel' _ (.sort .zero) .id hlen' hres
    (by rw [subst_id]; exact hvar)
  obtain ⟨w, hdf⟩ := this
  have wf := hdf.sort_inv_l hE
  exact .defeqDF (hI.retype hE hctx hdf (.sortDF wf wf rfl)) hres

end Glued
end VEnv
end Lean4Lean
