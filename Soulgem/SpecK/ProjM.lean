import Soulgem.SpecK.Sound

/-! # Spec_K step 5, part H1 (PROJM): member sites of a plain record, their meaning

`projVR` (Defs.lean) reads field `i` of a major of member `j` through the member's recursor, with the induction
hypotheses of the recursive minors and the major's indices. This file proves what the member image means:
* `projVR_eq_projVM`: where step 1's eta reading applies (no recursive field, no index) the two terms are equal;
* `rec_iotaR`, `rec_valR`, `projVR_val`, `projVR_scoped`, `body_val_mem`, `mImage_val_core`: the recursor's value on a
  constructor with induction hypotheses, the projection's value, and its constants;
* `mImage_val_plain`: in a model of the whole environment carrying `RecInv` (`CanonR.agreeAll` gives the agreement
  with the block's `M₃`), the image of field `i` of a major equal to the constructor value `enc fs` is `fs`'s entry;
* `mImage_proof_val`: the image at a member site whose type is a proposition denotes `pt`.
It is generated from parts the dev loop builds; no declaration here is
read by `Defs.lean` or `Sound.lean`. -/


namespace Soulgem
/-! # PROJM H1 proofs (a file that this repository does not hold) -/
namespace SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec

theorem ihTel_nil {b : SBlock} {motive : Nat → VExpr} {c : SCtor} (h : c.recFields = []) (d : Nat) :
    b.ihTel motive c d = [] := by
  unfold SBlock.ihTel; rw [h]; rfl

/-- `projVR` is `projVM` where `projVM` applies (no recursive field in the block, no index at member
  `j`). -/
theorem projVR_eq_projVM (b : SBlock) (j : Nat) (c : SCtor) (hnr : b.nonRec = true) (hj : j < b.ntypes)
    (hc : c ∈ (b.types[j]!).ctors)
    (hix : (b.types[j]!).indices = []) :
    ∀ (i d : Nat) (y : VExpr), b.projVR j c d [] y i = b.projVM j c d y i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro d y
    rw [SBlock.projVR, SBlock.projVM]
    simp only [hix, List.length_nil, Nat.add_zero, List.range_zero, List.map_nil, List.nil_append, List.append_nil, vars]
    have key : ∀ k, k < i → ∀ d' y', b.projVR j c d' [] y' (i - 1 - k) = b.projVM j c d' y' (i - 1 - k) :=
      fun k hk d' y' => ih _ (by omega) d' y'
    have key2 : ∀ k d' y' (h : k < i), b.projVR j c d' [] y' (i - 1 - k) = b.projVM j c d' y' (i - 1 - k) :=
      fun k d' y' h => key k h d' y'
    simp (config := {contextual := true}) only [key2, dite_false]
    congr 1
    congr 1
    congr 1
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    apply List.map_congr_left
    intro c' hc'
    have hk' : k < b.ntypes := List.mem_range.mp hk
    have h0 := BlockModel.nonRec_recFields hnr hk' hc'
    have h1 := BlockModel.nonRec_recFields hnr hj hc
    simp only [ihTel_nil h0, ihTel_nil h1, List.append_nil, List.length_nil, Nat.add_zero]
    rfl
end SpecK
end Soulgem

/-! # Meaning of a member projection, part A: the induction-hypothesis binders of a member
  projection's minors

`SBlock.ihTel` (the skeleton) writes the induction-hypothesis binders of a minor premise as terms under the
projection's own `d` binders. `SBlock.minorTy` writes them over the recursor's `D = n + K + base +
  q`
binders with the motives as variables. `ihBinder_eq` says the two read the same set. -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace Spec.SBlock
/-- The field binders of constructor `c`'s minor premise placed at `D` (`minorTy`'s). -/
def minorFlds (b : SBlock) (c : SCtor) (D : Nat) : List VExpr :=
  (List.range c.fields.length).map fun a =>
    b.binder (place (b.nparams + a) (b.σ1 D) (D + a) (c.fields[a]!).ty)

/-- The induction-hypothesis binders of constructor `c`'s minor premise placed at `D` (`minorTy`'s). -/
def minorIhs (b : SBlock) (c : SCtor) (D : Nat) : List VExpr :=
  let n := b.nparams
  let nf := c.fields.length
  let R := c.recFields
  (List.range R.length).map fun r =>
    let (a, xs, k, idx) := R[r]!
    let E := D + nf + r
    let nx := xs.length
    let xsP := (List.range nx).map fun e =>
      b.binder (place (n + a + e) (b.σ2 a D E) (E + e) xs[e]!)
    let d := E + nx
    let idxP := idx.map fun t => b.sh (place (n + a + nx) (b.σ2 a D E) d t)
    forallTel xsP (.app (appN (var d (n + k)) idxP) (appN (var d (D + a)) (vars d E nx)))

theorem minorTy_eq (b : SBlock) (j : Nat) (c : SCtor) (D : Nat) :
    b.minorTy j c D = forallTel (b.minorFlds c D ++ b.minorIhs c D)
      (.app (appN (var (D + c.fields.length + c.recFields.length) (b.nparams + j))
        (c.idx.map fun t => b.sh (place (b.nparams + c.fields.length) (b.σ1 D)
          (D + c.fields.length + c.recFields.length) t)))
        (appN (.const c.name b.blockLevels) (vars (D + c.fields.length + c.recFields.length) 0 b.nparams ++
          vars (D + c.fields.length + c.recFields.length) D c.fields.length))) := rfl

theorem minorIhs_length (b : SBlock) (c : SCtor) (D : Nat) : (b.minorIhs c D).length = c.recFields.length := by
  simp [minorIhs]

theorem ihTel_length (b : SBlock) (motive : Nat → VExpr) (c : SCtor) (d : Nat) :
    (b.ihTel motive c d).length = c.recFields.length := by
  simp [SBlock.ihTel]
end Spec.SBlock

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- **The induction-hypothesis binders agree.** -/
theorem ihBinder_eq {k q : Nat} {c' : SCtor} (hcq : (ctorsOf b k)[q]? = some c') {ls : List Nat}
    (hl : ls.length = b.uvars) (lv : VLevel) {ps zs mots mins₀ : List V} (hps : Ext M ls b.params [] ps)
    {d : Nat} (hd : b.nparams + zs.length = d) (hmotl : mots.length = b.ntypes)
    (hmin0 : mins₀.length = b.ctorBase k + q) (motv : Nat → VExpr)
    (hmotv : ∀ k' < b.ntypes, interp (M₃ M b) ls (motv k') (ps ++ zs).reverse = mots.getD k' pt)
    {xs ihs : List V} (hfit : FFit M ls (carrier M ls b ps.reverse) c'.fields ps.reverse xs)
    {r : Nat} (hr : r < c'.recFields.length) (hihs : ihs.length = r)
    :
    interp (M₃ M b) ls ((b.ihTel motv c' d).getD r (.bvar 0)) ((xs ++ ihs).reverse ++ (ps ++ zs).reverse) =
    interp (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
      ((b.minorIhs c' (b.nparams + b.ntypes + b.ctorBase k + q)).getD r (.bvar 0))
      ((xs ++ ihs).reverse ++ (ps ++ mots ++ mins₀).reverse) := by
  have hc : c' ∈ (b.types[k]!).ctors := List.mem_of_getElem? hcq
  have hk : k < b.ntypes := lt_of_ctor hcq
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hfl : xs.length = c'.fields.length := hfit.length_eq
  have hbl : blev b (if b.large then lv.eval ls :: ls else ls) = ls := blev_rec b hl (lv.eval ls)
  have hR : (c'.recFields)[r]! = (c'.recFields)[r] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  generalize hD : b.nparams + b.ntypes + b.ctorBase k + q = D
  have hDl : ps.length + (mots ++ mins₀).length = D := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  unfold SBlock.ihTel SBlock.minorIhs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some, hR]
  rcases hx : c'.recFields[r] with ⟨a, xsR, kk, idx⟩
  have hmem : (a, xsR, kk, idx) ∈ c'.recFields := hx ▸ List.getElem_mem hr
  obtain ⟨ha, hcert⟩ := recFields_mem hmem
  simp only at ha hcert
  obtain ⟨hkk, hidxl, hxs, hidx, hann, hcl, hidxc⟩ := S.rec_field hk hc ha hcert
  have hdl : ps.length + zs.length = d := by omega
  have hEl : d + xs.length + ihs.length = d + c'.fields.length + r := by omega
  have hEl' : D + xs.length + ihs.length = D + c'.fields.length + r := by omega
  have hclx : ∀ e (he : e < xsR.length), (consumeAnn xsR[e]!).ClosedN (b.nparams + a + e) := by
    intro e he
    obtain ⟨_, hdf⟩ := hann e he
    have hcl' := hdf.closedN' S.good₁.1 (hcl e (Nat.le_of_lt he))
    have hlen : ((xsR.take e).reverse ++ fctx b c' a).length = b.nparams + a + e := by
      have hm : min a c'.fields.length = a := Nat.min_eq_left (Nat.le_of_lt ha)
      have hm' : min e xsR.length = e := Nat.min_eq_left (Nat.le_of_lt he)
      simp only [fctx, List.length_append, List.length_reverse, List.length_map, List.length_take,
        List.length_range, hm, hm']
      simp only [SBlock.nparams]; omega
    have := hcl'.2.1
    rwa [hlen] at this
  simp only []
  rw [interp_forallTel, interp_forallTel]
  refine piTel_transfer (by simp) (fun e he he' zs' hzs' => ?_) fun ys hys => ?_
  · have he2 : e < xsR.length := by simpa using he
    have hze : zs'.length = e := by
      rw [Ext.length_eq _ _ hzs']; simp only [List.length_take, List.length_map, List.length_range]; omega
    have hrevL : zs'.reverse ++ ((xs ++ ihs).reverse ++ (ps ++ zs).reverse) =
        (ps ++ zs ++ xs ++ ihs ++ zs').reverse := by simp
    have hrevR : zs'.reverse ++ ((xs ++ ihs).reverse ++ (ps ++ mots ++ mins₀).reverse) =
        (ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ zs').reverse := by simp
    have hσL : ∀ L < b.nparams + a + e, b.σ2 a d (d + c'.fields.length + r) L < d + c'.fields.length + r + e :=
      fun L hL => by unfold SBlock.σ2; split <;> (try split) <;> omega
    have hσR : ∀ L < b.nparams + a + e, b.σ2 a D (D + c'.fields.length + r) L < D + c'.fields.length + r + e :=
      fun L hL => by unfold SBlock.σ2; split <;> (try split) <;> omega
    have hpL := pull_σ2 b (mid := zs) (fs := xs) (mid2 := ihs) (zs := zs') hplen hdl hEl (Nat.le_of_lt (hfl ▸ ha))
    have hpR := pull_σ2 b (mid := mots ++ mins₀) (fs := xs) (mid2 := ihs) (zs := zs') hplen hDl hEl'
      (Nat.le_of_lt (hfl ▸ ha))
    rw [hze] at hpL hpR
    simp only [List.getElem_map, List.getElem_range, SBlock.binder, SBlock.sh, consumeAnn_instL,
      consumeAnn_place, interp_instL, hbl]
    rw [hrevL, hrevR,
      interp_place _ _ _ _ _ _ _ (hclx e he2) (by simp only [List.length_append]; omega) hσL,
      interp_place _ _ _ _ _ _ _ (hclx e he2) (by simp only [List.length_append]; omega) hσR, hpL, hpR]
  · have hzl : ys.length = xsR.length := by rw [Ext.length_eq _ _ hys]; simp
    have hσL : ∀ L < b.nparams + a + xsR.length,
        b.σ2 a d (d + c'.fields.length + r) L < d + c'.fields.length + r + xsR.length :=
      fun L hL => by unfold SBlock.σ2; split <;> (try split) <;> omega
    have hσR : ∀ L < b.nparams + a + xsR.length,
        b.σ2 a D (D + c'.fields.length + r) L < D + c'.fields.length + r + xsR.length :=
      fun L hL => by unfold SBlock.σ2; split <;> (try split) <;> omega
    have hpL := pull_σ2 b (mid := zs) (fs := xs) (mid2 := ihs) (zs := ys) hplen hdl hEl (Nat.le_of_lt (hfl ▸ ha))
    have hpR := pull_σ2 b (mid := mots ++ mins₀) (fs := xs) (mid2 := ihs) (zs := ys) hplen hDl hEl'
      (Nat.le_of_lt (hfl ▸ ha))
    rw [hzl] at hpL hpR
    have hWL : (ps ++ zs ++ xs ++ ihs ++ ys).length = d + c'.fields.length + r + xsR.length := by
      simp only [List.length_append]; omega
    have hWR : (ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys).length = D + c'.fields.length + r + xsR.length := by
      simp only [List.length_append]; omega
    have hrevL : ys.reverse ++ ((xs ++ ihs).reverse ++ (ps ++ zs).reverse) =
        (ps ++ zs ++ xs ++ ihs ++ ys).reverse := by simp
    have hrevR : ys.reverse ++ ((xs ++ ihs).reverse ++ (ps ++ mots ++ mins₀).reverse) =
        (ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys).reverse := by simp
    have hhead : interp (M₃ M b) ls ((motv kk).liftN (d + c'.fields.length + r + xsR.length - d))
        (ys.reverse ++ ((xs ++ ihs).reverse ++ (ps ++ zs).reverse)) = mots.getD kk pt := by
      have hh := interp_liftN (M₃ M b) ls (d + c'.fields.length + r + xsR.length - d) (motv kk) 0 []
        (ys.reverse ++ (xs ++ ihs).reverse) (ps ++ zs).reverse rfl
        (by simp only [List.length_append, List.length_reverse]; omega)
      simp only [List.nil_append, List.append_assoc] at hh
      rw [hh]
      exact hmotv kk hkk
    have hmotR : (ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys).getD (b.nparams + kk) pt = mots.getD kk pt := by
      simp only [List.append_assoc]
      rw [getD_append_ge (by omega), show b.nparams + kk - ps.length = kk by omega,
        getD_append_lt (by omega)]
    have hfldL : (ps ++ zs ++ xs ++ ihs ++ ys).getD (d + a) pt = xs.getD a pt := by
      rw [show ps ++ zs ++ xs ++ ihs ++ ys = (ps ++ zs) ++ (xs ++ (ihs ++ ys)) by simp,
        getD_append_ge (by simp only [List.length_append]; omega), show d + a - (ps ++ zs).length = a by simp only [List.length_append]; omega,
        getD_append_lt (by omega)]
    have hfldR : (ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys).getD (D + a) pt = xs.getD a pt := by
      rw [show ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys = (ps ++ (mots ++ mins₀)) ++ (xs ++ (ihs ++ ys)) by simp,
        getD_append_ge (by simp only [List.length_append]; omega), show D + a - (ps ++ (mots ++ mins₀)).length = a by simp only [List.length_append]; omega,
        getD_append_lt (by omega)]
    have hdropL : ((ps ++ zs ++ xs ++ ihs ++ ys).drop (d + c'.fields.length + r)).take xsR.length = ys := by
      rw [show d + c'.fields.length + r = (ps ++ zs ++ xs ++ ihs).length by simp only [List.length_append]; omega,
        List.drop_left, ← hzl, List.take_length]
    have hdropR : ((ps ++ (mots ++ mins₀) ++ xs ++ ihs ++ ys).drop (D + c'.fields.length + r)).take xsR.length = ys := by
      rw [show D + c'.fields.length + r = (ps ++ (mots ++ mins₀) ++ xs ++ ihs).length by
          simp only [List.length_append]; omega,
        List.drop_left, ← hzl, List.take_length]
    rw [hrevR]
    simp only [interp]
    rw [interp_appN, interp_appN, interp_appN, interp_appN, hhead, interp_var _ _ hWR (by omega),
      interp_var _ _ hWR (by omega), interp_vars _ _ hWR (by omega), hmotR, hfldR, hdropR]
    rw [hrevL, interp_var _ _ hWL (by omega), interp_vars _ _ hWL (by omega), hfldL, hdropL]
    have hbl' : b.blockLevels.map (VLevel.eval (if b.large = true then VLevel.eval ls lv :: ls else ls)) = ls :=
      hbl
    congr 2
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp]
    rw [interp_place _ _ _ _ _ _ _ (hidxc t ht) hWL hσL, interp_sh_place (M₃ M b) _ b _ _ _ t _ (hidxc t ht) hWR hσR,
      hbl', hpL, hpR]

end Setting
end BlockModel
end Soulgem

/-! # PROJM H1 meaning, part B: a member projection's minor premise read in the recursor's own binders

`minor_interp_eq`: the term `λ fields ihs, H` (the projection's minor, `etaFields ++ ihTel`) denotes the abstraction
over `minorTy`'s binders (`minorFlds ++ minorIhs`) of `H` read at the same values. -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- Values that fit `minorTy`'s field binders (read in the recursor's own context) fit the constructor's fields. -/
theorem fit_of_minorFlds {k q : Nat} {c' : SCtor} (hcq : (ctorsOf b k)[q]? = some c') {ls : List Nat}
    (hl : ls.length = b.uvars) (lv : VLevel) {ps mots mins₀ : List V} (hps : Ext M ls b.params [] ps)
    (hmotl : mots.length = b.ntypes) (hmin0 : mins₀.length = b.ctorBase k + q) {xs : List V}
    (hxs : Ext (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
      (b.minorFlds c' (b.nparams + b.ntypes + b.ctorBase k + q)) (ps ++ (mots ++ mins₀)).reverse xs) :
    FFit M ls (carrier M ls b ps.reverse) c'.fields ps.reverse xs := by
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hk : k < b.ntypes := lt_of_ctor hcq
  have hc_mem : c' ∈ (b.types[k]!).ctors := List.mem_of_getElem? hcq
  have hbl : blev b (if b.large then lv.eval ls :: ls else ls) = ls := blev_rec b hl (lv.eval ls)
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hD : ps.length + (mots ++ mins₀).length = b.nparams + b.ntypes + b.ctorBase k + q := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  have hpsM : Ext (M₃ M b) ls b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mp hps
  have hpS : Sat (M₃ M b) (blev b (if b.large then lv.eval ls :: ls else ls)) b.params.reverse ps.reverse := by
    rw [hbl]; simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM
  have hxE : Ext (M₃ M b) ls (c'.fields.map (·.ty)) ps.reverse xs := by
    have := (S.ext_fields hM3 hplen hk hc_mem (mid := mots ++ mins₀)
      (D := b.nparams + b.ntypes + b.ctorBase k + q) hD hpS xs).mp hxs
    rwa [hbl] at this
  have hxl : xs.length = c'.fields.length := by rw [Ext.length_eq _ _ hxE]; simp
  have hsat3 : Sat (M₃ M b) ls (Setting.fctx b c' c'.fields.length) (xs.reverse ++ ps.reverse) := by
    have := Sat.of_ext (by simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM) hxE
    simpa [Setting.fctx] using this
  have hsatc := (Sat.congrM' (M' := Setting.Mc M b) (fun x hx => hag x hx)
    (S.fctx_consts hk hc_mem c'.fields.length (Nat.le_refl _))).mp hsat3
  have := (S.ffit_iff_sat (carrier_tupleFn M b) hl hk hc_mem hps c'.fields.length (Nat.le_refl _) xs hxl).mpr hsatc
  simpa using this

/-- **The projection's minor premise in the recursor's binders.** -/
theorem minor_interp_eq {k q : Nat} {c' : SCtor} (hcq : (ctorsOf b k)[q]? = some c') {ls : List Nat}
    (hl : ls.length = b.uvars) (lv : VLevel) {ps zs mots mins₀ : List V} (hps : Ext M ls b.params [] ps)
    {d : Nat} (hd : b.nparams + zs.length = d) (hmotl : mots.length = b.ntypes)
    (hmin0 : mins₀.length = b.ctorBase k + q) (motv : Nat → VExpr)
    (hmotv : ∀ k' < b.ntypes, interp (M₃ M b) ls (motv k') (ps ++ zs).reverse = mots.getD k' pt)
    (H : VExpr) :
    interp (M₃ M b) ls (Spec.lamTel (b.etaFields c' d ++ b.ihTel motv c' d) H) (ps ++ zs).reverse =
      Soulgem.lamTel (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
        (b.minorFlds c' (b.nparams + b.ntypes + b.ctorBase k + q) ++
          b.minorIhs c' (b.nparams + b.ntypes + b.ctorBase k + q))
        (fun ρ => interp (M₃ M b) ls H
          (ρ.take (c'.fields.length + c'.recFields.length) ++ (ps ++ zs).reverse))
        (ps ++ mots ++ mins₀).reverse := by
  have hk : k < b.ntypes := lt_of_ctor hcq
  have hc_mem : c' ∈ (b.types[k]!).ctors := List.mem_of_getElem? hcq
  have hbl : blev b (if b.large then lv.eval ls :: ls else ls) = ls := blev_rec b hl (lv.eval ls)
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hD : ps.length + (mots ++ mins₀).length = b.nparams + b.ntypes + b.ctorBase k + q := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  generalize hDD : b.nparams + b.ntypes + b.ctorBase k + q = D at hD
  rw [interp_lamTel', lamTel_append', lamTel_append' (b.minorFlds c' D)]
  refine lamTel_transfer (by simp [SBlock.etaFields, SBlock.minorFlds]) (fun a ha ha' ys hys => ?_)
    fun xs hxs => ?_
  · have ha2 : a < c'.fields.length := by simpa [SBlock.minorFlds] using ha'
    have hya : ys.length = a := by
      rw [Ext.length_eq _ _ hys, List.length_take]; simp [SBlock.minorFlds]; omega
    simp only [SBlock.etaFields, SBlock.minorFlds, List.getElem_map, List.getElem_range,
      SBlock.binder, SBlock.sh, consumeAnn_instL, consumeAnn_place, SBlock.place',
      interp_instL, hbl]
    have hcl := closedN_consumeAnn _
      (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hk hc_mem ha2).1
    rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp,
      show ys.reverse ++ (ps ++ mots ++ mins₀).reverse = (ps ++ (mots ++ mins₀) ++ ys).reverse by simp,
      interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
        (fun L hL => by unfold SBlock.σ1; split <;> omega),
      interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
        (fun L hL => by unfold SBlock.σ1; split <;> omega),
      pull_σ1 b hplen (mid := zs) (by omega) a hya,
      pull_σ1 b hplen (mid := mots ++ mins₀) hD a hya]
  · have hfit := S.fit_of_minorFlds h2 h3 hcq hl lv hps hmotl hmin0 (by rw [hDD]; simpa using hxs)
    have hxl : xs.length = c'.fields.length := hfit.length_eq
    refine lamTel_transfer (by simp [SBlock.ihTel, SBlock.minorIhs]) (fun r hr hr' ihs hihs => ?_)
      fun ihs hihs => ?_
    · have hrR : r < c'.recFields.length := by simpa [SBlock.minorIhs] using hr'
      have hil : ihs.length = r := by
        rw [Ext.length_eq _ _ hihs, List.length_take]; simp [SBlock.minorIhs]; omega
      have := S.ihBinder_eq h2 h3 hcq hl lv hps hd hmotl hmin0 motv hmotv hfit hrR hil
      rw [hDD] at this
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr',
        List.reverse_append, List.append_assoc] using this
    · have hil : ihs.length = c'.recFields.length := by rw [Ext.length_eq _ _ hihs]; simp [SBlock.minorIhs]
      have htk : (ihs.reverse ++ (xs.reverse ++ (ps ++ mots ++ mins₀).reverse)).take
          (c'.fields.length + c'.recFields.length) = ihs.reverse ++ xs.reverse := by
        rw [← List.append_assoc, List.take_left' (by simp [hil, hxl]; omega)]
      rw [htk, List.append_assoc]

end Setting
end BlockModel
end Soulgem

/-! # PROJM H1 meaning, part C: iota for any constructor of any member, with its induction hypotheses

`ihVals_ext` is `minor_apply`'s induction-hypothesis step as a statement; `rec_iotaR` is `rec_iotaNR` without
the no-recursive-field and the index-free hypotheses, plus the induction hypotheses' membership. -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

omit h2 h3 in
/-- The induction hypotheses read off a recursor's graph lie in `minorTy`'s induction-hypothesis binders. -/
theorem ihVals_ext {M' : CInterp V} (hag : ∀ x, Dom env₁ x → M' x = Mc M b x) (hM' : IsModel M' env₁)
    {ls' : List Nat} {ps : List V} (hps : Ext M (blev b ls') b.params [] ps)
    {j : Nat} (hj : j < b.ntypes) {q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c)
    {mots mid : List V} {D : Nat} (hD : ps.length + mid.length = D) (hmidl : b.ntypes ≤ mid.length)
    (hmid : ∀ k < b.ntypes, mid.getD k pt = mots.getD k pt) {fsv : List V}
    (hfit : FFit M (blev b ls') (carrier M (blev b ls') b ps.reverse) c.fields ps.reverse fsv)
    {g : V} (hg : g ∈ˢ piSet (pred M (blev b ls') b ps.reverse (j, q, fsv)) (Bnd b mots)) :
    Ext M' ls' (b.minorIhs c D) (fsv.reverse ++ (ps ++ mid).reverse)
      (c.recFields.map (ihVal M (blev b ls') ps.reverse g fsv)) := by
  have hfl : fsv.length = c.fields.length := hfit.length_eq
  let R := c.recFields
  let ihv := R.map (ihVal M (blev b ls') ps.reverse g fsv)
  refine Ext.of_get (by simp [ihv, SBlock.minorIhs]) fun r h1 h2' => ?_
  have hr : r < R.length := by simpa [SBlock.minorIhs] using h2'
  simp only [SBlock.minorIhs, List.getElem_map, List.getElem_range, ihv]
  have hR : R[r]! = R[r] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  rw [hR]
  rcases hx : R[r] with ⟨a, xs, k, idx⟩
  have hmem : (a, xs, k, idx) ∈ c.recFields := hx ▸ List.getElem_mem hr
  have htk : ((R.map (ihVal M (blev b ls') ps.reverse g fsv)).take r).length = r := by
    simp; omega
  have hrev : ((R.map (ihVal M (blev b ls') ps.reverse g fsv)).take r).reverse ++
      (fsv.reverse ++ (ps ++ mid).reverse) =
      (ps ++ mid ++ fsv ++ (R.map (ihVal M (blev b ls') ps.reverse g fsv)).take r).reverse := by
    simp
  simp only []
  rw [hrev]
  exact S.ih_mem hag hM' hps hj hcq hD hmidl hmid hfit hg hmem _ (by rw [htk, hfl])

/-- **Iota for any constructor of any member**, at motives and minors typed as `pre_facts` reads them: the
recursor at the constructor is the minor applied to the fields and the induction hypotheses read off the
recursor's own graph, in the motive at the constructor's indices; the induction hypotheses lie in their binders. -/
theorem rec_iotaR {j q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c)
    {ls : List Nat} (hl : ls.length = b.recUvars) {ps mots mins : List V}
    (hP : Ext (M₃ M b) ls ((List.range b.nparams).map fun i => b.binder b.params[i]!) [] ps)
    (hT : Ext (M₃ M b) ls ((List.range b.ntypes).map b.motiveTy) (ps.reverse ++ []) mots)
    (hN : Ext (M₃ M b) ls (minorList b) ((ps ++ mots).reverse ++ []) mins)
    {fs : List V} (hfit : FFit M (blev b ls) (carrier M (blev b ls) b ps.reverse) c.fields
        ps.reverse fs) :
    let ihv := c.recFields.map (ihVal M (blev b ls) ps.reverse
      (graph (recAt M (blev b ls) b ps.reverse (elimLev b ls) mots mins)
        (pred M (blev b ls) b ps.reverse (j, q, fs))) fs)
    (ps ++ mots ++ mins ++ c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse)) ++
        [enc (blev b ls) b q fs]).foldl app
        (M₃ M b (b.recName j) (b.recLevels.map (VLevel.eval ls))) =
      (fs ++ ihv).foldl app (mins.getD (b.ctorBase j + q) pt) ∧
    (fs ++ ihv).foldl app (mins.getD (b.ctorBase j + q) pt) ∈ˢ
      app ((c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))).foldl app
        (mots.getD j pt)) (enc (blev b ls) b q fs) ∧
    Ext (M₃ M b) ls (b.minorIhs c (b.nparams + b.ntypes + b.ctorBase j + q))
      (fs.reverse ++ (ps ++ (mots ++ mins.take (b.ctorBase j + q))).reverse) ihv := by
  intro ihv
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hlb := blev_length b ls
  obtain ⟨hps, hmotl, hminl, hMot, hMin⟩ := S.pre_facts hag hM3
      (BlockModel.Setting.hctor₃ h2 h3) hP hT hN
  have hpre : Ext (M₃ M b) ls b.preTel [] (ps ++ mots ++ mins) := by
    rw [preTel_eq]
    exact Ext.append (Ext.append hP (by simpa using hT)) (by simpa using hN)
  have hiv : Ext M (blev b ls) (b.types[j]!).indices ps.reverse
      (c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))) :=
    S.ctor_result hlb hcq hps hfit
  have hK := S.hK
  have hs := S.hSmall hlb hps
  have hB := S.hBound hlb hps
  have hi := mkTower_mem_extSet M _ hiv
  have henc := enc_mem hK hs hB hj hcq hfit hi
  have hu : tagged j (mkTower (c.idx.map (interp M (blev b ls) · (fs.reverse ++ ps.reverse))))
      (enc (blev b ls) b q fs) ∈ˢ U M (blev b ls) b ps.reverse :=
    mem_unionSet.mpr ⟨j, hj, _, hi, _, henc, rfl⟩
  have hdec : Dec M (blev b ls) b ps.reverse (tagged j (mkTower (c.idx.map
      (interp M (blev b ls) · (fs.reverse ++ ps.reverse)))) (enc (blev b ls) b q fs)) (j, q, fs) :=
    ⟨_, hi, ⟨c, hcq, hfit, rfl⟩, rfl⟩
  have huq : elimLev b ls ≠ 0 → lev (blev b ls) b = 0 → HUniq M (blev b ls) b ps.reverse := by
    intro hr h0
    have hlg : b.large = true := by
      unfold elimLev at hr; revert hr; cases b.large <;> simp
    exact S.hUniq hlb hps h0 hlg
  have hcall := S.rec_call_eq h2 h3 hl hpre hps hmotl hminl hj hiv henc
  have hstep := rec_eq hK hs hB hMot hMin huq hu hdec
  have hrec := rec_mem hK hs hB hMot hMin huq hu
  have hgP : graph (recAt M (blev b ls) b ps.reverse (elimLev b ls) mots mins)
      (pred M (blev b ls) b ps.reverse (j, q, fs)) ∈ˢ
      piSet (pred M (blev b ls) b ps.reverse (j, q, fs)) (Bnd b mots) := by
    refine graph_mem_piSet fun x hx => ?_
    obtain ⟨c0, a, f, xs0, k0, idx0, ys, hc0, hf, hcert0, hys, rfl⟩ := mem_pred.mp hx
    simp only at hc0
    rw [hcq] at hc0
    cases hc0
    exact rec_mem hK hs hB hMot hMin huq (recCall_mem_U hK hj hcq hfit hf hcert0 hys)
  unfold st at hstep
  simp only [hcq] at hstep
  unfold Bnd at hrec
  rw [untag_tagged] at hrec
  simp only [] at hrec
  rw [projList_mkTower _ _ (by simp only [nidx]; exact (Ext.length_eq M _ hiv))] at hrec
  have hminq := ctorBase_add_lt hcq
  have hmid := S.ihVals_ext hag hM3 hps hj hcq (mots := mots) (mid := mots ++ mins.take (b.ctorBase j + q))
    (D := b.nparams + b.ntypes + b.ctorBase j + q)
    (by simp only [List.length_append, List.length_take, Ext.length_eq M _ hps, hmotl]
        simp only [SBlock.nparams]; omega)
    (by simp only [List.length_append, hmotl]; omega)
    (fun k hk => getD_append_lt (by omega)) hfit hgP
  rw [hcall, hstep]
  rw [hstep] at hrec
  exact ⟨rfl, hrec, hmid⟩

end Setting
end BlockModel
end Soulgem

/-! # PROJM H1 meaning, part D: member `j`'s motive, the dummy motives and minors with induction hypotheses

`interp_motiveJ` is `interp_dummyMotive` for member `j`'s motive `λ is z, F` (the projection's field type, read at
`z` and the indices). `dummy_motive_mem'` and `dummy_minor_mem'` are BlockEtaM's O3 lemmas without the structure-eta
hypotheses: the other members' minors take the induction-hypothesis binders and ignore them. -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem

/-- A motive's value applied to indices and a major: `app_clam` through `apps_lamTel`. -/
theorem app_motive {M : CInterp V} {b : SBlock} {j : Nat} {ls : List Nat} {ps iv : List V}
    (B : List V → V → V) (hiv : Ext M ls (b.types[j]!).indices ps.reverse iv) {z : V}
    (hz : z ∈ˢ app (carrier M ls b ps.reverse j) (mkTower iv)) :
    app (iv.foldl app (Soulgem.lamTel M ls (b.types[j]!).indices (fun ρ =>
      clam (app (carrier M ls b ps.reverse j) (mkTower (ρ.take (b.types[j]!).indices.length).reverse))
        (B ρ)) ps.reverse)) z = B (iv.reverse ++ ps.reverse) z := by
  rw [apps_lamTel hiv]
  have hivl : iv.length = (b.types[j]!).indices.length := Ext.length_eq M _ hiv
  have htk : (iv.reverse ++ ps.reverse).take (b.types[j]!).indices.length = iv.reverse :=
    (List.take_append_of_le_length (by simp [hivl])).trans (List.take_of_length_le (by simp [hivl]))
  rw [htk, List.reverse_reverse, app_clam hz]

/-- Member `j`'s motive `λ is z, F` of a projection, in the model. -/
theorem interp_motiveJ {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃)
    {k : Nat} (hk : k < b.ntypes) {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs : List V} (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d)
    (F : VExpr) :
    interp (M₃ M b) ls
      (Spec.lamTel (((List.range (b.types[k]!).indices.length).map fun a =>
          b.place' (b.nparams + a) d (d + a) (b.types[k]!).indices[a]!) ++
        [appN (.const (b.types[k]!).name (ownLevels b.uvars))
          (vars (d + (b.types[k]!).indices.length) 0 b.nparams ++
            vars (d + (b.types[k]!).indices.length) d (b.types[k]!).indices.length)]) F)
      (ps ++ zs).reverse =
      Soulgem.lamTel M ls (b.types[k]!).indices (fun ρ =>
        clam (app (carrier M ls b ps.reverse k) (mkTower (ρ.take (b.types[k]!).indices.length).reverse))
          fun z => interp (M₃ M b) ls F
            (z :: (ρ.take (b.types[k]!).indices.length ++ (ps ++ zs).reverse))) ps.reverse := by
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hown := ownLevels_eval (b := b) hl
  rw [interp_lamTel', lamTel_append']
  refine lamTel_transfer (by simp) (fun a ha ha' ys hys => ?_) fun ys hys => ?_
  · have hya : ys.length = a := by
      rw [Ext.length_eq M _ hys, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ha')
    simp only [List.getElem_map, List.getElem_range, SBlock.place']
    have hcl := S.indices_closed hk ha'
    rw [show ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse by simp,
      interp_place _ _ _ _ _ _ _ hcl (by simp [hplen, hya]; omega)
        (fun L hL => by unfold SBlock.σ1; split <;> omega),
      pull_σ1 b hplen (by omega) a hya, List.reverse_append]
    have e : (b.types[k]!).indices[a]! = (b.types[k]!).indices[a] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
    have hci := S.indices_consts hk _ (List.getElem_mem ha')
    have hcongr : ConstsIn (fun x => M₃ M b x = M x) (b.types[k]!).indices[a] :=
      (hci.and (S.free₀ hci)).mono fun x ⟨h1, h2⟩ => (hag x (Dom.mono S.le₁ h1)).trans h2
    rw [e, interp_congr hcongr]
  · have hm : ys.length = (b.types[k]!).indices.length := Ext.length_eq M _ hys
    have htk : (ys.reverse ++ ps.reverse).take (b.types[k]!).indices.length = ys.reverse :=
      (List.take_append_of_le_length (by simp [hm])).trans (List.take_of_length_le (by simp [hm]))
    rw [htk, List.reverse_reverse]
    simp only [Soulgem.lamTel, interp]
    have hrev : ys.reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ ys).reverse := by simp
    have hmaj : interp (M₃ M b) ls (appN (.const (b.types[k]!).name (ownLevels b.uvars))
        (vars (d + (b.types[k]!).indices.length) 0 b.nparams ++
          vars (d + (b.types[k]!).indices.length) d (b.types[k]!).indices.length))
        (ys.reverse ++ (ps ++ zs).reverse) =
        app (carrier M ls b ps.reverse k) (mkTower ys) := by
      rw [hrev, interp_appN, List.map_append,
        interp_vars _ _ (by simp [hplen, hm]; omega) (by omega),
        interp_vars _ _ (by simp [hplen, hm]; omega) (by simp)]
      simp only [interp, hown]
      rw [hag _ (S.type_dom hk)]
      unfold Setting.Mc
      have e : (b.types[k]!).name = (b.types[k]'hk).name := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [e, M₁_type S.nodup hk]
      have e1 : ((ps ++ zs ++ ys).drop 0).take b.nparams = ps := by simp [hplen]
      have e2 : ((ps ++ zs ++ ys).drop d).take (b.types[k]!).indices.length = ys := by
        rw [← hm, show d = (ps ++ zs).length by simp [hplen]; omega, List.drop_left, List.take_length]
      rw [e1, e2, apps_former hps hys]
    rw [hmaj]

/-- Member `k`'s dummy motive is a member of the motive's type (`dummy_motive_mem` without the structure-eta
hypotheses, which its proof never used). -/
theorem dummy_motive_mem' {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
    {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (h3 : addFold env₂ (recConsts b) = some env₃)
    {k : Nat} (hk : k < b.ntypes) {ls : List Nat} (hl : ls.length = b.uvars)
    {ps zs mots₀ : List V} (hps : Ext M ls b.params [] ps) {d : Nat} (hd : b.nparams + zs.length = d)
    (hm0 : mots₀.length = k) (lv : VLevel) (hlv : b.large = false → lv.eval ls = 0)
    (T : VExpr) (hT : interp (M₃ M b) ls T (ps ++ zs).reverse ∈ˢ univ (lv.eval ls)) :
    let ls' := if b.large then lv.eval ls :: ls else ls
    interp (M₃ M b) ls (b.dummyMotive k d T) (ps ++ zs).reverse ∈ˢ
      interp (M₃ M b) ls' (b.motiveTy k) (mots₀.reverse ++ ps.reverse) := by
  intro ls'
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hbl : blev b ls' = ls := blev_rec b hl (lv.eval ls)
  have hel : elimLev b ls' = lv.eval ls := elimLev_rec b lv hlv
  rw [S.interp_motiveTy' hag (by rwa [hbl]) hk hm0, hbl, hel,
    interp_dummyMotive S h2 h3 hk hl hps hd T]
  unfold motSp
  refine lamTel_mem_piTel fun ys _ => clam_mem_cpi fun _ _ => ?_
  have hcpi := cpi_mem_univ hT (fun _ _ => hT)
  have himax : Lean.Nat.imax (lv.eval ls) (lv.eval ls) = lv.eval ls := by
    unfold Lean.Nat.imax; split <;> simp [*]
  rwa [himax] at hcpi

namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- **A minor premise built from a body `H`** (member `k`'s minor `λ fields ihs, H`) lies in `minorTy` when `H`'s
value lies in the motive at the constructor's indices and value, for every fitting fields and every
induction-hypothesis values in their binders. -/
theorem minorG_mem {k q : Nat} {c' : SCtor} (hcq : (ctorsOf b k)[q]? = some c') {ls : List Nat}
    (hl : ls.length = b.uvars) (lv : VLevel) {ps zs mots mins₀ : List V} (hps : Ext M ls b.params [] ps)
    {d : Nat} (hd : b.nparams + zs.length = d) (hmotl : mots.length = b.ntypes)
    (hmin0 : mins₀.length = b.ctorBase k + q) (motv : Nat → VExpr)
    (hmotv : ∀ k' < b.ntypes, interp (M₃ M b) ls (motv k') (ps ++ zs).reverse = mots.getD k' pt)
    (H : VExpr)
    (hH : ∀ xs ihs, FFit M ls (carrier M ls b ps.reverse) c'.fields ps.reverse xs →
      Ext (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
        (b.minorIhs c' (b.nparams + b.ntypes + b.ctorBase k + q))
        (xs.reverse ++ (ps ++ mots ++ mins₀).reverse) ihs →
      interp (M₃ M b) ls H (ps ++ zs ++ xs ++ ihs).reverse ∈ˢ
        app ((c'.idx.map (interp M ls · (xs.reverse ++ ps.reverse))).foldl app (mots.getD k pt))
          (enc ls b q xs)) :
    interp (M₃ M b) ls (Spec.lamTel (b.etaFields c' d ++ b.ihTel motv c' d) H) (ps ++ zs).reverse ∈ˢ
      interp (M₃ M b) (if b.large then lv.eval ls :: ls else ls)
        (b.minorTy k c' (b.nparams + b.ntypes + b.ctorBase k + q)) (ps ++ mots ++ mins₀).reverse := by
  have hk : k < b.ntypes := lt_of_ctor hcq
  have hc_mem : c' ∈ (b.types[k]!).ctors := List.mem_of_getElem? hcq
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hbl : blev b (if b.large then lv.eval ls :: ls else ls) = ls := blev_rec b hl (lv.eval ls)
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  rw [S.minor_interp_eq h2 h3 hcq hl lv hps hd hmotl hmin0 motv hmotv H, SBlock.minorTy_eq, interp_forallTel]
  refine lamTel_mem_piTel fun xs' hxs' => ?_
  have hnf : (b.minorFlds c' (b.nparams + b.ntypes + b.ctorBase k + q)).length = c'.fields.length := by
    simp [SBlock.minorFlds]
  have hnr : (b.minorIhs c' (b.nparams + b.ntypes + b.ctorBase k + q)).length = c'.recFields.length :=
    SBlock.minorIhs_length _ _ _
  obtain ⟨hxf, hxi⟩ := Ext.split hxs'
  rw [hnf] at hxf hxi
  have hl' := Ext.length_eq _ _ hxs'
  simp only [List.length_append, hnf, hnr] at hl'
  obtain ⟨xs, ihs, hxl, rfl⟩ : ∃ xs ihs, xs.length = c'.fields.length ∧ xs' = xs ++ ihs :=
    ⟨xs'.take c'.fields.length, xs'.drop c'.fields.length,
      by rw [List.length_take]; omega, (List.take_append_drop _ _).symm⟩
  have hxf' := hxf
  have hxi' := hxi
  rw [List.take_left' hxl] at hxf'
  rw [List.take_left' hxl, List.drop_left' hxl] at hxi'
  have hfit := S.fit_of_minorFlds h2 h3 hcq hl lv hps hmotl hmin0 (xs := xs)
    (by simpa only [List.append_assoc] using hxf')
  have hil : ihs.length = c'.recFields.length := by rw [Ext.length_eq _ _ hxi', hnr]
  have htk : ((xs ++ ihs).reverse ++ (ps ++ mots ++ mins₀).reverse).take
      (c'.fields.length + c'.recFields.length) = (xs ++ ihs).reverse :=
    List.take_left' (by simp [hxl, hil]; omega)
  rw [htk, show (xs ++ ihs).reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ xs ++ ihs).reverse by simp]
  refine Eq.subst (motive := fun v => interp (M₃ M b) ls H (ps ++ zs ++ xs ++ ihs).reverse ∈ˢ v) ?_
    (hH xs ihs hfit hxi')
  symm
  have hDl : ps.length + (mots ++ mins₀).length = b.nparams + b.ntypes + b.ctorBase k + q := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  generalize hDD : b.nparams + b.ntypes + b.ctorBase k + q = D at hDl ⊢
  have hW : (ps ++ (mots ++ mins₀) ++ xs ++ ihs).length = D + c'.fields.length + c'.recFields.length := by
    simp only [List.length_append]; omega
  rw [show (xs ++ ihs).reverse ++ (ps ++ mots ++ mins₀).reverse =
    (ps ++ (mots ++ mins₀) ++ xs ++ ihs).reverse by simp]
  simp only [interp]
  rw [interp_appN, interp_appN, interp_var _ _ hW (by omega), List.map_append,
    interp_vars _ _ hW (by omega), interp_vars _ _ hW (by omega)]
  have hmot : (ps ++ (mots ++ mins₀) ++ xs ++ ihs).getD (b.nparams + k) pt = mots.getD k pt := by
    simp only [List.append_assoc]
    rw [getD_append_ge (by omega), show b.nparams + k - ps.length = k by omega,
      getD_append_lt (by omega)]
  have hd0 : ((ps ++ (mots ++ mins₀) ++ xs ++ ihs).drop 0).take b.nparams = ps := by simp [hplen]
  have hdD : ((ps ++ (mots ++ mins₀) ++ xs ++ ihs).drop D).take c'.fields.length = xs := by
    rw [show D = (ps ++ (mots ++ mins₀)).length by simp only [List.length_append] at hDl ⊢; omega,
      show ps ++ (mots ++ mins₀) ++ xs ++ ihs = (ps ++ (mots ++ mins₀)) ++ (xs ++ ihs) by simp,
      List.drop_left, List.take_left' hxl]
  rw [hmot, hd0, hdD]
  simp only [interp, BlockModel.Setting.hctor₃ h2 h3 k hk q c' hcq]
  obtain ⟨hpS, hfE⟩ := S.fields_sat (M' := Setting.Mc M b) (fun _ _ => rfl) hl hps hk hc_mem hfit
  have hpsc : Ext (Setting.Mc M b) ls b.params [] ps :=
    (Ext.congrM (M := M) (M' := Setting.Mc M b) (fun _ h => h) fun A hA =>
      (S.free₀ (S.params_consts' A hA)).mono fun _ h => h.symm).mp hps
  have hval : (ps ++ xs).foldl app (Setting.ctorVal b (Setting.Mc M b) ls q c') = enc ls b q xs := by
    unfold Setting.ctorVal
    rw [List.foldl_append, apps_lamTel hpsc]
    simp only [List.append_nil]
    rw [apps_lamTel hfE]
    have htk : (xs.reverse ++ ps.reverse).take c'.fields.length = xs.reverse :=
      (List.take_append_of_le_length (by simp [hxl])).trans (List.take_of_length_le (by simp [hxl]))
    rw [htk, List.reverse_reverse]
  have hval' : List.foldl app (Setting.ctorVal b (Setting.Mc M b) (List.map (VLevel.eval (if b.large = true then lv.eval ls :: ls else ls)) b.blockLevels) q c')
      (ps ++ xs) = enc ls b q xs := by
    have := hbl; unfold blev at this; rw [this]; exact hval
  rw [hval']
  obtain ⟨hidxl, hidx⟩ := S.ctor_idx hk hc_mem
  have hidx' : ((c'.idx.map fun t => b.sh (place (b.nparams + c'.fields.length) (b.σ1 D)
      (D + c'.fields.length + c'.recFields.length) t)).map fun x =>
        interp (M₃ M b) (if b.large = true then lv.eval ls :: ls else ls) x (ps ++ (mots ++ mins₀) ++ xs ++ ihs).reverse) =
      c'.idx.map (interp M ls · (xs.reverse ++ ps.reverse)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨htc, htd, htm⟩ := hidx t ht
    simp only [Function.comp]
    rw [interp_sh_place (M₃ M b) (if b.large = true then lv.eval ls :: ls else ls) b _ _ _ t _ htc hW (fun L hL => by unfold SBlock.σ1; split <;> omega)]
    have hpull : ((List.range (b.nparams + c'.fields.length)).map fun L =>
        (ps ++ (mots ++ mins₀) ++ xs ++ ihs).getD (b.σ1 D L) pt) = ps ++ xs := by
      rw [← pull_σ1 b hplen hDl c'.fields.length hxl]
      apply List.map_congr_left
      intro L hL
      rw [List.mem_range] at hL
      exact getD_append_lt (by simp only [List.length_append]; unfold SBlock.σ1; split <;> omega)
    rw [hpull]
    change interp (M₃ M b) (blev b (if b.large = true then lv.eval ls :: ls else ls)) t _ = _
    rw [hbl, interp_congr (S.free' hag htd htm), List.reverse_append]
  rw [hidx']

omit h2 h3 in
/-- A constructor value and its result indices lie where the carrier puts them. -/
theorem ctor_enc {j q : Nat} {c : SCtor} (hcq : (ctorsOf b j)[q]? = some c) {ls : List Nat}
    (hl : ls.length = b.uvars) {ps : List V} (hps : Ext M ls b.params [] ps) {xs : List V}
    (hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs) :
    Ext M ls (b.types[j]!).indices ps.reverse (c.idx.map (interp M ls · (xs.reverse ++ ps.reverse))) ∧
    enc ls b q xs ∈ˢ app (carrier M ls b ps.reverse j)
      (mkTower (c.idx.map (interp M ls · (xs.reverse ++ ps.reverse)))) := by
  have hiv := S.ctor_result hl hcq hps hfit
  exact ⟨hiv, enc_mem S.hK (S.hSmall hl hps) (S.hBound hl hps) (lt_of_ctor hcq) hcq hfit
    (mkTower_mem_extSet M _ hiv)⟩

/-- The recursor of member `j` at projection-shaped motives and minors, with indices and induction
hypotheses (`rec_valM` for any block): member `j`'s motive `λ is z, G` and minor `λ fs ihs, H`, every other
member's dummy motive and minors at `T`. -/
theorem rec_valR {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) {ls : List Nat}
    (hl : ls.length = b.uvars) {ps zs : List V} (hps : Ext M ls b.params [] ps) {d : Nat}
    (hd : b.nparams + zs.length = d) (lv : VLevel) (hlv : b.large = false → lv.eval ls = 0)
    (G H T : VExpr) (is : List VExpr) (y : VExpr) {fs : List V}
    (hfit : FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs)
    (hy : interp (M₃ M b) ls y (ps ++ zs).reverse = enc ls b 0 fs)
    (his : is.map (interp (M₃ M b) ls · (ps ++ zs).reverse) =
      c.idx.map (interp M ls · (fs.reverse ++ ps.reverse)))
    (hG : ∀ iv z, Ext M ls (b.types[j]!).indices ps.reverse iv →
      z ∈ˢ app (carrier M ls b ps.reverse j) (mkTower iv) →
      interp (M₃ M b) ls G (z :: (iv.reverse ++ (ps ++ zs).reverse)) ∈ˢ univ (lv.eval ls))
    (hT : interp (M₃ M b) ls T (ps ++ zs).reverse ∈ˢ univ (lv.eval ls))
    (hH : ∀ xs ihs, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse xs →
      ihs.length = c.recFields.length →
      interp (M₃ M b) ls H (ps ++ zs ++ xs ++ ihs).reverse ∈ˢ
        interp (M₃ M b) ls G (enc ls b 0 xs ::
          ((c.idx.map (interp M ls · (xs.reverse ++ ps.reverse))).reverse ++ (ps ++ zs).reverse)))
    (mot : Nat → VExpr) (mn : Nat → SCtor → VExpr)
    (hmot : ∀ k, mot k = if k = j then
      Spec.lamTel (((List.range (b.types[j]!).indices.length).map fun a =>
          b.place' (b.nparams + a) d (d + a) (b.types[j]!).indices[a]!) ++
        [appN (.const (b.types[j]!).name (ownLevels b.uvars))
          (vars (d + (b.types[j]!).indices.length) 0 b.nparams ++
            vars (d + (b.types[j]!).indices.length) d (b.types[j]!).indices.length)]) G
      else b.dummyMotive k d T)
    (hmin : ∀ k c', c' ∈ (b.types[k]!).ctors → mn k c' =
      Spec.lamTel (b.etaFields c' d ++ b.ihTel mot c' d) (if k = j then H else
        .lam (T.liftN (c'.fields.length + (b.ihTel mot c' d).length)) (.bvar 0))) :
    ∃ ihv : List V, ihv.length = c.recFields.length ∧
      interp (M₃ M b) ls (appN (.const (b.recName j)
          (if b.large then lv :: ownLevels b.uvars else ownLevels b.uvars))
        (vars d 0 b.nparams ++ (List.range b.ntypes).map mot ++
          (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (mn k)) ++ is ++ [y]))
        (ps ++ zs).reverse = interp (M₃ M b) ls H (ps ++ zs ++ fs ++ ihv).reverse := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc_mem : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hM3 := S.model₃₁ h2 h3
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hown := ownLevels_eval (b := b) hl
  obtain ⟨ls', hls'⟩ : ∃ l, l = if b.large then lv.eval ls :: ls else ls := ⟨_, rfl⟩
  have hl' : ls'.length = b.recUvars := by
    rw [hls']; unfold SBlock.recUvars; by_cases hlg : b.large = true <;> simp [hlg, hl]
  have hbl : blev b ls' = ls := by rw [hls']; exact blev_rec b hl (lv.eval ls)
  have hel : elimLev b ls' = lv.eval ls := by rw [hls']; exact elimLev_rec b lv hlv
  have hD : (ps ++ zs).length = d := by simp [hplen]; omega
  have hvars : (vars d 0 b.nparams).map (interp (M₃ M b) ls · (ps ++ zs).reverse) = ps := by
    rw [interp_vars _ _ hD (by simp [← hD, hplen])]; simp [hplen]
  let ev : VExpr → V := fun e => interp (M₃ M b) ls e (ps ++ zs).reverse
  let Gm : Nat → List V := fun k => (b.types[k]!).ctors.map fun c' => ev (mn k c')
  have hGl : ∀ i, (Gm i).length = (b.types[i]!).ctors.length := fun i => by
    simp only [Gm, List.length_map]
  obtain ⟨mots, hmv⟩ : ∃ m, m = (List.range b.ntypes).map fun k => ev (mot k) := ⟨_, rfl⟩
  obtain ⟨mins, hminv⟩ : ∃ m, m = (List.range b.ntypes).flatMap Gm := ⟨_, rfl⟩
  have hmotl : mots.length = b.ntypes := by simp [hmv]
  have hmotk : ∀ k, k < b.ntypes → mots[k]? = some (ev (mot k)) := by
    intro k hk; simp [hmv, hk]
  have hmotg : ∀ k, k < b.ntypes → mots.getD k pt = ev (mot k) := by
    intro k hk; rw [List.getD_eq_getElem?_getD, hmotk k hk]; rfl
  have hP : Ext (M₃ M b) ls' ((List.range b.nparams).map fun i => b.binder b.params[i]!) [] ps :=
    (S.ext_params hag hM3 ps).mpr (by rw [hbl]; exact hps)
  have hT' : Ext (M₃ M b) ls' ((List.range b.ntypes).map b.motiveTy) (ps.reverse ++ []) mots := by
    refine Ext.of_get (by simp [hmotl]) fun l h1 h2' => ?_
    have hl1 : l < b.ntypes := by simpa using h1
    have e : mots[l] = ev (mot l) :=
      Option.some.inj ((List.getElem?_eq_getElem h2').symm.trans (hmotk l hl1))
    have hm0 : (mots.take l).length = l := by simp [hmotl]; omega
    simp only [List.getElem_map, List.getElem_range, List.append_nil]
    rw [e]
    by_cases hlj : l = j
    · subst hlj
      rw [S.interp_motiveTy' hag (by rw [hbl]; exact hps) hl1 hm0, hbl, hel]
      simp only [ev, hmot, if_true, ite_true, eq_self_iff_true]
      rw [interp_motiveJ S h2 h3 hl1 hl hps hd G]
      unfold motSp
      refine lamTel_mem_piTel fun ys hys => clam_mem_cpi fun z hz => ?_
      have hyl : ys.length = (b.types[l]!).indices.length := Ext.length_eq M _ hys
      have htk : (ys.reverse ++ ps.reverse).take (b.types[l]!).indices.length = ys.reverse :=
        (List.take_append_of_le_length (by simp [hyl])).trans (List.take_of_length_le (by simp [hyl]))
      rw [htk]
      have := hG ys z hys (by simpa only [htk, List.reverse_reverse] using hz)
      simpa using this
    · have := dummy_motive_mem' S h2 h3 hl1 hl hps hd hm0 lv hlv T hT
      simp only [ev, hmot, if_neg hlj]
      rw [hls']; exact this
  have hGj : Gm j = [ev (mn j c)] := by
    simp only [Gm]; rw [show (b.types[j]!).ctors = [c] from hcs]; simp
  have hN : Ext (M₃ M b) ls' (minorList b) ((ps ++ mots).reverse ++ []) mins := by
    rw [hminv]
    refine Ext.range_flatMap _ Gm fun k hk => ?_
    dsimp only
    refine Ext.of_get (by simp [Gm]) fun q h1 h2' => ?_
    have hq : q < (b.types[k]!).ctors.length := by simpa using h1
    have hcq' : (ctorsOf b k)[q]? = some (b.types[k]!).ctors[q] := List.getElem?_eq_getElem hq
    have hmin0 : ((List.range k).flatMap Gm ++ (Gm k).take q).length = b.ctorBase k + q := by
      rw [List.length_append, List.length_flatMap, List.length_take, ctorBase_eq b (Nat.le_of_lt hk),
        hGl k]
      simp only [hGl]; omega
    simp only [List.getElem_map, List.getElem_range]
    rw [show (b.types[k]!).ctors[q]! = (b.types[k]!).ctors[q] by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl,
      show ((Gm k).take q).reverse ++ (((List.range k).flatMap Gm).reverse ++
          ((ps ++ mots).reverse ++ [])) =
        (ps ++ mots ++ ((List.range k).flatMap Gm ++ (Gm k).take q)).reverse by simp]
    have e : (Gm k)[q] = ev (mn k (b.types[k]!).ctors[q]) := by simp [Gm]
    rw [e, hmin k _ (List.getElem_mem hq), hls']
    have hmotv : ∀ k' < b.ntypes, interp (M₃ M b) ls (mot k') (ps ++ zs).reverse = mots.getD k' pt :=
      fun k' hk' => (hmotg k' hk').symm
    refine S.minorG_mem h2 h3 hcq' hl lv hps hd hmotl hmin0 mot hmotv
      (if k = j then H else .lam (T.liftN ((b.types[k]!).ctors[q].fields.length +
        (b.ihTel mot (b.types[k]!).ctors[q] d).length)) (.bvar 0)) fun xs ihs hxf hext => ?_
    have hil : ihs.length = ((b.types[k]!).ctors[q]).recFields.length := by
      rw [Ext.length_eq _ _ hext]; simp [SBlock.minorIhs]
    obtain ⟨hiv, henc⟩ := S.ctor_enc hcq' hl hps hxf
    by_cases hkj : k = j
    · subst hkj
      have hq0 : q = 0 := by
        have : (b.types[k]!).ctors.length = 1 := by
          rw [show (b.types[k]!).ctors = [c] from hcs]; rfl
        omega
      subst hq0
      have hc0 : (b.types[k]!).ctors[0] = c := by
        have := hcq'; rw [hcq] at this; exact (Option.some.inj this).symm
      rw [hc0] at hiv henc hxf hil ⊢
      simp only [if_true]
      rw [hmotg k hk]
      simp only [ev, hmot, if_true]
      rw [interp_motiveJ S h2 h3 hk hl hps hd G, app_motive _ hiv henc]
      have := hH xs ihs hxf hil
      have htk : ((c.idx.map (interp M ls · (xs.reverse ++ ps.reverse))).reverse ++ ps.reverse).take
          (b.types[k]!).indices.length =
          (c.idx.map (interp M ls · (xs.reverse ++ ps.reverse))).reverse := by
        have hl2 := Ext.length_eq M _ hiv
        exact (List.take_append_of_le_length (by simp [hl2])).trans (List.take_of_length_le (by simp [hl2]))
      rw [htk]
      exact this
    · simp only [if_neg hkj]
      rw [hmotg k hk]
      simp only [ev, hmot, if_neg hkj]
      rw [interp_dummyMotive S h2 h3 hk hl hps hd T, app_motive _ hiv henc]
      have hll : ihs.length = ((b.types[k]!).ctors[q]).recFields.length := hil
      have hLT : interp (M₃ M b) ls (T.liftN ((b.types[k]!).ctors[q].fields.length +
          ((b.ihTel mot (b.types[k]!).ctors[q] d).length))) (ihs.reverse ++ xs.reverse ++ (ps ++ zs).reverse) =
          interp (M₃ M b) ls T (ps ++ zs).reverse := by
        have := interp_liftN (M₃ M b) ls ((b.types[k]!).ctors[q].fields.length +
          ((b.ihTel mot (b.types[k]!).ctors[q] d).length)) T 0 [] (ihs.reverse ++ xs.reverse)
          (ps ++ zs).reverse rfl (by simp only [List.length_append, List.length_reverse, SBlock.ihTel_length, hll, hxf.length_eq]; omega)
        simpa using this
      have hrev : (ps ++ zs ++ xs ++ ihs).reverse = ihs.reverse ++ xs.reverse ++ (ps ++ zs).reverse := by simp
      rw [hrev]; simp only [interp]; rw [hLT]; exact clam_mem_cpi fun t ht => ht
  have hix : b.ctorBase j = ((List.range j).map fun i => (Gm i).length).sum + 0 := by
    rw [ctorBase_eq b (Nat.le_of_lt hj), Nat.add_zero]; simp only [hGl]
  have hget : mins[b.ctorBase j]? = some (ev (mn j c)) := by
    rw [hminv, hix, flatMap_range_getElem? Gm hj (by rw [hGj]; simp), hGj]; rfl
  have hmj0 : mins.getD (b.ctorBase j) pt = ev (mn j c) := by
    rw [List.getD_eq_getElem?_getD, hget]; rfl
  have hlt : b.ctorBase j < mins.length := (List.getElem?_eq_some_iff.mp hget).1
  have hfit' : FFit M (blev b ls') (carrier M (blev b ls') b ps.reverse) c.fields ps.reverse fs := by
    rw [hbl]; exact hfit
  obtain ⟨h1, -, hmid⟩ := S.rec_iotaR h2 h3 hcq hl' hP hT' hN hfit'
  generalize c.recFields.map (ihVal M (blev b ls') ps.reverse
    (graph (recAt M (blev b ls') b ps.reverse (elimLev b ls') mots mins)
      (pred M (blev b ls') b ps.reverse (j, 0, fs))) fs) = ihv at h1 hmid
  rw [hbl, recLevels_eval b hl'] at h1
  simp only [Nat.add_zero] at h1 hmid
  have hmin0 : (mins.take (b.ctorBase j)).length = b.ctorBase j := by
    rw [List.length_take]; omega
  have hmotv : ∀ k' < b.ntypes, interp (M₃ M b) ls (mot k') (ps ++ zs).reverse = mots.getD k' pt :=
    fun k' hk' => (hmotg k' hk').symm
  have hvalmin := S.minor_interp_eq h2 h3 hcq hl lv hps hd hmotl hmin0 mot hmotv H
  have hD2 : ps.length + (mots ++ mins.take (b.ctorBase j)).length =
      b.nparams + b.ntypes + b.ctorBase j + 0 := by
    simp only [List.length_append, hplen, hmotl, hmin0]; omega
  have hpsM : Ext (M₃ M b) ls b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mp hps
  have hpS : Sat (M₃ M b) (blev b ls') b.params.reverse ps.reverse := by
    rw [hbl]; simpa using Sat.of_ext (Γ := []) (ρ := []) trivial hpsM
  obtain ⟨-, hfE⟩ := S.fields_sat (M' := M₃ M b) hag hl hps hj hc_mem hfit
  have hflds : Ext (M₃ M b) ls' (b.minorFlds c (b.nparams + b.ntypes + b.ctorBase j + 0))
      (ps ++ (mots ++ mins.take (b.ctorBase j))).reverse fs := by
    have := (S.ext_fields hM3 hplen hj hc_mem (mid := mots ++ mins.take (b.ctorBase j))
      (D := b.nparams + b.ntypes + b.ctorBase j + 0) hD2 hpS fs).mpr (by rw [hbl]; exact hfE)
    exact this
  have hihl : ihv.length = c.recFields.length := by
    rw [Ext.length_eq _ _ hmid]; simp [SBlock.minorIhs]
  refine ⟨ihv, hihl, ?_⟩
  rw [interp_appN, List.map_append, List.map_append, List.map_append, List.map_append, hvars]
  have hm_eq : ((List.range b.ntypes).map mot).map (interp (M₃ M b) ls · (ps ++ zs).reverse) = mots := by
    rw [hmv, List.map_map]; rfl
  have hn_eq : ((List.range b.ntypes).flatMap fun k => (b.types[k]!).ctors.map (mn k)).map
      (interp (M₃ M b) ls · (ps ++ zs).reverse) = mins := by
    rw [hminv, List.map_flatMap]; simp only [List.map_map]; rfl
  have hconst : interp (M₃ M b) ls (.const (b.recName j)
      (if b.large then lv :: ownLevels b.uvars else ownLevels b.uvars)) (ps ++ zs).reverse =
      M₃ M b (b.recName j) ls' := by
    rw [hls']; simp only [interp]; by_cases hlg : b.large = true <;> simp [hlg, hown]
  rw [hm_eq, hn_eq, his]
  simp only [List.map_cons, List.map_nil]
  rw [hy, hconst, h1, hmj0]
  have hmj : ev (mn j c) = interp (M₃ M b) ls (Spec.lamTel (b.etaFields c d ++ b.ihTel mot c d) H)
      (ps ++ zs).reverse := by
    simp only [ev]; rw [hmin j c hc_mem]; simp only [if_true]
  have hext : Ext (M₃ M b) ls' (b.minorFlds c (b.nparams + b.ntypes + b.ctorBase j + 0) ++
      b.minorIhs c (b.nparams + b.ntypes + b.ctorBase j + 0))
      (ps ++ mots ++ mins.take (b.ctorBase j)).reverse (fs ++ ihv) := by
    refine Ext.append ?_ ?_
    · simpa only [List.append_assoc, Nat.add_zero] using hflds
    · simpa only [List.append_assoc, Nat.add_zero] using hmid
  subst hls'
  rw [hmj, hvalmin, apps_lamTel hext]
  have htk : ((fs ++ ihv).reverse ++ (ps ++ mots ++ mins.take (b.ctorBase j)).reverse).take
      (c.fields.length + c.recFields.length) = (fs ++ ihv).reverse :=
    List.take_left' (by simp [hfit.length_eq, hihl]; omega)
  rw [htk, show (fs ++ ihv).reverse ++ (ps ++ zs).reverse = (ps ++ zs ++ fs ++ ihv).reverse by simp]


/-- **The projection's value** (`projVM_val` for any block): member `j`'s single constructor `c`; a major `y`
whose value is `enc fs` read at indices `is` whose values are the constructor's result indices at `fs`
gives field `i` of `fs`, through `rec_valR`. -/
theorem projVR_val {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) (hlg : b.large = true) {ls : List Nat}
    (hl : ls.length = b.uvars) {ps : List V} (hps : Ext M ls b.params [] ps) (i : Nat) :
    ∀ {d : Nat} {zs fs : List V} (is : List VExpr) (y : VExpr), b.nparams + zs.length = d →
    FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fs → i < c.fields.length →
    interp (M₃ M b) ls y (ps ++ zs).reverse = enc ls b 0 fs →
    is.map (interp (M₃ M b) ls · (ps ++ zs).reverse) =
      c.idx.map (interp M ls · (fs.reverse ++ ps.reverse)) →
    interp (M₃ M b) ls (b.projVR j c d is y i) (ps ++ zs).reverse = fs.getD i pt := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro d zs fs is y hd hfit hi hy his
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hplen : ps.length = b.nparams := by rw [Ext.length_eq M _ hps]; rfl
  have hfl : fs.length = c.fields.length := hfit.length_eq
  have hcl := (S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hj hc' hi).1
  let nf := c.fields.length
  let m := (b.types[j]!).indices.length
  let ty := (c.fields[i]!).ty
  have hlen_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      fz.length = c.fields.length := fun fz hfz => hfz.length_eq
  have hpre_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      FFit M ls (carrier M ls b ps.reverse) (c.fields.take i) ps.reverse (fz.take i) := by
    intro fz hfz
    have hfzl := hlen_of fz hfz
    have e : c.fields = c.fields.take i ++ c.fields.drop i := (List.take_append_drop _ _).symm
    rw [e, ← List.take_append_drop i fz] at hfz
    exact ((FFit.append (by simp; omega)).mp hfz).1
  have hmem_of : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) ∈ˢ
        univ ((c.fields[i]!).sort.eval ls) := fun fz hfz =>
    S.field_mem_sortAt h2 h3 hj hc' hl hps hi (fs := fz.take i)
      (by rw [List.length_take, hlen_of fz hfz]; omega) (hpre_of fz hfz)
  have hsubv : ∀ (rest : List V) (g : Nat → VExpr) (fz : List V), fz.length = c.fields.length →
      (∀ k, k < i → interp (M₃ M b) ls (g k) (ps ++ rest).reverse = fz.getD (i - 1 - k) pt) →
      (∀ k, i ≤ k → g k = var (ps ++ rest).length (b.nparams - 1 - (k - i))) →
      b.nparams ≤ (ps ++ rest).length →
      interp (M₃ M b) ls (subst g ty) (ps ++ rest).reverse =
        interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) := by
    intro rest g fz hfzl hlt hge hn
    have hsub := interp_subst (M₃ M b) ls g ty 0 (b.nparams + i) [] (ps ++ rest).reverse
        ((fz.take i).reverse ++ ps.reverse) (by rw [Nat.zero_add]; exact hcl) rfl (fun k hk => ?_)
    · simpa using hsub
    by_cases hki : k < i
    · rw [hlt k hki, getD_append_lt (l₁ := (fz.take i).reverse) (by simp; omega),
        getD_reverse (xs := fz.take i) (by simp; omega)]
      simp only [List.length_take, hfzl, Nat.min_eq_left (Nat.le_of_lt hi),
          List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega)]
    · rw [hge k (by omega), interp_var _ _ rfl (by omega),
        getD_append_ge (l₁ := (fz.take i).reverse) (by simp; omega),
        getD_append_lt (l₁ := ps) (by omega), getD_reverse (xs := ps) (by simp; omega)]
      simp only [List.length_take, List.length_reverse, hfzl,
          Nat.min_eq_left (Nat.le_of_lt hi), hplen]
  let gF : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVR j c (d + m + 1) (vars (d + m + 1) d m) (var (d + m + 1) (d + m)) (i - 1 - k)
    else var (d + m + 1) (b.nparams - 1 - (k - i))
  let gT : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVR j c d is y (i - 1 - k)
    else var d (b.nparams - 1 - (k - i))
  let F := if !c.fieldDep i then b.place' (b.nparams + i) d (d + m + 1) ty else subst gF ty
  let T := if !c.fieldDep i then b.place' (b.nparams + i) d d ty else subst gT ty
  -- the projection is the recursor at projection-shaped motives and minors
  let mot : Nat → VExpr := fun k => if k = j then
      Spec.lamTel (((List.range m).map fun a => b.place' (b.nparams + a) d (d + a) (b.types[j]!).indices[a]!) ++
        [appN (.const (b.types[j]!).name (ownLevels b.uvars))
          (vars (d + m) 0 b.nparams ++ vars (d + m) d m)]) F
      else b.dummyMotive k d T
  let mn : Nat → SCtor → VExpr := fun k c' =>
    if k = j then Spec.lamTel (b.etaFields c d ++ b.ihTel mot c d)
      (var (d + c.fields.length + (b.ihTel mot c d).length) (d + i))
    else Spec.lamTel (b.etaFields c' d ++ b.ihTel mot c' d)
      (.lam (T.liftN (c'.fields.length + (b.ihTel mot c' d).length)) (.bvar 0))
  have hproj : b.projVR j c d is y i = appN (.const (b.recName j)
      (if b.large then (c.fields[i]!).sort :: ownLevels b.uvars else ownLevels b.uvars))
      (vars d 0 b.nparams ++ (List.range b.ntypes).map mot ++
        (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (mn k)) ++ is ++ [y]) := by
    rw [SBlock.projVR]
  have hplen' : ∀ rest : List V, (ps ++ rest).length = b.nparams + rest.length := fun rest => by
    simp [hplen]
  -- field `i`'s type, read at a constructor value `z = enc fz` behind its result indices `iv`
  have hFval : ∀ fz, FFit M ls (carrier M ls b ps.reverse) c.fields ps.reverse fz →
      interp (M₃ M b) ls F (enc ls b 0 fz ::
        ((c.idx.map (interp M ls · (fz.reverse ++ ps.reverse))).reverse ++ (ps ++ zs).reverse)) =
        interp (M₃ M b) ls ty ((fz.take i).reverse ++ ps.reverse) := by
    intro fz hfz
    obtain ⟨hiv, -⟩ := ctor_enc (S := S) hcq hl hps hfz
    have hivl : (c.idx.map (interp M ls · (fz.reverse ++ ps.reverse))).length = m := by
      rw [Ext.length_eq M _ hiv]
    generalize hIV : c.idx.map (interp M ls · (fz.reverse ++ ps.reverse)) = iv at hivl hiv
    have hrv : enc ls b 0 fz :: (iv.reverse ++ (ps ++ zs).reverse) =
        (ps ++ (zs ++ iv ++ [enc ls b 0 fz])).reverse := by simp
    rw [hrv]
    by_cases hdep : c.fieldDep i
    · have hF : F = subst gF ty := by simp only [F, hdep]; rfl
      rw [hF]
      refine hsubv _ gF fz (hlen_of fz hfz) (fun k hk => ?_) (fun k hk => ?_) (by simp [hplen])
      · simp only [gF, dite_eq_left hk]
        refine ih (i - 1 - k) (by omega) (d := d + m + 1) (zs := zs ++ iv ++ [enc ls b 0 fz])
          (fs := fz) _ _ (by simp [hivl]; omega) hfz (by omega) ?_ ?_
        · rw [interp_var _ _ (by simp [hplen, hivl]; omega) (by omega)]
          rw [show ps ++ (zs ++ iv ++ [enc ls b 0 fz]) = (ps ++ zs ++ iv) ++ [enc ls b 0 fz] by simp,
            show d + m = (ps ++ zs ++ iv).length by simp [hplen, hivl]; omega]
          simp [List.getD_eq_getElem?_getD]
        · rw [interp_vars _ _ (by simp [hplen, hivl]; omega) (by omega), hIV]
          rw [show ps ++ (zs ++ iv ++ [enc ls b 0 fz]) = (ps ++ zs) ++ (iv ++ [enc ls b 0 fz]) by simp,
            List.drop_left' (by simp [hplen]; omega), List.take_left' hivl]
      · simp only [gF, dite_eq_right (show ¬ k < i by omega)]
        congr 1; simp [hplen, hivl]; omega
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have hF : F = b.place' (b.nparams + i) d (d + m + 1) ty := by simp only [F, hnd]; rfl
      rw [hF]
      exact interp_place_nodepD hnd hcl hplen (rest := zs ++ iv ++ [enc ls b 0 fz])
        (by simp [hivl]; omega) _ (by rw [List.length_take, hlen_of fz hfz]; omega)
  have hTval : interp (M₃ M b) ls T (ps ++ zs).reverse =
      interp (M₃ M b) ls ty ((fs.take i).reverse ++ ps.reverse) := by
    by_cases hdep : c.fieldDep i
    · have hT : T = subst gT ty := by simp only [T, hdep]; rfl
      rw [hT]
      refine hsubv _ gT fs hfl (fun k hk => ?_) (fun k hk => ?_) (by simp [hplen])
      · simp only [gT, dite_eq_left hk]
        exact ih (i - 1 - k) (by omega) (d := d) (zs := zs) (fs := fs) is y hd hfit (by omega) hy his
      · simp only [gT, dite_eq_right (show ¬ k < i by omega)]
        congr 1; simp [hplen]; omega
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have hT : T = b.place' (b.nparams + i) d d ty := by simp only [T, hnd]; rfl
      rw [hT]
      exact interp_place_nodepD hnd hcl hplen (rest := zs) hd _
        (by rw [List.length_take, hfl]; omega)
  have hlv : b.large = false → (c.fields[i]!).sort.eval ls = 0 := fun h => by simp [hlg] at h
  have hctors : (b.types[j]!).ctors = [c] := hcs
  have hnrf : c.recFields.length = (b.ihTel mot c d).length := by simp [SBlock.ihTel]
  obtain ⟨ihv, hihl, hval⟩ := S.rec_valR h2 h3 hcs hl hps hd (c.fields[i]!).sort hlv F
    (var (d + c.fields.length + (b.ihTel mot c d).length) (d + i)) T is y hfit hy his
    (fun iv z hiv hz => by
      have hi0 : mkTower iv ∈ˢ Is M ls b ps.reverse j := mkTower_mem_extSet M _ hiv
      obtain ⟨q, c', fz, hq, hfz, hci, rfl⟩ := S.mem_carrier_inv hl hps hj hi0 hz
      have hq0 : q = 0 ∧ c' = c := by
        rw [hcs] at hq
        cases q with
        | zero => simp at hq; exact ⟨rfl, hq.symm⟩
        | succ q => simp at hq
      obtain ⟨rfl, hc2⟩ := hq0
      rw [hc2] at hfz hci
      have hlen := Ext.length_eq M _ (ctor_enc (S := S) hcq hl hps hfz).1
      have hiq : iv = c.idx.map (interp M ls · (fz.reverse ++ ps.reverse)) :=
        mkTower_inj_of_length hci.symm (by rw [hlen, Ext.length_eq M _ hiv])
      subst hiq
      rw [hFval fz hfz]; exact hmem_of fz hfz)
    (by rw [hTval]; exact hmem_of fs hfit)
    (fun xs ihs hxs hihs => by
      have hxl := hlen_of xs hxs
      rw [hFval xs hxs, interp_var _ _ (xs := ps ++ zs ++ xs ++ ihs)
          (by simp [hplen, hxl, ← hnrf, hihs]; omega) (by omega)]
      have hE := (S.ffit_extAt h2 h3 hj hc' hl hps hxs).get i (by simpa using hi) (by omega)
      have e1 : (ps ++ zs ++ xs ++ ihs).getD (d + i) pt = xs[i] := by
        rw [List.getD_eq_getElem?_getD, List.append_assoc,
          List.getElem?_append_right (by simp [hplen]; omega)]
        simp only [List.length_append, hplen]
        rw [show d + i - (b.nparams + zs.length) = i by omega, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (show i < xs.length by omega)]
        rfl
      have e2 : (c.fields.map (·.ty))[i]'(by simpa using hi) = ty := by
        simp [ty, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [e1]; rw [e2] at hE; exact hE)
    mot mn (fun k => rfl) (fun k c' hc'k => by
      by_cases hkj : k = j
      · subst hkj
        have : c' = c := by rw [hctors] at hc'k; simpa using hc'k
        subst this
        simp only [mn, ite_true]
      · simp only [mn, hkj, ↓reduceIte])
  rw [hproj, hval, interp_var _ _ (xs := ps ++ zs ++ fs ++ ihv)
      (by simp [hplen, hfl, ← hnrf, hihl]; omega) (by omega)]
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by simp [hplen]; omega)]
  simp only [List.length_append, hplen]
  rw [show d + i - (b.nparams + zs.length) = i by omega, List.getElem?_append_left (by omega),
    List.getD_eq_getElem?_getD]


end Setting
end BlockModel
end Soulgem

/-! # PROJM H1 meaning, part E: `projVR` is scoped (reads only constants of the block's `env₃`) -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)

omit h2 h3 in
/-- The induction-hypothesis binders `ihTel` are scoped when the motives are (`minorTy_scoped`'s binders). -/
theorem ihTel_scoped' {P : Name → Prop} (hP : ∀ x, Dom env₁ x → P x) {motive : Nat → VExpr} {j : Nat}
    {c : SCtor} (hj : j < b.ntypes) (hc : c ∈ (b.types[j]!).ctors) {d : Nat} (hd : b.nparams ≤ d)
    (hm : ∀ k, k < b.ntypes → Scoped P d (motive k)) :
    ∀ r A, (b.ihTel motive c d)[r]? = some A → Scoped P (d + c.fields.length + r) A := by
  intro r A hA
  have hr' : r < c.recFields.length := by
    cases Nat.lt_or_ge r c.recFields.length with
    | inl h => exact h
    | inr hn =>
      exfalso
      unfold SBlock.ihTel at hA
      rw [List.getElem?_map, List.getElem?_eq_none (by simpa using hn)] at hA
      cases hA
  have hmem0 : c.recFields[r]! ∈ c.recFields := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr']; exact List.getElem_mem hr'
  unfold SBlock.ihTel at hA
  rw [List.getElem?_map, List.getElem?_range hr'] at hA
  simp only [Option.map_some, Option.some.injEq] at hA
  subst hA
  generalize hx : c.recFields[r]! = ent at hmem0 ⊢
  obtain ⟨a, xs, k, idx⟩ := ent
  have hmem : (a, xs, k, idx) ∈ c.recFields := hmem0
  obtain ⟨ha, hcert⟩ := recFields_mem hmem
  simp only at ha hcert
  obtain ⟨hk, _, _, hidxR, _, _, hidxc⟩ := S.rec_field hj hc ha hcert
  simp only []
  refine Scoped.forallTel (Scoped.tel_map_range fun e he => ?_) ?_
  · have := Scoped.place (σ := b.σ2 a d (d + c.fields.length + r)) (d := d + c.fields.length + r + e)
      (S.xs_scoped hP hj hc ha hcert he) (fun L hL => by unfold SBlock.σ2; split; omega; split <;> omega)
    exact ⟨closedN_consumeAnn _ this.1, constsIn_consumeAnn _ this.2⟩
  · simp only [List.length_map, List.length_range]
    refine Scoped.app (Scoped.appN ?_ fun t ht => ?_)
      (Scoped.appN (Scoped.var (by omega)) (Scoped.vars (by omega)))
    · exact ⟨(hm k hk).1.liftN.mono (by omega), constsIn_liftN.mpr (hm k hk).2⟩
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      exact Scoped.place ⟨hidxc t0 ht0, (hidxR t0 ht0).1.mono hP⟩
        fun L hL => by unfold SBlock.σ2; split; omega; split <;> omega

omit h2 h3 in
theorem ihTel_scoped {P : Name → Prop} (hP : ∀ x, Dom env₁ x → P x) {motive : Nat → VExpr} {j : Nat}
    {c : SCtor} (hj : j < b.ntypes) (hc : c ∈ (b.types[j]!).ctors) {d : Nat} (hd : b.nparams ≤ d)
    (hm : ∀ k, k < b.ntypes → Scoped P d (motive k)) :
    ∀ r (hr : r < (b.ihTel motive c d).length),
      Scoped P (d + c.fields.length + r) (b.ihTel motive c d)[r] :=
  fun r hr => S.ihTel_scoped' hP hj hc hd hm r _ (List.getElem?_eq_getElem hr)

include h2 h3 in
/-- Member `j`'s motive of a projection is scoped when the field type `G` is, one binder deeper than the indices
and the major. -/
theorem motiveJ_scoped {j : Nat} (hj : j < b.ntypes) {d : Nat} (hd : b.nparams ≤ d) {G : VExpr}
    (hG : Scoped (Dom env₃) (d + (b.types[j]!).indices.length + 1) G) :
    Scoped (Dom env₃) d (Spec.lamTel (((List.range (b.types[j]!).indices.length).map fun a =>
          b.place' (b.nparams + a) d (d + a) (b.types[j]!).indices[a]!) ++
        [appN (.const (b.types[j]!).name (ownLevels b.uvars))
          (vars (d + (b.types[j]!).indices.length) 0 b.nparams ++
            vars (d + (b.types[j]!).indices.length) d (b.types[j]!).indices.length)]) G) := by
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  refine Scoped.lamTel (fun a ha => ?_) ?_
  · by_cases ham : a < (b.types[j]!).indices.length
    · rw [List.getElem_append_left (by simpa using ham)]
      simp only [List.getElem_map, List.getElem_range, SBlock.place']
      exact Scoped.place (σ := b.σ1 d) (d := d + a) (S.index_scoped (P := Dom env₃) hle hj ham)
        (fun L hL => by unfold SBlock.σ1; split <;> omega)
    · have hm : a = (b.types[j]!).indices.length := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
          List.length_nil] at ha
        omega
      subst hm
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
      exact Scoped.appN (Scoped.const (hle _ (S.type_dom hj))) fun a ha =>
        (List.mem_append.mp ha).elim (Scoped.vars (by omega) a) (Scoped.vars (by omega) a)
  · simpa only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil, Nat.add_assoc] using hG

include h2 h3 in
/-- Member `j`'s projections are scoped (as `projVM_scoped'`), at any indices and major that are. -/
theorem projVR_scoped {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) (i : Nat) :
    ∀ {d : Nat} {is : List VExpr} {y : VExpr}, b.nparams ≤ d → 0 < d → i < c.fields.length →
    (∀ a ∈ is, Scoped (Dom env₃) d a) → Scoped (Dom env₃) d y →
    Scoped (Dom env₃) d (b.projVR j c d is y i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro d is y hdn hd0 hi his hy
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle : ∀ x, Dom env₁ x → Dom env₃ x := fun x hx =>
    Dom.mono (addFold_spec h3).2.2.1 (Dom.mono (addFold_spec h2).2.2.1 hx)
  have hR : Dom env₃ (b.recName j) :=
    BlockModel.Setting.rec_dom h3 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hfs : Scoped (Dom env₃) (b.nparams + i) (c.fields[i]!).ty :=
    S.field_scoped (P := Dom env₃) hle hj hc' hi
  have hEFl : ∀ d, (b.etaFields c d).length = c.fields.length := by simp [SBlock.etaFields]
  let m := (b.types[j]!).indices.length
  let ty := (c.fields[i]!).ty
  have hsubS : ∀ (D : Nat) (g : Nat → VExpr), b.nparams ≤ D →
      (∀ k, k < i → Scoped (Dom env₃) D (g k)) →
      (∀ k, ¬ k < i → g k = var D (b.nparams - 1 - (k - i))) → Scoped (Dom env₃) D (subst g ty) := by
    intro D g hD hlt hge
    have hg1 : ∀ k, k < b.nparams + i → (g k).ClosedN D := fun k hk =>
      if hki : k < i then (hlt k hki).1 else by rw [hge k hki]; exact (Scoped.var (P := Dom env₃) (by omega)).1
    have hg2 : ∀ k, ConstsIn (Dom env₃) (g k) := fun k =>
      if hki : k < i then (hlt k hki).2 else by rw [hge k hki]; exact trivial
    refine ⟨?_, Nested.constsIn_subst hg2 hfs.2⟩
    have := Nested.closedN_subst (f := g) (N := b.nparams + i) (n := D) hg1
      (e := ty) (k := 0) (by rw [Nat.zero_add]; exact hfs.1)
    simpa using this
  let gF : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVR j c (d + m + 1) (vars (d + m + 1) d m) (var (d + m + 1) (d + m)) (i - 1 - k)
    else var (d + m + 1) (b.nparams - 1 - (k - i))
  let gT : Nat → VExpr := fun k => if h : k < i then
      have : i - 1 - k < i := by omega
      b.projVR j c d is y (i - 1 - k)
    else var d (b.nparams - 1 - (k - i))
  let F := if !c.fieldDep i then b.place' (b.nparams + i) d (d + m + 1) ty else subst gF ty
  let T := if !c.fieldDep i then b.place' (b.nparams + i) d d ty else subst gT ty
  let mot : Nat → VExpr := fun k => if k = j then
      Spec.lamTel (((List.range m).map fun a => b.place' (b.nparams + a) d (d + a) (b.types[j]!).indices[a]!) ++
        [appN (.const (b.types[j]!).name (ownLevels b.uvars))
          (vars (d + m) 0 b.nparams ++ vars (d + m) d m)]) F
      else b.dummyMotive k d T
  let mn : Nat → SCtor → VExpr := fun k c' =>
    if k = j then Spec.lamTel (b.etaFields c d ++ b.ihTel mot c d)
      (var (d + c.fields.length + (b.ihTel mot c d).length) (d + i))
    else Spec.lamTel (b.etaFields c' d ++ b.ihTel mot c' d)
      (.lam (T.liftN (c'.fields.length + (b.ihTel mot c' d).length)) (.bvar 0))
  have hproj : b.projVR j c d is y i = appN (.const (b.recName j)
      (if b.large then (c.fields[i]!).sort :: ownLevels b.uvars else ownLevels b.uvars))
      (vars d 0 b.nparams ++ (List.range b.ntypes).map mot ++
        (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (mn k)) ++ is ++ [y]) := by
    rw [SBlock.projVR]
  have hTs : Scoped (Dom env₃) d T := by
    by_cases hdep : c.fieldDep i
    · have e : T = subst gT ty := by simp only [T, hdep]; rfl
      rw [e]
      exact hsubS d gT hdn
        (fun k hk => by
          simp only [gT, dite_eq_left hk]; exact ih (i - 1 - k) (by omega) hdn hd0 (by omega) his hy)
        (fun k hk => by simp only [gT, dite_eq_right hk])
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have e : T = b.place' (b.nparams + i) d d ty := by simp only [T, hnd]; rfl
      rw [e]
      exact scoped_place_any hfs (by omega)
  have hFs : Scoped (Dom env₃) (d + m + 1) F := by
    by_cases hdep : c.fieldDep i
    · have e : F = subst gF ty := by simp only [F, hdep]; rfl
      rw [e]
      exact hsubS (d + m + 1) gF (by omega)
        (fun k hk => by
          simp only [gF, dite_eq_left hk]
          exact ih (i - 1 - k) (by omega) (by omega) (by omega) (by omega)
            (fun a ha => Scoped.vars (by omega) a ha) (Scoped.var (by omega)))
        (fun k hk => by simp only [gF, dite_eq_right hk])
    · have hnd : c.fieldDep i = false := by simpa using hdep
      have e : F = b.place' (b.nparams + i) d (d + m + 1) ty := by simp only [F, hnd]; rfl
      rw [e]
      exact scoped_place_any hfs (by omega)
  have hmot : ∀ k, k < b.ntypes → Scoped (Dom env₃) d (mot k) := fun k hk => by
    by_cases hkj : k = j
    · subst hkj; simp only [mot, ite_true]
      exact S.motiveJ_scoped h2 h3 hj hdn (by simpa [m, Nat.add_assoc] using hFs)
    · simp only [mot, hkj, ↓reduceIte]; exact S.dummyMotive_scoped h2 h3 hk hdn hTs
  rw [hproj]
  refine Scoped.appN (Scoped.const hR) fun a ha => ?_
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with (((ha | ha) | ha) | ha) | rfl
  · exact Scoped.vars (by omega) a ha
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact hmot k (List.mem_range.mp hk)
  · obtain ⟨k, hk, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨c'', hc'', rfl⟩ := List.mem_map.mp ha
    have hk' := List.mem_range.mp hk
    have hih : ∀ (cc : SCtor), cc ∈ (b.types[k]!).ctors →
        ∀ r (hr : r < (b.ihTel mot cc d).length),
          Scoped (Dom env₃) (d + (b.etaFields cc d).length + r) (b.ihTel mot cc d)[r] := fun cc hcc r hr => by
      have hE : (b.etaFields cc d).length = cc.fields.length := by simp [SBlock.etaFields]
      rw [hE]; exact S.ihTel_scoped hle hk' hcc hdn hmot r hr
    have htel := Scoped.tel_append (S.etaFields_scoped h2 h3 hk' hc'' hdn) (hih c'' hc'')
    by_cases hkj : k = j
    · have hctors : (b.types[j]!).ctors = [c] := hcs
      rw [hkj] at hc''
      rw [hctors] at hc''
      have hcc : c'' = c := by simpa using hc''
      simp only [mn, hkj, ↓reduceIte]
      rw [hcc] at htel
      refine Scoped.lamTel htel ?_
      simp only [List.length_append, hEFl]
      rw [← Nat.add_assoc]
      exact Scoped.var (by omega)
    · simp only [mn, hkj, ↓reduceIte]
      refine Scoped.lamTel htel ?_
      exact Scoped.lam ⟨hTs.1.liftN.mono (by simp [SBlock.etaFields, SBlock.ihTel]),
        constsIn_liftN.mpr hTs.2⟩ ⟨show 0 < _ by omega, trivial⟩
  · exact his a ha
  · exact hy


end Setting
end BlockModel
end Soulgem

/-! # PROJM H1 meaning, part F: a member site's body in the block's model, and the image's value -/

namespace Soulgem
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec

universe u
variable {V : Type u} [SetTheory V]

namespace BlockModel
open BlockSem
namespace Setting
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} (S : Setting M env env₁ b)
include S
variable {env₂ env₃ : VEnv} (h2 : addFold env₁ (ctorConsts b) = some env₂)
  (h3 : addFold env₂ (recConsts b) = some env₃)
include h2 h3

/-- A member site's body in the block's model (`body_val_tel` for any member): the values that fit the telescope
are the parameters, the indices and a constructor value `enc fs` whose result indices they are, and field `i`'s
body at them is `fs`'s entry `i`, through `projVR_val`. -/
theorem body_val_mem {j : Nat} {c : SCtor} (hcs : ctorsOf b j = [c]) (hlg : b.large = true) {L : List Nat}
    (hL : L.length = b.uvars) {ps ivv : List V} {x : V} (hpl : ps.length = b.nparams)
    (hiv : ivv.length = (b.types[j]!).indices.length)
    (hws : Ext (M₃ M b) L (b.memberTel j) [] (ps ++ ivv ++ [x])) :
    ∃ fs, x = enc L b 0 fs ∧ ∀ i < c.fields.length,
      interp (M₃ M b) L (b.projVR j c (b.nparams + (b.types[j]!).indices.length + 1)
        (vars (b.nparams + (b.types[j]!).indices.length + 1) b.nparams (b.types[j]!).indices.length)
        (var (b.nparams + (b.types[j]!).indices.length + 1) (b.nparams + (b.types[j]!).indices.length)) i)
        (ps ++ ivv ++ [x]).reverse = fs.getD i pt := by
  have hcq : (ctorsOf b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hctors : (b.types[j]!).ctors = [c] := hcs
  unfold SBlock.memberTel at hws
  have hsp := BlockModel.Ext.split (As := b.params ++ (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!))
    (Bs := [appN (.const (b.types[j]!).name (ownLevels b.uvars))
      (vars (b.nparams + (b.types[j]!).indices.length) 0 b.nparams ++
        vars (b.nparams + (b.types[j]!).indices.length) b.nparams (b.types[j]!).indices.length)]) hws
  have hn : (b.params ++ (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!)).length =
      (ps ++ ivv).length := by simp [hpl, hiv, SBlock.nparams]
  rw [hn, List.take_left, List.drop_left] at hsp
  obtain ⟨hA, hX⟩ := hsp
  have hsp2 := BlockModel.Ext.split (As := b.params) (Bs := (List.range (b.types[j]!).indices.length).map
      (fun a => b.place' (b.nparams + a) b.nparams (b.nparams + a) (b.types[j]!).indices[a]!)) hA
  have hpn : b.params.length = ps.length := by simp [hpl, SBlock.nparams]
  rw [hpn, List.take_left' rfl, List.drop_left' rfl] at hsp2
  obtain ⟨hP, hI⟩ := hsp2
  have hag := BlockModel.Setting.hag₃₁ (M := M) h2 h3
  have hps : Ext M L b.params [] ps :=
    (Ext.congrM (fun x h => h) fun A hA => ((S.free₀ (C := fun ls ρp => carrier M ls b ρp)
      (S.params_consts' A hA)).and ((S.params_consts' A hA).mono fun _ => Dom.mono S.le₁)).mono
        fun x ⟨h1, h2⟩ => h1.symm.trans (hag x h2).symm).mpr hP
  have hidx : Ext M L (b.types[j]!).indices ps.reverse ivv := by
    simp only [List.append_nil] at hI
    refine (ext_transfer (M₁ := M₃ M b) (M₂ := M) (ls₁ := L) (ls₂ := L)
      (ρ₁ := ps.reverse) (ρ₂ := ps.reverse) (by simp) (fun a ha ha' ys hys => ?_)).mp hI
    have hya : ys.length = a := by
      rw [Ext.length_eq M _ hys, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ha')
    simp only [List.getElem_map, List.getElem_range]
    have := S.idx_place_val h2 h3 hj hps (zs := []) (d := b.nparams) (ys := ys) (by simp)
      (a := a) ha' hya
    have e : (b.types[j]!).indices[a]! = (b.types[j]!).indices[a] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha']; rfl
    rw [← e]
    simpa using this
  have hmaj := S.maj_val h2 h3 hj hL hps hidx (zs := []) (d := b.nparams) (by simp)
  have hxS : x ∈ˢ app (carrier M L b ps.reverse j) (mkTower ivv) := by
    cases hX with
    | cons hx _ =>
      rw [show (ps ++ ivv).reverse ++ [] = ivv.reverse ++ (ps ++ []).reverse by simp, hmaj] at hx
      exact hx
  have hi0 : mkTower ivv ∈ˢ Is M L b ps.reverse j := mkTower_mem_extSet M _ hidx
  obtain ⟨q, c', fs, hq, hfit, hci, hxe⟩ := S.mem_carrier_inv hL hps hj hi0 hxS
  have hq0 : q = 0 ∧ c' = c := by
    rw [hcs] at hq
    cases q with
    | zero => simp at hq; exact ⟨rfl, hq.symm⟩
    | succ q => simp at hq
  obtain ⟨rfl, hc2⟩ := hq0
  rw [hc2] at hfit hci
  have hlen := Ext.length_eq M _ (ctor_enc (S := S) hcq hL hps hfit).1
  have hiq : ivv = c.idx.map (interp M L · (fs.reverse ++ ps.reverse)) :=
    mkTower_inj_of_length hci.symm (by rw [hlen]; exact hiv)
  refine ⟨fs, hxe, fun i hi => ?_⟩
  have hD : b.nparams + (ivv ++ [x]).length = b.nparams + (b.types[j]!).indices.length + 1 := by
    simp [hiv]; omega
  have := S.projVR_val h2 h3 hcs hlg hL hps i (d := b.nparams + (b.types[j]!).indices.length + 1)
    (zs := ivv ++ [x]) (fs := fs)
    (vars (b.nparams + (b.types[j]!).indices.length + 1) b.nparams (b.types[j]!).indices.length)
    (var (b.nparams + (b.types[j]!).indices.length + 1) (b.nparams + (b.types[j]!).indices.length))
    hD hfit hi ?_ ?_
  · rw [show ps ++ ivv ++ [x] = ps ++ (ivv ++ [x]) by simp]; exact this
  · rw [interp_var _ _ (xs := ps ++ (ivv ++ [x])) (by simp [hpl, hiv]; omega) (by omega),
      show ps ++ (ivv ++ [x]) = (ps ++ ivv) ++ [x] by simp,
      show b.nparams + (b.types[j]!).indices.length = (ps ++ ivv).length by simp [hpl, hiv]]
    simpa [List.getD_eq_getElem?_getD] using hxe
  · have e3 : ((ps ++ (ivv ++ [x])).drop b.nparams).take (b.types[j]!).indices.length = ivv := by
      rw [← hpl, List.drop_left, List.take_left' hiv]
    rw [interp_vars _ _ (xs := ps ++ (ivv ++ [x])) (by simp [hpl, hiv]; omega) (by omega), e3]
    exact hiq

end Setting
end BlockModel
end Soulgem

namespace Soulgem
/-! # PROJM H1 meaning, part G: the member image's value (`mImage_val_core`) -/

namespace SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockSem Soulgem.BlockModel ConLeche
open ConLeche.SetTheory ConLeche.SetTheory.Tower

universe u

/-- A member image's value: the site's body at the structure's levels, read at the arguments' values
(`interp_projImage` for a member site). -/
theorem interp_mImage {V : Type u} [SetTheory V] (M : CInterp V) (ls : List Nat) (s : MSite) (i : Nat)
    (us : List VLevel) (pv iv : List VExpr) (e : VExpr) (ρ : List V)
    (hlen : pv.length + iv.length + 1 = s.tel.length) (hpl : s.r.tr.aux = []) :
    interp M ls (mImage s i us pv iv e) ρ =
      interp M (us.map (VLevel.eval ls)) (s.body i)
        (((pv ++ iv ++ [e]).map (interp M ls · ρ)).reverse ++ ρ) := by
  unfold mImage
  rw [MSite.fn_plain s i hpl, lamTel_instL, interp_appBeta_lamTel M ls _ _ _ ρ (by have := hlen; simp at this ⊢; omega), interp_instL]

/-- Row 1 at a member site of a plain record, in a model `M` that agrees with the block's `M₃` on the block's
constants (`hall`; `CanonR.agreeAll` supplies it): the major is a constructor value `enc fs` and the image of
field `i` is `fs`'s entry `i`. -/
theorem mImage_val_core {V : Type u} [SetTheory V] {M MJ : CInterp V} {envJ envJ₁ env₂ env₃ : VEnv}
    (s : MSite) (S : Setting MJ envJ envJ₁ s.r.b) (h2 : addFold envJ₁ (ctorConsts s.r.b) = some env₂)
    (h3 : addFold env₂ (recConsts s.r.b) = some env₃) (hall : ∀ c, Dom env₃ c → M c = M₃ MJ s.r.b c)
    (hpl : s.r.tr.aux = []) (hcs : ctorsOf s.r.b s.j = [s.c]) (hlarge : s.r.b.large = true) {ls : List Nat}
    {us : List VLevel}
    (hl : us.length = s.uvars) {pv iv : List VExpr} (hpv : pv.length = s.nparams)
    (hiv : iv.length = s.nidx) {e : VExpr} {ρ : List V}
    (hws : Ext M (us.map (VLevel.eval ls)) s.tel [] ((pv ++ iv ++ [e]).map (interp M ls · ρ))) :
    ∃ fs, interp M ls e ρ = enc (us.map (VLevel.eval ls)) s.r.b 0 fs ∧
      ∀ i < s.nfields, interp M ls (mImage s i us pv iv e) ρ = fs.getD i pt := by
  have hcq : (ctorsOf s.r.b s.j)[0]? = some s.c := by rw [hcs]; rfl
  have hj : s.j < s.r.b.ntypes := lt_of_ctor hcq
  have hL : (us.map (VLevel.eval ls)).length = s.r.b.uvars := by simpa [MSite.uvars] using hl
  have hws3 : Ext (M₃ MJ s.r.b) (us.map (VLevel.eval ls)) (s.r.b.memberTel s.j) []
      (pv.map (interp M ls · ρ) ++ iv.map (interp M ls · ρ) ++ [interp M ls e ρ]) := by
    have := (Ext.congrM (fun c hc => hall c hc) (memberTel_consts S (fun x hx => Dom.mono (addFold_spec h3).2.2.1
      (Dom.mono (addFold_spec h2).2.2.1 hx)) hj)).mp hws
    simpa [List.map_append] using this
  obtain ⟨fs, hx, hv⟩ := S.body_val_mem h2 h3 hcs hlarge hL (by simpa [MSite.nparams] using hpv)
    (by simpa [MSite.nidx] using hiv) hws3
  refine ⟨fs, hx, fun i hi => ?_⟩
  have hD : s.nparams + s.nidx + 1 = (pv ++ iv ++ [e]).length := by simp [hpv, hiv]; omega
  have htl : s.tel.length = s.nparams + s.nidx + 1 := by
    simp [MSite.tel, MSite.nparams, MSite.nidx, SBlock.nparams] <;> omega
  rw [interp_mImage M ls s i us pv iv e ρ (by omega) hpl]
  have hsc := S.projVR_scoped h2 h3 hcs i (d := s.nparams + s.nidx + 1)
    (is := vars (s.nparams + s.nidx + 1) s.nparams s.nidx)
    (y := var (s.nparams + s.nidx + 1) (s.nparams + s.nidx)) (by unfold MSite.nparams; omega) (by omega) hi
    (fun a ha => Scoped.vars (by omega) a ha) (Scoped.var (by omega))
  have hlenσ : ((pv ++ iv ++ [e]).map (interp M ls · ρ)).reverse.length = s.nparams + s.nidx + 1 := by
    simp [hpv, hiv]; omega
  unfold MSite.body
  dsimp only
  rw [interp_closedN_append M (us.map (VLevel.eval ls))
    (e := s.r.b.projVR s.j s.c (s.nparams + s.nidx + 1)
      (vars (s.nparams + s.nidx + 1) s.nparams s.nidx) (var (s.nparams + s.nidx + 1) (s.nparams + s.nidx)) i)
    (σ := ((pv ++ iv ++ [e]).map (interp M ls · ρ)).reverse) (by rw [hlenσ]; exact hsc.1) ρ,
    interp_congr (hsc.2.mono hall)]
  rw [show ((pv ++ iv ++ [e]).map (interp M ls · ρ)).reverse =
      (pv.map (interp M ls · ρ) ++ iv.map (interp M ls · ρ) ++ [interp M ls e ρ]).reverse by simp]
  exact hv i hi


end SpecK
end Soulgem

namespace Soulgem
/-! # PROJM H1 meaning, part H: Row 1 at a member site of an admitted log (the wrapper over part G) -/

namespace SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockSem Soulgem.BlockModel ConLeche
open ConLeche.SetTheory ConLeche.SetTheory.Tower

universe u

/-- What `msiteOfBlock` finds: the record itself, a user member of it, with one constructor. (PROJM H2 nested sites,
soulgem speck-projm-h2s: `msiteOfBlock` reads nested records too, so the record is not asserted plain here;
`mImage_val_plain` takes that as its hypothesis `hpl`.) -/
theorem msiteOfBlock_spec {S : Name} {r : RBlock} {s : MSite} (h : msiteOfBlock S r = some s) :
    s.r = r ∧ s.j < r.b.ntypes ∧ ctorsOf r.b s.j = [s.c] := by
  unfold msiteOfBlock at h
  by_cases hg : (siteOfBlock S r).isSome = true
  · simp only [hg, if_true] at h; cases h
  simp only [hg, if_false] at h
  cases hf : (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some S) with
  | none => simp [hf] at h
  | some j =>
    simp only [hf] at h
    cases ht : r.b.types[j]? with
    | none => simp [ht] at h
    | some t =>
      simp only [ht] at h
      cases hc : t.ctors with
      | nil => simp [hc] at h
      | cons c cs =>
        cases cs with
        | cons => simp [hc] at h
        | nil =>
          simp only [hc] at h
          cases hp : (r.b.piCtor? j).isSome <;>
            simp only [hp, Bool.false_eq_true, if_true, if_false, reduceCtorEq] at h
          cases h
          refine ⟨rfl, (List.getElem?_eq_some_iff.mp ht).1, ?_⟩
          unfold ctorsOf
          have : r.b.types[j]! = t := by simp [List.getElem!_eq_getElem?_getD, ht]
          simp [this, hc]

/-- A member site of an admitted log comes from a record of the log. -/
theorem siteOfAll_inr {core : Name → Bool} {rec : List RBlock} {S : Name} {s : MSite} (h : siteOfAll core rec S = some (.inr s)) :
    ∃ r ∈ rec, msiteOfBlock S r = some s := by
  unfold siteOfAll at h
  cases hso : siteOf core rec S with
  | some st => simp [hso] at h
  | none =>
    simp only [hso, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', he⟩ := h
    cases he
    exact List.exists_of_findSome?_eq_some hs'

/-- Row 1 at a member site of a plain record (`hpl`), in a model of the whole environment carrying `RecInv`
(the model `Admits.model` builds does). A nested record's member site is a separate statement
(`mImage_val_nested`), not proved here. -/
theorem mImage_val_plain {core : Name → Bool} {V : Type u} [SetTheory V] {env : VEnv}
    {rec : List RBlock} {M : CInterp V} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
    (I : RecInv M env rec MJf envJf envJ₁f)
    {S : Name} {s : MSite} (hs : siteOfAll core rec S = some (.inr s)) (hpl : s.r.tr.types = [] ∧ s.r.tr.aux = [])
    (hlarge : s.r.b.large = true) {ls : List Nat} {us : List VLevel} (hl : us.length = s.uvars)
    {pv iv : List VExpr} (hpv : pv.length = s.nparams) (hiv : iv.length = s.nidx) {e : VExpr} {ρ : List V}
    (hws : Ext M (us.map (VLevel.eval ls)) s.tel [] ((pv ++ iv ++ [e]).map (interp M ls · ρ))) :
    ∃ q fs, interp M ls e ρ = enc (us.map (VLevel.eval ls)) s.r.b q fs ∧
      ∀ i < s.nfields, interp M ls (mImage s i us pv iv e) ρ = fs.getD i pt := by
  obtain ⟨r, hr, hms⟩ := siteOfAll_inr hs
  obtain ⟨hsr, hj, hcs⟩ := msiteOfBlock_spec hms
  have hty : r.tr.types = [] := by rw [← hsr]; exact hpl.1
  have hC := I.canon r hr
  obtain ⟨e₂, e₃, h2, h3, hv⟩ := hC.agreeAll hty (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
    (by rw [← hsr]; simp [hlarge])
  have hcs' : ctorsOf s.r.b s.j = [s.c] := by rw [hsr]; exact hcs
  have hS : Setting (MJf r) (envJf r) (envJ₁f r) s.r.b := by rw [hsr]; exact hC.setting
  have h2' : addFold (envJ₁f r) (ctorConsts s.r.b) = some e₂ := by rw [hsr]; exact h2
  have h3' : addFold e₂ (recConsts s.r.b) = some e₃ := by rw [hsr]; exact h3
  have hall' : ∀ c, Dom e₃ c → M c = M₃ (MJf r) s.r.b c := by rw [hsr]; exact fun c hc => (hv c hc).2
  obtain ⟨fs, hx, hv⟩ := mImage_val_core s hS h2' h3' hall' hpl.2 hcs' hlarge hl hpv hiv hws
  exact ⟨0, fs, hx, hv⟩

/-- Row 1 at a member site whose type is a proposition (the small, proof-only case of `mImage_val_plain`): the image
denotes `pt` in every model, the only element of a proposition's set. Same two facts as `projImage_proof_val`
(`mem_univ_zero` over the image's type and its type's sort); the proof reads neither `mImage` nor the site's record, so
it holds at plain and nested member sites alike. -/
theorem mImage_proof_val {V : Type u} [SetTheory V] {M : CInterp V} {env : VEnv} (hM : IsModel M env)
    {U : Nat} {Γ : List VExpr} {s : MSite} {i : Nat} {us : List VLevel} {ps is : List VExpr} {e A : VExpr}
    (ht : env.HasType U Γ (mImage s i us ps is e) A) (hA : env.HasType U Γ A (.sort .zero))
    (ls : List Nat) (ρ : List V) (hρ : Sat M ls Γ ρ) : interp M ls (mImage s i us ps is e) ρ = pt :=
  mem_univ_zero (by simpa [interp, VLevel.eval] using (hM.sound hA ls ρ hρ).2) (hM.sound ht ls ρ hρ).2

end SpecK
end Soulgem
