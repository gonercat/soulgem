module

public import Soulgem.Theory.Blocks.FormHyp

/-! The hypotheses of all fields of a constructor, from the forms that the skeleton lists. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {ζ₀ ζ : Sigs} {ι : IndSig} {ℓ n : Nat}

def Skel.fieldVars (S : Skel) (K : RICtor) (Ds xf : List Tree) (f : Nat) (w : Nat × Tree) : Option Tree :=
  let xs := S.params.map Prod.fst ++ K.fields.take f
  if w ∈ xs then (Ds ++ xf.take f)[xs.idxOf w]? else none

def RHypOf (ps : List Name) (ls : List RawLevel) (c : Tree → Tree → Tree) (G : Nat × Nat → List Tree → Tree → Tree)
    (S : Set (Nat × Tree)) (z : Nat × Tree → Option Tree) (φ : RForm) (x : Tree) : Option Tree → Prop
  | none => φ = .const
  | some H => RHyp ps ls c G S z φ x H

theorem Skel.ReadsForms.hypOf {S : Skel} {E₀ : Env ζ₀} {pl₀ : Place} {I : Inductive ζ₀ ι} {vP : Val ζ₀ ι.nlevels ι.nparams}
    {vT : Val ζ₀ ι.nlevels (ι.nparams + ι.nsorts)} (h : S.Parts Φ E₀ pl₀ I vP vT) (hf : S.ReadsForms Φ E₀ pl₀ I vP) {E : Env ζ} (hE : EnvWF E)
    (pre : E₀.Prefix E) {ls : List RawLevel} {F : Eliminator ζ ℓ n ι} (hI : (F.args.block E) = I.map pre.sigs) {I₂ : Interp ζ ℓ}
    (T : Transport pre.sigs S.lps ls F.args.levels (S.int Φ E₀ pl₀ ι.nlevels) I₂)
    {c : Tree → Tree → Tree} {G : Nat × Nat → List Tree → Tree → Tree} {G' : ι.Cls → List Tree → Tree → Tree} (hG : ∀ k, G (clsNo k) = G' k)
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ F.args F.args) {v : Val ζ ℓ n} {Ds : List Tree}
    (hD : List.Forall₂ (fun t e => go I₂ v ([]) t = some e) Ds (List.ofFn F.args.params)) (k : ι.Cls) {k' : Fin ((ι.sigOf k.1).nctors k.2)}
    {fs : Subst ζ ℓ ((ι.sigOf k.1).nfields k.2 k') n} (hfs : ∀ f, E[Γ] ⊢ fs f : (F.args.grp E k.1).fieldType E k.2 k' fs f)
    {xf : List Tree} (hx : List.Forall₂ (fun t e => go I₂ v ([]) t = some e) xf (List.ofFn fs)) {K : RICtor}
    (hK : S.canon (clsNo k).1 k.2.val k'.val = some K) (hn : (S.params.map Prod.fst ++ K.fields).Nodup) (hl : ∀ φ ∈ K.forms, φ.LevelsIn S.lps)
    {S' : Set (Nat × Tree)} {hs : Fin ((ι.sigOf k.1).nfields k.2 k') → Option Tree}
    (hr : ∀ (f : Fin ((ι.sigOf k.1).nfields k.2 k')) φ x, K.forms[f.val]? = some φ → xf[f.val]? = some x →
      RHypOf S.lps ls c G S' (S.fieldVars K Ds xf f.val) φ x (hs f)) (f : Fin ((ι.sigOf k.1).nfields k.2 k')) :
    HypOf E I₂ c G' S' Γ v (xf[f.val]'(by have := hx.length_eq; simp at this; omega)) (hs f) (F.form E k.1 k.2 k' fs f) := by
  obtain ⟨K', h1, h2, h3, h4⟩ := hf k k'
  cases hK.symm.trans h1
  have hxl : xf.length = (ι.sigOf k.1).nfields k.2 k' := by simpa using hx.length_eq
  have hDl : Ds.length = ι.nparams := by simpa using hD.length_eq
  have hpl : (S.params.map Prod.fst).length = ι.nparams := by simpa using h.params.length.symm
  have hφ : f.val < K.forms.length := by rw [h2]; exact f.isLt
  have hr := hr f _ _ (List.getElem?_eq_getElem hφ) (List.getElem?_eq_getElem (by omega))
  obtain ⟨w, hw⟩ : ∃ w : Val ζ₀ ι.nlevels (ι.nparams + f.val), Pushed vP (K.fields.take f.val).reverse w :=
    Pushed.exists vP _ (by simp; omega)
  have h5 := h4 f _ w (List.getElem?_eq_getElem hφ) hw
  have e : F.form E k.1 k.2 k' fs f = ((((I.forms k.1 k.2 k' f).map pre.sigs).instL F.args.levels).subst
      (Fin.append F.args.params fun j => fs (j.castLE f.isLt.le))) := by
    unfold Eliminator.form
    rw [hI]
    rfl
  have ht := HypEq.formTyped (IndArgsEq.hypEq hE ha hΓ hfs f) (SubstWF.id hΓ)
  rw [e] at ht ⊢
  unfold RHypOf at hr
  unfold HypOf
  split at hr
  · next h6 =>
    rw [h6]
    rw [hr] at h5
    generalize I.forms k.1 k.2 k' f = φ' at h5 ⊢
    cases h5
    rfl
  · next H h6 =>
    rw [h6]
    refine h5.hyp T hG (hl _ (List.getElem_mem hφ)) hr ?_ ht
    have hv : Pushed (noVal : Val ζ₀ ι.nlevels 0) (S.params.map Prod.fst ++ K.fields.take f.val).reverse w := by
      rw [List.reverse_append]; exact h.params.pushed.append hw
    have hn' : (S.params.map Prod.fst ++ K.fields.take f.val).Nodup :=
      hn.sublist ((List.Sublist.refl _).append (List.take_sublist _ _))
    intro y a hy
    obtain ⟨i, h7, rfl⟩ := hv.inv_closed hn' hy
    obtain ⟨h8, rfl⟩ := List.getElem?_eq_some_iff.mp h7
    have h9 : i.val < (Ds ++ xf.take f.val).length := by have := i.isLt; simp; omega
    refine ⟨(Ds ++ xf.take f.val)[i.val], ?_, ?_⟩
    · rw [Skel.fieldVars]
      simp only [List.getElem_mem, if_true, hn'.idxOf_getElem]
      exact List.getElem?_eq_getElem h9
    · cases i using Fin.addCases with
      | left i =>
        have := hD.get (i := i.val) (by omega) (by simp)
        simp only [List.get_eq_getElem, List.getElem_ofFn] at this
        rw [List.getElem_append_left (by simp; omega)]
        simpa [carry, instL_var', Expr.subst] using this
      | right i =>
        have := hx.get (i := i.val) (by omega) (by simp; omega)
        simp only [List.get_eq_getElem, List.getElem_ofFn] at this
        rw [List.getElem_append_right (by simp [hDl])]
        simp only [hDl, Fin.val_natAdd, Nat.add_sub_cancel_left, List.getElem_take]
        refine this.trans (congrArg some ?_)
        simp only [carry, Expr.map, instL_var', Expr.subst, Fin.append_right]
        rfl

end Soulgem
