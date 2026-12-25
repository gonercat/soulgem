module

public import Soulgem.Theory.Blocks.RecType

/-! The stored right side of a rule matches the one that the block gives. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ : Nat} {E : Env ζ} {I : Interp ζ ℓ} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ} {v₀ : Val ζ ℓ 0} {R R' : Tree} {xP xC xM : List (Nat × Tree)}
  {vM : Val ζ ℓ ι.nbefore}

theorem Matches.appList {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {as : List Tree}
    {bs : List (Expr ζ ℓ n)} (h : List.Forall₂ (Matches E I Γ v) as bs) {f f'} (hf : Matches E I Γ v f f') {T}
    (ht : E[Γ] ⊢ f'.appList bs : T) : Matches E I Γ v (f.apps as) (f'.appList bs) := hf.appL hE hΓ h ht

theorem appList_head {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f X : Expr ζ ℓ n} {as} (h : E[Γ] ⊢ f.appList as : X) : ∃ Y, E[Γ] ⊢ f : Y :=
  Defeq.appL_head h

theorem Tree.apps_concat (f : Tree) (as bs : List Tree) : f.apps (as ++ bs) = (f.apps as).apps bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem Matches.ruleTerm (hE : EnvWF E) (hu : (E.get η).block.RecAllowed u)
    (h : Before E I η ls u .lam v₀ R xP xC xM vM R') (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    {xs : List (Nat × Tree)} (hn : xs.Nodup) {v' : Val ζ ℓ (ι.nbefore + (ι.sigOf g).nfields s c)} (hv : Pushed vM xs v')
    {r : Tree} (hr : Opens E I (η.elimCtx E ls u) vM .lam R' (((η.elim ls u).args.grp E g).fieldTele E s c) v' r)
    {rn : ι.Cls → Name} {lr : List RawLevel}
    (hrec : ∃ (ℓ' : Nat) (us₀ : Fin ι.nlevels → Level ℓ') (u₀ : Level ℓ') (us : Param ℓ' → Level ℓ),
      ls = (fun i => (us₀ i){us}) ∧ u = u₀{us} ∧ (E.get η).block.RecAllowed u₀ ∧
      ∀ k, I.const (rn k) (lr.map (·.eval I.lv)) = some (η.recTerm E us₀ u₀ k){us})
    {S : Set (Nat × Tree)} (hS : ∀ t ∈ atomsOf (xM ++ (xC ++ xP)), t.atoms ⊆ S) (hxS : ∀ x ∈ xs, x ∉ S)
    {hs : Fin ((ι.sigOf g).nfields s c) → Option Tree} {xf : Fin ((ι.sigOf g).nfields s c) → Tree}
    (hxf : atomsOf xs = List.ofFn xf)
    (hh : ∀ f, HypOf E I .lam (onRec rn lr (atomsOf (xM ++ (xC ++ xP)))) S
      (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c) v' (xf f) (hs f)
      (((η.elim ls u).subst (Subst.wkN _)).form E g s c (Expr.boundVars _ _ 0) f))
    (hb : r = (minorAt ι (atomsOf (xM ++ (xC ++ xP))) ⟨⟨g, s⟩, c⟩).apps (atomsOf xs ++ (List.finRange _).filterMap hs)) :
    Matches E I .nil v₀ R (η.ruleTerm E ls u g s c) := by
  have ht := η.ruleTerm_typed hE ls u hu g s c
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE g
  have hc := (ha.fieldTele hE s c).left.appendCtxWF hok
  have hF := he.subst (SubstWF.wkN hok (((η.elim ls u).args.grp E g).fieldTele E s c))
  have hf := IndArgsEq.fieldVars hE ha s c hok
  rw [IndArgs.grp_subst] at hf
  unfold Head.ruleTerm at ht ⊢
  rw [lam_append] at ht ⊢
  obtain ⟨_, _, h1⟩ := lam_body_ok .nil ht
  rw [Tele.nil_append] at h1
  refine h.lam hE hu (hr.lam hE hok ?_ h1) ht
  obtain ⟨_, _, h2⟩ := lam_body_ok hok h1
  have hargs := hv.args (E := E) (I := I) hn hc
  have hbf := h.args hE hu
  have hbf' := hbf.wkN (fun x hx p hp h => hxS x hx (hS p hp h)) (((η.elim ls u).args.grp E g).fieldTele E s c) hv
  rw [← before_subst] at hbf'
  have hx : ∀ f, Matches E I (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c) v' (xf f)
      (Expr.boundVars _ _ 0 f) := fun f => by
    have h3 := hargs
    unfold Matches.Args at h3
    rw [hxf] at h3
    have := h3.get (i := f.val) (by simp) (by simp)
    simpa using this
  rw [hb, Tree.apps_concat]
  obtain ⟨_, h3⟩ := appList_head h2
  obtain ⟨_, h4⟩ := apps_fn h3
  exact Matches.appList hE hc (Matches.ihTerms hE hc hF hf hS ⟨hbf', hrec⟩ hx hh)
    (Matches.apps hE hc hargs (minorAt_matches hbf' ⟨⟨g, s⟩, c⟩) h3) h2

end Soulgem
