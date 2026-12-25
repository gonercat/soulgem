module

public import Soulgem.Theory.Blocks.RuleTerm

/-! The recursors of a block from the terms of its classes. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

structure InstRead (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (J : Name) (lj : List RawLevel) (ps : List Tree) (Q : Tree) : Prop where
  const : I.const J (lj.map (·.eval I.lv)) = some (a.head.formerTerm E s){a.levels}
  args : Matches.Args E I Γ v ps a.params
  indices : Matches E I Γ v Q (((a.block E).indexTele a.levels s a.params).pi (.sort (a.block E).level{a.levels}))

structure CtorRead (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (k : Name) (lj : List RawLevel) (U : Tree) : Prop where
  const : I.const k (lj.map (·.eval I.lv)) = some (a.head.ctorTerm E s c){a.levels}
  type : Matches E I Γ v U ((a.fieldTele E s c).pi
    ((a.subst (Subst.wkN _)).ind s ((a.subst (Subst.wkN _)).target E s c (Expr.boundVars _ _ 0))))

section

variable {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {J : Name} {lj : List RawLevel} {ps : List Tree} {Q : Tree} {k : Nat}
  {xs : List (Nat × Tree)} {v' : Val ζ ℓ (n + k)}

structure MotiveRaw (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (j : Nat) (u : Level ℓ) (J : Name)
    (lj : List RawLevel) (ps : List Tree) (Q M : Tree) : Prop where
  same : SameBinders E I Γ v j M Q
  shape : ∃ xs ds l, Peel .pi M xs ds (.pi ((Tree.const J lj).apps (ps ++ atomsOf xs)) (.sort l)) ∧ xs.length = j ∧
    xs.Nodup ∧ (∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms) ∧ l.eval I.lv = u

theorem InstRead.motive (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) (h : InstRead E I Γ v a s J lj ps Q)
    {u : Level ℓ} {M : Tree} (hM : MotiveRaw E I Γ v (ι.nindices s) u J lj ps Q M) : Matches E I Γ v M (a.majorPi E s u) := by
  obtain ⟨xs, ds, l, h1, h2, h3, h4, rfl⟩ := hM.shape
  have h5 := h.indices
  obtain ⟨v', hv⟩ := Pushed.exists v _ h2
  exact Matches.majorPi hE hΓ ha hM.same h5 h3 h1 hv rfl h.args h4 h.const

end

structure MinorRaw (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (F : Eliminator ζ ℓ n ι) (C : ι.Cls → Tree)
    (S : Set (Nat × Tree)) (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) (J k : Name)
    (lj : List RawLevel) (ps : List Tree) (U D : Tree) : Prop where
  same : SameBinders E I Γ v ((ι.sigOf g).nfields s c) D U
  shape : ∃ xs dU dD ts D' xf hs, Peel .pi U xs dU ((Tree.const J lj).apps (ps ++ ts)) ∧ Peel .pi D xs dD D' ∧
    xs.length = (ι.sigOf g).nfields s c ∧ xs.Nodup ∧ (∀ x ∈ xs, x ∉ S) ∧ ps.length = (ι.sigOf g).nparams ∧
    ts.length = (ι.sigOf g).nindices s ∧ atomsOf xs = List.ofFn xf ∧
    Arrows ((List.finRange _).filterMap hs) (onMotive C ⟨g, s⟩ ts ((Tree.const k lj).apps (ps ++ atomsOf xs))) D' ∧
    ∀ v', Pushed v xs v' → ∀ f, HypOf E I .pi (onMotive C) S (Γ ++ (F.args.grp E g).fieldTele E s c) v' (xf f) (hs f)
      ((F.subst (Subst.wkN _)).form E g s c (Expr.boundVars _ _ 0) f)

theorem MinorRaw.matches (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {F : Eliminator ζ ℓ n ι} (hF : MotivesEq E Γ F F) {C : ι.Cls → Tree}
    (hC : ∀ k, Matches E I Γ v (C k) (F.motive k)) {S : Set (Nat × Tree)} (hS : ∀ k, (C k).atoms ⊆ S) {g : ι.Grp}
    {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} {J k : Name} {lj : List RawLevel} {ps : List Tree}
    {Q U D : Tree} (h1 : InstRead E I Γ v (F.args.grp E g) s J lj ps Q) (h2 : CtorRead E I Γ v (F.args.grp E g) s c k lj U)
    (h : MinorRaw E I Γ v F C S g s c J k lj ps U D) : Matches E I Γ v D (F.minorType E g s c) := by
  obtain ⟨xs, dU, dD, ts, D', xf, hs, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h.shape
  obtain ⟨v', hv⟩ := Pushed.exists v _ h5
  exact Matches.minorType hE hΓ hF hC h6 hv hS h7 (h.same.opens hE hΓ h2.type h4 hv) h1.const h2.const h8 h9
    (h3.opens hE hΓ h3 hv h2.type).2.2 h10 (h12 v' hv) h11

variable {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}

structure Heads (E : Env ζ) (I : Interp ζ ℓ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (v₀ : Val ζ ℓ 0) (xP xC xM : List (Nat × Tree)) (dP dC dM : List Tree) : Prop where
  nodup : (xM ++ (xC ++ xP)).Nodup
  nP : xP.length = ι.nparams
  nC : xC.length = ι.nmotives
  nM : xM.length = ι.nminors
  freshC : ∀ d ∈ dC, ∀ x ∈ xC, x ∉ d.atoms
  freshM : ∀ d ∈ dM, ∀ x ∈ xM, x ∉ d.atoms
  params : ∃ t t' T, Peel .pi t xP dP t' ∧ Matches E I .nil v₀ t ((E.get η).block.params{ls}.pi T)
  motives : ∀ vP : Val ζ ℓ ι.nparams, Pushed v₀ xP vP → ∀ i : Fin ι.nmotives, ∃ d, dC[ι.nmotives - 1 - i.val]? = some d ∧
    Matches E I ((E.get η).block.params{ls}) vP d
      (((η.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u)
  minors : ∀ (vP : Val ζ ℓ ι.nparams) (vC : Val ζ ℓ (ι.nparams + ι.nmotives)), Pushed v₀ xP vP → Pushed vP xC vC → ∀ i : Fin ι.nminors, ∃ d, dM[ι.nminors - 1 - i.val]? = some d ∧
    Matches E I (η.motiveCtx E ls u) vC d
      ((η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2)

theorem Heads.before (hE : EnvWF E) {c : Tree → Tree → Tree} {v₀ : Val ζ ℓ 0} {R R₁ R₂ R' : Tree} {xP xC xM dP dC dM}
    (h : Heads E I η ls u v₀ xP xC xM dP dC dM) (h1 : Peel c R xP dP R₁) (h2 : Peel c R₁ xC dC R₂) (h3 : Peel c R₂ xM dM R') :
    ∃ vM, Before E I η ls u c v₀ R xP xC xM vM R' := by
  obtain ⟨vP, hP⟩ : ∃ vP : Val ζ ℓ ι.nparams, Pushed v₀ xP vP := by
    have := Pushed.exists v₀ _ h.nP
    rwa [Nat.zero_add] at this
  obtain ⟨vC, hC⟩ := Pushed.exists vP _ h.nC
  obtain ⟨vM, hM⟩ := Pushed.exists vC _ h.nM
  obtain ⟨t, t', T, h4, h5⟩ := h.params
  exact ⟨vM, h.nodup, vP, vC, R₁, R₂, dC, dM, hP, hC, hM, (h1.opens hE .nil h4 hP h5).2.1, h2, h3, h.freshC, h.freshM,
    h.motives vP hP, h.minors vP vC hP hC⟩

structure EndRaw (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (k : ι.Cls) (before : List Tree) (J : Name)
    (lj : List RawLevel) (ps : List Tree) (Q R' : Tree) : Prop where
  same : SameBinders E I Γ v (ι.ar k) R' Q
  shape : ∃ xs ds b y, Peel .pi R' xs ds (.pi ((Tree.const J lj).apps (ps ++ atomsOf xs)) b) ∧ xs.length = ι.ar k ∧
    (y :: xs).Nodup ∧ (∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms) ∧ y ∉ b.atoms ∧ (∀ x ∈ xs, y ∉ x.2.atoms) ∧
    (∀ x ∈ y :: xs, x ∉ (motiveAt ι before k).atoms) ∧
    b.inst (.atom y.1 y.2) = onMotive (motiveAt ι before) k (atomsOf xs) (.atom y.1 y.2)

theorem atomsOf_atoms {xs : List (Nat × Tree)} {p : Tree} (h : p ∈ atomsOf xs) : ∃ x ∈ xs, p = .atom x.1 x.2 := by
  simp only [atomsOf, List.mem_reverse, List.mem_map] at h
  obtain ⟨x, h1, rfl⟩ := h
  exact ⟨x, h1, rfl⟩

theorem Before.recType (hE : EnvWF E) (hu : (E.get η).block.RecAllowed u) {v₀ : Val ζ ℓ 0} {R R' : Tree} {xP xC xM}
    {vM : Val ζ ℓ ι.nbefore} (h : Before E I η ls u .pi v₀ R xP xC xM vM R') (k : ι.Cls) {J lj ps Q}
    (hk : InstRead E I (η.elimCtx E ls u) vM ((η.elim ls u).args.grp E k.1) k.2 J lj ps Q)
    (hR : EndRaw E I (η.elimCtx E ls u) vM k (atomsOf (xM ++ (xC ++ xP))) J lj ps Q R') :
    Matches E I .nil v₀ R (η.recType ls u E k) := by
  obtain ⟨xs, ds, b, y, h1, h2, h3, h4, h5, hy', h6, h7⟩ := hR.shape
  have h8 := hk.indices
  obtain ⟨v', hv⟩ := Pushed.exists vM _ h2
  obtain ⟨h9, h10⟩ := List.nodup_cons.mp h3
  refine Matches.recType hE hu h k hR.same h8 h10 h1 hv rfl hk.args h4 hk.const y h5 (fun p hp hy => ?_)
    (h6 y List.mem_cons_self) (fun x hx => h6 x (List.mem_cons_of_mem _ hx)) h7
  obtain ⟨x, hx, rfl⟩ := atomsOf_atoms hp
  rcases (show y = x ∨ y ∈ x.2.atoms by simpa [Tree.atoms] using hy) with rfl | hy
  · exact h9 hx
  · exact hy' x hx hy

end Soulgem
