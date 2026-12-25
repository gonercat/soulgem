module

public import Soulgem.Theory.Blocks.Minor

/-! The stored type of a recursor matches the type that the block gives. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig} {ℓ n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

theorem atoms_instAt_sub (a t : Tree) (k : Nat) : (Tree.instAt a k t).atoms ⊆ t.atoms ∪ a.atoms := by
  induction t generalizing k with
  | bvar i =>
    simp only [Tree.instAt]
    split
    · exact Set.subset_union_right
    · split <;> exact Set.empty_subset _
  | atom | sort | const | lit => exact Set.subset_union_left
  | app f x hf hx =>
    exact Set.union_subset ((hf k).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hx k).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | lam A b hA hb | pi A b hA hb =>
    exact Set.union_subset ((hA k).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hb _).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | letE A v b hA hv hb =>
    exact Set.union_subset (Set.union_subset
      ((hA k).trans (Set.union_subset_union_left _ (Set.subset_union_left.trans Set.subset_union_left)))
      ((hv k).trans (Set.union_subset_union_left _ (Set.subset_union_right.trans Set.subset_union_left))))
      ((hb _).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | proj S i e he => exact he k

theorem Peel.exists {t : Tree} {N k : Nat} {p} (hc : t.cut k = some p) (hN : ∀ x ∈ t.atoms, x.1 < N) :
    ∀ j, j ≤ k → ∃ xs ds t', Peel .pi t xs ds t' ∧ xs.length = j ∧ ∀ x ∈ t'.atoms, x.1 < N + j
  | 0, _ => ⟨[], [], t, .nil, rfl, hN⟩
  | j + 1, hj => by
    obtain ⟨xs, ds, t', h1, h2, h3⟩ := Peel.exists hc hN j (by omega)
    obtain ⟨f, r⟩ := p
    obtain ⟨f', r', _, h4⟩ := h1.cut (k := k - j) (f := f) (r := r) (by rw [h2, Nat.add_sub_cancel' (by omega)]; exact hc)
    obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
    rw [hi] at h4
    match t', h4 with
    | .pi A b, _ =>
      have hb : ∀ x ∈ b.atoms, x.1 < N + j := fun x hx => h3 x (Set.mem_union_right _ hx)
      refine ⟨_, _, _, h1.cons (N + j, .sort .zero) (fun h => Nat.lt_irrefl _ (hb _ h)), by simp [h2], fun x hx => ?_⟩
      rcases atoms_instAt_sub _ b 0 hx with h | h
      · exact Nat.lt_succ_of_lt (hb x h)
      · rcases h with h | h
        · cases h; exact Nat.lt_succ_self _
        · cases h

theorem Tree.bound (t : Tree) : ∃ N, ∀ x ∈ t.atoms, x.1 < N := by
  have two {S T : Set (Nat × Tree)} : (∃ N, ∀ x ∈ S, x.1 < N) → (∃ N, ∀ x ∈ T, x.1 < N) → ∃ N, ∀ x ∈ S ∪ T, x.1 < N :=
    fun ⟨N, h1⟩ ⟨M, h2⟩ => ⟨max N M, fun x hx => hx.elim (fun h => Nat.lt_of_lt_of_le (h1 x h) (Nat.le_max_left N M)) fun h => Nat.lt_of_lt_of_le (h2 x h) (Nat.le_max_right N M)⟩
  induction t with
  | atom k A hA => exact two ⟨k + 1, fun x hx => by cases hx; exact Nat.lt_succ_self _⟩ hA
  | bvar | sort | const | lit => exact ⟨0, fun _ h => h.elim⟩
  | app _ _ hf hx => exact two hf hx
  | lam _ _ hA hb | pi _ _ hA hb => exact two hA hb
  | letE _ _ _ hA hv hb => exact two (two hA hv) hb
  | proj _ _ _ he => exact he

theorem Matches.cut (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {k : Nat} {t f r : Tree} {Δ : Ctx ζ ℓ n (n + k)} {T : Expr ζ ℓ (n + k)}
    (h : Matches E I Γ v t (Δ.pi T)) (hc : t.cut k = some (f, r)) : Matches E I Γ v f (Δ.pi .prop) := by
  obtain ⟨N, hN⟩ := t.bound
  obtain ⟨xs, ds, t', h1, rfl, _⟩ := Peel.exists hc hN k le_rfl
  obtain ⟨v', hv⟩ := Pushed.exists v xs rfl
  exact h1.cut_matches hE hΓ hv h hc

def SameBinders (E : Env ζ) (I : Interp ζ ℓ) (Γ : Ctx ζ ℓ 0 n) (v : Val ζ ℓ n) (k : Nat) (t r : Tree) : Prop :=
  ∃ f g t' r', t.cut k = some (f, t') ∧ r.cut k = some (g, r') ∧ ∀ e, Matches E I Γ v g e → Matches E I Γ v f e

theorem SameBinders.opens (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {k : Nat} {t r t' : Tree} {Δ : Ctx ζ ℓ n (n + k)}
    {T : Expr ζ ℓ (n + k)} (hs : SameBinders E I Γ v k t r) (h : Matches E I Γ v r (Δ.pi T)) {xs ds}
    (ht : Peel .pi t xs ds t') {v' : Val ζ ℓ (n + k)} (hv : Pushed v xs v') : Opens E I Γ v .pi t Δ v' t' := by
  obtain ⟨f, g, _, _, h1, h2, h3⟩ := hs
  have hl : xs.length = k := by have := hv.length; omega
  subst hl
  exact (ht.opens hE hΓ (ht.cut_all h1) hv (h3 _ (h.cut hE hΓ h2))).2.1

theorem Matches.Args.wkN {k : Nat} {ps : List Tree} {ys : Subst ζ ℓ m n} (h : Matches.Args E I Γ v ps ys) {xs : List (Nat × Tree)}
    (hx : ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms) {v' : Val ζ ℓ (n + k)} (Δ : Ctx ζ ℓ n (n + k)) (hv : Pushed v xs v') :
    Matches.Args E I (Γ ++ Δ) v' ps (ys.comp (Subst.wkN k)) := by
  unfold Matches.Args at h ⊢
  refine List.forall₂_iff_get.mpr ⟨by simpa using h.length_eq, fun i h5 h6 => ?_⟩
  have := (h.get h5 (by simpa using h6)).wkN (fun x hy => hx x hy _ (List.get_mem _ _)) Δ hv
  rw [Expr.wkN_eq_subst] at this
  simp only [List.get_eq_getElem, List.getElem_ofFn] at this ⊢
  exact this

variable {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}

theorem opens_major (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) {M Q A b : Tree} {X : Expr ζ ℓ (n + ι.nindices s)}
    (hs : SameBinders E I Γ v (ι.nindices s) M Q)
    (hQ : Matches E I Γ v Q (((a.block E).indexTele a.levels s a.params).pi X)) {xs ds} (hn : xs.Nodup)
    (hM : Peel .pi M xs ds (.pi A b)) {v' : Val ζ ℓ (n + ι.nindices s)} (hv : Pushed v xs v') {J : Name} {lj : List RawLevel}
    {ps : List Tree} (hA : A = (Tree.const J lj).apps (ps ++ atomsOf xs)) (hp : Matches.Args E I Γ v ps a.params)
    (hxp : ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms)
    (hJ : I.const J (lj.map (·.eval I.lv)) = some (a.head.formerTerm E s){a.levels}) (y : Nat × Tree) (hy : y ∉ b.atoms) :
    E[Γ ++ (a.block E).indexTele a.levels s a.params] ⊢ ok ∧
    Opens E I Γ v .pi M (((a.block E).indexTele a.levels s a.params).snoc ((a.subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0)))
      (pushVal y.1 y.2 v') (b.inst (.atom y.1 y.2)) := by
  have h1 := hs.opens hE hΓ hQ hM hv
  have h2 := (ha.majorTele hE s).left
  have h3 : E[Γ ++ (a.block E).indexTele a.levels s a.params] ⊢ ok ∧
      E[Γ ++ (a.block E).indexTele a.levels s a.params] ⊢ (a.subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0) typ := by
    have := h2.appendCtxWF hΓ
    cases this with
    | snoc h3 h4 => exact ⟨h3, h4⟩
  obtain ⟨h3, u, h4⟩ := h3
  refine ⟨h3, h1.snoc y.1 y.2 ?_ hy⟩
  rw [hA]
  refine Matches.ind hE h3 hJ ?_ (hv.args hn h3) h4
  exact hp.wkN hxp _ hv

theorem Matches.majorPi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) {M Q A : Tree} {u : RawLevel}
    {X : Expr ζ ℓ (n + ι.nindices s)}
    (hs : SameBinders E I Γ v (ι.nindices s) M Q)
    (hQ : Matches E I Γ v Q (((a.block E).indexTele a.levels s a.params).pi X)) {xs ds} (hn : xs.Nodup)
    (hM : Peel .pi M xs ds (.pi A (.sort u))) {v' : Val ζ ℓ (n + ι.nindices s)} (hv : Pushed v xs v') {J : Name}
    {lj : List RawLevel} {ps : List Tree} (hA : A = (Tree.const J lj).apps (ps ++ atomsOf xs))
    (hp : Matches.Args E I Γ v ps a.params) (hxp : ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms)
    (hJ : I.const J (lj.map (·.eval I.lv)) = some (a.head.formerTerm E s){a.levels}) :
    Matches E I Γ v M (a.majorPi E s (u.eval I.lv)) := by
  obtain ⟨_, h1⟩ := opens_major hE hΓ ha hs hQ hn hM hv hA hp hxp hJ (0, .sort .zero) (fun h => h)
  obtain ⟨_, h2⟩ := (ha.majorPi hE s (u.eval I.lv)).left
  exact h1.pi hE hΓ (Matches.sort u) h2

theorem Matches.Args.get {ps : List Tree} {ys : Subst ζ ℓ m n} (h : Matches.Args E I Γ v ps ys) (i : Fin m) :
    Matches E I Γ v (ps.getD i.val (.sort .zero)) (ys i) := by
  unfold Matches.Args at h
  have h1 : i.val < ps.length := by rw [h.length_eq]; simp
  have := h.get h1 (by simp)
  simpa [List.getD, h1] using this

theorem Pushed.append {xs ys : List (Nat × Tree)} {k : Nat} {v₁ : Val ζ ℓ m} {v₂ : Val ζ ℓ k} (h1 : Pushed v xs v₁)
    (h2 : Pushed v₁ ys v₂) : Pushed v (ys ++ xs) v₂ := by
  induction h2 with
  | nil => exact h1
  | cons x _ ih => exact ih.cons x

theorem Pushed.args_closed {v₀ : Val ζ ℓ 0} {xs : List (Nat × Tree)} (hn : xs.Nodup) (hv : Pushed v₀ xs v) (hΓ : E[Γ] ⊢ ok) :
    Matches.Args E I Γ v (atomsOf xs) Subst.id := by
  have hl : xs.length = n := by have := hv.length; omega
  refine List.forall₂_iff_get.mpr ⟨by simp [atomsOf, hl], fun i h1 h2 => ?_⟩
  have hi : i < n := by simpa using h2
  obtain ⟨x, h3, h4⟩ := hv.get_at hn ⟨i, hi⟩ (Nat.zero_le _)
  have e : (atomsOf xs).get ⟨i, h1⟩ = .atom x.1 x.2 := by
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp h3
    simp only [atomsOf, List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.length_map, hl]
    dsimp only at h6
    rw [h6]
  rw [e, List.get_eq_getElem, List.getElem_ofFn]
  exact Matches.var hΓ h4

theorem elim_before (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) :
    (η.elim ls u).before = Subst.id := by
  have h1 (i : Fin ι.nmotives) : ι.classPos ι.classes[i.val] = i :=
    Fin.ext (List.Nodup.idxOf_getElem ι.classes_nodup i.val i.isLt)
  have h2 (i : Fin ι.nminors) : ι.minorPos ι.minors[i.val] = i :=
    Fin.ext (List.Nodup.idxOf_getElem ι.minors_nodup i.val i.isLt)
  funext i
  unfold Eliminator.before
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]
      exact congrArg Expr.var (congrArg (fun j => (Fin.natAdd ι.nparams j).castAdd ι.nminors) (h1 i))
  · rw [Fin.append_right]
    exact congrArg Expr.var (congrArg (Fin.natAdd (ι.nparams + ι.nmotives)) (h2 i))

theorem pi_append {k : Nat} (Δ₁ : Ctx ζ ℓ n m) (Δ₂ : Ctx ζ ℓ m (m + k)) (T : Expr ζ ℓ (m + k)) :
    (Δ₁ ++ Δ₂).pi T = Δ₁.pi (Δ₂.pi T) := by
  induction Δ₂ using Tele.addInduction with
  | nil => rfl
  | snoc _ Δ A ih => exact ih (.forallE A T)

theorem lam_append {k : Nat} (Δ₁ : Ctx ζ ℓ n m) (Δ₂ : Ctx ζ ℓ m (m + k)) (T : Expr ζ ℓ (m + k)) :
    (Δ₁ ++ Δ₂).lam T = Δ₁.lam (Δ₂.lam T) := by
  induction Δ₂ using Tele.addInduction with
  | nil => rfl
  | snoc _ Δ A ih => exact ih (.lam A T)

section

variable (E I) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)

structure Before (c : Tree → Tree → Tree) (v₀ : Val ζ ℓ 0) (R : Tree) (xP xC xM : List (Nat × Tree))
    (vM : Val ζ ℓ ι.nbefore) (R' : Tree) : Prop where
  nodup : (xM ++ (xC ++ xP)).Nodup
  opens : ∃ (vP : Val ζ ℓ ι.nparams) (vC : Val ζ ℓ (ι.nparams + ι.nmotives)) (R₁ R₂ : Tree) (dC dM : List Tree),
    Pushed v₀ xP vP ∧ Pushed vP xC vC ∧ Pushed vC xM vM ∧
    Opens E I .nil v₀ c R ((E.get η).block.params{ls}) vP R₁ ∧ Peel c R₁ xC dC R₂ ∧ Peel c R₂ xM dM R' ∧
    (∀ d ∈ dC, ∀ x ∈ xC, x ∉ d.atoms) ∧ (∀ d ∈ dM, ∀ x ∈ xM, x ∉ d.atoms) ∧
    (∀ i : Fin ι.nmotives, ∃ d, dC[ι.nmotives - 1 - i.val]? = some d ∧
      Matches E I ((E.get η).block.params{ls}) vP d
        (((η.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u)) ∧
    ∀ i : Fin ι.nminors, ∃ d, dM[ι.nminors - 1 - i.val]? = some d ∧
      Matches E I (η.motiveCtx E ls u) vC d
        ((η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2)

variable {E I η ls u} {c : Tree → Tree → Tree} {v₀ : Val ζ ℓ 0} {R R' : Tree} {xP xC xM : List (Nat × Tree)}
  {vM : Val ζ ℓ ι.nbefore} (hE : EnvWF E) (hu : (E.get η).block.RecAllowed u)
include hE hu

theorem Before.args (h : Before E I η ls u c v₀ R xP xC xM vM R') :
    Matches.Args E I (η.elimCtx E ls u) vM (atomsOf (xM ++ (xC ++ xP))) (η.elim ls u).before := by
  obtain ⟨hn, vP, vC, _, _, _, _, h1, h2, h3, _⟩ := h
  rw [elim_before]
  exact ((h1.append h2).append h3).args_closed hn (η.elim_ok hE ls u hu).1

theorem Before.pi (h : Before E I η ls u .pi v₀ R xP xC xM vM R') {T : Expr ζ ℓ ι.nbefore}
    (hT : Matches E I (η.elimCtx E ls u) vM R' T) {w : Level ℓ} (ht : E[.nil] ⊢ (η.elimCtx E ls u).pi T : .sort w) :
    Matches E I .nil v₀ R ((η.elimCtx E ls u).pi T) := by
  obtain ⟨hn, vP, vC, R₁, R₂, dC, dM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold Head.elimCtx Head.motiveCtx at ht ⊢
  rw [pi_append, pi_append] at ht ⊢
  have hΓ := (η.blockWF hE).paramClosedWF ls
  have hΓ' := (η.motives_ok hE ls u).1
  obtain ⟨k1, _, k2⟩ := Ctx.pi_isType_inv _ .nil ht
  rw [Tele.nil_append] at k1 k2
  obtain ⟨_, _, k3⟩ := Ctx.pi_isType_inv _ hΓ k2
  refine h4.pi hE .nil ?_ ht
  rw [Tele.nil_append]
  exact (h5.opens_types h2 _ h9 h7).pi hE hΓ ((h6.opens_types h3 _ h10 h8).pi hE hΓ' hT k3) k2

theorem Before.lam (h : Before E I η ls u .lam v₀ R xP xC xM vM R') {e : Expr ζ ℓ ι.nbefore}
    (he : Matches E I (η.elimCtx E ls u) vM R' e) {T : Expr ζ ℓ 0} (ht : E[.nil] ⊢ (η.elimCtx E ls u).lam e : T) :
    Matches E I .nil v₀ R ((η.elimCtx E ls u).lam e) := by
  obtain ⟨hn, vP, vC, R₁, R₂, dC, dM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold Head.elimCtx Head.motiveCtx at ht ⊢
  rw [lam_append, lam_append] at ht ⊢
  have hΓ := (η.blockWF hE).paramClosedWF ls
  have hΓ' := (η.motives_ok hE ls u).1
  obtain ⟨_, _, k2⟩ := lam_body_ok .nil ht
  rw [Tele.nil_append] at k2
  obtain ⟨_, _, k3⟩ := lam_body_ok hΓ k2
  refine h4.lam hE .nil ?_ ht
  rw [Tele.nil_append]
  exact (h5.opens_types h2 _ h9 h7).lam hE hΓ ((h6.opens_types h3 _ h10 h8).lam hE hΓ' he k3) k2

def motiveAt (ι : IndSig) (bf : List Tree) (k : ι.Cls) : Tree := bf.getD (ι.nparams + (ι.classPos k).val) (.sort .zero)

def minorAt (ι : IndSig) (bf : List Tree) (c : ι.Minor) : Tree :=
  bf.getD (ι.nparams + ι.nmotives + (ι.minorPos c).val) (.sort .zero)

omit hE hu in
theorem motiveAt_matches {bf : List Tree} {F : Eliminator ζ ℓ n ι} (h : Matches.Args E I Γ v bf F.before) (k : ι.Cls) :
    Matches E I Γ v (motiveAt ι bf k) (F.motive k) := by
  have := h.get (((ι.classPos k).natAdd ι.nparams).castAdd ι.nminors)
  unfold Eliminator.before at this
  rw [Fin.append_left, Fin.append_right, IndSig.classes_classPos] at this
  exact this

omit hE hu in
theorem minorAt_matches {bf : List Tree} {F : Eliminator ζ ℓ n ι} (h : Matches.Args E I Γ v bf F.before) (c : ι.Minor) :
    Matches E I Γ v (minorAt ι bf c) (F.minor c.1.1 c.1.2 c.2) := by
  have := h.get ((ι.minorPos c).natAdd (ι.nparams + ι.nmotives))
  unfold Eliminator.before at this
  rw [Fin.append_right, IndSig.minors_minorPos] at this
  exact this

theorem Matches.recType (h : Before E I η ls u .pi v₀ R xP xC xM vM R') (k : ι.Cls) {Q A b : Tree} {X}
    (hs : SameBinders E I (η.elimCtx E ls u) vM (ι.ar k) R' Q)
    (hQ : let a := (η.elim ls u).args.grp E k.1
      Matches E I (η.elimCtx E ls u) vM Q (((a.block E).indexTele a.levels k.2 a.params).pi X))
    {xs ds} (hn : xs.Nodup) (hR : Peel .pi R' xs ds (.pi A b)) {v' : Val ζ ℓ (ι.nbefore + ι.ar k)} (hv : Pushed vM xs v')
    {J : Name} {lj : List RawLevel} {ps : List Tree} (hA : A = (Tree.const J lj).apps (ps ++ atomsOf xs))
    (hp : Matches.Args E I (η.elimCtx E ls u) vM ps ((η.elim ls u).args.grp E k.1).params)
    (hxp : ∀ x ∈ xs, ∀ p ∈ ps, x ∉ p.atoms)
    (hJ : I.const J (lj.map (·.eval I.lv)) =
      some (((η.elim ls u).args.grp E k.1).head.formerTerm E k.2){((η.elim ls u).args.grp E k.1).levels})
    (y : Nat × Tree) (hy : y ∉ b.atoms) (hys : ∀ p ∈ atomsOf xs, y ∉ p.atoms)
    (hyC : y ∉ (motiveAt ι (atomsOf (xM ++ (xC ++ xP))) k).atoms)
    (hxC : ∀ x ∈ xs, x ∉ (motiveAt ι (atomsOf (xM ++ (xC ++ xP))) k).atoms)
    (hb : b.inst (.atom y.1 y.2) = onMotive (motiveAt ι (atomsOf (xM ++ (xC ++ xP)))) k (atomsOf xs) (.atom y.1 y.2)) :
    Matches E I .nil v₀ R (η.recType ls u E k) := by
  obtain ⟨_, ht⟩ := (η.recTerm_typed hE ls u hu k).regular
  obtain ⟨hok, he⟩ := η.elim_ok hE ls u hu
  have ha := he.args.grp hE k.1
  obtain ⟨h1, h2⟩ := opens_major hE hok ha hs hQ hn hR hv hA hp hxp hJ y hy
  have e (T : Expr ζ ℓ (ι.nbefore + ι.ar k + 1)) : (η.recCtx E ls u k).pi T = (η.elimCtx E ls u).pi
      (((((η.elim ls u).args.grp E k.1).block E).indexTele ((η.elim ls u).args.grp E k.1).levels k.2
        ((η.elim ls u).args.grp E k.1).params).snoc
        ((((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0)) |>.pi T) :=
    pi_append _ _ (.forallE _ T)
  unfold Head.recType at ht ⊢
  rw [e] at ht ⊢
  obtain ⟨_, _, h3⟩ := Ctx.pi_isType_inv _ .nil ht
  rw [Tele.nil_append] at h3
  refine h.pi hE hu (h2.pi hE hok ?_ h3) ht
  obtain ⟨h4, _, h5⟩ := Ctx.pi_isType_inv _ hok h3
  rw [hb]
  have hC := motiveAt_matches (h.args hE hu) k
  have h6 := (hC.wkN hxC (((η.elim ls u).args.grp E k.1 |>.block E).indexTele ((η.elim ls u).args.grp E k.1).levels k.2
    ((η.elim ls u).args.grp E k.1).params) hv).wk hyC ((((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))
  obtain ⟨_, _, h7, _⟩ := h5.app_inv
  refine Matches.app hE h4 (Matches.apps hE h4 (xs := fun i => .var ((i.natAdd _).castSucc)) ?_ ?_ h7) (Matches.var h4 (pushVal_self y v')) h5
  · have h8 := hv.args (E := E) (I := I) hn h1
    unfold Matches.Args at h8 ⊢
    refine List.forall₂_iff_get.mpr ⟨by simpa using h8.length_eq, fun i h9 h10 => ?_⟩
    have := (h8.get h9 (by simpa using h10)).wk (hys _ (List.get_mem _ _)) ((((η.elim ls u).args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))
    rw [← Expr.subst_wk] at this
    simp only [List.get_eq_getElem, List.getElem_ofFn] at this ⊢
    exact this
  · have e : (((η.elim ls u).motive k).wkN (ι.ar k)).wk = ((η.elim ls u).subst (Subst.wkN (ι.ar k + 1))).motive k := by
      rw [Expr.wkN_eq_subst, ← Expr.subst_wk]
      rfl
    rw [← e]
    exact h6

end

end Soulgem
