module

public import Soulgem.Checker.Equality.Mean
public import Soulgem.Theory.Typing.Rules

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

namespace World

variable {w : World B} {k : Nat} {P t s : Tree} {P' : Expr w.ζ w.ℓ w.n} (hP : w.env[w.Γ] ⊢ P' typ)

theorem same_ext (e : w.tr P = some P') (sP : w.Sat P) (ct : t.Closed) (cs : s.Closed) (st : w.Sat t) (ss : w.Sat s)
    {t' s' A₁ A₂ : Expr w.ζ w.ℓ w.n} {C₁ C₂} (e1 : w.tr t = some t') (h1 : w.env[w.Γ] ⊢ t' : .forallE A₁ C₁)
    (e2 : w.tr s = some s') (h2 : w.env[w.Γ] ⊢ s' : .forallE A₂ C₂) (q1 : w.env[w.Γ] ⊢ P' ≡ A₁ typ)
    (q2 : w.env[w.Γ] ⊢ P' ≡ A₂ typ) (f1 : (k, P) ∉ t.atoms) (f2 : (k, P) ∉ s.atoms)
    (hb : (w.push k P hP).Good (.app t (.atom k P)) → (w.push k P hP).Good (.app s (.atom k P)) →
      (w.push k P hP).Same (.app t (.atom k P)) (.app s (.atom k P))) : w.Same t s := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  have at_ : ∀ {t : Tree} {t' A : Expr w.ζ w.ℓ w.n} {C}, t.Closed → w.Sat t → w.tr t = some t' →
      w.env[w.Γ] ⊢ t' : .forallE A C → w.env[w.Γ] ⊢ P' ≡ A typ → (k, P) ∉ t.atoms →
      w.env[w.Γ.snoc A] ⊢ t'.wk : .forallE A.wk (C.wkFrom w.n) ∧
      w.env[w.Γ.snoc A] ⊢ .app t'.wk (.var (Fin.last w.n)) : C ∧ (w.push k P hP).Good (.app t (.atom k P)) ∧
        (w.push k P hP).tr (.app t (.atom k P)) = some (.app t'.wk (.var (Fin.last w.n))) := by
    intro t t' A C ct st e1 h1 q f
    obtain ⟨_, hF⟩ := h1.regular
    obtain ⟨⟨_, hA⟩, _⟩ := hF.forallE_inv
    have hv : w.env[w.Γ.snoc A] ⊢ .var (Fin.last w.n) : A.wk := CtxWF.varLast (hΓ.snoc ⟨_, hA⟩)
    have hw : w.env[w.Γ.snoc A] ⊢ t'.wk : .forallE A.wk (C.wkFrom w.n) := by
      simpa [Expr.wk, Expr.wkFrom] using h1.wk A
    have ha := Defeq.app hw hv
    rw [Expr.inst_wkFrom_last] at ha
    have tr1 : (w.push k P hP).tr (.app t (.atom k P)) = some (.app t'.wk (.var (Fin.last w.n))) := by
      have h5 : (w.push k P hP).tr t = some t'.wk := by rw [w.push_tr hP f, e1]; rfl
      have h6 : (w.push k P hP).tr (.atom k P) = some (.var (Fin.last w.n)) := by
        simp [World.tr, go, World.push, pushVal]
      simp only [World.tr] at h5 h6
      simp only [World.tr, go, h5] at h6 ⊢
      simp only [h6]; rfl
    refine ⟨hw, ha, ⟨?_, _, _, tr1, Defeq.snocConvTy q.symm ha⟩, tr1⟩
    have := w.push_sat (k := k) (b := .app t (.bvar 0)) hP e sP
      ⟨fun c hc => hc.elim (st.1 c) nofun, fun x hx => hx.elim (st.2 x) nofun⟩ (by simpa [Tree.atoms] using f)
    have h7 : (Tree.app t (.bvar 0)).inst (.atom k P) = .app t (.atom k P) := by
      show Tree.app (t.inst _) _ = _
      rw [Tree.inst_of_closed ct]; rfl
    rwa [h7] at this
  obtain ⟨w1, a1, g1, r1⟩ := at_ ct st e1 h1 q1 f1
  obtain ⟨w2, a2, g2, r2⟩ := at_ cs ss e2 h2 q2 f2
  have prf : ∀ {t : Tree} {t' A : Expr w.ζ w.ℓ w.n} {C} {x}, w.tr t = some t' → w.env[w.Γ] ⊢ t' : .forallE A C →
      w.env[w.Γ] ⊢ P' ≡ A typ → w.env[w.Γ.snoc A] ⊢ x : C → (w.push k P hP).tr (.app t (.atom k P)) = some x →
      (w.push k P hP).IsProof (.app t (.atom k P)) → w.IsProof t := by
    rintro t t' A C x e1 h1 q hx hx' ⟨x', Q, e3, hQ, hq⟩
    rw [hx'] at e3; cases e3
    obtain ⟨_, hF⟩ := h1.regular
    obtain ⟨⟨l, hA⟩, _⟩ := hF.forallE_inv
    have hQ : w.env[w.Γ.snoc A] ⊢ Q : .sort .zero := Defeq.snocConvTy q hQ
    have hq : w.env[w.Γ.snoc A] ⊢ x : Q := Defeq.snocConvTy q hq
    have hC := (typeEq_at hE (hΓ.snoc ⟨_, hA⟩) (Defeq.uniqTy hE (hΓ.snoc ⟨_, hA⟩) hq hx) hQ).right
    have h4 := Defeq.forallEDF hA hC hC
    rw [Level.imax_zero] at h4
    exact ⟨t', _, e1, h4, h1⟩
  rcases hb g1 g2 with ⟨p1, p2⟩ | h
  · exact .inl ⟨prf e1 h1 q1 a1 r1 p1, prf e2 h2 q2 a2 r2 p2⟩
  · have h3 : w.env[w.Γ.snoc A₁] ⊢ _ ≡ _ : C₁ :=
      Defeq.snocConvTy q1 (h _ _ _ _ r1 r2 (Defeq.snocConvTy q1.symm a1) (Defeq.snocConvTy q2.symm a2))
    obtain ⟨_, hF⟩ := h1.regular
    obtain ⟨⟨l, hA⟩, ⟨_, hC⟩⟩ := hF.forallE_inv
    have q := q1.symm.trans q2
    have a2 := Defeq.snocConvTy q.symm a2
    have h5 := Defeq.uniqTy hE (hΓ.snoc ⟨_, hA⟩) h3.right a2
    have h6 : w.env[w.Γ] ⊢ s' : .forallE A₁ C₁ :=
      .defeqDF (Defeq.symm (.forallEDF (typeEq_at hE hΓ q hA) (typeEq_at hE (hΓ.snoc ⟨_, hA⟩) h5 hC)
        (Defeq.snocConvTy q (typeEq_at hE (hΓ.snoc ⟨_, hA⟩) h5 hC)))) h2
    have wA := by simpa [Expr.wk, Expr.wkFrom] using hA.wk A₁
    have w3 : w.env[w.Γ.snoc A₁] ⊢ s'.wk : .forallE A₁.wk (C₁.wkFrom w.n) := by
      simpa [Expr.wk, Expr.wkFrom] using h6.wk A₁
    have h7 := Defeq.eta hA hC wA w1 h1
    have h8 := Defeq.eta hA hC wA w3 h6
    refine .inr fun x y U V k1 k2 z1 _ => ?_
    rw [e1] at k1; cases k1
    rw [e2] at k2; cases k2
    exact ((h7.symm.trans (.lamDF hA hC hC h3 h3)).trans h8).retype hE hΓ z1

theorem same_one {l : Nat} {Q A : Tree} (hP : w.env[w.Γ] ⊢ P' typ) {Q' : Expr w.ζ w.ℓ (w.n + 1)} (hQ : w.env[w.Γ.snoc P'] ⊢ Q' typ)
    {A' : Expr w.ζ w.ℓ w.n} (e : w.tr A = some A') (q1 : w.env[w.Γ] ⊢ P' ≡ A' typ)
    (q2 : w.env[w.Γ.snoc P'] ⊢ Q' ≡ A'.wk typ) (ht : w.HasType t A) (hs : w.HasType s A)
    (h : ((w.push k P hP).push l Q hQ).SameE (.wk (.var (Fin.last w.n))) (.var (Fin.last (w.n + 1)))) : w.Same t s := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨t', T, e1, e2, ht⟩ := ht
  rw [e] at e2; cases e2
  obtain ⟨s', T, e3, e4, hs⟩ := hs
  rw [e] at e4; cases e4
  have h1 : w.env[w.Γ] ⊢ t' : P' := q1.symm.conv ht
  have h2 : w.env[w.Γ] ⊢ s' : P' := q1.symm.conv hs
  have h3 : w.env[w.Γ.snoc P'] ⊢ s'.wk : Q' := q2.symm.conv (hs.wk P')
  have hΔ : CtxWF w.env (w.Γ.snoc P') := hΓ.snoc hP
  have vx : w.env[(w.Γ.snoc P').snoc Q'] ⊢ (Expr.var (Fin.last w.n)).wk : P'.wk.wk := (CtxWF.varLast hΔ).wk Q'
  have vy : w.env[(w.Γ.snoc P').snoc Q'] ⊢ .var (Fin.last (w.n + 1)) : Q'.wk := CtxWF.varLast (hΔ.snoc hQ)
  rcases h with ⟨⟨p, hp, hx⟩, -⟩ | h
  · have h4 := typeEq_at hE (hΔ.snoc hQ) (Defeq.uniqTy hE (hΔ.snoc hQ) hx vx) hp
    have h6 := Defeq.inst_congr (Defeq.inst_congr h4.right h3) h1
    simp only [Expr.inst_wk] at h6
    exact .inl ⟨⟨t', P', e1, h6, h1⟩, s', P', e3, h6, h2⟩
  · have h4 : w.env[(w.Γ.snoc P').snoc Q'] ⊢ (Expr.var (Fin.last w.n)).wk ≡ .var (Fin.last (w.n + 1)) : P'.wk.wk := h _ _ vx vy
    have last : ∀ {n} (z : Expr w.ζ w.ℓ n), (Expr.var (Fin.last n)).inst z = z := fun z => by
      simp [Expr.inst, Expr.subst]
    have h5 := Defeq.inst_congr (Defeq.inst_congr h4 h3) h1
    simp only [Expr.inst_wk, last] at h5
    refine .inr fun x y U V k1 k2 z1 _ => ?_
    rw [e1] at k1; cases k1
    rw [e3] at k2; cases k2
    exact h5.retype hE hΓ z1

def StructAt (w : World B) (S : Name) (nf : Nat) (A : Tree) : Prop :=
  ∀ A', w.tr A = some A' → w.env[w.Γ] ⊢ A' typ →
    ∃ (ι : IndSig) (a : IndArgs w.ζ w.ℓ w.n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (h : IsStructure ι s c), w.env[w.Γ] ⊢ A' ≡ a.ind s h.indices typ ∧ ι.nfields s c ≤ nf ∧ canProj Φ w.place S

theorem same_struct {S : Name} {nf : Nat} {A : Tree} (st : w.Sat t) (ss : w.Sat s) (h1 : w.HasType t A)
    (h2 : w.HasType s A) (hS : w.StructAt S nf A)
    (h : ∀ i < nf, w.Good (.proj S i t) → w.Good (.proj S i s) → w.Same (.proj S i t) (.proj S i s)) : w.Same t s := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨t', A', ht, hA, e1⟩ := h1
  obtain ⟨u', A₂, hu, hA₂, e2⟩ := h2
  rw [hA] at hA₂; cases hA₂
  obtain ⟨ι, a, s, c, h', hAa, hn, hS⟩ := hS A' hA e1.regular
  obtain ⟨_, ha⟩ := hAa.right
  obtain ⟨hp, -⟩ := ha.ind_typed hE
  have sat : ∀ {x i}, w.Sat x → w.Sat (.proj S i x) := fun hx =>
    ⟨fun c hc => hc.elim (fun h => h ▸ canProj_declared hS) (hx.1 c), hx.2⟩
  have hargs : IndArgsEq w.env w.Γ a a := ⟨rfl, rfl, hp⟩
  have hw := fun f => InductiveWF.projAllowed (ls := a.levels) (hE.entryWF a.head).block h' f
  have ht' := hAa.conv e1
  have hu' := hAa.conv e2
  have hr := hargs.ctor hE (s := s) (c := c) (fs₁ := fun f => .proj f.val t') (fs₂ := fun f => .proj f.val u')
    fun f => by
      induction f using Fin.strong_induction_on with
      | ind f ih =>
        have x := hargs.proj hE h'.toProjectible f (hw f) ht'
        have y := hargs.proj hE h'.toProjectible f (hw f) hu'
        have e3 : ∀ {t t'}, w.tr t = some t' → w.tr (.proj S f.val t) = some (.proj f.val t') := by
          intro t t' h; simp_all [World.tr, go, interp]
        exact (h f.val (f.isLt.trans_le hn) ⟨sat st, _, _, e3 ht, x⟩ ⟨sat ss, _, _, e3 hu, y⟩).at (e3 ht) (e3 hu) x
          (.defeqDF (hargs.fieldType hE f ih).symm y)
  refine .inr fun x y U V k1 k2 z1 _ => ?_
  rw [ht] at k1; cases k1
  rw [hu] at k2; cases k2
  exact (((h'.rebuild_eta hE hp ht').symm.trans (hr.retype hE hΓ (h'.rebuild_hasType hE hp ht'))).trans
    (h'.rebuild_eta hE hp hu')).retype hE hΓ z1

end World

namespace R

variable {m : Mem} {G : Ghost} {W : Named B} {a b r v y D E C C' k : Nat}

section
variable (m : Mem) (G : Ghost)

def StructV (B : Blocks Φ) (T : Nat) (S : Name) (n : Nat) : Prop := ∀ (W : Named B) A, Fill m G W T A → W.Good A →
  W.StructAt S n A

def IsProj (p z i v : Nat) : Prop := kind m p = 10 ∧ rd m .va p = z ∧ rd m .vb p = i ∧ rd m .vc p = v

end

theorem EqV.ext (V : Vals m G) (ia : Is m a) (ba : bnd m a ≤ k) (ib : Is m b) (bb : bnd m b ≤ k)
    (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (hD : FunV m G B a D) (hE : FunV m G B b E) (iD : Is m D)
    (bD : bnd m D ≤ k) (hy : IsVar m y D k) (hC : AppV m G B a y C) (hC' : AppV m G B b y C') (h1 : EqV m G B D E)
    (h2 : EqV m G B C C') : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨A₁, u₁, t', a₁, C₁, s1, c1, r1, d1, e1, e2, t1⟩ := hD W t f1 g1
  obtain ⟨A₂, u₂, s', a₂, C₂, s2, c2, r2, d2, e3, e4, t2⟩ := hE W s f2 g2
  have h3 : W.IsType A₁ := by obtain ⟨_, h⟩ := t1.regular; exact ⟨a₁, e2, h.forallE_inv.1⟩
  have h4 : W.IsType A₂ := by obtain ⟨_, h⟩ := t2.regular; exact ⟨a₂, e4, h.forallE_inv.1⟩
  obtain ⟨P, P', hP, e, sP, h5, h6, h7, h8⟩ := open_var V hy iD bD s1 h3 c1 r1 d1 [t, s]
  have hA := tyEq_of (h3.good s1) (h4.good s2) r1 r2
    (h1.fill d1 d2 (r1.good (h3.good s1)) (r2.good (h4.good s2)))
  have T₁ := h3
  have T₂ := h4
  obtain ⟨x, e5, h3⟩ := h3
  obtain ⟨z, e6, h4⟩ := h4
  rw [e2] at e5; cases e5
  rw [e4] at e6; cases e6
  refine World.same_ext hP e sP f1.closed f2.closed g1.1 g2.1 e1 t1 e3 t2 (h5 _ _ e e2 hP h3)
    (TyEq.trans' h5 hA T₁ _ _ e e4 hP h4) (h6 t (by simp)) (h6 s (by simp)) fun k1 k2 => ?_
  obtain ⟨x₁, d3, r3⟩ := hC (W.push k P hP) t _ (h8 a t (by simp) ia ba f1) h7 k1
  obtain ⟨x₂, d4, r4⟩ := hC' (W.push k P hP) s _ (h8 b s (by simp) ib bb f2) h7 k2
  exact (h2.fill (W := W.push k P hP) d3 d4 (r3.good k1) (r4.good k2)).unred₂ r3 r4 k1 k2

theorem EqV.one {x l : Nat} (V : Vals m G) (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (kD : kind m D ≠ 11) (hD : TyV m G B a D)
    (hE : TyV m G B b E) (iD : Is m D) (bD : bnd m D ≤ k) (hx : IsVar m x D k) (ix : Is m x) (bx : bnd m x ≤ l)
    (bD' : bnd m D ≤ l) (hy : IsVar m y D l) (h1 : EqV m G B D E) (h2 : EqV m G B x y) : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨X, d1, s1, t1⟩ := hD.fill kD f1 g1
  obtain ⟨Y, d2, s', e2, t2⟩ := hE W s f2 g2
  obtain ⟨_, X', _, eX, tX⟩ := id t1
  have hX := tX.regular
  have hY := t2.regular
  have hXY := (h1 W X' Y _ _ (.inl ⟨X, d1, s1, eX⟩) d2 hX.choose_spec hY.choose_spec).types hX hY
  have t3 : W.HasType s X := ⟨s', X', e2, eX, hXY.symm.conv t2⟩
  have cX := d1.closed
  obtain ⟨P, P', hP, e, sP, h3, h4, h5, h6⟩ := open_var V hx iD bD s1 ⟨X', eX, hX⟩ cX (.refl X) d1 [X]
  have d3 := h6 D X (.head _) iD bD d1
  have fX := h4 X (.head _)
  have eX₁ : (W.push k P hP).tr X = some X'.wk := (World.push_tr _ hP fX).trans (by rw [eX]; rfl)
  have sX₁ : (W.push k P hP).Sat X := by
    have := W.push_sat (k := k) (b := X) hP e sP s1 fX
    rwa [Tree.inst_of_closed cX] at this
  obtain ⟨u, hu⟩ := hX
  have hX₁ : (W.push k P hP).env[(W.push k P hP).Γ] ⊢ X'.wk typ := ⟨u, hu.wk P'⟩
  obtain ⟨Q, Q', hQ, e', sQ, h7, h8, h9, h10⟩ :=
    open_var (W := W.push k P hP) V hy iD bD' sX₁ ⟨X'.wk, eX₁, hX₁⟩ cX (.refl X) d3 [.atom k P]
  have h11 := h10 x _ (.head _) ix bx h5
  have ex : ((W.push k P hP).push l Q hQ).tr (.atom k P) = some (.wk (.var (Fin.last W.n))) := by
    refine (World.push_tr _ hQ (h8 _ (.head _))).trans ?_
    simp [World.tr, go, Named.push, World.push, pushVal]
  have ey : ((W.push k P hP).push l Q hQ).tr (.atom l Q) = some (.var (Fin.last (W.n + 1))) := by
    simp [World.tr, go, Named.push, World.push, pushVal]
  have q1 := h3 P' X' e eX hP ⟨u, hu⟩
  have q2 := h7 Q' _ e' eX₁ hQ hX₁
  have at1 : (W.push k P hP).Sat (.atom k P) := by
    have := W.push_sat (k := k) (b := .bvar 0) hP e sP ⟨nofun, nofun⟩ nofun
    exact this
  have at2 : ((W.push k P hP).push l Q hQ).Sat (.atom l Q) := by
    have := (W.push k P hP).push_sat (k := l) (b := .bvar 0) hQ e' sQ ⟨nofun, nofun⟩ nofun
    exact this
  have at3 : ((W.push k P hP).push l Q hQ).Sat (.atom k P) := by
    have := (W.push k P hP).push_sat (k := l) (b := .atom k P) hQ e' sQ at1 (h8 _ (.head _))
    exact this
  have hΔ := W.ctxWF.snoc hP
  exact World.same_one hP hQ eX q1 q2 t1 t3 (h2 ((W.push k P hP).push l Q hQ) _ _ _ _ (.inl ⟨_, h11, at3, ex⟩)
    (.inl ⟨_, h9, at2, ey⟩) ((CtxWF.varLast hΔ).wk Q') (CtxWF.varLast (hΔ.snoc hQ)))

theorem FunV.lam (hv : BindV m G B 1 v) (hD : DomV m G B v D) : FunV m G B v D := by
  intro W t f g
  obtain ⟨A, b, rfl⟩ := hv W t f
  obtain ⟨s1, t1⟩ := binder_parts g
  obtain ⟨u, d1, r1⟩ := hD W 1 A b f (t1.good s1)
  obtain ⟨s2, e₁, T₁, he₁, x⟩ := g
  have he₁' := he₁
  simp only [binder, ite_true, World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
  obtain ⟨S, ⟨l₁, ha₁⟩, hc₁, _⟩ := x.lam_inv
  obtain ⟨_, hS⟩ := hc₁.regular
  exact ⟨A, u, _, a₁, S, s1, closed_parts f.closed, r1, d1, he₁', e1, .lamDF ha₁ hS hS hc₁ hc₁⟩

theorem FunV.of_type {T T' : Nat} (h1 : TyV m G B v T) (h2 : RedV m G B T T') (kT : kind m T' ≠ 11)
    (hv : BindV m G B 2 T') (hD : DomV m G B T' D) : FunV m G B v D := by
  intro W t f g
  obtain ⟨X, d1, s1, t1⟩ := h1.fill (fun h => kT (h2.1 h ▸ h)) f g
  obtain ⟨u, d2, r1⟩ := h2.2 W X d1 (t1.good s1)
  have t2 := t1.red s1 r1
  have s2 := r1.1.sat s1
  obtain ⟨A, b, rfl⟩ := hv W u d2
  obtain ⟨s3, t3⟩ := binder_parts (t2.good s2)
  obtain ⟨u, d3, r3⟩ := hD W 2 A b d2 (t3.good s3)
  obtain ⟨t', p, e1, e2, x⟩ := t2
  obtain ⟨A₁, C', e5, rfl, _⟩ := World.tr_pi e2
  exact ⟨A, u, t', A₁, C', s3, closed_parts d2.closed, r3, d3, e1, e5, x⟩

theorem EqV.struct {A A' T z n : Nat} {S : Name} (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (hA : TyV m G B a A)
    (hA' : TyV m G B b A') (hT : RedV m G B A T) (kT : kind m T ≠ 11) (hS : StructV m G B T S n)
    (hz : G.name z = some S) (h1 : EqV m G B A A')
    (h : ∀ i < n, ∃ p q, IsProj m p z i a ∧ IsProj m q z i b ∧ EqV m G B p q) : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨X, d1, s1, t1⟩ := hA.fill (fun h => kT (hT.1 h ▸ h)) f1 g1
  obtain ⟨Y, d2, s', e2, t2⟩ := hA' W s f2 g2
  obtain ⟨u, d3, r1⟩ := hT.2 W X d1 (t1.good s1)
  obtain ⟨_, X', _, eX, tX⟩ := id t1
  obtain ⟨_, hX⟩ := tX.regular
  obtain ⟨_, hY⟩ := t2.regular
  have hXY := (h1 W X' Y _ _ (.inl ⟨X, d1, s1, eX⟩) d2 hX hY).types ⟨_, hX⟩ ⟨_, hY⟩
  have t3 : W.HasType s u := World.HasType.red ⟨s', X', e2, eX, hXY.symm.conv t2⟩ s1 r1
  have t1 := t1.red s1 r1
  refine World.same_struct g1.1 g2.1 t1 t3 (hS W u d3 (t1.good (r1.1.sat s1))) fun i hi k1 k2 => ?_
  obtain ⟨p, q, ⟨p1, p2, rfl, p4⟩, ⟨q1, q2, q3, q4⟩, hpq⟩ := h i hi
  refine hpq.fill (.proj p1 (p2 ▸ hz) (p4 ▸ f1)) ?_ k1 k2
  exact q3 ▸ .proj q1 (q2 ▸ hz) (q4 ▸ f2)

end R

end Soulgem
