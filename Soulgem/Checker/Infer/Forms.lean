module

public import Soulgem.Checker.Infer.Sem

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {m : Mem} {G : Ghost} {W : Named B} {n I D x y r v : Nat}
  {E τ : Nat → Nat} {A b C tt : Tree} {P Q : Named B → Tree → Prop}

def VarV (m : Mem) (y D n : Nat) : Prop := kind m y = 5 ∧ rd m .va y = D ∧ rd m .vb y = n

theorem sat_parts {w : World B} {A b t : Tree} (hc : t.consts Φ = A.consts Φ ∪ b.consts Φ)
    (ha : t.atoms = A.atoms ∪ b.atoms) (h : w.Sat t) : w.Sat A ∧ w.Sat b :=
  ⟨(supp_left hc ha).1.sat h, (supp_left hc ha).2.sat h⟩

theorem below_parts {A b t : Tree} (ha : t.atoms = A.atoms ∪ b.atoms) (h : t.Below n) :
    A.Below n ∧ b.Below n :=
  ⟨fun k C hk => h k C (ha ▸ .inl hk), fun k C hk => h k C (ha ▸ .inr hk)⟩

def Under (m : Mem) (G : Ghost) (n k D : Nat) (P Q : Named B → Tree → Prop) (W : Named B) (A' b' : Tree) : Prop :=
  (∃ u, Fill m G W D u ∧ W.Red A' u) ∧
  W.Sat A' ∧ W.Sat b' ∧ A'.Below n ∧ b'.Below n ∧ P W A' ∧
    ∀ A₁ (hA : W.env[W.Γ] ⊢ A₁ typ), W.tr A' = some A₁ → Q (W.push k A' hA) (b'.inst (.atom k A'))

theorem jd_bind {k : Nat} (hn : n ≤ k) (f : Tree → Tree → Tree) (hf : f = .lam ∨ f = .pi) (hat : (f A b).atoms = ∅)
    (hA : Jd m G B n E τ I A P) (hg : ∀ W s, P W s → W.IsTyped s) (hD : Ok (B := B) m G (Cl m G A E I) D)
    (hy : VarV m y D k) (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b Q) :
    Jd m G B n E τ I (f A b) fun W s => ∃ A' b', s = f A' b' ∧ Under m G n k D P Q W A' b' := by
  intro o ps us hi W ρ he hs
  have e : ∀ A b, ((f A b).instL ps us).close ρ 0 = f ((A.instL ps us).close ρ 0) ((b.instL ps us).close ρ 1) := by
    rcases hf with rfl | rfl <;> exact fun _ _ => rfl
  have hr : ∀ A b i, (f A b).reads i ↔ A.reads i ∨ b.reads (i + 1) := by
    rcases hf with rfl | rfl <;> exact fun _ _ _ => .rfl
  have hc : ∀ A b, (f A b).consts Φ = A.consts Φ ∪ b.consts Φ := by
    rcases hf with rfl | rfl <;> exact fun _ _ => rfl
  have ha : ∀ A b, (f A b).atoms = A.atoms ∪ b.atoms := by
    rcases hf with rfl | rfl <;> exact fun _ _ => rfl
  have hB := he.below (ps := ps) (us := us) hat
  rw [e] at hs hB ⊢
  obtain ⟨s1, s2⟩ := sat_parts (hc _ _) (ha _ _) hs
  obtain ⟨b1, b2⟩ := below_parts (ha _ _) hB
  have heA := he.mono (M' := A.reads) fun i hi => (hr A b i).mpr (.inl hi)
  have p1 := hA o ps us hi W ρ heA s1
  obtain ⟨u, h1, h2⟩ := heA.eval hi hD ⟨s1, hg _ _ p1⟩
  refine ⟨_, _, rfl, ⟨u, h1, h2⟩, s1, s2, b1, b2, p1, fun A₁ hA₁ e₁ => ?_⟩
  have cA : ((A.instL ps us).close ρ 0).Closed := fun j hj =>
    absurd (Tree.reads_close he.closed _ 0 j hj) (Nat.not_lt_zero _)
  have hp := he.push hn (M' := b.reads) hA₁ (fun i hi => (hr A b i).mpr (.inr hi)) e₁ s1 b1 cA h1 h2 hy.1 hy.2.1 hy.2.2
  have := W.push_sat hA₁ e₁ s1 s2 (b2.mono hn).fresh
  rw [Tree.inst_close he.closed] at this ⊢
  exact hb o ps us hi _ _ hp this

theorem HasSort.typed (W : Named B) (s : Tree) (h : HasSort m G x W s) : W.IsTyped s := by
  obtain ⟨A', l, e, h⟩ := h.tr; exact ⟨A', _, e, h⟩

theorem HasSort.isType {s : Tree} (h : HasSort m G x W s) : W.IsType s := by
  obtain ⟨A', l, e, h⟩ := h.tr; exact ⟨A', e, _, h⟩

theorem sort_conv {w : World B} {s : Tree} {l l' : RawLevel} (h : w.HasType s (.sort l)) (hl : LevelEq l l') :
    w.HasType s (.sort l') := by
  obtain ⟨s', S, e1, e2, h3⟩ := h
  simp only [World.tr, go, Option.some.injEq] at e2
  subst e2
  exact ⟨s', _, e1, rfl, by rw [← hl]; exact h3⟩

theorem SortV.ty {l} {s : Tree} (h : SortV m G r l) (hs : W.HasType s (.sort l)) : HasTy m G n r W s :=
  .inl ⟨.sort l, .leaf (by rw [h.1]; decide) (by rw [h.1]; decide) (by rw [h.1]; exact h.2) fun _ h => h,
    ⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ _ h => h.elim, hs⟩

theorem jd_pi {k : Nat} (hn : n ≤ k) (hat : (Tree.pi A b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hy : VarV m y D k)
    (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b (HasSort m G v))
    (hr : ∀ l₁ l₂, SortV m G x l₁ → SortV m G v l₂ → ∃ l, SortV m G r l ∧ LevelEq (.imax l₁ l₂) l) :
    Jd m G B n E τ I (.pi A b) (HasTy m G n r) :=
  (jd_bind hn .pi (.inr rfl) hat hA HasSort.typed hD hy hb).imp fun _ W s h => by
    obtain ⟨A', b', rfl, -, s1, s2, b1, b2, h1, h2⟩ := h
    obtain ⟨A₁, l, e, hA₁⟩ := h1.tr
    obtain ⟨l₁, v1, t1⟩ := h1
    obtain ⟨l₂, v2, -⟩ := h2 A₁ ⟨_, hA₁⟩ e
    obtain ⟨l₃, v3, hl⟩ := hr _ _ v1 v2
    refine v3.ty (sort_conv (World.HasType.pi t1 (b2.mono hn).fresh (fun hA' _ => ?_) e) hl)
    obtain ⟨l₂', v2', t2⟩ := h2 A₁ hA' e
    obtain rfl : l₂' = l₂ := by have := v2'.2.symm.trans v2.2; simpa using this
    exact t2

theorem jd_lam {k : Nat} (hn : n ≤ k) (hat : (Tree.lam A b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hy : VarV m y D k)
    (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b fun W s => W.IsTyped s) :
    Jd m G B n E τ I (.lam A b) fun W s => W.IsTyped s :=
  (jd_bind hn .lam (.inl rfl) hat hA HasSort.typed hD hy hb).imp fun _ W s h => by
    obtain ⟨A', b', rfl, -, s1, s2, b1, b2, h1, h2⟩ := h
    obtain ⟨A₁, l, e, hA₁⟩ := h1.tr
    obtain ⟨b₁, C, e3, hbC⟩ := h2 A₁ ⟨_, hA₁⟩ e
    have e5 := (go_open (interp B W.env W.place W.lv) W.val (b2.mono hn).fresh).symm.trans e3
    obtain ⟨_, hCs⟩ := hbC.regular
    simp only [World.tr] at e
    exact ⟨.lam A₁ b₁, .forallE A₁ C, by simp only [World.tr, go, e, e5]; rfl, .lamDF hA₁ hCs hCs hbC hbC⟩

theorem fill_var {k y D : Nat} {A' u : Tree} {A₁ : Expr W.ζ W.ℓ W.n} (hA : W.env[W.Γ] ⊢ A₁ typ) (hy : VarV m y D k)
    (hD : Fill m G W D u) (hr : W.Red A' u) (hb : A'.Below k) : Fill m G (W.push k A' hA) y (.atom k A') := by
  obtain ⟨h1, h2, rfl⟩ := hy
  exact .var h1 (Function.update_self ..) (hr.above (.push hA (fun h => Nat.lt_irrefl _ (hb _ _ h)) .refl)) (h2 ▸ hD.push hA (hb.supp hr.1))

theorem pi_open {w : World B} {k : Nat} {A' D' C' : Tree} {A₁ : Expr w.ζ w.ℓ w.n} (hA : w.env[w.Γ] ⊢ A₁ typ)
    (e : w.tr A' = some A₁) (h : w.IsType (.pi D' C')) (he : w.TyEq A' D') (hC : (k, A') ∉ C'.atoms) :
    (w.push k A' hA).IsType (C'.inst (.atom k A')) := by
  obtain ⟨_, e1, _, h⟩ := h
  obtain ⟨D₁, C₁, e2, rfl, e3⟩ := World.tr_pi e1
  obtain ⟨_, _, hD, hC₁, _⟩ := h.forallE_ty_inv
  exact ⟨C₁, (go_open _ w.val hC).trans e3, _, Defeq.snocConvTy (TypeEq.symm (he _ _ e e2 hA ⟨_, hD⟩)) hC₁⟩

variable {Dt Ct a f : Tree} {E₂ : Nat → Nat} {J D₂ q : Nat} {S S' : Named B → Tree → Prop}

theorem jd_checklam {k : Nat} (hn : n ≤ k) (hat : (Tree.lam A b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hy : VarV m y D k)
    (hW : Ok (B := B) m G (Cl m G Dt E₂ J) D₂) (hp : Owed m G B → PairOk m G B D D₂)
    (hb : Jd m G B (k + 1) (pushN y E) (pushN D τ) I b (HasAll (k + 1) (Cl m G Ct (pushN y E₂) J))) :
    Jd m G B n E τ I (.lam A b) (HasAll n (Cl m G (.pi Dt Ct) E₂ J)) :=
  (jd_bind hn .lam (.inl rfl) hat hA HasSort.typed hD hy hb).imp fun o W s h => by
    obtain ⟨A', b', rfl, ⟨u, hu, ru⟩, s1, s2, b1, b2, h1, h2⟩ := h
    rintro T ⟨ps, us, σ, hJ, hσ, hf, rfl⟩ sT bT iT
    have eT : ((Tree.pi Dt Ct).instL ps us).close σ 0 = .pi ((Dt.instL ps us).close σ 0) ((Ct.instL ps us).close σ 1) := rfl
    rw [eT] at sT bT iT ⊢
    obtain ⟨t1, t2⟩ := sat_parts rfl rfl sT
    obtain ⟨c1, c2⟩ := below_parts rfl bT
    obtain ⟨A₁, l, e, hA₁⟩ := h1.tr
    have iD : W.IsType ((Dt.instL ps us).close σ 0) := by
      obtain ⟨_, e1, _, h⟩ := iT
      obtain ⟨D₁, C₁, e2, rfl, e3⟩ := World.tr_pi e1
      obtain ⟨_, _, hD, _, _⟩ := h.forallE_ty_inv
      exact ⟨_, e2, _, hD⟩
    have gD : W.Good ((Dt.instL ps us).close σ 0) := ⟨t1, iD.imp fun _ h => ⟨_, h.1, h.2.choose_spec⟩⟩
    obtain ⟨u₂, hu₂, ru₂⟩ := hW.2 W _ ⟨ps, us, σ, hJ, hσ, fun i hi => hf i (.inl hi), rfl⟩ gD
    have he : W.TyEq A' ((Dt.instL ps us).close σ 0) := TyEq.of_red s1 t1 ru ru₂
      ((hp o W n _ hu₂ (ru₂.1.sat t1) (c1.supp ru₂.1) (IsType.red iD t1 ru₂)).1 _ hu (ru.1.sat s1) (b1.supp ru.1))
    refine World.HasType.lam_check hA₁ e (b2.mono hn).fresh (c2.mono hn).fresh ?_ iT he
    refine h2 A₁ ⟨_, hA₁⟩ e _ ⟨ps, us, Tree.push (.atom k A') σ, hJ, closed_push (closed_atom _ _) hσ, fun i hi => ?_,
      Tree.inst_close hσ _ _⟩ (W.push_sat ⟨_, hA₁⟩ e s1 t2 (c2.mono hn).fresh) ?_ (pi_open ⟨_, hA₁⟩ e iT he (c2.mono hn).fresh)
    · cases i with
      | zero => exact fill_var _ hy hu ru (b1.mono hn)
      | succ i =>
        exact (hf i (.inr hi)).push _ fun j C hk => Nat.lt_of_lt_of_le (bT j C (.inr (Tree.close_sub (Ct.instL ps us) 1 i
          (by rw [Nat.add_comm]; exact (Tree.reads_instL _ _ _ _).mpr hi) hk))) hn
    · intro j C hk
      rcases Tree.atoms_instAt _ _ 0 hk with h | h | h
      · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (c2 j C h) hn)
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (b1 j C h) hn)

theorem jd_let {v : Tree} (hat : (Tree.letE A v b).atoms = ∅) (hA : Jd m G B n E τ I A (HasSort m G x))
    (hD : Ok (B := B) m G (Cl m G A E I) D) (hv : Jd m G B n E τ I v (HasAll n fun W T => Fill m G W D T))
    (hy : Ok (B := B) m G (Cl m G v E I) y) (hb : Jd m G B n (pushN y E) (pushN D τ) I b Q) :
    Jd m G B n E τ I (.letE A v b) fun W s => ∃ A' v' b', s = .letE A' v' b' ∧ W.IsType A' ∧ W.HasType v' A' ∧
      Q W (b'.inst v') := by
  intro o ps us hi W ρ he hs
  have hB := he.below (ps := ps) (us := us) hat
  have e : ((Tree.letE A v b).instL ps us).close ρ 0 = .letE ((A.instL ps us).close ρ 0) ((v.instL ps us).close ρ 0)
    ((b.instL ps us).close ρ 1) := rfl
  rw [e] at hs hB ⊢
  have s1 : W.Sat ((A.instL ps us).close ρ 0) := ⟨fun c h => hs.1 c (.inl (.inl h)), fun x h => hs.2 x (.inl (.inl h))⟩
  have s2 : W.Sat ((v.instL ps us).close ρ 0) := ⟨fun c h => hs.1 c (.inl (.inr h)), fun x h => hs.2 x (.inl (.inr h))⟩
  have b1 : Tree.Below n ((A.instL ps us).close ρ 0) := fun k C hk => hB k C (.inl (.inl hk))
  have b2 : Tree.Below n ((v.instL ps us).close ρ 0) := fun k C hk => hB k C (.inl (.inr hk))
  have heA := he.mono (M' := A.reads) fun i hi => .inl hi
  have hev := he.mono (M' := v.reads) fun i hi => .inr (.inl hi)
  have p1 := hA o ps us hi W ρ heA s1
  obtain ⟨u, h1, h2⟩ := heA.eval hi hD ⟨s1, HasSort.typed _ _ p1⟩
  have p2 := hv o ps us hi W ρ hev s2 u h1 (h2.1.sat s1) (b1.supp h2.1) (IsType.red p1.isType s1 h2)
  obtain ⟨v₁, T₁, e1, -, h3⟩ := id p2
  obtain ⟨z, h4, h5⟩ := hev.eval hi hy ⟨s2, _, _, e1, h3⟩
  refine ⟨_, _, _, rfl, p1.isType, HasType.expand p2 s1 p1.isType h2, ?_⟩
  have cv : ((v.instL ps us).close ρ 0).Closed := fun j hj =>
    absurd (Tree.reads_close he.closed _ 0 j hj) (Nat.not_lt_zero _)
  have hp := he.bind (M' := b.reads) (fun i hi => .inr (.inr hi)) cv
    ⟨b2, s2, ⟨z, h4, h5⟩, u, h1, p2, h2.1.sat s1, b1.supp h2.1⟩
  rw [Tree.inst_close he.closed]
  refine hb o ps us hi _ _ hp ?_
  rw [← Tree.inst_close he.closed]
  exact (zeta_red _ _ _).1.sat hs

theorem _root_.Soulgem.World.SameTy.letE {w : World B} {A' v' b' f : Tree} (h1 : w.IsType A') (h2 : w.HasType v' A')
    (h : w.SameTy (b'.inst v') f) : w.SameTy (.letE A' v' b') f := by
  obtain ⟨A₁, e1, _, hA⟩ := h1
  obtain ⟨v₁, A₂, e3, e4, hv⟩ := h2
  rw [e1] at e4; cases e4
  obtain ⟨e, f', R, e5, e6, he, hf⟩ := h
  obtain ⟨b₁, e7, rfl⟩ := World.tr_inst e3 e5
  obtain ⟨_, hR⟩ := he.regular
  simp only [World.tr] at e1 e3
  exact ⟨.letE A₁ v₁ b₁, f', R, by simp [World.tr, go, e1, e3, e7], e6, (Defeq.zeta hA hv hR he).left, hf⟩

theorem HasTy.letE {A' v' b' : Tree} (h1 : W.IsType A') (h2 : W.HasType v' A') (h : HasTy m G n r W (b'.inst v')) :
    HasTy m G n r W (.letE A' v' b') := by
  rcases h with ⟨T, h3, h4, h5, h6⟩ | ⟨h3, f, h4, h5, h6, h7⟩
  · exact .inl ⟨T, h3, h4, h5, .letE h1 h2 h6⟩
  · exact .inr ⟨h3, f, h4, h5, h6, .letE h1 h2 h7⟩

theorem HasAll.letE {A' v' b' : Tree} (h1 : W.IsType A') (h2 : W.HasType v' A') (h : HasAll n S W (b'.inst v')) :
    HasAll n S W (.letE A' v' b') := fun T a b c d => .letE h1 h2 (h T a b c d)

end Soulgem.R
