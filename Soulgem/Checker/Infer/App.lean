module

public import Soulgem.Checker.Infer.Forms

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m : Mem} {G : Ghost} {W : Named B} {n I x y r v J q : Nat}
  {E τ E₂ : Nat → Nat} {tt a Dt Ct ss : Tree} {P : Named B → Tree → Prop}

def Std (n q : Nat) (W : Named B) (f S : Tree) : Prop :=
  W.Sat S ∧ S.Below n ∧ if q = 2 then W.HasType f S else W.SameTy f S

theorem _root_.Soulgem.World.SameTy.app_lam {w : World B} {f D C a : Tree} (h : w.SameTy f (.lam D C)) (ha : w.HasType a D) :
    w.SameTy (.app f a) (C.inst a) := by
  obtain ⟨T, h1, h2⟩ := h
  have hD : w.IsType D := lam_dom (.inl ⟨_, h2⟩)
  obtain ⟨k, -, fr⟩ := Tree.exists_fresh D D C
  obtain ⟨Y, hY⟩ := lam_body hD (.inl ⟨_, h2⟩) hD.refl fr
  have h3 := lam hD hD.refl fr hY
  obtain ⟨U, h4, -⟩ := app_type Y ha
  have h5 := h4 _ h3
  exact ⟨U, h4 f (conv h1 (uniq h2 h3)), term (beta (.inl ⟨_, h5⟩)) h5⟩

def FnAt (m : Mem) (G : Ghost) (n : Nat) (ss : Tree) (E₂ : Nat → Nat) (J q : Nat) (W : Named B) (f : Tree) : Prop :=
  ∃ S, Cl m G ss E₂ J W S ∧ Std n q W f S

def ArgProof (B : Judge Φ) (tt a : Tree) : Prop := ∀ ps us (w : World B) (ρ : Nat → Tree),
  w.Good (((Tree.app tt a).instL ps us).close ρ 0) → w.IsProof ((a.instL ps us).close ρ 0)

theorem Std.typed {f S : Tree} (h : Std n q W f S) : W.IsElem f := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · exact ⟨_, h⟩
  · exact ⟨_, h.choose_spec.1⟩

def ArgVal (m : Mem) (G : Ghost) (B : Judge Φ) (tt a Ct : Tree) (E : Nat → Nat) (I y : Nat) : Prop :=
  Ct.reads 0 → Ok (B := B) m G (Cl m G a E I) y ∨ kind m y = 12 ∧ ArgProof B tt a

theorem step_mode (hq : q = 2 ∨ q = 1) {f a' u : Tree} {ps us} {σ : Nat → Tree} (hσ : ∀ i, (σ i).Closed)
    (hu : u.Closed) (ha : a'.Closed) (hr : W.Red a' u) (sa : W.Sat a') (ba : a'.Below n)
    (h : Std n q W f (((if q = 2 then Tree.pi Dt Ct else .lam Dt Ct).instL ps us).close σ 0))
    (h2 : ∀ D', D' = (Dt.instL ps us).close σ 0 → W.Sat D' → D'.Below n → W.IsType D' → W.HasType a' D') :
    Std n q W (.app f a') ((Ct.instL ps us).close (Tree.push u σ) 0) := by
  have red : W.Red (((Ct.instL ps us).close σ 1).inst a') ((Ct.instL ps us).close (Tree.push u σ) 0) := by
    rw [Tree.inst_close hσ]
    refine red_close _ (closed_push ha hσ) (closed_push hu hσ) fun j _ => ?_
    cases j with
    | zero => exact hr
    | succ j => exact .refl _
  have key : ∀ {D' C' : Tree}, W.Sat D' → W.Sat C' → D'.Below n → C'.Below n →
      W.Sat (C'.inst a') ∧ (C'.inst a').Below n := fun _ s2 _ c2 =>
    ⟨⟨fun c hc => (Tree.consts_instAt Φ _ _ 0 hc).elim (s2.1 c) (sa.1 c),
      fun x hx => (Tree.atoms_instAt _ _ 0 hx).elim (s2.2 x) (sa.2 x)⟩,
      fun k C hk => (Tree.atoms_instAt _ _ 0 hk).elim (c2 k C) (ba k C)⟩
  rcases hq with rfl | rfl
  · simp only [Std, ite_true] at h ⊢
    obtain ⟨hs, hb, h⟩ := h
    obtain ⟨t1, t2⟩ := sat_parts (A := (Dt.instL ps us).close σ 0) (b := (Ct.instL ps us).close σ 1) rfl rfl hs
    obtain ⟨c1, c2⟩ := below_parts (A := (Dt.instL ps us).close σ 0) (b := (Ct.instL ps us).close σ 1) rfl hb
    obtain ⟨k1, k2⟩ := key t1 t2 c1 c2
    have := World.HasType.app h (h2 _ rfl t1 c1 (pi_dom (ty_typed (regular h))))
    exact ⟨red.1.sat k1, k2.supp red.1, World.HasType.red this k1 red⟩
  · simp only [Std, show (1 : Nat) ≠ 2 by decide, ite_false] at h ⊢
    obtain ⟨hs, hb, h⟩ := h
    obtain ⟨t1, t2⟩ := sat_parts (A := (Dt.instL ps us).close σ 0) (b := (Ct.instL ps us).close σ 1) rfl rfl hs
    obtain ⟨c1, c2⟩ := below_parts (A := (Dt.instL ps us).close σ 0) (b := (Ct.instL ps us).close σ 1) rfl hb
    obtain ⟨k1, k2⟩ := key t1 t2 c1 c2
    have h3 := World.SameTy.app_lam h (h2 _ rfl t1 c1 (lam_dom (.inl ⟨_, h.choose_spec.2⟩)))
    exact ⟨red.1.sat k1, k2.supp red.1, h3.trans (.of_red ⟨k1, _, h3.choose_spec.2⟩ red)⟩

theorem jd_app (hat : (Tree.app tt a).atoms = ∅) (hq : q = 2 ∨ q = 1)
    (hf : Jd m G B n E τ I tt (FnAt m G n (if q = 2 then .pi Dt Ct else .lam Dt Ct) E₂ J q))
    (ha : Jd m G B n E τ I a (HasAll n (Cl m G Dt E₂ J))) (hy : ArgVal m G B tt a Ct E I y) :
    Jd m G B n E τ I (.app tt a) (FnAt m G n Ct (pushN y E₂) J q) := by
  intro o ps us hi W ρ he ft hs
  have hB := he.below (ps := ps) (us := us) hat
  change W.Sat (.app ((tt.instL ps us).close ρ 0) ((a.instL ps us).close ρ 0)) at hs
  obtain ⟨s1, s2⟩ := sat_parts rfl rfl hs
  obtain ⟨b1, b2⟩ := below_parts (A := (tt.instL ps us).close ρ 0) (b := (a.instL ps us).close ρ 0) rfl hB
  have hea := he.mono (M' := a.reads) fun i hi => .inr hi
  obtain ⟨S, ⟨ps₂, us₂, σ, hJ, hσ, hfl, rfl⟩, h⟩ := hf o ps us hi W ρ (he.mono fun i hi => .inl hi) ft.1 s1
  have p := ha o ps us hi W ρ hea ft.2 s2
  have ca : ((a.instL ps us).close ρ 0).Closed := fun j hj =>
    absurd (Tree.reads_close he.closed _ 0 j hj) (Nat.not_lt_zero _)
  have hrd : ∀ i, (if q = 2 then Tree.pi Dt Ct else .lam Dt Ct).reads i ↔ Dt.reads i ∨ Ct.reads (i + 1) := by
    intro i; split <;> exact .rfl
  have chk : ∀ D', D' = (Dt.instL ps₂ us₂).close σ 0 → W.Sat D' → D'.Below n → W.IsType D' →
      W.HasType ((a.instL ps us).close ρ 0) D' := fun D' e => p D' ⟨ps₂, us₂, σ, hJ, hσ, fun i hi =>
    hfl i ((hrd i).mpr (.inl hi)), e⟩
  have t0 := step_mode hq hσ ca ca (.refl _) s2 b2 h chk
  have good : W.Good (.app ((tt.instL ps us).close ρ 0) ((a.instL ps us).close ρ 0)) := ⟨hs, .inl t0.typed⟩
  obtain ⟨u, cu, hu, ru⟩ : ∃ u : Tree, u.Closed ∧ (Ct.reads 0 → Fill m G W y u) ∧ W.Red ((a.instL ps us).close ρ 0) u := by
    by_cases h0 : Ct.reads 0
    · rcases hy h0 with h1 | ⟨h1, h2⟩
      · obtain ⟨u, h3, h4⟩ := hea.eval hi h1 good.app.2
        exact ⟨u, h3.closed, fun _ => h3, h4⟩
      · exact ⟨_, ca, fun _ => .blank h1 (h2 ps us W.toWorld ρ good) ca, .refl _⟩
    · exact ⟨_, ca, fun h => absurd h h0, .refl _⟩
  refine ⟨_, ⟨ps₂, us₂, Tree.push u σ, hJ, closed_push cu hσ, fun i hi => ?_, rfl⟩, step_mode hq hσ cu ca ru s2 b2 h chk⟩
  cases i with
  | zero => exact hu hi
  | succ i => exact hfl i ((hrd i).mpr (.inr hi))

def TypeOfOk (m : Mem) (G : Ghost) (B : Judge Φ) (v r : Nat) : Prop := ∀ (W : Named B) n u, Fill m G W v u → W.GoodE u →
  u.Below n → HasTy m G n r W u

end Soulgem.R
