module

public import Soulgem.Checker.Equality.Same
public import Soulgem.Checker.Evaluate.State

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

def _root_.Soulgem.World.SameTy (w : World B) (a b : Tree) : Prop := ∃ T, w.Has (w.tm a) T ∧ w.Has (w.tm b) T

section
variable (m : Mem) (G : Ghost)

/-- Kind 11 stands for the type of the lambda it holds; that type need not be a tree. -/
def HasTy (n r : Nat) (W : Named B) (s : Tree) : Prop :=
  (∃ T, Fill m G W r T ∧ W.Sat T ∧ T.Below n ∧ W.HasType s T) ∨
    kind m r = 11 ∧ ∃ f, Fill m G W (rd m .va r) f ∧ W.Sat f ∧ f.Below n ∧ W.SameTy s f

def PairOk (B : Judge Φ) (a b : Nat) : Prop := ∀ (W : Named B) n T', Fill m G W b T' → W.Sat T' → T'.Below n → W.IsType T' →
  (∀ T, Fill m G W a T → W.Sat T → T.Below n → W.TyEq T T') ∧
    (kind m a = 11 → ∀ f, Fill m G W (rd m .va a) f → W.Sat f → f.Below n → W.IsElem f → W.HasType f T')

def Owed (B : Judge Φ) : Prop := ∀ j < rd m .gl 8, Is m (rd m .oa j) → Is m (rd m .ob j) →
  PairOk m G B (rd m .oa j) (rd m .ob j)

structure EntryOk (W : Named B) (n e t : Nat) (a : Tree) : Prop where
  below : a.Below n
  sat : W.Sat a
  val : ∃ u, Fill m G W e u ∧ W.Red a u
  ty : ∃ T, Fill m G W t T ∧ W.HasType a T ∧ W.Sat T ∧ T.Below n

structure EnvOk (W : Named B) (n : Nat) (E τ : Nat → Nat) (M : Nat → Prop) (ρ : Nat → Tree) : Prop where
  closed : ∀ i, (ρ i).Closed
  entry : ∀ i, M i → EntryOk m G W n (E i) (τ i) (ρ i)

def Jd (B : Judge Φ) (n : Nat) (E τ : Nat → Nat) (I : Nat) (tt : Tree) (P : Named B → Tree → Prop) : Prop :=
  Owed m G B → ∀ ps us, G.inst I = some (ps, us) → ∀ W ρ, EnvOk m G W n E τ tt.reads ρ → W.Fits (tt.instL ps us) →
    W.Sat ((tt.instL ps us).close ρ 0) → P W ((tt.instL ps us).close ρ 0)

def SortV (r : Nat) (l : RawLevel) : Prop :=
  kind m r = 1 ∧ G.leaf 1 (rd m .va r) (rd m .vb r) = some (.sort l)

def HasSort (r : Nat) (W : Named B) (s : Tree) : Prop := ∃ l, SortV m G r l ∧ W.HasType s (.sort l)

def HasAll (n : Nat) (S : Named B → Tree → Prop) (W : Named B) (s : Tree) : Prop :=
  ∀ T, S W T → W.Sat T → T.Below n → W.IsType T → W.HasType s T

end

variable {m : Mem} {G : Ghost} {W : Named B} {n I r v : Nat} {E τ : Nat → Nat} {tt : Tree}
  {P Q : Named B → Tree → Prop}

theorem Jd.imp (h : Jd m G B n E τ I tt P) (h' : Owed m G B → ∀ W s, P W s → Q W s) : Jd m G B n E τ I tt Q :=
  fun o ps us hi W ρ he ft hs => h' o W _ (h o ps us hi W ρ he ft hs)

theorem EnvOk.mono {M M' : Nat → Prop} {ρ} (h : EnvOk m G W n E τ M ρ) (h' : ∀ i, M' i → M i) :
    EnvOk m G W n E τ M' ρ := ⟨h.closed, fun i hi => h.entry i (h' i hi)⟩

theorem Tree.below_close {t : Tree} {ρ : Nat → Tree} {n : Nat} (ht : t.atoms = ∅)
    (h : ∀ i, t.reads i → (ρ i).Below n) : (t.close ρ 0).Below n := fun k A hk => by
  rcases (Tree.atoms_close_iff t 0 _).mp hk with h' | ⟨j, h1, h2⟩
  · simp [ht] at h'
  · exact h j (by simpa using h1) k A h2

theorem EnvOk.below {ρ ps us} (h : EnvOk m G W n E τ tt.reads ρ) (ht : tt.atoms = ∅) :
    ((tt.instL ps us).close ρ 0).Below n :=
  Tree.below_close (Tree.atoms_instL _ _ _ ht) fun i hi =>
    (h.entry i ((Tree.reads_instL _ _ _ i).mp hi)).below

theorem EnvOk.eval {ρ ps us} (h : EnvOk m G W n E τ tt.reads ρ) (hi : G.inst I = some (ps, us))
    (hv : Ok (B := B) m G (Cl m G tt E I) v) (hg : W.Good ((tt.instL ps us).close ρ 0)) :
    ∃ u, Fill m G W v u ∧ W.Red ((tt.instL ps us).close ρ 0) u := by
  classical
  have : Nonempty Tree := ⟨.sort .zero⟩
  obtain ⟨u, hu⟩ := Classical.exists_fun fun i (hi : tt.reads i) => (h.entry i hi).val
  let σ : Nat → Tree := fun i => if tt.reads i then u i else .sort .zero
  have hσ : ∀ i, (σ i).Closed := fun i => by
    simp only [σ]; split
    · next h' => exact (hu i h').1.closed
    · exact fun _ h => h
  have hr : W.Red ((tt.instL ps us).close ρ 0) ((tt.instL ps us).close σ 0) := by
    refine red_close _ h.closed hσ fun i hi => ?_
    have h' := (Tree.reads_instL _ _ _ i).mp hi
    simp only [σ, ite_eq_left h']; exact (hu i h').2
  obtain ⟨x, h1, h2⟩ := hv.2 W _ ⟨ps, us, σ, hi, hσ, fun i hi => by
    simp only [σ, ite_eq_left hi]; exact (hu i hi).1, rfl⟩ (hr.good hg)
  exact ⟨x, h1, hr.trans h2⟩

theorem HasSort.isType {s : Tree} (h : HasSort m G r W s) : W.IsType s := have ⟨_, _, h⟩ := h; ty_sort h

theorem EntryOk.push {k e t : Nat} {a A : Tree} (hA : W.IsType A) (h : EntryOk m G W n e t a) (hn : n ≤ k) :
    EntryOk m G (W.push k A hA) n e t a := by
  obtain ⟨u, h1, h2⟩ := h.val
  obtain ⟨T, h3, h4, h5, h6⟩ := h.ty
  have hb := h.below.mono hn
  have hT := h6.mono hn
  exact ⟨h.below, World.push_sat_below hA hb h.sat, ⟨u, h1.push hA (hb.supp h2.1), h2.above (.push hA hb.fresh .refl)⟩, T, h3.push hA hT,
    World.push_has hA hb.fresh hT.fresh h4, World.push_sat_below hA hT h5, h6⟩

theorem EntryOk.mono {k e t a} (h : EntryOk m G W n e t a) (hn : n ≤ k) : EntryOk m G W k e t a := by
  obtain ⟨h1, h2, h3, T, h4, h5, h6, h7⟩ := h
  exact ⟨h1.mono hn, h2, h3, T, h4, h5, h6, h7.mono hn⟩

theorem EnvOk.push {k : Nat} (hn : n ≤ k) {M M' : Nat → Prop} {ρ y D A u} (hA : W.IsType A)
    (h : EnvOk m G W n E τ M ρ) (hM : ∀ i, M' (i + 1) → M i) (hs : W.Sat A)
    (hb : A.Below n) (hc : A.Closed) (hD : Fill m G W D u) (hr : W.Red A u) (hy : kind m y = 5) (ha : rd m .va y = D)
    (hk : rd m .vb y = k) :
    EnvOk m G (W.push k A hA) (k + 1) (pushN y E) (pushN D τ) M' (Tree.push (.atom k A) ρ) where
  closed := closed_push (closed_atom _ _) h.closed
  entry i hi := by
    cases i with
    | zero =>
      have hb := hb.mono hn
      obtain ⟨h1, h2⟩ := World.push_atom (k := k) hA hs
      have hu := hb.supp hr.1
      have hs' := World.push_sat_below (A := A) hA hb hs
      have f := hD.push (A := A) hA hu
      have hr' : (W.push k A hA).Red A u := hr.above (.push hA (fun h => Nat.lt_irrefl _ (hb _ _ h)) .refl)
      refine ⟨?_, h1, ⟨_, ?_, .refl _⟩, u, f, World.HasType.red h2 hs' hr', hr.1.sat hs', hu.mono (Nat.le_succ _)⟩
      · rintro j C (h | h)
        · cases h; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hb j C h)
      · have := Fill.var (m := m) (G := G) (w := W.push k A hA) (v := y) (A := A) (u := u) hy
          (by rw [hk]; exact if_pos rfl) hr' (ha ▸ f)
        rwa [hk] at this
    | succ i => exact ((h.entry i (hM i hi)).push hA hn).mono (Nat.le_succ_of_le hn)

theorem EnvOk.bind {M M' : Nat → Prop} {ρ y D a} (h : EnvOk m G W n E τ M ρ) (hM : ∀ i, M' (i + 1) → M i)
    (hc : a.Closed) (h0 : EntryOk m G W n y D a) :
    EnvOk m G W n (pushN y E) (pushN D τ) M' (Tree.push a ρ) where
  closed := closed_push hc h.closed
  entry i hi := by
    cases i with
    | zero => exact h0
    | succ i => exact h.entry i (hM i hi)

theorem Fill.kind_ne {t} (h : Fill m G W v t) : kind m v ≠ 11 := by cases h <;> omega

theorem HasTy.fill {s} (h : HasTy m G n r W s) (hk : kind m r ≠ 11) : ∃ T, Fill m G W r T ∧ W.Sat T ∧ T.Below n ∧ W.HasType s T :=
  h.resolve_right fun h => hk h.1

theorem _root_.Soulgem.World.SameTy.trans {w : World B} {a b c : Tree} (h : w.SameTy a b) (h' : w.SameTy b c) : w.SameTy a c :=
  have ⟨_, h1, h2⟩ := h; have ⟨T, h3, h4⟩ := h'; ⟨T, conv h1 (uniq h2 h3), h4⟩

theorem _root_.Soulgem.World.SameTy.hasType {w : World B} {a b T : Tree} (h : w.SameTy a b) (h' : w.HasType b T) : w.HasType a T :=
  have ⟨_, h1, h2⟩ := h; conv h1 (uniq h2 h')

theorem _root_.Soulgem.World.SameTy.refl {w : World B} {a : Tree} (h : w.IsElem a) : w.SameTy a a := have ⟨T, h⟩ := h; ⟨T, h, h⟩

theorem _root_.Soulgem.World.SameTy.of_red {w : World B} {a b : Tree} (h : w.GoodE a) (hr : w.Red a b) : w.SameTy a b := (hr.eq h.good).has h.2

theorem HasTy.same {s s' : Tree} (h : HasTy m G n r W s') (h' : W.SameTy s s') : HasTy m G n r W s :=
  h.imp (fun ⟨T, h1, h2, h3, h4⟩ => ⟨T, h1, h2, h3, h'.hasType h4⟩)
    fun ⟨h1, f, h2, h3, h4, h5⟩ => ⟨h1, f, h2, h3, h4, h'.trans h5⟩

theorem HasTy.typed {s : Tree} (h : HasTy m G n r W s) : W.IsElem s :=
  h.elim (fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩) fun ⟨_, _, _, _, _, _, h, _⟩ => ⟨_, h⟩

theorem pair_refl (a : Nat) : PairOk m G B a a := fun _ _ _ h2 h3 _ _ =>
  ⟨fun _ h1 s1 _ => h1.tyEq h2 s1 h3, fun h => absurd h h2.kind_ne⟩

theorem TyEq.of_red {w : World B} {A D A₁ D₁ : Tree} (hA : w.Sat A) (hD : w.Sat D) (h1 : w.Red A A₁) (h2 : w.Red D D₁)
    (h : w.TyEq A₁ D₁) : w.TyEq A D := fun tA tD =>
  trans (h1.eq (tA.good hA)) (trans (h (tA.red hA h1) (tD.red hD h2)) (symm (h2.eq (tD.good hD))))

theorem HasType.expand {w : World B} {s T T₁ : Tree} (h : w.HasType s T₁) (hs : w.Sat T) (hT : w.IsType T)
    (hr : w.Red T T₁) : w.HasType s T := conv h (symm (hr.eq (hT.good hs)))

theorem HasAll.red {S S' : Named B → Tree → Prop} {s} (h : HasAll n S' W s)
    (h' : ∀ T, S W T → W.Good T → ∃ T', S' W T' ∧ W.Red T T') : HasAll n S W s := fun T h1 h2 h3 h4 =>
  have ⟨T', h5, h6⟩ := h' T h1 (h4.good h2)
  HasType.expand (h T' h5 (h6.1.sat h2) (h3.supp h6.1) (h4.red h2 h6)) h2 h4 h6

theorem HasTy.check {a b : Nat} {s} (h : HasTy m G n a W s) (hp : PairOk m G B a b) :
    HasAll n (fun W T => Fill m G W b T) W s := fun T' h1 h2 h3 h4 => by
  obtain ⟨p, q⟩ := hp W n T' h1 h2 h3 h4
  rcases h with ⟨T, h5, h6, h7, h8⟩ | ⟨h5, f, h6, h7, h8, h9⟩
  · exact World.HasType.conv h8 h4 (p T h5 h6 h7)
  · exact h9.hasType (q h5 f h6 h7 h8 ⟨_, h9.choose_spec.2⟩)

end Soulgem.R
