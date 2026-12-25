module

public import Soulgem.Checker.Equality.Same
public import Soulgem.Checker.Equality.World

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ}

section
variable (m : Mem) (G : Ghost)

/-- `x` is a term that value `v` stands for: a tree of it, or for kind 11 the type of its lambda. -/
def Den (W : Named B) (v : Nat) (x : Expr W.ζ W.ℓ W.n) : Prop :=
  (∃ t, Fill m G W v t ∧ W.Sat t ∧ W.tr t = some x) ∨
    kind m v = 11 ∧ ∃ s s', Fill m G W (rd m .va v) s ∧ W.Sat s ∧ W.tr s = some s' ∧ W.env[W.Γ] ⊢ s' : x

def EqV (B : Blocks Φ) (a b : Nat) : Prop := ∀ (W : Named B) x y A C, Den m G W a x → Den m G W b y →
  W.env[W.Γ] ⊢ x : A → W.env[W.Γ] ⊢ y : C → W.SameE x y

def RedV (B : Blocks Φ) (v r : Nat) : Prop := (kind m v = 11 → r = v) ∧ ∀ (W : Named B) t, Fill m G W v t → W.Good t →
  ∃ u, Fill m G W r u ∧ W.Red t u

def TyV (B : Blocks Φ) (v r : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.Good t →
  ∃ T, Den m G W r T ∧ ∃ t', W.tr t = some t' ∧ W.env[W.Γ] ⊢ t' : T

def ProofV (B : Blocks Φ) (v : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.Good t → W.IsProof t

def IsVar (y D k : Nat) : Prop := kind m y = 5 ∧ rd m .va y = D ∧ rd m .vb y = k

def binder (q : Nat) (A b : Tree) : Tree := if q = 1 then .lam A b else .pi A b

def BindV (B : Blocks Φ) (q v : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → ∃ A b, t = binder q A b

def DomV (B : Blocks Φ) (v D : Nat) : Prop := ∀ (W : Named B) q A b, Fill m G W v (binder q A b) → W.Good A →
  ∃ u, Fill m G W D u ∧ W.Red A u

def BodV (B : Blocks Φ) (v y C : Nat) : Prop := ∀ (W : Named B) q A b a, Fill m G W v (binder q A b) →
  Fill m G W y a → W.Good (b.inst a) → ∃ u, Fill m G W C u ∧ W.Red (b.inst a) u

def FunV (B : Blocks Φ) (v D : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.Good t →
  ∃ A u t' A' C, W.Sat A ∧ A.Closed ∧ W.Red A u ∧ Fill m G W D u ∧ W.tr t = some t' ∧ W.tr A = some A' ∧
    W.env[W.Γ] ⊢ t' : .forallE A' C

def AppV (B : Blocks Φ) (v y C : Nat) : Prop := ∀ (W : Named B) t u, Fill m G W v t → Fill m G W y u →
  W.Good (.app t u) → ∃ r, Fill m G W C r ∧ W.Red (.app t u) r

end

variable {m : Mem} {G : Ghost} {W W' : Named B} {a b r v y D E C C' k q : Nat} {t s u : Tree}

theorem Fill.ne11 (h : Fill m G W v t) : kind m v ≠ 11 := by cases h <;> omega

theorem Fill.change (V : Vals m G) (hn : ∀ n < k, W'.nm n = W.nm n) {S : Set (Nat × Tree)}
    (hp : ∀ u, u.atoms ⊆ S → W.IsProof u → W'.IsProof u)
    (hr : ∀ a u, a.atoms ⊆ S → W.Red a u → W'.Red a u) (h : Fill m G W v t) :
    Is m v → bnd m v ≤ k → t.atoms ⊆ S → Fill m G W' v t := by
  induction h with
  | blank h1 h2 h3 => exact fun _ _ hs => .blank h1 (hp _ hs h2) h3
  | leaf h1 h2 h3 h4 => exact fun _ _ _ => .leaf h1 h2 h3 h4
  | @var v C u h1 h2 h3 _ ih =>
    intro iv hb hs
    cases (V v iv).shape with
    | var _ h5 h6 h7 =>
      exact .var h1 ((hn _ (Nat.lt_of_lt_of_le h7 hb)).trans h2) (hr _ _ (fun _ hx => hs (.inr hx)) h3)
        (ih h5 (Nat.le_trans h6 hb) fun x hx => hs (.inr (h3.1.atoms hx)))
    | _ => omega
  | @clo v t ps us ρ h1 h2 h3 h4 _ ih =>
    intro iv hb hs
    refine .clo ρ h1 h2 h3 h4 fun i hi => ?_
    obtain ⟨h5, h6⟩ := (V v iv).args _ ((V v iv).cap h1 h2 hi)
    exact ih i hi h5 (Nat.le_trans h6 hb) fun x hx =>
      hs (Tree.close_sub (t.instL ps us) 0 i (by simpa [Tree.reads_instL] using hi) hx)
  | @capp v c us as h1 h2 h3 _ ih =>
    intro iv hb hs
    refine .capp as h1 h2 h3 fun j hj => ?_
    obtain ⟨h5, h6⟩ := (V v iv).args j (h3 ▸ hj)
    exact ih j hj h5 (Nat.le_trans h6 hb) fun x hx =>
      hs (Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hx⟩))
  | @happ v h as h1 _ h3 _ ih1 ih2 =>
    intro iv hb hs
    refine .happ as h1 ?_ h3 fun j hj => ?_
    · cases (V v iv).shape with
      | happ _ h5 h6 => exact ih1 h5 (Nat.le_trans h6 hb) fun x hx => hs (Tree.mem_apps _ _ (.inl hx))
      | _ => omega
    · obtain ⟨h5, h6⟩ := (V v iv).args j (h3 ▸ hj)
      exact ih2 j hj h5 (Nat.le_trans h6 hb) fun x hx =>
        hs (Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hx⟩))
  | @proj v _ _ h1 h2 _ ih =>
    intro iv hb hs
    cases (V v iv).shape with
    | proj _ _ h5 h6 => exact .proj h1 h2 (ih h5 (Nat.le_trans h6 hb) hs)
    | _ => omega

theorem isProof_push {A : Tree} {A' : Expr W.ζ W.ℓ W.n} (hA : W.env[W.Γ] ⊢ A' typ) (f : (k, A) ∉ t.atoms)
    (h : W.IsProof t) : (W.toWorld.push k A hA).IsProof t := by
  obtain ⟨t', P, e, hP, hp⟩ := h
  exact ⟨t'.wk, P.wk, by rw [World.push_tr _ hA f, e]; rfl, hP.wk A', hp.wk A'⟩

def Named.above (W : Named B) (w : World B) : Named B := { w with nm := W.nm }

theorem Fill.lift (V : Vals m G) {A : Tree} {A' : Expr W.ζ W.ℓ W.n} (hA : W.env[W.Γ] ⊢ A' typ)
    (f : (k, A) ∉ t.atoms) (h : Fill m G W v t) (iv : Is m v) :
    Fill m G (W.above (W.toWorld.push k A hA)) v t :=
  h.change (W := W) (W' := W.above (W.toWorld.push k A hA)) V (k := bnd m v) (S := t.atoms) (fun _ _ => rfl)
    (fun _ hs h' => isProof_push (W := W) hA (fun h' => f (hs h')) h')
    (fun _ _ hs h' => h'.above (.push (w := W.toWorld) hA (fun h' => f (hs h')) .refl)) iv (Nat.le_refl _) subset_rfl

theorem open_var (V : Vals m G) (hy : IsVar m y D k) (iD : Is m D) (bD : bnd m D ≤ k) {A : Tree}
    (sA : W.Sat A) (tA : W.IsType A) (cA : A.Closed) (hr : W.Red A u) (hu : Fill m G W D u) (ts : List Tree) :
    ∃ (P : Tree) (P' : Expr W.ζ W.ℓ W.n) (hP : W.env[W.Γ] ⊢ P' typ), W.tr P = some P' ∧ W.Sat P ∧ W.TyEq P A ∧
      (∀ t ∈ ts, (k, P) ∉ t.atoms) ∧ Fill m G (W.push k P hP) y (.atom k P) ∧
      ∀ v t, t ∈ ts → Is m v → bnd m v ≤ k → Fill m G W v t → Fill m G (W.push k P hP) v t := by
  obtain ⟨n, hn⟩ := Tree.exists_pad k A (u :: ts)
  obtain ⟨P', e, hP⟩ := World.pad_type cA tA n
  have hrP := ((red_pad (B := B) cA n).at W.toWorld).trans hr
  have old : ∀ v t, (k, A.pad n) ∉ t.atoms → Is m v → bnd m v ≤ k → Fill m G W v t →
      Fill m G (W.push k (A.pad n) hP) v t := fun v t f iv bv h =>
    h.change (W' := W.push k (A.pad n) hP) V (k := k) (S := t.atoms)
      (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _)
      (fun _ hs h => isProof_push hP (fun h' => f (hs h')) h)
      (fun _ _ hs h' => h'.above (.push hP (fun h' => f (hs h')) .refl)) iv bv subset_rfl
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨A.pad n, P', hP, e, sA.pad n, ?_, fun t ht => hn t (.tail _ ht), ?_, fun v t ht => old v t (hn t (.tail _ ht))⟩
  · intro x z e1 e2 ⟨l, hx⟩ _
    obtain ⟨z', e3, h⟩ := (red_pad (B := B) cA n).2 W.toWorld (sA.pad n) x _ e1 hx
    rw [e2] at e3; cases e3
    exact .ofDefEq h
  · have := Fill.var (m := m) (G := G) (w := W.push k (A.pad n) hP) (v := y) (A := A.pad n) (u := u) h1
      (by rw [h3]; exact Function.update_self ..)
      (hrP.above (.push hP (Tree.not_mem_own _ _) .refl))
      (h2 ▸ old D u (hn u (.head _)) iD bD hu)
    rwa [h3] at this

theorem Den.fill {x : Expr W.ζ W.ℓ W.n} (h : Den m G W v x) (hk : kind m v ≠ 11) :
    ∃ t, Fill m G W v t ∧ W.Sat t ∧ W.tr t = some x := h.resolve_right fun h => hk h.1

theorem EqV.symm (h : EqV m G B a b) : EqV m G B b a := fun W x y A C h1 h2 g1 g2 => (h W y x C A h2 h1 g2 g1).symm

theorem EqV.fill (h : EqV m G B a b) (h1 : Fill m G W a t) (h2 : Fill m G W b s) (g1 : W.Good t) (g2 : W.Good s) :
    W.Same t s := by
  obtain ⟨s1, x, A, e1, t1⟩ := g1
  obtain ⟨s2, y, C, e2, t2⟩ := g2
  exact (World.sameE_iff e1 e2).mp (h W x y A C (.inl ⟨t, h1, s1, e1⟩) (.inl ⟨s, h2, s2, e2⟩) t1 t2)

theorem EqV.of_fill (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (h : ∀ (W : Named B) t s, Fill m G W a t → Fill m G W b s →
    W.Good t → W.Good s → W.Same t s) : EqV m G B a b := fun W x y A C h1 h2 t1 t2 => by
  obtain ⟨t, f1, s1, e1⟩ := h1.fill ka
  obtain ⟨s, f2, s2, e2⟩ := h2.fill kb
  exact (World.sameE_iff e1 e2).mpr (h W t s f1 f2 ⟨s1, x, A, e1, t1⟩ ⟨s2, y, C, e2, t2⟩)

theorem TyV.fill (h : TyV m G B v r) (hk : kind m r ≠ 11) (f : Fill m G W v t) (g : W.Good t) :
    ∃ T, Fill m G W r T ∧ W.Sat T ∧ W.HasType t T := by
  obtain ⟨T', d, t', e, x⟩ := h W t f g
  obtain ⟨T, f', s', e'⟩ := d.fill hk
  exact ⟨T, f', s', t', T', e, e', x⟩

theorem Fill.same (h1 : Fill m G W v t) (h2 : Fill m G W v s) (g1 : W.Good t) (g2 : W.Good s) : W.Same t s := by
  obtain ⟨n, h3⟩ := t.atoms_bound
  obtain ⟨k, h4⟩ := s.atoms_bound
  exact (h1.entry h2 (N := n + k) (fun j A h => Nat.lt_of_lt_of_le (h3 j A h) (Nat.le_add_right _ _))
    fun j A h => Nat.lt_of_lt_of_le (h4 j A h) (Nat.le_add_left _ _)).2.2 _ .refl g1.1 g2.1 g1.2 g2.2

theorem EqV.refl (h : kind m a ≠ 11) : EqV m G B a a := .of_fill h h fun _ _ _ h1 h2 => h1.same h2

theorem RedV.refl (a : Nat) : RedV m G B a a := ⟨fun _ => rfl, fun _ t h _ => ⟨t, h, .refl t⟩⟩

theorem RedV.of_ok (hk : kind m v ≠ 11) (h : Ok m G (fun (W : Named B) t => Fill m G W v t) r) : RedV m G B v r :=
  ⟨fun h => absurd h hk, h.2⟩

theorem EqV.red (h : EqV m G B r b) (hr : RedV m G B a r) : EqV m G B a b := fun W x y A C h1 h2 t1 t2 => by
  rcases id h1 with ⟨t, f1, s1, e1⟩ | ⟨ka, -⟩
  · obtain ⟨u, h3, h4⟩ := hr.2 W t f1 ⟨s1, x, A, e1, t1⟩
    obtain ⟨z, e3, h5⟩ := h4.here s1 x A e1 t1
    exact (h W z y A C (.inl ⟨u, h3, h4.1.sat s1, e3⟩) h2 h5.right t2).unred h5
  · cases hr.1 ka; exact h W x y A C h1 h2 t1 t2

theorem EqV.entry (V : Vals m G) (h : EqV m G B a b) (ia : Is m a) (ib : Is m b) {N : Nat} (h1 : Fill m G W a t)
    (h2 : Fill m G W b s) (b1 : t.Below N) (b2 : s.Below N) : Entry N W.toWorld t s := by
  refine ⟨b1, b2, fun w' hw g1 g2 g3 g4 => ?_⟩
  suffices Fill m G (W.above w') a t ∧ Fill m G (W.above w') b s from
    h.fill (W := W.above w') this.1 this.2 ⟨g1, g3⟩ ⟨g2, g4⟩
  clear g1 g2 g3 g4
  induction hw with
  | refl => exact ⟨h1, h2⟩
  | @push w₁ k A A' hA hk _ ih =>
    exact ⟨ih.1.lift V (W := W.above w₁) hA (b1.mono hk).fresh ia, ih.2.lift V (W := W.above w₁) hA (b2.mono hk).fresh ib⟩

theorem EqV.cong (V : Vals m G) (ia : Is m a) (ib : Is m b) (hk : kind m b = kind m a) (hn : cnt m b = cnt m a)
    (h : (6 ≤ kind m a ∧ kind m a ≤ 8 ∨ kind m a = 10) ∧ rd m .va b = rd m .va a ∧ rd m .vb b = rd m .vb a ∨
      kind m a = 9 ∧ EqV m G B (rd m .va a) (rd m .va b))
    (hp : if kind m a = 10 then EqV m G B (rd m .vc a) (rd m .vc b) else
      ∀ j < cnt m a, EqV m G B (arg m a j) (arg m b j)) : EqV m G B a b := by
  refine .of_fill (by omega) (by omega) fun W t s h1 h2 g1 g2 => ?_
  obtain ⟨n, h3⟩ := t.atoms_bound
  obtain ⟨l, h4⟩ := s.atoms_bound
  have b1 : t.Below (n + l) := fun j A h => Nat.lt_of_lt_of_le (h3 j A h) (Nat.le_add_right _ _)
  have b2 : s.Below (n + l) := fun j A h => Nat.lt_of_lt_of_le (h4 j A h) (Nat.le_add_left _ _)
  suffices Entry (n + l) W.toWorld t s from this.2.2 _ .refl g1.1 g2.1 g1.2 g2.2
  clear h3 h4 g1 g2
  have Va := V a ia
  have Vb := V b ib
  cases h1 with
  | blank | leaf | var => omega
  | @clo _ tt ps us ρ k1 e1 e2 c1 f1 =>
    obtain ⟨-, ha, hb⟩ := h.resolve_right (by omega)
    rw [ite_eq_right (by omega)] at hp
    cases h2 with
    | clo σ _ e3 e4 c2 f2 =>
      rw [ha] at e3; rw [hb] at e4
      cases e1.symm.trans e3; cases e2.symm.trans e4
      refine entry_close c1 c2 (fun i hi => ?_) b1 b2
      have hi' := (Tree.reads_instL _ _ _ i).mp hi
      have r1 := Va.cap k1 e1 hi'
      have f2 := f2 i hi'
      exact (hp _ r1).entry V (Va.args _ r1).1 (Vb.args _ (hn ▸ r1)).1 (f1 i hi') f2
        (fun k A hk => b1 k A (Tree.close_sub _ 0 i (by simpa using hi) hk))
        fun k A hk => b2 k A (Tree.close_sub _ 0 i (by simpa using hi) hk)
    | _ => omega
  | capp as k1 e1 l1 f1 =>
    obtain ⟨-, ha, hb⟩ := h.resolve_right (by omega)
    rw [ite_eq_right (by omega)] at hp
    cases h2 with
    | capp bs _ e2 l2 f2 =>
      rw [ha, hb] at e2
      cases e1.symm.trans e2
      refine entry_apps (entry_refl (below_apps b1).1) (fun _ h => h) (fun _ h => h) (l1.trans (hn.symm.trans l2.symm))
        (fun a ha => ?_) (fun a ha => ?_) (fun i h1 h2 => (hp i (l1 ▸ h1)).entry V (Va.args i (l1 ▸ h1)).1
          (Vb.args i (l2 ▸ h2)).1 (f1 i h1) (f2 i h2) ((below_apps b1).2 _ (List.getElem_mem h1))
          ((below_apps b2).2 _ (List.getElem_mem h2))) b1 b2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f1 i hi).closed
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f2 i hi).closed
    | clo _ k2 => omega
    | _ => omega
  | happ as k1 g1 l1 f1 =>
    obtain ⟨-, hh⟩ := h.resolve_left (by omega)
    rw [ite_eq_right (by omega)] at hp
    cases h2 with
    | happ bs _ g2 l2 f2 =>
      have i1 : Is m (rd m .va a) := by cases Va.shape <;> first | assumption | omega
      have i2 : Is m (rd m .va b) := by cases Vb.shape <;> first | assumption | omega
      refine entry_apps (hh.entry V i1 i2 g1 g2 (below_apps b1).1 (below_apps b2).1) g1.closed g2.closed
        (l1.trans (hn.symm.trans l2.symm))
        (fun a ha => ?_) (fun a ha => ?_) (fun i h1 h2 => (hp i (l1 ▸ h1)).entry V (Va.args i (l1 ▸ h1)).1
          (Vb.args i (l2 ▸ h2)).1 (f1 i h1) (f2 i h2) ((below_apps b1).2 _ (List.getElem_mem h1))
          ((below_apps b2).2 _ (List.getElem_mem h2))) b1 b2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f1 i hi).closed
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (f2 i hi).closed
    | clo _ k2 => omega
    | _ => omega
  | @proj _ S s₁ k1 e1 g1 =>
    obtain ⟨-, ha, hb⟩ := h.resolve_right (by omega)
    rw [ite_eq_left k1] at hp
    have i1 : Is m (rd m .vc a) := by cases Va.shape <;> first | assumption | omega
    have i2 : Is m (rd m .vc b) := by cases Vb.shape <;> first | assumption | omega
    cases h2 with
    | @proj _ _ s₂ _ e2 g2 =>
      rw [ha] at e2; rw [hb] at b2 ⊢
      cases e1.symm.trans e2
      exact entry_close (t := .proj S (rd m .vb a) (.bvar 0)) (ρ := fun _ => s₁) (σ := fun _ => s₂) (fun _ => g1.closed)
        (fun _ => g2.closed) (fun _ _ => hp.entry V i1 i2 g1 g2 b1 b2) b1 b2
    | clo _ k2 => omega
    | _ => omega

theorem EqV.proofs (h1 : ProofV m G B a) (h2 : ProofV m G B b) (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) :
    EqV m G B a b := .of_fill ka kb fun W t s f1 f2 g1 g2 => .inl ⟨h1 W t f1 g1, h2 W s f2 g2⟩

theorem ProofV.of_sort {T S : Nat} (h1 : TyV m G B v T) (kT : kind m T ≠ 11) (h2 : TyV m G B T S) (h3 : RedV m G B S r)
    (kr : kind m r ≠ 11) (hr : ∀ (W : Named B) u, Fill m G W r u → u = .sort .zero) : ProofV m G B v := by
  intro W t f g
  obtain ⟨T', d1, s1, t1⟩ := h1.fill kT f g
  obtain ⟨S', d2, s2, t2⟩ := h2.fill (fun h => kr (h3.1 h ▸ h)) d1 (t1.good s1)
  obtain ⟨u, d3, r1⟩ := h3.2 W S' d2 (t2.good s2)
  obtain rfl := hr W u d3
  obtain ⟨x, S₁, e1, e2, h⟩ := t2.red s2 r1
  cases e2
  obtain ⟨t', T₁, e3, e4, h'⟩ := t1
  rw [e1] at e4; cases e4
  exact ⟨t', x, e3, h, h'⟩

theorem closed_parts {A b : Tree} (h : (binder q A b).Closed) : A.Closed := fun j hj =>
  h j (by unfold binder; split <;> exact .inl hj)

theorem binder_parts {A b : Tree} (g : W.Good (binder q A b)) : W.Sat A ∧ W.IsType A := by
  obtain ⟨s1, e, T, he, x⟩ := g
  unfold binder at *
  split at he
  · rw [ite_eq_left ‹_›] at s1
    have ⟨u1, _⟩ := supp_left (B := B) (t := .lam A b) rfl rfl
    simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨a', e1, c', e2, rfl⟩ := he
    obtain ⟨_, h, _⟩ := x.lam_inv
    exact ⟨u1.sat s1, a', e1, h⟩
  · rw [ite_eq_right ‹_›] at s1
    have ⟨u1, _⟩ := supp_left (B := B) (t := .pi A b) rfl rfl
    simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨a', e1, c', e2, rfl⟩ := he
    obtain ⟨_, _, h, _⟩ := x.forallE_ty_inv
    exact ⟨u1.sat s1, a', e1, _, h⟩

theorem atoms_body {k : Nat} {P A b : Tree} (h : (k, P) ∉ (binder q A b).atoms) : (k, P) ∉ b.atoms := fun h' =>
  h (by unfold binder; split <;> exact .inr h')

theorem tyEq_of {A₁ A₂ u₁ u₂ : Tree} (g1 : W.Good A₁) (g2 : W.Good A₂) (r1 : W.Red A₁ u₁) (r2 : W.Red A₂ u₂)
    (h : W.Same u₁ u₂) : W.TyEq A₁ A₂ := (h.unred₂ r1 r2 g1 g2).tyEq

theorem TyEq.trans' {w : World B} {P A₁ A₂ : Tree} (h1 : w.TyEq P A₁) (h2 : w.TyEq A₁ A₂) (hA : w.IsType A₁) :
    w.TyEq P A₂ := fun p a e1 e2 t1 t2 => by
  obtain ⟨x, e3, h3⟩ := hA; exact (h1 p x e1 e3 t1 h3).trans (h2 x a e3 e2 h3 t2)

theorem ProofV.lam (V : Vals m G) (iv : Is m v) (bv : bnd m v ≤ k) (hv : BindV m G B 1 v) (hD : DomV m G B v D)
    (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k) (hC : BodV m G B v y C) (h : ProofV m G B C) :
    ProofV m G B v := by
  intro W t f g
  obtain ⟨A, b, rfl⟩ := hv W t f
  obtain ⟨sA, tA⟩ := binder_parts g
  obtain ⟨u, f1, r1⟩ := hD W 1 A b f (tA.good sA)
  obtain ⟨P, P', hP, e, sP, h1, h2, h3, h4⟩ := open_var V hy iD bD sA tA (closed_parts f.closed) r1 f1 [binder 1 A b]
  have fr := h2 _ (.head _)
  have fb := h4 v _ (.head _) iv bv f
  obtain ⟨s1, e₁, T₁, he₁, x⟩ := g
  have ⟨_, u2⟩ := supp_left (B := B) (t := .lam A b) rfl rfl
  have he₁' := he₁
  simp only [binder, ite_true, World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
  obtain ⟨_, ⟨l₁, ha₁⟩, hc₁, _⟩ := x.lam_inv
  have q1 := h1 _ _ e e1 hP ⟨_, ha₁⟩
  obtain ⟨k1, f2⟩ := W.push_good hP e sP (u2.sat s1) (atoms_body fr) e2 (Defeq.snocConvTy q1.symm hc₁)
  obtain ⟨x, f3, r2⟩ := hC (W.push k P hP) 1 A b _ fb h3 k1
  obtain ⟨_, p, e5, hp, h5⟩ := (h _ x f3 (r2.good k1)).unred r2 k1
  have e5 : (W.toWorld.push k P hP).tr _ = some _ := e5
  rw [f2] at e5; cases e5
  obtain ⟨P₁, h6, h7⟩ := proof_lam ⟨_, ha₁⟩ (Defeq.snocConvTy q1 hp) (Defeq.snocConvTy q1 h5)
  exact ⟨_, P₁, he₁', h6, h7⟩

theorem EqV.bind (V : Vals m G) (ia : Is m a) (ba : bnd m a ≤ k) (ib : Is m b) (bb : bnd m b ≤ k)
    (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (ha : BindV m G B 1 a) (hb : BindV m G B 1 b)
    (hD : DomV m G B a D) (hE : DomV m G B b E) (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k)
    (hC : BodV m G B a y C) (hC' : BodV m G B b y C') (h1 : EqV m G B D E) (h2 : EqV m G B C C') : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨A₁, b₁, rfl⟩ := ha W t f1
  obtain ⟨A₂, b₂, rfl⟩ := hb W s f2
  obtain ⟨s1, t1⟩ := binder_parts g1
  obtain ⟨s2, t2⟩ := binder_parts g2
  obtain ⟨u₁, d1, r1⟩ := hD W 1 A₁ b₁ f1 (t1.good s1)
  obtain ⟨u₂, d2, r2⟩ := hE W 1 A₂ b₂ f2 (t2.good s2)
  obtain ⟨P, P', hP, e, sP, h3, h4, h5, h6⟩ :=
    open_var V hy iD bD s1 t1 (closed_parts f1.closed) r1 d1 [binder 1 A₁ b₁, binder 1 A₂ b₂]
  have hA := tyEq_of (t1.good s1) (t2.good s2) r1 r2
    (h1.fill d1 d2 (r1.good (t1.good s1)) (r2.good (t2.good s2)))
  have h7 := TyEq.trans' h3 hA t1
  have o1 := h6 a _ (by simp) ia ba f1
  have o2 := h6 b _ (by simp) ib bb f2
  have key : (W.toWorld.push k P hP).Good (b₁.inst (.atom k P)) → (W.toWorld.push k P hP).Good (b₂.inst (.atom k P)) →
      (W.toWorld.push k P hP).Same (b₁.inst (.atom k P)) (b₂.inst (.atom k P)) := fun k1 k2 => by
    obtain ⟨x₁, d3, r3⟩ := hC (W.push k P hP) 1 A₁ b₁ _ o1 h5 k1
    obtain ⟨x₂, d4, r4⟩ := hC' (W.push k P hP) 1 A₂ b₂ _ o2 h5 k2
    exact (h2.fill (W := W.push k P hP) d3 d4 (r3.good k1) (r4.good k2)).unred₂ r3 r4 k1 k2
  have w1 := atoms_body (h4 _ (.head _))
  have w2 := atoms_body (h4 (binder 1 A₂ b₂) (by simp))
  exact World.same_lam hP e sP g1 g2 h3 h7 w1 w2 key

structure SideV (m : Mem) (G : Ghost) (B : Blocks Φ) (k v x D y C : Nat) : Prop where
  used : Is m x
  bnd : bnd m x ≤ k
  dom : DomV m G B x D
  type : kind m v ≠ 11 ∧ x = v ∧ BindV m G B 2 x ∧ BodV m G B x y C ∨
    kind m v = 11 ∧ rd m .va v = x ∧ BindV m G B 1 x ∧ ∃ M, BodV m G B x y M ∧ TyV m G B M C

theorem SideV.open {v x : Nat} (h : SideV m G B k v x D y C) {T' U : Expr W.ζ W.ℓ W.n} (f : Den m G W v T')
    (g : W.env[W.Γ] ⊢ T' : U) : ∃ q A b, Fill m G W x (binder q A b) ∧ W.Good (binder q A b) ∧
      ∀ (P : Tree) (P' : Expr W.ζ W.ℓ W.n) (hP : W.env[W.Γ] ⊢ P' typ), W.tr P = some P' → W.Sat P → W.TyEq P A →
        (k, P) ∉ (binder q A b).atoms → Fill m G (W.push k P hP) y (.atom k P) →
        Fill m G (W.push k P hP) x (binder q A b) → ∃ (X Y : Expr W.ζ W.ℓ (W.n + 1)), W.Arrow T' A X ∧
          W.env[W.Γ.snoc P'] ⊢ X ≡ Y typ ∧ W.env[W.Γ.snoc P'] ⊢ Y typ ∧ Den m G (W.push k P hP) C Y := by
  rcases h.type with ⟨h1, rfl, h2, h3⟩ | ⟨h1, h2, h3, M, h4, h5⟩
  · obtain ⟨T, f, st, eT⟩ := f.fill h1
    obtain ⟨A, b, rfl⟩ := h2 W T f
    have g : W.Good _ := ⟨st, T', U, eT, g⟩
    refine ⟨2, A, b, f, g, fun P P' hP e sP t1 h6 fy fx => ?_⟩
    obtain ⟨g', X, e1, ⟨l, hX⟩, a⟩ := World.arrow_pi hP e sP g eT t1 (atoms_body h6)
    obtain ⟨u, d, r⟩ := h3 (W.push k P hP) 2 A b _ fx fy g'
    obtain ⟨Y, e2, h7⟩ := r.here g'.1 X _ e1 hX
    exact ⟨X, Y, a, .ofDefEq h7, ⟨_, h7.right⟩, .inl ⟨u, d, r.1.sat g'.1, e2⟩⟩
  · obtain ⟨-, t, t', f1, st, et, ht⟩ := f.resolve_left fun ⟨_, h, _⟩ => h.ne11 h1
    rw [h2] at f1
    obtain ⟨A, b, rfl⟩ := h3 W t f1
    refine ⟨1, A, b, f1, ⟨st, t', T', et, ht⟩, fun P P' hP e sP t1 h6 fy fx => ?_⟩
    obtain ⟨g', a⟩ := World.arrow_lam hP e sP st et ht t1 (atoms_body h6)
    obtain ⟨u, d, r⟩ := h4 (W.push k P hP) 1 A b _ fx fy g'
    obtain ⟨Y, d5, u', e2, h7⟩ := h5 (W.push k P hP) u d (r.good g')
    obtain ⟨sc, c, V, e3, h8⟩ := id g'
    obtain ⟨u₂, e4, h9⟩ := r.here sc c V e3 h8
    cases e2.symm.trans e4
    have h10 : W.env[W.Γ.snoc P'] ⊢ c : Y := (Defeq.uniqTy W.builds.envWF (W.ctxWF.snoc hP) h9.right h7).conv h8
    obtain ⟨l, hY⟩ := h10.regular
    exact ⟨Y, Y, a c Y e3 h10, .ofDefEq hY, ⟨l, hY⟩, d5⟩

theorem EqV.bindTy {x x' : Nat} (V : Vals m G) (ha : SideV m G B k a x D y C) (hb : SideV m G B k b x' E y C')
    (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k) (h1 : EqV m G B D E) (h2 : EqV m G B C C') :
    EqV m G B a b := by
  intro W T S _ _ f1 f2 g1 g2
  obtain ⟨q, A₁, b₁, d1, l1, a1⟩ := ha.open f1 g1
  obtain ⟨r, A₂, b₂, d2, l2, a2⟩ := hb.open f2 g2
  obtain ⟨s1, t1⟩ := binder_parts l1
  obtain ⟨s2, t2⟩ := binder_parts l2
  obtain ⟨u₁, d3, r1⟩ := ha.dom W q A₁ b₁ d1 (t1.good s1)
  obtain ⟨u₂, d4, r2⟩ := hb.dom W r A₂ b₂ d2 (t2.good s2)
  obtain ⟨P, P', hP, e, sP, h3, h4, h5, h6⟩ :=
    open_var V hy iD bD s1 t1 (closed_parts d1.closed) r1 d3 [binder q A₁ b₁, binder r A₂ b₂]
  have h7 := TyEq.trans' h3 (tyEq_of (t1.good s1) (t2.good s2) r1 r2
    (h1.fill d3 d4 (r1.good (t1.good s1)) (r2.good (t2.good s2)))) t1
  obtain ⟨X₁, Y₁, w1, r3, ⟨_, g3⟩, d5⟩ := a1 P P' hP e sP h3 (h4 _ (by simp)) h5 (h6 x _ (by simp) ha.used ha.bnd d1)
  obtain ⟨X₂, Y₂, w2, r4, ⟨_, g4⟩, d6⟩ := a2 P P' hP e sP h7 (h4 _ (by simp)) h5 (h6 x' _ (by simp) hb.used hb.bnd d2)
  have h8 := (h2 (W.push k P hP) Y₁ Y₂ _ _ d5 d6 g3 g4).types ⟨_, g3⟩ ⟨_, g4⟩
  exact .of_types (World.Arrow.tyEq hP e w1 w2 h3 h7 ((r3.trans h8).trans r4.symm))

end Soulgem.R
