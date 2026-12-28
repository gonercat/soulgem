module

public import Soulgem.Checker.Equality.Same
public import Soulgem.Checker.Equality.World

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

section
variable (m : Mem) (G : Ghost)

def Den (W : Named B) (v : Nat) (x : W.Tm) : Prop :=
  (∃ t, Fill m G W v t ∧ W.Sat t ∧ x = W.tm t) ∨ kind m v = 11 ∧ ∃ s, Fill m G W (rd m .va v) s ∧ W.Sat s ∧ W.Has (W.tm s) x

def EqV (B : Judge Φ) (a b : Nat) : Prop := ∀ (W : Named B) x y, Den m G W a x → Den m G W b y → W.SameE x y

def RedV (B : Judge Φ) (v r : Nat) : Prop := (kind m v = 11 → r = v) ∧ ∀ (W : Named B) t, Fill m G W v t → W.Good t →
  ∃ u, Fill m G W r u ∧ W.Red t u

def TyV (B : Judge Φ) (v r : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.GoodE t → ∃ T, Den m G W r T ∧ W.Has (W.tm t) T

def ProofV (B : Judge Φ) (v : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.Good t → W.IsProof t

def IsVar (y D k : Nat) : Prop := kind m y = 5 ∧ rd m .va y = D ∧ rd m .vb y = k

def binder (q : Nat) (A b : Tree) : Tree := if q = 1 then .lam A b else .pi A b

def BindV (B : Judge Φ) (q v : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → ∃ A b, t = binder q A b

def DomV (B : Judge Φ) (v D : Nat) : Prop := ∀ (W : Named B) q A b, Fill m G W v (binder q A b) → W.Good A →
  ∃ u, Fill m G W D u ∧ W.Red A u

def BodV (B : Judge Φ) (v y C : Nat) : Prop := ∀ (W : Named B) q A b a, Fill m G W v (binder q A b) →
  Fill m G W y a → W.Good (b.inst a) → ∃ u, Fill m G W C u ∧ W.Red (b.inst a) u

def _root_.Soulgem.World.FunOn (w : World B) (t A : Tree) : Prop := ∃ r : Tree, ∀ k P (h : w.IsType P), w.DefEq P A → (k, P) ∉ r.atoms →
  ∃ C : (w.push k P h).Tm, w.Has (w.tm t) (World.fn C)

def FunV (B : Judge Φ) (v D : Nat) : Prop := ∀ (W : Named B) t, Fill m G W v t → W.Good t →
  ∃ A u, W.Sat A ∧ W.IsType A ∧ A.Closed ∧ W.Red A u ∧ Fill m G W D u ∧ W.FunOn t A

def AppV (B : Judge Φ) (v y C : Nat) : Prop := ∀ (W : Named B) t u, Fill m G W v t → Fill m G W y u →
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

def Named.above (W : Named B) (w : World B) : Named B := { w with nm := W.nm }

theorem Fill.lift (V : Vals m G) {A : Tree} (hA : W.IsType A) (f : (k, A) ∉ t.atoms) (h : Fill m G W v t) (iv : Is m v) :
    Fill m G (W.above (W.toWorld.push k A hA)) v t :=
  h.change (W := W) (W' := W.above (W.toWorld.push k A hA)) V (k := bnd m v) (S := t.atoms) (fun _ _ => rfl)
    (fun _ hs h' => World.push_isProof (w := W.toWorld) hA (fun h' => f (hs h')) h')
    (fun _ _ hs h' => h'.above (.push (w := W.toWorld) hA (fun h' => f (hs h')) .refl)) iv (Nat.le_refl _) subset_rfl

theorem open_var (V : Vals m G) (hy : IsVar m y D k) (iD : Is m D) (bD : bnd m D ≤ k) {A : Tree}
    (sA : W.Sat A) (tA : W.IsType A) (cA : A.Closed) (hr : W.Red A u) (hu : Fill m G W D u) (ts : List Tree) :
    ∃ (P : Tree) (hP : W.IsType P), W.Sat P ∧ W.DefEq P A ∧ (∀ t ∈ ts, (k, P) ∉ t.atoms) ∧ Fill m G (W.push k P hP) y (.atom k P) ∧
      ∀ v t, t ∈ ts → Is m v → bnd m v ≤ k → Fill m G W v t → Fill m G (W.push k P hP) v t := by
  obtain ⟨n, hn⟩ := Tree.exists_pad k A (u :: ts)
  have hP := World.pad_type cA tA n
  have r := (red_pad (B := B) cA n).at W.toWorld
  have old : ∀ v t, (k, A.pad n) ∉ t.atoms → Is m v → bnd m v ≤ k → Fill m G W v t →
      Fill m G (W.push k (A.pad n) hP) v t := fun v t f iv bv h =>
    h.change (W' := W.push k (A.pad n) hP) V (k := k) (S := t.atoms)
      (fun j hj => if_neg (Nat.ne_of_lt hj))
      (fun _ hs h => World.push_isProof hP (fun h' => f (hs h')) h)
      (fun _ _ hs h' => h'.above (.push hP (fun h' => f (hs h')) .refl)) iv bv subset_rfl
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨A.pad n, hP, sA.pad n, r.eq (hP.good (sA.pad n)), fun t ht => hn t (.tail _ ht), ?_, fun v t ht => old v t (hn t (.tail _ ht))⟩
  have := Fill.var (m := m) (G := G) (w := W.push k (A.pad n) hP) (v := y) (A := A.pad n) (u := u) h1
    (by rw [h3]; exact if_pos rfl) ((r.trans hr).above (.push hP (Tree.not_mem_own _ _) .refl))
    (h2 ▸ old D u (hn u (.head _)) iD bD hu)
  rwa [h3] at this

theorem Den.fill {x : W.Tm} (h : Den m G W v x) (hk : kind m v ≠ 11) : ∃ t, Fill m G W v t ∧ W.Sat t ∧ x = W.tm t :=
  h.resolve_right fun h => hk h.1

theorem EqV.symm (h : EqV m G B a b) : EqV m G B b a := fun W x y h1 h2 => (h W y x h2 h1).symm

theorem EqV.fill (h : EqV m G B a b) (h1 : Fill m G W a t) (h2 : Fill m G W b s) (s1 : W.Sat t) (s2 : W.Sat s) : W.Same t s :=
  h W _ _ (.inl ⟨t, h1, s1, rfl⟩) (.inl ⟨s, h2, s2, rfl⟩)

theorem EqV.of_fill (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (h : ∀ (W : Named B) t s, Fill m G W a t → Fill m G W b s →
    W.Good t → W.Good s → W.Same t s) : EqV m G B a b := fun W x y h1 h2 => by
  obtain ⟨t, f1, s1, rfl⟩ := h1.fill ka
  obtain ⟨s, f2, s2, rfl⟩ := h2.fill kb
  exact .of_typed fun t1 t2 => h W t s f1 f2 ⟨s1, t1⟩ ⟨s2, t2⟩

theorem TyV.fill (h : TyV m G B v r) (hk : kind m r ≠ 11) (f : Fill m G W v t) (g : W.GoodE t) :
    ∃ T, Fill m G W r T ∧ W.Sat T ∧ W.HasType t T := by
  obtain ⟨_, d, x⟩ := h W t f g
  obtain ⟨T, f', s', rfl⟩ := d.fill hk
  exact ⟨T, f', s', x⟩

theorem Fill.same (h1 : Fill m G W v t) (h2 : Fill m G W v s) (g1 : W.Good t) (g2 : W.Good s) : W.Same t s := by
  obtain ⟨n, h3⟩ := t.atoms_bound
  obtain ⟨k, h4⟩ := s.atoms_bound
  exact (h1.entry h2 (N := n + k) (fun j A h => Nat.lt_of_lt_of_le (h3 j A h) (Nat.le_add_right _ _))
    fun j A h => Nat.lt_of_lt_of_le (h4 j A h) (Nat.le_add_left _ _)).2.2 _ .refl g1.1 g2.1

theorem EqV.refl (h : kind m a ≠ 11) : EqV m G B a a := .of_fill h h fun _ _ _ h1 h2 => h1.same h2

theorem RedV.refl (a : Nat) : RedV m G B a a := ⟨fun _ => rfl, fun _ t h _ => ⟨t, h, .refl t⟩⟩

theorem RedV.of_ok (hk : kind m v ≠ 11) (h : Ok m G (fun (W : Named B) t => Fill m G W v t) r) : RedV m G B v r :=
  ⟨fun h => absurd h hk, h.2⟩

theorem EqV.red (h : EqV m G B r b) (hr : RedV m G B a r) : EqV m G B a b := fun W x y h1 h2 => .of_typed fun t1 _ => by
  rcases id h1 with ⟨t, f1, s1, rfl⟩ | ⟨ka, -⟩
  · obtain ⟨u, h3, h4⟩ := hr.2 W t f1 ⟨s1, t1⟩
    exact (h W _ y (.inl ⟨u, h3, h4.1.sat s1, rfl⟩) h2).unred (h4.eq ⟨s1, t1⟩)
  · cases hr.1 ka; exact h W x y h1 h2

theorem EqV.entry (V : Vals m G) (h : EqV m G B a b) (ia : Is m a) (ib : Is m b) {N : Nat} (h1 : Fill m G W a t)
    (h2 : Fill m G W b s) (b1 : t.Below N) (b2 : s.Below N) : Entry N W.toWorld t s := by
  refine ⟨b1, b2, fun w' hw g1 g2 => ?_⟩
  suffices Fill m G (W.above w') a t ∧ Fill m G (W.above w') b s from
    h.fill (W := W.above w') this.1 this.2 g1 g2
  clear g1 g2
  induction hw with
  | refl => exact ⟨h1, h2⟩
  | @push w₁ k A hA hk _ ih =>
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
  suffices Entry (n + l) W.toWorld t s from this.2.2 _ .refl g1.1 g2.1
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
  have key (W : Named B) (t : Tree) (f : Fill m G W v t) (g : W.GoodE t) : W.IsProof t := by
    obtain ⟨T', d1, s1, t1⟩ := h1.fill kT f g
    obtain ⟨S', d2, s2, t2⟩ := h2.fill (W := W.up) (fun h => kr (h3.1 h ▸ h)) d1.up (World.Good.up (World.IsType.good (regular t1) s1))
    obtain ⟨u, d3, r1⟩ := h3.2 W.up S' d2 (World.IsType.good (regular t2) s2)
    obtain rfl := hr W.up u d3
    have := World.HasType.red t2 s2 r1
    refine ⟨_, prop_down (regular t1) ?_, t1⟩
    rw [← tm_up]; exact this
  intro W t f g
  rcases id g.2 with h | h
  · exact key W t f ⟨g.1, h⟩
  · exact absurd (key W.up t f.up (World.Good.up g)) (ty_not_proof (World.up_isType h))

theorem closed_parts {A b : Tree} (h : (binder q A b).Closed) : A.Closed := fun j hj =>
  h j (by unfold binder; split <;> exact .inl hj)

theorem binder_parts {A b : Tree} (g : W.Good (binder q A b)) : W.Sat A ∧ W.Sat b ∧ W.IsType A := by
  obtain ⟨s1, h⟩ := g
  unfold binder at *
  split at h
  · rw [ite_eq_left ‹_›] at s1; have ⟨a, b⟩ := sat_parts rfl rfl s1; exact ⟨a, b, lam_dom h⟩
  · rw [ite_eq_right ‹_›] at s1; have ⟨a, b⟩ := sat_parts rfl rfl s1; exact ⟨a, b, pi_dom h⟩

theorem atoms_body {k : Nat} {P A b : Tree} (h : (k, P) ∉ (binder q A b).atoms) : (k, P) ∉ b.atoms := fun h' =>
  h (by unfold binder; split <;> exact .inr h')

theorem ProofV.lam (V : Vals m G) (iv : Is m v) (bv : bnd m v ≤ k) (hv : BindV m G B 1 v) (hD : DomV m G B v D)
    (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k) (hC : BodV m G B v y C) (h : ProofV m G B C) :
    ProofV m G B v := by
  intro W t f g
  obtain ⟨A, b, rfl⟩ := hv W t f
  obtain ⟨sA, sb, tA⟩ := binder_parts g
  obtain ⟨u, f1, r1⟩ := hD W 1 A b f (tA.good sA)
  obtain ⟨P, hP, sP, h1, h2, h3, h4⟩ := open_var V hy iD bD sA tA (closed_parts f.closed) r1 f1 [binder 1 A b]
  have fr := atoms_body (h2 _ (.head _))
  have k1 : (W.push k P hP).Good _ := ⟨W.push_sat hP sP sb fr, .inl (lam_body hP g.2 h1 fr)⟩
  obtain ⟨x, f3, r2⟩ := hC (W.push k P hP) 1 A b _ (h4 v _ (.head _) iv bv f) h3 k1
  exact World.lam_proof hP h1 fr ((h _ x f3 (r2.good k1)).eq (r2.eq k1))

theorem EqV.bind (V : Vals m G) (ia : Is m a) (ba : bnd m a ≤ k) (ib : Is m b) (bb : bnd m b ≤ k)
    (ka : kind m a ≠ 11) (kb : kind m b ≠ 11) (ha : BindV m G B 1 a) (hb : BindV m G B 1 b)
    (hD : DomV m G B a D) (hE : DomV m G B b E) (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k)
    (hC : BodV m G B a y C) (hC' : BodV m G B b y C') (h1 : EqV m G B D E) (h2 : EqV m G B C C') : EqV m G B a b := by
  refine .of_fill ka kb fun W t s f1 f2 g1 g2 => ?_
  obtain ⟨A₁, b₁, rfl⟩ := ha W t f1
  obtain ⟨A₂, b₂, rfl⟩ := hb W s f2
  obtain ⟨s1, s1', t1⟩ := binder_parts g1
  obtain ⟨s2, s2', t2⟩ := binder_parts g2
  obtain ⟨u₁, d1, r1⟩ := hD W 1 A₁ b₁ f1 (t1.good s1)
  obtain ⟨u₂, d2, r2⟩ := hE W 1 A₂ b₂ f2 (t2.good s2)
  obtain ⟨P, hP, sP, h3, h4, h5, h6⟩ :=
    open_var V hy iD bD s1 t1 (closed_parts f1.closed) r1 d1 [binder 1 A₁ b₁, binder 1 A₂ b₂]
  have hA := World.tyEq_of (t1.good s1) (t2.good s2) r1 r2 (h1.fill d1 d2 (r1.1.sat s1) (r2.1.sat s2)) t1 t2
  have w1 := atoms_body (h4 _ (.head _))
  have w2 := atoms_body (h4 (binder 1 A₂ b₂) (by simp))
  have k1 : (W.push k P hP).Good _ := ⟨W.push_sat hP sP s1' w1, .inl (lam_body hP g1.2 h3 w1)⟩
  have k2 : (W.push k P hP).Good _ := ⟨W.push_sat hP sP s2' w2, .inl (lam_body hP g2.2 (trans h3 hA) w2)⟩
  obtain ⟨x₁, d3, r3⟩ := hC (W.push k P hP) 1 A₁ b₁ _ (h6 a _ (by simp) ia ba f1) h5 k1
  obtain ⟨x₂, d4, r4⟩ := hC' (W.push k P hP) 1 A₂ b₂ _ (h6 b _ (by simp) ib bb f2) h5 k2
  exact World.Same.lam hP h3 (trans h3 hA) w1 w2 ((h2.fill d3 d4 (r3.1.sat k1.1) (r4.1.sat k2.1)).unred₂ r3 r4 k1 k2)

structure SideV (m : Mem) (G : Ghost) (B : Judge Φ) (k v x D y C : Nat) : Prop where
  used : Is m x
  bnd : bnd m x ≤ k
  dom : DomV m G B x D
  type : kind m v ≠ 11 ∧ x = v ∧ BindV m G B 2 x ∧ BodV m G B x y C ∨
    kind m v = 11 ∧ rd m .va v = x ∧ BindV m G B 1 x ∧ ∃ M, BodV m G B x y M ∧ TyV m G B M C

theorem SideV.open {v x : Nat} (h : SideV m G B k v x D y C) {T : W.Tm} (f : Den m G W v T) (g : W.Typed T) :
    ∃ q A b, Fill m G W x (binder q A b) ∧ W.Good (binder q A b) ∧ ∀ (P : Tree) (hP : W.IsType P), W.Sat P → W.DefEq P A →
      (k, P) ∉ (binder q A b).atoms → Fill m G (W.push k P hP) y (.atom k P) → Fill m G (W.push k P hP) x (binder q A b) →
      ∃ Y : (W.push k P hP).Tm, W.Eqv T (World.fn Y) ∧ (W.push k P hP).Ty Y ∧ Den m G (W.push k P hP) C Y := by
  rcases h.type with ⟨h1, e, h2, h3⟩ | ⟨h1, h2, h3, M, h4, h5⟩
  · obtain ⟨T, f, st, rfl⟩ := Den.fill f h1
    subst e; obtain ⟨A, b, rfl⟩ := h2 W T ‹_›
    have g : W.Good _ := ⟨st, g⟩
    refine ⟨2, A, b, ‹_›, g, fun P hP sP t1 h6 fy fx => ?_⟩
    have fr := atoms_body h6
    have hb := pi_body hP g.2 t1 fr
    have g' : (W.push k P hP).Good _ := ⟨W.push_sat hP sP (binder_parts g).2.1 fr, ty_typed hb⟩
    obtain ⟨u, d, r⟩ := h3 (W.push k P hP) 2 A b _ fx fy g'
    exact ⟨_, trans (Judge.Lawful.pi hP t1 fr hb) (fn_eq hb (r.eq g')), ty_eq (r.eq g') hb, .inl ⟨u, d, r.1.sat g'.1, rfl⟩⟩
  · obtain ⟨-, t, f1, st, ht⟩ := f.resolve_left fun ⟨_, h, _⟩ => h.ne11 h1
    rw [h2] at f1
    obtain ⟨A, b, rfl⟩ := h3 W t f1
    have g : W.Good _ := ⟨st, .inl ⟨_, ht⟩⟩
    refine ⟨1, A, b, f1, g, fun P hP sP t1 h6 fy fx => ?_⟩
    have fr := atoms_body h6
    have g₁ : (W.push k P hP).GoodE _ := ⟨W.push_sat hP sP (binder_parts g).2.1 fr, lam_body hP g.2 t1 fr⟩
    have g' := g₁.good
    obtain ⟨u, d, r⟩ := h4 (W.push k P hP) 1 A b _ fx fy g'
    obtain ⟨Y, d5, h7⟩ := h5 (W.push k P hP) u d (r.goodE g₁)
    exact ⟨Y, uniq ht (Judge.Lawful.lam hP t1 fr (term (symm (r.eq g')) h7)), regular h7, d5⟩

theorem EqV.bindTy {x x' : Nat} (V : Vals m G) (ha : SideV m G B k a x D y C) (hb : SideV m G B k b x' E y C')
    (iD : Is m D) (bD : bnd m D ≤ k) (hy : IsVar m y D k) (h1 : EqV m G B D E) (h2 : EqV m G B C C') :
    EqV m G B a b := by
  refine fun W T S f1 f2 => .of_typed fun g1 g2 => ?_
  obtain ⟨q, A₁, b₁, d1, l1, a1⟩ := ha.open f1 g1
  obtain ⟨r, A₂, b₂, d2, l2, a2⟩ := hb.open f2 g2
  obtain ⟨s1, -, t1⟩ := binder_parts l1
  obtain ⟨s2, -, t2⟩ := binder_parts l2
  obtain ⟨u₁, d3, r1⟩ := ha.dom W q A₁ b₁ d1 (t1.good s1)
  obtain ⟨u₂, d4, r2⟩ := hb.dom W r A₂ b₂ d2 (t2.good s2)
  obtain ⟨P, hP, sP, h3, h4, h5, h6⟩ :=
    open_var V hy iD bD s1 t1 (closed_parts d1.closed) r1 d3 [binder q A₁ b₁, binder r A₂ b₂]
  have h7 := World.tyEq_of (t1.good s1) (t2.good s2) r1 r2 (h1.fill d3 d4 (r1.1.sat s1) (r2.1.sat s2)) t1 t2
  obtain ⟨Y₁, w1, g3, d5⟩ := a1 P hP sP h3 (h4 _ (by simp)) h5 (h6 x _ (by simp) ha.used ha.bnd d1)
  obtain ⟨Y₂, w2, g4, d6⟩ := a2 P hP sP (trans h3 h7) (h4 _ (by simp)) h5 (h6 x' _ (by simp) hb.used hb.bnd d2)
  exact .of_eq (trans w1 (trans (fn_eq g3 ((h2 (W.push k P hP) Y₁ Y₂ d5 d6).types g3 g4)) (Judge.Lawful.symm w2)))

end Soulgem.R
