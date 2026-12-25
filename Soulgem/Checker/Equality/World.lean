module

public import Soulgem.Checker.Equality.World1

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

namespace Tree

def pad (A : Tree) : Nat → Tree
  | 0 => A
  | n + 1 => .letE (.sort (.succ .zero)) (.sort .zero) (pad A n)

theorem le_pad (A : Tree) (n : Nat) : n ≤ sizeOf (pad A n) := by
  induction n with
  | zero => omega
  | succ n ih => simp only [pad, letE.sizeOf_spec]; omega

theorem pad_atoms (A : Tree) (n : Nat) : (pad A n).atoms = A.atoms := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, atoms, ih]

theorem pad_consts (A : Tree) (n : Nat) : (pad A n).consts Φ = A.consts Φ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, consts, ih]

theorem pad_closed {A : Tree} (h : A.Closed) (n : Nat) : (pad A n).Closed := by
  induction n with
  | zero => exact h
  | succ n ih => rintro j (h' | h' | h'); exacts [h', h', ih _ h']

theorem inst_of_closed {t : Tree} (h : t.Closed) (a : Tree) : t.inst a = t :=
  instAt_of_reads a t 0 fun j hj => absurd hj (h j)

theorem exists_pad (k : Nat) (A : Tree) (ts : List Tree) : ∃ n, ∀ t ∈ ts, (k, pad A n) ∉ t.atoms := by
  refine ⟨(ts.map sizeOf).sum, fun t ht h => ?_⟩
  have h1 : sizeOf (pad A _) < sizeOf t := sizeOf_atom h
  have h2 := le_pad A (ts.map sizeOf).sum
  have h3 : ∀ l : List Nat, ∀ x ∈ l, x ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih x hx; omega
  have h3 := h3 _ _ (List.mem_map_of_mem (f := sizeOf) ht)
  omega

end Tree

theorem red_pad {A : Tree} (h : A.Closed) (n : Nat) : Red B (A.pad n) A := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have := zeta_red (B := B) (.sort (.succ .zero)) (.sort .zero) (A.pad n)
    rw [Tree.inst_of_closed (Tree.pad_closed h n)] at this
    exact this.trans ih

namespace World

variable {w : World B} {a b s t u : Tree}

theorem Sat.pad {A : Tree} (h : w.Sat A) (n : Nat) : w.Sat (A.pad n) := by
  unfold Sat; rw [Tree.pad_atoms, Tree.pad_consts]; exact h

theorem pad_type {A : Tree} (h : A.Closed) (hA : w.IsType A) (n : Nat) : w.IsType (A.pad n) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    obtain ⟨e, e1, l, he⟩ := ih
    have e2 : w.tr (.sort .zero) = some (.sort .zero) := rfl
    have e3 : w.tr ((A.pad n).inst (.sort .zero)) = some e := by
      rw [Tree.inst_of_closed (Tree.pad_closed h n)]; exact e1
    obtain ⟨b', e4, rfl⟩ := World.tr_inst e2 e3
    refine ⟨.letE (.sort (.succ .zero)) (.sort .zero) b', ?_, l, ?_⟩
    · simp only [World.tr, Tree.pad, go, e4]; rfl
    · exact (Defeq.zeta (r := .sort l) .sortDF .sortDF .sortDF he).left

theorem IsType.good {A : Tree} (h : w.IsType A) (s : w.Sat A) : w.Good A := by
  obtain ⟨x, e, l, h⟩ := h; exact ⟨s, x, _, e, h⟩

theorem IsProof.unred (h : w.IsProof u) (hr : w.Red t u) (ht : w.Good t) : w.IsProof t := by
  obtain ⟨u', P, e1, hP, hu⟩ := h
  obtain ⟨t', T, e2, hT⟩ := ht.2
  obtain ⟨u₂, e3, h3⟩ := hr.here ht.1 t' T e2 hT
  rw [e1] at e3; cases e3
  exact ⟨t', P, e2, hP, (Defeq.uniqTy w.builds.envWF w.ctxWF h3.right hu).conv h3.left⟩

theorem Same.symm (h : w.Same a b) : w.Same b a := by
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h2, h1⟩
  · exact .inr fun b' a' A C e1 e2 h1 h2 =>
      (h a' b' C A e2 e1 h2 h1).symm.retype w.builds.envWF w.ctxWF h1

theorem Same.unred (h : w.Same u s) (hr : w.Red t u) (ht : w.Good t) : w.Same t s := by
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1.unred hr ht, h2⟩
  · refine .inr fun t' s' A C e1 e2 h1 h2 => ?_
    obtain ⟨u', e3, h3⟩ := hr.here ht.1 t' A e1 h1
    exact h3.trans (h u' s' A C e3 e2 h3.right h2)

theorem Same.unred₂ {v : Tree} (h : w.Same u v) (h1 : w.Red t u) (h2 : w.Red s v) (ht : w.Good t) (hs : w.Good s) :
    w.Same t s := ((h.unred h1 ht).symm.unred h2 hs).symm

theorem Same.tyEq (h : w.Same a b) : w.TyEq a b := fun _ _ e1 e2 ⟨_, h1⟩ ⟨_, h2⟩ =>
  .ofDefEq (h.types e1 e2 h1 h2)

section
variable {x y z A : Expr w.ζ w.ℓ w.n}

def SameE (w : World B) (x y : Expr w.ζ w.ℓ w.n) : Prop :=
  ((∃ P, w.env[w.Γ] ⊢ P : .sort .zero ∧ w.env[w.Γ] ⊢ x : P) ∧ ∃ P, w.env[w.Γ] ⊢ P : .sort .zero ∧ w.env[w.Γ] ⊢ y : P) ∨
    ∀ A C, w.env[w.Γ] ⊢ x : A → w.env[w.Γ] ⊢ y : C → w.env[w.Γ] ⊢ x ≡ y : A

theorem sameE_iff (e1 : w.tr a = some x) (e2 : w.tr b = some y) : w.SameE x y ↔ w.Same a b := by
  constructor
  · rintro (⟨⟨P, h1, h2⟩, Q, h3, h4⟩ | h)
    · exact .inl ⟨⟨x, P, e1, h1, h2⟩, y, Q, e2, h3, h4⟩
    · refine .inr fun x' y' A C e3 e4 => ?_
      cases e1.symm.trans e3; cases e2.symm.trans e4; exact h A C
  · rintro (⟨⟨x', P, e3, h1, h2⟩, y', Q, e4, h3, h4⟩ | h)
    · cases e1.symm.trans e3; cases e2.symm.trans e4; exact .inl ⟨⟨P, h1, h2⟩, Q, h3, h4⟩
    · exact .inr fun A C => h x y A C e1 e2

theorem SameE.symm (h : w.SameE x y) : w.SameE y x :=
  h.imp And.symm fun h A C h1 h2 => (h C A h2 h1).symm.retype w.builds.envWF w.ctxWF h1

theorem SameE.unred (h : w.SameE z y) (hr : w.env[w.Γ] ⊢ x ≡ z : A) : w.SameE x y := by
  rcases h with ⟨⟨P, h1, h2⟩, h3⟩ | h
  · exact .inl ⟨⟨P, h1, (Defeq.uniqTy w.builds.envWF w.ctxWF hr.right h2).conv hr.left⟩, h3⟩
  · refine .inr fun U C h1 h2 => ?_
    have h3 := hr.retype w.builds.envWF w.ctxWF h1
    exact h3.trans (h U C h3.right h2)

theorem SameE.types (h : w.SameE x y) (h1 : w.env[w.Γ] ⊢ x typ) (h2 : w.env[w.Γ] ⊢ y typ) : w.env[w.Γ] ⊢ x ≡ y typ := by
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  rcases h with ⟨⟨P, h3, h4⟩, -⟩ | h
  · exact (type_not_proof w.builds.envWF w.ctxWF h1 h3 h4).elim
  · exact .ofDefEq (h _ _ h1 h2)

theorem SameE.of_types (h : w.env[w.Γ] ⊢ x ≡ y typ) : w.SameE x y :=
  .inr fun _ _ h1 _ => typeEq_at w.builds.envWF w.ctxWF h h1

end

section
variable {k : Nat} {P A₁ A₂ b₁ b₂ : Tree} {P' : Expr w.ζ w.ℓ w.n} (hP : w.env[w.Γ] ⊢ P' typ)
include hP

theorem push_good {b : Tree} (e : w.tr P = some P') (sP : w.Sat P) (sb : w.Sat b) (f : (k, P) ∉ b.atoms)
    {b' T} (e1 : go (interp B w.env w.place w.lv) (Val.up w.val) (upBv []) b = some b')
    (h : w.env[w.Γ.snoc P'] ⊢ b' : T) : (w.push k P hP).Good (b.inst (.atom k P)) ∧
      (w.push k P hP).tr (b.inst (.atom k P)) = some b' :=
  have e2 := (go_open (interp B w.env w.place w.lv) w.val f).trans e1
  ⟨⟨w.push_sat hP e sP sb f, b', T, e2, h⟩, e2⟩

variable (e : w.tr P = some P') (sP : w.Sat P)
include e sP

theorem same_lam (g1 : w.Good (.lam A₁ b₁)) (g2 : w.Good (.lam A₂ b₂)) (t1 : w.TyEq P A₁) (t2 : w.TyEq P A₂)
    (f1 : (k, P) ∉ b₁.atoms) (f2 : (k, P) ∉ b₂.atoms)
    (hb : (w.push k P hP).Good (b₁.inst (.atom k P)) → (w.push k P hP).Good (b₂.inst (.atom k P)) →
      (w.push k P hP).Same (b₁.inst (.atom k P)) (b₂.inst (.atom k P))) :
    w.Same (.lam A₁ b₁) (.lam A₂ b₂) := by
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  obtain ⟨s1, e₁, T₁, he₁, x⟩ := g1
  obtain ⟨s2, e₂, T₂, he₂, y⟩ := g2
  have ⟨u1, u2⟩ := supp_left (B := B) (t := .lam A₁ b₁) rfl rfl
  have ⟨u3, u4⟩ := supp_left (B := B) (t := .lam A₂ b₂) rfl rfl
  have he₁' := he₁
  have he₂' := he₂
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
  obtain ⟨a₂, e3, c₂, e4, rfl⟩ := he₂
  obtain ⟨_, ⟨l₁, ha₁⟩, hc₁, _⟩ := x.lam_inv
  obtain ⟨_, ⟨l₂, ha₂⟩, hc₂, _⟩ := y.lam_inv
  have q1 := t1 _ _ e e1 hP ⟨_, ha₁⟩
  have q2 := t2 _ _ e e3 hP ⟨_, ha₂⟩
  have eA := typeEq_at hE hΓ (q1.symm.trans q2) ha₁
  have r1 := Defeq.snocConvTy q1.symm hc₁
  have r2 := Defeq.snocConvTy q2.symm hc₂
  obtain ⟨k1, f1⟩ := w.push_good hP e sP (u2.sat s1) f1 e2 r1
  obtain ⟨k2, f2⟩ := w.push_good hP e sP (u4.sat s2) f2 e4 r2
  rcases hb k1 k2 with ⟨⟨_, p, e5, hp, h5⟩, _, q, e6, hq, h6⟩ | hC
  · rw [f1] at e5; cases e5
    rw [f2] at e6; cases e6
    obtain ⟨P₁, h1, h2⟩ := proof_lam ⟨_, ha₁⟩ (Defeq.snocConvTy q1 hp) (Defeq.snocConvTy q1 h5)
    obtain ⟨P₂, h3, h4⟩ := proof_lam ⟨_, ha₂⟩ (Defeq.snocConvTy q2 hq) (Defeq.snocConvTy q2 h6)
    exact .inl ⟨⟨_, P₁, he₁', h1, h2⟩, _, P₂, he₂', h3, h4⟩
  · have hC := hC c₁ c₂ _ _ f1 f2 r1 r2
    have hC := Defeq.snocConvTy q1 hC
    obtain ⟨_, hT⟩ := hC.regular
    have up := TypeEq.ofDefEq eA
    refine .inr fun e₁ e₂ U V k1 k2 z1 _ => ?_
    rw [he₁'] at k1; cases k1
    rw [he₂'] at k2; cases k2
    exact Defeq.retype hE hΓ (.lamDF eA hT (Defeq.snocConvTy up hT) hC (Defeq.snocConvTy up hC)) z1

omit hP e sP in
def Arrow (w : World B) (T' : Expr w.ζ w.ℓ w.n) (A : Tree) (C : Expr w.ζ w.ℓ (w.n + 1)) : Prop :=
  ∃ a l, w.tr A = some a ∧ w.env[w.Γ] ⊢ a typ ∧ w.env[w.Γ.snoc a] ⊢ C : .sort l ∧ w.env[w.Γ] ⊢ T' ≡ .forallE a C typ

theorem arrow_pi {T' : Expr w.ζ w.ℓ w.n} (g : w.Good (.pi A₁ b₁)) (e2 : w.tr (.pi A₁ b₁) = some T') (t1 : w.TyEq P A₁)
    (f1 : (k, P) ∉ b₁.atoms) : (w.push k P hP).Good (b₁.inst (.atom k P)) ∧ ∃ C,
      (w.push k P hP).tr (b₁.inst (.atom k P)) = some C ∧ w.env[w.Γ.snoc P'] ⊢ C typ ∧ w.Arrow T' A₁ C := by
  obtain ⟨s2, e₂, T₂, he₂, y⟩ := g
  cases e2.symm.trans he₂
  have ⟨_, u4⟩ := supp_left (B := B) (t := .pi A₁ b₁) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₂
  obtain ⟨a₂, e3, c₂, e4, rfl⟩ := he₂
  obtain ⟨_, _, ha₂, hc₂, _⟩ := y.forallE_ty_inv
  have r := Defeq.snocConvTy (t1 _ _ e e3 hP ⟨_, ha₂⟩).symm hc₂
  obtain ⟨k2, f2⟩ := w.push_good hP e sP (u4.sat s2) f1 e4 r
  exact ⟨k2, c₂, f2, ⟨_, r⟩, a₂, _, e3, ⟨_, ha₂⟩, hc₂, .ofDefEq (.forallEDF ha₂ hc₂ hc₂)⟩

theorem arrow_lam {f' T' : Expr w.ζ w.ℓ w.n} (s1 : w.Sat (.lam A₁ b₁)) (he₁ : w.tr (.lam A₁ b₁) = some f')
    (x : w.env[w.Γ] ⊢ f' : T') (t1 : w.TyEq P A₁) (f1 : (k, P) ∉ b₁.atoms) :
    (w.push k P hP).Good (b₁.inst (.atom k P)) ∧ ∀ c C, (w.push k P hP).tr (b₁.inst (.atom k P)) = some c →
      w.env[w.Γ.snoc P'] ⊢ c : C → w.Arrow T' A₁ C := by
  have ⟨_, u2⟩ := supp_left (B := B) (t := .lam A₁ b₁) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
  obtain ⟨_, ⟨l₁, ha₁⟩, hc₁, _⟩ := x.lam_inv
  have q1 := t1 _ _ e e1 hP ⟨_, ha₁⟩
  obtain ⟨k1, f1⟩ := w.push_good hP e sP (u2.sat s1) f1 e2 (Defeq.snocConvTy q1.symm hc₁)
  refine ⟨k1, fun c C e5 h5 => ?_⟩
  rw [f1] at e5; cases e5
  have h8 := Defeq.snocConvTy q1 h5
  obtain ⟨l, h9⟩ := h8.regular
  exact ⟨a₁, l, e1, ⟨_, ha₁⟩, h9, Defeq.uniqTy w.builds.envWF w.ctxWF x (Defeq.lamDF ha₁ h9 h9 h8 h8)⟩

omit sP in
theorem Arrow.tyEq {T₁ T₂ : Expr w.ζ w.ℓ w.n} {C₁ C₂} (h1 : w.Arrow T₁ A₁ C₁) (h2 : w.Arrow T₂ A₂ C₂)
    (t1 : w.TyEq P A₁) (t2 : w.TyEq P A₂) (h : w.env[w.Γ.snoc P'] ⊢ C₁ ≡ C₂ typ) : w.env[w.Γ] ⊢ T₁ ≡ T₂ typ := by
  obtain ⟨a₁, _, e2, ⟨_, ha₁⟩, h3, h4⟩ := h1
  obtain ⟨a₂, _, e6, ha₂, h5, h6⟩ := h2
  have hE := w.builds.envWF
  have q1 := t1 _ _ e e2 hP ⟨_, ha₁⟩
  have q2 := t2 _ _ e e6 hP ha₂
  have eA := typeEq_at hE w.ctxWF (q1.symm.trans q2) ha₁
  have hC := Defeq.snocConvTy q1 (typeEq_at hE (w.ctxWF.snoc hP) h (Defeq.snocConvTy q1.symm h3))
  exact (h4.trans (.ofDefEq (.forallEDF eA hC (Defeq.snocConvTy (TypeEq.ofDefEq eA) hC)))).trans h6.symm

end

end World

end Soulgem
