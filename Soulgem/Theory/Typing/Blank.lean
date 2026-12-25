module

public import Soulgem.Theory.Typing.Close
public import Metalean.Level.Quot.Relevance

/-! Terms that differ only in proofs. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

section Theory

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem typeEq_at (hE : EnvWF E) (hΓ : CtxWF E Γ) {S T U : Expr ζ ℓ n} (h : E[Γ] ⊢ S ≡ T typ) :
    E[Γ] ⊢ S : U → E[Γ] ⊢ S ≡ T : U := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h => exact fun hS => have ⟨_, h⟩ := h; h.retype hE hΓ hS
  | trans _ _ ih₁ ih₂ => exact fun hS => (ih₁ hS).trans (ih₂ (ih₁ hS).right)

theorem type_not_proof (hE : EnvWF E) (hΓ : CtxWF E Γ) {T P : Expr ζ ℓ n} {l : Level ℓ}
    (h1 : E[Γ] ⊢ T : .sort l) (h2 : E[Γ] ⊢ P : .sort .zero) (h3 : E[Γ] ⊢ T : P) : False := by
  have h4 := (typeEq_at hE hΓ (Defeq.uniqTy hE hΓ h3 h1) h2).right
  have h5 := TypeEq.sort_inj hE hΓ h4.sort_inv
  have h6 := congrArg (Level.eval fun _ => 0) h5
  simp at h6

theorem proof_apply (hE : EnvWF E) (hΓ : CtxWF E Γ) {f a T P : Expr ζ ℓ n}
    (h1 : E[Γ] ⊢ P : .sort .zero) (h2 : E[Γ] ⊢ f : P) (h3 : E[Γ] ⊢ .app f a : T) :
    ∃ Q, E[Γ] ⊢ Q : .sort .zero ∧ E[Γ] ⊢ .app f a : Q := by
  obtain ⟨D, C, h4, h5, _⟩ := h3.app_inv
  have h6 := (typeEq_at hE hΓ (Defeq.uniqTy hE hΓ h2 h4) h1).right
  obtain ⟨l₁, l₂, _, h7, h8⟩ := h6.forallE_ty_inv
  obtain rfl := (Level.imax_eq_zero_iff l₁ l₂).mp (TypeEq.sort_inj hE hΓ h8).symm
  exact ⟨C.inst a, by simpa using! h7.inst_congr h5, h4.app h5⟩

theorem proof_lam {S : Expr ζ ℓ n} {b Q : Expr ζ ℓ (n + 1)} (h1 : E[Γ] ⊢ S typ)
    (h2 : E[Γ.snoc S] ⊢ Q : .sort .zero) (h3 : E[Γ.snoc S] ⊢ b : Q) :
    ∃ P, E[Γ] ⊢ P : .sort .zero ∧ E[Γ] ⊢ .lam S b : P := by
  obtain ⟨l, h1⟩ := h1
  have h4 := Defeq.forallEDF h1 h2 h2
  rw [Level.imax_zero] at h4
  exact ⟨_, h4, .lamDF h1 h2 h2 h3 h3⟩

end Theory

namespace World

variable (w : World B)

def IsProof (t : Tree) : Prop :=
  ∃ t' P, w.tr t = some t' ∧ w.env[w.Γ] ⊢ P : .sort .zero ∧ w.env[w.Γ] ⊢ t' : P

def Same (a b : Tree) : Prop :=
  (w.IsProof a ∧ w.IsProof b) ∨ ∀ a' b' A C, w.tr a = some a' → w.tr b = some b' →
    w.env[w.Γ] ⊢ a' : A → w.env[w.Γ] ⊢ b' : C → w.env[w.Γ] ⊢ a' ≡ b' : A

variable {w}

theorem Same.at {a b : Tree} (h : w.Same a b) {a' b' A : Expr w.ζ w.ℓ w.n}
    (ha : w.tr a = some a') (hb : w.tr b = some b') (h1 : w.env[w.Γ] ⊢ a' : A)
    (h2 : w.env[w.Γ] ⊢ b' : A) : w.env[w.Γ] ⊢ a' ≡ b' : A := by
  rcases h with ⟨⟨_, P, e, hP, hp⟩, _⟩ | h
  · rw [ha] at e; cases e
    have hE := w.builds.envWF
    have h3 := typeEq_at hE w.ctxWF (Defeq.uniqTy hE w.ctxWF hp h1) hP
    exact .proofIrrel h3.right h1 h2
  · exact h a' b' A A ha hb h1 h2

theorem Same.types {a b : Tree} (h : w.Same a b) {a' b' : Expr w.ζ w.ℓ w.n}
    {l₁ l₂ : Level w.ℓ} (ha : w.tr a = some a') (hb : w.tr b = some b')
    (h1 : w.env[w.Γ] ⊢ a' : .sort l₁) (h2 : w.env[w.Γ] ⊢ b' : .sort l₂) :
    w.env[w.Γ] ⊢ a' ≡ b' : .sort l₁ := by
  rcases h with ⟨⟨_, P, e, hP, hp⟩, _⟩ | h
  · rw [ha] at e; cases e
    exact (type_not_proof w.builds.envWF w.ctxWF h1 hP hp).elim
  · exact h a' b' _ _ ha hb h1 h2

inductive Later (N : Nat) (w : World B) : World B → Prop
  | refl : Later N w w
  | push {w' : World B} {k : Nat} {A : Tree} {A' : Expr w'.ζ w'.ℓ w'.n}
      (hA : w'.env[w'.Γ] ⊢ A' typ) : N ≤ k → Later N w w' → Later N w (w'.push k A hA)

theorem Later.trans {N : Nat} {w₁ w₂ w₃ : World B} (h1 : Later N w₁ w₂) (h2 : Later N w₂ w₃) :
    Later N w₁ w₃ := by
  induction h2 with
  | refl => exact h1
  | push hA hk _ ih => exact .push hA hk ih

theorem Later.lower {N M : Nat} (hN : N ≤ M) {w₁ w₂ : World B} (h : Later M w₁ w₂) :
    Later N w₁ w₂ := by
  induction h with
  | refl => exact .refl
  | push hA hk _ ih => exact .push hA (Nat.le_trans hN hk) ih

end World

def Tree.Below (N : Nat) (t : Tree) : Prop := ∀ k A, (k, A) ∈ t.atoms → k < N

theorem Tree.Below.inst {N : Nat} {a t : Tree} (ha : a.Below N) (ht : t.Below N) : (t.inst a).Below N :=
  fun k A h => (Tree.atoms_instAt a t 0 h).elim (ht k A) (ha k A)

theorem World.IsProof.later {N : Nat} {w w' : World B} {t : Tree} (ht : t.Below N)
    (h : World.Later N w w') (hp : w.IsProof t) : w'.IsProof t := by
  induction h with
  | refl => exact hp
  | @push w' k A A' hA hk _ ih =>
    obtain ⟨t', P, e, hP, hp⟩ := ih
    refine ⟨t'.wk, P.wk, ?_, hP.wk A', hp.wk A'⟩
    rw [World.push_tr _ hA fun h => absurd (ht _ _ h) (by omega), e]; rfl

def Entry (N : Nat) (w : World B) (a b : Tree) : Prop :=
  a.Below N ∧ b.Below N ∧ ∀ w', World.Later N w w' → w'.Sat a → w'.Sat b → w'.IsTyped a →
    w'.IsTyped b → w'.Same a b

theorem Entry.of_eq {N : Nat} {w : World B} {a b : Tree} (ha : a.Below N) (hb : b.Below N)
    (h : EqF B a b) : Entry N w a b :=
  ⟨ha, hb, fun w' _ h1 h2 _ _ => .inr (h w' h1 h2)⟩

theorem Entry.of_proofs {N : Nat} {w : World B} {a b : Tree} (ha : a.Below N) (hb : b.Below N)
    (h1 : w.IsProof a) (h2 : w.IsProof b) : Entry N w a b :=
  ⟨ha, hb, fun _ h _ _ _ _ => .inl ⟨h1.later ha h, h2.later hb h⟩⟩

theorem Entry.later {N M : Nat} (hN : N ≤ M) {w w' : World B} {a b : Tree} (h : Entry N w a b)
    (hw : World.Later N w w') : Entry M w' a b :=
  ⟨fun k A hk => Nat.lt_of_lt_of_le (h.1 k A hk) hN,
    fun k A hk => Nat.lt_of_lt_of_le (h.2.1 k A hk) hN,
    fun w'' h' => h.2.2 w'' (hw.trans (h'.lower hN))⟩

theorem World.IsProof.proj {w : World B} {S : Name} {i : Nat} {t : Tree} (hp : w.IsProof t)
    (ht : w.IsTyped (.proj S i t)) : w.IsProof (.proj S i t) := by
  obtain ⟨e, T, he, h⟩ := ht
  have he' := he
  simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
  obtain ⟨-, a, e1, rfl⟩ := he
  obtain ⟨_, P, e2, hP, hm⟩ := hp
  have e2 : some a = _ := e1.symm.trans e2
  cases e2
  exact ⟨_, T, he', Defeq.proj_proof w.builds.envWF w.ctxWF hP hm h, h⟩

theorem same_close {t : Tree} : ∀ {N : Nat} {ρ σ : Nat → Tree} {w : World B},
    (∀ i, t.reads i → Entry N w (ρ i) (σ i)) → (∀ i, (ρ i).Closed) → (∀ i, (σ i).Closed) →
    (t.close ρ 0).Below N → (t.close σ 0).Below N → w.Sat (t.close ρ 0) → w.Sat (t.close σ 0) →
    w.IsTyped (t.close ρ 0) → w.IsTyped (t.close σ 0) → w.Same (t.close ρ 0) (t.close σ 0) := by
  have cons {ρ : Nat → Tree} {a : Tree} (ha : a.Closed) (hρ : ∀ i, (ρ i).Closed) :
      ∀ i, (Tree.push a ρ i).Closed
    | 0 => ha
    | i + 1 => hρ i
  have fresh {N : Nat} {A : Tree} (hA : A.Below N) : (Tree.atom N A).Below (N + 1) := by
    rintro k C (h | h)
    · cases h; omega
    · have := hA k C h; omega
  have raise {N : Nat} {t : Tree} (h : t.Below N) : t.Below (N + 1) := fun k A hk => Nat.lt_succ_of_lt (h k A hk)
  have open_ {N : Nat} {w : World B} {ρ σ : Nat → Tree} {A b : Tree} {A' : Expr w.ζ w.ℓ w.n}
      (hA : w.env[w.Γ] ⊢ A' typ) (hb : A.Below N) (h : ∀ i, b.reads (i + 1) → Entry N w (ρ i) (σ i)) :
      ∀ i, b.reads i → Entry (N + 1) (w.push N A hA) (Tree.push (.atom N A) ρ i) (Tree.push (.atom N A) σ i)
    | 0, _ => .of_eq (fresh hb) (fresh hb) (.refl _)
    | i + 1, hi => (h i hi).later (Nat.le_succ N) (.push hA (Nat.le_refl N) .refl)
  induction t with
  | bvar i => exact fun h _ _ _ _ s1 s2 t1 t2 => (h i rfl).2.2 _ .refl s1 s2 t1 t2
  | atom | sort | const | lit => exact fun _ _ _ _ _ s1 s2 _ _ => .inr (EqF.refl _ _ s1 s2)
  | app f a hf ha =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2 ⟨e₁, T₁, he₁, x⟩ ⟨e₂, T₂, he₂, y⟩
    have hE := w.builds.envWF
    have hΓ := w.ctxWF
    have ⟨u1, u2⟩ := supp_left (B := B) (t := (Tree.app f a).close ρ 0) rfl rfl
    have ⟨u3, u4⟩ := supp_left (B := B) (t := (Tree.app f a).close σ 0) rfl rfl
    have he₁' := he₁
    have he₂' := he₂
    simp only [Tree.close, World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
    obtain ⟨f', e1, a', e2, rfl⟩ := he₁
    obtain ⟨g', e3, b', e4, rfl⟩ := he₂
    obtain ⟨_, _, x1, x2, _⟩ := id x.app_inv
    obtain ⟨_, _, y1, y2, _⟩ := id y.app_inv
    rcases hf (fun i hi => h i (.inl hi)) cρ cσ (fun k A h' => b1 k A (.inl h'))
      (fun k A h' => b2 k A (.inl h')) (u1.sat s1) (u3.sat s2)
      ⟨_, _, e1, x1⟩ ⟨_, _, e3, y1⟩ with ⟨⟨_, P, e5, hP, hp⟩, _, Q, e6, hQ, hq⟩ | hfg
    · have e5 : some f' = _ := e1.symm.trans e5
      have e6 : some g' = _ := e3.symm.trans e6
      cases e5; cases e6
      obtain ⟨P', h1, h2⟩ := proof_apply hE hΓ hP hp x
      obtain ⟨Q', h3, h4⟩ := proof_apply hE hΓ hQ hq y
      exact .inl ⟨⟨_, P', he₁', h1, h2⟩, _, Q', he₂', h3, h4⟩
    · have hab := ha (fun i hi => h i (.inr hi)) cρ cσ (fun k A h' => b1 k A (.inr h'))
        (fun k A h' => b2 k A (.inr h')) (u2.sat s1) (u4.sat s2)
        ⟨_, _, e2, x2⟩ ⟨_, _, e4, y2⟩
      have h3 := hfg f' g' _ _ e1 e3 x1 y1
      have h4 := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ h3.right y1)).1
      have h5 := hab.at e2 e4 x2 (h4.symm.conv y2)
      refine .inr fun e₁ e₂ U V k1 k2 z1 z2 => ?_
      rw [he₁'] at k1; cases k1
      rw [he₂'] at k2; cases k2
      exact EqWhenTyped.app hE hΓ (fun _ _ p q => hfg f' g' _ _ e1 e3 p q)
        (fun _ _ p _ => h5.retype hE hΓ p) z1 z2
  | proj S i e he =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2 ⟨e₁, T₁, he₁, x⟩ ⟨e₂, T₂, he₂, y⟩
    have u : ∀ {x : Tree}, Supp B (.proj S i x) x := .of_sub Set.subset_union_right subset_rfl
    have he₁' := he₁
    have he₂' := he₂
    simp only [Tree.close, World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he₁ he₂
    obtain ⟨-, a', e2, rfl⟩ := he₁
    obtain ⟨-, b', e4, rfl⟩ := he₂
    obtain ⟨_, ha⟩ := proj_major w.builds.envWF x
    obtain ⟨_, hb'⟩ := proj_major w.builds.envWF y
    rcases he h cρ cσ b1 b2 (u.sat s1) (u.sat s2) ⟨_, _, e2, ha⟩ ⟨_, _, e4, hb'⟩ with ⟨p, q⟩ | hab
    · exact .inl ⟨p.proj ⟨_, _, he₁', x⟩, q.proj ⟨_, _, he₂', y⟩⟩
    · refine .inr fun e₁ e₂ U V k1 k2 z1 _ => ?_
      rw [he₁'] at k1; cases k1
      rw [he₂'] at k2; cases k2
      exact Defeq.proj_congr_defeq w.builds.envWF z1
        fun ha => hab a' b' _ _ e2 e4 ha hb'
  | pi A b hA hb =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2 ⟨e₁, T₁, he₁, x⟩ ⟨e₂, T₂, he₂, y⟩
    have hE := w.builds.envWF
    have hΓ := w.ctxWF
    have ⟨u1, u2⟩ := supp_left (B := B) (t := (Tree.pi A b).close ρ 0) rfl rfl
    have ⟨u3, u4⟩ := supp_left (B := B) (t := (Tree.pi A b).close σ 0) rfl rfl
    have he₁' := he₁
    have he₂' := he₂
    have nA : (A.close ρ 0).Below N := fun k A h' => b1 k A (.inl h')
    have nb : (b.close ρ 1).Below N := fun k A h' => b1 k A (.inr h')
    have nb' : (b.close σ 1).Below N := fun k A h' => b2 k A (.inr h')
    have fr {t : Tree} (ht : t.Below N) (C : Tree) : (N, C) ∉ t.atoms := fun h' => Nat.lt_irrefl N (ht N C h')
    simp only [Tree.close, World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
    obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
    obtain ⟨a₂, e3, c₂, e4, rfl⟩ := he₂
    obtain ⟨_, _, ha₁, hc₁, _⟩ := x.forallE_ty_inv
    obtain ⟨_, _, ha₂, hc₂, _⟩ := y.forallE_ty_inv
    have eA := (hA (fun i hi => h i (.inl hi)) cρ cσ nA (fun k A h' => b2 k A (.inl h'))
      (u1.sat s1) (u3.sat s2) ⟨_, _, e1, ha₁⟩ ⟨_, _, e3, ha₂⟩).types e1 e3 ha₁ ha₂
    have hc₂' := Defeq.snocConvTy (TypeEq.ofDefEq eA).symm hc₂
    have f1 := (go_open (interp B w.env w.place w.lv) w.val
      (fr nb (A.close ρ 0))).trans e2
    have f2 := (go_open (interp B w.env w.place w.lv) w.val
      (fr nb' (A.close ρ 0))).trans e4
    have k1 := w.push_sat ⟨_, ha₁⟩ e1 (u1.sat s1) (u2.sat s1) (fr nb (A.close ρ 0))
    have k2 := w.push_sat ⟨_, ha₁⟩ e1 (u1.sat s1) (u4.sat s2) (fr nb' (A.close ρ 0))
    have m1 := (fresh nA).inst (raise nb)
    have m2 := (fresh nA).inst (raise nb')
    rw [Tree.inst_close cρ] at f1 k1 m1
    rw [Tree.inst_close cσ] at f2 k2 m2
    have hC := (hb (open_ ⟨_, ha₁⟩ nA fun i hi => h i (.inr hi)) (cons (fun _ => id) cρ)
      (cons (fun _ => id) cσ) m1 m2 k1 k2 ⟨_, _, f1, hc₁⟩
      ⟨_, _, f2, hc₂'⟩).types f1 f2 hc₁ hc₂'
    refine .inr fun e₁ e₂ U V k1 k2 z1 _ => ?_
    rw [he₁'] at k1; cases k1
    rw [he₂'] at k2; cases k2
    exact Defeq.retype hE hΓ (.forallEDF eA hC (Defeq.snocConvTy (TypeEq.ofDefEq eA) hC)) z1
  | lam A b hA hb =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2 ⟨e₁, T₁, he₁, x⟩ ⟨e₂, T₂, he₂, y⟩
    have hE := w.builds.envWF
    have hΓ := w.ctxWF
    have ⟨u1, u2⟩ := supp_left (B := B) (t := (Tree.lam A b).close ρ 0) rfl rfl
    have ⟨u3, u4⟩ := supp_left (B := B) (t := (Tree.lam A b).close σ 0) rfl rfl
    have he₁' := he₁
    have he₂' := he₂
    have nA : (A.close ρ 0).Below N := fun k A h' => b1 k A (.inl h')
    have nb : (b.close ρ 1).Below N := fun k A h' => b1 k A (.inr h')
    have nb' : (b.close σ 1).Below N := fun k A h' => b2 k A (.inr h')
    have fr {t : Tree} (ht : t.Below N) (C : Tree) : (N, C) ∉ t.atoms := fun h' => Nat.lt_irrefl N (ht N C h')
    simp only [Tree.close, World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he₁ he₂
    obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he₁
    obtain ⟨a₂, e3, c₂, e4, rfl⟩ := he₂
    obtain ⟨_, ⟨_, ha₁⟩, hc₁, _⟩ := x.lam_inv
    obtain ⟨_, ⟨_, ha₂⟩, hc₂, _⟩ := y.lam_inv
    have eA := (hA (fun i hi => h i (.inl hi)) cρ cσ nA (fun k A h' => b2 k A (.inl h'))
      (u1.sat s1) (u3.sat s2) ⟨_, _, e1, ha₁⟩ ⟨_, _, e3, ha₂⟩).types e1 e3 ha₁ ha₂
    have up := TypeEq.ofDefEq eA
    have hc₂' := Defeq.snocConvTy up.symm hc₂
    have f1 := (go_open (interp B w.env w.place w.lv) w.val
      (fr nb (A.close ρ 0))).trans e2
    have f2 := (go_open (interp B w.env w.place w.lv) w.val
      (fr nb' (A.close ρ 0))).trans e4
    have k1 := w.push_sat ⟨_, ha₁⟩ e1 (u1.sat s1) (u2.sat s1) (fr nb (A.close ρ 0))
    have k2 := w.push_sat ⟨_, ha₁⟩ e1 (u1.sat s1) (u4.sat s2) (fr nb' (A.close ρ 0))
    have m1 := (fresh nA).inst (raise nb)
    have m2 := (fresh nA).inst (raise nb')
    rw [Tree.inst_close cρ] at f1 k1 m1
    rw [Tree.inst_close cσ] at f2 k2 m2
    rcases hb (open_ ⟨_, ha₁⟩ nA fun i hi => h i (.inr hi)) (cons (fun _ => id) cρ)
      (cons (fun _ => id) cσ) m1 m2 k1 k2 ⟨_, _, f1, hc₁⟩
      ⟨_, _, f2, hc₂'⟩ with ⟨⟨_, P, e5, hP, hp⟩, _, Q, e6, hQ, hq⟩ | hC
    · have e5 := f1.symm.trans e5
      have e6 := f2.symm.trans e6
      cases e5; cases e6
      obtain ⟨P', h1, h2⟩ := proof_lam ⟨_, ha₁⟩ hP hp
      obtain ⟨Q', h3, h4⟩ := proof_lam ⟨_, ha₂⟩ (Defeq.snocConvTy up hQ) (Defeq.snocConvTy up hq)
      exact .inl ⟨⟨_, P', he₁', h1, h2⟩, _, Q', he₂', h3, h4⟩
    · have hC := hC c₁ c₂ _ _ f1 f2 hc₁ hc₂'
      obtain ⟨_, hT⟩ := hC.regular
      refine .inr fun e₁ e₂ U V k1 k2 z1 _ => ?_
      rw [he₁'] at k1; cases k1
      rw [he₂'] at k2; cases k2
      exact Defeq.retype hE hΓ
        (.lamDF eA hT (Defeq.snocConvTy up hT) hC (Defeq.snocConvTy up hC)) z1
  | letE A v b hA hv hb =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2 ⟨e₁, T₁, he₁, x⟩ ⟨e₂, T₂, he₂, y⟩
    have hE := w.builds.envWF
    have hΓ := w.ctxWF
    have n1 : (v.close ρ 0).Below N := fun k A h' => b1 k A (.inl (.inr h'))
    have n2 : (v.close σ 0).Below N := fun k A h' => b2 k A (.inl (.inr h'))
    have m1 := n1.inst (t := b.close ρ 1) fun k A h' => b1 k A (.inr h')
    have m2 := n2.inst (t := b.close σ 1) fun k A h' => b2 k A (.inr h')
    have r1 := zeta_red (B := B) (A.close ρ 0) (v.close ρ 0) (b.close ρ 1)
    have r2 := zeta_red (B := B) (A.close σ 0) (v.close σ 0) (b.close σ 1)
    rw [Tree.inst_close cρ] at r1 m1
    rw [Tree.inst_close cσ] at r2 m2
    obtain ⟨r₁, q1, q2⟩ := r1.2 w s1 e₁ T₁ he₁ x
    obtain ⟨r₂, q3, q4⟩ := r2.2 w s2 e₂ T₂ he₂ y
    have entry : Entry N w (v.close ρ 0) (v.close σ 0) :=
      ⟨n1, n2, fun w' hw => hv (fun i hi => (h i (.inr (.inl hi))).later (Nat.le_refl N) hw) cρ cσ n1 n2⟩
    have shut {ρ : Nat → Tree} (hρ : ∀ i, (ρ i).Closed) : (v.close ρ 0).Closed :=
      fun j hj => Nat.not_lt_zero j (Tree.reads_close hρ v 0 j hj)
    have key := hb (N := N) (w := w) (ρ := Tree.push (v.close ρ 0) ρ) (σ := Tree.push (v.close σ 0) σ)
      (fun | 0, _ => entry | i + 1, hi => h i (.inr (.inr hi))) (cons (shut cρ) cρ) (cons (shut cσ) cσ) m1 m2
      (r1.1.sat s1) (r2.1.sat s2) ⟨_, _, q1, q2.right⟩ ⟨_, _, q3, q4.right⟩
    rcases key with ⟨⟨_, P, e5, hP, hp⟩, _, Q, e6, hQ, hq⟩ | hr
    · rw [q1] at e5; cases e5
      rw [q3] at e6; cases e6
      exact .inl ⟨⟨_, P, he₁, hP, (Defeq.uniqTy hE hΓ q2.right hp).conv x⟩,
        _, Q, he₂, hQ, (Defeq.uniqTy hE hΓ q4.right hq).conv y⟩
    · refine .inr fun e₁' e₂' U V k1 k2 z1 z2 => ?_
      rw [he₁] at k1; cases k1
      rw [he₂] at k2; cases k2
      have m := (q2.trans (hr r₁ r₂ _ _ q1 q3 q2.right q4.right))
      exact (m.trans ((Defeq.uniqTy hE hΓ m.right q4.right).symm.conv q4.symm)).retype hE hΓ z1

end Soulgem
