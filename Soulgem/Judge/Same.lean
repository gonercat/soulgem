module

public import Soulgem.Judge.Laws

/-! Terms with parts that are proofs: sameness of terms, congruence, and one term under two environments. -/

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

namespace World

variable {w : World B} {x y : w.Tm} {k : Nat} {P A A₁ A₂ b b₁ b₂ f g a c v₁ v₂ : Tree} {S : Name} {i : Nat}

omit [B.Lawful] in
theorem SameE.of_typed (h : w.Typed x → w.Typed y → w.SameE x y) : w.SameE x y := by
  by_cases h1 : w.Typed x
  · by_cases h2 : w.Typed y
    · exact h h1 h2
    · exact .inr fun _ h => absurd h h2
  · exact .inr fun h => absurd h h1

theorem Same.app (h1 : w.Same f g) (h2 : w.Same a b) : w.Same (.app f a) (.app g b) := by
  refine .of_typed fun t1 t2 => ?_
  have ⟨f1, a1⟩ := app_parts t1
  have ⟨f2, a2⟩ := app_parts t2
  rcases h1 with ⟨p, q⟩ | e
  · exact .inl ⟨app_proof t1 p, app_proof t2 q⟩
  · rcases h2 with ⟨p, q⟩ | e'
    · exact .of_eq (app_proof_arg t1 t2 (e (.inl f1) (.inl f2)) p q)
    · exact .of_eq (app_eq t1 (e (.inl f1) (.inl f2)) (e' (.inl a1) (.inl a2)))

theorem Same.proj (h : w.Same a b) : w.Same (.proj S i a) (.proj S i b) := .of_typed fun t1 t2 =>
  h.imp (fun h => ⟨proj_proof t1 h.1, proj_proof t2 h.2⟩) fun h _ _ => proj_eq t1 (h (.inl (proj_major t1)) (.inl (proj_major t2)))

theorem Same.letE (h : w.Same (b₁.inst v₁) (b₂.inst v₂)) : w.Same (.letE A₁ v₁ b₁) (.letE A₂ v₂ b₂) :=
  .of_typed fun t1 t2 => ((h.unred (zeta t1)).symm.unred (zeta t2)).symm

theorem lam_proof (hP : w.IsType P) (q : w.DefEq P A) (f : (k, P) ∉ b.atoms) (h : (w.push k P hP).IsProof (b.inst (.atom k P))) :
    w.IsProof (.lam A b) := have ⟨T, h1, h2⟩ := h; ⟨fn T, fn_prop h1, lam hP q f h2⟩

theorem Same.lam (hP : w.IsType P) (q1 : w.DefEq P A₁) (q2 : w.DefEq P A₂) (f1 : (k, P) ∉ b₁.atoms) (f2 : (k, P) ∉ b₂.atoms)
    (h : (w.push k P hP).Same (b₁.inst (.atom k P)) (b₂.inst (.atom k P))) : w.Same (.lam A₁ b₁) (.lam A₂ b₂) :=
  h.imp (fun h => ⟨lam_proof hP q1 f1 h.1, lam_proof hP q2 f2 h.2⟩) fun h t1 t2 =>
    have h1 := lam_body hP t1 q1 f1
    xi hP q1 q2 f1 f2 h1 (h (.inl h1) (.inl (lam_body hP t2 q2 f2)))

theorem Same.pi (hP : w.IsType P) (q1 : w.DefEq P A₁) (q2 : w.DefEq P A₂) (f1 : (k, P) ∉ b₁.atoms) (f2 : (k, P) ∉ b₂.atoms)
    (h : (w.push k P hP).Same (b₁.inst (.atom k P)) (b₂.inst (.atom k P))) : w.Same (.pi A₁ b₁) (.pi A₂ b₂) :=
  .inr fun t1 t2 =>
    have h1 := pi_body hP t1 q1 f1
    have h2 := pi_body hP t2 q2 f2
    trans (Judge.Lawful.pi hP q1 f1 h1) (trans (fn_eq h1 (h.types h1 h2)) (symm (Judge.Lawful.pi hP q2 f2 h2)))

inductive Later (N : Nat) (w : World B) : World B → Prop
  | refl : Later N w w
  | push {w' : World B} {k : Nat} {A : Tree} (hA : w'.IsType A) : N ≤ k → Later N w w' → Later N w (w'.push k A hA)

omit [B.Lawful] in
theorem Later.trans {N : Nat} {w₁ w₂ w₃ : World B} (h1 : Later N w₁ w₂) (h2 : Later N w₂ w₃) : Later N w₁ w₃ := by
  induction h2 with
  | refl => exact h1
  | push hA hk _ ih => exact .push hA hk ih

omit [B.Lawful] in
theorem Later.lower {N M : Nat} (hN : N ≤ M) {w₁ w₂ : World B} (h : Later M w₁ w₂) : Later N w₁ w₂ := by
  induction h with
  | refl => exact .refl
  | push hA hk _ ih => exact .push hA (Nat.le_trans hN hk) ih

theorem IsProof.later {N : Nat} {w' : World B} {t : Tree} (ht : t.Below N) (h : Later N w w') (hp : w.IsProof t) : w'.IsProof t := by
  induction h with
  | refl => exact hp
  | push hA hk _ ih => exact push_isProof hA (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (ht _ _ h) hk)) ih

end World

def Entry (N : Nat) (w : World B) (a b : Tree) : Prop :=
  a.Below N ∧ b.Below N ∧ ∀ w', World.Later N w w' → w'.Sat a → w'.Sat b → w'.Same a b

section
variable {N M : Nat} {w w' : World B} {a b : Tree}

theorem Entry.rfl (h : a.Below N) : Entry N w a a := ⟨h, h, fun _ _ _ _ => .inr fun h _ => refl h⟩

theorem Entry.of_proofs (ha : a.Below N) (hb : b.Below N) (h1 : w.IsProof a) (h2 : w.IsProof b) : Entry N w a b :=
  ⟨ha, hb, fun _ h _ _ => .inl ⟨h1.later ha h, h2.later hb h⟩⟩

omit [B.Lawful] in
theorem Entry.later (hN : N ≤ M) (h : Entry N w a b) (hw : World.Later N w w') : Entry M w' a b :=
  ⟨fun k A hk => Nat.lt_of_lt_of_le (h.1 k A hk) hN, fun k A hk => Nat.lt_of_lt_of_le (h.2.1 k A hk) hN,
    fun w'' h' => h.2.2 w'' (hw.trans (h'.lower hN))⟩

end

theorem same_close {t : Tree} : ∀ {N : Nat} {ρ σ : Nat → Tree} {w : World B}, (∀ i, t.reads i → Entry N w (ρ i) (σ i)) →
    (∀ i, (ρ i).Closed) → (∀ i, (σ i).Closed) → (t.close ρ 0).Below N → (t.close σ 0).Below N →
    w.Sat (t.close ρ 0) → w.Sat (t.close σ 0) → w.Same (t.close ρ 0) (t.close σ 0) := by
  have cons {ρ : Nat → Tree} {a : Tree} (ha : a.Closed) (hρ : ∀ i, (ρ i).Closed) : ∀ i, (Tree.push a ρ i).Closed
    | 0 => ha
    | i + 1 => hρ i
  have fresh {N : Nat} {A : Tree} (hA : A.Below N) : (Tree.atom N A).Below (N + 1) := by
    rintro k C (h | h)
    · cases h; omega
    · have := hA k C h; omega
  have raise {N : Nat} {t : Tree} (h : t.Below N) : t.Below (N + 1) := fun k A hk => Nat.lt_succ_of_lt (h k A hk)
  /- the bodies of two binders -/
  have body {N : Nat} {w : World B} {ρ σ : Nat → Tree} {A b : Tree} (h : ∀ i, b.reads (i + 1) → Entry N w (ρ i) (σ i))
      (cρ : ∀ i, (ρ i).Closed) (cσ : ∀ i, (σ i).Closed) (hA : w.IsType (A.close ρ 0)) (nA : (A.close ρ 0).Below N)
      (n1 : (b.close ρ 1).Below N) (n2 : (b.close σ 1).Below N) (sA : w.Sat (A.close ρ 0)) (s1 : w.Sat (b.close ρ 1)) (s2 : w.Sat (b.close σ 1))
      (ih : ∀ {N : Nat} {ρ σ : Nat → Tree} {w : World B}, (∀ i, b.reads i → Entry N w (ρ i) (σ i)) → (∀ i, (ρ i).Closed) →
        (∀ i, (σ i).Closed) → (b.close ρ 0).Below N → (b.close σ 0).Below N → w.Sat (b.close ρ 0) → w.Sat (b.close σ 0) →
        w.Same (b.close ρ 0) (b.close σ 0)) : (N, A.close ρ 0) ∉ (b.close ρ 1).atoms ∧ (N, A.close ρ 0) ∉ (b.close σ 1).atoms ∧
      (w.push N (A.close ρ 0) hA).Same ((b.close ρ 1).inst (.atom N (A.close ρ 0))) ((b.close σ 1).inst (.atom N (A.close ρ 0))) := by
    have fr {t : Tree} (ht : t.Below N) (C : Tree) : (N, C) ∉ t.atoms := fun h' => Nat.lt_irrefl N (ht N C h')
    have k1 := World.push_sat hA sA s1 (fr n1 _)
    have k2 := World.push_sat hA sA s2 (fr n2 _)
    have m1 := (fresh nA).inst (raise n1)
    have m2 := (fresh nA).inst (raise n2)
    refine ⟨fr n1 _, fr n2 _, ?_⟩
    rw [Tree.inst_close cρ] at k1 m1 ⊢; rw [Tree.inst_close cσ] at k2 m2 ⊢
    refine ih (fun i hi => ?_) (cons (fun _ => id) cρ) (cons (fun _ => id) cσ) m1 m2 k1 k2
    cases i with
    | zero => exact .rfl (fresh nA)
    | succ i => exact (h i hi).later (Nat.le_succ N) (.push hA (Nat.le_refl N) .refl)
  induction t with
  | bvar i => exact fun h _ _ _ _ s1 s2 => (h i rfl).2.2 _ .refl s1 s2
  | atom | sort | const | lit => exact fun _ _ _ _ _ _ _ => .inr fun h _ => refl h
  | app f a hf ha =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2
    have ⟨u1, u2⟩ := sat_parts (t := (Tree.app f a).close ρ 0) rfl rfl s1
    have ⟨u3, u4⟩ := sat_parts (t := (Tree.app f a).close σ 0) rfl rfl s2
    exact (hf (fun i hi => h i (.inl hi)) cρ cσ (fun k A h' => b1 k A (.inl h')) (fun k A h' => b2 k A (.inl h')) u1 u3).app
      (ha (fun i hi => h i (.inr hi)) cρ cσ (fun k A h' => b1 k A (.inr h')) (fun k A h' => b2 k A (.inr h')) u2 u4)
  | proj S i e he =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2
    have u : ∀ {x : Tree}, Supp B (.proj S i x) x := .of_sub Set.subset_union_right subset_rfl
    exact (he h cρ cσ b1 b2 (u.sat s1) (u.sat s2)).proj
  | pi A b hA hb | lam A b hA hb =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2
    have ⟨p1, p2⟩ : w.Sat (A.close ρ 0) ∧ w.Sat (b.close ρ 1) := sat_parts rfl rfl s1
    have ⟨q1, q2⟩ : w.Sat (A.close σ 0) ∧ w.Sat (b.close σ 1) := sat_parts rfl rfl s2
    refine .of_typed fun t1 t2 => ?_
    have nA : (A.close ρ 0).Below N := fun k A h' => b1 k A (.inl h')
    have a1 := by first | exact pi_dom t1 | exact lam_dom t1
    have a2 := by first | exact pi_dom t2 | exact lam_dom t2
    have eA := (hA (fun i hi => h i (.inl hi)) cρ cσ nA (fun k A h' => b2 k A (.inl h')) p1 q1).types a1 a2
    obtain ⟨f1, f2, k⟩ := body (fun i hi => h i (.inr hi)) cρ cσ a1 nA (fun k A h' => b1 k A (.inr h')) (fun k A h' => b2 k A (.inr h')) p1 p2 q2 hb
    first
      | exact World.Same.pi a1 (refl (ty_typed a1)) eA f1 f2 k
      | exact World.Same.lam a1 (refl (ty_typed a1)) eA f1 f2 k
  | letE A v b hA hv hb =>
    intro N ρ σ w h cρ cσ b1 b2 s1 s2
    have r1 := zeta_red (B := B) (A.close ρ 0) (v.close ρ 0) (b.close ρ 1)
    have r2 := zeta_red (B := B) (A.close σ 0) (v.close σ 0) (b.close σ 1)
    have nv1 : (v.close ρ 0).Below N := fun k A h' => b1 k A (.inl (.inr h'))
    have nv2 : (v.close σ 0).Below N := fun k A h' => b2 k A (.inl (.inr h'))
    have m1 := nv1.inst (t := b.close ρ 1) fun k A h' => b1 k A (.inr h')
    have m2 := nv2.inst (t := b.close σ 1) fun k A h' => b2 k A (.inr h')
    have shut {ρ : Nat → Tree} (hρ : ∀ i, (ρ i).Closed) : (v.close ρ 0).Closed := fun j hj => Nat.not_lt_zero j (Tree.reads_close hρ v 0 j hj)
    refine World.Same.letE ?_
    rw [Tree.inst_close cρ] at r1 m1 ⊢
    rw [Tree.inst_close cσ] at r2 m2 ⊢
    refine hb (fun i hi => ?_) (cons (shut cρ) cρ) (cons (shut cσ) cσ) m1 m2 (r1.1.sat s1) (r2.1.sat s2)
    cases i with
    | zero => exact ⟨nv1, nv2, fun w' hw => hv (fun i hi => (h i (.inr (.inl hi))).later (Nat.le_refl N) hw) cρ cσ nv1 nv2⟩
    | succ i => exact h i (.inr (.inr hi))

end Soulgem
