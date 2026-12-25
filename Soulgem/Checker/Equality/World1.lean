module

public import Soulgem.Checker.Evaluate.Val

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

namespace World

variable {w : World B}

def TyEq (w : World B) (A D : Tree) : Prop := ∀ A' D', w.tr A = some A' → w.tr D = some D' →
  w.env[w.Γ] ⊢ A' typ → w.env[w.Γ] ⊢ D' typ → w.env[w.Γ] ⊢ A' ≡ D' typ

theorem HasType.good {s T : Tree} (h : w.HasType s T) (hs : w.Sat T) : w.Good T := by
  obtain ⟨_, T', _, h2, h3⟩ := h
  obtain ⟨l, hl⟩ := h3.regular
  exact ⟨hs, T', _, h2, hl⟩

theorem HasType.red {s T T' : Tree} (h : w.HasType s T) (hs : w.Sat T) (hr : w.Red T T') :
    w.HasType s T' := by
  obtain ⟨s₁, T₁, h1, h2, h3⟩ := h
  obtain ⟨l, hl⟩ := h3.regular
  obtain ⟨T₂, h4, h5⟩ := hr.here hs T₁ _ h2 hl
  exact ⟨s₁, T₂, h1, h4, .defeqDF h5 h3⟩

theorem HasType.unred {s s' T : Tree} (h : w.HasType s' T) (hs : w.Good s) (hr : w.Red s s') :
    w.HasType s T := by
  obtain ⟨s₁, T₁, h1, h2, h3⟩ := h
  obtain ⟨s₂, A, h4, h5⟩ := hs.2
  obtain ⟨s₃, h6, h7⟩ := hr.here hs.1 s₂ A h4 h5
  rw [h1] at h6; cases h6
  exact ⟨s₂, T₁, h4, h2, (Defeq.uniqTy w.builds.envWF w.ctxWF h7.right h3).conv h7.left⟩

theorem HasType.conv {s A D : Tree} (h : w.HasType s A) (hD : w.IsType D) (he : w.TyEq A D) :
    w.HasType s D := by
  obtain ⟨s₁, A₁, h1, h2, h3⟩ := h
  obtain ⟨D₁, h4, h5⟩ := hD
  exact ⟨s₁, D₁, h1, h4, (he _ _ h2 h4 h3.regular h5).conv h3⟩

theorem HasType.app {f A C a : Tree} (h1 : w.HasType f (.pi A C)) (h2 : w.HasType a A) :
    w.HasType (.app f a) (C.inst a) := by
  obtain ⟨f', P, e1, e2, h3⟩ := h1
  obtain ⟨a', A', e3, e4, h4⟩ := h2
  obtain ⟨A₁, C', e5, rfl, e6⟩ := World.tr_pi e2
  rw [e4] at e5; cases e5
  refine ⟨.app f' a', C'.inst a', ?_, go_inst _ a C w.val a' C' e3 e6, h3.app h4⟩
  simp only [World.tr] at e1 e3
  simp [World.tr, go, e1, e3]

section
variable {k : Nat} {A b C : Tree} {A' : Expr w.ζ w.ℓ w.n}

theorem HasType.lam {l} (hA : w.env[w.Γ] ⊢ A' : .sort l) (e1 : w.tr A = some A') (hb : (k, A) ∉ b.atoms)
    (hC : (k, A) ∉ C.atoms)
    (h : (w.push k A ⟨l, hA⟩).HasType (b.inst (.atom k A)) (C.inst (.atom k A))) :
    w.HasType (.lam A b) (.pi A C) := by
  obtain ⟨b', C', e3, e4, hbC⟩ := h
  have e5 := (go_open (interp B w.env w.place w.lv) w.val hb).symm.trans e3
  have e6 := (go_open (interp B w.env w.place w.lv) w.val hC).symm.trans e4
  obtain ⟨_, hCs⟩ := hbC.regular
  simp only [World.tr] at e1
  exact ⟨.lam A' b', .forallE A' C', by simp only [World.tr, go, e1, e5]; rfl,
    by simp only [World.tr, go, e1, e6]; rfl, .lamDF hA hCs hCs hbC hbC⟩

theorem HasType.pi {l₁ l₂ : RawLevel} (h1 : w.HasType A (.sort l₁)) (hC : (k, A) ∉ C.atoms)
    (h2 : ∀ hA : w.env[w.Γ] ⊢ A' typ, w.tr A = some A' →
      (w.push k A hA).HasType (C.inst (.atom k A)) (.sort l₂)) (e : w.tr A = some A') :
    w.HasType (.pi A C) (.sort (.imax l₁ l₂)) := by
  obtain ⟨A₁, S, e1, e2, hA⟩ := h1
  rw [e] at e1; cases e1
  simp only [World.tr, go, Option.some.injEq] at e2
  subst e2
  obtain ⟨C', S, e3, e4, hCs⟩ := h2 ⟨_, hA⟩ e
  simp only [World.tr, go, Option.some.injEq] at e4
  subst e4
  rw [World.tr] at e3
  have e5 := (go_open (interp B w.env w.place w.lv) w.val hC).symm.trans e3
  simp only [World.tr] at e
  exact ⟨.forallE A' C', _, by simp only [World.tr, go, e, e5]; rfl, rfl, .forallEDF hA hCs hCs⟩

theorem HasType.letE {v R : Tree} (h1 : w.IsType A) (h2 : w.HasType v A) (h3 : w.HasType (b.inst v) R) :
    w.HasType (.letE A v b) R := by
  obtain ⟨A', e1, _, hA⟩ := h1
  obtain ⟨v', A'', e3, e4, hv⟩ := h2
  rw [e1] at e4; cases e4
  obtain ⟨e, R', e5, e6, he⟩ := h3
  obtain ⟨b', e7, rfl⟩ := World.tr_inst e3 e5
  obtain ⟨_, hR⟩ := he.regular
  simp only [World.tr] at e1 e3
  exact ⟨.letE A' v' b', R', by simp [World.tr, go, e1, e3, e7], e6, (Defeq.zeta hA hv hR he).left⟩

theorem HasType.lam_check {D : Tree} {l} (hA : w.env[w.Γ] ⊢ A' : .sort l) (e1 : w.tr A = some A')
    (hb : (k, A) ∉ b.atoms) (hC : (k, A) ∉ C.atoms)
    (h : (w.push k A ⟨l, hA⟩).HasType (b.inst (.atom k A)) (C.inst (.atom k A)))
    (hT : w.IsType (.pi D C)) (he : w.TyEq A D) : w.HasType (.lam A b) (.pi D C) := by
  refine (HasType.lam hA e1 hb hC h).conv hT fun P Q e2 e3 _ hQ => ?_
  obtain ⟨A₁, C₁, e4, rfl, e5⟩ := World.tr_pi e2
  obtain ⟨D₁, C₂, e6, rfl, e7⟩ := World.tr_pi e3
  rw [e1] at e4; cases e4
  rw [e5] at e7; cases e7
  obtain ⟨_, hQ⟩ := hQ
  obtain ⟨_, _, hD, hC₁, _⟩ := hQ.forallE_ty_inv
  have h1 := he _ _ e1 e6 ⟨_, hA⟩ ⟨_, hD⟩
  have h2 := typeEq_at w.builds.envWF w.ctxWF h1 hA
  exact TypeEq.ofDefEq (.forallEDF h2 (Defeq.snocConvTy (TypeEq.symm h1) hC₁) hC₁)

end

end World

namespace Tree

theorem Below.mono {N M : Nat} {t : Tree} (h : t.Below N) (hN : N ≤ M) : t.Below M :=
  fun k A hk => Nat.lt_of_lt_of_le (h k A hk) hN

theorem Below.fresh {N : Nat} {t A : Tree} (h : t.Below N) : (N, A) ∉ t.atoms :=
  fun hk => Nat.lt_irrefl _ (h N A hk)

theorem Below.supp {N : Nat} {s t : Tree} (h : s.Below N) (hs : Supp B s t) : t.Below N :=
  fun k A hk => h k A (hs.atoms hk)

theorem close_sub {ρ : Nat → Tree} (t : Tree) : ∀ d j, t.reads (d + j) → (ρ j).atoms ⊆ (t.close ρ d).atoms := by
  induction t with
  | bvar i =>
    rintro d j (h : i = d + j); subst h
    simp only [close, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right d j)), Nat.add_sub_cancel_left]
    exact subset_rfl
  | atom | sort | const | lit => exact fun _ _ h => h.elim
  | app f a hf ha =>
    rintro d j (h | h)
    · exact (hf d j h).trans Set.subset_union_left
    · exact (ha d j h).trans Set.subset_union_right
  | lam A b hf ha | pi A b hf ha =>
    rintro d j (h | h)
    · exact (hf d j h).trans Set.subset_union_left
    · exact (ha (d + 1) j (by rwa [Nat.add_right_comm] at h)).trans Set.subset_union_right
  | letE A v b hA hv hb =>
    rintro d j (h | h | h)
    · exact (hA d j h).trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact (hv d j h).trans (Set.subset_union_right.trans Set.subset_union_left)
    · exact (hb (d + 1) j (by rwa [Nat.add_right_comm] at h)).trans Set.subset_union_right
  | proj S i e he => exact he

theorem consts_close_iff {ρ : Nat → Tree} (t : Tree) : ∀ d c, c ∈ (t.close ρ d).consts Φ ↔
    c ∈ t.consts Φ ∨ ∃ j, t.reads (d + j) ∧ c ∈ (ρ j).consts Φ := by
  induction t with
  | bvar i =>
    intro d c
    simp only [close]
    split
    · next h => exact ⟨fun h => h.elim, by rintro (h | ⟨j, h', -⟩); exacts [h.elim, by simp [reads] at h'; omega]⟩
    · next h =>
      constructor
      · exact fun h' => .inr ⟨i - d, by simp only [reads]; omega, h'⟩
      · rintro (h' | ⟨j, h1, h2⟩)
        · exact h'.elim
        · simp only [reads] at h1; subst h1; rwa [Nat.add_sub_cancel_left]
  | atom | sort | const | lit => simp [close, reads]
  | app f a hf ha =>
    intro d c
    simp only [close, consts, reads, Set.mem_union, hf, ha, or_and_right, exists_or, or_or_or_comm]
  | lam A b hf ha | pi A b hf ha =>
    intro d c
    simp only [close, consts, reads, Set.mem_union, hf, ha, or_and_right, exists_or, Nat.add_right_comm, or_or_or_comm]
  | letE A v b hA hv hb =>
    intro d c
    simp only [close, consts, reads, Set.mem_union, hA, hv, hb, or_and_right, exists_or, Nat.add_right_comm]
    rw [or_or_or_comm (a := c ∈ A.consts Φ), or_or_or_comm (a := _ ∨ _), or_assoc (a := ∃ _, _)]
  | proj S i e he => intro d c; simp only [close, consts, reads, Set.mem_union, he, or_assoc]

theorem atoms_close_reads {ρ : Nat → Tree} (t : Tree) : ∀ d x, x ∈ (t.close ρ d).atoms →
    x ∈ t.atoms ∨ ∃ j, t.reads (d + j) ∧ x ∈ (ρ j).atoms := by
  induction t with
  | bvar i =>
    intro d x h
    simp only [close] at h
    split at h
    · exact h.elim
    · exact .inr ⟨i - d, by simp only [reads]; omega, h⟩
  | atom | sort | const | lit => exact fun _ _ h => .inl h
  | app f a hf ha =>
    rintro d x (h | h)
    · exact (hf d x h).imp .inl fun ⟨j, h1, h2⟩ => ⟨j, .inl h1, h2⟩
    · exact (ha d x h).imp .inr fun ⟨j, h1, h2⟩ => ⟨j, .inr h1, h2⟩
  | lam A b hf ha | pi A b hf ha =>
    rintro d x (h | h)
    · exact (hf d x h).imp .inl fun ⟨j, h1, h2⟩ => ⟨j, .inl h1, h2⟩
    · exact (ha _ x h).imp .inr fun ⟨j, h1, h2⟩ => ⟨j, .inr (by rwa [Nat.add_right_comm] at h1), h2⟩
  | letE A v b hA hv hb =>
    rintro d x ((h | h) | h)
    · exact (hA d x h).imp (.inl ∘ .inl) fun ⟨j, h1, h2⟩ => ⟨j, .inl h1, h2⟩
    · exact (hv d x h).imp (.inl ∘ .inr) fun ⟨j, h1, h2⟩ => ⟨j, .inr (.inl h1), h2⟩
    · exact (hb _ x h).imp .inr fun ⟨j, h1, h2⟩ => ⟨j, .inr (.inr (by rwa [Nat.add_right_comm] at h1)), h2⟩
  | proj S i e he => exact fun d x h => he d x h

end Tree

theorem Tree.mem_apps {x} (as : List Tree) (h : Tree) (hx : x ∈ h.atoms ∨ ∃ a ∈ as, x ∈ a.atoms) :
    x ∈ (h.apps as).atoms := by
  induction as generalizing h with
  | nil => exact hx.resolve_right (by simp)
  | cons a as ih =>
    refine ih (.app h a) ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact .inl (.inl hx)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl (.inr hx)
      · exact .inr ⟨b, hb, hx⟩

namespace World

variable {w : World B} {k : Nat} {A t : Tree} {A' : Expr w.ζ w.ℓ w.n} (hA : w.env[w.Γ] ⊢ A' typ)

theorem push_sat_below (ht : t.Below k) (h : w.Sat t) : (w.push k A hA).Sat t := by
  refine ⟨h.1, fun x hx => w.push_hasType hA ?_ (fun h' => ht.fresh (Tree.atoms_trans hx h')) (h.2 x hx)⟩
  rintro (h' | h')
  · exact ht.fresh (show (k, A) ∈ _ from (Set.mem_singleton_iff.mp h').symm ▸ hx)
  · exact ht.fresh (Tree.atoms_trans hx h')

theorem push_isProof (ht : t.Below k) (h : w.IsProof t) : (w.push k A hA).IsProof t :=
  h.later ht (.push hA (Nat.le_refl k) .refl)

theorem push_atom (hAt : w.tr A = some A') (hs : w.Sat A) (hb : A.Below k) :
    (w.push k A hA).Sat (.atom k A) ∧ (w.push k A hA).HasType (.atom k A) A := by
  have h : (w.push k A hA).HasType (.atom k A) A :=
    ⟨.var (Fin.last w.n), A'.wk, by simp [World.tr, go, push, pushVal],
      by rw [push_tr _ _ (Tree.not_mem_own k A), hAt]; rfl, CtxWF.varLast (w.ctxWF.snoc hA)⟩
  refine ⟨⟨hs.1, ?_⟩, h⟩
  rintro x (hx | hx)
  · cases hx; exact h
  · exact (push_sat_below hA hb hs).2 x hx

end World

namespace R

noncomputable def Named.push (w : Named B) (k : Nat) (A : Tree) {A' : Expr w.ζ w.ℓ w.n}
    (hA : w.env[w.Γ] ⊢ A' typ) : Named B :=
  { w.toWorld.push k A hA with nm := Function.update w.nm k (some A) }

variable {m : Mem} {G : Ghost} {w : Named B} {k v : Nat} {A t : Tree} {A' : Expr w.ζ w.ℓ w.n}

theorem Fill.push (hA : w.env[w.Γ] ⊢ A' typ) (h : Fill m G w v t) (ht : t.Below k) :
    Fill m G (w.push k A hA) v t := by
  induction h with
  | blank h1 h2 h3 => exact .blank h1 (World.push_isProof hA ht h2) h3
  | leaf h1 h2 h3 h4 => exact .leaf h1 h2 h3 h4
  | @var v C u h1 h2 h3 _ ih =>
    have hk : rd m .vb v < k := ht _ C (.inl rfl)
    refine .var h1 ((Function.update_of_ne (Nat.ne_of_lt hk) _ _).trans h2)
      (h3.above (.push hA (fun h' => Nat.lt_irrefl _ (ht _ _ (.inr h'))) .refl)) (ih ?_)
    exact fun j D hj => ht j D (.inr (h3.1.atoms hj))
  | @clo v t ps us ρ h1 h2 h3 h4 _ ih =>
    refine .clo ρ h1 h2 h3 h4 fun i hi => ih i hi fun j C hj => ht j C ?_
    exact Tree.close_sub (t.instL ps us) 0 i (by simpa [Tree.reads_instL] using hi) hj
  | @capp v c us as h1 h2 h3 _ ih =>
    refine .capp as h1 h2 h3 fun j hj => ih j hj fun i C hi => ht i C ?_
    exact Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hi⟩)
  | @happ v h as h1 _ h3 _ ih1 ih2 =>
    refine .happ as h1 (ih1 fun i C hi => ht i C (Tree.mem_apps _ _ (.inl hi))) h3 fun j hj =>
      ih2 j hj fun i C hi => ht i C (Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hi⟩))
  | proj h1 h2 _ ih => exact .proj h1 h2 (ih ht)

end R

end Soulgem
