module

public import Soulgem.Theory.Typing.Blank
public import Soulgem.Theory.Typing.Close

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ}

def World.Good (w : World B) (t : Tree) : Prop := w.Sat t ∧ w.IsTyped t

variable {w : World B}

def World.To (w : World B) (a r : Tree) : Prop :=
  w.Sat a → ∀ a' A, w.tr a = some a' → w.env[w.Γ] ⊢ a' : A → ∃ r', w.tr r = some r' ∧ w.env[w.Γ] ⊢ a' ≡ r' : A

inductive World.Above (t : Tree) (w : World B) : World B → Prop
  | refl : Above t w w
  | push {w' : World B} {k : Nat} {A : Tree} {A' : Expr w'.ζ w'.ℓ w'.n} (hA : w'.env[w'.Γ] ⊢ A' typ) :
      (k, A) ∉ t.atoms → Above t w w' → Above t w (w'.push k A hA)

theorem World.Above.trans {t : Tree} {w₁ w₂ w₃ : World B} (h1 : Above t w₁ w₂) (h2 : Above t w₂ w₃) :
    Above t w₁ w₃ := by
  induction h2 with
  | refl => exact h1
  | push hA hk _ ih => exact .push hA hk ih

theorem World.Above.mono {t r : Tree} {w' : World B} (h : Above t w w') (s : r.atoms ⊆ t.atoms) : Above r w w' := by
  induction h with
  | refl => exact .refl
  | push hA hk _ ih => exact .push hA (fun h => hk (s h)) ih

def World.Red (w : World B) (a r : Tree) : Prop :=
  Supp B a r ∧ ∀ w', World.Above a w w' → w'.To a r

theorem Red.at {a r : Tree} (h : Red B a r) (w : World B) : w.Red a r := ⟨h.1, fun w' _ => h.2 w'⟩

namespace World.Red

variable {a b c r : Tree}

theorem here (h : w.Red a r) : w.To a r := h.2 w .refl

theorem refl (t : Tree) : w.Red t t := (_root_.Soulgem.Red.refl t).at w

theorem trans (h1 : w.Red a b) (h2 : w.Red b c) : w.Red a c := by
  refine ⟨h1.1.trans h2.1, fun w' l hw a' A ha hA => ?_⟩
  obtain ⟨b', hb, e1⟩ := h1.2 w' l hw a' A ha hA
  obtain ⟨c', hc, e2⟩ := h2.2 w' (l.mono h1.1.atoms) (h1.1.sat hw) b' A hb e1.right
  exact ⟨c', hc, e1.trans e2⟩

theorem above {w' : World B} (h : w.Red a r) (l : World.Above a w w') : w'.Red a r :=
  ⟨h.1, fun _ l' => h.2 _ (l.trans l')⟩

theorem good (h : w.Red a r) (ha : w.Good a) : w.Good r := by
  obtain ⟨a', A, e, hA⟩ := ha.2
  obtain ⟨r', e', h'⟩ := h.here ha.1 a' A e hA
  exact ⟨h.1.sat ha.1, r', A, e', h'.right⟩

end World.Red

theorem World.Good.app {f a : Tree} (h : w.Good (.app f a)) : w.Good f ∧ w.Good a := by
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  obtain ⟨e, T, he, hT⟩ := h.2
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨f', e1, a', e2, rfl⟩ := he
  obtain ⟨_, _, hf, ha, _⟩ := hT.app_inv
  exact ⟨⟨s1.sat h.1, _, _, e1, hf⟩, s2.sat h.1, _, _, e2, ha⟩

theorem World.Good.head {f : Tree} {as : List Tree} (h : w.Good (f.apps as)) : w.Good f := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact (ih h).app.1

theorem World.Good.args {f : Tree} {as : List Tree} (h : w.Good (f.apps as)) : ∀ a ∈ as, w.Good a := by
  induction as generalizing f with
  | nil => simp
  | cons a as ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (World.Good.head (f := .app f x) h).app.2
    · exact ih h x hx

section
variable {f g a b : Tree}

theorem World.To.app (h1 : w.To f g) (h2 : w.To a b) : w.To (.app f a) (.app g b) := by
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  intro hs e T he hT
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨f', e1, a', e2, rfl⟩ := he
  obtain ⟨_, _, hf, ha, ht⟩ := hT.app_inv
  obtain ⟨g', e3, h3⟩ := h1 (s1.sat hs) f' _ e1 hf
  obtain ⟨b', e4, h4⟩ := h2 (s2.sat hs) a' _ e2 ha
  simp only [World.tr] at e3 e4
  exact ⟨.app g' b', by simp only [World.tr, go, e3, e4]; rfl, ht.symm.conv (h3.app h4)⟩

theorem World.To.proj {S : Name} {i : Nat} (h : w.To a b) : w.To (.proj S i a) (.proj S i b) := by
  have s : Supp B (.proj S i a) a := .of_sub Set.subset_union_right subset_rfl
  intro hs e T he hT
  simp only [World.tr, go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
  obtain ⟨e1, a', e2, rfl⟩ := he
  obtain ⟨A, ha⟩ := proj_major w.builds.envWF hT
  obtain ⟨b', e3, h3⟩ := h (s.sat hs) a' A e2 ha
  simp only [World.tr] at e3
  exact ⟨_, by simp only [World.tr, go, e1, e3]; rfl, Defeq.proj_congr_defeq w.builds.envWF hT
    fun h => h3.retype w.builds.envWF w.ctxWF h⟩

theorem supp_app (h1 : Supp B f g) (h2 : Supp B a b) : Supp B (.app f a) (.app g b) := by
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  exact ⟨Set.union_subset_union h1.atoms h2.atoms, fun w h c hc => hc.elim
    ((s1.trans h1).consts w h c) ((s2.trans h2).consts w h c)⟩

theorem World.Red.app (h1 : w.Red f g) (h2 : w.Red a b) : w.Red (.app f a) (.app g b) :=
  ⟨supp_app h1.1 h2.1, fun w' l => (h1.2 w' (l.mono Set.subset_union_left)).app
    (h2.2 w' (l.mono Set.subset_union_right))⟩

theorem World.Red.proj {S : Name} {i : Nat} (h : w.Red a b) : w.Red (.proj S i a) (.proj S i b) :=
  ⟨⟨h.1.atoms, fun w hw c hc => hc.elim (fun h => hw c (.inl h))
    (h.1.consts w (fun c hc => hw c (.inr hc)) c)⟩, fun w' l => (h.2 w' (l.mono subset_rfl)).proj⟩

end

theorem red_apps {f g : Tree} {as bs : List Tree} (h : w.Red f g) (hs : List.Forall₂ w.Red as bs) :
    w.Red (f.apps as) (g.apps bs) := by
  induction hs generalizing f g with
  | nil => exact h
  | cons h1 _ ih => exact ih (h.app h1)

theorem red_head {f g : Tree} (h : w.Red f g) (as : List Tree) : w.Red (f.apps as) (g.apps as) :=
  red_apps h (List.forall₂_same.mpr fun a _ => .refl a)

theorem beta_env {ρ : Nat → Tree} (hρ : ∀ j, (ρ j).Closed) (A b u : Tree) (us : List Tree) :
    w.Red (((Tree.lam A b).close ρ 0).apps (u :: us)) ((b.close (Tree.push u ρ) 0).apps us) := by
  refine red_head (f := .app ((Tree.lam A b).close ρ 0) u) ?_ us
  rw [← Tree.inst_close hρ]; exact (beta_red _ _ _).at w

theorem zeta_env {ρ : Nat → Tree} (hρ : ∀ j, (ρ j).Closed) (A v b : Tree) :
    w.Red ((Tree.letE A v b).close ρ 0) (b.close (Tree.push (v.close ρ 0) ρ) 0) := by
  rw [← Tree.inst_close hρ]; exact (zeta_red _ _ _).at w

def World.ToBody (w : World B) (k : Nat) (A b₁ b₂ : Tree) : Prop :=
  ∀ (A' : Expr w.ζ w.ℓ w.n) (hA : w.env[w.Γ] ⊢ A' typ), (w.push k A hA).To (b₁.inst (.atom k A)) (b₂.inst (.atom k A))

theorem World.To.pi {k : Nat} {A₁ A₂ C₁ C₂ : Tree} (h1 : w.To A₁ A₂)
    (h2 : w.ToBody k A₁ C₁ C₂) (f1 : (k, A₁) ∉ C₁.atoms)
    (f2 : (k, A₁) ∉ C₂.atoms) : w.To (.pi A₁ C₁) (.pi A₂ C₂) := by
  intro hs e T he ty
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .pi A₁ C₁) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he
  obtain ⟨_, _, ha, hc, _⟩ := ty.forallE_ty_inv
  obtain ⟨a₂, e3, hA⟩ := h1 (s1.sat hs) a₁ _ e1 ha
  obtain ⟨c₂, e4, hC⟩ := h2 _ ⟨_, ha⟩
    (w.push_sat ⟨_, ha⟩ e1 (s1.sat hs) (s2.sat hs) f1) c₁ _ ((go_open _ w.val f1).trans e2) hc
  have e4 : go (interp B w.env w.place w.lv) (Val.up w.val) (upBv []) C₂ = some c₂ :=
    (go_open _ w.val f2).symm.trans e4
  simp only [World.tr] at e3
  exact ⟨.forallE a₂ c₂, by simp only [World.tr, go, e3, e4]; rfl, Defeq.retype w.builds.envWF w.ctxWF
    (.forallEDF hA hC (Defeq.snocConvTy (TypeEq.ofDefEq hA) hC)) ty⟩

theorem World.To.lam {k : Nat} {A₁ A₂ b₁ b₂ : Tree} (h1 : w.To A₁ A₂)
    (h2 : w.ToBody k A₁ b₁ b₂) (f1 : (k, A₁) ∉ b₁.atoms)
    (f2 : (k, A₁) ∉ b₂.atoms) : w.To (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro hs e T he ty
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .lam A₁ b₁) rfl rfl
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨a₁, e1, c₁, e2, rfl⟩ := he
  obtain ⟨_, ⟨_, ha⟩, hc, _⟩ := ty.lam_inv
  obtain ⟨a₂, e3, hA⟩ := h1 (s1.sat hs) a₁ _ e1 ha
  obtain ⟨c₂, e4, hC⟩ := h2 _ ⟨_, ha⟩
    (w.push_sat ⟨_, ha⟩ e1 (s1.sat hs) (s2.sat hs) f1) c₁ _ ((go_open _ w.val f1).trans e2) hc
  have e4 : go (interp B w.env w.place w.lv) (Val.up w.val) (upBv []) b₂ = some c₂ :=
    (go_open _ w.val f2).symm.trans e4
  simp only [World.tr] at e3
  obtain ⟨_, hT⟩ := hC.regular
  have up := TypeEq.ofDefEq hA
  exact ⟨.lam a₂ c₂, by simp only [World.tr, go, e3, e4]; rfl, Defeq.retype w.builds.envWF w.ctxWF
    (.lamDF hA hT (Defeq.snocConvTy up hT) hC (Defeq.snocConvTy up hC)) ty⟩

theorem World.To.letE {A₁ A₂ v₁ v₂ b₁ b₂ : Tree} (h1 : w.To A₁ A₂) (h2 : w.To v₁ v₂)
    (h3 : w.To (b₁.inst v₁) (b₂.inst v₂)) : w.To (.letE A₁ v₁ b₁) (.letE A₂ v₂ b₂) := by
  have s1 : Supp B (.letE A₁ v₁ b₁) A₁ := .of_sub (fun _ h => .inl (.inl h)) (fun _ h => .inl (.inl h))
  have s2 : Supp B (.letE A₁ v₁ b₁) v₁ := .of_sub (fun _ h => .inl (.inr h)) (fun _ h => .inl (.inr h))
  intro hs e T he ty
  have hE := w.builds.envWF
  have hΓ := w.ctxWF
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨a₁, e1, x₁, e2, c₁, e3, rfl⟩ := he
  obtain ⟨_, ⟨_, hA⟩, hx, hb, hT⟩ := ty.letE_inv
  obtain ⟨a₂, e4, hA'⟩ := h1 (s1.sat hs) a₁ _ e1 hA
  obtain ⟨x₂, e5, hx'⟩ := h2 (s2.sat hs) x₁ _ e2 hx
  obtain ⟨r, e6, hr⟩ := h3 ((zeta_red (B := B) A₁ v₁ b₁).1.sat hs) _ _
    (go_inst _ v₁ b₁ w.val x₁ c₁ e2 e3) hb
  obtain ⟨c₂, e7, rfl⟩ := World.tr_inst e5 e6
  obtain ⟨_, hR⟩ := hr.regular
  have z1 := Defeq.zeta hA hx hR hr.left
  have z2 := Defeq.zeta hA'.right (Defeq.defeqDF hA' hx'.right) hR hr.right
  simp only [World.tr] at e4 e5
  exact ⟨.letE a₂ x₂ c₂, by simp only [World.tr, go, e4, e5, e7]; rfl,
    ((z1.trans hr).trans z2.symm).retype hE hΓ ty⟩

theorem closed_atom (k : Nat) (A : Tree) : (Tree.atom k A).Closed := fun _ h => h

theorem closed_push {a : Tree} {ρ : Nat → Tree} (ha : a.Closed) (hρ : ∀ j, (ρ j).Closed) :
    ∀ j, (Tree.push a ρ j).Closed
  | 0 => ha
  | j + 1 => hρ j

section
variable {ρ σ : Nat → Tree}

theorem atoms_close_mono (t : Tree) (d : Nat) (h : ∀ j, t.reads (d + j) → (σ j).atoms ⊆ (ρ j).atoms) :
    (t.close σ d).atoms ⊆ (t.close ρ d).atoms := by
  induction t generalizing d with
  | bvar i =>
    simp only [Tree.close]; split
    · exact subset_rfl
    · exact h _ (by simp only [Tree.reads]; omega)
  | atom | sort | const | lit => exact subset_rfl
  | app f a hf ha => exact Set.union_subset_union (hf d fun j h' => h j (.inl h')) (ha d fun j h' => h j (.inr h'))
  | lam A b hA hb | pi A b hA hb =>
    exact Set.union_subset_union (hA d fun j h' => h j (.inl h'))
      (hb (d + 1) fun j h' => h j (.inr (by rwa [Nat.add_right_comm] at h')))
  | letE A v b hA hv hb =>
    exact Set.union_subset_union (Set.union_subset_union (hA d fun j h' => h j (.inl h'))
      (hv d fun j h' => h j (.inr (.inl h')))) (hb (d + 1) fun j h' => h j (.inr (.inr (by rwa [Nat.add_right_comm] at h'))))
  | proj S i e he => exact he d h

theorem consts_close_mono (w : World B) (t : Tree) (d : Nat)
    (h : ∀ j, t.reads (d + j) → w.Declares ((ρ j).consts Φ) → w.Declares ((σ j).consts Φ))
    (hw : w.Declares ((t.close ρ d).consts Φ)) : w.Declares ((t.close σ d).consts Φ) := by
  induction t generalizing d with
  | bvar i =>
    simp only [Tree.close] at hw ⊢; split at hw
    · next h' => rw [ite_eq_left h']; exact hw
    · next h' => rw [ite_eq_right h']; exact h _ (by simp only [Tree.reads]; omega) hw
  | atom | sort | const | lit => exact hw
  | app f a hf ha =>
    exact fun c hc => hc.elim (hf d (fun j h' => h j (.inl h')) (fun c hc => hw c (.inl hc)) c)
      (ha d (fun j h' => h j (.inr h')) (fun c hc => hw c (.inr hc)) c)
  | lam A b hA hb | pi A b hA hb =>
    exact fun c hc => hc.elim (hA d (fun j h' => h j (.inl h')) (fun c hc => hw c (.inl hc)) c)
      (hb (d + 1) (fun j h' => h j (.inr (by rwa [Nat.add_right_comm] at h'))) (fun c hc => hw c (.inr hc)) c)
  | letE A v b hA hv hb =>
    exact fun c hc => hc.elim (fun hc => hc.elim
      (hA d (fun j h' => h j (.inl h')) (fun c hc => hw c (.inl (.inl hc))) c)
      (hv d (fun j h' => h j (.inr (.inl h'))) (fun c hc => hw c (.inl (.inr hc))) c))
      (hb (d + 1) (fun j h' => h j (.inr (.inr (by rwa [Nat.add_right_comm] at h')))) (fun c hc => hw c (.inr hc)) c)
  | proj S i e he =>
    exact fun c hc => hc.elim (fun h => hw c (.inl h)) (he d h (fun c hc => hw c (.inr hc)) c)

theorem atoms_read (t : Tree) (d : Nat) {j : Nat} (h : t.reads (d + j)) : (ρ j).atoms ⊆ (t.close ρ d).atoms := by
  induction t generalizing d with
  | bvar i =>
    obtain rfl : i = d + j := h
    simp only [Tree.close, Nat.not_lt.mpr (Nat.le_add_right d j), ite_false, Nat.add_sub_cancel_left]; exact subset_rfl
  | atom | sort | const | lit => exact h.elim
  | app f a hf ha =>
    exact h.elim (fun h => (hf d h).trans Set.subset_union_left) fun h => (ha d h).trans Set.subset_union_right
  | lam A b hA hb | pi A b hA hb =>
    exact h.elim (fun h => (hA d h).trans Set.subset_union_left)
      fun h => (hb (d + 1) (by rwa [Nat.add_right_comm])).trans Set.subset_union_right
  | letE A v b hA hv hb =>
    exact h.elim (fun h => ((hA d h).trans Set.subset_union_left).trans Set.subset_union_left) fun h =>
      h.elim (fun h => ((hv d h).trans Set.subset_union_right).trans Set.subset_union_left)
        fun h => (hb (d + 1) (by rwa [Nat.add_right_comm])).trans Set.subset_union_right
  | proj S i e he => exact he d h

end

theorem to_close (t : Tree) : ∀ {w : World B} {ρ σ : Nat → Tree}, (∀ j, (ρ j).Closed) → (∀ j, (σ j).Closed) →
    (∀ j, t.reads j → w.Red (ρ j) (σ j)) → w.To (t.close ρ 0) (t.close σ 0) := by
  have body {w : World B} {ρ σ : Nat → Tree} (A : Tree) {b : Tree}
      (hb : ∀ {w : World B} {ρ σ : Nat → Tree}, (∀ j, (ρ j).Closed) → (∀ j, (σ j).Closed) →
        (∀ j, b.reads j → w.Red (ρ j) (σ j)) → w.To (b.close ρ 0) (b.close σ 0))
      (c1 : ∀ j, (ρ j).Closed) (c2 : ∀ j, (σ j).Closed) (h : ∀ j, b.reads (j + 1) → w.Red (ρ j) (σ j)) :
      ∃ k, w.ToBody k A (b.close ρ 1) (b.close σ 1) ∧ (k, A) ∉ (b.close ρ 1).atoms ∧ (k, A) ∉ (b.close σ 1).atoms := by
    obtain ⟨k, f1, f2⟩ := Tree.exists_fresh A (b.close ρ 1) (b.close σ 1)
    refine ⟨k, fun A' hA => ?_, f1, f2⟩
    rw [Tree.inst_close c1, Tree.inst_close c2]
    refine hb (closed_push (closed_atom _ _) c1) (closed_push (closed_atom _ _) c2) fun j hj => ?_
    cases j with
    | zero => exact .refl _
    | succ j => exact (h j hj).above (.push hA (fun h' => f1 (atoms_read b 1 (by rwa [Nat.add_comm]) h')) .refl)
  induction t with
  | bvar i =>
    intro w ρ σ _ _ h
    simpa [Tree.close] using (h i rfl).here
  | atom | sort | const | lit => exact fun _ _ _ => (World.Red.refl _).here
  | app f a hf ha =>
    exact fun c1 c2 h => (hf c1 c2 fun j hj => h j (.inl hj)).app (ha c1 c2 fun j hj => h j (.inr hj))
  | proj S i e he => exact fun c1 c2 h => (he c1 c2 h).proj
  | lam A b hA hb =>
    intro w ρ σ c1 c2 h
    obtain ⟨k, h1, f1, f2⟩ := body (A.close ρ 0) hb c1 c2 fun j hj => h j (.inr hj)
    exact (hA c1 c2 fun j hj => h j (.inl hj)).lam h1 f1 f2
  | pi A b hA hb =>
    intro w ρ σ c1 c2 h
    obtain ⟨k, h1, f1, f2⟩ := body (A.close ρ 0) hb c1 c2 fun j hj => h j (.inr hj)
    exact (hA c1 c2 fun j hj => h j (.inl hj)).pi h1 f1 f2
  | letE A v b hA hv hb =>
    intro w ρ σ c1 c2 h
    have cl {ρ : Nat → Tree} (c : ∀ j, (ρ j).Closed) : (v.close ρ 0).Closed :=
      fun j hj => absurd (Tree.reads_close c v 0 j hj) (Nat.not_lt_zero _)
    have hvj : ∀ j, v.reads (0 + j) → w.Red (ρ j) (σ j) := fun j hj => h j (.inr (.inl (by rwa [Nat.zero_add] at hj)))
    refine (hA c1 c2 fun j hj => h j (.inl hj)).letE (hv c1 c2 fun j hj => h j (.inr (.inl hj))) ?_
    rw [Tree.inst_close c1, Tree.inst_close c2]
    refine hb (closed_push (cl c1) c1) (closed_push (cl c2) c2) fun j hj => ?_
    cases j with
    | zero =>
      exact ⟨⟨atoms_close_mono v 0 fun j hj => (hvj j hj).1.atoms, fun w' =>
        consts_close_mono w' v 0 fun j hj => (hvj j hj).1.consts w'⟩, fun w' l => hv c1 c2 fun j hj =>
          have hj : v.reads (0 + j) := by rwa [Nat.zero_add]
          (hvj j hj).above (l.mono (atoms_read v 0 hj))⟩
    | succ j => exact h j (.inr (.inr hj))

theorem red_close (t : Tree) {ρ σ : Nat → Tree} (c1 : ∀ j, (ρ j).Closed) (c2 : ∀ j, (σ j).Closed)
    (h : ∀ j, t.reads j → w.Red (ρ j) (σ j)) : w.Red (t.close ρ 0) (t.close σ 0) :=
  have h0 : ∀ j, t.reads (0 + j) → w.Red (ρ j) (σ j) := fun j hj => h j (by rwa [Nat.zero_add] at hj)
  ⟨⟨atoms_close_mono t 0 fun j hj => (h0 j hj).1.atoms, fun w' =>
    consts_close_mono w' t 0 fun j hj => (h0 j hj).1.consts w'⟩, fun _ l => to_close t c1 c2 fun j hj =>
      (h j hj).above (l.mono (atoms_read t 0 (by rwa [Nat.zero_add])))⟩

theorem proof_apps {f : Tree} {as : List Tree} (hf : w.IsProof f) (h : w.Good (f.apps as)) :
    w.IsProof (f.apps as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    refine ih ?_ h
    obtain ⟨e, T, he, hT⟩ := (World.Good.head (f := .app f a) h).2
    have he' := he
    simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he'
    obtain ⟨f', e1, a', e2, rfl⟩ := he'
    obtain ⟨p, P, e3, hP, hp⟩ := hf
    obtain rfl : f' = p := Option.some.inj (e1.symm.trans e3)
    obtain ⟨Q, h1, h2⟩ := proof_apply w.builds.envWF w.ctxWF hP hp hT
    exact ⟨_, Q, he, h1, h2⟩

theorem LevelEq.map {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) {ℓ : Nat}
    (lv : Name → Level ℓ) : us.map (·.eval lv) = vs.map (·.eval lv) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h lv, ih]

theorem red_const {c : Name} {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) :
    w.Red (.const c us) (.const c vs) :=
  have h' : Red B (.const c us) (.const c vs) :=
    .of_eq (.of_sub subset_rfl subset_rfl) (eq_const h) fun w _ ⟨a', A, e, hA⟩ =>
      ⟨a', A, by simpa only [World.tr, go, interp, LevelEq.map h w.lv] using e, hA⟩
  h'.at w

end Soulgem
