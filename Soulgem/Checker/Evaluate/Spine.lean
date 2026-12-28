module

public import Soulgem.Judge.Same
public import Soulgem.Theory.Typing.Close

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {w : World B}

inductive World.Above (t : Tree) (w : World B) : World B → Prop
  | refl : Above t w w
  | push {w' : World B} {k : Nat} {A : Tree} (hA : w'.IsType A) :
      (k, A) ∉ t.atoms → Above t w w' → Above t w (w'.push k A hA)
  | up {w' : World B} : Above t w w' → Above t w w'.up

omit [B.Lawful] in
theorem World.Above.trans {t : Tree} {w₁ w₂ w₃ : World B} (h1 : Above t w₁ w₂) (h2 : Above t w₂ w₃) :
    Above t w₁ w₃ := by
  induction h2 with
  | refl => exact h1
  | push hA hk _ ih => exact .push hA hk ih
  | up _ ih => exact .up ih

omit [B.Lawful] in
theorem World.Above.mono {t r : Tree} {w' : World B} (h : Above t w w') (s : r.atoms ⊆ t.atoms) : Above r w w' := by
  induction h with
  | refl => exact .refl
  | push hA hk _ ih => exact .push hA (fun h => hk (s h)) ih
  | up _ ih => exact .up ih

def World.Red (w : World B) (a r : Tree) : Prop := Supp B a r ∧ ∀ w', World.Above a w w' → w'.To a r

omit [B.Lawful] in
theorem Red.at {a r : Tree} (h : Red B a r) (w : World B) : w.Red a r := ⟨h.1, fun w' _ => h.2 w'⟩

namespace World.Red

variable {a b c r : Tree}

omit [B.Lawful] in
theorem here (h : w.Red a r) : w.To a r := h.2 w .refl

theorem refl (t : Tree) : w.Red t t := (_root_.Soulgem.Red.refl t).at w

theorem trans (h1 : w.Red a b) (h2 : w.Red b c) : w.Red a c :=
  ⟨h1.1.trans h2.1, fun w' l hw ha => have e := h1.2 w' l hw ha
    Judge.Lawful.trans e (h2.2 w' (l.mono h1.1.atoms) (h1.1.sat hw) (right e))⟩

omit [B.Lawful] in
theorem above {w' : World B} (h : w.Red a r) (l : World.Above a w w') : w'.Red a r := ⟨h.1, fun _ l' => h.2 _ (l.trans l')⟩

omit [B.Lawful] in
theorem eq (h : w.Red a r) (ha : w.Good a) : w.DefEq a r := h.here ha.1 ha.2

theorem goodE (h : w.Red a r) (ha : w.GoodE a) : w.GoodE r := ⟨h.1.sat ha.1, have ⟨_, t⟩ := ha.2; ⟨_, term (h.eq ha.good) t⟩⟩

theorem good (h : w.Red a r) (ha : w.Good a) : w.Good r := ⟨h.1.sat ha.1, right (h.eq ha)⟩

end World.Red

theorem World.Good.app {f a : Tree} (h : w.Good (.app f a)) : w.Good f ∧ w.Good a :=
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  have ⟨h1, h2⟩ := app_parts h.2
  ⟨⟨s1.sat h.1, .inl h1⟩, s2.sat h.1, .inl h2⟩

theorem World.Good.proj {w : World B} {S : Name} {i : Nat} {s : Tree} (h : w.Good (.proj S i s)) : w.Good s :=
  have s1 : Supp B (.proj S i s) s := .of_sub Set.subset_union_right subset_rfl
  ⟨s1.sat h.1, .inl (Judge.Lawful.proj_major h.2)⟩

theorem World.Good.head {f : Tree} {as : List Tree} (h : w.Good (f.apps as)) : w.Good f := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact (ih h).app.1

theorem World.GoodE.head {f : Tree} {as : List Tree} (h : w.GoodE (f.apps as)) : w.GoodE f := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => have g := ih h; exact ⟨g.good.app.1.1, (app_parts (.inl g.2)).1⟩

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

theorem World.To.app (h1 : w.To f g) (h2 : w.To a b) : w.To (.app f a) (.app g b) := fun hs ht =>
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .app f a) rfl rfl
  have ⟨t1, t2⟩ := app_parts ht
  app_eq ht (h1 (s1.sat hs) (.inl t1)) (h2 (s2.sat hs) (.inl t2))

theorem World.To.proj {S : Name} {i : Nat} (h : w.To a b) : w.To (.proj S i a) (.proj S i b) := fun hs ht =>
  have s : Supp B (.proj S i a) a := .of_sub Set.subset_union_right subset_rfl
  proj_eq ht (h (s.sat hs) (.inl (proj_major ht)))

omit [B.Lawful] in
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
  ∀ hA : w.IsType A, (w.push k A hA).To (b₁.inst (.atom k A)) (b₂.inst (.atom k A))

theorem World.To.pi {k : Nat} {A₁ A₂ C₁ C₂ : Tree} (h1 : w.To A₁ A₂) (h2 : w.ToBody k A₁ C₁ C₂) (f1 : (k, A₁) ∉ C₁.atoms)
    (f2 : (k, A₁) ∉ C₂.atoms) : w.To (.pi A₁ C₁) (.pi A₂ C₂) := fun hs ht =>
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .pi A₁ C₁) rfl rfl
  have hA := pi_dom ht
  have r := refl (ty_typed hA)
  have hC := pi_body hA ht r f1
  have e := h2 hA (w.push_sat hA (s1.sat hs) (s2.sat hs) f1) (ty_typed hC)
  Judge.Lawful.trans (Judge.Lawful.pi hA r f1 hC) (Judge.Lawful.trans (fn_eq hC e)
    (symm (Judge.Lawful.pi hA (h1 (s1.sat hs) (ty_typed hA)) f2 (ty_eq e hC))))

theorem World.To.lam {k : Nat} {A₁ A₂ b₁ b₂ : Tree} (h1 : w.To A₁ A₂) (h2 : w.ToBody k A₁ b₁ b₂) (f1 : (k, A₁) ∉ b₁.atoms)
    (f2 : (k, A₁) ∉ b₂.atoms) : w.To (.lam A₁ b₁) (.lam A₂ b₂) := fun hs ht =>
  have ⟨s1, s2⟩ := supp_left (B := B) (t := .lam A₁ b₁) rfl rfl
  have hA := lam_dom ht
  have r := refl (ty_typed hA)
  have hb := lam_body hA ht r f1
  xi hA r (h1 (s1.sat hs) (ty_typed hA)) f1 f2 hb (h2 hA (w.push_sat hA (s1.sat hs) (s2.sat hs) f1) (.inl hb))

theorem World.To.letE {A₁ A₂ v₁ v₂ b₁ b₂ : Tree} (h1 : w.To A₁ A₂) (h2 : w.To v₁ v₂) (h3 : w.To (b₁.inst v₁) (b₂.inst v₂)) :
    w.To (.letE A₁ v₁ b₁) (.letE A₂ v₂ b₂) := fun hs ht =>
  have s1 : Supp B (.letE A₁ v₁ b₁) A₁ := .of_sub (fun _ h => .inl (.inl h)) (fun _ h => .inl (.inl h))
  have s2 : Supp B (.letE A₁ v₁ b₁) v₁ := .of_sub (fun _ h => .inl (.inr h)) (fun _ h => .inl (.inr h))
  have ⟨hA, hv⟩ := letE_parts ht
  have e := h1 (s1.sat hs) (ty_typed hA)
  have z := zeta ht
  have r := h3 ((zeta_red A₁ v₁ b₁).1.sat hs) (right z)
  have ht' := Judge.Lawful.letE (ty_eq e hA) (conv (term (h2 (s2.sat hs) (.inl ⟨_, hv⟩)) hv) e) (right r)
  Judge.Lawful.trans (Judge.Lawful.trans z r) (symm (zeta ht'))

theorem closed_atom (k : Nat) (A : Tree) : (Tree.atom k A).Closed := fun _ h => h

theorem closed_push {a : Tree} {ρ : Nat → Tree} (ha : a.Closed) (hρ : ∀ j, (ρ j).Closed) :
    ∀ j, (Tree.push a ρ j).Closed
  | 0 => ha
  | j + 1 => hρ j

theorem close_mono (t : Tree) {ρ σ : Nat → Tree} (h : ∀ j, t.reads (0 + j) → w.Red (ρ j) (σ j)) :
    (t.close σ 0).atoms ⊆ (t.close ρ 0).atoms ∧ ∀ w' : World B, w'.Declares ((t.close ρ 0).consts Φ) → w'.Declares ((t.close σ 0).consts Φ) :=
  ⟨fun x hx => (Tree.atoms_close_iff t 0 x).mpr (((Tree.atoms_close_iff t 0 x).mp hx).imp_right fun ⟨j, h1, h2⟩ => ⟨j, h1, (h j h1).1.atoms h2⟩),
    fun w' hw c hc => ((Tree.consts_close_iff t 0 c).mp hc).elim (fun h1 => hw c ((Tree.consts_close_iff t 0 c).mpr (.inl h1))) fun ⟨j, h1, h2⟩ =>
      (h j h1).1.consts w' (fun a ha => hw a ((Tree.consts_close_iff t 0 a).mpr (.inr ⟨j, h1, ha⟩))) c h2⟩

theorem to_close (t : Tree) : ∀ {w : World B} {ρ σ : Nat → Tree}, (∀ j, (ρ j).Closed) → (∀ j, (σ j).Closed) →
    (∀ j, t.reads j → w.Red (ρ j) (σ j)) → w.To (t.close ρ 0) (t.close σ 0) := by
  have body {w : World B} {ρ σ : Nat → Tree} (A : Tree) {b : Tree}
      (hb : ∀ {w : World B} {ρ σ : Nat → Tree}, (∀ j, (ρ j).Closed) → (∀ j, (σ j).Closed) →
        (∀ j, b.reads j → w.Red (ρ j) (σ j)) → w.To (b.close ρ 0) (b.close σ 0))
      (c1 : ∀ j, (ρ j).Closed) (c2 : ∀ j, (σ j).Closed) (h : ∀ j, b.reads (j + 1) → w.Red (ρ j) (σ j)) :
      ∃ k, w.ToBody k A (b.close ρ 1) (b.close σ 1) ∧ (k, A) ∉ (b.close ρ 1).atoms ∧ (k, A) ∉ (b.close σ 1).atoms := by
    obtain ⟨k, f1, f2⟩ := Tree.exists_fresh A (b.close ρ 1) (b.close σ 1)
    refine ⟨k, fun hA => ?_, f1, f2⟩
    rw [Tree.inst_close c1, Tree.inst_close c2]
    refine hb (closed_push (closed_atom _ _) c1) (closed_push (closed_atom _ _) c2) fun j hj => ?_
    cases j with
    | zero => exact .refl _
    | succ j => exact (h j hj).above (.push hA (fun h' => f1 (Tree.close_sub b 1 _ (by rwa [Nat.add_comm]) h')) .refl)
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
      exact ⟨⟨(close_mono v hvj).1, (close_mono v hvj).2⟩, fun w' l => hv c1 c2 fun j hj =>
          have hj : v.reads (0 + j) := by rwa [Nat.zero_add]
          (hvj j hj).above (l.mono (Tree.close_sub v 0 _ hj))⟩
    | succ j => exact h j (.inr (.inr hj))

theorem red_close (t : Tree) {ρ σ : Nat → Tree} (c1 : ∀ j, (ρ j).Closed) (c2 : ∀ j, (σ j).Closed)
    (h : ∀ j, t.reads j → w.Red (ρ j) (σ j)) : w.Red (t.close ρ 0) (t.close σ 0) :=
  have h0 : ∀ j, t.reads (0 + j) → w.Red (ρ j) (σ j) := fun j hj => h j (by rwa [Nat.zero_add] at hj)
  ⟨⟨(close_mono t h0).1, (close_mono t h0).2⟩, fun _ l => to_close t c1 c2 fun j hj =>
      (h j hj).above (l.mono (Tree.close_sub t 0 _ (by rwa [Nat.zero_add])))⟩

theorem proof_apps {f : Tree} {as : List Tree} (hf : w.IsProof f) (h : w.Good (f.apps as)) : w.IsProof (f.apps as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (app_proof (World.Good.head (f := .app f a) h).2 hf) h

theorem red_const {c : Name} {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) : w.Red (.const c us) (.const c vs) :=
  ⟨.of_sub subset_rfl subset_rfl, fun _ _ _ ht => const_eq h ht⟩

end Soulgem
