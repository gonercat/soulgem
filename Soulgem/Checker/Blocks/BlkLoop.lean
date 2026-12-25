module

public import Soulgem.Checker.Blocks.BlkOk

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat}

def Stays (B : Blocks Φ) [Stat B] [Tabs B] (C : Mem → Ghost → Prop) : Prop :=
  ∀ {m G m' G' F sp}, Inv m G B → SI m G B m' G' F sp → C m G → C m' G'

theorem Stays.owed (p : Prop) : Stays B fun m G => Owed m G B → p :=
  fun hI S h o => h (o.back S.step.grow hI.vals S.pairs)

theorem Stays.sees (I : Nat) (t : Tree) : Stays B fun m G => Sees B m G I t := fun _ S h => ⟨S.seen _ _ h.1, h.2⟩

theorem Stays.pure (p : Prop) : Stays B fun _ _ => p := fun _ _ h => h

theorem Stays.and {C D : Mem → Ghost → Prop} (h : Stays B C) (h' : Stays B D) : Stays B fun m G => C m G ∧ D m G :=
  fun hI S x => ⟨h hI S x.1, h' hI S x.2⟩

structure In (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (As : List Tree) (m : Mem) (G : Ghost) :
    Prop where
  inv : Inv m G B
  ctx : At B m G I As
  me : rd m .gl 9 = I
  inst : G.inst I = some (ps, us)
  bs : ∀ i, rd m .bs i = b i
  list : ∀ p < b 1, ∀ u, G.term (b (b 2 + 4 * p)) = some u → u.consts Φ ⊆ Need.names B

theorem In.keep {As As' : List Tree} (h : In B ps us I b As m G) {F : Nat} (S : SI m G B m' G' F border) (h2 : At B m' G' I As')
    (hb : ∀ i, rd m' .bs i = rd m .bs i) : In B ps us I b As' m' G' :=
  ⟨S.step.inv, h2, S.me.trans h.me, S.step.grow.ghost.inst h.inst, fun i => (hb i).trans (h.bs i),
    fun p hp u hu => h.list p hp u (S.step.grow.ghost.term ▸ hu)⟩

theorem In.listed {As : List Tree} (h : In B ps us I b As m G) : Listed B m G := fun p hp u hu => by
  simp only [h.bs] at hp hu; exact h.list p hp u hu

def Ends (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (m : Mem) (G : Ghost) (As : List Tree)
    (C : Mem → Ghost → Prop) (m' : Mem) : Prop :=
  ∃ G', SI m G B m' G' 1 border ∧ In B ps us I b As m' G' ∧ C m' G'

theorem Ends.trans {As' : List Tree} {C C' : Mem → Ghost → Prop} {m₁ m₂ : Mem} {G₁ : Ghost} (hC : Stays B C)
    (S : SI m G B m₁ G₁ 1 border) (hI : Inv m₁ G₁ B) (h : C m₁ G₁) (h' : Ends B ps us I b m₁ G₁ As' C' m₂) :
    Ends B ps us I b m G As' (fun m G => C m G ∧ C' m G) m₂ :=
  have ⟨G₂, S₂, h2, h3⟩ := h'
  ⟨G₂, S.trans S₂ (Nat.le_refl _) (Nat.le_refl _), h2, hC hI S₂ h, h3⟩

theorem wp_rounds {c : Cnd} {s : Stmt} {i N : Nat} {As : Nat → List Tree} {V : Loc → Prop} {C : Nat → Mem → Ghost → Prop}
    (hC : ∀ j, Stays B (C j)) (h0 : In B ps us I b (As 0) m G) (hi : l i = 0) (hV : V l)
    (hc : ∀ m G l j, In B ps us I b (As j) m G → V l → l i = j → j ≤ N → (c.holds m l ↔ j < N))
    (hs : ∀ k ≤ n, ∀ m₁ G₁ l₁ j, j < N → In B ps us I b (As j) m₁ G₁ → G₁.term = G.term → V l₁ → l₁ i = j →
      wp P (fun _ => True) k s (fun m' l' => Ends B ps us I b m₁ G₁ (As (j + 1)) (C j) m' ∧ V l' ∧ l' i = j + 1) m₁ l₁)
    {Q : Mem → Loc → Prop} (hQ : ∀ m' l', Ends B ps us I b m G (As N) (fun m G => ∀ j < N, C j m G) m' → V l' → l' i = N → Q m' l') :
    wp P (fun _ => True) n (.loop c s) Q m l := by
  refine wp_loop (fun m' l' => ∃ j ≤ N, Ends B ps us I b m G (As j) (fun m G => ∀ k < j, C k m G) m' ∧ V l' ∧ l' i = j) ?_ ?_ ?_
  · exact ⟨0, Nat.zero_le _, ⟨G, SI.refl h0.inv _ _, h0, by simp⟩, hV, hi⟩
  · rintro k hk m₁ l₁ ⟨j, hj, ⟨G₁, S₁, h1, h2⟩, h3, h4⟩ hh
    have hj' := (hc _ _ _ _ h1 h3 h4 hj).mp hh
    refine wp_mono (hs k hk m₁ G₁ l₁ j hj' h1 S₁.step.grow.ghost.term h3 h4) ?_
    rintro m₂ l₂ ⟨⟨G₂, S₂, h5, h6⟩, h7, h8⟩
    refine ⟨j + 1, hj', ⟨G₂, S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _), h5, fun k hk => ?_⟩, h7, h8⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hC k h1.inv S₂ (h2 k hk)
    · exact h6
  · rintro m₁ l₁ ⟨j, hj, ⟨G₁, S₁, h1, h2⟩, h3, h4⟩ hh
    obtain rfl : j = N := by
      have := mt (hc _ _ _ _ h1 h3 h4 hj).mpr hh
      omega
    exact hQ _ _ ⟨G₁, S₁, h1, h2⟩ h3 h4

def Finds (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (fs : List Found1) (m : Mem) (G : Ghost) : Prop :=
  ∀ f ∈ fs, (Owed m G B → f.Holds B ps us) ∧ ∀ A ∈ f.terms, Sees B m G I A

variable {S : List Fn}

theorem wp_bstep (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hb : Spares P S [.bs] []) (hbS : Fn.bstep ∈ S) {As : List Tree} (h : In B ps us I b As m G) {x : Nat} {k d t s u : Exp}
    (hd : d.eval m l = As.length) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' As' fs, Did G.term (k.eval m l) (t.eval m l) (s.eval m l) (u.eval m l) As As' fs →
      Ends B ps us I b m G As' (Finds B ps us I fs) m' → Q m' (set l x As'.length)) :
    wp P (fun _ => True) n (.call x .bstep [k, d, t, s, u]) Q m l := by
  refine call_of (R := fun m' r => Stepped B ps us I m G (k.eval m l) (t.eval m l) (s.eval m l) (u.eval m l) As m' r ∧ Apart [.bs] [] m m')
    (fun j hj => ?_) ?_
  · have := (bstep_ok (n := j) T (fun i hi => C i (by omega)) hO hP h.inv h.listed h.ctx h.me h.inst (k.eval m l) (t.eval m l) (s.eval m l)
      (u.eval m l)).spares hb hbS
    simpa [hd] using this
  · rintro m' r ⟨⟨G', As', fs, S', rfl, h2, h3, h4⟩, a⟩
    exact hQ _ _ _ h3 ⟨G', S', h.keep S' h2 fun i => a.1 .bs (by simp) (by decide) i, h4⟩

end Soulgem.R.Blk
