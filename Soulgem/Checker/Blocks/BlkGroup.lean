module

public import Soulgem.Checker.Blocks.BlkCtor

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn} {T : Nat → Option Tree} {q : Nat}

def Leads (B : Blocks Φ) [Stat B] [Tabs B] (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop :=
  ∀ C : Mem → Ghost → Prop, Stays B C → C m G → C m' G'

theorem Leads.step {F sp} (hI : Inv m G B) {m' G'} (X : SI m G B m' G' F sp) : Leads B m G m' G' := fun _ hC h => hC hI X h

theorem CtorSays.leads {m' G'} (L : Leads B m G m' G') {p p' : Nat → Nat → Prop} (hp : ∀ K g, p K g → p' K g) {nt s nx r u c : Nat} {Γ : List Tree}
    (h : CtorSays B ps us I T b q p nt s nx r u c Γ m G) : CtorSays B ps us I T b q p' nt s nx r u c Γ m' G' where
  outer := h.outer
  inner := h.inner
  tele := L _ (TeleOk.stays _ _ _ _) h.tele
  result := L _ (SortedAt.stays _ _ _) h.result
  level := h.level
  target := h.target
  forms i hi := by
    have := L _ (FormSays.stays _ _ _ _ _ _ _ _) (h.forms i hi)
    refine ⟨this.pis, this.last, ?_⟩
    have h1 := this.kind
    unfold EndSays at *
    generalize b (b (b (c + 2) + i) + 4) = x at *
    match x with
    | 0 => exact h1
    | 1 => exact h1
    | x + 2 => exact ⟨h1.1, hp _ _ h1.2⟩

theorem PlaceSays.leads {m' G'} (L : Leads B m G m' G') {R R' : (n p r u : Nat) → List Tree → Mem → Ghost → Prop}
    (hR : ∀ n p r u Γ, R n p r u Γ m G → R' n p r u Γ m' G') {r : Nat} {Γ : List Tree} {K g : Nat}
    (h : PlaceSays B ps us I T b q R r Γ m G K g) : PlaceSays B ps us I T b q R' r Γ m' G' K g where
  inst := h.inst
  record := h.record
  heads := h.heads
  typed := L (fun m G => _ ∧ _ ∧ (Owed m G B → _) ∧ Sees B m G I _)
    (Stays.and (Stays.pure _) (Stays.and (Stays.pure _) (Stays.and (Stays.owed _) (Stays.sees _ _)))) h.typed
  params := h.params
  own s hs := ⟨(h.own s hs).1, (h.own s hs).2.1, L _ (SortedAt.stays _ _ _) (h.own s hs).2.2⟩
  small := h.small
  above := h.above
  forms := h.forms
  outer := h.outer
  inner := h.inner
  group := hR _ _ _ _ _ h.group

theorem GroupSays.leads {m' G'} (L : Leads B m G m' G') : ∀ (d d' : Nat), d ≤ d' → ∀ (nt p r u : Nat) (Γ : List Tree),
    GroupSays B ps us I T b q d nt p r u Γ m G → GroupSays B ps us I T b q d' nt p r u Γ m' G'
  | 0, _, _, _, _, _, _, _, h => h.elim
  | _ + 1, 0, h, _, _, _, _, _, _ => absurd h (by omega)
  | d + 1, d' + 1, hd, _, _, _, _, _, h => fun s hs c hc =>
    (h s hs c hc).leads L fun _ _ => PlaceSays.leads L (GroupSays.leads L d d' (by omega))

theorem GroupSays.stays (d nt p r u : Nat) (Γ : List Tree) : Stays B (GroupSays B ps us I T b q d nt p r u Γ) :=
  fun hI X h => GroupSays.leads (Leads.step hI X) d d (Nat.le_refl _) _ _ _ _ _ h

def PlaceDeep (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q d : Nat)
    (r : Nat) (Γ : List Tree) (K g : Nat) (m : Mem) (G : Ghost) : Prop := PlaceSays B ps us I T b q (GroupSays B ps us I T b q d) r Γ m G K g

theorem PlaceDeep.stays (d r : Nat) (Γ : List Tree) (K g : Nat) : Stays B (PlaceDeep B ps us I T b q d r Γ K g) := fun hI X h =>
  PlaceSays.leads (Leads.step hI X) (GroupSays.leads (Leads.step hI X) d d (Nat.le_refl _)) h

theorem PlaceDeep.mono {d d' r : Nat} {Γ : List Tree} {K g : Nat} (hd : d ≤ d') (h : PlaceDeep B ps us I T b q d r Γ K g m G) :
    PlaceDeep B ps us I T b q d' r Γ K g m G := PlaceSays.leads (fun _ _ h => h) (GroupSays.leads (fun _ _ h => h) d d' hd) h

theorem wp_group (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} {q nt p r u d : Nat}
    (D : ∀ k < n, PlaceCalls B ps us I b q G.term (PlaceDeep B ps us I G.term b q d) P k)
    (h : In B ps us I b Γ.reverse m G) (h0 : l 0 = nt) (h1 : l 1 = p) (h2 : l 2 = r) (h3 : l 3 = u) (h4 : l 4 = Γ.length) (h5 : l 5 = q)
    (hnt : nt < 2 ^ 32) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) (hr : r < 2 ^ 32) :
    wp P (fun _ => True) n bgroupP (fun m' l' => l' 0 = Γ.length ∧ Ends B ps us I b m G Γ.reverse
      (GroupSays B ps us I G.term b q (d + 1) nt p r u Γ) m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  let X : Nat → Nat → Mem → Ghost → Prop := fun s c m' G' => CtorSays B ps us I G.term b q (fun K g => PlaceDeep B ps us I G.term b q d
    (b (b (p + 16 * s + 4) + 16 * c + 4)) Γ K g m' G') nt s (b (p + 16 * s + 1)) r u (b (p + 16 * s + 4) + 16 * c) Γ m' G'
  have hX : ∀ s c, Stays B (X s c) := fun s c => by
    intro _ _ _ _ _ _ hI Y h
    exact CtorSays.leads (Leads.step hI Y) (fun K g => PlaceDeep.stays _ _ _ _ _ hI Y) h
  refine wp_seq (wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 6) (N := nt) (As := fun _ => Γ.reverse)
    (V := fun l' => ∀ y < 6, l' y = l y)
    (C := fun s m' G' => ∀ c < b (p + 16 * s + 3), X s c m' G') (fun s _ _ _ _ _ _ hI Y h c hc => hX s c hI Y (h c hc)) h
    (by simp [set, Exp.eval]) (fun y hy => by have : y ≠ 6 := by omega
                                              simp [set, this]) ?_ ?_ ?_)))
  · intro m' G' l' s h' hV hi _
    simp [Cnd.holds, Exp.eval, hi, hV 0 (by decide), h0]
  · intro k hk m₁ G₁ l₁ s hs i₁ T₁ hV hi
    have ps' : (p + s * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 = p + 16 * s := by omega
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G₁) (i := 7) (N := b (p + 16 * s + 3))
      (As := fun _ => Γ.reverse)
      (V := fun l' => (∀ y < 6, l' y = l y) ∧ l' 6 = s ∧ l' 8 = p + 16 * s) (C := X s) (hX s) i₁ (by simp [set, Exp.eval]) ⟨fun y hy => ?_, ?_, ?_⟩ ?_ ?_ ?_)))))
    · have : y ≠ 7 ∧ y ≠ 8 := by omega
      simp [set, this, hV y hy]
    · simp [set, hi]
    · simp only [set, Exp.eval, hi, hV 1 (by decide), h1, ps', Nat.reduceEqDiff, ite_true, ite_false]
    · rintro m' G' l' c h' ⟨_, _, a8⟩ hj _
      simp only [Cnd.holds, Exp.eval, hj, a8, h'.bs]
      rw [show (p + 16 * s + 3) % 2 ^ 64 = p + 16 * s + 3 by omega]
    · rintro k' hk' m₂ G₂ l₂ c hc i₂ T₂ ⟨V₂, a6, a8⟩ a7
      have b4 := b32 (p + 16 * s + 4)
      have b3 := b32 (p + 16 * s + 3)
      refine wp_seq (wp_seq (wp_set ?_))
      have e9 : Exp.eval m₂ l₂ (nth (at' (&8) 4) (&7)) = b (p + 16 * s + 4) + 16 * c := by
        simp only [Exp.eval, a8, a7, i₂.bs]
        rw [show (p + 16 * s + 4) % 2 ^ 64 = p + 16 * s + 4 by omega]; omega
      rw [e9]
      refine wp_ctor N T (fun i hi => C i (by omega)) hO hP hF hb hbS (pl := PlaceDeep B ps us I G.term b q d) (PlaceDeep.stays d) (Γ := Γ) (q := q)
        (c := b (p + 16 * s + 4) + 16 * c) (nt := nt) (s := s) (p := p + 16 * s) (r := r) (u := u) (fun i hi => ?_) i₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hnt
        (by omega) (by omega) hq hr fun m₃ l₃ V₃ E₃ => ?_
      · rw [T₂, T₁]; exact D i (by omega)
      all_goals try simp [set, V₂, a6, a8, h0, h2, h3, h4, h5]
      rw [T₂, T₁] at E₃
      refine wp_set ⟨E₃, ⟨fun y hy => ?_, ?_, ?_⟩, ?_⟩
      · have : y ≠ 7 ∧ y ≠ 9 := by omega
        simp [set, this, V₃ y (by omega), V₂ y hy]
      · simp [set, V₃, a6]
      · simp [set, V₃, a8]
      · simp only [set, Exp.eval, V₃ 7 (by decide), a7, Nat.reduceEqDiff, ite_true, ite_false]; omega
    · rintro m₃ l₃ E₃ ⟨V₃, a6, _⟩ _
      refine wp_set ⟨E₃, fun y hy => ?_, ?_⟩
      · have : y ≠ 6 := by omega
        simp [set, this, V₃ y hy]
      · simp only [set, Exp.eval, a6, ite_true]; omega
  · intro m' l' E hV _
    exact wp_set ⟨by simp [set, Exp.eval, hV, h4], E⟩

end Soulgem.R.Blk
